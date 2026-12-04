/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.SystemWeakConservation

import PaperLib.NumericalAnalysis.FiniteVolume.PolytopalDiscretization
import PaperLib.NumericalAnalysis.FiniteVolume.SystemDiscretization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polytopal Lax–Wendroff Weak Convergence for Hyperbolic Conservation-Law Systems

Multidimensional Shi–Shu (2018) polytopal Lax–Wendroff weak convergence theorems for $N$-component
systems of hyperbolic conservation laws $\partial_t u + \sum_{i=1}^d \partial_{x_i} f_i(u) = 0$ on
$(0, \infty) \times \mathbb{R}^d$ with state space `Fin N → ℝ`, extending the scalar theory in
`PaperLib.NumericalAnalysis.FiniteVolume.PolytopalLaxWendroff`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `NumericalAnalysis.FiniteVolume.tendsto_isWeakConservationSystemSolution_of_l1OscillationFlux`:
  measure-invariant $L^1$ cell-oscillation formulation of polytopal Lax–Wendroff convergence for
  `N`-component conservative schemes.
* `NumericalAnalysis.FiniteVolume.tendsto_isWeakConservationSystemSolution_of_conservativeScheme`:
  full Shi–Shu polytopal Lax–Wendroff convergence theorem under local $L^\infty(B_K)$ flux
  Lipschitz continuity (on `‖c‖ ≤ M_u`) and local $L^\infty$–$L^1$ cell stability.
* `NumericalAnalysis.FiniteVolume.isWeakConservationSystemSolution_const_of_uniformGrid2D`:
  2D uniform-grid constant-state realization witness for arbitrary component count `N`.

## References

* C. Shi and C.-W. Shu, *On local conservation of numerical methods for conservation laws*,
  Computers & Fluids **169** (2018), 3–9, `doi:10.1016/j.compfluid.2017.06.018`.
* P. D. Lax and B. Wendroff, *Systems of conservation laws*, Comm. Pure Appl. Math. **13** (1960),
  217–237, `doi:10.1002/cpa.3160130205`.
* R. Eymard, T. Gallouët, and R. Herbin, *Finite volume methods*, in *Handbook of Numerical
  Analysis*, Vol. VII, Elsevier (2000), 713–1018, `doi:10.1016/s1570-8659(00)07005-8`.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press
  (2002), `doi:10.1017/cbo9780511791253`.

## Tags

conservation law, finite volume, Lax-Wendroff, hyperbolic system, polytopal mesh, weak solution
-/

public section

open MeasureTheory Set Filter Topology
open PaperLib.NumericalAnalysis.FiniteVolume

namespace NumericalAnalysis.FiniteVolume

section SystemLaxWendroff

variable {N d : ℕ}

private lemma abs_apply_le_of_norm_le {v : Fin N → ℝ} {M : ℝ} (hv : ‖v‖ ≤ M) (q : Fin N) :
    |v q| ≤ M :=
  ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v q)).trans hv

private lemma sys_integrable_time_dom {M_u : ℝ} {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Integrable (fun p : ℝ × (Fin d → ℝ) ↦ M_u * |deriv (fun s ↦ φ s p.2) p.1|)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
  (((continuous_abs.comp (testFun_continuous_deriv_time hφ)).integrable_of_hasCompactSupport
    (testFun_hasCompactSupport_deriv_time hφ hφ_supp).norm).const_mul M_u).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)

private lemma sys_integrable_space_dom {M_f : ℝ} {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Integrable (fun p : ℝ × (Fin d → ℝ) ↦
        ∑ i : Fin d, M_f * |fderiv ℝ (φ p.1) p.2 (Pi.single i 1)|)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
  (integrable_finsetSum _ fun i _ ↦
    ((continuous_abs.comp (testFun_continuous_fderiv_space hφ i)).integrable_of_hasCompactSupport
      (testFun_hasCompactSupport_fderiv_space hφ hφ_supp i).norm).const_mul M_f).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)

private lemma sys_abs_space_flux_term_le
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (r : Fin N) {M_u M_f : ℝ}
    (hf_bdd : ∀ v, ‖v‖ ≤ M_u → ∀ (i : Fin d) (q : Fin N), |f v i q| ≤ M_f)
    {v : Fin N → ℝ} (hv : ‖v‖ ≤ M_u) {φ : ℝ → (Fin d → ℝ) → ℝ} (t : ℝ) (x : Fin d → ℝ) :
    |∑ i : Fin d, f v i r * fderiv ℝ (φ t) x (Pi.single i 1)| ≤
      ∑ i : Fin d, M_f * |fderiv ℝ (φ t) x (Pi.single i 1)| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_bdd v hv i r) (abs_nonneg _))

private lemma sys_weak_residual_approx_split
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (hf_cont : Continuous f) (r : Fin N)
    {dt M_u M_f : ℝ} (hf_bdd : ∀ v, ‖v‖ ≤ M_u → ∀ (i : Fin d) (q : Fin N), |f v i q| ≤ M_f)
    {u_h : ℕ → (Fin d → ℝ) → Fin N → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, ‖u_h n x‖ ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (piecewiseTimeApproxVec dt u_h t x r * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (piecewiseTimeApproxVec dt u_h t x) i r *
            fderiv ℝ (φ t) x (Pi.single i 1)) =
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        piecewiseTimeApproxVec dt u_h t x r * deriv (fun s ↦ φ s x) t) +
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        ∑ i : Fin d, f (piecewiseTimeApproxVec dt u_h t x) i r *
          fderiv ℝ (φ t) x (Pi.single i 1)) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  have hvec_meas : AEStronglyMeasurable
      (fun p : ℝ × (Fin d → ℝ) ↦ piecewiseTimeApproxVec dt u_h p.1 p.2) μ_prod :=
    aestronglyMeasurable_piecewiseTimeApproxVec (dt := dt) hu_h_meas
  have hint_dt : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
      piecewiseTimeApproxVec dt u_h p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1) μ_prod :=
    (sys_integrable_time_dom (M_u := M_u) hφ hφ_supp).mono'
      (((continuous_apply r).comp_aestronglyMeasurable hvec_meas).mul
        (testFun_continuous_deriv_time hφ).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (abs_apply_le_of_norm_le (hu_h_bdd _ p.2) r) (abs_nonneg _))
  have hint_dx : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
      ∑ i : Fin d, f (piecewiseTimeApproxVec dt u_h p.1 p.2) i r *
        fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) μ_prod :=
    (sys_integrable_space_dom (M_f := M_f) hφ hφ_supp).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (((continuous_apply r).comp ((continuous_apply i).comp hf_cont)).comp_aestronglyMeasurable
          hvec_meas).mul (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        exact sys_abs_space_flux_term_le r hf_bdd (hu_h_bdd _ p.2) p.1 p.2)
  have hsum : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
      piecewiseTimeApproxVec dt u_h p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1 +
        ∑ i : Fin d, f (piecewiseTimeApproxVec dt u_h p.1 p.2) i r *
          fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) μ_prod := hint_dt.add hint_dx
  rw [← integral_prod _ hsum, integral_add hint_dt hint_dx,
    integral_prod _ hint_dt, integral_prod _ hint_dx]

private lemma sys_tendsto_weak_residual_approx
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (hf_cont : Continuous f) (r : Fin N)
    {Δt : ℕ → ℝ} {M_u M_f : ℝ}
    (hf_bdd : ∀ v, ‖v‖ ≤ M_u → ∀ (i : Fin d) (q : Fin N), |f v i q| ≤ M_f)
    {u_h : ℕ → ℕ → (Fin d → ℝ) → Fin N → ℝ}
    (hu_h_meas : ∀ m n, AEStronglyMeasurable (u_h m n) volume)
    (hu_h_bdd : ∀ m n x, ‖u_h m n x‖ ≤ M_u)
    {u₀ : (Fin d → ℝ) → Fin N → ℝ} {u : ℝ → (Fin d → ℝ) → Fin N → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu₀_tendsto : ∀ᵐ x : Fin d → ℝ ∂volume,
      Tendsto (fun m ↦ u_h m 0 x) atTop (nhds (u₀ x)))
    (hu_tendsto : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      Tendsto (fun m ↦ piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2) atTop (nhds (u p.1 p.2)))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      ‖u p.1 p.2‖ ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun m ↦ (∫ x : Fin d → ℝ, u_h m 0 x r * φ 0 x) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          (piecewiseTimeApproxVec (Δt m) (u_h m) t x r * deriv (fun s ↦ φ s x) t +
            ∑ i : Fin d, f (piecewiseTimeApproxVec (Δt m) (u_h m) t x) i r *
              fderiv ℝ (φ t) x (Pi.single i 1))) atTop
      (nhds ((∫ x : Fin d → ℝ, u₀ x r * φ 0 x) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          (u t x r * deriv (fun s ↦ φ s x) t +
            ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)))) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  -- Step 1: Convergence of the initial-data pairing by dominated convergence.
  have hinit_lim : Tendsto (fun m ↦ ∫ x : Fin d → ℝ, u_h m 0 x r * φ 0 x) atTop
      (nhds (∫ x : Fin d → ℝ, u₀ x r * φ 0 x)) := by
    have hφ0_cont : Continuous (φ 0) := (testFun_slice_contDiff hφ 0).continuous
    have hφ0_supp : HasCompactSupport (φ 0) := testFun_slice_hasCompactSupport hφ_supp 0
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M_u * |φ 0 x|)
      (fun m ↦ ((continuous_apply r).comp_aestronglyMeasurable
        (hu_h_meas m 0)).mul hφ0_cont.aestronglyMeasurable)
      (((continuous_abs.comp hφ0_cont).integrable_of_hasCompactSupport
        hφ0_supp.norm).const_mul M_u)
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (abs_apply_le_of_norm_le (hu_h_bdd m 0 x) r) (abs_nonneg _)) ?_
    filter_upwards [hu₀_tendsto] with x hx
    exact ((continuous_apply r).continuousAt.tendsto.comp hx).mul tendsto_const_nhds
  -- Step 2: Convergence of the space-time pairing by dominated convergence + Fubini.
  have hst_lim : Tendsto (fun m ↦ ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (piecewiseTimeApproxVec (Δt m) (u_h m) t x r * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (piecewiseTimeApproxVec (Δt m) (u_h m) t x) i r *
            fderiv ℝ (φ t) x (Pi.single i 1))) atTop
      (nhds (∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (u t x r * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)))) := by
    let bound : ℝ × (Fin d → ℝ) → ℝ := fun p ↦
      M_u * |deriv (fun s ↦ φ s p.2) p.1| +
        ∑ i : Fin d, M_f * |fderiv ℝ (φ p.1) p.2 (Pi.single i 1)|
    have hbound_int : Integrable bound μ_prod :=
      (sys_integrable_time_dom (M_u := M_u) hφ hφ_supp).add
        (sys_integrable_space_dom (M_f := M_f) hφ hφ_supp)
    have hF_meas : ∀ m, AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦
          piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2) i r *
              fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) μ_prod := fun m ↦ by
      have hvec_m := aestronglyMeasurable_piecewiseTimeApproxVec (dt := Δt m) (hu_h_meas m)
      exact (((continuous_apply r).comp_aestronglyMeasurable hvec_m).mul
        (testFun_continuous_deriv_time hφ).aestronglyMeasurable).add
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (((continuous_apply r).comp ((continuous_apply i).comp hf_cont)).comp_aestronglyMeasurable
            hvec_m).mul (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable)
    have hpt_bd : ∀ (p : ℝ × (Fin d → ℝ)) (v : Fin N → ℝ), ‖v‖ ≤ M_u →
        ‖v r * deriv (fun s ↦ φ s p.2) p.1 +
          ∑ i : Fin d, f v i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)‖ ≤ bound p :=
      fun p v hv ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans
          (add_le_add ?_ (sys_abs_space_flux_term_le r hf_bdd hv p.1 p.2))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_apply_le_of_norm_le hv r) (abs_nonneg _)
    have hF_bd : ∀ m, ∀ᵐ p : ℝ × (Fin d → ℝ) ∂μ_prod,
        ‖piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1 +
          ∑ i : Fin d, f (piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2) i r *
            fderiv ℝ (φ p.1) p.2 (Pi.single i 1)‖ ≤ bound p :=
      fun m ↦ Eventually.of_forall fun p ↦ hpt_bd p _ (hu_h_bdd m _ p.2)
    have hU_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
          u p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (u p.1 p.2) i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) μ_prod :=
      hbound_int.mono'
        ((((continuous_apply r).comp_aestronglyMeasurable hu_meas).mul
          (testFun_continuous_deriv_time hφ).aestronglyMeasurable).add
          (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
            (((continuous_apply r).comp
              ((continuous_apply i).comp hf_cont)).comp_aestronglyMeasurable hu_meas).mul
                (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable))
        (hu_bdd.mono fun p hp ↦ hpt_bd p (u p.1 p.2) hp)
    have hprod_lim : Tendsto (fun m ↦ ∫ p : ℝ × (Fin d → ℝ),
          (piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2) i r *
              fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) ∂μ_prod) atTop
        (nhds (∫ p : ℝ × (Fin d → ℝ),
          (u p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (u p.1 p.2) i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) ∂μ_prod)) := by
      refine tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd ?_
      filter_upwards [hu_tendsto] with p hp
      have hcont : Continuous (fun v : Fin N → ℝ ↦
          v r * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f v i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) :=
        ((continuous_apply r).mul continuous_const).add <|
          continuous_finsetSum _ fun i _ ↦
            ((continuous_apply r).comp ((continuous_apply i).comp hf_cont)).mul continuous_const
      exact hcont.continuousAt.tendsto.comp hp
    have hrew_m : ∀ m, ∫ p : ℝ × (Fin d → ℝ),
          (piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2) i r *
              fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) ∂μ_prod =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          (piecewiseTimeApproxVec (Δt m) (u_h m) t x r * deriv (fun s ↦ φ s x) t +
            ∑ i : Fin d, f (piecewiseTimeApproxVec (Δt m) (u_h m) t x) i r *
              fderiv ℝ (φ t) x (Pi.single i 1)) := fun m ↦
      integral_prod _ (hbound_int.mono' (hF_meas m) (hF_bd m))
    have hrew_u : ∫ p : ℝ × (Fin d → ℝ),
          (u p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (u p.1 p.2) i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) ∂μ_prod =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          (u t x r * deriv (fun s ↦ φ s x) t +
            ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) :=
      integral_prod _ hU_int
    simpa only [hrew_m, hrew_u] using hprod_lim
  exact hinit_lim.add hst_lim

private lemma sys_tendsto_l1_comp_zero
    {Δt : ℕ → ℝ} {M_u : ℝ} (q : Fin N)
    {u_h : ℕ → ℕ → (Fin d → ℝ) → Fin N → ℝ}
    (hu_h_meas : ∀ m n, AEStronglyMeasurable (u_h m n) volume)
    (hu_h_bdd : ∀ m n x, ‖u_h m n x‖ ≤ M_u)
    {u : ℝ → (Fin d → ℝ) → Fin N → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_tendsto : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      Tendsto (fun m ↦ piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2) atTop (nhds (u p.1 p.2)))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      ‖u p.1 p.2‖ ≤ M_u)
    {B_TX : Set (ℝ × (Fin d → ℝ))}
    (hBTX_fin : ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) B_TX ≠ ⊤) :
    Tendsto (fun m ↦ ∫ p in B_TX,
        |piecewiseTimeApprox (Δt m) (fun n y ↦ u_h m n y q) p.1 p.2 - u p.1 p.2 q|
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume)) atTop (nhds 0) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  have huq_meas : AEStronglyMeasurable (Function.uncurry fun t x ↦ u t x q) μ_prod :=
    (continuous_apply q).comp_aestronglyMeasurable hu_meas
  have h0 : (∫ _ in B_TX, (0 : ℝ) ∂μ_prod) = 0 := by simp
  refine (tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M_u)
    (fun m ↦ (((aestronglyMeasurable_piecewiseTimeApprox (dt := Δt m)
      (fun n ↦ (continuous_apply q).comp_aestronglyMeasurable (hu_h_meas m n))).sub
      huq_meas).norm.congr (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)).restrict)
    (integrableOn_const hBTX_fin)
    (fun m ↦ (ae_restrict_of_ae hu_bdd).mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans ?_
      change |piecewiseTimeApprox (Δt m) (fun n y ↦ u_h m n y q) p.1 p.2| + |u p.1 p.2 q| ≤ 2 * M_u
      rw [piecewiseTimeApprox_def]
      linarith [abs_apply_le_of_norm_le (hu_h_bdd m (Nat.floor (p.1 / Δt m)) p.2) q,
        abs_apply_le_of_norm_le hp q]) ?_).trans (by rw [h0])
  filter_upwards [ae_restrict_of_ae hu_tendsto] with p hp
  have hpq : Tendsto (fun m ↦ piecewiseTimeApprox (Δt m) (fun n y ↦ u_h m n y q) p.1 p.2)
      atTop (nhds (u p.1 p.2 q)) := by
    have h1 := (continuous_apply q).continuousAt.tendsto.comp hp
    simpa [Function.comp_def, piecewiseTimeApproxVec_apply] using h1
  have hsub := hpq.sub (tendsto_const_nhds (x := u p.1 p.2 q))
  rw [sub_self] at hsub
  have habs := continuous_abs.continuousAt.tendsto.comp hsub
  rw [abs_zero] at habs
  exact habs

private lemma sys_discrete_conservation_identity
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {E : K → Type*} [∀ κ, Fintype (E κ)]
    {dt : ℝ} (r : Fin N) {u_h : ℕ → (Fin d → ℝ) → Fin N → ℝ}
    {g : ℕ → (κ : K) → E κ → Fin N → ℝ}
    (hcons_update : ∀ n κ,
      cellAvgVec (cell κ) (u_h (n + 1)) =
        cellAvgVec (cell κ) (u_h n) - (dt / volume.real (cell κ)) • ∑ e : E κ, g n κ e)
    {N_act : ℕ} {S_κ : Finset K} {φBar : ℕ → K → ℝ}
    (hφBar_top : ∀ κ, φBar (N_act + 1) κ = 0)
    (hφBar_N : ∀ κ, φBar N_act κ = 0) :
    -(∑ κ ∈ S_κ, volume.real (cell κ) * cellAvgVec (cell κ) (u_h 0) r * φBar 0 κ) +
      (-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
        volume.real (cell κ) * cellAvgVec (cell κ) (u_h (n + 1)) r *
          (φBar (n + 1) κ - φBar n κ))) +
      (∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e r * φBar n κ) = 0 := by
  let uBar : ℕ → K → ℝ := fun n κ ↦ cellAvgVec (cell κ) (u_h n) r
  let T_flux : ℝ := ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e r * φBar n κ
  have hupdate_r : ∀ n κ, uBar (n + 1) κ =
      uBar n κ - (dt / volume.real (cell κ)) * ∑ e : E κ, g n κ e r := fun n κ ↦ by
    have h1 := congrFun (hcons_update n κ) r
    simpa [uBar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using h1
  have hsum_step : ∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
      volume.real (cell κ) * (uBar (n + 1) κ - uBar n κ) * φBar n κ + T_flux = 0 := by
    have htop_flux : ∑ κ ∈ S_κ, ∑ e : E κ, g N_act κ e r * φBar N_act κ = 0 := by
      simp [hφBar_N]
    have hflux_ext : T_flux = ∑ n ∈ Finset.range (N_act + 1), dt *
        ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e r * φBar n κ := by
      dsimp only [T_flux]
      rw [Finset.sum_range_succ, htop_flux, mul_zero, add_zero]
    rw [hflux_ext, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun κ _ ↦ ?_
    have hvne := (hcell_pos κ).ne'
    have h1 : volume.real (cell κ) * (uBar (n + 1) κ - uBar n κ) =
        -(dt * ∑ e : E κ, g n κ e r) := by
      rw [hupdate_r n κ]; field_simp; ring
    rw [h1, ← Finset.sum_mul]; ring
  have hibp : ∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
      volume.real (cell κ) * (uBar (n + 1) κ - uBar n κ) * φBar n κ =
      -(∑ κ ∈ S_κ, volume.real (cell κ) * uBar 0 κ * φBar 0 κ) +
      (-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
        volume.real (cell κ) * uBar (n + 1) κ * (φBar (n + 1) κ - φBar n κ))) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (N_act + 1)) (t := S_κ)]
    have hterm : ∀ κ ∈ S_κ,
        ∑ n ∈ Finset.range (N_act + 1),
          volume.real (cell κ) * (uBar (n + 1) κ - uBar n κ) * φBar n κ =
        -(volume.real (cell κ) * uBar 0 κ * φBar 0 κ) -
          ∑ n ∈ Finset.range (N_act + 1),
            volume.real (cell κ) * uBar (n + 1) κ * (φBar (n + 1) κ - φBar n κ) := fun κ _ ↦ by
      have h := sum_temporal_ibp (fun n ↦ volume.real (cell κ) * uBar n κ)
        (fun n ↦ φBar n κ) N_act (hφBar_top κ)
      have hl : ∑ n ∈ Finset.range (N_act + 1),
          (volume.real (cell κ) * uBar (n + 1) κ - volume.real (cell κ) * uBar n κ) * φBar n κ =
        ∑ n ∈ Finset.range (N_act + 1),
          volume.real (cell κ) * (uBar (n + 1) κ - uBar n κ) * φBar n κ :=
        Finset.sum_congr rfl fun n _ ↦ by ring
      rwa [hl] at h
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  linarith

private lemma sys_budget_scale_le {a C x ε k : ℝ} (hk : 0 < k) (hC : 0 < C)
    (ha : a ≤ C) (hx0 : 0 ≤ x) (hx : x ≤ ε / (k * C)) : a * x ≤ ε / k := by
  calc a * x ≤ C * (ε / (k * C)) := mul_le_mul ha hx hx0 hC.le
    _ = ε / k := by have := hC.ne'; have := hk.ne'; field_simp

private lemma sys_weak_residual_budget_close
    {ε M_u M_f M_grad C_diam C_flux R_p h dt δ_d δ_f ε_f C_osc η V_X : ℝ} {N_F : ℕ}
    (hε : 0 < ε) (hMu : 0 ≤ M_u) (hMf : 0 ≤ M_f) (hM_grad : 0 ≤ M_grad)
    (hC_diam : 0 ≤ C_diam) (hC_flux : 0 ≤ C_flux) (hRp : 0 < R_p)
    (hh_pos : 0 < h) (hdt_pos : 0 < dt) (hδd_pos : 0 < δ_d) (hδf_pos : 0 < δ_f)
    (hεf_pos : 0 < ε_f) (hC_osc : 0 ≤ C_osc) (hη_pos : 0 < η) (hVX : 0 ≤ V_X)
    (hεf_eq : ε_f = ε / (18 * ((d : ℝ) * M_grad * (R_p + 1) * V_X + 1)))
    (hδd_eq : δ_d = min (ε / (18 * (3 * M_u * (R_p + 2) * V_X + 1)))
      (ε / (18 * ((d : ℝ) * M_f * (R_p + 1) * V_X + 1))))
    (hη_eq : η = ε / (6 * (((d : ℝ) * M_grad * (2 * M_f / δ_f) +
      (N_F : ℝ) * M_grad * C_diam * C_flux) * C_osc + 1)))
    (hh_lt : h < ε / (18 * (2 * M_u * M_grad * C_diam * V_X + 1)))
    (hdt_lt : dt < ε / (18 * (M_u * M_grad * V_X + 1)))
    {E5 E6 E7 : ℝ}
    (hE5 : E5 ≤ 2 * M_u * M_grad * C_diam * h * V_X + M_u * M_grad * dt * V_X +
      3 * M_u * δ_d * (R_p + 2) * V_X)
    (hE6 : E6 ≤ (d : ℝ) * (M_f * δ_d + M_grad * ε_f) * (R_p + 1) * V_X +
      (d : ℝ) * M_grad * (2 * M_f / δ_f) * (C_osc * η))
    (hE7 : E7 ≤ (N_F : ℝ) * M_grad * C_diam * C_flux * (C_osc * η)) :
    E5 + E6 + E7 ≤ 2 * ε / 3 := by
  have hb_t1 : 2 * M_u * M_grad * C_diam * h * V_X ≤ ε / 18 := by
    have := sys_budget_scale_le (a := 2 * M_u * M_grad * C_diam * V_X)
      (by norm_num) (by positivity) (by linarith) hh_pos.le hh_lt.le
    linarith
  have hb_t2 : M_u * M_grad * dt * V_X ≤ ε / 18 := by
    have := sys_budget_scale_le (a := M_u * M_grad * V_X) (by norm_num) (by positivity)
      (by linarith) hdt_pos.le hdt_lt.le
    linarith
  have hb_t3 : 3 * M_u * δ_d * (R_p + 2) * V_X ≤ ε / 18 := by
    have := sys_budget_scale_le (a := 3 * M_u * (R_p + 2) * V_X) (by norm_num) (by positivity)
      (by linarith) hδd_pos.le (hδd_eq ▸ min_le_left _ _)
    linarith
  have hb_g1 : (d : ℝ) * M_f * δ_d * (R_p + 1) * V_X ≤ ε / 18 := by
    have := sys_budget_scale_le (a := (d : ℝ) * M_f * (R_p + 1) * V_X) (by norm_num) (by positivity)
      (by linarith) hδd_pos.le (hδd_eq ▸ min_le_right _ _)
    linarith
  have hb_g2 : (d : ℝ) * M_grad * ε_f * (R_p + 1) * V_X ≤ ε / 18 := by
    have := sys_budget_scale_le (a := (d : ℝ) * M_grad * (R_p + 1) * V_X)
      (by norm_num) (by positivity) (by linarith) hεf_pos.le hεf_eq.le
    linarith
  have hb_l1 : ((d : ℝ) * M_grad * (2 * M_f / δ_f) +
      (N_F : ℝ) * M_grad * C_diam * C_flux) * (C_osc * η) ≤ ε / 6 := by
    have := sys_budget_scale_le (a := ((d : ℝ) * M_grad * (2 * M_f / δ_f) +
      (N_F : ℝ) * M_grad * C_diam * C_flux) * C_osc)
      (by norm_num) (by positivity) (by linarith) hη_pos.le hη_eq.le
    linarith
  linarith

private lemma sys_single_mesh_weak_residual_bound
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (hf_cont : Continuous f) (r : Fin N)
    {h dt : ℝ} (hh_pos : 0 < h) (hdt_pos : 0 < dt) (hh_le_1 : h ≤ 1) (hdt_lt_1 : dt < 1)
    {K : Type*} [DecidableEq K] {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_cover : ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell κ)
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤) (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {E : K → Type*} [∀ κ, Fintype (E κ)]
    {faceInt : ∀ (κ : K), E κ → ((Fin d → ℝ) → ℝ) → ℝ}
    {ν : ∀ (κ : K), E κ → (Fin d → ℝ)}
    (hGG : ∀ κ, HasCellGaussGreen (cell κ) (faceInt κ) (ν κ))
    (hfaceInt_one_nonneg : ∀ κ e, 0 ≤ faceInt κ e (fun _ ↦ 1))
    (hfaceInt_lin : ∀ κ e (a b : ℝ) (ψ₁ ψ₂ : (Fin d → ℝ) → ℝ),
      Continuous ψ₁ → Continuous ψ₂ →
      faceInt κ e (fun x ↦ a * ψ₁ x + b * ψ₂ x) = a * faceInt κ e ψ₁ + b * faceInt κ e ψ₂)
    (hfaceInt_bound : ∀ κ e (ψ : (Fin d → ℝ) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x ∈ cell κ, |ψ x| ≤ M) → |faceInt κ e ψ| ≤ M * faceInt κ e (fun _ ↦ 1))
    {swap : (Σ κ : K, E κ) → (Σ κ : K, E κ)} (hswap_inv : ∀ z, swap (swap z) = z)
    (hswap_faceInt : ∀ z ψ, faceInt (swap z).1 (swap z).2 ψ = faceInt z.1 z.2 ψ)
    {C_diam C_vol C_flux M_u M_f M_grad R_p δ_d δ_f ε_f η : ℝ} {N_F M_ov : ℕ}
    (hC_diam : 0 ≤ C_diam) (hC_vol : 0 < C_vol) (hC_flux : 0 ≤ C_flux)
    (hMu : 0 ≤ M_u) (hMf : 0 ≤ M_f) (hM_grad : 0 ≤ M_grad)
    (hRp : 0 < R_p) (hδd_pos : 0 < δ_d) (hδf_pos : 0 < δ_f) (hεf_pos : 0 < ε_f)
    (hCh_lt : C_diam * h < 1 / 4)
    (hf_bdd : ∀ v, ‖v‖ ≤ M_u → ∀ (i : Fin d) (q : Fin N), |f v i q| ≤ M_f)
    (hf_uc : ∀ v₁ v₂, ‖v₁‖ ≤ M_u → ‖v₂‖ ≤ M_u → ‖v₁ - v₂‖ < δ_f →
      ∀ (i : Fin d) (q : Fin N), |f v₁ i q - f v₂ i q| ≤ ε_f)
    (hcell_diam : ∀ κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ, ‖x - y‖ ≤ C_diam * h)
    (hcell_vol_lb : ∀ κ, C_vol * h ^ d ≤ volume.real (cell κ))
    (hfacet_card : ∀ κ, Fintype.card (E κ) ≤ N_F)
    (hswap_near : ∀ z : Σ κ : K, E κ,
      ∀ x ∈ cell z.1, ∀ y ∈ cell (swap z).1, ‖x - y‖ ≤ 2 * C_diam * h)
    (hcell_local_fin : ∀ R : ℝ,
      ∃ S : Finset K, ∀ κ, ((cell κ) ∩ Metric.closedBall 0 R).Nonempty → κ ∈ S)
    {hneigh : K → Finset K}
    (hneigh_self : ∀ κ, κ ∈ hneigh κ) (hneigh_card : ∀ κ, (hneigh κ).card ≤ M_ov)
    (hneigh_ov : ∀ κ' (S : Finset K), (S.filter (fun κ ↦ κ' ∈ hneigh κ)).card ≤ M_ov)
    (hneigh_near : ∀ κ, ∀ κ' ∈ hneigh κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ', ‖x - y‖ ≤ C_diam * h)
    {u_h : ℕ → (Fin d → ℝ) → Fin N → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, ‖u_h n x‖ ≤ M_u)
    {g : ℕ → (κ : K) → E κ → Fin N → ℝ}
    (hcons_update : ∀ n κ, cellAvgVec (cell κ) (u_h (n + 1)) =
      cellAvgVec (cell κ) (u_h n) - (dt / volume.real (cell κ)) • ∑ e : E κ, g n κ e)
    (hg_anti : ∀ n (z : Σ κ : K, E κ), g n z.1 z.2 + g n (swap z).1 (swap z).2 = 0)
    (hg_l1 : ∀ n κ (e : E κ),
      ‖g n κ e - fun q : Fin N ↦ faceInt κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvgVec (cell κ) (u_h n)) i q * ν κ e i)‖ ≤
        C_flux * h ^ (d - 1) * (h ^ d)⁻¹ *
          ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖)
    {u : ℝ → (Fin d → ℝ) → Fin N → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      ‖u p.1 p.2‖ ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (hφ_supp : HasCompactSupport (Function.uncurry φ))
    (hφ_zero : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0)
    (hφ_grad_bd : ∀ t x, ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ ≤ M_grad)
    (hφ_lip_x : ∀ t x y, |φ t x - φ t y| ≤ M_grad * ‖x - y‖)
    (hdt_osc : ∀ s t x y, max |s - t| ‖x - y‖ ≤ max dt (C_diam * h) →
      |deriv (fun τ ↦ φ τ x) s - deriv (fun τ ↦ φ τ y) t| ≤ δ_d)
    (hgrad_osc : ∀ s t x, |s - t| ≤ dt → ∀ i : Fin d,
      |fderiv ℝ (φ s) x (Pi.single i 1) - fderiv ℝ (φ t) x (Pi.single i 1)| ≤ δ_d)
    (hL1 : ∀ q : Fin N, ∫ p in Set.Icc (0 : ℝ) (R_p + 1) ×ˢ
        Metric.closedBall (0 : Fin d → ℝ) (R_p + 1 + 1),
      |piecewiseTimeApprox dt (fun n y ↦ u_h n y q) p.1 p.2 - u p.1 p.2 q|
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤ η)
    (hosc : ∀ q : Fin N, ∀ z : Fin d → ℝ, ‖z‖ ≤ C_diam * h →
      ∫ p in Set.Icc (0 : ℝ) (R_p + 1) ×ˢ Metric.closedBall (0 : Fin d → ℝ) (R_p + 1),
        |u p.1 (p.2 + z) q - u p.1 p.2 q|
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤ η) :
    let V_X : ℝ := volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1))
    let C_osc : ℝ := (M_ov : ℝ) + ((M_ov : ℝ) + 1) * (2 * C_diam) ^ d / C_vol
    |(∫ x : Fin d → ℝ, u_h 0 x r * φ 0 x) +
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (piecewiseTimeApproxVec dt u_h t x r * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (piecewiseTimeApproxVec dt u_h t x) i r *
            fderiv ℝ (φ t) x (Pi.single i 1))| ≤
      (2 * M_u * M_grad * C_diam * h * V_X + M_u * M_grad * dt * V_X +
        3 * M_u * δ_d * (R_p + 2) * V_X) +
      ((d : ℝ) * (M_f * δ_d + M_grad * ε_f) * (R_p + 1) * V_X +
        (d : ℝ) * M_grad * (2 * M_f / δ_f) * ((N : ℝ) * C_osc * η)) +
      (N_F : ℝ) * M_grad * C_diam * C_flux * ((N : ℝ) * C_osc * η) := by
  intro V_X C_osc
  -- Step 1: Select active time steps and finite active cells, and record discrete conservation.
  let N_act : ℕ := Nat.ceil (R_p / dt)
  have hN_ge : R_p ≤ (N_act : ℝ) * dt := (div_le_iff₀ hdt_pos).mp (Nat.le_ceil _)
  have hN_le : (N_act : ℝ) * dt ≤ R_p + 1 := by
    have hmul : (N_act : ℝ) * dt < R_p + dt := by
      have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := R_p / dt) (by positivity)) hdt_pos
      rwa [add_mul, div_mul_cancel₀ _ hdt_pos.ne', one_mul] at this
    linarith
  obtain ⟨S_κ, hSκ_cover, hSκ_in, hSκ_neigh, hφ_zero_off_Sκ, hφ_zero_off_swap⟩ :=
    active_cells_of_local_fin hcell_pos hCh_lt hcell_diam hswap_near hcell_local_fin
      hneigh_near hφ_zero
  let φBar : ℕ → K → ℝ := fun n κ ↦ cellAvg (cell κ) (φ ((n : ℝ) * dt))
  have hφBar_top : ∀ κ, φBar (N_act + 1) κ = 0 := fun κ ↦ by
    have hz : φ (((N_act + 1 : ℕ) : ℝ) * dt) = fun _ ↦ 0 := funext fun x ↦ hφ_zero _ x <|
      le_trans (by
        have : (N_act : ℝ) * dt ≤ ((N_act + 1 : ℕ) : ℝ) * dt :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N_act) hdt_pos.le
        linarith [le_abs_self (((N_act + 1 : ℕ) : ℝ) * dt)]) (le_max_left _ _)
    dsimp only [φBar]; rw [hz, cellAvg_zero]
  have hφBar_N : ∀ κ, φBar N_act κ = 0 := fun κ ↦ by
    have hz : φ ((N_act : ℝ) * dt) = fun _ ↦ 0 := funext fun x ↦ hφ_zero _ x <|
      le_trans (le_trans hN_ge (le_abs_self ((N_act : ℝ) * dt))) (le_max_left _ _)
    dsimp only [φBar]; rw [hz, cellAvg_zero]
  have hdisc_zero := sys_discrete_conservation_identity hcell_pos r
    hcons_update (S_κ := S_κ) hφBar_top hφBar_N
  -- Step 2: Aggregate scalar L¹ cell-oscillation bounds over all N components.
  have hL1_osc_q : ∀ q : Fin N,
      ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
        ∫ x in cell κ', |u_h n x q - cellAvg (cell κ) (fun y ↦ u_h n y q)| ≤ C_osc * η := by
    intro q
    have huq_meas : AEStronglyMeasurable (Function.uncurry fun t x ↦ u t x q)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      (continuous_apply q).comp_aestronglyMeasurable hu_meas
    exact cell_l1_oscillation_bound hcell_meas hcell_disj hcell_fin hcell_pos hh_pos hdt_pos
      hC_diam hC_vol hcell_vol_lb hneigh_card hneigh_ov hneigh_near
      (fun n ↦ (continuous_apply q).comp_aestronglyMeasurable (hu_h_meas n))
      (fun n x ↦ abs_apply_le_of_norm_le (hu_h_bdd n x) q)
      huq_meas
      (hu_bdd.mono fun p hp ↦ abs_apply_le_of_norm_le hp q)
      hN_le hSκ_in hSκ_neigh (hL1 q) (hosc q)
  have hL1_osc : ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
      ∫ x in cell κ', ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖ ≤ (N : ℝ) * C_osc * η := by
    calc ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
            ∫ x in cell κ', ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖
        ≤ ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ, ∑ q : Fin N,
            ∫ x in cell κ', |u_h n x q - cellAvg (cell κ) (fun y ↦ u_h n y q)| := by
          refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun κ' _ ↦
              setIntegral_norm_sub_cellAvgVec_le (hcell_meas κ') (hcell_fin κ) (hcell_fin κ')
                (hu_h_meas n) (hu_h_bdd n))
            hdt_pos.le
      _ = ∑ q : Fin N, ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
            ∫ x in cell κ', |u_h n x q - cellAvg (cell κ) (fun y ↦ u_h n y q)| := by
          simp_rw [Finset.sum_comm (s := hneigh _), Finset.sum_comm (s := S_κ), Finset.mul_sum,
            Finset.sum_comm (s := Finset.range N_act)]
      _ ≤ ∑ _q : Fin N, (C_osc * η) := Finset.sum_le_sum fun q _ ↦ hL1_osc_q q
      _ = (N : ℝ) * C_osc * η := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hL1_diag : ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
      ∫ x in cell κ, ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖ ≤ (N : ℝ) * C_osc * η :=
    le_trans (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun κ _ ↦ Finset.single_le_sum
        (f := fun κ' ↦ ∫ x in cell κ', ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖)
        (fun κ' _ ↦ setIntegral_nonneg (hcell_meas κ') fun _ _ ↦ norm_nonneg _)
        (hneigh_self κ)) hdt_pos.le) hL1_osc
  -- Step 3: Bound the temporal, spatial-divergence, and Gauss–Green numerical-flux errors.
  have hE7 := (system_flux_gauss_green_error hcell_meas hcell_fin hcell_pos hGG hfaceInt_one_nonneg
    hfaceInt_lin hfaceInt_bound hswap_inv hswap_faceInt hh_pos hdt_pos hh_le_1 hC_diam hC_flux
    hM_grad hcell_diam hfacet_card hswap_near r hg_anti hg_l1
    hφ hφ_supp hφ_lip_x hφ_zero_off_Sκ hφ_zero_off_swap).trans
      (mul_le_mul_of_nonneg_left hL1_osc (by positivity))
  have hE5_raw :=
    temporal_discretization_error hcell_meas hcell_disj hcell_cover hcell_fin hcell_pos
      hh_pos hdt_pos hC_diam hMu hM_grad hδd_pos.le hcell_diam
      (fun n ↦ (continuous_apply r).comp_aestronglyMeasurable (hu_h_meas n))
      (fun n x ↦ abs_apply_le_of_norm_le (hu_h_bdd n x) r)
      hφ hφ_zero hφ_grad_bd hdt_osc hdt_lt_1.le hN_ge hN_le hSκ_cover hSκ_in
  have hE5 : |(-(∑ κ ∈ S_κ, volume.real (cell κ) * cellAvgVec (cell κ) (u_h 0) r * φBar 0 κ) +
        -(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
          volume.real (cell κ) * cellAvgVec (cell κ) (u_h (n + 1)) r *
            (φBar (n + 1) κ - φBar n κ))) -
      (-(∫ x : Fin d → ℝ, u_h 0 x r * φ 0 x) +
        -(∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          piecewiseTimeApproxVec dt u_h t x r * deriv (fun s ↦ φ s x) t))| ≤
      2 * M_u * M_grad * C_diam * h * V_X + M_u * M_grad * dt * V_X +
        3 * M_u * δ_d * (R_p + 2) * V_X := by
    have hc : ∀ n κ, cellAvg (cell κ) (fun x ↦ u_h n x r) = cellAvgVec (cell κ) (u_h n) r :=
      fun n κ ↦ (cellAvgVec_apply_of_bdd (hcell_fin κ) (hu_h_meas n) (hu_h_bdd n) r).symm
    have hp : ∀ t x, piecewiseTimeApprox dt (fun n y ↦ u_h n y r) t x =
        piecewiseTimeApproxVec dt u_h t x r := fun t x ↦
      (piecewiseTimeApproxVec_apply dt u_h t x r).symm
    simpa only [hc, hp] using hE5_raw
  have hE6 := (system_spatial_divergence_error hcell_meas hcell_disj hcell_cover hcell_fin hcell_pos
    r hdt_pos hMf hM_grad hδd_pos.le hδf_pos hεf_pos.le hf_bdd hf_uc hf_cont hu_h_meas hu_h_bdd
    hφ hφ_zero hφ_grad_bd hgrad_osc hN_ge hN_le hSκ_cover hSκ_in).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL1_diag (by positivity)))
  -- Step 4: Split the discrete weak residual using discrete conservation and apply triangle ineq.
  rw [sys_weak_residual_approx_split hf_cont r (dt := dt) hf_bdd hu_h_meas hu_h_bdd hφ hφ_supp]
  have hrew : (∫ x : Fin d → ℝ, u_h 0 x r * φ 0 x) +
      ((∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          piecewiseTimeApproxVec dt u_h t x r * deriv (fun s ↦ φ s x) t) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, ∑ i : Fin d,
          f (piecewiseTimeApproxVec dt u_h t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) =
      ((-(∑ κ ∈ S_κ, volume.real (cell κ) * cellAvgVec (cell κ) (u_h 0) r * φBar 0 κ) +
          (-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
            volume.real (cell κ) * cellAvgVec (cell κ) (u_h (n + 1)) r *
              (φBar (n + 1) κ - φBar n κ)))) -
        (-(∫ x : Fin d → ℝ, u_h 0 x r * φ 0 x) +
          (-(∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
            piecewiseTimeApproxVec dt u_h t x r * deriv (fun s ↦ φ s x) t)))) -
      ((∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (cellAvgVec (cell κ) (u_h n)) i r *
            fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
        (∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, ∑ i : Fin d,
          f (piecewiseTimeApproxVec dt u_h t x) i r * fderiv ℝ (φ t) x (Pi.single i 1))) +
      ((∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e r * φBar n κ) +
        (∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (cellAvgVec (cell κ) (u_h n)) i r *
            fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1))) := by
    linarith [hdisc_zero]
  rw [hrew]
  exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    (add_le_add (add_le_add hE5 hE6) hE7)

/-- **Polytopal Lax–Wendroff Weak Convergence for Systems under $L^1$ Cell-Oscillation Control.**

Let $f : \mathbb{R}^N \to (\mathbb{R}^d \to \mathbb{R}^N)$ be a continuous physical flux, and
consider conservative cell-average approximations $u_h^{(m)}$ taking values in `Fin N → ℝ` on
shape-regular polytopal partitions of $\mathbb{R}^d$ with $h_m \to 0^+$ and $\Delta t_m \to 0^+$.
If the vector numerical facet fluxes $g_{m, e, K}^n \in \mathbb{R}^N$ are anti-symmetric across
paired facets via `swap m` and satisfy
$$\|g_{m, e, K}^n - \int_e (f(\bar{u}_{m, K}^n) \cdot \nu_e)\,dS\| \le
  C_{\mathrm{flux}}\,h_m^{d - 1}\,(h_m^d)^{-1}
    \sum_{K' \in B_K} \int_{K'} \|u_{h, m}^n(x) - \bar{u}_{m, K}^n\|\,dx,$$
while $\|u_{h, m}^n(x)\| \le M_u$, $u_{h, m}^0 \to u_0$ a.e., and
`piecewiseTimeApproxVec (Δt m) (u_h m)` converges a.e. to `u`, then `u` satisfies
`IsWeakConservationSystemSolution f u₀ u`. -/
theorem tendsto_isWeakConservationSystemSolution_of_l1OscillationFlux
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (hf_cont : Continuous f)
    {h Δt : ℕ → ℝ} (hh_pos : ∀ m, 0 < h m) (hdt_pos : ∀ m, 0 < Δt m)
    (hh_lim : Tendsto h atTop (nhds 0)) (hdt_lim : Tendsto Δt atTop (nhds 0))
    {K : ℕ → Type*} [∀ m, DecidableEq (K m)] {cell : ∀ m, K m → Set (Fin d → ℝ)}
    (hcell_meas : ∀ m κ, MeasurableSet (cell m κ))
    (hcell_disj : ∀ m, Pairwise (Function.onFun (AEDisjoint volume) (cell m)))
    (hcell_cover : ∀ m, ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell m κ)
    (hcell_fin : ∀ m κ, volume (cell m κ) ≠ ⊤) (hcell_pos : ∀ m κ, 0 < volume.real (cell m κ))
    {E : ∀ m, K m → Type*} [∀ m κ, Fintype (E m κ)]
    {faceInt : ∀ m (κ : K m), E m κ → ((Fin d → ℝ) → ℝ) → ℝ}
    {ν : ∀ m (κ : K m), E m κ → (Fin d → ℝ)}
    (hGG : ∀ m κ, HasCellGaussGreen (cell m κ) (faceInt m κ) (ν m κ))
    (hfaceInt_one_nonneg : ∀ m κ e, 0 ≤ faceInt m κ e (fun _ ↦ 1))
    (hfaceInt_lin : ∀ m κ e (a b : ℝ) (ψ₁ ψ₂ : (Fin d → ℝ) → ℝ), Continuous ψ₁ → Continuous ψ₂ →
      faceInt m κ e (fun x ↦ a * ψ₁ x + b * ψ₂ x) = a * faceInt m κ e ψ₁ + b * faceInt m κ e ψ₂)
    (hfaceInt_bound : ∀ m κ e (ψ : (Fin d → ℝ) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x ∈ cell m κ, |ψ x| ≤ M) → |faceInt m κ e ψ| ≤ M * faceInt m κ e (fun _ ↦ 1))
    {swap : ∀ m, (Σ κ : K m, E m κ) → (Σ κ : K m, E m κ)} (hswap_inv : ∀ m z, swap m (swap m z) = z)
    (hswap_faceInt : ∀ m z ψ, faceInt m (swap m z).1 (swap m z).2 ψ = faceInt m z.1 z.2 ψ)
    {C_diam C_vol C_flux M_u : ℝ} {N_F M_ov : ℕ}
    (hC_diam : 0 ≤ C_diam) (hC_vol : 0 < C_vol) (hC_flux : 0 ≤ C_flux) (hMu : 0 ≤ M_u)
    (hcell_diam : ∀ m κ, ∀ x ∈ cell m κ, ∀ y ∈ cell m κ, ‖x - y‖ ≤ C_diam * h m)
    (hcell_vol_lb : ∀ m κ, C_vol * (h m) ^ d ≤ volume.real (cell m κ))
    (hfacet_card : ∀ m κ, Fintype.card (E m κ) ≤ N_F)
    (hswap_near : ∀ m (z : Σ κ : K m, E m κ),
      ∀ x ∈ cell m z.1, ∀ y ∈ cell m (swap m z).1, ‖x - y‖ ≤ 2 * C_diam * h m)
    (hcell_local_fin : ∀ m (R : ℝ),
      ∃ S : Finset (K m), ∀ κ, ((cell m κ) ∩ Metric.closedBall 0 R).Nonempty → κ ∈ S)
    {hneigh : ∀ m, K m → Finset (K m)}
    (hneigh_self : ∀ m κ, κ ∈ hneigh m κ) (hneigh_card : ∀ m κ, (hneigh m κ).card ≤ M_ov)
    (hneigh_ov : ∀ m κ' (S : Finset (K m)), (S.filter (fun κ ↦ κ' ∈ hneigh m κ)).card ≤ M_ov)
    (hneigh_near : ∀ m κ, ∀ κ' ∈ hneigh m κ,
      ∀ x ∈ cell m κ, ∀ y ∈ cell m κ', ‖x - y‖ ≤ C_diam * h m)
    {u_h : ℕ → ℕ → (Fin d → ℝ) → Fin N → ℝ}
    (hu_h_meas : ∀ m n, AEStronglyMeasurable (u_h m n) volume)
    (hu_h_bdd : ∀ m n x, ‖u_h m n x‖ ≤ M_u)
    {g : ∀ m, ℕ → (κ : K m) → E m κ → Fin N → ℝ}
    (hcons_update : ∀ m n κ, cellAvgVec (cell m κ) (u_h m (n + 1)) =
      cellAvgVec (cell m κ) (u_h m n) - (Δt m / volume.real (cell m κ)) • ∑ e : E m κ, g m n κ e)
    (hg_anti : ∀ m n (z : Σ κ : K m, E m κ), g m n z.1 z.2 + g m n (swap m z).1 (swap m z).2 = 0)
    (hg_l1 : ∀ m n κ (e : E m κ),
      ‖g m n κ e - fun q : Fin N ↦ faceInt m κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvgVec (cell m κ) (u_h m n)) i q * ν m κ e i)‖ ≤
        C_flux * (h m) ^ (d - 1) * ((h m) ^ d)⁻¹ *
          ∑ κ' ∈ hneigh m κ, ∫ x in cell m κ', ‖u_h m n x - cellAvgVec (cell m κ) (u_h m n)‖)
    {u₀ : (Fin d → ℝ) → Fin N → ℝ} {u : ℝ → (Fin d → ℝ) → Fin N → ℝ}
    (hu₀_tendsto : ∀ᵐ x : Fin d → ℝ ∂volume, Tendsto (fun m ↦ u_h m 0 x) atTop (nhds (u₀ x)))
    (hu_tendsto : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      Tendsto (fun m ↦ piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2) atTop (nhds (u p.1 p.2))) :
    IsWeakConservationSystemSolution f u₀ u := by
  classical
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  have hu₀_meas : AEStronglyMeasurable u₀ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ hu_h_meas m 0) hu₀_tendsto
  have hu₀_bdd : ∀ᵐ x : Fin d → ℝ ∂volume, ‖u₀ x‖ ≤ M_u := by
    filter_upwards [hu₀_tendsto] with x hx using le_of_tendsto
      (continuous_norm.continuousAt.tendsto.comp hx) (Eventually.of_forall fun m ↦ hu_h_bdd m 0 x)
  have hu_meas : AEStronglyMeasurable (Function.uncurry u) μ_prod :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ aestronglyMeasurable_piecewiseTimeApproxVec (dt := Δt m) (hu_h_meas m)) hu_tendsto
  have hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂μ_prod, ‖u p.1 p.2‖ ≤ M_u := by
    filter_upwards [hu_tendsto] with p hp using le_of_tendsto
      (continuous_norm.continuousAt.tendsto.comp hp) (Eventually.of_forall fun m ↦ hu_h_bdd m _ p.2)
  obtain ⟨M_f_raw, hM_f_raw⟩ :=
    (isCompact_closedBall (0 : Fin N → ℝ) M_u).exists_bound_of_continuousOn hf_cont.continuousOn
  set M_f : ℝ := max M_f_raw 0
  have hMf : 0 ≤ M_f := le_max_right _ _
  have hf_bdd : ∀ v, ‖v‖ ≤ M_u → ∀ (i : Fin d) (q : Fin N), |f v i q| ≤ M_f := fun v hv i q ↦ by
    have hv' : v ∈ Metric.closedBall (0 : Fin N → ℝ) M_u := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv
    exact abs_apply_le_of_norm_le
      ((norm_le_pi_norm (f v) i).trans ((hM_f_raw v hv').trans (le_max_left _ _))) q
  have hu₀_loc : LocallyIntegrable u₀ volume :=
    locallyIntegrable_iff.mpr fun K hK ↦
      IntegrableOn.of_bound hK.measure_lt_top hu₀_meas.restrict M_u (ae_restrict_of_ae hu₀_bdd)
  have hu_loc : LocallyIntegrable (Function.uncurry u) μ_prod :=
    locallyIntegrable_iff.mpr fun K hK ↦
      IntegrableOn.of_bound hK.measure_lt_top hu_meas.restrict M_u (ae_restrict_of_ae hu_bdd)
  have hf_loc : LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2)) μ_prod :=
    locallyIntegrable_iff.mpr fun K hK ↦
      IntegrableOn.of_bound hK.measure_lt_top
        (hf_cont.comp_aestronglyMeasurable hu_meas).restrict M_f
        (ae_restrict_of_ae (hu_bdd.mono fun p hp ↦ (pi_norm_le_iff_of_nonneg hMf).mpr fun i ↦
          (pi_norm_le_iff_of_nonneg hMf).mpr fun q ↦ by
            rw [Real.norm_eq_abs]; exact hf_bdd _ hp i q))
  refine isWeakConservationSystemSolution_iff.mpr ⟨hu₀_loc, hu_loc, hf_loc, fun r φ hφ hφ_supp ↦ ?_⟩
  set L_weak : ℝ := (∫ x : Fin d → ℝ, u₀ x r * φ 0 x) +
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
      (u t x r * deriv (fun s ↦ φ s x) t +
        ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1))
  suffices hzero : ∀ ε > 0, |L_weak| ≤ ε by
    by_contra hne
    have hpos : 0 < |L_weak| := abs_pos.mpr hne
    linarith [hzero (|L_weak| / 2) (half_pos hpos)]
  intro ε hε
  -- Step 1: Extract support radius and gradient bounds.
  obtain ⟨R_raw, hR_raw_pos, hR_raw⟩ := hφ_supp.isBounded.exists_pos_norm_lt
  set R_p : ℝ := R_raw + 1
  have hRp_pos : 0 < R_p := by positivity
  have hφ_zero : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0 := fun t x hge ↦
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) (x := (t, x)) fun hmem ↦ by
      have hnorm : ‖(t, x)‖ = max |t| ‖x‖ := by rw [Prod.norm_def, Real.norm_eq_abs]
      linarith [hR_raw (t, x) hmem]
  have hfd_cont : Continuous (fderiv ℝ (Function.uncurry φ)) := hφ.continuous_fderiv one_ne_zero
  have hfd_supp : HasCompactSupport (fderiv ℝ (Function.uncurry φ)) := hφ_supp.fderiv ℝ
  obtain ⟨M_grad_raw, hM_grad_raw⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
  set M_grad : ℝ := max M_grad_raw 0
  have hM_grad : 0 ≤ M_grad := le_max_right _ _
  have hφ_grad_bd : ∀ t x, ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ ≤ M_grad := fun t x ↦
    (hM_grad_raw (t, x)).trans (le_max_left _ _)
  -- Step 2: Set uniform continuity moduli and ε-budget thresholds.
  let L_h : ℕ → ℝ := fun m ↦ (∫ x : Fin d → ℝ, u_h m 0 x r * φ 0 x) +
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
      (piecewiseTimeApproxVec (Δt m) (u_h m) t x r * deriv (fun s ↦ φ s x) t +
        ∑ i : Fin d, f (piecewiseTimeApproxVec (Δt m) (u_h m) t x) i r *
          fderiv ℝ (φ t) x (Pi.single i 1))
  let B_X : Set (Fin d → ℝ) := Metric.closedBall 0 (R_p + 1)
  let B_TX : Set (ℝ × (Fin d → ℝ)) := Set.Icc 0 (R_p + 1) ×ˢ Metric.closedBall 0 (R_p + 1 + 1)
  have hBTX_fin : μ_prod B_TX ≠ ⊤ := by
    rw [show μ_prod B_TX = volume.restrict (Set.Ioi (0 : ℝ)) (Set.Icc 0 (R_p + 1)) *
      volume (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1 + 1)) from Measure.prod_prod _ _]
    exact ENNReal.mul_ne_top
      (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) isCompact_Icc.measure_lt_top))
      (isCompact_closedBall (0 : Fin d → ℝ) (R_p + 1 + 1)).measure_lt_top.ne
  have hvol_BX_nn : 0 ≤ volume.real B_X := ENNReal.toReal_nonneg
  set C_t1 : ℝ := 2 * M_u * M_grad * C_diam * volume.real B_X + 1
  set C_t2 : ℝ := M_u * M_grad * volume.real B_X + 1
  set C_t3 : ℝ := 3 * M_u * (R_p + 2) * volume.real B_X + 1
  set C_g1 : ℝ := (d : ℝ) * M_f * (R_p + 1) * volume.real B_X + 1
  set C_g2 : ℝ := (d : ℝ) * M_grad * (R_p + 1) * volume.real B_X + 1
  set ε_f : ℝ := ε / (18 * C_g2)
  have hεf_pos : 0 < ε_f := by positivity
  obtain ⟨δ_f, hδf_pos, hδf⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Fin N → ℝ) M_u).uniformContinuousOn_of_continuous
      hf_cont.continuousOn)
    ε_f hεf_pos
  have hf_uc : ∀ v₁ v₂, ‖v₁‖ ≤ M_u → ‖v₂‖ ≤ M_u → ‖v₁ - v₂‖ < δ_f →
      ∀ (i : Fin d) (q : Fin N), |f v₁ i q - f v₂ i q| ≤ ε_f := fun v₁ v₂ hv₁ hv₂ hdist i q ↦ by
    have hv₁' : v₁ ∈ Metric.closedBall (0 : Fin N → ℝ) M_u := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv₁
    have hv₂' : v₂ ∈ Metric.closedBall (0 : Fin N → ℝ) M_u := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv₂
    have h1 := hδf v₁ hv₁' v₂ hv₂' (by simpa [dist_eq_norm] using hdist)
    exact abs_apply_le_of_norm_le
      ((norm_le_pi_norm (f v₁ - f v₂) i).trans (by simpa [dist_eq_norm] using h1.le)) q
  set δ_d : ℝ := min (ε / (18 * C_t3)) (ε / (18 * C_g1))
  have hδd_pos : 0 < δ_d := lt_min (by positivity) (by positivity)
  obtain ⟨r_d, hrd_pos, hrd⟩ := Metric.uniformContinuous_iff.mp
    (hfd_supp.uniformContinuous_of_continuous hfd_cont) δ_d hδd_pos
  set C_osc : ℝ := (M_ov : ℝ) + ((M_ov : ℝ) + 1) * (2 * C_diam) ^ d / C_vol
  set C_l1_tot : ℝ := ((d : ℝ) * M_grad * (2 * M_f / δ_f) +
    (N_F : ℝ) * M_grad * C_diam * C_flux) * ((N : ℝ) * C_osc) + 1
  set η : ℝ := ε / (6 * C_l1_tot)
  have hη_pos : 0 < η := by positivity
  -- Step 3: Select m large enough that residual convergence, L¹ error, and mesh sizes meet budget.
  have hev_Lh : ∀ᶠ m in atTop, |L_h m - L_weak| < ε / 3 := by
    have hlim := sys_tendsto_weak_residual_approx hf_cont r hf_bdd hu_h_meas hu_h_bdd hu_meas
      hu₀_tendsto hu_tendsto hu_bdd hφ hφ_supp
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity))] with m hm
    rw [Real.dist_eq] at hm
    exact hm
  have hev_L1 : ∀ᶠ m in atTop, ∀ q : Fin N,
      ∫ p in B_TX, |piecewiseTimeApprox (Δt m) (fun n y ↦ u_h m n y q) p.1 p.2 - u p.1 p.2 q|
        ∂μ_prod ≤ η := by
    refine Filter.eventually_all.mpr fun q ↦ ?_
    have hlim := sys_tendsto_l1_comp_zero q hu_h_meas hu_h_bdd hu_meas hu_tendsto hu_bdd hBTX_fin
    filter_upwards [(tendsto_order.mp hlim).2 η hη_pos] with m hm using hm.le
  have hev_osc : ∀ᶠ m in atTop, ∀ q : Fin N, ∀ z : Fin d → ℝ, ‖z‖ ≤ C_diam * h m →
      ∫ p in Set.Icc (0 : ℝ) (R_p + 1) ×ˢ Metric.closedBall (0 : Fin d → ℝ) (R_p + 1),
        |u p.1 (p.2 + z) q - u p.1 p.2 q| ∂μ_prod ≤ η :=
    Filter.eventually_all.mpr fun q ↦
      tendsto_prod_l1_spatial_osc_zero (u := fun t x ↦ u t x q) (R := R_p + 1) (T := R_p + 1)
        ((continuous_apply q).comp_aestronglyMeasurable hu_meas)
        (hu_bdd.mono fun p hp ↦ abs_apply_le_of_norm_le hp q)
        (by simpa using hh_lim.const_mul C_diam) η hη_pos
  have hev_h : ∀ᶠ m in atTop,
      C_diam * h m < min (min (1 / 4) r_d) (ε / (18 * C_t1)) ∧
        h m < min 1 (ε / (18 * C_t1)) :=
    ((tendsto_order.mp (by simpa using hh_lim.const_mul C_diam)).2 _
      (lt_min (lt_min (by norm_num) hrd_pos) (by positivity))).and
      ((tendsto_order.mp hh_lim).2 _ (lt_min zero_lt_one (by positivity)))
  have hev_dt : ∀ᶠ m in atTop, Δt m < min (min 1 r_d) (ε / (18 * C_t2)) :=
    (tendsto_order.mp hdt_lim).2 _ (lt_min (lt_min zero_lt_one hrd_pos) (by positivity))
  obtain ⟨m, hm_Lh, hm_L1, hm_osc, ⟨hm_Ch, hm_h_min⟩, hm_dt⟩ :=
    (hev_Lh.and (hev_L1.and (hev_osc.and (hev_h.and hev_dt)))).exists
  -- Step 4: Apply the single-mesh residual estimate and close the ε-budget.
  have hm_dt_lt_rd : Δt m < r_d := lt_of_lt_of_le hm_dt ((min_le_left _ _).trans (min_le_right _ _))
  have hm_Ch_lt_rd : C_diam * h m < r_d :=
    lt_of_lt_of_le hm_Ch ((min_le_left _ _).trans (min_le_right _ _))
  have hLh_raw := sys_single_mesh_weak_residual_bound hf_cont r (hh_pos m) (hdt_pos m)
    (lt_of_lt_of_le hm_h_min (min_le_left _ _)).le
    (lt_of_lt_of_le hm_dt ((min_le_left _ _).trans (min_le_left _ _)))
    (hcell_meas m) (hcell_disj m) (hcell_cover m) (hcell_fin m) (hcell_pos m)
    (hGG m) (hfaceInt_one_nonneg m) (hfaceInt_lin m) (hfaceInt_bound m) (hswap_inv m)
    (hswap_faceInt m) hC_diam hC_vol hC_flux hMu hMf hM_grad hRp_pos hδd_pos hδf_pos hεf_pos
    (lt_of_lt_of_le hm_Ch ((min_le_left _ _).trans (min_le_left _ _)))
    hf_bdd hf_uc (hcell_diam m) (hcell_vol_lb m) (hfacet_card m) (hswap_near m)
    (hcell_local_fin m) (hneigh_self m) (hneigh_card m) (hneigh_ov m) (hneigh_near m)
    (hu_h_meas m) (hu_h_bdd m) (hcons_update m) (hg_anti m) (hg_l1 m) hu_meas hu_bdd
    hφ hφ_supp hφ_zero hφ_grad_bd (testFun_lip_x hφ hM_grad hφ_grad_bd)
    (testFun_deriv_time_osc hφ hrd hm_dt_lt_rd hm_Ch_lt_rd)
    (testFun_fderiv_space_osc hφ hrd hm_dt_lt_rd) hm_L1 hm_osc
  have hLh_bd : |L_h m| ≤ 2 * ε / 3 := hLh_raw.trans (sys_weak_residual_budget_close hε hMu hMf
    hM_grad hC_diam hC_flux hRp_pos (hh_pos m) (hdt_pos m) hδd_pos hδf_pos hεf_pos
    (by positivity) hη_pos hvol_BX_nn rfl rfl rfl (lt_of_lt_of_le hm_h_min (min_le_right _ _))
    (lt_of_lt_of_le hm_dt (min_le_right _ _)) le_rfl le_rfl le_rfl)
  calc |L_weak| = |L_h m - (L_h m - L_weak)| := by ring_nf
    _ ≤ |L_h m| + |L_h m - L_weak| := abs_sub _ _
    _ ≤ ε := by linarith

/-- **Shi–Shu (2018) Polytopal Lax–Wendroff Weak Convergence Theorem for Systems.**

Let $f : \mathbb{R}^N \to (\mathbb{R}^d \to \mathbb{R}^N)$ be a continuous physical flux, and
consider a sequence of conservative finite-volume / discontinuous-Galerkin approximations
$u_h^{(m)}$ taking values in `Fin N → ℝ` on shape-regular polytopal meshes with $h_m \to 0^+$ and
$\Delta t_m \to 0^+$:
1. Cells partition $\mathbb{R}^d$ up to null sets, satisfy `HasCellGaussGreen`, have diameter
   $\le C_{\mathrm{diam}} h_m$, volume $\ge C_{\mathrm{vol}} h_m^d$, $\le N_F$ facets, and
   neighborhoods $B_K$ with overlap $\le M_{\mathrm{ov}}$ and diameter $\le C_{\mathrm{diam}} h_m$.
2. Cell averages evolve by $\bar{u}_{m, K}^{n+1} = \bar{u}_{m, K}^n - \frac{\Delta t_m}{|K|}
   \sum_{e \in E_{m, K}} g_{m, e, K}^n$, where $g_{m, e, K}^n \in \mathbb{R}^N$ is consistent on
   constant states $\|c\| \le M_u$, anti-symmetric across `swap m`, and locally Lipschitz:
   $\|g_{m, e, K}^n - \int_e (f(c) \cdot \nu)\,dS\| \le
     C_g h_m^{d-1} \sup_{y \in B_K} \|u_h^n(y) - c\|$.
3. $\|u_{h, m}^n(x)\| \le M_u$,
   $\|u_{h, m}^n(y) - c\| \le C_{\mathrm{inv}} |K'|^{-1} \int_{K'} \|u_{h, m}^n - c\|$ for
   $\|c\| \le M_u$, $u_{h, m}^0 \to u_0$ a.e., and `piecewiseTimeApproxVec (Δt m) (u_h m) → u` a.e.
Then `u` satisfies `IsWeakConservationSystemSolution f u₀ u`. -/
theorem tendsto_isWeakConservationSystemSolution_of_conservativeScheme
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (hf_cont : Continuous f)
    {h Δt : ℕ → ℝ} (hh_pos : ∀ m, 0 < h m) (hdt_pos : ∀ m, 0 < Δt m)
    (hh_lim : Tendsto h atTop (nhds 0)) (hdt_lim : Tendsto Δt atTop (nhds 0))
    {K : ℕ → Type*} [∀ m, DecidableEq (K m)] {cell : ∀ m, K m → Set (Fin d → ℝ)}
    (hcell_meas : ∀ m κ, MeasurableSet (cell m κ))
    (hcell_disj : ∀ m, Pairwise (Function.onFun (AEDisjoint volume) (cell m)))
    (hcell_cover : ∀ m, ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell m κ)
    (hcell_fin : ∀ m κ, volume (cell m κ) ≠ ⊤) (hcell_pos : ∀ m κ, 0 < volume.real (cell m κ))
    {E : ∀ m, K m → Type*} [∀ m κ, Fintype (E m κ)]
    {faceInt : ∀ m (κ : K m), E m κ → ((Fin d → ℝ) → ℝ) → ℝ}
    {ν : ∀ m (κ : K m), E m κ → (Fin d → ℝ)}
    (hGG : ∀ m κ, HasCellGaussGreen (cell m κ) (faceInt m κ) (ν m κ))
    (hfaceInt_one_nonneg : ∀ m κ e, 0 ≤ faceInt m κ e (fun _ ↦ 1))
    (hfaceInt_lin : ∀ m κ e (a b : ℝ) (ψ₁ ψ₂ : (Fin d → ℝ) → ℝ), Continuous ψ₁ → Continuous ψ₂ →
      faceInt m κ e (fun x ↦ a * ψ₁ x + b * ψ₂ x) = a * faceInt m κ e ψ₁ + b * faceInt m κ e ψ₂)
    (hfaceInt_bound : ∀ m κ e (ψ : (Fin d → ℝ) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x ∈ cell m κ, |ψ x| ≤ M) → |faceInt m κ e ψ| ≤ M * faceInt m κ e (fun _ ↦ 1))
    {swap : ∀ m, (Σ κ : K m, E m κ) → (Σ κ : K m, E m κ)} (hswap_inv : ∀ m z, swap m (swap m z) = z)
    (hswap_faceInt : ∀ m z ψ, faceInt m (swap m z).1 (swap m z).2 ψ = faceInt m z.1 z.2 ψ)
    {C_diam C_vol C_g C_inv M_u : ℝ} {N_F M_ov : ℕ}
    (hC_diam : 0 ≤ C_diam) (hC_vol : 0 < C_vol) (hC_g : 0 ≤ C_g) (hC_inv : 0 ≤ C_inv)
    (hMu : 0 ≤ M_u)
    (hcell_diam : ∀ m κ, ∀ x ∈ cell m κ, ∀ y ∈ cell m κ, ‖x - y‖ ≤ C_diam * h m)
    (hcell_vol_lb : ∀ m κ, C_vol * (h m) ^ d ≤ volume.real (cell m κ))
    (hfacet_card : ∀ m κ, Fintype.card (E m κ) ≤ N_F)
    (hswap_near : ∀ m (z : Σ κ : K m, E m κ),
      ∀ x ∈ cell m z.1, ∀ y ∈ cell m (swap m z).1, ‖x - y‖ ≤ 2 * C_diam * h m)
    (hcell_local_fin : ∀ m (R : ℝ),
      ∃ S : Finset (K m), ∀ κ, ((cell m κ) ∩ Metric.closedBall 0 R).Nonempty → κ ∈ S)
    {hneigh : ∀ m, K m → Finset (K m)}
    (hneigh_self : ∀ m κ, κ ∈ hneigh m κ) (hneigh_card : ∀ m κ, (hneigh m κ).card ≤ M_ov)
    (hneigh_ov : ∀ m κ' (S : Finset (K m)), (S.filter (fun κ ↦ κ' ∈ hneigh m κ)).card ≤ M_ov)
    (hneigh_near : ∀ m κ, ∀ κ' ∈ hneigh m κ,
      ∀ x ∈ cell m κ, ∀ y ∈ cell m κ', ‖x - y‖ ≤ C_diam * h m)
    {u_h : ℕ → ℕ → (Fin d → ℝ) → Fin N → ℝ}
    (hu_h_meas : ∀ m n, AEStronglyMeasurable (u_h m n) volume)
    (hu_h_bdd : ∀ m n x, ‖u_h m n x‖ ≤ M_u)
    (hinv : ∀ m n κ' (c : Fin N → ℝ), ‖c‖ ≤ M_u → ∀ y ∈ cell m κ',
      ‖u_h m n y - c‖ ≤
        C_inv * (volume.real (cell m κ'))⁻¹ * ∫ x in cell m κ', ‖u_h m n x - c‖)
    {g : ∀ m, ℕ → (κ : K m) → E m κ → Fin N → ℝ}
    (hcons_update : ∀ m n κ, cellAvgVec (cell m κ) (u_h m (n + 1)) =
      cellAvgVec (cell m κ) (u_h m n) - (Δt m / volume.real (cell m κ)) • ∑ e : E m κ, g m n κ e)
    (hg_anti : ∀ m n (z : Σ κ : K m, E m κ), g m n z.1 z.2 + g m n (swap m z).1 (swap m z).2 = 0)
    (hg_lip : ∀ m n κ (e : E m κ) (c : Fin N → ℝ), ‖c‖ ≤ M_u → ∀ B : ℝ, 0 ≤ B →
      (∀ κ' ∈ hneigh m κ, ∀ y ∈ cell m κ', ‖u_h m n y - c‖ ≤ B) →
      ‖g m n κ e - fun q : Fin N ↦ faceInt m κ e (fun _ ↦
          ∑ i : Fin d, f c i q * ν m κ e i)‖ ≤ C_g * (h m) ^ (d - 1) * B)
    {u₀ : (Fin d → ℝ) → Fin N → ℝ} {u : ℝ → (Fin d → ℝ) → Fin N → ℝ}
    (hu₀_tendsto : ∀ᵐ x : Fin d → ℝ ∂volume, Tendsto (fun m ↦ u_h m 0 x) atTop (nhds (u₀ x)))
    (hu_tendsto : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      Tendsto (fun m ↦ piecewiseTimeApproxVec (Δt m) (u_h m) p.1 p.2) atTop (nhds (u p.1 p.2))) :
    IsWeakConservationSystemSolution f u₀ u := by
  refine tendsto_isWeakConservationSystemSolution_of_l1OscillationFlux hf_cont hh_pos hdt_pos
    hh_lim hdt_lim hcell_meas hcell_disj hcell_cover hcell_fin hcell_pos hGG hfaceInt_one_nonneg
    hfaceInt_lin hfaceInt_bound hswap_inv hswap_faceInt hC_diam hC_vol
    (show 0 ≤ C_g * (C_inv / C_vol) by positivity) hMu hcell_diam hcell_vol_lb hfacet_card
    hswap_near hcell_local_fin hneigh_self hneigh_card hneigh_ov hneigh_near hu_h_meas hu_h_bdd
    hcons_update hg_anti (fun m n κ e ↦ ?_) hu₀_tendsto hu_tendsto
  set c : Fin N → ℝ := cellAvgVec (cell m κ) (u_h m n)
  have hc_bdd : ‖c‖ ≤ M_u := norm_cellAvgVec_le (hcell_meas m κ) (hcell_fin m κ) (hcell_pos m κ)
    (hu_h_meas m n) (hu_h_bdd m n)
  set S : ℝ := ∑ κ' ∈ hneigh m κ, ∫ x in cell m κ', ‖u_h m n x - c‖
  set B : ℝ := C_inv * (C_vol * (h m) ^ d)⁻¹ * S
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun κ' _ ↦ setIntegral_nonneg (hcell_meas m κ') fun _ _ ↦ norm_nonneg _
  have hhm_pos := hh_pos m
  have hB_bd : ∀ κ' ∈ hneigh m κ, ∀ y ∈ cell m κ', ‖u_h m n y - c‖ ≤ B := fun κ' hκ' y hy ↦
    (hinv m n κ' c hc_bdd y hy).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (hcell_vol_lb m κ')) hC_inv)
      (setIntegral_nonneg (hcell_meas m κ') fun _ _ ↦ norm_nonneg _)).trans <|
      mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun κ'' ↦ ∫ x in cell m κ'', ‖u_h m n x - c‖)
        (fun κ'' _ ↦ setIntegral_nonneg (hcell_meas m κ'') fun _ _ ↦ norm_nonneg _) hκ')
        (by positivity)
  calc ‖g m n κ e - fun q : Fin N ↦ faceInt m κ e (fun _ ↦ ∑ i : Fin d, f c i q * ν m κ e i)‖
      ≤ C_g * (h m) ^ (d - 1) * B := hg_lip m n κ e c hc_bdd B (by positivity) hB_bd
    _ = C_g * (C_inv / C_vol) * (h m) ^ (d - 1) * ((h m) ^ d)⁻¹ * S := by
        dsimp only [B]; have := hC_vol.ne'; field_simp

private lemma uniformGrid2D_singleton_overlap (κ' : Fin 2 → ℤ) (S : Finset (Fin 2 → ℤ)) :
    (S.filter (fun κ ↦ κ' ∈ ({κ} : Finset (Fin 2 → ℤ)))).card ≤ 1 :=
  (Finset.card_le_card (t := {κ'}) fun _ hκ ↦ by
    have := (Finset.mem_filter.mp hκ).2
    rw [Finset.mem_singleton] at this ⊢
    exact this.symm).trans (by simp)

private lemma uniformGrid2D_constFlux_sum_zero {h : ℝ} (hh : h ≠ 0) (κ : Fin 2 → ℤ)
    (F : Fin 2 → Fin N → ℝ) :
    (∑ e : Fin 2 × Bool, fun q : Fin N ↦
      parallelepipedFaceInt (uniformCubeEquiv 2 hh) (uniformCubeOrigin h κ) e
        (fun _ ↦ ∑ i : Fin 2,
          F i q * parallelepipedFaceNormal (uniformCubeEquiv 2 hh) e i)) = 0 := by
  ext q
  rw [Finset.sum_apply, Pi.zero_apply]
  exact (hasCellGaussGreen_affineParallelepiped
    (uniformCubeEquiv 2 hh) (uniformCubeOrigin h κ)).sum_faceInt_const_eq_zero (fun i ↦ F i q)

private lemma uniformGrid2D_cell_nonempty {h : ℝ} (hh : 0 < h) (κ : Fin 2 → ℤ) :
    (uniformCubeCell hh.ne' κ).Nonempty := by
  by_contra hne
  have hvol : 0 < volume.real (uniformCubeCell hh.ne' κ) := by
    rw [volume_real_uniformCubeCell hh]; positivity
  rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty] at hvol
  exact lt_irrefl 0 hvol

private lemma uniformCubeCell_eq_image {d : ℕ} {r : ℝ} (hr : 0 < r) (κ : Fin d → ℤ) :
    uniformCubeCell hr.ne' κ =
      (fun u ↦ uniformCubeOrigin r κ + uniformCubeEquiv d hr.ne' u) '' Icc 0 1 := by
  ext x; rw [mem_uniformCubeCell_iff hr]; constructor
  · intro hx
    refine ⟨r⁻¹ • (x - uniformCubeOrigin r κ), ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr hr.le) (sub_nonneg.mpr (hx i).1)
    · rw [Pi.one_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, uniformCubeOrigin_apply,
        inv_mul_le_iff₀ hr, mul_one]
      linarith [(hx i).2]
    · simp only [uniformCubeEquiv_apply, smul_inv_smul₀ hr.ne', add_sub_cancel]
  · rintro ⟨u, hu, rfl⟩ i
    have h0 : 0 ≤ u i := hu.1 i
    have h1 : u i ≤ 1 := hu.2 i
    simp only [Pi.add_apply, uniformCubeOrigin_apply, uniformCubeEquiv_apply, Pi.smul_apply,
      smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Active non-vacuity witness on a genuine 2D uniform grid (`d = 2`) for arbitrary `N`**:
every constant vector state `c₀ : Fin N → ℝ` under a continuous flux
`f : (Fin N → ℝ) → Fin 2 → (Fin N → ℝ)` locally Lipschitz on `closedBall 0 ‖c₀‖` satisfies all
hypotheses of `tendsto_isWeakConservationSystemSolution_of_conservativeScheme` on the sequence of
uniform 2D square grids of mesh size $h_m = \Delta t_m = (m + 1)^{-1}$. -/
theorem isWeakConservationSystemSolution_const_of_uniformGrid2D
    {f : (Fin N → ℝ) → Fin 2 → (Fin N → ℝ)} (hf_cont : Continuous f) (c₀ : Fin N → ℝ)
    {L_f : ℝ} (hLf : 0 ≤ L_f)
    (hf_lip : ∀ a b, ‖a‖ ≤ ‖c₀‖ → ‖b‖ ≤ ‖c₀‖ → ∀ i : Fin 2, ‖f a i - f b i‖ ≤ L_f * ‖a - b‖) :
    IsWeakConservationSystemSolution f (fun _ ↦ c₀) (fun _ _ ↦ c₀) := by
  have hh_pos : ∀ m : ℕ, (0 : ℝ) < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := fun m ↦ by positivity
  have hh_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m ↦ by push_cast; rfl
  refine tendsto_isWeakConservationSystemSolution_of_conservativeScheme (N := N) (d := 2) (f := f)
    (h := fun m ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) (Δt := fun m ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ))
    (K := fun _ ↦ Fin 2 → ℤ)
    (cell := fun m κ ↦ uniformCubeCell (hh_pos m).ne' κ)
    (E := fun _ _ ↦ Fin 2 × Bool)
    (faceInt := fun m κ e ψ ↦ parallelepipedFaceInt (uniformCubeEquiv 2 (hh_pos m).ne')
      (uniformCubeOrigin (1 / ((m + 1 : ℕ) : ℝ)) κ) e ψ)
    (ν := fun m _ e ↦ parallelepipedFaceNormal (uniformCubeEquiv 2 (hh_pos m).ne') e)
    (swap := fun _ ↦ uniformCubeSwap)
    (C_diam := 1) (C_vol := 1) (C_g := L_f) (C_inv := 1) (M_u := ‖c₀‖) (N_F := 4) (M_ov := 1)
    (hneigh := fun _ κ ↦ {κ})
    (u_h := fun _ _ _ ↦ c₀)
    (g := fun m _ κ e q ↦ parallelepipedFaceInt (uniformCubeEquiv 2 (hh_pos m).ne')
      (uniformCubeOrigin (1 / ((m + 1 : ℕ) : ℝ)) κ) e
      (fun _ ↦ ∑ i : Fin 2, f c₀ i q *
        parallelepipedFaceNormal (uniformCubeEquiv 2 (hh_pos m).ne') e i))
    hf_cont hh_pos hh_pos hh_lim hh_lim
    (fun m κ ↦ measurableSet_uniformCubeCell (hh_pos m) κ)
    (fun m ↦ pairwise_aedisjoint_uniformCubeCell (hh_pos m))
    (fun m ↦ Eventually.of_forall (exists_mem_uniformCubeCell (hh_pos m)))
    (fun m κ ↦ by rw [volume_uniformCubeCell (hh_pos m)]; exact ENNReal.ofReal_ne_top)
    (fun m κ ↦ by rw [volume_real_uniformCubeCell (hh_pos m)]; positivity)
    (fun m κ ↦ uniformCubeCell_eq_image (hh_pos m) κ ▸
      hasCellGaussGreen_affineParallelepiped _ _)
    (fun m κ e ↦ parallelepipedFaceInt_one_nonneg _ _ e)
    (fun m κ e a b _ _ hψ₁ hψ₂ ↦ parallelepipedFaceInt_linear _ _ e a b hψ₁ hψ₂)
    (fun m κ e _ _ _ hψ ↦ abs_parallelepipedFaceInt_le _ _ e
      (uniformCubeCell_eq_image (hh_pos m) κ ▸ hψ))
    (fun _ ↦ uniformCubeSwap_involutive)
    (fun m z ψ ↦ parallelepipedFaceInt_uniformCubeSwap (hh_pos m).ne' z ψ)
    zero_le_one zero_lt_one hLf zero_le_one (norm_nonneg c₀)
    (fun m κ _ hx _ hy ↦ by simpa using norm_sub_le_of_mem_uniformCubeCell (hh_pos m) κ hx hy)
    (fun m κ ↦ by rw [volume_real_uniformCubeCell (hh_pos m), one_mul])
    (fun _ _ ↦ by decide)
    (fun m z _ hx _ hy ↦ by simpa using norm_sub_le_of_mem_uniformCubeSwap (hh_pos m) z hx hy)
    (fun m R ↦ uniformCubeCell_local_fin (hh_pos m) R)
    (fun _ _ ↦ Finset.mem_singleton_self _)
    (fun _ _ ↦ by simp)
    (fun _ ↦ uniformGrid2D_singleton_overlap)
    (fun m κ κ' hκ' x hx y hy ↦ by
      rw [Finset.mem_singleton] at hκ'
      rw [hκ'] at hy
      simpa using norm_sub_le_of_mem_uniformCubeCell (hh_pos m) κ hx hy)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ _ ↦ le_rfl)
    (fun m n κ' c _ y _ ↦ by
      have hvol : 0 < volume.real (uniformCubeCell (hh_pos m).ne' κ') := by
        rw [volume_real_uniformCubeCell (hh_pos m)]; positivity
      rw [setIntegral_const, smul_eq_mul, one_mul, ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul])
    (fun m _ κ ↦ by
      have hvol : 0 < volume.real (uniformCubeCell (hh_pos m).ne' κ) := by
        rw [volume_real_uniformCubeCell (hh_pos m)]; positivity
      rw [cellAvgVec_const hvol, uniformGrid2D_constFlux_sum_zero (hh_pos m).ne' κ (f c₀),
        smul_zero, sub_zero])
    (fun m _ z ↦ by
      rcases z with ⟨κ, j, b⟩
      ext q
      simp only [Pi.add_apply, Pi.zero_apply, uniformCubeSwap_fst, uniformCubeSwap_snd]
      rw [parallelepipedFaceInt_uniformCube_const_flux (hh_pos m) κ (j, b),
        parallelepipedFaceInt_uniformCube_const_flux (hh_pos m) _ (j, !b)]
      cases b <;> simp)
    (fun m _ κ e c hc_bdd B hB hc_bd ↦ by
      obtain ⟨y, hy⟩ := uniformGrid2D_cell_nonempty (hh_pos m) κ
      have hcy : ‖c₀ - c‖ ≤ B := hc_bd κ (Finset.mem_singleton_self κ) y hy
      have hrw : ∀ q : Fin N,
          parallelepipedFaceInt (uniformCubeEquiv 2 (hh_pos m).ne')
            (uniformCubeOrigin (1 / ((m + 1 : ℕ) : ℝ)) κ) e
            (fun _ ↦ ∑ i : Fin 2, f c₀ i q *
              parallelepipedFaceNormal (uniformCubeEquiv 2 (hh_pos m).ne') e i) -
          parallelepipedFaceInt (uniformCubeEquiv 2 (hh_pos m).ne')
            (uniformCubeOrigin (1 / ((m + 1 : ℕ) : ℝ)) κ) e
            (fun _ ↦ ∑ i : Fin 2, f c i q *
              parallelepipedFaceNormal (uniformCubeEquiv 2 (hh_pos m).ne') e i) =
          (if e.2 then (1 : ℝ) else -1) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 1 *
            (f c₀ e.1 q - f c e.1 q) := fun q ↦ by
        rw [parallelepipedFaceInt_uniformCube_const_flux (hh_pos m),
          parallelepipedFaceInt_uniformCube_const_flux (hh_pos m)]
        ring
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro q
      rw [Pi.sub_apply, hrw q, Real.norm_eq_abs, abs_mul, abs_mul]
      have hsgn : |(if e.2 then (1 : ℝ) else -1)| = 1 := by cases e.2 <;> norm_num
      have hpow : |(1 / ((m + 1 : ℕ) : ℝ)) ^ 1| = (1 / ((m + 1 : ℕ) : ℝ)) ^ (2 - 1) := by
        rw [pow_one, abs_of_pos (hh_pos m)]
      have hfc : |f c₀ e.1 q - f c e.1 q| ≤ L_f * B :=
        (abs_apply_le_of_norm_le (hf_lip c₀ c le_rfl hc_bdd e.1) q).trans
          (mul_le_mul_of_nonneg_left hcy hLf)
      rw [hsgn, one_mul, hpow, mul_comm L_f]
      exact (mul_le_mul_of_nonneg_left hfc (pow_nonneg (hh_pos m).le 1)).trans (by ring_nf; rfl))
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds)

/-- **Discontinuous 2D Coupled Rankine–Hugoniot Shock Witness (`N = 2, d = 2`)**:
for the coupled nonlinear system with flux
$f_0(v) = (v_0^2 / 2 + v_0 v_1,\, v_1^2 / 2 + v_0 v_1)$, $f_1(v) = (v_0^2 - v_1^2,\, v_0 v_1)$,
the stationary discontinuous shock profile
$u_0(x) = (1, -1)$ for $x_0 < 0$ and $(-1, 1)$ for $x_0 \ge 0$ satisfies the coupled
Rankine–Hugoniot jump condition $f_0(u_L) = (-1/2, -1/2) = f_0(u_R)$ across $\{x_0 = 0\}$, and the
exact uniform-grid cell-average sequence converges via
`tendsto_isWeakConservationSystemSolution_of_l1OscillationFlux` to a weak system solution. -/
private theorem isWeakConservationSystemSolution_coupled2D_shock_witness :
    let f : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) := fun v ↦
      ![![v 0 ^ 2 / 2 + v 0 * v 1, v 1 ^ 2 / 2 + v 0 * v 1],
        ![v 0 ^ 2 - v 1 ^ 2, v 0 * v 1]]
    let u₀ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦
      if x 0 < 0 then ![1, -1] else ![-1, 1]
    IsWeakConservationSystemSolution f u₀ (fun _ x ↦ u₀ x) := by
  intro f u₀
  let uL : Fin 2 → ℝ := ![1, -1]
  let uR : Fin 2 → ℝ := ![-1, 1]
  have hf_cont : Continuous f :=
    continuous_pi fun i ↦ continuous_pi fun q ↦ by
      fin_cases i <;> fin_cases q <;> (simp only [f]; continuity)
  have hu₀_meas : Measurable u₀ :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
      measurable_const measurable_const
  have hu₀_bdd : ∀ x : Fin 2 → ℝ, ‖u₀ x‖ ≤ 1 := fun x ↦ by
    dsimp only [u₀]; split_ifs <;> rw [pi_norm_le_iff_of_nonneg zero_le_one] <;>
      intro q <;> fin_cases q <;> norm_num
  have hnull_x0 : volume {x : Fin 2 → ℝ | x 0 = 0} = 0 := by
    let s : Fin 2 → Set ℝ := Function.update (fun _ ↦ Set.univ) 0 {0}
    have heq : {x : Fin 2 → ℝ | x 0 = 0} = Set.univ.pi s := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, s]
      constructor
      · intro h j; by_cases hj : j = 0
        · subst hj; simpa using h
        · simp [Function.update_of_ne hj]
      · intro h; simpa using h 0
    rw [heq, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [s])
  have hh_pos : ∀ m : ℕ, (0 : ℝ) < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := fun m ↦ by positivity
  have hh_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m ↦ by push_cast; rfl
  have hae_cell : ∀ m κ, ∀ᵐ x : Fin 2 → ℝ ∂(volume.restrict (uniformCubeCell (hh_pos m).ne' κ)),
      u₀ x = if κ 0 < 0 then uL else uR := fun m κ ↦ by
    have hne0 : ∀ᵐ x : Fin 2 → ℝ ∂(volume.restrict (uniformCubeCell (hh_pos m).ne' κ)),
        x 0 ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull_x0)
    filter_upwards [ae_restrict_mem (measurableSet_uniformCubeCell (hh_pos m) κ), hne0]
      with x hx hx0
    have hbox := (mem_uniformCubeCell_iff (hh_pos m) κ x).mp hx 0
    dsimp only [u₀, uL, uR]
    by_cases hκ : κ 0 < 0
    · have hκ1 : (κ 0 : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_of_lt hκ
      have hmul : (1 / ((m + 1 : ℕ) : ℝ)) * ((κ 0 : ℝ) + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hh_pos m).le hκ1
      have hlt : x 0 < 0 := lt_of_le_of_ne (hbox.2.trans hmul) hx0
      simp [hκ, hlt]
    · have hκ0 : (0 : ℝ) ≤ (κ 0 : ℝ) := by exact_mod_cast Int.not_lt.mp hκ
      have hmul : 0 ≤ (1 / ((m + 1 : ℕ) : ℝ)) * (κ 0 : ℝ) :=
        mul_nonneg (hh_pos m).le hκ0
      have hge : ¬ (x 0 < 0) := not_lt.mpr (hmul.trans hbox.1)
      simp [hκ, hge]
  have havg_eq : ∀ m κ, cellAvgVec (uniformCubeCell (hh_pos m).ne' κ) u₀ =
      if κ 0 < 0 then uL else uR := fun m κ ↦ by
    have hvol : 0 < volume.real (uniformCubeCell (hh_pos m).ne' κ) := by
      rw [volume_real_uniformCubeCell (hh_pos m)]; positivity
    rw [cellAvgVec_def, integral_congr_ae (hae_cell m κ), setIntegral_const, smul_smul,
      inv_mul_cancel₀ hvol.ne', one_smul]
  have hf_rh : f uL 0 = f uR 0 := by
    ext q; fin_cases q <;> simp [f, uL, uR]
  refine tendsto_isWeakConservationSystemSolution_of_l1OscillationFlux (N := 2) (d := 2) (f := f)
    (h := fun m ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) (Δt := fun m ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ))
    (K := fun _ ↦ Fin 2 → ℤ)
    (cell := fun m κ ↦ uniformCubeCell (hh_pos m).ne' κ)
    (E := fun _ _ ↦ Fin 2 × Bool)
    (faceInt := fun m κ e ψ ↦ parallelepipedFaceInt (uniformCubeEquiv 2 (hh_pos m).ne')
      (uniformCubeOrigin (1 / ((m + 1 : ℕ) : ℝ)) κ) e ψ)
    (ν := fun m _ e ↦ parallelepipedFaceNormal (uniformCubeEquiv 2 (hh_pos m).ne') e)
    (swap := fun _ ↦ uniformCubeSwap)
    (C_diam := 1) (C_vol := 1) (C_flux := 0) (M_u := 1) (N_F := 4) (M_ov := 1)
    (hneigh := fun _ κ ↦ {κ})
    (u_h := fun _ _ ↦ u₀)
    (g := fun m _ κ e q ↦ parallelepipedFaceInt (uniformCubeEquiv 2 (hh_pos m).ne')
      (uniformCubeOrigin (1 / ((m + 1 : ℕ) : ℝ)) κ) e
      (fun _ ↦ ∑ i : Fin 2, f (cellAvgVec (uniformCubeCell (hh_pos m).ne' κ) u₀) i q *
        parallelepipedFaceNormal (uniformCubeEquiv 2 (hh_pos m).ne') e i))
    hf_cont hh_pos hh_pos hh_lim hh_lim
    (fun m κ ↦ measurableSet_uniformCubeCell (hh_pos m) κ)
    (fun m ↦ pairwise_aedisjoint_uniformCubeCell (hh_pos m))
    (fun m ↦ Eventually.of_forall (exists_mem_uniformCubeCell (hh_pos m)))
    (fun m κ ↦ by rw [volume_uniformCubeCell (hh_pos m)]; exact ENNReal.ofReal_ne_top)
    (fun m κ ↦ by rw [volume_real_uniformCubeCell (hh_pos m)]; positivity)
    (fun m κ ↦ uniformCubeCell_eq_image (hh_pos m) κ ▸
      hasCellGaussGreen_affineParallelepiped _ _)
    (fun m κ e ↦ parallelepipedFaceInt_one_nonneg _ _ e)
    (fun m κ e a b _ _ hψ₁ hψ₂ ↦ parallelepipedFaceInt_linear _ _ e a b hψ₁ hψ₂)
    (fun m κ e _ _ _ hψ ↦ abs_parallelepipedFaceInt_le _ _ e
      (uniformCubeCell_eq_image (hh_pos m) κ ▸ hψ))
    (fun _ ↦ uniformCubeSwap_involutive)
    (fun m z ψ ↦ parallelepipedFaceInt_uniformCubeSwap (hh_pos m).ne' z ψ)
    zero_le_one zero_lt_one le_rfl zero_le_one
    (fun m κ _ hx _ hy ↦ by simpa using norm_sub_le_of_mem_uniformCubeCell (hh_pos m) κ hx hy)
    (fun m κ ↦ by rw [volume_real_uniformCubeCell (hh_pos m), one_mul])
    (fun _ _ ↦ by decide)
    (fun m z _ hx _ hy ↦ by simpa using norm_sub_le_of_mem_uniformCubeSwap (hh_pos m) z hx hy)
    (fun m R ↦ uniformCubeCell_local_fin (hh_pos m) R)
    (fun _ _ ↦ Finset.mem_singleton_self _)
    (fun _ _ ↦ by simp)
    (fun _ ↦ uniformGrid2D_singleton_overlap)
    (fun m κ κ' hκ' x hx y hy ↦ by
      rw [Finset.mem_singleton] at hκ'
      rw [hκ'] at hy
      simpa using norm_sub_le_of_mem_uniformCubeCell (hh_pos m) κ hx hy)
    (fun _ _ ↦ hu₀_meas.aestronglyMeasurable)
    (fun _ _ x ↦ hu₀_bdd x)
    (fun m _ κ ↦ by
      rw [uniformGrid2D_constFlux_sum_zero (hh_pos m).ne' κ
        (f (cellAvgVec (uniformCubeCell (hh_pos m).ne' κ) u₀)), smul_zero, sub_zero])
    (fun m _ z ↦ by
      rcases z with ⟨κ, j, b⟩
      ext q
      simp only [Pi.add_apply, Pi.zero_apply, uniformCubeSwap_fst, uniformCubeSwap_snd]
      rw [parallelepipedFaceInt_uniformCube_const_flux (hh_pos m) κ (j, b),
        parallelepipedFaceInt_uniformCube_const_flux (hh_pos m) _ (j, !b),
        havg_eq m κ, havg_eq m (Function.update κ j (κ j + if b then 1 else -1))]
      have hf_eq : f (if κ 0 < 0 then uL else uR) j q =
          f (if (Function.update κ j (κ j + if b then 1 else -1)) 0 < 0 then uL else uR) j q := by
        fin_cases j
        · split_ifs <;> first | rfl | exact congrFun hf_rh q | exact (congrFun hf_rh q).symm
        · simp
      rw [hf_eq]
      cases b <;> simp)
    (fun m _ κ e ↦ by rw [sub_self, norm_zero, zero_mul, zero_mul, zero_mul])
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds)

end SystemLaxWendroff

end NumericalAnalysis.FiniteVolume
