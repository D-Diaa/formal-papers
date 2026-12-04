module

public import PaperLib.NumericalAnalysis.FiniteVolume.PolytopalOscillation
public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation

import PaperLib.NumericalAnalysis.FiniteVolume.PolytopalDiscretization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Shi–Shu Polytopal Lax–Wendroff Weak Convergence Theorem

This module proves the multidimensional **Shi–Shu (2018) polytopal Lax–Wendroff weak convergence
theorem** (`tendsto_isWeakConservationSolution_of_conservativeScheme`) on canonical Euclidean
coordinate spaces `Fin d → ℝ`, building on the weak-solution and cell Gauss–Green foundations in
`PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation` and the local $L^1$ cell-oscillation
bounds in `PaperLib.NumericalAnalysis.FiniteVolume.PolytopalOscillation`.

It also includes a concrete two-dimensional uniform-grid realization witness
(`isWeakConservationSolution_const_of_uniformGrid2D`) using `parallelepipedFaceInt` and the
sharpness counterexample `exists_oscillatory_spike_counterexample` explaining
why bounded a.e. convergence alone does not control $L^\infty(B_K)$ cell-neighborhood oscillations
without a local $L^\infty$-to-$L^1$ cell stability (inverse) inequality as satisfied by finite
volume and discontinuous Galerkin polynomial spaces.

## Main declarations

- `NumericalAnalysis.FiniteVolume.tendsto_isWeakConservationSolution_of_l1OscillationFlux`
- `NumericalAnalysis.FiniteVolume.tendsto_isWeakConservationSolution_of_conservativeScheme`
- `NumericalAnalysis.FiniteVolume.isWeakConservationSolution_const_of_uniformGrid2D`
- `NumericalAnalysis.FiniteVolume.exists_oscillatory_spike_counterexample`
-/

public section

open MeasureTheory Set Filter Topology
open PaperLib.NumericalAnalysis.FiniteVolume

namespace NumericalAnalysis.FiniteVolume

section PolytopalLaxWendroff

variable {d : ℕ}

private lemma weak_residual_approx_split
    {f : ℝ → (Fin d → ℝ)} (hf_cont : Continuous f)
    {dt M_u M_f : ℝ} (hf_bdd : ∀ s, |s| ≤ M_u → ∀ i : Fin d, |f s i| ≤ M_f)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (piecewiseTimeApprox dt u_h t x * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (piecewiseTimeApprox dt u_h t x) i *
            fderiv ℝ (φ t) x (Pi.single i 1)) =
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        piecewiseTimeApprox dt u_h t x * deriv (fun s ↦ φ s x) t) +
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        ∑ i : Fin d, f (piecewiseTimeApprox dt u_h t x) i *
          fderiv ℝ (φ t) x (Pi.single i 1)) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  have hint_dt : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
      piecewiseTimeApprox dt u_h p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1) μ_prod :=
    ((((continuous_abs.comp (testFun_continuous_deriv_time hφ)).integrable_of_hasCompactSupport
      (testFun_hasCompactSupport_deriv_time hφ hφ_supp).norm).const_mul M_u).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)).mono'
      ((aestronglyMeasurable_piecewiseTimeApprox (dt := dt) hu_h_meas).mul
        (testFun_continuous_deriv_time hφ).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hu_h_bdd _ p.2) (abs_nonneg _))
  have hint_dx : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
      ∑ i : Fin d, f (piecewiseTimeApprox dt u_h p.1 p.2) i *
        fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) μ_prod :=
    ((integrable_finsetSum _ fun i _ ↦
      ((continuous_abs.comp
        (testFun_continuous_fderiv_space hφ i)).integrable_of_hasCompactSupport
        (testFun_hasCompactSupport_fderiv_space hφ hφ_supp i).norm).const_mul M_f).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (((continuous_apply i).comp hf_cont).comp_aestronglyMeasurable
          (aestronglyMeasurable_piecewiseTimeApprox (dt := dt) hu_h_meas)).mul
          (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf_bdd _ (hu_h_bdd _ p.2) i) (abs_nonneg _)))
  have hsum : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
      piecewiseTimeApprox dt u_h p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
        ∑ i : Fin d, f (piecewiseTimeApprox dt u_h p.1 p.2) i *
          fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) μ_prod := hint_dt.add hint_dx
  rw [← integral_prod _ hsum, integral_add hint_dt hint_dx,
    integral_prod _ hint_dt, integral_prod _ hint_dx]

private lemma tendsto_weak_residual_approx
    {f : ℝ → (Fin d → ℝ)} (hf_cont : Continuous f)
    {Δt : ℕ → ℝ} {M_u M_f : ℝ}
    (hf_bdd : ∀ s, |s| ≤ M_u → ∀ i : Fin d, |f s i| ≤ M_f)
    {u_h : ℕ → ℕ → (Fin d → ℝ) → ℝ}
    (hu_h_meas : ∀ m n, AEStronglyMeasurable (u_h m n) volume)
    (hu_h_bdd : ∀ m n x, |u_h m n x| ≤ M_u)
    {u₀ : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu₀_tendsto : ∀ᵐ x : Fin d → ℝ ∂volume,
      Tendsto (fun m ↦ u_h m 0 x) atTop (nhds (u₀ x)))
    (hu_tendsto : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      Tendsto (fun m ↦ piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2) atTop (nhds (u p.1 p.2)))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun m ↦ (∫ x : Fin d → ℝ, u_h m 0 x * φ 0 x) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          (piecewiseTimeApprox (Δt m) (u_h m) t x * deriv (fun s ↦ φ s x) t +
            ∑ i : Fin d, f (piecewiseTimeApprox (Δt m) (u_h m) t x) i *
              fderiv ℝ (φ t) x (Pi.single i 1))) atTop
      (nhds ((∫ x : Fin d → ℝ, u₀ x * φ 0 x) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          (u t x * deriv (fun s ↦ φ s x) t +
            ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)))) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  have hinit_lim : Tendsto (fun m ↦ ∫ x : Fin d → ℝ, u_h m 0 x * φ 0 x) atTop
      (nhds (∫ x : Fin d → ℝ, u₀ x * φ 0 x)) := by
    have hφ0_cont : Continuous (φ 0) := (testFun_slice_contDiff hφ 0).continuous
    have hφ0_supp : HasCompactSupport (φ 0) := testFun_slice_hasCompactSupport hφ_supp 0
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M_u * |φ 0 x|)
      (fun m ↦ (hu_h_meas m 0).mul hφ0_cont.aestronglyMeasurable)
      (((continuous_abs.comp hφ0_cont).integrable_of_hasCompactSupport
        hφ0_supp.norm).const_mul M_u)
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hu_h_bdd m 0 x) (abs_nonneg _)) ?_
    filter_upwards [hu₀_tendsto] with x hx
    exact hx.mul tendsto_const_nhds
  have hst_lim : Tendsto (fun m ↦ ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (piecewiseTimeApprox (Δt m) (u_h m) t x * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (piecewiseTimeApprox (Δt m) (u_h m) t x) i *
            fderiv ℝ (φ t) x (Pi.single i 1))) atTop
      (nhds (∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (u t x * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)))) := by
    let bound : ℝ × (Fin d → ℝ) → ℝ := fun p ↦
      M_u * |deriv (fun s ↦ φ s p.2) p.1| +
        ∑ i : Fin d, M_f * |fderiv ℝ (φ p.1) p.2 (Pi.single i 1)|
    have hbound_int : Integrable bound μ_prod := by
      have h1 : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ M_u * |deriv (fun s ↦ φ s p.2) p.1|)
          (volume : Measure (ℝ × (Fin d → ℝ))) :=
        ((continuous_abs.comp (testFun_continuous_deriv_time hφ)).integrable_of_hasCompactSupport
          (testFun_hasCompactSupport_deriv_time hφ hφ_supp).norm).const_mul M_u
      have h2 : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
            ∑ i : Fin d, M_f * |fderiv ℝ (φ p.1) p.2 (Pi.single i 1)|)
          (volume : Measure (ℝ × (Fin d → ℝ))) :=
        integrable_finsetSum _ fun i _ ↦
          ((continuous_abs.comp
            (testFun_continuous_fderiv_space hφ i)).integrable_of_hasCompactSupport
            (testFun_hasCompactSupport_fderiv_space hφ hφ_supp i).norm).const_mul M_f
      exact (h1.add h2).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hF_meas : ∀ m, AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦
          piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2) i *
              fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) μ_prod := fun m ↦
      ((aestronglyMeasurable_piecewiseTimeApprox (dt := Δt m) (hu_h_meas m)).mul
        (testFun_continuous_deriv_time hφ).aestronglyMeasurable).add
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (((continuous_apply i).comp hf_cont).comp_aestronglyMeasurable
            (aestronglyMeasurable_piecewiseTimeApprox (dt := Δt m) (hu_h_meas m))).mul
            (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable)
    have hF_bd : ∀ m, ∀ᵐ p : ℝ × (Fin d → ℝ) ∂μ_prod,
        ‖piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
          ∑ i : Fin d, f (piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2) i *
            fderiv ℝ (φ p.1) p.2 (Pi.single i 1)‖ ≤ bound p := fun m ↦
      Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu_h_bdd m _ p.2) (abs_nonneg _)
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hf_bdd _ (hu_h_bdd m _ p.2) i) (abs_nonneg _))
    have hU_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
          u p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (u p.1 p.2) i * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) μ_prod := by
      refine hbound_int.mono'
        ((hu_meas.mul (testFun_continuous_deriv_time hφ).aestronglyMeasurable).add
          (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
            (((continuous_apply i).comp hf_cont).comp_aestronglyMeasurable hu_meas).mul
              (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable)) ?_
      filter_upwards [hu_bdd] with p hp
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf_bdd _ hp i) (abs_nonneg _))
    have hprod_lim : Tendsto (fun m ↦ ∫ p : ℝ × (Fin d → ℝ),
          (piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2) i *
              fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) ∂μ_prod) atTop
        (nhds (∫ p : ℝ × (Fin d → ℝ),
          (u p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (u p.1 p.2) i * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) ∂μ_prod)) := by
      refine tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd ?_
      filter_upwards [hu_tendsto] with p hp
      have hcont : Continuous (fun r : ℝ ↦
          r * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f r i * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) := by
        refine (continuous_id.mul continuous_const).add ?_
        exact continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).comp hf_cont).mul continuous_const
      exact hcont.continuousAt.tendsto.comp hp
    have hrew_m : ∀ m, ∫ p : ℝ × (Fin d → ℝ),
          (piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2) i *
              fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) ∂μ_prod =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          (piecewiseTimeApprox (Δt m) (u_h m) t x * deriv (fun s ↦ φ s x) t +
            ∑ i : Fin d, f (piecewiseTimeApprox (Δt m) (u_h m) t x) i *
              fderiv ℝ (φ t) x (Pi.single i 1)) := fun m ↦
      integral_prod _ (hbound_int.mono' (hF_meas m) (hF_bd m))
    have hrew_u : ∫ p : ℝ × (Fin d → ℝ),
          (u p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1 +
            ∑ i : Fin d, f (u p.1 p.2) i * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) ∂μ_prod =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          (u t x * deriv (fun s ↦ φ s x) t +
            ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)) :=
      integral_prod _ hU_int
    simpa only [hrew_m, hrew_u] using hprod_lim
  exact hinit_lim.add hst_lim

private lemma tendsto_l1_piecewiseTimeApprox_zero
    {Δt : ℕ → ℝ} {M_u : ℝ}
    {u_h : ℕ → ℕ → (Fin d → ℝ) → ℝ}
    (hu_h_meas : ∀ m n, AEStronglyMeasurable (u_h m n) volume)
    (hu_h_bdd : ∀ m n x, |u_h m n x| ≤ M_u)
    {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_tendsto : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      Tendsto (fun m ↦ piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2) atTop (nhds (u p.1 p.2)))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u)
    {B_TX : Set (ℝ × (Fin d → ℝ))}
    (hBTX_fin : ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) B_TX ≠ ⊤) :
    Tendsto (fun m ↦ ∫ p in B_TX,
        |piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2 - u p.1 p.2|
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume)) atTop (nhds 0) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  have h0 : (∫ _ in B_TX, (0 : ℝ) ∂μ_prod) = 0 := by simp
  refine (tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M_u)
    (fun m ↦ (((aestronglyMeasurable_piecewiseTimeApprox (dt := Δt m) (hu_h_meas m)).sub
      hu_meas).norm.congr (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)).restrict)
    (integrableOn_const hBTX_fin)
    (fun m ↦ (ae_restrict_of_ae hu_bdd).mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans ?_
      change |piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2| + |u p.1 p.2| ≤ 2 * M_u
      rw [piecewiseTimeApprox_def]
      linarith [hu_h_bdd m (Nat.floor (p.1 / Δt m)) p.2]) ?_).trans (by rw [h0])
  filter_upwards [ae_restrict_of_ae hu_tendsto] with p hp
  have hsub := hp.sub (tendsto_const_nhds (x := u p.1 p.2))
  rw [sub_self] at hsub
  have habs := continuous_abs.continuousAt.tendsto.comp hsub
  rw [abs_zero] at habs
  exact habs

private lemma discrete_conservation_identity
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {E : K → Type*} [∀ κ, Fintype (E κ)]
    {dt : ℝ} {u_h : ℕ → (Fin d → ℝ) → ℝ}
    {g : ℕ → (κ : K) → E κ → ℝ}
    (hcons_update : ∀ n κ,
      cellAvg (cell κ) (u_h (n + 1)) =
        cellAvg (cell κ) (u_h n) - (dt / volume.real (cell κ)) * ∑ e : E κ, g n κ e)
    {N_act : ℕ} {S_κ : Finset K} {φBar : ℕ → K → ℝ}
    (hφBar_top : ∀ κ, φBar (N_act + 1) κ = 0)
    (hφBar_N : ∀ κ, φBar N_act κ = 0) :
    -(∑ κ ∈ S_κ, volume.real (cell κ) * cellAvg (cell κ) (u_h 0) * φBar 0 κ) +
      (-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
        volume.real (cell κ) * cellAvg (cell κ) (u_h (n + 1)) *
          (φBar (n + 1) κ - φBar n κ))) +
      (∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e * φBar n κ) = 0 := by
  let uBar : ℕ → K → ℝ := fun n κ ↦ cellAvg (cell κ) (u_h n)
  let T_flux : ℝ := ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e * φBar n κ
  have hsum_step : ∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
      volume.real (cell κ) * (uBar (n + 1) κ - uBar n κ) * φBar n κ + T_flux = 0 := by
    have htop_flux : ∑ κ ∈ S_κ, ∑ e : E κ, g N_act κ e * φBar N_act κ = 0 := by
      simp [hφBar_N]
    have hflux_ext : T_flux = ∑ n ∈ Finset.range (N_act + 1), dt *
        ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e * φBar n κ := by
      dsimp only [T_flux]
      rw [Finset.sum_range_succ, htop_flux, mul_zero, add_zero]
    rw [hflux_ext, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun κ _ ↦ ?_
    have hvne := (hcell_pos κ).ne'
    have h1 : volume.real (cell κ) * (uBar (n + 1) κ - uBar n κ) =
        -(dt * ∑ e : E κ, g n κ e) := by
      dsimp only [uBar]; rw [hcons_update n κ]; field_simp; ring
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

private lemma exists_face_test_avg
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {E : K → Type*}
    {faceInt : ∀ (κ : K), E κ → ((Fin d → ℝ) → ℝ) → ℝ}
    (hfaceInt_one_nonneg : ∀ κ e, 0 ≤ faceInt κ e (fun _ ↦ 1))
    (hfaceInt_lin : ∀ κ e (a b : ℝ) (ψ₁ ψ₂ : (Fin d → ℝ) → ℝ),
      Continuous ψ₁ → Continuous ψ₂ →
      faceInt κ e (fun x ↦ a * ψ₁ x + b * ψ₂ x) = a * faceInt κ e ψ₁ + b * faceInt κ e ψ₂)
    (hfaceInt_bound : ∀ κ e (ψ : (Fin d → ℝ) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x ∈ cell κ, |ψ x| ≤ M) → |faceInt κ e ψ| ≤ M * faceInt κ e (fun _ ↦ 1))
    {swap : (Σ κ : K, E κ) → (Σ κ : K, E κ)}
    (hswap_inv : ∀ z, swap (swap z) = z)
    (hswap_faceInt : ∀ z ψ, faceInt (swap z).1 (swap z).2 ψ = faceInt z.1 z.2 ψ)
    {h C_diam M_grad : ℝ} (hh_pos : 0 < h) (hC_diam : 0 ≤ C_diam) (hM_grad : 0 ≤ M_grad)
    (hcell_diam : ∀ κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ, ‖x - y‖ ≤ C_diam * h)
    (hswap_near : ∀ z : Σ κ : K, E κ,
      ∀ x ∈ cell z.1, ∀ y ∈ cell (swap z).1, ‖x - y‖ ≤ 2 * C_diam * h)
    {S_κ : Finset K} {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_lip : ∀ x y, |ψ x - ψ y| ≤ M_grad * ‖x - y‖)
    (hψ_zero_off_Sκ : ∀ κ ∉ S_κ, ∀ x ∈ cell κ, ψ x = 0)
    (hψ_zero_off_swap : ∀ z : Σ κ : K, E κ, z.1 ∉ S_κ → ∀ y ∈ cell (swap z).1, ψ y = 0) :
    ∃ φFace : (Σ κ : K, E κ) → ℝ,
      (∀ z, φFace (swap z) = φFace z) ∧
      (∀ z, z.1 ∉ S_κ → φFace z = 0) ∧
      (∀ κ (e : E κ), faceInt κ e (fun _ ↦ 1) * φFace ⟨κ, e⟩ = faceInt κ e ψ) ∧
      (∀ z, |cellAvg (cell z.1) ψ - φFace z| ≤ M_grad * C_diam * h) := by
  let φBar : K → ℝ := fun κ ↦ cellAvg (cell κ) ψ
  let φFace : (Σ κ : K, E κ) → ℝ := fun z ↦
    if faceInt z.1 z.2 (fun _ ↦ 1) = 0 then (φBar z.1 + φBar (swap z).1) / 2
    else faceInt z.1 z.2 ψ / faceInt z.1 z.2 (fun _ ↦ 1)
  refine ⟨φFace, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only [φFace]
    rw [hswap_faceInt z (fun _ ↦ 1), hswap_faceInt z ψ, hswap_inv z]
    split_ifs <;> ring
  · intro z hz
    have h1 : φBar z.1 = 0 := by
      rw [show φBar z.1 = (volume.real (cell z.1))⁻¹ * ∫ x in cell z.1, ψ x from rfl,
        setIntegral_congr_fun (hcell_meas z.1) fun x hx ↦ hψ_zero_off_Sκ z.1 hz x hx]
      simp
    have h2 : φBar (swap z).1 = 0 := by
      rw [show φBar (swap z).1 = (volume.real (cell (swap z).1))⁻¹ *
        ∫ y in cell (swap z).1, ψ y from rfl,
        setIntegral_congr_fun (hcell_meas (swap z).1) fun y hy ↦ hψ_zero_off_swap z hz y hy]
      simp
    have h3 : faceInt z.1 z.2 ψ = 0 := by
      have hbd := hfaceInt_bound z.1 z.2 ψ 0 le_rfl fun x hx ↦ by
        simp [hψ_zero_off_Sκ z.1 hz x hx]
      rw [zero_mul] at hbd
      exact abs_nonpos_iff.mp hbd
    dsimp only [φFace]; rw [h1, h2, h3]; split_ifs <;> simp
  · intro κ e
    dsimp only [φFace]
    split_ifs with h0
    · obtain ⟨Mψ, hMψ⟩ := hψ_supp.exists_bound_of_continuous hψ.continuous
      have hbd := hfaceInt_bound κ e ψ (max Mψ 0) (le_max_right _ _) fun x _ ↦ by
        rw [← Real.norm_eq_abs]; exact (hMψ x).trans (le_max_left _ _)
      rw [h0, mul_zero] at hbd
      rw [h0, zero_mul, abs_nonpos_iff.mp hbd]
    · exact mul_div_cancel₀ _ h0
  · intro z
    have hψ_int : ∀ κ, IntegrableOn ψ (cell κ) volume := fun κ ↦
      (hψ.continuous.integrable_of_hasCompactSupport hψ_supp).integrableOn
    have havg_bd : ∀ κ (a B : ℝ), (∀ x ∈ cell κ, |ψ x - a| ≤ B) → |φBar κ - a| ≤ B :=
      fun κ a B hB ↦ by
        have hrew_a : φBar κ - a = (volume.real (cell κ))⁻¹ * ∫ x in cell κ, (ψ x - a) := by
          rw [integral_sub (hψ_int κ) (integrableOn_const (hcell_fin κ)), setIntegral_const,
            smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (hcell_pos κ).ne', one_mul]; rfl
        have habs_int : IntegrableOn (fun x ↦ |ψ x - a|) (cell κ) volume := by
          change Integrable _ (volume.restrict (cell κ))
          simpa [Real.norm_eq_abs] using
            ((hψ_int κ).sub (integrableOn_const (hcell_fin κ))).norm
        rw [hrew_a, abs_mul, abs_of_pos (inv_pos.mpr (hcell_pos κ))]
        calc (volume.real (cell κ))⁻¹ * |∫ x in cell κ, (ψ x - a)|
            ≤ (volume.real (cell κ))⁻¹ * ∫ x in cell κ, |ψ x - a| := by
              gcongr; simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (f := fun x ↦ ψ x - a) (μ := volume.restrict (cell κ))
          _ ≤ (volume.real (cell κ))⁻¹ * ∫ _ in cell κ, B :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_on habs_int (integrableOn_const (hcell_fin κ))
                  (hcell_meas κ) hB) (inv_nonneg.mpr (hcell_pos κ).le)
          _ = B := by
              rw [setIntegral_const, smul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (hcell_pos κ).ne', one_mul]
    dsimp only [φFace]
    split_ifs with h0
    · have hrew : φBar z.1 - (φBar z.1 + φBar (swap z).1) / 2 =
          (φBar z.1 - φBar (swap z).1) / 2 := by ring
      rw [hrew, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos, div_le_iff₀ two_pos]
      have hpt_y : ∀ y ∈ cell (swap z).1, |ψ y - φBar z.1| ≤ 2 * M_grad * C_diam * h :=
        fun y hy ↦ by
          rw [abs_sub_comm]
          exact havg_bd z.1 (ψ y) (2 * M_grad * C_diam * h) fun x hx ↦
            (hψ_lip x y).trans (by
              calc M_grad * ‖x - y‖ ≤ M_grad * (2 * C_diam * h) :=
                    mul_le_mul_of_nonneg_left (hswap_near z x hx y hy) hM_grad
                _ = 2 * M_grad * C_diam * h := by ring)
      calc |φBar z.1 - φBar (swap z).1|
          = |φBar (swap z).1 - φBar z.1| := abs_sub_comm _ _
        _ ≤ 2 * M_grad * C_diam * h := havg_bd (swap z).1 (φBar z.1) _ hpt_y
        _ = M_grad * C_diam * h * 2 := by ring
    · have hpos : 0 < faceInt z.1 z.2 (fun _ ↦ 1) :=
        lt_of_le_of_ne (hfaceInt_one_nonneg z.1 z.2) (Ne.symm h0)
      have hlin : faceInt z.1 z.2 (fun x ↦ φBar z.1 * (1 : ℝ) + (-1) * ψ x) =
          φBar z.1 * faceInt z.1 z.2 (fun _ ↦ 1) - faceInt z.1 z.2 ψ := by
        rw [hfaceInt_lin z.1 z.2 _ _ _ _ continuous_const hψ.continuous]; ring
      have hrew : φBar z.1 - faceInt z.1 z.2 ψ / faceInt z.1 z.2 (fun _ ↦ 1) =
          faceInt z.1 z.2 (fun x ↦ φBar z.1 * (1 : ℝ) + (-1) * ψ x) /
            faceInt z.1 z.2 (fun _ ↦ 1) := by
        rw [hlin, sub_div, mul_div_cancel_right₀ _ hpos.ne']
      rw [hrew, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      refine hfaceInt_bound z.1 z.2 _ (M_grad * C_diam * h) (by positivity) fun x hx ↦ ?_
      have hpt : φBar z.1 * (1 : ℝ) + (-1) * ψ x = φBar z.1 - ψ x := by ring
      rw [hpt]
      exact havg_bd z.1 (ψ x) (M_grad * C_diam * h) fun y hy ↦
        (hψ_lip y x).trans (by
          calc M_grad * ‖y - x‖ ≤ M_grad * (C_diam * h) :=
                mul_le_mul_of_nonneg_left (hcell_diam z.1 y hy x hx) hM_grad
            _ = M_grad * C_diam * h := by ring)

private lemma flux_step_gauss_green_identity
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    {E : K → Type*} [∀ κ, Fintype (E κ)]
    {faceInt : ∀ (κ : K), E κ → ((Fin d → ℝ) → ℝ) → ℝ}
    {ν : ∀ (κ : K), E κ → (Fin d → ℝ)}
    (hGG : ∀ κ, HasCellGaussGreen (cell κ) (faceInt κ) (ν κ))
    (hfaceInt_lin : ∀ κ e (a b : ℝ) (ψ₁ ψ₂ : (Fin d → ℝ) → ℝ),
      Continuous ψ₁ → Continuous ψ₂ →
      faceInt κ e (fun x ↦ a * ψ₁ x + b * ψ₂ x) = a * faceInt κ e ψ₁ + b * faceInt κ e ψ₂)
    {swap : (Σ κ : K, E κ) → (Σ κ : K, E κ)}
    (hswap_inv : ∀ z, swap (swap z) = z)
    {f : ℝ → (Fin d → ℝ)} {u_n : (Fin d → ℝ) → ℝ}
    {g : (κ : K) → E κ → ℝ}
    (hg_anti : ∀ z : Σ κ : K, E κ, g z.1 z.2 + g (swap z).1 (swap z).2 = 0)
    {S_κ : Finset K} {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {φFace : (Σ κ : K, E κ) → ℝ}
    (hφFace_swap : ∀ z, φFace (swap z) = φFace z)
    (hφFace_zero_off : ∀ z, z.1 ∉ S_κ → φFace z = 0)
    (hφFace_faceInt : ∀ κ (e : E κ), faceInt κ e (fun _ ↦ 1) * φFace ⟨κ, e⟩ = faceInt κ e ψ) :
    (∑ κ ∈ S_κ, ∑ e : E κ, g κ e * cellAvg (cell κ) ψ) +
      (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
        f (cellAvg (cell κ) u_n) i * fderiv ℝ ψ x (Pi.single i 1)) =
      ∑ κ ∈ S_κ, ∑ e : E κ,
        (g κ e - faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i)) *
          (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩) := by
  classical
  let S_base : Finset (Σ κ : K, E κ) := S_κ.sigma fun _ ↦ Finset.univ
  let S_F : Finset (Σ κ : K, E κ) := S_base ∪ S_base.image swap
  have hSF_swap : ∀ z ∈ S_F, swap z ∈ S_F := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
      rw [hswap_inv w]; exact Finset.mem_union_left _ hw
  have hanti_SF : ∑ z ∈ S_F, g z.1 z.2 * φFace z = 0 :=
    sum_involution_antisym S_F swap hswap_inv hSF_swap (fun z ↦ g z.1 z.2 * φFace z) fun z _ ↦ by
      rw [hφFace_swap z, ← add_mul, hg_anti z, zero_mul]
  have hanti_base : ∑ κ ∈ S_κ, ∑ e : E κ, g κ e * φFace ⟨κ, e⟩ = 0 := by
    have hzero_rest : ∀ z ∈ S_F, z ∉ S_base → g z.1 z.2 * φFace z = 0 := fun z _ hznot ↦ by
      have hnotκ : z.1 ∉ S_κ := fun hm ↦ hznot (Finset.mem_sigma.mpr ⟨hm, Finset.mem_univ _⟩)
      rw [hφFace_zero_off z hnotκ, mul_zero]
    have h1 : ∑ z ∈ S_base, g z.1 z.2 * φFace z = 0 :=
      (Finset.sum_subset Finset.subset_union_left hzero_rest).trans hanti_SF
    simpa [S_base, Finset.sum_sigma] using h1
  have hgg_cell : ∀ κ ∈ S_κ,
      ∑ e : E κ, faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i) *
          (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩) =
        -(∫ x in cell κ, ∑ i : Fin d,
          f (cellAvg (cell κ) u_n) i * fderiv ℝ ψ x (Pi.single i 1)) := fun κ _ ↦ by
    have hzero_const := (hGG κ).sum_faceInt_const_eq_zero (f (cellAvg (cell κ) u_n))
    have hgg_psi := (hasCellGaussGreen_iff.mp (hGG κ)) (f (cellAvg (cell κ) u_n)) ψ hψ
    have hterm : ∀ e : E κ,
        faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i) * φFace ⟨κ, e⟩ =
        faceInt κ e (fun x ↦ (∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i) * ψ x) :=
      fun e ↦ by
        set c_e : ℝ := ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i
        have hlin_c : faceInt κ e (fun _ ↦ c_e) = c_e * faceInt κ e (fun _ ↦ 1) := by
          simpa using hfaceInt_lin κ e c_e 0 (fun _ ↦ 1) (fun _ ↦ 0)
            continuous_const continuous_const
        have hlin_psi : faceInt κ e (fun x ↦ c_e * ψ x) = c_e * faceInt κ e ψ := by
          simpa using hfaceInt_lin κ e c_e 0 ψ (fun _ ↦ 0) hψ.continuous continuous_const
        rw [hlin_c, hlin_psi, mul_assoc, hφFace_faceInt κ e]
    calc ∑ e : E κ, faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i) *
            (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)
        = (∑ e : E κ, faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i)) *
            cellAvg (cell κ) ψ -
          ∑ e : E κ, faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i) *
            φFace ⟨κ, e⟩ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ = 0 * cellAvg (cell κ) ψ - ∑ e : E κ, faceInt κ e (fun x ↦
            (∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i) * ψ x) := by
          rw [hzero_const, Finset.sum_congr rfl fun e _ ↦ hterm e]
      _ = -(∫ x in cell κ, ∑ i : Fin d,
            f (cellAvg (cell κ) u_n) i * fderiv ℝ ψ x (Pi.single i 1)) := by
          rw [hgg_psi, zero_mul, zero_sub]
  have hstep : ∑ κ ∈ S_κ, ∑ e : E κ, g κ e * cellAvg (cell κ) ψ =
      ∑ κ ∈ S_κ, ∑ e : E κ, g κ e * (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩) := by
    have hsub : ∑ κ ∈ S_κ, ∑ e : E κ, g κ e * (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩) =
        (∑ κ ∈ S_κ, ∑ e : E κ, g κ e * cellAvg (cell κ) ψ) -
          ∑ κ ∈ S_κ, ∑ e : E κ, g κ e * φFace ⟨κ, e⟩ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hanti_base, sub_zero]
  rw [hstep, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  have hneg := congrArg Neg.neg (hgg_cell κ hκ)
  rw [neg_neg] at hneg
  rw [← hneg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

private lemma flux_step_error_bound
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    {E : K → Type*} [∀ κ, Fintype (E κ)]
    {faceInt : ∀ (κ : K), E κ → ((Fin d → ℝ) → ℝ) → ℝ}
    {ν : ∀ (κ : K), E κ → (Fin d → ℝ)}
    {h C_diam C_flux M_grad : ℝ} {N_F : ℕ}
    (hh_pos : 0 < h) (hh_le_1 : h ≤ 1)
    (hC_diam : 0 ≤ C_diam) (hC_flux : 0 ≤ C_flux) (hM_grad : 0 ≤ M_grad)
    (hfacet_card : ∀ κ, Fintype.card (E κ) ≤ N_F)
    {hneigh : K → Finset K}
    {f : ℝ → (Fin d → ℝ)} {u_n : (Fin d → ℝ) → ℝ}
    {g : (κ : K) → E κ → ℝ}
    (hg_l1 : ∀ κ (e : E κ),
      |g κ e - faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i)| ≤
        C_flux * h ^ (d - 1) * (h ^ d)⁻¹ *
          ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n|)
    {S_κ : Finset K} {ψ : (Fin d → ℝ) → ℝ} {φFace : (Σ κ : K, E κ) → ℝ}
    (hφFace_close : ∀ z, |cellAvg (cell z.1) ψ - φFace z| ≤ M_grad * C_diam * h) :
    |∑ κ ∈ S_κ, ∑ e : E κ,
        (g κ e - faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i)) *
          (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)| ≤
      (N_F : ℝ) * M_grad * C_diam * C_flux *
        ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n| := by
  have hpow_le : h * h ^ (d - 1) ≤ h ^ d := by
    cases d with
    | zero => simpa using hh_le_1
    | succ k => simp [pow_succ']
  have hcell_err : ∀ κ (e : E κ),
      |(g κ e - faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i)) *
          (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)| ≤
        M_grad * C_diam * C_flux *
          ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n| := fun κ e ↦ by
    have hsum_nn : 0 ≤ ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n| :=
      Finset.sum_nonneg fun κ' _ ↦ setIntegral_nonneg (hcell_meas κ') fun _ _ ↦ abs_nonneg _
    rw [abs_mul]
    calc |g κ e - faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i)| *
            |cellAvg (cell κ) ψ - φFace ⟨κ, e⟩|
        ≤ (C_flux * h ^ (d - 1) * (h ^ d)⁻¹ *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n|) *
            (M_grad * C_diam * h) :=
          mul_le_mul (hg_l1 κ e) (hφFace_close ⟨κ, e⟩) (abs_nonneg _) (by positivity)
      _ = M_grad * C_diam * C_flux * ((h * h ^ (d - 1)) * (h ^ d)⁻¹) *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n| := by ring
      _ ≤ M_grad * C_diam * C_flux * (h ^ d * (h ^ d)⁻¹) *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n| := by gcongr
      _ = M_grad * C_diam * C_flux *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n| := by
          rw [mul_inv_cancel₀ (pow_pos hh_pos d).ne', mul_one]
  calc |∑ κ ∈ S_κ, ∑ e : E κ,
          (g κ e - faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i)) *
            (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)|
      ≤ ∑ κ ∈ S_κ, ∑ e : E κ,
          |(g κ e - faceInt κ e (fun _ ↦ ∑ i : Fin d, f (cellAvg (cell κ) u_n) i * ν κ e i)) *
            (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun κ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ κ ∈ S_κ, ∑ _e : E κ,
          (M_grad * C_diam * C_flux *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n|) :=
        Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun e _ ↦ hcell_err κ e
    _ ≤ (N_F : ℝ) * M_grad * C_diam * C_flux *
          ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun κ _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hnn : 0 ≤ ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n| :=
          Finset.sum_nonneg fun κ' _ ↦ setIntegral_nonneg (hcell_meas κ') fun _ _ ↦ abs_nonneg _
        have hcard : (Fintype.card (E κ) : ℝ) ≤ (N_F : ℝ) := by exact_mod_cast hfacet_card κ
        calc (Fintype.card (E κ) : ℝ) * (M_grad * C_diam * C_flux *
                ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n|)
            ≤ (N_F : ℝ) * (M_grad * C_diam * C_flux *
                ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_n x - cellAvg (cell κ) u_n|) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring

private lemma flux_sum_plus_div_bound
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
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
    {swap : (Σ κ : K, E κ) → (Σ κ : K, E κ)}
    (hswap_inv : ∀ z, swap (swap z) = z)
    (hswap_faceInt : ∀ z ψ, faceInt (swap z).1 (swap z).2 ψ = faceInt z.1 z.2 ψ)
    {h dt C_diam C_flux M_grad : ℝ} {N_F : ℕ}
    (hh_pos : 0 < h) (hdt_pos : 0 < dt) (hh_le_1 : h ≤ 1)
    (hC_diam : 0 ≤ C_diam) (hC_flux : 0 ≤ C_flux) (hM_grad : 0 ≤ M_grad)
    (hcell_diam : ∀ κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ, ‖x - y‖ ≤ C_diam * h)
    (hfacet_card : ∀ κ, Fintype.card (E κ) ≤ N_F)
    (hswap_near : ∀ z : Σ κ : K, E κ,
      ∀ x ∈ cell z.1, ∀ y ∈ cell (swap z).1, ‖x - y‖ ≤ 2 * C_diam * h)
    {hneigh : K → Finset K}
    {f : ℝ → (Fin d → ℝ)} {u_h : ℕ → (Fin d → ℝ) → ℝ}
    {g : ℕ → (κ : K) → E κ → ℝ}
    (hg_anti : ∀ n (z : Σ κ : K, E κ), g n z.1 z.2 + g n (swap z).1 (swap z).2 = 0)
    (hg_l1 : ∀ n κ (e : E κ),
      |g n κ e - faceInt κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvg (cell κ) (u_h n)) i * ν κ e i)| ≤
        C_flux * h ^ (d - 1) * (h ^ d)⁻¹ *
          ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)|)
    {N_act : ℕ} {S_κ : Finset K} {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ))
    (hφ_lip_x : ∀ t x y, |φ t x - φ t y| ≤ M_grad * ‖x - y‖)
    (hφ_zero_off_Sκ : ∀ κ ∉ S_κ, ∀ t, ∀ x ∈ cell κ, φ t x = 0)
    (hφ_zero_off_swap : ∀ z : Σ κ : K, E κ, z.1 ∉ S_κ →
      ∀ t, ∀ y ∈ cell (swap z).1, φ t y = 0) :
    |(∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
          ∑ e : E κ, g n κ e * cellAvg (cell κ) (φ ((n : ℝ) * dt))) +
        (∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
          ∫ x in cell κ, ∑ i : Fin d,
            f (cellAvg (cell κ) (u_h n)) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1))| ≤
      (N_F : ℝ) * M_grad * C_diam * C_flux *
        ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
          ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)| := by
  rw [← Finset.sum_add_distrib]
  calc |∑ n ∈ Finset.range N_act,
          (dt * ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e * cellAvg (cell κ) (φ ((n : ℝ) * dt)) +
            dt * ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
              f (cellAvg (cell κ) (u_h n)) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1))|
      ≤ ∑ n ∈ Finset.range N_act,
          |dt * ((∑ κ ∈ S_κ, ∑ e : E κ, g n κ e * cellAvg (cell κ) (φ ((n : ℝ) * dt))) +
            (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
              f (cellAvg (cell κ) (u_h n)) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ by rw [← mul_add])
    _ ≤ ∑ n ∈ Finset.range N_act,
          dt * ((N_F : ℝ) * M_grad * C_diam * C_flux *
            ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)|) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [abs_mul, abs_of_pos hdt_pos]
        refine mul_le_mul_of_nonneg_left ?_ hdt_pos.le
        obtain ⟨φFace, hswap_f, hzero_f, hface_f, hclose_f⟩ := exists_face_test_avg
          hcell_meas hcell_fin hcell_pos hfaceInt_one_nonneg hfaceInt_lin hfaceInt_bound
          hswap_inv hswap_faceInt hh_pos hC_diam hM_grad hcell_diam hswap_near
          (testFun_slice_contDiff hφ ((n : ℝ) * dt))
          (testFun_slice_hasCompactSupport hφ_supp ((n : ℝ) * dt))
          (hφ_lip_x ((n : ℝ) * dt))
          (fun κ hκ x hx ↦ hφ_zero_off_Sκ κ hκ _ x hx)
          (fun z hz y hy ↦ hφ_zero_off_swap z hz _ y hy)
        rw [flux_step_gauss_green_identity hGG hfaceInt_lin hswap_inv (hg_anti n)
          (testFun_slice_contDiff hφ ((n : ℝ) * dt)) hswap_f hzero_f hface_f]
        exact flux_step_error_bound hcell_meas hh_pos hh_le_1 hC_diam hC_flux hM_grad
          hfacet_card (hg_l1 n) hclose_f
    _ = (N_F : ℝ) * M_grad * C_diam * C_flux *
          ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
            ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma budget_scale_le {a C x ε k : ℝ} (hk : 0 < k) (hC : 0 < C)
    (ha : a ≤ C) (hx0 : 0 ≤ x) (hx : x ≤ ε / (k * C)) : a * x ≤ ε / k := by
  calc a * x ≤ C * (ε / (k * C)) := mul_le_mul ha hx hx0 hC.le
    _ = ε / k := by have := hC.ne'; have := hk.ne'; field_simp

private lemma weak_residual_budget_close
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
    have := budget_scale_le (a := 2 * M_u * M_grad * C_diam * V_X) (by norm_num) (by positivity)
      (by linarith) hh_pos.le hh_lt.le; linarith
  have hb_t2 : M_u * M_grad * dt * V_X ≤ ε / 18 := by
    have := budget_scale_le (a := M_u * M_grad * V_X) (by norm_num) (by positivity)
      (by linarith) hdt_pos.le hdt_lt.le; linarith
  have hb_t3 : 3 * M_u * δ_d * (R_p + 2) * V_X ≤ ε / 18 := by
    have := budget_scale_le (a := 3 * M_u * (R_p + 2) * V_X) (by norm_num) (by positivity)
      (by linarith) hδd_pos.le (hδd_eq ▸ min_le_left _ _); linarith
  have hb_g1 : (d : ℝ) * M_f * δ_d * (R_p + 1) * V_X ≤ ε / 18 := by
    have := budget_scale_le (a := (d : ℝ) * M_f * (R_p + 1) * V_X) (by norm_num) (by positivity)
      (by linarith) hδd_pos.le (hδd_eq ▸ min_le_right _ _); linarith
  have hb_g2 : (d : ℝ) * M_grad * ε_f * (R_p + 1) * V_X ≤ ε / 18 := by
    have := budget_scale_le (a := (d : ℝ) * M_grad * (R_p + 1) * V_X) (by norm_num) (by positivity)
      (by linarith) hεf_pos.le hεf_eq.le; linarith
  have hb_l1 : ((d : ℝ) * M_grad * (2 * M_f / δ_f) +
      (N_F : ℝ) * M_grad * C_diam * C_flux) * (C_osc * η) ≤ ε / 6 := by
    have := budget_scale_le (a := ((d : ℝ) * M_grad * (2 * M_f / δ_f) +
      (N_F : ℝ) * M_grad * C_diam * C_flux) * C_osc)
      (by norm_num) (by positivity) (by linarith) hη_pos.le hη_eq.le; linarith
  linarith

private lemma single_mesh_weak_residual_bound
    {f : ℝ → (Fin d → ℝ)} (hf_cont : Continuous f)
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
    (hf_bdd : ∀ s, |s| ≤ M_u → ∀ i : Fin d, |f s i| ≤ M_f)
    (hf_uc : ∀ s t, |s| ≤ M_u → |t| ≤ M_u → |s - t| < δ_f → ∀ i : Fin d, |f s i - f t i| ≤ ε_f)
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
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {g : ℕ → (κ : K) → E κ → ℝ}
    (hcons_update : ∀ n κ, cellAvg (cell κ) (u_h (n + 1)) =
      cellAvg (cell κ) (u_h n) - (dt / volume.real (cell κ)) * ∑ e : E κ, g n κ e)
    (hg_anti : ∀ n (z : Σ κ : K, E κ), g n z.1 z.2 + g n (swap z).1 (swap z).2 = 0)
    (hg_l1 : ∀ n κ (e : E κ),
      |g n κ e - faceInt κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvg (cell κ) (u_h n)) i * ν κ e i)| ≤
        C_flux * h ^ (d - 1) * (h ^ d)⁻¹ *
          ∑ κ' ∈ hneigh κ, ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)|)
    {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      |u p.1 p.2| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (hφ_supp : HasCompactSupport (Function.uncurry φ))
    (hφ_zero : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0)
    (hφ_grad_bd : ∀ t x, ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ ≤ M_grad)
    (hφ_lip_x : ∀ t x y, |φ t x - φ t y| ≤ M_grad * ‖x - y‖)
    (hdt_osc : ∀ s t x y, max |s - t| ‖x - y‖ ≤ max dt (C_diam * h) →
      |deriv (fun r ↦ φ r x) s - deriv (fun r ↦ φ r y) t| ≤ δ_d)
    (hgrad_osc : ∀ s t x, |s - t| ≤ dt → ∀ i : Fin d,
      |fderiv ℝ (φ s) x (Pi.single i 1) - fderiv ℝ (φ t) x (Pi.single i 1)| ≤ δ_d)
    (hL1 : ∫ p in Set.Icc (0 : ℝ) (R_p + 1) ×ˢ Metric.closedBall (0 : Fin d → ℝ) (R_p + 1 + 1),
      |piecewiseTimeApprox dt u_h p.1 p.2 - u p.1 p.2|
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤ η)
    (hosc : ∀ z : Fin d → ℝ, ‖z‖ ≤ C_diam * h →
      ∫ p in Set.Icc (0 : ℝ) (R_p + 1) ×ˢ Metric.closedBall (0 : Fin d → ℝ) (R_p + 1),
        |u p.1 (p.2 + z) - u p.1 p.2| ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ≤ η) :
    let V_X : ℝ := volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1))
    let C_osc : ℝ := (M_ov : ℝ) + ((M_ov : ℝ) + 1) * (2 * C_diam) ^ d / C_vol
    |(∫ x : Fin d → ℝ, u_h 0 x * φ 0 x) +
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (piecewiseTimeApprox dt u_h t x * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (piecewiseTimeApprox dt u_h t x) i *
            fderiv ℝ (φ t) x (Pi.single i 1))| ≤
      (2 * M_u * M_grad * C_diam * h * V_X + M_u * M_grad * dt * V_X +
        3 * M_u * δ_d * (R_p + 2) * V_X) +
      ((d : ℝ) * (M_f * δ_d + M_grad * ε_f) * (R_p + 1) * V_X +
        (d : ℝ) * M_grad * (2 * M_f / δ_f) * (C_osc * η)) +
      (N_F : ℝ) * M_grad * C_diam * C_flux * (C_osc * η) := by
  intro V_X C_osc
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
  have hdisc_zero := discrete_conservation_identity hcell_pos hcons_update
    (S_κ := S_κ) hφBar_top hφBar_N
  have hL1_osc : ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
      ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)| ≤ C_osc * η :=
    cell_l1_oscillation_bound hcell_meas hcell_disj hcell_fin hcell_pos hh_pos hdt_pos hC_diam
      hC_vol hcell_vol_lb hneigh_card hneigh_ov hneigh_near hu_h_meas hu_h_bdd hu_meas hu_bdd
      hN_le hSκ_in hSκ_neigh hL1 hosc
  have hL1_diag : ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
      ∫ x in cell κ, |u_h n x - cellAvg (cell κ) (u_h n)| ≤ C_osc * η :=
    le_trans (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun κ _ ↦ Finset.single_le_sum
        (f := fun κ' ↦ ∫ x in cell κ', |u_h n x - cellAvg (cell κ) (u_h n)|)
        (fun κ' _ ↦ setIntegral_nonneg (hcell_meas κ') fun _ _ ↦ abs_nonneg _)
        (hneigh_self κ)) hdt_pos.le) hL1_osc
  have hE7 := (flux_sum_plus_div_bound hcell_meas hcell_fin hcell_pos hGG hfaceInt_one_nonneg
    hfaceInt_lin hfaceInt_bound hswap_inv hswap_faceInt hh_pos hdt_pos hh_le_1 hC_diam hC_flux
    hM_grad hcell_diam hfacet_card hswap_near hg_anti hg_l1
    hφ hφ_supp hφ_lip_x hφ_zero_off_Sκ hφ_zero_off_swap).trans
      (mul_le_mul_of_nonneg_left hL1_osc (by positivity))
  have hE5 := temporal_discretization_error hcell_meas hcell_disj hcell_cover hcell_fin hcell_pos
    hh_pos hdt_pos hC_diam hMu hM_grad hδd_pos.le hcell_diam hu_h_meas hu_h_bdd hφ hφ_zero
    hφ_grad_bd hdt_osc hdt_lt_1.le hN_ge hN_le hSκ_cover hSκ_in
  have hE6 := (spatial_divergence_error hcell_meas hcell_disj hcell_cover hcell_fin hcell_pos
    hdt_pos hMf hM_grad hδd_pos.le hδf_pos hεf_pos.le hf_bdd hf_uc hf_cont hu_h_meas hu_h_bdd
    hφ hφ_zero hφ_grad_bd hgrad_osc hN_ge hN_le hSκ_cover hSκ_in).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL1_diag (by positivity)))
  rw [weak_residual_approx_split hf_cont (dt := dt) hf_bdd hu_h_meas hu_h_bdd hφ hφ_supp]
  have hrew : (∫ x : Fin d → ℝ, u_h 0 x * φ 0 x) +
      ((∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          piecewiseTimeApprox dt u_h t x * deriv (fun s ↦ φ s x) t) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, ∑ i : Fin d,
          f (piecewiseTimeApprox dt u_h t x) i * fderiv ℝ (φ t) x (Pi.single i 1)) =
      ((-(∑ κ ∈ S_κ, volume.real (cell κ) * cellAvg (cell κ) (u_h 0) * φBar 0 κ) +
          (-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
            volume.real (cell κ) * cellAvg (cell κ) (u_h (n + 1)) *
              (φBar (n + 1) κ - φBar n κ)))) -
        (-(∫ x : Fin d → ℝ, u_h 0 x * φ 0 x) +
          (-(∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
            piecewiseTimeApprox dt u_h t x * deriv (fun s ↦ φ s x) t)))) -
      ((∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (cellAvg (cell κ) (u_h n)) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
        (∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, ∑ i : Fin d,
          f (piecewiseTimeApprox dt u_h t x) i * fderiv ℝ (φ t) x (Pi.single i 1))) +
      ((∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e * φBar n κ) +
        (∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (cellAvg (cell κ) (u_h n)) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1))) := by
    linarith [hdisc_zero]
  rw [hrew]
  exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    (add_le_add (add_le_add hE5 hE6) hE7)

/-- **Polytopal Lax–Wendroff Weak Convergence under $L^1$ Cell-Oscillation Flux Control.**

Let $f : \mathbb{R} \to \mathbb{R}^d$ be a continuous physical flux, and consider conservative
cell-average approximations $u_h^{(m)}$ on shape-regular polytopal partitions of $\mathbb{R}^d$
with mesh size $h_m \to 0^+$ and time step $\Delta t_m \to 0^+$. If the numerical facet fluxes
$g_{m, e, K}^n$ are anti-symmetric across paired facets via `swap m` and satisfy
$|g_{m, e, K}^n - \int_e (f(\bar{u}_{m, K}^n) \cdot \nu_e)\,dS| \le
  C_{\mathrm{flux}}\,h_m^{d - 1}\,(h_m^d)^{-1}
    \sum_{K' \in B_K} \int_{K'} |u_{h, m}^n(x) - \bar{u}_{m, K}^n|\,dx$,
while $|u_{h, m}^n(x)| \le M_u$, $u_{h, m}^0 \to u_0$ a.e., and
`piecewiseTimeApprox (Δt m) (u_h m)` converges a.e. to `u`, then `u` satisfies
`IsWeakConservationSolution f u₀ u`. This measure-invariant formulation applies directly to broken
discontinuous Galerkin spaces defined up to null sets on closed cells sharing facets. -/
theorem tendsto_isWeakConservationSolution_of_l1OscillationFlux
    {f : ℝ → (Fin d → ℝ)} (hf_cont : Continuous f)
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
    {u_h : ℕ → ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ m n, AEStronglyMeasurable (u_h m n) volume)
    (hu_h_bdd : ∀ m n x, |u_h m n x| ≤ M_u) {g : ∀ m, ℕ → (κ : K m) → E m κ → ℝ}
    (hcons_update : ∀ m n κ, cellAvg (cell m κ) (u_h m (n + 1)) =
      cellAvg (cell m κ) (u_h m n) - (Δt m / volume.real (cell m κ)) * ∑ e : E m κ, g m n κ e)
    (hg_anti : ∀ m n (z : Σ κ : K m, E m κ), g m n z.1 z.2 + g m n (swap m z).1 (swap m z).2 = 0)
    (hg_l1 : ∀ m n κ (e : E m κ),
      |g m n κ e - faceInt m κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvg (cell m κ) (u_h m n)) i * ν m κ e i)| ≤
        C_flux * (h m) ^ (d - 1) * ((h m) ^ d)⁻¹ *
          ∑ κ' ∈ hneigh m κ, ∫ x in cell m κ', |u_h m n x - cellAvg (cell m κ) (u_h m n)|)
    {u₀ : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu₀_tendsto : ∀ᵐ x : Fin d → ℝ ∂volume, Tendsto (fun m ↦ u_h m 0 x) atTop (nhds (u₀ x)))
    (hu_tendsto : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      Tendsto (fun m ↦ piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2) atTop (nhds (u p.1 p.2))) :
    IsWeakConservationSolution f u₀ u := by
  classical
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  have hu₀_meas : AEStronglyMeasurable u₀ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ hu_h_meas m 0) hu₀_tendsto
  have hu₀_bdd : ∀ᵐ x : Fin d → ℝ ∂volume, ‖u₀ x‖ ≤ M_u :=
    hu₀_tendsto.mono fun x hx ↦ (Real.norm_eq_abs _).trans_le <| le_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp hx) (Eventually.of_forall fun m ↦ hu_h_bdd m 0 x)
  have hu_meas : AEStronglyMeasurable (Function.uncurry u) μ_prod :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ aestronglyMeasurable_piecewiseTimeApprox (dt := Δt m) (hu_h_meas m)) hu_tendsto
  have hu_bdd : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂μ_prod, |u p.1 p.2| ≤ M_u :=
    hu_tendsto.mono fun p hp ↦ le_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp hp)
      (Eventually.of_forall fun m ↦ hu_h_bdd m _ p.2)
  obtain ⟨M_f_raw, hM_f_raw⟩ := (isCompact_Icc (a := -M_u) (b := M_u)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  set M_f : ℝ := max M_f_raw 0
  have hMf : 0 ≤ M_f := le_max_right _ _
  have hf_bdd : ∀ s, |s| ≤ M_u → ∀ i : Fin d, |f s i| ≤ M_f := fun s hs i ↦
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (f s) i)).trans
      ((hM_f_raw s (abs_le.mp hs)).trans (le_max_left _ _))
  refine isWeakConservationSolution_iff.mpr
    ⟨locallyIntegrable_iff.mpr fun K hK ↦
       IntegrableOn.of_bound hK.measure_lt_top hu₀_meas.restrict M_u (ae_restrict_of_ae hu₀_bdd),
     locallyIntegrable_iff.mpr fun K hK ↦
       IntegrableOn.of_bound hK.measure_lt_top hu_meas.restrict M_u
         (ae_restrict_of_ae (hu_bdd.mono fun _ hp ↦ by rw [Real.norm_eq_abs]; exact hp)),
     locallyIntegrable_iff.mpr fun K hK ↦
       IntegrableOn.of_bound hK.measure_lt_top
         (hf_cont.comp_aestronglyMeasurable hu_meas).restrict M_f
         (ae_restrict_of_ae (hu_bdd.mono fun p hp ↦ (pi_norm_le_iff_of_nonneg hMf).mpr fun i ↦ by
           rw [Real.norm_eq_abs]; exact hf_bdd _ hp i)),
     fun φ hφ hφ_supp ↦ ?_⟩
  set L_weak : ℝ := (∫ x : Fin d → ℝ, u₀ x * φ 0 x) +
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
      (u t x * deriv (fun s ↦ φ s x) t +
        ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1))
  suffices hzero : ∀ ε > 0, |L_weak| ≤ ε by
    by_contra hne
    have hpos : 0 < |L_weak| := abs_pos.mpr hne
    linarith [hzero (|L_weak| / 2) (half_pos hpos)]
  intro ε hε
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
  let L_h : ℕ → ℝ := fun m ↦ (∫ x : Fin d → ℝ, u_h m 0 x * φ 0 x) +
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
      (piecewiseTimeApprox (Δt m) (u_h m) t x * deriv (fun s ↦ φ s x) t +
        ∑ i : Fin d, f (piecewiseTimeApprox (Δt m) (u_h m) t x) i *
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
    ((isCompact_Icc (a := -M_u) (b := M_u)).uniformContinuousOn_of_continuous hf_cont.continuousOn)
    ε_f hεf_pos
  have hf_uc : ∀ s t, |s| ≤ M_u → |t| ≤ M_u → |s - t| < δ_f →
      ∀ i : Fin d, |f s i - f t i| ≤ ε_f := fun s t hs ht hst i ↦ by
    have h1 := hδf s (abs_le.mp hs) t (abs_le.mp ht) (by simpa [Real.dist_eq] using hst)
    exact (( by simp [Real.norm_eq_abs] : |f s i - f t i| = ‖(f s - f t) i‖).trans_le
      (norm_le_pi_norm (f s - f t) i)).trans (by simpa [dist_eq_norm] using h1.le)
  set δ_d : ℝ := min (ε / (18 * C_t3)) (ε / (18 * C_g1))
  have hδd_pos : 0 < δ_d := lt_min (by positivity) (by positivity)
  obtain ⟨r_d, hrd_pos, hrd⟩ := Metric.uniformContinuous_iff.mp
    (hfd_supp.uniformContinuous_of_continuous hfd_cont) δ_d hδd_pos
  set C_osc : ℝ := (M_ov : ℝ) + ((M_ov : ℝ) + 1) * (2 * C_diam) ^ d / C_vol
  set C_l1_tot : ℝ := ((d : ℝ) * M_grad * (2 * M_f / δ_f) +
    (N_F : ℝ) * M_grad * C_diam * C_flux) * C_osc + 1
  set η : ℝ := ε / (6 * C_l1_tot)
  have hη_pos : 0 < η := by positivity
  have hev_Lh : ∀ᶠ m in atTop, |L_h m - L_weak| < ε / 3 := by
    have hlim := tendsto_weak_residual_approx hf_cont hf_bdd hu_h_meas hu_h_bdd hu_meas
      hu₀_tendsto hu_tendsto hu_bdd hφ hφ_supp
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity))] with m hm
    simpa [Real.dist_eq] using hm
  have hev_L1 : ∀ᶠ m in atTop,
      ∫ p in B_TX, |piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2 - u p.1 p.2| ∂μ_prod ≤ η := by
    have hlim := tendsto_l1_piecewiseTimeApprox_zero hu_h_meas hu_h_bdd hu_meas hu_tendsto
      hu_bdd hBTX_fin
    filter_upwards [(tendsto_order.mp hlim).2 η hη_pos] with m hm using hm.le
  have hev_osc := tendsto_prod_l1_spatial_osc_zero (R := R_p + 1) (T := R_p + 1) hu_meas hu_bdd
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
  have hm_dt_lt_rd : Δt m < r_d := lt_of_lt_of_le hm_dt ((min_le_left _ _).trans (min_le_right _ _))
  have hm_Ch_lt_rd : C_diam * h m < r_d :=
    lt_of_lt_of_le hm_Ch ((min_le_left _ _).trans (min_le_right _ _))
  have hLh_raw := single_mesh_weak_residual_bound hf_cont (hh_pos m) (hdt_pos m)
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
  have hLh_bd : |L_h m| ≤ 2 * ε / 3 := hLh_raw.trans (weak_residual_budget_close hε hMu hMf
    hM_grad hC_diam hC_flux hRp_pos (hh_pos m) (hdt_pos m) hδd_pos hδf_pos hεf_pos
    (by positivity) hη_pos hvol_BX_nn rfl rfl rfl (lt_of_lt_of_le hm_h_min (min_le_right _ _))
    (lt_of_lt_of_le hm_dt (min_le_right _ _)) le_rfl le_rfl le_rfl)
  calc |L_weak| = |L_h m - (L_h m - L_weak)| := by ring_nf
    _ ≤ |L_h m| + |L_h m - L_weak| := abs_sub _ _
    _ ≤ ε := by linarith

/-- **Shi–Shu (2018) Polytopal Lax–Wendroff Weak Convergence Theorem.**

Let $f : \mathbb{R} \to \mathbb{R}^d$ be a continuous physical flux, and consider a sequence of
conservative finite-volume / discontinuous-Galerkin approximations $u_h^{(m)}$ on shape-regular
polytopal meshes $(K_m, \mathrm{cell}_m, E_m, \mathrm{faceInt}_m, \nu_m)$ with mesh size
$h_m \to 0^+$ and time step $\Delta t_m \to 0^+$:
1. Cells partition $\mathbb{R}^d$ up to null sets, satisfy `HasCellGaussGreen`, have diameter
   $\le C_{\mathrm{diam}} h_m$, volume $\ge C_{\mathrm{vol}} h_m^d$, $\le N_F$ facets, and
   neighborhoods $B_K$ with overlap $\le M_{\mathrm{ov}}$ and diameter $\le C_{\mathrm{diam}} h_m$.
2. Cell averages evolve by $\bar{u}_{m, K}^{n+1} = \bar{u}_{m, K}^n - \frac{\Delta t_m}{|K|}
   \sum_{e \in E_{m, K}} g_{m, e, K}^n$, where $g_{m, e, K}^n$ is consistent on constants,
   anti-symmetric across `swap m`, and satisfies
   $|g_{m, e, K}^n - \int_e (f(c) \cdot \nu)\,dS| \le
     C_g h_m^{d-1} \sup_{y \in B_K} |u_h^n(y) - c|$.
3. $|u_{h, m}^n(x)| \le M_u$,
   $|u_{h, m}^n(y) - c| \le C_{\mathrm{inv}} |K'|^{-1} \int_{K'} |u_{h, m}^n - c|$,
   $u_{h, m}^0 \to u_0$ a.e. on $\mathbb{R}^d$, and `piecewiseTimeApprox (Δt m) (u_h m)` converges
   a.e. on $(0, \infty) \times \mathbb{R}^d$ to `u`.
Then `u` satisfies `IsWeakConservationSolution f u₀ u`. -/
theorem tendsto_isWeakConservationSolution_of_conservativeScheme
    {f : ℝ → (Fin d → ℝ)} (hf_cont : Continuous f)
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
    {u_h : ℕ → ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ m n, AEStronglyMeasurable (u_h m n) volume)
    (hu_h_bdd : ∀ m n x, |u_h m n x| ≤ M_u)
    (hinv : ∀ m n κ' (c : ℝ), ∀ y ∈ cell m κ',
      |u_h m n y - c| ≤ C_inv * (volume.real (cell m κ'))⁻¹ * ∫ x in cell m κ', |u_h m n x - c|)
    {g : ∀ m, ℕ → (κ : K m) → E m κ → ℝ}
    (hcons_update : ∀ m n κ, cellAvg (cell m κ) (u_h m (n + 1)) =
      cellAvg (cell m κ) (u_h m n) - (Δt m / volume.real (cell m κ)) * ∑ e : E m κ, g m n κ e)
    (hg_anti : ∀ m n (z : Σ κ : K m, E m κ), g m n z.1 z.2 + g m n (swap m z).1 (swap m z).2 = 0)
    (hg_lip : ∀ m n κ (e : E m κ) (c B : ℝ), 0 ≤ B →
      (∀ κ' ∈ hneigh m κ, ∀ y ∈ cell m κ', |u_h m n y - c| ≤ B) →
      |g m n κ e - faceInt m κ e (fun _ ↦ ∑ i : Fin d, f c i * ν m κ e i)| ≤
        C_g * (h m) ^ (d - 1) * B)
    {u₀ : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    (hu₀_tendsto : ∀ᵐ x : Fin d → ℝ ∂volume, Tendsto (fun m ↦ u_h m 0 x) atTop (nhds (u₀ x)))
    (hu_tendsto : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
      Tendsto (fun m ↦ piecewiseTimeApprox (Δt m) (u_h m) p.1 p.2) atTop (nhds (u p.1 p.2))) :
    IsWeakConservationSolution f u₀ u := by
  refine tendsto_isWeakConservationSolution_of_l1OscillationFlux hf_cont hh_pos hdt_pos hh_lim
    hdt_lim hcell_meas hcell_disj hcell_cover hcell_fin hcell_pos hGG hfaceInt_one_nonneg
    hfaceInt_lin hfaceInt_bound hswap_inv hswap_faceInt hC_diam hC_vol
    (show 0 ≤ C_g * (C_inv / C_vol) by positivity) hMu hcell_diam hcell_vol_lb hfacet_card
    hswap_near hcell_local_fin hneigh_self hneigh_card hneigh_ov hneigh_near hu_h_meas hu_h_bdd
    hcons_update hg_anti (fun m n κ e ↦ ?_) hu₀_tendsto hu_tendsto
  set c : ℝ := cellAvg (cell m κ) (u_h m n)
  set S : ℝ := ∑ κ' ∈ hneigh m κ, ∫ x in cell m κ', |u_h m n x - c|
  set B : ℝ := C_inv * (C_vol * (h m) ^ d)⁻¹ * S
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun κ' _ ↦ setIntegral_nonneg (hcell_meas m κ') fun _ _ ↦ abs_nonneg _
  have hhm_pos := hh_pos m
  have hB_bd : ∀ κ' ∈ hneigh m κ, ∀ y ∈ cell m κ', |u_h m n y - c| ≤ B := fun κ' hκ' y hy ↦
    (hinv m n κ' c y hy).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (hcell_vol_lb m κ')) hC_inv)
      (setIntegral_nonneg (hcell_meas m κ') fun _ _ ↦ abs_nonneg _)).trans <|
      mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun κ'' ↦ ∫ x in cell m κ'', |u_h m n x - c|)
        (fun κ'' _ ↦ setIntegral_nonneg (hcell_meas m κ'') fun _ _ ↦ abs_nonneg _) hκ')
        (by positivity)
  calc |g m n κ e - faceInt m κ e (fun _ ↦ ∑ i : Fin d, f c i * ν m κ e i)|
      ≤ C_g * (h m) ^ (d - 1) * B := hg_lip m n κ e c B (by positivity) hB_bd
    _ = C_g * (C_inv / C_vol) * (h m) ^ (d - 1) * ((h m) ^ d)⁻¹ * S := by
        dsimp only [B]; have := hC_vol.ne'; field_simp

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

/-- **Active non-vacuity witness on a genuine 2D uniform grid (`d = 2`)**: every constant state
$c_0$ under a Lipschitz flux $f : \mathbb{R} \to \mathbb{R}^2$ satisfies all hypotheses of
`tendsto_isWeakConservationSolution_of_conservativeScheme` on the sequence of uniform 2D square
grids of mesh size $h_m = \Delta t_m = (m + 1)^{-1}$ equipped with the exact affine parallelepiped
face integral `parallelepipedFaceInt`, cofactor normal `parallelepipedFaceNormal`, and adjacent
facet involution `uniformCubeSwap`. -/
theorem isWeakConservationSolution_const_of_uniformGrid2D {f : ℝ → (Fin 2 → ℝ)} {L_f : ℝ}
    (hLf : 0 ≤ L_f) (hf_lip : ∀ a b (i : Fin 2), |f a i - f b i| ≤ L_f * |a - b|) (c₀ : ℝ) :
    IsWeakConservationSolution f (fun _ ↦ c₀) (fun _ _ ↦ c₀) := by
  have hh_pos : ∀ m : ℕ, (0 : ℝ) < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := fun m ↦ by positivity
  have hh_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m ↦ by push_cast; rfl
  have hf_cont : Continuous f := continuous_pi fun i ↦
    (LipschitzWith.of_dist_le_mul (K := ⟨L_f, hLf⟩) fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq]; exact hf_lip a b i).continuous
  refine tendsto_isWeakConservationSolution_of_conservativeScheme (d := 2) (f := f)
    (h := fun m ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) (Δt := fun m ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ))
    (K := fun _ ↦ Fin 2 → ℤ)
    (cell := fun m κ ↦ uniformCubeCell (hh_pos m).ne' κ)
    (E := fun _ _ ↦ Fin 2 × Bool)
    (faceInt := fun m κ e ψ ↦ parallelepipedFaceInt (uniformCubeEquiv 2 (hh_pos m).ne')
      (uniformCubeOrigin (1 / ((m + 1 : ℕ) : ℝ)) κ) e ψ)
    (ν := fun m _ e ↦ parallelepipedFaceNormal (uniformCubeEquiv 2 (hh_pos m).ne') e)
    (swap := fun _ ↦ uniformCubeSwap)
    (C_diam := 1) (C_vol := 1) (C_g := L_f) (C_inv := 1) (M_u := |c₀|) (N_F := 4) (M_ov := 1)
    (hneigh := fun _ κ ↦ {κ})
    (u_h := fun _ _ _ ↦ c₀)
    (g := fun m _ κ e ↦ parallelepipedFaceInt (uniformCubeEquiv 2 (hh_pos m).ne')
      (uniformCubeOrigin (1 / ((m + 1 : ℕ) : ℝ)) κ) e
      (fun _ ↦ ∑ i : Fin 2, f c₀ i *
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
    zero_le_one zero_lt_one hLf zero_le_one (abs_nonneg c₀)
    (fun m κ _ hx _ hy ↦ by simpa using norm_sub_le_of_mem_uniformCubeCell (hh_pos m) κ hx hy)
    (fun m κ ↦ by rw [volume_real_uniformCubeCell (hh_pos m), one_mul])
    (fun _ _ ↦ by decide)
    (fun m z _ hx _ hy ↦ by simpa using norm_sub_le_of_mem_uniformCubeSwap (hh_pos m) z hx hy)
    (fun m R ↦ uniformCubeCell_local_fin (hh_pos m) R)
    (fun _ _ ↦ Finset.mem_singleton_self _)
    (fun _ _ ↦ by simp)
    (fun _ κ' S ↦ (Finset.card_le_card (s := S.filter (fun κ ↦ κ' ∈ ({κ} : Finset _)))
      (t := {κ'}) fun κ hκ ↦ by
        simp only [Finset.mem_filter, Finset.mem_singleton] at hκ ⊢
        exact hκ.2.symm).trans (by rw [Finset.card_singleton]))
    (fun m κ κ' hκ' _ hx _ hy ↦ by
      rw [Finset.mem_singleton.mp hκ'] at hy
      simpa using norm_sub_le_of_mem_uniformCubeCell (hh_pos m) κ hx hy)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ _ ↦ le_rfl)
    (fun m _ κ' c _ _ ↦ by
      rw [setIntegral_const, smul_eq_mul, one_mul, ← mul_assoc,
        inv_mul_cancel₀ (by rw [volume_real_uniformCubeCell (hh_pos m)]; positivity), one_mul])
    (fun m _ κ ↦ by
      rw [(hasCellGaussGreen_affineParallelepiped _ _).sum_faceInt_const_eq_zero (f c₀),
        mul_zero, sub_zero])
    (fun m _ z ↦ by
      rw [parallelepipedFaceInt_uniformCube_const_flux (hh_pos m),
        parallelepipedFaceInt_uniformCube_const_flux (hh_pos m), uniformCubeSwap_snd]
      rcases z with ⟨κ, j, b⟩
      cases b <;> simp)
    (fun m _ κ e c B _ huc ↦ by
      rw [parallelepipedFaceInt_uniformCube_const_flux (hh_pos m),
        parallelepipedFaceInt_uniformCube_const_flux (hh_pos m)]
      have hsub : (if e.2 then (1 : ℝ) else -1) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 1 * f c₀ e.1 -
          (if e.2 then (1 : ℝ) else -1) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 1 * f c e.1 =
          (if e.2 then (1 : ℝ) else -1) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 1 * (f c₀ e.1 - f c e.1) := by
        ring
      rw [hsub, abs_mul, abs_mul, abs_of_pos (pow_pos (hh_pos m) 1)]
      have hsgn : |(if e.2 then (1 : ℝ) else -1)| = 1 := by cases e.2 <;> simp
      rw [hsgn, one_mul]
      have hB' : |c₀ - c| ≤ B :=
        huc κ (Finset.mem_singleton_self κ) (uniformCubeOrigin (1 / ((m + 1 : ℕ) : ℝ)) κ)
          ((mem_uniformCubeCell_iff (hh_pos m) κ _).mpr fun i ↦
            ⟨by rw [uniformCubeOrigin_apply],
              by rw [uniformCubeOrigin_apply]; nlinarith [hh_pos m]⟩)
      have hlip := (hf_lip c₀ c e.1).trans (mul_le_mul_of_nonneg_left hB' hLf)
      calc (1 / ((m + 1 : ℕ) : ℝ)) ^ 1 * |f c₀ e.1 - f c e.1|
          ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ 1 * (L_f * B) :=
            mul_le_mul_of_nonneg_left hlip (by positivity)
        _ = L_f * (1 / ((m + 1 : ℕ) : ℝ)) ^ (2 - 1) * B := by ring)
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    (Eventually.of_forall fun _ ↦ by
      simp only [piecewiseTimeApprox_def]; exact tendsto_const_nhds)

private lemma volume_fin1_interval {s : Set ℝ} :
    volume {x : Fin 1 → ℝ | x 0 ∈ s} = volume s := by
  rw [show {x : Fin 1 → ℝ | x 0 ∈ s} = Set.univ.pi (fun _ : Fin 1 ↦ s) by
    ext x; rw [Set.mem_univ_pi, Fin.forall_fin_one]; rfl, volume_pi_pi]; simp

private lemma volume_fin1_Ioo (a b : ℝ) :
    volume {x : Fin 1 → ℝ | a < x 0 ∧ x 0 < b} = ENNReal.ofReal (b - a) := by
  simpa [Real.volume_Ioo] using volume_fin1_interval (s := Set.Ioo a b)

private lemma volume_fin1_Icc (a b : ℝ) :
    volume {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} = ENNReal.ofReal (b - a) := by
  simpa [Real.volume_Icc] using volume_fin1_interval (s := Set.Icc a b)

private lemma oscillatory_spike_cell_lower_bound (m : ℕ) (hm : 1 ≤ m)
    (B : Fin (m + 1) → ℝ)
    (hB : ∀ k : Fin (m + 1),
      let h_m : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
      let cell : Set (Fin 1 → ℝ) :=
        {x : Fin 1 → ℝ | (k : ℝ) * h_m ≤ x 0 ∧ x 0 ≤ ((k : ℕ) + 1 : ℝ) * h_m}
      let spike : Set (Fin 1 → ℝ) :=
        ⋃ j : Fin (m + 1), {x : Fin 1 → ℝ | (j : ℝ) * h_m < x 0 ∧ x 0 < (j : ℝ) * h_m + h_m ^ 3}
      ∀ x ∈ cell, |Set.indicator spike (fun _ ↦ (1 : ℝ)) x -
        cellAvg cell (Set.indicator spike (fun _ ↦ (1 : ℝ)))| ≤ B k) :
    (1 : ℝ) / 2 ≤ ∑ k : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * B k := by
  let h_m : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  let spikeCell : Fin (m + 1) → Set (Fin 1 → ℝ) := fun k ↦
    {x : Fin 1 → ℝ | (k : ℝ) * h_m < x 0 ∧ x 0 < (k : ℝ) * h_m + h_m ^ 3}
  let spike : Set (Fin 1 → ℝ) := ⋃ j : Fin (m + 1), spikeCell j
  let cell : Fin (m + 1) → Set (Fin 1 → ℝ) := fun k ↦
    {x : Fin 1 → ℝ | (k : ℝ) * h_m ≤ x 0 ∧ x 0 ≤ ((k : ℕ) + 1 : ℝ) * h_m}
  let u_m : (Fin 1 → ℝ) → ℝ := Set.indicator spike (fun _ ↦ (1 : ℝ))
  have hhm_pos : 0 < h_m := by dsimp only [h_m]; positivity
  have hhm_le_half : h_m ≤ 1 / 2 := by
    dsimp only [h_m]
    exact (one_div_le_one_div (by positivity) two_pos).mpr (by exact_mod_cast Nat.succ_le_succ hm)
  have h3 : h_m ^ 3 ≤ h_m := by nlinarith [sq_nonneg h_m]
  have hsc_meas : ∀ k, MeasurableSet (spikeCell k) := fun k ↦
    (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt (measurable_pi_apply 0) measurable_const)
  have hvol_cell : ∀ k : Fin (m + 1), volume.real (cell k) = h_m := fun k ↦ by
    dsimp only [cell, Measure.real]; rw [volume_fin1_Icc]
    have hsub : (((k : ℕ) + 1 : ℝ) * h_m) - ((k : ℝ) * h_m) = h_m := by ring
    rw [hsub, ENNReal.toReal_ofReal hhm_pos.le]
  have hB_lb : ∀ k : Fin (m + 1), 1 / 2 ≤ B k := fun k ↦ by
    have hcell_meas : MeasurableSet (cell k) :=
      (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) measurable_const)
    have hcell_fin : volume (cell k) ≠ ⊤ := by
      dsimp only [cell]; rw [volume_fin1_Icc]; exact ENNReal.ofReal_ne_top
    have hpt_le : ∀ x ∈ cell k, u_m x ≤ Set.indicator (spikeCell k) (fun _ ↦ (1 : ℝ)) x := by
      intro x hx; dsimp only [u_m]
      by_cases hxs : x ∈ spike
      · rw [Set.indicator_of_mem hxs]
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxs
        have hjk : j = k := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hj1 : ((j : ℕ) + 1 : ℝ) * h_m ≤ (k : ℝ) * h_m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hhm_pos.le
            linarith [hj.2, hx.1]
          · have hk1 : ((k : ℕ) + 1 : ℝ) * h_m ≤ (j : ℝ) * h_m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hhm_pos.le
            linarith [hj.1, hx.2]
        rw [hjk] at hj; simp [Set.indicator_of_mem hj]
      · rw [Set.indicator_of_notMem hxs]
        by_cases hxk : x ∈ spikeCell k <;> simp [Set.indicator, hxk]
    have hint_u : IntegrableOn u_m (cell k) volume :=
      (integrableOn_const (C := (1 : ℝ)) hcell_fin).mono'
        (measurable_const.indicator (MeasurableSet.iUnion hsc_meas)).aestronglyMeasurable.restrict
        (Eventually.of_forall fun x ↦ by
          dsimp only [u_m]; by_cases hx : x ∈ spike <;> simp [Set.indicator, hx])
    have hint_sc : IntegrableOn (Set.indicator (spikeCell k) (fun _ ↦ (1 : ℝ))) (cell k) volume :=
      (integrableOn_const (C := (1 : ℝ)) hcell_fin).mono'
        (measurable_const.indicator (hsc_meas k)).aestronglyMeasurable.restrict
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ spikeCell k <;> simp [Set.indicator, hx])
    have hsc_sub : spikeCell k ⊆ cell k := fun x hx ↦ ⟨le_of_lt hx.1, by linarith [hx.2]⟩
    have havg_le : cellAvg (cell k) u_m ≤ h_m ^ 2 := by
      rw [cellAvg_def, hvol_cell k]
      calc h_m⁻¹ * ∫ x in cell k, u_m x
          ≤ h_m⁻¹ * ∫ x in cell k, Set.indicator (spikeCell k) (fun _ ↦ (1 : ℝ)) x :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on hint_u hint_sc hcell_meas hpt_le) (inv_nonneg.mpr hhm_pos.le)
        _ = h_m⁻¹ * volume.real (spikeCell k) := by
            rw [setIntegral_indicator (hsc_meas k), Set.inter_eq_right.mpr hsc_sub,
              setIntegral_const, smul_eq_mul, mul_one]
        _ = h_m⁻¹ * h_m ^ 3 := by
            dsimp only [spikeCell, Measure.real]
            rw [volume_fin1_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]
        _ = h_m ^ 2 := by have hne := hhm_pos.ne'; field_simp
    let x₀ : Fin 1 → ℝ := fun _ ↦ (k : ℝ) * h_m + h_m ^ 3 / 2
    have hx₀_sc : x₀ ∈ spikeCell k :=
      ⟨by dsimp only [x₀]; linarith [pow_pos hhm_pos 3],
        by dsimp only [x₀]; linarith [pow_pos hhm_pos 3]⟩
    have hx₀_cell : x₀ ∈ cell k :=
      ⟨by dsimp only [x₀]; linarith [pow_pos hhm_pos 3], by dsimp only [x₀]; linarith⟩
    have hu_x₀ : u_m x₀ = 1 := Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨k, hx₀_sc⟩) _
    have h1 := hB k x₀ hx₀_cell
    change |u_m x₀ - cellAvg (cell k) u_m| ≤ B k at h1
    rw [hu_x₀] at h1
    have hsq : h_m ^ 2 ≤ 1 / 2 := by nlinarith
    linarith [le_abs_self (1 - cellAvg (cell k) u_m)]
  calc (1 : ℝ) / 2
      = ∑ _k : Fin (m + 1), h_m * ((1 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [h_m]
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ ∑ k : Fin (m + 1), h_m * B k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hB_lb k) hhm_pos.le

/-- **Sharpness counterexample (necessity of local $L^\infty$–$L^1$ cell stability)**:
On the 1D unit interval partitioned into `m + 1` uniform cells
$K_{m, k} = [k h_m, (k + 1) h_m]$ of width $h_m = (m + 1)^{-1}$, there exists a sequence of
uniformly bounded measurable functions `u_m : (Fin 1 → ℝ) → ℝ` with $|u_m(x)| \le 1$ that
converge pointwise a.e. to $0$, yet for every $m \ge 1$ and every family of cellwise oscillation
upper bounds `B : Fin (m + 1) → ℝ` satisfying $|u_m(x) - \bar{u}_{m, k}| \le B_k$ for all
$x \in K_{m, k}$, the $L^\infty$-weighted cell-oscillation sum satisfies
$$\sum_{k = 0}^m h_m \cdot B_k \ge \frac{1}{2}.$$

This shows that bounded a.e. convergence alone does not force the cellwise $L^\infty$ oscillation
sum $\sum_K h_m^d \|u_h - \bar{u}_K\|_{L^\infty(B_K)}$ to vanish without a local $L^\infty$–$L^1$
cell stability (inverse) inequality. -/
theorem exists_oscillatory_spike_counterexample :
    ∃ (u : ℕ → (Fin 1 → ℝ) → ℝ),
      (∀ m, Measurable (u m)) ∧
      (∀ m x, |u m x| ≤ 1) ∧
      (∀ᵐ x : Fin 1 → ℝ ∂volume, Tendsto (fun m ↦ u m x) atTop (nhds 0)) ∧
      (∀ m : ℕ, 1 ≤ m →
        let h : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
        let cell : Fin (m + 1) → Set (Fin 1 → ℝ) := fun k ↦
          {x : Fin 1 → ℝ | (k : ℝ) * h ≤ x 0 ∧ x 0 ≤ ((k : ℕ) + 1 : ℝ) * h}
        ∀ (B : Fin (m + 1) → ℝ),
          (∀ k, ∀ x ∈ cell k, |u m x - cellAvg (cell k) (u m)| ≤ B k) →
          (1 : ℝ) / 2 ≤ ∑ k : Fin (m + 1), h * B k) := by
  let h : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
  let spikeCell : ∀ m, Fin (m + 1) → Set (Fin 1 → ℝ) := fun m k ↦
    {x : Fin 1 → ℝ | (k : ℝ) * h m < x 0 ∧ x 0 < (k : ℝ) * h m + (h m) ^ 3}
  let spike : ℕ → Set (Fin 1 → ℝ) := fun m ↦ ⋃ k : Fin (m + 1), spikeCell m k
  let u : ℕ → (Fin 1 → ℝ) → ℝ := fun m ↦ Set.indicator (spike m) (fun _ ↦ (1 : ℝ))
  have hspikeCell_meas : ∀ m k, MeasurableSet (spikeCell m k) := fun m k ↦
    (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt (measurable_pi_apply 0) measurable_const)
  have hspike_meas : ∀ m, MeasurableSet (spike m) := fun m ↦
    MeasurableSet.iUnion (hspikeCell_meas m)
  refine ⟨u, fun m ↦ measurable_const.indicator (hspike_meas m), fun m x ↦ ?_, ?_,
    fun m hm B hB ↦ oscillatory_spike_cell_lower_bound m hm B hB⟩
  · dsimp only [u]; by_cases hx : x ∈ spike m <;> simp [Set.indicator, hx]
  · have hvol_spike : ∀ m, volume (spike m) ≤ ENNReal.ofReal ((h m) ^ 2) := fun m ↦ by
      calc volume (spike m)
          ≤ ∑' k : Fin (m + 1), volume (spikeCell m k) := measure_iUnion_le _
        _ = ∑ k : Fin (m + 1), volume (spikeCell m k) := tsum_fintype _
        _ = ∑ _k : Fin (m + 1), ENNReal.ofReal ((h m) ^ 3) := Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [spikeCell]; rw [volume_fin1_Ioo, add_sub_cancel_left]
        _ = ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal ((h m) ^ 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((h m) ^ 2) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; dsimp only [h]
            have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
    have hsum_ne_top : (∑' m : ℕ, volume (spike m)) ≠ ⊤ := by
      have hsumm : Summable (fun m : ℕ ↦ (h m) ^ 2) :=
        ((Real.summable_nat_pow_inv (p := 2) |>.mpr (by norm_num)).comp_injective
          Nat.succ_injective).congr fun m ↦ by
            dsimp only [Function.comp, h]; rw [one_div, inv_pow]
      exact ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hvol_spike) (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsumm]
        exact ENNReal.ofReal_lt_top))
    filter_upwards [show ∀ᵐ x : Fin 1 → ℝ ∂volume, x ∉ limsup spike atTop from by
      rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero hsum_ne_top] with x hx
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      not_forall, not_exists] at hx
    obtain ⟨N, hN⟩ := hx
    exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ by
      dsimp only [u]; simp [Set.indicator_of_notMem (hN m hm)]⟩)

end PolytopalLaxWendroff

end NumericalAnalysis.FiniteVolume
