module

public import PaperLib.NumericalAnalysis.FiniteVolume.PolytopalOscillation

import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Polytopal Space-Time Discretization Error Bounds

Reusable Layer 3 space-time slab discretization error estimates for conservative finite-volume
schemes on shape-regular polytopal partitions of `Fin d → ℝ`, separating the temporal
summation-by-parts error (`temporal_discretization_error`) and spatial cell-averaged flux
divergence error (`spatial_divergence_error`) from the main Shi–Shu Lax–Wendroff theorem.

## Main declarations

- `NumericalAnalysis.FiniteVolume.sum_cells_eq_integral`
- `NumericalAnalysis.FiniteVolume.sum_cell_volume_le`
- `NumericalAnalysis.FiniteVolume.temporal_discretization_error`
- `NumericalAnalysis.FiniteVolume.spatial_divergence_error`
-/

public section

open MeasureTheory Set Filter Topology
open PaperLib.NumericalAnalysis.FiniteVolume

namespace NumericalAnalysis.FiniteVolume

section PolytopalDiscretization

variable {d : ℕ}

/-- Partition summation identity: if `cell : K → Set (Fin d → ℝ)` is a pairwise a.e.-disjoint
measurable cover of `Fin d → ℝ`, `S_κ : Finset K` contains every cell intersecting
`closedBall 0 R_p`, and `g` is integrable and vanishes outside `closedBall 0 R_p`, then the sum of
cell integrals of `g` over `S_κ` equals the global integral of `g`. -/
theorem sum_cells_eq_integral
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_cover : ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell κ)
    {R_p : ℝ} {S_κ : Finset K}
    (hSκ_cover : ∀ κ, ((cell κ) ∩ Metric.closedBall 0 R_p).Nonempty → κ ∈ S_κ)
    {g : (Fin d → ℝ) → ℝ} (hg_int : Integrable g volume)
    (hg_supp : ∀ x, x ∉ Metric.closedBall 0 R_p → g x = 0) :
    ∑ κ ∈ S_κ, ∫ x in cell κ, g x = ∫ x, g x := by
  let U_S : Set (Fin d → ℝ) := ⋃ κ : S_κ, cell κ.1
  have hsum_U : ∑ κ ∈ S_κ, ∫ x in cell κ, g x = ∫ x in U_S, g x := by
    symm
    rw [integral_iUnion_ae (fun κ : S_κ ↦ (hcell_meas κ.1).nullMeasurableSet)
      (fun a b hab ↦ hcell_disj (Subtype.coe_ne_coe.mpr hab)) hg_int.integrableOn,
      tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach S_κ fun κ ↦ ∫ x in cell κ, g x
  rw [hsum_U]
  have hEq_ae : Set.indicator U_S g =ᵐ[volume] g := by
    filter_upwards [hcell_cover] with x ⟨κ, hκ⟩
    by_cases hxB : x ∈ Metric.closedBall 0 R_p
    · have hκS : κ ∈ S_κ := hSκ_cover κ ⟨x, hκ, hxB⟩
      have hxU : x ∈ U_S := Set.mem_iUnion.mpr ⟨⟨κ, hκS⟩, hκ⟩
      simp [Set.indicator_of_mem hxU]
    · by_cases hxU : x ∈ U_S
      · simp [Set.indicator_of_mem hxU]
      · simp [Set.indicator_of_notMem hxU, hg_supp x hxB]
  have hU_meas : MeasurableSet U_S := MeasurableSet.iUnion fun κ ↦ hcell_meas κ.1
  rw [← integral_indicator hU_meas]
  exact integral_congr_ae hEq_ae

/-- Total volume of a finite disjoint collection of cells contained in `B_X`. -/
theorem sum_cell_volume_le
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    {B_X : Set (Fin d → ℝ)} (hBX_fin : volume B_X ≠ ⊤)
    {S_κ : Finset K} (hSκ_in : ∀ κ ∈ S_κ, cell κ ⊆ B_X) :
    ∑ κ ∈ S_κ, volume.real (cell κ) ≤ volume.real B_X := by
  have hU_sub : (⋃ κ : S_κ, cell κ.1) ⊆ B_X := Set.iUnion_subset fun κ ↦ hSκ_in κ.1 κ.2
  have hU_eq : volume (⋃ κ : S_κ, cell κ.1) = ∑' κ : S_κ, volume (cell κ.1) :=
    measure_iUnion₀ (fun a b hab ↦ hcell_disj (Subtype.coe_ne_coe.mpr hab))
      (fun κ ↦ (hcell_meas κ.1).nullMeasurableSet)
  have hsum_enn : ∑ κ ∈ S_κ, volume (cell κ) ≤ volume B_X := by
    calc ∑ κ ∈ S_κ, volume (cell κ)
        = ∑ κ : S_κ, volume (cell κ.1) :=
          (Finset.sum_attach S_κ fun κ ↦ volume (cell κ)).symm
      _ = ∑' κ : S_κ, volume (cell κ.1) := (tsum_fintype _).symm
      _ = volume (⋃ κ : S_κ, cell κ.1) := hU_eq.symm
      _ ≤ volume B_X := measure_mono hU_sub
  have hreal : (∑ κ ∈ S_κ, volume (cell κ)).toReal = ∑ κ ∈ S_κ, volume.real (cell κ) :=
    ENNReal.toReal_sum fun κ _ ↦ hcell_fin κ
  rw [← hreal]
  exact ENNReal.toReal_mono hBX_fin hsum_enn

private lemma slab_split_integral {dt : ℝ} (hdt_pos : 0 < dt) {F : ℝ → ℝ}
    (hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) volume) (M : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) ((M : ℝ) * dt), F t =
      ∑ n ∈ Finset.range M, ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt), F t := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsub1 : Set.Ioo (0 : ℝ) ((k : ℝ) * dt) ⊆ Set.Ioi 0 := fun _ h ↦ h.1
    have hsub2 : Set.Ioo ((k : ℝ) * dt) (((k + 1 : ℕ) : ℝ) * dt) ⊆ Set.Ioi 0 :=
      fun _ h ↦ lt_of_le_of_lt (by positivity) h.1
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) ((k : ℝ) * dt))
        (Set.Ioo ((k : ℝ) * dt) (((k + 1 : ℕ) : ℝ) * dt)) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2.le h2.1
    rw [← setIntegral_union hdisj measurableSet_Ioo (hF_int.mono_set hsub1)
      (hF_int.mono_set hsub2)]
    refine setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (t := {(k : ℝ) * dt}) (fun t ⟨ht1, ht2⟩ ↦ ?_) (by simp)
      simp only [Set.mem_Ioo, Set.mem_union, not_or, not_and, not_lt] at ht1 ht2
      by_cases hlt : t < (k : ℝ) * dt
      · exact absurd hlt (not_lt.mpr (ht2.1 ht1.1))
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
        · exact Set.mem_singleton_iff.mpr heq.symm
        · exact absurd ht1.2 (not_lt.mpr (ht2.2 hgt))
    · refine measure_mono_null (t := ∅) (fun t ⟨ht1, ht2⟩ ↦ ?_) (by simp)
      have hk_le : (k : ℝ) * dt ≤ ((k + 1 : ℕ) : ℝ) * dt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hdt_pos.le
      have h0_le : (0 : ℝ) ≤ (k : ℝ) * dt := by positivity
      rcases ht1 with h1 | h2
      · exact ht2 ⟨h1.1, lt_of_lt_of_le h1.2 hk_le⟩
      · exact ht2 ⟨lt_of_le_of_lt h0_le h2.1, h2.2⟩

private lemma testFun_dt_bd_aux {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) {M_grad : ℝ}
    (hφ_grad_bd : ∀ t x, ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ ≤ M_grad) :
    ∀ t x, |deriv (fun s ↦ φ s x) t| ≤ M_grad := fun t x ↦ by
  rw [testFun_deriv_time_eq hφ t x]
  calc |fderiv ℝ (Function.uncurry φ) (t, x) (1, 0)|
      = ‖fderiv ℝ (Function.uncurry φ) (t, x) (1, 0)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ * ‖((1 : ℝ), (0 : Fin d → ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ M_grad * 1 := by
        have hn1 : ‖((1 : ℝ), (0 : Fin d → ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [hn1]; exact mul_le_mul_of_nonneg_right (hφ_grad_bd t x) zero_le_one
    _ = M_grad := mul_one _

private lemma testFun_dt_zero_aux {φ : ℝ → (Fin d → ℝ) → ℝ} {R_p : ℝ}
    (hφ_supp : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0) :
    ∀ t x, max |t| ‖x‖ > R_p → deriv (fun s ↦ φ s x) t = 0 := fun t x hgt ↦ by
  have hzero_nhds : (fun s ↦ φ s x) =ᶠ[𝓝 t] 0 := by
    have hopen : IsOpen {s : ℝ | R_p < max |s| ‖x‖} :=
      isOpen_lt continuous_const (continuous_abs.max continuous_const)
    exact Filter.eventually_of_mem (hopen.mem_nhds hgt) fun s hs ↦ hφ_supp s x (le_of_lt hs)
  simpa using hzero_nhds.deriv_eq

private lemma temp_partA_error
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_cover : ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell κ)
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {h C_diam M_u M_grad R_p : ℝ} (hh_pos : 0 < h) (hC_diam : 0 ≤ C_diam)
    (hMu : 0 ≤ M_u) (hM_grad : 0 ≤ M_grad)
    (hcell_diam : ∀ κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ, ‖x - y‖ ≤ C_diam * h)
    {u0 : (Fin d → ℝ) → ℝ} (hu0_meas : AEStronglyMeasurable u0 volume)
    (hu0_bdd : ∀ x, |u0 x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0)
    (hφ_lip_x : ∀ t x y, |φ t x - φ t y| ≤ M_grad * ‖x - y‖)
    {S_κ : Finset K}
    (hSκ_cover : ∀ κ, ((cell κ) ∩ Metric.closedBall 0 R_p).Nonempty → κ ∈ S_κ)
    (hvol_Sκ_le : ∑ κ ∈ S_κ, volume.real (cell κ) ≤
      volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1))) :
    |-(∑ κ ∈ S_κ, volume.real (cell κ) * cellAvg (cell κ) u0 * cellAvg (cell κ) (φ 0)) -
        (-(∫ x : Fin d → ℝ, u0 x * φ 0 x))| ≤
      2 * M_u * M_grad * C_diam * h *
        volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) := by
  have hg0_int : Integrable (fun x ↦ u0 x * φ 0 x) volume := by
    have hφ0_cont : Continuous (φ 0) := (testFun_slice_contDiff hφ 0).continuous
    obtain ⟨Cφ, hCφ⟩ := (isCompact_closedBall (0 : Fin d → ℝ) R_p).exists_bound_of_continuousOn
      hφ0_cont.continuousOn
    have hB_fin : volume (Metric.closedBall (0 : Fin d → ℝ) R_p) ≠ ⊤ :=
      (isCompact_closedBall (0 : Fin d → ℝ) R_p).measure_lt_top.ne
    have heq : Set.indicator (Metric.closedBall (0 : Fin d → ℝ) R_p) (fun x ↦ u0 x * φ 0 x) =
        fun x ↦ u0 x * φ 0 x := by
      funext x; by_cases hx : x ∈ Metric.closedBall 0 R_p
      · simp [Set.indicator_of_mem hx]
      · have hgt : R_p < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        simp [Set.indicator_of_notMem hx, hφ_supp 0 x (le_trans hgt.le (le_max_right _ _))]
    rw [← heq, integrable_indicator_iff measurableSet_closedBall]
    refine (integrableOn_const (C := M_u * max Cφ 0) hB_fin).mono'
      (hu0_meas.mul hφ0_cont.aestronglyMeasurable).restrict
      ((ae_restrict_mem measurableSet_closedBall).mono fun x hx ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hu0_bdd x) ((hCφ x hx).trans (le_max_left _ _)) (norm_nonneg _) hMu
  have hI0_sum : ∫ x, u0 x * φ 0 x = ∑ κ ∈ S_κ, ∫ x in cell κ, u0 x * φ 0 x :=
    (sum_cells_eq_integral hcell_meas hcell_disj hcell_cover hSκ_cover hg0_int fun x hx ↦ by
      have hgt : R_p < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [hφ_supp 0 x (le_trans hgt.le (le_max_right _ _)), mul_zero]).symm
  have hrew : -(∑ κ ∈ S_κ, volume.real (cell κ) * cellAvg (cell κ) u0 * cellAvg (cell κ) (φ 0)) -
      (-(∫ x : Fin d → ℝ, u0 x * φ 0 x)) =
      -(∑ κ ∈ S_κ, (cellAvg (cell κ) u0 * (∫ x in cell κ, φ 0 x) -
          ∫ x in cell κ, u0 x * φ 0 x)) := by
    have hterm : ∀ κ ∈ S_κ, volume.real (cell κ) * cellAvg (cell κ) u0 * cellAvg (cell κ) (φ 0) =
        cellAvg (cell κ) u0 * ∫ x in cell κ, φ 0 x := fun κ _ ↦ by
      rw [cellAvg_def, cellAvg_def]; have hvne := (hcell_pos κ).ne'; field_simp
    rw [hI0_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]; ring
  rw [hrew, abs_neg]
  calc |∑ κ ∈ S_κ, (cellAvg (cell κ) u0 * (∫ x in cell κ, φ 0 x) -
          ∫ x in cell κ, u0 x * φ 0 x)|
      ≤ ∑ κ ∈ S_κ, |cellAvg (cell κ) u0 * (∫ x in cell κ, φ 0 x) -
          ∫ x in cell κ, u0 x * φ 0 x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ κ ∈ S_κ, (2 * M_u * (M_grad * (C_diam * h)) * volume.real (cell κ)) :=
        Finset.sum_le_sum fun κ _ ↦
          cellAvg_swap_error (hcell_meas κ) (hcell_fin κ) (hcell_pos κ) hu0_meas hMu
            hu0_bdd (testFun_slice_contDiff hφ 0).continuous fun x hx y hy ↦
              (hφ_lip_x 0 x y).trans (mul_le_mul_of_nonneg_left (hcell_diam κ x hx y hy) hM_grad)
    _ = 2 * M_u * M_grad * C_diam * h * ∑ κ ∈ S_κ, volume.real (cell κ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun κ _ ↦ by ring
    _ ≤ 2 * M_u * M_grad * C_diam * h *
          volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) :=
        mul_le_mul_of_nonneg_left hvol_Sκ_le (by positivity)

private lemma temp_partB_psi_props
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    {h dt C_diam M_grad δ_t : ℝ} (hdt_pos : 0 < dt)
    (hcell_diam : ∀ κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ, ‖x - y‖ ≤ C_diam * h)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hdt_bd : ∀ t x, |deriv (fun s ↦ φ s x) t| ≤ M_grad)
    (hdt_osc : ∀ s t x y, max |s - t| ‖x - y‖ ≤ max dt (C_diam * h) →
      |deriv (fun τ ↦ φ τ x) s - deriv (fun τ ↦ φ τ y) t| ≤ δ_t) :
    let ψ : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x
    (∀ n x, ψ n x = ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), deriv (fun s ↦ φ s x) t) ∧
    (∀ n x, |ψ n x| ≤ M_grad * dt) ∧
    (∀ n κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ, |ψ n x - ψ n y| ≤ dt * δ_t) ∧
    (∀ n x, |ψ n x - ψ (n + 1) x| ≤ dt * δ_t) := by
  intro ψ
  have hψ_eq : ∀ n x, ψ n x =
      ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), deriv (fun s ↦ φ s x) t := fun n x ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ φ s x) (f' := fun s ↦ deriv (fun τ ↦ φ τ x) s)
      (fun s _ ↦ ((testFun_timeSlice_contDiff hφ x).differentiable one_ne_zero s).hasDerivAt)
      (((testFun_continuous_deriv_time hφ).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
  refine ⟨hψ_eq, fun n x ↦ ?_, fun n κ x hx y hy ↦ ?_, fun n x ↦ ?_⟩
  · rw [hψ_eq]
    have hdiff : ((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt = dt := by simp [Nat.cast_add]; ring
    calc |∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), deriv (fun s ↦ φ s x) t|
        = ‖∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), deriv (fun s ↦ φ s x) t‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ M_grad * |((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            simpa [Real.norm_eq_abs] using hdt_bd t x
      _ = M_grad * dt := by rw [hdiff, abs_of_pos hdt_pos]
  · have hdiff : ((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt = dt := by simp [Nat.cast_add]; ring
    have hint_x : IntervalIntegrable (fun t ↦ deriv (fun s ↦ φ s x) t) volume
        ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) :=
      ((testFun_continuous_deriv_time hφ).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hint_y : IntervalIntegrable (fun t ↦ deriv (fun s ↦ φ s y) t) volume
        ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) :=
      ((testFun_continuous_deriv_time hφ).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [hψ_eq n x, hψ_eq n y, ← intervalIntegral.integral_sub hint_x hint_y]
    calc |∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
            (deriv (fun s ↦ φ s x) t - deriv (fun s ↦ φ s y) t)|
        = ‖∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
            (deriv (fun s ↦ φ s x) t - deriv (fun s ↦ φ s y) t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ δ_t * |((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs]; refine hdt_osc t t x y ?_
            rw [sub_self, abs_zero]
            exact max_le (le_trans (by positivity) (le_max_left _ _))
              ((hcell_diam κ x hx y hy).trans (le_max_right _ _))
      _ = dt * δ_t := by rw [hdiff, abs_of_pos hdt_pos, mul_comm]
  · have hdiff : ((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt = dt := by simp [Nat.cast_add]; ring
    have hshift : ∫ t in (((n + 1 : ℕ) : ℝ) * dt)..(((n + 2 : ℕ) : ℝ) * dt),
          deriv (fun s ↦ φ s x) t =
        ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), deriv (fun s ↦ φ s x) (t + dt) := by
      have h := intervalIntegral.integral_comp_add_right (fun t ↦ deriv (fun s ↦ φ s x) t) dt
        (a := (n : ℝ) * dt) (b := ((n + 1 : ℕ) : ℝ) * dt)
      have ha : (n : ℝ) * dt + dt = ((n + 1 : ℕ) : ℝ) * dt := by simp [Nat.cast_add]; ring
      have hb : ((n + 1 : ℕ) : ℝ) * dt + dt = ((n + 2 : ℕ) : ℝ) * dt := by
        simp [Nat.cast_add]; ring
      rw [ha, hb] at h; exact h.symm
    have hint1 : IntervalIntegrable (fun t ↦ deriv (fun s ↦ φ s x) t) volume
        ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) :=
      ((testFun_continuous_deriv_time hφ).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t ↦ deriv (fun s ↦ φ s x) (t + dt)) volume
        ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt) :=
      ((testFun_continuous_deriv_time hφ).comp
        ((continuous_id.add continuous_const).prodMk continuous_const)).intervalIntegrable _ _
    rw [hψ_eq n x, hψ_eq (n + 1) x, hshift, ← intervalIntegral.integral_sub hint1 hint2]
    calc |∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
            (deriv (fun s ↦ φ s x) t - deriv (fun s ↦ φ s x) (t + dt))|
        = ‖∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt),
            (deriv (fun s ↦ φ s x) t - deriv (fun s ↦ φ s x) (t + dt))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ δ_t * |((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs]; refine hdt_osc t (t + dt) x x ?_
            rw [sub_add_cancel_left, abs_neg, abs_of_pos hdt_pos, sub_self, norm_zero]
            exact max_le (le_max_left _ _) (le_trans (by positivity) (le_max_left _ _))
      _ = dt * δ_t := by rw [hdiff, abs_of_pos hdt_pos, mul_comm]

private lemma temp_partB_I_time_eq
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_cover : ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell κ)
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    {dt M_u M_grad R_p : ℝ} (hdt_pos : 0 < dt) (hMu : 0 ≤ M_u)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hdt_bd : ∀ t x, |deriv (fun s ↦ φ s x) t| ≤ M_grad)
    (hdt_zero : ∀ t x, max |t| ‖x‖ > R_p → deriv (fun s ↦ φ s x) t = 0)
    {N_act : ℕ} (hN_ge : R_p ≤ (N_act : ℝ) * dt)
    {S_κ : Finset K}
    (hSκ_cover : ∀ κ, ((cell κ) ∩ Metric.closedBall 0 R_p).Nonempty → κ ∈ S_κ)
    (hψ_eq_int : ∀ n x, φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x =
      ∫ t in ((n : ℝ) * dt)..(((n + 1 : ℕ) : ℝ) * dt), deriv (fun s ↦ φ s x) t) :
    -(∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        piecewiseTimeApprox dt u_h t x * deriv (fun s ↦ φ s x) t) =
      -(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ, ∫ x in cell κ,
        u_h n x * (φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x)) := by
  let ψ : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x
  let B_X : Set (Fin d → ℝ) := Metric.closedBall 0 (R_p + 1)
  have hBX_fin : volume B_X ≠ ⊤ :=
    (isCompact_closedBall (0 : Fin d → ℝ) (R_p + 1)).measure_lt_top.ne
  let g_t : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦
    piecewiseTimeApprox dt u_h t x * deriv (fun s ↦ φ s x) t
  have hgt_zero_t : ∀ t ≥ (N_act + 1 : ℕ) * dt, ∀ x, g_t t x = 0 := fun t ht x ↦ by
    have ht1 : R_p < t := by
      have : (N_act : ℝ) * dt < ((N_act + 1 : ℕ) : ℝ) * dt := by
        rw [Nat.cast_add, Nat.cast_one]; nlinarith
      linarith
    simp [g_t, hdt_zero t x (lt_of_lt_of_le (lt_of_lt_of_le ht1 (le_abs_self t)) (le_max_left _ _))]
  have hgt_zero_x : ∀ t, ∀ x ∉ B_X, g_t t x = 0 := fun t x hx ↦ by
    have hx1 : R_p + 1 < ‖x‖ := by simpa [B_X, Metric.mem_closedBall, dist_zero_right] using hx
    simp [g_t, hdt_zero t x (lt_of_lt_of_le (by linarith) (le_max_right _ _))]
  have hgt_int_x : ∀ t, Integrable (g_t t) volume := fun t ↦ by
    have heq : Set.indicator B_X (g_t t) = g_t t := by
      funext x; by_cases hx : x ∈ B_X
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hgt_zero_x t x hx]
    rw [← heq, integrable_indicator_iff measurableSet_closedBall]
    have hdt_cont : Continuous (fun x ↦ deriv (fun s ↦ φ s x) t) :=
      (testFun_continuous_deriv_time hφ).comp (continuous_const.prodMk continuous_id)
    refine (integrableOn_const (C := M_u * M_grad) hBX_fin).mono'
      ((hu_h_meas (Nat.floor (t / dt))).mul hdt_cont.aestronglyMeasurable).restrict
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hu_h_bdd _ x) (hdt_bd t x) (abs_nonneg _) hMu
  have hIt_int : IntegrableOn (fun t ↦ ∫ x, g_t t x) (Set.Ioi (0 : ℝ)) volume := by
    let B_T : Set (ℝ × (Fin d → ℝ)) := Set.Ioo 0 (((N_act + 1 : ℕ) : ℝ) * dt) ×ˢ B_X
    have hBT_meas : MeasurableSet B_T := measurableSet_Ioo.prod measurableSet_closedBall
    have hBT_fin : ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) B_T ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))) hBX_fin
    have hmeas_g : AEStronglyMeasurable (Function.uncurry g_t)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      (aestronglyMeasurable_piecewiseTimeApprox (dt := dt) hu_h_meas).mul
        (testFun_continuous_deriv_time hφ).aestronglyMeasurable
    have hind : Set.indicator B_T (Function.uncurry g_t) =ᵐ[(volume.restrict (Set.Ioi 0)).prod
        volume] Function.uncurry g_t := by
      have hae_t : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
          0 < p.1 := QuasiMeasurePreserving.ae
        Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae_t] with p hp0
      by_cases hpB : p ∈ B_T
      · simp [Set.indicator_of_mem hpB]
      · rw [Set.indicator_of_notMem hpB]
        simp only [B_T, Set.mem_prod, Set.mem_Ioo, hp0, true_and, not_and] at hpB
        by_cases hlt : p.1 < ((N_act + 1 : ℕ) : ℝ) * dt
        · exact (hgt_zero_x p.1 p.2 (hpB hlt)).symm
        · exact (hgt_zero_t p.1 (not_lt.mp hlt) p.2).symm
    have hprod_int : Integrable (Function.uncurry g_t)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      rw [← integrable_congr hind, integrable_indicator_iff hBT_meas]
      refine (integrableOn_const (C := M_u * M_grad) hBT_fin).mono' hmeas_g.restrict
        (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, g_t]; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hu_h_bdd _ p.2) (hdt_bd p.1 p.2) (abs_nonneg _) hMu
    exact hprod_int.integral_prod_left
  have hvan : ∫ t in Set.Ioi (0 : ℝ), ∫ x, g_t t x =
      ∫ t in Set.Ioo (0 : ℝ) (((N_act + 1 : ℕ) : ℝ) * dt), ∫ x, g_t t x := by
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 (((N_act + 1 : ℕ) : ℝ) * dt) =
        Set.Ioo 0 (((N_act + 1 : ℕ) : ℝ) * dt) := Set.inter_eq_right.mpr fun _ h ↦ h.1
    rw [← hinter, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioi (Eventually.of_forall fun t ht ↦ ?_)
    by_cases hlt : t < ((N_act + 1 : ℕ) : ℝ) * dt
    · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht, hlt⟩)]
    · rw [Set.indicator_of_notMem (fun (hm : t ∈ Set.Ioo 0 (((N_act + 1 : ℕ) : ℝ) * dt)) ↦
        hlt (Set.mem_Ioo.mp hm).2)]
      have hz : (fun x ↦ g_t t x) = 0 := funext fun x ↦ hgt_zero_t t (not_lt.mp hlt) x
      rw [hz]; simp
  rw [show -(∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
      piecewiseTimeApprox dt u_h t x * deriv (fun s ↦ φ s x) t) =
      -(∫ t in Set.Ioi (0 : ℝ), ∫ x, g_t t x) from rfl,
    hvan, slab_split_integral hdt_pos hIt_int (N_act + 1)]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  let I_n : Set ℝ := Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)
  have hIn_fin : volume I_n ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hstep1 : ∀ t ∈ I_n, ∫ x, g_t t x =
      ∑ κ ∈ S_κ, ∫ x in cell κ, u_h n x * deriv (fun s ↦ φ s x) t := fun t ht ↦ by
    have hEq_fun : g_t t = fun x ↦ u_h n x * deriv (fun s ↦ φ s x) t := funext fun x ↦ by
      simp only [g_t, piecewiseTimeApprox_eq_of_mem_Ico hdt_pos u_h ⟨ht.1.le, ht.2⟩ x]
    rw [hEq_fun]
    exact (sum_cells_eq_integral hcell_meas hcell_disj hcell_cover hSκ_cover
      (hEq_fun ▸ hgt_int_x t) fun x hx ↦ by
        have hgt : R_p < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        rw [hdt_zero t x (lt_of_lt_of_le hgt (le_max_right _ _)), mul_zero]).symm
  rw [setIntegral_congr_fun measurableSet_Ioo hstep1]
  have hprod_mk : ∀ κ, Integrable (fun p : ℝ × (Fin d → ℝ) ↦
        u_h n p.2 * deriv (fun s ↦ φ s p.2) p.1)
      ((volume.restrict I_n).prod (volume.restrict (cell κ))) := fun κ ↦ by
    have : IsFiniteMeasure (volume.restrict I_n) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hIn_fin.lt_top⟩
    have : IsFiniteMeasure (volume.restrict (cell κ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hcell_fin κ).lt_top⟩
    refine (integrable_const (M_u * M_grad)).mono'
      (((hu_h_meas n).restrict.comp_snd (μ := volume.restrict I_n)).mul
        (testFun_continuous_deriv_time hφ).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hu_h_bdd n p.2) (hdt_bd p.1 p.2) (abs_nonneg _) hMu
  rw [MeasureTheory.integral_finsetSum _ fun κ _ ↦ (hprod_mk κ).integral_prod_left]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [integral_integral_swap (hprod_mk κ)]
  refine setIntegral_congr_fun (hcell_meas κ) fun x _ ↦ ?_
  dsimp only; rw [integral_const_mul]; congr 1
  have hle : (n : ℝ) * dt ≤ ((n + 1 : ℕ) : ℝ) * dt :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hdt_pos.le
  dsimp only [I_n]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    ← hψ_eq_int n x]

private lemma temp_partB_TM_error
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {dt M_u R_p δ_t : ℝ} (hMu : 0 ≤ M_u) (hδt_nn : 0 ≤ δ_t)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {N_act : ℕ} (hN1_dt_le : ((N_act + 1 : ℕ) : ℝ) * dt ≤ R_p + 2)
    (hRp2_nn : 0 ≤ R_p + 2) {S_κ : Finset K}
    (hSκ_in : ∀ κ ∈ S_κ, cell κ ⊆ Metric.closedBall 0 (R_p + 1))
    (hvol_Sκ_le : ∑ κ ∈ S_κ, volume.real (cell κ) ≤
      volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)))
    (hψ_osc_x : ∀ n κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ,
      |(φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x) -
       (φ (((n + 1 : ℕ) : ℝ) * dt) y - φ ((n : ℝ) * dt) y)| ≤ dt * δ_t) :
    let φBar : ℕ → K → ℝ := fun n κ ↦ cellAvg (cell κ) (φ ((n : ℝ) * dt))
    let ψ : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x
    |-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
        volume.real (cell κ) * cellAvg (cell κ) (u_h (n + 1)) * (φBar (n + 1) κ - φBar n κ)) -
      (-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ, ∫ x in cell κ, u_h (n + 1) x * ψ n x))| ≤
      2 * M_u * δ_t * (R_p + 2) * volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) := by
  intro φBar ψ
  have hT_eq : -(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
        volume.real (cell κ) * cellAvg (cell κ) (u_h (n + 1)) * (φBar (n + 1) κ - φBar n κ)) =
      -(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
        cellAvg (cell κ) (u_h (n + 1)) * ∫ x in cell κ, ψ n x) := by
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun κ hκ ↦ ?_
    have hint1 : IntegrableOn (φ (((n + 1 : ℕ) : ℝ) * dt)) (cell κ) volume :=
      ((testFun_slice_contDiff hφ _).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Fin d → ℝ) (R_p + 1))).mono_set (hSκ_in κ hκ)
    have hint0 : IntegrableOn (φ ((n : ℝ) * dt)) (cell κ) volume :=
      ((testFun_slice_contDiff hφ _).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Fin d → ℝ) (R_p + 1))).mono_set (hSκ_in κ hκ)
    have hsub_avg : φBar (n + 1) κ - φBar n κ =
        (volume.real (cell κ))⁻¹ * ∫ x in cell κ, ψ n x := by
      dsimp only [φBar, ψ]
      rw [cellAvg_def, cellAvg_def, ← mul_sub, ← integral_sub hint1 hint0]
    rw [hsub_avg]; have hvne := (hcell_pos κ).ne'; field_simp
  have hrew : -(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
        volume.real (cell κ) * cellAvg (cell κ) (u_h (n + 1)) * (φBar (n + 1) κ - φBar n κ)) -
      (-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ, ∫ x in cell κ, u_h (n + 1) x * ψ n x)) =
      -(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
        (cellAvg (cell κ) (u_h (n + 1)) * (∫ x in cell κ, ψ n x) -
          ∫ x in cell κ, u_h (n + 1) x * ψ n x)) := by
    rw [hT_eq]; simp_rw [Finset.sum_sub_distrib]; ring
  rw [hrew, abs_neg]
  calc |∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
          (cellAvg (cell κ) (u_h (n + 1)) * (∫ x in cell κ, ψ n x) -
            ∫ x in cell κ, u_h (n + 1) x * ψ n x)|
      ≤ ∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
          |cellAvg (cell κ) (u_h (n + 1)) * (∫ x in cell κ, ψ n x) -
            ∫ x in cell κ, u_h (n + 1) x * ψ n x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun n _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
          (2 * M_u * (dt * δ_t) * volume.real (cell κ)) :=
        Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun κ _ ↦
          cellAvg_swap_error (hcell_meas κ) (hcell_fin κ) (hcell_pos κ) (hu_h_meas (n + 1))
            hMu (hu_h_bdd (n + 1))
            ((testFun_slice_contDiff hφ _).continuous.sub
              (testFun_slice_contDiff hφ _).continuous)
            (hψ_osc_x n κ)
    _ = 2 * M_u * δ_t * (((N_act + 1 : ℕ) : ℝ) * dt) * ∑ κ ∈ S_κ, volume.real (cell κ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun κ _ ↦ by ring
    _ ≤ 2 * M_u * δ_t * (R_p + 2) * volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) := by
        gcongr

private lemma temp_partB_MI_error
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    {dt M_u M_grad R_p δ_t : ℝ} (hdt_pos : 0 < dt)
    (hMu : 0 ≤ M_u) (hM_grad : 0 ≤ M_grad) (hδt_nn : 0 ≤ δ_t)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0)
    {N_act : ℕ} (hN_ge : R_p ≤ (N_act : ℝ) * dt)
    (hN_le2 : (N_act : ℝ) * dt ≤ R_p + 2) (hRp2_nn : 0 ≤ R_p + 2) {S_κ : Finset K}
    (hvol_Sκ_le : ∑ κ ∈ S_κ, volume.real (cell κ) ≤
      volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)))
    (hψ_bd : ∀ n x, |φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x| ≤ M_grad * dt)
    (hψ_osc_t : ∀ n x, |(φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x) -
        (φ (((n + 2 : ℕ) : ℝ) * dt) x - φ (((n + 1 : ℕ) : ℝ) * dt) x)| ≤ dt * δ_t) :
    let ψ : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x
    |-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ, ∫ x in cell κ, u_h (n + 1) x * ψ n x) -
      (-(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ, ∫ x in cell κ, u_h n x * ψ n x))| ≤
      M_u * M_grad * dt * volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) +
      M_u * δ_t * (R_p + 2) * volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) := by
  intro ψ
  let c_seq : ℕ → ℝ := fun n ↦ ∑ κ ∈ S_κ, ∫ x in cell κ, u_h n x * ψ n x
  let d_seq : ℕ → ℝ := fun n ↦ ∑ κ ∈ S_κ, ∫ x in cell κ, u_h (n + 1) x * ψ n x
  have hd_top : d_seq N_act = 0 := by
    refine Finset.sum_eq_zero fun κ _ ↦ ?_
    have hψN : ∀ x, ψ N_act x = 0 := fun x ↦ by
      have h1 : φ (((N_act + 1 : ℕ) : ℝ) * dt) x = 0 := hφ_supp _ x <|
        le_trans (by
          have : (N_act : ℝ) * dt ≤ ((N_act + 1 : ℕ) : ℝ) * dt :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N_act) hdt_pos.le
          linarith [le_abs_self (((N_act + 1 : ℕ) : ℝ) * dt)]) (le_max_left _ _)
      have h0 : φ ((N_act : ℝ) * dt) x = 0 := hφ_supp _ x <|
        le_trans (le_trans hN_ge (le_abs_self ((N_act : ℝ) * dt))) (le_max_left _ _)
      dsimp only [ψ]; rw [h1, h0, sub_self]
    simp [hψN]
  have hshift_eq : -(∑ n ∈ Finset.range (N_act + 1), d_seq n) -
      (-(∑ n ∈ Finset.range (N_act + 1), c_seq n)) =
      c_seq 0 - ∑ n ∈ Finset.range N_act, (d_seq n - c_seq (n + 1)) := by
    have h1 : ∑ n ∈ Finset.range (N_act + 1), d_seq n = ∑ n ∈ Finset.range N_act, d_seq n := by
      rw [Finset.sum_range_succ, hd_top, add_zero]
    have h2 : ∑ n ∈ Finset.range (N_act + 1), c_seq n =
        (∑ n ∈ Finset.range N_act, c_seq (n + 1)) + c_seq 0 := Finset.sum_range_succ' c_seq N_act
    rw [h1, h2, Finset.sum_sub_distrib]; ring
  change |-(∑ n ∈ Finset.range (N_act + 1), d_seq n) -
    (-(∑ n ∈ Finset.range (N_act + 1), c_seq n))| ≤ _
  rw [hshift_eq]
  have hc0 : |c_seq 0| ≤
      M_u * M_grad * dt * volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) := by
    calc |c_seq 0|
        ≤ ∑ κ ∈ S_κ, |∫ x in cell κ, u_h 0 x * ψ 0 x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ κ ∈ S_κ, (M_u * (M_grad * dt) * volume.real (cell κ)) := by
          refine Finset.sum_le_sum fun κ _ ↦ ?_
          have hψ0_cont : Continuous (ψ 0) :=
            (testFun_slice_contDiff hφ _).continuous.sub (testFun_slice_contDiff hφ _).continuous
          have hint : IntegrableOn (fun x ↦ |u_h 0 x * ψ 0 x|) (cell κ) volume := by
            have h0 : Integrable (fun x ↦ u_h 0 x * ψ 0 x) (volume.restrict (cell κ)) :=
              (integrableOn_const (C := M_u * (M_grad * dt)) (hcell_fin κ)).mono'
                ((hu_h_meas 0).mul hψ0_cont.aestronglyMeasurable).restrict
                (Eventually.of_forall fun x ↦ by
                  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                  exact mul_le_mul (hu_h_bdd 0 x) (hψ_bd 0 x) (abs_nonneg _) hMu)
            change Integrable (fun x ↦ |u_h 0 x * ψ 0 x|) (volume.restrict (cell κ))
            simpa [Real.norm_eq_abs] using h0.norm
          calc |∫ x in cell κ, u_h 0 x * ψ 0 x|
              ≤ ∫ x in cell κ, |u_h 0 x * ψ 0 x| := by
                simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (f := fun x ↦ u_h 0 x * ψ 0 x) (μ := volume.restrict (cell κ))
            _ ≤ ∫ _ in cell κ, (M_u * (M_grad * dt)) :=
                setIntegral_mono_on hint (integrableOn_const (hcell_fin κ)) (hcell_meas κ)
                  fun x _ ↦ by
                    rw [abs_mul]; exact mul_le_mul (hu_h_bdd 0 x) (hψ_bd 0 x) (abs_nonneg _) hMu
            _ = M_u * (M_grad * dt) * volume.real (cell κ) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = M_u * M_grad * dt * ∑ κ ∈ S_κ, volume.real (cell κ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun κ _ ↦ by ring
      _ ≤ M_u * M_grad * dt * volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) :=
          mul_le_mul_of_nonneg_left hvol_Sκ_le (by positivity)
  have hdiff_sum : |∑ n ∈ Finset.range N_act, (d_seq n - c_seq (n + 1))| ≤
      M_u * δ_t * (R_p + 2) * volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) := by
    have hstep_n : ∀ n, |d_seq n - c_seq (n + 1)| ≤
        M_u * (dt * δ_t) * ∑ κ ∈ S_κ, volume.real (cell κ) := fun n ↦ by
      dsimp only [d_seq, c_seq]; rw [← Finset.sum_sub_distrib]
      calc |∑ κ ∈ S_κ, ((∫ x in cell κ, u_h (n + 1) x * ψ n x) -
              ∫ x in cell κ, u_h (n + 1) x * ψ (n + 1) x)|
          ≤ ∑ κ ∈ S_κ, |(∫ x in cell κ, u_h (n + 1) x * ψ n x) -
              ∫ x in cell κ, u_h (n + 1) x * ψ (n + 1) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ κ ∈ S_κ, (M_u * (dt * δ_t) * volume.real (cell κ)) := by
            refine Finset.sum_le_sum fun κ _ ↦ ?_
            have hint_mk : ∀ k, IntegrableOn (fun x ↦ u_h (n + 1) x * ψ k x) (cell κ) volume :=
              fun k ↦ (integrableOn_const (C := M_u * (M_grad * dt)) (hcell_fin κ)).mono'
                ((hu_h_meas (n + 1)).mul
                  ((testFun_slice_contDiff hφ _).continuous.sub
                    (testFun_slice_contDiff hφ _).continuous).aestronglyMeasurable).restrict
                (Eventually.of_forall fun x ↦ by
                  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                  exact mul_le_mul (hu_h_bdd (n + 1) x) (hψ_bd k x) (abs_nonneg _) hMu)
            rw [← integral_sub (hint_mk n) (hint_mk (n + 1))]
            have hfac : ∀ x, u_h (n + 1) x * ψ n x - u_h (n + 1) x * ψ (n + 1) x =
                u_h (n + 1) x * (ψ n x - ψ (n + 1) x) := fun x ↦ by ring
            have hint_abs : IntegrableOn
                (fun x ↦ |u_h (n + 1) x * (ψ n x - ψ (n + 1) x)|) (cell κ) volume := by
              have h0 : Integrable (fun x ↦ u_h (n + 1) x * (ψ n x - ψ (n + 1) x))
                  (volume.restrict (cell κ)) :=
                ((hint_mk n).sub (hint_mk (n + 1))).congr (Eventually.of_forall hfac)
              change Integrable (fun x ↦ |u_h (n + 1) x * (ψ n x - ψ (n + 1) x)|)
                (volume.restrict (cell κ))
              simpa [Real.norm_eq_abs] using h0.norm
            simp_rw [hfac]
            calc |∫ x in cell κ, u_h (n + 1) x * (ψ n x - ψ (n + 1) x)|
                ≤ ∫ x in cell κ, |u_h (n + 1) x * (ψ n x - ψ (n + 1) x)| := by
                  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                    (f := fun x ↦ u_h (n + 1) x * (ψ n x - ψ (n + 1) x))
                    (μ := volume.restrict (cell κ))
              _ ≤ ∫ _ in cell κ, (M_u * (dt * δ_t)) :=
                  setIntegral_mono_on hint_abs (integrableOn_const (hcell_fin κ)) (hcell_meas κ)
                    fun x _ ↦ by
                      rw [abs_mul]
                      exact mul_le_mul (hu_h_bdd (n + 1) x) (hψ_osc_t n x) (abs_nonneg _) hMu
              _ = M_u * (dt * δ_t) * volume.real (cell κ) := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ = M_u * (dt * δ_t) * ∑ κ ∈ S_κ, volume.real (cell κ) := by rw [Finset.mul_sum]
    calc |∑ n ∈ Finset.range N_act, (d_seq n - c_seq (n + 1))|
        ≤ ∑ n ∈ Finset.range N_act, |d_seq n - c_seq (n + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range N_act, (M_u * (dt * δ_t) * ∑ κ ∈ S_κ, volume.real (cell κ)) :=
          Finset.sum_le_sum fun n _ ↦ hstep_n n
      _ = M_u * δ_t * ((N_act : ℝ) * dt) * ∑ κ ∈ S_κ, volume.real (cell κ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ M_u * δ_t * (R_p + 2) * volume.real (Metric.closedBall (0 : Fin d → ℝ) (R_p + 1)) := by
          gcongr
  exact (abs_sub _ _).trans (add_le_add hc0 hdiff_sum)

/-- Temporal slab discretization error for the conservative scheme: compares the discrete temporal
summation-by-parts terms `T_init + T_time` with the continuous-time integral
`-(∫ u_h 0 * φ 0 + ∫_{t>0} ∫ U_h * ∂_t φ)` for a compactly supported $C^1$ test function `φ`. -/
theorem temporal_discretization_error
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_cover : ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell κ)
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {h dt C_diam M_u M_grad R_p δ_t : ℝ}
    (hh_pos : 0 < h) (hdt_pos : 0 < dt) (hC_diam : 0 ≤ C_diam)
    (hMu : 0 ≤ M_u) (hM_grad : 0 ≤ M_grad) (hδt_nn : 0 ≤ δ_t)
    (hcell_diam : ∀ κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ, ‖x - y‖ ≤ C_diam * h)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0)
    (hφ_grad_bd : ∀ t x, ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ ≤ M_grad)
    (hdt_osc : ∀ s t x y, max |s - t| ‖x - y‖ ≤ max dt (C_diam * h) →
      |deriv (fun τ ↦ φ τ x) s - deriv (fun τ ↦ φ τ y) t| ≤ δ_t)
    (hdt_le_1 : dt ≤ 1)
    {N_act : ℕ} (hN_ge : R_p ≤ (N_act : ℝ) * dt) (hN_le : (N_act : ℝ) * dt ≤ R_p + 1)
    {S_κ : Finset K}
    (hSκ_cover : ∀ κ, ((cell κ) ∩ Metric.closedBall 0 R_p).Nonempty → κ ∈ S_κ)
    (hSκ_in : ∀ κ ∈ S_κ, cell κ ⊆ Metric.closedBall 0 (R_p + 1)) :
    let B_X : Set (Fin d → ℝ) := Metric.closedBall 0 (R_p + 1)
    let φBar : ℕ → K → ℝ := fun n κ ↦ cellAvg (cell κ) (φ ((n : ℝ) * dt))
    let T_init : ℝ := -(∑ κ ∈ S_κ, volume.real (cell κ) * cellAvg (cell κ) (u_h 0) * φBar 0 κ)
    let T_time : ℝ := -(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
      volume.real (cell κ) * cellAvg (cell κ) (u_h (n + 1)) * (φBar (n + 1) κ - φBar n κ))
    let I_init : ℝ := -(∫ x : Fin d → ℝ, u_h 0 x * φ 0 x)
    let I_time : ℝ := -(∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
      piecewiseTimeApprox dt u_h t x * deriv (fun s ↦ φ s x) t)
    |(T_init + T_time) - (I_init + I_time)| ≤
      2 * M_u * M_grad * C_diam * h * volume.real B_X +
      M_u * M_grad * dt * volume.real B_X +
      3 * M_u * δ_t * (R_p + 2) * volume.real B_X := by
  intro B_X φBar T_init T_time I_init I_time
  have hBX_fin : volume B_X ≠ ⊤ :=
    (isCompact_closedBall (0 : Fin d → ℝ) (R_p + 1)).measure_lt_top.ne
  have hN_nn : (0 : ℝ) ≤ (N_act : ℝ) * dt := by positivity
  have hRp_nn : 0 ≤ R_p + 1 := by linarith
  have hvol_Sκ_le : ∑ κ ∈ S_κ, volume.real (cell κ) ≤ volume.real B_X :=
    sum_cell_volume_le hcell_meas hcell_disj hcell_fin hBX_fin hSκ_in
  have hφ_lip_x := testFun_lip_x hφ hM_grad hφ_grad_bd
  have hdt_bd := testFun_dt_bd_aux hφ hφ_grad_bd
  have hdt_zero := testFun_dt_zero_aux hφ_supp
  have hpartA : |T_init - I_init| ≤ 2 * M_u * M_grad * C_diam * h * volume.real B_X := by
    have h0 : φBar 0 = fun κ ↦ cellAvg (cell κ) (φ 0) := funext fun κ ↦ by simp [φBar]
    simpa [T_init, I_init, h0] using temp_partA_error hcell_meas hcell_disj hcell_cover hcell_fin
      hcell_pos hh_pos hC_diam hMu hM_grad hcell_diam (hu_h_meas 0) (hu_h_bdd 0) hφ hφ_supp
      hφ_lip_x hSκ_cover hvol_Sκ_le
  obtain ⟨hψ_eq_int, hψ_bd, hψ_osc_x, hψ_osc_t⟩ :=
    temp_partB_psi_props hdt_pos hcell_diam hφ hdt_bd hdt_osc
  have hI_time_eq := temp_partB_I_time_eq hcell_meas hcell_disj hcell_cover hcell_fin hdt_pos hMu
    hu_h_meas hu_h_bdd hφ hdt_bd hdt_zero hN_ge hSκ_cover hψ_eq_int
  let ψ : ℕ → (Fin d → ℝ) → ℝ := fun n x ↦ φ (((n + 1 : ℕ) : ℝ) * dt) x - φ ((n : ℝ) * dt) x
  let M_time : ℝ := -(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
    ∫ x in cell κ, u_h (n + 1) x * ψ n x)
  have hN1_dt_le : ((N_act + 1 : ℕ) : ℝ) * dt ≤ R_p + 2 := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
  have hRp2_nn : 0 ≤ R_p + 2 := by linarith
  have hN_le2 : (N_act : ℝ) * dt ≤ R_p + 2 := by linarith
  have hTM := temp_partB_TM_error hcell_meas hcell_fin hcell_pos hMu hδt_nn hu_h_meas
    hu_h_bdd hφ hN1_dt_le hRp2_nn hSκ_in hvol_Sκ_le hψ_osc_x
  have hMI := temp_partB_MI_error hcell_meas hcell_fin hdt_pos hMu hM_grad hδt_nn hu_h_meas
    hu_h_bdd hφ hφ_supp hN_ge hN_le2 hRp2_nn hvol_Sκ_le hψ_bd hψ_osc_t
  have hpartB : |T_time - I_time| ≤
      M_u * M_grad * dt * volume.real B_X + 3 * M_u * δ_t * (R_p + 2) * volume.real B_X := by
    have hI_time_eq' : I_time = -(∑ n ∈ Finset.range (N_act + 1), ∑ κ ∈ S_κ,
        ∫ x in cell κ, u_h n x * ψ n x) := hI_time_eq
    calc |T_time - I_time|
        = |(T_time - M_time) + (M_time - I_time)| := by ring_nf
      _ ≤ |T_time - M_time| + |M_time - I_time| := abs_add_le _ _
      _ ≤ _ := by rw [hI_time_eq']; linarith [hTM, hMI]
  calc |(T_init + T_time) - (I_init + I_time)|
      = |(T_init - I_init) + (T_time - I_time)| := by ring_nf
    _ ≤ |T_init - I_init| + |T_time - I_time| := abs_add_le _ _
    _ ≤ _ := by linarith

private lemma spat_grad_bd_aux {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) {M_grad : ℝ}
    (hφ_grad_bd : ∀ t x, ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ ≤ M_grad) :
    ∀ t x (i : Fin d), |fderiv ℝ (φ t) x (Pi.single i 1)| ≤ M_grad := fun t x i ↦ by
  rw [testFun_fderiv_space_eq hφ t x i]
  calc |fderiv ℝ (Function.uncurry φ) (t, x) (0, Pi.single i 1)|
      = ‖fderiv ℝ (Function.uncurry φ) (t, x) (0, Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ *
          ‖((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M_grad * 1 := by
        have hn1 : ‖((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))‖ = 1 := by
          simp [Prod.norm_def, Pi.norm_single]
        rw [hn1]; exact mul_le_mul_of_nonneg_right (hφ_grad_bd t x) zero_le_one
    _ = M_grad := mul_one _

private lemma spat_grad_zero_aux {φ : ℝ → (Fin d → ℝ) → ℝ} {R_p : ℝ}
    (hφ_supp : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0) :
    ∀ t x, max |t| ‖x‖ > R_p → ∀ i : Fin d, fderiv ℝ (φ t) x (Pi.single i 1) = 0 :=
  fun t x hgt i ↦ by
    have hzero_nhds : φ t =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : Fin d → ℝ | R_p < max |t| ‖y‖} :=
        isOpen_lt continuous_const (continuous_const.max continuous_norm)
      exact Filter.eventually_of_mem (hopen.mem_nhds hgt) fun y hy ↦ hφ_supp t y (le_of_lt hy)
    have hfd : fderiv ℝ (φ t) x = 0 := by simpa using hzero_nhds.fderiv_eq
    simp [hfd]

private lemma spat_div_split_aux
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_cover : ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell κ)
    {f : ℝ → (Fin d → ℝ)} {M_u M_f M_grad R_p dt : ℝ}
    (hdt_pos : 0 < dt) (hMf : 0 ≤ M_f)
    (hf_bdd : ∀ s, |s| ≤ M_u → ∀ i : Fin d, |f s i| ≤ M_f) (hf_cont : Continuous f)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hgrad_bd : ∀ t x (i : Fin d), |fderiv ℝ (φ t) x (Pi.single i 1)| ≤ M_grad)
    (hgrad_zero : ∀ t x, max |t| ‖x‖ > R_p → ∀ i : Fin d,
      fderiv ℝ (φ t) x (Pi.single i 1) = 0)
    {N_act : ℕ} (hN_ge : R_p ≤ (N_act : ℝ) * dt)
    {S_κ : Finset K}
    (hSκ_cover : ∀ κ, ((cell κ) ∩ Metric.closedBall 0 R_p).Nonempty → κ ∈ S_κ) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        ∑ i : Fin d, f (piecewiseTimeApprox dt u_h t x) i * fderiv ℝ (φ t) x (Pi.single i 1) =
      ∑ n ∈ Finset.range N_act,
        ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
          ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
            f (u_h n x) i * fderiv ℝ (φ t) x (Pi.single i 1) := by
  let B_X : Set (Fin d → ℝ) := Metric.closedBall 0 (R_p + 1)
  have hBX_fin : volume B_X ≠ ⊤ :=
    (isCompact_closedBall (0 : Fin d → ℝ) (R_p + 1)).measure_lt_top.ne
  let g_s : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦
    ∑ i : Fin d, f (piecewiseTimeApprox dt u_h t x) i * fderiv ℝ (φ t) x (Pi.single i 1)
  have hgs_bd : ∀ t x, |g_s t x| ≤ (d : ℝ) * M_f * M_grad := fun t x ↦ by
    calc |∑ i : Fin d, f (piecewiseTimeApprox dt u_h t x) i * fderiv ℝ (φ t) x (Pi.single i 1)|
        ≤ ∑ i : Fin d, |f (piecewiseTimeApprox dt u_h t x) i *
            fderiv ℝ (φ t) x (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (M_f * M_grad) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hf_bdd _ (hu_h_bdd _ x) i) (hgrad_bd t x i) (abs_nonneg _) hMf
      _ = (d : ℝ) * M_f * M_grad := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hgs_zero_t : ∀ t > (N_act : ℝ) * dt, ∀ x, g_s t x = 0 := fun t ht x ↦
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hgrad_zero t x (lt_of_lt_of_le (lt_of_le_of_lt hN_ge (lt_of_lt_of_le ht (le_abs_self t)))
        (le_max_left _ _)) i, mul_zero]
  have hgs_zero_x : ∀ t, ∀ x ∉ Metric.closedBall 0 R_p, g_s t x = 0 := fun t x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by
      have hgt : R_p < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [hgrad_zero t x (lt_of_lt_of_le hgt (le_max_right _ _)) i, mul_zero]
  have hgs_int_x : ∀ t, Integrable (g_s t) volume := fun t ↦ by
    have heq : Set.indicator B_X (g_s t) = g_s t := by
      funext x; by_cases hx : x ∈ B_X
      · simp [Set.indicator_of_mem hx]
      · have hx' : x ∉ Metric.closedBall (0 : Fin d → ℝ) R_p := fun hm ↦
          hx (Metric.closedBall_subset_closedBall (by linarith) hm)
        simp [Set.indicator_of_notMem hx, hgs_zero_x t x hx']
    rw [← heq, integrable_indicator_iff measurableSet_closedBall]
    have hmeas : AEStronglyMeasurable (g_s t) volume :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        ((continuous_apply i).comp hf_cont).comp_aestronglyMeasurable (hu_h_meas _) |>.mul
          ((testFun_continuous_fderiv_space hφ i).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    refine (integrableOn_const (C := (d : ℝ) * M_f * M_grad) hBX_fin).mono' hmeas.restrict
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgs_bd t x)
  have hIs_int : IntegrableOn (fun t ↦ ∫ x, g_s t x) (Set.Ioi (0 : ℝ)) volume := by
    let B_T : Set (ℝ × (Fin d → ℝ)) := Set.Ioo 0 ((N_act : ℝ) * dt) ×ˢ B_X
    have hBT_meas : MeasurableSet B_T := measurableSet_Ioo.prod measurableSet_closedBall
    have hBT_fin : ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) B_T ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))) hBX_fin
    have hmeas_gs : AEStronglyMeasurable (Function.uncurry g_s)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (((continuous_apply i).comp hf_cont).comp_aestronglyMeasurable
          (aestronglyMeasurable_piecewiseTimeApprox (dt := dt) hu_h_meas)).mul
          (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable
    have hind : Set.indicator B_T (Function.uncurry g_s) =ᵐ[(volume.restrict (Set.Ioi 0)).prod
        volume] Function.uncurry g_s := by
      have hae_t : ∀ᵐ p : ℝ × (Fin d → ℝ) ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume),
          0 < p.1 ∧ p.1 ≠ (N_act : ℝ) * dt :=
        QuasiMeasurePreserving.ae (p := fun t : ℝ ↦ 0 < t ∧ t ≠ (N_act : ℝ) * dt)
          (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioi (0 : ℝ)))
            (ν := (volume : Measure (Fin d → ℝ)))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi,
            ae_restrict_of_ae (show ∀ᵐ t : ℝ ∂volume, t ≠ (N_act : ℝ) * dt from by
              rw [ae_iff]; simp)] with t h1 h2 using ⟨h1, h2⟩)
      filter_upwards [hae_t] with p ⟨hp0, hpne⟩
      by_cases hpB : p ∈ B_T
      · simp [Set.indicator_of_mem hpB]
      · rw [Set.indicator_of_notMem hpB]
        simp only [B_T, Set.mem_prod, Set.mem_Ioo, hp0, true_and, not_and] at hpB
        by_cases hlt : p.1 < (N_act : ℝ) * dt
        · exact (hgs_zero_x p.1 p.2 (fun hm ↦
            hpB hlt (Metric.closedBall_subset_closedBall (by linarith) hm))).symm
        · exact (hgs_zero_t p.1 (lt_of_le_of_ne (not_lt.mp hlt) hpne.symm) p.2).symm
    have hprod_int : Integrable (Function.uncurry g_s)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      rw [← integrable_congr hind, integrable_indicator_iff hBT_meas]
      refine (integrableOn_const (C := (d : ℝ) * M_f * M_grad) hBT_fin).mono' hmeas_gs.restrict
        (Eventually.of_forall fun p ↦ by
          simpa [Function.uncurry, Real.norm_eq_abs] using hgs_bd p.1 p.2)
    exact hprod_int.integral_prod_left
  have hvan : ∫ t in Set.Ioi (0 : ℝ), ∫ x, g_s t x =
      ∫ t in Set.Ioo (0 : ℝ) ((N_act : ℝ) * dt), ∫ x, g_s t x := by
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 ((N_act : ℝ) * dt) =
        Set.Ioo 0 ((N_act : ℝ) * dt) := Set.inter_eq_right.mpr fun _ h ↦ h.1
    rw [← hinter, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ (N_act : ℝ) * dt from by
      rw [ae_iff]; simp] with t htne ht
    by_cases hlt : t < (N_act : ℝ) * dt
    · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht, hlt⟩)]
    · rw [Set.indicator_of_notMem (fun (hm : t ∈ Set.Ioo 0 ((N_act : ℝ) * dt)) ↦
        hlt (Set.mem_Ioo.mp hm).2)]
      have hz : (fun x ↦ g_s t x) = 0 :=
        funext fun x ↦ hgs_zero_t t (lt_of_le_of_ne (not_lt.mp hlt) htne.symm) x
      change ∫ x, g_s t x = 0; rw [hz]; simp
  change ∫ t in Set.Ioi (0 : ℝ), ∫ x, g_s t x = _
  rw [hvan, slab_split_integral hdt_pos hIs_int N_act]
  refine Finset.sum_congr rfl fun n _ ↦ setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hEq_fun : g_s t = fun x ↦ ∑ i : Fin d, f (u_h n x) i * fderiv ℝ (φ t) x (Pi.single i 1) :=
    funext fun x ↦ by
      simp only [g_s, piecewiseTimeApprox_eq_of_mem_Ico hdt_pos u_h ⟨ht.1.le, ht.2⟩ x]
  rw [hEq_fun]
  exact (sum_cells_eq_integral hcell_meas hcell_disj hcell_cover hSκ_cover
    (hEq_fun ▸ hgs_int_x t)
    (fun x hx ↦ by rw [← congrFun hEq_fun x]; exact hgs_zero_x t x hx)).symm

private lemma spat_cell_pt_bound
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {f : ℝ → (Fin d → ℝ)} {M_u M_f M_grad dt δ_g δ_f ε_f : ℝ}
    (hMf : 0 ≤ M_f) (hδf_pos : 0 < δ_f) (hεf_nn : 0 ≤ ε_f)
    (hf_bdd : ∀ s, |s| ≤ M_u → ∀ i : Fin d, |f s i| ≤ M_f)
    (hf_uc : ∀ s t, |s| ≤ M_u → |t| ≤ M_u → |s - t| < δ_f → ∀ i : Fin d, |f s i - f t i| ≤ ε_f)
    (hf_cont : Continuous f)
    {u_n : (Fin d → ℝ) → ℝ} (hu_meas : AEStronglyMeasurable u_n volume)
    (hu_bdd : ∀ x, |u_n x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hgrad_bd : ∀ t x (i : Fin d), |fderiv ℝ (φ t) x (Pi.single i 1)| ≤ M_grad)
    (hdt_grad_osc : ∀ s t x, |s - t| ≤ dt → ∀ i : Fin d,
      |fderiv ℝ (φ s) x (Pi.single i 1) - fderiv ℝ (φ t) x (Pi.single i 1)| ≤ δ_g)
    {n : ℕ} {t : ℝ} (ht_dist : |(n : ℝ) * dt - t| ≤ dt) (κ : K) :
    |(∫ x in cell κ, ∑ i : Fin d,
        f (cellAvg (cell κ) u_n) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
      ∫ x in cell κ, ∑ i : Fin d, f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)| ≤
      (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * volume.real (cell κ) +
      (d : ℝ) * M_grad * (2 * M_f / δ_f) * ∫ x in cell κ, |u_n x - cellAvg (cell κ) u_n| := by
  have huBar_bdd : |cellAvg (cell κ) u_n| ≤ M_u :=
    abs_cellAvg_le (hcell_meas κ) (hcell_fin κ) (hcell_pos κ) hu_meas hu_bdd
  have hint1 : IntegrableOn (fun x ↦ ∑ i : Fin d,
      f (cellAvg (cell κ) u_n) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1))
      (cell κ) volume :=
    (integrableOn_const (C := (d : ℝ) * M_f * M_grad) (hcell_fin κ)).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        aestronglyMeasurable_const.mul ((testFun_continuous_fderiv_space hφ i).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable).restrict
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ i : Fin d, f (cellAvg (cell κ) u_n) i *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)|
            ≤ ∑ i : Fin d, |f (cellAvg (cell κ) u_n) i *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, (M_f * M_grad) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hf_bdd _ huBar_bdd i) (hgrad_bd _ x i) (abs_nonneg _) hMf
          _ = (d : ℝ) * M_f * M_grad := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hint2 : IntegrableOn (fun x ↦ ∑ i : Fin d,
      f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)) (cell κ) volume :=
    (integrableOn_const (C := (d : ℝ) * M_f * M_grad) (hcell_fin κ)).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (((continuous_apply i).comp hf_cont).comp_aestronglyMeasurable hu_meas).mul
          ((testFun_continuous_fderiv_space hφ i).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable).restrict
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ i : Fin d, f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)|
            ≤ ∑ i : Fin d, |f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, (M_f * M_grad) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hf_bdd _ (hu_bdd x) i) (hgrad_bd t x i) (abs_nonneg _) hMf
          _ = (d : ℝ) * M_f * M_grad := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  rw [← integral_sub hint1 hint2]
  have hdev_int : IntegrableOn (fun x ↦ |u_n x - cellAvg (cell κ) u_n|) (cell κ) volume :=
    (integrableOn_const (C := 2 * M_u) (hcell_fin κ)).mono'
      (by simpa [Real.norm_eq_abs] using (hu_meas.sub aestronglyMeasurable_const).norm.restrict)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hu_bdd x, huBar_bdd]))
  have hdiff_abs_int : IntegrableOn (fun x ↦
      |(∑ i : Fin d, f (cellAvg (cell κ) u_n) i *
          fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
        ∑ i : Fin d, f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)|) (cell κ) volume := by
    change Integrable _ (volume.restrict (cell κ))
    simpa [Real.norm_eq_abs] using (hint1.sub hint2).norm
  calc |∫ x in cell κ, ((∑ i : Fin d, f (cellAvg (cell κ) u_n) i *
            fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
          ∑ i : Fin d, f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1))|
      ≤ ∫ x in cell κ, |(∑ i : Fin d, f (cellAvg (cell κ) u_n) i *
            fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
          ∑ i : Fin d, f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (cell κ))
          (f := fun x ↦ (∑ i : Fin d, f (cellAvg (cell κ) u_n) i *
              fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
            ∑ i : Fin d, f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1))
    _ ≤ ∫ x in cell κ, ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) +
          (d : ℝ) * M_grad * (2 * M_f / δ_f) * |u_n x - cellAvg (cell κ) u_n|) := by
        refine setIntegral_mono_on hdiff_abs_int
          ((integrableOn_const (hcell_fin κ)).add (hdev_int.const_mul _)) (hcell_meas κ)
          fun x _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        calc |∑ i : Fin d, (f (cellAvg (cell κ) u_n) i *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
              f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1))|
            ≤ ∑ i : Fin d, |f (cellAvg (cell κ) u_n) i *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
              f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, (M_f * δ_g + M_grad * (ε_f +
                (2 * M_f / δ_f) * |u_n x - cellAvg (cell κ) u_n|)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hsplit : f (cellAvg (cell κ) u_n) i *
                    fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                  f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1) =
                f (cellAvg (cell κ) u_n) i *
                    (fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                      fderiv ℝ (φ t) x (Pi.single i 1)) +
                  (f (cellAvg (cell κ) u_n) i - f (u_n x) i) *
                    fderiv ℝ (φ t) x (Pi.single i 1) := by ring
              have hf_diff : |f (cellAvg (cell κ) u_n) i - f (u_n x) i| ≤
                  ε_f + (2 * M_f / δ_f) * |u_n x - cellAvg (cell κ) u_n| := by
                by_cases hlt : |cellAvg (cell κ) u_n - u_n x| < δ_f
                · have h1 := hf_uc _ _ huBar_bdd (hu_bdd x) hlt i
                  have hnn : 0 ≤ (2 * M_f / δ_f) * |u_n x - cellAvg (cell κ) u_n| := by positivity
                  linarith
                · have hge : δ_f ≤ |u_n x - cellAvg (cell κ) u_n| := by
                    rw [abs_sub_comm]; exact not_lt.mp hlt
                  have h1 : |f (cellAvg (cell κ) u_n) i - f (u_n x) i| ≤ 2 * M_f :=
                    (abs_sub _ _).trans (by linarith [hf_bdd _ huBar_bdd i, hf_bdd _ (hu_bdd x) i])
                  have h2 : 2 * M_f ≤ (2 * M_f / δ_f) * |u_n x - cellAvg (cell κ) u_n| := by
                    rw [div_mul_eq_mul_div, le_div_iff₀ hδf_pos]
                    exact mul_le_mul_of_nonneg_left hge (by positivity)
                  linarith
              rw [hsplit]
              calc |f (cellAvg (cell κ) u_n) i *
                      (fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                        fderiv ℝ (φ t) x (Pi.single i 1)) +
                    (f (cellAvg (cell κ) u_n) i - f (u_n x) i) *
                      fderiv ℝ (φ t) x (Pi.single i 1)|
                  ≤ |f (cellAvg (cell κ) u_n) i| *
                      |fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                        fderiv ℝ (φ t) x (Pi.single i 1)| +
                    |f (cellAvg (cell κ) u_n) i - f (u_n x) i| *
                      |fderiv ℝ (φ t) x (Pi.single i 1)| := by
                    simpa [abs_mul] using abs_add_le
                      (f (cellAvg (cell κ) u_n) i *
                        (fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                          fderiv ℝ (φ t) x (Pi.single i 1)))
                      ((f (cellAvg (cell κ) u_n) i - f (u_n x) i) *
                        fderiv ℝ (φ t) x (Pi.single i 1))
                _ ≤ M_f * δ_g + (ε_f + (2 * M_f / δ_f) *
                      |u_n x - cellAvg (cell κ) u_n|) * M_grad :=
                    add_le_add
                      (mul_le_mul (hf_bdd _ huBar_bdd i) (hdt_grad_osc _ t x ht_dist i)
                        (abs_nonneg _) hMf)
                      (mul_le_mul hf_diff (hgrad_bd t x i) (abs_nonneg _) (by positivity))
                _ = _ := by ring
          _ = (d : ℝ) * (M_f * δ_g + M_grad * ε_f) +
                (d : ℝ) * M_grad * (2 * M_f / δ_f) * |u_n x - cellAvg (cell κ) u_n| := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * volume.real (cell κ) +
          (d : ℝ) * M_grad * (2 * M_f / δ_f) * ∫ x in cell κ, |u_n x - cellAvg (cell κ) u_n| := by
        rw [integral_add (integrableOn_const (hcell_fin κ)) (hdev_int.const_mul _),
          setIntegral_const, smul_eq_mul, integral_const_mul, mul_comm (volume.real (cell κ))]

private lemma spat_slab_error_aux
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {f : ℝ → (Fin d → ℝ)} {M_u M_f M_grad dt δ_g δ_f ε_f : ℝ}
    (hdt_pos : 0 < dt) (hMf : 0 ≤ M_f)
    (hδf_pos : 0 < δ_f) (hεf_nn : 0 ≤ ε_f)
    (hf_bdd : ∀ s, |s| ≤ M_u → ∀ i : Fin d, |f s i| ≤ M_f)
    (hf_uc : ∀ s t, |s| ≤ M_u → |t| ≤ M_u → |s - t| < δ_f → ∀ i : Fin d, |f s i - f t i| ≤ ε_f)
    (hf_cont : Continuous f)
    {u_n : (Fin d → ℝ) → ℝ} (hu_meas : AEStronglyMeasurable u_n volume)
    (hu_bdd : ∀ x, |u_n x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hgrad_bd : ∀ t x (i : Fin d), |fderiv ℝ (φ t) x (Pi.single i 1)| ≤ M_grad)
    (hdt_grad_osc : ∀ s t x, |s - t| ≤ dt → ∀ i : Fin d,
      |fderiv ℝ (φ s) x (Pi.single i 1) - fderiv ℝ (φ t) x (Pi.single i 1)| ≤ δ_g)
    (S_κ : Finset K) (n : ℕ) :
    |dt * (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
        f (cellAvg (cell κ) u_n) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
      ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
        ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)| ≤
      dt * ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ∑ κ ∈ S_κ, volume.real (cell κ)) +
      dt * ((d : ℝ) * M_grad * (2 * M_f / δ_f) *
        ∑ κ ∈ S_κ, ∫ x in cell κ, |u_n x - cellAvg (cell κ) u_n|) := by
  let I_n : Set ℝ := Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)
  have hIn_fin : volume I_n ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hvol_In : volume.real I_n = dt := by
    rw [Measure.real, Real.volume_Ioo]
    have hsub : ((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt = dt := by simp [Nat.cast_add]; ring
    rw [hsub, ENNReal.toReal_ofReal hdt_pos.le]
  let C_n : ℝ := ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
    f (cellAvg (cell κ) u_n) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)
  let F_n : ℝ → ℝ := fun t ↦ ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
    f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)
  have hFn_int : IntegrableOn F_n I_n volume := by
    refine MeasureTheory.integrable_finsetSum _ fun κ _ ↦ ?_
    have : IsFiniteMeasure (volume.restrict I_n) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hIn_fin.lt_top⟩
    have : IsFiniteMeasure (volume.restrict (cell κ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hcell_fin κ).lt_top⟩
    have hprod : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ ∑ i : Fin d,
          f (u_n p.2) i * fderiv ℝ (φ p.1) p.2 (Pi.single i 1))
        ((volume.restrict I_n).prod (volume.restrict (cell κ))) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ ∑ i : Fin d,
            f (u_n p.2) i * fderiv ℝ (φ p.1) p.2 (Pi.single i 1))
          ((volume.restrict I_n).prod (volume.restrict (cell κ))) :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (((continuous_apply i).comp hf_cont).comp_aestronglyMeasurable
            (hu_meas.restrict.comp_snd (μ := volume.restrict I_n))).mul
            (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable
      refine (integrable_const ((d : ℝ) * M_f * M_grad)).mono' hmeas
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |∑ i : Fin d, f (u_n p.2) i * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)|
          ≤ ∑ i : Fin d, |f (u_n p.2) i * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (M_f * M_grad) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hf_bdd _ (hu_bdd p.2) i) (hgrad_bd p.1 p.2 i) (abs_nonneg _) hMf
        _ = (d : ℝ) * M_f * M_grad := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hprod.integral_prod_left
  have hrew : dt * C_n - ∫ t in I_n, F_n t = ∫ t in I_n, (C_n - F_n t) := by
    rw [integral_sub (integrableOn_const hIn_fin) hFn_int, setIntegral_const, smul_eq_mul, hvol_In]
  change |dt * C_n - ∫ t in I_n, F_n t| ≤ _
  rw [hrew]
  have hpt_t : ∀ t ∈ I_n, |C_n - F_n t| ≤
      ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ∑ κ ∈ S_κ, volume.real (cell κ)) +
      ((d : ℝ) * M_grad * (2 * M_f / δ_f) *
        ∑ κ ∈ S_κ, ∫ x in cell κ, |u_n x - cellAvg (cell κ) u_n|) := fun t ht ↦ by
    have ht_dist : |(n : ℝ) * dt - t| ≤ dt := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)]
      have hsub : ((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt = dt := by simp [Nat.cast_add]; ring
      linarith [ht.2]
    dsimp only [C_n, F_n]; rw [← Finset.sum_sub_distrib]
    calc |∑ κ ∈ S_κ, ((∫ x in cell κ, ∑ i : Fin d,
              f (cellAvg (cell κ) u_n) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
            ∫ x in cell κ, ∑ i : Fin d, f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1))|
        ≤ ∑ κ ∈ S_κ, |(∫ x in cell κ, ∑ i : Fin d,
              f (cellAvg (cell κ) u_n) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
            ∫ x in cell κ, ∑ i : Fin d, f (u_n x) i * fderiv ℝ (φ t) x (Pi.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ κ ∈ S_κ, ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * volume.real (cell κ) +
            (d : ℝ) * M_grad * (2 * M_f / δ_f) * ∫ x in cell κ, |u_n x - cellAvg (cell κ) u_n|) :=
          Finset.sum_le_sum fun κ _ ↦ spat_cell_pt_bound hcell_meas hcell_fin hcell_pos hMf hδf_pos
            hεf_nn hf_bdd hf_uc hf_cont hu_meas hu_bdd hφ hgrad_bd hdt_grad_osc ht_dist κ
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have habs_int : IntegrableOn (fun t ↦ |C_n - F_n t|) I_n volume := by
    change Integrable (fun t ↦ |C_n - F_n t|) (volume.restrict I_n)
    simpa [Real.norm_eq_abs] using ((integrableOn_const hIn_fin).sub hFn_int).norm
  calc |∫ t in I_n, (C_n - F_n t)|
      ≤ ∫ t in I_n, |C_n - F_n t| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun t ↦ C_n - F_n t) (μ := volume.restrict I_n)
    _ ≤ ∫ _ in I_n, (((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ∑ κ ∈ S_κ, volume.real (cell κ)) +
          ((d : ℝ) * M_grad * (2 * M_f / δ_f) *
            ∑ κ ∈ S_κ, ∫ x in cell κ, |u_n x - cellAvg (cell κ) u_n|)) :=
        setIntegral_mono_on habs_int (integrableOn_const hIn_fin) measurableSet_Ioo hpt_t
    _ = _ := by rw [setIntegral_const, smul_eq_mul, hvol_In, mul_add]

/-- Spatial divergence discretization error: compares the discrete cell-averaged flux divergence
`∑_{n < N_act} dt ∑_{κ ∈ S_κ} ∫_{cell κ} f(uBar n κ) · ∇φ(n dt, x)` with the continuous-time
integral `∫_{t>0} ∫ f(U_h(t, x)) · ∇φ(t, x)` using uniform continuity of `f` on `[-M_u, M_u]`,
uniform continuity of `∇φ` on time slabs, and the cell-average $L^1$ deviation sum. -/
theorem spatial_divergence_error
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_cover : ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell κ)
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {f : ℝ → (Fin d → ℝ)} {M_u M_f M_grad R_p dt δ_g δ_f ε_f : ℝ}
    (hdt_pos : 0 < dt) (hMf : 0 ≤ M_f) (hM_grad : 0 ≤ M_grad)
    (hδg_nn : 0 ≤ δ_g) (hδf_pos : 0 < δ_f) (hεf_nn : 0 ≤ ε_f)
    (hf_bdd : ∀ s, |s| ≤ M_u → ∀ i : Fin d, |f s i| ≤ M_f)
    (hf_uc : ∀ s t, |s| ≤ M_u → |t| ≤ M_u → |s - t| < δ_f → ∀ i : Fin d, |f s i - f t i| ≤ ε_f)
    (hf_cont : Continuous f)
    {u_h : ℕ → (Fin d → ℝ) → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, |u_h n x| ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0)
    (hφ_grad_bd : ∀ t x, ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ ≤ M_grad)
    (hdt_grad_osc : ∀ s t x, |s - t| ≤ dt → ∀ i : Fin d,
      |fderiv ℝ (φ s) x (Pi.single i 1) - fderiv ℝ (φ t) x (Pi.single i 1)| ≤ δ_g)
    {N_act : ℕ} (hN_ge : R_p ≤ (N_act : ℝ) * dt) (hN_le : (N_act : ℝ) * dt ≤ R_p + 1)
    {S_κ : Finset K}
    (hSκ_cover : ∀ κ, ((cell κ) ∩ Metric.closedBall 0 R_p).Nonempty → κ ∈ S_κ)
    (hSκ_in : ∀ κ ∈ S_κ, cell κ ⊆ Metric.closedBall 0 (R_p + 1)) :
    let B_X : Set (Fin d → ℝ) := Metric.closedBall 0 (R_p + 1)
    let T_div : ℝ := ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
      ∫ x in cell κ, ∑ i : Fin d,
        f (cellAvg (cell κ) (u_h n)) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)
    let I_div : ℝ := ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
      ∑ i : Fin d, f (piecewiseTimeApprox dt u_h t x) i * fderiv ℝ (φ t) x (Pi.single i 1)
    |T_div - I_div| ≤
      (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * (R_p + 1) * volume.real B_X +
      (d : ℝ) * M_grad * (2 * M_f / δ_f) *
        ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
          ∫ x in cell κ, |u_h n x - cellAvg (cell κ) (u_h n)| := by
  intro B_X T_div I_div
  have hBX_fin : volume B_X ≠ ⊤ :=
    (isCompact_closedBall (0 : Fin d → ℝ) (R_p + 1)).measure_lt_top.ne
  have hvol_Sκ_le : ∑ κ ∈ S_κ, volume.real (cell κ) ≤ volume.real B_X :=
    sum_cell_volume_le hcell_meas hcell_disj hcell_fin hBX_fin hSκ_in
  have hgrad_bd := spat_grad_bd_aux hφ hφ_grad_bd
  have hgrad_zero := spat_grad_zero_aux hφ_supp
  have hI_div_split := spat_div_split_aux hcell_meas hcell_disj hcell_cover hdt_pos hMf hf_bdd
    hf_cont hu_h_meas hu_h_bdd hφ hgrad_bd hgrad_zero hN_ge hSκ_cover
  have hslab_bound : ∀ n ∈ Finset.range N_act,
      |dt * (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (cellAvg (cell κ) (u_h n)) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
        ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
          ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
            f (u_h n x) i * fderiv ℝ (φ t) x (Pi.single i 1)| ≤
      dt * ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ∑ κ ∈ S_κ, volume.real (cell κ)) +
      dt * ((d : ℝ) * M_grad * (2 * M_f / δ_f) *
        ∑ κ ∈ S_κ, ∫ x in cell κ, |u_h n x - cellAvg (cell κ) (u_h n)|) := fun n _ ↦
    spat_slab_error_aux hcell_meas hcell_fin hcell_pos hdt_pos hMf hδf_pos hεf_nn
      hf_bdd hf_uc hf_cont (hu_h_meas n) (hu_h_bdd n) hφ hgrad_bd hdt_grad_osc S_κ n
  have hN_nn : (0 : ℝ) ≤ (N_act : ℝ) * dt := by positivity
  have hRp1_nn : 0 ≤ R_p + 1 := by linarith
  have hI_div_split' : I_div = ∑ n ∈ Finset.range N_act,
      ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
        ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (u_h n x) i * fderiv ℝ (φ t) x (Pi.single i 1) := hI_div_split
  rw [hI_div_split']
  dsimp only [T_div]
  rw [← Finset.sum_sub_distrib]
  calc |∑ n ∈ Finset.range N_act,
          (dt * (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
            f (cellAvg (cell κ) (u_h n)) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
          ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
            ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
              f (u_h n x) i * fderiv ℝ (φ t) x (Pi.single i 1))|
      ≤ ∑ n ∈ Finset.range N_act,
          |dt * (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
            f (cellAvg (cell κ) (u_h n)) i * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
          ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
            ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
              f (u_h n x) i * fderiv ℝ (φ t) x (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N_act,
          (dt * ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ∑ κ ∈ S_κ, volume.real (cell κ)) +
          dt * ((d : ℝ) * M_grad * (2 * M_f / δ_f) *
            ∑ κ ∈ S_κ, ∫ x in cell κ, |u_h n x - cellAvg (cell κ) (u_h n)|)) :=
        Finset.sum_le_sum hslab_bound
    _ = (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ((N_act : ℝ) * dt) *
          (∑ κ ∈ S_κ, volume.real (cell κ)) +
        (d : ℝ) * M_grad * (2 * M_f / δ_f) *
          ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
            ∫ x in cell κ, |u_h n x - cellAvg (cell κ) (u_h n)| := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    _ ≤ (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * (R_p + 1) * volume.real B_X +
        (d : ℝ) * M_grad * (2 * M_f / δ_f) *
          ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
            ∫ x in cell κ, |u_h n x - cellAvg (cell κ) (u_h n)| := by gcongr

/-- Uniform oscillation bound for $\partial_t \varphi$ on compactly supported $C^1$ test functions
given a modulus `hrd` of `fderiv ℝ (Function.uncurry φ)`. -/
theorem testFun_deriv_time_osc {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) {r_d δ_d dt Ch : ℝ}
    (hrd : ∀ ⦃a b : ℝ × (Fin d → ℝ)⦄, dist a b < r_d →
      dist (fderiv ℝ (Function.uncurry φ) a) (fderiv ℝ (Function.uncurry φ) b) < δ_d)
    (hdt_lt : dt < r_d) (hCh_lt : Ch < r_d) :
    ∀ s t x y, max |s - t| ‖x - y‖ ≤ max dt Ch →
      |deriv (fun τ ↦ φ τ x) s - deriv (fun τ ↦ φ τ y) t| ≤ δ_d := fun s t x y hdist ↦ by
  have hlt : dist (s, x) (t, y) < r_d := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact lt_of_le_of_lt hdist (max_lt hdt_lt hCh_lt)
  rw [testFun_deriv_time_eq hφ s x, testFun_deriv_time_eq hφ t y, ← sub_apply]
  calc |(fderiv ℝ (Function.uncurry φ) (s, x) -
          fderiv ℝ (Function.uncurry φ) (t, y)) (1, 0)|
      = ‖(fderiv ℝ (Function.uncurry φ) (s, x) -
          fderiv ℝ (Function.uncurry φ) (t, y)) (1, 0)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (Function.uncurry φ) (s, x) -
          fderiv ℝ (Function.uncurry φ) (t, y)‖ * ‖((1 : ℝ), (0 : Fin d → ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ δ_d * 1 := by
        have hn1 : ‖((1 : ℝ), (0 : Fin d → ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [hn1, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (hrd hlt).le zero_le_one
    _ = δ_d := mul_one _

/-- Uniform temporal oscillation bound for $\partial_{x_i} \varphi$ given a modulus `hrd` of
`fderiv ℝ (Function.uncurry φ)`. -/
theorem testFun_fderiv_space_osc {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) {r_d δ_d dt : ℝ}
    (hrd : ∀ ⦃a b : ℝ × (Fin d → ℝ)⦄, dist a b < r_d →
      dist (fderiv ℝ (Function.uncurry φ) a) (fderiv ℝ (Function.uncurry φ) b) < δ_d)
    (hdt_lt : dt < r_d) :
    ∀ s t x, |s - t| ≤ dt → ∀ i : Fin d,
      |fderiv ℝ (φ s) x (Pi.single i 1) - fderiv ℝ (φ t) x (Pi.single i 1)| ≤ δ_d :=
  fun s t x hdist i ↦ by
    have hlt : dist (s, x) (t, x) < r_d := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact lt_of_le_of_lt hdist hdt_lt
    rw [testFun_fderiv_space_eq hφ s x i, testFun_fderiv_space_eq hφ t x i, ← sub_apply]
    calc |(fderiv ℝ (Function.uncurry φ) (s, x) -
            fderiv ℝ (Function.uncurry φ) (t, x)) (0, Pi.single i 1)|
        = ‖(fderiv ℝ (Function.uncurry φ) (s, x) -
            fderiv ℝ (Function.uncurry φ) (t, x)) (0, Pi.single i 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (Function.uncurry φ) (s, x) -
            fderiv ℝ (Function.uncurry φ) (t, x)‖ *
            ‖((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ δ_d * 1 := by
          have hn1 : ‖((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))‖ = 1 := by
            simp [Prod.norm_def, Pi.norm_single]
          rw [hn1, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hrd hlt).le zero_le_one
      _ = δ_d := mul_one _

/-- Active finite cell set covering `closedBall 0 R_p` together with its `1`-ring neighborhood and
swap-paired facets when `C_diam * h < 1 / 4`. -/
theorem active_cells_of_local_fin {K : Type*}
    {cell : K → Set (Fin d → ℝ)} (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {E : K → Type*} {swap : (Σ κ : K, E κ) → (Σ κ : K, E κ)}
    {hneigh : K → Finset K} {C_diam h R_p : ℝ} (hCh_lt : C_diam * h < 1 / 4)
    (hcell_diam : ∀ κ, ∀ x ∈ cell κ, ∀ y ∈ cell κ, ‖x - y‖ ≤ C_diam * h)
    (hswap_near : ∀ z : Σ κ : K, E κ,
      ∀ x ∈ cell z.1, ∀ y ∈ cell (swap z).1, ‖x - y‖ ≤ 2 * C_diam * h)
    (hcell_local_fin : ∀ R : ℝ,
      ∃ S : Finset K, ∀ κ, ((cell κ) ∩ Metric.closedBall 0 R).Nonempty → κ ∈ S)
    (hneigh_near : ∀ κ, ∀ κ' ∈ hneigh κ,
      ∀ x ∈ cell κ, ∀ y ∈ cell κ', ‖x - y‖ ≤ C_diam * h)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ_zero : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0) :
    ∃ S_κ : Finset K,
      (∀ κ, ((cell κ) ∩ Metric.closedBall 0 R_p).Nonempty → κ ∈ S_κ) ∧
      (∀ κ ∈ S_κ, cell κ ⊆ Metric.closedBall 0 (R_p + 1)) ∧
      (∀ κ ∈ S_κ, ∀ κ' ∈ hneigh κ, cell κ' ⊆ Metric.closedBall 0 (R_p + 1 + 1)) ∧
      (∀ κ ∉ S_κ, ∀ t, ∀ x ∈ cell κ, φ t x = 0) ∧
      (∀ z : Σ κ : K, E κ, z.1 ∉ S_κ → ∀ t, ∀ y ∈ cell (swap z).1, φ t y = 0) := by
  classical
  obtain ⟨S_raw, hS_raw⟩ := hcell_local_fin (R_p + 1)
  let S_κ : Finset K := S_raw.filter fun κ ↦
    ((cell κ) ∩ Metric.closedBall 0 (R_p + 1 / 2)).Nonempty
  have hSκ_half : ∀ κ, ((cell κ) ∩ Metric.closedBall 0 (R_p + 1 / 2)).Nonempty → κ ∈ S_κ :=
    fun κ hne ↦ Finset.mem_filter.mpr ⟨hS_raw κ (by
      obtain ⟨x, hx1, hx2⟩ := hne
      exact ⟨x, hx1, Metric.closedBall_subset_closedBall (by linarith) hx2⟩), hne⟩
  refine ⟨S_κ, fun κ ⟨x, hx1, hx2⟩ ↦ hSκ_half κ ⟨x, hx1, Metric.closedBall_subset_closedBall
      (by linarith) hx2⟩, ?_, ?_, ?_, ?_⟩
  · intro κ hκ y hy
    obtain ⟨x, hx1, hx2⟩ := (Finset.mem_filter.mp hκ).2
    have hxnorm : ‖x‖ ≤ R_p + 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx2
    have hdist : ‖y - x‖ ≤ C_diam * h := hcell_diam κ y hy x hx1
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
    linarith
  · intro κ hκ κ' hκ' y hy
    obtain ⟨x, hx1, hx2⟩ := (Finset.mem_filter.mp hκ).2
    have hxnorm : ‖x‖ ≤ R_p + 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx2
    have hdist : ‖x - y‖ ≤ C_diam * h := hneigh_near κ κ' hκ' x hx1 y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      have := norm_sub_le x (x - y); rw [sub_sub_cancel] at this; linarith
    linarith
  · intro κ hκ t x hx
    apply hφ_zero t x
    have hx_out : x ∉ Metric.closedBall 0 (R_p + 1 / 2) := fun hm ↦ hκ (hSκ_half κ ⟨x, hx, hm⟩)
    have hgt : R_p + 1 / 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_out
    exact le_trans (by linarith) (le_max_right _ _)
  · intro z hz t y hy
    have hne : (cell z.1).Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
      have := hcell_pos z.1; rw [hne, measureReal_empty] at this; exact lt_irrefl 0 this
    obtain ⟨x, hx⟩ := hne
    have hx_out : x ∉ Metric.closedBall 0 (R_p + 1 / 2) := fun hm ↦ hz (hSκ_half z.1 ⟨x, hx, hm⟩)
    have hgt : R_p + 1 / 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_out
    have hdist : ‖x - y‖ ≤ 2 * C_diam * h := hswap_near z x hx y hy
    have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
    exact hφ_zero t y (le_trans (by linarith) (le_max_right _ _))

end PolytopalDiscretization

end NumericalAnalysis.FiniteVolume
