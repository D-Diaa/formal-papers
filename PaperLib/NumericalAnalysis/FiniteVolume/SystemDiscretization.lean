module

public import PaperLib.NumericalAnalysis.FiniteVolume.PolytopalOscillation
public import PaperLib.NumericalAnalysis.FiniteVolume.SystemWeakConservation
public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation

import PaperLib.NumericalAnalysis.FiniteVolume.PolytopalDiscretization
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Polytopal Spatial Discretization Bounds for Conservation-Law Systems

Reusable spatial flux-divergence discretization error bounds for $N$-component systems of
hyperbolic conservation laws $\partial_t u + \sum_{i=1}^d \partial_{x_i} f_i(u) = 0$ on
shape-regular polytopal partitions of `Fin d → ℝ` with state space `Fin N → ℝ`, extending
`PaperLib.NumericalAnalysis.FiniteVolume.PolytopalDiscretization`.

## Main declarations

- `NumericalAnalysis.FiniteVolume.system_spatial_divergence_error`:
  spatial divergence discretization error on polytopal partitions for vector fluxes
  `f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)` at each component `r : Fin N`.
- `NumericalAnalysis.FiniteVolume.system_flux_gauss_green_error`:
  Gauss–Green numerical-flux cancellation and cell-oscillation error bound for $N$-component
  conservative schemes on shape-regular polytopal partitions.
-/

public section

open MeasureTheory Set Filter Topology
open PaperLib.NumericalAnalysis.FiniteVolume

namespace NumericalAnalysis.FiniteVolume

section SystemDiscretization

variable {N d : ℕ}

private lemma sys_slab_split_integral {dt : ℝ} (hdt_pos : 0 < dt) {F : ℝ → ℝ}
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
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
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
    · refine measure_mono_null (t := ∅) (fun _ ⟨ht1, ht2⟩ ↦ ?_) (by simp)
      have hk_le : (k : ℝ) * dt ≤ ((k + 1 : ℕ) : ℝ) * dt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hdt_pos.le
      have h0_le : (0 : ℝ) ≤ (k : ℝ) * dt := by positivity
      rcases ht1 with h1 | h2
      · exact ht2 ⟨h1.1, lt_of_lt_of_le h1.2 hk_le⟩
      · exact ht2 ⟨lt_of_le_of_lt h0_le h2.1, h2.2⟩

private lemma sys_spat_grad_bd_aux {φ : ℝ → (Fin d → ℝ) → ℝ}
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

private lemma sys_spat_grad_zero_aux {φ : ℝ → (Fin d → ℝ) → ℝ} {R_p : ℝ}
    (hφ_supp : ∀ t x, max |t| ‖x‖ ≥ R_p → φ t x = 0) :
    ∀ t x, max |t| ‖x‖ > R_p → ∀ i : Fin d, fderiv ℝ (φ t) x (Pi.single i 1) = 0 :=
  fun t x hgt i ↦ by
    have hzero_nhds : φ t =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : Fin d → ℝ | R_p < max |t| ‖y‖} :=
        isOpen_lt continuous_const (continuous_const.max continuous_norm)
      exact Filter.eventually_of_mem (hopen.mem_nhds hgt) fun y hy ↦ hφ_supp t y (le_of_lt hy)
    have hfd : fderiv ℝ (φ t) x = 0 := by simpa using hzero_nhds.fderiv_eq
    simp [hfd]

private lemma sys_spat_div_split_aux
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_cover : ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell κ)
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (r : Fin N) {M_u M_f M_grad R_p dt : ℝ}
    (hdt_pos : 0 < dt) (hMf : 0 ≤ M_f)
    (hf_bdd : ∀ v, ‖v‖ ≤ M_u → ∀ (i : Fin d) (q : Fin N), |f v i q| ≤ M_f)
    (hf_cont : Continuous f)
    {u_h : ℕ → (Fin d → ℝ) → Fin N → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, ‖u_h n x‖ ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hgrad_bd : ∀ t x (i : Fin d), |fderiv ℝ (φ t) x (Pi.single i 1)| ≤ M_grad)
    (hgrad_zero : ∀ t x, max |t| ‖x‖ > R_p → ∀ i : Fin d,
      fderiv ℝ (φ t) x (Pi.single i 1) = 0)
    {N_act : ℕ} (hN_ge : R_p ≤ (N_act : ℝ) * dt)
    {S_κ : Finset K}
    (hSκ_cover : ∀ κ, ((cell κ) ∩ Metric.closedBall 0 R_p).Nonempty → κ ∈ S_κ) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        ∑ i : Fin d, f (piecewiseTimeApproxVec dt u_h t x) i r *
          fderiv ℝ (φ t) x (Pi.single i 1) =
      ∑ n ∈ Finset.range N_act,
        ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
          ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
            f (u_h n x) i r * fderiv ℝ (φ t) x (Pi.single i 1) := by
  let B_X : Set (Fin d → ℝ) := Metric.closedBall 0 (R_p + 1)
  have hBX_fin : volume B_X ≠ ⊤ :=
    (isCompact_closedBall (0 : Fin d → ℝ) (R_p + 1)).measure_lt_top.ne
  let g_s : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦
    ∑ i : Fin d, f (piecewiseTimeApproxVec dt u_h t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)
  have hgs_bd : ∀ t x, |g_s t x| ≤ (d : ℝ) * M_f * M_grad := fun t x ↦ by
    calc |∑ i : Fin d, f (piecewiseTimeApproxVec dt u_h t x) i r *
            fderiv ℝ (φ t) x (Pi.single i 1)|
        ≤ ∑ i : Fin d, |f (piecewiseTimeApproxVec dt u_h t x) i r *
            fderiv ℝ (φ t) x (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (M_f * M_grad) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hf_bdd _ (hu_h_bdd _ x) i r) (hgrad_bd t x i) (abs_nonneg _) hMf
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
        (((continuous_apply r).comp ((continuous_apply i).comp hf_cont)).comp_aestronglyMeasurable
          (hu_h_meas _)).mul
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
    have hvec_meas := aestronglyMeasurable_piecewiseTimeApproxVec (dt := dt) hu_h_meas
    have hmeas_gs : AEStronglyMeasurable (Function.uncurry g_s)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (((continuous_apply r).comp ((continuous_apply i).comp hf_cont)).comp_aestronglyMeasurable
          hvec_meas).mul (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable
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
  rw [hvan, sys_slab_split_integral hdt_pos hIs_int N_act]
  refine Finset.sum_congr rfl fun n _ ↦ setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hEq_fun : g_s t = fun x ↦ ∑ i : Fin d,
      f (u_h n x) i r * fderiv ℝ (φ t) x (Pi.single i 1) :=
    funext fun x ↦ by
      simp only [g_s, piecewiseTimeApproxVec_eq_of_mem_Ico hdt_pos u_h ⟨ht.1.le, ht.2⟩ x]
  rw [hEq_fun]
  exact (sum_cells_eq_integral hcell_meas hcell_disj hcell_cover hSκ_cover
    (hEq_fun ▸ hgs_int_x t)
    (fun x hx ↦ by rw [← congrFun hEq_fun x]; exact hgs_zero_x t x hx)).symm

private lemma sys_spat_cell_pt_bound
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (r : Fin N)
    {M_u M_f M_grad dt δ_g δ_f ε_f : ℝ}
    (hMf : 0 ≤ M_f) (hδf_pos : 0 < δ_f) (hεf_nn : 0 ≤ ε_f)
    (hf_bdd : ∀ v, ‖v‖ ≤ M_u → ∀ (i : Fin d) (q : Fin N), |f v i q| ≤ M_f)
    (hf_uc : ∀ v₁ v₂, ‖v₁‖ ≤ M_u → ‖v₂‖ ≤ M_u → ‖v₁ - v₂‖ < δ_f →
      ∀ (i : Fin d) (q : Fin N), |f v₁ i q - f v₂ i q| ≤ ε_f)
    (hf_cont : Continuous f)
    {u_n : (Fin d → ℝ) → Fin N → ℝ} (hu_meas : AEStronglyMeasurable u_n volume)
    (hu_bdd : ∀ x, ‖u_n x‖ ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hgrad_bd : ∀ t x (i : Fin d), |fderiv ℝ (φ t) x (Pi.single i 1)| ≤ M_grad)
    (hdt_grad_osc : ∀ s t x, |s - t| ≤ dt → ∀ i : Fin d,
      |fderiv ℝ (φ s) x (Pi.single i 1) - fderiv ℝ (φ t) x (Pi.single i 1)| ≤ δ_g)
    {n : ℕ} {t : ℝ} (ht_dist : |(n : ℝ) * dt - t| ≤ dt) (κ : K) :
    |(∫ x in cell κ, ∑ i : Fin d,
        f (cellAvgVec (cell κ) u_n) i r * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
      ∫ x in cell κ, ∑ i : Fin d, f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)| ≤
      (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * volume.real (cell κ) +
      (d : ℝ) * M_grad * (2 * M_f / δ_f) *
        ∫ x in cell κ, ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
  have huBar_bdd : ‖cellAvgVec (cell κ) u_n‖ ≤ M_u :=
    norm_cellAvgVec_le (hcell_meas κ) (hcell_fin κ) (hcell_pos κ) hu_meas hu_bdd
  have hint1 : IntegrableOn (fun x ↦ ∑ i : Fin d,
      f (cellAvgVec (cell κ) u_n) i r * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1))
      (cell κ) volume :=
    (integrableOn_const (C := (d : ℝ) * M_f * M_grad) (hcell_fin κ)).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        aestronglyMeasurable_const.mul ((testFun_continuous_fderiv_space hφ i).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable).restrict
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)|
            ≤ ∑ i : Fin d, |f (cellAvgVec (cell κ) u_n) i r *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, (M_f * M_grad) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hf_bdd _ huBar_bdd i r) (hgrad_bd _ x i) (abs_nonneg _) hMf
          _ = (d : ℝ) * M_f * M_grad := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hint2 : IntegrableOn (fun x ↦ ∑ i : Fin d,
      f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) (cell κ) volume :=
    (integrableOn_const (C := (d : ℝ) * M_f * M_grad) (hcell_fin κ)).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (((continuous_apply r).comp ((continuous_apply i).comp hf_cont)).comp_aestronglyMeasurable
          hu_meas).mul
          ((testFun_continuous_fderiv_space hφ i).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable).restrict
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ i : Fin d, f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)|
            ≤ ∑ i : Fin d, |f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, (M_f * M_grad) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hf_bdd _ (hu_bdd x) i r) (hgrad_bd t x i) (abs_nonneg _) hMf
          _ = (d : ℝ) * M_f * M_grad := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  rw [← integral_sub hint1 hint2]
  have hdev_int : IntegrableOn (fun x ↦ ‖u_n x - cellAvgVec (cell κ) u_n‖) (cell κ) volume :=
    (integrableOn_const (C := 2 * M_u) (hcell_fin κ)).mono'
      (hu_meas.sub aestronglyMeasurable_const).norm.restrict
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hu_bdd x, huBar_bdd]))
  have hdiff_abs_int : IntegrableOn (fun x ↦
      |(∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r *
          fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
        ∑ i : Fin d, f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)|) (cell κ) volume := by
    change Integrable _ (volume.restrict (cell κ))
    simpa [Real.norm_eq_abs] using (hint1.sub hint2).norm
  calc |∫ x in cell κ, ((∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r *
            fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
          ∑ i : Fin d, f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1))|
      ≤ ∫ x in cell κ, |(∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r *
            fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
          ∑ i : Fin d, f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := volume.restrict (cell κ))
          (f := fun x ↦ (∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r *
              fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
            ∑ i : Fin d, f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1))
    _ ≤ ∫ x in cell κ, ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) +
          (d : ℝ) * M_grad * (2 * M_f / δ_f) * ‖u_n x - cellAvgVec (cell κ) u_n‖) := by
        refine setIntegral_mono_on hdiff_abs_int
          ((integrableOn_const (hcell_fin κ)).add (hdev_int.const_mul _)) (hcell_meas κ)
          fun x _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        calc |∑ i : Fin d, (f (cellAvgVec (cell κ) u_n) i r *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
              f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1))|
            ≤ ∑ i : Fin d, |f (cellAvgVec (cell κ) u_n) i r *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
              f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, (M_f * δ_g + M_grad * (ε_f +
                (2 * M_f / δ_f) * ‖u_n x - cellAvgVec (cell κ) u_n‖)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hsplit : f (cellAvgVec (cell κ) u_n) i r *
                    fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                  f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1) =
                f (cellAvgVec (cell κ) u_n) i r *
                    (fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                      fderiv ℝ (φ t) x (Pi.single i 1)) +
                  (f (cellAvgVec (cell κ) u_n) i r - f (u_n x) i r) *
                    fderiv ℝ (φ t) x (Pi.single i 1) := by ring
              have hf_diff : |f (cellAvgVec (cell κ) u_n) i r - f (u_n x) i r| ≤
                  ε_f + (2 * M_f / δ_f) * ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
                by_cases hlt : ‖cellAvgVec (cell κ) u_n - u_n x‖ < δ_f
                · have h1 := hf_uc _ _ huBar_bdd (hu_bdd x) hlt i r
                  have hnn : 0 ≤ (2 * M_f / δ_f) * ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
                    positivity
                  linarith
                · have hge : δ_f ≤ ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
                    rw [norm_sub_rev]; exact not_lt.mp hlt
                  have h1 : |f (cellAvgVec (cell κ) u_n) i r - f (u_n x) i r| ≤ 2 * M_f :=
                    (abs_sub _ _).trans
                      (by linarith [hf_bdd _ huBar_bdd i r, hf_bdd _ (hu_bdd x) i r])
                  have h2 : 2 * M_f ≤ (2 * M_f / δ_f) * ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
                    rw [div_mul_eq_mul_div, le_div_iff₀ hδf_pos]
                    exact mul_le_mul_of_nonneg_left hge (by positivity)
                  linarith
              rw [hsplit]
              calc |f (cellAvgVec (cell κ) u_n) i r *
                      (fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                        fderiv ℝ (φ t) x (Pi.single i 1)) +
                    (f (cellAvgVec (cell κ) u_n) i r - f (u_n x) i r) *
                      fderiv ℝ (φ t) x (Pi.single i 1)|
                  ≤ |f (cellAvgVec (cell κ) u_n) i r| *
                      |fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                        fderiv ℝ (φ t) x (Pi.single i 1)| +
                    |f (cellAvgVec (cell κ) u_n) i r - f (u_n x) i r| *
                      |fderiv ℝ (φ t) x (Pi.single i 1)| := by
                    simpa [abs_mul] using abs_add_le
                      (f (cellAvgVec (cell κ) u_n) i r *
                        (fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1) -
                          fderiv ℝ (φ t) x (Pi.single i 1)))
                      ((f (cellAvgVec (cell κ) u_n) i r - f (u_n x) i r) *
                        fderiv ℝ (φ t) x (Pi.single i 1))
                _ ≤ M_f * δ_g + (ε_f + (2 * M_f / δ_f) *
                      ‖u_n x - cellAvgVec (cell κ) u_n‖) * M_grad :=
                    add_le_add
                      (mul_le_mul (hf_bdd _ huBar_bdd i r) (hdt_grad_osc _ t x ht_dist i)
                        (abs_nonneg _) hMf)
                      (mul_le_mul hf_diff (hgrad_bd t x i) (abs_nonneg _) (by positivity))
                _ = _ := by ring
          _ = (d : ℝ) * (M_f * δ_g + M_grad * ε_f) +
                (d : ℝ) * M_grad * (2 * M_f / δ_f) * ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * volume.real (cell κ) +
          (d : ℝ) * M_grad * (2 * M_f / δ_f) *
            ∫ x in cell κ, ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
        rw [integral_add (integrableOn_const (hcell_fin κ)) (hdev_int.const_mul _),
          setIntegral_const, smul_eq_mul, integral_const_mul, mul_comm (volume.real (cell κ))]

private lemma sys_spat_slab_error_aux
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (r : Fin N)
    {M_u M_f M_grad dt δ_g δ_f ε_f : ℝ}
    (hdt_pos : 0 < dt) (hMf : 0 ≤ M_f)
    (hδf_pos : 0 < δ_f) (hεf_nn : 0 ≤ ε_f)
    (hf_bdd : ∀ v, ‖v‖ ≤ M_u → ∀ (i : Fin d) (q : Fin N), |f v i q| ≤ M_f)
    (hf_uc : ∀ v₁ v₂, ‖v₁‖ ≤ M_u → ‖v₂‖ ≤ M_u → ‖v₁ - v₂‖ < δ_f →
      ∀ (i : Fin d) (q : Fin N), |f v₁ i q - f v₂ i q| ≤ ε_f)
    (hf_cont : Continuous f)
    {u_n : (Fin d → ℝ) → Fin N → ℝ} (hu_meas : AEStronglyMeasurable u_n volume)
    (hu_bdd : ∀ x, ‖u_n x‖ ≤ M_u)
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hgrad_bd : ∀ t x (i : Fin d), |fderiv ℝ (φ t) x (Pi.single i 1)| ≤ M_grad)
    (hdt_grad_osc : ∀ s t x, |s - t| ≤ dt → ∀ i : Fin d,
      |fderiv ℝ (φ s) x (Pi.single i 1) - fderiv ℝ (φ t) x (Pi.single i 1)| ≤ δ_g)
    (S_κ : Finset K) (n : ℕ) :
    |dt * (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
        f (cellAvgVec (cell κ) u_n) i r * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
      ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
        ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)| ≤
      dt * ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ∑ κ ∈ S_κ, volume.real (cell κ)) +
      dt * ((d : ℝ) * M_grad * (2 * M_f / δ_f) *
        ∑ κ ∈ S_κ, ∫ x in cell κ, ‖u_n x - cellAvgVec (cell κ) u_n‖) := by
  let I_n : Set ℝ := Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)
  have hIn_fin : volume I_n ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hvol_In : volume.real I_n = dt := by
    rw [Measure.real, Real.volume_Ioo]
    have hsub : ((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt = dt := by simp [Nat.cast_add]; ring
    rw [hsub, ENNReal.toReal_ofReal hdt_pos.le]
  let C_n : ℝ := ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
    f (cellAvgVec (cell κ) u_n) i r * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)
  let F_n : ℝ → ℝ := fun t ↦ ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
    f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)
  have hFn_int : IntegrableOn F_n I_n volume := by
    refine MeasureTheory.integrable_finsetSum _ fun κ _ ↦ ?_
    have : IsFiniteMeasure (volume.restrict I_n) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hIn_fin.lt_top⟩
    have : IsFiniteMeasure (volume.restrict (cell κ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hcell_fin κ).lt_top⟩
    have hprod : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ ∑ i : Fin d,
          f (u_n p.2) i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1))
        ((volume.restrict I_n).prod (volume.restrict (cell κ))) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ ∑ i : Fin d,
            f (u_n p.2) i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1))
          ((volume.restrict I_n).prod (volume.restrict (cell κ))) :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (((continuous_apply r).comp ((continuous_apply i).comp hf_cont)).comp_aestronglyMeasurable
            (hu_meas.restrict.comp_snd (μ := volume.restrict I_n))).mul
            (testFun_continuous_fderiv_space hφ i).aestronglyMeasurable
      refine (integrable_const ((d : ℝ) * M_f * M_grad)).mono' hmeas
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |∑ i : Fin d, f (u_n p.2) i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)|
          ≤ ∑ i : Fin d, |f (u_n p.2) i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (M_f * M_grad) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hf_bdd _ (hu_bdd p.2) i r) (hgrad_bd p.1 p.2 i) (abs_nonneg _) hMf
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
        ∑ κ ∈ S_κ, ∫ x in cell κ, ‖u_n x - cellAvgVec (cell κ) u_n‖) := fun t ht ↦ by
    have ht_dist : |(n : ℝ) * dt - t| ≤ dt := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)]
      have hsub : ((n + 1 : ℕ) : ℝ) * dt - (n : ℝ) * dt = dt := by simp [Nat.cast_add]; ring
      linarith [ht.2]
    dsimp only [C_n, F_n]; rw [← Finset.sum_sub_distrib]
    calc |∑ κ ∈ S_κ, ((∫ x in cell κ, ∑ i : Fin d,
              f (cellAvgVec (cell κ) u_n) i r * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
            ∫ x in cell κ, ∑ i : Fin d, f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1))|
        ≤ ∑ κ ∈ S_κ, |(∫ x in cell κ, ∑ i : Fin d,
              f (cellAvgVec (cell κ) u_n) i r * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
            ∫ x in cell κ, ∑ i : Fin d, f (u_n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ κ ∈ S_κ, ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * volume.real (cell κ) +
            (d : ℝ) * M_grad * (2 * M_f / δ_f) *
              ∫ x in cell κ, ‖u_n x - cellAvgVec (cell κ) u_n‖) :=
          Finset.sum_le_sum fun κ _ ↦ sys_spat_cell_pt_bound hcell_meas hcell_fin hcell_pos r hMf
            hδf_pos hεf_nn hf_bdd hf_uc hf_cont hu_meas hu_bdd hφ hgrad_bd hdt_grad_osc
            ht_dist κ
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
            ∑ κ ∈ S_κ, ∫ x in cell κ, ‖u_n x - cellAvgVec (cell κ) u_n‖)) :=
        setIntegral_mono_on habs_int (integrableOn_const hIn_fin) measurableSet_Ioo hpt_t
    _ = _ := by rw [setIntegral_const, smul_eq_mul, hvol_In, mul_add]

/-- Spatial divergence discretization error for $N$-component vector conservation laws at
component `r : Fin N`: compares the discrete cell-averaged flux divergence
`∑_{n < N_act} dt ∑_{κ ∈ S_κ} ∫_{cell κ} f(cellAvgVec (cell κ) (u_h n)) · ∇φ(n dt, x)`
against the continuous-time integral `∫_{t>0} ∫ f(U_h(t, x)) · ∇φ(t, x)` in terms of uniform
continuity of `f` on the closed ball `‖v‖ ≤ M_u`, uniform continuity of `∇φ` on time slabs, and
the vector cell-average $L^1$ deviation sum. -/
theorem system_spatial_divergence_error
    {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hcell_meas : ∀ κ, MeasurableSet (cell κ))
    (hcell_disj : Pairwise (Function.onFun (AEDisjoint volume) cell))
    (hcell_cover : ∀ᵐ x : Fin d → ℝ ∂volume, ∃ κ, x ∈ cell κ)
    (hcell_fin : ∀ κ, volume (cell κ) ≠ ⊤)
    (hcell_pos : ∀ κ, 0 < volume.real (cell κ))
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (r : Fin N)
    {M_u M_f M_grad R_p dt δ_g δ_f ε_f : ℝ}
    (hdt_pos : 0 < dt) (hMf : 0 ≤ M_f) (hM_grad : 0 ≤ M_grad)
    (hδg_nn : 0 ≤ δ_g) (hδf_pos : 0 < δ_f) (hεf_nn : 0 ≤ ε_f)
    (hf_bdd : ∀ v, ‖v‖ ≤ M_u → ∀ (i : Fin d) (q : Fin N), |f v i q| ≤ M_f)
    (hf_uc : ∀ v₁ v₂, ‖v₁‖ ≤ M_u → ‖v₂‖ ≤ M_u → ‖v₁ - v₂‖ < δ_f →
      ∀ (i : Fin d) (q : Fin N), |f v₁ i q - f v₂ i q| ≤ ε_f)
    (hf_cont : Continuous f)
    {u_h : ℕ → (Fin d → ℝ) → Fin N → ℝ} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume)
    (hu_h_bdd : ∀ n x, ‖u_h n x‖ ≤ M_u)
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
        f (cellAvgVec (cell κ) (u_h n)) i r * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)
    let I_div : ℝ := ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
      ∑ i : Fin d, f (piecewiseTimeApproxVec dt u_h t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)
    |T_div - I_div| ≤
      (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * (R_p + 1) * volume.real B_X +
      (d : ℝ) * M_grad * (2 * M_f / δ_f) *
        ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
          ∫ x in cell κ, ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖ := by
  intro B_X T_div I_div
  have hBX_fin : volume B_X ≠ ⊤ :=
    (isCompact_closedBall (0 : Fin d → ℝ) (R_p + 1)).measure_lt_top.ne
  have hvol_Sκ_le : ∑ κ ∈ S_κ, volume.real (cell κ) ≤ volume.real B_X :=
    sum_cell_volume_le hcell_meas hcell_disj hcell_fin hBX_fin hSκ_in
  have hgrad_bd := sys_spat_grad_bd_aux hφ hφ_grad_bd
  have hgrad_zero := sys_spat_grad_zero_aux hφ_supp
  have hI_div_split := sys_spat_div_split_aux hcell_meas hcell_disj hcell_cover r hdt_pos hMf
    hf_bdd hf_cont hu_h_meas hu_h_bdd hφ hgrad_bd hgrad_zero hN_ge hSκ_cover
  have hslab_bound : ∀ n ∈ Finset.range N_act,
      |dt * (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (cellAvgVec (cell κ) (u_h n)) i r * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
        ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
          ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
            f (u_h n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)| ≤
      dt * ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ∑ κ ∈ S_κ, volume.real (cell κ)) +
      dt * ((d : ℝ) * M_grad * (2 * M_f / δ_f) *
        ∑ κ ∈ S_κ, ∫ x in cell κ, ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖) := fun n _ ↦
    sys_spat_slab_error_aux hcell_meas hcell_fin hcell_pos r hdt_pos hMf hδf_pos hεf_nn
      hf_bdd hf_uc hf_cont (hu_h_meas n) (hu_h_bdd n) hφ hgrad_bd hdt_grad_osc S_κ n
  have hN_nn : (0 : ℝ) ≤ (N_act : ℝ) * dt := by positivity
  have hRp1_nn : 0 ≤ R_p + 1 := by linarith
  have hI_div_split' : I_div = ∑ n ∈ Finset.range N_act,
      ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
        ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
          f (u_h n x) i r * fderiv ℝ (φ t) x (Pi.single i 1) := hI_div_split
  rw [hI_div_split']
  dsimp only [T_div]
  rw [← Finset.sum_sub_distrib]
  calc |∑ n ∈ Finset.range N_act,
          (dt * (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
            f (cellAvgVec (cell κ) (u_h n)) i r *
              fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
          ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
            ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
              f (u_h n x) i r * fderiv ℝ (φ t) x (Pi.single i 1))|
      ≤ ∑ n ∈ Finset.range N_act,
          |dt * (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
            f (cellAvgVec (cell κ) (u_h n)) i r *
              fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)) -
          ∫ t in Set.Ioo ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt),
            ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
              f (u_h n x) i r * fderiv ℝ (φ t) x (Pi.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N_act,
          (dt * ((d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ∑ κ ∈ S_κ, volume.real (cell κ)) +
          dt * ((d : ℝ) * M_grad * (2 * M_f / δ_f) *
            ∑ κ ∈ S_κ, ∫ x in cell κ, ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖)) :=
        Finset.sum_le_sum hslab_bound
    _ = (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * ((N_act : ℝ) * dt) *
          (∑ κ ∈ S_κ, volume.real (cell κ)) +
        (d : ℝ) * M_grad * (2 * M_f / δ_f) *
          ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
            ∫ x in cell κ, ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    _ ≤ (d : ℝ) * (M_f * δ_g + M_grad * ε_f) * (R_p + 1) * volume.real B_X +
        (d : ℝ) * M_grad * (2 * M_f / δ_f) *
          ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
            ∫ x in cell κ, ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖ := by gcongr

private lemma sys_exists_face_test_avg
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

private lemma sys_flux_step_gauss_green_identity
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
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (r : Fin N) {u_n : (Fin d → ℝ) → Fin N → ℝ}
    {g : (κ : K) → E κ → Fin N → ℝ}
    (hg_anti : ∀ z : Σ κ : K, E κ, g z.1 z.2 + g (swap z).1 (swap z).2 = 0)
    {S_κ : Finset K} {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {φFace : (Σ κ : K, E κ) → ℝ}
    (hφFace_swap : ∀ z, φFace (swap z) = φFace z)
    (hφFace_zero_off : ∀ z, z.1 ∉ S_κ → φFace z = 0)
    (hφFace_faceInt : ∀ κ (e : E κ), faceInt κ e (fun _ ↦ 1) * φFace ⟨κ, e⟩ = faceInt κ e ψ) :
    (∑ κ ∈ S_κ, ∑ e : E κ, g κ e r * cellAvg (cell κ) ψ) +
      (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
        f (cellAvgVec (cell κ) u_n) i r * fderiv ℝ ψ x (Pi.single i 1)) =
      ∑ κ ∈ S_κ, ∑ e : E κ,
        (g κ e r - faceInt κ e (fun _ ↦ ∑ i : Fin d,
          f (cellAvgVec (cell κ) u_n) i r * ν κ e i)) *
          (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩) := by
  classical
  let S_base : Finset (Σ κ : K, E κ) := S_κ.sigma fun _ ↦ Finset.univ
  let S_F : Finset (Σ κ : K, E κ) := S_base ∪ S_base.image swap
  have hSF_swap : ∀ z ∈ S_F, swap z ∈ S_F := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
      rw [hswap_inv w]; exact Finset.mem_union_left _ hw
  have hanti_SF : ∑ z ∈ S_F, g z.1 z.2 r * φFace z = 0 :=
    sum_involution_antisym S_F swap hswap_inv hSF_swap (fun z ↦ g z.1 z.2 r * φFace z)
      fun z _ ↦ by
        have hgr : g z.1 z.2 r + g (swap z).1 (swap z).2 r = 0 := congrFun (hg_anti z) r
        rw [hφFace_swap z, ← add_mul, hgr, zero_mul]
  have hanti_base : ∑ κ ∈ S_κ, ∑ e : E κ, g κ e r * φFace ⟨κ, e⟩ = 0 := by
    have hzero_rest : ∀ z ∈ S_F, z ∉ S_base → g z.1 z.2 r * φFace z = 0 := fun z _ hznot ↦ by
      have hnotκ : z.1 ∉ S_κ := fun hm ↦ hznot (Finset.mem_sigma.mpr ⟨hm, Finset.mem_univ _⟩)
      rw [hφFace_zero_off z hnotκ, mul_zero]
    have h1 : ∑ z ∈ S_base, g z.1 z.2 r * φFace z = 0 :=
      (Finset.sum_subset Finset.subset_union_left hzero_rest).trans hanti_SF
    simpa [S_base, Finset.sum_sigma] using h1
  have hgg_cell : ∀ κ ∈ S_κ,
      ∑ e : E κ, faceInt κ e (fun _ ↦ ∑ i : Fin d,
          f (cellAvgVec (cell κ) u_n) i r * ν κ e i) *
          (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩) =
        -(∫ x in cell κ, ∑ i : Fin d,
          f (cellAvgVec (cell κ) u_n) i r * fderiv ℝ ψ x (Pi.single i 1)) := fun κ _ ↦ by
    let c_κ : Fin d → ℝ := fun i ↦ f (cellAvgVec (cell κ) u_n) i r
    have hzero_const := (hGG κ).sum_faceInt_const_eq_zero c_κ
    have hgg_psi := (hasCellGaussGreen_iff.mp (hGG κ)) c_κ ψ hψ
    have hterm : ∀ e : E κ,
        faceInt κ e (fun _ ↦ ∑ i : Fin d, c_κ i * ν κ e i) * φFace ⟨κ, e⟩ =
        faceInt κ e (fun x ↦ (∑ i : Fin d, c_κ i * ν κ e i) * ψ x) :=
      fun e ↦ by
        set c_e : ℝ := ∑ i : Fin d, c_κ i * ν κ e i
        have hlin_c : faceInt κ e (fun _ ↦ c_e) = c_e * faceInt κ e (fun _ ↦ 1) := by
          simpa using hfaceInt_lin κ e c_e 0 (fun _ ↦ 1) (fun _ ↦ 0)
            continuous_const continuous_const
        have hlin_psi : faceInt κ e (fun x ↦ c_e * ψ x) = c_e * faceInt κ e ψ := by
          simpa using hfaceInt_lin κ e c_e 0 ψ (fun _ ↦ 0) hψ.continuous continuous_const
        rw [hlin_c, hlin_psi, mul_assoc, hφFace_faceInt κ e]
    calc ∑ e : E κ, faceInt κ e (fun _ ↦ ∑ i : Fin d, c_κ i * ν κ e i) *
            (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)
        = (∑ e : E κ, faceInt κ e (fun _ ↦ ∑ i : Fin d, c_κ i * ν κ e i)) *
            cellAvg (cell κ) ψ -
          ∑ e : E κ, faceInt κ e (fun _ ↦ ∑ i : Fin d, c_κ i * ν κ e i) *
            φFace ⟨κ, e⟩ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ = 0 * cellAvg (cell κ) ψ - ∑ e : E κ, faceInt κ e (fun x ↦
            (∑ i : Fin d, c_κ i * ν κ e i) * ψ x) := by
          rw [hzero_const, Finset.sum_congr rfl fun e _ ↦ hterm e]
      _ = -(∫ x in cell κ, ∑ i : Fin d, c_κ i * fderiv ℝ ψ x (Pi.single i 1)) := by
          rw [hgg_psi, zero_mul, zero_sub]
  have hstep : ∑ κ ∈ S_κ, ∑ e : E κ, g κ e r * cellAvg (cell κ) ψ =
      ∑ κ ∈ S_κ, ∑ e : E κ, g κ e r * (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩) := by
    have hsub : ∑ κ ∈ S_κ, ∑ e : E κ, g κ e r * (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩) =
        (∑ κ ∈ S_κ, ∑ e : E κ, g κ e r * cellAvg (cell κ) ψ) -
          ∑ κ ∈ S_κ, ∑ e : E κ, g κ e r * φFace ⟨κ, e⟩ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hanti_base, sub_zero]
  rw [hstep, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  have hneg := congrArg Neg.neg (hgg_cell κ hκ)
  rw [neg_neg] at hneg
  rw [← hneg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

private lemma sys_flux_step_error_bound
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
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (r : Fin N) {u_n : (Fin d → ℝ) → Fin N → ℝ}
    {g : (κ : K) → E κ → Fin N → ℝ}
    (hg_l1 : ∀ κ (e : E κ),
      ‖g κ e - fun q : Fin N ↦ faceInt κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i q * ν κ e i)‖ ≤
        C_flux * h ^ (d - 1) * (h ^ d)⁻¹ *
          ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖)
    {S_κ : Finset K} {ψ : (Fin d → ℝ) → ℝ} {φFace : (Σ κ : K, E κ) → ℝ}
    (hφFace_close : ∀ z, |cellAvg (cell z.1) ψ - φFace z| ≤ M_grad * C_diam * h) :
    |∑ κ ∈ S_κ, ∑ e : E κ,
        (g κ e r - faceInt κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r * ν κ e i)) *
          (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)| ≤
      (N_F : ℝ) * M_grad * C_diam * C_flux *
        ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
  have hpow_le : h * h ^ (d - 1) ≤ h ^ d := by
    cases d with
    | zero => simpa using hh_le_1
    | succ k => simp [pow_succ']
  have hcell_err : ∀ κ (e : E κ),
      |(g κ e r - faceInt κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r * ν κ e i)) *
          (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)| ≤
        M_grad * C_diam * C_flux *
          ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖ := fun κ e ↦ by
    have hsum_nn : 0 ≤ ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖ :=
      Finset.sum_nonneg fun κ' _ ↦ setIntegral_nonneg (hcell_meas κ') fun _ _ ↦ norm_nonneg _
    have hr_le : |g κ e r - faceInt κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r * ν κ e i)| ≤
        C_flux * h ^ (d - 1) * (h ^ d)⁻¹ *
          ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖ :=
      ((Real.norm_eq_abs _).symm.trans_le
        (norm_le_pi_norm (g κ e - fun q : Fin N ↦ faceInt κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i q * ν κ e i)) r)).trans (hg_l1 κ e)
    rw [abs_mul]
    calc |g κ e r - faceInt κ e (fun _ ↦
            ∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r * ν κ e i)| *
            |cellAvg (cell κ) ψ - φFace ⟨κ, e⟩|
        ≤ (C_flux * h ^ (d - 1) * (h ^ d)⁻¹ *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖) *
            (M_grad * C_diam * h) :=
          mul_le_mul hr_le (hφFace_close ⟨κ, e⟩) (abs_nonneg _) (by positivity)
      _ = M_grad * C_diam * C_flux * ((h * h ^ (d - 1)) * (h ^ d)⁻¹) *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖ := by ring
      _ ≤ M_grad * C_diam * C_flux * (h ^ d * (h ^ d)⁻¹) *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖ := by gcongr
      _ = M_grad * C_diam * C_flux *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
          rw [mul_inv_cancel₀ (pow_pos hh_pos d).ne', mul_one]
  calc |∑ κ ∈ S_κ, ∑ e : E κ,
          (g κ e r - faceInt κ e (fun _ ↦
            ∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r * ν κ e i)) *
            (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)|
      ≤ ∑ κ ∈ S_κ, ∑ e : E κ,
          |(g κ e r - faceInt κ e (fun _ ↦
            ∑ i : Fin d, f (cellAvgVec (cell κ) u_n) i r * ν κ e i)) *
            (cellAvg (cell κ) ψ - φFace ⟨κ, e⟩)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun κ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ κ ∈ S_κ, ∑ _e : E κ,
          (M_grad * C_diam * C_flux *
            ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖) :=
        Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun e _ ↦ hcell_err κ e
    _ ≤ (N_F : ℝ) * M_grad * C_diam * C_flux *
          ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun κ _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hnn : 0 ≤ ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖ :=
          Finset.sum_nonneg fun κ' _ ↦ setIntegral_nonneg (hcell_meas κ') fun _ _ ↦ norm_nonneg _
        have hcard : (Fintype.card (E κ) : ℝ) ≤ (N_F : ℝ) := by exact_mod_cast hfacet_card κ
        calc (Fintype.card (E κ) : ℝ) * (M_grad * C_diam * C_flux *
                ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖)
            ≤ (N_F : ℝ) * (M_grad * C_diam * C_flux *
                ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_n x - cellAvgVec (cell κ) u_n‖) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring

/-- Gauss–Green numerical-flux cancellation and cell-oscillation error bound for $N$-component
conservative schemes at component `r : Fin N`: bounds the sum of discrete numerical flux pairings
and cell-averaged physical flux divergences by `N_F * M_grad * C_diam * C_flux` times the
neighborhood $L^1$ cell-oscillation sum. -/
theorem system_flux_gauss_green_error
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
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} (r : Fin N) {u_h : ℕ → (Fin d → ℝ) → Fin N → ℝ}
    {g : ℕ → (κ : K) → E κ → Fin N → ℝ}
    (hg_anti : ∀ n (z : Σ κ : K, E κ), g n z.1 z.2 + g n (swap z).1 (swap z).2 = 0)
    (hg_l1 : ∀ n κ (e : E κ),
      ‖g n κ e - fun q : Fin N ↦ faceInt κ e (fun _ ↦
          ∑ i : Fin d, f (cellAvgVec (cell κ) (u_h n)) i q * ν κ e i)‖ ≤
        C_flux * h ^ (d - 1) * (h ^ d)⁻¹ *
          ∑ κ' ∈ hneigh κ, ∫ x in cell κ', ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖)
    {N_act : ℕ} {S_κ : Finset K} {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ))
    (hφ_lip_x : ∀ t x y, |φ t x - φ t y| ≤ M_grad * ‖x - y‖)
    (hφ_zero_off_Sκ : ∀ κ ∉ S_κ, ∀ t, ∀ x ∈ cell κ, φ t x = 0)
    (hφ_zero_off_swap : ∀ z : Σ κ : K, E κ, z.1 ∉ S_κ →
      ∀ t, ∀ y ∈ cell (swap z).1, φ t y = 0) :
    |(∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
          ∑ e : E κ, g n κ e r * cellAvg (cell κ) (φ ((n : ℝ) * dt))) +
        (∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ,
          ∫ x in cell κ, ∑ i : Fin d,
            f (cellAvgVec (cell κ) (u_h n)) i r * fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1))| ≤
      (N_F : ℝ) * M_grad * C_diam * C_flux *
        ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
          ∫ x in cell κ', ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖ := by
  rw [← Finset.sum_add_distrib]
  calc |∑ n ∈ Finset.range N_act,
          (dt * ∑ κ ∈ S_κ, ∑ e : E κ, g n κ e r * cellAvg (cell κ) (φ ((n : ℝ) * dt)) +
            dt * ∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
              f (cellAvgVec (cell κ) (u_h n)) i r *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1))|
      ≤ ∑ n ∈ Finset.range N_act,
          |dt * ((∑ κ ∈ S_κ, ∑ e : E κ, g n κ e r * cellAvg (cell κ) (φ ((n : ℝ) * dt))) +
            (∑ κ ∈ S_κ, ∫ x in cell κ, ∑ i : Fin d,
              f (cellAvgVec (cell κ) (u_h n)) i r *
                fderiv ℝ (φ ((n : ℝ) * dt)) x (Pi.single i 1)))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ by rw [← mul_add])
    _ ≤ ∑ n ∈ Finset.range N_act,
          dt * ((N_F : ℝ) * M_grad * C_diam * C_flux *
            ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
              ∫ x in cell κ', ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [abs_mul, abs_of_pos hdt_pos]
        refine mul_le_mul_of_nonneg_left ?_ hdt_pos.le
        obtain ⟨φFace, hswap_f, hzero_f, hface_f, hclose_f⟩ := sys_exists_face_test_avg
          hcell_meas hcell_fin hcell_pos hfaceInt_one_nonneg hfaceInt_lin hfaceInt_bound
          hswap_inv hswap_faceInt hh_pos hC_diam hM_grad hcell_diam hswap_near
          (testFun_slice_contDiff hφ ((n : ℝ) * dt))
          (testFun_slice_hasCompactSupport hφ_supp ((n : ℝ) * dt))
          (hφ_lip_x ((n : ℝ) * dt))
          (fun κ hκ x hx ↦ hφ_zero_off_Sκ κ hκ _ x hx)
          (fun z hz y hy ↦ hφ_zero_off_swap z hz _ y hy)
        rw [sys_flux_step_gauss_green_identity hGG hfaceInt_lin hswap_inv r (hg_anti n)
          (testFun_slice_contDiff hφ ((n : ℝ) * dt)) hswap_f hzero_f hface_f]
        exact sys_flux_step_error_bound hcell_meas hh_pos hh_le_1 hC_diam hC_flux hM_grad
          hfacet_card r (hg_l1 n) hclose_f
    _ = (N_F : ℝ) * M_grad * C_diam * C_flux *
          ∑ n ∈ Finset.range N_act, dt * ∑ κ ∈ S_κ, ∑ κ' ∈ hneigh κ,
            ∫ x in cell κ', ‖u_h n x - cellAvgVec (cell κ) (u_h n)‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring

end SystemDiscretization

end NumericalAnalysis.FiniteVolume
