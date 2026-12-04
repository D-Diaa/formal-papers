module

public import PaperLib.Analysis.PorousMedium.FiltrationDistributional1D
public import PaperLib.Analysis.PorousMedium.FiltrationElliptic1D
public import PaperLib.Analysis.PorousMedium.FiltrationGalerkin1D
public import PaperLib.Analysis.PorousMedium.FiltrationHolmgren1D
public import PaperLib.Analysis.PorousMedium.SineBasis1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Parabolic Brézis–Crandall `L¹ ∩ L^∞` Uniqueness in 1D

Brézis–Crandall (1979) `L¹(ℝ) ∩ L^∞(ℝ)` uniqueness (`s.firstsol`) for distributional solutions of
the 1D filtration equation `u_t - (Ψ(u))_{xx} = 0` on `ℝ × (0, T]`, proved via time-frozen
regularized backward Fourier–sine Galerkin duality, time-mollification from `FiltrationGalerkin1D`,
and the cutoff remainder bounds from `FiltrationElliptic1D`.

## Main declarations

- `PorousMedium.filtration_distributional_uniqueness_1D`: Brézis–Crandall (1979) uniqueness in
  `C([0, T]; L¹(ℝ)) ∩ L^∞(ℝ × [0, T])` for continuous nondecreasing `Ψ : ℝ → ℝ`.
- `PorousMedium.filtration_uniqueness_zero_nonlinearity_witness`: positive uniqueness witness for
  `Ψ = 0`.
- `PorousMedium.not_filtration_uniqueness_at_zero_horizon`: negative witness showing `0 < T` is
  sharp for `IsDistributionalFiltrationSol1D`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Parabolic Uniqueness -/

section ParabolicUniqueness

private lemma filtration_distributional_uniqueness_terminal_1D {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hΨ_mono : Monotone Ψ) {u₀ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hsol₁ : IsDistributionalFiltrationSol1D Ψ u₀ u₁ T)
    (hsol₂ : IsDistributionalFiltrationSol1D Ψ u₀ u₂ T) :
    ∀ᵐ x, u₁ x T = u₂ x T := by
  classical
  rcases hsol₁ with ⟨hu1_int, hu1_cont, ⟨M₁, hu1_bdd⟩, heq₁⟩
  rcases hsol₂ with ⟨hu2_int, hu2_cont, ⟨M₂, hu2_bdd⟩, heq₂⟩
  have hsol₁' : IsDistributionalFiltrationSol1D Ψ u₀ u₁ T :=
    ⟨hu1_int, hu1_cont, ⟨M₁, hu1_bdd⟩, heq₁⟩
  have hsol₂' : IsDistributionalFiltrationSol1D Ψ u₀ u₂ T :=
    ⟨hu2_int, hu2_cont, ⟨M₂, hu2_bdd⟩, heq₂⟩
  let w : ℝ → ℝ → ℝ := fun x t ↦ u₁ x t - u₂ x t
  let q : ℝ → ℝ → ℝ := fun x t ↦ Ψ (u₁ x t) - Ψ (u₂ x t)
  have hw_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ w x t) := fun t ht ↦
    (hu1_int t ht).sub (hu2_int t ht)
  have hw_cont : ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x, |w x t - w x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    fun t₀ ht₀ ↦ by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_)
        ((hu1_cont t₀ ht₀).add (hu2_cont t₀ ht₀) |>.trans_eq (by simp))
      have hi1 : Integrable (fun x ↦ |u₁ x t - u₁ x t₀|) :=
        ((hu1_int t ht).sub (hu1_int t₀ ht₀)).abs
      have hi2 : Integrable (fun x ↦ |u₂ x t - u₂ x t₀|) :=
        ((hu2_int t ht).sub (hu2_int t₀ ht₀)).abs
      rw [← integral_add hi1 hi2]
      refine integral_mono ((hw_int t ht).sub (hw_int t₀ ht₀)).abs (hi1.add hi2) fun x ↦ ?_
      simpa [w, sub_sub_sub_comm] using abs_sub (u₁ x t - u₁ x t₀) (u₂ x t - u₂ x t₀)
  let Mw : ℝ := max M₁ 0 + max M₂ 0
  have hMw0 : 0 ≤ Mw := by positivity
  have hMw : ∀ t ∈ Icc 0 T, ∀ᵐ x, |w x t| ≤ Mw := fun t ht ↦ by
    filter_upwards [hu1_bdd t ht, hu2_bdd t ht] with x hx1 hx2
    exact (abs_sub _ _).trans (add_le_add (hx1.trans (le_max_left _ _))
      (hx2.trans (le_max_left _ _)))
  obtain ⟨CΨ₁, hCΨ₁0, hCΨ₁⟩ := exists_abs_bound_on_Icc hΨ M₁
  obtain ⟨CΨ₂, hCΨ₂0, hCΨ₂⟩ := exists_abs_bound_on_Icc hΨ M₂
  let Mq : ℝ := CΨ₁ + CΨ₂
  have hMq0 : 0 ≤ Mq := by positivity
  have hq_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ q x t) volume := fun t ht ↦
    (hΨ.comp_aestronglyMeasurable (hu1_int t ht).aestronglyMeasurable).sub
      (hΨ.comp_aestronglyMeasurable (hu2_int t ht).aestronglyMeasurable)
  have hMq : ∀ t ∈ Icc 0 T, ∀ᵐ x, |q x t| ≤ Mq := fun t ht ↦ by
    filter_upwards [hu1_bdd t ht, hu2_bdd t ht] with x hx1 hx2
    exact (abs_sub _ _).trans (add_le_add (hCΨ₁ _ hx1) (hCΨ₂ _ hx2))
  have hmon : ∀ x t, 0 ≤ w x t * q x t := fun x t ↦ by
    rcases le_total (u₁ x t) (u₂ x t) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hΨ_mono h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hΨ_mono h))
  have hzero : ∀ x t, w x t = 0 → q x t = 0 := fun x t h ↦ by
    simp only [w, sub_eq_zero] at h; simp [q, h]
  obtain ⟨C₁, C₂, hC₁, hC₂, hχ_deriv⟩ := exists_bound_deriv_smoothCutoff
  refine (ae_eq_zero_of_forall_integral_mul_contDiff_compact (hw_int T ⟨hT.le, le_rfl⟩)
    fun θ hθ ⟨R₀, hR₀, hθ_supp⟩ ↦ ?_).mono fun _ hx ↦ sub_eq_zero.1 hx
  rw [← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  set Eθ : ℝ := ∫ x in (-(R₀ + 1))..(R₀ + 1), (deriv θ x) ^ 2
  have hEθ_nonneg : 0 ≤ Eθ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hEθ_eq : ∀ L : ℝ, R₀ + 1 ≤ L → ∫ x in (-L)..L, (deriv θ x) ^ 2 = Eθ := fun L hL ↦ by
    have hsupp_d : ∀ S : ℝ, R₀ + 1 ≤ S → ∀ x, S ≤ |x| → (deriv θ x) ^ 2 = 0 := fun S hS x hx ↦ by
      have hnhds : θ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (by linarith : R₀ < |x|)] with y hy
        exact hθ_supp y hy.le
      have hdx : deriv θ x = 0 := by simpa [deriv_const] using hnhds.deriv_eq
      rw [hdx, zero_pow two_ne_zero]
    have hfull : ∀ S : ℝ, R₀ + 1 ≤ S →
        ∫ x in (-S)..S, (deriv θ x) ^ 2 = ∫ x : ℝ, (deriv θ x) ^ 2 := fun S hS ↦ by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Icc (-S) S
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hxS : S ≤ |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hx | hx
          · exact le_trans (by linarith) (neg_le_abs x)
          · exact le_trans (by linarith) (le_abs_self x)
        exact (hsupp_d S hS x hxS).symm
    rw [hfull L hL, ← hfull (R₀ + 1) le_rfl]
  let Kcut : ℝ := 2 * 1 * Mq * (2 * C₁ * Real.sqrt Eθ) + 1 * Mq * (8 * C₂ * Real.sqrt Eθ)
  have hKcut0 : 0 ≤ Kcut := by positivity
  obtain ⟨R, hR_ge1, hR_geR0, hR_small⟩ :
      ∃ R : ℝ, 1 ≤ R ∧ R₀ + 1 ≤ R ∧ T * Kcut / Real.sqrt R < η / 4 := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((4 * (T * Kcut + 1) / η) ^ 2)
    refine ⟨max (max (R₀ + 1) 1) ((n : ℝ) + 1),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_left _ _), ?_⟩
    have hsqrt_gt : 4 * (T * Kcut + 1) / η <
        Real.sqrt (max (max (R₀ + 1) 1) ((n : ℝ) + 1)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (T * Kcut + 1) / η)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hn (by
        have h1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        exact h1.trans (le_max_right _ _)))
    have hsqrt_pos : 0 < Real.sqrt (max (max (R₀ + 1) 1) ((n : ℝ) + 1)) :=
      lt_of_le_of_lt (by positivity) hsqrt_gt
    rw [div_lt_iff₀ hsqrt_pos]
    have h1 : T * Kcut < (η / 4) * (4 * (T * Kcut + 1) / η) := by
      field_simp [hη.ne']; linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_left hsqrt_gt.le (by positivity))
  have hR_pos : 0 < R := by linarith
  set L : ℝ := 2 * R
  have hL_pos : 0 < L := by positivity
  have hEθ_L : ∫ x in (-L)..L, (deriv θ x) ^ 2 = Eθ := hEθ_eq L (by linarith)
  let C1_eps : ℝ := T * (2 * (2 * L) * (Mw ^ 2 + Mq ^ 2)) * (Eθ / 2) + 1
  have hC1_pos : 0 < C1_eps := by positivity
  set ε : ℝ := min 1 ((η / 8) ^ 2 / C1_eps)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_small :
      (Eθ / 2) * (T * (2 * ε * (2 * L) * (Mw ^ 2 + Mq ^ 2))) < (η / 8) ^ 2 := by
    have hle : ε ≤ (η / 8) ^ 2 / C1_eps := min_le_right _ _
    have hlt : T * (2 * (2 * L) * (Mw ^ 2 + Mq ^ 2)) * (Eθ / 2) < C1_eps := by
      dsimp [C1_eps]; linarith
    calc (Eθ / 2) * (T * (2 * ε * (2 * L) * (Mw ^ 2 + Mq ^ 2)))
        = (T * (2 * (2 * L) * (Mw ^ 2 + Mq ^ 2)) * (Eθ / 2)) * ε := by ring
      _ < C1_eps * ε := mul_lt_mul_of_pos_right hlt hε_pos
      _ ≤ C1_eps * ((η / 8) ^ 2 / C1_eps) := mul_le_mul_of_nonneg_left hle hC1_pos.le
      _ = (η / 8) ^ 2 := by field_simp [hC1_pos.ne']
  set A : ℝ := 1 / ε + ε
  have hA_pos : 0 < A := by positivity
  obtain ⟨hw_cont_loc, hq_cont_loc⟩ := tendsto_setIntegral_abs_sub_q hΨ hL_pos hu1_int hu2_int
    hu1_cont hu2_cont hu1_bdd hu2_bdd hCΨ₁ hCΨ₂
  have hq_int_loc : ∀ t ∈ Icc 0 T, IntegrableOn (fun x ↦ q x t) (Icc (-L) L) := fun t ht ↦
    (integrableOn_const (C := Mq) (hs := measure_Icc_lt_top.ne)).mono' (hq_meas t ht).restrict
      (ae_restrict_of_ae ((hMq t ht).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx))
  let δ_unif : ℝ := (η / 8) ^ 2 / ((Eθ / 2 + 1) * T * (2 * Mq / ε + 2 * A * Mw + 1))
  have hδ_unif : 0 < δ_unif := by positivity
  obtain ⟨Kw, hKw1, hKw⟩ := uniform_L1_cont_on_Icc
    (fun t ht ↦ (hw_int t ht).integrableOn) hw_cont_loc hδ_unif
  obtain ⟨Kq, hKq1, hKq⟩ := uniform_L1_cont_on_Icc hq_int_loc hq_cont_loc hδ_unif
  set K : ℕ := max Kw Kq
  have hK1 : 1 ≤ K := le_trans hKw1 (le_max_left _ _)
  let nodeIdx : ℕ → ℝ := fun i ↦ if i < K then (i : ℝ) * T / K else 0
  have hnodeIdx_mem : ∀ i, nodeIdx i ∈ Icc 0 T := fun i ↦ by
    dsimp [nodeIdx]
    split_ifs with hi
    · have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hK_pos]
      nlinarith [show (i : ℝ) ≤ K by exact_mod_cast hi.le]
    · exact ⟨le_rfl, hT.le⟩
  have hstep_node : ∀ t, nodeIdx (stepIdx T K t) = stepNode T K t := fun t ↦ by
    rw [stepNode_def]; simp [nodeIdx, stepIdx_lt hT hK1 t]
  let a_step : ℕ → ℝ → ℝ := fun i x ↦
    regDiffusivityPoint (w x (nodeIdx i)) (q x (nodeIdx i)) ε
  have ha_meas : ∀ i, AEStronglyMeasurable (a_step i) (volume.restrict (Ioc (-L) L)) := fun i ↦
    ((measurable_regDiffusivityPoint ε).comp_aemeasurable
      ((hw_int _ (hnodeIdx_mem i)).aestronglyMeasurable.restrict.prodMk
        (hq_meas _ (hnodeIdx_mem i)).restrict).aemeasurable).aestronglyMeasurable
  have ha_lo : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-L) L), ε ≤ a_step i x := fun i ↦
    Eventually.of_forall fun x ↦ regDiffusivityPoint_ge hε_pos (hmon x (nodeIdx i))
  have ha_hi : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-L) L), a_step i x ≤ A := fun i ↦
    Eventually.of_forall fun x ↦ regDiffusivityPoint_le
  let g : ℝ → ℝ → ℝ := fun x t ↦ smoothCutoff R x * w x t
  have hg_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ g x t) volume := fun t ht ↦
    (contDiff_smoothCutoff R).continuous.aestronglyMeasurable.mul
      (hw_int t ht).aestronglyMeasurable
  have hg_bdd : ∀ t ∈ Icc 0 T, ∀ᵐ x, |g x t| ≤ Mw := fun t ht ↦ by
    filter_upwards [hMw t ht] with x hx
    rw [abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (smoothCutoff_le_one R x)).trans hx
  have hg_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x in Icc (-L) L, |g x t - g x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    fun t₀ ht₀ ↦ squeeze_zero'
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
      (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ by
        have hint_g : IntegrableOn (fun x ↦ |g x t - g x t₀|) (Icc (-L) L) :=
          (integrableOn_const (C := 2 * Mw) (hs := measure_Icc_lt_top.ne)).mono'
            (continuous_abs.comp_aestronglyMeasurable
              ((hg_meas t ht).sub (hg_meas t₀ ht₀))).restrict (by
              filter_upwards [ae_restrict_of_ae (hg_bdd t ht),
                ae_restrict_of_ae (hg_bdd t₀ ht₀)] with x hx1 hx2
              rw [Real.norm_eq_abs, abs_abs]
              exact (abs_sub _ _).trans (by linarith))
        refine setIntegral_mono_on hint_g
          ((hw_int t ht).sub (hw_int t₀ ht₀)).abs.integrableOn measurableSet_Icc fun x _ ↦ ?_
        dsimp only [g]
        rw [← mul_sub, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (smoothCutoff_le_one R x))
      (hw_cont_loc t₀ ht₀)
  have hgT_sq : IntervalIntegrable (fun x ↦ g x T ^ 2) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact ((MemLp.of_bound (hg_meas T ⟨hT.le, le_rfl⟩).restrict Mw
      (ae_restrict_of_ae (hg_bdd T ⟨hT.le, le_rfl⟩))).integrable_norm_pow' (p := 2)).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  set IgT2 : ℝ := ∫ x in (-L)..L, g x T ^ 2
  have hN_lim1 : Tendsto (fun N : ℕ ↦
      Real.sqrt IgT2 * Real.sqrt (∫ x in (-L)..L, (θ x - sineProj L N θ x) ^ 2)) atTop (𝓝 0) := by
    obtain ⟨Bθ, _, hBθ⟩ := continuous_abs_le_on_Ioc hθ.continuous L
    have hθ_mem : MemLp θ 2 (volume.restrict (Ioc (-L) L)) :=
      MemLp.of_bound hθ.continuous.aestronglyMeasurable.restrict Bθ
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hBθ x hx)
    simpa [Real.sqrt_zero, mul_zero] using
      ((tendsto_integral_sq_sub_sineProj hL_pos hθ_mem).sqrt.const_mul (Real.sqrt IgT2))
  have hN_lim2 : Tendsto (fun N : ℕ ↦
      Real.sqrt (Eθ / 2) * Real.sqrt (A * ∫ t in (0 : ℝ)..T, ∫ x in (-L)..L,
        (g x t - sineProj L N (fun y ↦ g y t) x) ^ 2)) atTop (𝓝 0) := by
    have ht := tendsto_integral_integral_sq_sub_sineProj hL_pos hT.le hMw0 hg_meas hg_bdd hg_cont
    simpa [Real.sqrt_zero, mul_zero] using
      ((ht.const_mul A).sqrt.const_mul (Real.sqrt (Eθ / 2)))
  obtain ⟨N₁, hN₁⟩ :=
    (hN_lim1.eventually (gt_mem_nhds (by positivity : 0 < η / 4))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ :=
    (hN_lim2.eventually (gt_mem_nhds (by positivity : 0 < η / 8))).exists_forall_of_atTop
  set N : ℕ := max N₁ N₂
  have hterm0 : Real.sqrt IgT2 * Real.sqrt (∫ x in (-L)..L, (θ x - sineProj L N θ x) ^ 2) <
      η / 4 := hN₁ N (le_max_left _ _)
  have hterm1 : Real.sqrt (Eθ / 2) * Real.sqrt (A * ∫ t in (0 : ℝ)..T, ∫ x in (-L)..L,
      (g x t - sineProj L N (fun y ↦ g y t) x) ^ 2) < η / 8 := hN₂ N (le_max_right _ _)
  let θ_hat : Fin N → ℝ := fun j ↦ ∫ x in (-L)..L, θ x * sineBasis L j x
  obtain ⟨c, dc, hc_cont, hc_T, hc_int, hdc_eq, ⟨Bc, hBc0, hc_bdd⟩, ⟨Bdc, hBdc0, hdc_bdd⟩,
      hdc_meas, h_energy⟩ :=
    exists_backward_galerkin_ode hL_pos hT hε_pos N hK1 ha_meas ha_lo ha_hi θ_hat
  have hθ_supp_L : ∀ x, L ≤ |x| → θ x = 0 := fun x hx ↦ hθ_supp x (by linarith)
  have hθ_energy : ∑ j : Fin N, (sineFreq L j) ^ 2 * θ_hat j ^ 2 ≤ Eθ := by
    have hproj := sineProj_deriv_energy_le hL_pos N hθ hθ_supp_L
    rw [integral_deriv_sineProj_sq hL_pos N θ, hEθ_L] at hproj
    rwa [← Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ (sineFreq L j) ^ 2 * (∫ y in (-L)..L, θ y * sineBasis L j y) ^ 2) N] at hproj
  let φ : ℝ → ℝ → ℝ := fun x t ↦ ∑ k : Fin N, c t k * sineBasis L k x
  let S : ℝ → ℝ → ℝ := fun x t ↦ ∑ k : Fin N, (sineFreq L k) ^ 2 * c t k * sineBasis L k x
  have hφ_cd : ∀ t, ContDiff ℝ ∞ (fun x ↦ φ x t) := fun t ↦
    ContDiff.sum (f := fun (k : Fin N) x ↦ c t k * sineBasis L k x) fun k _ ↦
      contDiff_const.mul (contDiff_sineBasis L k)
  have hφ_neg : ∀ t, φ (-L) t = 0 := fun t ↦ by simp [φ, sineBasis_neg_endpoint]
  have hφ_d : ∀ t x, deriv (fun y ↦ φ y t) x = ∑ k : Fin N, c t k * deriv (sineBasis L k) x :=
    fun t x ↦ (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ ↦
      (((contDiff_sineBasis L k).differentiable (by simp) x).hasDerivAt).const_mul (c t k)).deriv
  have hφ_d_E : ∀ t ∈ Icc 0 T, ∫ x in (-L)..L, (deriv (fun y ↦ φ y t) x) ^ 2 ≤ Eθ := fun t ht ↦ by
    have hφ_d_sq : ∫ x in (-L)..L, (deriv (fun y ↦ φ y t) x) ^ 2 =
        ∑ j : Fin N, (sineFreq L j) ^ 2 * c t j ^ 2 := by
      have hfn : (fun x ↦ (deriv (fun y ↦ φ y t) x) ^ 2) = fun x ↦ ∑ j : Fin N, ∑ k : Fin N,
          (c t j * c t k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x) := by
        ext x; simp only [hφ_d t x, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
          (fun x ↦ ∑ k : Fin N, (c t j * c t k) *
            (deriv (sineBasis L j) x * deriv (sineBasis L k) x)) volume (-L) L := fun j _ ↦
        (intervalIntegral_finset_sum
          (f := fun (k : Fin N) x ↦
            (c t j * c t k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x))
          fun k _ ↦ (continuous_const.mul (((contDiff_sineBasis L j).continuous_deriv (by simp)).mul
            ((contDiff_sineBasis L k).continuous_deriv (by simp)))).intervalIntegrable
            (-L) L).1
      rw [hfn, (intervalIntegral_finset_sum hsum_j).2]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(intervalIntegral_finset_sum
        (f := fun (k : Fin N) x ↦
          (c t j * c t k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x))
        fun k _ ↦ (continuous_const.mul (((contDiff_sineBasis L j).continuous_deriv (by simp)).mul
          ((contDiff_sineBasis L k).continuous_deriv (by simp)))).intervalIntegrable (-L) L).2]
      have hinner : ∑ k : Fin N, ∫ x in (-L)..L,
            (c t j * c t k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x) =
          ∑ k : Fin N, if j = k then (c t j * c t k) * (sineFreq L j) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul,
          integral_deriv_sineBasis_mul_deriv_sineBasis hL_pos j k]
        by_cases hjk : j = k
        · simp [hjk]
        · have hval : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
          simp only [hjk, hval, ite_false, mul_zero]
      rw [hinner, Finset.sum_ite_eq]
      simp only [hj, ite_true, sq]; ring
    have ha_nn : 0 ≤ 2 * ∫ s in t..T, ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2 := by
      refine mul_nonneg zero_le_two (intervalIntegral.integral_nonneg ht.2 fun s _ ↦ ?_)
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_nonneg_ae measurableSet_Ioc ?_
      have ha_s := ha_lo (stepIdx T K s)
      rw [ae_restrict_iff' measurableSet_Ioc] at ha_s
      filter_upwards [ha_s] with x hx hmem
      exact mul_nonneg (le_trans hε_pos.le (hx hmem)) (sq_nonneg _)
    have he := h_energy t ht
    rw [hφ_d_sq]
    linarith
  have hS_energy : ∫ s in (0 : ℝ)..T, ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2 ≤
      Eθ / 2 := by
    have he := h_energy 0 ⟨le_rfl, hT.le⟩
    have hsum_nn : 0 ≤ ∑ j : Fin N, (sineFreq L j) ^ 2 * c 0 j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have haS_ii : IntervalIntegrable (fun s ↦ ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2)
      volume 0 T := by
    refine intervalIntegrable_stepwise hT hK1 (H := fun i s ↦
      ∑ j : Fin N, ∑ k : Fin N, ((sineFreq L j) ^ 2 * c s j * ((sineFreq L k) ^ 2 * c s k)) *
        ∫ x in (-L)..L, a_step i x * sineBasis L k x * sineBasis L j x)
      (fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun k _ ↦
        ((continuousOn_const.mul (continuous_apply j |>.comp hc_cont).continuousOn).mul
          (continuousOn_const.mul (continuous_apply k |>.comp hc_cont).continuousOn)).mul
          continuousOn_const) fun s _ ↦ ?_
    have ha_int_i : ∀ k j : ℕ, IntervalIntegrable
        (fun x ↦ a_step (stepIdx T K s) x * sineBasis L k x * sineBasis L j x) volume (-L) L :=
      fun k j ↦ intervalIntegrable_a_sineBasis_mul (by linarith) hε_pos hA_pos (ha_meas _)
        (ha_lo _) (ha_hi _) k j
    have hfn : (fun x ↦ a_step (stepIdx T K s) x * S x s ^ 2) = fun x ↦ ∑ j : Fin N, ∑ k : Fin N,
        ((sineFreq L j) ^ 2 * c s j * ((sineFreq L k) ^ 2 * c s k)) *
          (a_step (stepIdx T K s) x * sineBasis L k x * sineBasis L j x) := by
      ext x; simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
        (fun x ↦ ∑ k : Fin N, ((sineFreq L j) ^ 2 * c s j * ((sineFreq L k) ^ 2 * c s k)) *
          (a_step (stepIdx T K s) x * sineBasis L k x * sineBasis L j x)) volume (-L) L :=
      fun j _ ↦ (intervalIntegral_finset_sum
        (f := fun (k : Fin N) x ↦
          ((sineFreq L j) ^ 2 * c s j * ((sineFreq L k) ^ 2 * c s k)) *
          (a_step (stepIdx T K s) x * sineBasis L k x * sineBasis L j x))
        fun k _ ↦ (ha_int_i k j).const_mul _).1
    rw [hfn, (intervalIntegral_finset_sum hsum_j).2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(intervalIntegral_finset_sum
      (f := fun (k : Fin N) x ↦
        ((sineFreq L j) ^ 2 * c s j * ((sineFreq L k) ^ 2 * c s k)) *
        (a_step (stepIdx T K s) x * sineBasis L k x * sineBasis L j x))
      fun k _ ↦ (ha_int_i k j).const_mul _).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  have hS_cont : ∀ t, Continuous (fun x ↦ S x t) := fun t ↦
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_sineBasis L k)
  have hgal := mollify_galerkin_and_pass_limit hΨ hT hR_pos hsol₁' hsol₂' N hc_cont hc_int
    hBc0 hc_bdd hBdc0 hdc_bdd hdc_meas θ (fun k ↦ by simpa [θ_hat] using congrFun hc_T k)
  rw [show 2 * R = L from rfl] at hgal
  have hfull_eq : ∫ x : ℝ, w x T * θ x =
      (∫ x in (-L)..L, g x T * (θ x - sineProj L N θ x)) +
        ∫ x in (-L)..L, g x T * sineProj L N θ x := by
    have hg_eq : ∀ x, w x T * θ x = g x T * θ x := fun x ↦ by
      by_cases hx : |x| ≤ R
      · dsimp only [g]; rw [smoothCutoff_eq_one_of_abs_le hR_pos hx, one_mul]
      · have hxR0 : R₀ ≤ |x| := by linarith [not_le.1 hx]
        simp [g, hθ_supp x hxR0]
    have h_int_full : ∫ x : ℝ, g x T * θ x = ∫ x in (-L)..L, g x T * θ x := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Icc (-L) L
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hxL : L < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hx | hx <;> linarith [neg_le_abs x, le_abs_self x]
        dsimp only
        rw [hθ_supp x (by linarith), mul_zero]
    simp_rw [hg_eq]
    rw [h_int_full]
    have h1 : IntervalIntegrable (fun x ↦ g x T * (θ x - sineProj L N θ x)) volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hcd_diff : Continuous (fun x ↦ θ x - sineProj L N θ x) :=
        hθ.continuous.sub (contDiff_sineProj L N θ).continuous
      exact (((hw_int T ⟨hT.le, le_rfl⟩).integrableOn.mul_continuousOn
        ((contDiff_smoothCutoff R).continuous.mul hcd_diff).continuousOn
        isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
        (fun x _ ↦ by dsimp [g]; ring) measurableSet_Ioc
    have h2 : IntervalIntegrable (fun x ↦ g x T * sineProj L N θ x) volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (((hw_int T ⟨hT.le, le_rfl⟩).integrableOn.mul_continuousOn
        ((contDiff_smoothCutoff R).continuous.mul
          (contDiff_sineProj L N θ).continuous).continuousOn
        isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
        (fun x _ ↦ by dsimp [g]; ring) measurableSet_Ioc
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hT0_bd : |∫ x in (-L)..L, g x T * (θ x - sineProj L N θ x)| < η / 4 := by
    have hθ_sq : IntervalIntegrable (fun x ↦ (θ x - sineProj L N θ x) ^ 2) volume (-L) L :=
      ((hθ.continuous.sub (contDiff_sineProj L N θ).continuous).pow 2).intervalIntegrable (-L) L
    have hprod : IntervalIntegrable (fun x ↦ g x T * (θ x - sineProj L N θ x)) volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (((hw_int T ⟨hT.le, le_rfl⟩).integrableOn.mul_continuousOn
        ((contDiff_smoothCutoff R).continuous.mul
          (hθ.continuous.sub (contDiff_sineProj L N θ).continuous)).continuousOn
        isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
        (fun x _ ↦ by dsimp [g]; ring) measurableSet_Ioc
    exact (abs_intervalIntegral_mul_le_sqrt (by linarith) hgT_sq hθ_sq hprod).trans_lt hterm0
  let B₁ : ℝ → ℝ := fun t ↦
    ∫ x in (-L)..L, a_step (stepIdx T K t) x * S x t * (sineProj L N (fun y ↦ g y t) x - g x t)
  let B₂ : ℝ → ℝ := fun t ↦ ∫ x in (-L)..L,
    smoothCutoff R x * a_step (stepIdx T K t) x * (w x t - w x (nodeIdx (stepIdx T K t))) * S x t
  let D_a : ℝ → ℝ := fun t ↦ ∫ x in (-L)..L,
    smoothCutoff R x * (a_step (stepIdx T K t) x * w x (nodeIdx (stepIdx T K t)) -
      q x (nodeIdx (stepIdx T K t))) * S x t
  let B₃ : ℝ → ℝ := fun t ↦
    ∫ x in (-L)..L, smoothCutoff R x * (q x (nodeIdx (stepIdx T K t)) - q x t) * S x t
  let B_cut : ℝ → ℝ := fun t ↦
    (∫ x in (-L)..L, 2 * 1 * q x t * deriv (smoothCutoff R) x * deriv (fun y ↦ φ y t) x) +
      ∫ x in (-L)..L, 1 * q x t * deriv (deriv (smoothCutoff R)) x * φ x t
  have hBcut_bd : ∀ t ∈ Icc 0 T, |B_cut t| ≤ Kcut / Real.sqrt R := fun t ht ↦
    (abs_add_le _ _).trans (by
      simpa [B_cut, L, Kcut] using elliptic_cutoff_terms_le (lam := 1) zero_lt_one hMq0 hC₁ hC₂
        hR_pos (hχ_deriv R hR_pos) (hq_meas t ht) (hMq t ht) (hφ_cd t) (hφ_neg t) (hφ_d_E t ht))
  have hsplit_t : ∀ t ∈ Ioo 0 T,
      (∑ k : Fin N, dc t k * ∫ x in (-L)..L, g x t * sineBasis L k x) +
        ∑ k : Fin N, c t k * ∫ x in (-L)..L, q x t *
          deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x =
      B₁ t + B₂ t + D_a t + B₃ t + B_cut t := fun t ht_oo ↦ by
    have ht := Ioo_subset_Icc_self ht_oo
    exact holmgren_step_splitting_at_t hR_pos hε_pos hA_pos hMq0 (c t) (dc t)
      (ha_meas _) (ha_lo _) (ha_hi _) (hw_int t ht) (hMw t ht)
      (hw_int _ (hnodeIdx_mem _)) (hMw _ (hnodeIdx_mem _)) (hq_meas t ht) (hMq t ht)
      (hq_meas _ (hnodeIdx_mem _)) (hMq _ (hnodeIdx_mem _)) (hdc_eq t ht_oo)
  have hB1_ii : IntervalIntegrable B₁ volume 0 T := by
    refine intervalIntegrable_stepwise hT hK1 (H := fun i t ↦
      (∑ j : Fin N, ∑ k : Fin N, (sineFreq L k) ^ 2 *
        (∫ x in (-L)..L, a_step i x * sineBasis L k x * sineBasis L j x) * c t k *
        ∫ x in (-L)..L, g x t * sineBasis L j x) -
      ∑ k : Fin N, (sineFreq L k) ^ 2 * c t k *
        ∫ x in (-L)..L, (a_step i x * sineBasis L k x) * g x t) (fun i _ ↦ ?_) fun t ht ↦ ?_
    · have hcont_j : ∀ j : Fin N,
          ContinuousOn (fun t ↦ ∫ x in (-L)..L, g x t * sineBasis L j x) (Icc 0 T) := fun j ↦ by
        obtain ⟨Cj, _, hCj⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L j) L
        exact (continuousOn_setIntegral_Ioc_mul_of_ae_bdd hL_pos (B := Cj)
          (continuous_sineBasis L j).aestronglyMeasurable.restrict
          ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hCj x hx)
          (fun t ht ↦ (integrableOn_const (C := Mw) (hs := measure_Ioc_lt_top.ne)).mono'
            (hg_meas t ht).restrict (ae_restrict_of_ae ((hg_bdd t ht).mono fun x hx ↦ by
              simpa [Real.norm_eq_abs] using hx))) hg_cont).congr
          fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
      refine ContinuousOn.sub
        (continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun k _ ↦
          (continuousOn_const.mul (continuous_apply k |>.comp hc_cont).continuousOn).mul
            (hcont_j j))
        (continuousOn_finsetSum _ fun k _ ↦
          (continuousOn_const.mul (continuous_apply k |>.comp hc_cont).continuousOn).mul ?_)
      · obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
        exact continuousOn_setIntegral_Ioc_mul_of_ae_bdd hL_pos (B := A * Ck)
          ((ha_meas i).mul (continuous_sineBasis L k).aestronglyMeasurable.restrict)
          (by
            filter_upwards [ha_lo i, ha_hi i, ae_restrict_mem measurableSet_Ioc] with x hlo hhi hx
            simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (le_trans hε_pos.le hlo)]
            exact mul_le_mul hhi (hCk x hx) (abs_nonneg _) hA_pos.le)
          (fun t ht ↦ (integrableOn_const (C := Mw) (hs := measure_Ioc_lt_top.ne)).mono'
            (hg_meas t ht).restrict (ae_restrict_of_ae ((hg_bdd t ht).mono fun x hx ↦ by
              simpa [Real.norm_eq_abs] using hx))) hg_cont
    · have hfn1 : (fun x ↦ a_step (stepIdx T K t) x * S x t *
          sineProj L N (fun y ↦ g y t) x) = fun x ↦ ∑ j : Fin N, ∑ k : Fin N,
          ((sineFreq L k) ^ 2 * c t k * ∫ y in (-L)..L, g y t * sineBasis L j y) *
          (a_step (stepIdx T K t) x * sineBasis L k x * sineBasis L j x) := by
        ext x
        rw [sineProj_apply, ← Fin.sum_univ_eq_sum_range
          (fun j : ℕ ↦ (∫ y in (-L)..L, g y t * sineBasis L j y) * sineBasis L j x) N]
        simp only [S, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have ha_int_i : ∀ k j : Fin N, IntervalIntegrable
          (fun x ↦ a_step (stepIdx T K t) x * sineBasis L k x * sineBasis L j x) volume (-L) L :=
        fun k j ↦ intervalIntegrable_a_sineBasis_mul (by linarith) hε_pos hA_pos (ha_meas _)
          (ha_lo _) (ha_hi _) k j
      have ha_int_g : ∀ k : Fin N, IntervalIntegrable
          (fun x ↦ ((sineFreq L k) ^ 2 * c t k) * (a_step (stepIdx T K t) x *
            sineBasis L k x * g x t)) volume (-L) L := fun k ↦ by
        obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
        refine intervalIntegrable_of_ae_abs_le (by linarith)
          (C := |(sineFreq L k) ^ 2 * c t k| * (A * Ck * Mw))
          (aestronglyMeasurable_const.mul
            (((ha_meas (stepIdx T K t)).mul
              (continuous_sineBasis L k).aestronglyMeasurable.restrict).mul
              (hg_meas t (Ioo_subset_Icc_self ht)).restrict)) ?_
        filter_upwards [ha_lo (stepIdx T K t), ha_hi (stepIdx T K t),
          ae_restrict_of_ae (hg_bdd t (Ioo_subset_Icc_self ht)),
          ae_restrict_mem measurableSet_Ioc] with x hlo hhi hxg hx
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (le_trans hε_pos.le hlo)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hhi (hCk x hx)
          (abs_nonneg _) hA_pos.le) hxg (abs_nonneg _) (mul_nonneg hA_pos.le
            (le_trans (abs_nonneg _) (hCk x hx)))) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hfn2 : (fun x ↦ a_step (stepIdx T K t) x * S x t * g x t) = fun x ↦ ∑ k : Fin N,
          ((sineFreq L k) ^ 2 * c t k) * (a_step (stepIdx T K t) x * sineBasis L k x * g x t) := by
        ext x; simp only [S, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have hfnB : (fun x ↦ a_step (stepIdx T K t) x * S x t *
            (sineProj L N (fun y ↦ g y t) x - g x t)) =
          fun x ↦ a_step (stepIdx T K t) x * S x t * sineProj L N (fun y ↦ g y t) x -
            a_step (stepIdx T K t) x * S x t * g x t := funext fun _ ↦ by ring
      have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
          (fun x ↦ ∑ k : Fin N,
            ((sineFreq L k) ^ 2 * c t k * ∫ y in (-L)..L, g y t * sineBasis L j y) *
            (a_step (stepIdx T K t) x * sineBasis L k x * sineBasis L j x)) volume (-L) L :=
        fun j _ ↦ (intervalIntegral_finset_sum
          (f := fun (k : Fin N) x ↦
            ((sineFreq L k) ^ 2 * c t k * ∫ y in (-L)..L, g y t * sineBasis L j y) *
            (a_step (stepIdx T K t) x * sineBasis L k x * sineBasis L j x))
          fun k _ ↦ (ha_int_i k j).const_mul _).1
      have hint_p : IntervalIntegrable
          (fun x ↦ a_step (stepIdx T K t) x * S x t * sineProj L N (fun y ↦ g y t) x)
          volume (-L) L := by
        rw [hfn1]; exact (intervalIntegral_finset_sum hsum_j).1
      have hint_g : IntervalIntegrable
          (fun x ↦ a_step (stepIdx T K t) x * S x t * g x t) volume (-L) L := by
        rw [hfn2]; exact (intervalIntegral_finset_sum fun k _ ↦ ha_int_g k).1
      dsimp only [B₁]
      rw [hfnB, intervalIntegral.integral_sub hint_p hint_g, hfn1, hfn2,
        (intervalIntegral_finset_sum hsum_j).2,
        (intervalIntegral_finset_sum fun k _ ↦ ha_int_g k).2]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(intervalIntegral_finset_sum
          (f := fun (k : Fin N) x ↦
            ((sineFreq L k) ^ 2 * c t k * ∫ y in (-L)..L, g y t * sineBasis L j y) *
            (a_step (stepIdx T K t) x * sineBasis L k x * sineBasis L j x))
          fun k _ ↦ (ha_int_i k j).const_mul _).2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
  have hB2_ii : IntervalIntegrable B₂ volume 0 T := by
    refine intervalIntegrable_step_mul_S hT hK1 hc_cont
      (F := fun i x t ↦ smoothCutoff R x * a_step i x * (w x t - w x (nodeIdx i)))
      (fun i _ k ↦ ?_) (fun t ht k ↦ ?_)
    · obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
      refine (continuousOn_setIntegral_Ioc_mul_of_ae_bdd hL_pos (B := A * Ck)
        (((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
          (ha_meas i)).mul (continuous_sineBasis L k).aestronglyMeasurable.restrict)
        (by
          filter_upwards [ha_lo i, ha_hi i, ae_restrict_mem measurableSet_Ioc] with x hlo hhi hx
          simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x),
            abs_of_nonneg (le_trans hε_pos.le hlo)]
          exact mul_le_mul ((mul_le_mul (smoothCutoff_le_one R x) hhi (le_trans hε_pos.le hlo)
            zero_le_one).trans_eq (one_mul _)) (hCk x hx) (abs_nonneg _) hA_pos.le)
        (fun t ht ↦ ((hw_int t ht).sub (hw_int (nodeIdx i) (hnodeIdx_mem i))).integrableOn)
        (fun t₀ ht₀ ↦ by
          simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using hw_cont_loc t₀ ht₀)).congr
        fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ by
          simp only [Pi.mul_apply, Pi.sub_apply]; ring
    · obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
      have ht' := Ioo_subset_Icc_self ht
      refine intervalIntegrable_of_ae_abs_le (by linarith) (C := A * (Mw + Mw) * Ck)
        ((((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
          (ha_meas (stepIdx T K t))).mul ((hw_int t ht').sub
            (hw_int _ (hnodeIdx_mem _))).aestronglyMeasurable.restrict).mul
          (continuous_sineBasis L k).aestronglyMeasurable.restrict) ?_
      filter_upwards [ha_lo (stepIdx T K t), ha_hi (stepIdx T K t),
        ae_restrict_of_ae (hMw t ht'), ae_restrict_of_ae (hMw _ (hnodeIdx_mem _)),
        ae_restrict_mem measurableSet_Ioc] with x hlo hhi hwt hwi hx
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x),
        abs_of_nonneg (le_trans hε_pos.le hlo)]
      exact mul_le_mul (mul_le_mul ((mul_le_mul (smoothCutoff_le_one R x) hhi
        (le_trans hε_pos.le hlo) zero_le_one).trans_eq (one_mul _))
        ((abs_sub _ _).trans (add_le_add hwt hwi))
        (abs_nonneg _) hA_pos.le) (hCk x hx) (abs_nonneg _)
        (mul_nonneg hA_pos.le (add_nonneg hMw0 hMw0))
  have hDa_ii : IntervalIntegrable D_a volume 0 T := by
    refine intervalIntegrable_step_mul_S hT hK1 hc_cont
      (F := fun i x _ ↦ smoothCutoff R x * (a_step i x * w x (nodeIdx i) - q x (nodeIdx i)))
      (fun _ _ _ ↦ continuousOn_const) (fun t _ k ↦ ?_)
    obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
    refine intervalIntegrable_of_ae_abs_le (by linarith) (C := (A * Mw + Mq) * Ck)
      (((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
        (((ha_meas (stepIdx T K t)).mul
          (hw_int _ (hnodeIdx_mem _)).aestronglyMeasurable.restrict).sub
          (hq_meas _ (hnodeIdx_mem _)).restrict)).mul
        (continuous_sineBasis L k).aestronglyMeasurable.restrict) ?_
    filter_upwards [ha_lo (stepIdx T K t), ha_hi (stepIdx T K t),
      ae_restrict_of_ae (hMw _ (hnodeIdx_mem _)), ae_restrict_of_ae (hMq _ (hnodeIdx_mem _)),
      ae_restrict_mem measurableSet_Ioc] with x hlo hhi hwx hqx hx
    rw [abs_mul, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
    have ha_abs : |a_step (stepIdx T K t) x| ≤ A := by rwa [abs_of_nonneg (le_trans hε_pos.le hlo)]
    have h1 : |a_step (stepIdx T K t) x * w x (nodeIdx (stepIdx T K t)) -
        q x (nodeIdx (stepIdx T K t))| ≤ A * Mw + Mq := (abs_sub _ _).trans (by
      rw [abs_mul]; exact add_le_add (mul_le_mul ha_abs hwx (abs_nonneg _) hA_pos.le) hqx)
    exact mul_le_mul ((mul_le_mul (smoothCutoff_le_one R x) h1 (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)) (hCk x hx) (abs_nonneg _)
      (add_nonneg (mul_nonneg hA_pos.le hMw0) hMq0)
  have hB3_ii : IntervalIntegrable B₃ volume 0 T := by
    refine intervalIntegrable_step_mul_S hT hK1 hc_cont
      (F := fun i x t ↦ smoothCutoff R x * (q x (nodeIdx i) - q x t))
      (fun i _ k ↦ ?_) (fun t ht k ↦ ?_)
    · obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
      exact (continuousOn_setIntegral_Ioc_mul_of_ae_bdd hL_pos (B := Ck)
        ((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
          (continuous_sineBasis L k).aestronglyMeasurable.restrict)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (smoothCutoff_le_one R x)).trans (hCk x hx))
        (fun t ht ↦ ((hq_int_loc (nodeIdx i) (hnodeIdx_mem i)).sub
          (hq_int_loc t ht)).mono_set Ioc_subset_Icc_self)
        (fun t₀ ht₀ ↦ by
          simpa only [Pi.sub_apply, sub_sub_sub_cancel_left,
            abs_sub_comm] using hq_cont_loc t₀ ht₀)).congr
        fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ by
          simp only [Pi.mul_apply, Pi.sub_apply]; ring
    · obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
      have ht' := Ioo_subset_Icc_self ht
      refine intervalIntegrable_of_ae_abs_le (by linarith) (C := (Mq + Mq) * Ck)
        (((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
          ((hq_meas _ (hnodeIdx_mem _)).restrict.sub (hq_meas t ht').restrict)).mul
          (continuous_sineBasis L k).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_of_ae (hMq _ (hnodeIdx_mem _)), ae_restrict_of_ae (hMq t ht'),
        ae_restrict_mem measurableSet_Ioc] with x hq1 hq2 hx
      rw [abs_mul, abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
      exact mul_le_mul ((mul_le_mul (smoothCutoff_le_one R x)
        ((abs_sub _ _).trans (add_le_add hq1 hq2))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (hCk x hx) (abs_nonneg _)
        (add_nonneg hMq0 hMq0)
  have hBcut_ii : IntervalIntegrable B_cut volume 0 T := by
    have hcont_c : ContinuousOn B_cut (Icc 0 T) := by
      have h1 : ContinuousOn (fun t ↦ ∑ k : Fin N, c t k * ∫ x in (-L)..L,
          (2 * 1 * deriv (smoothCutoff R) x * deriv (sineBasis L k) x +
            1 * deriv (deriv (smoothCutoff R)) x * sineBasis L k x) * q x t) (Icc 0 T) :=
        continuousOn_finsetSum _ fun k _ ↦
          (continuous_apply k |>.comp hc_cont).continuousOn.mul (by
            have hbas : ContDiff ℝ ∞ (fun x ↦
                2 * 1 * deriv (smoothCutoff R) x * deriv (sineBasis L k) x +
                  1 * deriv (deriv (smoothCutoff R)) x * sineBasis L k x) :=
              ((((contDiff_const (c := (2 * 1 : ℝ))).mul
                (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R))).mul
                (contDiff_deriv_of_contDiff_infty (contDiff_sineBasis L k))).add
                (((contDiff_const (c := (1 : ℝ))).mul (contDiff_deriv_of_contDiff_infty
                  (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R)))).mul
                  (contDiff_sineBasis L k)))
            obtain ⟨Cb, _, hCb⟩ := continuous_abs_le_on_Ioc hbas.continuous L
            exact continuousOn_setIntegral_Ioc_mul_of_ae_bdd hL_pos (B := Cb)
              hbas.continuous.aestronglyMeasurable.restrict
              ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hCb x hx)
              (fun t ht ↦ (hq_int_loc t ht).mono_set Ioc_subset_Icc_self) hq_cont_loc)
      refine h1.congr fun t ht ↦ ?_
      have hi_aux : ∀ (wfn : ℝ → ℝ), Continuous wfn → ∀ k : Fin N, IntervalIntegrable
          (fun x ↦ c t k * (wfn x * q x t)) volume (-L) L := fun wfn hwfn k ↦ by
        obtain ⟨Cb, _, hCb⟩ := continuous_abs_le_on_Ioc hwfn L
        refine intervalIntegrable_of_ae_abs_le (by linarith) (C := |c t k| * (Cb * Mq))
          (aestronglyMeasurable_const.mul (hwfn.aestronglyMeasurable.restrict.mul
            (hq_meas t ht).restrict)) ?_
        filter_upwards [ae_restrict_of_ae (hMq t ht),
          ae_restrict_mem measurableSet_Ioc] with x hqx hx
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hCb x hx) hqx (abs_nonneg _) ((abs_nonneg _).trans (hCb x hx)))
          (abs_nonneg _)
      have hi1 : ∀ k ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable (fun x ↦
          c t k * (2 * 1 * deriv (smoothCutoff R) x * deriv (sineBasis L k) x * q x t))
          volume (-L) L := fun k _ ↦ by
        simpa only [mul_assoc] using hi_aux
          (fun x ↦ 2 * 1 * deriv (smoothCutoff R) x * deriv (sineBasis L k) x)
          ((continuous_const.mul
            (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R)).continuous).mul
            (contDiff_deriv_of_contDiff_infty (contDiff_sineBasis L k)).continuous) k
      have hi2 : ∀ k ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable (fun x ↦
          c t k * (1 * deriv (deriv (smoothCutoff R)) x * sineBasis L k x * q x t))
          volume (-L) L := fun k _ ↦ by
        simpa only [mul_assoc] using hi_aux
          (fun x ↦ 1 * deriv (deriv (smoothCutoff R)) x * sineBasis L k x)
          ((continuous_const.mul
            (contDiff_deriv_of_contDiff_infty
              (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R))).continuous).mul
            (continuous_sineBasis L k)) k
      have hi_sum : ∀ k ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable (fun x ↦
          c t k * ((2 * 1 * deriv (smoothCutoff R) x * deriv (sineBasis L k) x +
            1 * deriv (deriv (smoothCutoff R)) x * sineBasis L k x) * q x t))
          volume (-L) L := fun k hk ↦ by
        rw [show (fun x ↦ c t k * ((2 * 1 * deriv (smoothCutoff R) x * deriv (sineBasis L k) x +
              1 * deriv (deriv (smoothCutoff R)) x * sineBasis L k x) * q x t)) =
            fun x ↦ c t k * (2 * 1 * deriv (smoothCutoff R) x * deriv (sineBasis L k) x * q x t) +
              c t k * (1 * deriv (deriv (smoothCutoff R)) x * sineBasis L k x * q x t) from
          funext fun _ ↦ by ring]
        exact (hi1 k hk).add (hi2 k hk)
      have hi_1_tot : IntervalIntegrable
          (fun x ↦ 2 * 1 * q x t * deriv (smoothCutoff R) x * deriv (fun y ↦ φ y t) x)
          volume (-L) L := by
        rw [show (fun x ↦ 2 * 1 * q x t * deriv (smoothCutoff R) x * deriv (fun y ↦ φ y t) x) =
            fun x ↦ ∑ k : Fin N,
              c t k * (2 * 1 * deriv (smoothCutoff R) x * deriv (sineBasis L k) x * q x t) from
          funext fun x ↦ by
            simp only [hφ_d t x, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; ring]
        exact (intervalIntegral_finset_sum hi1).1
      have hi_2_tot : IntervalIntegrable
          (fun x ↦ 1 * q x t * deriv (deriv (smoothCutoff R)) x * φ x t) volume (-L) L := by
        rw [show (fun x ↦ 1 * q x t * deriv (deriv (smoothCutoff R)) x * φ x t) =
            fun x ↦ ∑ k : Fin N,
              c t k * (1 * deriv (deriv (smoothCutoff R)) x * sineBasis L k x * q x t) from
          funext fun x ↦ by
            simp only [φ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; ring]
        exact (intervalIntegral_finset_sum hi2).1
      have hfn : (fun x ↦ ∑ k : Fin N, c t k * ((2 * 1 * deriv (smoothCutoff R) x *
            deriv (sineBasis L k) x + 1 * deriv (deriv (smoothCutoff R)) x *
            sineBasis L k x) * q x t)) =
          fun x ↦ (2 * 1 * q x t * deriv (smoothCutoff R) x * deriv (fun y ↦ φ y t) x) +
            1 * q x t * deriv (deriv (smoothCutoff R)) x * φ x t := by
        ext x
        simp only [φ, hφ_d t x, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
        congr 1 <;> (refine Finset.sum_congr rfl fun k _ ↦ ?_; ring)
      dsimp only [B_cut]
      rw [← intervalIntegral.integral_add hi_1_tot hi_2_tot, ← hfn,
        (intervalIntegral_finset_sum hi_sum).2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    exact hcont_c.intervalIntegrable_of_Icc hT.le
  have haS_sq_int : ∀ s ∈ Ioo 0 T,
      IntervalIntegrable (fun x ↦ a_step (stepIdx T K s) x * S x s ^ 2) volume (-L) L :=
    fun s _ ↦ by
      obtain ⟨CS, _, hCS⟩ := continuous_abs_le_on_Ioc (hS_cont s) L
      refine intervalIntegrable_of_ae_abs_le (by linarith) (C := A * CS ^ 2)
        ((ha_meas (stepIdx T K s)).mul ((hS_cont s).pow 2).aestronglyMeasurable.restrict) ?_
      filter_upwards [ha_lo (stepIdx T K s), ha_hi (stepIdx T K s),
        ae_restrict_mem measurableSet_Ioc] with x hlo hhi hx
      rw [abs_mul, abs_of_nonneg (le_trans hε_pos.le hlo), abs_of_nonneg (sq_nonneg _),
        ← sq_abs (S x s)]
      exact mul_le_mul hhi (pow_le_pow_left₀ (abs_nonneg _) (hCS x hx) 2)
        (sq_nonneg _) hA_pos.le
  have haS_nonneg : ∀ s ∈ Ioo 0 T, 0 ≤ ∫ x in (-L)..L, a_step (stepIdx T K s) x * S x s ^ 2 :=
    fun s _ ↦ by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_nonneg_ae measurableSet_Ioc ?_
      have ha_lo_s := ha_lo (stepIdx T K s)
      rw [ae_restrict_iff' measurableSet_Ioc] at ha_lo_s
      filter_upwards [ha_lo_s] with x hx hmem
      exact mul_nonneg (le_trans hε_pos.le (hx hmem)) (sq_nonneg _)
  have hB1_bd : |∫ t in (0 : ℝ)..T, B₁ t| < η / 8 :=
    holmgren_B1_bound hL_pos hT hε_pos hA_pos hMw0 ha_meas ha_lo ha_hi hg_meas hg_bdd hg_cont
      hS_cont haS_sq_int haS_ii haS_nonneg hS_energy hB1_ii hterm1
  have hD_pos : 2 * A * Mw < 2 * Mq / ε + 2 * A * Mw + 1 := by
    have h0 : 0 ≤ 2 * Mq / ε := div_nonneg (mul_nonneg zero_le_two hMq0) hε_pos.le
    linarith
  have hD_pos' : 2 * Mq / ε < 2 * Mq / ε + 2 * A * Mw + 1 := by
    have h0 : 0 ≤ 2 * A * Mw := mul_nonneg (mul_nonneg zero_le_two hA_pos.le) hMw0
    linarith
  have hB2_bd : |∫ t in (0 : ℝ)..T, B₂ t| < η / 8 :=
    holmgren_B2_bound hR_pos hT hε_pos hA_pos hMw0 hEθ_nonneg hD_pos hη hKw1 hK1 (le_max_left _ _)
      hnodeIdx_mem hstep_node ha_meas ha_lo ha_hi hw_int hMw hKw hS_cont haS_sq_int haS_ii
      haS_nonneg hS_energy hB2_ii
  have hDa_bd : |∫ t in (0 : ℝ)..T, D_a t| < η / 8 :=
    holmgren_Da_bound hR_pos hT hε_pos hε_le1 hA_pos hMw0 hMq0 hEθ_nonneg hη hnodeIdx_mem
      ha_meas ha_lo ha_hi hw_int hMw hq_meas hMq hmon hzero (fun _ _ ↦ rfl) hS_cont haS_sq_int
      haS_ii haS_nonneg hS_energy hε_small hDa_ii
  have hB3_bd : |∫ t in (0 : ℝ)..T, B₃ t| < η / 8 :=
    holmgren_B3_bound hR_pos hT hε_pos hMq0 hEθ_nonneg hD_pos' hη hKq1 hK1 (le_max_right _ _)
      hnodeIdx_mem hstep_node ha_meas ha_lo hq_meas hMq hKq hS_cont haS_sq_int haS_ii
      haS_nonneg hS_energy hB3_ii
  have hBcut_int_bd : |∫ t in (0 : ℝ)..T, B_cut t| < η / 4 := by
    have h1 : |∫ t in (0 : ℝ)..T, B_cut t| ≤ ∫ t in (0 : ℝ)..T, Kcut / Real.sqrt R := by
      refine (intervalIntegral.abs_integral_le_integral_abs hT.le).trans
        (intervalIntegral.integral_mono_on hT.le hBcut_ii.abs intervalIntegrable_const
          fun t ht ↦ hBcut_bd t ht)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    exact h1.trans_lt (by simpa [mul_div_assoc] using hR_small)
  rw [hfull_eq, hgal]
  have h_eq_sum : ∫ t in (0 : ℝ)..T,
      ((∑ k : Fin N, dc t k * ∫ x in (-L)..L, g x t * sineBasis L k x) +
        ∑ k : Fin N, c t k * ∫ x in (-L)..L, q x t *
          deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x) =
      (∫ t in (0 : ℝ)..T, B₁ t) + (∫ t in (0 : ℝ)..T, B₂ t) + (∫ t in (0 : ℝ)..T, D_a t) +
        (∫ t in (0 : ℝ)..T, B₃ t) + ∫ t in (0 : ℝ)..T, B_cut t := by
    rw [intervalIntegral.integral_congr_ae ?_]
    · rw [intervalIntegral.integral_add (((hB1_ii.add hB2_ii).add hDa_ii).add hB3_ii) hBcut_ii,
        intervalIntegral.integral_add ((hB1_ii.add hB2_ii).add hDa_ii) hB3_ii,
        intervalIntegral.integral_add (hB1_ii.add hB2_ii) hDa_ii,
        intervalIntegral.integral_add hB1_ii hB2_ii]
    · have hne : ({0, T} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
        rw [mem_ae_iff, compl_compl]; exact (Set.toFinite {0, T}).measure_zero _
      filter_upwards [hne] with t ht ht_mem
      rw [uIoc_of_le hT.le] at ht_mem
      exact hsplit_t t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 fun hEq ↦ ht (by simp [hEq])⟩
  rw [h_eq_sum]
  refine le_of_lt ?_
  calc |(∫ x in (-L)..L, g x T * (θ x - sineProj L N θ x)) +
        ((∫ t in (0 : ℝ)..T, B₁ t) + (∫ t in (0 : ℝ)..T, B₂ t) + (∫ t in (0 : ℝ)..T, D_a t) +
          (∫ t in (0 : ℝ)..T, B₃ t) + ∫ t in (0 : ℝ)..T, B_cut t)|
      ≤ |∫ x in (-L)..L, g x T * (θ x - sineProj L N θ x)| +
          (|∫ t in (0 : ℝ)..T, B₁ t| + |∫ t in (0 : ℝ)..T, B₂ t| + |∫ t in (0 : ℝ)..T, D_a t| +
            |∫ t in (0 : ℝ)..T, B₃ t| + |∫ t in (0 : ℝ)..T, B_cut t|) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < η / 4 + (η / 8 + η / 8 + η / 8 + η / 8 + η / 4) := by linarith
    _ = η := by ring

/-- **Brézis–Crandall (1979) 1D Parabolic `L¹ ∩ L^∞` Uniqueness (`s.firstsol`)**:
if `Ψ : ℝ → ℝ` is continuous and nondecreasing, `T > 0`, and `u₁, u₂` are distributional
solutions of `u_t - (Ψ(u))_{xx} = 0` on `ℝ × (0, T]` with the same initial datum `u₀`, then
`u₁(·, t) = u₂(·, t)` almost everywhere for every `t ∈ [0, T]`. -/
theorem filtration_distributional_uniqueness_1D {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hΨ_mono : Monotone Ψ) {u₀ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hsol₁ : IsDistributionalFiltrationSol1D Ψ u₀ u₁ T)
    (hsol₂ : IsDistributionalFiltrationSol1D Ψ u₀ u₂ T) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x, u₁ x t = u₂ x t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hu1_int := hsol₁.1 0 ⟨le_rfl, hT.le⟩
    have hu2_int := hsol₂.1 0 ⟨le_rfl, hT.le⟩
    have h_tend : Tendsto (fun s ↦ ∫ x : ℝ, |u₁ x s - u₂ x s|) (𝓝[>] 0)
        (𝓝 (∫ x : ℝ, |u₁ x 0 - u₂ x 0|)) := by
      have hsub_tend : Tendsto (fun s ↦ ∫ x : ℝ, |(u₁ x s - u₁ x 0) - (u₂ x s - u₂ x 0)|)
          (𝓝[Icc 0 T] 0) (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          (Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_)
          ((hsol₁.2.1 0 ⟨le_rfl, hT.le⟩).add (hsol₂.2.1 0 ⟨le_rfl, hT.le⟩) |>.trans_eq (by simp))
        have hi1 : Integrable (fun x ↦ |u₁ x s - u₁ x 0|) := ((hsol₁.1 s hs).sub hu1_int).abs
        have hi2 : Integrable (fun x ↦ |u₂ x s - u₂ x 0|) := ((hsol₂.1 s hs).sub hu2_int).abs
        rw [← integral_add hi1 hi2]
        exact integral_mono (((hsol₁.1 s hs).sub hu1_int).sub ((hsol₂.1 s hs).sub hu2_int)).abs
          (hi1.add hi2) fun x ↦ abs_sub _ _
      have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := nhdsWithin_le_iff.2
        (mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩)
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Icc 0 T :=
        mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT, fun _ hx ↦ ⟨hx.2.le, hx.1.le⟩⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hev.mono fun s hs ↦ ?_) (hsub_tend.mono_left hnhds_le)
      have hi_s : Integrable (fun x ↦ |u₁ x s - u₂ x s|) := ((hsol₁.1 s hs).sub (hsol₂.1 s hs)).abs
      have hi_0 : Integrable (fun x ↦ |u₁ x 0 - u₂ x 0|) := (hu1_int.sub hu2_int).abs
      rw [Real.norm_eq_abs, ← integral_sub hi_s hi_0]
      refine abs_integral_le_integral_abs.trans (integral_mono (hi_s.sub hi_0).abs
        (((hsol₁.1 s hs).sub hu1_int).sub ((hsol₂.1 s hs).sub hu2_int)).abs fun x ↦ ?_)
      have htri := abs_abs_sub_abs_le_abs_sub (u₁ x s - u₂ x s) (u₁ x 0 - u₂ x 0)
      simpa only [sub_sub_sub_comm] using htri
    have hev_zero : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ x : ℝ, |u₁ x s - u₂ x s| = 0 := by
      have hev_Ioo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 T :=
        mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, hT, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
      refine hev_Ioo.mono fun s hs ↦ ?_
      have hae := filtration_distributional_uniqueness_terminal_1D hΨ hΨ_mono hs.1
        (hsol₁.mono_horizon hΨ hs.1.le hs.2.le) (hsol₂.mono_horizon hΨ hs.1.le hs.2.le)
      exact integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx])
    have hint0 : ∫ x : ℝ, |u₁ x 0 - u₂ x 0| = 0 :=
      tendsto_nhds_unique h_tend (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hu1_int.sub hu2_int).abs).1 hint0
    exact hae0.mono fun _ hx ↦ sub_eq_zero.1 (abs_eq_zero.1 hx)
  · exact filtration_distributional_uniqueness_terminal_1D hΨ hΨ_mono ht_pos
      (hsol₁.mono_horizon hΨ ht_pos.le ht.2) (hsol₂.mono_horizon hΨ ht_pos.le ht.2)

end ParabolicUniqueness

/-! ### 2. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `filtration_distributional_uniqueness_1D`: for `Ψ = 0`, any
distributional solution on `[0, 1]` with the smooth bump initial datum equals the stationary bump
almost everywhere at every `t ∈ [0, 1]`. -/
theorem filtration_uniqueness_zero_nonlinearity_witness :
    ∃ u₀ : ℝ → ℝ, u₀ 0 = 1 ∧
      IsDistributionalFiltrationSol1D (fun _ ↦ 0) u₀ (fun x _ ↦ u₀ x) 1 ∧
      ∀ u : ℝ → ℝ → ℝ, IsDistributionalFiltrationSol1D (fun _ ↦ 0) u₀ u 1 →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x, u x t = u₀ x := by
  obtain ⟨u₀, hsol, hu0⟩ := isDistributionalFiltrationSol1D_zero_nonlinearity_witness
  exact ⟨u₀, hu0, hsol, fun u hu t ht ↦
    filtration_distributional_uniqueness_1D continuous_const monotone_const
      zero_lt_one hu hsol t ht⟩

/-- Negative witness showing the `0 < T` hypothesis is sharp for
`filtration_distributional_uniqueness_1D`: at horizon `T = 0`, the time integral `∫ t in 0..0`
vanishes identically, so two distinct functions agreeing nowhere on `ℝ` can both satisfy
`IsDistributionalFiltrationSol1D` at `T = 0`. -/
theorem not_filtration_uniqueness_at_zero_horizon :
    ∃ u₁ u₂ : ℝ → ℝ → ℝ,
      IsDistributionalFiltrationSol1D id (fun x ↦ Real.smoothTransition (1 - x ^ 2)) u₁ 0 ∧
      IsDistributionalFiltrationSol1D id (fun x ↦ Real.smoothTransition (1 - x ^ 2)) u₂ 0 ∧
      ¬ (∀ᵐ x, u₁ x 0 = u₂ x 0) := by
  let u₀ : ℝ → ℝ := fun x ↦ Real.smoothTransition (1 - x ^ 2)
  have hu0_int : Integrable u₀ :=
    ((Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub (contDiff_id.pow 2)))
      |>.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
        fun x hx ↦ by_contra fun hn ↦ Function.mem_support.1 hx
          (Real.smoothTransition.zero_of_nonpos (by
            rw [mem_Icc, not_and_or, not_le, not_le] at hn
            simp only [id_eq] at *
            rcases hn with h | h <;> nlinarith)))
  refine ⟨fun x _ ↦ u₀ x, fun x _ ↦ -u₀ x, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ hu0_int, fun _ _ ↦ by simpa using tendsto_const_nhds,
      ⟨1, fun _ _ ↦ Eventually.of_forall fun x ↦ by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _⟩, fun φ ⟨_, _, ⟨δ, hδ, htm⟩⟩ ↦ ?_⟩
    simp only [intervalIntegral.integral_same, zero_add]
    have h0 : ∀ x, φ x 0 = 0 := fun x ↦ htm x 0 (by linarith)
    simp [h0]
  · refine ⟨fun _ _ ↦ hu0_int.neg, fun _ _ ↦ by simpa using tendsto_const_nhds,
      ⟨1, fun _ _ ↦ Eventually.of_forall fun x ↦ by
        rw [abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _⟩, fun φ ⟨_, _, ⟨δ, hδ, htm⟩⟩ ↦ ?_⟩
    simp only [intervalIntegral.integral_same, zero_add]
    have h0 : ∀ x, φ x 0 = 0 := fun x ↦ htm x 0 (by linarith)
    simp [h0]
  · intro hae
    have hset : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ {x : ℝ | u₀ x ≠ -u₀ x} := fun x hx ↦ by
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith only [hx.1, hx.2]
      have hpos : 0 < u₀ x := Real.smoothTransition.pos_of_pos (by linarith)
      intro h; linarith
    have hmeas0 : volume {x : ℝ | u₀ x ≠ -u₀ x} = 0 := by simpa [ae_iff] using hae
    have hle := (measure_mono hset).trans_eq hmeas0
    rw [Real.volume_Icc] at hle
    norm_num at hle

end Witnesses

end PorousMedium
