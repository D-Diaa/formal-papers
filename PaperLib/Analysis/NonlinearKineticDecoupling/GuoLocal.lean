/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoLocalBounds

/-!
# Local-in-Time `IsGuoApproxPdeSolOn` Existence for the Cutoff Boltzmann Perturbation

Passes the $C^\infty$ Picard sequence `picardSeq` from `GuoPicard` to the limit $h$ on
$[0, \Delta t]$, establishes Sobolev and $\nu$-norm a priori bounds via Fatou–Tonelli, proves the
time-derivative PDE via uniform convergence and FTC, and constructs `IsGuoApproxPdeSolOn` with
propagated fourth velocity moments via `isGuoApproxPdeSolOn_of_duhamel_pde` and
`vel_four_moment_of_uniform_gronwall`.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open PaperLib.Analysis.NonlinearKineticDecoupling
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section LocalApproxPdeSol

private lemma isDuhamelForcing_picard_limit {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R Δt : ℝ} (_hR : 0 < R) (hΔt_pos : 0 < Δt)
    {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {B_fn : ℕ → ℝ} (hB_nn : ∀ k, 0 ≤ B_fn k)
    {D_fn : ℕ → ℕ → ℝ} (hD_lim : ∀ k, Tendsto (D_fn k) atTop (nhds 0))
    (hu_st : ∀ n : ℕ, IsPicardState d γ b Δt (picardSeq d γ b R φ₀ n))
    (hu_bdd : ∀ k n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) Δt,
      phaseNormSq d (N + k) (picardSeq d γ b R φ₀ n t) ≤ B_fn k)
    (hu_nu_int : ∀ k n : ℕ, (∫ t in (0 : ℝ)..Δt,
      phaseNuNormSq d γ b (N + k) (picardSeq d γ b R φ₀ n t)) ≤ B_fn k)
    (hu_diff : ∀ k r n : ℕ, r ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) Δt,
      phaseNormSq d (N + k) (fun x v ↦
        picardSeq d γ b R φ₀ n t x v - picardSeq d γ b R φ₀ r t x v) ≤ D_fn k r)
    (hφ_zero_eq : ∀ n ≥ 1, picardSeq d γ b R φ₀ n 0 = φ₀) :
    let h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun t x v ↦
      limUnder atTop (fun n ↦ picardSeq d γ b R φ₀ n t x v)
    h 0 = φ₀ ∧
    IsDuhamelForcing d Δt h ∧
    (∀ α β : Fin d → ℕ, ∀ ε > 0, ∃ N₀ : ℕ,
      ∀ n ≥ N₀, ∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ x v,
      |phasePartialDeriv α β (picardSeq d γ b R φ₀ n t) x v -
        phasePartialDeriv α β (h t) x v| ≤ ε) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ k : ℕ, phaseSobolevENorm k (h t) < ⊤) ∧
    (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) Δt, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k →
        ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ C) ∧
    (∀ M : ℕ, d + 2 ≤ M → ∃ C_HM : ℝ, 0 ≤ C_HM ∧
      (∀ s ∈ Set.Icc (0 : ℝ) Δt, phaseNormSq d M (h s) ≤ C_HM) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 Δt)), HasPhaseNuNorm d γ b M (h s)) ∧
      IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 Δt) := by
  intro h
  let u := picardSeq d γ b R φ₀
  let C_sob : ℝ := phaseSobolevLinfConst d * Real.sqrt ((phaseMultiIndices d (d + 2)).card : ℝ)
  have hCsob_nn : 0 ≤ C_sob :=
    mul_nonneg (phaseSobolevLinfConst_nonneg d) (Real.sqrt_nonneg _)
  have hu_diff_pt : ∀ α β : Fin d → ℕ, ∀ r n : ℕ, r ≤ n →
      ∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ x v,
        |phasePartialDeriv α β (u n t) x v - phasePartialDeriv α β (u r t) x v| ≤
        C_sob * Real.sqrt (D_fn (∑ i, α i + ∑ i, β i + (d + 2)) r) := by
    intro α β r n hrn t ht x v
    let k : ℕ := ∑ i, α i + ∑ i, β i + (d + 2)
    have hsm_diff : IsPhaseSmooth d ∞ (fun y w ↦ u n t y w - u r t y w) :=
      ((hu_st n).duhamel.smooth t ht).sub ((hu_st r).duhamel.smooth t ht)
    have hfin_diff : ∀ l : ℕ, phaseSobolevENorm l (fun y w ↦ u n t y w - u r t y w) < ⊤ :=
      fun l ↦ phaseSobolevENorm_sub_lt_top_loc l ((hu_st n).duhamel.smooth t ht)
        (fun j ↦ (hu_st n).fin t ht j) ((hu_st r).duhamel.smooth t ht)
        (fun j ↦ (hu_st r).fin t ht j)
    have hlinf := abs_phasePartialDeriv_le_of_phaseNormSq d hsm_diff hfin_diff α β x v
    have hnorm_le : phaseNormSq d k (fun y w ↦ u n t y w - u r t y w) ≤
        phaseNormSq d (N + k) (fun y w ↦ u n t y w - u r t y w) :=
      phaseNormSq_mono (by omega) _
    have hsub_pt : phasePartialDeriv α β (fun y w ↦ u n t y w - u r t y w) x v =
        phasePartialDeriv α β (u n t) x v - phasePartialDeriv α β (u r t) x v :=
      congrFun (congrFun (phasePartialDeriv_sub α β
        ((hu_st n).duhamel.smooth t ht).of_infty
        ((hu_st r).duhamel.smooth t ht).of_infty) x) v
    rw [hsub_pt] at hlinf
    refine hlinf.trans (mul_le_mul_of_nonneg_left ?_ hCsob_nn)
    exact Real.sqrt_le_sqrt (hnorm_le.trans (hu_diff k r n hrn t ht))
  have h_cauchy_t : ∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ α β : Fin d → ℕ,
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≥ N₀, ∀ x v,
        |phasePartialDeriv α β (u n t) x v - phasePartialDeriv α β (u m t) x v| ≤ ε := by
    intro t ht α β ε hε
    let k : ℕ := ∑ i, α i + ∑ i, β i + (d + 2)
    have hsqrt_lim : Tendsto (fun r ↦ C_sob * Real.sqrt (D_fn k r)) atTop (nhds 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using
        tendsto_const_nhds.mul ((hD_lim k).sqrt)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hsqrt_lim) (ε / 2) (by linarith)
    refine ⟨N₀, fun n hn m hm x v ↦ ?_⟩
    have hbd_N0 : C_sob * Real.sqrt (D_fn k N₀) ≤ ε / 2 := by
      have h := hN₀ N₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCsob_nn (Real.sqrt_nonneg _))] at h
      exact h.le
    have h1 := (hu_diff_pt α β N₀ n hn t ht x v).trans hbd_N0
    have h2 := (hu_diff_pt α β N₀ m hm t ht x v).trans hbd_N0
    calc |phasePartialDeriv α β (u n t) x v - phasePartialDeriv α β (u m t) x v|
        ≤ |phasePartialDeriv α β (u n t) x v - phasePartialDeriv α β (u N₀ t) x v| +
          |phasePartialDeriv α β (u m t) x v - phasePartialDeriv α β (u N₀ t) x v| := by
            have := abs_sub_le (phasePartialDeriv α β (u n t) x v)
              (phasePartialDeriv α β (u N₀ t) x v) (phasePartialDeriv α β (u m t) x v)
            rwa [abs_sub_comm (phasePartialDeriv α β (u N₀ t) x v)] at this
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := by ring
  have h_unif_t : ∀ t ∈ Set.Icc (0 : ℝ) Δt,
      IsPhaseSmooth d ∞ (h t) ∧
      ∀ α β : Fin d → ℕ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x v,
        |phasePartialDeriv α β (u n t) x v - phasePartialDeriv α β (h t) x v| ≤ ε := by
    intro t ht
    obtain ⟨u_lim, hu_sm, hu_unif⟩ := isPhaseSmooth_infty_of_unif_cauchy
      (fun n ↦ (hu_st n).duhamel.smooth t ht) (h_cauchy_t t ht)
    have heq : h t = u_lim := by
      ext x v
      have ht1 : Tendsto (fun n ↦ u n t x v) atTop (nhds (u_lim x v)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := hu_unif 0 0 (ε / 2) (by linarith)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have h0 := hN₀ n hn x v
        simp only [phasePartialDeriv_zero_zero] at h0
        linarith
      exact ht1.limUnder_eq
    rw [heq]; exact ⟨hu_sm, hu_unif⟩
  have h_unif_all : ∀ α β : Fin d → ℕ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ x v,
        |phasePartialDeriv α β (u n t) x v - phasePartialDeriv α β (h t) x v| ≤ ε := by
    intro α β ε hε
    let k : ℕ := ∑ i, α i + ∑ i, β i + (d + 2)
    have hsqrt_lim : Tendsto (fun r ↦ C_sob * Real.sqrt (D_fn k r)) atTop (nhds 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using
        tendsto_const_nhds.mul ((hD_lim k).sqrt)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hsqrt_lim) ε hε
    refine ⟨N₀, fun n hn t ht x v ↦ ?_⟩
    have hbd_n : C_sob * Real.sqrt (D_fn k n) ≤ ε := by
      have h := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCsob_nn (Real.sqrt_nonneg _))] at h
      exact h.le
    have ht_pt : Tendsto (fun m ↦ |phasePartialDeriv α β (u n t) x v -
        phasePartialDeriv α β (u m t) x v|) atTop
        (nhds |phasePartialDeriv α β (u n t) x v - phasePartialDeriv α β (h t) x v|) := by
      have hlim_m : Tendsto (fun m ↦ phasePartialDeriv α β (u m t) x v) atTop
          (nhds (phasePartialDeriv α β (h t) x v)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨M₀, hM₀⟩ := (h_unif_t t ht).2 α β (δ / 2) (by linarith)
        refine ⟨M₀, fun m hm ↦ ?_⟩
        rw [Real.dist_eq]
        exact (hM₀ m hm x v).trans_lt (by linarith)
      exact (tendsto_const_nhds.sub hlim_m).abs
    refine le_of_tendsto ht_pt (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    rw [abs_sub_comm]
    exact (hu_diff_pt α β n m hm t ht x v).trans hbd_n
  have h0_eq : h 0 = φ₀ := by
    ext x v
    have hc : (fun n ↦ u n 0 x v) =ᶠ[atTop] fun _ ↦ φ₀ x v :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ congrFun (congrFun (hφ_zero_eq n hn) x) v⟩
    exact (tendsto_const_nhds.congr' hc.symm).limUnder_eq
  have hh_duh : IsDuhamelForcing d Δt h := by
    refine ⟨fun t ht ↦ (h_unif_t t ht).1, fun α β ↦ ?_⟩
    have hunif : TendstoUniformly
        (fun n (p : Set.Icc (0 : ℝ) Δt ×
            (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ↦
          phasePartialDeriv α β (u n p.1.1) p.2.1 p.2.2)
        (fun p ↦ phasePartialDeriv α β (h p.1.1) p.2.1 p.2.2) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := h_unif_all α β (ε / 2) (by linarith)
      refine eventually_atTop.mpr ⟨N₀, fun n hn p ↦ ?_⟩
      rw [dist_comm, Real.dist_eq]
      exact (hN₀ n hn p.1.1 p.1.2 p.2.1 p.2.2).trans_lt (by linarith)
    exact hunif.continuous
      (Filter.Eventually.of_forall fun n ↦ (hu_st n).duhamel.cont_deriv α β).frequently
  have hh_hm_all : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) Δt,
      (∀ p ∈ phaseMultiIndices d (N + k),
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) (volume.prod volume)) ∧
      phaseNormSq d (N + k) (h t) ≤ B_fn k := by
    intro k t ht
    let S := phaseMultiIndices d (N + k)
    let g_n : ℕ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun n q ↦
      ∑ p ∈ S, (phasePartialDeriv p.1 p.2 (u n t) q.1 q.2) ^ 2
    let g_lim : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      ∑ p ∈ S, (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2
    have hg_meas : ∀ n : ℕ, Measurable (fun q ↦ ENNReal.ofReal (g_n n q)) := fun n ↦ by
      refine ENNReal.measurable_ofReal.comp ?_
      exact Finset.measurable_sum S fun p _ ↦
        ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
          ((hu_st n).duhamel.smooth t ht).of_infty).continuous.pow 2).measurable
    have hgn_tend : ∀ q, Tendsto (fun n ↦ ENNReal.ofReal (g_n n q)) atTop
        (nhds (ENNReal.ofReal (g_lim q))) := fun q ↦ by
      refine ENNReal.tendsto_ofReal (tendsto_finset_sum_loc S fun p _ ↦ ?_)
      have ht_p : Tendsto (fun n ↦ phasePartialDeriv p.1 p.2 (u n t) q.1 q.2) atTop
          (nhds (phasePartialDeriv p.1 p.2 (h t) q.1 q.2)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := h_unif_all p.1 p.2 (ε / 2) (by linarith)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        exact (hN₀ n hn t ht q.1 q.2).trans_lt (by linarith)
      exact ht_p.pow 2
    have hfatou : (∫⁻ q, liminf (fun n ↦ ENNReal.ofReal (g_n n q)) atTop
          ∂(volume.prod volume)) ≤
        liminf (fun n ↦ ∫⁻ q, ENNReal.ofReal (g_n n q) ∂(volume.prod volume)) atTop :=
      lintegral_liminf_le hg_meas
    have hliminf_eq : (fun q ↦ liminf (fun n ↦ ENNReal.ofReal (g_n n q)) atTop) =
        fun q ↦ ENNReal.ofReal (g_lim q) := funext fun q ↦ (hgn_tend q).liminf_eq
    rw [hliminf_eq] at hfatou
    have hint_n_le : ∀ n, (∫⁻ q, ENNReal.ofReal (g_n n q) ∂(volume.prod volume)) ≤
        ENNReal.ofReal (B_fn k) := fun n ↦ by
      have hi : ∀ p ∈ S,
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 (u n t) q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
        integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
          ((hu_st n).duhamel.smooth t ht).of_infty ((hu_st n).fin t ht (N + k))
          (mem_phaseMultiIndices.mp hp)
      have hint_gn : Integrable (g_n n) (volume.prod volume) :=
        integrable_finset_sum_macro S hi
      have heq_int : (∫ q, g_n n q ∂(volume.prod volume)) = phaseNormSq d (N + k) (u n t) := by
        dsimp only [g_n]
        rw [integral_finset_sum_macro _ hi, phaseNormSq_def, ← Measure.volume_eq_prod]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_gn (.of_forall fun q ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), heq_int]
      exact ENNReal.ofReal_le_ofReal (hu_bdd k n t ht)
    have hliminf_rhs : liminf (fun n ↦ ∫⁻ q, ENNReal.ofReal (g_n n q) ∂(volume.prod volume))
        atTop ≤ ENNReal.ofReal (B_fn k) :=
      liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hint_n_le n)
    have hlint_lt : (∫⁻ q, ENNReal.ofReal (g_lim q) ∂(volume.prod volume)) ≤
        ENNReal.ofReal (B_fn k) := hfatou.trans hliminf_rhs
    have hglim_cont : Continuous g_lim := continuous_finset_sum_loc S fun p _ ↦
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
        (hh_duh.smooth t ht).of_infty).continuous.pow 2
    have hglim_int : Integrable g_lim (volume.prod volume) := by
      refine ⟨hglim_cont.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      have heq_e : (fun q ↦ ‖g_lim q‖ₑ) = fun q ↦ ENNReal.ofReal (g_lim q) :=
        funext fun q ↦ by
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [heq_e]
      exact hlint_lt.trans_lt ENNReal.ofReal_lt_top
    have hp_int : ∀ p ∈ S,
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦ by
      have hae : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) (volume.prod volume) :=
        ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
          (hh_duh.smooth t ht).of_infty).continuous.pow 2).aestronglyMeasurable
      refine hglim_int.mono' hae (.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [g_lim]
      exact Finset.single_le_sum (f := fun p ↦ (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hp
    refine ⟨hp_int, ?_⟩
    have heq_lim : (∫ q, g_lim q ∂(volume.prod volume)) = phaseNormSq d (N + k) (h t) := by
      dsimp only [g_lim]
      rw [integral_finset_sum_macro _ hp_int, phaseNormSq_def, ← Measure.volume_eq_prod]
    rw [← ofReal_integral_eq_lintegral_ofReal hglim_int (.of_forall fun q ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), heq_lim] at hlint_lt
    exact (ENNReal.ofReal_le_ofReal_iff (hB_nn k)).mp hlint_lt
  have hh_fin : ∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ k : ℕ, phaseSobolevENorm k (h t) < ⊤ :=
    fun t ht k ↦ phaseSobolevENorm_lt_top_of_l2 (hh_duh.smooth t ht).of_infty
      fun p hp ↦ (hh_hm_all k t ht).1 p
        (mem_phaseMultiIndices.mpr ((mem_phaseMultiIndices.mp hp).trans (Nat.le_add_left k N)))
  have hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) Δt, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k →
        ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ C := by
    intro k
    refine ⟨C_sob * Real.sqrt (B_fn (k + (d + 2))),
      mul_nonneg hCsob_nn (Real.sqrt_nonneg _), fun s hs α' β' hord x v ↦ ?_⟩
    have hlinf := abs_phasePartialDeriv_le_of_phaseNormSq d (hh_duh.smooth s hs)
      (hh_fin s hs) α' β' x v
    have hm1 : phaseNormSq d (∑ i, α' i + ∑ i, β' i + (d + 2)) (h s) ≤
        phaseNormSq d (N + (k + (d + 2))) (h s) :=
      phaseNormSq_mono (by omega) _
    refine hlinf.trans (mul_le_mul_of_nonneg_left ?_ hCsob_nn)
    exact Real.sqrt_le_sqrt (hm1.trans (hh_hm_all (k + (d + 2)) s hs).2)
  have hh_apriori : ∀ M : ℕ, d + 2 ≤ M → ∃ C_HM : ℝ, 0 ≤ C_HM ∧
      (∀ s ∈ Set.Icc (0 : ℝ) Δt, phaseNormSq d M (h s) ≤ C_HM) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 Δt)), HasPhaseNuNorm d γ b M (h s)) ∧
      IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 Δt := by
    intro M _
    have hu_M_nu : ∀ n : ℕ,
        (∫ s in (0 : ℝ)..Δt, phaseNuNormSq d γ b M (u n s)) ≤ B_fn M := by
      intro n
      have hii1 := (hu_st n).nu_int M
      have hii2 := (hu_st n).nu_int (N + M)
      have hm : (∫ s in (0 : ℝ)..Δt, phaseNuNormSq d γ b M (u n s)) ≤
          ∫ s in (0 : ℝ)..Δt, phaseNuNormSq d γ b (N + M) (u n s) :=
        intervalIntegral.integral_mono_on hΔt_pos.le hii1 hii2 fun s _ ↦
          phaseNuNormSq_mono hd hγ₀ hγ₁ hb (Nat.le_add_left M N) (u n s)
      exact hm.trans (hu_nu_int M n)
    let μ_t : Measure ℝ := volume.restrict (Set.Ioc 0 Δt)
    let μ_q : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) := volume.prod volume
    let S := phaseMultiIndices d M
    have hν_cont : Continuous (guoCollisionFreq d γ b) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
    have hν_nn : ∀ w, 0 ≤ guoCollisionFreq d γ b w := fun w ↦ by
      obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
      exact (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd w).1
    let fn_t : ℕ → ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun n r ↦ ∑ p ∈ S, guoCollisionFreq d γ b r.2.2 *
        (phasePartialDeriv p.1 p.2 (u n (Set.projIcc 0 Δt hΔt_pos.le r.1)) r.2.1 r.2.2) ^ 2
    let f_lim : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun r ↦
      ∑ p ∈ S, guoCollisionFreq d γ b r.2.2 *
        (phasePartialDeriv p.1 p.2 (h (Set.projIcc 0 Δt hΔt_pos.le r.1)) r.2.1 r.2.2) ^ 2
    have hmap_cont : Continuous
        (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (Set.projIcc 0 Δt hΔt_pos.le r.1, r.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    have hfn_cont : ∀ n, Continuous (fn_t n) := fun n ↦
      continuous_finset_sum_loc S fun p _ ↦
        (hν_cont.comp (continuous_snd.comp continuous_snd)).mul
          ((((hu_st n).duhamel.cont_deriv p.1 p.2).comp hmap_cont).pow 2)
    have hflim_cont : Continuous f_lim :=
      continuous_finset_sum_loc S fun p _ ↦
        (hν_cont.comp (continuous_snd.comp continuous_snd)).mul
          (((hh_duh.cont_deriv p.1 p.2).comp hmap_cont).pow 2)
    have hfn_meas : ∀ n, Measurable (fun r ↦ ENNReal.ofReal (fn_t n r)) := fun n ↦
      ENNReal.measurable_ofReal.comp (hfn_cont n).measurable
    have hfn_tend : ∀ r, Tendsto (fun n ↦ ENNReal.ofReal (fn_t n r)) atTop
        (nhds (ENNReal.ofReal (f_lim r))) := fun r ↦ by
      refine ENNReal.tendsto_ofReal (tendsto_finset_sum_loc S fun p _ ↦ ?_)
      have ht_p : Tendsto
          (fun n ↦ phasePartialDeriv p.1 p.2
            (u n (Set.projIcc 0 Δt hΔt_pos.le r.1)) r.2.1 r.2.2) atTop
          (nhds (phasePartialDeriv p.1 p.2
            (h (Set.projIcc 0 Δt hΔt_pos.le r.1)) r.2.1 r.2.2)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := h_unif_all p.1 p.2 (ε / 2) (by linarith)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        exact (hN₀ n hn _ (Set.projIcc 0 Δt hΔt_pos.le r.1).2 r.2.1 r.2.2).trans_lt
          (by linarith)
      exact tendsto_const_nhds.mul (ht_p.pow 2)
    have hfatou : (∫⁻ r, liminf (fun n ↦ ENNReal.ofReal (fn_t n r)) atTop ∂(μ_t.prod μ_q)) ≤
        liminf (fun n ↦ ∫⁻ r, ENNReal.ofReal (fn_t n r) ∂(μ_t.prod μ_q)) atTop :=
      lintegral_liminf_le hfn_meas
    have hliminf_eq : (fun r ↦ liminf (fun n ↦ ENNReal.ofReal (fn_t n r)) atTop) =
        fun r ↦ ENNReal.ofReal (f_lim r) := funext fun r ↦ (hfn_tend r).liminf_eq
    rw [hliminf_eq] at hfatou
    have htonelli_le : ∀ n, (∫⁻ r, ENNReal.ofReal (fn_t n r) ∂(μ_t.prod μ_q)) ≤
        ENNReal.ofReal (B_fn M) := fun n ↦ by
      rw [lintegral_prod _ (hfn_meas n).aemeasurable]
      have hae_s : ∀ᵐ s ∂μ_t,
          (∫⁻ q, ENNReal.ofReal (fn_t n (s, q)) ∂μ_q) =
            ENNReal.ofReal (phaseNuNormSq d γ b M (u n s)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          (hu_st n).nu_ae M] with s hs hnu_s
        have hproj : (Set.projIcc 0 Δt hΔt_pos.le s : ℝ) = s :=
          congrArg Subtype.val (Set.projIcc_of_mem hΔt_pos.le ⟨hs.1.le, hs.2⟩)
        have heq_q : (fun q ↦ fn_t n (s, q)) =
            fun q ↦ ∑ p ∈ S, guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv p.1 p.2 (u n s) q.1 q.2) ^ 2 := by
          ext q; simp only [fn_t, hproj]
        have hi_q : Integrable (fun q ↦ fn_t n (s, q)) μ_q := by
          rw [heq_q]
          exact integrable_finset_sum_macro S fun p hp ↦ hnu_s p hp
        have hint_eq : (∫ q, fn_t n (s, q) ∂μ_q) = phaseNuNormSq d γ b M (u n s) := by
          rw [heq_q, integral_finset_sum_macro _ fun p hp ↦ hnu_s p hp,
            phaseNuNormSq_def, ← Measure.volume_eq_prod]
        have hnn_q : 0 ≤ᵐ[μ_q] fun q ↦ fn_t n (s, q) := .of_forall fun q ↦
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hν_nn q.2) (sq_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal hi_q hnn_q, hint_eq]
      rw [lintegral_congr_ae hae_s]
      have hii := (hu_st n).nu_int M
      have hon : IntegrableOn (fun s ↦ phaseNuNormSq d γ b M (u n s)) (Set.Ioc 0 Δt) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hΔt_pos.le).mp hii
      have hnn_s : 0 ≤ᵐ[μ_t] fun s ↦ phaseNuNormSq d γ b M (u n s) :=
        .of_forall fun s ↦ phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M (u n s)
      rw [← ofReal_integral_eq_lintegral_ofReal hon hnn_s,
        ← intervalIntegral.integral_of_le hΔt_pos.le]
      exact ENNReal.ofReal_le_ofReal (hu_M_nu n)
    have hliminf_rhs :
        liminf (fun n ↦ ∫⁻ r, ENNReal.ofReal (fn_t n r) ∂(μ_t.prod μ_q)) atTop ≤
          ENNReal.ofReal (B_fn M) :=
      liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (htonelli_le n)
    have hlint_lt : (∫⁻ r, ENNReal.ofReal (f_lim r) ∂(μ_t.prod μ_q)) ≤
        ENNReal.ofReal (B_fn M) := hfatou.trans hliminf_rhs
    have hflim_int : Integrable f_lim (μ_t.prod μ_q) := by
      refine ⟨hflim_cont.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      have heq_e : (fun r ↦ ‖f_lim r‖ₑ) = fun r ↦ ENNReal.ofReal (f_lim r) :=
        funext fun r ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (hν_nn r.2.2) (sq_nonneg _))]
      rw [heq_e]
      exact hlint_lt.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨hprod_ae, hprod_int⟩ :=
      (integrable_prod_iff hflim_int.aestronglyMeasurable).mp hflim_int
    have hnu_ae : ∀ᵐ s ∂μ_t, HasPhaseNuNorm d γ b M (h s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hprod_ae] with s hs hqs
      have hproj : (Set.projIcc 0 Δt hΔt_pos.le s : ℝ) = s :=
        congrArg Subtype.val (Set.projIcc_of_mem hΔt_pos.le ⟨hs.1.le, hs.2⟩)
      intro p hp
      have hae_p : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2) μ_q :=
        ((hν_cont.comp continuous_snd).mul ((IsPhaseSmooth.phasePartialDeriv_smooth
          (k := 0) p.1 p.2 (hh_duh.smooth s ⟨hs.1.le, hs.2⟩).of_infty).continuous.pow
          2)).aestronglyMeasurable
      refine hqs.mono' hae_p (.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hν_nn q.2) (sq_nonneg _))]
      dsimp only [f_lim]; rw [hproj]
      exact Finset.single_le_sum
        (f := fun p ↦ guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2)
        (fun _ _ ↦ mul_nonneg (hν_nn q.2) (sq_nonneg _)) hp
    have hnu_int : IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 Δt := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΔt_pos.le]
      refine Integrable.congr ⟨hprod_int.1, hprod_int.2⟩ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hnu_ae] with s hs hnu_s
      have hproj : (Set.projIcc 0 Δt hΔt_pos.le s : ℝ) = s :=
        congrArg Subtype.val (Set.projIcc_of_mem hΔt_pos.le ⟨hs.1.le, hs.2⟩)
      have heq_q : (fun q ↦ ‖f_lim (s, q)‖) =
          fun q ↦ ∑ p ∈ S, guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv p.1 p.2 (h s) q.1 q.2) ^ 2 := by
        ext q
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (hν_nn q.2) (sq_nonneg _))]
        simp only [hproj]
      rw [heq_q, integral_finset_sum_macro _ fun p hp ↦ hnu_s p hp,
        phaseNuNormSq_def, ← Measure.volume_eq_prod]
    refine ⟨B_fn M, hB_nn M, fun s hs ↦ ?_, hnu_ae, hnu_int⟩
    exact (phaseNormSq_mono (Nat.le_add_left M N) (h s)).trans (hh_hm_all M s hs).2
  exact ⟨h0_eq, hh_duh, h_unif_all, hh_fin, hh_bd, hh_apriori⟩

private lemma hasDerivWithinAt_phasePartialDeriv_picard_limit {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R Δt : ℝ} (hR : 0 < R) (hΔt_pos : 0 < Δt)
    {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_sm : IsPhaseSmooth d ∞ φ₀)
    (hu_st : ∀ n : ℕ, IsPicardState d γ b Δt (picardSeq d γ b R φ₀ n))
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_duh : IsDuhamelForcing d Δt h)
    (hh_fin : ∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ k : ℕ, phaseSobolevENorm k (h t) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) Δt, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k → ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ C)
    (h_unif_all : ∀ α β : Fin d → ℕ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ x v,
        |phasePartialDeriv α β (picardSeq d γ b R φ₀ n t) x v -
          phasePartialDeriv α β (h t) x v| ≤ ε)
    (α β : Fin d → ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) Δt)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun s ↦ phasePartialDeriv α β (h s) x v)
      (phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) (h t₀)) x v)
      (Set.Icc (0 : ℝ) Δt) t₀ := by
  let u := picardSeq d γ b R φ₀
  let F : ℝ → ℝ := fun s ↦ phasePartialDeriv α β (h s) x v
  let F' : ℝ → ℝ := fun s ↦
    phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) (h s)) x v
  let Fn : ℕ → ℝ → ℝ := fun n s ↦ phasePartialDeriv α β (u (n + 1) s) x v
  let Fn' : ℕ → ℝ → ℝ := fun n s ↦ phasePartialDeriv α β (fun y w ↦
    -(transportOp (u (n + 1) s) y w) - guoCollisionFreq d γ b w * u (n + 1) s y w +
      picardForcing d γ b R (u n) s y w) x v
  have hFn_deriv : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      HasDerivWithinAt (Fn n) (Fn' n s) (Set.Icc (0 : ℝ) Δt) s := fun n s hs ↦
    hasDerivWithinAt_picard_step_rhs hγ₀ hγ₁ hΔt_pos.le hφ_sm
      (isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R (hu_st n))
      α β hs x v
  have hFn'_cont : ∀ n, ContinuousOn (Fn' n) (Set.Icc (0 : ℝ) Δt) := by
    intro n
    have hsm_step := fun s hs ↦ (hu_st (n + 1)).duhamel.smooth s hs
    have hpf_duh := isDuhamelForcing_picardForcing hd hγ₀ hγ₁ hb R (hu_st n)
    obtain ⟨S, c, _, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) α β
    have heq : ∀ s ∈ Set.Icc (0 : ℝ) Δt, Fn' n s =
        -(∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β (u (n + 1) s) x v +
          ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) (u (n + 1) s) x v) -
        (guoCollisionFreq d γ b v * phasePartialDeriv α β (u (n + 1) s) x v +
          ∑ q ∈ S, c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v *
            phasePartialDeriv α q.2 (u (n + 1) s) x v) +
        phasePartialDeriv α β (picardForcing d γ b R (u n) s) x v := fun s hs ↦ by
      have hsm_s := hsm_step s hs
      have hν_sm : IsPhaseSmooth d ∞ (fun (_ : UnitAddTorus (Fin d)) w ↦
          guoCollisionFreq d γ b w) :=
        fun _ ↦ (contDiff_guoCollisionFreq hγ₀ hγ₁ b).comp contDiff_snd
      have h1 := (isPhaseSmooth_transportOp_infty hsm_s).neg
      have h2 := hν_sm.mul hsm_s
      have h4 := hpf_duh.smooth s hs
      have hpd_tr := congrFun (congrFun (phasePartialDeriv_transportOp α β hsm_s.of_infty) x) v
      have htr_eq : transportOp (phasePartialDeriv α β (u (n + 1) s)) x v =
          ∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β (u (n + 1) s) x v := by
        rw [transportOp_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← phasePartialDeriv_add_single_left_sharp α β i hsm_s.of_infty]
      have hfn_eq : (fun y w ↦
            -transportOp (u (n + 1) s) y w - guoCollisionFreq d γ b w * u (n + 1) s y w +
              picardForcing d γ b R (u n) s y w) =
          ((fun y w ↦ -transportOp (u (n + 1) s) y w) -
            (fun y w ↦ guoCollisionFreq d γ b w * u (n + 1) s y w)) +
            picardForcing d γ b R (u n) s := rfl
      have hlin : phasePartialDeriv α β
            (((fun y w ↦ -transportOp (u (n + 1) s) y w) -
              (fun y w ↦ guoCollisionFreq d γ b w * u (n + 1) s y w)) +
              picardForcing d γ b R (u n) s) x v =
          -phasePartialDeriv α β (transportOp (u (n + 1) s)) x v -
            phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * u (n + 1) s y w) x v +
            phasePartialDeriv α β (picardForcing d γ b R (u n) s) x v := by
        rw [phasePartialDeriv_add α β (h1.sub h2).of_infty h4.of_infty, Pi.add_apply,
          Pi.add_apply, phasePartialDeriv_sub α β h1.of_infty h2.of_infty, Pi.sub_apply,
          Pi.sub_apply, phasePartialDeriv_neg α β (transportOp (u (n + 1) s))]
      dsimp only [Fn']
      rw [hfn_eq, hlin, hpd_tr, htr_eq, hS_eq (contDiff_guoCollisionFreq hγ₀ hγ₁ b) hsm_s x v]
    refine ContinuousOn.congr ?_ heq
    have hc_u : ∀ α' β', Continuous (fun s : Set.Icc (0 : ℝ) Δt ↦
        phasePartialDeriv α' β' (u (n + 1) s.1) x v) := fun α' β' ↦
      ((hu_st (n + 1)).duhamel.cont_deriv α' β').comp
        (continuous_id.prodMk (continuous_const (y := (x, v))))
    have hc_f : Continuous (fun s : Set.Icc (0 : ℝ) Δt ↦
        phasePartialDeriv α β (picardForcing d γ b R (u n) s.1) x v) :=
      (hpf_duh.cont_deriv α β).comp (continuous_id.prodMk (continuous_const (y := (x, v))))
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact (((continuous_finset_sum_loc _ fun i _ ↦
        continuous_const.mul (hc_u _ _)).add
      (continuous_finset_sum_loc _ fun i _ ↦
        continuous_const.mul (hc_u _ _))).neg.sub
      ((continuous_const.mul (hc_u α β)).add (continuous_finset_sum_loc _ fun q _ ↦
        continuous_const.mul (hc_u α q.2)))).add hc_f
  have hFn'_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ∈ Set.Icc (0 : ℝ) Δt,
      |Fn' n s - F' s| ≤ ε := by
    intro ε hε
    obtain ⟨S, c, hS_lt, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) α β
    obtain ⟨CK_v, _, hCKv⟩ :=
      abs_phasePartialDeriv_guoLinearK_const_le hd hγ₀ hγ₁ hb α β v
    obtain ⟨CG_v, hCGv_nn, hCGv⟩ :=
      abs_phasePartialDeriv_guoGammaWith_const_le hd hγ₀ hγ₁ hb hR α β v
    let k_ord : ℕ := ∑ i, α i + ∑ i, β i
    obtain ⟨Mh, _, hMh⟩ := hh_bd k_ord
    let C_lin : ℝ := ∑ i : Fin d, |v i| + ∑ i : Fin d, (β i : ℝ) +
      |guoCollisionFreq d γ b v| +
      ∑ q ∈ S, |c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v|
    let M_tot : ℝ := Mh + 1
    have hMtot_pos : 0 < M_tot := by linarith
    let C_all : ℝ := C_lin + CK_v + 2 * M_tot * CG_v + 1
    have hCall_pos : 0 < C_all := by
      have h1 : 0 ≤ C_lin := by positivity
      have h2 : 0 ≤ 2 * M_tot * CG_v := mul_nonneg (by positivity) hCGv_nn
      linarith
    let δ : ℝ := min 1 (ε / C_all)
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hCall_pos)
    let P_idx : Finset ((Fin d → ℕ) × (Fin d → ℕ)) := phaseMultiIndices d (k_ord + 1)
    have hN₀_ex : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ s ∈ Set.Icc (0 : ℝ) Δt,
        ∀ p ∈ P_idx, ∀ y w,
          |phasePartialDeriv p.1 p.2 (u n s) y w - phasePartialDeriv p.1 p.2 (h s) y w| ≤ δ := by
      choose Np hNp using fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
        h_unif_all p.1 p.2 δ hδ_pos
      exact ⟨Finset.sup P_idx Np, fun n hn s hs p hp y w ↦
        hNp p n (le_trans (Finset.le_sup hp) hn) s hs y w⟩
    obtain ⟨N₀, hN₀⟩ := hN₀_ex
    refine ⟨N₀, fun n hn s hs ↦ ?_⟩
    have hun_bd : ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k_ord + 1 → ∀ y w,
        |phasePartialDeriv α' β' (u n s) y w - phasePartialDeriv α' β' (h s) y w| ≤ δ :=
      fun α' β' hord y w ↦ hN₀ n hn s hs (α', β') (mem_phaseMultiIndices.mpr hord) y w
    have hun1_bd : ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k_ord + 1 → ∀ y w,
        |phasePartialDeriv α' β' (u (n + 1) s) y w -
          phasePartialDeriv α' β' (h s) y w| ≤ δ :=
      fun α' β' hord y w ↦ hN₀ (n + 1) (Nat.le_succ_of_le hn) s hs
        (α', β') (mem_phaseMultiIndices.mpr hord) y w
    have hsm_h := hh_duh.smooth s hs
    have hsm_un := (hu_st n).duhamel.smooth s hs
    have hsm_un1 := (hu_st (n + 1)).duhamel.smooth s hs
    have hfin_h := hh_fin s hs
    have hfin_un := (hu_st n).fin s hs
    have hbdd_h : ∀ m, HasPhaseBoundedDerivs d m (h s) :=
      fun m ↦ hasPhaseBoundedDerivs_of_infty hsm_h hfin_h m
    have hbdd_un : ∀ m, HasPhaseBoundedDerivs d m (u n s) :=
      fun m ↦ hasPhaseBoundedDerivs_of_infty hsm_un hfin_un m
    have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
    have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
      rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
    have hν_sm : IsPhaseSmooth d ∞ (fun (_ : UnitAddTorus (Fin d)) w ↦
        guoCollisionFreq d γ b w) :=
      fun _ ↦ (contDiff_guoCollisionFreq hγ₀ hγ₁ b).comp contDiff_snd
    have hK_sm_un := isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hsm_un hfin_un
    have hK_sm_h := isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hsm_h hfin_h
    have hG_sm_un :=
      isPhaseSmooth_guoGammaWith_infty hd hγ₀ hγ₁ hb hth_m hth_bd hbdd_un hbdd_un
    have hG_sm_h := isPhaseSmooth_guoGammaWith_infty hd hγ₀ hγ₁ hb hth_m hth_bd hbdd_h hbdd_h
    have hL_h : phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (h s y) w) x v =
        phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * h s y w) x v -
          phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v := by
      have heq : (fun y w ↦ guoLinearL d γ b (h s y) w) =
          (fun y w ↦ guoCollisionFreq d γ b w * h s y w) -
            (fun y w ↦ guoLinearK d γ b (h s y) w) := by
        ext y w; dsimp only [Pi.sub_apply]
        linarith [guoLinearK_eq_nu_mul_sub_L d γ b (h s y) w]
      rw [heq, phasePartialDeriv_sub α β (hν_sm.mul hsm_h).of_infty hK_sm_h.of_infty]
      rfl
    have hF'_eq : F' s =
        -(phasePartialDeriv α β (transportOp (h s)) x v) -
          phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * h s y w) x v +
          phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v +
          phasePartialDeriv α β (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (h s y) (h s y) w) x v := by
      have hpde := congrFun (congrFun
        (phasePartialDeriv_guoPdeRhs_eq hd hγ₀ hγ₁ hb hth_m hth_bd α β hsm_h hbdd_h) x) v
      dsimp only [F']; rw [hpde, hL_h]; ring
    have hFn'_eq : Fn' n s =
        -(phasePartialDeriv α β (transportOp (u (n + 1) s)) x v) -
          phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * u (n + 1) s y w) x v +
          phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (u n s y) w) x v +
          phasePartialDeriv α β (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (u n s y) (u n s y) w) x v := by
      have h1 := (isPhaseSmooth_transportOp_infty hsm_un1).neg
      have h2 := hν_sm.mul hsm_un1
      have hfn_eq : (fun y w ↦ -transportOp (u (n + 1) s) y w -
            guoCollisionFreq d γ b w * u (n + 1) s y w +
            picardForcing d γ b R (u n) s y w) =
          ((fun y w ↦ -transportOp (u (n + 1) s) y w) -
            (fun y w ↦ guoCollisionFreq d γ b w * u (n + 1) s y w)) +
          ((fun y w ↦ guoLinearK d γ b (u n s y) w) +
            (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (u n s y) (u n s y) w)) := by
        ext y w
        simp only [Pi.add_apply, Pi.sub_apply, picardForcing_apply]
      dsimp only [Fn']
      rw [hfn_eq,
        phasePartialDeriv_add α β (h1.sub h2).of_infty (hK_sm_un.add hG_sm_un).of_infty,
        Pi.add_apply, Pi.add_apply,
        phasePartialDeriv_sub α β h1.of_infty h2.of_infty,
        phasePartialDeriv_neg α β (transportOp (u (n + 1) s)),
        phasePartialDeriv_add α β hK_sm_un.of_infty hG_sm_un.of_infty]
      simp only [Pi.sub_apply, Pi.add_apply]; ring
    have hsi : ∀ i : Fin d,
        ∑ j, (α + Pi.single i 1 : Fin d → ℕ) j = ∑ j, α j + 1 := fun i ↦ by
      change ∑ j, (α j + (Pi.single i 1 : Fin d → ℕ) j) = ∑ j, α j + 1
      rw [Finset.sum_add_distrib]; simp
    have htr_diff : |phasePartialDeriv α β (transportOp (u (n + 1) s)) x v -
        phasePartialDeriv α β (transportOp (h s)) x v| ≤
        (∑ i : Fin d, |v i| + ∑ i : Fin d, (β i : ℝ)) * δ := by
      rw [congrFun (congrFun (phasePartialDeriv_transportOp α β hsm_un1.of_infty) x) v,
        congrFun (congrFun (phasePartialDeriv_transportOp α β hsm_h.of_infty) x) v]
      have hts : ∀ {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → transportOp (phasePartialDeriv α β g) x v =
            ∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β g x v := fun hg ↦ by
        rw [transportOp_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← phasePartialDeriv_add_single_left_sharp α β i hg.of_infty]
      rw [hts hsm_un1, hts hsm_h]
      have hsum1 : |∑ i : Fin d,
            v i * phasePartialDeriv (α + Pi.single i 1) β (u (n + 1) s) x v -
          ∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β (h s) x v| ≤
          (∑ i : Fin d, |v i|) * δ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hun1_bd _ β (by rw [hsi i]; dsimp [k_ord]; omega) x v)
          (abs_nonneg _)
      have hsum2 : |∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun j ↦ if j = i then β j - 1 else β j) (u (n + 1) s) x v -
          ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun j ↦ if j = i then β j - 1 else β j) (h s) x v| ≤
          (∑ i : Fin d, (β i : ℝ)) * δ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hsb : ∑ j, (if j = i then β j - 1 else β j) ≤ ∑ j, β j :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
        exact mul_le_mul_of_nonneg_left (hun1_bd _ _ (by rw [hsi i]; dsimp [k_ord]; omega) x v)
          (Nat.cast_nonneg _)
      have hsp : (∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β (u (n + 1) s) x v +
            ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
              (fun j ↦ if j = i then β j - 1 else β j) (u (n + 1) s) x v) -
          (∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β (h s) x v +
            ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
              (fun j ↦ if j = i then β j - 1 else β j) (h s) x v) =
          (∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β (u (n + 1) s) x v -
            ∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β (h s) x v) +
          (∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun j ↦ if j = i then β j - 1 else β j) (u (n + 1) s) x v -
            ∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
              (fun j ↦ if j = i then β j - 1 else β j) (h s) x v) := by ring
      rw [hsp]
      exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add hsum1 hsum2)
    have hnu_diff : |phasePartialDeriv α β
          (fun y w ↦ guoCollisionFreq d γ b w * u (n + 1) s y w) x v -
        phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * h s y w) x v| ≤
        (|guoCollisionFreq d γ b v| +
          ∑ q ∈ S, |c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v|) * δ := by
      rw [hS_eq (contDiff_guoCollisionFreq hγ₀ hγ₁ b) hsm_un1 x v,
        hS_eq (contDiff_guoCollisionFreq hγ₀ hγ₁ b) hsm_h x v]
      have h0 : |guoCollisionFreq d γ b v * phasePartialDeriv α β (u (n + 1) s) x v -
          guoCollisionFreq d γ b v * phasePartialDeriv α β (h s) x v| ≤
          |guoCollisionFreq d γ b v| * δ := by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hun1_bd α β (by omega) x v) (abs_nonneg _)
      have hsum : |∑ q ∈ S, c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v *
            phasePartialDeriv α q.2 (u (n + 1) s) x v -
          ∑ q ∈ S, c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v *
            phasePartialDeriv α q.2 (h s) x v| ≤
          (∑ q ∈ S, |c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v|) * δ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hun1_bd α q.2 (by have := hS_lt q hq; dsimp [k_ord]; omega) x v) (abs_nonneg _)
      have hsp : (guoCollisionFreq d γ b v * phasePartialDeriv α β (u (n + 1) s) x v +
            ∑ q ∈ S, c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v *
              phasePartialDeriv α q.2 (u (n + 1) s) x v) -
          (guoCollisionFreq d γ b v * phasePartialDeriv α β (h s) x v +
            ∑ q ∈ S, c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v *
              phasePartialDeriv α q.2 (h s) x v) =
          (guoCollisionFreq d γ b v * phasePartialDeriv α β (u (n + 1) s) x v -
            guoCollisionFreq d γ b v * phasePartialDeriv α β (h s) x v) +
          (∑ q ∈ S, c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v *
            phasePartialDeriv α q.2 (u (n + 1) s) x v -
            ∑ q ∈ S, c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v *
              phasePartialDeriv α q.2 (h s) x v) := by ring
      rw [hsp]
      exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add h0 hsum)
    let D_n : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y w ↦ u n s y w - h s y w
    have hDn_sm : IsPhaseSmooth d ∞ D_n := hsm_un.sub hsm_h
    have hDn_fin : ∀ l : ℕ, phaseSobolevENorm l D_n < ⊤ :=
      fun l ↦ phaseSobolevENorm_sub_lt_top_loc l hsm_un hfin_un hsm_h hfin_h
    have hDn_eq : D_n = u n s - h s := rfl
    have hK_diff : |phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (u n s y) w) x v -
        phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v| ≤ δ * CK_v := by
      have heq_sub : (fun y w ↦ guoLinearK d γ b (D_n y) w) =
          (fun y w ↦ guoLinearK d γ b (u n s y) w) -
            (fun y w ↦ guoLinearK d γ b (h s y) w) := by
        ext y w; exact guoLinearK_sub_of_bounded hd hγ₀ hγ₁ hb (hbdd_un 0) (hbdd_h 0) y w
      have hpd_K : phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (u n s y) w) x v -
            phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v =
          phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (D_n y) w) x v := by
        rw [heq_sub, phasePartialDeriv_sub α β hK_sm_un.of_infty hK_sm_h.of_infty]; rfl
      rw [hpd_K]
      refine hCKv hDn_sm hDn_fin hδ_pos.le (fun β' hβ' w ↦ ?_)
      have hpd_Dn : phasePartialDeriv α β' D_n x w =
          phasePartialDeriv α β' (u n s) x w - phasePartialDeriv α β' (h s) x w := by
        rw [hDn_eq, phasePartialDeriv_sub α β' hsm_un.of_infty hsm_h.of_infty]; rfl
      rw [hpd_Dn]
      exact hun_bd α β' (by dsimp [k_ord]; omega) x w
    have hG_diff : |phasePartialDeriv α β (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (u n s y) (u n s y) w) x v -
          phasePartialDeriv α β (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (h s y) (h s y) w) x v| ≤
        2 * (δ * M_tot * CG_v) := by
      have heq_sub : (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (u n s y) (u n s y) w) -
            (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (h s y) (h s y) w) =
          (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (D_n y) (u n s y) w) +
            (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (D_n y) (h s y) w) := by
        ext y w
        dsimp only [Pi.sub_apply, Pi.add_apply, D_n]
        rw [guoGammaWith_sub_self hd hγ₀ hγ₁ hb hth_m hth_bd (hbdd_un 0) (hbdd_h 0) y w,
          guoGammaWith_symm (d := d) γ b (thetaR γ R) (h s y) (fun w ↦ u n s y w - h s y w) w]
      have hG_du_sm := isPhaseSmooth_guoGammaWith_infty hd hγ₀ hγ₁ hb hth_m hth_bd
        (fun m ↦ hasPhaseBoundedDerivs_of_infty hDn_sm hDn_fin m) hbdd_un
      have hG_dh_sm := isPhaseSmooth_guoGammaWith_infty hd hγ₀ hγ₁ hb hth_m hth_bd
        (fun m ↦ hasPhaseBoundedDerivs_of_infty hDn_sm hDn_fin m) hbdd_h
      have hpd_G : phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (u n s y) (u n s y) w) x v -
            phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (h s y) (h s y) w) x v =
          phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (D_n y) (u n s y) w) x v +
            phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (D_n y) (h s y) w) x v := by
        have hs1 := phasePartialDeriv_sub α β hG_sm_un.of_infty hG_sm_h.of_infty
        have hs2 := phasePartialDeriv_add α β hG_du_sm.of_infty hG_dh_sm.of_infty
        have h12 : (phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (u n s y) (u n s y) w) -
            phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (h s y) (h s y) w)) x v =
          (phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (D_n y) (u n s y) w) +
            phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (D_n y) (h s y) w)) x v := by
          rw [← hs1, heq_sub, hs2]
        simpa only [Pi.sub_apply, Pi.add_apply] using h12
      rw [hpd_G]
      have h1 := hCGv hDn_sm hDn_fin hsm_un hfin_un hδ_pos hMtot_pos.le
        (fun α' β' hord y w ↦ by
          have hpd_Dn : phasePartialDeriv α' β' D_n y w =
              phasePartialDeriv α' β' (u n s) y w - phasePartialDeriv α' β' (h s) y w := by
            rw [hDn_eq, phasePartialDeriv_sub α' β' hsm_un.of_infty hsm_h.of_infty]; rfl
          rw [hpd_Dn]
          have hd_bd := hun_bd α' β' (by dsimp [k_ord]; omega) y w
          have hh_bd' := hMh s hs α' β' hord y w
          have hdu_le1 : |phasePartialDeriv α' β' (u n s) y w -
              phasePartialDeriv α' β' (h s) y w| ≤ 1 := hd_bd.trans (min_le_left _ _)
          refine ⟨hd_bd, ?_⟩
          calc |phasePartialDeriv α' β' (u n s) y w|
              ≤ |phasePartialDeriv α' β' (u n s) y w - phasePartialDeriv α' β' (h s) y w| +
                |phasePartialDeriv α' β' (h s) y w| := by
                  simpa [sub_add_cancel] using abs_add_le
                    (phasePartialDeriv α' β' (u n s) y w - phasePartialDeriv α' β' (h s) y w)
                    (phasePartialDeriv α' β' (h s) y w)
            _ ≤ 1 + Mh := add_le_add hdu_le1 hh_bd'
            _ = M_tot := by ring) x
      have h2 := hCGv hDn_sm hDn_fin hsm_h hfin_h hδ_pos hMtot_pos.le
        (fun α' β' hord y w ↦ by
          have hpd_Dn : phasePartialDeriv α' β' D_n y w =
              phasePartialDeriv α' β' (u n s) y w - phasePartialDeriv α' β' (h s) y w := by
            rw [hDn_eq, phasePartialDeriv_sub α' β' hsm_un.of_infty hsm_h.of_infty]; rfl
          rw [hpd_Dn]
          exact ⟨hun_bd α' β' (by dsimp [k_ord]; omega) y w,
            (hMh s hs α' β' hord y w).trans (by dsimp [M_tot]; linarith)⟩) x
      exact (abs_add_le _ _).trans (by linarith)
    have hδ_le : δ ≤ ε / C_all := min_le_right _ _
    have hFn'_diff : |Fn' n s - F' s| ≤ (C_lin + CK_v + 2 * M_tot * CG_v) * δ := by
      rw [hFn'_eq, hF'_eq]
      have hrew : (-phasePartialDeriv α β (transportOp (u (n + 1) s)) x v -
            phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * u (n + 1) s y w) x v +
            phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (u n s y) w) x v +
            phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (u n s y) (u n s y) w) x v) -
          (-phasePartialDeriv α β (transportOp (h s)) x v -
            phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * h s y w) x v +
            phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v +
            phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (h s y) (h s y) w) x v) =
          -(phasePartialDeriv α β (transportOp (u (n + 1) s)) x v -
            phasePartialDeriv α β (transportOp (h s)) x v) +
          (-(phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * u (n + 1) s y w) x v -
            phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * h s y w) x v)) +
          (phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (u n s y) w) x v -
            phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v) +
          (phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (u n s y) (u n s y) w) x v -
            phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (h s y) (h s y) w) x v) := by ring
      rw [hrew]
      have h12 : |-(phasePartialDeriv α β (transportOp (u (n + 1) s)) x v -
              phasePartialDeriv α β (transportOp (h s)) x v) +
            (-(phasePartialDeriv α β (fun y w ↦
                guoCollisionFreq d γ b w * u (n + 1) s y w) x v -
              phasePartialDeriv α β (fun y w ↦
                guoCollisionFreq d γ b w * h s y w) x v))| ≤
          |phasePartialDeriv α β (transportOp (u (n + 1) s)) x v -
            phasePartialDeriv α β (transportOp (h s)) x v| +
          |phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * u (n + 1) s y w) x v -
            phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * h s y w) x v| :=
        (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
      refine ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add h12 le_rfl)) le_rfl)).trans ?_
      dsimp only [C_lin]
      linarith [htr_diff, hnu_diff, hK_diff, hG_diff]
    calc |Fn' n s - F' s|
        ≤ (C_lin + CK_v + 2 * M_tot * CG_v) * δ := hFn'_diff
      _ ≤ C_all * δ := mul_le_mul_of_nonneg_right (by dsimp [C_all]; linarith) hδ_pos.le
      _ ≤ C_all * (ε / C_all) := mul_le_mul_of_nonneg_left hδ_le hCall_pos.le
      _ = ε := mul_div_cancel₀ _ hCall_pos.ne'
  have hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) Δt) := by
    have hunif : TendstoUniformlyOn Fn' F' atTop (Set.Icc (0 : ℝ) Δt) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hFn'_unif (ε / 2) (by linarith)
      refine eventually_atTop.mpr ⟨N₀, fun n hn s hs ↦ ?_⟩
      rw [dist_comm, Real.dist_eq]
      exact (hN₀ n hn s hs).trans_lt (by linarith)
    exact hunif.continuousOn (Filter.Eventually.of_forall hFn'_cont).frequently
  have hF_ftc : ∀ t ∈ Set.Icc (0 : ℝ) Δt, F t - F 0 = ∫ s in (0 : ℝ)..t, F' s := by
    intro t ht
    by_cases ht_eq : t = 0
    · subst ht_eq; simp
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_eq)
    have hFn_eq : ∀ n, Fn n t - Fn n 0 = ∫ s in (0 : ℝ)..t, Fn' n s := fun n ↦ by
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) Δt := Set.Icc_subset_Icc_right ht.2
      have hcont_n : ContinuousOn (Fn n) (Set.Icc (0 : ℝ) t) :=
        (HasDerivWithinAt.continuousOn fun s hs ↦ hFn_deriv n s hs).mono hsub
      have hder_n : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (Fn n) (Fn' n s) s := fun s hs ↦
        (hFn_deriv n s (hsub ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
      have hii_n : IntervalIntegrable (Fn' n) volume 0 t :=
        ((hFn'_cont n).mono hsub).intervalIntegrable_of_Icc ht_pos.le
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
        hcont_n hder_n hii_n).symm
    have hlim_lhs : Tendsto (fun n ↦ Fn n t - Fn n 0) atTop (nhds (F t - F 0)) := by
      have hlim : ∀ s ∈ Set.Icc (0 : ℝ) Δt,
          Tendsto (fun n ↦ Fn n s) atTop (nhds (F s)) := by
        intro s hs
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := h_unif_all α β (ε / 2) (by linarith)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        exact (hN₀ (n + 1) (Nat.le_succ_of_le hn) s hs x v).trans_lt (by linarith)
      exact (hlim t ht).sub (hlim 0 (left_mem_Icc.mpr hΔt_pos.le))
    have hlim_rhs : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, Fn' n s) atTop
        (nhds (∫ s in (0 : ℝ)..t, F' s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hFn'_unif (ε / (2 * Δt)) (div_pos hε (by positivity))
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) Δt := Set.Icc_subset_Icc_right ht.2
      have hii_n : IntervalIntegrable (Fn' n) volume 0 t :=
        ((hFn'_cont n).mono hsub).intervalIntegrable_of_Icc ht_pos.le
      have hii_F : IntervalIntegrable F' volume 0 t :=
        (hF'_cont.mono hsub).intervalIntegrable_of_Icc ht_pos.le
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hii_n hii_F]
      have hbd : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖Fn' n s - F' s‖ ≤ ε / (2 * Δt) :=
        fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hN₀ n hn s (hsub hs)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε / (2 * Δt)) (a := (0 : ℝ)) (b := t) (f := fun s ↦ Fn' n s - F' s)
        fun s hs ↦ hbd s (by
          simpa only [Set.uIcc_of_le ht_pos.le] using Set.uIoc_subset_uIcc hs)
      rw [Real.norm_eq_abs] at hnorm
      calc |∫ s in (0 : ℝ)..t, (Fn' n s - F' s)|
          ≤ (ε / (2 * Δt)) * |t - 0| := hnorm
        _ ≤ (ε / (2 * Δt)) * Δt := by
            rw [sub_zero, abs_of_pos ht_pos]
            exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (hFn_eq n).symm)
  exact hasDerivWithinAt_Icc_of_FTC_cont hΔt_pos hF_ftc hF'_cont ht₀

theorem exists_local_guoApproxPdeSol {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ Δt : ℝ, 0 < Δt ∧ Δt ≤ 1 ∧
      ∀ {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ φ₀ → (∀ k : ℕ, phaseSobolevENorm k φ₀ < ⊤) →
        (∀ α β : Fin d → ℕ, Integrable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α β φ₀ q.1 q.2) ^ 2)
          (volume.prod volume)) →
        phaseNormSq d N φ₀ ≤ M₀ →
        ∃ h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
          h 0 = φ₀ ∧
          IsGuoApproxPdeSolOn d γ b (thetaR γ R) Δt h ∧
          (∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ α β : Fin d → ℕ, Integrable
            (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α β (h t) q.1 q.2) ^ 2)
            (volume.prod volume)) := by
  obtain ⟨Δt, hΔt_pos, hΔt_le1, hseq⟩ :=
    exists_picardSeq_bounds hd hN hγ₀ hγ₁ hb hR hM₀
  refine ⟨Δt, hΔt_pos, hΔt_le1, fun {φ₀} hφ_sm hφ_fin hφ_mom4 hφ_M₀ ↦ ?_⟩
  have hφ_nu : ∀ m : ℕ, HasPhaseNuNorm d γ b m φ₀ := fun m p _ ↦ by
    obtain ⟨ν₀, ν₁, hν₀, hν₀₁, hbd⟩ :=
      exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν₁ : 0 < ν₁ := lt_of_lt_of_le hν₀ hν₀₁
    have hcm : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 φ₀ q.1 q.2) ^ 2) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.comp continuous_snd |>.mul
        ((IsPhaseSmooth.phasePartialDeriv_smooth
          (k := 0) p.1 p.2 hφ_sm.of_infty).continuous.pow 2)
    refine ((hφ_mom4 p.1 p.2).const_mul ν₁).mono'
      hcm.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    have hν_nn : 0 ≤ guoCollisionFreq d γ b q.2 :=
      (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd q.2).1
    rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
    have h1 : (1 + ‖q.2‖) ^ γ ≤ (1 + ‖q.2‖) ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg q.2]) (by norm_num; linarith)
    calc guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 φ₀ q.1 q.2) ^ 2
        ≤ (ν₁ * (1 + ‖q.2‖) ^ γ) * (phasePartialDeriv p.1 p.2 φ₀ q.1 q.2) ^ 2 :=
          mul_le_mul_of_nonneg_right (hbd q.2).2 (sq_nonneg _)
      _ = ν₁ * ((1 + ‖q.2‖) ^ γ * (phasePartialDeriv p.1 p.2 φ₀ q.1 q.2) ^ 2) :=
          mul_assoc _ _ _
      _ ≤ ν₁ * ((1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 φ₀ q.1 q.2) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hν₁.le
  obtain ⟨hu_st, h_kb⟩ := hseq hφ_sm hφ_fin hφ_nu hφ_M₀
  choose B_fn hB_nn D_fn hD_nn hD_lim hu_bdd hu_nu_int hu_diff using h_kb
  have hφ_zero_eq : ∀ n ≥ 1, picardSeq d γ b R φ₀ n 0 = φ₀ := fun n hn ↦ by
    cases n with
    | zero => omega
    | succ m =>
        ext x v
        simp [picardSeq_succ, picardStep_apply, guoDuhamel_zero]
  let h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun t x v ↦
    limUnder atTop (fun n ↦ picardSeq d γ b R φ₀ n t x v)
  obtain ⟨h0_eq, hh_duh, h_unif_all, hh_fin, hh_bd, hh_apriori⟩ :=
    isDuhamelForcing_picard_limit hd hN hγ₀ hγ₁ hb hR hΔt_pos hB_nn hD_lim
      hu_st hu_bdd hu_nu_int hu_diff hφ_zero_eq
  have hh_deriv : ∀ α β : Fin d → ℕ, ∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α β (h s) x v)
        (phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) (h t)) x v)
        (Set.Icc (0 : ℝ) Δt) t := fun α β t ht x v ↦
    hasDerivWithinAt_phasePartialDeriv_picard_limit hd hγ₀ hγ₁ hb hR hΔt_pos hφ_sm
      hu_st hh_duh hh_fin hh_bd h_unif_all α β ht x v
  have hh0_eq : h 0 = φ₀ := h0_eq
  have hh0_mom : ∀ α β : Fin d → ℕ, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α β (h 0) q.1 q.2) ^ 2)
      (volume.prod volume) := fun α β ↦ by
    rw [hh0_eq]; exact hφ_mom4 α β
  refine ⟨h, h0_eq, isGuoApproxPdeSolOn_of_duhamel_pde hd hγ₀ hγ₁ hb hR hΔt_pos.le
    hh_duh hh_fin hh_bd hh_deriv hh_apriori hh0_mom, fun t ht α β ↦ ?_⟩
  let M : ℕ := max (d + 2) (∑ i, α i + ∑ i, β i)
  obtain ⟨C_HM, hCHM, hh_hm, hh_nu_ae, hh_nu_int⟩ := hh_apriori M (le_max_left _ _)
  obtain ⟨_, _, hC4⟩ := vel_four_moment_of_uniform_gronwall hd (le_max_left _ _) hγ₀ hγ₁
    hb hR hCHM hΔt_pos.le hh_duh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm
    fun p _ ↦ hh0_mom p.1 p.2
  exact (hC4.1 t ht (α, β) (mem_phaseMultiIndices.mpr (le_max_right _ _))).1

end LocalApproxPdeSol

end MeasureTheory
