module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheSmoothBound
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Strong $L^2(\Delta_n)$ Convergence of Approximating SHE Chaos Kernels

This module proves `tendsto_toLp_sheApproxChaosKernel`: for every spatially-even parabolic
mollifier $\rho$, continuous initial datum $w_0 \in C(\mathbb{T}^1, \mathbb{R})$, $0 \le t \le T$,
$x \in \mathbb{T}^1$, and chaos degree $n \in \mathbb{N}$,
$$g_n^{(\varepsilon)}(t, x) \longrightarrow g_n(t, x) \quad \text{in } L^2(\Delta_n)$$
as $\varepsilon \downarrow 0$, via a $3\varepsilon$ spatial-smoothing decomposition through
`smoothSp δ n`.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory.KpzColeHopf

section SmoothConvergence

/-- If $(s, y)$ stays at temporal distance strictly greater than $R_0 \varepsilon^2$ from $[0, t]$,
then `smoothPathNoiseKernel` vanishes identically. -/
private lemma smoothPathNoiseKernel_eq_zero_of_dist_gt {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsupp : ∀ w : ℝ × (Fin 1 → ℝ), (R₀ < |w.1| ∨ R₀ < |w.2 0|) → ρ w = 0)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1))
    (hdist : ∀ u ∈ Ioc (0 : ℝ) t, R₀ * ε ^ 2 < |t - u - sy.1|) :
    smoothPathNoiseKernel ρ ε δ t x γ sy = 0 := by
  rw [smoothPathNoiseKernel_eq_integral hρ ε hδ t x γ sy]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
  refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [parabolicRescale_of_pos ρ hε]
  have hρ0 : ρ ((t - u - sy.1) / ε ^ 2, ε⁻¹ • fun _ : Fin 1 ↦ ξ) = 0 := by
    refine hsupp _ (Or.inl ?_)
    rw [abs_div, abs_of_pos (sq_pos_of_pos hε)]
    exact (lt_div_iff₀ (sq_pos_of_pos hε)).mpr (hdist u hu)
  rw [hρ0, mul_zero, mul_zero]

/-- **Fixed-$\delta$ smoothed kernel convergence**: for every spatially-even mollifier $\rho$,
$0 < t \le T$, continuous $w_0$, $x \in \mathbb{T}^1$, $n \in \mathbb{N}$, and $\delta > 0$,
$$\int_{\Delta_n} \big(S_\delta g_n^{(\varepsilon)}(t, x)(z) -
  S_\delta g_n(t, x)(z)\big)^2\,\mathrm{d}z \longrightarrow 0
  \quad \text{as } \varepsilon \downarrow 0.$$ -/
private lemma tendsto_integral_smoothSp_sub_sq {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : 0 < t)
    (htT : t ≤ T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ ∫ z,
        (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
          smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2 ∂orderedSimplexMeasure n)
      (𝓝[>] 0) (𝓝 0) := by
  let ν : Measure (Fin n → ℝ × UnitAddTorus (Fin 1)) := orderedSimplexMeasure n
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  let M : ℝ := max 0 Mw
  have hM_nn : 0 ≤ M := le_max_left 0 Mw
  have hMw_le : ∀ y, |w₀ y| ≤ M := fun y ↦
    (Real.norm_eq_abs _ ▸ hMw y (mem_univ y)).trans (le_max_right 0 Mw)
  obtain ⟨R₀, _, hR₀_ge, _, hsupp_all, _⟩ := exists_mollCov_support_bound hρ.1
  have hR₀ : 0 < R₀ := by linarith
  have hsupp : ∀ w : ℝ × (Fin 1 → ℝ), (R₀ < |w.1| ∨ R₀ < |w.2 0|) → ρ w = 0 := fun w hw ↦
    (hsupp_all w.1 w.2 (hw.imp le_of_lt le_of_lt)).1
  let L₁ : ℝ := ∫ w : ℝ × (Fin 1 → ℝ), |ρ w|
  have hL₁_nn : 0 ≤ L₁ := integral_nonneg fun _ ↦ abs_nonneg _
  let Mδ : ℝ := 1 + (2 * Real.sqrt (Real.pi * δ))⁻¹
  have hMδ_nn : 0 ≤ Mδ := by dsimp only [Mδ]; positivity
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_uniform_Lp_renormFactor hρ.1 hT 2
  let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    Set.univ.pi fun _ : Fin n ↦
      Icc (-(t + R₀ + 1)) (t + R₀ + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
  obtain ⟨hbox_m, hbox_fin⟩ := orderedSimplexMeasure_box_lt_top n (t + R₀ + 1)
  have hsm0_lp := (memLp_smoothSp_and_integral_sub_sq_le δ n
    (measurable_sheChaosKernel hw₀ t x n) (memLp_sheChaosKernel hw₀ hT ht.le htT x n)).1
  -- If any coordinate time lies outside `(0, t)`, `smoothSp δ n (sheChaosKernel ...)` vanishes
  have hsm0_zero_of_notIoo : ∀ z : Fin n → ℝ × UnitAddTorus (Fin 1),
      (∃ j : Fin n, ¬ (0 < (z j).1 ∧ (z j).1 < t)) →
      smoothSp δ n (sheChaosKernel w₀ t x n) z = 0 := fun z ⟨j, hj⟩ ↦ by
    rw [smoothSp_apply]
    refine integral_eq_zero_of_ae (.of_forall fun v ↦ ?_)
    exact sheChaosKernel_eq_zero_of_notMem_Ioo le_rfl x n ⟨j, hj⟩
  -- Uniform bound on `|smoothSp δ n (sheChaosKernel w₀ t x n) z|` for `z ∈ orderedSimplex n`
  have hsm0_bd : ∀ z ∈ orderedSimplex n,
      |smoothSp δ n (sheChaosKernel w₀ t x n) z| ≤ M * Mδ ^ n := fun z hz ↦ by
    by_cases hIoo : ∀ j : Fin n, (z j).1 ∈ Ioo (0 : ℝ) t
    · rw [smoothSp_sheChaosKernel_eq hδ hw₀ n ht.le x z hz hIoo]
      have h1 : ∀ om : ℕ → C(unitInterval, ℝ),
          |w₀ (torusBM x t om) *
            ∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)| ≤
          M * Mδ ^ n := fun om ↦ by
        rw [abs_mul, Finset.abs_prod]
        have hprod : ∏ j : Fin n, |torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)| ≤
            Mδ ^ n := by
          calc ∏ j : Fin n, |torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|
              ≤ ∏ _j : Fin n, Mδ := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                rw [abs_of_nonneg (torusHeatKernel1D_nonneg δ _)]; exact torusHeatKernel1D_le hδ _
            _ = Mδ ^ n := by simp
        exact mul_le_mul (hMw_le _) hprod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hM_nn
      calc |∫ om, w₀ (torusBM x t om) *
              ∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)
              ∂stdWienerInfinitePi|
          ≤ ∫ om, |w₀ (torusBM x t om) *
              ∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|
              ∂stdWienerInfinitePi := abs_integral_le_integral_abs
        _ ≤ ∫ _om, (M * Mδ ^ n) ∂stdWienerInfinitePi := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)
              (.of_forall h1)
        _ = M * Mδ ^ n := by rw [integral_const, probReal_univ, one_smul]
    · push Not at hIoo
      rw [hsm0_zero_of_notIoo z hIoo, abs_zero]
      positivity
  -- Uniform bound on `|smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z|` for `ε ∈ Ioc 0 1`
  have hsmε_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : Fin n → ℝ × UnitAddTorus (Fin 1),
      |smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z| ≤
        M * (Mδ * L₁) ^ n * Real.sqrt C₂ := fun ε hε z ↦ by
    rw [smoothSp_sheApproxChaosKernel_eq hρ.1 ε δ ht.le hw₀ x n z]
    obtain ⟨hφ2_int, hφ2_le⟩ := hC₂ ε hε t ⟨ht.le, htT⟩
    have hφ_nn : ∀ om : ℕ → C(unitInterval, ℝ), 0 ≤ renormFactor ρ ε t (gluedWienerPath om) :=
      fun om ↦ by rw [renormFactor_apply]; exact (Real.exp_pos _).le
    have hφ_lp : MemLp (fun om ↦ renormFactor ρ ε t (gluedWienerPath om)) 2 stdWienerInfinitePi :=
      (memLp_two_iff_integrable_sq ((continuous_renormFactor hρ.1 ε ht.le).measurable.comp
        measurable_gluedWienerPath).aestronglyMeasurable).mpr hφ2_int
    have hφ1_int : Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om))
        stdWienerInfinitePi := hφ_lp.integrable one_le_two
    have hφ1_le : ∫ om, renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi ≤
        Real.sqrt C₂ := by
      have hcs := integral_mul_le_sqrt_mul_sqrt (ν := stdWienerInfinitePi)
        (f := fun om ↦ renormFactor ρ ε t (gluedWienerPath om)) (g := fun _ ↦ (1 : ℝ))
        hφ_nn (fun _ ↦ zero_le_one) hφ_lp (memLp_const 1)
      simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] at hcs
      exact hcs.trans (Real.sqrt_le_sqrt hφ2_le)
    have hpt : ∀ om : ℕ → C(unitInterval, ℝ),
        |w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
          ∏ j : Fin n, smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)| ≤
        (M * (Mδ * L₁) ^ n) * renormFactor ρ ε t (gluedWienerPath om) := fun om ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hφ_nn om), Finset.abs_prod]
      have hprod : ∏ j : Fin n, |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)| ≤
          (Mδ * L₁) ^ n := by
        calc ∏ j : Fin n, |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)|
            ≤ ∏ _j : Fin n, (Mδ * L₁) := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun j _ ↦ abs_smoothPathNoiseKernel_le hρ.1 hε.1 hδ t x _ _
          _ = (Mδ * L₁) ^ n := by simp
      calc |w₀ (torusBM x t om)| * renormFactor ρ ε t (gluedWienerPath om) *
            ∏ j : Fin n, |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)|
          ≤ (M * renormFactor ρ ε t (gluedWienerPath om)) * (Mδ * L₁) ^ n :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hMw_le _) (hφ_nn om)) hprod
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hM_nn (hφ_nn om))
        _ = (M * (Mδ * L₁) ^ n) * renormFactor ρ ε t (gluedWienerPath om) := by ring
    calc |∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
            ∏ j : Fin n, smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)
            ∂stdWienerInfinitePi|
        ≤ ∫ om, |w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
            ∏ j : Fin n, smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)|
            ∂stdWienerInfinitePi := abs_integral_le_integral_abs
      _ ≤ ∫ om, (M * (Mδ * L₁) ^ n) * renormFactor ρ ε t (gluedWienerPath om)
            ∂stdWienerInfinitePi :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (hφ1_int.const_mul _)
            (.of_forall hpt)
      _ = (M * (Mδ * L₁) ^ n) * ∫ om, renormFactor ρ ε t (gluedWienerPath om)
            ∂stdWienerInfinitePi := integral_const_mul _ _
      _ ≤ M * (Mδ * L₁) ^ n * Real.sqrt C₂ :=
          mul_le_mul_of_nonneg_left hφ1_le (by positivity)
  -- Support vanishing outside `box` for `ε ∈ Ioc 0 1`
  have hzero_out : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z ∉ box,
      smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z = 0 ∧
      smoothSp δ n (sheChaosKernel w₀ t x n) z = 0 := fun ε hε z hz ↦ by
    have hex : ∃ j : Fin n, t + R₀ + 1 < |(z j).1| := by
      dsimp only [box] at hz
      simp only [mem_univ_pi, mem_prod, mem_Icc, mem_univ, and_true, not_forall, not_and_or,
        not_le] at hz
      obtain ⟨j, h1 | h2⟩ := hz
      · exact ⟨j, by rw [abs_of_neg (by linarith)]; linarith⟩
      · exact ⟨j, by rw [abs_of_pos (by linarith)]; linarith⟩
    obtain ⟨j, hj⟩ := hex
    constructor
    · rw [smoothSp_sheApproxChaosKernel_eq hρ.1 ε δ ht.le hw₀ x n z]
      refine integral_eq_zero_of_ae (.of_forall fun om ↦ ?_)
      have hk0 : smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) = 0 := by
        refine smoothPathNoiseKernel_eq_zero_of_dist_gt hρ.1 hε.1 hδ hsupp x _ _ fun u hu ↦ ?_
        have htu : |t - u| ≤ t := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
        have htri := abs_sub_abs_le_abs_sub (z j).1 (t - u)
        rw [abs_sub_comm (z j).1 (t - u)] at htri
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
        nlinarith [hR₀]
      dsimp only [Pi.zero_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hk0, mul_zero]
    · refine hsm0_zero_of_notIoo z ⟨j, fun hI ↦ ?_⟩
      rw [abs_of_pos hI.1] at hj
      linarith [hI.2]
  -- Null boundary hyperplane set `⋃ j, {(z j).1 = 0 ∨ (z j).1 = t}`
  let bad : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    ⋃ j : Fin n, {z | (z j).1 = 0 ∨ (z j).1 = t}
  have hbad_null : ν bad = 0 := by
    have hle : ν bad ≤ (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1) bad :=
      Measure.restrict_apply_le _ _
    refine le_antisymm (hle.trans ?_) zero_le
    rw [le_zero_iff]
    refine measure_iUnion_null fun j ↦ ?_
    have heq : {z : Fin n → ℝ × UnitAddTorus (Fin 1) | (z j).1 = 0 ∨ (z j).1 = t} =
        Set.univ.pi fun i : Fin n ↦
          if i = j then ({(0 : ℝ), t} : Set ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
          else univ := by
      ext z
      simp only [mem_ofPred_eq, mem_univ_pi]
      constructor
      · intro h i; split_ifs with hi
        · subst hi; exact ⟨h, mem_univ _⟩
        · exact mem_univ _
      · intro h
        have hj := h j
        simp only [↓reduceIte, mem_prod, mem_univ, and_true] at hj
        exact hj
    rw [heq, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [↓reduceIte]
    change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
      ({(0 : ℝ), t} ×ˢ univ) = 0
    rw [Measure.prod_prod]
    have h0t : (volume : Measure ℝ) {(0 : ℝ), t} = 0 :=
      ((Set.finite_singleton t).insert (0 : ℝ)).measure_zero volume
    rw [h0t, zero_mul]
  -- Pointwise convergence for `z ∈ orderedSimplex n \ bad`
  have hlim_ae : ∀ᵐ z ∂ν, Tendsto (fun ε : ℝ ↦
      (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
        smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hae_ord : ∀ᵐ z ∂ν, z ∈ orderedSimplex n :=
      ae_restrict_mem (measurableSet_orderedSimplex n)
    have hae_good : ∀ᵐ z ∂ν, z ∉ bad := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hbad_null
    filter_upwards [hae_ord, hae_good] with z hz hnotbad
    have hne0t : ∀ j : Fin n, (z j).1 ≠ 0 ∧ (z j).1 ≠ t := fun j ↦ by
      have h1 : z ∉ {z' : Fin n → ℝ × UnitAddTorus (Fin 1) | (z' j).1 = 0 ∨ (z' j).1 = t} :=
        fun hmem ↦ hnotbad (mem_iUnion.mpr ⟨j, hmem⟩)
      simpa only [mem_ofPred_eq, not_or] using h1
    by_cases hIoo : ∀ j : Fin n, (z j).1 ∈ Ioo (0 : ℝ) t
    · -- Interior point `z ∈ (0, t)^n`: split through `M_ε`
      let g0 : ℝ := smoothSp δ n (sheChaosKernel w₀ t x n) z
      let M_ε : ℝ → ℝ := fun ε ↦
        ∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
          (∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2))
          ∂stdWienerInfinitePi
      have hg0_eq : g0 = ∫ om, w₀ (torusBM x t om) *
          (∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2))
          ∂stdWienerInfinitePi := smoothSp_sheChaosKernel_eq hδ hw₀ n ht.le x z hz hIoo
      -- Step 1: `M_ε → g0` via `tendsto_integral_prod_mul_renormFactor_uniform`
      have hM_tendsto : Tendsto (fun ε ↦ M_ε ε - g0) (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        let u : Fin n → ℝ := fun k ↦ t - (z k.rev).1
        let f : Fin n → UnitAddTorus (Fin 1) → ℝ := fun k y ↦
          torusHeatKernel1D δ (y - (z k.rev).2)
        have hu_mem : ∀ k : Fin n, u k ∈ Icc (0 : ℝ) t := fun k ↦
          ⟨by linarith [(hIoo k.rev).2], by linarith [(hIoo k.rev).1]⟩
        have hu_mono : Monotone u := fun k₁ k₂ hk ↦ by
          dsimp only [u]
          rcases lt_or_eq_of_le (Fin.rev_le_rev.mpr hk) with hlt | heq
          · linarith [hz k₂.rev k₁.rev hlt]
          · rw [heq]
        have hf_cont : ∀ k : Fin n, Continuous (f k) := fun k ↦
          (continuous_torusHeatKernel1D hδ).comp (continuous_id.sub continuous_const)
        have hev := tendsto_integral_prod_mul_renormFactor_uniform hρ n ht.le u hu_mem hu_mono
          f hf_cont hw₀ (half_pos hη)
        filter_upwards [hev] with ε hε_u
        have hrew : ∀ om : ℕ → C(unitInterval, ℝ),
            (∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)) =
            ∏ k : Fin n, f k (torusBM x (u k) om) := fun om ↦
          (Equiv.prod_comp (Fin.revPerm (n := n)) fun j : Fin n ↦
            torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)).symm
        rw [Real.dist_eq, sub_zero]
        have hsub_eq : M_ε ε - g0 =
            (∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
              (∏ k : Fin n, f k (torusBM x (u k) om)) ∂stdWienerInfinitePi) -
            ∫ om, w₀ (torusBM x t om) *
              (∏ k : Fin n, f k (torusBM x (u k) om)) ∂stdWienerInfinitePi := by
          dsimp only [M_ε]
          rw [hg0_eq]
          simp_rw [hrew]
        rw [hsub_eq]
        exact (hε_u x).trans_lt (half_lt_self hη)
      -- Step 2: `smoothSp δ n (sheApproxChaosKernel ρ ε ...) z - M_ε → 0`
      have hdiff_tendsto : Tendsto (fun ε ↦
          smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z - M_ε ε) (𝓝[>] 0) (𝓝 0) := by
        let K_bd : ℝ := max (Mδ * L₁) Mδ
        have hK_bd_nn : 0 ≤ K_bd := le_trans hMδ_nn (le_max_right _ _)
        let C_sm : ℝ := 16 * L₁ ^ 2 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 * Real.sqrt R₀ + R₀)
        have hC_sm_nn : 0 ≤ C_sm := by dsimp only [C_sm]; positivity
        let A_sm : ℝ := M * K_bd ^ (n - 1) * (n : ℝ) * Real.sqrt C₂ * Real.sqrt C_sm
        have hA_sm_nn : 0 ≤ A_sm := by dsimp only [A_sm]; positivity
        have hbound_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            |smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z - M_ε ε| ≤
              A_sm * Real.sqrt ε := by
          have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 :=
            Ioc_mem_nhdsGT zero_lt_one
          have hev_all : ∀ j : Fin n, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              R₀ * ε ^ 2 < (z j).1 ∧ R₀ * ε ^ 2 < t - (z j).1 := fun j ↦ by
            have hcont : Continuous fun ε : ℝ ↦ R₀ * ε ^ 2 :=
              continuous_const.mul (continuous_pow 2)
            have htend : Tendsto (fun ε : ℝ ↦ R₀ * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
              have h0 := hcont.continuousAt (x := (0 : ℝ))
              rw [ContinuousAt, zero_pow (by norm_num), mul_zero] at h0
              exact h0.mono_left nhdsWithin_le_nhds
            exact (htend.eventually (gt_mem_nhds (hIoo j).1)).and
              (htend.eventually (gt_mem_nhds (sub_pos.mpr (hIoo j).2)))
          filter_upwards [hev1, Filter.eventually_all.mpr hev_all] with ε hε hjs
          rw [smoothSp_sheApproxChaosKernel_eq hρ.1 ε δ ht.le hw₀ x n z]
          obtain ⟨hφ2_int, hφ2_le⟩ := hC₂ ε hε t ⟨ht.le, htT⟩
          have hφ_nn : ∀ om, 0 ≤ renormFactor ρ ε t (gluedWienerPath om) := fun om ↦ by
            rw [renormFactor_apply]; exact (Real.exp_pos _).le
          have hφ_lp : MemLp (fun om ↦ renormFactor ρ ε t (gluedWienerPath om)) 2
              stdWienerInfinitePi :=
            (memLp_two_iff_integrable_sq ((continuous_renormFactor hρ.1 ε ht.le).measurable.comp
              measurable_gluedWienerPath).aestronglyMeasurable).mpr hφ2_int
          have hφ1_int : Integrable (fun om ↦ renormFactor ρ ε t (gluedWienerPath om))
              stdWienerInfinitePi := hφ_lp.integrable one_le_two
          have hint_a : Integrable (fun om ↦ w₀ (torusBM x t om) *
              renormFactor ρ ε t (gluedWienerPath om) *
              ∏ j : Fin n, smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j))
              stdWienerInfinitePi := by
            refine (hφ1_int.const_mul (M * (Mδ * L₁) ^ n)).mono'
              ((((hw₀.measurable.comp (measurable_torusBM x t)).mul
                ((continuous_renormFactor hρ.1 ε ht.le).measurable.comp
                  measurable_gluedWienerPath)).mul
                (Finset.measurable_prod _ fun j _ ↦
                  (continuous_smoothPathNoiseKernel_joint hρ.1 ε δ ht.le x).measurable.comp
                    (measurable_gluedWienerPath.prodMk measurable_const))).aestronglyMeasurable)
              (.of_forall fun om ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hφ_nn om), Finset.abs_prod]
            have hp : ∏ j : Fin n, |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)| ≤
                (Mδ * L₁) ^ n := by
              calc ∏ j : Fin n, |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)|
                  ≤ ∏ _j : Fin n, (Mδ * L₁) := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
                    fun j _ ↦ abs_smoothPathNoiseKernel_le hρ.1 hε.1 hδ t x _ _
                _ = (Mδ * L₁) ^ n := by simp
            calc |w₀ (torusBM x t om)| * renormFactor ρ ε t (gluedWienerPath om) *
                  ∏ j : Fin n, |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)|
                ≤ (M * renormFactor ρ ε t (gluedWienerPath om)) * (Mδ * L₁) ^ n :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hMw_le _) (hφ_nn om)) hp
                    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hM_nn (hφ_nn om))
              _ = (M * (Mδ * L₁) ^ n) * renormFactor ρ ε t (gluedWienerPath om) := by ring
          have hint_b : Integrable (fun om ↦ w₀ (torusBM x t om) *
              renormFactor ρ ε t (gluedWienerPath om) *
              ∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2))
              stdWienerInfinitePi := by
            refine (hφ1_int.const_mul (M * Mδ ^ n)).mono'
              ((((hw₀.measurable.comp (measurable_torusBM x t)).mul
                ((continuous_renormFactor hρ.1 ε ht.le).measurable.comp
                  measurable_gluedWienerPath)).mul
                (Finset.measurable_prod _ fun j _ ↦
                  (continuous_torusHeatKernel1D hδ).measurable.comp
                    ((measurable_torusBM x (t - (z j).1)).sub measurable_const)))
                |>.aestronglyMeasurable)
              (.of_forall fun om ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hφ_nn om), Finset.abs_prod]
            have hp : ∏ j : Fin n, |torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)| ≤
                Mδ ^ n := by
              calc ∏ j : Fin n, |torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|
                  ≤ ∏ _j : Fin n, Mδ := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                    rw [abs_of_nonneg (torusHeatKernel1D_nonneg δ _)]
                    exact torusHeatKernel1D_le hδ _
                _ = Mδ ^ n := by simp
            calc |w₀ (torusBM x t om)| * renormFactor ρ ε t (gluedWienerPath om) *
                  ∏ j : Fin n, |torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|
                ≤ (M * renormFactor ρ ε t (gluedWienerPath om)) * Mδ ^ n :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hMw_le _) (hφ_nn om)) hp
                    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hM_nn (hφ_nn om))
              _ = (M * Mδ ^ n) * renormFactor ρ ε t (gluedWienerPath om) := by ring
          have hj_lp : ∀ j : Fin n, MemLp (fun om ↦
              |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|)
              2 stdWienerInfinitePi := fun j ↦ by
            have hj_sq := (integral_smoothPathNoiseKernel_sub_sq_le hρ.1 hR₀ hsupp hε.1 hδ ht.le
              x (z j) (hjs j).1 (hjs j).2).1
            have hm_abs : Measurable fun om ↦
                |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                  torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)| :=
              continuous_abs.measurable.comp
                (((continuous_smoothPathNoiseKernel_joint hρ.1 ε δ ht.le x).measurable.comp
                  (measurable_gluedWienerPath.prodMk measurable_const)).sub
                  ((continuous_torusHeatKernel1D hδ).measurable.comp
                    ((measurable_torusBM x (t - (z j).1)).sub measurable_const)))
            refine (memLp_two_iff_integrable_sq hm_abs.aestronglyMeasurable).mpr ?_
            exact hj_sq.congr (.of_forall fun om ↦ (sq_abs _).symm)
          have hterm_int : ∀ j : Fin n, Integrable (fun om ↦
              renormFactor ρ ε t (gluedWienerPath om) *
              |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|)
              stdWienerInfinitePi := fun j ↦ hφ_lp.integrable_mul (hj_lp j)
          have hterm_bd : ∀ j : Fin n,
              ∫ om, renormFactor ρ ε t (gluedWienerPath om) *
                |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                  torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|
                ∂stdWienerInfinitePi ≤
              Real.sqrt C₂ * Real.sqrt C_sm * Real.sqrt ε := fun j ↦ by
            obtain ⟨_, hj_le⟩ := integral_smoothPathNoiseKernel_sub_sq_le hρ.1 hR₀ hsupp
              hε.1 hδ ht.le x (z j) (hjs j).1 (hjs j).2
            have hcs := integral_mul_le_sqrt_mul_sqrt (ν := stdWienerInfinitePi)
              (f := fun om ↦ renormFactor ρ ε t (gluedWienerPath om))
              (g := fun om ↦ |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|)
              hφ_nn (fun _ ↦ abs_nonneg _) hφ_lp (hj_lp j)
            simp only [sq_abs] at hcs
            calc ∫ om, renormFactor ρ ε t (gluedWienerPath om) *
                  |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                    torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|
                  ∂stdWienerInfinitePi
                ≤ Real.sqrt (∫ om, renormFactor ρ ε t (gluedWienerPath om) ^ 2
                    ∂stdWienerInfinitePi) *
                  Real.sqrt (∫ om, (smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                    torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)) ^ 2
                    ∂stdWienerInfinitePi) := hcs
              _ ≤ Real.sqrt C₂ * Real.sqrt (C_sm * ε) :=
                  mul_le_mul (Real.sqrt_le_sqrt hφ2_le) (Real.sqrt_le_sqrt hj_le)
                    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              _ = Real.sqrt C₂ * Real.sqrt C_sm * Real.sqrt ε := by
                  rw [Real.sqrt_mul hC_sm_nn, mul_assoc]
          dsimp only [M_ε]
          rw [← integral_sub hint_a hint_b]
          calc |∫ om, (w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
                  (∏ j : Fin n, smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)) -
                  w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
                  (∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)))
                  ∂stdWienerInfinitePi|
              ≤ ∫ om, |w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
                  (∏ j : Fin n, smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j)) -
                  w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
                  (∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2))|
                  ∂stdWienerInfinitePi := abs_integral_le_integral_abs
            _ ≤ ∫ om, (M * K_bd ^ (n - 1)) * ∑ j : Fin n,
                  renormFactor ρ ε t (gluedWienerPath om) *
                  |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                    torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|
                  ∂stdWienerInfinitePi := by
                refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
                  ((integrable_finsetSum _ fun j _ ↦ hterm_int j).const_mul _)
                  (.of_forall fun om ↦ ?_)
                dsimp only
                rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hφ_nn om)]
                have hprod_sub := abs_prod_sub_prod_le hK_bd_nn
                  (fun j : Fin n ↦ smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j))
                  (fun j : Fin n ↦ torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2))
                  (fun j ↦ (abs_smoothPathNoiseKernel_le hρ.1 hε.1 hδ t x _ _).trans
                    (le_max_left _ _))
                  (fun j ↦ by
                    rw [abs_of_nonneg (torusHeatKernel1D_nonneg δ _)]
                    exact (torusHeatKernel1D_le hδ _).trans (le_max_right _ _))
                calc |w₀ (torusBM x t om)| * renormFactor ρ ε t (gluedWienerPath om) *
                      |∏ j : Fin n, smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                        ∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|
                    ≤ (M * renormFactor ρ ε t (gluedWienerPath om)) *
                        (K_bd ^ (n - 1) * ∑ j : Fin n,
                          |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                            torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|) :=
                      mul_le_mul (mul_le_mul_of_nonneg_right (hMw_le _) (hφ_nn om)) hprod_sub
                        (abs_nonneg _) (mul_nonneg hM_nn (hφ_nn om))
                  _ = (M * K_bd ^ (n - 1)) * ∑ j : Fin n,
                        renormFactor ρ ε t (gluedWienerPath om) *
                        |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                          torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)| := by
                      rw [← Finset.mul_sum]; ring
            _ = (M * K_bd ^ (n - 1)) * ∑ j : Fin n,
                  ∫ om, renormFactor ρ ε t (gluedWienerPath om) *
                    |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) -
                      torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)|
                    ∂stdWienerInfinitePi := by
                rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hterm_int j]
            _ ≤ (M * K_bd ^ (n - 1)) * ∑ _j : Fin n,
                  (Real.sqrt C₂ * Real.sqrt C_sm * Real.sqrt ε) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_bd j) (by positivity)
            _ = A_sm * Real.sqrt ε := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A_sm]
                ring
        have hsqrt0 : Tendsto (fun ε : ℝ ↦ A_sm * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun ε : ℝ ↦ A_sm * Real.sqrt ε) (𝓝 0) (𝓝 (A_sm * Real.sqrt 0)) :=
            (continuous_const.mul Real.continuous_sqrt).continuousAt
          rw [Real.sqrt_zero, mul_zero] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        exact squeeze_zero_norm' hbound_ev hsqrt0
      have htot : Tendsto (fun ε ↦
          smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z - g0) (𝓝[>] 0) (𝓝 0) := by
        have h1 := hdiff_tendsto.add hM_tendsto
        rw [add_zero] at h1
        exact h1.congr fun ε ↦ by ring
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using htot.pow 2
    · -- Exterior point (not on boundary hyperplanes): eventually identically `0`
      push Not at hIoo
      obtain ⟨j, hj⟩ := hIoo
      have hsm0_0 : smoothSp δ n (sheChaosKernel w₀ t x n) z = 0 :=
        hsm0_zero_of_notIoo z ⟨j, hj⟩
      have hdist_pos : (z j).1 < 0 ∨ t < (z j).1 := by
        rcases lt_or_gt_of_ne (hne0t j).1 with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun h2 ↦ hj ⟨hgt, h2⟩) (hne0t j).2.symm)
      let d : ℝ := if (z j).1 < 0 then -(z j).1 else (z j).1 - t
      have hd_pos : 0 < d := by
        dsimp only [d]; split_ifs with hlt
        · linarith
        · rcases hdist_pos with h1 | h2
          · exact absurd h1 hlt
          · linarith
      have hev0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
            smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2 = 0 := by
        have hcont : Continuous fun ε : ℝ ↦ R₀ * ε ^ 2 :=
          continuous_const.mul (continuous_pow 2)
        have htend : Tendsto (fun ε : ℝ ↦ R₀ * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have h0 := hcont.continuousAt (x := (0 : ℝ))
          rw [ContinuousAt, zero_pow (by norm_num), mul_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, htend.eventually (gt_mem_nhds hd_pos)] with ε hε hRε
        have hsmε_0 : smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z = 0 := by
          rw [smoothSp_sheApproxChaosKernel_eq hρ.1 ε δ ht.le hw₀ x n z]
          refine integral_eq_zero_of_ae (.of_forall fun om ↦ ?_)
          have hk0 : smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j) = 0 := by
            refine smoothPathNoiseKernel_eq_zero_of_dist_gt hρ.1 hε hδ hsupp x _ _ fun u hu ↦ ?_
            refine lt_of_lt_of_le hRε ?_
            dsimp only [d]; split_ifs with hlt
            · rw [abs_of_pos (by linarith [hu.1, hu.2])]; linarith [hu.1, hu.2]
            · rcases hdist_pos with h1 | h2
              · exact absurd h1 hlt
              · rw [abs_of_neg (by linarith [hu.1, hu.2])]; linarith [hu.1, hu.2]
          dsimp only [Pi.zero_apply]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hk0, mul_zero]
        rw [hsmε_0, hsm0_0, sub_zero, zero_pow (by norm_num)]
      exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
  -- Apply Dominated Convergence Theorem on `orderedSimplexMeasure n`
  let B_dom : ℝ := (M * (Mδ * L₁) ^ n * Real.sqrt C₂ + M * Mδ ^ n) ^ 2
  have hdom_int : Integrable (box.indicator fun _ ↦ B_dom) ν :=
    (integrable_indicator_iff hbox_m).mpr (integrableOn_const (hs := hbox_fin.ne))
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun z ↦
      (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
        smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2) ν := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hsmε_lp := (memLp_smoothSp_and_integral_sub_sq_le δ n
      (continuous_and_support_sheApproxChaosKernel hρ.1 ε ht.le hw₀ x n).1.measurable
      (memLp_sheApproxChaosKernel hρ.1 ε ht.le hw₀ x n)).1
    exact ((hsmε_lp.sub hsm0_lp).integrable_sq).aestronglyMeasurable
  have hF_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂ν,
      ‖(smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
          smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2‖ ≤
        box.indicator (fun _ ↦ B_dom) z := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex n)] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hzb : z ∈ box
    · rw [Set.indicator_of_mem hzb, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      exact (abs_sub _ _).trans (add_le_add (hsmε_bd ε hε z) (hsm0_bd z hz))
    · rw [Set.indicator_of_notMem hzb]
      obtain ⟨h1, h2⟩ := hzero_out ε hε z hzb
      rw [h1, h2, sub_zero, zero_pow (by norm_num)]
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (box.indicator fun _ ↦ B_dom) hF_meas hF_bd hdom_int hlim_ae
  simpa only [integral_zero] using hdct

/-- Uniform bound on `sheChaosKernel` on the time-separated interior set where all consecutive time
gaps are at least $\alpha > 0$. -/
private lemma abs_sheChaosKernel_le_of_gap {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) {Mw : ℝ} (hMw_nn : 0 ≤ Mw) (hMw : ∀ y, |w₀ y| ≤ Mw)
    {α : ℝ} (hα : 0 < α) :
    ∀ (n : ℕ) (t : ℝ) (x : UnitAddTorus (Fin 1)) (z : Fin n → ℝ × UnitAddTorus (Fin 1)),
      (∀ j : Fin n, α ≤ (z j).1 ∧ (z j).1 ≤ t - α) →
      (∀ a b : Fin n, a < b → α ≤ (z b).1 - (z a).1) →
      |sheChaosKernel w₀ t x n z| ≤ Mw * (1 + (2 * Real.sqrt (Real.pi * α))⁻¹) ^ n
  | 0, t, x, _, _, _ => by
      rw [sheChaosKernel_zero, pow_zero, mul_one]
      have hint : Integrable w₀ volume :=
        hw₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact abs_torusHeatFlow1D_le hint hMw t x
  | n + 1, t, x, z, hbd, hgap => by
      let u := z (Fin.last n)
      have hz_eq : z = Fin.snoc (Fin.init z) u := (Fin.snoc_init_self z).symm
      rw [hz_eq, sheChaosKernel_succ_snoc]
      split_ifs with hu
      · have htu : α ≤ t - u.1 := by linarith [(hbd (Fin.last n)).2]
        have hker_le : |torusHeatKernel1D (t - u.1) (x - u.2)| ≤
            1 + (2 * Real.sqrt (Real.pi * α))⁻¹ := by
          rw [abs_of_nonneg (torusHeatKernel1D_nonneg _ _)]
          refine (torusHeatKernel1D_le (sub_pos.mpr hu.2) _).trans ?_
          gcongr
        have hih := abs_sheChaosKernel_le_of_gap hw₀ hMw_nn hMw hα n u.1 u.2 (Fin.init z)
          (fun j ↦ ⟨(hbd j.castSucc).1, by
            simp only [Fin.init_def]
            have hlt : j.castSucc < Fin.last n := Fin.castSucc_lt_last j
            linarith [hgap j.castSucc (Fin.last n) hlt]⟩)
          (fun a b hab ↦ hgap a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab))
        rw [abs_mul, pow_succ]
        calc |torusHeatKernel1D (t - u.1) (x - u.2)| * |sheChaosKernel w₀ u.1 u.2 n (Fin.init z)|
            ≤ (1 + (2 * Real.sqrt (Real.pi * α))⁻¹) *
              (Mw * (1 + (2 * Real.sqrt (Real.pi * α))⁻¹) ^ n) :=
              mul_le_mul hker_le hih (abs_nonneg _) (by positivity)
          _ = Mw * ((1 + (2 * Real.sqrt (Real.pi * α))⁻¹) ^ n *
              (1 + (2 * Real.sqrt (Real.pi * α))⁻¹)) := by ring
      · rw [abs_zero]; positivity

/-- **Spatial smoothing convergence for the limiting chaos kernel**: for every $0 < t \le T$,
continuous $w_0$, $x \in \mathbb{T}^1$, and $n \in \mathbb{N}$,
$$\int_{\Delta_n} \big(S_\delta g_n(t, x)(z) - g_n(t, x)(z)\big)^2\,\mathrm{d}z \longrightarrow 0
  \quad \text{as } \delta \downarrow 0.$$ -/
private lemma tendsto_integral_smoothSp_sheChaosKernel_sub_sq {T : ℝ} (hT : 0 ≤ T) {t : ℝ}
    (ht : 0 < t) (htT : t ≤ T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    Tendsto (fun δ : ℝ ↦ ∫ z,
        (smoothSp δ n (sheChaosKernel w₀ t x n) z - sheChaosKernel w₀ t x n z) ^ 2
          ∂orderedSimplexMeasure n)
      (𝓝[>] 0) (𝓝 0) := by
  let g : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ := sheChaosKernel w₀ t x n
  let ν : Measure (Fin n → ℝ × UnitAddTorus (Fin 1)) := orderedSimplexMeasure n
  have hg_m : Measurable g := measurable_sheChaosKernel hw₀ t x n
  have hg_lp : MemLp g 2 ν := memLp_sheChaosKernel hw₀ hT ht.le htT x n
  have hg_sq_int : Integrable (fun z ↦ g z ^ 2) ν := hg_lp.integrable_sq
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  let M : ℝ := max 0 Mw
  have hM_nn : 0 ≤ M := le_max_left 0 Mw
  have hMw_le : ∀ y, |w₀ y| ≤ M := fun y ↦
    (Real.norm_eq_abs _ ▸ hMw y (mem_univ y)).trans (le_max_right 0 Mw)
  let shift : (Fin n → ℝ) → (Fin n → ℝ × UnitAddTorus (Fin 1)) →
      (Fin n → ℝ × UnitAddTorus (Fin 1)) := fun v z j ↦
    ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j)
  let Ψ : (Fin n → ℝ) → ℝ := fun v ↦ ∫ z, (g (shift v z) - g z) ^ 2 ∂ν
  let I₂ : ℝ := ∫ z, g z ^ 2 ∂ν
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hΨ_bd : ∀ v : Fin n → ℝ, 0 ≤ Ψ v ∧ Ψ v ≤ 4 * I₂ := fun v ↦ by
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
    have hsh_sq : Integrable (fun z ↦ g (shift v z) ^ 2) ν :=
      (measurePreserving_spatialShift n v).integrable_comp_of_integrable hg_sq_int
    calc Ψ v
        ≤ ∫ z, (2 * (g (shift v z) ^ 2 + g z ^ 2)) ∂ν :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            ((hsh_sq.add hg_sq_int).const_mul 2)
            (.of_forall fun z ↦ by nlinarith [sq_nonneg (g (shift v z) + g z)])
      _ = 2 * ((∫ z, g (shift v z) ^ 2 ∂ν) + I₂) := by
          rw [integral_const_mul, integral_add hsh_sq hg_sq_int]
      _ = 4 * I₂ := by
          have hsh_eq : ∫ z, g (shift v z) ^ 2 ∂ν = I₂ :=
            integral_spatialShift n v (fun z ↦ g z ^ 2)
          rw [hsh_eq]; ring
  -- Continuity of `Ψ` at `0`: `Ψ v → 0` as `v → 0`
  have hΨ_tendsto : Tendsto Ψ (𝓝 (0 : Fin n → ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let K : ℝ → Set (Fin n → ℝ × UnitAddTorus (Fin 1)) := fun α ↦
      {z | (∀ j : Fin n, α ≤ (z j).1 ∧ (z j).1 ≤ t - α) ∧
        ∀ a b : Fin n, a < b → α ≤ (z b).1 - (z a).1}
    have hK_meas : ∀ α : ℝ, MeasurableSet (K α) := fun α ↦ by
      have h1 : MeasurableSet {z : Fin n → ℝ × UnitAddTorus (Fin 1) |
          ∀ j : Fin n, α ≤ (z j).1 ∧ (z j).1 ≤ t - α} := by
        have heq : {z : Fin n → ℝ × UnitAddTorus (Fin 1) |
            ∀ j : Fin n, α ≤ (z j).1 ∧ (z j).1 ≤ t - α} =
            ⋂ j : Fin n,
              ((fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ (z j).1) ⁻¹' Icc α (t - α)) := by
          ext z; simp [mem_Icc]
        rw [heq]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_Icc.preimage (measurable_fst.comp (measurable_pi_apply j))
      have h2 : MeasurableSet {z : Fin n → ℝ × UnitAddTorus (Fin 1) |
          ∀ a b : Fin n, a < b → α ≤ (z b).1 - (z a).1} := by
        have heq : {z : Fin n → ℝ × UnitAddTorus (Fin 1) |
            ∀ a b : Fin n, a < b → α ≤ (z b).1 - (z a).1} =
            ⋂ a : Fin n, ⋂ b : Fin n, ⋂ (_ : a < b),
              ((fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ (z b).1 - (z a).1) ⁻¹' Ici α) := by
          ext z; simp [mem_Ici]
        rw [heq]
        exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
          MeasurableSet.iInter fun _ ↦
            measurableSet_Ici.preimage ((measurable_fst.comp (measurable_pi_apply b)).sub
              (measurable_fst.comp (measurable_pi_apply a)))
      exact h1.inter h2
    have hK_shift : ∀ (α : ℝ) (v : Fin n → ℝ) (z : Fin n → ℝ × UnitAddTorus (Fin 1)),
        shift v z ∈ K α ↔ z ∈ K α := fun _ _ _ ↦ Iff.rfl
    -- Exhaustion: `∫ z in (K (1 / (m + 1)))ᶜ, g z ^ 2 ∂ν → 0` as `m → ∞`
    have htail_tendsto : Tendsto (fun m : ℕ ↦
        ∫ z, (K ((1 : ℝ) / ((m : ℝ) + 1)))ᶜ.indicator (fun z ↦ g z ^ 2) z ∂ν)
        atTop (𝓝 0) := by
      have hdct := tendsto_integral_of_dominated_convergence (fun z ↦ g z ^ 2)
        (fun m ↦ (hg_m.pow_const 2).indicator (hK_meas _).compl |>.aestronglyMeasurable)
        hg_sq_int
        (fun m ↦ .of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) z)]
          exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) z)
        (by
          filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex n)] with z hz
          by_cases hgz : g z = 0
          · refine tendsto_const_nhds.congr fun m ↦ ?_
            by_cases hm : z ∈ (K ((1 : ℝ) / ((m : ℝ) + 1)))ᶜ
            · rw [Set.indicator_of_mem hm, hgz, zero_pow (by norm_num)]
            · rw [Set.indicator_of_notMem hm]
          · have hIoo : ∀ j : Fin n, 0 < (z j).1 ∧ (z j).1 < t := sheChaosKernel_time_bounds hgz
            have h1_ev : ∀ j : Fin n, ∀ᶠ m : ℕ in atTop,
                (1 : ℝ) / ((m : ℝ) + 1) ≤ (z j).1 ∧ (z j).1 ≤ t - (1 : ℝ) / ((m : ℝ) + 1) :=
              fun j ↦ by
                have ht0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat
                have ha := ht0.eventually (gt_mem_nhds (hIoo j).1)
                have hb := ht0.eventually (gt_mem_nhds (sub_pos.mpr (hIoo j).2))
                filter_upwards [ha, hb] with m hma hmb
                exact ⟨hma.le, by linarith⟩
            have h2_ev : ∀ a : Fin n, ∀ b : Fin n, ∀ᶠ m : ℕ in atTop,
                a < b → (1 : ℝ) / ((m : ℝ) + 1) ≤ (z b).1 - (z a).1 := fun a b ↦ by
              by_cases hab : a < b
              · have hpos : 0 < (z b).1 - (z a).1 := sub_pos.mpr (hz a b hab)
                have ht0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat
                filter_upwards [ht0.eventually (gt_mem_nhds hpos)] with m hm _
                exact hm.le
              · exact .of_forall fun _ h ↦ absurd h hab
            have hev_all : ∀ᶠ m : ℕ in atTop, z ∈ K ((1 : ℝ) / ((m : ℝ) + 1)) := by
              filter_upwards [Filter.eventually_all.mpr h1_ev,
                Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr (h2_ev a)] with m h1 h2
              exact ⟨h1, h2⟩
            refine tendsto_const_nhds.congr' (hev_all.mono fun m hm ↦ ?_)
            exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm) _).symm)
      simpa only [integral_zero] using hdct
    obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp htail_tendsto (η / 8) (by linarith))
    let α : ℝ := (1 : ℝ) / ((m₀ : ℝ) + 1)
    have hα : 0 < α := by dsimp only [α]; positivity
    have htail_le : ∫ z, (K α)ᶜ.indicator (fun z ↦ g z ^ 2) z ∂ν ≤ η / 8 := by
      have h1 := hm₀ m₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (integral_nonneg fun z ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) z)] at h1
      exact h1.le
    -- Interior DCT on `K α` as `v → 0`
    have hinterior_tendsto : Tendsto (fun v : Fin n → ℝ ↦
        ∫ z, (K α).indicator (fun z ↦ (g (shift v z) - g z) ^ 2) z ∂ν) (𝓝 0) (𝓝 0) := by
      let Cα : ℝ := M * (1 + (2 * Real.sqrt (Real.pi * α))⁻¹) ^ n
      have hCα_nn : 0 ≤ Cα := by dsimp only [Cα]; positivity
      have hK_fin : ν (K α) < ⊤ := by
        obtain ⟨_, hbox_fin⟩ := orderedSimplexMeasure_box_lt_top n t
        refine lt_of_le_of_lt (measure_mono ?_) hbox_fin
        intro z hz j _
        exact ⟨⟨by linarith [(hz.1 j).1], by linarith [(hz.1 j).2]⟩, mem_univ _⟩
      have hdom_int : Integrable ((K α).indicator fun _ ↦ (2 * Cα) ^ 2) ν :=
        (integrable_indicator_iff (hK_meas α)).mpr (integrableOn_const (hs := hK_fin.ne))
      have hdct := tendsto_integral_filter_of_dominated_convergence (l := 𝓝 (0 : Fin n → ℝ))
        (F := fun v z ↦ (K α).indicator (fun z ↦ (g (shift v z) - g z) ^ 2) z)
        ((K α).indicator fun _ ↦ (2 * Cα) ^ 2)
        (.of_forall fun v ↦
          (((hg_m.comp (measurePreserving_spatialShift n v).measurable).sub hg_m).pow_const 2
            |>.indicator (hK_meas α)).aestronglyMeasurable)
        (.of_forall fun v ↦ .of_forall fun z ↦ by
          by_cases hz : z ∈ K α
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _),
              ← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            have h1 := abs_sheChaosKernel_le_of_gap hw₀ hM_nn hMw_le hα n t x (shift v z)
              ((hK_shift α v z).mpr hz).1 ((hK_shift α v z).mpr hz).2
            have h2 := abs_sheChaosKernel_le_of_gap hw₀ hM_nn hMw_le hα n t x z hz.1 hz.2
            exact (abs_sub _ _).trans (by dsimp only [g, Cα]; linarith)
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero])
        hdom_int
        (.of_forall fun z ↦ by
          by_cases hz : z ∈ K α
          · simp_rw [Set.indicator_of_mem hz]
            have hstrict : StrictMono fun j : Fin n ↦ (z j).1 := fun a b hab ↦ by
              linarith [hz.2 a b hab]
            have hIoo : ∀ j : Fin n, (z j).1 ∈ Ioo (0 : ℝ) t := fun j ↦
              ⟨by linarith [(hz.1 j).1], by linarith [(hz.1 j).2]⟩
            have hsp_c := continuous_sheChaosKernel_spatial hw₀ (fun j ↦ (z j).1) hstrict hIoo
            have hv_c : Continuous fun v : Fin n → ℝ ↦
                (x, fun j : Fin n ↦ (z j).2 - torusQuotient 1 fun _ ↦ v j) :=
              continuous_const.prodMk (continuous_pi fun j ↦
                continuous_const.sub ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                  (continuous_pi fun _ ↦ continuous_apply j)))
            have hcont_v : Continuous fun v : Fin n → ℝ ↦ (g (shift v z) - g z) ^ 2 :=
              ((hsp_c.comp hv_c).sub continuous_const).pow 2
            have h0_eq : shift 0 z = z := by
              funext j; dsimp only [shift]
              have h0 : (torusQuotient 1 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := torusQuotient_zero 1
              simp [h0]
            have hlim := hcont_v.continuousAt (x := (0 : Fin n → ℝ))
            simpa only [ContinuousAt, h0_eq, sub_self, zero_pow (by norm_num : 2 ≠ 0)] using hlim
          · simp_rw [Set.indicator_of_notMem hz]
            exact tendsto_const_nhds)
      simpa only [integral_zero] using hdct
    filter_upwards [(Metric.tendsto_nhds.mp hinterior_tendsto) (η / 2) (half_pos hη)] with v hv
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΨ_bd v).1]
    have hdiff_int : Integrable (fun z ↦ (g (shift v z) - g z) ^ 2) ν :=
      ((hg_lp.comp_measurePreserving (measurePreserving_spatialShift n v)).sub hg_lp).integrable_sq
    have hsplit : Ψ v =
        (∫ z, (K α).indicator (fun z ↦ (g (shift v z) - g z) ^ 2) z ∂ν) +
        (∫ z, (K α)ᶜ.indicator (fun z ↦ (g (shift v z) - g z) ^ 2) z ∂ν) := by
      rw [← integral_add (hdiff_int.indicator (hK_meas α))
        (hdiff_int.indicator (hK_meas α).compl)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ K α <;> simp [hz]
    have h1 : ∫ z, (K α).indicator (fun z ↦ (g (shift v z) - g z) ^ 2) z ∂ν < η / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (integral_nonneg fun z ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) z)] at hv
      exact hv
    have h2 : ∫ z, (K α)ᶜ.indicator (fun z ↦ (g (shift v z) - g z) ^ 2) z ∂ν ≤ η / 2 := by
      have hsh_sq : Integrable ((K α)ᶜ.indicator fun z ↦ g (shift v z) ^ 2) ν :=
        ((measurePreserving_spatialShift n v).integrable_comp_of_integrable hg_sq_int).indicator
          (hK_meas α).compl
      have h0_sq : Integrable ((K α)ᶜ.indicator fun z ↦ g z ^ 2) ν :=
        hg_sq_int.indicator (hK_meas α).compl
      have hsh_eq : ∫ z, (K α)ᶜ.indicator (fun z ↦ g (shift v z) ^ 2) z ∂ν =
          ∫ z, (K α)ᶜ.indicator (fun z ↦ g z ^ 2) z ∂ν := by
        have hrew : (K α)ᶜ.indicator (fun z ↦ g (shift v z) ^ 2) =
            fun z ↦ (K α)ᶜ.indicator (fun w ↦ g w ^ 2) (shift v z) := by
          funext z
          by_cases hz : z ∈ (K α)ᶜ
          · have hsh : shift v z ∈ (K α)ᶜ := fun hm ↦ hz ((hK_shift α v z).mp hm)
            rw [Set.indicator_of_mem hz, Set.indicator_of_mem hsh]
          · have hsh : shift v z ∉ (K α)ᶜ := fun hm ↦ hz (fun hm' ↦ hm ((hK_shift α v z).mpr hm'))
            rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hsh]
        rw [hrew]
        exact integral_spatialShift n v _
      calc ∫ z, (K α)ᶜ.indicator (fun z ↦ (g (shift v z) - g z) ^ 2) z ∂ν
          ≤ ∫ z, (2 * ((K α)ᶜ.indicator (fun z ↦ g (shift v z) ^ 2) z +
              (K α)ᶜ.indicator (fun z ↦ g z ^ 2) z)) ∂ν := by
            refine integral_mono_of_nonneg
              (.of_forall fun z ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) z)
              ((hsh_sq.add h0_sq).const_mul 2) (.of_forall fun z ↦ ?_)
            by_cases hz : z ∈ (K α)ᶜ
            · simp only [Set.indicator_of_mem hz]
              nlinarith [sq_nonneg (g (shift v z) + g z)]
            · simp only [Set.indicator_of_notMem hz, add_zero, mul_zero, le_rfl]
        _ = 2 * ((∫ z, (K α)ᶜ.indicator (fun z ↦ g (shift v z) ^ 2) z ∂ν) +
              (∫ z, (K α)ᶜ.indicator (fun z ↦ g z ^ 2) z ∂ν)) := by
            rw [integral_const_mul, integral_add hsh_sq h0_sq]
        _ = 4 * ∫ z, (K α)ᶜ.indicator (fun z ↦ g z ^ 2) z ∂ν := by rw [hsh_eq]; ring
        _ ≤ 4 * (η / 8) := by linarith
        _ = η / 2 := by ring
    linarith
  -- Deduce `∫ (smoothSp δ n g - g)^2 → 0` as `δ ↓ 0` via the pointwise Chebyshev bound
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r, hr, hΨ_small⟩ := Metric.tendsto_nhds_nhds.mp hΨ_tendsto (η / 2) (half_pos hη)
  have hΨ_le : ∀ v : Fin n → ℝ,
      Ψ v ≤ η / 2 + (4 * I₂ / r ^ 2) * ∑ j : Fin n, (v j) ^ 2 := fun v ↦ by
    by_cases hv : ‖v‖ < r
    · have h1 := hΨ_small (by rwa [dist_zero_right])
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΨ_bd v).1] at h1
      have hnn : 0 ≤ (4 * I₂ / r ^ 2) * ∑ j : Fin n, (v j) ^ 2 :=
        mul_nonneg (div_nonneg (by linarith) (sq_nonneg r))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    · have hex : ∃ j₀ : Fin n, r ≤ |v j₀| := by
        by_contra hnot
        push Not at hnot
        have hlt : ‖v‖ < r := (pi_norm_lt_iff hr).mpr fun j ↦ by
          rw [Real.norm_eq_abs]; exact hnot j
        exact hv hlt
      obtain ⟨j₀, hj₀⟩ := hex
      have hsq1 : r ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2 := by
        calc r ^ 2 ≤ |v j₀| ^ 2 := pow_le_pow_left₀ hr.le hj₀ 2
          _ = (v j₀) ^ 2 := sq_abs _
          _ ≤ ∑ j : Fin n, (v j) ^ 2 :=
              Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ j₀)
      have h1 : 4 * I₂ ≤ (4 * I₂ / r ^ 2) * ∑ j : Fin n, (v j) ^ 2 := by
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
        calc 4 * I₂ = (4 * I₂ / r ^ 2) * r ^ 2 := by field_simp [hr2.ne']
          _ ≤ (4 * I₂ / r ^ 2) * ∑ j : Fin n, (v j) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq1 (div_nonneg (by linarith) hr2.le)
      linarith [(hΨ_bd v).2]
  let B_ch : ℝ := 4 * I₂ / r ^ 2 * (n : ℝ) * 2
  have hB_ch_nn : 0 ≤ B_ch := by dsimp only [B_ch]; positivity
  let δ₀ : ℝ := η / (2 * (B_ch + 1))
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  let μG : Measure ℝ := gaussianReal 0 (2 * δ).toNNReal
  let μPi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μG
  obtain ⟨_, hΨ_int, hsm_le⟩ := memLp_smoothSp_and_integral_sub_sq_le δ n hg_m hg_lp
  have hsq_int_G : Integrable (fun u : ℝ ↦ u ^ 2) μG :=
    (memLp_id_gaussianReal (μ := 0) (v := (2 * δ).toNNReal) 2).integrable_sq
  have hsq_G : ∫ u : ℝ, u ^ 2 ∂μG = 2 * δ := by
    have h1 := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (2 * δ).toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h1
    simpa only [sub_zero, Real.coe_toNNReal (2 * δ) (by linarith [hδ.1])] using h1
  have hev_int : ∀ j : Fin n, Integrable (fun v : Fin n → ℝ ↦ (v j) ^ 2) μPi := fun j ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μG) j).integrable_comp_of_integrable
      hsq_int_G
  calc ∫ z, (smoothSp δ n g z - g z) ^ 2 ∂ν
      ≤ ∫ v, Ψ v ∂μPi := hsm_le
    _ ≤ ∫ v, (η / 2 + (4 * I₂ / r ^ 2) * ∑ j : Fin n, (v j) ^ 2) ∂μPi :=
        integral_mono hΨ_int
          ((integrable_const _).add ((integrable_finsetSum _ fun j _ ↦ hev_int j).const_mul _))
          hΨ_le
    _ = η / 2 + (4 * I₂ / r ^ 2) * ∑ j : Fin n, ∫ v, (v j) ^ 2 ∂μPi := by
        rw [integral_add (integrable_const _)
            ((integrable_finsetSum _ fun j _ ↦ hev_int j).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum _ fun j _ ↦ hev_int j]
    _ = η / 2 + (4 * I₂ / r ^ 2) * ∑ _j : Fin n, (2 * δ) := by
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_eval_pi_const μG j hsq_int_G.aestronglyMeasurable, hsq_G]
    _ = η / 2 + B_ch * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B_ch]
        ring
    _ < η / 2 + (B_ch + 1) * δ₀ := by nlinarith [hδ.1, hδ.2]
    _ = η := by dsimp only [δ₀]; field_simp [(by positivity : (2 : ℝ) * (B_ch + 1) ≠ 0)]; ring

/-- **Strong $L^2(\Delta_n)$ convergence of approximating SHE chaos kernels**: for every
spatially-even parabolic mollifier $\rho$, $T \ge 0$, $t \in [0, T]$, continuous initial datum
$w_0 \in C(\mathbb{T}^1, \mathbb{R})$, $x \in \mathbb{T}^1$, and chaos degree $n \in \mathbb{N}$,
$$\|g_n^{(\varepsilon)}(t, x) - g_n(t, x)\|_{L^2(\Delta_n)} \longrightarrow 0
  \quad \text{as } \varepsilon \downarrow 0.$$ -/
public theorem tendsto_toLp_sheApproxChaosKernel {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    Tendsto
      (fun ε : ℝ ↦
        ‖(memLp_sheApproxChaosKernel hρ.1 ε ht0 hw₀ x n).toLp _ -
          (memLp_sheChaosKernel hw₀ hT ht0 htT x n).toLp _‖)
      (𝓝[>] 0) (𝓝 0) := by
  suffices hsq : Tendsto
      (fun ε : ℝ ↦
        ∫ z, (sheApproxChaosKernel ρ ε w₀ n t x z - sheChaosKernel w₀ t x n z) ^ 2
          ∂orderedSimplexMeasure n)
      (𝓝[>] 0) (𝓝 0) by
    have hsqrt : Tendsto
        (fun ε : ℝ ↦ Real.sqrt (∫ z,
          (sheApproxChaosKernel ρ ε w₀ n t x z - sheChaosKernel w₀ t x n z) ^ 2
            ∂orderedSimplexMeasure n))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    refine hsqrt.congr fun ε ↦ ?_
    have h1 := memLp_sheApproxChaosKernel hρ.1 ε ht0 hw₀ x n
    have h2 := memLp_sheChaosKernel hw₀ hT ht0 htT x n
    have heq : ‖h1.toLp _ - h2.toLp _‖ ^ 2 =
        ∫ z, (sheApproxChaosKernel ρ ε w₀ n t x z - sheChaosKernel w₀ t x n z) ^ 2
          ∂orderedSimplexMeasure n := by
      rw [← MemLp.toLp_sub h1 h2, norm_sq_toLp_eq_integral_sq (h1.sub h2)]; rfl
    rw [← heq, Real.sqrt_sq (norm_nonneg _)]
  -- Handle `t = 0` separately (both kernels are identical)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · refine tendsto_const_nhds.congr fun ε ↦ ?_
    symm
    refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
    dsimp only [Pi.zero_apply]
    rcases n with _ | k
    · rw [sheApproxChaosKernel_zero, sheChaosKernel_zero, torusHeatFlow1D_of_nonpos w₀ le_rfl]
      have hφ0 : ∀ om : ℕ → C(unitInterval, ℝ),
          renormFactor ρ ε 0 (gluedWienerPath om) = 1 := fun om ↦ by
        rw [renormFactor_apply, mul_zero, sub_zero]
        have hq0 : pathQuad ρ ε 0 (gluedWienerPath om) = 0 := by
          simp [pathQuad_apply]
        rw [hq0, Real.exp_zero]
      simp_rw [torusBM_zero, hφ0, mul_one]
      rw [integral_const, probReal_univ, one_smul, sub_self, zero_pow (by norm_num)]
    · rw [sheChaosKernel_of_nonpos w₀ le_rfl, sub_zero, sheApproxChaosKernel_apply]
      have h0 : ∫ om, w₀ (torusBM x 0 om) * renormFactor ρ ε 0 (gluedWienerPath om) *
          ∏ j : Fin (k + 1), pathNoiseKernel ρ ε 0 x (gluedWienerPath om) (z j)
          ∂stdWienerInfinitePi = 0 := by
        refine integral_eq_zero_of_ae (.of_forall fun om ↦ ?_)
        have hpk0 : pathNoiseKernel ρ ε 0 x (gluedWienerPath om) (z 0) = 0 := by
          simp [pathNoiseKernel_apply]
        dsimp only [Pi.zero_apply]
        rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) hpk0, mul_zero]
      rw [h0, zero_pow (by norm_num)]
  -- Main case `0 < t`: combine the three smoothing estimates by a $3\varepsilon$ argument
  obtain ⟨K, _, hK⟩ :=
    exists_integral_smoothSp_sheApproxChaosKernel_sub_sq_le hρ hT hw₀ n
  have hsm0_t := tendsto_integral_smoothSp_sheChaosKernel_sub_sq hT ht_pos htT hw₀ x n
  rw [Metric.tendsto_nhds]
  intro η hη
  have h1_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∫ z, (smoothSp δ n (sheChaosKernel w₀ t x n) z - sheChaosKernel w₀ t x n z) ^ 2
        ∂orderedSimplexMeasure n < η / 9 := by
    filter_upwards [(Metric.tendsto_nhds.mp hsm0_t) (η / 9) (by linarith)] with δ hδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hδ
    exact hδ
  have h2_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), K * δ ^ (1 / 8 : ℝ) < η / 9 := by
    have ht0 : Tendsto (fun δ : ℝ ↦ K * δ ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun δ : ℝ ↦ K * δ ^ (1 / 8 : ℝ) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))
      have h0 := hc.continuousAt (x := (0 : ℝ))
      simp only [ContinuousAt, Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0), mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact ht0.eventually (gt_mem_nhds (by linarith))
  have hpos_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ_pos, hδ1, hδ2⟩ := (hpos_ev.and (h1_ev.and h2_ev)).exists
  have hmid_t := tendsto_integral_smoothSp_sub_sq hρ hT ht_pos htT hw₀ x n hδ_pos
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    (Metric.tendsto_nhds.mp hmid_t) (η / 9) (by linarith)] with ε hε hmid
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hmid ⊢
  let ν := orderedSimplexMeasure n
  have hgε_lp := memLp_sheApproxChaosKernel hρ.1 ε ht_pos.le hw₀ x n
  have hg0_lp := memLp_sheChaosKernel hw₀ hT ht_pos.le htT x n
  have hsmε_lp := (memLp_smoothSp_and_integral_sub_sq_le δ n
    (continuous_and_support_sheApproxChaosKernel hρ.1 ε ht_pos.le hw₀ x n).1.measurable hgε_lp).1
  have hsm0_lp := (memLp_smoothSp_and_integral_sub_sq_le δ n
    (measurable_sheChaosKernel hw₀ t x n) hg0_lp).1
  have hA_int : Integrable (fun z ↦ (sheApproxChaosKernel ρ ε w₀ n t x z -
      smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z) ^ 2) ν :=
    (hgε_lp.sub hsmε_lp).integrable_sq
  have hB_int : Integrable (fun z ↦ (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
      smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2) ν :=
    (hsmε_lp.sub hsm0_lp).integrable_sq
  have hC_int : Integrable (fun z ↦ (smoothSp δ n (sheChaosKernel w₀ t x n) z -
      sheChaosKernel w₀ t x n z) ^ 2) ν :=
    (hsm0_lp.sub hg0_lp).integrable_sq
  have hpt : ∀ z, (sheApproxChaosKernel ρ ε w₀ n t x z - sheChaosKernel w₀ t x n z) ^ 2 ≤
      3 * ((sheApproxChaosKernel ρ ε w₀ n t x z -
            smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z) ^ 2 +
          (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
            smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2 +
          (smoothSp δ n (sheChaosKernel w₀ t x n) z - sheChaosKernel w₀ t x n z) ^ 2) := fun z ↦ by
    set a := sheApproxChaosKernel ρ ε w₀ n t x z -
      smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z
    set b := smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
      smoothSp δ n (sheChaosKernel w₀ t x n) z
    set c := smoothSp δ n (sheChaosKernel w₀ t x n) z - sheChaosKernel w₀ t x n z
    have hsum : sheApproxChaosKernel ρ ε w₀ n t x z - sheChaosKernel w₀ t x n z = a + b + c := by
      dsimp only [a, b, c]; ring
    rw [hsum]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hterm1 : ∫ z, (sheApproxChaosKernel ρ ε w₀ n t x z -
      smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z) ^ 2 ∂ν < η / 9 := by
    have hsymm : (fun z ↦ (sheApproxChaosKernel ρ ε w₀ n t x z -
        smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z) ^ 2) =
        fun z ↦ (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
          sheApproxChaosKernel ρ ε w₀ n t x z) ^ 2 := funext fun z ↦ by ring
    rw [hsymm]
    exact (hK ε hε t ⟨ht_pos.le, htT⟩ x δ hδ_pos).trans_lt hδ2
  have hAB_int : Integrable (fun z ↦
      (sheApproxChaosKernel ρ ε w₀ n t x z -
        smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z) ^ 2 +
      (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
        smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2) ν := hA_int.add hB_int
  calc ∫ z, (sheApproxChaosKernel ρ ε w₀ n t x z - sheChaosKernel w₀ t x n z) ^ 2 ∂ν
      ≤ ∫ z, 3 * ((sheApproxChaosKernel ρ ε w₀ n t x z -
            smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z) ^ 2 +
          (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
            smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2 +
          (smoothSp δ n (sheChaosKernel w₀ t x n) z - sheChaosKernel w₀ t x n z) ^ 2) ∂ν :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          ((hAB_int.add hC_int).const_mul 3) (.of_forall hpt)
    _ = 3 * ((∫ z, (sheApproxChaosKernel ρ ε w₀ n t x z -
            smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z) ^ 2 ∂ν) +
          (∫ z, (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
            smoothSp δ n (sheChaosKernel w₀ t x n) z) ^ 2 ∂ν) +
          (∫ z, (smoothSp δ n (sheChaosKernel w₀ t x n) z -
            sheChaosKernel w₀ t x n z) ^ 2 ∂ν)) := by
        rw [integral_const_mul, integral_add hAB_int hC_int, integral_add hA_int hB_int]
    _ < 3 * (η / 9 + η / 9 + η / 9) := by linarith
    _ = η := by ring

end SmoothConvergence

end ProbabilityTheory.KpzColeHopf
