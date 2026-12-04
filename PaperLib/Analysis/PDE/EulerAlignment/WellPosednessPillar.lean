module

public import PaperLib.Analysis.PDE.EulerAlignment.Defs

import PaperLib.Analysis.PDE.EulerAlignment.Characteristics
import PaperLib.Analysis.PDE.EulerAlignment.Conservation
import PaperLib.Analysis.PDE.EulerAlignment.KernelMollification
import PaperLib.Analysis.PDE.EulerAlignment.PeriodicCompactness
import PaperLib.Analysis.PDE.EulerAlignment.RiccatiBarriers
import PaperLib.Analysis.PDE.EulerAlignment.SmoothKernelExistence
import PaperLib.Analysis.PDE.EulerAlignment.UniformHigherBounds
import PaperLib.Analysis.PDE.EulerAlignment.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Smooth Well-Posedness, BKM Continuation, and Global Existence for 1D Euler-Alignment

Unconditional proofs under standard Lean axioms of local-in-time `C^∞` `1`-periodic existence and
the Beale–Kato–Majda continuation criterion of C. Tan (*Nonlinearity* 33, 2020, Sec. 2), together
with global-in-time existence via `Uniqueness` open-cover slab gluing and base-case and
hypothesis-sharpness theorems.

## Main declarations

* `PDE.EulerAlignment.exists_local_isSmoothPeriodicAlignmentSolOn_quantitative`
* `PDE.EulerAlignment.tan_exists_local_isSmoothPeriodicAlignmentSolOn`
* `PDE.EulerAlignment.tan_bkm_continuation_isSmoothPeriodicAlignmentSolOn`
* `PDE.EulerAlignment.exists_isSmoothPeriodicAlignmentSolOn_of_hasUniformBKMBound`
* `PDE.EulerAlignment.exists_isGlobalSmoothPeriodicAlignmentSol_of_hasUniformBKMBound`
* `PDE.EulerAlignment.exists_isGlobalSmoothPeriodicEffectiveSol_of_hasUniformBKMBound`
* `PDE.EulerAlignment.not_exists_hasUniformBKMBound_of_flux_neg`
* `PDE.EulerAlignment.travelingWave_isGlobalSmoothPeriodicAlignmentSol`,
  `PDE.EulerAlignment.cosineWave_isGlobalSmoothPeriodicAlignmentSol`,
  `PDE.EulerAlignment.not_exists_globalSmoothPeriodicAlignmentSol_of_flux_neg`,
  `PDE.EulerAlignment.zeroKernel_sine_blowup_obstruction`,
  `PDE.EulerAlignment.not_exists_classicalPeriodicEffectiveSolOn_of_compatibility_ne`,
  `PDE.EulerAlignment.zeroDensity_unitFlux_incompatible`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PDE.EulerAlignment

section LocalExistenceAndBKM

private lemma tendstoUniformly_mul_of_periodic {fₙ gₙ : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_per : Periodic f 1) (hg_per : Periodic g 1)
    (hf_unif : TendstoUniformly fₙ f Filter.atTop)
    (hg_unif : TendstoUniformly gₙ g Filter.atTop) :
    TendstoUniformly (fun n x ↦ fₙ n x * gₙ n x) (fun x ↦ f x * g x) Filter.atTop := by
  obtain ⟨Mf₀, hMf₀⟩ := bddAbove_range_of_continuous_periodic hf_cont.abs (hf_per.comp abs)
  obtain ⟨Mg₀, hMg₀⟩ := bddAbove_range_of_continuous_periodic hg_cont.abs (hg_per.comp abs)
  let Mf : ℝ := max Mf₀ 0
  let Mg : ℝ := max Mg₀ 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hf_le : ∀ x : ℝ, |f x| ≤ Mf := fun x ↦ (hMf₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  have hg_le : ∀ x : ℝ, |g x| ≤ Mg := fun x ↦ (hMg₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  rw [Metric.tendstoUniformly_iff] at hf_unif hg_unif ⊢
  intro ε hε
  have hδ₁ : 0 < ε / (2 * (Mg + 1)) := by positivity
  have hδ₂ : 0 < min 1 (ε / (2 * (Mf + 1))) := lt_min zero_lt_one (by positivity)
  filter_upwards [hf_unif _ hδ₁, hg_unif _ hδ₂] with n hf_n hg_n x
  have hfx : |f x - fₙ n x| < ε / (2 * (Mg + 1)) := by simpa [Real.dist_eq] using hf_n x
  have hgx_min : |g x - gₙ n x| < min 1 (ε / (2 * (Mf + 1))) := by
    simpa [Real.dist_eq] using hg_n x
  have hgx1 : |g x - gₙ n x| < 1 := lt_of_lt_of_le hgx_min (min_le_left _ _)
  have hgx2 : |g x - gₙ n x| < ε / (2 * (Mf + 1)) := lt_of_lt_of_le hgx_min (min_le_right _ _)
  have hgn_le : |gₙ n x| ≤ Mg + 1 := by
    have h1 : |gₙ n x| - |g x| ≤ |gₙ n x - g x| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h1
    linarith [hg_le x]
  rw [Real.dist_eq, show f x * g x - fₙ n x * gₙ n x =
    (f x - fₙ n x) * gₙ n x + f x * (g x - gₙ n x) by ring]
  have h1 : |(f x - fₙ n x) * gₙ n x| < ε / 2 := by
    rw [abs_mul]
    calc
      |f x - fₙ n x| * |gₙ n x| ≤ |f x - fₙ n x| * (Mg + 1) :=
        mul_le_mul_of_nonneg_left hgn_le (abs_nonneg _)
      _ < (ε / (2 * (Mg + 1))) * (Mg + 1) :=
        mul_lt_mul_of_pos_right hfx (by positivity)
      _ = ε / 2 := by field_simp [show Mg + 1 ≠ 0 by positivity]
  have h2 : |f x * (g x - gₙ n x)| < ε / 2 := by
    rw [abs_mul]
    calc
      |f x| * |g x - gₙ n x| ≤ (Mf + 1) * |g x - gₙ n x| :=
        mul_le_mul_of_nonneg_right (by linarith [hf_le x]) (abs_nonneg _)
      _ < (Mf + 1) * (ε / (2 * (Mf + 1))) :=
        mul_lt_mul_of_pos_left hgx2 (by positivity)
      _ = ε / 2 := by field_simp [show Mf + 1 ≠ 0 by positivity]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma integral_circle_eq_intervalIntegral_local (f : UnitAddCircle → ℝ) :
    (∫ z : UnitAddCircle, f z) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (x : UnitAddCircle) := by
  rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2) f,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]

private lemma abs_torusConv_le_of_nonneg {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ) {f : ℝ → ℝ}
    {C : ℝ} (hf_le : ∀ x : ℝ, |f x| ≤ C) (x : ℝ) :
    |torusConv ψ f x| ≤ (∫ z : UnitAddCircle, ψ z) * C := by
  rw [torusConv_apply]
  have hψ_ii : IntervalIntegrable (fun y : ℝ ↦ |ψ (y : UnitAddCircle)|) volume (-1 / 2) (1 / 2)
    := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hint := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable
      hψ_int.abs
    rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hint
  have hle : ‖∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψ (y : UnitAddCircle) * f (x - y)‖ ≤
      ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |ψ (y : UnitAddCircle)| * C := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ (hψ_ii.mul_const C)
    exact Filter.Eventually.of_forall fun y _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf_le (x - y)) (abs_nonneg _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const,
    ← integral_circle_eq_intervalIntegral_local (fun z ↦ |ψ z|),
    integral_congr_ae (hψ_nn.mono fun z hz ↦ abs_of_nonneg hz)] at hle
  exact hle

private lemma continuousOn_ciSup_abs_of_periodic {F : ℝ × ℝ → ℝ} {t : ℝ}
    (hF_cont : Continuous F) (hF_per : ∀ s : ℝ, Periodic (fun x ↦ F (s, x)) 1) :
    ContinuousOn (fun s ↦ ⨆ x : ℝ, |F (s, x)|) (Icc 0 t) := by
  have hcomp : IsCompact (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn F (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) 1) :=
    hcomp.uniformContinuousOn_of_continuous hF_cont.continuousOn
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  have hstep : ∀ s₁ ∈ Icc (0 : ℝ) t, ∀ s₂ ∈ Icc (0 : ℝ) t, dist s₁ s₂ < δ →
      (⨆ x : ℝ, |F (s₁, x)|) ≤ (⨆ x : ℝ, |F (s₂, x)|) + ε / 2 := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hbdd₂ : BddAbove (range fun x : ℝ ↦ |F (s₂, x)|) :=
      bddAbove_range_of_continuous_periodic
        (hF_cont.comp (continuous_const.prodMk continuous_id)).abs ((hF_per s₂).comp abs)
    refine ciSup_le fun x ↦ ?_
    let y : ℝ := x - (Int.floor x : ℝ)
    have hy : y ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x), by have hlt := Int.lt_floor_add_one x; linarith⟩
    have hF1 : F (s₁, x) = F (s₁, y) := by
      simpa [y, mul_one] using ((hF_per s₁).sub_int_mul_eq (Int.floor x) (x := x)).symm
    have hF2 : F (s₂, x) = F (s₂, y) := by
      simpa [y, mul_one] using ((hF_per s₂).sub_int_mul_eq (Int.floor x) (x := x)).symm
    have hd_prod : dist (s₁, y) (s₂, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact h12
    have hdiff : |F (s₁, y) - F (s₂, y)| < ε / 2 := by
      simpa [Real.dist_eq] using hδ (s₁, y) ⟨hs₁, hy⟩ (s₂, y) ⟨hs₂, hy⟩ hd_prod
    have habs : |F (s₁, y)| - |F (s₂, y)| ≤ |F (s₁, y) - F (s₂, y)| :=
      abs_sub_abs_le_abs_sub _ _
    have hle₂ : |F (s₂, x)| ≤ ⨆ w : ℝ, |F (s₂, w)| := le_ciSup hbdd₂ x
    rw [hF1]; rw [hF2] at hle₂; linarith
  have h1 := hstep s hs s₀ hs₀ hdist
  have h2 := hstep s₀ hs₀ s hs (by rwa [dist_comm])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Quantitative local smooth `1`-periodic existence for 1D Euler-alignment: for `ψ ∈ L¹` on
`UnitAddCircle` with `0 ≤ᵐ[volume] ψ` and smooth `1`-periodic initial data `(ρ₀, u₀)` satisfying
`0 ≤ ρ₀ ≤ R` and `|deriv u₀| ≤ U`, there exists a smooth `1`-periodic solution `(ρ, u)` on
`[0, T₀] × ℝ` with explicit lifespan
`T₀ = 1 / (4 * (U + 5 * (∫ z : UnitAddCircle, ψ z) * R + 1)) / 2`. -/
theorem exists_local_isSmoothPeriodicAlignmentSolOn_quantitative
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    {R U : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hρ₀_le : ∀ x : ℝ, ρ₀ x ≤ R)
    (hu₀_deriv_le : ∀ x : ℝ, |deriv u₀ x| ≤ U) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀
        (1 / (4 * (U + 5 * (∫ z : UnitAddCircle, ψ z) * R + 1)) / 2) ρ u := by
  let Mψ : ℝ := ∫ z : UnitAddCircle, ψ z
  let T₁ : ℝ := 1 / (4 * (U + 5 * Mψ * R + 1))
  have hMψ_nn : 0 ≤ Mψ := integral_nonneg_of_ae hψ_nn
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; positivity
  obtain ⟨ψₙ, hψₙ_reg, hψₙ_int_eq, hψₙ_tend⟩ := exists_smooth_nonneg_l1_approx hψ_int hψ_nn
  let ψₙ_lift : ℕ → UnitAddCircle → ℝ := fun n ↦ (hψₙ_reg n).2.1.lift
  have hψₙ_lift_int : ∀ n, Integrable (ψₙ_lift n) (volume : Measure UnitAddCircle) := fun n ↦
    integrable_lift_of_continuous (hψₙ_reg n).1.continuous (hψₙ_reg n).2.1
  have hψₙ_l1_le : ∀ n, (∫ z : UnitAddCircle, |ψₙ_lift n z|) ≤ Mψ := fun n ↦ by
    have hnn_z : ∀ z : UnitAddCircle, 0 ≤ ψₙ_lift n z := fun z ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact (hψₙ_reg n).2.2 x
    calc
      (∫ z : UnitAddCircle, |ψₙ_lift n z|) = ∫ z : UnitAddCircle, ψₙ_lift n z :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ abs_of_nonneg (hnn_z z))
      _ = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ψₙ n x :=
        integral_lift_eq_intervalIntegral (hψₙ_reg n).2.1
      _ = Mψ := hψₙ_int_eq n
      _ ≤ Mψ := le_rfl
  have hex_n : ∀ n : ℕ, ∃ ρ u : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
      (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
      (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
        deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
          torusAlignForce (ψₙ_lift n) (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, 0 ≤ ρ (t, x) ∧ ρ (t, x) ≤ 2 * R) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        |torusEffectiveFlux (ψₙ_lift n) (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x| ≤
          2 * (U + Mψ * R)) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        |u (t, x)| ≤ (⨆ y : ℝ, |u₀ y|) * Real.exp (4 * Mψ * R * T₁)) := fun n ↦ by
    have h := exists_smooth_sol_smooth_kernel (hψₙ_reg n).1 (hψₙ_reg n).2.1 (hψₙ_reg n).2.2
      hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hR hU hρ₀_le hu₀_deriv_le
    dsimp only at h
    rwa [hψₙ_int_eq n] at h
  let ρₙ : ℕ → ℝ × ℝ → ℝ := fun n ↦ (hex_n n).choose
  let uₙ : ℕ → ℝ × ℝ → ℝ := fun n ↦ (hex_n n).choose_spec.choose
  have hspec : ∀ n : ℕ,
      ContDiff ℝ ∞ (ρₙ n) ∧ ContDiff ℝ ∞ (uₙ n) ∧
      (∀ t : ℝ, Periodic (fun x ↦ ρₙ n (t, x)) 1 ∧ Periodic (fun x ↦ uₙ n (t, x)) 1) ∧
      (∀ x : ℝ, ρₙ n (0, x) = ρ₀ x ∧ uₙ n (0, x) = u₀ x) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        deriv (fun τ ↦ ρₙ n (τ, x)) t + deriv (fun y ↦ ρₙ n (t, y) * uₙ n (t, y)) x = 0 ∧
        deriv (fun τ ↦ uₙ n (τ, x)) t + uₙ n (t, x) * deriv (fun y ↦ uₙ n (t, y)) x =
          torusAlignForce (ψₙ_lift n) (fun y ↦ ρₙ n (t, y)) (fun y ↦ uₙ n (t, y)) x) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ, 0 ≤ ρₙ n (t, x) ∧ ρₙ n (t, x) ≤ 2 * R) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        |torusEffectiveFlux (ψₙ_lift n) (fun y ↦ ρₙ n (t, y)) (fun y ↦ uₙ n (t, y)) x| ≤
          2 * (U + Mψ * R)) ∧
      (∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
        |uₙ n (t, x)| ≤ (⨆ y : ℝ, |u₀ y|) * Real.exp (4 * Mψ * R * T₁)) :=
    fun n ↦ (hex_n n).choose_spec.choose_spec
  have hU₀_nn : 0 ≤ (⨆ y : ℝ, |u₀ y|) * Real.exp (4 * Mψ * R * T₁) := by
    have hbdd := bddAbove_range_of_continuous_periodic hu₀_smooth.continuous.abs (hu₀_per.comp abs)
    have hsup_nn : 0 ≤ ⨆ y : ℝ, |u₀ y| := le_ciSup_of_le hbdd (0 : ℝ) (abs_nonneg (u₀ 0))
    positivity
  have hiter_bd : ∀ N : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc (-T₁) T₁, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ N (ρₙ n) (t, x)‖ ≤ C ∧ ‖iteratedFDeriv ℝ N (uₙ n) (t, x)‖ ≤ C := by
    intro N
    obtain ⟨C, _, hC⟩ := exists_uniform_iteratedFDeriv_bound hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per
      hMψ_nn (by positivity : 0 ≤ 2 * R) (by positivity : 0 ≤ 2 * (U + Mψ * R)) hU₀_nn hT₁_pos N
    refine ⟨C, fun n t ht x ↦ hC (hψₙ_lift_int n) (hψₙ_l1_le n) (hspec n).1 (hspec n).2.1
      (hspec n).2.2.1 (hspec n).2.2.2.1 (hspec n).2.2.2.2.1
      (fun s hs y ↦ by
        rw [abs_of_nonneg ((hspec n).2.2.2.2.2.1 s hs y).1]
        exact ((hspec n).2.2.2.2.2.1 s hs y).2)
      (hspec n).2.2.2.2.2.2.1 (hspec n).2.2.2.2.2.2.2 t ht x⟩
  obtain ⟨φ, ρ_loc, u_loc, hφ_mono, ⟨hρ_loc_sm, hu_loc_sm⟩, hper_loc_icc, ⟨hρ_unif, hu_unif⟩,
      hiter_tend⟩ :=
    PaperLib.Analysis.Calculus.exists_subseq_tendsto_smooth_periodic_prod
      (show -T₁ < T₁ by linarith) zero_lt_one
      (fun n ↦ (hspec n).1) (fun n ↦ (hspec n).2.1) (fun n ↦ (hspec n).2.2.1)
      (fun N ↦ by
        obtain ⟨C, hC⟩ := hiter_bd N
        exact ⟨C, fun n t ht x ↦ (hC n t ht x).1⟩)
      (fun N ↦ by
        obtain ⟨C, hC⟩ := hiter_bd N
        exact ⟨C, fun n t ht x ↦ (hC n t ht x).2⟩)
  have hper_loc : ∀ t ∈ Ioo (-T₁) T₁,
      Periodic (fun x ↦ ρ_loc (t, x)) 1 ∧ Periodic (fun x ↦ u_loc (t, x)) 1 :=
    fun t ht ↦ hper_loc_icc t (Ioo_subset_Icc_self ht)
  have hderiv_tend : ∀ t ∈ Ioo (-T₁) T₁, ∀ x : ℝ,
      Filter.Tendsto (fun r ↦ deriv (fun τ ↦ ρₙ (φ r) (τ, x)) t) Filter.atTop
        (𝓝 (deriv (fun τ ↦ ρ_loc (τ, x)) t)) ∧
      Filter.Tendsto (fun r ↦ deriv (fun y ↦ ρₙ (φ r) (t, y)) x) Filter.atTop
        (𝓝 (deriv (fun y ↦ ρ_loc (t, y)) x)) ∧
      Filter.Tendsto (fun r ↦ deriv (fun τ ↦ uₙ (φ r) (τ, x)) t) Filter.atTop
        (𝓝 (deriv (fun τ ↦ u_loc (τ, x)) t)) ∧
      Filter.Tendsto (fun r ↦ deriv (fun y ↦ uₙ (φ r) (t, y)) x) Filter.atTop
        (𝓝 (deriv (fun y ↦ u_loc (t, y)) x)) := by
    have hU_open : IsOpen (Ioo (-T₁) T₁ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    intro t ht x
    have hρd := PaperLib.Analysis.Calculus.tendsto_partialDeriv_of_iteratedFDeriv hU_open
      (fun r ↦ ((hspec (φ r)).1.differentiable (by simp)).differentiableOn)
      (hρ_loc_sm.differentiableOn (by simp)) (hiter_tend 1).1 ⟨ht, mem_univ x⟩
    have hud := PaperLib.Analysis.Calculus.tendsto_partialDeriv_of_iteratedFDeriv hU_open
      (fun r ↦ ((hspec (φ r)).2.1.differentiable (by simp)).differentiableOn)
      (hu_loc_sm.differentiableOn (by simp)) (hiter_tend 1).2 ⟨ht, mem_univ x⟩
    exact ⟨hρd.1, hρd.2, hud.1, hud.2⟩
  have hinit_loc : ∀ x : ℝ, ρ_loc (0, x) = ρ₀ x ∧ u_loc (0, x) = u₀ x := fun x ↦ by
    have h0 : ((0 : ℝ), x) ∈ Icc (-T₁) T₁ ×ˢ (univ : Set ℝ) :=
      ⟨⟨by linarith, by linarith⟩, mem_univ x⟩
    have hρt := hρ_unif.tendsto_at h0
    have hut := hu_unif.tendsto_at h0
    have hρc : Filter.Tendsto (fun r ↦ ρₙ (φ r) (0, x)) Filter.atTop (𝓝 (ρ₀ x)) := by
      simp_rw [fun r ↦ ((hspec (φ r)).2.2.2.1 x).1]; exact tendsto_const_nhds
    have huc : Filter.Tendsto (fun r ↦ uₙ (φ r) (0, x)) Filter.atTop (𝓝 (u₀ x)) := by
      simp_rw [fun r ↦ ((hspec (φ r)).2.2.2.1 x).2]; exact tendsto_const_nhds
    exact ⟨tendsto_nhds_unique hρt hρc, tendsto_nhds_unique hut huc⟩
  have hpde_loc : ∀ t ∈ Ioo (-T₁) T₁, ∀ x : ℝ,
      deriv (fun τ ↦ ρ_loc (τ, x)) t + deriv (fun y ↦ ρ_loc (t, y) * u_loc (t, y)) x = 0 ∧
      deriv (fun τ ↦ u_loc (τ, x)) t + u_loc (t, x) * deriv (fun y ↦ u_loc (t, y)) x =
        torusAlignForce ψ (fun y ↦ ρ_loc (t, y)) (fun y ↦ u_loc (t, y)) x := by
    intro t ht x
    have ht_icc : t ∈ Icc (-T₁) T₁ := Ioo_subset_Icc_self ht
    have hρ_t_cont : Continuous (fun y ↦ ρ_loc (t, y)) :=
      hρ_loc_sm.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨ht, mem_univ y⟩
    have hu_t_cont : Continuous (fun y ↦ u_loc (t, y)) :=
      hu_loc_sm.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨ht, mem_univ y⟩
    have hρ_t_diff : Differentiable ℝ (fun y ↦ ρ_loc (t, y)) := by
      have hcd : ContDiff ℝ ∞ (fun y ↦ ρ_loc (t, y)) :=
        contDiffOn_univ.mp (hρ_loc_sm.comp (contDiffOn_const.prodMk contDiffOn_id)
          fun y _ ↦ ⟨ht, mem_univ y⟩)
      exact hcd.differentiable (by simp)
    have hu_t_diff : Differentiable ℝ (fun y ↦ u_loc (t, y)) := by
      have hcd : ContDiff ℝ ∞ (fun y ↦ u_loc (t, y)) :=
        contDiffOn_univ.mp (hu_loc_sm.comp (contDiffOn_const.prodMk contDiffOn_id)
          fun y _ ↦ ⟨ht, mem_univ y⟩)
      exact hcd.differentiable (by simp)
    have hρ_slice_unif : TendstoUniformly (fun r y ↦ ρₙ (φ r) (t, y))
        (fun y ↦ ρ_loc (t, y)) Filter.atTop := by
      rw [Metric.tendstoUniformlyOn_iff] at hρ_unif
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [hρ_unif ε hε] with r hr y
      exact hr (t, y) ⟨ht_icc, mem_univ y⟩
    have hu_slice_unif : TendstoUniformly (fun r y ↦ uₙ (φ r) (t, y))
        (fun y ↦ u_loc (t, y)) Filter.atTop := by
      rw [Metric.tendstoUniformlyOn_iff] at hu_unif
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [hu_unif ε hε] with r hr y
      exact hr (t, y) ⟨ht_icc, mem_univ y⟩
    have ht_mem : (t, x) ∈ Icc (-T₁) T₁ ×ˢ (univ : Set ℝ) := ⟨ht_icc, mem_univ x⟩
    have hρ_pt := hρ_unif.tendsto_at ht_mem
    have hu_pt := hu_unif.tendsto_at ht_mem
    have hd := hderiv_tend t ht x
    constructor
    · have hprod_n : ∀ r, deriv (fun y ↦ ρₙ (φ r) (t, y) * uₙ (φ r) (t, y)) x =
          deriv (fun y ↦ ρₙ (φ r) (t, y)) x * uₙ (φ r) (t, x) +
            ρₙ (φ r) (t, x) * deriv (fun y ↦ uₙ (φ r) (t, y)) x := fun r ↦ by
        have h1 : DifferentiableAt ℝ (fun y ↦ ρₙ (φ r) (t, y)) x :=
          ((hspec (φ r)).1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
        have h2 : DifferentiableAt ℝ (fun y ↦ uₙ (φ r) (t, y)) x :=
          ((hspec (φ r)).2.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
        exact deriv_fun_mul h1 h2
      have hprod_lim : deriv (fun y ↦ ρ_loc (t, y) * u_loc (t, y)) x =
          deriv (fun y ↦ ρ_loc (t, y)) x * u_loc (t, x) +
            ρ_loc (t, x) * deriv (fun y ↦ u_loc (t, y)) x :=
        deriv_fun_mul (hρ_t_diff x) (hu_t_diff x)
      have hlhs_tend : Filter.Tendsto
          (fun r ↦ deriv (fun τ ↦ ρₙ (φ r) (τ, x)) t +
            deriv (fun y ↦ ρₙ (φ r) (t, y) * uₙ (φ r) (t, y)) x)
          Filter.atTop
          (𝓝 (deriv (fun τ ↦ ρ_loc (τ, x)) t + deriv (fun y ↦ ρ_loc (t, y) * u_loc (t, y)) x)) := by
        simp_rw [hprod_n, hprod_lim]
        exact hd.1.add ((hd.2.1.mul hu_pt).add (hρ_pt.mul hd.2.2.2))
      have hlhs_zero : Filter.Tendsto
          (fun r ↦ deriv (fun τ ↦ ρₙ (φ r) (τ, x)) t +
            deriv (fun y ↦ ρₙ (φ r) (t, y) * uₙ (φ r) (t, y)) x)
          Filter.atTop (𝓝 0) := by
        simp_rw [fun r ↦ ((hspec (φ r)).2.2.2.2.1 t ht_icc x).1]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hlhs_tend hlhs_zero
    · have hlhs_tend : Filter.Tendsto
          (fun r ↦ deriv (fun τ ↦ uₙ (φ r) (τ, x)) t +
            uₙ (φ r) (t, x) * deriv (fun y ↦ uₙ (φ r) (t, y)) x)
          Filter.atTop
          (𝓝 (deriv (fun τ ↦ u_loc (τ, x)) t +
            u_loc (t, x) * deriv (fun y ↦ u_loc (t, y)) x)) :=
        hd.2.2.1.add (hu_pt.mul hd.2.2.2)
      have hψ_sub_tend : Filter.Tendsto
          (fun r ↦ ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            |ψₙ_lift (φ r) (y : UnitAddCircle) - ψ (y : UnitAddCircle)|)
          Filter.atTop (𝓝 0) := hψₙ_tend.comp hφ_mono.tendsto_atTop
      have hconv_ρ : Filter.Tendsto
          (fun r ↦ torusConv (ψₙ_lift (φ r)) (fun y ↦ ρₙ (φ r) (t, y)) x)
          Filter.atTop (𝓝 (torusConv ψ (fun y ↦ ρ_loc (t, y)) x)) :=
        tendsto_torusConv_of_l1_and_uniform hψ_int (fun r ↦ hψₙ_lift_int (φ r)) hψ_sub_tend
          (fun r ↦ (hspec (φ r)).1.continuous.comp (continuous_const.prodMk continuous_id))
          (fun r ↦ ((hspec (φ r)).2.2.1 t).1) hρ_t_cont (hper_loc t ht).1 hρ_slice_unif x
      have hconv_ρu : Filter.Tendsto
          (fun r ↦ torusConv (ψₙ_lift (φ r)) (fun y ↦ ρₙ (φ r) (t, y) * uₙ (φ r) (t, y)) x)
          Filter.atTop (𝓝 (torusConv ψ (fun y ↦ ρ_loc (t, y) * u_loc (t, y)) x)) :=
        tendsto_torusConv_of_l1_and_uniform hψ_int (fun r ↦ hψₙ_lift_int (φ r)) hψ_sub_tend
          (fun r ↦ ((hspec (φ r)).1.continuous.comp (continuous_const.prodMk continuous_id)).mul
            ((hspec (φ r)).2.1.continuous.comp (continuous_const.prodMk continuous_id)))
          (fun r ↦ ((hspec (φ r)).2.2.1 t).1.mul ((hspec (φ r)).2.2.1 t).2)
          (hρ_t_cont.mul hu_t_cont) ((hper_loc t ht).1.mul (hper_loc t ht).2)
          (tendstoUniformly_mul_of_periodic hρ_t_cont hu_t_cont (hper_loc t ht).1 (hper_loc t ht).2
            hρ_slice_unif hu_slice_unif) x
      have hrhs_tend : Filter.Tendsto
          (fun r ↦ torusAlignForce (ψₙ_lift (φ r))
            (fun y ↦ ρₙ (φ r) (t, y)) (fun y ↦ uₙ (φ r) (t, y)) x)
          Filter.atTop
          (𝓝 (torusAlignForce ψ (fun y ↦ ρ_loc (t, y)) (fun y ↦ u_loc (t, y)) x)) := by
        simp_rw [torusAlignForce_apply]
        exact hconv_ρu.sub (hu_pt.mul hconv_ρ)
      have hlhs_eq_rhs : Filter.Tendsto
          (fun r ↦ deriv (fun τ ↦ uₙ (φ r) (τ, x)) t +
            uₙ (φ r) (t, x) * deriv (fun y ↦ uₙ (φ r) (t, y)) x)
          Filter.atTop
          (𝓝 (torusAlignForce ψ (fun y ↦ ρ_loc (t, y)) (fun y ↦ u_loc (t, y)) x)) := by
        simp_rw [fun r ↦ ((hspec (φ r)).2.2.2.2.1 t ht_icc x).2]
        exact hrhs_tend
      exact tendsto_nhds_unique hlhs_tend hlhs_eq_rhs
  obtain ⟨ρ, hρ_sm, hρ_per, hρ_eq⟩ := exists_smooth_periodic_time_extension
    (show 0 < T₁ / 2 by linarith) (show T₁ / 2 < T₁ by linarith) hρ_loc_sm
    (fun t ht ↦ (hper_loc t ht).1)
  obtain ⟨u, hu_sm, hu_per, hu_eq⟩ := exists_smooth_periodic_time_extension
    (show 0 < T₁ / 2 by linarith) (show T₁ / 2 < T₁ by linarith) hu_loc_sm
    (fun t ht ↦ (hper_loc t ht).2)
  let r_mid : ℝ := (T₁ / 2 + T₁) / 2
  have h0_mid : (0 : ℝ) ∈ Ioo (-r_mid) r_mid :=
    ⟨by dsimp [r_mid]; linarith, by dsimp [r_mid]; linarith⟩
  refine ⟨ρ, u, isSmoothPeriodicAlignmentSolOn_iff.mpr
    ⟨by positivity, hρ_sm, hu_sm, fun t ↦ ⟨hρ_per t, hu_per t⟩, fun x ↦ ?_, fun t ht x ↦ ?_⟩⟩
  · exact ⟨(hρ_eq 0 h0_mid x).trans (hinit_loc x).1, (hu_eq 0 h0_mid x).trans (hinit_loc x).2⟩
  · have ht_mid : t ∈ Ioo (-r_mid) r_mid :=
      ⟨by dsimp [r_mid]; linarith [ht.1], by dsimp [r_mid]; linarith [ht.2]⟩
    have ht_open : t ∈ Ioo (-T₁) T₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hρ_ev : (fun τ ↦ ρ (τ, x)) =ᶠ[𝓝 t] fun τ ↦ ρ_loc (τ, x) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mid) fun τ hτ ↦ hρ_eq τ hτ x
    have hu_ev : (fun τ ↦ u (τ, x)) =ᶠ[𝓝 t] fun τ ↦ u_loc (τ, x) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mid) fun τ hτ ↦ hu_eq τ hτ x
    have hρ_slice : (fun y ↦ ρ (t, y)) = fun y ↦ ρ_loc (t, y) := funext fun y ↦ hρ_eq t ht_mid y
    have hu_slice : (fun y ↦ u (t, y)) = fun y ↦ u_loc (t, y) := funext fun y ↦ hu_eq t ht_mid y
    rw [hρ_ev.deriv_eq, hu_ev.deriv_eq, hu_eq t ht_mid x]
    have hmul_slice : (fun y ↦ ρ (t, y) * u (t, y)) = fun y ↦ ρ_loc (t, y) * u_loc (t, y) :=
      funext fun y ↦ by rw [hρ_eq t ht_mid y, hu_eq t ht_mid y]
    rw [hmul_slice, hρ_slice, hu_slice]
    exact hpde_loc t ht_open x

/-- **Tan Local Smooth Periodic Existence** (C. Tan, *Nonlinearity* 33, 1907–1924, 2020, Sec. 2):
for any Haar-integrable kernel `ψ ∈ L¹(UnitAddCircle)` with `0 ≤ᵐ[volume] ψ` and any smooth `C^∞`
`1`-periodic initial data `(ρ₀, u₀)` satisfying `0 ≤ ρ₀`, there exist `T₀ > 0` and a smooth `C^∞`
`1`-periodic Euler-alignment velocity solution `(ρ, u)` on `[0, T₀] × ℝ`. -/
theorem tan_exists_local_isSmoothPeriodicAlignmentSolOn
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) :
    ∃ T₀ > (0 : ℝ), ∃ ρ u : ℝ × ℝ → ℝ,
      IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T₀ ρ u := by
  let R : ℝ := ⨆ x : ℝ, |ρ₀ x|
  let U : ℝ := ⨆ x : ℝ, |deriv u₀ x|
  have hR_bdd : BddAbove (range fun x : ℝ ↦ |ρ₀ x|) :=
    bddAbove_range_of_continuous_periodic hρ₀_smooth.continuous.abs (hρ₀_per.comp abs)
  have hU_bdd : BddAbove (range fun x : ℝ ↦ |deriv u₀ x|) :=
    bddAbove_range_of_continuous_periodic
      ((hu₀_smooth.of_le (by simp)).continuous_deriv_one).abs
      ((periodic_deriv_of_periodic hu₀_per).comp abs)
  have hR_nn : 0 ≤ R := le_ciSup_of_le hR_bdd (0 : ℝ) (abs_nonneg (ρ₀ 0))
  have hU_nn : 0 ≤ U := le_ciSup_of_le hU_bdd (0 : ℝ) (abs_nonneg (deriv u₀ 0))
  have hMψ_nn : 0 ≤ ∫ z : UnitAddCircle, ψ z := integral_nonneg_of_ae hψ_nn
  obtain ⟨ρ, u, hsol⟩ := exists_local_isSmoothPeriodicAlignmentSolOn_quantitative
    hψ_int hψ_nn hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hR_nn hU_nn
    (fun x ↦ (le_abs_self (ρ₀ x)).trans (le_ciSup hR_bdd x))
    (fun x ↦ le_ciSup hU_bdd x)
  exact ⟨1 / (4 * (U + 5 * (∫ z : UnitAddCircle, ψ z) * R + 1)) / 2, by positivity, ρ, u, hsol⟩

private lemma bkm_apriori_slice_bounds
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    {t B : ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ t ρ u)
    (hB : (∫ τ in (0 : ℝ)..t, ((⨆ x : ℝ, |ρ (τ, x)|) +
      (⨆ x : ℝ, |torusEffectiveFlux ψ (fun y ↦ ρ (τ, y)) (fun y ↦ u (τ, y)) x|))) ≤ B)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) t) (x : ℝ) :
    let Mψ : ℝ := ∫ z : UnitAddCircle, ψ z
    let M : ℝ := (1 + Mψ) * max B 0
    let R_star : ℝ := (⨆ y : ℝ, |ρ₀ y|) * Real.exp M
    let K_star : ℝ := (⨆ y : ℝ, |torusEffectiveFlux ψ ρ₀ u₀ y|) * Real.exp M
    0 ≤ ρ (τ, x) ∧ ρ (τ, x) ≤ R_star ∧ |deriv (fun y ↦ u (τ, y)) x| ≤ K_star + Mψ * R_star := by
  intro Mψ M R_star K_star
  have hMψ_nn : 0 ≤ Mψ := integral_nonneg_of_ae hψ_nn
  have heff_sm := hsol.isSmoothPeriodicEffectiveSolOn hψ_int
  have heff := heff_sm.isClassicalPeriodicEffectiveSolOn
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp hsol with ⟨_, hρ_sm, _, hper, _, _⟩
  let G : ℝ × ℝ → ℝ := fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2
  have hG_sm : ContDiff ℝ ∞ G := (isSmoothPeriodicEffectiveSolOn_iff.mp heff_sm).2.2.2.1
  have hG_per : ∀ s : ℝ, Periodic (fun y ↦ G (s, y)) 1 :=
    fun s ↦ (isSmoothPeriodicEffectiveSolOn_iff.mp heff_sm).2.2.2.2.1 s |>.2.2
  have hρ₀_bdd : BddAbove (range fun y : ℝ ↦ |ρ₀ y|) :=
    bddAbove_range_of_continuous_periodic hρ₀_smooth.continuous.abs (hρ₀_per.comp abs)
  have hG₀_cont : Continuous (torusEffectiveFlux ψ ρ₀ u₀) := by
    have heq : torusEffectiveFlux ψ ρ₀ u₀ = fun y ↦ deriv u₀ y + torusConv ψ ρ₀ y :=
      funext fun y ↦ torusEffectiveFlux_apply ψ ρ₀ u₀ y
    rw [heq]
    exact ((hu₀_smooth.of_le (by simp)).continuous_deriv_one).add
      (continuous_torusConv hψ_int hρ₀_smooth.continuous hρ₀_per)
  have hG₀_per : Periodic (torusEffectiveFlux ψ ρ₀ u₀) 1 := fun y ↦ by
    simp only [torusEffectiveFlux_apply, periodic_deriv_of_periodic hu₀_per y,
      periodic_torusConv ψ hρ₀_per y]
  have hG₀_bdd : BddAbove (range fun y : ℝ ↦ |torusEffectiveFlux ψ ρ₀ u₀ y|) :=
    bddAbove_range_of_continuous_periodic hG₀_cont.abs (hG₀_per.comp abs)
  have hsup_cont : ContinuousOn (fun s ↦ (⨆ y : ℝ, |ρ (s, y)|) + (⨆ y : ℝ, |G (s, y)|))
      (Icc 0 t) :=
    (continuousOn_ciSup_abs_of_periodic hρ_sm.continuous fun s ↦ (hper s).1).add
      (continuousOn_ciSup_abs_of_periodic hG_sm.continuous hG_per)
  have hsup_nn : ∀ s : ℝ, 0 ≤ (⨆ y : ℝ, |ρ (s, y)|) + (⨆ y : ℝ, |G (s, y)|) := fun s ↦ by
    have h1 := bddAbove_range_of_continuous_periodic
      (hρ_sm.continuous.comp (continuous_const.prodMk continuous_id)).abs ((hper s).1.comp abs)
    have h2 := bddAbove_range_of_continuous_periodic
      (hG_sm.continuous.comp (continuous_const.prodMk continuous_id)).abs ((hG_per s).comp abs)
    exact add_nonneg (le_ciSup_of_le h1 (0 : ℝ) (abs_nonneg _))
      (le_ciSup_of_le h2 (0 : ℝ) (abs_nonneg _))
  have hdu_bd : ∀ s ∈ Icc (0 : ℝ) t, ∀ y : ℝ,
      |deriv (fun z ↦ u (s, z)) y| ≤
        (1 + Mψ) * ((⨆ z : ℝ, |ρ (s, z)|) + (⨆ z : ℝ, |G (s, z)|)) := by
    intro s _ y
    have hρs_cont : Continuous (fun z ↦ ρ (s, z)) :=
      hρ_sm.continuous.comp (continuous_const.prodMk continuous_id)
    have hρs_bdd : BddAbove (range fun z : ℝ ↦ |ρ (s, z)|) :=
      bddAbove_range_of_continuous_periodic hρs_cont.abs ((hper s).1.comp abs)
    have hGs_bdd : BddAbove (range fun z : ℝ ↦ |G (s, z)|) :=
      bddAbove_range_of_continuous_periodic
        (hG_sm.continuous.comp (continuous_const.prodMk continuous_id)).abs ((hG_per s).comp abs)
    have hρs_sup_nn : 0 ≤ ⨆ z : ℝ, |ρ (s, z)| := le_ciSup_of_le hρs_bdd (0 : ℝ) (abs_nonneg _)
    have hGs_sup_nn : 0 ≤ ⨆ z : ℝ, |G (s, z)| := le_ciSup_of_le hGs_bdd (0 : ℝ) (abs_nonneg _)
    have hconv_le : |torusConv ψ (fun z ↦ ρ (s, z)) y| ≤ Mψ * (⨆ z : ℝ, |ρ (s, z)|) :=
      abs_torusConv_le_of_nonneg hψ_int hψ_nn (fun z ↦ le_ciSup hρs_bdd z) y
    have hdu_eq : deriv (fun z ↦ u (s, z)) y = G (s, y) - torusConv ψ (fun z ↦ ρ (s, z)) y := by
      dsimp only [G]; rw [torusEffectiveFlux_apply]; ring
    have hG_le : |G (s, y)| ≤ ⨆ z : ℝ, |G (s, z)| := le_ciSup hGs_bdd y
    have htri : |deriv (fun z ↦ u (s, z)) y| ≤ |G (s, y)| + |torusConv ψ (fun z ↦ ρ (s, z)) y| := by
      rw [hdu_eq]; exact abs_sub _ _
    nlinarith
  have hchar_bound : ∀ y : ℝ, 0 ≤ ρ (τ, y) ∧ ρ (τ, y) ≤ R_star ∧ |G (τ, y)| ≤ K_star := by
    intro y
    obtain ⟨x₀, hx₀⟩ := (bijective_alignCharFlow_of_periodic heff hτ).2 y
    dsimp only at hx₀
    have hI_le : |∫ s in (0 : ℝ)..τ, deriv (fun z ↦ u (s, z)) (alignCharFlow u t x₀ s)| ≤ M := by
      have hint_τ : IntervalIntegrable
          (fun s ↦ (1 + Mψ) * ((⨆ z : ℝ, |ρ (s, z)|) + (⨆ z : ℝ, |G (s, z)|))) volume 0 τ :=
        (continuousOn_const.mul
          (hsup_cont.mono (Icc_subset_Icc_right hτ.2))).intervalIntegrable_of_Icc hτ.1
      calc
        |∫ s in (0 : ℝ)..τ, deriv (fun z ↦ u (s, z)) (alignCharFlow u t x₀ s)|
            = ‖∫ s in (0 : ℝ)..τ, deriv (fun z ↦ u (s, z)) (alignCharFlow u t x₀ s)‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in (0 : ℝ)..τ, (1 + Mψ) * ((⨆ z : ℝ, |ρ (s, z)|) + (⨆ z : ℝ, |G (s, z)|)) := by
              refine intervalIntegral.norm_integral_le_of_norm_le hτ.1 ?_ hint_τ
              exact Filter.Eventually.of_forall fun s hs ↦ by
                rw [Real.norm_eq_abs]
                exact hdu_bd s ⟨hs.1.le, hs.2.trans hτ.2⟩ (alignCharFlow u t x₀ s)
        _ ≤ ∫ s in (0 : ℝ)..t, (1 + Mψ) * ((⨆ z : ℝ, |ρ (s, z)|) + (⨆ z : ℝ, |G (s, z)|)) := by
              have hsub : IntervalIntegrable
                  (fun s ↦ (1 + Mψ) * ((⨆ z : ℝ, |ρ (s, z)|) + (⨆ z : ℝ, |G (s, z)|)))
                  volume τ t :=
                (continuousOn_const.mul
                  (hsup_cont.mono (Icc_subset_Icc_left hτ.1))).intervalIntegrable_of_Icc hτ.2
              rw [← intervalIntegral.integral_add_adjacent_intervals hint_τ hsub]
              have htail : 0 ≤ ∫ s in τ..t,
                  (1 + Mψ) * ((⨆ z : ℝ, |ρ (s, z)|) + (⨆ z : ℝ, |G (s, z)|)) :=
                intervalIntegral.integral_nonneg hτ.2 fun s _ ↦
                  mul_nonneg (by linarith) (hsup_nn s)
              linarith
        _ = (1 + Mψ) * ∫ s in (0 : ℝ)..t, ((⨆ z : ℝ, |ρ (s, z)|) + (⨆ z : ℝ, |G (s, z)|)) :=
              intervalIntegral.integral_const_mul _ _
        _ ≤ (1 + Mψ) * B := mul_le_mul_of_nonneg_left hB (by linarith)
        _ ≤ (1 + Mψ) * max B 0 := mul_le_mul_of_nonneg_left (le_max_left B 0) (by linarith)
    have hexp_le : Real.exp (-∫ s in (0 : ℝ)..τ,
        deriv (fun z ↦ u (s, z)) (alignCharFlow u t x₀ s)) ≤ Real.exp M :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans hI_le)
    have hρ_eq := density_along_alignCharFlow_eq_mul_exp_periodic heff x₀ hτ
    have hG_eq := flux_along_alignCharFlow_eq_mul_exp_periodic heff x₀ hτ
    dsimp only at hG_eq
    rw [hx₀] at hρ_eq hG_eq
    refine ⟨density_nonneg_of_isClassicalPeriodicEffectiveSolOn heff hρ₀_nn τ hτ y, ?_, ?_⟩
    · rw [hρ_eq]
      exact mul_le_mul ((le_abs_self _).trans (le_ciSup hρ₀_bdd x₀)) hexp_le
        (Real.exp_pos _).le (le_ciSup_of_le hρ₀_bdd (0 : ℝ) (abs_nonneg _))
    · change |torusEffectiveFlux ψ (fun z ↦ ρ (τ, z)) (fun z ↦ u (τ, z)) y| ≤ K_star
      rw [hG_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (le_ciSup hG₀_bdd x₀) hexp_le
        (Real.exp_pos _).le (le_ciSup_of_le hG₀_bdd (0 : ℝ) (abs_nonneg _))
  have hconv_τ : |torusConv ψ (fun y ↦ ρ (τ, y)) x| ≤ Mψ * R_star :=
    abs_torusConv_le_of_nonneg hψ_int hψ_nn
      (fun y ↦ by rw [abs_of_nonneg (hchar_bound y).1]; exact (hchar_bound y).2.1) x
  have hdu_eq : deriv (fun y ↦ u (τ, y)) x = G (τ, x) - torusConv ψ (fun y ↦ ρ (τ, y)) x := by
    dsimp only [G]; rw [torusEffectiveFlux_apply]; ring
  refine ⟨(hchar_bound x).1, (hchar_bound x).2.1, ?_⟩
  rw [hdu_eq]
  exact (abs_sub _ _).trans (add_le_add (hchar_bound x).2.2 hconv_τ)

/-- **Tan Beale–Kato–Majda Continuation Criterion** (C. Tan, *Nonlinearity* 33, 1907–1924, 2020,
Sec. 2): for `ψ ∈ L¹(UnitAddCircle)` (`0 ≤ᵐ[volume] ψ`), smooth `1`-periodic `(ρ₀, u₀)`
(`0 ≤ ρ₀`), and `T > 0`, if smooth solutions exist on `[0, t]` for every `t ∈ (0, T)` and all such
solutions obey the uniform spacetime integral bound `∫_0^t (‖ρ(τ)‖_∞ + ‖G(τ)‖_∞) dτ ≤ B`, then the
solution extends to `[0, T + δ]` for some `δ > 0`. -/
theorem tan_bkm_continuation_isSmoothPeriodicAlignmentSolOn
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    {T B : ℝ} (hT : 0 < T)
    (hloc : ∀ t ∈ Ioo (0 : ℝ) T, ∃ ρ u : ℝ × ℝ → ℝ,
      IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ t ρ u)
    (hBKM : ∀ t ∈ Ioo (0 : ℝ) T, ∀ ρ u : ℝ × ℝ → ℝ,
      IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ t ρ u →
        (∫ τ in (0 : ℝ)..t, ((⨆ x : ℝ, |ρ (τ, x)|) +
          (⨆ x : ℝ, |torusEffectiveFlux ψ (fun y ↦ ρ (τ, y)) (fun y ↦ u (τ, y)) x|))) ≤ B) :
    ∃ δ > (0 : ℝ), ∃ ρ u : ℝ × ℝ → ℝ,
      IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ (T + δ) ρ u := by
  let Mψ : ℝ := ∫ z : UnitAddCircle, ψ z
  let M : ℝ := (1 + Mψ) * max B 0
  let R_star : ℝ := (⨆ y : ℝ, |ρ₀ y|) * Real.exp M
  let K_star : ℝ := (⨆ y : ℝ, |torusEffectiveFlux ψ ρ₀ u₀ y|) * Real.exp M
  let U_star : ℝ := K_star + Mψ * R_star
  have hMψ_nn : 0 ≤ Mψ := integral_nonneg_of_ae hψ_nn
  have hρ₀_bdd : BddAbove (range fun y : ℝ ↦ |ρ₀ y|) :=
    bddAbove_range_of_continuous_periodic hρ₀_smooth.continuous.abs (hρ₀_per.comp abs)
  have hG₀_cont : Continuous (torusEffectiveFlux ψ ρ₀ u₀) := by
    have heq : torusEffectiveFlux ψ ρ₀ u₀ = fun y ↦ deriv u₀ y + torusConv ψ ρ₀ y :=
      funext fun y ↦ torusEffectiveFlux_apply ψ ρ₀ u₀ y
    rw [heq]
    exact ((hu₀_smooth.of_le (by simp)).continuous_deriv_one).add
      (continuous_torusConv hψ_int hρ₀_smooth.continuous hρ₀_per)
  have hG₀_per : Periodic (torusEffectiveFlux ψ ρ₀ u₀) 1 := fun y ↦ by
    simp only [torusEffectiveFlux_apply, periodic_deriv_of_periodic hu₀_per y,
      periodic_torusConv ψ hρ₀_per y]
  have hG₀_bdd : BddAbove (range fun y : ℝ ↦ |torusEffectiveFlux ψ ρ₀ u₀ y|) :=
    bddAbove_range_of_continuous_periodic hG₀_cont.abs (hG₀_per.comp abs)
  have hR_star_nn : 0 ≤ R_star :=
    mul_nonneg (le_ciSup_of_le hρ₀_bdd (0 : ℝ) (abs_nonneg _)) (Real.exp_pos _).le
  have hK_star_nn : 0 ≤ K_star :=
    mul_nonneg (le_ciSup_of_le hG₀_bdd (0 : ℝ) (abs_nonneg _)) (Real.exp_pos _).le
  have hU_star_nn : 0 ≤ U_star := by dsimp only [U_star]; positivity
  let T_loc : ℝ := 1 / (4 * (U_star + 5 * Mψ * R_star + 1)) / 2
  have hT_loc_pos : 0 < T_loc := by dsimp only [T_loc]; positivity
  let t_star : ℝ := max (T / 2) (T - T_loc / 2)
  have ht_star_pos : 0 < t_star := lt_of_lt_of_le (half_pos hT) (le_max_left _ _)
  have ht_star_lt : t_star < T := max_lt (half_lt_self hT) (by linarith)
  let t₁ : ℝ := (t_star + T) / 2
  have ht_star_lt_t₁ : t_star < t₁ := by dsimp only [t₁]; linarith
  have ht₁_mem : t₁ ∈ Ioo (0 : ℝ) T := ⟨by linarith, by dsimp only [t₁]; linarith⟩
  obtain ⟨ρ₁, u₁, hsol₁⟩ := hloc t₁ ht₁_mem
  have hB₁ := hBKM t₁ ht₁_mem ρ₁ u₁ hsol₁
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp hsol₁ with
    ⟨ht₁_pos, hρ₁_sm, hu₁_sm, hper₁, hinit₁, hpde₁⟩
  let ρ_star : ℝ → ℝ := fun x ↦ ρ₁ (t_star, x)
  let u_star : ℝ → ℝ := fun x ↦ u₁ (t_star, x)
  have hρ_star_sm : ContDiff ℝ ∞ ρ_star := hρ₁_sm.comp (contDiff_const.prodMk contDiff_id)
  have hu_star_sm : ContDiff ℝ ∞ u_star := hu₁_sm.comp (contDiff_const.prodMk contDiff_id)
  have hslice := fun x : ℝ ↦ bkm_apriori_slice_bounds hψ_int hψ_nn hρ₀_smooth hu₀_smooth
    hρ₀_per hu₀_per hρ₀_nn hsol₁ hB₁ ⟨ht_star_pos.le, ht_star_lt_t₁.le⟩ x
  obtain ⟨ρ₂, u₂, hsol₂⟩ := exists_local_isSmoothPeriodicAlignmentSolOn_quantitative
    hψ_int hψ_nn hρ_star_sm hu_star_sm (hper₁ t_star).1 (hper₁ t_star).2
    (fun x ↦ (hslice x).1) hR_star_nn hU_star_nn (fun x ↦ (hslice x).2.1) (fun x ↦ (hslice x).2.2)
  rcases isSmoothPeriodicAlignmentSolOn_iff.mp hsol₂ with
    ⟨_, hρ₂_sm, hu₂_sm, hper₂, _, hpde₂⟩
  have hsol₁_sh : IsSmoothPeriodicAlignmentSolOn ψ ρ_star u_star (t₁ - t_star)
      (fun q ↦ ρ₁ (q.1 + t_star, q.2)) (fun q ↦ u₁ (q.1 + t_star, q.2)) := by
    refine isSmoothPeriodicAlignmentSolOn_iff.mpr ⟨by linarith,
      hρ₁_sm.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd),
      hu₁_sm.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd),
      fun t ↦ hper₁ (t + t_star),
      fun x ↦ by simp [ρ_star, u_star], fun s hs x ↦ ?_⟩
    have hs' : s + t_star ∈ Icc (0 : ℝ) t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdt_ρ : deriv (fun τ ↦ ρ₁ (τ + t_star, x)) s = deriv (fun τ ↦ ρ₁ (τ, x)) (s + t_star) :=
      deriv_comp_add_const (fun τ ↦ ρ₁ (τ, x)) t_star s
    have hdt_u : deriv (fun τ ↦ u₁ (τ + t_star, x)) s = deriv (fun τ ↦ u₁ (τ, x)) (s + t_star) :=
      deriv_comp_add_const (fun τ ↦ u₁ (τ, x)) t_star s
    rw [hdt_ρ, hdt_u]
    exact hpde₁ (s + t_star) hs' x
  have hoverlap : ∀ τ ∈ Icc t_star t₁, ∀ x : ℝ,
      ρ₁ (τ, x) = ρ₂ (τ - t_star, x) ∧ u₁ (τ, x) = u₂ (τ - t_star, x) := by
    intro τ hτ x
    have hs_le : τ - t_star ≤ min (t₁ - t_star) T_loc := by
      refine le_min (by linarith [hτ.2]) ?_
      have hts : T - T_loc / 2 ≤ t_star := le_max_right _ _
      dsimp only [t₁] at hτ
      linarith [hτ.2]
    have h := hsol₁_sh.eq_on_Icc hψ_int hsol₂ ⟨by linarith [hτ.1], hs_le⟩ x
    simpa [sub_add_cancel] using h
  let ρ₂' : ℝ × ℝ → ℝ := fun q ↦ ρ₂ (q.1 - t_star, q.2)
  let u₂' : ℝ × ℝ → ℝ := fun q ↦ u₂ (q.1 - t_star, q.2)
  have hρ₂'_sm : ContDiff ℝ ∞ ρ₂' :=
    hρ₂_sm.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hu₂'_sm : ContDiff ℝ ∞ u₂' :=
    hu₂_sm.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  let ρ : ℝ × ℝ → ℝ := fun q ↦ if q.1 < t₁ then ρ₁ q else ρ₂' q
  let u : ℝ × ℝ → ℝ := fun q ↦ if q.1 < t₁ then u₁ q else u₂' q
  have heq_left : ∀ q ∈ Iio t₁ ×ˢ (univ : Set ℝ), ρ q = ρ₁ q ∧ u q = u₁ q := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    simp only [ρ, u, ite_eq_left_iff]
    exact ⟨fun h ↦ (h ht).elim, fun h ↦ (h ht).elim⟩
  have heq_right : ∀ q ∈ Ioi t_star ×ˢ (univ : Set ℝ), ρ q = ρ₂' q ∧ u q = u₂' q := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    dsimp only [ρ, u]
    split_ifs with hlt
    · exact hoverlap t ⟨ht.le, hlt.le⟩ x
    · exact ⟨rfl, rfl⟩
  have hρ_sm : ContDiff ℝ ∞ ρ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, x⟩
    by_cases hlt : t < t₁
    · exact hρ₁_sm.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hlt, mem_univ x⟩)
          fun q hq ↦ (heq_left q hq).1)
    · have hgt : t_star < t := lt_of_lt_of_le ht_star_lt_t₁ (not_lt.mp hlt)
      exact hρ₂'_sm.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hgt, mem_univ x⟩)
          fun q hq ↦ (heq_right q hq).1)
  have hu_sm : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, x⟩
    by_cases hlt : t < t₁
    · exact hu₁_sm.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hlt, mem_univ x⟩)
          fun q hq ↦ (heq_left q hq).2)
    · have hgt : t_star < t := lt_of_lt_of_le ht_star_lt_t₁ (not_lt.mp hlt)
      exact hu₂'_sm.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hgt, mem_univ x⟩)
          fun q hq ↦ (heq_right q hq).2)
  refine ⟨T_loc / 2, half_pos hT_loc_pos, ρ, u, isSmoothPeriodicAlignmentSolOn_iff.mpr
    ⟨by linarith, hρ_sm, hu_sm, fun t ↦ ?_, fun x ↦ ?_, fun t ht x ↦ ?_⟩⟩
  · dsimp only [ρ, u]
    split_ifs
    · exact hper₁ t
    · exact hper₂ (t - t_star)
  · have h0 := heq_left (0, x) ⟨ht₁_pos, mem_univ x⟩
    rw [h0.1, h0.2]; exact hinit₁ x
  · by_cases hlt : t < t₁
    · have hρ_ev : (fun τ ↦ ρ (τ, x)) =ᶠ[𝓝 t] fun τ ↦ ρ₁ (τ, x) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun τ hτ ↦ (heq_left (τ, x) ⟨hτ, mem_univ x⟩).1
      have hu_ev : (fun τ ↦ u (τ, x)) =ᶠ[𝓝 t] fun τ ↦ u₁ (τ, x) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun τ hτ ↦ (heq_left (τ, x) ⟨hτ, mem_univ x⟩).2
      have hρ_sl : (fun y ↦ ρ (t, y)) = fun y ↦ ρ₁ (t, y) :=
        funext fun y ↦ (heq_left (t, y) ⟨hlt, mem_univ y⟩).1
      have hu_sl : (fun y ↦ u (t, y)) = fun y ↦ u₁ (t, y) :=
        funext fun y ↦ (heq_left (t, y) ⟨hlt, mem_univ y⟩).2
      have hmul_sl : (fun y ↦ ρ (t, y) * u (t, y)) = fun y ↦ ρ₁ (t, y) * u₁ (t, y) :=
        funext fun y ↦ by rw [congrFun hρ_sl y, congrFun hu_sl y]
      rw [hρ_ev.deriv_eq, hu_ev.deriv_eq, hmul_sl, hρ_sl, hu_sl, congrFun hu_sl x]
      exact hpde₁ t ⟨ht.1, hlt.le⟩ x
    · have hgt : t_star < t := lt_of_lt_of_le ht_star_lt_t₁ (not_lt.mp hlt)
      have hρ_ev : (fun τ ↦ ρ (τ, x)) =ᶠ[𝓝 t] fun τ ↦ ρ₂ (τ - t_star, x) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun τ hτ ↦ (heq_right (τ, x) ⟨hτ, mem_univ x⟩).1
      have hu_ev : (fun τ ↦ u (τ, x)) =ᶠ[𝓝 t] fun τ ↦ u₂ (τ - t_star, x) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun τ hτ ↦ (heq_right (τ, x) ⟨hτ, mem_univ x⟩).2
      have hρ_sl : (fun y ↦ ρ (t, y)) = fun y ↦ ρ₂ (t - t_star, y) :=
        funext fun y ↦ (heq_right (t, y) ⟨hgt, mem_univ y⟩).1
      have hu_sl : (fun y ↦ u (t, y)) = fun y ↦ u₂ (t - t_star, y) :=
        funext fun y ↦ (heq_right (t, y) ⟨hgt, mem_univ y⟩).2
      have hmul_sl : (fun y ↦ ρ (t, y) * u (t, y)) =
          fun y ↦ ρ₂ (t - t_star, y) * u₂ (t - t_star, y) :=
        funext fun y ↦ by rw [congrFun hρ_sl y, congrFun hu_sl y]
      have hdt_ρ : deriv (fun τ ↦ ρ₂ (τ - t_star, x)) t =
          deriv (fun τ ↦ ρ₂ (τ, x)) (t - t_star) :=
        deriv_comp_sub_const (fun τ ↦ ρ₂ (τ, x)) t_star t
      have hdt_u : deriv (fun τ ↦ u₂ (τ - t_star, x)) t =
          deriv (fun τ ↦ u₂ (τ, x)) (t - t_star) :=
        deriv_comp_sub_const (fun τ ↦ u₂ (τ, x)) t_star t
      have hsub_mem : t - t_star ∈ Icc (0 : ℝ) T_loc :=
        ⟨by linarith, by have hts : T - T_loc / 2 ≤ t_star := le_max_right _ _; linarith [ht.2]⟩
      rw [hρ_ev.deriv_eq, hu_ev.deriv_eq, hdt_ρ, hdt_u, hmul_sl, hρ_sl, hu_sl, congrFun hu_sl x]
      exact hpde₂ (t - t_star) hsub_mem x

end LocalExistenceAndBKM

section GlobalFromBKM

/-- Finite-horizon smooth `1`-periodic velocity solution on `[0, T]` from a uniform BKM bound `B`
on `(0, T]`. -/
theorem exists_isSmoothPeriodicAlignmentSolOn_of_hasUniformBKMBound
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    {T B : ℝ} (hT : 0 < T)
    (hBKM : HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T B) :
    ∃ ρ u : ℝ × ℝ → ℝ, IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u := by
  obtain ⟨T₀, hT₀, ρ₀', u₀', hsol₀⟩ := tan_exists_local_isSmoothPeriodicAlignmentSolOn
    hψ_int hψ_nn hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn
  let S : Set ℝ :=
    {t : ℝ | t ∈ Ioc (0 : ℝ) T ∧ ∃ ρ u : ℝ × ℝ → ℝ, IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ t ρ u}
  have hmin_pos : 0 < min T₀ T := lt_min hT₀ hT
  have hmin_mem : min T₀ T ∈ S :=
    ⟨⟨hmin_pos, min_le_right _ _⟩, ρ₀', u₀', hsol₀.mono_time hmin_pos (min_le_left _ _)⟩
  have hS_ne : S.Nonempty := ⟨min T₀ T, hmin_mem⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  set T_star : ℝ := sSup S
  have hT_star_pos : 0 < T_star := hmin_pos.trans_le (le_csSup hS_bdd hmin_mem)
  have hT_star_le : T_star ≤ T := csSup_le hS_ne fun _ ht ↦ ht.1.2
  have hloc : ∀ t ∈ Ioo (0 : ℝ) T_star, ∃ ρ u : ℝ × ℝ → ℝ,
      IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ t ρ u := by
    intro t ht
    obtain ⟨s, hs_mem, ht_lt_s⟩ := (lt_csSup_iff hS_bdd hS_ne).mp ht.2
    obtain ⟨ρs, us, hsols⟩ := hs_mem.2
    exact ⟨ρs, us, hsols.mono_time ht.1 ht_lt_s.le⟩
  have hBKM_weak : ∀ t ∈ Ioo (0 : ℝ) T_star, ∀ ρ u : ℝ × ℝ → ℝ,
      IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ t ρ u →
        (∫ τ in (0 : ℝ)..t, ((⨆ x : ℝ, |ρ (τ, x)|) +
          (⨆ x : ℝ, |torusEffectiveFlux ψ (fun y ↦ ρ (τ, y)) (fun y ↦ u (τ, y)) x|))) ≤ B :=
    fun t ht ρ u hsol ↦ hasUniformSmoothAlignmentBKMBound_iff.mp hBKM
      t ⟨ht.1, ht.2.le.trans hT_star_le⟩ ρ u hsol
  obtain ⟨δ, hδ_pos, ρ_ext, u_ext, hsol_ext⟩ :=
    tan_bkm_continuation_isSmoothPeriodicAlignmentSolOn hψ_int hψ_nn hρ₀_smooth hu₀_smooth
      hρ₀_per hu₀_per hρ₀_nn hT_star_pos hloc hBKM_weak
  have hT_star_eq : T_star = T := by
    refine le_antisymm hT_star_le ?_
    by_contra hlt
    push Not at hlt
    let t₁ : ℝ := min (T_star + δ) T
    have ht₁_pos : 0 < t₁ := lt_min (add_pos hT_star_pos hδ_pos) hT
    have ht₁_mem : t₁ ∈ S :=
      ⟨⟨ht₁_pos, min_le_right _ _⟩, ρ_ext, u_ext, hsol_ext.mono_time ht₁_pos (min_le_left _ _)⟩
    have hlt_t₁ : T_star < t₁ := lt_min (lt_add_of_pos_right T_star hδ_pos) hlt
    exact not_le_of_gt hlt_t₁ (le_csSup hS_bdd ht₁_mem)
  exact ⟨ρ_ext, u_ext, hsol_ext.mono_time hT (hT_star_eq ▸ le_add_of_nonneg_right hδ_pos.le)⟩

/-- Global-in-time smooth `1`-periodic velocity solution `(ρ, u)` on `[0, +∞) × ℝ` whenever
uniform BKM bounds hold on every finite time horizon `(0, T]`. -/
theorem exists_isGlobalSmoothPeriodicAlignmentSol_of_hasUniformBKMBound
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    (hBKM : ∀ T > (0 : ℝ), ∃ B : ℝ, HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T B) :
    ∃ ρ u : ℝ × ℝ → ℝ, IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u := by
  have hex_n : ∀ n : ℕ, ∃ ρ u : ℝ × ℝ → ℝ,
      IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ (n + 1 : ℝ) ρ u := fun n ↦ by
    obtain ⟨B, hB⟩ := hBKM (n + 1 : ℝ) (by positivity)
    exact exists_isSmoothPeriodicAlignmentSolOn_of_hasUniformBKMBound hψ_int hψ_nn hρ₀_smooth
      hu₀_smooth hρ₀_per hu₀_per hρ₀_nn (by positivity) hB
  let ρₙ : ℕ → ℝ × ℝ → ℝ := fun n ↦ (hex_n n).choose
  let uₙ : ℕ → ℝ × ℝ → ℝ := fun n ↦ (hex_n n).choose_spec.choose
  have hsolₙ : ∀ n : ℕ, IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ (n + 1 : ℝ) (ρₙ n) (uₙ n) :=
    fun n ↦ (hex_n n).choose_spec.choose_spec
  let idx : ℝ → ℕ := fun t ↦ Nat.floor (max t 0)
  let ρ : ℝ × ℝ → ℝ := fun q ↦ ρₙ (idx q.1) q
  let u : ℝ × ℝ → ℝ := fun q ↦ uₙ (idx q.1) q
  have hidx_zero_of_lt : ∀ {t : ℝ}, t < 1 → idx t = 0 := fun ht ↦
    Nat.floor_eq_zero.mpr (max_lt ht one_pos)
  have heq_slab_zero : ∀ q ∈ (Iio (1 : ℝ) ×ˢ (univ : Set ℝ)),
      ρ q = ρₙ 0 q ∧ u q = uₙ 0 q := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    dsimp only [ρ, u]
    rw [hidx_zero_of_lt ht]
    exact ⟨rfl, rfl⟩
  have heq_slab_pos : ∀ n : ℕ, ∀ q ∈ (Ioo (0 : ℝ) (n + 1 : ℝ) ×ˢ (univ : Set ℝ)),
      ρ q = ρₙ n q ∧ u q = uₙ n q := by
    intro n ⟨t, x⟩ ⟨ht, _⟩
    have hidx_lt : t < (idx t : ℝ) + 1 := by
      dsimp only [idx]
      rw [max_eq_left ht.1.le]
      exact Nat.lt_floor_add_one t
    have ht_icc : t ∈ Icc (0 : ℝ) (min ((idx t : ℝ) + 1) (n + 1 : ℝ)) :=
      ⟨ht.1.le, le_min hidx_lt.le ht.2.le⟩
    exact (hsolₙ (idx t)).eq_on_Icc hψ_int (hsolₙ n) ht_icc x
  have hρ_smooth : ContDiff ℝ ∞ ρ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, x⟩
    by_cases ht : t < 1
    · have hnhds : Iio (1 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, x) :=
        (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
      have hcd0 : ContDiff ℝ ∞ (ρₙ 0) :=
        (isSmoothPeriodicAlignmentSolOn_iff.mp (hsolₙ 0)).2.1
      exact hcd0.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun q hq ↦ (heq_slab_zero q hq).1)
    · push Not at ht
      let n : ℕ := Nat.floor t + 1
      have htn : t < (n : ℝ) + 1 := by
        have hlt := Nat.lt_floor_add_one t
        dsimp only [n]; push_cast; linarith
      have hnhds : Ioo (0 : ℝ) (n + 1 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨lt_of_lt_of_le zero_lt_one ht, htn⟩, mem_univ x⟩
      have hcdn : ContDiff ℝ ∞ (ρₙ n) :=
        (isSmoothPeriodicAlignmentSolOn_iff.mp (hsolₙ n)).2.1
      exact hcdn.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun q hq ↦ (heq_slab_pos n q hq).1)
  have hu_smooth : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, x⟩
    by_cases ht : t < 1
    · have hnhds : Iio (1 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, x) :=
        (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
      have hcd0 : ContDiff ℝ ∞ (uₙ 0) :=
        (isSmoothPeriodicAlignmentSolOn_iff.mp (hsolₙ 0)).2.2.1
      exact hcd0.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun q hq ↦ (heq_slab_zero q hq).2)
    · push Not at ht
      let n : ℕ := Nat.floor t + 1
      have htn : t < (n : ℝ) + 1 := by
        have hlt := Nat.lt_floor_add_one t
        dsimp only [n]; push_cast; linarith
      have hnhds : Ioo (0 : ℝ) (n + 1 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨lt_of_lt_of_le zero_lt_one ht, htn⟩, mem_univ x⟩
      have hcdn : ContDiff ℝ ∞ (uₙ n) :=
        (isSmoothPeriodicAlignmentSolOn_iff.mp (hsolₙ n)).2.2.1
      exact hcdn.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun q hq ↦ (heq_slab_pos n q hq).2)
  have hper : ∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 :=
    fun t ↦ (isSmoothPeriodicAlignmentSolOn_iff.mp (hsolₙ (idx t))).2.2.2.1 t
  have hinit : ∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x := fun x ↦ by
    have hidx0 : idx 0 = 0 := hidx_zero_of_lt zero_lt_one
    dsimp only [ρ, u]; rw [hidx0]
    exact (isSmoothPeriodicAlignmentSolOn_iff.mp (hsolₙ 0)).2.2.2.2.1 x
  refine ⟨ρ, u, isGlobalSmoothPeriodicAlignmentSol_iff.mpr
    ⟨hρ_smooth, hu_smooth, hper, hinit, fun t ht x ↦ ?_⟩⟩
  have hslab : (∀ᶠ τ in 𝓝 t, ρ (τ, x) = ρₙ (idx t) (τ, x) ∧ u (τ, x) = uₙ (idx t) (τ, x)) ∧
      t ∈ Icc (0 : ℝ) ((idx t : ℝ) + 1) := by
    by_cases hlt1 : t < 1
    · have hidx0 : idx t = 0 := hidx_zero_of_lt hlt1
      rw [hidx0]
      simp only [Nat.cast_zero, zero_add]
      refine ⟨Filter.eventually_of_mem (Iio_mem_nhds hlt1) fun τ hτ ↦ ?_, ⟨ht, hlt1.le⟩⟩
      exact heq_slab_zero (τ, x) ⟨hτ, mem_univ x⟩
    · push Not at hlt1
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one hlt1
      have ht_lt : t < (idx t : ℝ) + 1 := by
        dsimp only [idx]; rw [max_eq_left ht]; exact Nat.lt_floor_add_one t
      refine ⟨Filter.eventually_of_mem (Ioo_mem_nhds ht_pos ht_lt) fun τ hτ ↦ ?_,
        ⟨ht, ht_lt.le⟩⟩
      exact heq_slab_pos (idx t) (τ, x) ⟨hτ, mem_univ x⟩
  have hdt_ρ : deriv (fun τ ↦ ρ (τ, x)) t = deriv (fun τ ↦ ρₙ (idx t) (τ, x)) t :=
    Filter.EventuallyEq.deriv_eq (hslab.1.mono fun _ h ↦ h.1)
  have hdt_u : deriv (fun τ ↦ u (τ, x)) t = deriv (fun τ ↦ uₙ (idx t) (τ, x)) t :=
    Filter.EventuallyEq.deriv_eq (hslab.1.mono fun _ h ↦ h.2)
  have hpde := (isSmoothPeriodicAlignmentSolOn_iff.mp (hsolₙ (idx t))).2.2.2.2.2 t hslab.2 x
  rw [hdt_ρ, hdt_u]
  exact hpde

/-- Global-in-time smooth `1`-periodic effective-flux solution `(ρ, u, G)` on `[0, +∞) × ℝ` with
initial data `(ρ₀, ∂ₓ u₀ + ψ * ρ₀)` whenever uniform BKM bounds hold on every finite horizon. -/
theorem exists_isGlobalSmoothPeriodicEffectiveSol_of_hasUniformBKMBound
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    (hBKM : ∀ T > (0 : ℝ), ∃ B : ℝ, HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T B) :
    ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ (torusEffectiveFlux ψ ρ₀ u₀) ρ u
        (fun q ↦ torusEffectiveFlux ψ (fun y ↦ ρ (q.1, y)) (fun y ↦ u (q.1, y)) q.2) := by
  obtain ⟨ρ, u, hsol⟩ := exists_isGlobalSmoothPeriodicAlignmentSol_of_hasUniformBKMBound
    hψ_int hψ_nn hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hBKM
  exact ⟨ρ, u, hsol.isGlobalSmoothPeriodicEffectiveSol hψ_int⟩

/-- Sharpness of the BKM hypothesis: when `0 ≤ ρ₀`, `0 ≤ᵐ ψ`, and `G₀(x₀) < 0` at some `x₀`, no
`B : ℝ` satisfies `HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T B` for `T ≥ 1 / |G₀(x₀)|`. -/
theorem not_exists_hasUniformBKMBound_of_flux_neg
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ}
    (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hu₀_smooth : ContDiff ℝ ∞ u₀)
    (hρ₀_per : Periodic ρ₀ 1) (hu₀_per : Periodic u₀ 1)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    {x₀ T : ℝ} (hx₀ : torusEffectiveFlux ψ ρ₀ u₀ x₀ < 0)
    (hT : 1 / |torusEffectiveFlux ψ ρ₀ u₀ x₀| ≤ T) :
    ¬ ∃ B : ℝ, HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T B := by
  rintro ⟨B, hBKM⟩
  have hT_pos : 0 < T := (div_pos zero_lt_one (abs_pos.mpr hx₀.ne)).trans_le hT
  obtain ⟨ρ, u, hsol⟩ := exists_isSmoothPeriodicAlignmentSolOn_of_hasUniformBKMBound
    hψ_int hψ_nn hρ₀_smooth hu₀_smooth hρ₀_per hu₀_per hρ₀_nn hT_pos hBKM
  have heff := (hsol.isSmoothPeriodicEffectiveSolOn hψ_int).isClassicalPeriodicEffectiveSolOn
  exact not_exists_classicalPeriodicEffectiveSolOn_of_G0_neg hψ_nn hρ₀_nn hx₀ hT ⟨ρ, u, _, heff⟩

end GlobalFromBKM

section BaseCaseAndSharpness

/-- Traveling-wave base case under standard Lean axioms: for any `ψ ∈ L¹(UnitAddCircle)`, any
smooth `1`-periodic density `ρ₀`, and any constant velocity `c : ℝ`, `ρ(t, x) := ρ₀(x - c * t)` and
`u(t, x) := c` form a global smooth `1`-periodic Euler-alignment solution. -/
theorem travelingWave_isGlobalSmoothPeriodicAlignmentSol
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    {ρ₀ : ℝ → ℝ} (hρ₀_smooth : ContDiff ℝ ∞ ρ₀) (hρ₀_per : Periodic ρ₀ 1) (c : ℝ) :
    IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ (fun _ ↦ c)
      (fun q ↦ ρ₀ (q.2 - c * q.1)) (fun _ ↦ c) := by
  have hρ_smooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ ρ₀ (q.2 - c * q.1)) :=
    hρ₀_smooth.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  refine isGlobalSmoothPeriodicAlignmentSol_iff.mpr
    ⟨hρ_smooth, contDiff_const, fun t ↦ ⟨fun x ↦ ?_, fun _ ↦ rfl⟩,
      fun x ↦ ⟨by simp, rfl⟩, fun t _ x ↦ ⟨?_, ?_⟩⟩
  · have harg : x + 1 - c * t = x - c * t + 1 := by ring
    dsimp only; rw [harg, hρ₀_per (x - c * t)]
  · have hρ₀_diff : Differentiable ℝ ρ₀ := hρ₀_smooth.differentiable (by simp)
    have hdt : HasDerivAt (fun τ : ℝ ↦ ρ₀ (x - c * τ)) (deriv ρ₀ (x - c * t) * (-c)) t := by
      have harg : HasDerivAt (fun τ : ℝ ↦ x - c * τ) (-c) t :=
        ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
      exact (hρ₀_diff (x - c * t)).hasDerivAt.comp t harg
    have hdx : HasDerivAt (fun y : ℝ ↦ ρ₀ (y - c * t) * c) (deriv ρ₀ (x - c * t) * c) x := by
      have harg : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x :=
        ((hasDerivAt_id' x).sub_const (c * t)).congr_deriv (by ring)
      exact (((hρ₀_diff (x - c * t)).hasDerivAt.comp x harg).fun_mul
        (hasDerivAt_const x c)).congr_deriv (by ring)
    rw [hdt.deriv, hdx.deriv]; ring
  · have hdt_u : deriv (fun _ : ℝ ↦ c) t = 0 := deriv_const t c
    have hdx_u : deriv (fun _ : ℝ ↦ c) x = 0 := deriv_const x c
    have hψ_i : IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle)) volume (-1 / 2) (1 / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      have hint := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable
        hψ_int
      rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hint
    have hρt_cont : Continuous (fun y : ℝ ↦ ρ₀ (y - c * t)) :=
      hρ₀_smooth.continuous.comp (continuous_id.sub continuous_const)
    have hi₁ : IntervalIntegrable (fun y : ℝ ↦ ψ (y : UnitAddCircle) * (ρ₀ (x - y - c * t) * c))
        volume (-1 / 2) (1 / 2) :=
      hψ_i.mul_continuousOn ((hρt_cont.comp (continuous_const.sub continuous_id)).mul
        continuous_const).continuousOn
    have hi₂ : IntervalIntegrable (fun y : ℝ ↦ c * (ψ (y : UnitAddCircle) * ρ₀ (x - y - c * t)))
        volume (-1 / 2) (1 / 2) :=
      (hψ_i.mul_continuousOn
        (hρt_cont.comp ((continuous_const (y := x)).sub continuous_id)).continuousOn).const_mul c
    rw [hdt_u, hdx_u, mul_zero, add_zero, torusAlignForce_apply, torusConv_apply, torusConv_apply,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi₁ hi₂]
    symm
    have hzero : (fun y : ℝ ↦ ψ (y : UnitAddCircle) * (ρ₀ (x - y - c * t) * c) -
        c * (ψ (y : UnitAddCircle) * ρ₀ (x - y - c * t))) = fun _ ↦ 0 := by ext y; ring
    rw [hzero, intervalIntegral.integral_zero]

/-- Explicit cosine traveling-wave witness `ρ₀(x) = 1 + (1/2) * cos (2 * π * x)`, `c = 1`. -/
theorem cosineWave_isGlobalSmoothPeriodicAlignmentSol
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) :
    IsGlobalSmoothPeriodicAlignmentSol ψ
      (fun x ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x)) (fun _ ↦ 1)
      (fun q ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (q.2 - 1 * q.1))) (fun _ ↦ 1) := by
  have hsmooth : ContDiff ℝ ∞ (fun x : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x)) := by
    fun_prop
  have hper : Periodic (fun x : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x)) 1 := fun x ↦ by
    dsimp only
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  exact travelingWave_isGlobalSmoothPeriodicAlignmentSol hψ_int hsmooth hper 1

/-- Sharpness of nonnegative initial effective flux under standard Lean axioms: if `ψ ∈ L¹(𝕋)` is
a.e. nonnegative, `0 ≤ ρ₀`, and `G₀(x₀) < 0` at some `x₀ : ℝ`, no global smooth `1`-periodic
velocity solution exists. -/
theorem not_exists_globalSmoothPeriodicAlignmentSol_of_flux_neg
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    (hψ_nn : 0 ≤ᵐ[volume] ψ)
    {ρ₀ u₀ : ℝ → ℝ} (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x)
    {x₀ : ℝ} (hx₀ : torusEffectiveFlux ψ ρ₀ u₀ x₀ < 0) :
    ¬ ∃ ρ u : ℝ × ℝ → ℝ, IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u := by
  rintro ⟨ρ, u, hsol⟩
  have hT_pos : 0 < 1 / |torusEffectiveFlux ψ ρ₀ u₀ x₀| :=
    div_pos zero_lt_one (abs_pos.mpr hx₀.ne)
  have heff := ((hsol.restrict_Icc hT_pos).isSmoothPeriodicEffectiveSolOn
    hψ_int).isClassicalPeriodicEffectiveSolOn
  exact not_exists_classicalPeriodicEffectiveSolOn_of_G0_neg hψ_nn hρ₀_nn hx₀ le_rfl
    ⟨ρ, u, _, heff⟩

/-- Explicit finite-time blowup obstruction for `ψ = 0`, `ρ₀ = 1`, and
`u₀(x) = sin (2 * π * x) / (2 * π)`, where `G₀(1 / 2) = -1 < 0`. -/
theorem zeroKernel_sine_blowup_obstruction :
    ¬ ∃ ρ u : ℝ × ℝ → ℝ,
      IsGlobalSmoothPeriodicAlignmentSol (0 : UnitAddCircle → ℝ) (fun _ ↦ 1)
        (fun x ↦ Real.sin (2 * Real.pi * x) / (2 * Real.pi)) ρ u := by
  have hx₀ : torusEffectiveFlux (0 : UnitAddCircle → ℝ) (fun _ ↦ 1)
      (fun x ↦ Real.sin (2 * Real.pi * x) / (2 * Real.pi)) (1 / 2 : ℝ) < 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x) / (2 * Real.pi))
        (Real.cos (2 * Real.pi * (1 / 2 : ℝ))) (1 / 2 : ℝ) := by
      simpa [mul_div_cancel_right₀ _ Real.two_pi_pos.ne'] using
        ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * Real.pi)).sin.div_const (2 * Real.pi)
    rw [torusEffectiveFlux_apply, hd.deriv, torusConv_zero_left,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi, Pi.zero_apply, add_zero]
    norm_num
  exact not_exists_globalSmoothPeriodicAlignmentSol_of_flux_neg
    (integrable_zero _ _ _) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ zero_le_one) hx₀

/-- Sharpness of periodic compatibility under standard Lean axioms: if
`∫_{-1/2}^{1/2} G₀(x) dx ≠ (∫ z, ψ z) * ∫_{-1/2}^{1/2} ρ₀(x) dx`, then no classical `C¹`
`1`-periodic effective-flux solution exists on `[0, T]` for any `T > 0`. -/
theorem not_exists_classicalPeriodicEffectiveSolOn_of_compatibility_ne
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    (hne : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x) ≠
      (∫ z : UnitAddCircle, ψ z) * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x) :
    ¬ ∃ ρ u G : ℝ × ℝ → ℝ, IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G := by
  rintro ⟨ρ, u, G, hsol⟩
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, hu_cd, _, hper, hinit, hpde⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  let u₀ : ℝ → ℝ := fun x ↦ u (0, x)
  have hρ₀_eq : ρ₀ = fun x ↦ ρ (0, x) := funext fun x ↦ (hinit x).1.symm
  have hρ₀_cont : Continuous ρ₀ := by
    rw [hρ₀_eq]
    exact hρ_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨h0, mem_univ _⟩
  have hρ₀_per : Periodic ρ₀ 1 := by rw [hρ₀_eq]; exact (hper 0 h0).1
  have hu₀_cd : ContDiff ℝ 1 u₀ :=
    contDiffOn_univ.mp (hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ _ ↦ ⟨h0, mem_univ _⟩)
  have hu₀_per : Periodic u₀ 1 := (hper 0 h0).2.1
  have hG₀_eq : ∀ x : ℝ, G₀ x = deriv u₀ x + torusConv ψ ρ₀ x := fun x ↦ by
    have hux := (hpde 0 h0 x).2.2
    rw [(hinit x).2, ← hρ₀_eq] at hux
    change G₀ x = deriv u₀ x + torusConv ψ ρ₀ x; linarith
  have hdu₀_int : IntervalIntegrable (deriv u₀) volume (-1 / 2) (1 / 2) :=
    hu₀_cd.continuous_deriv_one.intervalIntegrable _ _
  have hconv_int : IntervalIntegrable (torusConv ψ ρ₀) volume (-1 / 2) (1 / 2) :=
    (continuous_torusConv hψ_int hρ₀_cont hρ₀_per).intervalIntegrable _ _
  have hdu₀_zero : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv u₀ x) = 0 := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hu₀_cd.differentiable one_ne_zero) x) hdu₀_int
    have hup := hu₀_per (-1 / 2)
    rw [hftc, show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num, hup, sub_self]
  have hint_eq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x) =
      (∫ z : UnitAddCircle, ψ z) * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hG₀_eq x,
      intervalIntegral.integral_add hdu₀_int hconv_int, hdu₀_zero, zero_add,
      integral_torusConv hψ_int hρ₀_cont hρ₀_per]
  exact hne hint_eq

/-- Explicit incompatibility witness `(ρ₀ ≡ 0, G₀ ≡ 1)` admitting no classical `C¹` `1`-periodic
effective-flux solution on `[0, T]` for any `T > 0`. -/
theorem zeroDensity_unitFlux_incompatible
    {ψ : UnitAddCircle → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle))
    {T : ℝ} :
    ¬ ∃ ρ u G : ℝ × ℝ → ℝ,
      IsClassicalPeriodicEffectiveSolOn ψ (fun _ ↦ 0) (fun _ ↦ 1) T ρ u G := by
  refine not_exists_classicalPeriodicEffectiveSolOn_of_compatibility_ne hψ_int ?_
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_zero, mul_zero, smul_eq_mul]
  norm_num

end BaseCaseAndSharpness

end PDE.EulerAlignment
