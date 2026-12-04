module

public import PaperLib.Dynamics.Lyapunov.Defs

import PaperLib.Dynamics.Lyapunov.AnnularGluing
import PaperLib.Dynamics.Lyapunov.MasseraLyapunov
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Wilson's Smooth Converse Lyapunov Theorem for Globally Asymptotically Stable Systems

This module proves Wilson's smooth converse Lyapunov theorem (Wilson 1969; Bacciotti and Rosier
2005, Theorem 2.4): if an autonomous vector field
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` of class `C^r` (`1 ≤ r`) is
forward-complete globally asymptotically stable (`ODE.IsForwardCompleteGAS`) at an equilibrium
`x₀`, then there exists a `C^∞`, coercive, positive-definite strict Lyapunov function
`V : EuclideanSpace ℝ (Fin n) → ℝ` (`ODE.IsSmoothLyapunovFor f x₀ V`).

## Main declarations

- `ODE.exists_isSmoothLyapunovFor_of_isForwardCompleteGAS`: every forward-complete globally
  asymptotically stable `C^r` (`1 ≤ r`) autonomous vector field on `EuclideanSpace ℝ (Fin n)`
  admits a smooth, coercive, strict Lyapunov function.
- `ODE.isForwardCompleteGAS_iff_exists_isSmoothLyapunovFor`: equivalence between forward-complete
  global asymptotic stability and existence of a smooth Lyapunov function for `C^r` (`1 ≤ r`)
  vector fields.
- `ODE.exists_isSmoothLyapunovFor_neg_id`, `ODE.not_exists_isSmoothLyapunovFor_zero`,
  `ODE.not_exists_isSmoothLyapunovFor_one`: active linear contraction witness and sharpness
  counterexamples showing attractivity and equilibrium vanishing cannot be omitted.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution InnerProductSpace NNReal RealInnerProductSpace Topology

namespace ODE

/-! ### 1. Flat Smooth Rescaling Across the Origin -/

section FlatRescaling

variable {n : ℕ}

private noncomputable def annulusBump (j : ℕ) (t : ℝ) : ℝ :=
  match j with
  | 0 => Real.smoothTransition (2 * t - 1)
  | j + 1 =>
    Real.smoothTransition ((2 : ℝ) ^ (j + 3) * t - 1) *
      Real.smoothTransition (2 - (2 : ℝ) ^ (j + 1) * t)

private lemma annulusBump_contDiff (j : ℕ) : ContDiff ℝ ∞ (annulusBump j) := by
  cases j with
  | zero =>
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  | succ j =>
    exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private lemma annulusBump_nonneg (j : ℕ) (t : ℝ) : 0 ≤ annulusBump j t := by
  cases j with
  | zero => exact Real.smoothTransition.nonneg _
  | succ j =>
    exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma annulusBump_zero_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    annulusBump 0 t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma annulusBump_zero_eq_one_of_ge {t : ℝ} (ht : 1 ≤ t) :
    annulusBump 0 t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma annulusBump_succ_eq_zero_of_le (j : ℕ) {t : ℝ} (ht : t ≤ (1 / 2 : ℝ) ^ (j + 3)) :
    annulusBump (j + 1) t = 0 := by
  dsimp only [annulusBump]
  have h1 : (2 : ℝ) ^ (j + 3) * t - 1 ≤ 0 := by
    have hmul : (2 : ℝ) ^ (j + 3) * t ≤ (2 : ℝ) ^ (j + 3) * (1 / 2 : ℝ) ^ (j + 3) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have hpow : (2 : ℝ) ^ (j + 3) * (1 / 2 : ℝ) ^ (j + 3) = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma annulusBump_succ_eq_zero_of_ge (j : ℕ) {t : ℝ} (ht : (1 / 2 : ℝ) ^ j ≤ t) :
    annulusBump (j + 1) t = 0 := by
  dsimp only [annulusBump]
  have h1 : 2 - (2 : ℝ) ^ (j + 1) * t ≤ 0 := by
    have hmul : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) * t :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have hpow : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ j = 2 := by
      rw [pow_succ, one_div, inv_pow, mul_assoc, mul_comm (2 : ℝ), ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h1, mul_zero]

private lemma annulusBump_succ_eq_one_of_mem (j : ℕ) {t : ℝ}
    (ht1 : (1 / 2 : ℝ) ^ (j + 2) ≤ t) (ht2 : t ≤ (1 / 2 : ℝ) ^ (j + 1)) :
    annulusBump (j + 1) t = 1 := by
  dsimp only [annulusBump]
  have h1 : 1 ≤ (2 : ℝ) ^ (j + 3) * t - 1 := by
    have hmul : (2 : ℝ) ^ (j + 3) * (1 / 2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (j + 3) * t :=
      mul_le_mul_of_nonneg_left ht1 (by positivity)
    have hpow : (2 : ℝ) ^ (j + 3) * (1 / 2 : ℝ) ^ (j + 2) = 2 := by
      rw [pow_succ, one_div, inv_pow, mul_assoc, mul_comm (2 : ℝ), ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    linarith
  have h2 : 1 ≤ 2 - (2 : ℝ) ^ (j + 1) * t := by
    have hmul : (2 : ℝ) ^ (j + 1) * t ≤ (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left ht2 (by positivity)
    have hpow : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma exists_isSmoothLyapunovFor_of_isForwardCompleteGAS_normalized
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0) :
    ∃ V : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothLyapunovFor g 0 V := by
  let W := locallyLipschitzMassera hg1 hg_lip hg_bdd hgas
  have hW_cont := continuous_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas
  obtain ⟨V_open, hVopen_0, hVopen_cd, hVopen_grad, hVopen_bounds⟩ :=
    exists_open_smooth_lyapunov hg1 hg_lip hg_bdd hgas
  have hVopen_nonneg : ∀ x, 0 ≤ V_open x := fun x ↦
    le_trans (mul_nonneg (by norm_num) (locallyLipschitzMassera_nonneg hg1 hg_lip hg_bdd hgas x))
      (hVopen_bounds x).1
  have hVopen_nhds0 : ∀ δ : ℝ, 0 < δ → ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), V_open y < δ := by
    intro δ hδ
    have hW0 : W 0 = 0 := locallyLipschitzMassera_zero hg1 hg_lip hg_bdd hgas
    let U := {y : EuclideanSpace ℝ (Fin n) | W y < min 1 (δ / ((2 : ℝ) ^ 31 + 100))}
    have hU_open : IsOpen U := isOpen_lt hW_cont continuous_const
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := by
      change W 0 < min 1 (δ / ((2 : ℝ) ^ 31 + 100))
      rw [hW0]
      positivity
    filter_upwards [hU_open.mem_nhds h0_mem] with y hy
    have hy1 : W y ≤ 1 := (lt_min_iff.mp hy).1.le
    have hy2 : W y < δ / ((2 : ℝ) ^ 31 + 100) := (lt_min_iff.mp hy).2
    have hub := (hVopen_bounds y).2 hy1
    dsimp only [W] at hy2 hub
    linarith
  let c₀ := masseraLayerCoeff hg1 hg_lip hg_bdd hgas 0
  have hc₀ : 0 < c₀ := masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas 0
  let R_64 : ℝ := max 2 (Real.sqrt (65 * 8 / c₀) + 1)
  have hVopen_gt_one_outside : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_64 → 1 < V_open x := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hcoerc := locallyLipschitzMassera_coercive hg1 hg_lip hg_bdd hgas
      (le_max_left 2 _) hx.le
    have hR_ge : Real.sqrt (65 * 8 / c₀) < R_64 :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right 2 _)
    have hsq : 65 * 8 / c₀ < R_64 ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (65 * 8 / c₀)]) hR_ge
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hge65 : 65 ≤ c₀ * (R_64 ^ 2 / 8) := by
      rw [div_lt_iff₀ hc₀] at hsq
      linarith
    dsimp only [c₀, R_64] at hge65
    have hlb := (hVopen_bounds x).1
    linarith
  let primBump : ℕ → ℝ → ℝ := fun j t ↦ ∫ u in (0 : ℝ)..t, annulusBump j u
  have hprim_deriv : ∀ j t, HasDerivAt (primBump j) (annulusBump j t) t := fun j t ↦
    ((annulusBump_contDiff j).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hprim_cd : ∀ j, ContDiff ℝ ∞ (primBump j) := by
    intro j
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hprim_deriv j t).differentiableAt, ?_⟩
    have heq : deriv (primBump j) = annulusBump j := funext fun t ↦ (hprim_deriv j t).deriv
    rw [heq]
    exact annulusBump_contDiff j
  let F₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ primBump 0 (V_open x)
  have hF₀_cd : ContDiff ℝ ∞ F₀ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : F₀ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ 0 := by
        filter_upwards [hVopen_nhds0 (1 / 2) (by norm_num)] with y hy
        dsimp only [F₀, primBump]
        have hcongr : ∫ u in (0 : ℝ)..(V_open y), annulusBump 0 u =
            ∫ _ in (0 : ℝ)..(V_open y), (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le (hVopen_nonneg y)] at hu
          exact annulusBump_zero_eq_zero_of_le (hu.2.trans hy.le)
        rw [hcongr, intervalIntegral.integral_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact ((hprim_cd 0).contDiffAt).comp x (hVopen_cd x hx)
  let C_int : ℕ → ℝ := fun j ↦ primBump (j + 1) ((1 / 2 : ℝ) ^ j)
  let H : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦ C_int j - primBump (j + 1) (V_open x)
  have hH_cd : ∀ j : ℕ, ContDiff ℝ ∞ (H j) := by
    intro j
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : H j =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ C_int j := by
        filter_upwards [hVopen_nhds0 ((1 / 2 : ℝ) ^ (j + 3)) (by positivity)] with y hy
        have hp0 : primBump (j + 1) (V_open y) = 0 := by
          dsimp only [primBump]
          have hcongr : ∫ u in (0 : ℝ)..(V_open y), annulusBump (j + 1) u =
              ∫ _ in (0 : ℝ)..(V_open y), (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [uIcc_of_le (hVopen_nonneg y)] at hu
            exact annulusBump_succ_eq_zero_of_le j (hu.2.trans hy.le)
          rw [hcongr, intervalIntegral.integral_zero]
        dsimp only [H]
        rw [hp0, sub_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact contDiffAt_const.sub (((hprim_cd (j + 1)).contDiffAt).comp x (hVopen_cd x hx))
  have hH_zero_outside : ∀ j : ℕ, ∀ x : EuclideanSpace ℝ (Fin n),
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_64 → H j x = 0 := by
    intro j x hx
    have hgt1 : 1 < V_open x := hVopen_gt_one_outside x hx
    have hpow_le1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (((annulusBump_contDiff (j + 1)).continuous).intervalIntegrable 0 ((1 / 2 : ℝ) ^ j))
      (((annulusBump_contDiff (j + 1)).continuous).intervalIntegrable ((1 / 2 : ℝ) ^ j) (V_open x))
    have htail : ∫ u in ((1 / 2 : ℝ) ^ j)..(V_open x), annulusBump (j + 1) u = 0 := by
      have hcongr : ∫ u in ((1 / 2 : ℝ) ^ j)..(V_open x), annulusBump (j + 1) u =
          ∫ _ in ((1 / 2 : ℝ) ^ j)..(V_open x), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le (hpow_le1.trans hgt1.le)] at hu
        exact annulusBump_succ_eq_zero_of_ge j hu.1
      rw [hcongr, intervalIntegral.integral_zero]
    dsimp only [H, C_int, primBump] at hadd ⊢
    linarith
  have hH_bound : ∀ j : ℕ, ∃ M_j : ℝ, 0 ≤ M_j ∧
      ∀ m ≤ j, ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ m (H j) x‖ ≤ M_j := by
    intro j
    let S_j : Set (Fin (j + 1) × EuclideanSpace ℝ (Fin n)) :=
      univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_64
    have hS_comp : IsCompact S_j := isCompact_univ.prod (isCompact_closedBall 0 R_64)
    have hS_cont : Continuous (fun p : Fin (j + 1) × EuclideanSpace ℝ (Fin n) ↦
        ‖iteratedFDeriv ℝ (p.1 : ℕ) (H j) p.2‖) := by
      refine (continuous_prod_of_discrete_left
        (α := Fin (j + 1)) (β := EuclideanSpace ℝ (Fin n)) (γ := ℝ)).mpr fun m ↦ ?_
      have hcont : Continuous (iteratedFDeriv ℝ (m : ℕ) (H j)) :=
        (hH_cd j).continuous_iteratedFDeriv (by simp)
      exact hcont.norm
    obtain ⟨M_raw, hM_raw⟩ := hS_comp.exists_bound_of_continuousOn hS_cont.continuousOn
    refine ⟨max M_raw 0, le_max_right M_raw 0, fun m hm x ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_64
    · have hmem : (⟨m, Nat.lt_succ_of_le hm⟩, x) ∈ S_j := ⟨mem_univ _, hx⟩
      have h1 := hM_raw (⟨m, Nat.lt_succ_of_le hm⟩, x) hmem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left M_raw 0)
    · have hiter0 : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)),
          y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_64 →
          iteratedFDeriv ℝ k (H j) y = 0 := by
        intro k
        induction k with
        | zero =>
          intro y hy
          ext v
          simp [hH_zero_outside j y hy]
        | succ k ih =>
          intro y hy
          have hev : iteratedFDeriv ℝ k (H j) =ᶠ[𝓝 y] fun _ ↦ 0 :=
            Filter.eventuallyEq_of_mem
              ((isOpen_compl_iff.mpr Metric.isClosed_closedBall).mem_nhds hy)
              fun z hz ↦ ih z hz
          rw [iteratedFDeriv_succ_eq_comp_left]
          simp [hev.fderiv_eq]
      rw [hiter0 m x hx]
      simp [le_max_right M_raw 0]
  choose M_seq hM_nonneg hM_bound using hH_bound
  let ε_seq : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1) / (M_seq j + 1)
  have hε_pos : ∀ j : ℕ, 0 < ε_seq j := fun j ↦ by
    have := hM_nonneg j
    positivity
  have hC_int_bound : ∀ j : ℕ, 0 < C_int j ∧ C_int j ≤ 1 := by
    intro j
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ j := by positivity
    have hpow_le1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨?_, ?_⟩
    · refine intervalIntegral.integral_pos hpow_pos
        ((annulusBump_contDiff (j + 1)).continuous.continuousOn)
        (fun u _ ↦ annulusBump_nonneg (j + 1) u)
        ⟨(1 / 2 : ℝ) ^ (j + 1), ⟨by positivity,
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)⟩, ?_⟩
      rw [annulusBump_succ_eq_one_of_mem j
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ (j + 1))) le_rfl]
      norm_num
    · have hle1 : ∀ u : ℝ, annulusBump (j + 1) u ≤ 1 := fun u ↦ by
        dsimp only [annulusBump]
        calc Real.smoothTransition ((2 : ℝ) ^ (j + 3) * u - 1) *
              Real.smoothTransition (2 - (2 : ℝ) ^ (j + 1) * u)
            ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _)
                (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one
          _ = 1 := mul_one 1
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hpow_pos.le
        (((annulusBump_contDiff (j + 1)).continuous).intervalIntegrable 0 ((1 / 2 : ℝ) ^ j))
        intervalIntegrable_const fun u _ ↦ hle1 u
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
      exact h1.trans hpow_le1
  have summable_half_pow_succ : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_left_injective 1)
  have hC_summ : Summable fun j : ℕ ↦ ε_seq j * C_int j := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hε_pos j).le (hC_int_bound j).1.le)
      (fun j ↦ ?_) summable_half_pow_succ
    have hε_le : ε_seq j ≤ (1 / 2 : ℝ) ^ (j + 1) := by
      dsimp only [ε_seq]
      rw [div_le_iff₀ (by linarith [hM_nonneg j])]
      nlinarith [hM_nonneg j, show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) by positivity]
    calc ε_seq j * C_int j ≤ (1 / 2 : ℝ) ^ (j + 1) * 1 :=
          mul_le_mul hε_le (hC_int_bound j).2 (hC_int_bound j).1.le (by positivity)
      _ = (1 / 2 : ℝ) ^ (j + 1) := mul_one _
  let V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ F₀ x + (∑' j : ℕ, ε_seq j * C_int j) - ∑' j : ℕ, ε_seq j * H j x
  have hH_term_bound : ∀ (m j : ℕ) (x : EuclideanSpace ℝ (Fin n)), m ≤ j →
      ‖iteratedFDeriv ℝ m (fun y ↦ ε_seq j * H j y) x‖ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    intro m j x hmj
    have hsmul : iteratedFDeriv ℝ m (fun y ↦ ε_seq j * H j y) x =
        ε_seq j • iteratedFDeriv ℝ m (H j) x := by
      change iteratedFDeriv ℝ m (ε_seq j • H j) x = ε_seq j • iteratedFDeriv ℝ m (H j) x
      exact iteratedFDeriv_const_smul_apply
        (((hH_cd j).of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)).contDiffAt)
    rw [hsmul, norm_smul, Real.norm_of_nonneg (hε_pos j).le]
    have hb := hM_bound j m hmj x
    have hMj := hM_nonneg j
    dsimp only [ε_seq]
    calc ((1 / 2 : ℝ) ^ (j + 1) / (M_seq j + 1)) * ‖iteratedFDeriv ℝ m (H j) x‖
        ≤ ((1 / 2 : ℝ) ^ (j + 1) / (M_seq j + 1)) * M_seq j :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hM_nonneg j])]
          nlinarith [hM_nonneg j, show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) by positivity]
  have hseries_cd : ContDiff ℝ ∞ (fun x ↦ ∑' j : ℕ, ε_seq j * H j x) := by
    refine contDiff_tsum_of_eventually (fun j ↦ contDiff_const.mul (hH_cd j))
      (fun k _ ↦ summable_half_pow_succ) (fun k _ ↦ ?_)
    rw [Filter.eventually_cofinite]
    refine (Set.finite_Iio k).subset fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq, not_forall, not_le, mem_Iio] at hj ⊢
    rcases hj with ⟨x, hx_gt⟩
    by_contra hge
    exact not_lt.mpr (hH_term_bound k j x (not_lt.mp hge)) hx_gt
  have hV_cd : ContDiff ℝ ∞ V := (hF₀_cd.add contDiff_const).sub hseries_cd
  have hH_val_eq : ∀ j x, C_int j - H j x = primBump (j + 1) (V_open x) := fun j x ↦ by
    dsimp only [H]; ring
  have hH_summ : ∀ x, Summable fun j : ℕ ↦ ε_seq j * H j x := by
    intro x
    refine Summable.of_norm_bounded summable_half_pow_succ fun j ↦ ?_
    simpa only [norm_iteratedFDeriv_zero] using hH_term_bound 0 j x (Nat.zero_le j)
  have hV_series_eq : ∀ x, V x = F₀ x + ∑' j : ℕ, ε_seq j * primBump (j + 1) (V_open x) := by
    intro x
    dsimp only [V]
    rw [add_sub_assoc, ← hC_summ.tsum_sub (hH_summ x)]
    congr 1
    refine tsum_congr fun j ↦ ?_
    rw [← mul_sub, hH_val_eq]
  have hV_0 : V 0 = 0 := by
    have hH0 : ∀ j, H j 0 = C_int j := fun j ↦ by
      dsimp only [H, primBump]; simp [hVopen_0]
    have hF0 : F₀ 0 = 0 := by dsimp only [F₀, primBump]; simp [hVopen_0]
    dsimp only [V]
    simp [hF0, hH0]
  have hV_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < V x := by
    intro x hx
    rw [hV_series_eq]
    have hW_pos : 0 < W x := locallyLipschitzMassera_pos_of_ne hg1 hg_lip hg_bdd hgas hx
    have hVo_pos : 0 < V_open x := lt_of_lt_of_le (mul_pos (by norm_num) hW_pos) (hVopen_bounds x).1
    have hF₀_nn : 0 ≤ F₀ x :=
      intervalIntegral.integral_nonneg hVo_pos.le fun _ _ ↦ annulusBump_nonneg 0 _
    have hprim_nn : ∀ j, 0 ≤ ε_seq j * primBump (j + 1) (V_open x) := fun j ↦
      mul_nonneg (hε_pos j).le
        (intervalIntegral.integral_nonneg hVo_pos.le fun _ _ ↦ annulusBump_nonneg (j + 1) _)
    have hprim_summ : Summable fun j : ℕ ↦ ε_seq j * primBump (j + 1) (V_open x) := by
      have heq : (fun j : ℕ ↦ ε_seq j * primBump (j + 1) (V_open x)) =
          fun j ↦ ε_seq j * C_int j - ε_seq j * H j x := by
        ext j; rw [← mul_sub, hH_val_eq]
      rw [heq]; exact hC_summ.sub (hH_summ x)
    rcases le_or_gt (V_open x) (1 / 2 : ℝ) with hsmall | hlarge
    · obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
        (V_open x / 2) (half_pos hVo_pos)
      have hj₀_lt : (1 / 2 : ℝ) ^ (j₀ + 2) < V_open x / 2 := by
        have h1 := hj₀ (j₀ + 2) (by omega)
        rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
      have hterm_pos : 0 < ε_seq j₀ * primBump (j₀ + 1) (V_open x) := by
        refine mul_pos (hε_pos j₀) ?_
        let a := (1 / 2 : ℝ) ^ (j₀ + 2)
        let b := min (V_open x) ((1 / 2 : ℝ) ^ (j₀ + 1))
        have hab : a < b := lt_min (by linarith)
          (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
            (Nat.lt_succ_self (j₀ + 1)))
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (((annulusBump_contDiff (j₀ + 1)).continuous).intervalIntegrable 0 a)
          (((annulusBump_contDiff (j₀ + 1)).continuous).intervalIntegrable a (V_open x))
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (((annulusBump_contDiff (j₀ + 1)).continuous).intervalIntegrable a b)
          (((annulusBump_contDiff (j₀ + 1)).continuous).intervalIntegrable b (V_open x))
        have h1 : 0 ≤ ∫ u in (0 : ℝ)..a, annulusBump (j₀ + 1) u :=
          intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ annulusBump_nonneg (j₀ + 1) _
        have h3 : 0 ≤ ∫ u in b..(V_open x), annulusBump (j₀ + 1) u :=
          intervalIntegral.integral_nonneg (min_le_left _ _) fun _ _ ↦ annulusBump_nonneg (j₀ + 1) _
        have h2 : 0 < ∫ u in a..b, annulusBump (j₀ + 1) u := by
          refine intervalIntegral.integral_pos hab
            ((annulusBump_contDiff (j₀ + 1)).continuous.continuousOn)
            (fun _ _ ↦ annulusBump_nonneg (j₀ + 1) _) ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
          rw [annulusBump_succ_eq_one_of_mem j₀ le_rfl
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ (j₀ + 1)))]
          norm_num
        dsimp only [primBump] at hsplit1 hsplit2 ⊢
        linarith
      have hle_sum := hprim_summ.le_tsum j₀ fun j _ ↦ hprim_nn j
      linarith
    · have hF₀_pos : 0 < F₀ x := by
        refine intervalIntegral.integral_pos hVo_pos
          ((annulusBump_contDiff 0).continuous.continuousOn)
          (fun _ _ ↦ annulusBump_nonneg 0 _) ⟨V_open x, ⟨hVo_pos.le, le_rfl⟩, ?_⟩
        dsimp only [annulusBump]
        exact Real.smoothTransition.pos_of_pos (by linarith)
      have hsum_nn : 0 ≤ ∑' j : ℕ, ε_seq j * primBump (j + 1) (V_open x) :=
        tsum_nonneg hprim_nn
      linarith
  have hV_sublevel : ∀ c : ℝ, 0 ≤ c → IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} := by
    intro c hc
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} :=
      isClosed_le hV_cd.continuous continuous_const
    let R_c := max 2 (Real.sqrt ((64 * (c + 2) + 1) * 8 / c₀) + 1)
    have hsub : {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} ⊆ Metric.closedBall 0 R_c := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hcoerc := locallyLipschitzMassera_coercive hg1 hg_lip hg_bdd hgas
        (le_max_left 2 _) hgt.le
      have hR_ge : Real.sqrt ((64 * (c + 2) + 1) * 8 / c₀) < R_c :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right 2 _)
      have hsq : (64 * (c + 2) + 1) * 8 / c₀ < R_c ^ 2 := by
        have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((64 * (c + 2) + 1) * 8 / c₀)]) hR_ge
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hge_w : 64 * (c + 2) + 1 ≤ c₀ * (R_c ^ 2 / 8) := by
        rw [div_lt_iff₀ hc₀] at hsq
        linarith
      have hVo_ge : c + 2 ≤ V_open x := by
        have h1 := (hVopen_bounds x).1
        linarith
      have hF₀_ge : V_open x - 1 ≤ F₀ x := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (((annulusBump_contDiff 0).continuous).intervalIntegrable 0 1)
          (((annulusBump_contDiff 0).continuous).intervalIntegrable 1 (V_open x))
        have h1 : 0 ≤ ∫ u in (0 : ℝ)..1, annulusBump 0 u :=
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ annulusBump_nonneg 0 _
        have h2 : ∫ u in (1 : ℝ)..(V_open x), annulusBump 0 u = V_open x - 1 := by
          have hcongr : ∫ u in (1 : ℝ)..(V_open x), annulusBump 0 u =
              ∫ _ in (1 : ℝ)..(V_open x), (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [uIcc_of_le (by linarith)] at hu
            exact annulusBump_zero_eq_one_of_ge hu.1
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        dsimp only [F₀, primBump]
        linarith
      have hVx : V x ≤ c := hx
      rw [hV_series_eq] at hVx
      have hsum_nn : 0 ≤ ∑' j : ℕ, ε_seq j * primBump (j + 1) (V_open x) :=
        tsum_nonneg fun j ↦ mul_nonneg (hε_pos j).le
          (intervalIntegral.integral_nonneg (hVopen_nonneg x)
            fun _ _ ↦ annulusBump_nonneg (j + 1) _)
      linarith
    exact (isCompact_closedBall 0 R_c).of_isClosed_subset hclosed hsub
  have hV_grad : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ⟪gradient V x, g x⟫_ℝ < 0 := by
    intro x hx
    have hW_pos : 0 < W x := locallyLipschitzMassera_pos_of_ne hg1 hg_lip hg_bdd hgas hx
    have hVo_pos : 0 < V_open x := lt_of_lt_of_le (mul_pos (by norm_num) hW_pos) (hVopen_bounds x).1
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      (V_open x / 2) (half_pos hVo_pos)
    have hJ_lt : (1 / 2 : ℝ) ^ J < V_open x / 2 := by
      have h1 := hJ J le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    let U_x : Set (EuclideanSpace ℝ (Fin n)) := {y | V_open x / 2 < V_open y}
    have hUx_nhds : U_x ∈ 𝓝 x :=
      ((hVopen_cd x hx).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith)))
    let P_J : ℝ → ℝ := fun u ↦
      annulusBump 0 u + ∑ j ∈ Finset.range J, ε_seq j * annulusBump (j + 1) u
    have hPJ_cd : ContDiff ℝ ∞ P_J :=
      (annulusBump_contDiff 0).add
        (ContDiff.sum fun j _ ↦ contDiff_const.mul (annulusBump_contDiff (j + 1)))
    let tailConst : ℝ := ∑' j : ℕ, ε_seq (j + J) * C_int (j + J)
    have hev_eq : V =ᶠ[𝓝 x] fun y ↦ tailConst + ∫ u in (0 : ℝ)..(V_open y), P_J u := by
      filter_upwards [hUx_nhds] with y hy
      have hy_gt : V_open x / 2 < V_open y := hy
      have hy_pos : 0 < V_open y := lt_trans (half_pos hVo_pos) hy_gt
      have htail_zero : ∀ j : ℕ, J ≤ j → H j y = 0 := by
        intro j hj
        have hpow_le : (1 / 2 : ℝ) ^ j ≤ V_open y :=
          le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by linarith)
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (((annulusBump_contDiff (j + 1)).continuous).intervalIntegrable 0 ((1 / 2 : ℝ) ^ j))
          (((annulusBump_contDiff (j + 1)).continuous).intervalIntegrable
            ((1 / 2 : ℝ) ^ j) (V_open y))
        have hzero : ∫ u in ((1 / 2 : ℝ) ^ j)..(V_open y), annulusBump (j + 1) u = 0 := by
          have hcongr : ∫ u in ((1 / 2 : ℝ) ^ j)..(V_open y), annulusBump (j + 1) u =
              ∫ _ in ((1 / 2 : ℝ) ^ j)..(V_open y), (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [uIcc_of_le hpow_le] at hu
            exact annulusBump_succ_eq_zero_of_ge j hu.1
          rw [hcongr, intervalIntegral.integral_zero]
        dsimp only [H, C_int, primBump] at hadd ⊢
        linarith
      have htsum_H : (∑' j : ℕ, ε_seq j * H j y) = ∑ j ∈ Finset.range J, ε_seq j * H j y := by
        refine tsum_eq_sum fun j hj ↦ ?_
        rw [Finset.mem_range, not_lt] at hj
        rw [htail_zero j hj, mul_zero]
      have htsum_C : (∑' j : ℕ, ε_seq j * C_int j) =
          (∑ j ∈ Finset.range J, ε_seq j * C_int j) + tailConst :=
        (hC_summ.sum_add_tsum_nat_add J).symm
      have hcont_sum : ∀ s : Finset ℕ, Continuous fun u : ℝ ↦
          ∑ j ∈ s, ε_seq j * annulusBump (j + 1) u := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact (continuous_const.mul ((annulusBump_contDiff (j + 1)).continuous)).add ih
      have hint_sum : ∀ s : Finset ℕ,
          (∫ u in (0 : ℝ)..(V_open y), ∑ j ∈ s, ε_seq j * annulusBump (j + 1) u) =
            ∑ j ∈ s, ε_seq j * primBump (j + 1) (V_open y) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [intervalIntegral.integral_zero]
        | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          have hcmul : (∫ u in (0 : ℝ)..(V_open y), ε_seq j * annulusBump (j + 1) u) =
              ε_seq j * primBump (j + 1) (V_open y) :=
            intervalIntegral.integral_const_mul (μ := volume) (ε_seq j) (annulusBump (j + 1))
          have hterm_cont : Continuous fun u : ℝ ↦ ε_seq j * annulusBump (j + 1) u :=
            continuous_const.mul (annulusBump_contDiff (j + 1)).continuous
          have hadd := intervalIntegral.integral_add (μ := volume)
            (hterm_cont.intervalIntegrable 0 (V_open y))
            ((hcont_sum s).intervalIntegrable 0 (V_open y))
          rw [hadd, hcmul, ih]
      have hint_PJ : (∫ u in (0 : ℝ)..(V_open y), P_J u) =
          F₀ y + ∑ j ∈ Finset.range J, ε_seq j * primBump (j + 1) (V_open y) := by
        dsimp only [P_J, F₀, primBump]
        rw [intervalIntegral.integral_add (μ := volume)
          (((annulusBump_contDiff 0).continuous).intervalIntegrable 0 (V_open y))
          ((hcont_sum (Finset.range J)).intervalIntegrable 0 (V_open y)),
          hint_sum]
      dsimp only [V]
      rw [htsum_C, htsum_H, hint_PJ, add_sub_assoc, add_sub_right_comm, ← Finset.sum_sub_distrib]
      have hsum_eq : (∑ j ∈ Finset.range J, (ε_seq j * C_int j - ε_seq j * H j y)) =
          ∑ j ∈ Finset.range J, ε_seq j * primBump (j + 1) (V_open y) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_sub, hH_val_eq]
      rw [hsum_eq]
      ring
    have hPJ_pos : 0 < P_J (V_open x) := by
      dsimp only [P_J]
      have h0_nn : 0 ≤ annulusBump 0 (V_open x) := annulusBump_nonneg 0 _
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J, ε_seq j * annulusBump (j + 1) (V_open x) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hε_pos j).le (annulusBump_nonneg (j + 1) _)
      rcases le_or_gt (V_open x) (1 / 2 : ℝ) with hsmall | hlarge
      · obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
          (V_open x) hVo_pos
        let S_j := {j : ℕ | (1 / 2 : ℝ) ^ (j + 2) ≤ V_open x}
        have hS_ne : S_j.Nonempty := ⟨j₀, by
          have h1 := hj₀ (j₀ + 2) (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
          exact h1.le⟩
        let j_star := Nat.find hS_ne
        have hj_star_ge : (1 / 2 : ℝ) ^ (j_star + 2) ≤ V_open x := Nat.find_spec hS_ne
        have hj_star_le : V_open x ≤ (1 / 2 : ℝ) ^ (j_star + 1) := by
          rcases eq_or_ne j_star 0 with h0 | hne
          · rw [h0]; norm_num; exact hsmall
          · have hlt := Nat.find_min hS_ne (show j_star - 1 < j_star by omega)
            simp only [S_j, Set.mem_ofPred_eq, not_le] at hlt
            have hsub : j_star - 1 + 2 = j_star + 1 := by omega
            rw [hsub] at hlt
            exact hlt.le
        have hj_star_lt_J : j_star < J := by
          by_contra hge
          have hpow1 : (1 / 2 : ℝ) ^ (j_star + 1) ≤ (1 / 2 : ℝ) ^ J :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
        have hterm_pos : 0 < ε_seq j_star * annulusBump (j_star + 1) (V_open x) := by
          rw [annulusBump_succ_eq_one_of_mem j_star hj_star_ge hj_star_le, mul_one]
          exact hε_pos j_star
        have hle_sum : ε_seq j_star * annulusBump (j_star + 1) (V_open x) ≤
            ∑ j ∈ Finset.range J, ε_seq j * annulusBump (j + 1) (V_open x) :=
          Finset.single_le_sum (fun j _ ↦ mul_nonneg (hε_pos j).le (annulusBump_nonneg (j + 1) _))
            (Finset.mem_range.mpr hj_star_lt_J)
        linarith
      · have h0_pos : 0 < annulusBump 0 (V_open x) := by
          dsimp only [annulusBump]
          exact Real.smoothTransition.pos_of_pos (by linarith)
        linarith
    have hd_int : HasDerivAt (fun t : ℝ ↦ tailConst + ∫ u in (0 : ℝ)..t, P_J u)
        (P_J (V_open x)) (V_open x) :=
      ((hPJ_cd.continuous.integral_hasStrictDerivAt 0 (V_open x)).hasDerivAt).const_add tailConst
    have hd_comp : HasFDerivAt (fun y ↦ tailConst + ∫ u in (0 : ℝ)..(V_open y), P_J u)
        (P_J (V_open x) • fderiv ℝ V_open x) x :=
      hd_int.comp_hasFDerivAt x ((hVopen_cd x hx).differentiableAt (by simp)).hasFDerivAt
    rw [inner_gradient_left, hev_eq.fderiv_eq, hd_comp.fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hg_neg := hVopen_grad x hx
    rw [inner_gradient_left] at hg_neg
    exact mul_neg_of_pos_of_neg hPJ_pos hg_neg
  exact ⟨V, hV_cd, hV_0, hV_pos, hV_sublevel, hV_grad⟩

end FlatRescaling

/-! ### 4. Wilson's Smooth Converse Lyapunov Theorem -/

section MainTheorems

variable {n : ℕ}

/-- **Wilson's Smooth Converse Lyapunov Theorem** (Wilson 1969; Bacciotti–Rosier 2005,
Theorem 2.4): if `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` of class `C^r`
(`1 ≤ r`) is forward-complete globally asymptotically stable (`ODE.IsForwardCompleteGAS`) at an
equilibrium `x₀`, then there exists a `C^∞`, coercive, positive-definite strict Lyapunov function
`V : EuclideanSpace ℝ (Fin n) → ℝ` (`ODE.IsSmoothLyapunovFor f x₀ V`). -/
theorem exists_isSmoothLyapunovFor_of_isForwardCompleteGAS {r : ℕ∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ r f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hgas : IsForwardCompleteGAS f x₀) :
    ∃ V : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothLyapunovFor f x₀ V := by
  let f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ f (x₀ + y)
  have hf₀ : ContDiff ℝ r f₀ := hf.comp (contDiff_const.add contDiff_id)
  have hgas₀ : IsForwardCompleteGAS f₀ 0 := isForwardCompleteGAS_shift_zero hgas
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := normalizedVectorField f₀
  have hg1 : ContDiff ℝ 1 g :=
    (contDiff_normalizedVectorField hf₀).of_le (WithTop.coe_le_coe.mpr hr)
  have hg_lip : ∀ x, ∃ ρ > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x ρ) :=
    forall_ball_lipschitz_normalizedVectorField hr hf₀
  have hg_bdd : ∀ x, ‖g x‖ ≤ 1 := norm_normalizedVectorField_le_one f₀
  have hgas_g : IsForwardCompleteGAS g 0 := isForwardCompleteGAS_normalizedVectorField hr hf₀ hgas₀
  obtain ⟨V_g, hV_g⟩ :=
    exists_isSmoothLyapunovFor_of_isForwardCompleteGAS_normalized hg1 hg_lip hg_bdd hgas_g
  have hV_f₀ : IsSmoothLyapunovFor f₀ 0 V_g := isSmoothLyapunovFor_of_normalizedVectorField hV_g
  exact ⟨fun x ↦ V_g (x - x₀), isSmoothLyapunovFor_of_shift_zero hV_f₀⟩

/-- Characterization of forward-complete global asymptotic stability for `C^r` (`1 ≤ r`)
autonomous vector fields on `EuclideanSpace ℝ (Fin n)` by the existence of a `C^∞` strict
Lyapunov function. -/
theorem isForwardCompleteGAS_iff_exists_isSmoothLyapunovFor {r : ℕ∞} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ r f)
    {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsForwardCompleteGAS f x₀ ↔
      ∃ V : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothLyapunovFor f x₀ V :=
  ⟨exists_isSmoothLyapunovFor_of_isForwardCompleteGAS hr hf,
    fun ⟨_, hV⟩ ↦ IsForwardCompleteGAS.of_isSmoothLyapunovFor
      (hf.of_le (WithTop.coe_le_coe.mpr hr)) hV⟩

end MainTheorems

/-! ### 5. Base-Case Witness and Sharpness Counterexamples -/

section Witnesses

/-- Active witness: the linear contraction `f(x) = -x` on `EuclideanSpace ℝ (Fin 1)` is
forward-complete globally asymptotically stable at `0` and admits a `C^∞` strict Lyapunov
function via `ODE.exists_isSmoothLyapunovFor_of_isForwardCompleteGAS`. -/
theorem exists_isSmoothLyapunovFor_neg_id :
    ∃ V : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsSmoothLyapunovFor (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) 0 V := by
  have hV_quad : IsSmoothLyapunovFor (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) 0
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) := by
    refine ⟨contDiff_id.norm_sq ℝ, by simp, fun x hx ↦ sq_pos_of_pos (norm_pos_iff.mpr hx),
      fun c _ ↦ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1))
        (Real.sqrt c + 1)).of_isClosed_subset
        (isClosed_le (continuous_norm.pow 2) continuous_const) fun x hx ↦ ?_,
      fun x hx ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hle : ‖x‖ ≤ Real.sqrt c :=
        (Real.sqrt_sq (norm_nonneg x)) ▸ Real.sqrt_le_sqrt hx
      linarith
    · have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ x) x := by
        refine ((hasFDerivAt_id x).norm_sq).congr_fderiv ?_
        ext v
        simp [nsmul_eq_mul]
      rw [inner_gradient_left, hd.fderiv]
      simp only [smul_apply, innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq,
        smul_eq_mul]
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]
  exact exists_isSmoothLyapunovFor_of_isForwardCompleteGAS le_rfl contDiff_id.neg
    (IsForwardCompleteGAS.of_isSmoothLyapunovFor contDiff_id.neg hV_quad)

/-- Sharpness witness: the zero vector field `f(x) = 0` on `EuclideanSpace ℝ (Fin 1)` is
Lyapunov stable at `0` without being attractive and admits no strict Lyapunov function. -/
theorem not_exists_isSmoothLyapunovFor_zero :
    ¬ ∃ V : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsSmoothLyapunovFor
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 V := by
  rintro ⟨V, hV⟩
  have hx₁ : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h0; have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0; simp at h
  have hneg := hV.inner_gradient_neg hx₁
  simp at hneg

/-- Sharpness witness: the non-vanishing constant vector field `f(x) = 1` on
`EuclideanSpace ℝ (Fin 1)` admits no smooth Lyapunov function at `0`. -/
theorem not_exists_isSmoothLyapunovFor_one :
    ¬ ∃ V : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsSmoothLyapunovFor
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (1 : ℝ)) 0 V := by
  rintro ⟨V, hV⟩
  have h0 := (IsForwardCompleteGAS.of_isSmoothLyapunovFor contDiff_const hV).apply_eq_zero
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  simp at h

end Witnesses

end ODE
