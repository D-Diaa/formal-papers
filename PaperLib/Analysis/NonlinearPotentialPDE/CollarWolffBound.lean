/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.CollarWolffLower

import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMollify
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral

/-!
# Dyadic Wolff Potential Bound for Continuous $k$-Hessian Dirichlet Solutions

Dyadic telescoping and passage to continuous weak Dirichlet solutions for the Trudinger–Wang
lower Wolff potential estimate, building on `TauCeti.PDE.integral_kHessianOp_ball_half_le`.

## Main declarations

* `TauCeti.PDE.wolff_integral_le_ballOsc_smooth`
* `TauCeti.PDE.liminf_measure_ball_ge_of_tendstoVaguelyOn`
* `TauCeti.PDE.wolff_integral_le_ballOsc_of_dirichletSol`
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal Matrix.Norms.Operator NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

section CollarWolffBound

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private lemma hessianMatrix_congr_eventuallyEq_b {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    euclidHessian f x = euclidHessian g x := by
  ext i j
  simp only [euclidHessian_apply]
  have hfd : (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
  rw [hfd.fderiv_eq]

private lemma continuous_kHessianOp_b {k : ℕ} {w : E → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (fun x ↦ kHessianOp k w x) := by
  have heq : (fun x ↦ kHessianOp k w x) = fun x ↦ elemSymmMatrix k (euclidHessian w x) :=
    funext fun x ↦ kHessianOp_def k w x
  rw [heq]
  have hhess : Continuous (euclidHessian w) :=
    continuousOn_univ.mp
      (contDiffOn_hessianMatrix (n := 0) isOpen_univ hw.contDiffOn).continuousOn
  exact (contDiff_elemSymmMatrix (N := n + 1) (r := (0 : WithTop ℕ∞)) k).continuous.comp hhess

/-! ### 4. Dyadic Telescoping and Weak Dirichlet Lower Wolff Bound -/

/-- **Smooth Lower Wolff Potential Bound**: for `h ∈ C³` with $k$-admissible Hessian on
$B(x_0, 8 R_0)$ ($1 \le k \le n + 1$), the truncated Wolff potential of $F_k[h]\,dx$ up to scale
$R_0$ is bounded by a dimensional constant times `collarBallOsc h x₀ (8 * R₀)`. -/
theorem wolff_integral_le_ballOsc_smooth (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ (x₀ : E) {R₀ : ℝ}, 0 < R₀ →
        ∀ {h : E → ℝ}, ContDiff ℝ 3 h →
          (∀ x ∈ Metric.ball x₀ (8 * R₀), IsKAdmissibleMatrix k (euclidHessian h x)) →
          TauCeti.truncatedWolffPotential
            (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k h x))
            (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) R₀ x₀ ≤
            ENNReal.ofReal (C_w * collarBallOsc h x₀ (8 * R₀)) := by
  obtain ⟨C_one, hC_one_pos, hOne⟩ := integral_kHessianOp_ball_half_le k hk1 hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_pow_pos : (0 : ℝ) < (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) := by positivity
  set C_dy : ℝ :=
    (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) * C_one * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ))
  have hCdy_pos : 0 < C_dy := by positivity
  set C_w : ℝ := 2 * C_dy ^ ((1 : ℝ) / (k : ℝ))
  refine ⟨C_w, by positivity, ?_⟩
  intro x₀ R₀ hR₀ h hh_cd hh_adm
  let μ_h : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k h x)
  let α : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1)
  let p : ℝ := (k : ℝ) + 1
  let s : ℝ := ((n + 1 : ℕ) : ℝ)
  have hαp_s : α * p - s = 2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ) := by
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [α, p, s]; field_simp [hk1_ne]
  have hp_sub : 1 / (p - 1) = (1 : ℝ) / (k : ℝ) := by
    dsimp only [p]; ring_nf
  have hIoc_eq : Ioc (0 : ℝ) R₀ = ⋃ m : ℕ, Ioc (R₀ / (2 : ℝ) ^ (m + 1)) (R₀ / (2 : ℝ) ^ m) := by
    ext r
    simp only [mem_Ioc, mem_iUnion]
    constructor
    · rintro ⟨hr0, hrR⟩
      have ht : Tendsto (fun m : ℕ ↦ R₀ / (2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (2 : ℝ)⁻¹ < 1)) |>.congr (fun m ↦ by rw [inv_pow, div_eq_mul_inv])
      obtain ⟨N₀, hN₀⟩ := (ht.eventually (eventually_lt_nhds hr0)).exists
      have hnonempty : {m : ℕ | R₀ / (2 : ℝ) ^ (m + 1) < r}.Nonempty :=
        ⟨N₀, lt_of_le_of_lt
          (div_le_div_of_nonneg_left hR₀.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ N₀))) hN₀⟩
      let m := Nat.find hnonempty
      refine ⟨m, Nat.find_spec hnonempty, ?_⟩
      by_cases hm0 : m = 0
      · simpa [hm0] using hrR
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hm_lt : m' < Nat.find hnonempty := by
          change m' < m; rw [hm']; exact Nat.lt_succ_self m'
        rw [hm']
        exact not_lt.mp (Nat.find_min hnonempty hm_lt)
    · rintro ⟨m, hlo, hhi⟩
      refine ⟨lt_trans (by positivity) hlo, hhi.trans ?_⟩
      exact div_le_self hR₀.le (one_le_pow₀ (by norm_num))
  have hpair_lt : ∀ ⦃i j : ℕ⦄, i < j →
      Disjoint (Ioc (R₀ / (2 : ℝ) ^ (i + 1)) (R₀ / (2 : ℝ) ^ i))
        (Ioc (R₀ / (2 : ℝ) ^ (j + 1)) (R₀ / (2 : ℝ) ^ j)) := by
    intro i j hlt
    rw [Set.disjoint_left]
    intro r hri hrj
    have h1 : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
    have h2 : R₀ / (2 : ℝ) ^ j ≤ R₀ / (2 : ℝ) ^ (i + 1) :=
      div_le_div_of_nonneg_left hR₀.le (by positivity) h1
    linarith [hri.1, hrj.2]
  have hpair : Pairwise (Function.onFun Disjoint fun m : ℕ ↦
      Ioc (R₀ / (2 : ℝ) ^ (m + 1)) (R₀ / (2 : ℝ) ^ m)) := by
    intro i j hij
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exact hpair_lt hlt
    · exact (hij rfl).elim
    · exact (hpair_lt hgt).symm
  have hmeas_Ioc : ∀ m : ℕ, MeasurableSet (Ioc (R₀ / (2 : ℝ) ^ (m + 1)) (R₀ / (2 : ℝ) ^ m)) :=
    fun _ ↦ measurableSet_Ioc
  rw [TauCeti.truncatedWolffPotential_def, hIoc_eq,
    lintegral_iUnion hmeas_Ioc hpair]
  -- Bound each dyadic term by `ENNReal.ofReal (C_dy ^ (1 / k) * (g m - g (m + 2)))`
  let g : ℕ → ℝ := fun m ↦ collarBallSup h x₀ (8 * (R₀ / (2 : ℝ) ^ m))
  have hstep : ∀ m : ℕ,
      (∫⁻ r in Ioc (R₀ / (2 : ℝ) ^ (m + 1)) (R₀ / (2 : ℝ) ^ m),
        TauCeti.wolffIntegrand μ_h α p s x₀ r) ≤
      ENNReal.ofReal (C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2))) := fun m ↦ by
    set R_m : ℝ := R₀ / (2 : ℝ) ^ m
    have hRm_pos : 0 < R_m := by positivity
    have h2Rm_pos : 0 < 2 * R_m := by positivity
    have hsub_ball : Metric.ball x₀ (4 * (2 * R_m)) ⊆ Metric.ball x₀ (8 * R₀) :=
      Metric.ball_subset_ball (by
        calc 4 * (2 * (R₀ / (2 : ℝ) ^ m)) = 8 * R₀ / (2 : ℝ) ^ m := by ring
          _ ≤ 8 * R₀ := div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
    have hOne_m := hOne x₀ h2Rm_pos hh_cd (fun x hx ↦ hh_adm x (hsub_ball hx))
    have hhalf_eq : (2 * R_m) / 2 = R_m := by ring
    have hsup_eq : collarBallSup h x₀ (4 * (2 * R_m)) - collarBallSup h x₀ (2 * R_m) =
        g m - g (m + 2) := by
      have h1 : 4 * (2 * R_m) = 8 * (R₀ / (2 : ℝ) ^ m) := by ring
      have h2 : 2 * R_m = 8 * (R₀ / (2 : ℝ) ^ (m + 2)) := by
        rw [pow_add, pow_two]; dsimp only [R_m]; ring
      rw [h1, h2]
    rw [hhalf_eq, hsup_eq] at hOne_m
    have hSk_nn : ∀ x ∈ Metric.ball x₀ R_m, 0 ≤ kHessianOp k h x := fun x hx ↦ by
      rw [kHessianOp_def]
      have hx8 : x ∈ Metric.ball x₀ (8 * R₀) :=
        hsub_ball (Metric.ball_subset_ball (by linarith) hx)
      exact ((isKAdmissibleMatrix_iff k _).mp (hh_adm x hx8)).2 k hk1 le_rfl
    have hInt_m : IntegrableOn (fun x ↦ kHessianOp k h x) (Metric.ball x₀ R_m) :=
      ((continuous_kHessianOp_b (hh_cd.of_le (by norm_num))).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ R_m)).mono_set Metric.ball_subset_closedBall
    have hμ_m : μ_h (Metric.ball x₀ R_m) =
        ENNReal.ofReal (∫ x in Metric.ball x₀ R_m, kHessianOp k h x) := by
      dsimp only [μ_h]
      rw [withDensity_apply _ measurableSet_ball,
        ofReal_integral_eq_lintegral_ofReal hInt_m
          ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hSk_nn))]
    have hgm_nn : 0 ≤ g m - g (m + 2) := sub_nonneg.mpr
      (collarBallSup_mono hh_cd.continuous (by positivity) (by
        have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr))
    have hCdy_prod : (∫ x in Metric.ball x₀ R_m, kHessianOp k h x) *
          ((2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) * R_m ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ))) ≤
        C_dy * (g m - g (m + 2)) ^ k := by
      have hrpow_mul : R_m ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) *
            R_m ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) = 1 := by
        rw [← Real.rpow_add hRm_pos, show (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) +
          (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) = 0 by ring, Real.rpow_zero]
      have h2_mul : (2 * R_m) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) =
          (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) *
            R_m ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) :=
        Real.mul_rpow (by positivity) hRm_pos.le
      calc (∫ x in Metric.ball x₀ R_m, kHessianOp k h x) *
            ((2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) * R_m ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)))
          ≤ (C_one * (2 * R_m) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * (g m - g (m + 2)) ^ k) *
              ((2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) * R_m ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hOne_m (by positivity)
        _ = ((2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) * C_one *
              (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ))) *
              (R_m ^ (((n + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) *
                R_m ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ))) * (g m - g (m + 2)) ^ k := by
            rw [h2_mul]; ring
        _ = C_dy * (g m - g (m + 2)) ^ k := by rw [hrpow_mul, mul_one]
    have hrpow_k : (C_dy * (g m - g (m + 2)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) =
        C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2)) := by
      rw [Real.mul_rpow hCdy_pos.le (pow_nonneg hgm_nn k), ← Real.rpow_natCast,
        ← Real.rpow_mul hgm_nn, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    have hpt : ∀ r ∈ Ioc (R₀ / (2 : ℝ) ^ (m + 1)) R_m,
        TauCeti.wolffIntegrand μ_h α p s x₀ r ≤
          ENNReal.ofReal (C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2))) /
            ENNReal.ofReal (R_m / 2) := fun r ⟨hr_lo, hr_hi⟩ ↦ by
      have hr_lo' : R_m / 2 < r := by
        simpa only [R_m, pow_succ, ← div_div] using hr_lo
      have hr_pos : 0 < r := lt_trans (by positivity) hr_lo'
      have hball_r : μ_h (Metric.ball x₀ r) ≤ μ_h (Metric.ball x₀ R_m) :=
        measure_mono (Metric.ball_subset_ball hr_hi)
      have hr_pow : r ^ (α * p - s) ≤
          (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) * R_m ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
        rw [hαp_s, Real.rpow_sub hr_pos, Real.rpow_sub hRm_pos]
        have hnum : r ^ (2 * (k : ℝ)) ≤ R_m ^ (2 * (k : ℝ)) :=
          Real.rpow_le_rpow hr_pos.le hr_hi (by positivity)
        have hden : (R_m / 2) ^ ((n + 1 : ℕ) : ℝ) ≤ r ^ ((n + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow (by positivity) hr_lo'.le (by positivity)
        have hden_eq : (R_m / 2) ^ ((n + 1 : ℕ) : ℝ) =
            R_m ^ ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) :=
          Real.div_rpow hRm_pos.le (by positivity) _
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc r ^ (2 * (k : ℝ)) * (r ^ ((n + 1 : ℕ) : ℝ))⁻¹
            ≤ R_m ^ (2 * (k : ℝ)) * ((R_m / 2) ^ ((n + 1 : ℕ) : ℝ))⁻¹ :=
              mul_le_mul hnum (inv_anti₀ (by positivity) hden) (by positivity) (by positivity)
          _ = (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) *
                (R_m ^ (2 * (k : ℝ)) * (R_m ^ ((n + 1 : ℕ) : ℝ))⁻¹) := by
              rw [hden_eq, inv_div]; ring
      have hnum_enn : μ_h (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (α * p - s)) ≤
          ENNReal.ofReal (C_dy * (g m - g (m + 2)) ^ k) := by
        calc μ_h (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (α * p - s))
            ≤ ENNReal.ofReal (∫ x in Metric.ball x₀ R_m, kHessianOp k h x) *
                ENNReal.ofReal ((2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) *
                  R_m ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ))) :=
              mul_le_mul' (hμ_m ▸ hball_r) (ENNReal.ofReal_le_ofReal hr_pow)
          _ = ENNReal.ofReal ((∫ x in Metric.ball x₀ R_m, kHessianOp k h x) *
                ((2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) * R_m ^ (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)))) := by
              rw [← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_ball hSk_nn)]
          _ ≤ ENNReal.ofReal (C_dy * (g m - g (m + 2)) ^ k) :=
              ENNReal.ofReal_le_ofReal hCdy_prod
      have hg_sub_nn : 0 ≤ g m - g (m + 2) := by
        refine sub_nonneg.mpr (collarBallSup_mono hh_cd.continuous (by positivity) ?_)
        have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr
      rw [TauCeti.wolffIntegrand_def, hp_sub]
      refine ENNReal.div_le_div ?_ (ENNReal.ofReal_le_ofReal hr_lo'.le)
      calc (μ_h (Metric.ball x₀ r) * ENNReal.ofReal (r ^ (α * p - s))) ^ ((1 : ℝ) / (k : ℝ))
          ≤ (ENNReal.ofReal (C_dy * (g m - g (m + 2)) ^ k)) ^ ((1 : ℝ) / (k : ℝ)) :=
            ENNReal.rpow_le_rpow hnum_enn (by positivity)
        _ = ENNReal.ofReal ((C_dy * (g m - g (m + 2)) ^ k) ^ ((1 : ℝ) / (k : ℝ))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg hCdy_pos.le (pow_nonneg hg_sub_nn _)) (by positivity)]
        _ = ENNReal.ofReal (C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2))) := by
            rw [hrpow_k]
    have hvol : volume (Ioc (R₀ / (2 : ℝ) ^ (m + 1)) R_m) = ENNReal.ofReal (R_m / 2) := by
      rw [Real.volume_Ioc]
      congr 1
      dsimp only [R_m]; rw [pow_succ]; ring
    calc (∫⁻ r in Ioc (R₀ / (2 : ℝ) ^ (m + 1)) R_m,
          TauCeti.wolffIntegrand μ_h α p s x₀ r)
        ≤ ∫⁻ _ in Ioc (R₀ / (2 : ℝ) ^ (m + 1)) R_m,
            ENNReal.ofReal (C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2))) /
              ENNReal.ofReal (R_m / 2) :=
          setLIntegral_mono' measurableSet_Ioc fun r hr ↦ hpt r hr
      _ = (ENNReal.ofReal (C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2))) /
            ENNReal.ofReal (R_m / 2)) * volume (Ioc (R₀ / (2 : ℝ) ^ (m + 1)) R_m) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2))) := by
          rw [hvol, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel
            (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, mul_one]
  -- Telescoping sum over even and odd indices
  refine ENNReal.tsum_le_of_sum_range_le fun N₁ ↦ ?_
  · have hle_2N : N₁ ≤ 2 * N₁ := by omega
    have hfin_sum : ∑ m ∈ Finset.range (2 * N₁),
          (∫⁻ r in Ioc (R₀ / (2 : ℝ) ^ (m + 1)) (R₀ / (2 : ℝ) ^ m),
            TauCeti.wolffIntegrand μ_h α p s x₀ r) ≤
        ENNReal.ofReal (C_w * collarBallOsc h x₀ (8 * R₀)) := by
      have hterm_le : ∀ m ∈ Finset.range (2 * N₁),
          (∫⁻ r in Ioc (R₀ / (2 : ℝ) ^ (m + 1)) (R₀ / (2 : ℝ) ^ m),
            TauCeti.wolffIntegrand μ_h α p s x₀ r) ≤
          ENNReal.ofReal (C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2))) := fun m _ ↦ hstep m
      have hgm_nn : ∀ m : ℕ, 0 ≤ C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2)) := fun m ↦ by
        refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
        refine collarBallSup_mono hh_cd.continuous (by positivity) ?_
        have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr
      have hreal_sum : ∑ m ∈ Finset.range (2 * N₁),
            C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2)) ≤
          C_w * collarBallOsc h x₀ (8 * R₀) := by
        have hsplit : ∑ m ∈ Finset.range (2 * N₁), (g m - g (m + 2)) =
            (∑ j ∈ Finset.range N₁, (g (2 * j) - g (2 * (j + 1)))) +
              ∑ j ∈ Finset.range N₁, (g (2 * j + 1) - g (2 * (j + 1) + 1)) := by
          clear hle_2N hterm_le hgm_nn hstep
          induction N₁ with
          | zero => simp
          | succ m ih =>
            rw [show 2 * (m + 1) = 2 * m + 2 by ring,
              Finset.sum_range_succ, Finset.sum_range_succ, ih,
              Finset.sum_range_succ, Finset.sum_range_succ]
            simp only [show 2 * m + 1 + 2 = 2 * m + 3 by ring,
              show 2 * (m + 1) = 2 * m + 2 by ring]
            ring
        have htel_even : ∑ j ∈ Finset.range N₁, (g (2 * j) - g (2 * (j + 1))) =
            g 0 - g (2 * N₁) := by
          have h := Finset.sum_range_sub' (fun j ↦ g (2 * j)) N₁
          simpa using h
        have htel_odd : ∑ j ∈ Finset.range N₁, (g (2 * j + 1) - g (2 * (j + 1) + 1)) =
            g 1 - g (2 * N₁ + 1) := by
          have h := Finset.sum_range_sub' (fun j ↦ g (2 * j + 1)) N₁
          simpa using h
        have hg0_le : g 0 ≤ collarBallSup h x₀ (8 * R₀) := by
          dsimp only [g]; simp
        have hg1_le : g 1 ≤ collarBallSup h x₀ (8 * R₀) :=
          collarBallSup_mono hh_cd.continuous (by positivity) (by linarith)
        have hinf_le : ∀ m, collarBallInf h x₀ (8 * R₀) ≤ g m := fun m ↦
          (collarBallInf_le hh_cd.continuous (Metric.mem_closedBall_self (by positivity))).trans
            (le_collarBallSup hh_cd.continuous (Metric.mem_closedBall_self (by positivity)))
        have hsum_bd : ∑ m ∈ Finset.range (2 * N₁), (g m - g (m + 2)) ≤
            2 * collarBallOsc h x₀ (8 * R₀) := by
          rw [hsplit, htel_even, htel_odd]
          rw [collarBallOsc_def]
          linarith [hg0_le, hg1_le, hinf_le (2 * N₁), hinf_le (2 * N₁ + 1)]
        rw [← Finset.mul_sum]
        calc C_dy ^ ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.range (2 * N₁), (g m - g (m + 2))
            ≤ C_dy ^ ((1 : ℝ) / (k : ℝ)) * (2 * collarBallOsc h x₀ (8 * R₀)) :=
              mul_le_mul_of_nonneg_left hsum_bd (by positivity)
          _ = C_w * collarBallOsc h x₀ (8 * R₀) := by dsimp only [C_w]; ring
      calc ∑ m ∈ Finset.range (2 * N₁),
            (∫⁻ r in Ioc (R₀ / (2 : ℝ) ^ (m + 1)) (R₀ / (2 : ℝ) ^ m),
              TauCeti.wolffIntegrand μ_h α p s x₀ r)
          ≤ ∑ m ∈ Finset.range (2 * N₁),
              ENNReal.ofReal (C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2))) :=
            Finset.sum_le_sum hterm_le
        _ = ENNReal.ofReal (∑ m ∈ Finset.range (2 * N₁),
              C_dy ^ ((1 : ℝ) / (k : ℝ)) * (g m - g (m + 2))) :=
            (ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hgm_nn m)).symm
        _ ≤ ENNReal.ofReal (C_w * collarBallOsc h x₀ (8 * R₀)) :=
            ENNReal.ofReal_le_ofReal hreal_sum
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono hle_2N)).trans hfin_sum

/-- Vague lower semicontinuity on open balls inside $\Omega$: if $\mu_m \rightharpoonup \mu$
vaguely on open $\Omega$, then for any open ball $B(x_0, r) \subseteq \Omega$,
$\mu(B(x_0, r)) \le \liminf_m \mu_m(B(x_0, r))$. -/
theorem liminf_measure_ball_ge_of_tendstoVaguelyOn
    {Ω : Set E} {μSeq : ℕ → Measure E} {μ : Measure E}
    (hμSeq_fin : ∀ m, ∀ L : Set E, IsCompact L → L ⊆ Ω → μSeq m L < ⊤)
    (hμ_fin : ∀ L : Set E, IsCompact L → L ⊆ Ω → μ L < ⊤)
    (hvague : TendstoVaguelyOn Ω μSeq μ)
    {x₀ : E} {r : ℝ} (hball : Metric.ball x₀ r ⊆ Ω) :
    μ (Metric.ball x₀ r) ≤ Filter.liminf (fun m ↦ μSeq m (Metric.ball x₀ r)) atTop := by
  by_cases hr : r ≤ 0
  · rw [Metric.ball_eq_empty.mpr hr, measure_empty]; exact bot_le
  have hr_pos : 0 < r := not_le.mp hr
  have hsup_eq : μ (Metric.ball x₀ r) =
      ⨆ (s : ℝ) (_ : 0 < s) (_ : s < r), μ (Metric.closedBall x₀ s) := by
    refine le_antisymm ?_ (iSup₂_le fun s hs ↦ iSup_le fun hsr ↦
      measure_mono (Metric.closedBall_subset_ball hsr))
    have hinc : ⋃ m : ℕ, Metric.closedBall x₀ (r * (1 - (1 / 2 : ℝ) ^ (m + 1))) =
        Metric.ball x₀ r := by
      ext x
      simp only [mem_iUnion, mem_closedBall, mem_ball]
      constructor
      · rintro ⟨m, hm⟩
        have hlt : r * (1 - (1 / 2 : ℝ) ^ (m + 1)) < r := by
          have : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
          nlinarith
        exact hm.trans_lt hlt
      · intro hx
        have ht : Tendsto (fun m : ℕ ↦ r * (1 - (1 / 2 : ℝ) ^ (m + 1))) atTop (𝓝 r) := by
          have h2 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (tendsto_add_atTop_nat 1)
          simpa only [sub_zero, mul_one] using
            (tendsto_const_nhds (x := r)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)
        obtain ⟨m, hm⟩ := (ht.eventually (eventually_gt_nhds hx)).exists
        exact ⟨m, hm.le⟩
    have hmono_cb : Monotone (fun m : ℕ ↦ Metric.closedBall x₀ (r * (1 - (1 / 2 : ℝ) ^ (m + 1)))) :=
      fun a b hab ↦ Metric.closedBall_subset_closedBall (by
        have : (1 / 2 : ℝ) ^ (b + 1) ≤ (1 / 2 : ℝ) ^ (a + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        nlinarith)
    rw [← hinc, hmono_cb.measure_iUnion]
    refine iSup_le fun m ↦ ?_
    have hs_pos : 0 < r * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
      have : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 1 m)
      norm_num at this
      nlinarith
    have hs_lt : r * (1 - (1 / 2 : ℝ) ^ (m + 1)) < r := by
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
      nlinarith
    exact le_iSup₂_of_le (r * (1 - (1 / 2 : ℝ) ^ (m + 1))) hs_pos
      (le_iSup_of_le hs_lt le_rfl)
  rw [hsup_eq]
  refine iSup₂_le fun s hs ↦ iSup_le fun hsr ↦ ?_
  have hKc : IsCompact (Metric.closedBall x₀ s) := isCompact_closedBall x₀ s
  have hKV : Metric.closedBall x₀ s ⊆ Metric.ball x₀ r := Metric.closedBall_subset_ball hsr
  obtain ⟨χ, hχ1, hχcomp, hχsub, hχrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKc Metric.isOpen_ball hKV
  let φ : C_c(E, ℝ) := ⟨χ, hχcomp⟩
  have hφ_int : ∀ {η : Measure E},
      (∀ L, IsCompact L → L ⊆ Ω → η L < ⊤) → Integrable φ (η.restrict Ω) := fun {η} hη ↦ by
    refine ⟨φ.continuous.aestronglyMeasurable, ?_⟩
    have hpt : ∀ x, ‖φ x‖ₑ ≤ (tsupport φ).indicator (1 : E → ℝ≥0∞) x := fun x ↦ by
      by_cases hx : x ∈ tsupport φ
      · rw [Set.indicator_of_mem hx, Pi.one_apply, show φ x = χ x from rfl,
          Real.eNorm_eq_ofReal (hχrange x).1]
        exact ENNReal.ofReal_le_one.mpr (hχrange x).2
      · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, eNorm_zero]
    exact ((lintegral_mono_set (Set.subset_univ Ω)).trans ((lintegral_mono hpt).trans_eq
      (by simp [lintegral_indicator (isClosed_tsupport _).measurableSet]))).trans_lt
      (hη _ φ.hasCompactSupport (hχsub.trans hball))
  have hK_le : μ (Metric.closedBall x₀ s) ≤ ENNReal.ofReal (∫ x in Ω, φ x ∂μ) := by
    have hlint := (ofReal_integral_eq_lintegral_ofReal (hφ_int hμ_fin)
      (Eventually.of_forall fun x ↦ (hχrange x).1) (μ := μ.restrict Ω)).symm
    rw [← hlint]
    exact (by simp : μ (Metric.closedBall x₀ s) =
        ∫⁻ _ in Metric.closedBall x₀ s, (1 : ℝ≥0∞) ∂μ).trans_le
      ((setLIntegral_mono' hKc.measurableSet fun x hx ↦ by
        rw [show φ x = 1 from hχ1 hx, ENNReal.ofReal_one]).trans
        (lintegral_mono_set (hKV.trans hball)))
  have hB_ge : ∀ m, ENNReal.ofReal (∫ x in Ω, φ x ∂(μSeq m)) ≤ μSeq m (Metric.ball x₀ r) :=
    fun m ↦ by
      have hlint := (ofReal_integral_eq_lintegral_ofReal (hφ_int (hμSeq_fin m))
        (Eventually.of_forall fun x ↦ (hχrange x).1) (μ := (μSeq m).restrict Ω)).symm
      rw [← hlint]
      have hpt : ∀ x, ENNReal.ofReal (φ x) ≤ (Metric.ball x₀ r).indicator (1 : E → ℝ≥0∞) x :=
        fun x ↦ by
          by_cases hx : x ∈ Metric.ball x₀ r
          · rw [Set.indicator_of_mem hx, Pi.one_apply]
            exact ENNReal.ofReal_le_one.mpr (hχrange x).2
          · rw [Set.indicator_of_notMem hx,
              show φ x = 0 from image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχsub h),
              ENNReal.ofReal_zero]
      exact (lintegral_mono_set (Set.subset_univ Ω)).trans ((lintegral_mono hpt).trans_eq
        (by simp [lintegral_indicator Metric.isOpen_ball.measurableSet]))
  have htend : Tendsto (fun m ↦ ENNReal.ofReal (∫ x in Ω, φ x ∂(μSeq m))) atTop
      (𝓝 (ENNReal.ofReal (∫ x in Ω, φ x ∂μ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendstoVaguelyOn_iff ..).mp hvague φ (hχsub.trans hball))
  calc μ (Metric.closedBall x₀ s)
      ≤ ENNReal.ofReal (∫ x in Ω, φ x ∂μ) := hK_le
    _ = Filter.liminf (fun m ↦ ENNReal.ofReal (∫ x in Ω, φ x ∂(μSeq m))) atTop :=
        htend.liminf_eq.symm
    _ ≤ Filter.liminf (fun m ↦ μSeq m (Metric.ball x₀ r)) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hB_ge)

/-- **Lower Wolff Potential Estimate for Continuous Dirichlet Solutions**: for a continuous
finite $k$-Hessian Dirichlet solution $\bar{v}$ of $F_k[-\bar{v}] = \bar{\nu}$ on a bounded
uniformly $(k-1)$-convex $C^2$ domain $\Omega \subseteq \mathbb{R}^{n+1}$ ($1 \le k \le n+1$),
on any ball $B(x_0, 9 R_0) \Subset \Omega$ where $\bar{v}$ is finite and continuous,
$$\mathcal{W}_{2k/(k+1),\, k+1,\, n+1}^{\bar{\nu}|_\Omega,\, R_0}(x_0)
  \le C_w(n, k)\, \mathrm{osc}_{\overline{B(x_0, 8 R_0)}} \bar{v}.$$ -/
theorem wolff_integral_le_ballOsc_of_dirichletSol (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ {Ω : Set E}, IsUniformlyKMinusOneConvexDomain k Ω →
        ∀ {μOp : (E → EReal) → Measure E}, IsTrudingerWangMeasureOp k Ω μOp →
        ∀ {νBar : Measure E} {vBar : E → EReal},
        IsKHessianDirichletSol k Ω μOp νBar vBar →
        ∀ {x₀ : E} {R₀ : ℝ}, 0 < R₀ →
        Metric.closedBall x₀ (9 * R₀) ⊆ Ω →
        (∀ x ∈ Metric.closedBall x₀ (9 * R₀), vBar x ≠ ⊥ ∧ vBar x ≠ ⊤) →
        ContinuousOn (fun x ↦ (vBar x).toReal) (Metric.closedBall x₀ (9 * R₀)) →
        TauCeti.truncatedWolffPotential (νBar.restrict Ω)
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) ((n + 1 : ℕ) : ℝ) R₀ x₀ ≤
          ENNReal.ofReal (C_w * collarBallOsc (fun x ↦ (vBar x).toReal) x₀ (8 * R₀)) := by
  obtain ⟨C_w, hCw_pos, hsmooth⟩ := wolff_integral_le_ballOsc_smooth k hk1 hkN
  refine ⟨C_w, hCw_pos, ?_⟩
  intro Ω hΩ μOp hTW νBar vBar hsol x₀ R₀ hR₀ hball_sub hvBar_fin hvBar_cont
  let V : E → EReal := -vBar
  have hsol' := (isKHessianDirichletSol_iff k Ω μOp νBar vBar).mp hsol
  have hV_phi : V ∈ PhiKSubharmonic k Ω := hsol'.2.1
  have hV_sub : IsKSubharmonicOn k Ω V := ((mem_phiKSubharmonic_iff V).mp hV_phi).1
  have hV_nonpos : ∀ x ∈ Ω, V x ≤ 0 := fun x hx ↦ by
    simpa only [V, Pi.neg_apply, neg_zero] using EReal.neg_le_neg_iff.mpr (hsol'.1 x hx)
  have hV_bdry : ContinuousNearBoundaryZero Ω (-V) := by
    simpa only [V, neg_neg] using hsol'.2.2.1
  obtain ⟨W₀, Ψ, _, hW₀_sub, hΨ_c2, hΨ_neg, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨_, ψSeq, δSeq, _, hδ_pos, hδ_lim, hψ_c2, hψ_nonpos, _, hψ_adm, hψ_pt,
      hψ_moll, _⟩ :=
    exists_c2_approx_of_continuousNearBoundaryZero hk1 hkN hΩ hW₀_sub hΨ_c2 hΨ_neg hΨ_zero hΨ_adm
      hV_sub hV_nonpos hV_bdry
  have hψ_phi : ∀ j, (fun x ↦ (ψSeq j x : EReal)) ∈ PhiKSubharmonic k Ω := fun j ↦
    (mem_phiKSubharmonic_iff _).mpr
      ⟨isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN hΩ.isOpen (hψ_c2 j).contDiffOn
          (hψ_adm j),
        let ⟨x, hx⟩ := hΩ.nonempty; ⟨x, hx, EReal.coe_ne_bot _⟩⟩
  let μSeq : ℕ → Measure E := fun j ↦
    volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k (ψSeq j) x)
  have hμSeq_eq : ∀ j, (μOp (fun x ↦ (ψSeq j x : EReal))).restrict Ω = (μSeq j).restrict Ω :=
    fun j ↦ hTW.classical_consistent (hψ_phi j) (hψ_c2 j).contDiffOn (fun _ _ ↦ rfl)
  have hμSeq_vague : TendstoVaguelyOn Ω μSeq νBar :=
    (tendstoVaguelyOn_congr_restrict hμSeq_eq hsol'.2.2.2).mp
      (hTW.tendstoVaguelyOn hψ_phi hV_phi
        (fun K _ hKΩ ↦ ⟨0, fun j x hx ↦ EReal.coe_le_coe_iff.mpr (hψ_nonpos j x (hKΩ hx))⟩)
        ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (Eventually.of_forall hψ_pt)))
  have hνBar_fin : ∀ L : Set E, IsCompact L → L ⊆ Ω → νBar L < ⊤ := fun L hL hLΩ ↦ by
    have h1 : νBar L = (νBar.restrict Ω) L := by
      rw [Measure.restrict_apply hL.measurableSet, inter_eq_left.mpr hLΩ]
    rw [h1, ← hsol'.2.2.2, Measure.restrict_apply hL.measurableSet, inter_eq_left.mpr hLΩ]
    exact hTW.measure_compact_lt_top hV_phi hL hLΩ
  have hμSeq_fin : ∀ j, ∀ L : Set E, IsCompact L → L ⊆ Ω → μSeq j L < ⊤ := fun j L hL hLΩ ↦ by
    have h1 : μSeq j L = (μSeq j).restrict Ω L := by
      rw [Measure.restrict_apply hL.measurableSet, inter_eq_left.mpr hLΩ]
    rw [h1, ← hμSeq_eq j, Measure.restrict_apply hL.measurableSet, inter_eq_left.mpr hLΩ]
    exact hTW.measure_compact_lt_top (hψ_phi j) hL hLΩ
  -- Local continuous truncation `f_loc` on `closedBall x₀ (9 * R₀)`
  let g_loc : E → ℝ := fun x ↦ -(vBar x).toReal
  let f_loc : E → ℝ := (Metric.closedBall x₀ (9 * R₀)).indicator g_loc
  have hg_cont : ContinuousOn g_loc (Metric.closedBall x₀ (9 * R₀)) := hvBar_cont.neg
  have hf_locInt : LocallyIntegrable f_loc volume := by
    have hint : Integrable f_loc volume :=
      (hg_cont.integrableOn_compact (isCompact_closedBall x₀ (9 * R₀))).integrable_indicator
        isClosed_closedBall.measurableSet
    exact hint.locallyIntegrable
  have hV_eq_coe : ∀ x ∈ Metric.closedBall x₀ (9 * R₀), V x = (g_loc x : EReal) := fun x hx ↦ by
    dsimp only [V, g_loc]
    rw [Pi.neg_apply, EReal.coe_neg, EReal.coe_toReal (hvBar_fin x hx).2 (hvBar_fin x hx).1]
  obtain ⟨M_loc, hM_loc⟩ := (isCompact_closedBall x₀ (9 * R₀)).bddAbove_image hg_cont.norm
  have hM_bdd : ∀ x ∈ Metric.closedBall x₀ (9 * R₀), |g_loc x| ≤ M_loc := fun x hx ↦
    hM_loc ⟨x, hx, rfl⟩
  let K_moll : Set E := Metric.closedBall x₀ (17 * R₀ / 2)
  have hKmoll_sub : K_moll ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball_sub
  have hev_moll := hψ_moll K_moll (isCompact_closedBall x₀ (17 * R₀ / 2)) hKmoll_sub
  have hev_δ : ∀ᶠ j in atTop, δSeq j < R₀ / 2 :=
    hδ_lim.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt |M_loc|
  have hev_j : ∀ᶠ j : ℕ in atTop, |M_loc| < (j : ℝ) + 1 :=
    Filter.eventually_atTop.mpr ⟨J₀, fun j hj ↦
      hJ₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hj)⟩
  let hSeq : ℕ → E → ℝ := fun j x ↦ pvMoll (n := n) (δSeq j) f_loc x - 1 / ((j : ℝ) + 1)
  have hh_cd : ∀ j, ContDiff ℝ 3 (hSeq j) := fun j ↦
    ((contDiff_pvMoll (hδ_pos j) hf_locInt).of_le (by norm_cast)).sub contDiff_const
  have hev_eq_on : ∀ᶠ j in atTop, ∀ x ∈ K_moll, ψSeq j x = hSeq j x := by
    filter_upwards [hev_moll, hev_δ, hev_j] with j hmoll hδj hjM x hx
    rw [hmoll x hx]
    dsimp only [hSeq]
    congr 1
    refine mollify_congr_closedBall (hδ_pos j) fun y hy ↦ ?_
    have hy9 : y ∈ Metric.closedBall x₀ (9 * R₀) := by
      have hx' : dist x x₀ ≤ 17 * R₀ / 2 := Metric.mem_closedBall.mp hx
      have hy' : dist y x ≤ δSeq j := Metric.mem_closedBall.mp hy
      exact Metric.mem_closedBall.mpr ((dist_triangle y x x₀).trans (by linarith))
    dsimp only [f_loc]
    rw [Set.indicator_of_mem (hball_sub hy9), Set.indicator_of_mem hy9]
    have hV_ge : -(↑(j : ℝ) + (1 : EReal)) ≤ V y := by
      rw [hV_eq_coe y hy9, ← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      linarith [(abs_le.mp (hM_bdd y hy9)).1, le_abs_self M_loc]
    rw [max_eq_left hV_ge, hV_eq_coe y hy9, EReal.toReal_coe]
  -- Smooth Wolff bound along the eventually coinciding `hSeq j`
  let α : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1)
  let p : ℝ := (k : ℝ) + 1
  let s : ℝ := ((n + 1 : ℕ) : ℝ)
  have hev_wolff_j : ∀ᶠ j in atTop,
      TauCeti.truncatedWolffPotential (μSeq j) α p s R₀ x₀ ≤
        ENNReal.ofReal (C_w * collarBallOsc (hSeq j) x₀ (8 * R₀)) := by
    filter_upwards [hev_eq_on] with j hj_eq
    have hh_eq_open : ∀ x ∈ Metric.ball x₀ (17 * R₀ / 2), ψSeq j x = hSeq j x :=
      fun x hx ↦ hj_eq x (Metric.ball_subset_closedBall hx)
    have hh_adm_j : ∀ x ∈ Metric.ball x₀ (8 * R₀),
        IsKAdmissibleMatrix k (euclidHessian (hSeq j) x) := fun x hx ↦ by
      have hx17 : x ∈ Metric.ball x₀ (17 * R₀ / 2) := Metric.ball_subset_ball (by linarith) hx
      have hev_x : hSeq j =ᶠ[𝓝 x] ψSeq j :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx17)
          fun y hy ↦ (hh_eq_open y hy).symm
      rw [hessianMatrix_congr_eventuallyEq_b hev_x]
      exact hψ_adm j x (hKmoll_sub (Metric.ball_subset_closedBall hx17))
    have hsm := hsmooth x₀ hR₀ (hh_cd j) hh_adm_j
    have hball_eq_j : ∀ r ∈ Ioc (0 : ℝ) R₀,
        μSeq j (Metric.ball x₀ r) =
          (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k (hSeq j) x))
            (Metric.ball x₀ r) := fun r hr ↦ by
      dsimp only [μSeq]
      rw [withDensity_apply _ measurableSet_ball, withDensity_apply _ measurableSet_ball]
      refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have hx17 : x ∈ Metric.ball x₀ (17 * R₀ / 2) :=
        Metric.ball_subset_ball (by linarith [hr.2]) hx
      have hev_x : hSeq j =ᶠ[𝓝 x] ψSeq j :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx17)
          fun y hy ↦ (hh_eq_open y hy).symm
      rw [kHessianOp_def, kHessianOp_def, hessianMatrix_congr_eventuallyEq_b hev_x]
    have hwolff_eq_j : TauCeti.truncatedWolffPotential (μSeq j) α p s R₀ x₀ =
        TauCeti.truncatedWolffPotential
          (volume.withDensity fun x ↦ ENNReal.ofReal (kHessianOp k (hSeq j) x))
          α p s R₀ x₀ := by
      rw [TauCeti.truncatedWolffPotential_def, TauCeti.truncatedWolffPotential_def]
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      simp only [TauCeti.wolffIntegrand_def, hball_eq_j r hr]
    rw [hwolff_eq_j]
    exact hsm
  -- Uniform convergence of `hSeq j` to `g_loc` on `closedBall x₀ (8 * R₀)`
  have hunif : TendstoUniformlyOn hSeq g_loc atTop (Metric.closedBall x₀ (8 * R₀)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall x₀ (9 * R₀)).uniformContinuousOn_of_continuous hg_cont)
      (ε / 4) (by positivity)
    have hev_shift : ∀ᶠ j : ℕ in atTop, (1 : ℝ) / ((j : ℝ) + 1) < ε / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (eventually_lt_nhds (by positivity))
    filter_upwards [hev_δ, hδ_lim.eventually (eventually_lt_nhds hη), hev_shift] with
      j hδj hδη hj_sh x hx
    have h1 : g_loc x = ∫ y : E, radMollifier (n := n) (δSeq j) y * g_loc x := by
      rw [integral_mul_const, integral_radMollifier (hδ_pos j), one_mul]
    have hint_r : Integrable (radMollifier (n := n) (δSeq j)) :=
      (contDiff_radMollifier (δSeq j)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radMollifier (hδ_pos j))
    have hint_prod : Integrable
        (fun y : E ↦ radMollifier (n := n) (δSeq j) y * f_loc (x - y)) := by
      refine (hint_r.mul_const (max M_loc 0)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact hint_r.aestronglyMeasurable.mul
          (hf_locInt.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radMollifier_nonneg (hδ_pos j) y)]
        refine mul_le_mul_of_nonneg_left ?_ (radMollifier_nonneg (hδ_pos j) y)
        by_cases hy : x - y ∈ Metric.closedBall x₀ (9 * R₀)
        · dsimp only [f_loc]; rw [Set.indicator_of_mem hy]
          exact (hM_bdd _ hy).trans (le_max_left _ _)
        · dsimp only [f_loc]; rw [Set.indicator_of_notMem hy, abs_zero]
          exact le_max_right _ _
    have hmoll_bd : |pvMoll (n := n) (δSeq j) f_loc x - g_loc x| ≤ ε / 4 := by
      rw [mollify_apply, h1, ← integral_sub hint_prod (hint_r.mul_const (g_loc x))]
      have hsub_eq :
          (fun y ↦ radMollifier (n := n) (δSeq j) y * f_loc (x - y) -
            radMollifier (n := n) (δSeq j) y * g_loc x) =
          fun y ↦ radMollifier (n := n) (δSeq j) y * (f_loc (x - y) - g_loc x) :=
        funext fun y ↦ by ring
      rw [hsub_eq]
      have hpt : ∀ y : E, ‖radMollifier (n := n) (δSeq j) y * (f_loc (x - y) - g_loc x)‖ ≤
          radMollifier (n := n) (δSeq j) y * (ε / 4) := fun y ↦ by
        by_cases hy : ‖y‖ < δSeq j
        · rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg (hδ_pos j) y), Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (radMollifier_nonneg (hδ_pos j) y)
          have hx9 : x ∈ Metric.closedBall x₀ (9 * R₀) :=
            Metric.closedBall_subset_closedBall (by linarith) hx
          have hxy9 : x - y ∈ Metric.closedBall x₀ (9 * R₀) := by
            have hx' : dist x x₀ ≤ 8 * R₀ := Metric.mem_closedBall.mp hx
            have hxy' : dist (x - y) x = ‖y‖ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact Metric.mem_closedBall.mpr ((dist_triangle (x - y) x x₀).trans (by linarith))
          dsimp only [f_loc]; rw [Set.indicator_of_mem hxy9]
          have hd : dist (x - y) x < η := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.trans hδη
          exact le_of_lt (by simpa [Real.dist_eq] using hη_uc (x - y) hxy9 x hx9 hd)
        · rw [radMollifier_eq_zero_of_le_norm (hδ_pos j) (not_lt.mp hy),
            zero_mul, norm_zero, zero_mul]
      calc |∫ y : E, radMollifier (n := n) (δSeq j) y * (f_loc (x - y) - g_loc x)|
          ≤ ∫ y : E, ‖radMollifier (n := n) (δSeq j) y * (f_loc (x - y) - g_loc x)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ y : E, radMollifier (n := n) (δSeq j) y * (ε / 4) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hint_r.mul_const (ε / 4)) (Eventually.of_forall hpt)
        _ = ε / 4 := by rw [integral_mul_const, integral_radMollifier (hδ_pos j), one_mul]
    rw [Real.dist_eq, abs_sub_comm]
    dsimp only [hSeq]
    have htri : |pvMoll (n := n) (δSeq j) f_loc x - 1 / ((j : ℝ) + 1) - g_loc x| ≤
        |pvMoll (n := n) (δSeq j) f_loc x - g_loc x| + 1 / ((j : ℝ) + 1) := by
      have heq : pvMoll (n := n) (δSeq j) f_loc x - 1 / ((j : ℝ) + 1) - g_loc x =
          (pvMoll (n := n) (δSeq j) f_loc x - g_loc x) - 1 / ((j : ℝ) + 1) := by ring
      rw [heq]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) by positivity)]
    linarith
  have hosc_lim : Tendsto (fun j ↦ collarBallOsc (hSeq j) x₀ (8 * R₀)) atTop
      (𝓝 (collarBallOsc (fun x ↦ (vBar x).toReal) x₀ (8 * R₀))) := by
    have hosc_neg : collarBallOsc g_loc x₀ (8 * R₀) =
        collarBallOsc (fun x ↦ (vBar x).toReal) x₀ (8 * R₀) := by
      have himg : (fun x ↦ -(vBar x).toReal) '' Metric.closedBall x₀ (8 * R₀) =
          -((fun x ↦ (vBar x).toReal) '' Metric.closedBall x₀ (8 * R₀)) := by
        ext y; simp only [mem_image, mem_closedBall, Set.mem_neg]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
        · rintro ⟨x, hx, hxy⟩; exact ⟨x, hx, by linarith⟩
      have hsup : collarBallSup g_loc x₀ (8 * R₀) =
          -collarBallInf (fun x ↦ (vBar x).toReal) x₀ (8 * R₀) := by
        simp only [collarBallSup_def, collarBallInf_def, g_loc]
        rw [himg]; exact Real.sSup_neg _
      have hinf : collarBallInf g_loc x₀ (8 * R₀) =
          -collarBallSup (fun x ↦ (vBar x).toReal) x₀ (8 * R₀) := by
        simp only [collarBallSup_def, collarBallInf_def, g_loc]
        rw [himg]; exact Real.sInf_neg _
      simp only [collarBallOsc_def]; linarith
    rw [← hosc_neg, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity)
      |>.exists_forall_of_atTop
    refine ⟨J, fun j hj ↦ ?_⟩
    have hpt : ∀ x ∈ Metric.closedBall x₀ (8 * R₀), |hSeq j x - g_loc x| ≤ ε / 3 := fun x hx ↦ by
      simpa only [Real.dist_eq, abs_sub_comm] using (hJ j hj x hx).le
    have hsup1 : collarBallSup (hSeq j) x₀ (8 * R₀) ≤ collarBallSup g_loc x₀ (8 * R₀) + ε / 3 :=
      collarBallSup_le (by positivity) fun x hx ↦ by
        have hg_sup : g_loc x ≤ collarBallSup g_loc x₀ (8 * R₀) := by
          rw [collarBallSup_def]
          exact le_csSup ((isCompact_closedBall x₀ (8 * R₀)).image_of_continuousOn
            (hg_cont.mono (Metric.closedBall_subset_closedBall (by linarith)))).bddAbove
            ⟨x, hx, rfl⟩
        linarith [(abs_le.mp (hpt x hx)).2]
    have hsup2 : collarBallSup g_loc x₀ (8 * R₀) ≤ collarBallSup (hSeq j) x₀ (8 * R₀) + ε / 3 := by
      have hle : collarBallSup g_loc x₀ (8 * R₀) - ε / 3 ≤ collarBallSup (hSeq j) x₀ (8 * R₀) := by
        have hsup_le : collarBallSup g_loc x₀ (8 * R₀) ≤
            collarBallSup (hSeq j) x₀ (8 * R₀) + ε / 3 := by
          rw [collarBallSup_def]
          exact csSup_le ((Metric.nonempty_closedBall.mpr (by positivity)).image g_loc) (by
            rintro _ ⟨x, hx, rfl⟩
            have hh_sup := le_collarBallSup (hh_cd j).continuous hx
            linarith [(abs_le.mp (hpt x hx)).1])
        linarith
      linarith
    have hinf1 : collarBallInf g_loc x₀ (8 * R₀) ≤ collarBallInf (hSeq j) x₀ (8 * R₀) + ε / 3 := by
      have hle : collarBallInf g_loc x₀ (8 * R₀) - ε / 3 ≤ collarBallInf (hSeq j) x₀ (8 * R₀) :=
        le_collarBallInf (by positivity) fun x hx ↦ by
          have hg_inf : collarBallInf g_loc x₀ (8 * R₀) ≤ g_loc x := by
            rw [collarBallInf_def]
            exact csInf_le ((isCompact_closedBall x₀ (8 * R₀)).image_of_continuousOn
              (hg_cont.mono (Metric.closedBall_subset_closedBall (by linarith)))).bddBelow
              ⟨x, hx, rfl⟩
          linarith [(abs_le.mp (hpt x hx)).1]
      linarith
    have hinf2 : collarBallInf (hSeq j) x₀ (8 * R₀) ≤ collarBallInf g_loc x₀ (8 * R₀) + ε / 3 := by
      have hle : collarBallInf (hSeq j) x₀ (8 * R₀) - ε / 3 ≤ collarBallInf g_loc x₀ (8 * R₀) := by
        rw [collarBallInf_def]
        exact le_csInf ((Metric.nonempty_closedBall.mpr (by positivity)).image g_loc) (by
          rintro _ ⟨x, hx, rfl⟩
          have hh_inf := collarBallInf_le (hh_cd j).continuous hx
          rw [collarBallInf_def] at hh_inf
          linarith [(abs_le.mp (hpt x hx)).2])
      linarith
    rw [Real.dist_eq, abs_lt, collarBallOsc_def, collarBallOsc_def]
    constructor <;> linarith
  -- Fatou's lemma + vague lower semicontinuity
  have hmeas : ∀ j, Measurable
      (fun r : ℝ ↦ TauCeti.wolffIntegrand (μSeq j) α p s x₀ r) := fun j ↦ by
    simp_rw [TauCeti.wolffIntegrand_def]
    have hball : Measurable fun r : ℝ ↦ μSeq j (Metric.ball x₀ r) :=
      Monotone.measurable fun _ _ hr ↦ measure_mono (Metric.ball_subset_ball hr)
    have hrpow : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (α * p - s)) :=
      (measurable_id.pow_const _).ennreal_ofReal
    exact ((hball.mul hrpow).pow_const _).div measurable_id.ennreal_ofReal
  have hpt_liminf : ∀ r ∈ Ioc (0 : ℝ) R₀,
      TauCeti.wolffIntegrand (νBar.restrict Ω) α p s x₀ r ≤
        Filter.liminf (fun j ↦ TauCeti.wolffIntegrand (μSeq j) α p s x₀ r) atTop :=
    fun r ⟨hr0, hrR⟩ ↦ by
      have hball_r : Metric.ball x₀ r ⊆ Ω :=
        (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith))).trans hball_sub
      have hrest_eq : (νBar.restrict Ω) (Metric.ball x₀ r) = νBar (Metric.ball x₀ r) := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hball_r]
      have hlim_ball : (νBar.restrict Ω) (Metric.ball x₀ r) ≤
          Filter.liminf (fun j ↦ μSeq j (Metric.ball x₀ r)) atTop :=
        hrest_eq ▸
          liminf_measure_ball_ge_of_tendstoVaguelyOn hμSeq_fin hνBar_fin hμSeq_vague hball_r
      have hp1_pos : 0 < 1 / (p - 1) := by
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        have hps : 0 < p - 1 := by dsimp only [p]; linarith
        exact one_div_pos.mpr hps
      let φ : ℝ≥0∞ → ℝ≥0∞ := fun t ↦
        (t * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) / ENNReal.ofReal r
      have hφ_mono : Monotone φ := fun a b hab ↦
        ENNReal.div_le_div_right
          (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_right hab bot_le) hp1_pos.le) _
      have hd_inv_ne : (ENNReal.ofReal r)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr0).ne'
      have hφ_cont : Continuous φ := by
        have hrew : φ = fun t ↦
            (t * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) * (ENNReal.ofReal r)⁻¹ :=
          funext fun t ↦ div_eq_mul_inv _ _
        rw [hrew]
        exact (ENNReal.continuous_mul_const hd_inv_ne).comp
          (ENNReal.continuous_rpow_const.comp
            (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top))
      simp only [TauCeti.wolffIntegrand_def]
      change φ ((νBar.restrict Ω) (Metric.ball x₀ r)) ≤
        Filter.liminf (fun j ↦ φ (μSeq j (Metric.ball x₀ r))) atTop
      set L := (νBar.restrict Ω) (Metric.ball x₀ r)
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ L) with hL0 | hL_pos
      · change (0 : ℝ≥0∞) = L at hL0
        rw [← hL0]; dsimp only [φ]
        rw [zero_mul, ENNReal.zero_rpow_of_pos hp1_pos, ENNReal.zero_div]
        exact bot_le
      · have hseq_ex : ∃ y : ℕ → ℝ≥0∞, (∀ m, y m < L) ∧ Tendsto y atTop (𝓝 L) := by
          by_cases htop : L = ⊤
          · refine ⟨fun m ↦ (m : ℝ≥0∞), fun m ↦ htop ▸ ENNReal.natCast_lt_top m, ?_⟩
            simpa only [htop] using ENNReal.tendsto_nat_nhds_top
          · have hl_pos : 0 < L.toReal := ENNReal.toReal_pos hL_pos.ne' htop
            refine ⟨fun m ↦ ENNReal.ofReal (L.toReal * (1 - 1 / ((m : ℝ) + 2))), fun m ↦ ?_, ?_⟩
            · have hlt : L.toReal * (1 - 1 / ((m : ℝ) + 2)) < L.toReal := by
                have hfrac : 0 < 1 / ((m : ℝ) + 2) := by positivity
                nlinarith
              calc ENNReal.ofReal (L.toReal * (1 - 1 / ((m : ℝ) + 2)))
                  < ENNReal.ofReal L.toReal :=
                    (ENNReal.ofReal_lt_ofReal_iff hl_pos).mpr hlt
                _ = L := ENNReal.ofReal_toReal htop
            · have h1 : Tendsto (fun m : ℕ ↦ L.toReal * (1 - 1 / ((m : ℝ) + 2))) atTop
                  (𝓝 L.toReal) := by
                have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop
                    (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
                simpa only [sub_zero, mul_one] using
                  (tendsto_const_nhds (x := L.toReal)).mul
                    ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
              have h2 : Tendsto
                  (fun m : ℕ ↦ ENNReal.ofReal (L.toReal * (1 - 1 / ((m : ℝ) + 2)))) atTop
                  (𝓝 (ENNReal.ofReal L.toReal)) :=
                ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
              rwa [ENNReal.ofReal_toReal htop] at h2
        obtain ⟨y, hy_lt, hy_tend⟩ := hseq_ex
        refine le_of_tendsto (hφ_cont.continuousAt.tendsto.comp hy_tend)
          (Eventually.of_forall fun m ↦ ?_)
        have hev : ∀ᶠ j in atTop, y m < μSeq j (Metric.ball x₀ r) :=
          eventually_lt_of_lt_liminf ((hy_lt m).trans_le hlim_ball)
        exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun j hj ↦ hφ_mono hj.le)
  have hfatou : TauCeti.truncatedWolffPotential (νBar.restrict Ω) α p s R₀ x₀ ≤
      Filter.liminf (fun j ↦ TauCeti.truncatedWolffPotential (μSeq j) α p s R₀ x₀) atTop := by
    simp_rw [TauCeti.truncatedWolffPotential_def]
    calc ∫⁻ r in Ioc (0 : ℝ) R₀, TauCeti.wolffIntegrand (νBar.restrict Ω) α p s x₀ r
        ≤ ∫⁻ r in Ioc (0 : ℝ) R₀,
            Filter.liminf (fun j ↦ TauCeti.wolffIntegrand (μSeq j) α p s x₀ r) atTop :=
          setLIntegral_mono' measurableSet_Ioc hpt_liminf
      _ ≤ Filter.liminf (fun j ↦ ∫⁻ r in Ioc (0 : ℝ) R₀,
            TauCeti.wolffIntegrand (μSeq j) α p s x₀ r) atTop :=
          lintegral_liminf_le' fun j ↦ (hmeas j).aemeasurable
  have hlim_rhs : Tendsto
      (fun j ↦ ENNReal.ofReal (C_w * collarBallOsc (hSeq j) x₀ (8 * R₀))) atTop
      (𝓝 (ENNReal.ofReal (C_w * collarBallOsc (fun x ↦ (vBar x).toReal) x₀ (8 * R₀)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hosc_lim)
  calc TauCeti.truncatedWolffPotential (νBar.restrict Ω) α p s R₀ x₀
      ≤ Filter.liminf (fun j ↦ TauCeti.truncatedWolffPotential (μSeq j) α p s R₀ x₀) atTop :=
        hfatou
    _ ≤ Filter.liminf
          (fun j ↦ ENNReal.ofReal (C_w * collarBallOsc (hSeq j) x₀ (8 * R₀))) atTop :=
        liminf_le_liminf hev_wolff_j (by isBoundedDefault) (by isBoundedDefault)
    _ = ENNReal.ofReal (C_w * collarBallOsc (fun x ↦ (vBar x).toReal) x₀ (8 * R₀)) :=
        hlim_rhs.liminf_eq


end CollarWolffBound

end TauCeti.PDE
