/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.PrimalDual.ChambollePock.Basic

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Chambolle–Pock Resolvent Equivalence, Fejér Descent, Convergence, and Sharpness

Building on `PaperLib.Optimization.PrimalDual.ChambollePock.Basic`, this module establishes
the algorithmic theory, global convergence, and parameter sharpness of the Chambolle–Pock
primal–dual splitting algorithm in real Hilbert spaces:
1. preconditioned proximal point resolvent equivalence (`chambollePockStep_eq_precondResolvent`),
   one-step and general-`θ` half-step dual-first shift equivalences, and proximal fixed-point
   characterizations for arbitrary extrapolation `θ : ℝ`;
2. one-step Lyapunov Fejér descent at `θ = 1`, energy monotonicity and telescoping step-energy
   bounds under `τ * σ * ‖L‖ ^ 2 ≤ 1`, and iterate boundedness with asymptotic regularity in
   arbitrary (possibly infinite-dimensional) real Hilbert spaces under `τ * σ * ‖L‖ ^ 2 < 1`;
3. finite-dimensional global convergence of primal-first and dual-first iterations — both for
   general operator-coupled KKT systems `(F, GStar, L)` and for uncoupled splitting `L = id`
   with `IsPrimalDualSaddle`;
4. positive Hilbert and two-dimensional Euclidean convergence witnesses alongside sharpness
   counterexamples at `θ = 0`, at the critical boundary `τ * σ * ‖L‖ ^ 2 = 1`, and in the
   supercritical regime `τ * σ * ‖L‖ ^ 2 = 4 > 1` (exponential divergence `‖z_k‖ ≥ 6 ^ k`).

## Main declarations

* Resolvent, shift, and fixed-point equivalences:
  `Optimization.chambollePockDualFirstIter_shift_eq_chambollePockIter`,
  `Optimization.chambollePockThetaDualFirstIter_succ_eq_chambollePockThetaIter`,
  `Optimization.tendsto_chambollePockThetaDualFirstIter_of_tendsto`,
  `Optimization.chambollePockStep_eq_precondResolvent`,
  `Optimization.mem_zeroSet_chambollePockKKTOp_iff_proximalMap_fixed`,
  `Optimization.isPrimalDualSaddle_iff_proximalMap_fixed`,
  `Optimization.chambollePockThetaStep_eq_self_iff_mem_zeroSet`,
  `Optimization.continuous_chambollePockThetaStep`.
* Lyapunov Fejér descent and asymptotic regularity:
  `Optimization.chambollePockEnergy_step_le`,
  `Optimization.antitone_chambollePockEnergy_iter`,
  `Optimization.sum_chambollePockEnergy_step_le`,
  `Optimization.tendsto_norm_chambollePockThetaIter_sub_zero`.
* Finite-dimensional global convergence:
  `Optimization.tendsto_chambollePockIter_zeroSet`,
  `Optimization.tendsto_chambollePockThetaIter_zeroSet`,
  `Optimization.tendsto_chambollePockIter_saddle_and_min`,
  `Optimization.tendsto_chambollePockThetaDualFirstIter_zeroSet`,
  `Optimization.tendsto_chambollePockDualFirstIter_zeroSet`,
  `Optimization.tendsto_chambollePockThetaIter_id`,
  `Optimization.tendsto_chambollePockThetaDualFirstIter_id`.
* Sharpness counterexamples and positive witnesses:
  `Optimization.chambollePockThetaIter_theta_zero_invariant`,
  `Optimization.chambollePockThetaIter_theta_zero_not_convergent`,
  `Optimization.exists_nontrivial_hilbert_chambollePock_witness`,
  `Optimization.exists_chambollePock_euclidean2_convergence`,
  `Optimization.not_isMetricOperator_chambollePockMetric_critical`,
  `Optimization.norm_chambollePockIter_ge_six_pow_of_supercritical`,
  `Optimization.not_tendsto_chambollePockIter_of_supercritical`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

namespace Optimization

private lemma zero_triple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    TauCeti.IsProper (0 : H → EReal) ∧ Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} ∧
      LowerSemicontinuous (0 : H → EReal) := by
  refine ⟨TauCeti.isProper_coe (fun _ : H ↦ (0 : ℝ)), ?_, continuous_const.lowerSemicontinuous⟩
  rw [show (0 : H → EReal) = TauCeti.erealIndicator univ from TauCeti.erealIndicator_univ.symm]
  exact TauCeti.convex_epigraph_erealIndicator_iff.2 convex_univ

private lemma proximalMap_zero_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap (0 : H → EReal) τ x = x := by
  have ⟨h0_prop, h0_conv, h0_lsc⟩ := zero_triple (H := H)
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent h0_prop h0_conv h0_lsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential h0_prop h0_conv hτ, sub_self,
    smul_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) h0_prop]
  exact fun _ ↦ le_rfl

private lemma step_id_lt_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ γ : ℝ≥0} (hγτ : (γ : ℝ) * (τ : ℝ) < 1) :
    (τ : ℝ) * (γ : ℝ) * ‖ContinuousLinearMap.id ℝ H‖ ^ 2 < 1 := by
  have hid : ‖ContinuousLinearMap.id ℝ H‖ ^ 2 ≤ 1 := by
    have h1 := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H)
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ H)]
  calc (τ : ℝ) * (γ : ℝ) * ‖ContinuousLinearMap.id ℝ H‖ ^ 2
      ≤ (τ : ℝ) * (γ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hid (mul_nonneg τ.coe_nonneg γ.coe_nonneg)
    _ = (γ : ℝ) * (τ : ℝ) := by ring
    _ < 1 := hγτ

private lemma sqrt_mul_opNorm_lt_one' {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 < 1) :
    Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖ < 1 := by
  have hsq : (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖) ^ 2 < 1 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg τ.coe_nonneg σ.coe_nonneg)]; exact hstep
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg L)), ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

private lemma tendsto_norm_sub_of_chambollePockEnergy_tendsto {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 < 1)
    {x xStar : ℕ → H₁} {y yStar : ℕ → H₂}
    (hE : Tendsto (fun n ↦ chambollePockEnergy L τ σ (x n) (y n) (xStar n) (yStar n))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖x n - xStar n‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖y n - yStar n‖) atTop (𝓝 0) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ; have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  set s := 1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖
  have hs_pos : 0 < s := sub_pos.2 (sqrt_mul_opNorm_lt_one' hstep)
  have hnorm_sq {a b μ E : ℝ} (hb : 0 ≤ b) (hμ : 0 < μ)
      (hle : s * (a ^ 2 / (2 * μ) + b) ≤ E) : a ^ 2 ≤ 2 * μ / s * E := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * μ)).1 ((le_div_iff₀' hs_pos).2
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) hs_pos.le).trans hle))
    nlinarith [show E / s * (2 * μ) = 2 * μ / s * E by field_simp [hs_pos.ne']]
  have hx_sq : Tendsto (fun n ↦ ‖x n - xStar n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun n ↦ hnorm_sq (div_nonneg (sq_nonneg _) (by positivity)) hτ'
        (mul_le_chambollePockEnergy L hτ hσ (x n) (y n) (xStar n) (yStar n)))
      (by simpa only [mul_zero] using hE.const_mul (2 * (τ : ℝ) / s))
  have hy_sq : Tendsto (fun n ↦ ‖y n - yStar n‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hE.const_mul (2 * (σ : ℝ) / s))
    have hlow := mul_le_chambollePockEnergy L hτ hσ (x n) (y n) (xStar n) (yStar n)
    rw [add_comm] at hlow
    exact hnorm_sq (div_nonneg (sq_nonneg _) (by positivity)) hσ' hlow
  exact ⟨by simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hx_sq,
    by simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hy_sq⟩


section ResolventFejerAndConvergence

section HilbertTheory
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **One-step shift equivalence (`θ = 1`)**: along `chambollePockDualFirstIter` from `(x₀, y₀)`,
the shifted pair `(x_k, y_{k+1})` coincides with the `k`-th primal-first iterate
`chambollePockIter` initialized at `(x₀, y₁)`. -/
theorem chambollePockDualFirstIter_shift_eq_chambollePockIter (F : H₁ → EReal) (GStar : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (τ σ : ℝ) (x₀ : H₁) (y₀ : H₂) (k : ℕ) :
    WithLp.toLp 2 ((chambollePockDualFirstIter F GStar L τ σ x₀ y₀ k).1,
        (chambollePockDualFirstIter F GStar L τ σ x₀ y₀ (k + 1)).2.2) =
      chambollePockIter F GStar L τ σ
        (WithLp.toLp 2 (x₀, (chambollePockDualFirstIter F GStar L τ σ x₀ y₀ 1).2.2)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chambollePockIter_succ, ← ih]
    set sk := chambollePockDualFirstIter F GStar L τ σ x₀ y₀ k
    set sk1 := chambollePockDualFirstIter F GStar L τ σ x₀ y₀ (k + 1)
    have hsk1 : sk1 = chambollePockDualFirstStep F GStar L τ σ sk :=
      chambollePockDualFirstIter_succ F GStar L τ σ x₀ y₀ k
    have hx1 : sk1.1 = chambollePockPrimalStep F L τ (WithLp.toLp 2 (sk.1, sk1.2.2)).ofLp := by
      rw [hsk1]; rfl
    have hxbar1 : sk1.2.1 = (2 : ℝ) • sk1.1 - sk.1 := by rw [hsk1]; rfl
    have hy2 : (chambollePockDualFirstIter F GStar L τ σ x₀ y₀ (k + 2)).2.2 =
        chambollePockDualStep GStar L σ sk1.1 sk.1 sk1.2.2 := by
      rw [chambollePockDualFirstIter_succ]
      change (chambollePockDualFirstStep F GStar L τ σ sk1).2.2 = _
      simp only [chambollePockDualFirstStep_apply, chambollePockDualStep_apply, hxbar1]
    apply WithLp.ofLp_injective
    refine Prod.ext hx1 ?_
    rw [WithLp.ofLp_toLp, chambollePockStep_apply, WithLp.ofLp_toLp, ← hx1]; exact hy2

/-- **General-`θ` half-step shift equivalence**: along `chambollePockThetaDualFirstIter` from
arbitrary `(x₀, xBar₀, y₀)`, step `k + 1` equals `(u_{k+1}, u_{k+1} + θ (u_{k+1} - u_k), v_k)`
where `(u_k, v_k) = chambollePockThetaIter` initialized at `(x₀, prox_{σ G*}(y₀ + σ L xBar₀))`. -/
theorem chambollePockThetaDualFirstIter_succ_eq_chambollePockThetaIter (F : H₁ → EReal)
    (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (x₀ xBar₀ : H₁) (y₀ : H₂) (k : ℕ) :
    let y₁ := TauCeti.proximalMap GStar σ (y₀ + (σ : ℝ) • L xBar₀)
    let u := chambollePockThetaIter F GStar L τ σ θ x₀ y₁
    chambollePockThetaDualFirstIter F GStar L τ σ θ x₀ xBar₀ y₀ (k + 1) =
      ((u (k + 1)).1, (u (k + 1)).1 + θ • ((u (k + 1)).1 - (u k).1), (u k).2) := by
  dsimp only
  induction k with
  | zero => exact Prod.ext rfl (Prod.ext rfl rfl)
  | succ k ih =>
    rw [chambollePockThetaDualFirstIter_succ, ih]; exact Prod.ext rfl (Prod.ext rfl rfl)

/-- Lifting convergence of `chambollePockThetaIter` at `θ = 1` from `(x₀, y₁)` to convergence of
`chambollePockThetaDualFirstIter` at `θ = 1` from arbitrary `(x₀, xBar₀, y₀)`. -/
theorem tendsto_chambollePockThetaDualFirstIter_of_tendsto {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0} {x₀ xBar₀ xStar : H₁} {y₀ yStar : H₂}
    (hu : Tendsto (chambollePockThetaIter F GStar L τ σ 1 x₀
      (TauCeti.proximalMap GStar σ (y₀ + (σ : ℝ) • L xBar₀))) atTop (𝓝 (xStar, yStar))) :
    Tendsto (chambollePockThetaDualFirstIter F GStar L τ σ 1 x₀ xBar₀ y₀) atTop
      (𝓝 (xStar, xStar, yStar)) := by
  let y₁ := TauCeti.proximalMap GStar σ (y₀ + (σ : ℝ) • L xBar₀)
  have hu1 : Tendsto (fun k ↦ (chambollePockThetaIter F GStar L τ σ 1 x₀ y₁ k).1) atTop (𝓝 xStar) :=
    continuous_fst.continuousAt.tendsto.comp hu
  have hu2 : Tendsto (fun k ↦ (chambollePockThetaIter F GStar L τ σ 1 x₀ y₁ k).2) atTop (𝓝 yStar) :=
    continuous_snd.continuousAt.tendsto.comp hu
  have hu1_succ := hu1.comp (tendsto_add_atTop_nat 1)
  have hxBar_succ : Tendsto (fun k ↦ (chambollePockThetaIter F GStar L τ σ 1 x₀ y₁ (k + 1)).1 +
      (1 : ℝ) • ((chambollePockThetaIter F GStar L τ σ 1 x₀ y₁ (k + 1)).1 -
        (chambollePockThetaIter F GStar L τ σ 1 x₀ y₁ k).1)) atTop (𝓝 xStar) := by
    simpa only [Function.comp_def, sub_self, smul_zero, add_zero] using
      hu1_succ.add ((tendsto_const_nhds (x := (1 : ℝ))).smul (hu1_succ.sub hu1))
  refine (tendsto_add_atTop_iff_nat 1).1 ((hu1_succ.prodMk_nhds (hxBar_succ.prodMk_nhds hu2)).congr
    fun k ↦ ?_)
  exact (chambollePockThetaDualFirstIter_succ_eq_chambollePockThetaIter
    F GStar L τ σ 1 x₀ xBar₀ y₀ k).symm

/-- **Preconditioned resolvent equivalence**: for proper, epigraph-convex, lower semicontinuous `F`
and `GStar` and `0 < τ`, `0 < σ`, `τ * σ * ‖L‖ ^ 2 < 1`, `chambollePockStep F GStar L τ σ` equals
the unit-step preconditioned resolvent of `chambollePockKKTOp` under `chambollePockMetric`. -/
theorem chambollePockStep_eq_precondResolvent {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} (hF : IsProperPotential F)
    (hF_conv : Convex ℝ {q : H₁ × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    (hGStar : IsProperPotential GStar)
    (hGStar_conv : Convex ℝ {q : H₂ × ℝ | GStar q.1 ≤ q.2})
    (hGStar_lsc : LowerSemicontinuous GStar)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖L‖ ^ 2 < 1)
    (z : WithLp 2 (H₁ × H₂)) :
    chambollePockStep F GStar L τ σ z =
      precondResolvent (chambollePockMetric L τ σ) (chambollePockKKTOp F GStar L) 1 z := by
  have hM := isMetricOperator_chambollePockMetric L hτ hσ hstep
  have hT := isMaximalMonotone_chambollePockKKTOp L hF hF_conv hF_lsc hGStar hGStar_conv hGStar_lsc
  rw [hT.eq_precondResolvent_iff hM zero_lt_one]
  set x := z.ofLp.1; set y := z.ofLp.2
  set xNew := chambollePockPrimalStep F L τ z.ofLp
  set yNew := chambollePockDualStep GStar L σ xNew x y
  have hsubF := smul_sub_proximalOp_mem_subdifferential hF hF_conv hF_lsc
    (Real.toNNReal_pos.mpr hτ) (x - τ • L.adjoint y)
  have hsubG := smul_sub_proximalOp_mem_subdifferential hGStar hGStar_conv hGStar_lsc
    (Real.toNNReal_pos.mpr hσ) (y + σ • L ((2 : ℝ) • xNew - x))
  have hF_simp : (Real.toNNReal τ : ℝ)⁻¹ • ((x - τ • L.adjoint y) - xNew) =
      (1 / τ) • (x - xNew) - L.adjoint (y - yNew) - L.adjoint yNew := by
    rw [Real.coe_toNNReal τ hτ.le, ← one_div, smul_sub, smul_sub, smul_smul,
      one_div_mul_cancel hτ.ne', one_smul, map_sub]; module
  have hG_simp : (Real.toNNReal σ : ℝ)⁻¹ • ((y + σ • L ((2 : ℝ) • xNew - x)) - yNew) =
      -L (x - xNew) + (1 / σ) • (y - yNew) + L xNew := by
    rw [Real.coe_toNNReal σ hσ.le, ← one_div, smul_sub, smul_add, smul_smul,
      one_div_mul_cancel hσ.ne', one_smul, map_sub, map_sub, map_smul]; module
  change (1 / (1 : ℝ)) • chambollePockMetric L τ σ (z - WithLp.toLp 2 (xNew, yNew)) ∈
    chambollePockKKTOp F GStar L (WithLp.toLp 2 (xNew, yNew))
  rw [one_div_one, one_smul, mem_chambollePockKKTOp_iff]
  simp only [chambollePockMetric_apply, WithLp.ofLp_toLp, WithLp.ofLp_sub, Prod.fst_sub,
    Prod.snd_sub]
  exact ⟨hF_simp ▸ hsubF, hG_simp ▸ hsubG⟩

/-- **Proximal fixed-point characterization of saddle KKT zeros:** for proper, epigraph-convex,
lower semicontinuous `F, GStar` and `0 < τ`, `0 < σ`, `(x, y)` lies in
`zeroSet (chambollePockKKTOp F GStar L)` iff `prox_{τ F}(x - τ L† y) = x` and
`prox_{σ G*}(y + σ L x) = y`. -/
theorem mem_zeroSet_chambollePockKKTOp_iff_proximalMap_fixed {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : H₁ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F)
    (hGStar : TauCeti.IsProper GStar) (hGStar_conv : Convex ℝ {p : H₂ × ℝ | GStar p.1 ≤ p.2})
    (hGStar_lsc : LowerSemicontinuous GStar) (hτ : 0 < τ) (hσ : 0 < σ) (x : H₁) (y : H₂) :
    WithLp.toLp 2 (x, y) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) ↔
      TauCeti.proximalMap F τ (x - (τ : ℝ) • L.adjoint y) = x ∧
        TauCeti.proximalMap GStar σ (y + (σ : ℝ) • L x) = y := by
  rw [mem_zeroSet_chambollePockKKTOp_iff, WithLp.ofLp_toLp,
    eq_comm (a := TauCeti.proximalMap F τ (x - (τ : ℝ) • L.adjoint y)),
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hF hF_conv hF_lsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hF hF_conv hτ,
    show x - (τ : ℝ) • L.adjoint y - x = -((τ : ℝ) • L.adjoint y) by abel,
    smul_neg, inv_smul_smul₀ (NNReal.coe_pos.2 hτ).ne',
    eq_comm (a := TauCeti.proximalMap GStar σ (y + (σ : ℝ) • L x)),
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hGStar hGStar_conv hGStar_lsc hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hGStar hGStar_conv hσ,
    show y + (σ : ℝ) • L x - y = (σ : ℝ) • L x by abel, inv_smul_smul₀ (NNReal.coe_pos.2 hσ).ne']

/-- **Proximal fixed-point characterization of `IsPrimalDualSaddle`:** for proper lower
semicontinuous convex `φ, ψ : H₁ → EReal` and `0 < τ`, `0 < γ`, `IsPrimalDualSaddle φ ψ y σ` holds
iff `prox_{τ φ}(y - τ σ) = y` and `prox_{γ ψ*}(σ + γ y) = σ`. -/
theorem isPrimalDualSaddle_iff_proximalMap_fixed {φ ψ : H₁ → EReal} {τ γ : ℝ≥0}
    (hφ : TauCeti.IsProper φ) (hφ_conv : Convex ℝ {p : H₁ × ℝ | φ p.1 ≤ p.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hψ : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hτ : 0 < τ) (hγ : 0 < γ) (y σ : H₁) :
    IsPrimalDualSaddle φ ψ y σ ↔
      TauCeti.proximalMap φ τ (y - (τ : ℝ) • σ) = y ∧
        TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₁) ψ) γ (σ + (γ : ℝ) • y) = σ := by
  simpa only [mem_zeroSet_chambollePockKKTOp_id_iff, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply] using
    mem_zeroSet_chambollePockKKTOp_iff_proximalMap_fixed (L := ContinuousLinearMap.id ℝ H₁)
      hφ hφ_conv hφ_lsc
      (TauCeti.isProper_fenchelConjugate_innerₗ hψ hψ_conv hψ_lsc)
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₁) ψ)
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ ψ) hτ hγ y σ

/-- **Fixed points of `chambollePockThetaStep` are precisely saddle KKT zeros** for every
extrapolation parameter `θ : ℝ` and positive steps `0 < τ`, `0 < σ`. -/
theorem chambollePockThetaStep_eq_self_iff_mem_zeroSet {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : H₁ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F)
    (hGStar : TauCeti.IsProper GStar) (hGStar_conv : Convex ℝ {p : H₂ × ℝ | GStar p.1 ≤ p.2})
    (hGStar_lsc : LowerSemicontinuous GStar) (hτ : 0 < τ) (hσ : 0 < σ) (θ : ℝ) (p : H₁ × H₂) :
    chambollePockThetaStep F GStar L τ σ θ p = p ↔
      WithLp.toLp 2 p ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) := by
  rw [Prod.ext_iff, chambollePockThetaStep_fst, chambollePockThetaStep_snd,
    show WithLp.toLp 2 p = WithLp.toLp 2 (p.1, p.2) from rfl,
    mem_zeroSet_chambollePockKKTOp_iff_proximalMap_fixed hF hF_conv hF_lsc
      hGStar hGStar_conv hGStar_lsc hτ hσ p.1 p.2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [h1] using h2⟩

/-- Continuity of `chambollePockThetaStep F GStar L τ σ θ` on `H₁ × H₂` for proper,
epigraph-convex, lower semicontinuous `F, GStar` and `0 < τ`, `0 < σ`. -/
theorem continuous_chambollePockThetaStep {F : H₁ → EReal} {GStar : H₂ → EReal} {L : H₁ →L[ℝ] H₂}
    {τ σ : ℝ≥0} (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : H₁ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F)
    (hGStar : TauCeti.IsProper GStar) (hGStar_conv : Convex ℝ {p : H₂ × ℝ | GStar p.1 ≤ p.2})
    (hGStar_lsc : LowerSemicontinuous GStar) (hτ : 0 < τ) (hσ : 0 < σ) (θ : ℝ) :
    Continuous (chambollePockThetaStep F GStar L τ σ θ) := by
  have hfst : Continuous (fun p : H₁ × H₂ ↦
      TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • L.adjoint p.2)) :=
    (TauCeti.lipschitzWith_proximalMap hF hF_conv hF_lsc hτ).continuous.comp
      (continuous_fst.sub
        ((continuous_const (y := (τ : ℝ))).smul (L.adjoint.continuous.comp continuous_snd)))
  exact hfst.prodMk ((TauCeti.lipschitzWith_proximalMap hGStar hGStar_conv hGStar_lsc
    hσ).continuous.comp (continuous_snd.add ((continuous_const (y := (σ : ℝ))).smul
      (L.continuous.comp (hfst.add ((continuous_const (y := θ)).smul (hfst.sub continuous_fst)))))))

private lemma polar_sub_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : 2 * ⟪b - c, a - b⟫_ℝ = ‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 - ‖b - a‖ ^ 2 := by
  have h := norm_add_sq_real (b - c) (a - b)
  rw [show (b - c) + (a - b) = a - c by abel, norm_sub_rev a b] at h; linarith

/-- **One-step Lyapunov Fejér descent for Chambolle–Pock at `θ = 1`:** for proper lower
semicontinuous convex `F, GStar`, `0 < τ`, `0 < σ`, and any `(xStar, yStar)` in
`zeroSet (chambollePockKKTOp F GStar L)`,
`E(x⁺, y⁺; x*, y*) + E(x⁺, y⁺; x, y) ≤ E(x, y; x*, y*)`. -/
theorem chambollePockEnergy_step_le {F : H₁ → EReal} {GStar : H₂ → EReal} {L : H₁ →L[ℝ] H₂}
    {τ σ : ℝ≥0} (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : H₁ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F)
    (hGStar : TauCeti.IsProper GStar) (hGStar_conv : Convex ℝ {p : H₂ × ℝ | GStar p.1 ≤ p.2})
    (hGStar_lsc : LowerSemicontinuous GStar) (hτ : 0 < τ) (hσ : 0 < σ)
    {xStar : H₁} {yStar : H₂}
    (hsad : WithLp.toLp 2 (xStar, yStar) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L))
    (p : H₁ × H₂) :
    chambollePockEnergy L τ σ (chambollePockThetaStep F GStar L τ σ 1 p).1
        (chambollePockThetaStep F GStar L τ σ 1 p).2 xStar yStar +
      chambollePockEnergy L τ σ (chambollePockThetaStep F GStar L τ σ 1 p).1
        (chambollePockThetaStep F GStar L τ σ 1 p).2 p.1 p.2 ≤
      chambollePockEnergy L τ σ p.1 p.2 xStar yStar := by
  obtain ⟨hsad1, hsad2⟩ := mem_zeroSet_chambollePockKKTOp_iff.mp hsad
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
  set x := p.1; set y := p.2
  set x₁ := (chambollePockThetaStep F GStar L τ σ 1 p).1
  set y₁ := (chambollePockThetaStep F GStar L τ σ 1 p).2
  have hx₁_sub : ((τ : ℝ)⁻¹ • (x - x₁) - L.adjoint y) ∈
      TauCeti.subdifferential (innerₗ H₁) F x₁ := by
    have h := TauCeti.smul_sub_proximalMap_mem_subdifferential hF hF_conv hF_lsc hτ
      (x - (τ : ℝ) • L.adjoint y)
    have h1 : x - (τ : ℝ) • L.adjoint y - TauCeti.proximalMap F τ (x - (τ : ℝ) • L.adjoint y) =
        (x - x₁) - (τ : ℝ) • L.adjoint y := by rw [← chambollePockThetaStep_fst]; abel
    rwa [h1, smul_sub, inv_smul_smul₀ hτ_ne] at h
  have hy₁_sub : ((σ : ℝ)⁻¹ • (y - y₁) + L ((2 : ℝ) • x₁ - x)) ∈
      TauCeti.subdifferential (innerₗ H₂) GStar y₁ := by
    have h := TauCeti.smul_sub_proximalMap_mem_subdifferential hGStar hGStar_conv hGStar_lsc hσ
      (y + (σ : ℝ) • L (x₁ + (1 : ℝ) • (x₁ - x)))
    have hsnd : TauCeti.proximalMap GStar σ (y + (σ : ℝ) • L (x₁ + (1 : ℝ) • (x₁ - x))) = y₁ := by
      dsimp only [y₁, x₁, x, y]; rw [chambollePockThetaStep_snd, chambollePockThetaStep_fst]
    rwa [hsnd, show y + (σ : ℝ) • L (x₁ + (1 : ℝ) • (x₁ - x)) - y₁ =
      (y - y₁) + (σ : ℝ) • L ((2 : ℝ) • x₁ - x) by
        rw [show x₁ + (1 : ℝ) • (x₁ - x) = (2 : ℝ) • x₁ - x by module]; abel,
      smul_add, inv_smul_smul₀ hσ_ne] at h
  have hmono_F := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H₁) hsad1 hx₁_sub
  have hmono_G := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H₂) hsad2 hy₁_sub
  dsimp only [WithLp.ofLp_toLp] at hmono_F hmono_G
  simp only [innerₗ_apply_apply, inner_sub_right, inner_add_right,
    inner_neg_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    at hmono_F hmono_G
  have hcross : ⟪L (x₁ - xStar), y - yStar⟫_ℝ - ⟪y₁ - yStar, L ((2 : ℝ) • x₁ - x) - L xStar⟫_ℝ =
      ⟪L (x - xStar), y - yStar⟫_ℝ - ⟪L (x₁ - xStar), y₁ - yStar⟫_ℝ -
        ⟪L (x₁ - x), y₁ - y⟫_ℝ := by
    have hx1 : L ((2 : ℝ) • x₁ - x) - L xStar = L (x₁ - xStar) + L (x₁ - x) := by
      rw [← map_sub L, show (2 : ℝ) • x₁ - x - xStar = (x₁ - xStar) + (x₁ - x) by module, map_add]
    have hx2 : L (x₁ - xStar) = L (x - xStar) + L (x₁ - x) := by
      rw [show x₁ - xStar = (x - xStar) + (x₁ - x) by abel, map_add]
    rw [hx1, real_inner_comm (L (x₁ - xStar) + L (x₁ - x)) (y₁ - yStar)]
    nth_rw 1 [hx2]; simp only [inner_add_left, inner_sub_right]; ring
  have hF_ineq : 0 ≤ (τ : ℝ)⁻¹ * ⟪x₁ - xStar, x - x₁⟫_ℝ - ⟪L (x₁ - xStar), y - yStar⟫_ℝ := by
    simp only [inner_sub_right]; linarith
  have hG_ineq : 0 ≤ (σ : ℝ)⁻¹ * ⟪y₁ - yStar, y - y₁⟫_ℝ +
      ⟪y₁ - yStar, L ((2 : ℝ) • x₁ - x) - L xStar⟫_ℝ := by
    simp only [inner_sub_right]; linarith
  have hx_div : (τ : ℝ)⁻¹ * ⟪x₁ - xStar, x - x₁⟫_ℝ =
      ‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) - ‖x₁ - xStar‖ ^ 2 / (2 * (τ : ℝ)) -
        ‖x₁ - x‖ ^ 2 / (2 * (τ : ℝ)) := by field_simp; linarith [polar_sub_inner x x₁ xStar]
  have hy_div : (σ : ℝ)⁻¹ * ⟪y₁ - yStar, y - y₁⟫_ℝ =
      ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ)) - ‖y₁ - yStar‖ ^ 2 / (2 * (σ : ℝ)) -
        ‖y₁ - y‖ ^ 2 / (2 * (σ : ℝ)) := by field_simp; linarith [polar_sub_inner y y₁ yStar]
  simp only [chambollePockEnergy_def]; linarith

/-- Monotonicity (`Antitone`) of `n ↦ chambollePockEnergy L τ σ x_n y_n xStar yStar` along
`chambollePockThetaIter` at `θ = 1` when `τ * σ * ‖L‖ ^ 2 ≤ 1`. -/
theorem antitone_chambollePockEnergy_iter {F : H₁ → EReal} {GStar : H₂ → EReal} {L : H₁ →L[ℝ] H₂}
    {τ σ : ℝ≥0} (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : H₁ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F)
    (hGStar : TauCeti.IsProper GStar) (hGStar_conv : Convex ℝ {p : H₂ × ℝ | GStar p.1 ≤ p.2})
    (hGStar_lsc : LowerSemicontinuous GStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 ≤ 1) {xStar : H₁} {yStar : H₂}
    (hsad : WithLp.toLp 2 (xStar, yStar) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L))
    (x₀ : H₁) (y₀ : H₂) :
    Antitone (fun n ↦ chambollePockEnergy L τ σ
      (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ n).1
      (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ n).2 xStar yStar) :=
  antitone_nat_of_succ_le fun n ↦ by
    set p := chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ n; rw [chambollePockThetaIter_succ]
    linarith [chambollePockEnergy_step_le hF hF_conv hF_lsc hGStar hGStar_conv hGStar_lsc
        hτ hσ hsad p,
      chambollePockEnergy_nonneg hτ hσ hstep (chambollePockThetaStep F GStar L τ σ 1 p).1
        (chambollePockThetaStep F GStar L τ σ 1 p).2 p.1 p.2]

/-- Telescoping partial-sum bound on step energies along `chambollePockThetaIter` at `θ = 1` with
`τ * σ * ‖L‖ ^ 2 ≤ 1`. -/
theorem sum_chambollePockEnergy_step_le {F : H₁ → EReal} {GStar : H₂ → EReal} {L : H₁ →L[ℝ] H₂}
    {τ σ : ℝ≥0} (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : H₁ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F)
    (hGStar : TauCeti.IsProper GStar) (hGStar_conv : Convex ℝ {p : H₂ × ℝ | GStar p.1 ≤ p.2})
    (hGStar_lsc : LowerSemicontinuous GStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 ≤ 1) {xStar : H₁} {yStar : H₂}
    (hsad : WithLp.toLp 2 (xStar, yStar) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L))
    (x₀ : H₁) (y₀ : H₂) (N : ℕ) :
    ∑ n ∈ Finset.range N, chambollePockEnergy L τ σ
        (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ (n + 1)).1
        (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ (n + 1)).2
        (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ n).1
        (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ n).2 ≤
      chambollePockEnergy L τ σ x₀ y₀ xStar yStar := by
  set z := chambollePockThetaIter F GStar L τ σ 1 x₀ y₀
  have htel (M : ℕ) : (∑ n ∈ Finset.range M, chambollePockEnergy L τ σ (z (n + 1)).1 (z (n + 1)).2
      (z n).1 (z n).2) + chambollePockEnergy L τ σ (z M).1 (z M).2 xStar yStar ≤
      chambollePockEnergy L τ σ x₀ y₀ xStar yStar := by
    induction M with
    | zero => simp [z]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hs := chambollePockEnergy_step_le hF hF_conv hF_lsc hGStar hGStar_conv hGStar_lsc
        hτ hσ hsad (z k)
      rw [← chambollePockThetaIter_succ] at hs; linarith
  linarith [htel N, chambollePockEnergy_nonneg hτ hσ hstep (z N).1 (z N).2 xStar yStar]

private lemma norm_le_add_sqrt_of_div_le {E : Type*} [NormedAddCommGroup E]
    {v w : E} {μ C : ℝ} (hμ : 0 < μ) (hle : ‖v - w‖ ^ 2 / (2 * μ) ≤ C) :
    ‖v‖ ≤ ‖w‖ + Real.sqrt (2 * μ * C) := by
  have hsq : ‖v - w‖ ^ 2 ≤ 2 * μ * C := by rwa [div_le_iff₀ (by positivity), mul_comm] at hle
  have htri := norm_add_le (v - w) w; rw [sub_add_cancel] at htri
  linarith [Real.le_sqrt_of_sq_le hsq]

/-- **Boundedness and asymptotic regularity of Chambolle–Pock iterates** in arbitrary real Hilbert
spaces at `θ = 1` with `0 < τ`, `0 < σ`, and `τ * σ * ‖L‖ ^ 2 < 1`: the sequence is norm-bounded
and both primal and dual step displacements converge to `0`. -/
theorem tendsto_norm_chambollePockThetaIter_sub_zero {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : H₁ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F)
    (hGStar : TauCeti.IsProper GStar) (hGStar_conv : Convex ℝ {p : H₂ × ℝ | GStar p.1 ≤ p.2})
    (hGStar_lsc : LowerSemicontinuous GStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 < 1) {xStar : H₁} {yStar : H₂}
    (hsad : WithLp.toLp 2 (xStar, yStar) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L))
    (x₀ : H₁) (y₀ : H₂) :
    (∃ R : ℝ, ∀ n, ‖chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ n‖ ≤ R) ∧
      Tendsto (fun n ↦ ‖(chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ (n + 1)).1 -
        (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ n).1‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ (n + 1)).2 -
        (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ n).2‖) atTop (𝓝 0) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ; have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hc_pos : 0 < 1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖ :=
    sub_pos.2 (sqrt_mul_opNorm_lt_one' hstep)
  set z := chambollePockThetaIter F GStar L τ σ 1 x₀ y₀
  set C := chambollePockEnergy L τ σ x₀ y₀ xStar yStar / (1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖L‖)
  have hbdd : ∃ R : ℝ, ∀ n, ‖z n‖ ≤ R := by
    refine ⟨max (‖xStar‖ + Real.sqrt (2 * (τ : ℝ) * C))
      (‖yStar‖ + Real.sqrt (2 * (σ : ℝ) * C)), fun n ↦ ?_⟩
    have hsum_le : ‖(z n).1 - xStar‖ ^ 2 / (2 * (τ : ℝ)) +
        ‖(z n).2 - yStar‖ ^ 2 / (2 * (σ : ℝ)) ≤ C :=
      (le_div_iff₀' hc_pos).2
        ((mul_le_chambollePockEnergy L hτ hσ (z n).1 (z n).2 xStar yStar).trans
        (antitone_chambollePockEnergy_iter hF hF_conv hF_lsc hGStar hGStar_conv hGStar_lsc
          hτ hσ hstep.le hsad x₀ y₀ (Nat.zero_le n)))
    have hx_nn : 0 ≤ ‖(z n).1 - xStar‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
    have hy_nn : 0 ≤ ‖(z n).2 - yStar‖ ^ 2 / (2 * (σ : ℝ)) := by positivity
    exact max_le ((norm_le_add_sqrt_of_div_le hτ' (by linarith)).trans (le_max_left _ _))
      ((norm_le_add_sqrt_of_div_le hσ' (by linarith)).trans (le_max_right _ _))
  have hd_sum := summable_of_sum_range_le
    (fun n ↦ chambollePockEnergy_nonneg hτ hσ hstep.le (z (n + 1)).1 (z (n + 1)).2 (z n).1 (z n).2)
    (sum_chambollePockEnergy_step_le hF hF_conv hF_lsc hGStar hGStar_conv hGStar_lsc
      hτ hσ hstep.le hsad x₀ y₀)
  obtain ⟨hx_lim, hy_lim⟩ :=
    tendsto_norm_sub_of_chambollePockEnergy_tendsto hτ hσ hstep hd_sum.tendsto_atTop_zero
  exact ⟨hbdd, hx_lim, hy_lim⟩

end HilbertTheory

section FiniteDimConvergence
variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

/-- **Global convergence of primal-first Chambolle–Pock Algorithm 1**: in finite-dimensional real
Hilbert spaces, when `0 < τ`, `0 < σ`, `τ * σ * ‖L‖ ^ 2 < 1`, and `zeroSet (chambollePockKKTOp ...)`
is nonempty, `chambollePockIter` converges to some saddle KKT zero `zStar`. -/
theorem tendsto_chambollePockIter_zeroSet {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} (hF : IsProperPotential F)
    (hF_conv : Convex ℝ {q : H₁ × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    (hGStar : IsProperPotential GStar)
    (hGStar_conv : Convex ℝ {q : H₂ × ℝ | GStar q.1 ≤ q.2})
    (hGStar_lsc : LowerSemicontinuous GStar)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖L‖ ^ 2 < 1)
    (hΛ : (MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L)).Nonempty)
    (z₀ : WithLp 2 (H₁ × H₂)) :
    ∃ zStar ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L),
      Tendsto (chambollePockIter F GStar L τ σ z₀) atTop (𝓝 zStar) :=
  pppa_tendsto_zeroSet (isMetricOperator_chambollePockMetric L hτ hσ hstep)
    (isMaximalMonotone_chambollePockKKTOp L hF hF_conv hF_lsc hGStar hGStar_conv hGStar_lsc)
    hΛ zero_lt_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) summable_zero fun k ↦ by
      rw [chambollePockIter_succ, chambollePockStep_eq_precondResolvent hF hF_conv hF_lsc
        hGStar hGStar_conv hGStar_lsc hτ hσ hstep, sub_self, metricNorm_zero]

/-- **Finite-dimensional convergence of `chambollePockThetaIter` at `θ = 1`** to a saddle KKT zero
on `H₁ × H₂`. -/
theorem tendsto_chambollePockThetaIter_zeroSet {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {q : H₁ × ℝ | F q.1 ≤ q.2})
    (hF_lsc : LowerSemicontinuous F)
    (hGStar : TauCeti.IsProper GStar) (hGStar_conv : Convex ℝ {q : H₂ × ℝ | GStar q.1 ≤ q.2})
    (hGStar_lsc : LowerSemicontinuous GStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 < 1)
    (hΛ : (MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L)).Nonempty) (x₀ : H₁) (y₀ : H₂) :
    ∃ (xHat : H₁) (yHat : H₂),
      WithLp.toLp 2 (xHat, yHat) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) ∧
      Tendsto (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀) atTop (𝓝 (xHat, yHat)) := by
  obtain ⟨zStar, hzStar, hlim⟩ := tendsto_chambollePockIter_zeroSet
    (TauCeti.isProper_iff.1 hF) hF_conv hF_lsc
    (TauCeti.isProper_iff.1 hGStar) hGStar_conv hGStar_lsc
    (NNReal.coe_pos.2 hτ) (NNReal.coe_pos.2 hσ) hstep hΛ
    (WithLp.toLp 2 (x₀, y₀))
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  refine ⟨zStar.ofLp.1, zStar.ofLp.2, hzStar, ((e.continuous.tendsto zStar).comp hlim).congr
    fun k ↦ ?_⟩
  change e (chambollePockIter F GStar L (τ : ℝ) (σ : ℝ) (WithLp.toLp 2 (x₀, y₀)) k) = _
  rw [chambollePockIter_eq_toLp_thetaIter]; rfl

/-- **Saddle-point and primal minimization convergence**: when `GStar = fenchelConjugate G` for
proper lower semicontinuous convex `G`, `0 < τ`, `0 < σ`, `τ * σ * ‖L‖ ^ 2 < 1`, and the KKT zero
set is nonempty, `chambollePockIter` converges to a saddle point `(x*, y*)` whose primal component
`x*` globally minimizes `x ↦ F x + G (L x)`. -/
theorem tendsto_chambollePockIter_saddle_and_min {F : H₁ → EReal} {G : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} (hF : IsProperPotential F)
    (hF_conv : Convex ℝ {q : H₁ × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    (hG : IsProperPotential G)
    (hG_conv : Convex ℝ {q : H₂ × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖L‖ ^ 2 < 1)
    (hΛ : (MonotoneOperator.zeroSet
      (chambollePockKKTOp F (TauCeti.fenchelConjugate (innerₗ H₂) G) L)).Nonempty)
    (z₀ : WithLp 2 (H₁ × H₂)) :
    let GStar := TauCeti.fenchelConjugate (innerₗ H₂) G
    ∃ zStar ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L),
      Tendsto (chambollePockIter F GStar L τ σ z₀) atTop (𝓝 zStar) ∧
        F zStar.ofLp.1 ≠ ⊤ ∧ F zStar.ofLp.1 ≠ ⊥ ∧
        GStar zStar.ofLp.2 ≠ ⊤ ∧ GStar zStar.ofLp.2 ≠ ⊥ ∧
        (∀ y : H₂, F zStar.ofLp.1 + (⟪L zStar.ofLp.1, y⟫_ℝ : EReal) - GStar y ≤
          F zStar.ofLp.1 + (⟪L zStar.ofLp.1, zStar.ofLp.2⟫_ℝ : EReal) - GStar zStar.ofLp.2) ∧
        (∀ x : H₁,
          F zStar.ofLp.1 + (⟪L zStar.ofLp.1, zStar.ofLp.2⟫_ℝ : EReal) - GStar zStar.ofLp.2 ≤
            F x + (⟪L x, zStar.ofLp.2⟫_ℝ : EReal) - GStar zStar.ofLp.2) ∧
        IsMinOn (fun x ↦ F x + G (L x)) Set.univ zStar.ofLp.1 := by
  intro GStar
  have hGStar := fenchelConjugate_innerₗ_regularity hG hG_conv hG_lsc
  obtain ⟨zStar, hzStar, hlim⟩ := tendsto_chambollePockIter_zeroSet hF hF_conv hF_lsc
    hGStar.1 hGStar.2.1 hGStar.2.2 hτ hσ hstep hΛ z₀
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isSaddlePoint_of_mem_zeroSet_chambollePockKKTOp hzStar
  exact ⟨zStar, hzStar, hlim, h1, h2, h3, h4, h5, h6,
    isMinOn_primal_of_mem_zeroSet_chambollePockKKTOp hG hG_conv hG_lsc hzStar⟩

/-- **Finite-dimensional convergence of `chambollePockThetaDualFirstIter` (`θ = 1`)** from
arbitrary initialization `(x₀, xBar₀, y₀) : H₁ × H₁ × H₂` to `(xHat, xHat, yHat)` for a saddle KKT
zero `(xHat, yHat)`. -/
theorem tendsto_chambollePockThetaDualFirstIter_zeroSet {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {q : H₁ × ℝ | F q.1 ≤ q.2})
    (hF_lsc : LowerSemicontinuous F)
    (hGStar : TauCeti.IsProper GStar) (hGStar_conv : Convex ℝ {q : H₂ × ℝ | GStar q.1 ≤ q.2})
    (hGStar_lsc : LowerSemicontinuous GStar) (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 < 1)
    (hΛ : (MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L)).Nonempty)
    (x₀ xBar₀ : H₁) (y₀ : H₂) :
    ∃ (xHat : H₁) (yHat : H₂),
      WithLp.toLp 2 (xHat, yHat) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) ∧
      Tendsto (chambollePockThetaDualFirstIter F GStar L τ σ 1 x₀ xBar₀ y₀) atTop
        (𝓝 (xHat, xHat, yHat)) := by
  obtain ⟨xHat, yHat, hzHat, hu⟩ := tendsto_chambollePockThetaIter_zeroSet hF hF_conv hF_lsc
    hGStar hGStar_conv hGStar_lsc hτ hσ hstep hΛ x₀
    (TauCeti.proximalMap GStar σ (y₀ + (σ : ℝ) • L xBar₀))
  exact ⟨xHat, yHat, hzHat, tendsto_chambollePockThetaDualFirstIter_of_tendsto hu⟩

/-- **Global convergence of dual-first Chambolle–Pock Algorithm 1**: under `0 < τ`, `0 < σ`, and
`τ * σ * ‖L‖ ^ 2 < 1`, `chambollePockDualFirstIter` initialized at `(x₀, y₀)` converges to
`(x*, x*, y*)` for some `(x*, y*) ∈ zeroSet (chambollePockKKTOp F GStar L)`. -/
theorem tendsto_chambollePockDualFirstIter_zeroSet {F : H₁ → EReal} {GStar : H₂ → EReal}
    {L : H₁ →L[ℝ] H₂} (hF : IsProperPotential F)
    (hF_conv : Convex ℝ {q : H₁ × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    (hGStar : IsProperPotential GStar)
    (hGStar_conv : Convex ℝ {q : H₂ × ℝ | GStar q.1 ≤ q.2})
    (hGStar_lsc : LowerSemicontinuous GStar)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖L‖ ^ 2 < 1)
    (hΛ : (MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L)).Nonempty)
    (x₀ : H₁) (y₀ : H₂) :
    ∃ zStar ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L),
      Tendsto (chambollePockDualFirstIter F GStar L τ σ x₀ y₀) atTop
        (𝓝 (zStar.ofLp.1, zStar.ofLp.1, zStar.ofLp.2)) := by
  have hτ_coe : (Real.toNNReal τ : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  have hσ_coe : (Real.toNNReal σ : ℝ) = σ := Real.coe_toNNReal σ hσ.le
  have hproxF (u : H₁) : VariationalAnalysis.proximalOp F (Real.toNNReal τ) u =
      TauCeti.proximalMap F (Real.toNNReal τ) u := by
    rw [VariationalAnalysis.proximalOp_def, TauCeti.proximalMap_def]
  have hproxG (v : H₂) : VariationalAnalysis.proximalOp GStar (Real.toNNReal σ) v =
      TauCeti.proximalMap GStar (Real.toNNReal σ) v := by
    rw [VariationalAnalysis.proximalOp_def, TauCeti.proximalMap_def]
  obtain ⟨xHat, yHat, hzHat, hlim⟩ := tendsto_chambollePockThetaDualFirstIter_zeroSet
    (TauCeti.isProper_iff.2 hF) hF_conv hF_lsc
    (TauCeti.isProper_iff.2 hGStar) hGStar_conv hGStar_lsc
    (Real.toNNReal_pos.2 hτ) (Real.toNNReal_pos.2 hσ)
    (by simpa only [hτ_coe, hσ_coe] using hstep) hΛ x₀ x₀ y₀
  refine ⟨WithLp.toLp 2 (xHat, yHat), hzHat, hlim.congr fun k ↦ ?_⟩
  rw [chambollePockThetaDualFirstIter_eq_iterate, chambollePockDualFirstIter_def]
  refine congrFun (congrArg (fun f ↦ f^[k]) (funext fun q ↦ ?_)) (x₀, x₀, y₀)
  simp only [chambollePockThetaDualFirstStep_def, chambollePockDualFirstStep_apply,
    hτ_coe, hσ_coe, hproxF, hproxG]
  exact Prod.ext rfl (Prod.ext (by module) rfl)

/-- **Uncoupled Chambolle–Pock convergence theorem (`L = id`, `θ = 1`, `γ * τ < 1`)**: for proper
lower semicontinuous convex `φ, ψ : H → EReal` with an existing `IsPrimalDualSaddle φ ψ` pair, the
primal-first sequence from `(y₀, σ₀)` converges to a primal–dual saddle point `(yHat, σHat)`. -/
theorem tendsto_chambollePockThetaIter_id {φ ψ : H → EReal} {τ γ : ℝ≥0}
    (hφ : TauCeti.IsProper φ) (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hψ : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hτ : 0 < τ) (hγ : 0 < γ) (hγτ : (γ : ℝ) * (τ : ℝ) < 1)
    (hex : ∃ yStar σStar : H, IsPrimalDualSaddle φ ψ yStar σStar) (y₀ σ₀ : H) :
    ∃ yHat σHat : H, IsPrimalDualSaddle φ ψ yHat σHat ∧
      Tendsto (chambollePockThetaIter φ (TauCeti.fenchelConjugate (innerₗ H) ψ)
        (ContinuousLinearMap.id ℝ H) τ γ 1 y₀ σ₀) atTop (𝓝 (yHat, σHat)) := by
  obtain ⟨yStar, σStar, hsad⟩ := hex
  obtain ⟨yHat, σHat, hzHat, hlim⟩ := tendsto_chambollePockThetaIter_zeroSet hφ hφ_conv hφ_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hψ hψ_conv hψ_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) ψ)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ ψ) hτ hγ (step_id_lt_one H hγτ)
    ⟨WithLp.toLp 2 (yStar, σStar), mem_zeroSet_chambollePockKKTOp_id_iff.2 hsad⟩ y₀ σ₀
  exact ⟨yHat, σHat, mem_zeroSet_chambollePockKKTOp_id_iff.1 hzHat, hlim⟩

/-- **Uncoupled dual-first Chambolle–Pock convergence (`L = id`, `θ = 1`, `γ * τ < 1`)** from any
initialization `(y₀, yBar₀, σ₀) : H × H × H`. -/
theorem tendsto_chambollePockThetaDualFirstIter_id {φ ψ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hφ_lsc : LowerSemicontinuous φ)
    (hψ : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ)
    {τ γ : ℝ≥0} (hτ : 0 < τ) (hγ : 0 < γ) (hγτ : (γ : ℝ) * (τ : ℝ) < 1)
    (hsad : ∃ yStar σStar : H, IsPrimalDualSaddle φ ψ yStar σStar) (y₀ yBar₀ σ₀ : H) :
    ∃ yStar σStar : H, IsPrimalDualSaddle φ ψ yStar σStar ∧
      Tendsto (chambollePockThetaDualFirstIter φ (TauCeti.fenchelConjugate (innerₗ H) ψ)
        (ContinuousLinearMap.id ℝ H) τ γ 1 y₀ yBar₀ σ₀) atTop (𝓝 (yStar, yStar, σStar)) := by
  obtain ⟨yStar, σStar, hsadStar, hu⟩ := tendsto_chambollePockThetaIter_id hφ hφ_conv hφ_lsc
    hψ hψ_conv hψ_lsc hτ hγ hγτ hsad y₀
    (TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H) ψ) γ
      (σ₀ + (γ : ℝ) • ContinuousLinearMap.id ℝ H yBar₀))
  exact ⟨yStar, σStar, hsadStar, tendsto_chambollePockThetaDualFirstIter_of_tendsto hu⟩

end FiniteDimConvergence
end ResolventFejerAndConvergence

/-! ### 4. Sharpness Counterexamples and Nontrivial Positive Witnesses -/

section CounterexamplesAndWitnesses

private lemma chambollePockThetaStep_zero_indicator_zero {τ γ : ℝ≥0} (hτ : 0 < τ) (hγ : 0 < γ)
    (p : ℝ × ℝ) :
    chambollePockThetaStep (0 : ℝ → EReal)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator ({0} : Set ℝ)))
        (ContinuousLinearMap.id ℝ ℝ) τ γ 0 p =
      (p.1 - (τ : ℝ) * p.2, p.2 + (γ : ℝ) * (p.1 - (τ : ℝ) * p.2)) := by
  have hconj : TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator ({0} : Set ℝ)) = 0 :=
    funext fun ξ ↦ TauCeti.fenchelConjugate_erealIndicator_zero (innerₗ ℝ) ξ
  rw [chambollePockThetaStep_id_apply, hconj, proximalMap_zero_inner hτ, proximalMap_zero_inner hγ]
  simp [smul_eq_mul]

/-- **Conserved positive-definite quadratic invariant at `θ = 0`:** for `φ = 0` and
`ψ = erealIndicator {0}` on `ℝ` with `0 < τ` and `0 < γ`, the unextrapolated (`θ = 0`)
Chambolle–Pock iteration preserves `γ * y_n ^ 2 + τ * σ_n ^ 2 - γ * τ * y_n * σ_n`. -/
theorem chambollePockThetaIter_theta_zero_invariant {τ γ : ℝ≥0} (hτ : 0 < τ) (hγ : 0 < γ)
    (y₀ σ₀ : ℝ) (n : ℕ) :
    let p := chambollePockThetaIter (0 : ℝ → EReal)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator ({0} : Set ℝ)))
      (ContinuousLinearMap.id ℝ ℝ) τ γ 0 y₀ σ₀ n
    (γ : ℝ) * p.1 ^ 2 + (τ : ℝ) * p.2 ^ 2 - (γ : ℝ) * (τ : ℝ) * p.1 * p.2 =
      (γ : ℝ) * y₀ ^ 2 + (τ : ℝ) * σ₀ ^ 2 - (γ : ℝ) * (τ : ℝ) * y₀ * σ₀ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [chambollePockThetaIter_succ, chambollePockThetaStep_zero_indicator_zero hτ hγ]
    set p := chambollePockThetaIter (0 : ℝ → EReal)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.erealIndicator ({0} : Set ℝ)))
      (ContinuousLinearMap.id ℝ ℝ) τ γ 0 y₀ σ₀ k
    linarith [show (γ : ℝ) * (p.1 - (τ : ℝ) * p.2) ^ 2 +
        (τ : ℝ) * (p.2 + (γ : ℝ) * (p.1 - (τ : ℝ) * p.2)) ^ 2 -
        (γ : ℝ) * (τ : ℝ) * (p.1 - (τ : ℝ) * p.2) *
          (p.2 + (γ : ℝ) * (p.1 - (τ : ℝ) * p.2)) =
        (γ : ℝ) * p.1 ^ 2 + (τ : ℝ) * p.2 ^ 2 - (γ : ℝ) * (τ : ℝ) * p.1 * p.2 by ring]

/-- **Sharpness counterexample at `θ = 0`:** on `ℝ` with `φ = 0` and `ψ = erealIndicator {0}`, both
functionals are proper, convex, and lower semicontinuous, `(0, 0)` is the unique primal–dual saddle
point, and `τ = γ = 1 / 2` satisfies `γ * τ = 1 / 4 < 1`, yet the unextrapolated (`θ = 0`)
Chambolle–Pock sequence from `(1, 0)` does not converge. -/
theorem chambollePockThetaIter_theta_zero_not_convergent :
    let φ : ℝ → EReal := 0; let ψ : ℝ → EReal := TauCeti.erealIndicator ({0} : Set ℝ)
    let τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩; let γ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    TauCeti.IsProper φ ∧ Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
    TauCeti.IsProper ψ ∧ Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ ∧
    0 < τ ∧ 0 < γ ∧ (γ : ℝ) * (τ : ℝ) < 1 ∧
    (∀ y σ : ℝ, IsPrimalDualSaddle φ ψ y σ ↔ y = 0 ∧ σ = 0) ∧
    ¬ ∃ p : ℝ × ℝ, Tendsto (chambollePockThetaIter φ (TauCeti.fenchelConjugate (innerₗ ℝ) ψ)
      (ContinuousLinearMap.id ℝ ℝ) τ γ 0 1 0) atTop (𝓝 p) := by
  dsimp only
  set φ : ℝ → EReal := 0; set ψ : ℝ → EReal := TauCeti.erealIndicator ({0} : Set ℝ)
  set τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩; set γ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hτ : 0 < τ := by change (0 : ℝ) < 1 / 2; norm_num
  have hγ : 0 < γ := by change (0 : ℝ) < 1 / 2; norm_num
  have hγτ : (γ : ℝ) * (τ : ℝ) < 1 := by change (1 / 2 : ℝ) * (1 / 2 : ℝ) < 1; norm_num
  have ⟨hφ_prop, hφ_conv, hφ_lsc⟩ := zero_triple (H := ℝ)
  have hψ_prop : TauCeti.IsProper ψ :=
    TauCeti.isProper_erealIndicator_iff.2 (singleton_nonempty 0)
  have hψ_conv : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton 0)
  have hψ_lsc : LowerSemicontinuous ψ :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  have hsad_iff (y σ : ℝ) : IsPrimalDualSaddle φ ψ y σ ↔ y = 0 ∧ σ = 0 := by
    rw [isPrimalDualSaddle_iff_proximalMap_fixed hφ_prop hφ_conv hφ_lsc hψ_prop hψ_conv hψ_lsc
        hτ hγ y σ,
      show TauCeti.fenchelConjugate (innerₗ ℝ) ψ = 0 from
        funext fun ξ ↦ TauCeti.fenchelConjugate_erealIndicator_zero (innerₗ ℝ) ξ,
      proximalMap_zero_inner hτ, proximalMap_zero_inner hγ]
    simp only [smul_eq_mul, sub_eq_self, add_eq_left, mul_eq_zero]
    have hτne := (NNReal.coe_pos.2 hτ).ne'; have hγne := (NNReal.coe_pos.2 hγ).ne'; tauto
  refine ⟨hφ_prop, hφ_conv, hφ_lsc, hψ_prop, hψ_conv, hψ_lsc, hτ, hγ, hγτ, hsad_iff, ?_⟩
  rintro ⟨p, hp⟩
  have hψc_prop := TauCeti.isProper_fenchelConjugate_innerₗ hψ_prop hψ_conv hψ_lsc
  have hψc_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) ψ
  have hψc_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ ψ
  have hfix := tendsto_nhds_unique (((continuous_chambollePockThetaStep hφ_prop hφ_conv hφ_lsc
    hψc_prop hψc_conv hψc_lsc hτ hγ 0).tendsto p).comp hp) (hp.comp (tendsto_add_atTop_nat 1))
  obtain ⟨hp1, hp2⟩ := (hsad_iff p.1 p.2).1 (mem_zeroSet_chambollePockKKTOp_id_iff.1
    ((chambollePockThetaStep_eq_self_iff_mem_zeroSet hφ_prop hφ_conv hφ_lsc hψc_prop hψc_conv
      hψc_lsc hτ hγ 0 p).1 hfix))
  let Q : ℝ × ℝ → ℝ := fun q ↦ (γ : ℝ) * q.1 ^ 2 + (τ : ℝ) * q.2 ^ 2 - (γ : ℝ) * (τ : ℝ) * q.1 * q.2
  have hQ_cont : Continuous Q := by
    change Continuous (fun q : ℝ × ℝ ↦
      (γ : ℝ) * q.1 ^ 2 + (τ : ℝ) * q.2 ^ 2 - (γ : ℝ) * (τ : ℝ) * q.1 * q.2); fun_prop
  have hQ_const (n : ℕ) : Q (chambollePockThetaIter φ (TauCeti.fenchelConjugate (innerₗ ℝ) ψ)
      (ContinuousLinearMap.id ℝ ℝ) τ γ 0 1 0 n) = 1 / 2 := by
    have hinv := chambollePockThetaIter_theta_zero_invariant hτ hγ 1 0 n
    dsimp only [Q, φ, ψ] at hinv ⊢; rw [hinv]
    change (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2 : ℝ) * 0 ^ 2 - (1 / 2 : ℝ) * (1 / 2 : ℝ) * 1 * 0 = 1 / 2
    norm_num
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (hQ_const n).symm)
    (by simpa only [show Q p = 0 by simp [Q, hp1, hp2], Function.comp_def] using
      (hQ_cont.tendsto p).comp hp)
  norm_num at heq

/-- **Active `[Nontrivial]` Hilbert-space witness** for `IsPrimalDualSaddle`,
`chambollePockThetaStep`, and `chambollePockEnergy`: on any nontrivial real Hilbert space `H`, for
`φ(y) = ‖y‖ ^ 2 / 2`, `ψ = 0`, `τ = γ = 1 / 2`, `(0, 0)` is a primal–dual saddle point while
`(x₀, 0)` (`x₀ ≠ 0`) is not, has positive Lyapunov energy, and moves in one step. -/
theorem exists_nontrivial_hilbert_chambollePock_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (φ ψ : H → EReal) (τ γ : ℝ≥0) (x₀ : H),
      TauCeti.IsProper φ ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
      TauCeti.IsProper ψ ∧ Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ ∧
      0 < τ ∧ 0 < γ ∧ (γ : ℝ) * (τ : ℝ) < 1 ∧
      x₀ ≠ 0 ∧ IsPrimalDualSaddle φ ψ 0 0 ∧ ¬ IsPrimalDualSaddle φ ψ x₀ 0 ∧
      0 < chambollePockEnergy (ContinuousLinearMap.id ℝ H) τ γ x₀ 0 0 0 ∧
      (chambollePockThetaStep φ (TauCeti.fenchelConjugate (innerₗ H) ψ)
        (ContinuousLinearMap.id ℝ H) τ γ 1 (x₀, 0)).1 ≠ x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let φ : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal); let ψ : H → EReal := 0
  let τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hτ : 0 < τ := by change (0 : ℝ) < 1 / 2; norm_num
  have hγτ : (τ : ℝ) * (τ : ℝ) < 1 := by change (1 / 2 : ℝ) * (1 / 2 : ℝ) < 1; norm_num
  have ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := zero_triple (H := H)
  have hφ_sub0 : -(0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ 0 := by
    rw [neg_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H)
      TauCeti.isProper_half_norm_sq 0]
    intro z; simp only [norm_zero, zero_pow two_ne_zero, zero_div, EReal.coe_zero]
    exact EReal.coe_nonneg.2 (by positivity)
  have hψ_sub0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) ψ 0 := by
    rw [TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) hψ_prop 0]; exact fun _ ↦ le_rfl
  have hnot_sad : ¬ IsPrimalDualSaddle φ ψ x₀ 0 := fun hs ↦ by
    have hsub := hs.1
    rw [neg_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H)
      TauCeti.isProper_half_norm_sq x₀] at hsub
    have hle := hsub 0; simp only [norm_zero, zero_pow two_ne_zero, zero_div,
      EReal.coe_le_coe_iff] at hle
    have : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀; linarith [show 0 < ‖x₀‖ ^ 2 / 2 by positivity]
  have hE_pos : 0 < chambollePockEnergy (ContinuousLinearMap.id ℝ H) τ τ x₀ 0 0 0 := by
    rw [chambollePockEnergy_id_apply]
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, inner_zero_right]
    have : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀; have : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ; positivity
  have hmove : (chambollePockThetaStep φ (TauCeti.fenchelConjugate (innerₗ H) ψ)
      (ContinuousLinearMap.id ℝ H) τ τ 1 (x₀, 0)).1 ≠ x₀ := by
    rw [chambollePockThetaStep_fst, map_zero, smul_zero, sub_zero, TauCeti.proximalMap_half_norm_sq]
    intro heq
    have hsmul : ((1 + (τ : ℝ))⁻¹ - 1) • x₀ = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact hx₀ ((smul_eq_zero.1 hsmul).resolve_left (by
      change (1 + (1 / 2 : ℝ))⁻¹ - 1 ≠ 0; norm_num))
  exact ⟨φ, ψ, τ, τ, x₀, TauCeti.isProper_half_norm_sq, TauCeti.convex_epigraph_half_norm_sq,
    TauCeti.lowerSemicontinuous_half_norm_sq, hψ_prop, hψ_conv, hψ_lsc, hτ, hτ, hγτ, hx₀,
    (isPrimalDualSaddle_iff_mem_subdifferential hψ_prop hψ_conv hψ_lsc).2 ⟨hφ_sub0, hψ_sub0⟩,
    hnot_sad, hE_pos, hmove⟩

private lemma convex_epigraph_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : H) :
    Convex ℝ {q : H × ℝ | (((1 / 2 : ℝ) * ‖q.1 - a‖ ^ 2 : ℝ) : EReal) ≤ q.2} := by
  have hconv : ConvexOn ℝ Set.univ (fun x : H ↦ (1 / 2 : ℝ) * ‖x - a‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩; simp only [smul_eq_mul]
    have htri : ‖(c • x + d • y) - a‖ ≤ c * ‖x - a‖ + d * ‖y - a‖ := by
      have hvec : (c • x + d • y) - a = c • (x - a) + d • (y - a) := by
        calc (c • x + d • y) - a = (c • x + d • y) - (c + d) • a := by rw [hcd, one_smul]
          _ = c • (x - a) + d • (y - a) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hvec]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd])
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : c * ‖x - a‖ ^ 2 + d * ‖y - a‖ ^ 2 - (c * ‖x - a‖ + d * ‖y - a‖) ^ 2 =
        c * d * (‖x - a‖ - ‖y - a‖) ^ 2 := by
      linear_combination (c * ‖x - a‖ ^ 2 + d * ‖y - a‖ ^ 2) * hcd.symm
    nlinarith [sq_nonneg (‖x - a‖ - ‖y - a‖), mul_nonneg hc hd]
  convert hconv.convex_epigraph using 1
  ext ⟨x, r⟩; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]

private lemma sub_mem_subdiff_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a x : H) :
    x - a ∈ TauCeti.subdifferential (innerₗ H)
      (fun u : H ↦ (((1 / 2 : ℝ) * ‖u - a‖ ^ 2 : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro u; rw [innerₗ_apply_apply]
  have hnorm : ‖u - a‖ ^ 2 = ‖x - a‖ ^ 2 + 2 * ⟪u - x, x - a⟫_ℝ + ‖u - x‖ ^ 2 := by
    rw [show u - a = (x - a) + (u - x) by abel, norm_add_sq_real (x - a) (u - x),
      real_inner_comm (x - a) (u - x)]
  nlinarith [sq_nonneg ‖u - x‖]

private lemma eq_sub_of_mem_subdiff_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a x g : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H)
      (fun u : H ↦ (((1 / 2 : ℝ) * ‖u - a‖ ^ 2 : ℝ) : EReal)) x) : g = x - a := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hg
  have h1 := hg (x + (g - (x - a))); rw [innerₗ_apply_apply, add_sub_cancel_left] at h1
  have hnorm : ‖(x + (g - (x - a))) - a‖ ^ 2 =
      ‖x - a‖ ^ 2 + 2 * ⟪g - (x - a), x - a⟫_ℝ + ‖g - (x - a)‖ ^ 2 := by
    rw [show (x + (g - (x - a))) - a = (x - a) + (g - (x - a)) by abel,
      norm_add_sq_real (x - a) (g - (x - a)), real_inner_comm (x - a) (g - (x - a))]
  have hid : ⟪g - (x - a), g⟫_ℝ - ⟪g - (x - a), x - a⟫_ℝ = ‖g - (x - a)‖ ^ 2 := by
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))

/-- **Positive 2D Euclidean witness**: on `EuclideanSpace ℝ (Fin 2)` with `L = 2 • id`, shifted
quadratics `F x = ‖x - (5, 0)‖ ^ 2 / 2` and `G y = ‖y - (0, 5)‖ ^ 2 / 2`, and `τ = σ = 1 / 3`
(`τ * σ * ‖L‖ ^ 2 = 4 / 9 < 1`), `chambollePockIter` from any `z₀` converges to the unique nonzero
saddle point `((1, 2), (2, -1))` minimizing `F + G ∘ L`. -/
theorem exists_chambollePock_euclidean2_convergence (z₀ :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    let E := EuclideanSpace ℝ (Fin 2)
    let a : E := WithLp.toLp 2 ![5, 0]; let b : E := WithLp.toLp 2 ![0, 5]
    let xStar : E := WithLp.toLp 2 ![1, 2]; let yStar : E := WithLp.toLp 2 ![2, -1]
    let L : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E
    let F : E → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x - a‖ ^ 2 : ℝ) : EReal)
    let G : E → EReal := fun y ↦ (((1 / 2 : ℝ) * ‖y - b‖ ^ 2 : ℝ) : EReal)
    let GStar := TauCeti.fenchelConjugate (innerₗ E) G
    L ≠ 0 ∧ xStar ≠ 0 ∧ yStar ≠ 0 ∧
      WithLp.toLp 2 (xStar, yStar) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) ∧
      Tendsto (chambollePockIter F GStar L (1 / 3) (1 / 3) z₀) atTop
        (𝓝 (WithLp.toLp 2 (xStar, yStar))) ∧
      (∀ y : E, F xStar + (⟪L xStar, y⟫_ℝ : EReal) - GStar y ≤
        F xStar + (⟪L xStar, yStar⟫_ℝ : EReal) - GStar yStar) ∧
      (∀ x : E, F xStar + (⟪L xStar, yStar⟫_ℝ : EReal) - GStar yStar ≤
        F x + (⟪L x, yStar⟫_ℝ : EReal) - GStar yStar) ∧
      IsMinOn (fun x ↦ F x + G (L x)) Set.univ xStar := by
  intro E a b xStar yStar L F G GStar
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : E ↦ v 0)
      (show L (WithLp.toLp 2 ![1, 0]) = 0 by rw [h0]; rfl)
    change (2 : ℝ) * 1 = 0 at hc; norm_num at hc
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : E ↦ v 0) h0; change (1 : ℝ) = 0 at hc; norm_num at hc
  have hyStar_ne : yStar ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : E ↦ v 0) h0; change (2 : ℝ) = 0 at hc; norm_num at hc
  have hF_prop : IsProperPotential F := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hF_conv : Convex ℝ {q : E × ℝ | F q.1 ≤ q.2} := convex_epigraph_half_norm_sq_sub a
  have hF_lsc : LowerSemicontinuous F := (continuous_coe_real_ereal.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).lowerSemicontinuous
  have hG_prop : IsProperPotential G := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hG_conv : Convex ℝ {q : E × ℝ | G q.1 ≤ q.2} := convex_epigraph_half_norm_sq_sub b
  have hG_lsc : LowerSemicontinuous G := (continuous_coe_real_ereal.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).lowerSemicontinuous
  have hL_adj (v : E) : L.adjoint v = (2 : ℝ) • v := by
    apply ext_inner_left ℝ; intro u; rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪(2 : ℝ) • u, v⟫_ℝ = ⟪u, (2 : ℝ) • v⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right]
  have hL_norm : ‖L‖ = 2 := by
    rw [show L = (2 : ℝ) • ContinuousLinearMap.id ℝ E from rfl, norm_smul,
      Real.norm_of_nonneg (by norm_num), ContinuousLinearMap.norm_id, mul_one]
  have hzero_star :
      WithLp.toLp 2 (xStar, yStar) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) := by
    rw [mem_zeroSet_chambollePockKKTOp_iff, WithLp.ofLp_toLp]; refine ⟨?_, ?_⟩
    · have h1 : -L.adjoint yStar = xStar - a := by
        rw [hL_adj]; ext i; fin_cases i
        · change -(2 * 2 : ℝ) = 1 - 5; norm_num
        · change -(2 * (-1) : ℝ) = 2 - 0; norm_num
      simpa only [h1] using sub_mem_subdiff_half_norm_sq_sub a xStar
    · have h2 : yStar = L xStar - b := by
        ext i; fin_cases i
        · change (2 : ℝ) = 2 * 1 - 0; norm_num
        · change (-1 : ℝ) = 2 * 2 - 5; norm_num
      simpa only [flip_innerₗ] using
        TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E)
          (by simpa only [← h2] using sub_mem_subdiff_half_norm_sq_sub b (L xStar))
  obtain ⟨zLimit, hzLimit, hlim, _, _, _, _, hSaddle_y, hSaddle_x, hMin⟩ :=
    tendsto_chambollePockIter_saddle_and_min (τ := 1 / 3) (σ := 1 / 3)
      hF_prop hF_conv hF_lsc hG_prop hG_conv hG_lsc
      (by norm_num) (by norm_num) (by rw [hL_norm]; norm_num)
      ⟨WithLp.toLp 2 (xStar, yStar), hzero_star⟩ z₀
  have huniq : zLimit = WithLp.toLp 2 (xStar, yStar) := by
    obtain ⟨hF_sub, hGStar_sub⟩ := mem_zeroSet_chambollePockKKTOp_iff.mp hzLimit
    have hF_eq := eq_sub_of_mem_subdiff_half_norm_sq_sub hF_sub
    have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hG_conv hG_lsc hG_prop.ne_bot
    have hG_eq := eq_sub_of_mem_subdiff_half_norm_sq_sub
      ((TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E)
        (by simpa only [flip_innerₗ] using congrFun hbiconj (L zLimit.ofLp.1))).mp
        (by simpa only [flip_innerₗ] using hGStar_sub))
    have hx_eq : zLimit.ofLp.1 = xStar := by
      rw [hG_eq, hL_adj] at hF_eq; ext i; have hi := congrArg (fun v : E ↦ v i) hF_eq; fin_cases i
      · change -(2 * (2 * zLimit.ofLp.1 0 - 0)) = zLimit.ofLp.1 0 - 5 at hi
        change zLimit.ofLp.1 0 = 1; linarith
      · change -(2 * (2 * zLimit.ofLp.1 1 - 5)) = zLimit.ofLp.1 1 - 0 at hi
        change zLimit.ofLp.1 1 = 2; linarith
    have hy_eq : zLimit.ofLp.2 = yStar := by
      rw [hG_eq, hx_eq]; ext i; fin_cases i
      · change (2 : ℝ) * 1 - 0 = 2; norm_num
      · change (2 : ℝ) * 2 - 5 = -1; norm_num
    apply WithLp.ofLp_injective
    exact Prod.ext hx_eq hy_eq
  rw [huniq] at hlim hSaddle_y hSaddle_x hMin
  exact ⟨hL_ne, hxStar_ne, hyStar_ne, hzero_star, hlim, hSaddle_y, hSaddle_x, hMin⟩

/-- **Critical step-size boundary witness**: for `τ = σ = 1` and `L = id_ℝ` (`τ * σ * ‖L‖ ^ 2 = 1`),
`chambollePockMetric L τ σ` fails to be a metric operator for any bounds `(lMin, lMax)`. -/
theorem not_isMetricOperator_chambollePockMetric_critical :
    ¬ ∃ lMin lMax : ℝ, MonotoneOperator.IsMetricOperator
      (chambollePockMetric (ContinuousLinearMap.id ℝ ℝ) 1 1) lMin lMax := by
  rintro ⟨lMin, lMax, hM⟩
  let v : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
  have hle := hM.lower_le v
  rw [show ‖v‖ ^ 2 = 2 by rw [WithLp.prod_norm_sq_eq_of_L2]; norm_num [v],
    show ⟪v, chambollePockMetric (ContinuousLinearMap.id ℝ ℝ) 1 1 v⟫_ℝ = 0 by
      simp [chambollePockMetric_apply, ContinuousLinearMap.adjoint_id, v]] at hle
  linarith [hM.pos_lower]

/-- **Supercritical exponential blow-up**: for `τ = σ = 2`, `L = id_ℝ` (`τ * σ * ‖L‖ ^ 2 = 4 > 1`),
and `F = GStar = 0`, the iterates from `(0, 1)` satisfy `6 ^ k ≤ ‖z_k‖` for every `k : ℕ`. -/
theorem norm_chambollePockIter_ge_six_pow_of_supercritical (k : ℕ) :
    (6 : ℝ) ^ k ≤ ‖chambollePockIter (0 : ℝ → EReal) (0 : ℝ → EReal)
      (ContinuousLinearMap.id ℝ ℝ) 2 2 (WithLp.toLp 2 (0, 1)) k‖ := by
  let z := chambollePockIter (0 : ℝ → EReal) (0 : ℝ → EReal) (ContinuousLinearMap.id ℝ ℝ) 2 2
    (WithLp.toLp 2 (0, 1))
  have hprox (u : ℝ) : VariationalAnalysis.proximalOp (0 : ℝ → EReal) (Real.toNNReal 2) u = u := by
    rw [VariationalAnalysis.proximalOp_def, ← TauCeti.proximalMap_def]
    exact proximalMap_zero_inner (Real.toNNReal_pos.2 (by norm_num : (0 : ℝ) < 2)) u
  have hstep (n : ℕ) : (z (n + 1)).ofLp.1 = (z n).ofLp.1 - 2 * (z n).ofLp.2 ∧
      (z (n + 1)).ofLp.2 = 2 * (z n).ofLp.1 - 7 * (z n).ofLp.2 := by
    have hz : z (n + 1) = chambollePockStep 0 0 (ContinuousLinearMap.id ℝ ℝ) 2 2 (z n) :=
      chambollePockIter_succ _ _ _ _ _ _ n
    simp only [hz, chambollePockStep_apply, chambollePockPrimalStep_apply,
      chambollePockDualStep_apply, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      smul_eq_mul, hprox, WithLp.ofLp_toLp]
    refine ⟨trivial, ?_⟩; ring
  have hinv (n : ℕ) : 0 ≤ (-1 : ℝ) ^ n * (z n).ofLp.1 ∧
      2 * ((-1 : ℝ) ^ n * (z n).ofLp.1) ≤ (-1 : ℝ) ^ n * (z n).ofLp.2 ∧
      (6 : ℝ) ^ n ≤ (-1 : ℝ) ^ n * (z n).ofLp.2 := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      obtain ⟨hx1, hy1⟩ := hstep n
      rw [hx1, hy1, show (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n by rw [pow_succ]; ring,
        show (6 : ℝ) ^ (n + 1) = 6 * (6 : ℝ) ^ n by rw [pow_succ]; ring]
      exact ⟨by linarith, by linarith, by linarith⟩
  have hy_abs : (6 : ℝ) ^ k ≤ |(z k).ofLp.2| := (hinv k).2.2.trans ((le_abs_self _).trans_eq
    (by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]))
  have hsq : |(z k).ofLp.2| ^ 2 ≤ ‖z k‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change |(z k).ofLp.2| ^ 2 ≤ ‖(z k).ofLp.1‖ ^ 2 + ‖(z k).ofLp.2‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (z k).ofLp.1]
  exact hy_abs.trans (by nlinarith [abs_nonneg (z k).ofLp.2, norm_nonneg (z k)])

/-- **Sharpness of `τ * σ * ‖L‖ ^ 2 < 1`:** at `τ = σ = 2`, `L = id_ℝ`, and `F = GStar = 0`,
`(0, 0)` belongs to `zeroSet (chambollePockKKTOp F GStar L)`, yet the Chambolle–Pock sequence from
`(0, 1)` is unbounded and fails to converge. -/
theorem not_tendsto_chambollePockIter_of_supercritical :
    let F : ℝ → EReal := 0; let GStar : ℝ → EReal := 0; let L := ContinuousLinearMap.id ℝ ℝ
    WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) ∧
      ¬ Bornology.IsBounded (Set.range (chambollePockIter F GStar L 2 2 (WithLp.toLp 2 (0, 1)))) ∧
      ¬ ∃ zStar : WithLp 2 (ℝ × ℝ),
        Tendsto (chambollePockIter F GStar L 2 2 (WithLp.toLp 2 (0, 1))) atTop (𝓝 zStar) := by
  intro F GStar L
  have hzero : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈
      MonotoneOperator.zeroSet (chambollePockKKTOp F GStar L) := by
    rw [mem_zeroSet_chambollePockKKTOp_iff, WithLp.ofLp_toLp]
    simp only [map_zero, neg_zero, TauCeti.mem_subdifferential_iff]
    exact ⟨⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ ↦ by simp [F]⟩,
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ ↦ by simp [GStar]⟩⟩
  have h_unbdd : ¬ Bornology.IsBounded
      (Set.range (chambollePockIter F GStar L 2 2 (WithLp.toLp 2 (0, 1)))) := by
    rw [isBounded_iff_forall_norm_le]; rintro ⟨C, hC⟩
    have hpow (m : ℕ) : (m : ℝ) < (6 : ℝ) ^ m := by
      induction m with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ]; push_cast
        linarith [show (1 : ℝ) ≤ (6 : ℝ) ^ n from one_le_pow₀ (by norm_num)]
    obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
    linarith [hC _ (Set.mem_range_self k), norm_chambollePockIter_ge_six_pow_of_supercritical k,
      (le_max_left C 0).trans_lt (hk.trans (hpow k))]
  refine ⟨hzero, h_unbdd, fun ⟨zStar, hlim⟩ ↦ ?_⟩
  apply h_unbdd; rw [isBounded_iff_forall_norm_le]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let z := chambollePockIter F GStar L 2 2 (WithLp.toLp 2 (0, 1))
  refine ⟨(∑ i ∈ Finset.range N, ‖z i‖) + (‖zStar‖ + 1), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < N
  · linarith [Finset.single_le_sum (fun i _ ↦ norm_nonneg (z i)) (Finset.mem_range.mpr hk),
      norm_nonneg zStar]
  · have hlt := hN k (le_of_not_gt hk); rw [dist_eq_norm] at hlt
    linarith [norm_le_norm_sub_add (z k) zStar,
      Finset.sum_nonneg fun i (_ : i ∈ Finset.range N) ↦ norm_nonneg (z i)]

end CounterexamplesAndWitnesses

end Optimization

end
