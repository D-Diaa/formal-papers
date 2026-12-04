/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.HardyLittlewood

/-!
# Finite-Level Littlewood–Paley `$g_\lambda^*$` Inequality

This module proves the finite-level Hilbert-valued Littlewood–Paley `$g_\lambda^*$` inequality
for entire functions `F : ℂ → Fin M → ℂ` and `0 < p < 2`:
`∫ θ in 0..1, (gLambdaSq F' lam L θ) ^ (p / 2) ≤ C(p) * ∫ φ in 0..1, vecNorm (F (e^{2πiφ})) ^ p`,
where `lam = (4 / p) * (2 - p) + 2` and `C(p) = 2 * 512 ^ 2 * 256 + 8 / p ^ 2` is independent of
both the truncation level `L ≥ 1` and the Hilbert-space dimension `M`.
-/

@[expose] public section

open scoped BigOperators Real Laplacian
open Complex Finset Real MeasureTheory HardyMaximal HardyLittlewood PolydiscHardy SmoothRamp

namespace LittlewoodPaley

/-- Continuity of a parameter-dependent interval integral `x ↦ ∫ φ in a..b, g x φ` when
`g : ℝ × ℝ → ℝ → ℝ` is jointly continuous on `(ℝ × ℝ) × ℝ`. -/
private lemma continuous_intervalIntegral_prod {a b : ℝ} (hab : a ≤ b)
    {g : ℝ × ℝ → ℝ → ℝ} (hg : Continuous fun q : (ℝ × ℝ) × ℝ ↦ g q.1 q.2) :
    Continuous fun x : ℝ × ℝ ↦ ∫ φ in a..b, g x φ := by
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ B)
    (Filter.Eventually.of_forall fun x ↦
      (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrableOn_const (by simp))
    (Filter.Eventually.of_forall fun φ ↦
      (hg.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
  exact hB (x, φ) ⟨hx, Set.Ioc_subset_Icc_self hφ⟩

/-- Integral bound `∫_0^1 (1 + torusDist θ φ / δ)^{-2} dθ ≤ 2 * δ` for `δ > 0`. -/
theorem integral_inv_one_add_torusDist_sq_le {δ : ℝ} (hδ : 0 < δ) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..1, (1 + torusDist θ φ / δ) ^ (-(2 : ℝ)) ≤ 2 * δ := by
  have hper : Function.Periodic (fun θ : ℝ ↦ (1 + torusDist θ φ / δ) ^ (-(2 : ℝ))) 1 := fun θ ↦ by
    have h1 : torusDist (θ + 1) φ = torusDist θ φ := by
      simpa using torusDist_add_int_left θ φ 1
    dsimp only; rw [h1]
  have hshift : ∫ θ in (0 : ℝ)..1, (1 + torusDist θ φ / δ) ^ (-(2 : ℝ)) =
      ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (1 + |u| / δ) ^ (-(2 : ℝ)) := by
    have hpeq := hper.intervalIntegral_add_eq (φ - 1 / 2) 0
    have hadd : φ - 1 / 2 + 1 = φ + 1 / 2 := by ring
    rw [hadd, zero_add] at hpeq
    rw [← hpeq]
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun θ : ℝ ↦ (1 + torusDist θ φ / δ) ^ (-(2 : ℝ))) φ
      (a := (-(1 / 2) : ℝ)) (b := (1 / 2 : ℝ))
    have hsub : φ + -(1 / 2 : ℝ) = φ - 1 / 2 := by ring
    rw [hsub] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at hu
    have habs : |φ + u - φ| ≤ 1 / 2 := by rw [add_sub_cancel_left]; exact abs_le.mpr hu
    rw [torusDist_eq_abs_of_abs_le_half habs, add_sub_cancel_left]
  rw [hshift]
  have hcont : Continuous fun u : ℝ ↦ (1 + |u| / δ) ^ (-(2 : ℝ)) :=
    (continuous_const.add (continuous_abs.div_const δ)).rpow_const fun u ↦ Or.inl (by
      change 1 + |u| / δ ≠ 0
      linarith [div_nonneg (abs_nonneg u) hδ.le])
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (-(1 / 2) : ℝ)) (b := (0 : ℝ)) (c := (1 / 2 : ℝ))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have heven : ∫ u in (-(1 / 2) : ℝ)..0, (1 + |u| / δ) ^ (-(2 : ℝ)) =
      ∫ u in (0 : ℝ)..(1 / 2), (1 + u / δ) ^ (-(2 : ℝ)) := by
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ ↦ (1 + |u| / δ) ^ (-(2 : ℝ))) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    simp only [neg_zero, abs_neg] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
    rw [abs_of_nonneg hu.1]
  have hpos_side : ∫ u in (0 : ℝ)..(1 / 2), (1 + |u| / δ) ^ (-(2 : ℝ)) =
      ∫ u in (0 : ℝ)..(1 / 2), (1 + u / δ) ^ (-(2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
    rw [abs_of_nonneg hu.1]
  rw [heven, hpos_side]
  -- Evaluate `∫_0^{1/2} (1 + u/δ)^{-2} du` by 1D FTC with antiderivative `-δ * (1 + u/δ)⁻¹`.
  have hftc : ∫ u in (0 : ℝ)..(1 / 2), (1 + u / δ) ^ (-(2 : ℝ)) =
      -δ * (1 + (1 / 2 : ℝ) / δ)⁻¹ - (-δ * (1 + (0 : ℝ) / δ)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -δ * (1 + u / δ)⁻¹)
      (fun u hu ↦ ?_) ?_
    · rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
      have hpos : 0 < 1 + u / δ := by linarith [div_nonneg hu.1 hδ.le]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s / δ) (1 / δ) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id' u).div_const δ)
      have hd2 := (hd1.inv hpos.ne').const_mul (-δ)
      convert hd2 using 1
      have hpow : (1 + u / δ) ^ (-(2 : ℝ)) = ((1 + u / δ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hpos.le, Real.rpow_two]
      rw [hpow]; field_simp [hδ.ne', hpos.ne']
    · refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      refine ((continuousOn_const.add (continuousOn_id.div_const δ)).rpow_const fun u hu ↦
        Or.inl (by change 1 + u / δ ≠ 0; linarith [div_nonneg hu.1 hδ.le]))
  rw [hftc]
  have hpos_half : 0 < 1 + (1 / 2 : ℝ) / δ := by positivity
  have hterm_nn : 0 ≤ δ * (1 + (1 / 2 : ℝ) / δ)⁻¹ := by positivity
  simp only [zero_div, add_zero, inv_one, mul_one]
  linarith

/-- Finite-level Littlewood–Paley `$g_\lambda^*$` square function on `[1/2, 1 - 2^{-L}]`. -/
noncomputable def gLambdaSq {M : ℕ} (F' : ℂ → Fin M → ℂ) (lam : ℝ) (L : ℕ) (θ : ℝ) : ℝ :=
  ∫ r in (1 / 2 : ℝ)..(1 - ((2 : ℝ) ^ L)⁻¹),
    ∫ φ in (0 : ℝ)..1,
      (1 + torusDist θ φ / (1 - r)) ^ (-lam) * vecNorm (F' ((r : ℂ) * unitCircle φ)) ^ 2

@[simp] theorem gLambdaSq_add_one {M : ℕ} (F' : ℂ → Fin M → ℂ) (lam : ℝ) (L : ℕ) (θ : ℝ) :
    gLambdaSq F' lam L (θ + 1) = gLambdaSq F' lam L θ := by
  unfold gLambdaSq
  refine intervalIntegral.integral_congr fun r _ ↦ intervalIntegral.integral_congr fun φ _ ↦ ?_
  have h1 : torusDist (θ + 1) φ = torusDist θ φ := by
    simpa using torusDist_add_int_left θ φ 1
  rw [h1]

theorem gLambdaSq_nonneg {M : ℕ} (F' : ℂ → Fin M → ℂ) (lam : ℝ) {L : ℕ} (hL : 1 ≤ L) (θ : ℝ) :
    0 ≤ gLambdaSq F' lam L θ := by
  have hr_le : (1 / 2 : ℝ) ≤ 1 - ((2 : ℝ) ^ L)⁻¹ := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
      have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
      exact_mod_cast this
    have hinv : ((2 : ℝ) ^ L)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    linarith
  refine intervalIntegral.integral_nonneg hr_le fun r hr ↦
    intervalIntegral.integral_nonneg zero_le_one fun φ _ ↦ ?_
  have hr1 : r < 1 := by
    have : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ := by positivity
    linarith [hr.2]
  have hpos : 0 < 1 + torusDist θ φ / (1 - r) := by
    linarith [div_nonneg (torusDist_nonneg θ φ) (sub_pos.mpr hr1).le]
  exact mul_nonneg (Real.rpow_nonneg hpos.le _) (sq_nonneg _)

private noncomputable def dSafe (L : ℕ) (r : ℝ) : ℝ :=
  max (1 - r) ((2 : ℝ) ^ L)⁻¹

private lemma dSafe_pos (L : ℕ) (r : ℝ) : 0 < dSafe L r :=
  lt_of_lt_of_le (by positivity) (le_max_right _ _)

private lemma dSafe_eq {L : ℕ} {r : ℝ} (hr : r ≤ 1 - ((2 : ℝ) ^ L)⁻¹) : dSafe L r = 1 - r :=
  max_eq_left (by linarith)

private lemma continuous_dSafe (L : ℕ) : Continuous (dSafe L) :=
  (continuous_const.sub continuous_id).max continuous_const

private noncomputable def regK {M : ℕ} (F F' : ℂ → Fin M → ℂ) (p ε : ℝ) (L : ℕ)
    (θ r φ : ℝ) : ℝ :=
  (1 + torusDist θ φ / dSafe L r) ^ (-(2 : ℝ)) *
    (vecNorm (F ((r : ℂ) * unitCircle φ)) ^ 2 + ε) ^ (p / 2 - 1) *
    vecNorm (F' ((r : ℂ) * unitCircle φ)) ^ 2

private lemma continuous_regK {M : ℕ} {F F' : ℂ → Fin M → ℂ}
    (hF : ∀ m, Continuous fun z ↦ F z m) (hF' : ∀ m, Continuous fun z ↦ F' z m)
    (p : ℝ) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    Continuous fun q : (ℝ × ℝ) × ℝ ↦ regK F F' p ε L q.1.1 q.1.2 q.2 := by
  have hbase : Continuous fun q : (ℝ × ℝ) × ℝ ↦ 1 + torusDist q.1.1 q.2 / dSafe L q.1.2 :=
    continuous_const.add
      ((continuous_torusDist.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).div
        ((continuous_dSafe L).comp (continuous_snd.comp continuous_fst))
        fun q ↦ (dSafe_pos L q.1.2).ne')
  have hz : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2 : ℂ) * unitCircle q.2 :=
    (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_unitCircle.comp continuous_snd)
  have hg_c : Continuous fun q : (ℝ × ℝ) × ℝ ↦
      vecNorm (F ((q.1.2 : ℂ) * unitCircle q.2)) ^ 2 + ε :=
    (((continuous_vecNorm hF).pow 2).comp hz).add continuous_const
  refine ((hbase.rpow_const fun q ↦ Or.inl ?_).mul (hg_c.rpow_const fun q ↦ Or.inl ?_)).mul
    (((continuous_vecNorm hF').pow 2).comp hz)
  · linarith [div_nonneg (torusDist_nonneg q.1.1 q.2) (dSafe_pos L q.1.2).le]
  · linarith [sq_nonneg (vecNorm (F ((q.1.2 : ℂ) * unitCircle q.2)))]

private lemma half_le_one_sub_inv_pow {L : ℕ} (hL : 1 ≤ L) :
    (1 / 2 : ℝ) ≤ 1 - ((2 : ℝ) ^ L)⁻¹ := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    exact_mod_cast this
  have hinv : ((2 : ℝ) ^ L)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  linarith

private lemma continuous_gLambdaSq {M : ℕ} {F' : ℂ → Fin M → ℂ}
    (hF' : ∀ m, Continuous fun z ↦ F' z m) (lam : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    Continuous (gLambdaSq F' lam L) := by
  set b : ℝ := 1 - ((2 : ℝ) ^ L)⁻¹
  have hb_lo : (1 / 2 : ℝ) ≤ b := half_le_one_sub_inv_pow hL
  let K : ℝ × ℝ → ℝ → ℝ := fun x φ ↦
    (1 + torusDist x.1 φ / dSafe L x.2) ^ (-lam) *
      vecNorm (F' ((x.2 : ℂ) * unitCircle φ)) ^ 2
  have hK3 : Continuous fun q : (ℝ × ℝ) × ℝ ↦ K q.1 q.2 := by
    have hbase : Continuous fun q : (ℝ × ℝ) × ℝ ↦ 1 + torusDist q.1.1 q.2 / dSafe L q.1.2 :=
      continuous_const.add
        ((continuous_torusDist.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).div
          ((continuous_dSafe L).comp (continuous_snd.comp continuous_fst))
          fun q ↦ (dSafe_pos L q.1.2).ne')
    refine (hbase.rpow_const fun q ↦ Or.inl ?_).mul
      (((continuous_vecNorm hF').pow 2).comp
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
          (continuous_unitCircle.comp continuous_snd)))
    linarith [div_nonneg (torusDist_nonneg q.1.1 q.2) (dSafe_pos L q.1.2).le]
  have hK_cont : Continuous fun x : ℝ × ℝ ↦ ∫ φ in (0 : ℝ)..1, K x φ :=
    continuous_intervalIntegral_prod zero_le_one hK3
  have hrew : gLambdaSq F' lam L =
      fun θ ↦ ∫ r in (1 / 2 : ℝ)..b, ∫ φ in (0 : ℝ)..1, K (θ, r) φ := by
    ext θ; unfold gLambdaSq
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hb_lo] at hr
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [K]; rw [dSafe_eq hr.2]
  rw [hrew]
  exact continuous_intervalIntegral_of_continuous hb_lo hK_cont

private lemma gLambdaSq_rpow_le_peetre_add {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {p ε : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L) (θ : ℝ) :
    let F' : ℂ → Fin M → ℂ := fun z m ↦ deriv (fun w ↦ F w m) z
    let lam : ℝ := (4 / p) * (2 - p) + 2
    let h : ℝ → ℝ := fun ψ ↦ vecNorm (F (unitCircle ψ)) ^ (p / 2)
    (gLambdaSq F' lam L θ) ^ (p / 2) ≤
      (512 * shiftedMaxStep L h θ + ε ^ (p / 4)) ^ 2 +
        ∫ r in (1 / 2 : ℝ)..(1 - ((2 : ℝ) ^ L)⁻¹),
          ∫ φ in (0 : ℝ)..1, regK F F' p ε L θ r φ := by
  intro F' lam h
  set b : ℝ := 1 - ((2 : ℝ) ^ L)⁻¹
  have hb_lo : (1 / 2 : ℝ) ≤ b := half_le_one_sub_inv_pow hL
  have hb_lt1 : b < 1 := by
    dsimp only [b]; linarith [show (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ by positivity]
  have hF'_diff : ∀ m, Differentiable ℂ fun z ↦ F' z m := fun m ↦
    ((hF m).contDiff.of_le le_top |>.deriv' (n := 1)).differentiable one_ne_zero
  have hh_nn : ∀ ψ : ℝ, 0 ≤ h ψ := fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  set A : ℝ := 512 * shiftedMaxStep L h θ + ε ^ (p / 4)
  have hA_pos : 0 < A := by
    dsimp only [A]
    linarith [shiftedMaxStep_nonneg (L := L) hh_nn θ, Real.rpow_pos_of_pos hε (p / 4)]
  set Ival : ℝ := ∫ r in (1 / 2 : ℝ)..b, ∫ φ in (0 : ℝ)..1, regK F F' p ε L θ r φ
  have hIval_nn : 0 ≤ Ival := by
    refine intervalIntegral.integral_nonneg hb_lo fun r _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun φ _ ↦ ?_
    dsimp only [regK]
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg ?_ _) (Real.rpow_nonneg ?_ _)) (sq_nonneg _)
    · linarith [div_nonneg (torusDist_nonneg θ φ) (dSafe_pos L r).le]
    · linarith [sq_nonneg (vecNorm (F ((r : ℂ) * unitCircle φ)))]
  set E : ℝ := (4 / p) * (1 - p / 2)
  have hE_pos : 0 < E := by
    dsimp only [E]; exact mul_pos (div_pos (by norm_num) hp0) (by linarith)
  have hKreg := continuous_regK (fun m ↦ (hF m).continuous) (fun m ↦ (hF'_diff m).continuous) p hε L
  have hmul_gL : gLambdaSq F' lam L θ ≤ A ^ E * Ival := by
    have hgL_eq : gLambdaSq F' lam L θ = ∫ r in (1 / 2 : ℝ)..b, ∫ φ in (0 : ℝ)..1,
        (1 + torusDist θ φ / dSafe L r) ^ (-lam) *
          vecNorm (F' ((r : ℂ) * unitCircle φ)) ^ 2 := by
      unfold gLambdaSq
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hb_lo] at hr
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [dSafe_eq hr.2]
    rw [hgL_eq]
    dsimp only [Ival]
    rw [← intervalIntegral.integral_const_mul]
    have hKlam : Continuous fun q : ℝ × ℝ ↦
        (1 + torusDist θ q.2 / dSafe L q.1) ^ (-lam) *
          vecNorm (F' ((q.1 : ℂ) * unitCircle q.2)) ^ 2 := by
      have hbase : Continuous fun q : ℝ × ℝ ↦ 1 + torusDist θ q.2 / dSafe L q.1 :=
        continuous_const.add
          ((continuous_torusDist.comp (continuous_const.prodMk continuous_snd)).div
            ((continuous_dSafe L).comp continuous_fst) fun q ↦ (dSafe_pos L q.1).ne')
      refine (hbase.rpow_const fun q ↦ Or.inl ?_).mul
        (((continuous_vecNorm fun m ↦ (hF'_diff m).continuous).pow 2).comp
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            (continuous_unitCircle.comp continuous_snd)))
      linarith [div_nonneg (torusDist_nonneg θ q.2) (dSafe_pos L q.1).le]
    have hintL : IntervalIntegrable (fun r ↦ ∫ φ in (0 : ℝ)..1,
        (1 + torusDist θ φ / dSafe L r) ^ (-lam) *
          vecNorm (F' ((r : ℂ) * unitCircle φ)) ^ 2) volume (1 / 2) b :=
      (continuous_intervalIntegral_of_continuous zero_le_one hKlam).intervalIntegrable (1 / 2) b
    have hcontR_in : Continuous fun r : ℝ ↦ ∫ φ in (0 : ℝ)..1, regK F F' p ε L θ r φ := by
      refine continuous_intervalIntegral_of_continuous
        (K := fun q : ℝ × ℝ ↦ regK F F' p ε L θ q.1 q.2) zero_le_one ?_
      have hcomp := hKreg.comp
        (((continuous_const : Continuous fun _ : ℝ × ℝ ↦ θ).prodMk continuous_fst).prodMk
          continuous_snd)
      simpa only [Function.comp_def] using hcomp
    refine intervalIntegral.integral_mono_on hb_lo hintL
      (((continuous_const : Continuous fun _ : ℝ ↦ A ^ E).mul hcontR_in).intervalIntegrable
        (1 / 2) b) fun r hr ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    have hd_eq : dSafe L r = 1 - r := dSafe_eq hr.2
    have hcont1 : Continuous fun φ : ℝ ↦
        (1 + torusDist θ φ / dSafe L r) ^ (-lam) * vecNorm (F' ((r : ℂ) * unitCircle φ)) ^ 2 := by
      simpa only [Function.comp_def, id_eq] using
        hKlam.comp ((continuous_const : Continuous fun _ : ℝ ↦ r).prodMk continuous_id)
    have hcont2 : Continuous fun φ : ℝ ↦ A ^ E * regK F F' p ε L θ r φ := by
      have hcomp := hKreg.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ (θ, r)).prodMk continuous_id)
      have hreg_φ : Continuous fun φ : ℝ ↦ regK F F' p ε L θ r φ := by
        simpa only [Function.comp_def, id_eq] using hcomp
      exact (continuous_const : Continuous fun _ : ℝ ↦ A ^ E).mul hreg_φ
    refine intervalIntegral.integral_mono_on zero_le_one (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1) fun φ _ ↦ ?_
    dsimp only [regK]; rw [hd_eq]
    set D : ℝ := 1 + torusDist θ φ / (1 - r)
    have hD_ge1 : 1 ≤ D := by
      dsimp only [D]
      linarith [div_nonneg (torusDist_nonneg θ φ) (sub_pos.mpr (lt_of_le_of_lt hr.2 hb_lt1)).le]
    have hD_pos : 0 < D := by linarith
    set z : ℂ := (r : ℂ) * unitCircle φ
    set g : ℝ := vecNorm (F z) ^ 2 + ε
    have hg_pos : 0 < g := by dsimp only [g]; linarith [sq_nonneg (vecNorm (F z))]
    have hpeetre := vecNorm_rpow_le_peetre hF (q := p / 2) (by positivity) (by linarith)
      hr.1 hr.2 θ φ
    have hg_p4 : g ^ (p / 4) ≤ D ^ 2 * A := by
      have hsub := Real.rpow_add_le_add_rpow (sq_nonneg (vecNorm (F z))) hε.le
        (by positivity : (0 : ℝ) ≤ p / 4) (by linarith : p / 4 ≤ 1)
      have h1 : (vecNorm (F z) ^ 2) ^ (p / 4) = vecNorm (F z) ^ (p / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg _)]; congr 1; push_cast; ring
      rw [h1] at hsub
      have h2 : ε ^ (p / 4) ≤ D ^ 2 * ε ^ (p / 4) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hε.le _) (by nlinarith)
      calc g ^ (p / 4)
          ≤ vecNorm (F z) ^ (p / 2) + ε ^ (p / 4) := hsub
        _ ≤ 512 * D ^ 2 * shiftedMaxStep L h θ + D ^ 2 * ε ^ (p / 4) := add_le_add hpeetre h2
        _ = D ^ 2 * A := by dsimp only [A]; ring
    have hg_pow : g ^ (1 - p / 2) ≤ D ^ (lam - 2) * A ^ E := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hg_pos.le _) hg_p4 hE_pos.le
      rw [← Real.rpow_mul hg_pos.le, Real.mul_rpow (sq_nonneg D) hA_pos.le,
        ← Real.rpow_natCast D 2, ← Real.rpow_mul hD_pos.le] at hpow
      have he1 : (p / 4) * E = 1 - p / 2 := by dsimp only [E]; field_simp [hp0.ne']
      have he2 : ((2 : ℕ) : ℝ) * E = lam - 2 := by
        dsimp only [E, lam]; push_cast; field_simp [hp0.ne']; ring
      rwa [he1, he2] at hpow
    have hfac : D ^ (-lam) ≤ A ^ E * (D ^ (-(2 : ℝ)) * g ^ (p / 2 - 1)) := by
      have h1 : D ^ (-lam) = D ^ (-(2 : ℝ)) * D ^ (-(lam - 2)) := by
        rw [← Real.rpow_add hD_pos]; congr 1; ring
      have h2 : g ^ (1 - p / 2) * g ^ (p / 2 - 1) = 1 := by
        rw [← Real.rpow_add hg_pos]; simp
      have h3 : D ^ (-(lam - 2)) * D ^ (lam - 2) = 1 := by
        rw [← Real.rpow_add hD_pos]; simp
      have h4 : D ^ (-(lam - 2)) ≤ A ^ E * g ^ (p / 2 - 1) := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hg_pow (Real.rpow_nonneg hg_pos.le (p / 2 - 1)))
          (Real.rpow_nonneg hD_pos.le (-(lam - 2)))
        calc D ^ (-(lam - 2))
            = D ^ (-(lam - 2)) * (g ^ (1 - p / 2) * g ^ (p / 2 - 1)) := by rw [h2, mul_one]
          _ ≤ D ^ (-(lam - 2)) * (D ^ (lam - 2) * A ^ E * g ^ (p / 2 - 1)) := this
          _ = (D ^ (-(lam - 2)) * D ^ (lam - 2)) * (A ^ E * g ^ (p / 2 - 1)) := by ring
          _ = A ^ E * g ^ (p / 2 - 1) := by rw [h3, one_mul]
      rw [h1]
      calc D ^ (-(2 : ℝ)) * D ^ (-(lam - 2))
          ≤ D ^ (-(2 : ℝ)) * (A ^ E * g ^ (p / 2 - 1)) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hD_pos.le _)
        _ = A ^ E * (D ^ (-(2 : ℝ)) * g ^ (p / 2 - 1)) := by ring
    calc D ^ (-lam) * vecNorm (F' z) ^ 2
        ≤ A ^ E * (D ^ (-(2 : ℝ)) * g ^ (p / 2 - 1)) * vecNorm (F' z) ^ 2 :=
          mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
      _ = A ^ E * (D ^ (-(2 : ℝ)) * g ^ (p / 2 - 1) * vecNorm (F' z) ^ 2) := by ring
  have hpow_gL := Real.rpow_le_rpow (gLambdaSq_nonneg F' lam hL θ) hmul_gL
    (by positivity : (0 : ℝ) ≤ p / 2)
  rw [Real.mul_rpow (Real.rpow_nonneg hA_pos.le E) hIval_nn, ← Real.rpow_mul hA_pos.le] at hpow_gL
  have hE_mul : E * (p / 2) = 2 * ((2 - p) / 2) := by
    dsimp only [E]; field_simp [hp0.ne']; ring
  rw [hE_mul, Real.rpow_mul hA_pos.le, Real.rpow_two] at hpow_gL
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (2 - p) / 2) (w₂ := p / 2) (p₁ := A ^ 2) (p₂ := Ival)
    (by linarith) (by positivity) (sq_nonneg _) hIval_nn (by ring)
  have htriv : ((2 - p) / 2) * A ^ 2 + (p / 2) * Ival ≤ A ^ 2 + Ival := by
    nlinarith [sq_nonneg A]
  exact hpow_gL.trans (hamgm.trans htriv)

private lemma integral_peetre_A_sq_le {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {p ε : ℝ} (hp0 : 0 < p) (hε : 0 < ε) (L : ℕ) :
    let h : ℝ → ℝ := fun ψ ↦ vecNorm (F (unitCircle ψ)) ^ (p / 2)
    IntervalIntegrable (fun θ ↦ (512 * shiftedMaxStep L h θ + ε ^ (p / 4)) ^ 2) volume 0 1 ∧
      ∫ θ in (0 : ℝ)..1, (512 * shiftedMaxStep L h θ + ε ^ (p / 4)) ^ 2 ≤
        (2 * 512 ^ 2 * 256 * ∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ p) +
          2 * ε ^ (p / 2) := by
  intro h
  have hh_cont : Continuous h :=
    ((continuous_vecNorm fun m ↦ (hF m).continuous).comp continuous_unitCircle).rpow_const
      fun _ ↦ Or.inr (by positivity)
  have hh_per : Function.Periodic h 1 := fun ψ ↦ by simp [h, unitCircle_periodic]
  have hh_nn : ∀ ψ : ℝ, 0 ≤ h ψ := fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  set B₁ : ℝ := ∑ x : Fin (2 ^ L), dyadicMax (cellAvg L h) x
  set B₂ : ℝ := ∑ x : Fin (2 ^ L), dyadicMax (cellAvg L fun ψ ↦ h (ψ + 1 / 3)) x
  have hsh_le : ∀ θ : ℝ, shiftedMaxStep L h θ ≤ B₁ + B₂ := fun θ ↦ by
    change dyadicMax (cellAvg L h) (gridIdx L θ) +
      dyadicMax (cellAvg L fun ψ ↦ h (ψ + 1 / 3)) (gridIdx L (θ - 1 / 3)) ≤ B₁ + B₂
    exact add_le_add
      (Finset.single_le_sum (fun x _ ↦ dyadicMax_nonneg (cellAvg_nonneg hh_nn) x)
        (mem_univ (gridIdx L θ)))
      (Finset.single_le_sum
        (fun x _ ↦ dyadicMax_nonneg (cellAvg_nonneg fun ψ ↦ hh_nn (ψ + 1 / 3)) x)
        (mem_univ (gridIdx L (θ - 1 / 3))))
  have hm_A : Measurable fun θ ↦ (512 * shiftedMaxStep L h θ + ε ^ (p / 4)) ^ 2 :=
    (((measurable_const : Measurable fun _ : ℝ ↦ (512 : ℝ)).mul
      (measurable_shiftedMaxStep L h)).add
      (measurable_const : Measurable fun _ : ℝ ↦ ε ^ (p / 4))).pow_const 2
  have hAε_int : IntervalIntegrable
      (fun θ ↦ (512 * shiftedMaxStep L h θ + ε ^ (p / 4)) ^ 2) volume 0 1 := by
    refine intervalIntegrable_of_measurable_bounded hm_A
      (B := (512 * (B₁ + B₂) + ε ^ (p / 4)) ^ 2) (fun θ ↦ ?_) 0 1
    rw [abs_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ 512 * shiftedMaxStep L h θ + ε ^ (p / 4) := by
      linarith [shiftedMaxStep_nonneg (L := L) hh_nn θ, Real.rpow_nonneg hε.le (p / 4)]
    exact pow_le_pow_left₀ hnn (by linarith [hsh_le θ]) 2
  refine ⟨hAε_int, ?_⟩
  have hsh_int : IntervalIntegrable (fun θ ↦ (shiftedMaxStep L h θ) ^ 2) volume 0 1 := by
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_shiftedMaxStep L h).pow_const 2) (B := (B₁ + B₂) ^ 2) (fun θ ↦ ?_) 0 1
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (shiftedMaxStep_nonneg hh_nn θ) (hsh_le θ) 2
  have hrhs_int : IntervalIntegrable
      (fun θ ↦ 2 * (512 : ℝ) ^ 2 * (shiftedMaxStep L h θ) ^ 2 + 2 * ε ^ (p / 2)) volume 0 1 :=
    (hsh_int.const_mul (2 * (512 : ℝ) ^ 2)).add
      ((continuous_const : Continuous fun _ : ℝ ↦ 2 * ε ^ (p / 2)).intervalIntegrable 0 1)
  have hle1 : ∫ θ in (0 : ℝ)..1, (512 * shiftedMaxStep L h θ + ε ^ (p / 4)) ^ 2 ≤
      ∫ θ in (0 : ℝ)..1, (2 * (512 : ℝ) ^ 2 * (shiftedMaxStep L h θ) ^ 2 + 2 * ε ^ (p / 2)) := by
    refine intervalIntegral.integral_mono_on zero_le_one hAε_int hrhs_int fun θ _ ↦ ?_
    have hε2 : (ε ^ (p / 4)) ^ 2 = ε ^ (p / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
    have hxy : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
      nlinarith [sq_nonneg (x - y)]
    calc (512 * shiftedMaxStep L h θ + ε ^ (p / 4)) ^ 2
        ≤ 2 * (512 * shiftedMaxStep L h θ) ^ 2 + 2 * (ε ^ (p / 4)) ^ 2 := hxy _ _
      _ = 2 * (512 : ℝ) ^ 2 * (shiftedMaxStep L h θ) ^ 2 + 2 * ε ^ (p / 2) := by
        rw [mul_pow, mul_assoc, hε2]
  rw [intervalIntegral.integral_add (hsh_int.const_mul (2 * (512 : ℝ) ^ 2))
      ((continuous_const : Continuous fun _ : ℝ ↦ 2 * ε ^ (p / 2)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    one_mul] at hle1
  have hsh2 := integral_shiftedMaxStep_sq_le (L := L) hh_cont hh_per hh_nn
  have hh2_eq : ∫ ψ in (0 : ℝ)..1, (h ψ) ^ 2 =
      ∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ p := by
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    dsimp only [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg _)]; congr 1; push_cast; ring
  rw [hh2_eq] at hsh2
  have hmul : 2 * (512 : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..1, (shiftedMaxStep L h θ) ^ 2 ≤
      2 * (512 : ℝ) ^ 2 * 256 * ∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ p := by
    rw [mul_assoc (2 * (512 : ℝ) ^ 2) 256]
    exact mul_le_mul_of_nonneg_left hsh2 (by positivity)
  linarith

private lemma integral_regK_le_green {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {p ε : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L) :
    let F' : ℂ → Fin M → ℂ := fun z m ↦ deriv (fun w ↦ F w m) z
    ∫ θ in (0 : ℝ)..1, ∫ r in (1 / 2 : ℝ)..(1 - ((2 : ℝ) ^ L)⁻¹),
        ∫ φ in (0 : ℝ)..1, regK F F' p ε L θ r φ ≤
      (8 / p ^ 2) * ((∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ p) + ε ^ (p / 2)) := by
  intro F'
  set b : ℝ := 1 - ((2 : ℝ) ^ L)⁻¹
  have hb_lo : (1 / 2 : ℝ) ≤ b := half_le_one_sub_inv_pow hL
  have hb_lt1 : b < 1 := by
    dsimp only [b]; linarith [show (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ by positivity]
  have hF'_diff : ∀ m, Differentiable ℂ fun z ↦ F' z m := fun m ↦
    ((hF m).contDiff.of_le le_top |>.deriv' (n := 1)).differentiable one_ne_zero
  have hKreg := continuous_regK (fun m ↦ (hF m).continuous) (fun m ↦ (hF'_diff m).continuous) p hε L
  let Inner : ℝ → ℝ → ℝ := fun θ r ↦ ∫ φ in (0 : ℝ)..1, regK F F' p ε L θ r φ
  have hInner_cont : Continuous fun x : ℝ × ℝ ↦ Inner x.1 x.2 :=
    continuous_intervalIntegral_prod zero_le_one
      (g := fun x φ ↦ regK F F' p ε L x.1 x.2 φ) hKreg
  have hswap1 : ∫ θ in (0 : ℝ)..1, ∫ r in (1 / 2 : ℝ)..b, Inner θ r =
      ∫ r in (1 / 2 : ℝ)..b, ∫ θ in (0 : ℝ)..1, Inner θ r := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hb_lo]
    simp_rw [intervalIntegral.integral_of_le hb_lo, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_integral_swap ?_
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hInner_cont.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  change ∫ θ in (0 : ℝ)..1, ∫ r in (1 / 2 : ℝ)..b, Inner θ r ≤ _
  rw [hswap1]
  obtain ⟨hu_sm, hΔ⟩ := laplacian_vecNorm_sq_add_rpow_ge hF hε hp0 hp2.le
  let u : ℂ → ℝ := fun z ↦ (vecNorm (F z) ^ 2 + ε) ^ (p / 2)
  have hgε_pos : ∀ z : ℂ, 0 < vecNorm (F z) ^ 2 + ε := fun z ↦ by
    linarith [sq_nonneg (vecNorm (F z))]
  have hΔ_r : ∀ r ∈ Set.Icc (1 / 2 : ℝ) b,
      ∫ θ in (0 : ℝ)..1, Inner θ r ≤
        (4 / p ^ 2) * (r * (1 - r ^ 2) *
          ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ)) := by
    intro r hr
    have hK_r : Continuous fun q : ℝ × ℝ ↦ regK F F' p ε L q.1 r q.2 := by
      have hcomp := hKreg.comp
        ((continuous_fst.prodMk (continuous_const : Continuous fun _ : ℝ × ℝ ↦ r)).prodMk
          continuous_snd)
      simpa only [Function.comp_def] using hcomp
    have hswap2 : ∫ θ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..1, regK F F' p ε L θ r φ =
        ∫ φ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, regK F F' p ε L θ r φ := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.integral_integral_swap ?_
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hK_r.continuousOn.integrableOn_compact
        (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    dsimp only [Inner]
    rw [hswap2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hcont_L : Continuous fun φ : ℝ ↦ ∫ θ in (0 : ℝ)..1, regK F F' p ε L θ r φ :=
      continuous_intervalIntegral_of_continuous zero_le_one
        (by simpa only [Function.comp_def] using hK_r.comp (continuous_snd.prodMk continuous_fst))
    have hcont_R : Continuous fun φ : ℝ ↦
        (4 / p ^ 2) * (r * (1 - r ^ 2) * Δ u ((r : ℂ) * unitCircle φ)) :=
      continuous_const.mul (continuous_const.mul
        (hu_sm.continuous_laplacian.comp (continuous_const.mul continuous_unitCircle)))
    refine intervalIntegral.integral_mono_on zero_le_one (hcont_L.intervalIntegrable 0 1)
      (hcont_R.intervalIntegrable 0 1) fun φ _ ↦ ?_
    dsimp only [regK]
    simp_rw [mul_assoc, intervalIntegral.integral_mul_const]
    have hθ_int := integral_inv_one_add_torusDist_sq_le (dSafe_pos L r) φ
    have hd_eq : dSafe L r = 1 - r := dSafe_eq hr.2
    have h1r : 2 * dSafe L r ≤ 4 * r * (1 - r ^ 2) := by
      rw [hd_eq]; have hr0 := hr.1; have hr1 : r ≤ 1 := hr.2.trans hb_lt1.le; nlinarith
    have hΔpt := hΔ ((r : ℂ) * unitCircle φ)
    have hp2_pos : (0 : ℝ) < p ^ 2 := by positivity
    have hΔpt' : (vecNorm (F ((r : ℂ) * unitCircle φ)) ^ 2 + ε) ^ (p / 2 - 1) *
          vecNorm (F' ((r : ℂ) * unitCircle φ)) ^ 2 ≤
        (1 / p ^ 2) * Δ u ((r : ℂ) * unitCircle φ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hp2_pos]
      simpa [u, F', mul_assoc, mul_comm, mul_left_comm] using hΔpt
    have hterm_nn : 0 ≤ (vecNorm (F ((r : ℂ) * unitCircle φ)) ^ 2 + ε) ^ (p / 2 - 1) *
        vecNorm (F' ((r : ℂ) * unitCircle φ)) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (hgε_pos _).le _) (sq_nonneg _)
    calc (∫ θ in (0 : ℝ)..1, (1 + torusDist θ φ / dSafe L r) ^ (-(2 : ℝ))) *
            ((vecNorm (F ((r : ℂ) * unitCircle φ)) ^ 2 + ε) ^ (p / 2 - 1) *
              vecNorm (F' ((r : ℂ) * unitCircle φ)) ^ 2)
        ≤ (4 * r * (1 - r ^ 2)) *
            ((vecNorm (F ((r : ℂ) * unitCircle φ)) ^ 2 + ε) ^ (p / 2 - 1) *
              vecNorm (F' ((r : ℂ) * unitCircle φ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (hθ_int.trans h1r) hterm_nn
      _ ≤ (4 * r * (1 - r ^ 2)) * ((1 / p ^ 2) * Δ u ((r : ℂ) * unitCircle φ)) :=
          mul_le_mul_of_nonneg_left hΔpt' (by nlinarith [hr.1, hr.2, hb_lt1])
      _ = (4 / p ^ 2) * (r * ((1 - r ^ 2) * Δ u ((r : ℂ) * unitCircle φ))) := by ring
  have hΔ_cont : Continuous fun r : ℝ ↦ ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) :=
    continuous_intervalIntegral_of_continuous zero_le_one
      (hu_sm.continuous_laplacian.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (continuous_unitCircle.comp continuous_snd)))
  have hΔ_full_cont : Continuous fun r : ℝ ↦
      r * (1 - r ^ 2) * ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) :=
    (continuous_id.mul (continuous_const.sub (continuous_pow 2))).mul hΔ_cont
  have hL_r_cont : Continuous fun r : ℝ ↦ ∫ θ in (0 : ℝ)..1, Inner θ r :=
    continuous_intervalIntegral_of_continuous zero_le_one
      (by simpa only [Function.comp_def] using
        hInner_cont.comp (continuous_snd.prodMk continuous_fst))
  have hstepA : ∫ r in (1 / 2 : ℝ)..b, ∫ θ in (0 : ℝ)..1, Inner θ r ≤
      (4 / p ^ 2) * ∫ r in (1 / 2 : ℝ)..b,
        r * (1 - r ^ 2) * ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hb_lo (hL_r_cont.intervalIntegrable _ _)
      (((continuous_const : Continuous fun _ : ℝ ↦ 4 / p ^ 2).mul hΔ_full_cont).intervalIntegrable
        _ _) hΔ_r
  have hΔ_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ r * (1 - r ^ 2) * ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) := fun r hr ↦ by
    refine mul_nonneg (mul_nonneg hr.1 (by nlinarith [hr.1, hr.2]))
      (intervalIntegral.integral_nonneg zero_le_one fun φ _ ↦ ?_)
    have := hΔ ((r : ℂ) * unitCircle φ)
    exact le_trans (mul_nonneg (mul_nonneg (sq_nonneg p)
      (Real.rpow_nonneg (hgε_pos _).le _)) (sq_nonneg _)) this
  have hsub_int : ∫ r in (1 / 2 : ℝ)..b,
        r * (1 - r ^ 2) * ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) ≤
      ∫ r in (0 : ℝ)..1,
        r * (1 - r ^ 2) * ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := b)
      (hΔ_full_cont.intervalIntegrable _ _) (hΔ_full_cont.intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := b) (c := (1 : ℝ))
      (hΔ_full_cont.intervalIntegrable _ _) (hΔ_full_cont.intervalIntegrable _ _)
    have hnn1 : 0 ≤ ∫ r in (0 : ℝ)..(1 / 2 : ℝ),
        r * (1 - r ^ 2) * ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) :=
      intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦ hΔ_nn r ⟨hr.1, by linarith [hr.2]⟩
    have hnn2 : 0 ≤ ∫ r in b..1,
        r * (1 - r ^ 2) * ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) :=
      intervalIntegral.integral_nonneg hb_lt1.le fun r hr ↦
        hΔ_nn r ⟨by linarith [hb_lo, hr.1], hr.2⟩
    linarith
  have hgreen := green_polar_ineq hu_sm (fun z ↦ Real.rpow_nonneg (hgε_pos z).le _)
  have hu_bd : ∫ φ in (0 : ℝ)..1, u (unitCircle φ) ≤
      (∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ p) + ε ^ (p / 2) := by
    have hcont_F : Continuous fun φ : ℝ ↦ vecNorm (F (unitCircle φ)) ^ p :=
      ((continuous_vecNorm fun m ↦ (hF m).continuous).comp continuous_unitCircle).rpow_const
        fun _ ↦ Or.inr hp0.le
    have hle : ∫ φ in (0 : ℝ)..1, u (unitCircle φ) ≤
        ∫ φ in (0 : ℝ)..1, (vecNorm (F (unitCircle φ)) ^ p + ε ^ (p / 2)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hu_sm.continuous.comp continuous_unitCircle).intervalIntegrable 0 1)
        ((hcont_F.add continuous_const).intervalIntegrable 0 1) fun φ _ ↦ ?_
      have hsub := Real.rpow_add_le_add_rpow (sq_nonneg (vecNorm (F (unitCircle φ)))) hε.le
        (by positivity : (0 : ℝ) ≤ p / 2) (by linarith : p / 2 ≤ 1)
      have h1 : (vecNorm (F (unitCircle φ)) ^ 2) ^ (p / 2) = vecNorm (F (unitCircle φ)) ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg _)]; congr 1; push_cast; ring
      rwa [h1] at hsub
    rw [intervalIntegral.integral_add (hcont_F.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, one_mul] at hle
    exact hle
  calc ∫ r in (1 / 2 : ℝ)..b, ∫ θ in (0 : ℝ)..1, Inner θ r
      ≤ (4 / p ^ 2) * ∫ r in (1 / 2 : ℝ)..b,
          r * (1 - r ^ 2) * ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) := hstepA
    _ ≤ (4 / p ^ 2) * ∫ r in (0 : ℝ)..1,
          r * (1 - r ^ 2) * ∫ φ in (0 : ℝ)..1, Δ u ((r : ℂ) * unitCircle φ) :=
        mul_le_mul_of_nonneg_left hsub_int (by positivity)
    _ ≤ (4 / p ^ 2) * (2 * ∫ φ in (0 : ℝ)..1, u (unitCircle φ)) :=
        mul_le_mul_of_nonneg_left hgreen (by positivity)
    _ ≤ (4 / p ^ 2) *
          (2 * ((∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ p) + ε ^ (p / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_bd (by norm_num)) (by positivity)
    _ = (8 / p ^ 2) * ((∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ p) + ε ^ (p / 2)) := by
        ring

/-- **Finite-level Littlewood–Paley `$g_\lambda^*$` inequality** for entire `F : ℂ → Fin M → ℂ`,
`0 < p < 2`, `1 ≤ L`, and `lam = (4 / p) * (2 - p) + 2`, with an explicit `L`- and `M`-free
constant. -/
theorem integral_gLambdaSq_rpow_le {M : ℕ} {F : ℂ → Fin M → ℂ}
    (hF : ∀ m, Differentiable ℂ fun z ↦ F z m) {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {L : ℕ} (hL : 1 ≤ L) :
    let F' : ℂ → Fin M → ℂ := fun z m ↦ deriv (fun w ↦ F w m) z
    let lam : ℝ := (4 / p) * (2 - p) + 2
    ∫ θ in (0 : ℝ)..1, (gLambdaSq F' lam L θ) ^ (p / 2) ≤
      (2 * 512 ^ 2 * 256 + 8 / p ^ 2) *
        ∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ p := by
  intro F' lam
  have hF'_diff : ∀ m, Differentiable ℂ fun z ↦ F' z m := fun m ↦
    ((hF m).contDiff.of_le le_top |>.deriv' (n := 1)).differentiable one_ne_zero
  have hgL_cont := continuous_gLambdaSq (fun m ↦ (hF'_diff m).continuous) lam hL
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set K_rem : ℝ := 2 + 8 / p ^ 2
  have hK_rem : 0 < K_rem := by positivity
  set ε : ℝ := (δ / K_rem) ^ (2 / p)
  have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos hδ hK_rem) _
  have hε_eq : K_rem * ε ^ (p / 2) = δ := by
    dsimp only [ε]
    rw [← Real.rpow_mul (div_pos hδ hK_rem).le]
    have hmul : (2 / p) * (p / 2) = 1 := by field_simp [hp0.ne']
    rw [hmul, Real.rpow_one, mul_div_cancel₀ _ hK_rem.ne']
  obtain ⟨hA_int, hA_bound⟩ := integral_peetre_A_sq_le hF hp0 hε L
  have hI_bound := integral_regK_le_green hF hp0 hp2 hε hL
  have hKreg := continuous_regK (fun m ↦ (hF m).continuous) (fun m ↦ (hF'_diff m).continuous) p hε L
  have hI_cont : Continuous fun θ : ℝ ↦
      ∫ r in (1 / 2 : ℝ)..(1 - ((2 : ℝ) ^ L)⁻¹), ∫ φ in (0 : ℝ)..1, regK F F' p ε L θ r φ :=
    continuous_intervalIntegral_of_continuous (half_le_one_sub_inv_pow hL)
      (continuous_intervalIntegral_prod zero_le_one
        (g := fun x φ ↦ regK F F' p ε L x.1 x.2 φ) hKreg)
  have hmain : ∫ θ in (0 : ℝ)..1, (gLambdaSq F' lam L θ) ^ (p / 2) ≤
      (∫ θ in (0 : ℝ)..1,
        (512 * shiftedMaxStep L (fun ψ ↦ vecNorm (F (unitCircle ψ)) ^ (p / 2)) θ +
          ε ^ (p / 4)) ^ 2) +
      ∫ θ in (0 : ℝ)..1, ∫ r in (1 / 2 : ℝ)..(1 - ((2 : ℝ) ^ L)⁻¹),
        ∫ φ in (0 : ℝ)..1, regK F F' p ε L θ r φ := by
    rw [← intervalIntegral.integral_add hA_int (hI_cont.intervalIntegrable 0 1)]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((hgL_cont.rpow_const fun _ ↦ Or.inr (by positivity)).intervalIntegrable 0 1)
      (hA_int.add (hI_cont.intervalIntegrable 0 1)) fun θ _ ↦
        gLambdaSq_rpow_le_peetre_add hF hp0 hp2 hε hL θ
  set J : ℝ := ∫ φ in (0 : ℝ)..1, vecNorm (F (unitCircle φ)) ^ p
  set C1 : ℝ := 2 * (512 : ℝ) ^ 2 * 256
  have hcomb : (C1 * J + 2 * ε ^ (p / 2)) + (8 / p ^ 2) * (J + ε ^ (p / 2)) =
      (C1 + 8 / p ^ 2) * J + K_rem * ε ^ (p / 2) := by
    dsimp only [K_rem]; ring
  calc ∫ θ in (0 : ℝ)..1, (gLambdaSq F' lam L θ) ^ (p / 2)
      ≤ _ := hmain
    _ ≤ (C1 * J + 2 * ε ^ (p / 2)) + (8 / p ^ 2) * (J + ε ^ (p / 2)) :=
        add_le_add (by simpa only [J, C1] using hA_bound) (by simpa only [J] using hI_bound)
    _ = (C1 + 8 / p ^ 2) * J + δ := by rw [hcomb, hε_eq]

end LittlewoodPaley
