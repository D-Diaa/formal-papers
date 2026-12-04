/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.BeurlingDenyOuhabaz

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Semigroups.Identity

/-!
# Consistent Sub-Markovian $L^p$ Contraction Semigroups

Davies' theorem (Theorem 1.4.1) for symmetric sub-Markovian semigroups over an arbitrary measure
space $(\alpha, \mu)$: every closed symmetric sub-Markovian form `a` on `L^2(μ)` satisfies
`L^1`-contractivity on `L^2(μ)` and `L^p`-contractivity on `L^2(μ) ∩ L^∞(μ)` for all
`1 ≤ p < ∞`, and its semigroup extends uniquely from simple functions to a consistent family of
strongly continuous contraction semigroups `a.lpSemigroup hsub p hp_top` on `L^p(μ)` (`1 ≤ p < ∞`)
agreeing with `a.semigroup` at `p = 2`.

## Main declarations

* `Analysis.ClosedSymmetricForm.eLpNorm_semigroup_one_le`,
  `Analysis.ClosedSymmetricForm.eLpNorm_semigroup_le`: `L^1` and `L^p` (`1 ≤ p < ∞`) contraction
  estimates on `L^2(μ)`.
* `Analysis.ClosedSymmetricForm.lpSemigroup`,
  `Analysis.ClosedSymmetricForm.lpSemigroup_consistent_ae`,
  `Analysis.ClosedSymmetricForm.lpSemigroup_two_eq`: consistent $C_0$-contraction semigroups on
  `L^p(μ)` (`1 ≤ p < ∞`) and generator/semigroup identification at `p = 2`.
* `Analysis.lpSemigroup_zeroSymmetricForm_apply`: concrete witness on `zeroSymmetricForm`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Analysis

attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.isBoundedSMul
  Lp.simpleFunc.normedSpace

namespace ClosedSymmetricForm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma l2_inner_eq_integral' (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- `L^1` contractivity on `L^2(μ)` of a symmetric sub-Markovian semigroup. -/
theorem eLpNorm_semigroup_one_le {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hsub : a.IsSubMarkovian)
    (t : ℝ≥0) (f : Lp ℝ 2 μ) : eLpNorm (a.semigroup t f) 1 μ ≤ eLpNorm f 1 μ := by
  obtain ⟨hpos, hunit⟩ := a.isSubMarkovian_def.mp hsub
  have hpos_fn := a.isPositiveSemigroup_def.mp hpos
  by_cases htop : eLpNorm f 1 μ = ⊤
  · rw [htop]; exact le_top
  have hint_f : Integrable f μ :=
    memLp_one_iff_integrable.mp (memLp_iff.mpr (lt_top_iff_ne_top.mpr htop))
  let g : Lp ℝ 2 μ := |f|
  have hint_g : Integrable g μ := hint_f.norm.congr <| by
    filter_upwards [Lp.coeFn_abs f] with x hx; rw [Real.norm_eq_abs, hx]
  have hle_abs : eLpNorm (a.semigroup t f) 1 μ ≤ eLpNorm (a.semigroup t g) 1 μ := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [(Lp.coeFn_le _ _).mpr (a.abs_semigroup_le hpos t f),
      Lp.coeFn_abs (a.semigroup t f), (Lp.coeFn_nonneg _).mpr (hpos_fn t g (abs_nonneg f))]
      with x hle habs hnn
    rw [Pi.zero_apply] at hnn
    rw [habs] at hle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  have hg_eq : eLpNorm g 1 μ = eLpNorm f 1 μ :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable g) (Lp.aestronglyMeasurable f) <| by
      filter_upwards [Lp.coeFn_abs f] with x hx
      rw [hx, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
  refine hle_abs.trans (le_of_le_of_eq ?_ hg_eq)
  set Tg : Lp ℝ 2 μ := a.semigroup t g
  have hTg_nn : 0 ≤ Tg := hpos_fn t g (abs_nonneg f)
  have hTg_meas : Measurable Tg := (Lp.stronglyMeasurable Tg).measurable
  let B : ℕ → Set α := fun n ↦ {x : α | ((n : ℝ) + 1)⁻¹ ≤ Tg x}
  have hB_meas (n : ℕ) : MeasurableSet (B n) := measurableSet_le measurable_const hTg_meas
  have hB_fin (n : ℕ) : μ (B n) < ⊤ := by
    let c : ℝ := ((n : ℝ) + 1)⁻¹
    have hc : 0 < c := inv_pos.mpr (by positivity)
    have hmul : ENNReal.ofReal (c ^ 2) * μ (B n) ≤ ∫⁻ x, ENNReal.ofReal ((Tg x) ^ 2) ∂μ := by
      calc ENNReal.ofReal (c ^ 2) * μ (B n)
          = ∫⁻ _ in B n, ENNReal.ofReal (c ^ 2) ∂μ := by rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ x in B n, ENNReal.ofReal ((Tg x) ^ 2) ∂μ :=
            setLIntegral_mono (hTg_meas.pow_const 2).ennreal_ofReal fun x hx ↦
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc.le hx 2)
        _ ≤ ∫⁻ x in univ, ENNReal.ofReal ((Tg x) ^ 2) ∂μ := lintegral_mono_set (subset_univ _)
        _ = ∫⁻ x, ENNReal.ofReal ((Tg x) ^ 2) ∂μ := by rw [Measure.restrict_univ]
    have hfin_sq : ∫⁻ x, ENNReal.ofReal ((Tg x) ^ 2) ∂μ < ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable ((Lp.aestronglyMeasurable Tg).pow 2)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr (Lp.memLp Tg).integrable_sq |>.lt_top
    exact ENNReal.lt_top_of_mul_ne_top_right (hmul.trans_lt hfin_sq).ne
      (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hc))
  have hB_bound (n : ℕ) : ∫⁻ x, (B n).indicator (fun y ↦ ‖Tg y‖ₑ) x ∂μ ≤ eLpNorm g 1 μ := by
    let ind : Lp ℝ 2 μ := indicatorConstLp 2 (hB_meas n) (hB_fin n).ne (1 : ℝ)
    have hind_ae : ⇑ind =ᵐ[μ] (B n).indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
    have hind_0 : 0 ≤ ind := (Lp.coeFn_nonneg _).mp <| by
      filter_upwards [hind_ae] with x hi
      rw [Pi.zero_apply, hi]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hind_1 : ∀ᵐ x ∂μ, ind x ≤ 1 := hind_ae.mono fun x hi ↦ by
      rw [hi]; by_cases hx : x ∈ B n <;> simp [hx]
    have hTind := hunit t ind hind_0 hind_1
    have hsym : ⟪Tg, ind⟫_ℝ = ⟪g, a.semigroup t ind⟫_ℝ := a.semigroup_symm t g ind
    have hrhs : ⟪g, a.semigroup t ind⟫_ℝ ≤ ∫ x, g x ∂μ := by
      rw [l2_inner_eq_integral']
      have hint_pair : Integrable (fun x ↦ g x * a.semigroup t ind x) μ := by
        simpa [RCLike.inner_apply, conj_trivial, mul_comm] using
          L2.integrable_inner (𝕜 := ℝ) g (a.semigroup t ind)
      refine integral_mono_ae hint_pair hint_g ?_
      filter_upwards [(Lp.coeFn_nonneg g).mpr (abs_nonneg f), hTind.2] with x hgx hTx
      rw [Pi.zero_apply] at hgx
      nlinarith
    have hlhs_int : Integrable (fun x ↦ (B n).indicator (fun y ↦ Tg y) x) μ := by
      have hcongr : (fun x ↦ Tg x * ind x) =ᵐ[μ] fun x ↦ (B n).indicator (fun y ↦ Tg y) x :=
        hind_ae.mono fun x hi ↦ by dsimp only; rw [hi]; by_cases hx : x ∈ B n <;> simp [hx]
      exact (by simpa [RCLike.inner_apply, conj_trivial, mul_comm] using
        L2.integrable_inner (𝕜 := ℝ) Tg ind : Integrable (fun x ↦ Tg x * ind x) μ).congr hcongr
    have hlhs_eq : ∫ x, (B n).indicator (fun y ↦ Tg y) x ∂μ = ⟪Tg, ind⟫_ℝ := by
      rw [l2_inner_eq_integral']
      exact integral_congr_ae (hind_ae.mono fun x hi ↦ by
        dsimp only; rw [hi]; by_cases hx : x ∈ B n <;> simp [hx])
    have hlhs_nn : ∀ᵐ x ∂μ, 0 ≤ (B n).indicator (fun y ↦ Tg y) x :=
      ((Lp.coeFn_nonneg Tg).mpr hTg_nn).mono fun x hx ↦ by
        rw [Pi.zero_apply] at hx
        by_cases hBx : x ∈ B n <;> simp [hBx, hx]
    calc ∫⁻ x, (B n).indicator (fun y ↦ ‖Tg y‖ₑ) x ∂μ
        = ∫⁻ x, ENNReal.ofReal ((B n).indicator (fun y ↦ Tg y) x) ∂μ := by
          refine lintegral_congr_ae (((Lp.coeFn_nonneg Tg).mpr hTg_nn).mono fun x hx ↦ ?_)
          dsimp only
          rw [Pi.zero_apply] at hx
          by_cases hB : x ∈ B n
          · simp [hB, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
          · simp [hB]
      _ = ENNReal.ofReal (∫ x, (B n).indicator (fun y ↦ Tg y) x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hlhs_int hlhs_nn).symm
      _ ≤ ENNReal.ofReal (∫ x, g x ∂μ) := ENNReal.ofReal_le_ofReal (hlhs_eq ▸ hsym ▸ hrhs)
      _ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hint_g
            (((Lp.coeFn_nonneg g).mpr (abs_nonneg f)).mono fun _ hx ↦ by rwa [Pi.zero_apply] at hx)
      _ = eLpNorm g 1 μ := by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
          exact lintegral_congr_ae (((Lp.coeFn_nonneg g).mpr (abs_nonneg f)).mono fun x hx ↦ by
            dsimp only
            rw [Pi.zero_apply] at hx
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx])
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable Tg)]
  have hmono : Monotone fun (n : ℕ) x ↦ (B n).indicator (fun y ↦ ‖Tg y‖ₑ) x := fun m n hmn x ↦ by
    refine indicator_le_indicator_of_subset (fun y hy ↦ ?_) (fun _ ↦ bot_le) x
    exact (inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hy
  have hsup_ae : (fun x ↦ ⨆ n, (B n).indicator (fun y ↦ ‖Tg y‖ₑ) x) =ᵐ[μ] fun x ↦ ‖Tg x‖ₑ := by
    filter_upwards [(Lp.coeFn_nonneg Tg).mpr hTg_nn] with x hx
    rw [Pi.zero_apply] at hx
    rcases hx.eq_or_lt with heq | hpos'
    · simp [B, ← heq]
    · refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ x) ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos'
      have hmem : x ∈ B n := by simpa [B, one_div] using hn.le
      exact le_iSup_of_le n (by simp [hmem])
  rw [← lintegral_congr_ae hsup_ae,
    lintegral_iSup (fun n ↦ hTg_meas.eNorm.indicator (hB_meas n)) hmono]
  exact iSup_le hB_bound

private lemma rpow_linear_sub_le_one {r s y : ℝ} (hr : 1 < r) (hs : 0 < s) (hy : 0 ≤ y) :
    (r / ((r - 1) * s)) * y - (1 / ((r - 1) * s ^ r)) * y ^ r ≤ 1 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / r) (w₂ := (r - 1) / r)
    (p₁ := (y / s) ^ r) (p₂ := 1) (by positivity) (by positivity)
    (Real.rpow_nonneg (div_nonneg hy hs.le) r) zero_le_one (by field_simp [hr0.ne']; ring)
  rw [← Real.rpow_mul (div_nonneg hy hs.le), mul_one_div_cancel hr0.ne', Real.rpow_one,
    Real.one_rpow, mul_one, mul_one, Real.div_rpow hy hs.le] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm (div_nonneg hr0.le hr1.le)
  have h1 : (r / (r - 1)) * (y / s) = (r / ((r - 1) * s)) * y := by field_simp [hr1.ne', hs.ne']
  have h2 : (r / (r - 1)) * (1 / r * (y ^ r / s ^ r) + (r - 1) / r) =
      (1 / ((r - 1) * s ^ r)) * y ^ r + 1 := by
    have hsr : s ^ r ≠ 0 := (Real.rpow_pos_of_pos hs r).ne'
    field_simp [hr0.ne', hr1.ne', hsr]
  linarith

/-- `L^p` contractivity (`1 ≤ p < ∞`) on essentially bounded `L^2(μ)` functions for a symmetric
sub-Markovian semigroup. -/
theorem eLpNorm_semigroup_le {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hsub : a.IsSubMarkovian)
    {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ∞) {M : ℝ} (hM : 0 ≤ M)
    (t : ℝ≥0) {f : Lp ℝ 2 μ} (hfM : ∀ᵐ x ∂μ, |f x| ≤ M) :
    eLpNorm (a.semigroup t f) p μ ≤ eLpNorm f p μ := by
  obtain ⟨hpos, hunit⟩ := a.isSubMarkovian_def.mp hsub
  have hpos_fn := a.isPositiveSemigroup_def.mp hpos
  rcases hp1.out.eq_or_lt with rfl | hp_gt1
  · exact a.eLpNorm_semigroup_one_le hsub t f
  set r : ℝ := p.toReal
  have hr : 1 < r := by
    have := ENNReal.toReal_strict_mono hp_top hp_gt1; simpa [r] using this
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  let g : Lp ℝ 2 μ := |f|
  have hgM : ∀ᵐ x ∂μ, g x ≤ M := by
    filter_upwards [Lp.coeFn_abs f, hfM] with x hx hfx; rw [hx]; exact hfx
  have hg0 : ∀ᵐ x ∂μ, 0 ≤ g x :=
    ((Lp.coeFn_nonneg g).mpr (abs_nonneg f)).mono fun _ hx ↦ by rwa [Pi.zero_apply] at hx
  have hgr_mem : MemLp (fun x ↦ (g x) ^ r) 2 μ :=
    ((Lp.memLp g).const_smul (M ^ (r - 1))).of_le
      ((Lp.stronglyMeasurable g).measurable.pow_const r).aestronglyMeasurable <| by
        filter_upwards [hg0, hgM] with x hx0 hxM
        rw [Pi.smul_apply, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
          abs_of_nonneg (Real.rpow_nonneg hx0 r),
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hM _) hx0)]
        rcases hx0.eq_or_lt with heq | hpos'
        · rw [← heq, Real.zero_rpow hr0.ne', mul_zero]
        · calc (g x) ^ r = (g x) ^ ((r - 1) + 1) := by ring_nf
            _ = (g x) ^ (r - 1) * g x := by rw [Real.rpow_add hpos', Real.rpow_one]
            _ ≤ M ^ (r - 1) * g x := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hx0 hxM hr1.le) hx0
  let gr : Lp ℝ 2 μ := hgr_mem.toLp (fun x ↦ (g x) ^ r)
  let Qpos := {q : ℚ // 0 < (q : ℝ)}
  have hrat_ae (q : Qpos) : ∀ᵐ x ∂μ,
      r * (q.1 : ℝ) ^ (r - 1) * (a.semigroup t g x) - (r - 1) * (q.1 : ℝ) ^ r ≤
        a.semigroup t gr x := by
    let s : ℝ := (q.1 : ℝ)
    have hs : 0 < s := q.2
    have hsr : 0 < s ^ r := Real.rpow_pos_of_pos hs r
    let c₁ : ℝ := r / ((r - 1) * s)
    let c₂ : ℝ := 1 / ((r - 1) * s ^ r)
    let w : Lp ℝ 2 μ := c₁ • g - c₂ • gr
    let ws : Lp ℝ 2 μ := w ⊔ 0
    have hws1 : ∀ᵐ x ∂μ, ws x ≤ 1 := by
      filter_upwards [Lp.coeFn_sup w 0, Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_sub (c₁ • g) (c₂ • gr),
        Lp.coeFn_smul c₁ g, Lp.coeFn_smul c₂ gr, hgr_mem.coeFn_toLp, hg0]
        with x hsup h0 hsub' hsm1 hsm2 hgr_x hgx0
      rw [hsup, Pi.sup_apply, h0, Pi.zero_apply]
      refine max_le ?_ zero_le_one
      rw [hsub', Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hgr_x]
      exact rpow_linear_sub_le_one hr hs hgx0
    have hTws := (hunit t ws le_sup_right hws1).2
    have hTw_le : a.semigroup t w ≤ a.semigroup t ws := by
      rw [← sub_nonneg, ← map_sub]; exact hpos_fn t (ws - w) (sub_nonneg.mpr le_sup_left)
    have hlin : a.semigroup t w = c₁ • a.semigroup t g - c₂ • a.semigroup t gr := by
      rw [map_sub, map_smul, map_smul]
    filter_upwards [(Lp.coeFn_le _ _).mpr hTw_le, hTws,
      hlin ▸ Lp.coeFn_sub (c₁ • a.semigroup t g) (c₂ • a.semigroup t gr),
      Lp.coeFn_smul c₁ (a.semigroup t g), Lp.coeFn_smul c₂ (a.semigroup t gr)]
      with x hle1 h1 hsub' hsm1 hsm2
    have hcomb : c₁ * a.semigroup t g x - c₂ * a.semigroup t gr x ≤ 1 := by
      have hw_val := hsub'
      rw [Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul] at hw_val
      linarith
    have hmult := mul_le_mul_of_nonneg_left hcomb (mul_pos hr1 hsr).le
    have hc1 : ((r - 1) * s ^ r) * (c₁ * a.semigroup t g x) =
        r * s ^ (r - 1) * a.semigroup t g x := by
      dsimp [c₁]
      have hs_pow : s ^ r = s ^ (r - 1) * s := by
        conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
      rw [hs_pow]; field_simp [hr1.ne', hs.ne']
    have hc2 : ((r - 1) * s ^ r) * (c₂ * a.semigroup t gr x) = a.semigroup t gr x := by
      dsimp [c₂]; field_simp [hr1.ne', hsr.ne']
    linarith
  have hjensen : ∀ᵐ x ∂μ, (|a.semigroup t f x|) ^ r ≤ a.semigroup t gr x := by
    have hgr_nn : 0 ≤ gr := (Lp.coeFn_nonneg gr).mp <| by
      filter_upwards [hgr_mem.coeFn_toLp, hg0] with x hgr_x hgx0
      rw [Pi.zero_apply, hgr_x]; exact Real.rpow_nonneg hgx0 r
    filter_upwards [ae_all_iff.mpr hrat_ae,
      (Lp.coeFn_le _ _).mpr (a.abs_semigroup_le hpos t f), Lp.coeFn_abs (a.semigroup t f),
      (Lp.coeFn_nonneg _).mpr (hpos_fn t g (abs_nonneg f)),
      (Lp.coeFn_nonneg _).mpr (hpos_fn t gr hgr_nn)] with x hrat hle_abs' habs hTg_nn hTgr_nn
    rw [Pi.zero_apply] at hTg_nn
    rw [Pi.zero_apply] at hTgr_nn
    rw [habs] at hle_abs'
    have hy_pow : (a.semigroup t g x) ^ r ≤ a.semigroup t gr x := by
      set y := a.semigroup t g x
      rcases hTg_nn.eq_or_lt with hy0 | hy_pos
      · rw [← hy0, Real.zero_rpow hr0.ne']; exact hTgr_nn
      · have hex (n : ℕ) : ∃ q : Qpos, |(q.1 : ℝ) - y| < 1 / ((n : ℝ) + 1) := by
          let δ := min (y / 2) (1 / ((n : ℝ) + 1))
          have hδ : 0 < δ := lt_min (half_pos hy_pos) (by positivity)
          obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.mp
            (Rat.denseRange_cast y) δ hδ
          have hq_pos : 0 < (q : ℝ) := by
            rw [Real.dist_eq] at hq
            have hlt : |y - (q : ℝ)| < y / 2 := hq.trans_le (min_le_left _ _)
            linarith [le_of_abs_le hlt.le]
          refine ⟨⟨q, hq_pos⟩, ?_⟩
          rw [Real.dist_eq, abs_sub_comm] at hq
          exact hq.trans_le (min_le_right _ _)
        choose qseq hqseq using hex
        have hqlim : Tendsto (fun n ↦ ((qseq n).1 : ℝ)) atTop (𝓝 y) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn ↦ (hqseq n).trans ?_⟩
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have hN' : 1 / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
          rw [div_lt_iff₀ hε] at hN'; linarith
        have hflim : Tendsto (fun n ↦
            r * ((qseq n).1 : ℝ) ^ (r - 1) * y - (r - 1) * ((qseq n).1 : ℝ) ^ r)
            atTop (𝓝 (y ^ r)) := by
          have hval : r * y ^ (r - 1) * y - (r - 1) * y ^ r = y ^ r := by
            have hyr : y ^ (r - 1) * y = y ^ r := by
              conv_rhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hy_pos, Real.rpow_one]
            rw [mul_assoc, hyr]; ring
          rw [← hval]
          exact ((tendsto_const_nhds.mul (hqlim.rpow_const (Or.inr hr1.le))).mul
            tendsto_const_nhds).sub (tendsto_const_nhds.mul (hqlim.rpow_const (Or.inr hr0.le)))
        exact le_of_tendsto hflim (Eventually.of_forall fun n ↦ hrat (qseq n))
    exact (Real.rpow_le_rpow (abs_nonneg _) hle_abs' hr0.le).trans hy_pow
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hr0.le)
  calc ∫⁻ x, ‖a.semigroup t f x‖ₑ ^ r ∂μ
      = ∫⁻ x, ENNReal.ofReal ((|a.semigroup t f x|) ^ r) ∂μ := lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
    _ ≤ ∫⁻ x, ENNReal.ofReal (a.semigroup t gr x) ∂μ :=
        lintegral_mono_ae (hjensen.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
    _ ≤ eLpNorm (a.semigroup t gr) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
        exact lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ eLpNorm gr 1 μ := a.eLpNorm_semigroup_one_le hsub t gr
    _ = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
        refine lintegral_congr_ae ?_
        filter_upwards [hgr_mem.coeFn_toLp, Lp.coeFn_abs f] with x hgr_x habs
        rw [hgr_x, habs, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]

private lemma memLp_two_toSimpleFunc {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (s : Lp.simpleFunc ℝ p μ) :
    MemLp (Lp.simpleFunc.toSimpleFunc s) 2 μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1.out).ne'
  exact (SimpleFunc.memLp_iff two_ne_zero ENNReal.ofNat_ne_top).mpr
    ((SimpleFunc.memLp_iff hp0 hp_top).mp (Lp.simpleFunc.memLp s))

private def simpleFuncToL2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (s : Lp.simpleFunc ℝ p μ) : Lp ℝ 2 μ :=
  (memLp_two_toSimpleFunc hp_top s).toLp (Lp.simpleFunc.toSimpleFunc s)

private lemma simpleFuncToL2_coeFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (s : Lp.simpleFunc ℝ p μ) :
    ⇑(simpleFuncToL2 hp_top s) =ᵐ[μ] ⇑(s : Lp ℝ p μ) :=
  (memLp_two_toSimpleFunc hp_top s).coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun s)

private lemma eLpNorm_semigroup_simpleFunc_le (a : ClosedSymmetricForm (Lp ℝ 2 μ))
    (hsub : a.IsSubMarkovian) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (t : ℝ≥0) (s : Lp.simpleFunc ℝ p μ) :
    eLpNorm (a.semigroup t (simpleFuncToL2 hp_top s)) p μ ≤ eLpNorm (s : Lp ℝ p μ) p μ := by
  obtain ⟨C, hC⟩ := (Lp.simpleFunc.toSimpleFunc s).exists_forall_norm_le
  set M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hs₂_bdd : ∀ᵐ x ∂μ, |simpleFuncToL2 hp_top s x| ≤ M := by
    filter_upwards [(memLp_two_toSimpleFunc hp_top s).coeFn_toLp] with x hx
    change |(memLp_two_toSimpleFunc hp_top s).toLp _ x| ≤ M
    rw [hx, ← Real.norm_eq_abs]; exact (hC x).trans (le_max_left C 0)
  have hle := a.eLpNorm_semigroup_le hsub (p := p) hp_top hM t hs₂_bdd
  rwa [eLpNorm_congr_ae (simpleFuncToL2_coeFn hp_top s)] at hle

private lemma memLp_semigroup_of_simpleFunc (a : ClosedSymmetricForm (Lp ℝ 2 μ))
    (hsub : a.IsSubMarkovian) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (t : ℝ≥0) (s : Lp.simpleFunc ℝ p μ) :
    MemLp (a.semigroup t (simpleFuncToL2 hp_top s)) p μ :=
  memLp_iff.mpr ((eLpNorm_semigroup_simpleFunc_le a hsub hp_top t s).trans_lt
    (Lp.eLpNorm_lt_top (s : Lp ℝ p μ)))

private lemma simpleFuncToL2_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (s₁ s₂ : Lp.simpleFunc ℝ p μ) :
    simpleFuncToL2 hp_top (s₁ + s₂) =
      simpleFuncToL2 hp_top s₁ + simpleFuncToL2 hp_top s₂ := Lp.ext <| by
  filter_upwards [simpleFuncToL2_coeFn hp_top (s₁ + s₂),
    Lp.coeFn_add (simpleFuncToL2 hp_top s₁) (simpleFuncToL2 hp_top s₂),
    simpleFuncToL2_coeFn hp_top s₁, simpleFuncToL2_coeFn hp_top s₂,
    Lp.coeFn_add (s₁ : Lp ℝ p μ) (s₂ : Lp ℝ p μ)] with x h0 hadd ha hb hs_add
  rw [h0, AddSubgroup.coe_add, hs_add, hadd, Pi.add_apply, Pi.add_apply, ha, hb]

private lemma simpleFuncToL2_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (c : ℝ) (s : Lp.simpleFunc ℝ p μ) :
    simpleFuncToL2 hp_top (c • s) = c • simpleFuncToL2 hp_top s := Lp.ext <| by
  filter_upwards [simpleFuncToL2_coeFn hp_top (c • s),
    Lp.coeFn_smul c (simpleFuncToL2 hp_top s),
    simpleFuncToL2_coeFn hp_top s,
    Lp.coeFn_smul c (s : Lp ℝ p μ)] with x h0 hsm ha hs_sm
  rw [h0, Lp.simpleFunc.coe_smul, hs_sm, hsm, Pi.smul_apply, Pi.smul_apply, ha]

private lemma lpOpSimple_map_add (a : ClosedSymmetricForm (Lp ℝ 2 μ)) (hsub : a.IsSubMarkovian)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0)
    (s₁ s₂ : Lp.simpleFunc ℝ p μ) :
    (memLp_semigroup_of_simpleFunc a hsub hp_top t (s₁ + s₂)).toLp _ =
      (memLp_semigroup_of_simpleFunc a hsub hp_top t s₁).toLp _ +
        (memLp_semigroup_of_simpleFunc a hsub hp_top t s₂).toLp _ := Lp.ext <| by
  have hT : a.semigroup t (simpleFuncToL2 hp_top (s₁ + s₂)) =
      a.semigroup t (simpleFuncToL2 hp_top s₁) +
        a.semigroup t (simpleFuncToL2 hp_top s₂) := by
    rw [simpleFuncToL2_add hp_top s₁ s₂, map_add]
  filter_upwards [(memLp_semigroup_of_simpleFunc a hsub hp_top t (s₁ + s₂)).coeFn_toLp,
    Lp.coeFn_add ((memLp_semigroup_of_simpleFunc a hsub hp_top t s₁).toLp _)
      ((memLp_semigroup_of_simpleFunc a hsub hp_top t s₂).toLp _),
    (memLp_semigroup_of_simpleFunc a hsub hp_top t s₁).coeFn_toLp,
    (memLp_semigroup_of_simpleFunc a hsub hp_top t s₂).coeFn_toLp,
    Lp.coeFn_add (a.semigroup t (simpleFuncToL2 hp_top s₁))
      (a.semigroup t (simpleFuncToL2 hp_top s₂))]
    with x h0 hadd ha hb hTadd
  rw [h0, hT, hTadd, hadd, Pi.add_apply, Pi.add_apply, ha, hb]

private lemma lpOpSimple_map_smul (a : ClosedSymmetricForm (Lp ℝ 2 μ)) (hsub : a.IsSubMarkovian)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0)
    (c : ℝ) (s : Lp.simpleFunc ℝ p μ) :
    (memLp_semigroup_of_simpleFunc a hsub hp_top t (c • s)).toLp _ =
      c • (memLp_semigroup_of_simpleFunc a hsub hp_top t s).toLp _ := Lp.ext <| by
  have hT : a.semigroup t (simpleFuncToL2 hp_top (c • s)) =
      c • a.semigroup t (simpleFuncToL2 hp_top s) := by
    rw [simpleFuncToL2_smul hp_top c s, map_smul]
  filter_upwards [(memLp_semigroup_of_simpleFunc a hsub hp_top t (c • s)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_semigroup_of_simpleFunc a hsub hp_top t s).toLp _),
    (memLp_semigroup_of_simpleFunc a hsub hp_top t s).coeFn_toLp,
    Lp.coeFn_smul c (a.semigroup t (simpleFuncToL2 hp_top s))]
    with x h0 hsm ha hTsm
  rw [h0, hT, hTsm, hsm, Pi.smul_apply, Pi.smul_apply, ha]

private lemma lpOpSimple_bound (a : ClosedSymmetricForm (Lp ℝ 2 μ)) (hsub : a.IsSubMarkovian)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0) (s : Lp.simpleFunc ℝ p μ) :
    ‖(memLp_semigroup_of_simpleFunc a hsub hp_top t s).toLp _‖ ≤ 1 * ‖s‖ := by
  rw [one_mul, Lp.norm_toLp, show ‖s‖ = ‖(s : Lp ℝ p μ)‖ from rfl, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_semigroup_simpleFunc_le a hsub hp_top t s)

private def lpOpSimple (a : ClosedSymmetricForm (Lp ℝ 2 μ)) (hsub : a.IsSubMarkovian)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0) :
    Lp.simpleFunc ℝ p μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun s ↦ (memLp_semigroup_of_simpleFunc a hsub hp_top t s).toLp _
      map_add' := lpOpSimple_map_add a hsub hp_top t
      map_smul' := fun c s ↦ by
        rw [RingHom.id_apply]
        exact lpOpSimple_map_smul a hsub hp_top t c s }
    1 (lpOpSimple_bound a hsub hp_top t)

private def lpOp (a : ClosedSymmetricForm (Lp ℝ 2 μ)) (hsub : a.IsSubMarkovian)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  (lpOpSimple a hsub p hp_top t).extend (Lp.simpleFunc.coeToLp α ℝ ℝ)

private lemma lpOp_apply_simpleFunc (a : ClosedSymmetricForm (Lp ℝ 2 μ)) (hsub : a.IsSubMarkovian)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0) (s : Lp.simpleFunc ℝ p μ) :
    lpOp a hsub p hp_top t (s : Lp ℝ p μ) = lpOpSimple a hsub p hp_top t s :=
  ContinuousLinearMap.extend_eq (lpOpSimple a hsub p hp_top t) (Lp.simpleFunc.denseRange hp_top)
    Lp.simpleFunc.isUniformInducing s

private lemma norm_lpOp_le_one (a : ClosedSymmetricForm (Lp ℝ 2 μ)) (hsub : a.IsSubMarkovian)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0) :
    ‖lpOp a hsub p hp_top t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    refine (Lp.simpleFunc.denseRange hp_top).induction_on f
      (isClosed_le ((lpOp a hsub p hp_top t).continuous.norm) continuous_norm) fun s ↦ ?_
    rw [lpOp_apply_simpleFunc a hsub hp_top t s]
    change ‖(memLp_semigroup_of_simpleFunc a hsub hp_top t s).toLp _‖ ≤ ‖s‖
    simpa only [one_mul] using lpOpSimple_bound a hsub hp_top t s

private lemma lpOp_ae_eq_semigroup_of_simpleFunc (a : ClosedSymmetricForm (Lp ℝ 2 μ))
    (hsub : a.IsSubMarkovian) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0)
    (s : Lp.simpleFunc ℝ p μ) {f₂ : Lp ℝ 2 μ} (hf₂ : ⇑f₂ =ᵐ[μ] ⇑(s : Lp ℝ p μ)) :
    ⇑(lpOp a hsub p hp_top t (s : Lp ℝ p μ)) =ᵐ[μ] ⇑(a.semigroup t f₂) := by
  rw [lpOp_apply_simpleFunc a hsub hp_top t s]
  have heq : f₂ = simpleFuncToL2 hp_top s :=
    Lp.ext (hf₂.trans (simpleFuncToL2_coeFn hp_top s).symm)
  rw [heq]
  exact (memLp_semigroup_of_simpleFunc a hsub hp_top t s).coeFn_toLp

private lemma lpOp_ae_eq_semigroup (a : ClosedSymmetricForm (Lp ℝ 2 μ))
    (hsub : a.IsSubMarkovian) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0)
    {fₚ : Lp ℝ p μ} {f₂ : Lp ℝ 2 μ} (h_ae : ⇑fₚ =ᵐ[μ] ⇑f₂) :
    ⇑(lpOp a hsub p hp_top t fₚ) =ᵐ[μ] ⇑(a.semigroup t f₂) := by
  have hf_meas : Measurable (fₚ : α → ℝ) := (Lp.stronglyMeasurable fₚ).measurable
  have h0 : (0 : ℝ) ∈ (univ : Set ℝ) := mem_univ 0
  let s : ℕ → SimpleFunc α ℝ := fun n ↦ SimpleFunc.approxOn (fₚ : α → ℝ) hf_meas univ 0 h0 n
  have hf2_m : MemLp (fₚ : α → ℝ) 2 μ := (Lp.memLp f₂).ae_eq h_ae.symm
  have hs_p (n : ℕ) : MemLp (s n) p μ :=
    SimpleFunc.memLp_approxOn hf_meas (Lp.memLp fₚ) h0 MemLp.zero n
  have hs_2 (n : ℕ) : MemLp (s n) 2 μ :=
    SimpleFunc.memLp_approxOn hf_meas hf2_m h0 MemLp.zero n
  let sp : ℕ → Lp.simpleFunc ℝ p μ := fun n ↦ SimpleFunc.toLp (s n) (hs_p n)
  let s2 : ℕ → Lp ℝ 2 μ := fun n ↦ (hs_2 n).toLp (s n)
  have ht_p : Tendsto (fun n ↦ (sp n : Lp ℝ p μ)) atTop (𝓝 fₚ) := by
    have henn := SimpleFunc.tendsto_approxOn_Lp_eLpNorm (p := p) (μ := μ) hf_meas h0 hp_top
      (Eventually.of_forall fun _ ↦ by simp) (by simpa [sub_zero] using Lp.eLpNorm_lt_top fₚ)
    rw [← Lp.toLp_coeFn fₚ (Lp.memLp fₚ)]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ (s n : α → ℝ)) hs_p _ (Lp.memLp fₚ)).mpr
      henn
  have ht_2 : Tendsto s2 atTop (𝓝 f₂) := by
    have henn := SimpleFunc.tendsto_approxOn_Lp_eLpNorm (p := 2) (μ := μ) hf_meas h0
      ENNReal.ofNat_ne_top (Eventually.of_forall fun _ ↦ by simp)
      (by simpa [sub_zero] using hf2_m.eLpNorm_lt_top)
    have hf2_eq : hf2_m.toLp (fₚ : α → ℝ) = f₂ := Lp.ext (hf2_m.coeFn_toLp.trans h_ae)
    rw [← hf2_eq]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ (s n : α → ℝ)) hs_2 _ hf2_m).mpr henn
  have hTp := ((lpOp a hsub p hp_top t).continuous.tendsto fₚ).comp ht_p
  have hT2 := ((a.semigroup t).continuous.tendsto f₂).comp ht_2
  obtain ⟨φ, hφ_mono, hφ_p⟩ := (tendstoInMeasure_of_tendsto_Lp hTp).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ_mono, hψ_2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hT2.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hstep (n : ℕ) :
      ⇑(lpOp a hsub p hp_top t (sp n : Lp ℝ p μ)) =ᵐ[μ] ⇑(a.semigroup t (s2 n)) :=
    lpOp_ae_eq_semigroup_of_simpleFunc a hsub hp_top t (sp n)
      ((hs_2 n).coeFn_toLp.trans (hs_p n).coeFn_toLp.symm)
  filter_upwards [ae_all_iff.mpr fun k ↦ hstep (φ (ψ k)), hφ_p, hψ_2] with x heq hpx h2x
  exact tendsto_nhds_unique ((hpx.comp hψ_mono.tendsto_atTop).congr heq) h2x

private lemma lpOp_continuousAt_zero_indicator (a : ClosedSymmetricForm (Lp ℝ 2 μ))
    (hsub : a.IsSubMarkovian) {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {E : Set α} (hE : MeasurableSet E) (hμE : μ E < ⊤) :
    Tendsto (fun t : ℝ≥0 ↦ lpOp a hsub p hp_top t (indicatorConstLp p hE hμE.ne (1 : ℝ)))
      (𝓝 0) (𝓝 (indicatorConstLp p hE hμE.ne (1 : ℝ))) := by
  obtain ⟨_, hunit⟩ := a.isSubMarkovian_def.mp hsub
  set ind_p : Lp ℝ p μ := indicatorConstLp p hE hμE.ne (1 : ℝ)
  set ind_2 : Lp ℝ 2 μ := indicatorConstLp 2 hE hμE.ne (1 : ℝ)
  have hp_ae : ⇑ind_p =ᵐ[μ] E.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  have h2_ae : ⇑ind_2 =ᵐ[μ] E.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  have ht2 : Tendsto (fun t : ℝ≥0 ↦ ‖a.semigroup t ind_2 - ind_2‖) (𝓝 0) (𝓝 0) := by
    have hcont : Tendsto (fun t : ℝ≥0 ↦ a.semigroup t ind_2) (𝓝 0) (𝓝 (a.semigroup 0 ind_2)) :=
      (a.semigroup.continuousAt_zero ind_2).tendsto
    have hz2 : a.semigroup 0 ind_2 = ind_2 :=
      a.semigroup.toStronglyContinuousSemigroup.map_zero_apply ind_2
    rw [hz2] at hcont
    exact tendsto_iff_norm_sub_tendsto_zero.mp hcont
  have hT_ae (t : ℝ≥0) : ⇑(lpOp a hsub p hp_top t ind_p) =ᵐ[μ] ⇑(a.semigroup t ind_2) :=
    lpOp_ae_eq_semigroup a hsub hp_top t (hp_ae.trans h2_ae.symm)
  have hT_01 (t : ℝ≥0) : 0 ≤ a.semigroup t ind_2 ∧ ∀ᵐ x ∂μ, a.semigroup t ind_2 x ≤ 1 := by
    refine hunit t ind_2 ((Lp.coeFn_nonneg _).mp ?_) ?_
    · filter_upwards [h2_ae] with x hx
      rw [Pi.zero_apply, hx]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
    · filter_upwards [h2_ae] with x hx; rw [hx]; by_cases hxE : x ∈ E <;> simp [hxE]
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1.out).ne'
  set r : ℝ := p.toReal
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono hp_top hp1.out; simpa [r] using this
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hl1_le (t : ℝ≥0) :
      ∫⁻ x, ‖(a.semigroup t ind_2 - ind_2) x‖ₑ ∂μ ≤
        ENNReal.ofReal (2 * (μ E).toReal.sqrt * ‖a.semigroup t ind_2 - ind_2‖) := by
    set d : Lp ℝ 2 μ := a.semigroup t ind_2 - ind_2
    have hd_on_Ec : ∀ᵐ x ∂μ, x ∉ E → ‖d x‖ₑ = ‖a.semigroup t ind_2 x‖ₑ := by
      filter_upwards [Lp.coeFn_sub (a.semigroup t ind_2) ind_2, h2_ae] with x hsub' hi hxE
      rw [hsub', Pi.sub_apply, hi, indicator_of_notMem hxE, sub_zero]
    have hsplit : ∫⁻ x, ‖d x‖ₑ ∂μ = ∫⁻ x in E, ‖d x‖ₑ ∂μ + ∫⁻ x in Eᶜ, ‖d x‖ₑ ∂μ :=
      (lintegral_add_compl (fun x ↦ ‖d x‖ₑ) hE).symm
    have hT_l1 : ∫⁻ x in E, ‖a.semigroup t ind_2 x‖ₑ ∂μ +
        ∫⁻ x in Eᶜ, ‖a.semigroup t ind_2 x‖ₑ ∂μ ≤ μ E := by
      rw [lintegral_add_compl (fun x ↦ ‖a.semigroup t ind_2 x‖ₑ) hE,
        ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      refine (a.eLpNorm_semigroup_one_le hsub t ind_2).trans ?_
      rw [eLpNorm_congr_ae h2_ae,
        eLpNorm_indicator_const hE.nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
      simp
    have hEc_le : ∫⁻ x in Eᶜ, ‖d x‖ₑ ∂μ ≤ ∫⁻ x in E, ‖d x‖ₑ ∂μ := by
      have hEc_eq : ∫⁻ x in Eᶜ, ‖d x‖ₑ ∂μ = ∫⁻ x in Eᶜ, ‖a.semigroup t ind_2 x‖ₑ ∂μ :=
        setLIntegral_congr_fun_ae hE.compl (hd_on_Ec.mono fun x hx hxEc ↦ hx hxEc)
      rw [hEc_eq]
      have htri : μ E ≤ ∫⁻ x in E, ‖a.semigroup t ind_2 x‖ₑ ∂μ + ∫⁻ x in E, ‖d x‖ₑ ∂μ := by
        calc μ E = ∫⁻ _ in E, (1 : ℝ≥0∞) ∂μ := by simp
          _ ≤ ∫⁻ x in E, (‖a.semigroup t ind_2 x‖ₑ + ‖d x‖ₑ) ∂μ := by
              refine setLIntegral_mono_ae (((Lp.stronglyMeasurable (a.semigroup t ind_2)).measurable
                |>.eNorm.add (Lp.stronglyMeasurable d).measurable.eNorm).aemeasurable) ?_
              filter_upwards [Lp.coeFn_sub (a.semigroup t ind_2) ind_2, h2_ae] with x hs hi hxE
              have h1 : (1 : ℝ) ≤ |a.semigroup t ind_2 x| + |d x| := by
                rw [hs, Pi.sub_apply, hi, indicator_of_mem hxE]
                linarith [le_abs_self (a.semigroup t ind_2 x),
                  (abs_le.mp (le_rfl : |a.semigroup t ind_2 x - 1| ≤ _)).1]
              simpa [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
                using ENNReal.ofReal_le_ofReal h1
          _ = ∫⁻ x in E, ‖a.semigroup t ind_2 x‖ₑ ∂μ + ∫⁻ x in E, ‖d x‖ₑ ∂μ :=
              lintegral_add_left (Lp.stronglyMeasurable _).measurable.eNorm _
      have hfin_int : ∫⁻ x in E, ‖a.semigroup t ind_2 x‖ₑ ∂μ ≠ ⊤ :=
        ne_top_of_le_ne_top hμE.ne (le_self_add.trans hT_l1)
      exact ENNReal.le_of_add_le_add_left hfin_int (hT_l1.trans htri)
    have hcs_E : ∫⁻ x in E, ‖d x‖ₑ ∂μ ≤ ENNReal.ofReal ((μ E).toReal.sqrt * ‖d‖) := by
      have hd_abs : ‖|d|‖ = ‖d‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine congrArg ENNReal.toReal
          (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable |d|) (Lp.aestronglyMeasurable d) ?_)
        filter_upwards [Lp.coeFn_abs d] with x hx
        rw [hx, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
      have hpair : ⟪|d|, ind_2⟫_ℝ ≤ ‖d‖ * ‖ind_2‖ := by
        simpa [hd_abs] using real_inner_le_norm |d| ind_2
      have hind2_norm : ‖ind_2‖ = (μ E).toReal.sqrt := by
        rw [Lp.norm_def, eLpNorm_congr_ae h2_ae,
          eLpNorm_indicator_const hE.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
        simp [ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
      rw [hind2_norm, mul_comm] at hpair
      have hint_abs : Integrable (fun x ↦ E.indicator (fun y ↦ |d y|) x) μ := by
        have hcongr : (fun x ↦ |d| x * ind_2 x) =ᵐ[μ] fun x ↦ E.indicator (fun y ↦ |d y|) x := by
          filter_upwards [Lp.coeFn_abs d, h2_ae] with x ha hi
          rw [ha, hi]; by_cases hxE : x ∈ E <;> simp [hxE]
        exact (by simpa [RCLike.inner_apply, conj_trivial, mul_comm] using
          L2.integrable_inner (𝕜 := ℝ) |d| ind_2 : Integrable (fun x ↦ |d| x * ind_2 x) μ).congr
          hcongr
      have heq_int : ∫ x, E.indicator (fun y ↦ |d y|) x ∂μ = ⟪|d|, ind_2⟫_ℝ := by
        rw [l2_inner_eq_integral']
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_abs d, h2_ae] with x ha hi
        rw [ha, hi]; by_cases hxE : x ∈ E <;> simp [hxE]
      calc ∫⁻ x in E, ‖d x‖ₑ ∂μ
          = ∫⁻ x, ENNReal.ofReal (E.indicator (fun y ↦ |d y|) x) ∂μ := by
            rw [← lintegral_indicator hE]
            refine lintegral_congr fun x ↦ ?_
            by_cases hxE : x ∈ E <;> simp [hxE, Real.eNorm_eq_ofReal_abs]
        _ = ENNReal.ofReal (∫ x, E.indicator (fun y ↦ |d y|) x ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal hint_abs
              (Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)).symm
        _ ≤ ENNReal.ofReal ((μ E).toReal.sqrt * ‖d‖) :=
            ENNReal.ofReal_le_ofReal (heq_int ▸ hpair)
    calc ∫⁻ x, ‖d x‖ₑ ∂μ ≤ ∫⁻ x in E, ‖d x‖ₑ ∂μ + ∫⁻ x in E, ‖d x‖ₑ ∂μ := by
          rw [hsplit]; exact add_le_add_right hEc_le _
      _ ≤ ENNReal.ofReal ((μ E).toReal.sqrt * ‖d‖) + ENNReal.ofReal ((μ E).toReal.sqrt * ‖d‖) :=
          add_le_add hcs_E hcs_E
      _ = ENNReal.ofReal (2 * (μ E).toReal.sqrt * ‖d‖) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hd_le_one (t : ℝ≥0) : ∀ᵐ x ∂μ, ‖(a.semigroup t ind_2 - ind_2) x‖ₑ ≤ 1 := by
    filter_upwards [Lp.coeFn_sub (a.semigroup t ind_2) ind_2,
      (Lp.coeFn_nonneg _).mpr (hT_01 t).1, (hT_01 t).2, h2_ae] with x hs hnn hle1 hi
    rw [Pi.zero_apply] at hnn
    rw [hs, Pi.sub_apply, hi, Real.eNorm_eq_ofReal_abs]
    have habs_le : |a.semigroup t ind_2 x - E.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases hxE : x ∈ E <;>
        simp only [hxE, indicator_of_mem, indicator_of_notMem, not_false_eq_true]
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [sub_zero, abs_of_nonneg hnn]; exact hle1
    simpa using ENNReal.ofReal_le_ofReal habs_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun t : ℝ≥0 ↦
      (2 * (μ E).toReal.sqrt * ‖a.semigroup t ind_2 - ind_2‖) ^ (1 / r))
    (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_
  · rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _)]
    have hcongr : ∫⁻ x, ‖(lpOp a hsub p hp_top t ind_p - ind_p) x‖ₑ ^ r ∂μ =
        ∫⁻ x, ‖(a.semigroup t ind_2 - ind_2) x‖ₑ ^ r ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (lpOp a hsub p hp_top t ind_p) ind_p,
        Lp.coeFn_sub (a.semigroup t ind_2) ind_2, hT_ae t, hp_ae, h2_ae]
        with x hs1 hs2 hTx hp' h2'
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, hTx, hp', h2']
    rw [hcongr]
    have hrpow_le : ∫⁻ x, ‖(a.semigroup t ind_2 - ind_2) x‖ₑ ^ r ∂μ ≤
        ENNReal.ofReal (2 * (μ E).toReal.sqrt * ‖a.semigroup t ind_2 - ind_2‖) :=
      (lintegral_mono_ae ((hd_le_one t).mono fun x hx ↦ by
        rcases eq_or_ne ‖(a.semigroup t ind_2 - ind_2) x‖ₑ 0 with h0 | hne
        · rw [h0, ENNReal.zero_rpow_of_pos hr0]
        · exact ENNReal.rpow_le_self_of_le_one hx hr1)).trans (hl1_le t)
    have hpow := ENNReal.rpow_le_rpow hrpow_le (one_div_nonneg.mpr hr0.le)
    have hpow_top :
        ENNReal.ofReal (2 * (μ E).toReal.sqrt * ‖a.semigroup t ind_2 - ind_2‖) ^ (1 / r) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr0.le) ENNReal.ofReal_lt_top.ne
    exact (ENNReal.toReal_mono hpow_top hpow).trans_eq (by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)])
  · have hmul : Tendsto (fun t : ℝ≥0 ↦ 2 * (μ E).toReal.sqrt * ‖a.semigroup t ind_2 - ind_2‖)
        (𝓝 0) (𝓝 0) := by
      simpa [mul_zero] using ht2.const_mul (2 * (μ E).toReal.sqrt)
    have hzr : (0 : ℝ) ^ (1 / r) = 0 := Real.zero_rpow (one_div_pos.mpr hr0).ne'
    rw [← hzr]
    exact hmul.rpow_const (Or.inr (one_div_nonneg.mpr hr0.le))

/-- **Davies' $L^p$ extension theorem**: for any closed symmetric sub-Markovian form `a` on
`L^2(μ)` and any `1 ≤ p < ∞`, `a.semigroup` extends uniquely to a strongly continuous contraction
semigroup `a.lpSemigroup hsub p hp_top` on `L^p(μ)`. -/
def lpSemigroup {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hsub : a.IsSubMarkovian)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ p μ) where
  toFun := lpOp a hsub p hp_top
  map_zero' := ContinuousLinearMap.ext fun f ↦
    (Lp.simpleFunc.denseRange hp_top).induction_on f
      (isClosed_eq (lpOp a hsub p hp_top 0).continuous continuous_id) fun s ↦ Lp.ext <| by
        have hz : a.semigroup 0 (simpleFuncToL2 hp_top s) = simpleFuncToL2 hp_top s :=
          a.semigroup.toStronglyContinuousSemigroup.map_zero_apply _
        filter_upwards [lpOp_ae_eq_semigroup_of_simpleFunc a hsub hp_top 0 s
          (simpleFuncToL2_coeFn hp_top s), simpleFuncToL2_coeFn hp_top s] with x h1 h2
        rw [hz] at h1
        exact h1.trans h2
  map_add' u v := ContinuousLinearMap.ext fun f ↦
    (Lp.simpleFunc.denseRange hp_top).induction_on f
      (isClosed_eq (lpOp a hsub p hp_top (u + v)).continuous
        (((lpOp a hsub p hp_top u).comp (lpOp a hsub p hp_top v)).continuous)) fun s ↦ Lp.ext <| by
        set s₂ := simpleFuncToL2 hp_top s
        have hs₂ : ⇑s₂ =ᵐ[μ] ⇑(s : Lp ℝ p μ) := simpleFuncToL2_coeFn hp_top s
        have hv_ae := lpOp_ae_eq_semigroup_of_simpleFunc a hsub hp_top v s hs₂
        have huv_ae := lpOp_ae_eq_semigroup_of_simpleFunc a hsub hp_top (u + v) s hs₂
        have hcomp_ae := lpOp_ae_eq_semigroup a hsub hp_top u hv_ae
        have hadd : a.semigroup (u + v) s₂ = a.semigroup u (a.semigroup v s₂) :=
          a.semigroup.toStronglyContinuousSemigroup.map_add_apply u v s₂
        rw [hadd] at huv_ae
        exact huv_ae.trans hcomp_ae.symm
  continuousAt_zero' := by
    have h0_eq (g : Lp ℝ p μ) : lpOp a hsub p hp_top 0 g = g :=
      (Lp.simpleFunc.denseRange hp_top).induction_on g
        (isClosed_eq (lpOp a hsub p hp_top 0).continuous continuous_id) fun s ↦ Lp.ext <| by
          have hz : a.semigroup 0 (simpleFuncToL2 hp_top s) = simpleFuncToL2 hp_top s :=
            a.semigroup.toStronglyContinuousSemigroup.map_zero_apply _
          filter_upwards [lpOp_ae_eq_semigroup_of_simpleFunc a hsub hp_top 0 s
            (simpleFuncToL2_coeFn hp_top s), simpleFuncToL2_coeFn hp_top s] with x h1 h2
          rw [hz] at h1; exact h1.trans h2
    refine Lp.induction hp_top
      (motive := fun f ↦ ContinuousAt (fun t : ℝ≥0 ↦ lpOp a hsub p hp_top t f) 0)
      (fun c E hE hμE ↦ ?_) (fun _ _ _ _ _ hcf hcg ↦ ?_) ?_
    · change Tendsto (fun t : ℝ≥0 ↦ lpOp a hsub p hp_top t
        (indicatorConstLp p hE hμE.ne c)) (𝓝 0)
        (𝓝 (lpOp a hsub p hp_top 0 (indicatorConstLp p hE hμE.ne c)))
      rw [h0_eq]
      have hsmul : indicatorConstLp p hE hμE.ne c =
          c • indicatorConstLp p hE hμE.ne (1 : ℝ) := Lp.ext <| by
        filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hE) (hμs := hμE.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp p hE hμE.ne (1 : ℝ)),
          indicatorConstLp_coeFn (p := p) (hs := hE) (hμs := hμE.ne) (c := (1 : ℝ))]
          with x hc hsm h1
        rw [hc, hsm, Pi.smul_apply, h1, smul_eq_mul]
        by_cases hxE : x ∈ E <;> simp [hxE]
      rw [hsmul]
      exact ((lpOp_continuousAt_zero_indicator a hsub hp_top hE hμE).const_smul c).congr
        fun t ↦ (map_smul (lpOp a hsub p hp_top t) c _).symm
    · exact (hcf.add hcg).congr (Eventually.of_forall fun t ↦
        (map_add (lpOp a hsub p hp_top t) _ _).symm)
    · refine isClosed_iff_clusterPt.mpr fun f hf ↦ ?_
      change Tendsto (fun t : ℝ≥0 ↦ lpOp a hsub p hp_top t f) (𝓝 0)
        (𝓝 (lpOp a hsub p hp_top 0 f))
      rw [h0_eq f, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨g, ⟨hg_ball, hg_cont⟩⟩ := clusterPt_principal_iff.mp hf (Metric.ball f (ε / 3))
        (Metric.ball_mem_nhds f (by positivity))
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hg_ball
      have hg_cont' : ContinuousAt (fun t : ℝ≥0 ↦ lpOp a hsub p hp_top t g) 0 :=
        Set.mem_ofPred.mp hg_cont
      have hg_tend : Tendsto (fun t : ℝ≥0 ↦ lpOp a hsub p hp_top t g) (𝓝 0) (𝓝 g) := by
        simpa [ContinuousAt, h0_eq g] using hg_cont'.tendsto
      rw [Metric.tendsto_nhds] at hg_tend
      filter_upwards [hg_tend (ε / 3) (by positivity)] with t ht
      rw [dist_eq_norm] at ht ⊢
      have hfg : ‖lpOp a hsub p hp_top t (f - g)‖ ≤ ‖f - g‖ :=
        ((lpOp a hsub p hp_top t).le_opNorm (f - g)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_lpOp_le_one a hsub hp_top t))
      have htri1 := norm_add_le (lpOp a hsub p hp_top t (f - g)) (lpOp a hsub p hp_top t g - g)
      have htri2 := norm_add_le
        (lpOp a hsub p hp_top t (f - g) + (lpOp a hsub p hp_top t g - g)) (g - f)
      have hid : lpOp a hsub p hp_top t (f - g) + (lpOp a hsub p hp_top t g - g) + (g - f) =
          lpOp a hsub p hp_top t f - f := by rw [map_sub]; abel
      rw [hid, norm_sub_rev g f] at htri2
      linarith
  contracting t := norm_lpOp_le_one a hsub hp_top t

private lemma lpSemigroup_apply_eq {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hsub : a.IsSubMarkovian)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0) (f : Lp ℝ p μ) :
    a.lpSemigroup hsub p hp_top t f = lpOp a hsub p hp_top t f := rfl

/-- Consistency of Davies' $L^p$ semigroups: for any `1 ≤ p, q < ∞` and any `fₚ ∈ L^p(μ)`,
`fq ∈ L^q(μ)` agreeing `μ`-a.e., `T_p(t) fₚ =ᵐ[μ] T_q(t) fq` at every `t ≥ 0`. -/
theorem lpSemigroup_consistent_ae {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hsub : a.IsSubMarkovian)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (t : ℝ≥0) {fₚ : Lp ℝ p μ} {fq : Lp ℝ q μ} (h_ae : ⇑fₚ =ᵐ[μ] ⇑fq) :
    ⇑(a.lpSemigroup hsub p hp_top t fₚ) =ᵐ[μ] ⇑(a.lpSemigroup hsub q hq_top t fq) := by
  have hf_meas : Measurable (fₚ : α → ℝ) := (Lp.stronglyMeasurable fₚ).measurable
  have h0 : (0 : ℝ) ∈ (univ : Set ℝ) := mem_univ 0
  let s : ℕ → SimpleFunc α ℝ := fun n ↦ SimpleFunc.approxOn (fₚ : α → ℝ) hf_meas univ 0 h0 n
  have hfq_m : MemLp (fₚ : α → ℝ) q μ := (Lp.memLp fq).ae_eq h_ae.symm
  have hs_p (n : ℕ) : MemLp (s n) p μ :=
    SimpleFunc.memLp_approxOn hf_meas (Lp.memLp fₚ) h0 MemLp.zero n
  have hs_q (n : ℕ) : MemLp (s n) q μ :=
    SimpleFunc.memLp_approxOn hf_meas hfq_m h0 MemLp.zero n
  let sp : ℕ → Lp.simpleFunc ℝ p μ := fun n ↦ SimpleFunc.toLp (s n) (hs_p n)
  let sq : ℕ → Lp.simpleFunc ℝ q μ := fun n ↦ SimpleFunc.toLp (s n) (hs_q n)
  have ht_p : Tendsto (fun n ↦ (sp n : Lp ℝ p μ)) atTop (𝓝 fₚ) := by
    have henn := SimpleFunc.tendsto_approxOn_Lp_eLpNorm (p := p) (μ := μ) hf_meas h0 hp_top
      (Eventually.of_forall fun _ ↦ by simp) (by simpa [sub_zero] using Lp.eLpNorm_lt_top fₚ)
    rw [← Lp.toLp_coeFn fₚ (Lp.memLp fₚ)]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ (s n : α → ℝ)) hs_p _ (Lp.memLp fₚ)).mpr
      henn
  have ht_q : Tendsto (fun n ↦ (sq n : Lp ℝ q μ)) atTop (𝓝 fq) := by
    have henn := SimpleFunc.tendsto_approxOn_Lp_eLpNorm (p := q) (μ := μ) hf_meas h0 hq_top
      (Eventually.of_forall fun _ ↦ by simp)
      (by simpa [sub_zero] using hfq_m.eLpNorm_lt_top)
    have hfq_eq : hfq_m.toLp (fₚ : α → ℝ) = fq := Lp.ext (hfq_m.coeFn_toLp.trans h_ae)
    rw [← hfq_eq]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ (s n : α → ℝ)) hs_q _ hfq_m).mpr henn
  have hTp := ((a.lpSemigroup hsub p hp_top t).continuous.tendsto fₚ).comp ht_p
  have hTq := ((a.lpSemigroup hsub q hq_top t).continuous.tendsto fq).comp ht_q
  obtain ⟨φ, hφ_mono, hφ_p⟩ := (tendstoInMeasure_of_tendsto_Lp hTp).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ_mono, hψ_q⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hTq.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hstep (n : ℕ) :
      ⇑(a.lpSemigroup hsub p hp_top t (sp n : Lp ℝ p μ)) =ᵐ[μ]
        ⇑(a.lpSemigroup hsub q hq_top t (sq n : Lp ℝ q μ)) := by
    rw [lpSemigroup_apply_eq, lpSemigroup_apply_eq]
    set s₂ : Lp ℝ 2 μ := simpleFuncToL2 hp_top (sp n)
    have hs₂_p : ⇑s₂ =ᵐ[μ] ⇑(sp n : Lp ℝ p μ) := simpleFuncToL2_coeFn hp_top (sp n)
    have hs₂_q : ⇑s₂ =ᵐ[μ] ⇑(sq n : Lp ℝ q μ) :=
      hs₂_p.trans ((hs_p n).coeFn_toLp.trans (hs_q n).coeFn_toLp.symm)
    exact (lpOp_ae_eq_semigroup_of_simpleFunc a hsub hp_top t (sp n) hs₂_p).trans
      (lpOp_ae_eq_semigroup_of_simpleFunc a hsub hq_top t (sq n) hs₂_q).symm
  filter_upwards [ae_all_iff.mpr fun k ↦ hstep (φ (ψ k)), hφ_p, hψ_q] with x heq hpx hqx
  exact tendsto_nhds_unique ((hpx.comp hψ_mono.tendsto_atTop).congr heq) hqx

/-- At `p = 2`, Davies' $L^p$ semigroup coincides with `a.semigroup` (hence its generator equals
`-a.operator`). -/
@[simp] theorem lpSemigroup_two_eq {a : ClosedSymmetricForm (Lp ℝ 2 μ)} (hsub : a.IsSubMarkovian) :
    a.lpSemigroup hsub 2 ENNReal.ofNat_ne_top = a.semigroup := by
  ext t f : 2
  rw [lpSemigroup_apply_eq]
  exact Lp.ext (lpOp_ae_eq_semigroup a hsub ENNReal.ofNat_ne_top t EventuallyEq.rfl)

end ClosedSymmetricForm

/-- Concrete witness: for `zeroSymmetricForm` on `L^2(μ)`, the consistent $L^p$ contraction
semigroup is the identity semigroup at every `1 ≤ p < ∞`. -/
theorem lpSemigroup_zeroSymmetricForm_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : ℝ≥0) (f : Lp ℝ p μ) :
    (zeroSymmetricForm (Lp ℝ 2 μ)).lpSemigroup
      (((zeroSymmetricForm (Lp ℝ 2 μ)).isSubMarkovian_iff_isDirichletForm).mpr
        (isDirichletForm_zeroSymmetricForm μ)) p hp_top t f = f := by
  set hsub := ((zeroSymmetricForm (Lp ℝ 2 μ)).isSubMarkovian_iff_isDirichletForm).mpr
    (isDirichletForm_zeroSymmetricForm μ)
  have hS0 (g : Lp ℝ 2 μ) : (zeroSymmetricForm (Lp ℝ 2 μ)).semigroup t g = g := by
    have hgen :
        (zeroSymmetricForm (Lp ℝ 2 μ)).semigroup.toStronglyContinuousSemigroup.generator = 0 := by
      rw [(zeroSymmetricForm (Lp ℝ 2 μ)).semigroup_generator_eq]
      refine LinearPMap.ext ?_ fun x hx _ ↦ ?_
      · ext u; constructor
        · intro _; trivial
        · intro _
          change u ∈ (zeroSymmetricForm (Lp ℝ 2 μ)).operator.domain
          rw [(zeroSymmetricForm (Lp ℝ 2 μ)).mem_operator_domain_iff]
          exact ⟨mem_zeroSymmetricForm_domain u, 0, fun _ ↦ by simp [zeroSymmetricForm_apply]⟩
      · have hu := ((zeroSymmetricForm (Lp ℝ 2 μ)).operator_apply_eq ⟨x, hx⟩ (v := 0)
          fun _ ↦ by simp [zeroSymmetricForm_apply])
        simp [LinearPMap.neg_apply, hu]
    have hid := TauCeti.Semigroups.StronglyContinuousSemigroup.eq_id_of_generator_eq_zero hgen
    change ((zeroSymmetricForm (Lp ℝ 2 μ)).semigroup.toStronglyContinuousSemigroup t) g = g
    rw [hid, TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply_apply]
  refine (Lp.simpleFunc.denseRange hp_top).induction_on f
    (isClosed_eq (((zeroSymmetricForm (Lp ℝ 2 μ)).lpSemigroup hsub p hp_top t).continuous)
      continuous_id) fun s ↦ Lp.ext <| ?_
  rw [ClosedSymmetricForm.lpSemigroup_apply_eq]
  set s₂ := ClosedSymmetricForm.simpleFuncToL2 hp_top s
  have hs₂ : ⇑s₂ =ᵐ[μ] ⇑(s : Lp ℝ p μ) := ClosedSymmetricForm.simpleFuncToL2_coeFn hp_top s
  have hae := ClosedSymmetricForm.lpOp_ae_eq_semigroup_of_simpleFunc
    (zeroSymmetricForm (Lp ℝ 2 μ)) hsub hp_top t s hs₂
  rw [hS0 s₂] at hae
  exact hae.trans hs₂

end Analysis

end
