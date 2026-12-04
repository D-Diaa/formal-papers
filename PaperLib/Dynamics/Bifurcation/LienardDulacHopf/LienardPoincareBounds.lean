/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Bifurcation.LienardDulacHopf.LienardEnergyFlow
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Poincaré Half-Return Monotonicity and Energy-Decrement Bounds for Liénard Systems

This module establishes the monotonicity, inner expansion, Filippov energy-decrement monotonicity,
and outer contraction bounds for the Poincaré half-return map `lienardPoincareReturn F g` of a
Liénard system satisfying `IsLienardLimitCycleSystem F g`, under standard Lean axioms:

* `Analysis.DelayKrasovskiiLienard.lt_lienardPoincareReturn_of_maxX_le` and
  `Analysis.DelayKrasovskiiLienard.lt_lienardPoincareReturn_of_lt_sqrt`: inner expansion
  $y_0 < P(y_0)$ when $x_{\max}(y_0) \le a$ or $0 < y_0 < \sqrt{2 \int_0^a g(s)\,ds}$.
* `Analysis.DelayKrasovskiiLienard.strictMonoOn_lienardPoincareReturn` and
  `Analysis.DelayKrasovskiiLienard.strictMonoOn_lienardHalfReturnMaxX`: strict monotonicity of $P$
  and $x_{\max}$ on $(0, \infty)$.
* `Analysis.DelayKrasovskiiLienard.lienardPoincareReturn_energyDecrement_strictAnti`:
  Liénard–Filippov energy-decrement monotonicity ($P(y)^2 - y^2$ strictly decreasing once
  $x_{\max}(y_1) > a$).
* `Analysis.DelayKrasovskiiLienard.lienardPoincareReturn_lt_of_large`: outer contraction
  $P(y_0) < y_0$ for sufficiently large $y_0 > 0$.
* `Analysis.DelayKrasovskiiLienard.vanDerPol_poincareBounds_witness`: concrete Van der Pol
  non-vacuity witness ($\mu = 1$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Analysis.DelayKrasovskiiLienard

section PoincareBounds

private lemma neg_g_mul_F_nonneg_of_Icc {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {a x : ℝ} (hneg : ∀ s ∈ Ioo 0 a, F s < 0) (hFa : F a = 0) (hx : x ∈ Icc 0 a) :
    0 ≤ -g x * F x := by
  have hg0 : 0 ≤ g x := (eq_or_lt_of_le hx.1).elim
    (fun h ↦ by rw [← h, hsys.g_zero]) fun h ↦ (hsys.g_pos _ h).le
  have hF0 : F x ≤ 0 := (eq_or_lt_of_le hx.1).elim
    (fun h ↦ by rw [← h, hsys.f_zero]) fun h1 ↦ (eq_or_lt_of_le hx.2).elim
      (fun h2 ↦ by rw [h2, hFa]) fun h2 ↦ (hneg _ ⟨h1, h2⟩).le
  nlinarith

private lemma energy_strictMono_of_x_Ioo {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {a y₀ u v : ℝ} (hneg : ∀ x ∈ Ioo 0 a, F x < 0) (hFa : F a = 0) (hu : 0 ≤ u) (huv : u < v)
    (hIoo : ∀ t ∈ Ioo u v, (lienardFlowMap F g t (0, y₀)).1 ∈ Ioo 0 a) :
    lienardFilippovEnergy g (lienardFlowMap F g u (0, y₀)) <
      lienardFilippovEnergy g (lienardFlowMap F g v (0, y₀)) := by
  let x := fun t ↦ (lienardFlowMap F g t (0, y₀)).1
  have hx_c := (continuousOn_lienardFlowMap_fst hsys (0, y₀)).mono
    fun t (ht : t ∈ Icc u v) ↦ hu.trans ht.1
  rw [← sub_pos, ← energy_sub_eq_integral_lienardFlowMap hsys (0, y₀) hu huv.le]
  refine intervalIntegral.integral_pos huv
    (((hsys.contDiff_g.continuous.comp_continuousOn hx_c).neg).mul
      (hsys.contDiff_F.continuous.comp_continuousOn hx_c)) (fun t ht ↦ ?_)
    ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, by
      have hm := hIoo ((u + v) / 2) ⟨by linarith, by linarith⟩
      nlinarith [hsys.g_pos _ hm.1, hneg _ hm]⟩
  have hmem : x t ∈ Icc 0 a := by
    rcases eq_or_lt_of_le ht.2 with rfl | htv
    · exact ⟨ge_of_tendsto ((hx_c.continuousWithinAt ⟨huv.le, le_rfl⟩).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT huv) fun _ h ↦ ⟨h.1.le, h.2.le⟩)))
        (by filter_upwards [Ioo_mem_nhdsLT huv] with s hs; exact (hIoo s hs).1.le),
        le_of_tendsto ((hx_c.continuousWithinAt ⟨huv.le, le_rfl⟩).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT huv) fun _ h ↦ ⟨h.1.le, h.2.le⟩)))
        (by filter_upwards [Ioo_mem_nhdsLT huv] with s hs; exact (hIoo s hs).2.le)⟩
    · exact Ioo_subset_Icc_self (hIoo t ⟨ht.1, htv⟩)
  exact neg_g_mul_F_nonneg_of_Icc hsys hneg hFa hmem

/-- Energy gain for small orbits staying within $x_{\max}(y_0) \le a$: $y_0 < P(y_0)$. -/
theorem lt_lienardPoincareReturn_of_maxX_le {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {a y₀ : ℝ} (hneg : ∀ x ∈ Ioo 0 a, F x < 0)
    (hFa : F a = 0) (hy₀ : 0 < y₀) (hmax_le : lienardHalfReturnMaxX F g y₀ ≤ a) :
    y₀ < lienardPoincareReturn F g y₀ := by
  obtain ⟨t₁, ht₁, hmax, _, hx_mono, hx_anti, _, _, _, hx_pos, hret, hP_pos⟩ :=
    lienardHalfReturn_spec hsys hy₀
  have h1 := energy_strictMono_of_x_Ioo hsys (y₀ := y₀) hneg hFa le_rfl ht₁.1 fun t ht ↦
    ⟨hx_pos t ⟨ht.1, ht.2.trans ht₁.2⟩,
      (hx_mono ⟨ht.1.le, ht.2.le⟩ ⟨ht₁.1.le, le_rfl⟩ ht.2).trans_le (hmax.trans_le hmax_le)⟩
  have h2 := energy_strictMono_of_x_Ioo hsys (y₀ := y₀) hneg hFa ht₁.1.le ht₁.2 fun t ht ↦
    ⟨hx_pos t ⟨ht₁.1.trans ht.1, ht.2⟩,
      (hx_anti ⟨le_rfl, ht₁.2.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1).trans_le (hmax.trans_le hmax_le)⟩
  rw [lienardFlowMap_zero] at h1; rw [hret] at h2
  have hE := h1.trans h2
  rw [lienardFilippovEnergy_apply, lienardFilippovEnergy_apply] at hE
  simp only [intervalIntegral.integral_same, zero_add, neg_sq] at hE
  exact lt_of_pow_lt_pow_left₀ 2 hP_pos.le (by linarith)

/-- Inner expansion estimate: for $0 < y_0 < \sqrt{2 \int_0^a g(s)\,ds}$, $y_0 < P(y_0)$. -/
theorem lt_lienardPoincareReturn_of_lt_sqrt {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {a y₀ : ℝ} (ha : 0 < a) (hFa : F a = 0)
    (hy₀ : 0 < y₀) (hy₀_lt : y₀ < Real.sqrt (2 * ∫ s in (0 : ℝ)..a, g s)) :
    y₀ < lienardPoincareReturn F g y₀ := by
  obtain ⟨a', ha', hneg', hpos', _⟩ := hsys.exists_damping_zero
  obtain rfl := hsys.dampingZero_eq_of_spec ha hFa ha' hneg' hpos'
  rcases le_or_gt (lienardHalfReturnMaxX F g y₀) a with hle | hgt
  · exact lt_lienardPoincareReturn_of_maxX_le hsys hneg' hFa hy₀ hle
  · obtain ⟨t₁, ht₁, hmax, _, _, hx_anti, _, _, _, hx_pos, hret, hP_pos⟩ :=
      lienardHalfReturn_spec hsys hy₀
    set t₂ := lienardHalfReturnTime F g y₀
    have hG_pos : 0 < 2 * ∫ s in (0 : ℝ)..a, g s := by
      have := intervalIntegral.integral_pos ha hsys.contDiff_g.continuous.continuousOn
        (fun s hs ↦ (hsys.g_pos s hs.1).le)
        ⟨a / 2, ⟨by linarith, by linarith⟩, hsys.g_pos _ (half_pos ha)⟩
      linarith
    have hy₀_sq : y₀ ^ 2 / 2 < ∫ s in (0 : ℝ)..a, g s := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * ∫ s in (0 : ℝ)..a, g s)]) hy₀_lt
      rw [Real.sq_sqrt hG_pos.le] at hsq; linarith
    obtain ⟨t_ret, ht_ret_mem, ht_ret_eq⟩ := intermediate_value_Icc' ht₁.2.le
      ((continuousOn_lienardFlowMap_fst hsys (0, y₀)).mono
        fun _ (hs : _ ∈ Icc t₁ t₂) ↦ ht₁.1.le.trans hs.1)
      ⟨by change (lienardFlowMap F g t₂ (0, y₀)).1 ≤ a; rw [hret]; exact ha.le,
       by change a ≤ (lienardFlowMap F g t₁ (0, y₀)).1; linarith⟩
    change (lienardFlowMap F g t_ret (0, y₀)).1 = a at ht_ret_eq
    have ht_ret_oo : t_ret ∈ Ioo t₁ t₂ :=
      ⟨lt_of_le_of_ne ht_ret_mem.1 (by rintro rfl; linarith),
       lt_of_le_of_ne ht_ret_mem.2 (by rintro rfl; rw [hret] at ht_ret_eq; linarith)⟩
    have hE_inc := energy_strictMono_of_x_Ioo hsys (y₀ := y₀) hneg' hFa
      (ht₁.1.le.trans ht_ret_mem.1) ht_ret_oo.2 fun t ht ↦
        ⟨hx_pos t ⟨ht₁.1.trans (ht_ret_oo.1.trans ht.1), ht.2⟩,
         (hx_anti ht_ret_mem ⟨ht_ret_mem.1.trans ht.1.le, ht.2.le⟩ ht.1).trans_eq ht_ret_eq⟩
    have hE_ret : lienardFilippovEnergy g (0, y₀) <
        lienardFilippovEnergy g (lienardFlowMap F g t_ret (0, y₀)) := by
      rw [lienardFilippovEnergy_apply, lienardFilippovEnergy_apply, ht_ret_eq]
      simp only [intervalIntegral.integral_same, zero_add]
      linarith [sq_nonneg (lienardFlowMap F g t_ret (0, y₀)).2]
    have hE := hE_ret.trans hE_inc
    rw [hret, lienardFilippovEnergy_apply, lienardFilippovEnergy_apply] at hE
    simp only [intervalIntegral.integral_same, zero_add, neg_sq] at hE
    exact lt_of_pow_lt_pow_left₀ 2 hP_pos.le (by linarith)

private lemma continuousOn_lt_of_ne_left {f g : ℝ → ℝ} {a b : ℝ} (hc₁ : ContinuousOn f (Icc a b))
    (hc₂ : ContinuousOn g (Icc a b)) (hne : ∀ s ∈ Icc a b, f s ≠ g s) (h0 : f a < g a) :
    ∀ s ∈ Icc a b, f s < g s := fun s hs ↦ by
  by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
  · exact hne s hs heq.symm
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hs.1
      ((hc₂.mono (Icc_subset_Icc_right hs.2)).sub (hc₁.mono (Icc_subset_Icc_right hs.2)))
      ⟨sub_nonpos.mpr hgt.le, sub_nonneg.mpr h0.le⟩
    rw [Pi.sub_apply] at hc0; exact hne c ⟨hc.1, hc.2.trans hs.2⟩ (by linarith)

private lemma continuousOn_lt_of_ne_right {f g : ℝ → ℝ} {a b : ℝ} (hc₁ : ContinuousOn f (Icc a b))
    (hc₂ : ContinuousOn g (Icc a b)) (hne : ∀ s ∈ Icc a b, f s ≠ g s) (h1 : f b < g b) :
    ∀ s ∈ Icc a b, f s < g s := fun s hs ↦ by
  by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
  · exact hne s hs heq.symm
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hs.2
      ((hc₂.mono (Icc_subset_Icc_left hs.1)).sub (hc₁.mono (Icc_subset_Icc_left hs.1)))
      ⟨sub_nonpos.mpr hgt.le, sub_nonneg.mpr h1.le⟩
    rw [Pi.sub_apply] at hc0; exact hne c ⟨hs.1.trans hc.1, hc.2⟩ (by linarith)

private lemma halfOrbit_disjoint {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁₂ : y₁ < y₂) :
    ∀ t ∈ Icc 0 (lienardHalfReturnTime F g y₁), ∀ s ∈ Icc 0 (lienardHalfReturnTime F g y₂),
      lienardFlowMap F g t (0, y₁) ≠ lienardFlowMap F g s (0, y₂) := by
  have hback : ∀ {a b ta tb : ℝ}, 0 < a → 0 < b →
      ta ∈ Icc 0 (lienardHalfReturnTime F g a) → tb ∈ Icc 0 (lienardHalfReturnTime F g b) →
      ta ≤ tb → lienardFlowMap F g ta (0, a) = lienardFlowMap F g tb (0, b) → a = b := by
    intro a b ta tb ha hb hta htb htab heq'
    obtain ⟨_, _, _, _, _, _, _, _, _, hxb_pos, hret_b, hPb_pos⟩ :=
      lienardHalfReturn_spec hsys hb
    rw [show tb = ta + (tb - ta) by ring,
      lienardFlowMap_add hsys (0, b) hta.1 (sub_nonneg.mpr htab)] at heq'
    have heq0 := lienardFlowMap_eqOn_of_hasDerivWithinAt_right hsys hta.1
      (fun r hr ↦ (hasDerivWithinAt_lienardFlowMap hsys (0, a) hr.1).mono Icc_subset_Ici_self)
      (fun r hr ↦ (hasDerivWithinAt_lienardFlowMap hsys _ hr.1).mono Icc_subset_Ici_self)
      heq' ⟨le_rfl, hta.1⟩
    dsimp only at heq0; rw [lienardFlowMap_zero, lienardFlowMap_zero] at heq0
    rcases eq_or_lt_of_le (sub_nonneg.mpr htab) with h0 | hpos
    · rw [← h0, lienardFlowMap_zero] at heq0; exact (Prod.mk.inj heq0).2
    · rcases eq_or_lt_of_le
          (show tb - ta ≤ lienardHalfReturnTime F g b by linarith [hta.1, htb.2]) with
        hfull | hlt
      · rw [hfull, hret_b] at heq0; linarith [ha, hPb_pos, (Prod.mk.inj heq0).2]
      · have h1 := hxb_pos (tb - ta) ⟨hpos, hlt⟩
        have hx_eq : (0, a).1 = (lienardFlowMap F g (tb - ta) (0, b)).1 := congrArg Prod.fst heq0
        change 0 = (lienardFlowMap F g (tb - ta) (0, b)).1 at hx_eq; linarith
  intro t ht s hs heq
  exact (le_total t s).elim (fun h ↦ hy₁₂.ne (hback hy₁ (hy₁.trans hy₁₂) ht hs h heq))
    fun h ↦ hy₁₂.ne.symm (hback (hy₁.trans hy₁₂) hy₁ hs ht h heq.symm)

private lemma exists_inv_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (f a) (f b)) ∧
      (∀ s ∈ Icc (f a) (f b), τ s ∈ Icc a b ∧ f (τ s) = s) ∧
      (∀ t ∈ Icc a b, τ (f t) = t) := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : Icc a b → Icc (f a) (f b) := fun t ↦
    ⟨f t.1, hmono.monotoneOn ⟨le_rfl, hab⟩ t.2 t.2.1, hmono.monotoneOn t.2 ⟨hab, le_rfl⟩ t.2.2⟩
  let e : Icc a b ≃ Icc (f a) (f b) := Equiv.ofBijective g
    ⟨fun t₁ t₂ h ↦ Subtype.ext (hmono.injOn t₁.2 t₂.2 (Subtype.ext_iff.mp h)),
     fun s ↦ let ⟨t, ht, hft⟩ := intermediate_value_Icc hab hcont s.2
       ⟨⟨t, ht⟩, Subtype.ext hft⟩⟩
  have hg_c : Continuous e :=
    ((continuousOn_iff_continuous_domRestrict.mp hcont).congr fun _ ↦ rfl).subtype_mk _
  let τ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc (f a) (f b) then (e.symm ⟨s, hs⟩).1 else a
  refine ⟨τ, continuousOn_iff_continuous_domRestrict.mpr ((continuous_subtype_val.comp
    hg_c.continuous_symm_of_equiv_compact_to_t2).congr fun s ↦ by dsimp [τ]; rw [dite_eq_left s.2]),
    fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp [τ]; rw [dite_eq_left hs]
    exact ⟨(e.symm ⟨s, hs⟩).2, congrArg Subtype.val (e.apply_symm_apply ⟨s, hs⟩)⟩
  · have hft : f t ∈ Icc (f a) (f b) := ⟨hmono.monotoneOn ⟨le_rfl, hab⟩ ht ht.1,
      hmono.monotoneOn ht ⟨hab, le_rfl⟩ ht.2⟩
    dsimp [τ]; rw [dite_eq_left hft]; exact congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)

private lemma exists_inv_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b)) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (f b) (f a)) ∧
      (∀ s ∈ Icc (f b) (f a), τ s ∈ Icc a b ∧ f (τ s) = s) ∧
      (∀ t ∈ Icc a b, τ (f t) = t) := by
  obtain ⟨τ₀, hτ₀_c, hτ₀_r, hτ₀_l⟩ := exists_inv_of_strictMonoOn hab hcont.neg hanti.neg
  refine ⟨fun s ↦ τ₀ (-s), hτ₀_c.comp continuousOn_neg fun s hs ↦ ⟨neg_le_neg hs.2,
    neg_le_neg hs.1⟩, fun s hs ↦ ?_, fun t ht ↦ by simpa using hτ₀_l t ht⟩
  obtain ⟨hm, hneg⟩ := hτ₀_r (-s) ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  rw [Pi.neg_apply] at hneg; exact ⟨hm, by linarith⟩

private lemma halfOrbit_branches_exists {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    let t₁ := (lienardHalfReturn_spec hsys hy₀).choose
    let t₂ := lienardHalfReturnTime F g y₀
    let X := lienardHalfReturnMaxX F g y₀
    ∃ η : (ℝ → ℝ) × (ℝ → ℝ), ContinuousOn η.1 (Icc 0 X) ∧ ContinuousOn η.2 (Icc 0 X) ∧
      (∀ t ∈ Icc 0 t₁,
        η.1 (lienardFlowMap F g t (0, y₀)).1 = (lienardFlowMap F g t (0, y₀)).2) ∧
      (∀ t ∈ Icc t₁ t₂,
        η.2 (lienardFlowMap F g t (0, y₀)).1 = (lienardFlowMap F g t (0, y₀)).2) ∧
      (∀ s ∈ Ico 0 X, F s < η.1 s ∧ η.2 s < F s) ∧
      (∀ s ∈ Icc 0 X, (∃ t ∈ Icc 0 t₁, lienardFlowMap F g t (0, y₀) = (s, η.1 s)) ∧
        (∃ t ∈ Icc t₁ t₂, lienardFlowMap F g t (0, y₀) = (s, η.2 s))) := by
  set hs := lienardHalfReturn_spec hsys hy₀; set t₁ := hs.choose
  set t₂ := lienardHalfReturnTime F g y₀; set X := lienardHalfReturnMaxX F g y₀
  obtain ⟨ht₁, hmax, _, hx_mono, hx_anti, _, h_abv, h_blw, _, hret, hP_pos⟩ := hs.choose_spec
  let x := fun t ↦ (lienardFlowMap F g t (0, y₀)).1
  let y := fun t ↦ (lienardFlowMap F g t (0, y₀)).2
  have hx₀ : x 0 = 0 := by simp [x]
  have hxt₂ : x t₂ = 0 := by dsimp [x]; rw [hret]
  obtain ⟨τP, hτP_c, hτP_r, hτP_l⟩ := exists_inv_of_strictMonoOn ht₁.1.le
    ((continuousOn_lienardFlowMap_fst hsys (0, y₀)).mono fun _ hq ↦ hq.1) hx_mono
  obtain ⟨τM, hτM_c, hτM_r, hτM_l⟩ := exists_inv_of_strictAntiOn ht₁.2.le
    ((continuousOn_lienardFlowMap_fst hsys (0, y₀)).mono fun _ hq ↦ ht₁.1.le.trans hq.1) hx_anti
  dsimp only [x] at hx₀ hxt₂; rw [hx₀, hmax] at hτP_c hτP_r; rw [hxt₂, hmax] at hτM_c hτM_r
  refine ⟨(fun s ↦ y (τP s), fun s ↦ y (τM s)),
    (continuousOn_lienardFlowMap_snd hsys (0, y₀)).comp hτP_c fun s hq ↦ (hτP_r s hq).1.1,
    (continuousOn_lienardFlowMap_snd hsys (0, y₀)).comp hτM_c
      fun s hq ↦ ht₁.1.le.trans (hτM_r s hq).1.1,
    fun t ht ↦ by dsimp only [x, y]; rw [hτP_l t ht],
    fun t ht ↦ by dsimp only [x, y]; rw [hτM_l t ht], fun s hq ↦ ⟨?_, ?_⟩,
    fun s hq ↦ ⟨⟨τP s, (hτP_r s hq).1, Prod.ext (hτP_r s hq).2 rfl⟩,
      ⟨τM s, (hτM_r s hq).1, Prod.ext (hτM_r s hq).2 rfl⟩⟩⟩
  · obtain ⟨hm, heq⟩ := hτP_r s ⟨hq.1, hq.2.le⟩
    have hlt : τP s < t₁ := lt_of_le_of_ne hm.2 fun h0 ↦ by rw [h0, hmax] at heq; linarith [hq.2]
    simpa only [heq] using h_abv (τP s) ⟨hm.1, hlt⟩
  · obtain ⟨hm, heq⟩ := hτM_r s ⟨hq.1, hq.2.le⟩
    have hgt : t₁ < τM s := lt_of_le_of_ne hm.1 fun h0 ↦ by rw [← h0, hmax] at heq; linarith [hq.2]
    rcases eq_or_lt_of_le hm.2 with h2' | hlt
    · change y (τM s) < F s
      rw [h2', show y t₂ = -lienardPoincareReturn F g y₀ from congrArg Prod.snd hret]
      rcases eq_or_lt_of_le hq.1 with rfl | hsp
      · rw [hsys.f_zero]; exact neg_lt_zero.mpr hP_pos
      · exfalso; rw [h2', hxt₂] at heq; linarith
    · simpa only [heq] using h_blw (τM s) ⟨hgt, hlt⟩

private noncomputable def branchUpper (F g : ℝ → ℝ) (y₀ : ℝ) : ℝ → ℝ := by
  classical
  exact if h : IsLienardLimitCycleSystem F g ∧ 0 < y₀ then
    (halfOrbit_branches_exists h.1 h.2).choose.1 else fun _ ↦ 0

private noncomputable def branchLower (F g : ℝ → ℝ) (y₀ : ℝ) : ℝ → ℝ := by
  classical
  exact if h : IsLienardLimitCycleSystem F g ∧ 0 < y₀ then
    (halfOrbit_branches_exists h.1 h.2).choose.2 else fun _ ↦ 0

private lemma branch_spec {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g) {y₀ : ℝ}
    (hy₀ : 0 < y₀) :
    let t₁ := (lienardHalfReturn_spec hsys hy₀).choose; let t₂ := lienardHalfReturnTime F g y₀
    let X := lienardHalfReturnMaxX F g y₀
    ContinuousOn (branchUpper F g y₀) (Icc 0 X) ∧ ContinuousOn (branchLower F g y₀) (Icc 0 X) ∧
      (∀ t ∈ Icc 0 t₁,
        branchUpper F g y₀ (lienardFlowMap F g t (0, y₀)).1 = (lienardFlowMap F g t (0, y₀)).2) ∧
      (∀ t ∈ Icc t₁ t₂,
        branchLower F g y₀ (lienardFlowMap F g t (0, y₀)).1 = (lienardFlowMap F g t (0, y₀)).2) ∧
      (∀ s ∈ Ico 0 X, F s < branchUpper F g y₀ s ∧ branchLower F g y₀ s < F s) ∧
      (∀ s ∈ Icc 0 X, (∃ t ∈ Icc 0 t₁, lienardFlowMap F g t (0, y₀) = (s, branchUpper F g y₀ s)) ∧
        (∃ t ∈ Icc t₁ t₂, lienardFlowMap F g t (0, y₀) = (s, branchLower F g y₀ s))) := by
  classical
  have h1 : branchUpper F g y₀ = (halfOrbit_branches_exists hsys hy₀).choose.1 := by
    dsimp only [branchUpper]; exact dite_eq_left ⟨hsys, hy₀⟩
  have h2 : branchLower F g y₀ = (halfOrbit_branches_exists hsys hy₀).choose.2 := by
    dsimp only [branchLower]; exact dite_eq_left ⟨hsys, hy₀⟩
  rw [h1, h2]; exact (halfOrbit_branches_exists hsys hy₀).choose_spec

private lemma branch_comparison {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁₂ : y₁ < y₂) :
    lienardHalfReturnMaxX F g y₁ < lienardHalfReturnMaxX F g y₂ ∧
    lienardPoincareReturn F g y₁ < lienardPoincareReturn F g y₂ ∧
    (∀ s ∈ Icc 0 (lienardHalfReturnMaxX F g y₁),
      branchUpper F g y₁ s < branchUpper F g y₂ s ∧
        branchLower F g y₂ s < branchLower F g y₁ s) := by
  have hy₂ := hy₁.trans hy₁₂
  set hs₁ := lienardHalfReturn_spec hsys hy₁; set hs₂ := lienardHalfReturn_spec hsys hy₂
  set t₁₁ := hs₁.choose; set t₁₂ := lienardHalfReturnTime F g y₁
  set t₂₁ := hs₂.choose; set t₂₂ := lienardHalfReturnTime F g y₂
  obtain ⟨ht₁₁, hmax₁, hturn₁, _, _, _, _, _, hx₁_pos, hret₁, _⟩ := hs₁.choose_spec
  obtain ⟨ht₂₁, hmax₂, hturn₂, _, _, _, _, _, hx₂_pos, hret₂, _⟩ := hs₂.choose_spec
  set X₁ := lienardHalfReturnMaxX F g y₁; set X₂ := lienardHalfReturnMaxX F g y₂
  obtain ⟨hη₁P_c, hη₁M_c, hη₁P_eq, hη₁M_eq, hη₁_F, hη₁_pt⟩ := branch_spec hsys hy₁
  obtain ⟨hη₂P_c, hη₂M_c, hη₂P_eq, hη₂M_eq, hη₂_F, hη₂_pt⟩ := branch_spec hsys hy₂
  have hX₁_pos : 0 < X₁ := by dsimp [X₁]; rw [← hmax₁]; exact hx₁_pos t₁₁ ht₁₁
  have hX₂_pos : 0 < X₂ := by dsimp [X₂]; rw [← hmax₂]; exact hx₂_pos t₂₁ ht₂₁
  have hηP_ne : ∀ s ∈ Icc 0 (min X₁ X₂), branchUpper F g y₁ s ≠ branchUpper F g y₂ s :=
    fun s hs heq ↦ by
      obtain ⟨t, ht, hpt⟩ := (hη₁_pt s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).1
      obtain ⟨u, hu, hpu⟩ := (hη₂_pt s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).1
      exact halfOrbit_disjoint hsys hy₁ hy₁₂ t ⟨ht.1, ht.2.trans ht₁₁.2.le⟩
        u ⟨hu.1, hu.2.trans ht₂₁.2.le⟩ (by rw [hpt, hpu, heq])
  have hηP_0 : branchUpper F g y₁ 0 < branchUpper F g y₂ 0 := by
    have ha1 := hη₁P_eq 0 ⟨le_rfl, ht₁₁.1.le⟩; have ha2 := hη₂P_eq 0 ⟨le_rfl, ht₂₁.1.le⟩
    simp only [lienardFlowMap_zero] at ha1 ha2; linarith
  have hηP_lt := continuousOn_lt_of_ne_left (hη₁P_c.mono (Icc_subset_Icc_right (min_le_left _ _)))
    (hη₂P_c.mono (Icc_subset_Icc_right (min_le_right _ _))) hηP_ne hηP_0
  have hX₁₂ : X₁ < X₂ := by
    by_contra hle; have hle' := not_lt.mp hle
    have htop := hηP_lt X₂ ⟨hX₂_pos.le, le_min hle' le_rfl⟩
    have h2 : branchUpper F g y₂ X₂ = F X₂ := by
      rw [show X₂ = (lienardFlowMap F g t₂₁ (0, y₂)).1 from hmax₂.symm,
        hη₂P_eq t₂₁ ⟨ht₂₁.1.le, le_rfl⟩, hturn₂]
    have h1 : F X₂ ≤ branchUpper F g y₁ X₂ := (eq_or_lt_of_le hle').elim
      (fun h ↦ by rw [h, show X₁ = (lienardFlowMap F g t₁₁ (0, y₁)).1 from hmax₁.symm,
        hη₁P_eq t₁₁ ⟨ht₁₁.1.le, le_rfl⟩, hturn₁]) fun h ↦ (hη₁_F X₂ ⟨hX₂_pos.le, h⟩).1.le
    linarith
  have hηM_ne : ∀ s ∈ Icc 0 X₁, branchLower F g y₂ s ≠ branchLower F g y₁ s :=
    fun s hs heq ↦ by
      obtain ⟨t, ht, hpt⟩ := (hη₁_pt s hs).2
      obtain ⟨u, hu, hpu⟩ := (hη₂_pt s ⟨hs.1, hs.2.trans hX₁₂.le⟩).2
      exact halfOrbit_disjoint hsys hy₁ hy₁₂ t ⟨ht₁₁.1.le.trans ht.1, ht.2⟩
        u ⟨ht₂₁.1.le.trans hu.1, hu.2⟩ (by rw [hpt, hpu, heq])
  have hηM_X₁ : branchLower F g y₂ X₁ < branchLower F g y₁ X₁ := by
    rw [show branchLower F g y₁ X₁ = F X₁ by
      rw [show X₁ = (lienardFlowMap F g t₁₁ (0, y₁)).1 from hmax₁.symm,
        hη₁M_eq t₁₁ ⟨le_rfl, ht₁₁.2.le⟩, hturn₁]]
    exact (hη₂_F X₁ ⟨hX₁_pos.le, hX₁₂⟩).2
  have hηM_lt := continuousOn_lt_of_ne_right (hη₂M_c.mono (Icc_subset_Icc_right hX₁₂.le))
    hη₁M_c hηM_ne hηM_X₁
  have hP₁₂ : lienardPoincareReturn F g y₁ < lienardPoincareReturn F g y₂ := by
    have hlt := hηM_lt 0 ⟨le_rfl, hX₁_pos.le⟩
    have ha1 := hη₁M_eq t₁₂ ⟨ht₁₁.2.le, le_rfl⟩; have ha2 := hη₂M_eq t₂₂ ⟨ht₂₁.2.le, le_rfl⟩
    rw [hret₁] at ha1; rw [hret₂] at ha2; linarith
  exact ⟨hX₁₂, hP₁₂, fun s hs ↦ ⟨hηP_lt s ⟨hs.1, hs.2.trans (le_min le_rfl hX₁₂.le)⟩, hηM_lt s hs⟩⟩

/-- Strict monotonicity of `lienardPoincareReturn` on $(0, \infty)$. -/
theorem strictMonoOn_lienardPoincareReturn {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) :
    StrictMonoOn (lienardPoincareReturn F g) (Set.Ioi 0) := fun _ hy₁ _ _ hy₁₂ ↦
  (branch_comparison hsys hy₁ hy₁₂).2.1

/-- Strict monotonicity of `lienardHalfReturnMaxX` on $(0, \infty)$. -/
theorem strictMonoOn_lienardHalfReturnMaxX {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) :
    StrictMonoOn (lienardHalfReturnMaxX F g) (Set.Ioi 0) := fun _ hy₁ _ _ hy₁₂ ↦
  (branch_comparison hsys hy₁ hy₁₂).1

private lemma integral_energy_change_x {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {y₀ u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {η : ℝ → ℝ} (hη_c : ContinuousOn η (Icc 0 (max ((lienardFlowMap F g u (0, y₀)).1)
      ((lienardFlowMap F g v (0, y₀)).1))))
    (himg : (fun t ↦ (lienardFlowMap F g t (0, y₀)).1) '' Icc u v ⊆
      Icc 0 (max ((lienardFlowMap F g u (0, y₀)).1) ((lienardFlowMap F g v (0, y₀)).1)))
    (hη_eq : ∀ t ∈ Icc u v,
      η (lienardFlowMap F g t (0, y₀)).1 = (lienardFlowMap F g t (0, y₀)).2)
    (hη_ne : ∀ s ∈ Icc 0 (max ((lienardFlowMap F g u (0, y₀)).1)
      ((lienardFlowMap F g v (0, y₀)).1)), η s - F s ≠ 0) :
    ∫ t in u..v, -g (lienardFlowMap F g t (0, y₀)).1 * F (lienardFlowMap F g t (0, y₀)).1 =
      ∫ s in (lienardFlowMap F g u (0, y₀)).1..(lienardFlowMap F g v (0, y₀)).1,
        (-g s * F s) / (η s - F s) := by
  let x := fun t ↦ (lienardFlowMap F g t (0, y₀)).1
  let y := fun t ↦ (lienardFlowMap F g t (0, y₀)).2
  have hx_c := continuousOn_lienardFlowMap_fst hsys (0, y₀)
  have hy_c := continuousOn_lienardFlowMap_snd hsys (0, y₀)
  have hcomp := intervalIntegral.integral_comp_mul_deriv'' (a := u) (b := v)
    (f := x) (f' := fun t ↦ y t - F (x t)) (g := fun s ↦ (-g s * F s) / (η s - F s))
    (hx_c.mono fun _ ht ↦ hu.trans (uIcc_of_le huv ▸ ht).1)
    (fun t ht ↦ (hasDerivAt_lienardFlowMap_fst hsys (0, y₀)
      (hu.trans_lt (by rw [min_eq_left huv] at ht; exact ht.1))).hasDerivWithinAt)
    ((hy_c.sub (hsys.contDiff_F.continuous.comp_continuousOn hx_c)).mono
      fun _ ht ↦ hu.trans (uIcc_of_le huv ▸ ht).1)
    ((((hsys.contDiff_g.continuous.neg.mul hsys.contDiff_F.continuous).continuousOn).div
      (hη_c.sub hsys.contDiff_F.continuous.continuousOn) hη_ne).mono
      (by rw [uIcc_of_le huv]; exact himg))
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans hcomp
  rw [uIcc_of_le huv] at ht; have hne := hη_ne (x t) (himg ⟨t, ht, rfl⟩)
  dsimp only [x, y, Function.comp_def] at hne ⊢; rw [hη_eq t ht] at hne ⊢; field_simp [hne]

private lemma energy_change_formula {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {a y₀ : ℝ} (ha : 0 < a) (hy₀ : 0 < y₀) (hmax : a < lienardHalfReturnMaxX F g y₀) :
    ∃ (t_up t_down : ℝ) (ξ : ℝ → ℝ),
      t_up ∈ Ioo 0 (lienardHalfReturn_spec hsys hy₀).choose ∧
      t_down ∈ Ioo (lienardHalfReturn_spec hsys hy₀).choose (lienardHalfReturnTime F g y₀) ∧
      lienardFlowMap F g t_up (0, y₀) = (a, branchUpper F g y₀ a) ∧
      lienardFlowMap F g t_down (0, y₀) = (a, branchLower F g y₀ a) ∧
      branchLower F g y₀ a < branchUpper F g y₀ a ∧
      ContinuousOn ξ (Icc (branchLower F g y₀ a) (branchUpper F g y₀ a)) ∧
      (∀ u ∈ Icc (branchLower F g y₀ a) (branchUpper F g y₀ a),
        ∃ t ∈ Icc t_up t_down, lienardFlowMap F g t (0, y₀) = (ξ u, u)) ∧
      ξ (branchUpper F g y₀ a) = a ∧
      (∀ u ∈ Icc (branchLower F g y₀ a) (branchUpper F g y₀ a), a ≤ ξ u) ∧
      (∀ u ∈ Ioo (branchLower F g y₀ a) (branchUpper F g y₀ a), a < ξ u) ∧
      (lienardPoincareReturn F g y₀ ^ 2 - y₀ ^ 2) / 2 =
        (∫ s in (0 : ℝ)..a, (-g s * F s) / (branchUpper F g y₀ s - F s)) +
          (∫ s in (0 : ℝ)..a, (-g s * F s) / (F s - branchLower F g y₀ s)) -
          ∫ u in (branchLower F g y₀ a)..(branchUpper F g y₀ a), F (ξ u) := by
  set hs := lienardHalfReturn_spec hsys hy₀
  set t₁ := hs.choose; set t₂ := lienardHalfReturnTime F g y₀
  obtain ⟨ht₁, hmax_eq, _, hx_mono, hx_anti, hy_anti, _, _, _, hret, _⟩ := hs.choose_spec
  obtain ⟨hηP_c, hηM_c, hηP_eq, hηM_eq, hη_F, _⟩ := branch_spec hsys hy₀
  let x := fun t ↦ (lienardFlowMap F g t (0, y₀)).1
  let y := fun t ↦ (lienardFlowMap F g t (0, y₀)).2
  have hx₀ : x 0 = 0 := by simp [x]
  have hxt₂ : x t₂ = 0 := by dsimp [x]; rw [hret]
  have hx_c := continuousOn_lienardFlowMap_fst hsys (0, y₀)
  have hy_c := continuousOn_lienardFlowMap_snd hsys (0, y₀)
  obtain ⟨t_up, ht_up_mem, ht_up_eq⟩ := intermediate_value_Icc ht₁.1.le
    (hx_c.mono fun _ (ht : _ ∈ Icc 0 t₁) ↦ ht.1) ⟨hx₀ ▸ ha.le, (hmax_eq ▸ hmax).le⟩
  have ht_up_oo : t_up ∈ Ioo 0 t₁ := ⟨lt_of_le_of_ne ht_up_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne ht_up_mem.2 (by rintro rfl; linarith [hmax_eq])⟩
  obtain ⟨t_down, ht_down_mem, ht_down_eq⟩ := intermediate_value_Icc' ht₁.2.le
    (hx_c.mono fun _ (ht : _ ∈ Icc t₁ t₂) ↦ ht₁.1.le.trans ht.1)
    ⟨hxt₂ ▸ ha.le, (hmax_eq ▸ hmax).le⟩
  have ht_down_oo : t_down ∈ Ioo t₁ t₂ :=
    ⟨lt_of_le_of_ne ht_down_mem.1 (by rintro rfl; linarith [hmax_eq]),
     lt_of_le_of_ne ht_down_mem.2 (by rintro rfl; linarith)⟩
  dsimp only at ht_up_eq ht_down_eq
  have hup_p : lienardFlowMap F g t_up (0, y₀) = (a, branchUpper F g y₀ a) :=
    Prod.ext ht_up_eq (by rw [← hηP_eq t_up ht_up_mem, ht_up_eq])
  have hdown_p : lienardFlowMap F g t_down (0, y₀) = (a, branchLower F g y₀ a) :=
    Prod.ext ht_down_eq (by rw [← hηM_eq t_down ht_down_mem, ht_down_eq])
  have hy_up_down : branchLower F g y₀ a < branchUpper F g y₀ a := by
    have hlt := hy_anti ⟨ht_up_mem.1, ht_up_mem.2.trans ht₁.2.le⟩
      ⟨ht₁.1.le.trans ht_down_mem.1, ht_down_mem.2⟩ (ht_up_oo.2.trans ht_down_oo.1)
    dsimp only at hlt; rwa [congrArg Prod.snd hup_p, congrArg Prod.snd hdown_p] at hlt
  have htd_le : t_up ≤ t_down := (ht_up_oo.2.trans ht_down_oo.1).le
  have hy_anti_sub : StrictAntiOn y (Icc t_up t_down) := hy_anti.mono
    fun _ (ht : _ ∈ Icc t_up t_down) ↦ ⟨ht_up_mem.1.trans ht.1, ht.2.trans ht_down_mem.2⟩
  obtain ⟨τy, hτy_c, hτy_r, hτy_l⟩ := exists_inv_of_strictAntiOn htd_le
    (hy_c.mono fun _ (ht : _ ∈ Icc t_up t_down) ↦ ht_up_mem.1.trans ht.1) hy_anti_sub
  rw [show (lienardFlowMap F g t_down (0, y₀)).2 = branchLower F g y₀ a from
      congrArg Prod.snd hdown_p,
    show (lienardFlowMap F g t_up (0, y₀)).2 = branchUpper F g y₀ a from
      congrArg Prod.snd hup_p] at hτy_c hτy_r
  let ξ := fun u ↦ x (τy u)
  have hξ_c : ContinuousOn ξ (Icc (branchLower F g y₀ a) (branchUpper F g y₀ a)) :=
    (hx_c.mono fun _ (hq : _ ∈ Icc t_up t_down) ↦ ht_up_mem.1.trans hq.1).comp hτy_c
      fun u hu ↦ (hτy_r u hu).1
  have hξ_ge : ∀ u ∈ Icc (branchLower F g y₀ a) (branchUpper F g y₀ a), a ≤ ξ u := fun u hu ↦ by
    obtain ⟨hm, _⟩ := hτy_r u hu
    exact (le_total (τy u) t₁).elim
      (fun h ↦ by
        simpa [ξ, ht_up_eq] using hx_mono.monotoneOn ht_up_mem ⟨ht_up_mem.1.trans hm.1, h⟩ hm.1)
      fun h ↦ by
        simpa [ξ, ht_down_eq] using
          hx_anti.antitoneOn ⟨h, hm.2.trans ht_down_mem.2⟩ ht_down_mem hm.2
  have hξ_gt : ∀ u ∈ Ioo (branchLower F g y₀ a) (branchUpper F g y₀ a), a < ξ u := fun u hu ↦ by
    obtain ⟨hm, heq⟩ := hτy_r u ⟨hu.1.le, hu.2.le⟩
    have htu : t_up < τy u := lt_of_le_of_ne hm.1 fun h0 ↦ by
      rw [← h0] at heq; rw [congrArg Prod.snd hup_p] at heq; linarith [hu.2]
    have htd : τy u < t_down := lt_of_le_of_ne hm.2 fun h0 ↦ by
      rw [h0] at heq; rw [congrArg Prod.snd hdown_p] at heq; linarith [hu.1]
    exact (le_total (τy u) t₁).elim
      (fun h ↦ by simpa [ξ, ht_up_eq] using hx_mono ht_up_mem ⟨ht_up_mem.1.trans hm.1, h⟩ htu)
      fun h ↦ by simpa [ξ, ht_down_eq] using hx_anti ⟨h, hm.2.trans ht_down_mem.2⟩ ht_down_mem htd
  have hx0' : (lienardFlowMap F g 0 (0, y₀)).1 = 0 := by simp
  have hxup' : (lienardFlowMap F g t_up (0, y₀)).1 = a := ht_up_eq
  have hxdown' : (lienardFlowMap F g t_down (0, y₀)).1 = a := ht_down_eq
  have hxt2' : (lienardFlowMap F g t₂ (0, y₀)).1 = 0 := hxt₂
  have hsub1 := integral_energy_change_x hsys le_rfl ht_up_mem.1 (η := branchUpper F g y₀)
    (hηP_c.mono (Icc_subset_Icc_right (by rw [hx0', hxup', max_eq_right ha.le]; exact hmax.le)))
    (by rintro _ ⟨t, ht, rfl⟩; rw [hx0', hxup', max_eq_right ha.le]
        have h1 := hx_mono.monotoneOn ⟨le_rfl, ht₁.1.le⟩ ⟨ht.1, ht.2.trans ht_up_mem.2⟩ ht.1
        have h2 := hx_mono.monotoneOn ⟨ht.1, ht.2.trans ht_up_mem.2⟩ ht_up_mem ht.2
        rw [hx0'] at h1; rw [hxup'] at h2; exact ⟨h1, h2⟩)
    (fun t ht ↦ hηP_eq t ⟨ht.1, ht.2.trans ht_up_mem.2⟩) fun s hs ↦ by
      rw [hx0', hxup', max_eq_right ha.le] at hs
      exact sub_ne_zero.mpr (hη_F s ⟨hs.1, lt_of_le_of_lt hs.2 hmax⟩).1.ne'
  rw [hx0', hxup'] at hsub1
  have hsub3 := integral_energy_change_x hsys (ht₁.1.le.trans ht_down_mem.1) ht_down_mem.2
    (η := branchLower F g y₀)
    (hηM_c.mono (Icc_subset_Icc_right (by rw [hxdown', hxt2', max_eq_left ha.le]; exact hmax.le)))
    (by rintro _ ⟨t, ht, rfl⟩; rw [hxdown', hxt2', max_eq_left ha.le]
        have h1 := hx_anti.antitoneOn ⟨ht_down_mem.1.trans ht.1, ht.2⟩ ⟨ht₁.2.le, le_rfl⟩ ht.2
        have h2 := hx_anti.antitoneOn ht_down_mem ⟨ht_down_mem.1.trans ht.1, ht.2⟩ ht.1
        rw [hxt2'] at h1; rw [hxdown'] at h2; exact ⟨h1, h2⟩)
    (fun t ht ↦ hηM_eq t ⟨ht_down_mem.1.trans ht.1, ht.2⟩) fun s hs ↦ by
      rw [hxdown', hxt2', max_eq_left ha.le] at hs
      exact sub_ne_zero.mpr (hη_F s ⟨hs.1, lt_of_le_of_lt hs.2 hmax⟩).2.ne
  rw [hxdown', hxt2', intervalIntegral.integral_symm 0 a, ← intervalIntegral.integral_neg] at hsub3
  have hsub3' : ∫ t in t_down..t₂, -g (x t) * F (x t) =
      ∫ s in (0 : ℝ)..a, (-g s * F s) / (F s - branchLower F g y₀ s) :=
    hsub3.trans (intervalIntegral.integral_congr fun s _ ↦ by
      rw [show branchLower F g y₀ s - F s =
        -(F s - branchLower F g y₀ s) by ring, div_neg, neg_neg])
  have hsub2 : ∫ t in t_up..t_down, -g (x t) * F (x t) =
      -∫ u in (branchLower F g y₀ a)..(branchUpper F g y₀ a), F (ξ u) := by
    have hy_down : y t_down = branchLower F g y₀ a := congrArg Prod.snd hdown_p
    have hy_up : y t_up = branchUpper F g y₀ a := congrArg Prod.snd hup_p
    have himg : y '' uIcc t_up t_down ⊆ Icc (branchLower F g y₀ a) (branchUpper F g y₀ a) := by
      rintro _ ⟨t, ht, rfl⟩; rw [uIcc_of_le htd_le] at ht
      exact ⟨hy_down ▸ hy_anti_sub.antitoneOn ht ⟨htd_le, le_rfl⟩ ht.2,
        hy_up ▸ hy_anti_sub.antitoneOn ⟨le_rfl, htd_le⟩ ht ht.1⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv'' (a := t_up) (b := t_down)
      (f := y) (f' := fun t ↦ -g (x t)) (g := fun u ↦ F (ξ u))
      (hy_c.mono fun _ (ht : _ ∈ uIcc t_up t_down) ↦ ht_up_mem.1.trans (uIcc_of_le htd_le ▸ ht).1)
      (fun t ht ↦ (hasDerivAt_lienardFlowMap_snd hsys (0, y₀)
        (ht_up_oo.1.trans (by rw [min_eq_left htd_le] at ht; exact ht.1))).hasDerivWithinAt)
      ((hsys.contDiff_g.continuous.comp_continuousOn hx_c).neg.mono
        fun _ (ht : _ ∈ uIcc t_up t_down) ↦ ht_up_mem.1.trans (uIcc_of_le htd_le ▸ ht).1)
      ((hsys.contDiff_F.continuous.comp_continuousOn hξ_c).mono himg)
    change _ = ∫ u in (lienardFlowMap F g t_up (0, y₀)).2..(lienardFlowMap F g t_down (0, y₀)).2,
        F (ξ u) at hcomp
    rw [congrArg Prod.snd hup_p, congrArg Prod.snd hdown_p,
      intervalIntegral.integral_symm (branchLower F g y₀ a) (branchUpper F g y₀ a)] at hcomp
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans hcomp
    rw [uIcc_of_le htd_le] at ht
    change -g (x t) * F (x t) = F (ξ (y t)) * -g (x t)
    have hxy : ξ (y t) = x t := by dsimp only [ξ]; exact congrArg x (hτy_l t ht)
    rw [hxy]; ring
  have hE1 := energy_sub_eq_integral_lienardFlowMap hsys (0, y₀) le_rfl ht_up_mem.1
  rw [lienardFlowMap_zero] at hE1
  have hE2 := energy_sub_eq_integral_lienardFlowMap hsys (0, y₀) ht_up_mem.1 htd_le
  have hE3 := energy_sub_eq_integral_lienardFlowMap hsys (0, y₀) (ht_up_mem.1.trans htd_le)
    ht_down_mem.2
  have hE_tot : lienardFilippovEnergy g (lienardFlowMap F g t₂ (0, y₀)) -
      lienardFilippovEnergy g (0, y₀) = (lienardPoincareReturn F g y₀ ^ 2 - y₀ ^ 2) / 2 := by
    rw [hret, lienardFilippovEnergy_apply, lienardFilippovEnergy_apply]
    simp only [intervalIntegral.integral_same, zero_add, neg_sq]; ring
  refine ⟨t_up, t_down, ξ, ht_up_oo, ht_down_oo, hup_p, hdown_p, hy_up_down, hξ_c,
    fun u hu ↦ ⟨τy u, (hτy_r u hu).1, Prod.ext rfl (hτy_r u hu).2⟩, ?_, hξ_ge, hξ_gt, ?_⟩
  · have h1 := hτy_l t_up ⟨le_rfl, htd_le⟩; rw [congrArg Prod.snd hup_p] at h1
    dsimp only [ξ]; rw [h1]; exact ht_up_eq
  · rw [← hE_tot]; linarith [hE1, hE2, hE3, hsub1, hsub2, hsub3']

private lemma integral_gf_div_lt {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {a : ℝ} (ha : 0 < a) (hneg : ∀ x ∈ Ioo 0 a, F x < 0) (hFa : F a = 0)
    {d₁ d₂ : ℝ → ℝ} (hd₁_c : ContinuousOn d₁ (Icc 0 a)) (hd₂_c : ContinuousOn d₂ (Icc 0 a))
    (hd₁_pos : ∀ s ∈ Icc 0 a, 0 < d₁ s) (hd_lt : ∀ s ∈ Icc 0 a, d₁ s < d₂ s) :
    (∫ s in (0 : ℝ)..a, (-g s * F s) / d₂ s) < ∫ s in (0 : ℝ)..a, (-g s * F s) / d₁ s := by
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ha
    (((hsys.contDiff_g.continuous.neg.mul hsys.contDiff_F.continuous).continuousOn).div
      hd₂_c fun s hs ↦ (hd₁_pos s hs |>.trans (hd_lt s hs)).ne')
    (((hsys.contDiff_g.continuous.neg.mul hsys.contDiff_F.continuous).continuousOn).div
      hd₁_c fun s hs ↦ (hd₁_pos s hs).ne')
    (fun s (hs : s ∈ Ioc 0 a) ↦ div_le_div_of_nonneg_left
      (neg_g_mul_F_nonneg_of_Icc hsys hneg hFa ⟨hs.1.le, hs.2⟩)
      (hd₁_pos s ⟨hs.1.le, hs.2⟩) (hd_lt s ⟨hs.1.le, hs.2⟩).le)
    ⟨a / 2, ⟨by linarith, by linarith⟩, div_lt_div_of_pos_left
      (by nlinarith [hsys.g_pos _ (half_pos ha), hneg _ ⟨half_pos ha, half_lt_self ha⟩])
      (hd₁_pos (a / 2) ⟨by linarith, by linarith⟩) (hd_lt (a / 2) ⟨by linarith, by linarith⟩)⟩

/-- Liénard–Filippov energy-decrement monotonicity: once $x_{\max}(y_1) > a$, the energy gain
$P(y)^2 - y^2$ is strictly decreasing in $y$. -/
theorem lienardPoincareReturn_energyDecrement_strictAnti {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) {a y₁ y₂ : ℝ} (ha : 0 < a) (hFa : F a = 0)
    (hy₁ : 0 < y₁) (hmax : a < lienardHalfReturnMaxX F g y₁) (hy₁₂ : y₁ < y₂) :
    lienardPoincareReturn F g y₂ ^ 2 - y₂ ^ 2 < lienardPoincareReturn F g y₁ ^ 2 - y₁ ^ 2 := by
  obtain ⟨a', ha', hneg', hpos', hmono'⟩ := hsys.exists_damping_zero
  obtain rfl := hsys.dampingZero_eq_of_spec ha hFa ha' hneg' hpos'
  have hy₂ := hy₁.trans hy₁₂; obtain ⟨hX₁₂, _, hη_cmp⟩ := branch_comparison hsys hy₁ hy₁₂
  have hmax₂ : a < lienardHalfReturnMaxX F g y₂ := hmax.trans hX₁₂
  obtain ⟨hη₁P_c, hη₁M_c, _, _, hη₁_F, _⟩ := branch_spec hsys hy₁
  obtain ⟨hη₂P_c, hη₂M_c, _, _, hη₂_F, _⟩ := branch_spec hsys hy₂
  obtain ⟨t₁_u, t₁_d, ξ₁, ht₁_u, ht₁_d, _, _, hη₁_ord, hξ₁_c, hξ₁_pt, hξ₁_top, hξ₁_ge, _,
    hform₁⟩ := energy_change_formula hsys ha hy₁ hmax
  obtain ⟨t₂_u, t₂_d, ξ₂, ht₂_u, ht₂_d, _, _, _, hξ₂_c, hξ₂_pt, _, hξ₂_ge, hξ₂_gt,
    hform₂⟩ := energy_change_formula hsys ha hy₂ hmax₂
  have hcmp_a := hη_cmp a ⟨ha.le, hmax.le⟩
  have hI₁ := integral_gf_div_lt hsys ha hneg' hFa
    (d₁ := fun s ↦ branchUpper F g y₁ s - F s) (d₂ := fun s ↦ branchUpper F g y₂ s - F s)
    ((hη₁P_c.mono (Icc_subset_Icc_right hmax.le)).sub hsys.contDiff_F.continuous.continuousOn)
    ((hη₂P_c.mono (Icc_subset_Icc_right hmax₂.le)).sub hsys.contDiff_F.continuous.continuousOn)
    (fun s hs ↦ sub_pos.mpr (hη₁_F s ⟨hs.1, lt_of_le_of_lt hs.2 hmax⟩).1)
    (fun s hs ↦ sub_lt_sub_right (hη_cmp s ⟨hs.1, le_trans hs.2 hmax.le⟩).1 (F s))
  have hI₃ := integral_gf_div_lt hsys ha hneg' hFa
    (d₁ := fun s ↦ F s - branchLower F g y₁ s) (d₂ := fun s ↦ F s - branchLower F g y₂ s)
    (hsys.contDiff_F.continuous.continuousOn.sub (hη₁M_c.mono (Icc_subset_Icc_right hmax.le)))
    (hsys.contDiff_F.continuous.continuousOn.sub (hη₂M_c.mono (Icc_subset_Icc_right hmax₂.le)))
    (fun s hs ↦ sub_pos.mpr (hη₁_F s ⟨hs.1, lt_of_le_of_lt hs.2 hmax⟩).2)
    (fun s hs ↦ sub_lt_sub_left (hη_cmp s ⟨hs.1, le_trans hs.2 hmax.le⟩).2 (F s))
  have hξ_ne : ∀ u ∈ Icc (branchLower F g y₁ a) (branchUpper F g y₁ a), ξ₁ u ≠ ξ₂ u :=
    fun u hu heq ↦ by
      obtain ⟨t, ht, hpt⟩ := hξ₁_pt u hu
      obtain ⟨s, hs, hps⟩ := hξ₂_pt u ⟨hcmp_a.2.le.trans hu.1, hu.2.trans hcmp_a.1.le⟩
      exact halfOrbit_disjoint hsys hy₁ hy₁₂ t ⟨ht₁_u.1.le.trans ht.1, ht.2.trans ht₁_d.2.le⟩ s
        ⟨ht₂_u.1.le.trans hs.1, hs.2.trans ht₂_d.2.le⟩ (by rw [hpt, hps, heq])
  have hξ_top : ξ₁ (branchUpper F g y₁ a) < ξ₂ (branchUpper F g y₁ a) := by
    rw [hξ₁_top]; exact hξ₂_gt _ ⟨hcmp_a.2.trans hη₁_ord, hcmp_a.1⟩
  have hξ_lt := continuousOn_lt_of_ne_right hξ₁_c
    (hξ₂_c.mono (Icc_subset_Icc hcmp_a.2.le hcmp_a.1.le)) hξ_ne hξ_top
  have hF_mono_ici : MonotoneOn F (Ici a) := fun x hx y hy hxy ↦
    (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ ((eq_or_lt_of_le hy).elim (fun h' ↦ h' ▸ le_rfl)
      fun h' ↦ hFa ▸ (hpos' y h').le)) fun h ↦ hmono' h (h.trans_le hxy) hxy
  have hFξ₂_c : ContinuousOn (fun u ↦ F (ξ₂ u))
      (Icc (branchLower F g y₂ a) (branchUpper F g y₂ a)) :=
    hsys.contDiff_F.continuous.continuousOn.comp hξ₂_c (mapsTo_image _ _)
  have hFξ₂_nn : ∀ u ∈ Icc (branchLower F g y₂ a) (branchUpper F g y₂ a), 0 ≤ F (ξ₂ u) :=
    fun u hu ↦ (eq_or_lt_of_le (hξ₂_ge u hu)).elim (fun h ↦ h ▸ hFa.ge) fun h ↦ (hpos' _ h).le
  have hI₂_mid : (∫ u in (branchLower F g y₁ a)..(branchUpper F g y₁ a), F (ξ₁ u)) ≤
      ∫ u in (branchLower F g y₁ a)..(branchUpper F g y₁ a), F (ξ₂ u) :=
    intervalIntegral.integral_mono_on hη₁_ord.le
      ((hsys.contDiff_F.continuous.comp_continuousOn hξ₁_c).intervalIntegrable_of_Icc hη₁_ord.le)
      ((hFξ₂_c.mono (Icc_subset_Icc hcmp_a.2.le hcmp_a.1.le)).intervalIntegrable_of_Icc
        hη₁_ord.le)
      fun u hu ↦ hF_mono_ici (hξ₁_ge u hu)
        (hξ₂_ge u ⟨hcmp_a.2.le.trans hu.1, hu.2.trans hcmp_a.1.le⟩) (hξ_lt u hu).le
  have hI₂_lo : 0 ≤ ∫ u in (branchLower F g y₂ a)..(branchLower F g y₁ a), F (ξ₂ u) :=
    intervalIntegral.integral_nonneg hcmp_a.2.le fun u hu ↦
      hFξ₂_nn u ⟨hu.1, hu.2.trans (hη₁_ord.le.trans hcmp_a.1.le)⟩
  have hI₂_hi : 0 < ∫ u in (branchUpper F g y₁ a)..(branchUpper F g y₂ a), F (ξ₂ u) :=
    intervalIntegral.integral_pos hcmp_a.1
      (hFξ₂_c.mono (Icc_subset_Icc (hcmp_a.2.le.trans hη₁_ord.le) le_rfl))
      (fun u hu ↦ hFξ₂_nn u ⟨hcmp_a.2.le.trans (hη₁_ord.le.trans hu.1.le), hu.2⟩)
      ⟨(branchUpper F g y₁ a + branchUpper F g y₂ a) / 2, ⟨by linarith, by linarith⟩,
        hpos' _ (hξ₂_gt _ ⟨by linarith [hcmp_a.2, hη₁_ord], by linarith [hcmp_a.1]⟩)⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hFξ₂_c.mono (Icc_subset_Icc_right (hη₁_ord.le.trans hcmp_a.1.le))).intervalIntegrable_of_Icc
      (μ := volume) hcmp_a.2.le)
    ((hFξ₂_c.mono (Icc_subset_Icc hcmp_a.2.le hcmp_a.1.le)).intervalIntegrable_of_Icc
      (μ := volume) hη₁_ord.le)
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    ((hFξ₂_c.mono (Icc_subset_Icc_right hcmp_a.1.le)).intervalIntegrable_of_Icc
      (μ := volume) (hcmp_a.2.le.trans hη₁_ord.le))
    ((hFξ₂_c.mono (Icc_subset_Icc_left (hcmp_a.2.le.trans hη₁_ord.le))).intervalIntegrable_of_Icc
      (μ := volume) hcmp_a.1.le)
  linarith [hform₁, hform₂, hI₁, hI₃, hI₂_mid, hI₂_lo, hI₂_hi, hsplit, hsplit₂]

private lemma maxX_gt_of_energy_gt {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {a y₀ M_F : ℝ} (hneg : ∀ x ∈ Ioo 0 a, F x < 0) (hFa : F a = 0)
    (hMF : ∀ s ∈ Icc 0 a, |F s| ≤ M_F) (hy₀ : 0 < y₀)
    (hE_gt : (∫ s in (0 : ℝ)..a, g s) + M_F ^ 2 / 2 < y₀ ^ 2 / 2) :
    a < lienardHalfReturnMaxX F g y₀ := by
  by_contra hle; have hle' := not_lt.mp hle
  obtain ⟨t₁, ht₁, hmax, ht₁_eq, hx_mono, _, _, _, _, hx_pos, _, _⟩ :=
    lienardHalfReturn_spec hsys hy₀
  let x := fun t ↦ (lienardFlowMap F g t (0, y₀)).1
  have hX_mem : x t₁ ∈ Icc 0 a := ⟨(hx_pos t₁ ht₁).le, hmax.trans_le hle'⟩
  have hE_sub := energy_sub_eq_integral_lienardFlowMap hsys (0, y₀) le_rfl ht₁.1.le
  rw [lienardFlowMap_zero] at hE_sub
  have hE_inc : 0 ≤ lienardFilippovEnergy g (lienardFlowMap F g t₁ (0, y₀)) -
      lienardFilippovEnergy g (0, y₀) := by
    rw [← hE_sub]
    refine intervalIntegral.integral_nonneg ht₁.1.le fun t ht ↦
      neg_g_mul_F_nonneg_of_Icc hsys hneg hFa
      ⟨(eq_or_lt_of_le ht.1).elim (fun h ↦ by simp [← h])
          fun hp ↦ (hx_pos t ⟨hp, lt_of_le_of_lt ht.2 ht₁.2⟩).le,
       le_trans (hx_mono.monotoneOn ht ⟨ht₁.1.le, le_rfl⟩ ht.2) hX_mem.2⟩
  have hG_le : (∫ s in (0 : ℝ)..x t₁, g s) ≤ ∫ s in (0 : ℝ)..a, g s := by
    have hdiff := intervalIntegral.integral_add_adjacent_intervals
      (hsys.contDiff_g.continuous.intervalIntegrable (μ := volume) 0 (x t₁))
      (hsys.contDiff_g.continuous.intervalIntegrable (μ := volume) (x t₁) a)
    have hnn : 0 ≤ ∫ s in (x t₁)..a, g s := intervalIntegral.integral_nonneg hX_mem.2 fun s hs ↦
      (eq_or_lt_of_le (hX_mem.1.trans hs.1)).elim (fun h ↦ by rw [← h, hsys.g_zero])
        fun h ↦ (hsys.g_pos s h).le
    linarith
  have hF_sq : F (x t₁) ^ 2 ≤ M_F ^ 2 :=
    sq_abs (F (x t₁)) ▸ pow_le_pow_left₀ (abs_nonneg _) (hMF (x t₁) hX_mem) 2
  rw [lienardFilippovEnergy_apply, lienardFilippovEnergy_apply, ht₁_eq] at hE_inc
  simp only [intervalIntegral.integral_same, zero_add] at hE_inc; linarith

private lemma large_Y_lyapunov_box {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {a y₀ M_g1 H_t t_up : ℝ} (hF_mono_ici : MonotoneOn F (Ici a))
    (hmax_g : ∀ s ∈ Icc a (a + 1), g s ≤ M_g1) (hMg1_pos : 0 < M_g1)
    (hy₀ : 0 < y₀) (hmax : a < lienardHalfReturnMaxX F g y₀)
    (ht_up_oo : t_up ∈ Ioo 0 (lienardHalfReturn_spec hsys hy₀).choose)
    (hup_eq : lienardFlowMap F g t_up (0, y₀) = (a, branchUpper F g y₀ a))
    (hK_diff : M_g1 + (H_t - F (a + 1)) ^ 2 / 2 < (branchUpper F g y₀ a - F (a + 1)) ^ 2 / 2)
    (hH_gt : F (a + 1) < H_t) (hη_ge_F : F (a + 1) ≤ branchUpper F g y₀ a) :
    ∃ t_a1 ∈ Ioo t_up (lienardHalfReturn_spec hsys hy₀).choose,
      (lienardFlowMap F g t_a1 (0, y₀)).1 = a + 1 ∧
      H_t < (lienardFlowMap F g t_a1 (0, y₀)).2 ∧
      (lienardFlowMap F g t_a1 (0, y₀)).2 < branchUpper F g y₀ a := by
  set hs := lienardHalfReturn_spec hsys hy₀; set t₁ := hs.choose
  obtain ⟨ht₁, hmax_eq, hturn_eq, hx_mono, _, hy_anti, _, _, _, _, _⟩ := hs.choose_spec
  let x := fun t ↦ (lienardFlowMap F g t (0, y₀)).1
  let y := fun t ↦ (lienardFlowMap F g t (0, y₀)).2
  have hLyap : ∀ t ∈ Icc t_up t₁, (∀ s ∈ Icc t_up t, x s ≤ a + 1 ∧ F (a + 1) ≤ y s) →
      (branchUpper F g y₀ a - F (a + 1)) ^ 2 / 2 + M_g1 * a ≤
        (y t - F (a + 1)) ^ 2 / 2 + M_g1 * x t := fun t ht hbox ↦ by
    let Lf := fun s ↦ (y s - F (a + 1)) ^ 2 / 2 + M_g1 * x s
    have hmono_L : MonotoneOn Lf (Icc t_up t) := monotoneOn_of_deriv_nonneg (convex_Icc t_up t)
      ((((continuousOn_lienardFlowMap_snd hsys (0, y₀)).sub continuousOn_const).pow 2).div_const
        2 |>.add (continuousOn_const.mul (continuousOn_lienardFlowMap_fst hsys (0, y₀))) |>.mono
        fun s hs' ↦ ht_up_oo.1.le.trans hs'.1)
      (fun s hs' ↦ by
        rw [interior_Icc] at hs'
        exact (((((hasDerivAt_lienardFlowMap_snd hsys (0, y₀)
          (ht_up_oo.1.trans hs'.1)).sub_const _).pow 2).div_const 2).add
          ((hasDerivAt_lienardFlowMap_fst hsys (0, y₀)
          (ht_up_oo.1.trans hs'.1)).const_mul M_g1)).differentiableAt.differentiableWithinAt)
      fun s hs' ↦ by
        rw [interior_Icc] at hs'
        have hd := ((((hasDerivAt_lienardFlowMap_snd hsys (0, y₀)
          (ht_up_oo.1.trans hs'.1)).sub_const (F (a + 1))).pow 2).div_const 2).fun_add
          ((hasDerivAt_lienardFlowMap_fst hsys (0, y₀) (ht_up_oo.1.trans hs'.1)).const_mul M_g1)
        have hd' : HasDerivAt Lf _ s := hd
        have hx_ge_a : a ≤ x s := by
          have h1 := hx_mono.monotoneOn ⟨ht_up_oo.1.le, ht_up_oo.2.le⟩
            ⟨ht_up_oo.1.le.trans hs'.1.le, hs'.2.le.trans ht.2⟩ hs'.1.le
          rwa [show (lienardFlowMap F g t_up (0, y₀)).1 = a from congrArg Prod.fst hup_eq] at h1
        have hcalc : deriv Lf s =
            (y s - F (a + 1)) * (M_g1 - g (x s)) + M_g1 * (F (a + 1) - F (x s)) := by
          rw [hd'.deriv]; dsimp only [x, y]; norm_num; ring
        rw [hcalc]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hbox s ⟨hs'.1.le, hs'.2.le⟩).2)
          (sub_nonneg.mpr (hmax_g (x s) ⟨hx_ge_a, (hbox s ⟨hs'.1.le, hs'.2.le⟩).1⟩)))
          (mul_nonneg hMg1_pos.le (sub_nonneg.mpr
            (hF_mono_ici hx_ge_a (mem_Ici.mpr (by linarith)) (hbox s ⟨hs'.1.le, hs'.2.le⟩).1)))
    have hle_L := hmono_L ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp [Lf] at hle_L
    rwa [show x t_up = a from congrArg Prod.fst hup_eq,
      show y t_up = branchUpper F g y₀ a from congrArg Prod.snd hup_eq] at hle_L
  have hbox_gt : ∀ t_e ∈ Icc t_up t₁, (∀ s ∈ Icc t_up t_e, x s ≤ a + 1) → H_t < y t_e := by
    intro t_e ht_e hx_le1; by_contra hle; have hle' := not_lt.mp hle
    have hy_ge : F (a + 1) ≤ y t_e := by
      by_contra hlt_F
      obtain ⟨t_s, ht_s_mem, ht_s_eq⟩ := intermediate_value_Icc' ht_e.1
        ((continuousOn_lienardFlowMap_snd hsys (0, y₀)).mono
          fun _ (hs' : _ ∈ Icc t_up t_e) ↦ ht_up_oo.1.le.trans hs'.1)
        ⟨(not_le.mp hlt_F).le, (congrArg Prod.snd hup_eq) ▸ hη_ge_F⟩
      dsimp only at ht_s_eq
      have hL := hLyap t_s ⟨ht_s_mem.1, ht_s_mem.2.trans ht_e.2⟩ fun s hs' ↦
        ⟨hx_le1 s ⟨hs'.1, hs'.2.trans ht_s_mem.2⟩, ht_s_eq ▸ hy_anti.antitoneOn
          ⟨ht_up_oo.1.le.trans hs'.1, hs'.2.trans (ht_s_mem.2.trans (ht_e.2.trans ht₁.2.le))⟩
          ⟨ht_up_oo.1.le.trans ht_s_mem.1, ht_s_mem.2.trans (ht_e.2.trans ht₁.2.le)⟩ hs'.2⟩
      dsimp only [y] at hL; rw [ht_s_eq, sub_self, zero_pow two_ne_zero, zero_div, zero_add] at hL
      have hMx := mul_le_mul_of_nonneg_left (hx_le1 t_s ht_s_mem) hMg1_pos.le
      nlinarith [sq_nonneg (H_t - F (a + 1)), hK_diff, hMx]
    have hL := hLyap t_e ht_e fun s hs' ↦ ⟨hx_le1 s hs', hy_ge.trans (hy_anti.antitoneOn
      ⟨ht_up_oo.1.le.trans hs'.1, hs'.2.trans (ht_e.2.trans ht₁.2.le)⟩
      ⟨ht_up_oo.1.le.trans ht_e.1, ht_e.2.trans ht₁.2.le⟩ hs'.2)⟩
    have hMx := mul_le_mul_of_nonneg_left (hx_le1 t_e ⟨ht_e.1, le_rfl⟩) hMg1_pos.le
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hy_ge) (sub_le_sub_right hle' _) 2
    linarith
  have hX_gt1 : a + 1 < lienardHalfReturnMaxX F g y₀ := by
    by_contra hle; have hle' := not_lt.mp hle
    have hx_le1 : ∀ s ∈ Icc t_up t₁, x s ≤ a + 1 := fun s hs' ↦
      (hx_mono.monotoneOn ⟨ht_up_oo.1.le.trans hs'.1, hs'.2⟩
        ⟨ht_up_oo.1.le.trans ht_up_oo.2.le, le_rfl⟩ hs'.2).trans (hmax_eq.trans_le hle')
    have hgt := hbox_gt t₁ ⟨ht_up_oo.2.le, le_rfl⟩ hx_le1
    have hxt₁_le := hx_le1 t₁ ⟨ht_up_oo.2.le, le_rfl⟩
    have hxt₁_ge : a ≤ x t₁ := (hmax_eq ▸ hmax).le
    rw [show y t₁ = F (x t₁) from hturn_eq] at hgt
    linarith [hF_mono_ici hxt₁_ge (mem_Ici.mpr (by linarith)) hxt₁_le]
  obtain ⟨t_a1, ht_a1_mem, ht_a1_eq⟩ := intermediate_value_Icc ht_up_oo.2.le
    ((continuousOn_lienardFlowMap_fst hsys (0, y₀)).mono
      fun _ (hs' : _ ∈ Icc t_up t₁) ↦ ht_up_oo.1.le.trans hs'.1)
    ⟨(congrArg Prod.fst hup_eq) ▸ by linarith, (hmax_eq ▸ hX_gt1).le⟩
  have ht_a1_oo : t_a1 ∈ Ioo t_up t₁ :=
    ⟨lt_of_le_of_ne ht_a1_mem.1 fun h0 ↦ by
      subst h0; exact absurd ((congrArg Prod.fst hup_eq).symm.trans ht_a1_eq) (by norm_num),
     lt_of_le_of_ne ht_a1_mem.2 fun h0 ↦ by
      subst h0; dsimp only at ht_a1_eq; rw [hmax_eq] at ht_a1_eq
      exact absurd ht_a1_eq hX_gt1.ne'⟩
  have hy_a1_gt : H_t < y t_a1 := hbox_gt t_a1 ht_a1_mem fun s hs' ↦
    (hx_mono.monotoneOn ⟨ht_up_oo.1.le.trans hs'.1, hs'.2.trans ht_a1_mem.2⟩
      ⟨ht_up_oo.1.le.trans ht_a1_mem.1, ht_a1_mem.2⟩ hs'.2).trans_eq ht_a1_eq
  have hYa1_lt : y t_a1 < branchUpper F g y₀ a := by
    dsimp only [y]; simpa [congrArg Prod.snd hup_eq] using
      hy_anti ⟨ht_up_oo.1.le, ht_up_oo.2.le.trans ht₁.2.le⟩
        ⟨ht_up_oo.1.le.trans ht_a1_mem.1, ht_a1_mem.2.trans ht₁.2.le⟩ ht_a1_oo.1
  exact ⟨t_a1, ht_a1_oo, ht_a1_eq, hy_a1_gt, hYa1_lt⟩

private lemma large_Y_xi_integral_ge {F g : ℝ → ℝ} (hsys : IsLienardLimitCycleSystem F g)
    {a Y H_t C₁ t_up t_down t_a1 : ℝ} {ξ : ℝ → ℝ}
    (ha : 0 < a) (hFa : F a = 0) (hpos : ∀ x > a, 0 < F x)
    (hF_mono_ici : MonotoneOn F (Ici a)) (hY_pos : 0 < Y)
    (hmaxY : a < lienardHalfReturnMaxX F g Y)
    (hη_F : ∀ s ∈ Ico 0 (lienardHalfReturnMaxX F g Y),
      F s < branchUpper F g Y s ∧ branchLower F g Y s < F s)
    (ht_up_oo : t_up ∈ Ioo 0 (lienardHalfReturn_spec hsys hY_pos).choose)
    (ht_down_oo : t_down ∈
      Ioo (lienardHalfReturn_spec hsys hY_pos).choose (lienardHalfReturnTime F g Y))
    (hξ_c : ContinuousOn ξ (Icc (branchLower F g Y a) (branchUpper F g Y a)))
    (hξ_pt : ∀ u ∈ Icc (branchLower F g Y a) (branchUpper F g Y a),
      ∃ t ∈ Icc t_up t_down, lienardFlowMap F g t (0, Y) = (ξ u, u))
    (hξ_ge : ∀ u ∈ Icc (branchLower F g Y a) (branchUpper F g Y a), a ≤ ξ u)
    (ht_a1_oo : t_a1 ∈ Ioo t_up (lienardHalfReturn_spec hsys hY_pos).choose)
    (ht_a1_eq : (lienardFlowMap F g t_a1 (0, Y)).1 = a + 1)
    (hy_a1_gt : H_t < (lienardFlowMap F g t_a1 (0, Y)).2)
    (hYa1_lt : (lienardFlowMap F g t_a1 (0, Y)).2 < branchUpper F g Y a)
    (hH_gt : F (a + 1) < H_t) (hH_eq : H_t = (max C₁ 0 + 1) / F (a + 1) + F (a + 1)) :
    C₁ + 1 ≤ ∫ u in (branchLower F g Y a)..(branchUpper F g Y a), F (ξ u) := by
  set hs := lienardHalfReturn_spec hsys hY_pos; set t₁ := hs.choose
  obtain ⟨ht₁, _, _, hx_mono, _, hy_anti, _, h_blw, _, _, _⟩ := hs.choose_spec
  have hFa1 : 0 < F (a + 1) := hpos (a + 1) (by linarith)
  have hηM_a_neg : branchLower F g Y a < 0 := hFa ▸ (hη_F a ⟨ha.le, hmaxY⟩).2
  have hFξ_c : ContinuousOn (fun u ↦ F (ξ u))
      (Icc (branchLower F g Y a) (branchUpper F g Y a)) :=
    hsys.contDiff_F.continuous.continuousOn.comp hξ_c (mapsTo_image _ _)
  have hFξ_nn : ∀ u ∈ Icc (branchLower F g Y a) (branchUpper F g Y a), 0 ≤ F (ξ u) :=
    fun u hu ↦ (eq_or_lt_of_le (hξ_ge u hu)).elim (fun h0 ↦ h0 ▸ hFa.ge) fun hp ↦ (hpos _ hp).le
  have hsub_ge : (H_t - F (a + 1)) * F (a + 1) ≤
      ∫ u in (F (a + 1))..((lienardFlowMap F g t_a1 (0, Y)).2), F (ξ u) := by
    have hconst := intervalIntegral.integral_const (a := F (a + 1))
      (b := (lienardFlowMap F g t_a1 (0, Y)).2) (F (a + 1))
    simp only [smul_eq_mul] at hconst
    have hmono_int : (∫ _ in (F (a + 1))..((lienardFlowMap F g t_a1 (0, Y)).2), F (a + 1)) ≤
        ∫ u in (F (a + 1))..((lienardFlowMap F g t_a1 (0, Y)).2), F (ξ u) := by
      refine intervalIntegral.integral_mono_on (hH_gt.le.trans hy_a1_gt.le) intervalIntegrable_const
        ((hFξ_c.mono (Icc_subset_Icc (hηM_a_neg.le.trans hFa1.le)
          hYa1_lt.le)).intervalIntegrable_of_Icc (hH_gt.le.trans hy_a1_gt.le)) fun u hu ↦ ?_
      have hu_mem : u ∈ Icc (branchLower F g Y a) (branchUpper F g Y a) :=
        ⟨hηM_a_neg.le.trans (hFa1.le.trans hu.1), hu.2.trans hYa1_lt.le⟩
      obtain ⟨t, ht, hpt⟩ := hξ_pt u hu_mem
      have hx_t : (lienardFlowMap F g t (0, Y)).1 = ξ u := congrArg Prod.fst hpt
      have hy_t : (lienardFlowMap F g t (0, Y)).2 = u := congrArg Prod.snd hpt
      have hta1_le : t_a1 ≤ t := by
        by_contra hlt
        have := hy_anti ⟨ht_up_oo.1.le.trans ht.1, ht.2.trans ht_down_oo.2.le⟩
          ⟨ht_up_oo.1.le.trans ht_a1_oo.1.le, ht_a1_oo.2.le.trans ht₁.2.le⟩ (not_le.mp hlt)
        linarith [hu.2]
      have ha1_le : a + 1 ≤ ξ u := by
        rcases le_or_gt t t₁ with htt₁ | htt₁
        · rw [← hx_t, ← ht_a1_eq]
          exact hx_mono.monotoneOn ⟨ht_up_oo.1.le.trans ht_a1_oo.1.le, ht_a1_oo.2.le⟩
            ⟨ht_up_oo.1.le.trans ht.1, htt₁⟩ hta1_le
        · have hbelow := h_blw t ⟨htt₁, ht.2.trans_lt ht_down_oo.2⟩
          by_contra hlt
          have hF_le := hF_mono_ici (hξ_ge u hu_mem) (mem_Ici.mpr (by linarith)) (not_le.mp hlt).le
          rw [hx_t, hy_t] at hbelow; linarith [hu.1, hF_le]
      exact hF_mono_ici (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) ha1_le
    have hmul_le : (H_t - F (a + 1)) * F (a + 1) ≤
        ((lienardFlowMap F g t_a1 (0, Y)).2 - F (a + 1)) * F (a + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hFa1.le
    linarith
  have hb_le : F (a + 1) ≤ branchUpper F g Y a := hH_gt.le.trans (hy_a1_gt.le.trans hYa1_lt.le)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    ((hFξ_c.mono (Icc_subset_Icc_right hb_le)).intervalIntegrable_of_Icc
      (μ := volume) (hηM_a_neg.le.trans hFa1.le))
    ((hFξ_c.mono (Icc_subset_Icc (hηM_a_neg.le.trans hFa1.le) hYa1_lt.le)).intervalIntegrable_of_Icc
      (μ := volume) (hH_gt.le.trans hy_a1_gt.le))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    ((hFξ_c.mono (Icc_subset_Icc_right hYa1_lt.le)).intervalIntegrable_of_Icc (μ := volume)
      (hηM_a_neg.le.trans (hFa1.le.trans (hH_gt.le.trans hy_a1_gt.le))))
    ((hFξ_c.mono (Icc_subset_Icc_left (hηM_a_neg.le.trans
      (hFa1.le.trans (hH_gt.le.trans hy_a1_gt.le))))).intervalIntegrable_of_Icc
      (μ := volume) hYa1_lt.le)
  have hnn1 : 0 ≤ ∫ u in (branchLower F g Y a)..(F (a + 1)), F (ξ u) :=
    intervalIntegral.integral_nonneg (hηM_a_neg.le.trans hFa1.le) fun u hu ↦
      hFξ_nn u ⟨hu.1, hu.2.trans hb_le⟩
  have hnn2 : 0 ≤ ∫ u in ((lienardFlowMap F g t_a1 (0, Y)).2)..(branchUpper F g Y a), F (ξ u) :=
    intervalIntegral.integral_nonneg hYa1_lt.le fun u hu ↦
      hFξ_nn u ⟨hηM_a_neg.le.trans (hFa1.le.trans (hH_gt.le.trans (hy_a1_gt.le.trans hu.1))), hu.2⟩
  have hprod : max C₁ 0 + 1 ≤ (H_t - F (a + 1)) * F (a + 1) := by
    rw [hH_eq, add_sub_cancel_right, div_mul_cancel₀ _ hFa1.ne']
  linarith [hsub_ge, hsplit1, hsplit2, hnn1, hnn2, hprod, le_max_left C₁ 0]

/-- Outer contraction estimate: for sufficiently large $y_0 > 0$, $P(y_0) < y_0$. -/
theorem lienardPoincareReturn_lt_of_large {F g : ℝ → ℝ}
    (hsys : IsLienardLimitCycleSystem F g) :
    ∃ Y > 0, ∀ y₀ ≥ Y, lienardPoincareReturn F g y₀ < y₀ := by
  obtain ⟨a, ha, hneg, hpos, hmono⟩ := hsys.exists_damping_zero
  have hFa : F a = 0 := hsys.dampingZero_val ha hneg hpos
  have hF_mono_ici : MonotoneOn F (Ici a) := fun x hx y hy hxy ↦
    (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ ((eq_or_lt_of_le hy).elim (fun h' ↦ h' ▸ le_rfl)
      fun h' ↦ hFa ▸ (hpos y h').le)) fun h ↦ hmono h (h.trans_le hxy) hxy
  obtain ⟨M_F, hMF_b⟩ := (isCompact_Icc (a := 0) (b := a)).exists_bound_of_continuousOn
    hsys.contDiff_F.continuous.continuousOn
  have hMF : ∀ s ∈ Icc 0 a, |F s| ≤ M_F :=
    fun s hs ↦ by simpa only [Real.norm_eq_abs] using hMF_b s hs
  let y₁ := Real.sqrt (2 * (∫ s in (0 : ℝ)..a, g s) + M_F ^ 2 + 2) + 1
  have hy₁ : 0 < y₁ := by positivity
  have hGa_nn : 0 ≤ ∫ s in (0 : ℝ)..a, g s := intervalIntegral.integral_nonneg ha.le fun s hs ↦
    (eq_or_lt_of_le hs.1).elim (fun h ↦ by rw [← h, hsys.g_zero]) fun h ↦ (hsys.g_pos s h).le
  have hy₁_sq : (∫ s in (0 : ℝ)..a, g s) + M_F ^ 2 / 2 < y₁ ^ 2 / 2 := by
    have h1 := Real.sq_sqrt (show 0 ≤ 2 * (∫ s in (0 : ℝ)..a, g s) + M_F ^ 2 + 2 by positivity)
    nlinarith [Real.sqrt_nonneg (2 * (∫ s in (0 : ℝ)..a, g s) + M_F ^ 2 + 2)]
  have hmax₁ := maxX_gt_of_energy_gt hsys hneg hFa hMF hy₁ hy₁_sq
  obtain ⟨hη₁P_c, hη₁M_c, _, _, hη₁_F, _⟩ := branch_spec hsys hy₁
  let C₁ := (∫ s in (0 : ℝ)..a, (-g s * F s) / (branchUpper F g y₁ s - F s)) +
    (∫ s in (0 : ℝ)..a, (-g s * F s) / (F s - branchLower F g y₁ s))
  have hFa1 : 0 < F (a + 1) := hpos (a + 1) (by linarith)
  obtain ⟨u_g, hu_g, hmax_g⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, left_mem_Icc.mpr (by linarith : a ≤ a + 1)⟩ hsys.contDiff_g.continuous.continuousOn
  let M_g1 := g u_g; have hMg1_pos : 0 < M_g1 := hsys.g_pos u_g (ha.trans_le hu_g.1)
  let H_t := (max C₁ 0 + 1) / F (a + 1) + F (a + 1)
  have hH_gt : F (a + 1) < H_t := by
    dsimp [H_t]; linarith [show 0 < (max C₁ 0 + 1) / F (a + 1) by positivity]
  let K_eta := F (a + 1) + Real.sqrt (2 * M_g1 + (H_t - F (a + 1)) ^ 2 + 2)
  have hK_eta_pos : 0 < K_eta := by positivity
  let Y := max (y₁ + 1) (Real.sqrt (2 * (∫ s in (0 : ℝ)..a, g s) + K_eta ^ 2) + 1)
  have hy₁_Y : y₁ < Y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hY_pos : 0 < Y := hy₁.trans hy₁_Y
  obtain ⟨hX_lt, _, hη_cmp⟩ := branch_comparison hsys hy₁ hy₁_Y
  have hmaxY : a < lienardHalfReturnMaxX F g Y := hmax₁.trans hX_lt
  obtain ⟨hηP_c, hηM_c, _, _, hη_F, _⟩ := branch_spec hsys hY_pos
  obtain ⟨t_up, _, ξ, ht_up_oo, ht_down_oo, hup_eq, _, _, hξ_c, hξ_pt, _, hξ_ge, _,
    hform⟩ := energy_change_formula hsys ha hY_pos hmaxY
  set hs := lienardHalfReturn_spec hsys hY_pos; set t₁ := hs.choose
  obtain ⟨ht₁, _, _, hx_mono, _, _, _, _, hx_pos, _, _⟩ := hs.choose_spec
  have hE_sub := energy_sub_eq_integral_lienardFlowMap hsys (0, Y) le_rfl ht_up_oo.1.le
  rw [lienardFlowMap_zero] at hE_sub
  have hE_up : lienardFilippovEnergy g (0, Y) ≤
      lienardFilippovEnergy g (a, branchUpper F g Y a) := by
    rw [← hup_eq, ← sub_nonneg, ← hE_sub]
    refine intervalIntegral.integral_nonneg ht_up_oo.1.le fun t ht ↦
      neg_g_mul_F_nonneg_of_Icc hsys hneg hFa
      ⟨(eq_or_lt_of_le ht.1).elim (fun h0 ↦ by simp [← h0])
        fun hp ↦ (hx_pos t ⟨hp, (ht.2.trans ht_up_oo.2.le).trans_lt ht₁.2⟩).le,
       (hx_mono.monotoneOn ⟨ht.1, ht.2.trans ht_up_oo.2.le⟩ ⟨ht_up_oo.1.le, ht_up_oo.2.le⟩
        ht.2).trans_eq (congrArg Prod.fst hup_eq)⟩
  have hηP_a_gt : K_eta < branchUpper F g Y a := by
    have h1 : (∫ s in (0 : ℝ)..a, g s) + K_eta ^ 2 / 2 < Y ^ 2 / 2 := by
      have hsq := Real.sq_sqrt (show 0 ≤ 2 * (∫ s in (0 : ℝ)..a, g s) + K_eta ^ 2 by positivity)
      have hy_ge : Real.sqrt (2 * (∫ s in (0 : ℝ)..a, g s) + K_eta ^ 2) + 1 ≤ Y :=
        le_max_right _ _
      nlinarith [Real.sqrt_nonneg (2 * (∫ s in (0 : ℝ)..a, g s) + K_eta ^ 2)]
    rw [lienardFilippovEnergy_apply, lienardFilippovEnergy_apply] at hE_up
    simp only [intervalIntegral.integral_same, zero_add] at hE_up
    exact lt_of_pow_lt_pow_left₀ 2 (hFa ▸ (hη_F a ⟨ha.le, hmaxY⟩).1).le (by linarith)
  have hK_diff : M_g1 + (H_t - F (a + 1)) ^ 2 / 2 <
      (branchUpper F g Y a - F (a + 1)) ^ 2 / 2 := by
    have hsq : 2 * M_g1 + (H_t - F (a + 1)) ^ 2 + 2 ≤ (K_eta - F (a + 1)) ^ 2 := by
      dsimp [K_eta]; rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
    have hlt1 : K_eta - F (a + 1) < branchUpper F g Y a - F (a + 1) := by linarith
    have hlt2 : 0 ≤ K_eta - F (a + 1) := by
      dsimp [K_eta]; linarith [Real.sqrt_nonneg (2 * M_g1 + (H_t - F (a + 1)) ^ 2 + 2)]
    nlinarith [sq_lt_sq' (by linarith) hlt1]
  have hη_ge_F : F (a + 1) ≤ branchUpper F g Y a :=
    (show F (a + 1) ≤ K_eta by
      dsimp [K_eta]; linarith [Real.sqrt_nonneg (2 * M_g1 + (H_t - F (a + 1)) ^ 2 + 2)]).trans
      hηP_a_gt.le
  obtain ⟨t_a1, ht_a1_oo, ht_a1_eq, hy_a1_gt, hYa1_lt⟩ := large_Y_lyapunov_box hsys hF_mono_ici
    (fun s hs' ↦ hmax_g hs') hMg1_pos hY_pos hmaxY ht_up_oo hup_eq hK_diff hH_gt hη_ge_F
  have hI₂_ge := large_Y_xi_integral_ge hsys ha hFa hpos hF_mono_ici hY_pos hmaxY hη_F
    ht_up_oo ht_down_oo hξ_c hξ_pt hξ_ge ht_a1_oo ht_a1_eq hy_a1_gt hYa1_lt hH_gt rfl
  have hI₁_lt := integral_gf_div_lt hsys ha hneg hFa
    (d₁ := fun s ↦ branchUpper F g y₁ s - F s) (d₂ := fun s ↦ branchUpper F g Y s - F s)
    ((hη₁P_c.mono (Icc_subset_Icc_right hmax₁.le)).sub hsys.contDiff_F.continuous.continuousOn)
    ((hηP_c.mono (Icc_subset_Icc_right hmaxY.le)).sub hsys.contDiff_F.continuous.continuousOn)
    (fun s hs ↦ sub_pos.mpr (hη₁_F s ⟨hs.1, lt_of_le_of_lt hs.2 hmax₁⟩).1)
    (fun s hs ↦ sub_lt_sub_right (hη_cmp s ⟨hs.1, le_trans hs.2 hmax₁.le⟩).1 (F s))
  have hI₃_lt := integral_gf_div_lt hsys ha hneg hFa
    (d₁ := fun s ↦ F s - branchLower F g y₁ s) (d₂ := fun s ↦ F s - branchLower F g Y s)
    (hsys.contDiff_F.continuous.continuousOn.sub (hη₁M_c.mono (Icc_subset_Icc_right hmax₁.le)))
    (hsys.contDiff_F.continuous.continuousOn.sub (hηM_c.mono (Icc_subset_Icc_right hmaxY.le)))
    (fun s hs ↦ sub_pos.mpr (hη₁_F s ⟨hs.1, lt_of_le_of_lt hs.2 hmax₁⟩).2)
    (fun s hs ↦ sub_lt_sub_left (hη_cmp s ⟨hs.1, le_trans hs.2 hmax₁.le⟩).2 (F s))
  have hPY_lt : lienardPoincareReturn F g Y < Y := lt_of_pow_lt_pow_left₀ 2 hY_pos.le
    (by dsimp only [C₁] at hI₂_ge; linarith [hform, hI₁_lt, hI₃_lt, hI₂_ge])
  refine ⟨Y, hY_pos, fun y₀ hy₀ ↦ (eq_or_lt_of_le hy₀).elim (fun h ↦ h ▸ hPY_lt) fun hgt ↦ ?_⟩
  have hdec := lienardPoincareReturn_energyDecrement_strictAnti hsys ha hFa hY_pos hmaxY hgt
  have hPY_lt_sq := pow_lt_pow_left₀ hPY_lt (lienardPoincareReturn_pos hsys hY_pos).le two_ne_zero
  exact lt_of_pow_lt_pow_left₀ 2 (hY_pos.trans hgt).le (by linarith)

end PoincareBounds

section Witness

/-- Concrete non-vacuity witness: for the unit-parameter Van der Pol oscillator ($\mu = 1$),
$P(1) > 1$ (since $1 < \sqrt{3} = \sqrt{2 \int_0^{\sqrt{3}} s\,ds}$), and there exists $Y > 0$
with $P(y_0) < y_0$ for all $y_0 \ge Y$. -/
theorem vanDerPol_poincareBounds_witness :
    let F : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - x
    1 < lienardPoincareReturn F id 1 ∧
      ∃ Y > 0, ∀ y₀ ≥ Y, lienardPoincareReturn F id y₀ < y₀ := by
  intro F
  have hF : F = fun x : ℝ ↦ 1 * (x ^ 3 / 3 - x) := funext fun x ↦ (one_mul _).symm
  have hsys : IsLienardLimitCycleSystem F id := hF ▸ isLienardLimitCycleSystem_vanDerPol zero_lt_one
  have hint : (∫ s in (0 : ℝ)..Real.sqrt 3, id s) = 3 / 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Real.sqrt 3)
      (f := fun s ↦ s ^ 2 / 2) (f' := id)
      (fun s _ ↦ by simpa using ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
      (continuous_id.intervalIntegrable 0 (Real.sqrt 3))
    rw [h1, Real.sq_sqrt (by norm_num)]
    ring
  have hlt_sqrt : (1 : ℝ) < Real.sqrt (2 * ∫ s in (0 : ℝ)..Real.sqrt 3, id s) := by
    rw [hint, show (2 : ℝ) * (3 / 2) = 3 by norm_num]
    have hsq : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hFa : F (Real.sqrt 3) = 0 := by
    dsimp [F]
    have hsq : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
    rw [hsq]; ring
  exact ⟨lt_lienardPoincareReturn_of_lt_sqrt hsys (Real.sqrt_pos.mpr (by norm_num)) hFa zero_lt_one
    hlt_sqrt, lienardPoincareReturn_lt_of_large hsys⟩

end Witness

end Analysis.DelayKrasovskiiLienard
