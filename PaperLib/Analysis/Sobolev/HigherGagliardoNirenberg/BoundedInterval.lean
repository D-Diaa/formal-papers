/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.HigherGagliardoNirenberg.Ehrling
public import PaperLib.Analysis.Sobolev.HigherGagliardoNirenberg.RealLine
public import PaperLib.Analysis.Sobolev.OneDimensionalExtension.Hestenes

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Higher-Order Gagliardo--Nirenberg Inequality on Bounded Intervals

This module formalizes Subsection 3 ("Compactness Interpolation and Gagliardo--Nirenberg on
Bounded Intervals") over
`TauCeti.Wkp`
for bounded open intervals `(a, b) ⊆ ℝ` (`a < b`):

1. **Higher-order Gagliardo--Nirenberg inequality on bounded intervals**:
   for `a < b`, `1 ≤ p, q, r < ∞`, `0 ≤ j < m`, `j / m ≤ θ < 1`, and
   `1 / p = j + θ * (1 / r - m) + (1 - θ) / q`, extending `u ∈ W^{m,r}(a, b)` via
`OneDimensionalSobolev.exists_wkp_hestenesExtend`, controlling the extension's `W^{m,r}(ℝ)` norm via
   `HigherGagliardoNirenberg.exists_sumNorm_le_iteratedTop_add_value` and its `L^q(ℝ)` norm via
`OneDimensionalSobolev.eLpNorm_hestenesExtend_le`, applying
   `HigherGagliardoNirenberg.gagliardoNirenberg_realLine_wkp`, and
   restricting back to `(a, b)` yields
   `‖u^{(j)}‖_{L^p(a,b)} ≤ C * (‖u^{(m)}‖_{L^r(a,b)}^θ * ‖u‖_{L^q(a,b)}^{1-θ} + ‖u‖_{L^q(a,b)})`
(`HigherGagliardoNirenberg.gagliardoNirenberg_interval` and
   `HigherGagliardoNirenberg.gagliardoNirenberg_interval_of_ae_eq`).
2. **Active positive and sharpness witnesses**:
   * Quadratic `x ↦ x ^ 2` on `(0, 1)` at `p = q = r = 2`, `j = 1`, `m = 2`, `θ = 1 / 2` with
explicit strictly positive norms
     (`HigherGagliardoNirenberg.exists_wkp_sq_Ioo_gagliardoNirenberg_witness`).
   * Necessity of the additive `+ ‖u‖_{L^q(a,b)}` term on bounded intervals via `x ↦ x` on
     `(0, 1)` (`HigherGagliardoNirenberg.not_gagliardoNirenberg_interval_without_lower_term`).
   * Failure of any interval-uniform constant independent of `(a, b)` via `x ↦ x` on `(0, l)`
     as `l → 0⁺` (`HigherGagliardoNirenberg.not_gagliardoNirenberg_interval_uniform_in_length`).

## Main declarations

* `HigherGagliardoNirenberg.gagliardoNirenberg_interval`,
  `HigherGagliardoNirenberg.gagliardoNirenberg_interval_of_ae_eq`
* `HigherGagliardoNirenberg.exists_wkp_sq_Ioo_gagliardoNirenberg_witness`,
  `HigherGagliardoNirenberg.not_gagliardoNirenberg_interval_without_lower_term`,
  `HigherGagliardoNirenberg.not_gagliardoNirenberg_interval_uniform_in_length`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral OneDimensionalSobolev TauCeti
open scoped ENNReal

namespace HigherGagliardoNirenberg

/-! ### Section 1: Gagliardo--Nirenberg inequality on bounded intervals -/

section MainTheorem

private lemma gagliardoNirenberg_interval_core
    {a b : ℝ} (hab : a < b) {p q r : ℝ≥0∞}
    (hp_lo : 1 ≤ p) (hp_hi : p ≠ ⊤)
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) [Fact (1 ≤ r)] (hr_hi : r ≠ ⊤)
    {j m : ℕ} (hjm : j < m) {θ : ℝ} (hθ_lo : (j : ℝ) / m ≤ θ) (hθ_hi : θ < 1)
    (hscale : 1 / p.toReal = (j : ℝ) + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal) :
    ∃ C > 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m,
      MemLp (Wkp.value m u) q (volume.restrict (Ioo a b)) →
      MemLp (partialIter m j (Nat.le_of_lt hjm) u) p (volume.restrict (Ioo a b)) ∧
      intervalLpNorm p a b (partialIter m j (Nat.le_of_lt hjm) u) ≤
        C * (intervalLpNorm r a b (partialIter m m le_rfl u) ^ θ *
            intervalLpNorm q a b (Wkp.value m u) ^ (1 - θ) +
          intervalLpNorm q a b (Wkp.value m u)) := by
  have hθ_nn : 0 ≤ θ := le_trans (by positivity) hθ_lo
  have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_hi.le
  obtain ⟨C₂, hC₂_pos, hExt⟩ := exists_wkp_hestenesExtend hab m (r := r)
  obtain ⟨C_e, hCe_pos, hEhr⟩ :=
    exists_sumNorm_le_iteratedTop_add_value hab hq_lo hq_hi (Fact.out : 1 ≤ r) hr_hi m
  obtain ⟨C₁, hC₁_pos, hLp⟩ := eLpNorm_hestenesExtend_le m
  obtain ⟨C_gn, hCgn_pos, hGN⟩ :=
    gagliardoNirenberg_realLine_wkp hp_lo hp_hi hq_lo hq_hi hr_hi hjm hθ_lo hθ_hi hscale
  let C : ℝ := C_gn * (C₂ * C_e) ^ θ * C₁ ^ (1 - θ)
  have hC_pos : 0 < C := by
    refine mul_pos (mul_pos hCgn_pos (Real.rpow_pos_of_pos (mul_pos hC₂_pos hCe_pos) θ))
      (Real.rpow_pos_of_pos hC₁_pos (1 - θ))
  refine ⟨C, hC_pos, fun u hu_mem_q ↦ ?_⟩
  obtain ⟨w, hw_ae, -, hw_sum⟩ := hExt u
  obtain ⟨hExt_mem_q, hExt_le_q⟩ := hLp hab hq_lo hu_mem_q
  have hw_mem_q : MemLp (Wkp.value m w) q volume := hExt_mem_q.ae_eq hw_ae.symm
  have hw_norm_q :
      realLineLpNorm q (Wkp.value m w) ≤ C₁ * intervalLpNorm q a b (Wkp.value m u) := by
    rw [realLineLpNorm_congr_ae hw_ae, realLineLpNorm_def, intervalLpNorm_def]
    have hne : ENNReal.ofReal C₁ * eLpNorm (Wkp.value m u) q (volume.restrict (Ioo a b)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_mem_q.eLpNorm_ne_top
    have hto := ENNReal.toReal_mono hne hExt_le_q
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁_pos.le] at hto
  obtain ⟨hwj_mem, hwj_bound⟩ := hGN w hw_mem_q
  have hw_val_ae : (Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] Wkp.value m u := by
    filter_upwards [ae_restrict_of_ae hw_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, hestenesExtend_of_mem_Ioo hab m _ hxI]
  have hw_res :
      Wkp.restrictL (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤) m w = u :=
    Wkp.restrictL_eq_of_value_ae_eq le_top m hw_val_ae
  have huj_ae : (partialIter m j (Nat.le_of_lt hjm) u : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo a b)] partialIter m j (Nat.le_of_lt hjm) w := by
    simpa only [hw_res, Opens.coe_mk] using partialIter_restrictL_ae (mu := volume)
      (U := ⟨Ioo a b, isOpen_Ioo⟩) (Omega := ⊤) le_top m j (Nat.le_of_lt hjm) w
  refine ⟨(hwj_mem.restrict (Ioo a b)).ae_eq huj_ae.symm, ?_⟩
  let X : ℝ := intervalLpNorm r a b (partialIter m m le_rfl u)
  let Y : ℝ := intervalLpNorm q a b (Wkp.value m u)
  have hX_nn : 0 ≤ X := intervalLpNorm_nonneg r a b _
  have hY_nn : 0 ≤ Y := intervalLpNorm_nonneg q a b _
  have hXY_nn : 0 ≤ X + Y := add_nonneg hX_nn hY_nn
  have hw_top_le : ‖partialIter m m le_rfl w‖ ≤ C₂ * C_e * (X + Y) := by
    have h1 : ‖partialIter m m le_rfl w‖ ≤ sumNorm m w :=
      (norm_partialIter_le m m le_rfl w).trans (norm_le_sumNorm m w)
    have h2 : sumNorm m w ≤ C₂ * (C_e * (X + Y)) :=
      hw_sum.trans (mul_le_mul_of_nonneg_left (hEhr u) hC₂_pos.le)
    exact h1.trans (h2.trans_eq (by ring))
  have hr_pow : ‖partialIter m m le_rfl w‖ ^ θ ≤ (C₂ * C_e) ^ θ * (X + Y) ^ θ := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hw_top_le hθ_nn
    rwa [Real.mul_rpow (mul_pos hC₂_pos hCe_pos).le hXY_nn] at h1
  have hq_pow : realLineLpNorm q (Wkp.value m w) ^ (1 - θ) ≤ C₁ ^ (1 - θ) * Y ^ (1 - θ) := by
    have h1 := Real.rpow_le_rpow (realLineLpNorm_nonneg _ _) hw_norm_q h1θ_nn
    rwa [Real.mul_rpow hC₁_pos.le hY_nn] at h1
  have hsub : (X + Y) ^ θ * Y ^ (1 - θ) ≤ X ^ θ * Y ^ (1 - θ) + Y := by
    have hadd : (X + Y) ^ θ ≤ X ^ θ + Y ^ θ :=
      Real.rpow_add_le_add_rpow hX_nn hY_nn hθ_nn hθ_hi.le
    have hmul := mul_le_mul_of_nonneg_right hadd (Real.rpow_nonneg hY_nn (1 - θ))
    have hpowY : Y ^ θ * Y ^ (1 - θ) = Y := by
      have hsum1 : θ + (1 - θ) = 1 := by ring
      rw [← Real.rpow_add' hY_nn (by rw [hsum1]; exact one_ne_zero), hsum1, Real.rpow_one]
    rwa [add_mul, hpowY] at hmul
  calc
    intervalLpNorm p a b (partialIter m j (Nat.le_of_lt hjm) u)
        = intervalLpNorm p a b (partialIter m j (Nat.le_of_lt hjm) w) :=
          intervalLpNorm_congr_ae huj_ae
    _ ≤ realLineLpNorm p (partialIter m j (Nat.le_of_lt hjm) w) :=
          intervalLpNorm_le_realLineLpNorm a b hwj_mem
    _ ≤ C_gn * ‖partialIter m m le_rfl w‖ ^ θ * realLineLpNorm q (Wkp.value m w) ^ (1 - θ) :=
          hwj_bound
    _ ≤ C_gn * ((C₂ * C_e) ^ θ * (X + Y) ^ θ) * (C₁ ^ (1 - θ) * Y ^ (1 - θ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_pow hCgn_pos.le) hq_pow
            (Real.rpow_nonneg (realLineLpNorm_nonneg _ _) _) (by positivity)
    _ = C * ((X + Y) ^ θ * Y ^ (1 - θ)) := by
          dsimp only [C]; ring
    _ ≤ C * (X ^ θ * Y ^ (1 - θ) + Y) :=
          mul_le_mul_of_nonneg_left hsub hC_pos.le

/-- **One-Dimensional Gagliardo--Nirenberg Inequality on Bounded Intervals.**
Let `(a, b) ⊆ ℝ` (`a < b`), `1 ≤ p, q, r < ∞`, `j < m` (`j, m : ℕ`), `j / m ≤ θ < 1`, and
`1 / p.toReal = j + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal`. Then there exists `C > 0`
(depending only on `a, b, q, r, m, j, θ`) such that every `u ∈ W^{m,r}(a, b)` satisfies
`u^{(j)} ∈ L^p(a, b)` and
`‖u^{(j)}‖_{L^p(a,b)} ≤ C * (‖u^{(m)}‖_{L^r(a,b)}^θ * ‖u‖_{L^q(a,b)}^{1-θ} + ‖u‖_{L^q(a,b)})`. -/
theorem gagliardoNirenberg_interval
    {a b : ℝ} (hab : a < b) {p q r : ℝ≥0∞}
    (hp_lo : 1 ≤ p) (hp_hi : p ≠ ⊤)
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) [Fact (1 ≤ r)] (hr_hi : r ≠ ⊤)
    {j m : ℕ} (hjm : j < m) {θ : ℝ} (hθ_lo : (j : ℝ) / m ≤ θ) (hθ_hi : θ < 1)
    (hscale : 1 / p.toReal = (j : ℝ) + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal) :
    ∃ C > 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m,
      MemLp (partialIter m j (Nat.le_of_lt hjm) u) p (volume.restrict (Ioo a b)) ∧
      intervalLpNorm p a b (partialIter m j (Nat.le_of_lt hjm) u) ≤
        C * (intervalLpNorm r a b (partialIter m m le_rfl u) ^ θ *
            intervalLpNorm q a b (Wkp.value m u) ^ (1 - θ) +
          intervalLpNorm q a b (Wkp.value m u)) := by
  obtain ⟨C, hC, hcore⟩ := gagliardoNirenberg_interval_core hab hp_lo hp_hi hq_lo hq_hi hr_hi
    hjm hθ_lo hθ_hi hscale
  refine ⟨C, hC, fun u ↦ hcore u ?_⟩
  simpa only [partialIter_zero] using memLp_partialIter_of_lt hab (by omega : 0 < m) u q

/-- Representative form of `HigherGagliardoNirenberg.gagliardoNirenberg_interval` for a function `u
∈ L^q(a, b)`
represented by `w ∈ W^{m,r}(a, b)` (`Wkp.value m w =ᵐ u` on `(a, b)`). -/
theorem gagliardoNirenberg_interval_of_ae_eq
    {a b : ℝ} (hab : a < b) {p q r : ℝ≥0∞}
    (hp_lo : 1 ≤ p) (hp_hi : p ≠ ⊤)
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) [Fact (1 ≤ r)] (hr_hi : r ≠ ⊤)
    {j m : ℕ} (hjm : j < m) {θ : ℝ} (hθ_lo : (j : ℝ) / m ≤ θ) (hθ_hi : θ < 1)
    (hscale : 1 / p.toReal = (j : ℝ) + θ * (1 / r.toReal - m) + (1 - θ) / q.toReal) :
    ∃ C > 0, ∀ {u : ℝ → ℝ}, MemLp u q (volume.restrict (Ioo a b)) →
      ∀ (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m),
      (Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u →
      MemLp (partialIter m j (Nat.le_of_lt hjm) w) p (volume.restrict (Ioo a b)) ∧
      intervalLpNorm p a b (partialIter m j (Nat.le_of_lt hjm) w) ≤
        C * (intervalLpNorm r a b (partialIter m m le_rfl w) ^ θ *
            intervalLpNorm q a b u ^ (1 - θ) +
          intervalLpNorm q a b u) := by
  obtain ⟨C, hC, hcore⟩ := gagliardoNirenberg_interval_core hab hp_lo hp_hi hq_lo hq_hi hr_hi
    hjm hθ_lo hθ_hi hscale
  refine ⟨C, hC, fun {u} huq w hw ↦ ?_⟩
  obtain ⟨hmem, hbound⟩ := hcore w (huq.ae_eq hw.symm)
  rw [intervalLpNorm_congr_ae hw] at hbound
  exact ⟨hmem, hbound⟩

end MainTheorem

/-! ### Section 2: Active positive and sharpness witnesses -/

section Witnesses

private lemma intervalLpNorm_two_Ioo_eq_sqrt {a b : ℝ} (hab : a ≤ b)
    (F : Lp ℝ 2 (volume.restrict (Ioo a b))) {g : ℝ → ℝ}
    (hF : (F : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g) :
    intervalLpNorm 2 a b F = Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have hsq : ‖F‖ ^ 2 = ∫ x in a..b, g x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq F, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hF.mono fun x hx ↦ by simp [hx, Real.norm_eq_abs])
  rw [intervalLpNorm_eq_norm_Lp, ← hsq, Real.sqrt_sq (norm_nonneg F)]

private lemma exists_wkp_id_interval_norms {l : ℝ} (hl : 0 < l) :
    ∃ u : Wkp volume ⟨Ioo (0 : ℝ) l, isOpen_Ioo⟩ 2 2,
      intervalLpNorm 2 0 l (Wkp.value 2 u) = Real.sqrt (l ^ 3 / 3) ∧
      intervalLpNorm 2 0 l (partialIter 2 1 (by omega) u) = Real.sqrt l ∧
      intervalLpNorm 2 0 l (partialIter 2 2 le_rfl u) = 0 := by
  let f : Fin 3 → ℝ → ℝ := ![id, fun _ ↦ 1, fun _ ↦ 0]
  have hf_cont : ∀ g : ℝ → ℝ, Continuous g → MemLp g 2 (volume.restrict (Ioo (0 : ℝ) l)) :=
    fun g hg ↦ (hg.continuousOn : ContinuousOn g (Icc 0 l)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hf : ∀ j : Fin 3, MemLp (f j) 2 (volume.restrict (Ioo (0 : ℝ) l)) := fun j ↦ by
    fin_cases j
    · exact hf_cont _ continuous_id
    · exact hf_cont _ continuous_const
    · exact hf_cont _ continuous_const
  have hd : ∀ j : Fin 2,
      HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) l, isOpen_Ioo⟩ (f j.castSucc) (f j.succ) 1 := by
    intro j; fin_cases j
    · change HasWeakLineDerivOn volume ⟨Ioo 0 l, isOpen_Ioo⟩ id (fun _ ↦ 1) 1
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        (continuous_id.continuousOn.locallyIntegrableOn measurableSet_Ioo)
        (continuousOn_const.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ ?_
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (hasDerivAt_id x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    · change HasWeakLineDerivOn volume ⟨Ioo 0 l, isOpen_Ioo⟩ (fun _ ↦ 1) (fun _ ↦ 0) 1
      exact hasWeakLineDerivOn_const (1 : ℝ)
  obtain ⟨u, hu, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin 2 f hf hd
  have hu0 : (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) l)] fun x ↦ x := by
    rw [← partialIter_zero 2 (by omega) u]
    exact hu 0
  have hu1 : (partialIter 2 1 (by omega) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) l)]
      fun _ ↦ 1 := hu 1
  have hu2 : (partialIter 2 2 le_rfl u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) l)]
      fun _ ↦ 0 := hu 2
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [intervalLpNorm_two_Ioo_eq_sqrt hl.le _ hu0, integral_pow]
    norm_num
  · rw [intervalLpNorm_two_Ioo_eq_sqrt hl.le _ hu1, intervalIntegral.integral_const]
    simp
  · rw [intervalLpNorm_congr_ae hu2, intervalLpNorm_fun_zero]

/-- **Active positive witness on `(0, 1)`:** at `p = q = r = 2`, `j = 1`, `m = 2`, `θ = 1 / 2`,
the quadratic `u(x) = x ^ 2` in `W^{2,2}(0, 1)` has strictly positive explicit norms
`‖u‖_{L²} = √(1 / 5)`, `‖u'‖_{L²} = √(4 / 3)`, and `‖u''‖_{L²} = 2`, and satisfies
`HigherGagliardoNirenberg.gagliardoNirenberg_interval`. -/
theorem exists_wkp_sq_Ioo_gagliardoNirenberg_witness :
    ∃ (C : ℝ) (u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2),
      0 < C ∧ u ≠ 0 ∧
      intervalLpNorm 2 0 1 (Wkp.value 2 u) = Real.sqrt (1 / 5) ∧
      intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) u) = Real.sqrt (4 / 3) ∧
      intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) = 2 ∧
      0 < intervalLpNorm 2 0 1 (Wkp.value 2 u) ∧
      0 < intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) u) ∧
      0 < intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) ∧
      intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) u) ≤
        C * (intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) ^ (1 / 2 : ℝ) *
            intervalLpNorm 2 0 1 (Wkp.value 2 u) ^ (1 - 1 / 2 : ℝ) +
          intervalLpNorm 2 0 1 (Wkp.value 2 u)) := by
  have hscale : (1 : ℝ) / (2 : ℝ≥0∞).toReal =
      (1 : ℕ) + (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ≥0∞).toReal - (2 : ℕ)) +
        (1 - 1 / 2 : ℝ) / (2 : ℝ≥0∞).toReal := by norm_num
  obtain ⟨C, hC, hGN⟩ := gagliardoNirenberg_interval (a := (0 : ℝ)) (b := 1) (by norm_num)
    (p := 2) (q := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (j := 1) (m := 2) (by omega) (θ := 1 / 2) (by norm_num) (by norm_num) hscale
  obtain ⟨_, _, u, _, _, hune, hn0, hn1, hn2, _, _⟩ := exists_wkp_sq_Ioo_ehring_witness
  have hp0 : 0 < intervalLpNorm 2 0 1 (Wkp.value 2 u) := by rw [hn0]; positivity
  have hp1 : 0 < intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) u) := by
    rw [hn1]; positivity
  have hp2 : 0 < intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) := by
    rw [hn2]; norm_num
  exact ⟨C, u, hC, hune, hn0, hn1, hn2, hp0, hp1, hp2, (hGN u).2⟩

/-- **Sharpness witness 1 (necessity of the additive `+ ‖u‖_{L^q(a,b)}` term):** on `(0, 1)`,
`u(x) = x` in `W^{2,2}(0, 1)` satisfies `u'' = 0` and `‖u'‖_{L^2(0,1)} = 1 > 0`, showing that no
purely multiplicative Gagliardo--Nirenberg inequality without the additive lower-order term can
hold on bounded intervals (unlike on `ℝ`). -/
theorem not_gagliardoNirenberg_interval_without_lower_term :
    ¬ ∃ C : ℝ, ∀ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) u) ≤
        C * intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) ^ (1 / 2 : ℝ) *
          intervalLpNorm 2 0 1 (Wkp.value 2 u) ^ (1 - 1 / 2 : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨u, _, hn1, hn2⟩ := exists_wkp_id_interval_norms (l := 1) (by norm_num)
  have hbound := hC u
  rw [hn1, hn2, Real.sqrt_one, Real.zero_rpow (by norm_num), mul_zero, zero_mul] at hbound
  linarith

/-- **Sharpness witness 2 (necessity of interval dependence of the constant):** testing
`u(x) = x` on `(0, l)` as `l → 0⁺` shows that no constant `C` independent of `(a, b)` can
satisfy `HigherGagliardoNirenberg.gagliardoNirenberg_interval` uniformly over all bounded open
intervals. -/
theorem not_gagliardoNirenberg_interval_uniform_in_length :
    ¬ ∃ C : ℝ, ∀ {l : ℝ}, 0 < l → ∀ u : Wkp volume ⟨Ioo (0 : ℝ) l, isOpen_Ioo⟩ 2 2,
      intervalLpNorm 2 0 l (partialIter 2 1 (by omega) u) ≤
        C * (intervalLpNorm 2 0 l (partialIter 2 2 le_rfl u) ^ (1 / 2 : ℝ) *
            intervalLpNorm 2 0 l (Wkp.value 2 u) ^ (1 - 1 / 2 : ℝ) +
          intervalLpNorm 2 0 l (Wkp.value 2 u)) := by
  rintro ⟨C, hC⟩
  let C' : ℝ := max C 0 + 1
  have hC' : 0 < C' := by positivity
  let l : ℝ := 1 / C'
  have hl : 0 < l := by positivity
  obtain ⟨u, hn0, hn1, hn2⟩ := exists_wkp_id_interval_norms hl
  have hbound := hC hl u
  rw [hn0, hn1, hn2, Real.zero_rpow (by norm_num), zero_mul, zero_add] at hbound
  have hsq : l ≤ C' ^ 2 * (l ^ 3 / 3) := by
    have h1 : Real.sqrt l ≤ C' * Real.sqrt (l ^ 3 / 3) :=
      hbound.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0])
        (Real.sqrt_nonneg _))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hl.le, mul_pow, Real.sq_sqrt (by positivity)] at h2
  have hval : C' ^ 2 * (l ^ 3 / 3) = l / 3 := by dsimp only [l]; field_simp [hC'.ne']
  rw [hval] at hsq
  linarith

end Witnesses

end HigherGagliardoNirenberg

end
