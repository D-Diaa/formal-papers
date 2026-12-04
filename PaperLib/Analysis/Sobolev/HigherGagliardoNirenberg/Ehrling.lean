/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.HigherGagliardoNirenberg.IntervalLemma

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Compactness-Based Ehrling and Quadratic Scaling Interval Interpolation

This module develops compactness-based higher-order interval interpolation inequalities and
scale-parameterized quadratic higher-order interpolation on bounded open intervals `(a, b) ⊆ ℝ`:

1. **Ehrling-type higher-order interval interpolation (`1 ≤ q, r < ∞`, `0 ≤ j < m`)**:
   via Rellich--Kondrachov compactness `Wkp.isCompactOperator_lowerOrderL_interval` and common
   almost-everywhere subsequential limits (`TendstoInMeasure`), every `u ∈ W^{m,r}(a, b)`
   satisfies `‖u^{(j)}‖_{L^r(a, b)} ≤ ‖u^{(m)}‖_{L^r(a, b)} + C ‖u‖_{L^q(a, b)}`
   (`ehring_interval_interpolation` and `ehring_interval_interpolation_of_ae_eq`), yielding
   full Sobolev-norm and sum-norm control by `‖u^{(m)}‖_{L^r} + ‖u‖_{L^q}`
   (`exists_sumNorm_le_iteratedTop_add_value`, `exists_wkp_norm_le_iteratedTop_add_value`, and
   their representative forms).
2. **Quadratic higher-order scaling interpolation (`n ≥ 2`, `0 < σ ≤ b - a`)**:
   subdividing `(a, b)` into `⌊(b - a) / σ⌋` equal subintervals of length in `[σ, 2σ)` for
   `n = 2` and inducting on `n → n + 1` establishes a constant `c(n) ∈ (0, 1)` independent of
   `(a, b)` and `σ` such that
   `c ∫_a^b (u^{(n-1)})^2 ≤ σ^{-(2n-2)} ∫_a^b u^2 + σ^2 ∫_a^b (u^{(n)})^2`
   (`quadratic_scaling_interpolation_interval`).
3. **Active positive and sharpness witnesses**:
   explicit verification on `u(x) = x^2` on `(0, 1)` (`n = 2`, `σ = 1 / 2`), failure of any
   interval-uniform constant in `ehring_interval_interpolation`, subcritical exponent sharpness
   (`α < 2n - 2`) via `x^{n-1}` on `(0, σ)`, and failure on the fixed interval `(0, 1)` without
   the `σ^{-(2n-2)}` scaling factor via `sin(2π k x)`.

## Main declarations

* `HigherGagliardoNirenberg.ehring_interval_interpolation`,
  `HigherGagliardoNirenberg.ehring_interval_interpolation_of_ae_eq`
* `HigherGagliardoNirenberg.exists_sumNorm_le_iteratedTop_add_value`,
  `HigherGagliardoNirenberg.exists_sumNorm_le_iteratedTop_add_of_ae_eq`,
  `HigherGagliardoNirenberg.exists_wkp_norm_le_iteratedTop_add_value`,
  `HigherGagliardoNirenberg.exists_wkp_norm_le_iteratedTop_add_of_ae_eq`
* `HigherGagliardoNirenberg.quadratic_scaling_interpolation_interval`
* `HigherGagliardoNirenberg.exists_wkp_sq_Ioo_ehring_witness`,
  `HigherGagliardoNirenberg.exists_wkp_sq_Ioo_quadratic_scaling_witness`,
  `HigherGagliardoNirenberg.not_exists_ehring_uniform_on_intervals`,
  `HigherGagliardoNirenberg.not_exists_quadratic_scaling_subcritical_exponent`,
  `HigherGagliardoNirenberg.not_exists_quadratic_scaling_fixed_unit_interval_without_scaling`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral OneDimensionalSobolev TauCeti
open scoped ContDiff ENNReal Interval Topology

namespace HigherGagliardoNirenberg

/-! ### Section 1: Ehrling-type higher-order interval interpolation -/

section EhrlingInterval

private lemma ehring_normalized_seq {a b : ℝ} {q r : ℝ≥0∞} [Fact (1 ≤ r)]
    {m' j : ℕ} (hj : j < m' + 1)
    (uk : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (m' + 1))
    (huk : ∀ k : ℕ,
      intervalLpNorm r a b (partialIter (m' + 1) (m' + 1) le_rfl (uk k)) +
        ((k : ℝ) + 1) * intervalLpNorm q a b (Wkp.value (m' + 1) (uk k)) <
      intervalLpNorm r a b (partialIter (m' + 1) j (Nat.le_of_lt hj) (uk k))) :
    ∃ v : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (m' + 1),
      (∀ k : ℕ, ‖Wkp.lowerOrder m' (v k)‖ +
        ‖partialIter (m' + 1) j (Nat.le_of_lt hj) (v k)‖ = 1) ∧
      (∀ k : ℕ, ‖v k‖ ≤ 2) ∧
      (∀ k : ℕ, intervalLpNorm q a b (Wkp.value (m' + 1) (v k)) ≤ 1 / ((k : ℝ) + 1)) := by
  let denom : ℕ → ℝ := fun k ↦
    ‖Wkp.lowerOrder m' (uk k)‖ + ‖partialIter (m' + 1) j (Nat.le_of_lt hj) (uk k)‖
  have hdenom_pos : ∀ k : ℕ, 0 < denom k := fun k ↦ by
    have hk := huk k
    rw [intervalLpNorm_eq_norm_Lp, intervalLpNorm_eq_norm_Lp] at hk
    have hnn1 : 0 ≤ ‖partialIter (m' + 1) (m' + 1) le_rfl (uk k)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ((k : ℝ) + 1) * intervalLpNorm q a b (Wkp.value (m' + 1) (uk k)) :=
      mul_nonneg (by positivity) (intervalLpNorm_nonneg _ _ _ _)
    have hpos_j : 0 < ‖partialIter (m' + 1) j (Nat.le_of_lt hj) (uk k)‖ := by linarith
    have hnn_lo : 0 ≤ ‖Wkp.lowerOrder m' (uk k)‖ := norm_nonneg _
    dsimp only [denom]
    linarith
  let v : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r (m' + 1) := fun k ↦ (denom k)⁻¹ • uk k
  have hv_sum : ∀ k : ℕ,
      ‖Wkp.lowerOrder m' (v k)‖ + ‖partialIter (m' + 1) j (Nat.le_of_lt hj) (v k)‖ = 1 :=
    fun k ↦ by
      have hd : 0 < denom k := hdenom_pos k
      have hlo : Wkp.lowerOrder m' (v k) = (denom k)⁻¹ • Wkp.lowerOrder m' (uk k) := by
        dsimp only [v]
        rw [← Wkp.lowerOrderL_apply, map_smul, Wkp.lowerOrderL_apply]
      have hpj : partialIter (m' + 1) j (Nat.le_of_lt hj) (v k) =
          (denom k)⁻¹ • partialIter (m' + 1) j (Nat.le_of_lt hj) (uk k) := by
        dsimp only [v]
        rw [partialIter_smul]
      rw [hlo, hpj, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← mul_add]
      exact inv_mul_cancel₀ hd.ne'
  refine ⟨v, hv_sum, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk := huk k
    rw [intervalLpNorm_eq_norm_Lp, intervalLpNorm_eq_norm_Lp] at hk
    have hnn_q : 0 ≤ ((k : ℝ) + 1) * intervalLpNorm q a b (Wkp.value (m' + 1) (uk k)) :=
      mul_nonneg (by positivity) (intervalLpNorm_nonneg _ _ _ _)
    have htop_lt : ‖partialIter (m' + 1) (m' + 1) le_rfl (uk k)‖ <
        ‖partialIter (m' + 1) j (Nat.le_of_lt hj) (uk k)‖ := by linarith
    have htop_v : ‖partialIter (m' + 1) (m' + 1) le_rfl (v k)‖ ≤
        ‖partialIter (m' + 1) j (Nat.le_of_lt hj) (v k)‖ := by
      dsimp only [v]
      rw [partialIter_smul, partialIter_smul, norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left htop_lt.le (norm_nonneg _)
    have hsum1 := hv_sum k
    have hlo_le : ‖Wkp.lowerOrder m' (v k)‖ ≤ 1 := by
      linarith [norm_nonneg (partialIter (m' + 1) j (Nat.le_of_lt hj) (v k))]
    have hpj_le : ‖partialIter (m' + 1) j (Nat.le_of_lt hj) (v k)‖ ≤ 1 := by
      linarith [norm_nonneg (Wkp.lowerOrder m' (v k))]
    have hig_le : ‖Wkp.iteratedGradient m' (v k)‖ ≤ 1 := by
      rw [← norm_partialIter_top m' (v k)]
      exact htop_v.trans hpj_le
    exact (Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient m' (v k)).trans (by linarith)
  · have hd : 0 < denom k := hdenom_pos k
    have hk := huk k
    rw [intervalLpNorm_eq_norm_Lp, intervalLpNorm_eq_norm_Lp] at hk
    have hq_le : ((k : ℝ) + 1) * intervalLpNorm q a b (Wkp.value (m' + 1) (uk k)) ≤ denom k := by
      have h1 : ‖partialIter (m' + 1) j (Nat.le_of_lt hj) (uk k)‖ ≤ denom k := by
        dsimp only [denom]
        linarith [norm_nonneg (Wkp.lowerOrder m' (uk k))]
      linarith [norm_nonneg (partialIter (m' + 1) (m' + 1) le_rfl (uk k))]
    have hval_smul : (Wkp.value (m' + 1) (v k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ (denom k)⁻¹ * Wkp.value (m' + 1) (uk k) x := by
      dsimp only [v]
      rw [Wkp.value_smul]
      filter_upwards [Lp.coeFn_smul (denom k)⁻¹ (Wkp.value (m' + 1) (uk k))] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
    rw [intervalLpNorm_congr_ae hval_smul, intervalLpNorm_const_mul,
      abs_of_pos (inv_pos.mpr hd)]
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hkpos]
    calc
      (denom k)⁻¹ * intervalLpNorm q a b (Wkp.value (m' + 1) (uk k)) * ((k : ℝ) + 1)
          = (denom k)⁻¹ * (((k : ℝ) + 1) * intervalLpNorm q a b (Wkp.value (m' + 1) (uk k))) := by
            ring
      _ ≤ (denom k)⁻¹ * denom k := mul_le_mul_of_nonneg_left hq_le (inv_pos.mpr hd).le
      _ = 1 := inv_mul_cancel₀ hd.ne'

/-- **Ehrling-Type Higher-Order Interval Interpolation.** Let `(a, b) ⊆ ℝ` be a bounded open
interval (`a < b`), `1 ≤ q, r < ∞`, and `0 ≤ j < m`. There exists `C > 0` depending only on
`(a, b, q, r, m, j)` such that every `u ∈ W^{m,r}(a, b)` satisfies
`‖u^{(j)}‖_{L^r(a,b)} ≤ ‖u^{(m)}‖_{L^r(a,b)} + C * ‖u‖_{L^q(a,b)}`. -/
theorem ehring_interval_interpolation {a b : ℝ} (hab : a < b) {q r : ℝ≥0∞}
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤) [Fact (1 ≤ r)]
    {m j : ℕ} (hj : j < m) :
    ∃ C > 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m,
      intervalLpNorm r a b (partialIter m j (Nat.le_of_lt hj) u) ≤
        intervalLpNorm r a b (partialIter m m le_rfl u) +
          C * intervalLpNorm q a b (Wkp.value m u) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hj' : j ≤ m' := Nat.lt_succ_iff.mp hj
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq_lo).ne'
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  by_contra! hcon
  choose uk huk using fun k : ℕ ↦ hcon ((k : ℝ) + 1) (by positivity)
  obtain ⟨v, hv_sum, hv_norm, hv_lq⟩ := ehring_normalized_seq hj uk huk
  have hcomp : IsCompactOperator
      (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := r) m').toLinearMap :=
    Wkp.isCompactOperator_lowerOrderL_interval hr_hi hab m'
  obtain ⟨vtilde, ψ, hψ, hvtilde⟩ := IsCompactOperator.exists_subseq_tendsto hcomp hv_norm
  have hlim_sum : ‖vtilde‖ + ‖partialIter m' j hj' vtilde‖ = 1 := by
    have hcont_j : Continuous (partialIterL (mu := volume) (Omega := Ω) (p := r) m' j hj') :=
      ContinuousLinearMap.continuous _
    have ht_norm : Tendsto (fun k ↦ ‖Wkp.lowerOrderL m' (v (ψ k))‖ +
        ‖partialIterL m' j hj' (Wkp.lowerOrderL m' (v (ψ k)))‖)
        atTop (𝓝 (‖vtilde‖ + ‖partialIterL m' j hj' vtilde‖)) :=
      hvtilde.norm.add ((hcont_j.continuousAt.tendsto.comp hvtilde).norm)
    have hconst : (fun k ↦ ‖Wkp.lowerOrderL m' (v (ψ k))‖ +
        ‖partialIterL m' j hj' (Wkp.lowerOrderL m' (v (ψ k)))‖) = fun _ ↦ (1 : ℝ) := by
      ext k
      rw [Wkp.lowerOrderL_apply, partialIterL_apply, ← partialIter_lowerOrder m' j hj']
      exact hv_sum (ψ k)
    rw [hconst] at ht_norm
    simpa only [partialIterL_apply] using tendsto_nhds_unique ht_norm tendsto_const_nhds
  have hlim_Lr : TendstoInMeasure (volume.restrict (Ioo a b))
      (fun k x ↦ Wkp.value (m' + 1) (v (ψ k)) x) atTop (Wkp.value m' vtilde) := by
    have hcont_val : Continuous (Wkp.valueL (mu := volume) (Omega := Ω) (p := r) m') :=
      ContinuousLinearMap.continuous _
    have ht_val : Tendsto (fun k ↦ Wkp.value (m' + 1) (v (ψ k)))
        atTop (𝓝 (Wkp.value m' vtilde)) := by
      have h1 : Tendsto (fun k ↦ Wkp.value m' (Wkp.lowerOrderL m' (v (ψ k))))
          atTop (𝓝 (Wkp.value m' vtilde)) := by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, Wkp.valueL_apply] using
          hcont_val.continuousAt.tendsto.comp hvtilde
      have h2 : (fun k ↦ Wkp.value m' (Wkp.lowerOrderL m' (v (ψ k)))) =
          fun k ↦ Wkp.value (m' + 1) (v (ψ k)) := funext fun k ↦ by
        rw [Wkp.lowerOrderL_apply, ← Wkp.value_succ m']
      rwa [h2] at h1
    have : Fact (1 ≤ r) := ⟨hr_lo⟩
    exact tendstoInMeasure_of_tendsto_Lp ht_val
  have hlim_Lq : TendstoInMeasure (volume.restrict (Ioo a b))
      (fun k x ↦ Wkp.value (m' + 1) (v (ψ k)) x) atTop (0 : ℝ → ℝ) := by
    have hreal : Tendsto (fun k ↦ intervalLpNorm q a b (Wkp.value (m' + 1) (v (ψ k))))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ intervalLpNorm_nonneg _ _ _ _) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine (hv_lq (ψ k)).trans (one_div_le_one_div_of_le (by positivity) ?_)
      have hk_le : k ≤ ψ k := hψ.id_le k
      exact_mod_cast Nat.succ_le_succ hk_le
    have hmem : ∀ k : ℕ,
        MemLp (Wkp.value (m' + 1) (v (ψ k))) q (volume.restrict (Ioo a b)) := fun k ↦ by
      simpa only [partialIter_zero] using
        memLp_partialIter_of_lt hab (Nat.succ_pos m') (v (ψ k)) q
    have heLp : Tendsto (fun k ↦ eLpNorm ((Wkp.value (m' + 1) (v (ψ k)) : ℝ → ℝ) - 0) q
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
      have hconv : (fun k ↦ eLpNorm ((Wkp.value (m' + 1) (v (ψ k)) : ℝ → ℝ) - 0) q
          (volume.restrict (Ioo a b))) =
          fun k ↦ ENNReal.ofReal (intervalLpNorm q a b (Wkp.value (m' + 1) (v (ψ k)))) := by
        ext k
        rw [sub_zero, intervalLpNorm_def, ENNReal.ofReal_toReal (hmem k).eLpNorm_ne_top]
      rw [hconv, ← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hq0 hq_hi heLp
  have hae_zero : (Wkp.value m' vtilde : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (0 : ℝ → ℝ) :=
    tendstoInMeasure_ae_unique hlim_Lr hlim_Lq
  have hvtilde_zero : vtilde = 0 := by
    have hv0 : Wkp.value m' vtilde = 0 :=
      Lp.ext (hae_zero.trans (Lp.coeFn_zero ℝ r (volume.restrict (Ioo a b))).symm)
    have hz0 : Wkp.value m' (0 : Wkp volume Ω r m') = 0 := by
      rw [← Wkp.valueL_apply, map_zero]
    exact Wkp.ext m' (hv0.trans hz0.symm)
  rw [hvtilde_zero, norm_zero, ← partialIterL_apply, map_zero, norm_zero, add_zero] at hlim_sum
  norm_num at hlim_sum

/-- Representative form of `HigherGagliardoNirenberg.ehring_interval_interpolation` for `u ∈ L^q(a,
b)`
represented by `w ∈ W^{m,r}(a, b)` (`Wkp.value m w =ᵐ u`). -/
theorem ehring_interval_interpolation_of_ae_eq {a b : ℝ} (hab : a < b) {q r : ℝ≥0∞}
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤) [Fact (1 ≤ r)]
    {m j : ℕ} (hj : j < m) :
    ∃ C > 0, ∀ {u : ℝ → ℝ}, MemLp u q (volume.restrict (Ioo a b)) →
      ∀ (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m),
      (Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u →
      intervalLpNorm r a b (partialIter m j (Nat.le_of_lt hj) w) ≤
        intervalLpNorm r a b (partialIter m m le_rfl w) + C * intervalLpNorm q a b u := by
  obtain ⟨C, hC, hmain⟩ := ehring_interval_interpolation hab hq_lo hq_hi hr_lo hr_hi hj
  refine ⟨C, hC, fun {u} _ w hw ↦ ?_⟩
  have hbound := hmain w
  rwa [intervalLpNorm_congr_ae hw] at hbound

/-- **Ehrling sum-norm control by top derivative and `L^q` value.** On `(a, b)` (`a < b`) with
`1 ≤ q, r < ∞` and `m : ℕ`, there exists `C > 0` such that every `u ∈ W^{m,r}(a, b)` satisfies
`sumNorm m u ≤ C * (‖u^{(m)}‖_{L^r(a,b)} + ‖u‖_{L^q(a,b)})`. -/
theorem exists_sumNorm_le_iteratedTop_add_value {a b : ℝ} (hab : a < b) {q r : ℝ≥0∞}
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤) [Fact (1 ≤ r)] (m : ℕ) :
    ∃ C > 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m,
      sumNorm m u ≤
        C * (intervalLpNorm r a b (partialIter m m le_rfl u) +
          intervalLpNorm q a b (Wkp.value m u)) := by
  have hex : ∀ j : Fin m, ∃ Cj > 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m,
      intervalLpNorm r a b (partialIter m j.1 (Nat.le_of_lt j.2) u) ≤
        intervalLpNorm r a b (partialIter m m le_rfl u) +
          Cj * intervalLpNorm q a b (Wkp.value m u) :=
    fun j ↦ ehring_interval_interpolation hab hq_lo hq_hi hr_lo hr_hi j.2
  choose Cfun _hCfun hbound using hex
  let C : ℝ := max ((m : ℝ) + 1) (∑ j : Fin m, Cfun j)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hCpos, fun u ↦ ?_⟩
  have hsum : sumNorm m u =
      (∑ j : Fin m, intervalLpNorm r a b (partialIter m j.1 (Nat.le_of_lt j.2) u)) +
        intervalLpNorm r a b (partialIter m m le_rfl u) := by
    have hterm : ∀ j : Fin m,
        ‖partialIter m (Fin.castSucc j).1 (Nat.lt_succ_iff.mp (Fin.castSucc j).2) u‖ =
          intervalLpNorm r a b (partialIter m j.1 (Nat.le_of_lt j.2) u) := fun j ↦
      (intervalLpNorm_eq_norm_Lp _).symm
    have htop : ‖partialIter m (Fin.last m).1 (Nat.lt_succ_iff.mp (Fin.last m).2) u‖ =
        intervalLpNorm r a b (partialIter m m le_rfl u) :=
      (intervalLpNorm_eq_norm_Lp _).symm
    rw [sumNorm_def, Fin.sum_univ_castSucc, htop, Finset.sum_congr rfl fun j _ ↦ hterm j]
  have hpart : ∑ j : Fin m, intervalLpNorm r a b (partialIter m j.1 (Nat.le_of_lt j.2) u) ≤
      (m : ℝ) * intervalLpNorm r a b (partialIter m m le_rfl u) +
        (∑ j : Fin m, Cfun j) * intervalLpNorm q a b (Wkp.value m u) := by
    calc
      ∑ j : Fin m, intervalLpNorm r a b (partialIter m j.1 (Nat.le_of_lt j.2) u)
          ≤ ∑ j : Fin m, (intervalLpNorm r a b (partialIter m m le_rfl u) +
              Cfun j * intervalLpNorm q a b (Wkp.value m u)) :=
            Finset.sum_le_sum fun j _ ↦ hbound j u
      _ = (m : ℝ) * intervalLpNorm r a b (partialIter m m le_rfl u) +
            (∑ j : Fin m, Cfun j) * intervalLpNorm q a b (Wkp.value m u) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.sum_mul]
  have hm_le : (m : ℝ) + 1 ≤ C := le_max_left _ _
  have hCsum_le : ∑ j : Fin m, Cfun j ≤ C := le_max_right _ _
  have hnn1 : 0 ≤ intervalLpNorm r a b (partialIter m m le_rfl u) :=
    intervalLpNorm_nonneg _ _ _ _
  have hnn2 : 0 ≤ intervalLpNorm q a b (Wkp.value m u) := intervalLpNorm_nonneg _ _ _ _
  nlinarith

/-- Representative form of `HigherGagliardoNirenberg.exists_sumNorm_le_iteratedTop_add_value` for `u
∈ L^q(a, b)`
represented by `w ∈ W^{m,r}(a, b)`. -/
theorem exists_sumNorm_le_iteratedTop_add_of_ae_eq {a b : ℝ} (hab : a < b) {q r : ℝ≥0∞}
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤) [Fact (1 ≤ r)] (m : ℕ) :
    ∃ C > 0, ∀ {u : ℝ → ℝ}, MemLp u q (volume.restrict (Ioo a b)) →
      ∀ (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m),
      (Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u →
      sumNorm m w ≤
        C * (intervalLpNorm r a b (partialIter m m le_rfl w) + intervalLpNorm q a b u) := by
  obtain ⟨C, hC, hmain⟩ := exists_sumNorm_le_iteratedTop_add_value hab hq_lo hq_hi hr_lo hr_hi m
  refine ⟨C, hC, fun {u} _ w hw ↦ ?_⟩
  have hbound := hmain w
  rwa [intervalLpNorm_congr_ae hw] at hbound

/-- **Ehrling Sobolev-norm control by top derivative and `L^q` value.** On `(a, b)` (`a < b`)
with `1 ≤ q, r < ∞` and `m : ℕ`, there exists `C > 0` such that every `u ∈ W^{m,r}(a, b)`
satisfies `‖u‖ ≤ C * (‖u^{(m)}‖_{L^r(a,b)} + ‖u‖_{L^q(a,b)})`. -/
theorem exists_wkp_norm_le_iteratedTop_add_value {a b : ℝ} (hab : a < b) {q r : ℝ≥0∞}
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤) [Fact (1 ≤ r)] (m : ℕ) :
    ∃ C > 0, ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m,
      ‖u‖ ≤
        C * (intervalLpNorm r a b (partialIter m m le_rfl u) +
          intervalLpNorm q a b (Wkp.value m u)) := by
  obtain ⟨C, hC, hsum⟩ := exists_sumNorm_le_iteratedTop_add_value hab hq_lo hq_hi hr_lo hr_hi m
  exact ⟨C, hC, fun u ↦ (norm_le_sumNorm m u).trans (hsum u)⟩

/-- Representative form of `HigherGagliardoNirenberg.exists_wkp_norm_le_iteratedTop_add_value` for
`u ∈ L^q(a, b)`
represented by `w ∈ W^{m,r}(a, b)`. -/
theorem exists_wkp_norm_le_iteratedTop_add_of_ae_eq {a b : ℝ} (hab : a < b) {q r : ℝ≥0∞}
    (hq_lo : 1 ≤ q) (hq_hi : q ≠ ⊤) (hr_lo : 1 ≤ r) (hr_hi : r ≠ ⊤) [Fact (1 ≤ r)] (m : ℕ) :
    ∃ C > 0, ∀ {u : ℝ → ℝ}, MemLp u q (volume.restrict (Ioo a b)) →
      ∀ (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ r m),
      (Wkp.value m w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u →
      ‖w‖ ≤
        C * (intervalLpNorm r a b (partialIter m m le_rfl w) + intervalLpNorm q a b u) := by
  obtain ⟨C, hC, hsum⟩ :=
    exists_sumNorm_le_iteratedTop_add_of_ae_eq hab hq_lo hq_hi hr_lo hr_hi m
  exact ⟨C, hC, fun hu w hw ↦ (norm_le_sumNorm m w).trans (hsum hu w hw)⟩

end EhrlingInterval

/-! ### Section 2: Quadratic higher-order scaling interpolation on bounded intervals -/

section QuadraticScaling

private lemma intervalLpNorm_sq_eq_integral_sq {a b : ℝ}
    (F : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    intervalLpNorm 2 a b F ^ 2 = ∫ x in Ioo a b, (F x) ^ 2 := by
  rw [intervalLpNorm_eq_norm_Lp, ← Lp.integral_norm_sq_eq_norm_sq F]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

private lemma integrableOn_sq_of_Lp2 {a b : ℝ}
    (F : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun x ↦ (F x) ^ 2) (Ioo a b) volume := by
  have hint := (Lp.memLp F).integrable_norm_pow two_ne_zero
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

private lemma quadratic_scaling_unsubdivided_two {a b : ℝ} (hab : a < b)
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ∫ x in Ioo a b, (partialIter 2 1 (by omega) w x) ^ 2 ≤
      384 * ((1 / (b - a) ^ 2) * (∫ x in Ioo a b, (Wkp.value 2 w x) ^ 2) +
        (b - a) ^ 2 * (∫ x in Ioo a b, (partialIter 2 2 le_rfl w x) ^ 2)) := by
  have hinterp := (interval_interpolation_two_one hab (p := 2) (q := 2) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) w).2
  have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hto] at hinterp
  have hexp1 : (2 : ℝ) - 1 + (1 / 2 - 1 / 2) = 1 := by norm_num
  have hexp2 : -(1 : ℝ) + (1 / 2 - 1 / 2) = -1 := by norm_num
  rw [hexp1, hexp2, Real.rpow_one, Real.rpow_neg_one] at hinterp
  have hconst : (8 * ((2 : ℝ) + 1) ^ (1 / (2 : ℝ))) ^ 2 = 192 := by
    have hsq3 : ((3 : ℝ) ^ (1 / (2 : ℝ))) ^ 2 = 3 := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num)]
    calc
      (8 * ((2 : ℝ) + 1) ^ (1 / (2 : ℝ))) ^ 2
          = 64 * (((3 : ℝ) ^ (1 / (2 : ℝ))) ^ 2) := by norm_num; ring
      _ = 64 * 3 := by rw [hsq3]
      _ = 192 := by norm_num
  let A : ℝ := (b - a) * intervalLpNorm 2 a b (partialIter 2 2 le_rfl w)
  let B : ℝ := (b - a)⁻¹ * intervalLpNorm 2 a b (Wkp.value 2 w)
  have hsq_le : intervalLpNorm 2 a b (partialIter 2 1 (by omega) w) ^ 2 ≤
      (8 * ((2 : ℝ) + 1) ^ (1 / (2 : ℝ)) * (A + B)) ^ 2 :=
    pow_le_pow_left₀ (intervalLpNorm_nonneg _ _ _ _) hinterp 2
  have hAB : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
    nlinarith [sq_nonneg (A - B)]
  rw [mul_pow, hconst] at hsq_le
  have h192 : intervalLpNorm 2 a b (partialIter 2 1 (by omega) w) ^ 2 ≤
      384 * (B ^ 2 + A ^ 2) := by
    nlinarith [hsq_le, hAB]
  rw [intervalLpNorm_sq_eq_integral_sq] at h192
  have hA2 : A ^ 2 = (b - a) ^ 2 * ∫ x in Ioo a b, (partialIter 2 2 le_rfl w x) ^ 2 := by
    dsimp only [A]
    rw [mul_pow, intervalLpNorm_sq_eq_integral_sq]
  have hB2 : B ^ 2 = (1 / (b - a) ^ 2) * ∫ x in Ioo a b, (Wkp.value 2 w x) ^ 2 := by
    dsimp only [B]
    rw [mul_pow, inv_pow, one_div, intervalLpNorm_sq_eq_integral_sq]
  rwa [hA2, hB2] at h192

private lemma subinterval_subset_Ioo {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    (i : Fin m) :
    Ioo (a + (i : ℝ) * ((b - a) / m)) (a + ((i : ℝ) + 1) * ((b - a) / m)) ⊆ Ioo a b := by
  let tildes : ℝ := (b - a) / m
  have hl : 0 < b - a := sub_pos.mpr hab
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have htildes : 0 ≤ tildes := (div_pos hl hm_pos).le
  intro x hx
  have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hi1_le : ((i : ℝ) + 1) ≤ m := by exact_mod_cast i.isLt
  have h1 : a ≤ a + (i : ℝ) * tildes := by nlinarith
  have h2 : a + ((i : ℝ) + 1) * tildes ≤ b := by
    calc
      a + ((i : ℝ) + 1) * tildes ≤ a + (m : ℝ) * tildes := by nlinarith
      _ = b := by dsimp only [tildes]; field_simp [hm_pos.ne']; ring
  exact ⟨h1.trans_lt hx.1, hx.2.trans_le h2⟩

private lemma sum_integral_subintervals {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b) volume) :
    ∑ i : Fin m,
        (∫ x in Ioo (a + (i : ℝ) * ((b - a) / m)) (a + ((i : ℝ) + 1) * ((b - a) / m)), f x) =
      ∫ x in Ioo a b, f x := by
  let tildes : ℝ := (b - a) / m
  have hl : 0 < b - a := sub_pos.mpr hab
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have htildes : 0 < tildes := div_pos hl hm_pos
  let I : Fin m → Set ℝ := fun i ↦ Ioo (a + (i : ℝ) * tildes) (a + ((i : ℝ) + 1) * tildes)
  have hsub : ∀ i : Fin m, I i ⊆ Ioo a b := subinterval_subset_Ioo hab hm
  have hdisj : Pairwise (Function.onFun Disjoint I) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij' : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Fin.lt_def.mp hlt
      have hmid : a + ((i : ℝ) + 1) * tildes ≤ a + (j : ℝ) * tildes := by nlinarith
      linarith [hxi.2, hxj.1]
    · have hji' : ((j : ℝ) + 1) ≤ i := by exact_mod_cast Fin.lt_def.mp hgt
      have hmid : a + ((j : ℝ) + 1) * tildes ≤ a + (i : ℝ) * tildes := by nlinarith
      linarith [hxj.2, hxi.1]
  have hsum_eq := integral_iUnion_fintype (fun _ ↦ measurableSet_Ioo) hdisj
    (fun i ↦ hf.mono_set (hsub i))
  have hae_set : (⋃ i : Fin m, I i) =ᵐ[volume] Ioo a b := by
    rw [ae_eq_set]
    constructor
    · have hemp : (⋃ i : Fin m, I i) \ Ioo a b = ∅ := by
        ext x
        simp only [Set.mem_sdiff, mem_iUnion, mem_empty_iff_false, iff_false, not_and, not_not]
        rintro ⟨i, hi⟩
        exact hsub i hi
      rw [hemp, measure_empty]
    · let pts : Set ℝ := (fun k : ℕ ↦ a + (k : ℝ) * tildes) '' (Finset.range (m + 1) : Set ℕ)
      have hpts_finite : pts.Finite := (Finset.finite_toSet _).image _
      have hcover : Ioo a b \ ⋃ i : Fin m, I i ⊆ pts := by
        intro x ⟨hxI, hxU⟩
        simp only [mem_iUnion, not_exists] at hxU
        have hx_nn : 0 ≤ (x - a) / tildes := div_nonneg (sub_nonneg.mpr hxI.1.le) htildes.le
        let k : ℕ := Nat.floor ((x - a) / tildes)
        have hk_le : (k : ℝ) ≤ (x - a) / tildes := Nat.floor_le hx_nn
        have hk_lt : (x - a) / tildes < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hkm : k < m := by
          have hk_lt_m : (k : ℝ) < m := by
            calc
              (k : ℝ) ≤ (x - a) / tildes := hk_le
              _ < (b - a) / tildes := div_lt_div_of_pos_right (by linarith [hxI.2]) htildes
              _ = m := by dsimp only [tildes]; field_simp [hm_pos.ne', hl.ne']
          exact_mod_cast hk_lt_m
        have hlo : a + (k : ℝ) * tildes ≤ x := by
          have := (le_div_iff₀ htildes).mp hk_le
          linarith
        have hhi : x < a + ((k : ℝ) + 1) * tildes := by
          have := (div_lt_iff₀ htildes).mp hk_lt
          linarith
        have hnot : ¬ (a + (k : ℝ) * tildes < x ∧ x < a + ((k : ℝ) + 1) * tildes) :=
          hxU ⟨k, hkm⟩
        have heq : a + (k : ℝ) * tildes = x := by
          rcases lt_or_eq_of_le hlo with hlt | heq
          · exact absurd ⟨hlt, hhi⟩ hnot
          · exact heq
        refine ⟨k, ?_, heq⟩
        simp only [Finset.mem_coe, Finset.mem_range]
        omega
      exact measure_mono_null hcover (hpts_finite.measure_zero volume)
  rw [← setIntegral_congr_set hae_set]
  exact hsum_eq.symm

private lemma quadratic_scaling_base_two {a b : ℝ} (hab : a < b) {σ : ℝ} (hσ : 0 < σ)
    (hσL : σ ≤ b - a) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ∫ x in Ioo a b, (partialIter 2 1 (by omega) u x) ^ 2 ≤
      1536 * ((1 / σ ^ 2) * (∫ x in Ioo a b, (Wkp.value 2 u x) ^ 2) +
        σ ^ 2 * (∫ x in Ioo a b, (partialIter 2 2 le_rfl u x) ^ 2)) := by
  have hl : 0 < b - a := sub_pos.mpr hab
  let m : ℕ := Nat.floor ((b - a) / σ)
  have hm : 1 ≤ m := Nat.le_floor (by exact_mod_cast (one_le_div hσ).mpr hσL)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let tildes : ℝ := (b - a) / m
  have htildes_pos : 0 < tildes := div_pos hl hm_pos
  have hσ_le : σ ≤ tildes := by
    have hfl : (m : ℝ) ≤ (b - a) / σ := Nat.floor_le (div_nonneg hl.le hσ.le)
    rw [le_div_iff₀ hm_pos]
    calc
      σ * m = m * σ := mul_comm _ _
      _ ≤ b - a := (le_div_iff₀ hσ).mp hfl
  have htildes_lt : tildes < 2 * σ := by
    have hlt : (b - a) / σ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm2 : (m : ℝ) + 1 ≤ 2 * m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hlt2 : (b - a) / σ < 2 * m := hlt.trans_le hm2
    rw [div_lt_iff₀ hσ] at hlt2
    dsimp only [tildes]
    rw [div_lt_iff₀ hm_pos]
    linarith
  let I : Fin m → Set ℝ := fun i ↦ Ioo (a + (i : ℝ) * tildes) (a + ((i : ℝ) + 1) * tildes)
  have hsub : ∀ i : Fin m, I i ⊆ Ioo a b := subinterval_subset_Ioo hab hm
  have hsubinterval : ∀ i : Fin m,
      ∫ x in I i, (partialIter 2 1 (by omega) u x) ^ 2 ≤
        1536 * ((1 / σ ^ 2) * (∫ x in I i, (Wkp.value 2 u x) ^ 2) +
          σ ^ 2 * (∫ x in I i, (partialIter 2 2 le_rfl u x) ^ 2)) := by
    intro i
    let ai : ℝ := a + (i : ℝ) * tildes
    let bi : ℝ := a + ((i : ℝ) + 1) * tildes
    have hi_lt : ai < bi := by dsimp only [ai, bi]; linarith
    have hlen : bi - ai = tildes := by dsimp only [ai, bi]; ring
    have hmaps : MapsTo (fun x : ℝ ↦ 1 * x + 0)
        (⟨Ioo ai bi, isOpen_Ioo⟩ : Opens ℝ) (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) := by
      intro x hx
      simp only [Opens.coe_mk, one_mul, add_zero]
      exact hsub i hx
    obtain ⟨vi, hvi⟩ := exists_comp_affine_of_wkp 2 one_ne_zero 0 hmaps u
    have hvi_eq : ∀ (k : ℕ) (hk : k ≤ 2),
        ∫ x in Ioo ai bi, (partialIter 2 k hk vi x) ^ 2 =
          ∫ x in Ioo ai bi, (partialIter 2 k hk u x) ^ 2 := fun k hk ↦ by
      refine integral_congr_ae ?_
      filter_upwards [hvi k hk] with x hx
      simp only [one_pow, one_mul, add_zero] at hx
      rw [hx]
    have hvi0 : ∫ x in Ioo ai bi, (Wkp.value 2 vi x) ^ 2 =
        ∫ x in Ioo ai bi, (Wkp.value 2 u x) ^ 2 := by
      rw [← partialIter_zero 2 (by omega) vi, ← partialIter_zero 2 (by omega) u]
      exact hvi_eq 0 (by omega)
    have hvi1 := hvi_eq 1 (by omega)
    have hvi2 := hvi_eq 2 le_rfl
    have hbd := quadratic_scaling_unsubdivided_two hi_lt vi
    rw [hlen, hvi0, hvi1, hvi2] at hbd
    have hinv_le : 1 / tildes ^ 2 ≤ 1 / σ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hσ) (pow_le_pow_left₀ hσ.le hσ_le 2)
    have hsq_le : tildes ^ 2 ≤ 4 * σ ^ 2 := by
      have h1 : tildes ^ 2 ≤ (2 * σ) ^ 2 := pow_le_pow_left₀ htildes_pos.le htildes_lt.le 2
      linarith
    have hnn0 : 0 ≤ ∫ x in Ioo ai bi, (Wkp.value 2 u x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ x in Ioo ai bi, (partialIter 2 2 le_rfl u x) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hstep : (1 / tildes ^ 2) * (∫ x in Ioo ai bi, (Wkp.value 2 u x) ^ 2) +
          tildes ^ 2 * (∫ x in Ioo ai bi, (partialIter 2 2 le_rfl u x) ^ 2) ≤
        4 * ((1 / σ ^ 2) * (∫ x in Ioo ai bi, (Wkp.value 2 u x) ^ 2) +
          σ ^ 2 * (∫ x in Ioo ai bi, (partialIter 2 2 le_rfl u x) ^ 2)) := by
      have h1 : (1 / tildes ^ 2) * (∫ x in Ioo ai bi, (Wkp.value 2 u x) ^ 2) ≤
          4 * ((1 / σ ^ 2) * (∫ x in Ioo ai bi, (Wkp.value 2 u x) ^ 2)) := by
        have h1a : (1 / tildes ^ 2) * (∫ x in Ioo ai bi, (Wkp.value 2 u x) ^ 2) ≤
            (1 / σ ^ 2) * (∫ x in Ioo ai bi, (Wkp.value 2 u x) ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_le hnn0
        have h1b : 0 ≤ (1 / σ ^ 2) * (∫ x in Ioo ai bi, (Wkp.value 2 u x) ^ 2) :=
          mul_nonneg (by positivity) hnn0
        linarith
      have h2 : tildes ^ 2 * (∫ x in Ioo ai bi, (partialIter 2 2 le_rfl u x) ^ 2) ≤
          4 * (σ ^ 2 * (∫ x in Ioo ai bi, (partialIter 2 2 le_rfl u x) ^ 2)) := by
        calc
          tildes ^ 2 * (∫ x in Ioo ai bi, (partialIter 2 2 le_rfl u x) ^ 2)
              ≤ (4 * σ ^ 2) * (∫ x in Ioo ai bi, (partialIter 2 2 le_rfl u x) ^ 2) :=
                mul_le_mul_of_nonneg_right hsq_le hnn2
          _ = 4 * (σ ^ 2 * (∫ x in Ioo ai bi, (partialIter 2 2 le_rfl u x) ^ 2)) := by ring
      linarith
    have hbd' : ∫ x in I i, (partialIter 2 1 (by omega) u x) ^ 2 ≤
        384 * (4 * ((1 / σ ^ 2) * (∫ x in I i, (Wkp.value 2 u x) ^ 2) +
          σ ^ 2 * (∫ x in I i, (partialIter 2 2 le_rfl u x) ^ 2))) :=
      hbd.trans (mul_le_mul_of_nonneg_left hstep (by norm_num))
    linarith
  have hsum_all := Finset.sum_le_sum fun (i : Fin m) (_ : i ∈ Finset.univ) ↦ hsubinterval i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  have hI_eq : ∀ (f : ℝ → ℝ), IntegrableOn f (Ioo a b) volume →
      ∑ i : Fin m, (∫ x in I i, f x) = ∫ x in Ioo a b, f x :=
    fun f hf ↦ sum_integral_subintervals hab hm hf
  rw [hI_eq _ (integrableOn_sq_of_Lp2 _), hI_eq _ (integrableOn_sq_of_Lp2 _),
    hI_eq _ (integrableOn_sq_of_Lp2 _)] at hsum_all
  exact hsum_all

private lemma quadratic_scaling_step {n : ℕ} (hn : 2 ≤ n) {C₂ : ℝ} (hC₂ : 1 < C₂)
    (ih : ∀ {a b : ℝ}, a < b → ∀ {σ : ℝ}, 0 < σ → σ ≤ b - a →
      ∀ (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n),
        ∫ x in Ioo a b, (partialIter n (n - 1) (Nat.sub_le n 1) w x) ^ 2 ≤
          C₂ * ((1 / σ ^ (2 * n - 2)) * (∫ x in Ioo a b, (Wkp.value n w x) ^ 2) +
            σ ^ 2 * (∫ x in Ioo a b, (partialIter n n le_rfl w x) ^ 2))) :
    ∃ C' > (1 : ℝ), ∀ {a b : ℝ}, a < b → ∀ {σ : ℝ}, 0 < σ → σ ≤ b - a →
      ∀ (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (n + 1)),
        ∫ x in Ioo a b, (partialIter (n + 1) n (Nat.le_succ n) u x) ^ 2 ≤
          C' * ((1 / σ ^ (2 * (n + 1) - 2)) * (∫ x in Ioo a b, (Wkp.value (n + 1) u x) ^ 2) +
            σ ^ 2 * (∫ x in Ioo a b, (partialIter (n + 1) (n + 1) le_rfl u x) ^ 2)) := by
  let C₃ : ℝ := 1536
  have hC₃ : 1 < C₃ := by norm_num [C₃]
  let C' : ℝ := 2 ^ n * C₂ ^ n * C₃ ^ n
  have hC' : 1 < C' := by
    have h2n : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have hC2n : 1 < C₂ ^ n := one_lt_pow₀ hC₂ (by omega)
    have hC3n : 1 < C₃ ^ n := one_lt_pow₀ hC₃ (by omega)
    dsimp only [C']
    calc
      (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ < 2 ^ n * C₂ ^ n * C₃ ^ n := by
        have h1 : 1 < 2 ^ n * C₂ ^ n := by nlinarith
        have h2 : 0 < 2 ^ n * C₂ ^ n := by positivity
        nlinarith
  refine ⟨C', hC', fun {a b} hab {σ₁} hσ₁ hσ₁L u ↦ ?_⟩
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let f : Fin 3 → ℝ → ℝ :=
    ![partialIter (n + 1) (n - 1) (by omega) u,
      partialIter (n + 1) n (Nat.le_succ n) u,
      partialIter (n + 1) (n + 1) le_rfl u]
  have hf : ∀ j : Fin 3, MemLp (f j) 2 (volume.restrict (Ioo a b)) := fun j ↦ by
    fin_cases j <;> exact Lp.memLp _
  have hd : ∀ j : Fin 2, HasWeakLineDerivOn volume Ω (f j.castSucc) (f j.succ) 1 := fun j ↦ by
    fin_cases j
    · have hw := hasWeakLineDerivOn_partialIter (n + 1) (n - 1) (by omega) u
      rwa [partialIter_congr (by omega : n - 1 + 1 = n) _ _ u] at hw
    · exact hasWeakLineDerivOn_partialIter (n + 1) n (by omega) u
  obtain ⟨v, hv, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin 2 f hf hd
  have hv0 : ∫ x in Ioo a b, (Wkp.value 2 v x) ^ 2 =
      ∫ x in Ioo a b, (partialIter (n + 1) (n - 1) (by omega) u x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hv 0] with x hx
    simp only [Fin.val_zero, partialIter_zero, f, Matrix.cons_val_zero] at hx
    rw [hx]
  have hv1 : ∫ x in Ioo a b, (partialIter 2 1 (by omega) v x) ^ 2 =
      ∫ x in Ioo a b, (partialIter (n + 1) n (Nat.le_succ n) u x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hv 1] with x hx
    simp only [Fin.val_one, f, Matrix.cons_val_one, Matrix.cons_val_zero] at hx
    rw [hx]
  have hv2 : ∫ x in Ioo a b, (partialIter 2 2 le_rfl v x) ^ 2 =
      ∫ x in Ioo a b, (partialIter (n + 1) (n + 1) le_rfl u x) ^ 2 := by
    refine integral_congr_ae ?_
    have hv2' : (partialIter 2 2 le_rfl v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        partialIter (n + 1) (n + 1) le_rfl u := hv 2
    filter_upwards [hv2'] with x hx
    rw [hx]
  have hbase := quadratic_scaling_base_two hab hσ₁ hσ₁L v
  rw [hv0, hv1, hv2] at hbase
  let w : Wkp volume Ω 2 n := Wkp.lowerOrder n u
  have hden_gt : 1 < 2 * C₂ * C₃ := by nlinarith
  have hsqrt_gt : 1 < Real.sqrt (2 * C₂ * C₃) :=
    (Real.lt_sqrt zero_le_one).mpr (by norm_num; exact hden_gt)
  let σ₂ : ℝ := σ₁ / Real.sqrt (2 * C₂ * C₃)
  have hσ₂_pos : 0 < σ₂ := div_pos hσ₁ (by positivity)
  have hσ₂_lt : σ₂ < σ₁ := div_lt_self hσ₁ hsqrt_gt
  have hσ₂L : σ₂ ≤ b - a := hσ₂_lt.le.trans hσ₁L
  have hih := ih hab hσ₂_pos hσ₂L w
  have hw0 : Wkp.value n w = Wkp.value (n + 1) u := (Wkp.value_succ n u).symm
  have hw_lo : partialIter n (n - 1) (Nat.sub_le n 1) w =
      partialIter (n + 1) (n - 1) (by omega) u :=
    (partialIter_lowerOrder n (n - 1) (Nat.sub_le n 1) u).symm
  have hw_top : partialIter n n le_rfl w =
      partialIter (n + 1) n (Nat.le_succ n) u :=
    (partialIter_lowerOrder n n le_rfl u).symm
  rw [hw0, hw_lo, hw_top] at hih
  let I₀ : ℝ := ∫ x in Ioo a b, (Wkp.value (n + 1) u x) ^ 2
  let I_n : ℝ := ∫ x in Ioo a b, (partialIter (n + 1) n (Nat.le_succ n) u x) ^ 2
  let I_top : ℝ := ∫ x in Ioo a b, (partialIter (n + 1) (n + 1) le_rfl u x) ^ 2
  have hI_top_nn : 0 ≤ I_top := integral_nonneg fun _ ↦ sq_nonneg _
  have hσ₂_sq : σ₂ ^ 2 = σ₁ ^ 2 / (2 * C₂ * C₃) := by
    dsimp only [σ₂]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hcomb : I_n ≤
      C₃ * ((1 / σ₁ ^ 2) * (C₂ * ((1 / σ₂ ^ (2 * n - 2)) * I₀ + σ₂ ^ 2 * I_n)) +
        σ₁ ^ 2 * I_top) :=
    hbase.trans (by gcongr)
  have hcancel : C₃ * ((1 / σ₁ ^ 2) * (C₂ * (σ₂ ^ 2 * I_n))) = (1 / 2) * I_n := by
    rw [hσ₂_sq]
    field_simp [hσ₁.ne', hC₂.ne', hC₃]
  have hhalf : (1 / 2) * I_n ≤
      (C₂ * C₃ / (σ₁ ^ 2 * σ₂ ^ (2 * n - 2))) * I₀ + C₃ * σ₁ ^ 2 * I_top := by
    have hre : C₃ * ((1 / σ₁ ^ 2) * (C₂ * ((1 / σ₂ ^ (2 * n - 2)) * I₀ + σ₂ ^ 2 * I_n)) +
          σ₁ ^ 2 * I_top) =
        (C₂ * C₃ / (σ₁ ^ 2 * σ₂ ^ (2 * n - 2))) * I₀ +
          C₃ * ((1 / σ₁ ^ 2) * (C₂ * (σ₂ ^ 2 * I_n))) + C₃ * σ₁ ^ 2 * I_top := by
      ring
    rw [hre, hcancel] at hcomb
    linarith
  have hpow_eq : σ₁ ^ 2 * σ₂ ^ (2 * n - 2) = σ₁ ^ (2 * (n + 1) - 2) / (2 * C₂ * C₃) ^ (n - 1) := by
    have h2n2 : 2 * n - 2 = 2 * (n - 1) := by omega
    have h2n2' : 2 + 2 * (n - 1) = 2 * (n + 1) - 2 := by omega
    rw [h2n2, pow_mul, hσ₂_sq, div_pow, ← pow_mul, ← mul_div_assoc, ← pow_add, h2n2']
  have hcoeff0 : 2 * (C₂ * C₃ / (σ₁ ^ 2 * σ₂ ^ (2 * n - 2))) =
      C' * (1 / σ₁ ^ (2 * (n + 1) - 2)) := by
    rw [hpow_eq]
    have hexp : 1 + (n - 1) = n := by omega
    have hpow_comb : (2 * C₂ * C₃) * (2 * C₂ * C₃) ^ (n - 1) = C' := by
      calc
        (2 * C₂ * C₃) * (2 * C₂ * C₃) ^ (n - 1)
            = (2 * C₂ * C₃) ^ (1 + (n - 1)) := by rw [pow_add, pow_one]
        _ = (2 * C₂ * C₃) ^ n := by rw [hexp]
        _ = C' := by dsimp only [C']; rw [mul_pow, mul_pow]
    let p : ℝ := σ₁ ^ (2 * (n + 1) - 2)
    change 2 * (C₂ * C₃ / (p / (2 * C₂ * C₃) ^ (n - 1))) = C' * (1 / p)
    rw [← hpow_comb]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hcoeff_top : 2 * C₃ ≤ C' := by
    have h2_le : (2 : ℝ) ≤ 2 ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n)
    have hC2_le : (1 : ℝ) ≤ C₂ ^ n := one_le_pow₀ hC₂.le
    have hC3_le : C₃ ≤ C₃ ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ hC₃.le (by omega : 1 ≤ n)
    dsimp only [C']
    calc
      2 * C₃ = 2 * 1 * C₃ := by ring
      _ ≤ 2 ^ n * C₂ ^ n * C₃ ^ n := by gcongr
  have hhalf2 : I_n ≤
      2 * (C₂ * C₃ / (σ₁ ^ 2 * σ₂ ^ (2 * n - 2))) * I₀ + (2 * C₃) * (σ₁ ^ 2 * I_top) := by
    linarith [hhalf]
  rw [hcoeff0] at hhalf2
  have hI_top_le : (2 * C₃) * (σ₁ ^ 2 * I_top) ≤ C' * (σ₁ ^ 2 * I_top) :=
    mul_le_mul_of_nonneg_right hcoeff_top (mul_nonneg (sq_nonneg _) hI_top_nn)
  calc
    I_n ≤ C' * (1 / σ₁ ^ (2 * (n + 1) - 2)) * I₀ + C' * (σ₁ ^ 2 * I_top) := by linarith
    _ = C' * ((1 / σ₁ ^ (2 * (n + 1) - 2)) * I₀ + σ₁ ^ 2 * I_top) := by ring

private lemma quadratic_scaling_interpolation_interval_aux {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > (1 : ℝ), ∀ {a b : ℝ}, a < b → ∀ {σ : ℝ}, 0 < σ → σ ≤ b - a →
      ∀ (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n),
        ∫ x in Ioo a b, (partialIter n (n - 1) (Nat.sub_le n 1) u x) ^ 2 ≤
          C * ((1 / σ ^ (2 * n - 2)) * (∫ x in Ioo a b, (Wkp.value n u x) ^ 2) +
            σ ^ 2 * (∫ x in Ioo a b, (partialIter n n le_rfl u x) ^ 2)) := by
  induction n, hn using Nat.le_induction with
  | base =>
      refine ⟨1536, by norm_num, fun {a b} hab {σ} hσ hσL u ↦ ?_⟩
      simpa only [show (2 : ℕ) - 1 = 1 from rfl, show 2 * 2 - 2 = 2 from rfl] using
        quadratic_scaling_base_two hab hσ hσL u
  | succ k hk ih =>
      obtain ⟨C₂, hC₂, hih⟩ := ih
      obtain ⟨C', hC', hstep⟩ := quadratic_scaling_step hk hC₂ hih
      refine ⟨C', hC', fun {a b} hab {σ} hσ hσL u ↦ ?_⟩
      have hcongr : partialIter (k + 1) ((k + 1) - 1) (Nat.sub_le (k + 1) 1) u =
          partialIter (k + 1) k (Nat.le_succ k) u :=
        partialIter_congr (Nat.add_sub_cancel k 1) _ _ u
      rw [hcongr]
      exact hstep hab hσ hσL u

/-- **Quadratic Higher-Order Scaling Interpolation on Bounded Intervals.** For every integer
`n ≥ 2`, there exists `c ∈ (0, 1)` depending only on `n` such that for every bounded open interval
`(a, b) ⊆ ℝ` (`a < b`), every scale `0 < σ ≤ b - a`, and every `u ∈ W^{n,2}(a, b)`,
`c ∫_a^b (u^{(n-1)})^2 ≤ σ^{-(2n-2)} ∫_a^b u^2 + σ^2 ∫_a^b (u^{(n)})^2`. -/
theorem quadratic_scaling_interpolation_interval {n : ℕ} (hn : 2 ≤ n) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ {a b : ℝ}, a < b → ∀ {σ : ℝ}, 0 < σ → σ ≤ b - a →
      ∀ (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n),
        c * ∫ x in Ioo a b, (partialIter n (n - 1) (Nat.sub_le n 1) u x) ^ 2 ≤
          (1 / σ ^ (2 * n - 2)) * (∫ x in Ioo a b, (Wkp.value n u x) ^ 2) +
            σ ^ 2 * (∫ x in Ioo a b, (partialIter n n le_rfl u x) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := quadratic_scaling_interpolation_interval_aux hn
  have hC_pos : 0 < C := zero_lt_one.trans hC
  refine ⟨C⁻¹, ⟨inv_pos.mpr hC_pos, inv_lt_one_of_one_lt₀ hC⟩, fun {a b} hab {σ} hσ hσL u ↦ ?_⟩
  rw [← le_div_iff₀' (inv_pos.mpr hC_pos), div_inv_eq_mul, mul_comm _ C]
  exact hbound hab hσ hσL u

end QuadraticScaling

/-! ### Section 3: Active positive and sharpness witnesses -/

section Witnesses

private lemma exists_wkp_of_contDiff_Ioo (a b : ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ n g) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n,
      ∀ (j : ℕ) (hj : j ≤ n),
        partialIter n j hj u =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv j g := by
  let f : Fin (n + 1) → ℝ → ℝ := fun j ↦ iteratedDeriv j.1 g
  have hf : ∀ j : Fin (n + 1), MemLp (f j) 2 (volume.restrict (Ioo a b)) := fun j ↦
    ((hg.continuous_iteratedDeriv j.1 (by exact_mod_cast (by omega : j.1 ≤ n))).continuousOn :
      ContinuousOn (f j) (Icc a b)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hd : ∀ j : Fin n,
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (f j.castSucc) (f j.succ) 1 := fun j ↦ by
    have hdiff := hg.differentiable_iteratedDeriv j.1 (by exact_mod_cast j.isLt)
    have hcont := hg.continuous_iteratedDeriv j.1 (by exact_mod_cast (by omega : j.1 ≤ n))
    have hcont1 := hg.continuous_iteratedDeriv (j.1 + 1)
      (by exact_mod_cast (by omega : j.1 + 1 ≤ n))
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hcont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hcont1.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ ?_
    have hda := (hdiff x).hasDerivAt
    rw [← iteratedDeriv_succ (n := j.1) (f := g)] at hda
    simpa only [f, Fin.val_castSucc, Fin.val_succ, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using hda.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨u, hu, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin n f hf hd
  exact ⟨u, fun j hj ↦ hu ⟨j, Nat.lt_succ_of_le hj⟩⟩

private lemma integral_sq_Ioo_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (F : Lp ℝ 2 (volume.restrict (Ioo a b))) {g : ℝ → ℝ}
    (hF : (F : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g) :
    ∫ x in Ioo a b, (F x) ^ 2 = ∫ x in a..b, g x ^ 2 := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hF] with x hx
  rw [hx]

private lemma intervalLpNorm_sq_witness_values :
    ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      u ≠ 0 ∧
      ∫ x in Ioo (0 : ℝ) 1, (Wkp.value 2 u x) ^ 2 = 1 / 5 ∧
      ∫ x in Ioo (0 : ℝ) 1, (partialIter 2 1 (by omega) u x) ^ 2 = 4 / 3 ∧
      ∫ x in Ioo (0 : ℝ) 1, (partialIter 2 2 le_rfl u x) ^ 2 = 4 ∧
      intervalLpNorm 2 0 1 (Wkp.value 2 u) = Real.sqrt (1 / 5) ∧
      intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) u) = Real.sqrt (4 / 3) ∧
      intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) = 2 := by
  obtain ⟨u, hune, hu0, hu1, hu2, -⟩ := exists_wkp_sq_Ioo_two
  have hi0 : ∫ x in Ioo (0 : ℝ) 1, (Wkp.value 2 u x) ^ 2 = 1 / 5 := by
    rw [← partialIter_zero 2 (by omega) u,
      integral_sq_Ioo_eq_intervalIntegral (by norm_num) _ hu0]
    rw [show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x : ℝ ↦ x ^ 4 from funext fun _ ↦ by ring,
      integral_pow]
    norm_num
  have hi1 : ∫ x in Ioo (0 : ℝ) 1, (partialIter 2 1 (by omega) u x) ^ 2 = 4 / 3 := by
    rw [integral_sq_Ioo_eq_intervalIntegral (by norm_num) _ hu1]
    rw [show (fun x : ℝ ↦ (2 * x) ^ 2) = fun x : ℝ ↦ 4 * x ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hi2 : ∫ x in Ioo (0 : ℝ) 1, (partialIter 2 2 le_rfl u x) ^ 2 = 4 := by
    rw [integral_sq_Ioo_eq_intervalIntegral (by norm_num) _ hu2, intervalIntegral.integral_const]
    norm_num
  have hn0 : intervalLpNorm 2 0 1 (Wkp.value 2 u) = Real.sqrt (1 / 5) := by
    rw [← Real.sqrt_sq (intervalLpNorm_nonneg 2 0 1 _), intervalLpNorm_sq_eq_integral_sq, hi0]
  have hn1 : intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) u) = Real.sqrt (4 / 3) := by
    rw [← Real.sqrt_sq (intervalLpNorm_nonneg 2 0 1 _), intervalLpNorm_sq_eq_integral_sq, hi1]
  have hn2 : intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) = 2 := by
    rw [← Real.sqrt_sq (intervalLpNorm_nonneg 2 0 1 _), intervalLpNorm_sq_eq_integral_sq, hi2,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨u, hune, hi0, hi1, hi2, hn0, hn1, hn2⟩

/-- **Active positive witness for Ehrling interval interpolation:** on `(0, 1)`, the quadratic
`u(x) = x ^ 2` gives a nontrivial `u ∈ W^{2,2}(0, 1)` with exact norms `√(1 / 5)`, `√(4 / 3)`,
and `2`, satisfying both `HigherGagliardoNirenberg.ehring_interval_interpolation` and
`HigherGagliardoNirenberg.exists_sumNorm_le_iteratedTop_add_value`. -/
theorem exists_wkp_sq_Ioo_ehring_witness :
    ∃ (C Csum : ℝ) (u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2),
      0 < C ∧ 0 < Csum ∧ u ≠ 0 ∧
      intervalLpNorm 2 0 1 (Wkp.value 2 u) = Real.sqrt (1 / 5) ∧
      intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) u) = Real.sqrt (4 / 3) ∧
      intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) = 2 ∧
      intervalLpNorm 2 0 1 (partialIter 2 1 (by omega) u) ≤
        intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) +
          C * intervalLpNorm 2 0 1 (Wkp.value 2 u) ∧
      sumNorm 2 u ≤
        Csum * (intervalLpNorm 2 0 1 (partialIter 2 2 le_rfl u) +
          intervalLpNorm 2 0 1 (Wkp.value 2 u)) := by
  obtain ⟨u, hune, -, -, -, hn0, hn1, hn2⟩ := intervalLpNorm_sq_witness_values
  obtain ⟨C, hC, hEhr⟩ := ehring_interval_interpolation (a := (0 : ℝ)) (b := 1)
    (by norm_num) (q := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (m := 2) (j := 1) (by omega)
  obtain ⟨Csum, hCsum, hSum⟩ := exists_sumNorm_le_iteratedTop_add_value (a := (0 : ℝ)) (b := 1)
    (by norm_num) (q := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
  exact ⟨C, Csum, u, hC, hCsum, hune, hn0, hn1, hn2, hEhr u, hSum u⟩

/-- **Active positive witness for quadratic scaling interpolation:** on `(0, 1)` at order
`n = 2` and scale `σ = 1 / 2`, the quadratic `u(x) = x ^ 2` gives a nontrivial element of
`W^{2,2}(0, 1)` with exact squared `L²` norms `1 / 5`, `4 / 3`, and `4`, satisfying
`HigherGagliardoNirenberg.quadratic_scaling_interpolation_interval`. -/
theorem exists_wkp_sq_Ioo_quadratic_scaling_witness :
    ∃ (c : ℝ) (u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2),
      c ∈ Ioo (0 : ℝ) 1 ∧ u ≠ 0 ∧
      ∫ x in Ioo (0 : ℝ) 1, (Wkp.value 2 u x) ^ 2 = 1 / 5 ∧
      ∫ x in Ioo (0 : ℝ) 1, (partialIter 2 1 (by omega) u x) ^ 2 = 4 / 3 ∧
      ∫ x in Ioo (0 : ℝ) 1, (partialIter 2 2 le_rfl u x) ^ 2 = 4 ∧
      c * ∫ x in Ioo (0 : ℝ) 1, (partialIter 2 1 (Nat.sub_le 2 1) u x) ^ 2 ≤
        (1 / (1 / 2 : ℝ) ^ (2 * 2 - 2)) * (∫ x in Ioo (0 : ℝ) 1, (Wkp.value 2 u x) ^ 2) +
          (1 / 2 : ℝ) ^ 2 * (∫ x in Ioo (0 : ℝ) 1, (partialIter 2 2 le_rfl u x) ^ 2) := by
  obtain ⟨u, hune, hi0, hi1, hi2, -, -, -⟩ := intervalLpNorm_sq_witness_values
  obtain ⟨c, hc, hquad⟩ := quadratic_scaling_interpolation_interval (n := 2) le_rfl
  exact ⟨c, u, hc, hune, hi0, hi1, hi2,
    hquad (a := 0) (b := 1) (by norm_num) (σ := 1 / 2) (by norm_num) (by norm_num) u⟩

/-- **Sharpness witness 1 (interval dependence in `ehring_interval_interpolation`):**
testing `u(x) = x` on `(0, ε)` (`ε > 0`) shows that no constant `C` in
`HigherGagliardoNirenberg.ehring_interval_interpolation` can hold uniformly over all bounded open
intervals. -/
theorem not_exists_ehring_uniform_on_intervals :
    ¬ ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ∀ u : Wkp volume ⟨Ioo (0 : ℝ) ε, isOpen_Ioo⟩ 2 2,
      intervalLpNorm 2 0 ε (partialIter 2 1 (by omega) u) ≤
        intervalLpNorm 2 0 ε (partialIter 2 2 le_rfl u) +
          C * intervalLpNorm 2 0 ε (Wkp.value 2 u) := by
  rintro ⟨C, hC⟩
  let C' : ℝ := max C 0 + 1
  have hC' : 0 < C' := by positivity
  let ε : ℝ := 1 / C'
  have hε : 0 < ε := by positivity
  obtain ⟨u, hu⟩ := exists_wkp_of_contDiff_Ioo 0 ε 2 (g := fun x : ℝ ↦ x) contDiff_id
  have hd1 : deriv (fun x : ℝ ↦ x) = fun _ ↦ (1 : ℝ) := deriv_id''
  have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ x) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  have hu0 : (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) ε)] fun x ↦ x := by
    rw [← partialIter_zero 2 (by omega) u]
    simpa only [iteratedDeriv_zero] using hu 0 (by omega)
  have hu1 : (partialIter 2 1 (by omega) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) ε)]
      fun _ ↦ 1 := by
    simpa only [iteratedDeriv_one, hd1] using hu 1 (by omega)
  have hu2 : (partialIter 2 2 le_rfl u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) ε)]
      fun _ ↦ 0 := by
    simpa only [hd2] using hu 2 le_rfl
  have hn1 : intervalLpNorm 2 0 ε (partialIter 2 1 (by omega) u) = Real.sqrt ε := by
    rw [← Real.sqrt_sq (intervalLpNorm_nonneg 2 0 ε _), intervalLpNorm_sq_eq_integral_sq,
      integral_sq_Ioo_eq_intervalIntegral hε.le _ hu1, intervalIntegral.integral_const]
    simp
  have hn2 : intervalLpNorm 2 0 ε (partialIter 2 2 le_rfl u) = 0 := by
    rw [intervalLpNorm_congr_ae hu2, intervalLpNorm_fun_zero]
  have hn0 : intervalLpNorm 2 0 ε (Wkp.value 2 u) = Real.sqrt (ε ^ 3 / 3) := by
    rw [← Real.sqrt_sq (intervalLpNorm_nonneg 2 0 ε _), intervalLpNorm_sq_eq_integral_sq,
      integral_sq_Ioo_eq_intervalIntegral hε.le _ hu0, integral_pow]
    norm_num
  have hbound := hC hε u
  rw [hn1, hn2, zero_add, hn0] at hbound
  have hsq : ε ≤ C' ^ 2 * (ε ^ 3 / 3) := by
    have h1 : Real.sqrt ε ≤ C' * Real.sqrt (ε ^ 3 / 3) :=
      hbound.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0])
        (Real.sqrt_nonneg _))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hε.le, mul_pow, Real.sq_sqrt (by positivity)] at h2
  have hval : C' ^ 2 * (ε ^ 3 / 3) = ε / 3 := by dsimp only [ε]; field_simp [hC'.ne']
  rw [hval] at hsq
  linarith

private lemma iteratedDeriv_pow_sub_one (n : ℕ) (x : ℝ) :
    iteratedDeriv (n - 1) (fun y : ℝ ↦ y ^ (n - 1)) x = (Nat.factorial (n - 1) : ℝ) := by
  have hpoly : (fun y : ℝ ↦ y ^ (n - 1)) = fun y ↦ (Polynomial.X ^ (n - 1) : Polynomial ℝ).eval y :=
    funext fun _ ↦ by simp
  rw [hpoly, iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_X_pow_eq_natCast_mul]
  simp [Nat.descFactorial_self]

private lemma iteratedDeriv_pow_sub_one_top (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ y ^ (n - 1)) x = 0 := by
  have h1 : iteratedDeriv (n - 1) (fun y : ℝ ↦ y ^ (n - 1)) =
      fun _ ↦ (Nat.factorial (n - 1) : ℝ) := funext (iteratedDeriv_pow_sub_one n)
  nth_rw 1 [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm]
  rw [iteratedDeriv_succ, h1, deriv_const]

/-- **Sharpness witness 2 (optimality of the `σ^{-(2n-2)}` exponent):** for every `n ≥ 2` and
every subcritical exponent `α < 2n - 2` (in particular `α = 0`), testing `u(x) = x ^ (n - 1)` on
`I = (0, σ)` (`σ ∈ (0, 1]`) shows that no constant `c > 0` can satisfy the inequality with
`σ^{-α}` in place of `σ^{-(2n-2)}`. -/
theorem not_exists_quadratic_scaling_subcritical_exponent {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α < (2 * n - 2 : ℕ)) :
    ¬ ∃ c > (0 : ℝ), ∀ {a b : ℝ}, a < b → ∀ {σ : ℝ}, 0 < σ → σ ≤ b - a →
      ∀ (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n),
        c * ∫ x in Ioo a b, (partialIter n (n - 1) (Nat.sub_le n 1) u x) ^ 2 ≤
          (1 / σ ^ α) * (∫ x in Ioo a b, (Wkp.value n u x) ^ 2) +
            σ ^ 2 * (∫ x in Ioo a b, (partialIter n n le_rfl u x) ^ 2) := by
  rintro ⟨c, hc, hbound⟩
  let deg : ℕ := n - 1
  let fac : ℝ := (Nat.factorial deg : ℝ)
  have hfac_pos : 0 < fac := by dsimp only [fac]; exact_mod_cast Nat.factorial_pos deg
  let expDiff : ℝ := ((2 * n - 2 : ℕ) : ℝ) - α
  have hexp_pos : 0 < expDiff := sub_pos.mpr hα
  let M : ℝ := c * fac ^ 2 * ((2 * deg + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by
    have h2d : (0 : ℝ) < (2 * deg + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (2 * deg)
    exact mul_pos (mul_pos hc (sq_pos_of_pos hfac_pos)) h2d
  let target : ℝ := min (1 / 2) (M / 2)
  have htarget_pos : 0 < target := lt_min (by norm_num) (half_pos hM_pos)
  have htarget_lt_M : target < M := (min_le_right _ _).trans_lt (half_lt_self hM_pos)
  let σ : ℝ := target ^ (1 / expDiff)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos htarget_pos _
  obtain ⟨u, hu⟩ := exists_wkp_of_contDiff_Ioo 0 σ n (contDiff_id.pow deg)
  have hu0 : (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) σ)] fun x ↦ x ^ deg := by
    rw [← partialIter_zero n (Nat.zero_le n) u]
    simpa only [iteratedDeriv_zero, id_eq] using hu 0 (Nat.zero_le n)
  have hu1 : (partialIter n (n - 1) (Nat.sub_le n 1) u : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) σ)] fun _ ↦ fac := by
    refine (hu (n - 1) (Nat.sub_le n 1)).trans (Eventually.of_forall fun x ↦ ?_)
    exact iteratedDeriv_pow_sub_one n x
  have hu2 : (partialIter n n le_rfl u : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) σ)] fun _ ↦ 0 := by
    refine (hu n le_rfl).trans (Eventually.of_forall fun x ↦ ?_)
    exact iteratedDeriv_pow_sub_one_top n (by omega) x
  have hi0 : ∫ x in Ioo (0 : ℝ) σ, (Wkp.value n u x) ^ 2 =
      σ ^ (2 * deg + 1) / ((2 * deg + 1 : ℕ) : ℝ) := by
    rw [integral_sq_Ioo_eq_intervalIntegral hσ_pos.le _ hu0]
    have hpow : (fun x : ℝ ↦ (x ^ deg) ^ 2) = fun x : ℝ ↦ x ^ (2 * deg) := by
      ext x; rw [← pow_mul, mul_comm]
    rw [hpow, integral_pow]
    norm_num
  have hi1 : ∫ x in Ioo (0 : ℝ) σ, (partialIter n (n - 1) (Nat.sub_le n 1) u x) ^ 2 =
      σ * fac ^ 2 := by
    rw [integral_sq_Ioo_eq_intervalIntegral hσ_pos.le _ hu1, intervalIntegral.integral_const]
    simp
  have hi2 : ∫ x in Ioo (0 : ℝ) σ, (partialIter n n le_rfl u x) ^ 2 = 0 := by
    rw [integral_sq_Ioo_eq_intervalIntegral hσ_pos.le _ hu2]
    simp
  have hbd := hbound hσ_pos hσ_pos (by linarith) u
  rw [hi0, hi1, hi2, mul_zero, add_zero] at hbd
  have hpow_deg : σ ^ (2 * deg + 1) = σ * σ ^ (2 * n - 2) := by
    have heq : 2 * deg + 1 = 1 + (2 * n - 2) := by omega
    rw [heq, pow_add, pow_one]
  rw [hpow_deg] at hbd
  have h2d_pos : (0 : ℝ) < ((2 * deg + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * deg)
  have hmul := mul_le_mul_of_nonneg_right hbd h2d_pos.le
  have hdiv := div_le_div_of_nonneg_right hmul hσ_pos.le
  have hM_le : M ≤ σ ^ (2 * n - 2) / σ ^ α := by
    have h1 : c * (σ * fac ^ 2) * ((2 * deg + 1 : ℕ) : ℝ) / σ = M := by
      dsimp only [M]; field_simp [hσ_pos.ne']
    have h2 : (1 / σ ^ α * (σ * σ ^ (2 * n - 2) / ((2 * deg + 1 : ℕ) : ℝ)) *
        ((2 * deg + 1 : ℕ) : ℝ)) / σ = σ ^ (2 * n - 2) / σ ^ α := by
      field_simp [hσ_pos.ne', h2d_pos.ne']
    rwa [h1, h2] at hdiv
  have hpow_sub : σ ^ (2 * n - 2) / σ ^ α = σ ^ expDiff := by
    rw [← Real.rpow_natCast σ (2 * n - 2), ← Real.rpow_sub hσ_pos]
  have hσ_exp : σ ^ expDiff = target := by
    dsimp only [σ]
    rw [← Real.rpow_mul htarget_pos.le, one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
  rw [hpow_sub, hσ_exp] at hM_le
  linarith

private lemma iteratedDeriv_sin_mul (freq : ℝ) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun y ↦ Real.sin (freq * y)) x =
        freq ^ k * Real.sin (freq * x + k * (Real.pi / 2))
  | 0, x => by simp
  | k + 1, x => by
      have hfn : iteratedDeriv k (fun y ↦ Real.sin (freq * y)) =
          fun y ↦ freq ^ k * Real.sin (freq * y + k * (Real.pi / 2)) :=
        funext (iteratedDeriv_sin_mul freq k)
      rw [iteratedDeriv_succ, hfn]
      have hda : HasDerivAt (fun y ↦ freq ^ k * Real.sin (freq * y + k * (Real.pi / 2)))
          (freq ^ k * (Real.cos (freq * x + k * (Real.pi / 2)) * freq)) x := by
        have h1 : HasDerivAt (fun y ↦ freq * y + k * (Real.pi / 2)) freq x := by
          simpa using ((hasDerivAt_id x).const_mul freq).add_const ((k : ℝ) * (Real.pi / 2))
        exact (h1.sin).const_mul (freq ^ k)
      rw [hda.deriv, ← Real.sin_add_pi_div_two]
      push_cast
      ring_nf

private lemma integral_sin_sq_two_pi_mul_add (k : ℕ) (hk : 1 ≤ k) (φ : ℝ) :
    ∫ x in (0 : ℝ)..1, (Real.sin (2 * Real.pi * k * x + φ)) ^ 2 = 1 / 2 := by
  let freq : ℝ := 2 * Real.pi * k
  have hfreq : freq ≠ 0 := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk'
  let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * (freq * x + φ)) / (4 * freq)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((Real.sin (freq * x + φ)) ^ 2) x := fun x _ ↦ by
    have harg : HasDerivAt (fun y ↦ 2 * (freq * y + φ)) (2 * freq) x := by
      have h1 : HasDerivAt (fun y ↦ freq * y + φ) freq x := by
        simpa using ((hasDerivAt_id x).const_mul freq).add_const φ
      simpa using h1.const_mul 2
    have hsin : HasDerivAt (fun y ↦ Real.sin (2 * (freq * y + φ)) / (4 * freq))
        (Real.cos (2 * (freq * x + φ)) * (2 * freq) / (4 * freq)) x :=
      (harg.sin).div_const (4 * freq)
    have hx : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have hsub := hx.sub hsin
    convert hsub using 1
    rw [Real.sin_sq_eq_half_sub]
    field_simp [hfreq]
    ring
  have hint : IntervalIntegrable (fun x ↦ (Real.sin (freq * x + φ)) ^ 2) volume 0 1 :=
    (((Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)).pow
      2).intervalIntegrable 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF10 : F 1 - F 0 = 1 / 2 := by
    dsimp only [F]
    have hper : Real.sin (2 * (freq * 1 + φ)) = Real.sin (2 * (freq * 0 + φ)) := by
      have heq : 2 * (freq * 1 + φ) = 2 * (freq * 0 + φ) + (2 * k : ℕ) * (2 * Real.pi) := by
        dsimp only [freq]
        push_cast
        ring
      rw [heq, Real.sin_add_nat_mul_two_pi]
    rw [hper]
    ring
  simpa only [freq] using hftc.trans hF10

/-- **Sharpness witness 3 (failure on a fixed interval `(0, 1)` without `σ^{-(2n-2)}`):**
for every `n ≥ 2`, testing `u_k(x) = sin (2π k x)` on the fixed interval `(0, 1)` shows that no
constant `c > 0` can satisfy `c ∫_0^1 (u^{(n-1)})^2 ≤ ∫_0^1 u^2 + σ^2 ∫_0^1 (u^{(n)})^2`
uniformly over `0 < σ ≤ 1`. -/
theorem not_exists_quadratic_scaling_fixed_unit_interval_without_scaling {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ c > (0 : ℝ), ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
      ∀ (u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 n),
        c * ∫ x in Ioo (0 : ℝ) 1, (partialIter n (n - 1) (Nat.sub_le n 1) u x) ^ 2 ≤
          (∫ x in Ioo (0 : ℝ) 1, (Wkp.value n u x) ^ 2) +
            σ ^ 2 * (∫ x in Ioo (0 : ℝ) 1, (partialIter n n le_rfl u x) ^ 2) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt
    (max 1 ((Real.sqrt (c / 2) + Real.sqrt (2 / c) + 1) / (2 * Real.pi)))
  have hk1 : 1 ≤ k := by
    have h1 : (1 : ℝ) < k := (le_max_left _ _).trans_lt hk
    exact_mod_cast h1.le
  let freq : ℝ := 2 * Real.pi * k
  have hfreq_gt_one : 1 < freq := by
    have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hpi : 3 < Real.pi := Real.pi_gt_three
    dsimp only [freq]
    nlinarith
  have hfreq_pos : 0 < freq := zero_lt_one.trans hfreq_gt_one
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hfreq_gt_sum : Real.sqrt (c / 2) + Real.sqrt (2 / c) + 1 < freq := by
    have h1 : (Real.sqrt (c / 2) + Real.sqrt (2 / c) + 1) / (2 * Real.pi) < k :=
      (le_max_right _ _).trans_lt hk
    simpa only [freq, mul_comm (2 * Real.pi) (k : ℝ)] using (div_lt_iff₀' h2pi_pos).mp h1
  have hsqrt1_lt : Real.sqrt (c / 2) < freq := by
    linarith [Real.sqrt_nonneg (2 / c)]
  have hsqrt2_lt : Real.sqrt (2 / c) < freq := by
    linarith [Real.sqrt_nonneg (c / 2)]
  let σ : ℝ := Real.sqrt (c / 2) / freq
  have hσ_pos : 0 < σ := div_pos (Real.sqrt_pos.mpr (by positivity)) hfreq_pos
  have hσ_le : σ ≤ 1 := (div_le_one hfreq_pos).mpr hsqrt1_lt.le
  have hcd : ContDiff ℝ n (fun x : ℝ ↦ Real.sin (freq * x)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
  obtain ⟨u, hu⟩ := exists_wkp_of_contDiff_Ioo 0 1 n hcd
  have hval_ae : (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ Real.sin (freq * x) := by
    rw [← partialIter_zero n (Nat.zero_le n) u]
    simpa only [iteratedDeriv_zero] using hu 0 (Nat.zero_le n)
  have hi0 : ∫ x in Ioo (0 : ℝ) 1, (Wkp.value n u x) ^ 2 = 1 / 2 := by
    rw [integral_sq_Ioo_eq_intervalIntegral (by norm_num) _ hval_ae]
    simpa only [freq, add_zero] using integral_sin_sq_two_pi_mul_add k hk1 0
  have hint_deriv : ∀ (j : ℕ) (hj : j ≤ n),
      ∫ x in Ioo (0 : ℝ) 1, (partialIter n j hj u x) ^ 2 = freq ^ (2 * j) * (1 / 2) := by
    intro j hj
    rw [integral_sq_Ioo_eq_intervalIntegral (by norm_num) _ (hu j hj)]
    have hfun : (fun x : ℝ ↦ (iteratedDeriv j (fun y ↦ Real.sin (freq * y)) x) ^ 2) =
        fun x : ℝ ↦ freq ^ (2 * j) * (Real.sin (freq * x + j * (Real.pi / 2))) ^ 2 := by
      ext x
      rw [iteratedDeriv_sin_mul, mul_pow, ← pow_mul, mul_comm j 2]
    rw [hfun, intervalIntegral.integral_const_mul]
    congr 1
    exact integral_sin_sq_two_pi_mul_add k hk1 (j * (Real.pi / 2))
  have hi_lo := hint_deriv (n - 1) (Nat.sub_le n 1)
  have hi_top := hint_deriv n le_rfl
  have hbd := hbound hσ_pos hσ_le u
  rw [hi0, hi_lo, hi_top] at hbd
  have hσ_sq : σ ^ 2 = (c / 2) / freq ^ 2 := by
    dsimp only [σ]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have h2n_eq : 2 * n = 2 + 2 * (n - 1) := by omega
  have h2n2_eq : 2 * (n - 1) = 2 * n - 2 := by omega
  have hrhs_term : σ ^ 2 * (freq ^ (2 * n) * (1 / 2)) = (c / 4) * freq ^ (2 * n - 2) := by
    let p : ℝ := freq ^ (2 * n - 2)
    have hp : freq ^ (2 * n) = freq ^ 2 * p := by
      dsimp only [p]
      nth_rw 1 [h2n_eq]
      rw [pow_add, h2n2_eq]
    rw [hσ_sq, hp]
    change (c / 2 / freq ^ 2) * (freq ^ 2 * p * (1 / 2)) = c / 4 * p
    field_simp [hfreq_pos.ne']
    ring
  rw [h2n2_eq, hrhs_term] at hbd
  have hc_freq_gt : 2 < c * freq ^ (2 * n - 2) := by
    have h2_lt : 2 / c < freq ^ 2 := by
      have hsq := pow_lt_pow_left₀ hsqrt2_lt (Real.sqrt_nonneg _) (by omega : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hcf2 : 2 < c * freq ^ 2 := by
      rwa [div_lt_iff₀ hc, mul_comm] at h2_lt
    have hpow_le : freq ^ 2 ≤ freq ^ (2 * n - 2) :=
      pow_le_pow_right₀ hfreq_gt_one.le (by omega : 2 ≤ 2 * n - 2)
    have hcf_le : c * freq ^ 2 ≤ c * freq ^ (2 * n - 2) :=
      mul_le_mul_of_nonneg_left hpow_le hc.le
    linarith
  linarith

end Witnesses

end HigherGagliardoNirenberg

end
