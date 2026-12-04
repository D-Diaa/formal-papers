/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Asymptotics.DeBruijnConjugate.Basic
public import Mathlib.Probability.IdentDistrib

import PaperLib.Probability.Independence.MarcinkiewiczZygmund
import Mathlib.Probability.BorelCantelli

/-!
# Converse Necessity for the Generalized Marcinkiewicz–Zygmund SLLN

This module establishes the second Borel–Cantelli converse necessity theorems for the generalized
De Bruijn and classical Marcinkiewicz–Zygmund strong laws of large numbers:

1. **Generalized De Bruijn necessity**: for any i.i.d. sequence `(X_k)_{k ∈ ℕ}`, index `α > 0`,
   and measurable De Bruijn conjugate pair `(L, Ltilde)` (with `L ≥ 0` on `[0, ∞)` and bounded
   above on compact intervals `[0, T]`), almost-sure convergence to `0` of
   `(∑_{i < n} X_i) / (n^{1/α} Ltilde(n^{1/α}))` forces finite generalized moment
   `𝔼[|X_0|^α L(|X_0|)^α] < ∞`.
2. **Contrapositive and classical `n^{1/α}` sharpness**: divergence of `𝔼[|X_0|^α L(|X_0|)^α]`
   (and in particular `𝔼[|X_0|^α] = ∞` when `L = Ltilde = 1`) rules out almost-sure convergence to
   `0` of the normalized partial sums.

## Main results

* `PaperLib.ProbabilityTheory.iIndepFun.`
    `integrable_rpow_mul_slowlyVarying_of_ae_tendsto_sum_range_div`:
  second Borel–Cantelli necessity of `𝔼[|X_0|^α L(|X_0|)^α] < ∞`.
* `PaperLib.ProbabilityTheory.iIndepFun.`
    `not_ae_tendsto_sum_range_div_of_isDeBruijnConjugate_of_not_integrable`:
  contrapositive necessity in the generalized Marcinkiewicz–Zygmund SLLN.
* `PaperLib.ProbabilityTheory.iIndepFun.integrable_rpow_of_ae_tendsto_sum_range_div_rpow`:
  necessity of `𝔼[|X_0|^α] < ∞` in the classical `n^{1/α}` Marcinkiewicz–Zygmund SLLN.
* `PaperLib.ProbabilityTheory.iIndepFun.not_ae_tendsto_sum_range_div_rpow_of_not_integrable`:
  sharpness of `𝔼[|X_0|^α] < ∞` in the classical `n^{1/α}` Marcinkiewicz–Zygmund SLLN.

## References

* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation* (1987), Cambridge University
  Press, Ch. 1 (Section 1.5.7, Theorem 1.5.13).
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, Ch. 4–5, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

Marcinkiewicz-Zygmund, strong law of large numbers, Borel-Cantelli, de Bruijn conjugate,
regular variation, heavy-tailed
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal Asymptotics

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Second Borel–Cantelli Converse Necessity -/

section ConverseNecessity

private lemma ae_tendsto_div_succ_of_ae_tendsto_sum_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {b b' : ℕ → ℝ} (hb_mono : Monotone b)
    (hb_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < b n) (hb_eq : b ~[atTop] b')
    (hb'_pos : ∀ᶠ n : ℕ in atTop, 0 < b' n)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / b' n)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X n ω / b (n + 1)) atTop (𝓝 0) := by
  have hrat : Tendsto (fun n : ℕ ↦ b' n / b n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_ge_atTop 1).mono fun _ hn ↦ (hb_pos hn).ne')).mp hb_eq.symm
  have hb_conv : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / b n)
      atTop (𝓝 0) := by
    filter_upwards [hconv] with ω hω
    have hmul : Tendsto (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, X i ω) / b' n * (b' n / b n)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hω.mul hrat
    refine hmul.congr' (hb'_pos.mono fun n hn ↦ ?_)
    dsimp only
    rw [div_mul_div_cancel₀ hn.ne']
  filter_upwards [hb_conv] with ω hω
  have h_zero : Tendsto (fun n : ℕ ↦
      (b n / b (n + 1)) * ((∑ i ∈ Finset.range n, X i ω) / b n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hω)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h_le1 : |b n / b (n + 1)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (hb_pos hn).le (hb_pos (by omega)).le),
        div_le_one (hb_pos (by omega))]
      exact hb_mono (Nat.le_succ n)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h_le1
  have hdiff : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range (n + 1), X i ω) / b (n + 1) -
        (b n / b (n + 1)) * ((∑ i ∈ Finset.range n, X i ω) / b n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_zero] using (hω.comp (tendsto_add_atTop_nat 1)).sub h_zero
  refine hdiff.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hbn_ne : b n ≠ 0 := (hb_pos hn).ne'
  dsimp only
  rw [Finset.sum_range_succ]
  field_simp [hbn_ne]
  ring

private lemma tsum_measure_abs_ge_lt_top_of_ae_tendsto_div_succ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) {b : ℕ → ℝ}
    (hb_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < b n)
    (hX_term : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X n ω / b (n + 1)) atTop (𝓝 0)) :
    (∑' n : ℕ, μ {ω | b (n + 1) ≤ |X 0 ω|}) < ⊤ := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let X' : ℕ → Ω → ℝ := fun k ↦ (hident k).aemeasurable_fst.mk (X k)
  have hX'_meas (k : ℕ) : Measurable (X' k) := (hident k).aemeasurable_fst.measurable_mk
  have hX'_eq (k : ℕ) : X' k =ᵐ[μ] X k := (hident k).aemeasurable_fst.ae_eq_mk.symm
  let E' : ℕ → Set Ω := fun n ↦ {ω | b (n + 1) ≤ |X' n ω|}
  have hE'_meas (n : ℕ) : MeasurableSet (E' n) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hX'_meas n))
  have hE'_ind : iIndepSet E' μ :=
    (iIndepSet_iff_meas_biInter hE'_meas).mpr fun s ↦ by
      simpa only [E', Set.preimage_ofPred_eq] using
        (hind.congr fun k ↦ (hident k).aemeasurable_fst.ae_eq_mk).measure_inter_preimage_eq_mul s
          (sets := fun n ↦ {x : ℝ | b (n + 1) ≤ |x|})
          fun _ _ ↦ measurableSet_le measurable_const continuous_abs.measurable
  have h_not_limsup : ∀ᵐ ω ∂μ, ω ∉ limsup E' atTop := by
    filter_upwards [hX_term, ae_all_iff.mpr hX'_eq] with ω hω h_eq
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω 1 one_pos
    intro hmem
    obtain ⟨n, hnN, hn_mem⟩ := (mem_limsup_iff_frequently_mem.mp hmem).forall_exists_of_atTop N
    have hbn1_pos : 0 < b (n + 1) := hb_pos (Nat.succ_pos n)
    have hlt := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hbn1_pos, div_lt_one hbn1_pos] at hlt
    rw [Set.mem_ofPred_eq, h_eq n] at hn_mem
    linarith
  have h_limsup_zero : μ (limsup E' atTop) = 0 := by
    rw [ae_iff] at h_not_limsup
    rwa [show {a | ¬a ∉ limsup E' atTop} = limsup E' atTop by ext a; exact not_not] at h_not_limsup
  have h_eq_meas : ∀ n : ℕ, μ (E' n) = μ {ω | b (n + 1) ≤ |X 0 ω|} := fun n ↦
    ((IdentDistrib.of_ae_eq (hident n).aemeasurable_fst.measurable_mk.aemeasurable
      (hX'_eq n)).trans (hident n)).measure_mem_eq
      (measurableSet_le measurable_const continuous_abs.measurable)
  rw [lt_top_iff_ne_top]
  simp only [← h_eq_meas]
  exact fun h_top ↦ zero_ne_one (h_limsup_zero ▸ measure_limsup_eq_one hE'_meas hE'_ind h_top)

private lemma ofReal_rpow_mul_le_tsum_indicator {Ω : Type*} {X0 : Ω → ℝ} {α T₀ : ℝ}
    (hα₀ : 0 < α) {L : ℝ → ℝ} (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u)
    (hL_bdd : ∀ T ≥ 0, BddAbove (L '' Set.Icc 0 T))
    (hpsi_mono : ∀ x ≥ T₀, ∀ y ≥ x, x ^ α * (L x) ^ α ≤ 2 ^ α * (y ^ α * (L y) ^ α))
    {b : ℕ → ℝ} (hb_mono : Monotone b) (hb_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < b n)
    (hb_top : Tendsto b atTop atTop) {K₀ : ℕ} (hK₀_ge1 : 1 ≤ K₀)
    (hK₀_T₀ : ∀ k ≥ K₀, T₀ ≤ b k)
    (hK₀_psi : ∀ k ≥ K₀, (b k) ^ α * (L (b k)) ^ α ≤ 2 * (k : ℝ)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ ω : Ω,
      ENNReal.ofReal (|X0 ω| ^ α * (L |X0 ω|) ^ α) ≤
        ENNReal.ofReal (M₀ + 2 ^ (α + 1)) +
          ENNReal.ofReal (2 ^ (α + 1)) *
            ∑' n : ℕ, {ω | b (n + 1) ≤ |X0 ω|}.indicator 1 ω := by
  have hbK0_pos : 0 < b K₀ := hb_pos hK₀_ge1
  obtain ⟨C_L, hC_L⟩ := hL_bdd (b K₀) hbK0_pos.le
  let M₀ : ℝ := (b K₀) ^ α * (max C_L 0) ^ α
  have hM0_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  refine ⟨M₀, hM0_nn, fun ω ↦ ?_⟩
  let f_ind : ℕ → Ω → ℝ≥0∞ := fun n ↦ {ω | b (n + 1) ≤ |X0 ω|}.indicator 1
  by_cases hx : |X0 ω| ≤ b K₀
  · have h1 : |X0 ω| ^ α * (L |X0 ω|) ^ α ≤ M₀ :=
      mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hx hα₀.le)
        (Real.rpow_le_rpow (hL_nonneg _ (abs_nonneg _))
          ((hC_L (mem_image_of_mem L ⟨abs_nonneg _, hx⟩)).trans (le_max_left _ _)) hα₀.le)
        (Real.rpow_nonneg (hL_nonneg _ (abs_nonneg _)) _) (Real.rpow_nonneg hbK0_pos.le _)
    exact (ENNReal.ofReal_le_ofReal (by linarith [Real.rpow_nonneg two_pos.le (α + 1)])).trans
      le_self_add
  · have hx_gt : b K₀ < |X0 ω| := not_le.mp hx
    have hex : ∃ m : ℕ, |X0 ω| < b m := (hb_top.eventually_gt_atTop |X0 ω|).exists
    classical
    let m := Nat.find hex
    have hm_spec : |X0 ω| < b m := Nat.find_spec hex
    have hm_gt : K₀ < m := by
      by_contra hle
      exact not_lt_of_ge ((hb_mono (not_lt.mp hle)).trans hx_gt.le) hm_spec
    let k₁ := m - 1
    have hk₁_ge : K₀ ≤ k₁ := by omega
    have hpsi1 := hpsi_mono |X0 ω| ((hK₀_T₀ K₀ le_rfl).trans hx_gt.le)
      (b (k₁ + 1)) ((by omega : m = k₁ + 1) ▸ hm_spec).le
    have hpsi2 := hK₀_psi (k₁ + 1) (hk₁_ge.trans (Nat.le_succ k₁))
    have h_real : |X0 ω| ^ α * (L |X0 ω|) ^ α ≤ 2 ^ (α + 1) + 2 ^ (α + 1) * (k₁ : ℝ) := by
      have h1 := hpsi1.trans (mul_le_mul_of_nonneg_left hpsi2 (Real.rpow_nonneg two_pos.le _))
      have h2 : 2 ^ α * (2 * ((k₁ + 1 : ℕ) : ℝ)) = 2 ^ (α + 1) + 2 ^ (α + 1) * (k₁ : ℝ) := by
        rw [Real.rpow_add two_pos, Real.rpow_one]
        push_cast
        ring
      linarith
    have hk_sum : (k₁ : ℝ≥0∞) ≤ ∑' n : ℕ, f_ind n ω := by
      have hsub : ∀ n ∈ Finset.range k₁, f_ind n ω = 1 := fun n hn ↦ by
        have hbk1_le : b k₁ ≤ |X0 ω| := by
          by_contra hnot
          exact Nat.find_min hex (show k₁ < m by omega) (not_le.mp hnot)
        exact Set.indicator_of_mem ((hb_mono (Finset.mem_range.mp hn)).trans hbk1_le) _
      calc (k₁ : ℝ≥0∞) = ∑ n ∈ Finset.range k₁, f_ind n ω := by
            rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one]
        _ ≤ ∑' n : ℕ, f_ind n ω := sum_le_tsum (Finset.range k₁)
    calc ENNReal.ofReal (|X0 ω| ^ α * (L |X0 ω|) ^ α)
      _ ≤ ENNReal.ofReal (2 ^ (α + 1) + 2 ^ (α + 1) * (k₁ : ℝ)) := ENNReal.ofReal_le_ofReal h_real
      _ = ENNReal.ofReal (2 ^ (α + 1)) + ENNReal.ofReal (2 ^ (α + 1)) * (k₁ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (Real.rpow_nonneg two_pos.le _)
              (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Nat.cast_nonneg k₁)),
            ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (M₀ + 2 ^ (α + 1)) +
            ENNReal.ofReal (2 ^ (α + 1)) * ∑' n : ℕ, f_ind n ω := by gcongr; linarith

namespace iIndepFun

/-- Converse necessity in the **generalized Marcinkiewicz–Zygmund SLLN**: if `(X_k)` are i.i.d.,
`α > 0`, `(L, Ltilde)` is a measurable De Bruijn conjugate pair (`L ≥ 0` on `[0, ∞)` and `L`
bounded above on every compact `[0, T]`), and
`(∑_{i < n} X_i) / (n^{1/α} Ltilde(n^{1/α})) → 0` almost surely, then necessarily
`𝔼[|X_0|^α L(|X_0|)^α] < ∞`. -/
theorem integrable_rpow_mul_slowlyVarying_of_ae_tendsto_sum_range_div {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₀ : 0 < α) {L Ltilde : ℝ → ℝ}
    (hconj : Asymptotics.IsDeBruijnConjugate L Ltilde)
    (hL_meas : Measurable L) (hLt_meas : Measurable Ltilde)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u)
    (hL_bdd : ∀ T ≥ 0, BddAbove (L '' Set.Icc 0 T))
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
      ((n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α)))) atTop (𝓝 0)) :
    Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  -- Step 1: Pass to the monotone representative `bStar n` and deduce `X n / bStar (n + 1) → 0` a.s.
  have h1a : 0 < 1 / α := div_pos one_pos hα₀
  let bStar : ℕ → ℝ := fun n ↦ Asymptotics.deBruijnRep Ltilde ((n : ℝ) ^ (1 / α))
  have hbStar_mono : Monotone bStar := fun m n hmn ↦
    Asymptotics.monotone_deBruijnRep Ltilde
      (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) h1a.le)
  have hbStar_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < bStar n := fun hn ↦
    Asymptotics.deBruijnRep_pos Ltilde (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hbStar_top : Tendsto bStar atTop atTop :=
    ((Asymptotics.tendsto_deBruijnRep_atTop Ltilde).comp (tendsto_rpow_atTop h1a)).comp
      tendsto_natCast_atTop_atTop
  have hb_eq : bStar ~[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α))) :=
    (hconj.isSlowlyVarying_right.isEquivalent_deBruijnRep hLt_meas).comp_tendsto
      ((tendsto_rpow_atTop h1a).comp tendsto_natCast_atTop_atTop)
  have hb_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α)) := by
    have hLt_pos := ((tendsto_rpow_atTop h1a).comp tendsto_natCast_atTop_atTop).eventually
      hconj.isSlowlyVarying_right.eventually_pos
    filter_upwards [eventually_ge_atTop 1, hLt_pos] with n hn hLtn
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hLtn
  have hX_term :=
    ae_tendsto_div_succ_of_ae_tendsto_sum_div hbStar_mono hbStar_pos hb_eq hb_pos hconv
  -- Step 2: Second Borel–Cantelli yields summability of `μ {ω | bStar (n + 1) ≤ |X 0 ω|}`.
  have h_E0_lt_top :=
    tsum_measure_abs_ge_lt_top_of_ae_tendsto_div_succ hind hident hbStar_pos hX_term
  -- Step 3: Potter quasi-monotonicity bounds `|X 0|^α L(|X 0|)^α` via tail indicators.
  obtain ⟨T₀, _, _, hpsi_mono, _⟩ :=
    hconj.isSlowlyVarying_left.exists_rpow_mul_potter_bounds hL_meas hα₀
  have hpsi_lim := hconj.tendsto_rpow_deBruijnRep_mul_div hL_meas hLt_meas hα₀
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (((eventually_ge_atTop 1).and (hbStar_top.eventually_ge_atTop T₀)).and
      ((hpsi_lim.comp tendsto_natCast_atTop_atTop).eventually
        (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))))
  have hK₀_ge1 : 1 ≤ K₀ := (hK₀ K₀ le_rfl).1.1
  have hK₀_T₀ : ∀ k ≥ K₀, T₀ ≤ bStar k := fun k hk ↦ (hK₀ k hk).1.2
  have hK₀_psi : ∀ k ≥ K₀, (bStar k) ^ α * (L (bStar k)) ^ α ≤ 2 * (k : ℝ) := fun k hk ↦
    (div_le_iff₀ (Nat.cast_pos.mpr (by have := (hK₀ k hk).1.1; omega))).mp (hK₀ k hk).2
  obtain ⟨M₀, _, hZ_bound⟩ := ofReal_rpow_mul_le_tsum_indicator (X0 := X 0) hα₀ hL_nonneg hL_bdd
    hpsi_mono hbStar_mono hbStar_pos hbStar_top hK₀_ge1 hK₀_T₀ hK₀_psi
  -- Step 4: Integrate the indicator-series domination via Tonelli (`lintegral_tsum`).
  have hX0_meas : AEMeasurable (X 0) μ := (hident 0).aemeasurable_snd
  let f_ind : ℕ → Ω → ℝ≥0∞ := fun n ↦ {ω | bStar (n + 1) ≤ |X 0 ω|}.indicator 1
  have hf_ind_meas (n : ℕ) : AEMeasurable (f_ind n) μ :=
    (aemeasurable_indicator_iff₀
      (hX0_meas.nullMeasurable (measurableSet_le measurable_const continuous_abs.measurable))).mpr
      aemeasurable_const
  refine ⟨(((continuous_abs.measurable.pow_const α).mul
    ((hL_meas.comp continuous_abs.measurable).pow_const α)).comp_aemeasurable
    hX0_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_congr fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (hL_nonneg _ (abs_nonneg _)) _))]]
  have h_tsum_ind : (∑' n : ℕ, ∫⁻ a, f_ind n a ∂μ) =
      ∑' n : ℕ, μ {ω | bStar (n + 1) ≤ |X 0 ω|} :=
    tsum_congr fun n ↦ lintegral_indicator_one₀
      (hX0_meas.nullMeasurable (measurableSet_le measurable_const continuous_abs.measurable))
  have h_rhs_lt : (∫⁻ ω, ENNReal.ofReal (M₀ + 2 ^ (α + 1)) +
      ENNReal.ofReal (2 ^ (α + 1)) * ∑' n : ℕ, f_ind n ω ∂μ) < ⊤ := by
    rw [lintegral_add_left measurable_const,
      lintegral_const_mul'' _ (AEMeasurable.tsum hf_ind_meas),
      lintegral_const, measure_univ, mul_one, lintegral_tsum hf_ind_meas, h_tsum_ind]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_E0_lt_top⟩
  exact (lintegral_mono hZ_bound).trans_lt h_rhs_lt

/-- Contrapositive necessity in the **generalized Marcinkiewicz–Zygmund SLLN**: if
`𝔼[|X_0|^α L(|X_0|)^α] = ∞` (with `L` measurable, nonnegative on `[0, ∞)`, and bounded above on
compact intervals `[0, T]`), then the normalized partial sums do not converge to `0` almost
surely. -/
theorem not_ae_tendsto_sum_range_div_of_isDeBruijnConjugate_of_not_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {α : ℝ} (hα₀ : 0 < α) {L Ltilde : ℝ → ℝ}
    (hconj : Asymptotics.IsDeBruijnConjugate L Ltilde)
    (hL_meas : Measurable L) (hLt_meas : Measurable Ltilde)
    (hL_nonneg : ∀ u ≥ 0, 0 ≤ L u) (hL_bdd : ∀ T ≥ 0, BddAbove (L '' Set.Icc 0 T))
    (hnot : ¬ Integrable (fun ω ↦ |X 0 ω| ^ α * (L |X 0 ω|) ^ α) μ) :
    ¬ ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
      ((n : ℝ) ^ (1 / α) * Ltilde ((n : ℝ) ^ (1 / α)))) atTop (𝓝 0) :=
  fun hconv ↦ hnot (integrable_rpow_mul_slowlyVarying_of_ae_tendsto_sum_range_div
    hind hident hα₀ hconj hL_meas hLt_meas hL_nonneg hL_bdd hconv)

/-- Converse necessity in the **classical Marcinkiewicz–Zygmund SLLN**: for any i.i.d. sequence
`(X_k)` and `α > 0`, if `(∑_{i < n} X_i) / n^{1/α} → 0` almost surely, then necessarily
`𝔼[|X_0|^α] < ∞`. -/
theorem integrable_rpow_of_ae_tendsto_sum_range_div_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) {α : ℝ} (hα₀ : 0 < α)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ (1 / α))
      atTop (𝓝 0)) :
    Integrable (fun ω ↦ |X 0 ω| ^ α) μ := by
  have h := integrable_rpow_mul_slowlyVarying_of_ae_tendsto_sum_range_div hind hident hα₀
    (Asymptotics.isDeBruijnConjugate_const one_pos) measurable_const measurable_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ ⟨1, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (by simpa only [inv_one, mul_one] using hconv)
  simpa only [Real.one_rpow, mul_one] using h

/-- Sharpness of the moment condition in the **classical Marcinkiewicz–Zygmund SLLN**: for any
i.i.d. sequence `(X_k)` and `α > 0`, if `𝔼[|X_0|^α] = ∞`, then `(∑_{i < n} X_i) / n^{1/α}` does
not converge to `0` almost surely. -/
theorem not_ae_tendsto_sum_range_div_rpow_of_not_integrable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) {α : ℝ} (hα₀ : 0 < α)
    (hnot : ¬ Integrable (fun ω ↦ |X 0 ω| ^ α) μ) :
    ¬ ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ (1 / α))
      atTop (𝓝 0) :=
  fun hconv ↦ hnot (integrable_rpow_of_ae_tendsto_sum_range_div_rpow hind hident hα₀ hconv)

end iIndepFun

end ConverseNecessity

end PaperLib.ProbabilityTheory
