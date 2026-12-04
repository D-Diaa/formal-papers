module

public import PaperLib.Analysis.HarmonicAnalysis.RubioDeFrancia

import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation

/-!
# Rubio de Francia Universal Extrapolation and Full-Range Fefferman–Stein Inequalities

This module formalizes Rubio de Francia's universal extrapolation theorem across $1 < p < \infty$
on doubling metric measure spaces and derives the full-range Fefferman–Stein vector-valued maximal
inequalities on $L^p(\ell^r)$ ($1 < p < \infty$, $1 < r < \infty$) for both uncentered and centered
Hardy–Littlewood maximal operators.

## Main declarations

* `MeasureTheory.extrapolationBound`, `MeasureTheory.extrapolationBound_def`,
  `MeasureTheory.extrapolationBound_mono`: quantitative bound function for Rubio de Francia
  extrapolation and its monotonicity.
* `MeasureTheory.rubio_de_francia_extrapolation`, `MeasureTheory.exists_extrapolation_bound`:
  quantitative and existential Rubio de Francia universal extrapolation across $1 < p < \infty$.
* `MeasureTheory.exists_rpow_lintegral_rpow_tsum_uncenteredMaximalFunction_le`,
  `MeasureTheory.exists_lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le`,
  `MeasureTheory.exists_rpow_lintegral_rpow_tsum_maximalFunction_le`,
  `MeasureTheory.exists_lintegral_rpow_tsum_maximalFunction_rpow_le`: full-range Fefferman–Stein
  vector-valued maximal inequalities on $L^p(\ell^r)$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Measure-Theoretic Helpers for Extrapolation -/

section MeasureHelpers

private lemma rpow_lintegral_rpow_le_of_forall_lintegral_mul_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SigmaFinite ν] {p q : ℝ} (hpq : p.HolderConjugate q)
    (f : α → ℝ≥0∞) {M : ℝ≥0∞}
    (hdual : ∀ h : α → ℝ≥0∞, Measurable h → ∫⁻ x, h x ^ q ∂ν ≤ 1 → ∫⁻ x, f x * h x ∂ν ≤ M) :
    (∫⁻ x, f x ^ p ∂ν) ^ (1 / p) ≤ M := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hp1 : 0 < p - 1 := hpq.sub_one_pos
  have hpow : ∫⁻ x, f x ^ p ∂ν ≤ M ^ p := by
    refine TauCeti.lintegral_rpow_le_of_forall_le hp_pos fun φ hφm hφ_le hφ_fin ↦ ?_
    set N : ℝ≥0∞ := ∫⁻ x, φ x ^ p ∂ν
    rcases eq_or_ne N 0 with hN0 | hN0
    · simp [hN0]
    let c : ℝ≥0∞ := N ^ (-(1 / q))
    have hc_top : c ≠ ∞ := by
      dsimp [c]; rw [ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hN0) hφ_fin).ne'
    let h : α → ℝ≥0∞ := fun x ↦ c * φ x ^ (p - 1)
    have hhq : ∫⁻ x, h x ^ q ∂ν ≤ 1 := by
      simp_rw [show ∀ x, h x ^ q = c ^ q * φ x ^ p from fun x ↦ by
        dsimp [h]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul (φ x),
          hpq.sub_one_mul_conj]]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le hc_top)]
      dsimp [c]
      rw [← ENNReal.rpow_mul, show -(1 / q) * q = -1 by field_simp [hq_pos.ne'],
        ENNReal.rpow_neg_one, ENNReal.inv_mul_cancel hN0 hφ_fin]
    have hpair : c * N ≤ M := by
      calc c * N = ∫⁻ x, c * φ x ^ p ∂ν := (lintegral_const_mul' c _ hc_top).symm
        _ ≤ ∫⁻ x, f x * h x ∂ν := lintegral_mono fun x ↦ by
          dsimp [h]
          have hφp : φ x ^ p = φ x * φ x ^ (p - 1) := by
            conv_lhs => rw [← add_sub_cancel 1 p,
              ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1.le, ENNReal.rpow_one]
          calc c * φ x ^ p = φ x * (c * φ x ^ (p - 1)) := by rw [hφp]; ring
            _ ≤ f x * (c * φ x ^ (p - 1)) := mul_le_mul_left (hφ_le x) _
        _ ≤ M := hdual h ((hφm.pow_const (p - 1)).const_mul c) hhq
    have hNp : N ^ (1 / p) ≤ M := by
      have hsplit : c * N = N ^ (1 / p) := by
        dsimp [c]
        have h1 := (ENNReal.rpow_add (x := N) (-(1 / q)) 1 hN0 hφ_fin).symm
        rw [ENNReal.rpow_one] at h1; rw [h1]; congr 1
        have hinv := hpq.inv_add_inv_eq_one
        rw [← one_div, ← one_div] at hinv; linarith
      rwa [← hsplit]
    calc N = (N ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ M ^ p := ENNReal.rpow_le_rpow hNp hp_pos.le
  exact (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one])

private lemma rpow_fefferman_stein_of_seminorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U V : α → ℝ≥0∞} {p : ℝ} (hp : 1 < p) {C : ℝ≥0}
    (h : (∫⁻ x, U x ∂μ) ^ (1 / p) ≤ (C : ℝ≥0∞) * (∫⁻ x, V x ∂μ) ^ (1 / p)) :
    ∫⁻ x, U x ∂μ ≤ (C : ℝ≥0∞) ^ p * ∫⁻ x, V x ∂μ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpow := ENNReal.rpow_le_rpow h hp_pos.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow

private lemma eLpNorm_perturbed_le_one_add {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s : ℝ} (hs : 1 ≤ s) {u ψ : α → ℝ≥0∞}
    (hu_n : eLpNorm u (ENNReal.ofReal s) ν ≤ 1) (hψ_n : eLpNorm ψ (ENNReal.ofReal s) ν ≤ 1)
    (ε : ℝ≥0) :
    eLpNorm (fun x ↦ u x + (ε : ℝ≥0∞) * ψ x) (ENNReal.ofReal s) ν ≤ 1 + (ε : ℝ≥0∞) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hs1 : 1 ≤ ENNReal.ofReal s := ENNReal.one_le_ofReal.mpr hs
  have hεψ : eLpNorm (fun x ↦ (ε : ℝ≥0∞) * ψ x) (ENNReal.ofReal s) ν ≤ ε := by
    rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hs0)]
    exact (mul_le_mul_right hψ_n _).trans_eq (mul_one _)
  exact (eLpNorm_add_le hs1).trans (add_le_add hu_n hεψ)

end MeasureHelpers


section HolderPairing

variable {X : Type*} [MeasurableSpace X]

private lemma extrapolation_holder_pairing {μ : Measure X} {p₀ : ℝ} (hp₀ : 1 < p₀)
    {w' f g h₂ H₁ H₂ : X → ℝ≥0∞} (hw'_m : Measurable w') (hw'_pos : ∀ x, 0 < w' x ∧ w' x < ∞)
    (hf : AEMeasurable f μ) (hH₁_m : AEMeasurable H₁ μ) (hH₂_m : AEMeasurable H₂ μ)
    (hH₁_pos : ∀ x, 0 < H₁ x) (hH₂_pos : ∀ x, 0 < H₂ x)
    (hH₁_fin : ∀ᵐ x ∂μ, H₁ x < ∞) (hH₂_fin : ∀ᵐ x ∂μ, H₂ x < ∞)
    (hh₂_le : ∀ x, h₂ x ≤ H₂ x)
    {Gε : ℝ≥0∞} (hGε_top : Gε ≠ ∞) (hg_le : ∀ x, g x ≤ Gε * H₁ x)
    (hIH_fin : ∫⁻ x, H₁ x * H₂ x ∂(μ.withDensity w') ≠ ∞)
    {K₀ : ℝ≥0∞} (hW_est : (∫⁻ x, f x ^ p₀ * ((H₂ x * w' x) * H₁ x ^ (1 - p₀)) ∂μ) ^ (1 / p₀) ≤
      K₀ * (∫⁻ x, g x ^ p₀ * ((H₂ x * w' x) * H₁ x ^ (1 - p₀)) ∂μ) ^ (1 / p₀)) :
    ∫⁻ x, f x * h₂ x ∂(μ.withDensity w') ≤
      K₀ * Gε * ∫⁻ x, H₁ x * H₂ x ∂(μ.withDensity w') := by
  let ν : Measure X := μ.withDensity w'
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  let q₀ : ℝ := p₀ / (p₀ - 1)
  have hpq₀ : p₀.HolderConjugate q₀ := (Real.holderConjugate_iff_eq_conjExponent hp₀).mpr rfl
  have hq₀_pos : 0 < q₀ := hpq₀.symm.pos
  let W : X → ℝ≥0∞ := fun x ↦ (H₂ x * w' x) * H₁ x ^ (1 - p₀)
  have hgW : ∫⁻ x, g x ^ p₀ * W x ∂μ ≤ Gε ^ p₀ * ∫⁻ x, H₁ x * H₂ x ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw'_m.aemeasurable
      (.of_forall fun x ↦ (hw'_pos x).2), ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hp₀_pos.le hGε_top)]
    refine lintegral_mono_ae (hH₁_fin.mono fun x hH₁_top ↦ ?_)
    simp only [Pi.mul_apply, W]
    refine (mul_le_mul_left ((ENNReal.rpow_le_rpow (hg_le x) hp₀_pos.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le)) _).trans_eq ?_
    rw [show (Gε ^ p₀ * H₁ x ^ p₀) * ((H₂ x * w' x) * H₁ x ^ (1 - p₀)) =
        Gε ^ p₀ * (w' x * ((H₁ x ^ p₀ * H₁ x ^ (1 - p₀)) * H₂ x)) by ring,
      ← ENNReal.rpow_add _ _ (hH₁_pos x).ne' hH₁_top.ne,
      show p₀ + (1 - p₀) = 1 by ring, ENNReal.rpow_one]
  have hf_pair : ∫⁻ x, f x * h₂ x ∂ν ≤
      (∫⁻ x, f x ^ p₀ * W x ∂μ) ^ (1 / p₀) * (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / q₀) := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw'_m.aemeasurable
      (.of_forall fun x ↦ (hw'_pos x).2)]
    let u₁ : X → ℝ≥0∞ := fun x ↦ f x * W x ^ (1 / p₀)
    let u₂ : X → ℝ≥0∞ := fun x ↦ (H₁ x * H₂ x * w' x) ^ (1 / q₀)
    have hpt_le : ∀ᵐ x ∂μ, w' x * (f x * h₂ x) ≤ (u₁ * u₂) x := by
      filter_upwards [hH₁_fin, hH₂_fin] with x hH₁_top hH₂_top
      simp only [Pi.mul_apply, u₁, u₂, W]
      obtain ⟨hw0, hwtop⟩ := hw'_pos x
      have hH₂w0 : H₂ x * w' x ≠ 0 := mul_ne_zero (hH₂_pos x).ne' hw0.ne'
      have hW_rpow : ((H₂ x * w' x) * H₁ x ^ (1 - p₀)) ^ (1 / p₀) =
          (H₂ x * w' x) ^ (1 / p₀) * H₁ x ^ ((1 - p₀) / p₀) := by
        rw [ENNReal.mul_rpow_of_ne_zero hH₂w0 (ENNReal.rpow_pos (hH₁_pos x) hH₁_top.ne).ne',
          ← ENNReal.rpow_mul, mul_one_div]
      have hU₂_rpow : (H₁ x * H₂ x * w' x) ^ (1 / q₀) =
          H₁ x ^ (1 / q₀) * (H₂ x * w' x) ^ (1 / q₀) := by
        rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      have hH₁_c : H₁ x ^ ((1 - p₀) / p₀) * H₁ x ^ (1 / q₀) = 1 := by
        rw [← ENNReal.rpow_add _ _ (hH₁_pos x).ne' hH₁_top.ne]
        have hinv := hpq₀.inv_add_inv_eq_one
        rw [show (1 - p₀) / p₀ + 1 / q₀ = 0 by
          rw [sub_div, div_self hp₀_pos.ne', one_div, one_div]; linarith, ENNReal.rpow_zero]
      have hH₂w_c : (H₂ x * w' x) ^ (1 / p₀) * (H₂ x * w' x) ^ (1 / q₀) = H₂ x * w' x := by
        rw [← ENNReal.rpow_add _ _ hH₂w0 (ENNReal.mul_lt_top hH₂_top hwtop).ne,
          one_div, one_div, hpq₀.inv_add_inv_eq_one, ENNReal.rpow_one]
      calc w' x * (f x * h₂ x)
        _ ≤ w' x * (f x * H₂ x) := mul_le_mul_right (mul_le_mul_right (hh₂_le x) _) _
        _ = f x * ((H₁ x ^ ((1 - p₀) / p₀) * H₁ x ^ (1 / q₀)) *
              ((H₂ x * w' x) ^ (1 / p₀) * (H₂ x * w' x) ^ (1 / q₀))) := by
          rw [hH₁_c, hH₂w_c]; ring
        _ = (f x * ((H₂ x * w' x) * H₁ x ^ (1 - p₀)) ^ (1 / p₀)) *
              (H₁ x * H₂ x * w' x) ^ (1 / q₀) := by
          rw [hW_rpow, hU₂_rpow]; ring
    have hu₁_p₀ : ∀ x, u₁ x ^ p₀ = f x ^ p₀ * W x := fun x ↦ by
      dsimp [u₁]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one]
    have hu₂_q₀ : ∫⁻ x, u₂ x ^ q₀ ∂μ = ∫⁻ x, H₁ x * H₂ x ∂ν := by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw'_m.aemeasurable
        (.of_forall fun x ↦ (hw'_pos x).2)]
      refine lintegral_congr fun x ↦ ?_
      dsimp [u₂]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₀_pos.ne', ENNReal.rpow_one]; ring
    calc ∫⁻ x, (w' * fun y ↦ f y * h₂ y) x ∂μ
      _ ≤ ∫⁻ x, (u₁ * u₂) x ∂μ := lintegral_mono_ae hpt_le
      _ ≤ (∫⁻ x, u₁ x ^ p₀ ∂μ) ^ (1 / p₀) * (∫⁻ x, u₂ x ^ q₀ ∂μ) ^ (1 / q₀) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq₀
          (hf.mul (((hH₂_m.mul hw'_m.aemeasurable).mul (hH₁_m.pow_const _)).pow_const _))
          (((hH₁_m.mul hH₂_m).mul hw'_m.aemeasurable).pow_const _)
      _ = (∫⁻ x, f x ^ p₀ * W x ∂μ) ^ (1 / p₀) * (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / q₀) := by
        simp_rw [hu₁_p₀, hu₂_q₀]
  have hIH_comb : (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / p₀) * (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / q₀) =
      ∫⁻ x, H₁ x * H₂ x ∂ν := by
    rcases eq_or_ne (∫⁻ x, H₁ x * H₂ x ∂ν) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp₀_pos), zero_mul]
    · rw [← ENNReal.rpow_add _ _ h0 hIH_fin, one_div, one_div, hpq₀.inv_add_inv_eq_one,
        ENNReal.rpow_one]
  calc ∫⁻ x, f x * h₂ x ∂ν
    _ ≤ (K₀ * (∫⁻ x, g x ^ p₀ * W x ∂μ) ^ (1 / p₀)) * (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / q₀) :=
      hf_pair.trans (mul_le_mul_left hW_est _)
    _ ≤ (K₀ * (Gε * (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / p₀))) * (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / q₀) := by
      refine mul_le_mul_left (mul_le_mul_right ?_ _) _
      exact (ENNReal.rpow_le_rpow hgW (by positivity)).trans_eq <| by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_one]
    _ = K₀ * Gε * ∫⁻ x, H₁ x * H₂ x ∂ν := by
      rw [show (K₀ * (Gε * (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / p₀))) *
            (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / q₀) =
          K₀ * Gε * ((∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / p₀) * (∫⁻ x, H₁ x * H₂ x ∂ν) ^ (1 / q₀))
          by ring, hIH_comb]


end HolderPairing

/-! ### 2. Rubio de Francia Universal Extrapolation -/

section ExtrapolationBound

/-- Quantitative bound function `extrapolationBound D p₀ p N₀ κ` for Rubio de Francia's universal
extrapolation theorem. -/
noncomputable def extrapolationBound (D : ℝ≥0) (p₀ p : ℝ) (N₀ : ℝ≥0 → ℝ≥0) (κ : ℝ≥0) : ℝ≥0 :=
  if 1 < p₀ ∧ 1 < p then
    let q : ℝ := p / (p - 1)
    let B₁ : ℝ≥0 := muckenhouptMaximalBound D p κ + 1
    let B₂ : ℝ≥0 := muckenhouptMaximalBound D q (κ ^ (q - 1)) + 1
    4 * N₀ ((2 * B₂) * (2 * B₁) ^ (p₀ - 1))
  else 0

/-- Definitional unfolding of `MeasureTheory.extrapolationBound`. -/
theorem extrapolationBound_def (D : ℝ≥0) (p₀ p : ℝ) (N₀ : ℝ≥0 → ℝ≥0) (κ : ℝ≥0) :
    extrapolationBound D p₀ p N₀ κ =
      if 1 < p₀ ∧ 1 < p then
        let q : ℝ := p / (p - 1)
        let B₁ : ℝ≥0 := muckenhouptMaximalBound D p κ + 1
        let B₂ : ℝ≥0 := muckenhouptMaximalBound D q (κ ^ (q - 1)) + 1
        4 * N₀ ((2 * B₂) * (2 * B₁) ^ (p₀ - 1))
      else 0 := rfl

/-- Monotonicity of `extrapolationBound D p₀ p N₀` whenever `N₀` is monotone. -/
theorem extrapolationBound_mono (D : ℝ≥0) (p₀ p : ℝ) {N₀ : ℝ≥0 → ℝ≥0} (hN₀ : Monotone N₀) :
    Monotone (extrapolationBound D p₀ p N₀) := fun _ _ hκ ↦ by
  rw [extrapolationBound_def, extrapolationBound_def]
  split_ifs with h
  · obtain ⟨hp₀, hp⟩ := h
    have hp₀1 : 0 ≤ p₀ - 1 := (sub_pos.mpr hp₀).le
    have hq1 : 0 ≤ p / (p - 1) - 1 :=
      ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).symm.sub_one_pos.le
    dsimp only
    refine mul_le_mul_right (hN₀ (mul_le_mul ?_ ?_ zero_le zero_le)) 4
    · exact mul_le_mul_right
        (add_le_add_left (muckenhouptMaximalBound_mono D _ (NNReal.rpow_le_rpow hκ hq1)) 1) 2
    · exact NNReal.rpow_le_rpow
        (mul_le_mul_right (add_le_add_left (muckenhouptMaximalBound_mono D p hκ) 1) 2) hp₀1
  · exact le_rfl

end ExtrapolationBound

section ConjugatedMajorant

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma isMuckenhouptOneWith_rubioMajorant_conjugated {μ : Measure X}
    {w' : X → ℝ≥0∞} (hw'_m : Measurable w') (hw'_pos : ∀ x, 0 < w' x ∧ w' x < ∞)
    (hac_ν : μ ≪ μ.withDensity w') {q : ℝ} (hq : 1 ≤ q) {B₂ : ℝ≥0} (hB₂_pos : 0 < B₂)
    (hT₂b : ∀ k, AEMeasurable k (μ.withDensity w') →
      eLpNorm (fun x ↦ w' x ^ (-1 : ℝ) *
        TauCeti.uncenteredMaximalFunction μ (fun z ↦ k z * w' z ^ (1 : ℝ)) x)
        (ENNReal.ofReal q) (μ.withDensity w') ≤
          B₂ * eLpNorm k (ENNReal.ofReal q) (μ.withDensity w'))
    {h₂t : X → ℝ≥0∞} (hh₂t_m : AEMeasurable h₂t (μ.withDensity w'))
    (hh₂t_fin : eLpNorm h₂t (ENNReal.ofReal q) (μ.withDensity w') < ∞) :
    let T₂ : (X → ℝ≥0∞) → (X → ℝ≥0∞) := fun k x ↦
      w' x ^ (-1 : ℝ) * TauCeti.uncenteredMaximalFunction μ (fun z ↦ k z * w' z ^ (1 : ℝ)) x
    let H₂ : X → ℝ≥0∞ := rubioMajorant T₂ B₂ h₂t
    AEMeasurable H₂ (μ.withDensity w') ∧ (∀ᵐ x ∂μ, H₂ x < ∞) ∧
      IsMuckenhouptOneWith (2 * B₂) μ (fun x ↦ H₂ x * w' x) := by
  intro T₂ H₂
  let ν : Measure X := μ.withDensity w'
  have hT₂m : ∀ k, AEMeasurable k ν → AEMeasurable (T₂ k) ν := fun _ _ ↦
    ((hw'_m.pow_const _).mul (TauCeti.measurable_uncenteredMaximalFunction μ _)).aemeasurable
  have hT₂hom : ∀ (c : ℝ≥0) (k : X → ℝ≥0∞), 0 < c → AEMeasurable k ν →
      ∀ x, T₂ (fun y ↦ (c : ℝ≥0∞) * k y) x = (c : ℝ≥0∞) * T₂ k x := fun c k _ _ x ↦ by
    dsimp [T₂]
    rw [show (fun z ↦ ((c : ℝ≥0∞) * k z) * w' z ^ (1 : ℝ)) = c • fun z ↦ k z * w' z ^ (1 : ℝ) by
        ext z; simp [ENNReal.smul_def, mul_assoc],
      TauCeti.uncenteredMaximalFunction_const_smul]; simp [mul_left_comm]
  have hT₂sub : ∀ k : ℕ → X → ℝ≥0∞, (∀ n, AEMeasurable (k n) ν) →
      ∀ x, T₂ (fun y ↦ ∑' n : ℕ, k n y) x ≤ ∑' n : ℕ, T₂ (k n) x := fun k hk x ↦ by
    dsimp [T₂]; rw [ENNReal.tsum_mul_left]; refine mul_le_mul_right ?_ _
    rw [show (fun z ↦ (∑' n : ℕ, k n z) * w' z ^ (1 : ℝ)) =
      fun z ↦ ∑' n : ℕ, k n z * w' z ^ (1 : ℝ) by ext z; exact ENNReal.tsum_mul_right.symm]
    exact uncenteredMaximalFunction_tsum_le
      (fun n ↦ ((hk n).mono_ac hac_ν).mul (hw'_m.pow_const _).aemeasurable) x
  refine ⟨aemeasurable_rubioMajorant hT₂m B₂ hh₂t_m,
    hac_ν.ae_le (ae_rubioMajorant_lt_top hT₂m hq hB₂_pos hT₂b hh₂t_m hh₂t_fin),
    isMuckenhouptOneWith_iff.mpr (.of_forall fun x ↦ ?_)⟩
  have heig := apply_rubioMajorant_le hT₂m hB₂_pos hT₂hom hT₂sub hh₂t_m x
  obtain ⟨hw0, hwtop⟩ := hw'_pos x
  calc TauCeti.uncenteredMaximalFunction μ (fun z ↦ H₂ z * w' z) x
    _ = w' x * T₂ H₂ x := by
      dsimp [T₂]; simp only [ENNReal.rpow_one, ENNReal.rpow_neg_one]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hw0.ne' hwtop.ne, one_mul]
    _ ≤ w' x * (((2 * B₂ : ℝ≥0) : ℝ≥0∞) * H₂ x) := mul_le_mul_right heig _
    _ = ((2 * B₂ : ℝ≥0) : ℝ≥0∞) * (H₂ x * w' x) := by ring

end ConjugatedMajorant

section ExtrapolationAndFactorization

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma extrapolation_conjugated_lp_bound {D : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w' : X → ℝ≥0∞} (hw'_m : Measurable w')
    (hw'_pos : ∀ x, 0 < w' x ∧ w' x < ∞) (hw'_wt : IsMuckenhouptWeight μ p w')
    {κ : ℝ≥0} (hκ' : muckenhouptConst μ p w' ≤ κ) (hac_ν : μ ≪ μ.withDensity w')
    {k : X → ℝ≥0∞} (hk : AEMeasurable k (μ.withDensity w')) :
    let q : ℝ := p / (p - 1)
    let B₂ : ℝ≥0 := muckenhouptMaximalBound D q (κ ^ (q - 1)) + 1
    eLpNorm (fun x ↦ w' x ^ (-1 : ℝ) *
        TauCeti.uncenteredMaximalFunction μ (fun z ↦ k z * w' z ^ (1 : ℝ)) x)
        (ENNReal.ofReal q) (μ.withDensity w') ≤
      B₂ * eLpNorm k (ENNReal.ofReal q) (μ.withDensity w') := by
  intro q B₂
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let σ' : X → ℝ≥0∞ := fun x ↦ w' x ^ (-(1 / (p - 1)))
  have hσ'_wt : IsMuckenhouptWeight μ q σ' :=
    (isMuckenhouptWeight_dual_iff hpq hw'_m.aemeasurable (.of_forall hw'_pos)).mpr hw'_wt
  have hσ'_κ : muckenhouptConst μ q σ' ≤ (κ ^ (q - 1) : ℝ≥0) := by
    rw [muckenhouptConst_dual_eq hpq (.of_forall hw'_pos), ENNReal.coe_rpow_of_nonneg _ hq1.le]
    exact ENNReal.rpow_le_rpow hκ' hq1.le
  rcases isMuckenhouptWeight_iff.mp hσ'_wt with ⟨hσ'_m, hσ'_p, _⟩
  refine (eLpNorm_rpow_mul_uncenteredMaximalFunction_le hD hball hq hσ'_wt hσ'_κ hw'_m
    (fun g₀ ↦ by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw'_m.aemeasurable
          (.of_forall fun x ↦ (hw'_pos x).2),
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ'_m
          (hσ'_p.mono fun _ s ↦ s.2)]
      refine lintegral_congr fun x ↦ ?_; obtain ⟨hx0, hxtop⟩ := hw'_pos x
      simp only [Pi.mul_apply, σ']
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, neg_one_mul,
        show w' x * (w' x ^ (-q) * g₀ x ^ q) = (w' x * w' x ^ (-q)) * g₀ x ^ q by ring]
      congr 1
      have h1 := (ENNReal.rpow_add (x := w' x) 1 (-q) hx0.ne' hxtop.ne).symm
      rw [ENNReal.rpow_one] at h1; rw [h1]; congr 1; dsimp [q]; field_simp [hp1.ne']; ring)
    (fun u ↦ by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ'_m
          (hσ'_p.mono fun _ s ↦ s.2),
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw'_m.aemeasurable
          (.of_forall fun z ↦ (hw'_pos z).2)]
      refine lintegral_congr fun z ↦ ?_; obtain ⟨hz0, hztop⟩ := hw'_pos z
      simp only [Pi.mul_apply, σ', ENNReal.rpow_one]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        show w' z ^ (-(1 / (p - 1))) * (u z ^ q * w' z ^ q) =
          (w' z ^ (-(1 / (p - 1))) * w' z ^ q) * u z ^ q by ring,
        ← ENNReal.rpow_add _ _ hz0.ne' hztop.ne,
        show -(1 / (p - 1)) + q = 1 by dsimp [q]; field_simp [hp1.ne']; ring, ENNReal.rpow_one])
    hk (hk.mono_ac hac_ν)).trans
    (mul_le_mul_left (by dsimp [B₂]; exact ENNReal.coe_le_coe.mpr le_self_add) _)

private lemma extrapolation_pair_bound_eps {D : ℝ≥0} {μ : Measure X}
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p₀ p : ℝ} (hp₀ : 1 < p₀) (hp : 1 < p) {N₀ : ℝ≥0 → ℝ≥0}
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h_p₀ : ∀ (w₀ : X → ℝ≥0∞) (κ₀ : ℝ≥0), IsMuckenhouptWeight μ p₀ w₀ →
      muckenhouptConst μ p₀ w₀ ≤ κ₀ →
      (∫⁻ x, f x ^ p₀ * w₀ x ∂μ) ^ (1 / p₀) ≤
        (N₀ κ₀ : ℝ≥0∞) * (∫⁻ x, g x ^ p₀ * w₀ x ∂μ) ^ (1 / p₀))
    {w' : X → ℝ≥0∞} (hw'_m : Measurable w') (hw'_pos : ∀ x, 0 < w' x ∧ w' x < ∞)
    (hw'_wt : IsMuckenhouptWeight μ p w') {κ : ℝ≥0} (hκ' : muckenhouptConst μ p w' ≤ κ)
    {ψ φ : X → ℝ≥0∞} (hψ_m : Measurable ψ) (hψ_pos : ∀ x, 0 < ψ x)
    (hψ_norm : eLpNorm ψ (ENNReal.ofReal p) (μ.withDensity w') ≤ 1)
    (hφ_m : Measurable φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_norm : eLpNorm φ (ENNReal.ofReal (p / (p - 1))) (μ.withDensity w') ≤ 1)
    (hG_fin : (∫⁻ x, g x ^ p ∂(μ.withDensity w')) ^ (1 / p) ≠ ∞)
    {h₂ : X → ℝ≥0∞} (hh₂_m : Measurable h₂)
    (hh₂_int : ∫⁻ x, h₂ x ^ (p / (p - 1)) ∂(μ.withDensity w') ≤ 1)
    {ε : ℝ≥0} (hε : 0 < ε) :
    let q : ℝ := p / (p - 1)
    let B₁ : ℝ≥0 := muckenhouptMaximalBound D p κ + 1
    let B₂ : ℝ≥0 := muckenhouptMaximalBound D q (κ ^ (q - 1)) + 1
    let κ₀ : ℝ≥0 := (2 * B₂) * (2 * B₁) ^ (p₀ - 1)
    let G_norm : ℝ≥0∞ := (∫⁻ x, g x ^ p ∂(μ.withDensity w')) ^ (1 / p)
    ∫⁻ x, f x * h₂ x ∂(μ.withDensity w') ≤
      4 * (1 + (ε : ℝ≥0∞)) ^ 2 * (N₀ κ₀ : ℝ≥0∞) * (G_norm + (ε : ℝ≥0∞)) := by
  intro q B₁ B₂ κ₀ G_norm
  let ν : Measure X := μ.withDensity w'
  have hp₀1 : 0 < p₀ - 1 := sub_pos.mpr hp₀
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hac_ν : μ ≪ ν := fun s hs ↦ by
    rw [withDensity_apply_eq_zero' hw'_m.aemeasurable] at hs
    simpa [show {x | w' x ≠ 0} = univ from eq_univ_of_forall fun x ↦ (hw'_pos x).1.ne'] using hs
  have hac_μ : ν ≪ μ := withDensity_absolutelyContinuous μ w'
  let T₁ : (X → ℝ≥0∞) → (X → ℝ≥0∞) := fun u ↦ TauCeti.uncenteredMaximalFunction μ u
  let T₂ : (X → ℝ≥0∞) → (X → ℝ≥0∞) := fun k x ↦
    w' x ^ (-1 : ℝ) * TauCeti.uncenteredMaximalFunction μ (fun z ↦ k z * w' z ^ (1 : ℝ)) x
  have hT₁m : ∀ u, AEMeasurable u ν → AEMeasurable (T₁ u) ν := fun u _ ↦
    (TauCeti.measurable_uncenteredMaximalFunction μ u).aemeasurable
  have hT₂m : ∀ k, AEMeasurable k ν → AEMeasurable (T₂ k) ν := fun _ _ ↦
    ((hw'_m.pow_const _).mul (TauCeti.measurable_uncenteredMaximalFunction μ _)).aemeasurable
  have hT₁hom : ∀ (c : ℝ≥0) (u : X → ℝ≥0∞), 0 < c → AEMeasurable u ν →
      ∀ x, T₁ (fun y ↦ (c : ℝ≥0∞) * u y) x = (c : ℝ≥0∞) * T₁ u x := fun c u _ _ x ↦ by
    rw [show (fun y ↦ (c : ℝ≥0∞) * u y) = c • u by ext y; simp [ENNReal.smul_def]]
    simp [T₁, TauCeti.uncenteredMaximalFunction_const_smul]
  have hT₁sub : ∀ u : ℕ → X → ℝ≥0∞, (∀ n, AEMeasurable (u n) ν) →
      ∀ x, T₁ (fun y ↦ ∑' n : ℕ, u n y) x ≤ ∑' n : ℕ, T₁ (u n) x := fun u hu x ↦
    uncenteredMaximalFunction_tsum_le (fun n ↦ (hu n).mono_ac hac_ν) x
  have hT₁b : ∀ u, AEMeasurable u ν →
      eLpNorm (T₁ u) (ENNReal.ofReal p) ν ≤ B₁ * eLpNorm u (ENNReal.ofReal p) ν := fun u hu ↦ by
    refine eLpNorm_le_of_lintegral_rpow_le_rubio_de_francia hp_pos (hT₁m u hu) hu ?_
    have hint := lintegral_rpow_uncenteredMaximalFunction_withDensity_le (f := u)
      hD hball hp hw'_wt hκ' (by simpa only [eNorm_eq_self] using hu.mono_ac hac_ν)
    simp only [eNorm_eq_self] at hint
    exact hint.trans (mul_le_mul_left (ENNReal.rpow_le_rpow
      (by dsimp [B₁]; exact ENNReal.coe_le_coe.mpr le_self_add) hp_pos.le) _)
  have hT₂b : ∀ k, AEMeasurable k ν →
      eLpNorm (T₂ k) (ENNReal.ofReal q) ν ≤ B₂ * eLpNorm k (ENNReal.ofReal q) ν := fun k hk ↦
    extrapolation_conjugated_lp_bound hD hball hp hw'_m hw'_pos hw'_wt hκ' hac_ν hk
  have hε_pos : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
  have hGε_pos : G_norm + (ε : ℝ≥0∞) ≠ 0 := (pos_of_gt (lt_of_lt_of_le hε_pos le_add_self)).ne'
  have hGε_top : G_norm + (ε : ℝ≥0∞) ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hG_fin, ENNReal.coe_ne_top⟩
  let h₁ : X → ℝ≥0∞ := fun x ↦ g x / (G_norm + ε) + (ε : ℝ≥0∞) * ψ x
  let h₂t : X → ℝ≥0∞ := fun x ↦ h₂ x + (ε : ℝ≥0∞) * φ x
  have hh₁_m : AEMeasurable h₁ ν :=
    ((hg.mono_ac hac_μ).div_const _).add (hψ_m.aemeasurable.const_mul _)
  have hh₂t_m : AEMeasurable h₂t ν := hh₂_m.aemeasurable.add (hφ_m.aemeasurable.const_mul _)
  have hg_div : eLpNorm (fun x ↦ g x / (G_norm + ε)) (ENNReal.ofReal p) ν ≤ 1 := by
    rw [show (fun x ↦ g x / (G_norm + ε)) = fun x ↦ (G_norm + ε)⁻¹ * g x by
        ext x; exact ENNReal.div_eq_inv_mul,
      eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp_pos),
      TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
        (hg.mono_ac hac_μ), ENNReal.toReal_ofReal hp_pos.le]
    exact (mul_le_mul_right (le_self_add : G_norm ≤ G_norm + ε) _).trans_eq
      (ENNReal.inv_mul_cancel hGε_pos hGε_top)
  have hh₂_n : eLpNorm h₂ (ENNReal.ofReal q) ν ≤ 1 := by
    rw [TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hh₂_m.aemeasurable, ENNReal.toReal_ofReal hq_pos.le]
    exact (ENNReal.rpow_le_rpow hh₂_int (by positivity)).trans_eq (ENNReal.one_rpow _)
  have hh₁_norm : eLpNorm h₁ (ENNReal.ofReal p) ν ≤ 1 + (ε : ℝ≥0∞) :=
    eLpNorm_perturbed_le_one_add hp.le hg_div hψ_norm ε
  have hh₂t_norm : eLpNorm h₂t (ENNReal.ofReal q) ν ≤ 1 + (ε : ℝ≥0∞) :=
    eLpNorm_perturbed_le_one_add hq.le hh₂_n hφ_norm ε
  have hB₁_pos : 0 < B₁ := by dsimp [B₁]; positivity
  have hB₂_pos : 0 < B₂ := by dsimp [B₂]; positivity
  let H₁ : X → ℝ≥0∞ := rubioMajorant T₁ B₁ h₁
  let H₂ : X → ℝ≥0∞ := rubioMajorant T₂ B₂ h₂t
  have hH₁_m : AEMeasurable H₁ ν := aemeasurable_rubioMajorant hT₁m B₁ hh₁_m
  have h1ε_lt : 1 + (ε : ℝ≥0∞) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.coe_lt_top⟩
  have hH₁_fin_μ : ∀ᵐ x ∂μ, H₁ x < ∞ :=
    hac_ν.ae_le <| ae_rubioMajorant_lt_top hT₁m hp.le hB₁_pos hT₁b hh₁_m (hh₁_norm.trans_lt h1ε_lt)
  obtain ⟨hH₂_m, hH₂_fin_μ, hH₂w_A1⟩ :=
    isMuckenhouptOneWith_rubioMajorant_conjugated hw'_m hw'_pos hac_ν hq.le hB₂_pos hT₂b hh₂t_m
      (hh₂t_norm.trans_lt h1ε_lt)
  have hH₁_pos : ∀ x, 0 < H₁ x := fun x ↦ rubioMajorant_pos_of_pos T₁ B₁
    (lt_of_lt_of_le (ENNReal.mul_pos hε_pos.ne' (hψ_pos x).ne') le_add_self)
  have hH₂_pos : ∀ x, 0 < H₂ x := fun x ↦ rubioMajorant_pos_of_pos T₂ B₂
    (lt_of_lt_of_le (ENNReal.mul_pos hε_pos.ne' (hφ_pos x).ne') le_add_self)
  have hH₁_A1 : IsMuckenhouptOneWith (2 * B₁) μ H₁ := isMuckenhouptOneWith_iff.mpr
    (.of_forall fun x ↦ apply_rubioMajorant_le hT₁m hB₁_pos hT₁hom hT₁sub hh₁_m x)
  have hH₁_m_μ : AEMeasurable H₁ μ := hH₁_m.mono_ac hac_ν
  have hH₂w_m_μ : AEMeasurable (fun x ↦ H₂ x * w' x) μ :=
    (hH₂_m.mono_ac hac_ν).mul hw'_m.aemeasurable
  have hH₁_pos_μ : ∀ᵐ x ∂μ, 0 < H₁ x ∧ H₁ x < ∞ := hH₁_fin_μ.mono fun x hx ↦ ⟨hH₁_pos x, hx⟩
  have hH₂w_pos_μ : ∀ᵐ x ∂μ, 0 < H₂ x * w' x ∧ H₂ x * w' x < ∞ :=
    hH₂_fin_μ.mono fun x hx ↦ ⟨ENNReal.mul_pos (hH₂_pos x).ne' (hw'_pos x).1.ne',
      ENNReal.mul_lt_top hx (hw'_pos x).2⟩
  let W : X → ℝ≥0∞ := fun x ↦ (H₂ x * w' x) * H₁ x ^ (1 - p₀)
  have hW_wt : IsMuckenhouptWeight μ p₀ W :=
    (isMuckenhouptOne_iff.mpr ⟨hH₂w_m_μ, hH₂w_pos_μ, 2 * B₂, hH₂w_A1⟩).isMuckenhouptWeight_mul_rpow
      (isMuckenhouptOne_iff.mpr ⟨hH₁_m_μ, hH₁_pos_μ, 2 * B₁, hH₁_A1⟩) hp₀
  have hW_κ₀ : muckenhouptConst μ p₀ W ≤ κ₀ :=
    (muckenhouptConst_mul_rpow_le_of_isMuckenhouptOneWith hH₂w_m_μ hH₁_m_μ
      hH₂w_pos_μ hH₁_pos_μ hH₂w_A1 hH₁_A1 hp₀).trans_eq <| by
        dsimp [κ₀]; congr 1; rw [ENNReal.coe_rpow_of_nonneg _ hp₀1.le]; push_cast; rfl
  have hH₁H₂_int : ∫⁻ x, H₁ x * H₂ x ∂ν ≤ 4 * (1 + (ε : ℝ≥0∞)) ^ 2 := by
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hH₁_m hH₂_m
    have he₁ := (TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hH₁_m).trans (by rw [ENNReal.toReal_ofReal hp_pos.le])
    have he₂ := (TauCeti.eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hH₂_m).trans (by rw [ENNReal.toReal_ofReal hq_pos.le])
    rw [← he₁, ← he₂] at hhold
    exact hhold.trans <| (mul_le_mul
      ((eLpNorm_rubioMajorant_le hT₁m hp.le hB₁_pos hT₁b hh₁_m).trans
        (mul_le_mul_right hh₁_norm 2))
      ((eLpNorm_rubioMajorant_le hT₂m hq.le hB₂_pos hT₂b hh₂t_m).trans
        (mul_le_mul_right hh₂t_norm 2)) zero_le zero_le).trans_eq (by ring)
  exact (extrapolation_holder_pairing hp₀ hw'_m hw'_pos hf hH₁_m_μ (hH₂_m.mono_ac hac_ν)
    hH₁_pos hH₂_pos hH₁_fin_μ hH₂_fin_μ
    (fun x ↦ le_self_add.trans (le_rubioMajorant T₂ B₂ h₂t x)) hGε_top
    (fun x ↦ (ENNReal.mul_div_cancel hGε_pos hGε_top).symm.trans_le
      (mul_le_mul_right (le_self_add.trans (le_rubioMajorant T₁ B₁ h₁ x)) _))
    (hH₁H₂_int.trans_lt (by finiteness)).ne (h_p₀ W κ₀ hW_wt hW_κ₀)).trans
    ((mul_le_mul_right hH₁H₂_int _).trans_eq (by ring))

/-- **Rubio de Francia universal extrapolation theorem** (explicit bound form): if `1 < p₀`,
`1 < p`, and a pair `(f, g)` of `μ`-almost everywhere measurable `ℝ≥0∞`-valued functions satisfies
`(∫⁻ x, f x ^ p₀ * w₀ x ∂μ) ^ (1 / p₀) ≤ N₀ κ₀ * (∫⁻ x, g x ^ p₀ * w₀ x ∂μ) ^ (1 / p₀)` for all
`w₀ ∈ A_{p₀}(μ)` with `muckenhouptConst μ p₀ w₀ ≤ κ₀`, then for every `w ∈ A_p(μ)` and every
`κ : ℝ≥0` with `muckenhouptConst μ p w ≤ κ`,
`(∫⁻ x, f x ^ p * w x ∂μ) ^ (1 / p) ≤ extrapolationBound D p₀ p N₀ κ *
  (∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p)`. -/
theorem rubio_de_francia_extrapolation {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p₀ p : ℝ} (hp₀ : 1 < p₀) (hp : 1 < p) (N₀ : ℝ≥0 → ℝ≥0)
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h_p₀ : ∀ (w₀ : X → ℝ≥0∞) (κ₀ : ℝ≥0), IsMuckenhouptWeight μ p₀ w₀ →
      muckenhouptConst μ p₀ w₀ ≤ κ₀ →
      (∫⁻ x, f x ^ p₀ * w₀ x ∂μ) ^ (1 / p₀) ≤
        (N₀ κ₀ : ℝ≥0∞) * (∫⁻ x, g x ^ p₀ * w₀ x ∂μ) ^ (1 / p₀))
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) {κ : ℝ≥0}
    (hκ : muckenhouptConst μ p w ≤ κ) :
    (∫⁻ x, f x ^ p * w x ∂μ) ^ (1 / p) ≤
      (extrapolationBound D p₀ p N₀ κ : ℝ≥0∞) * (∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hp₀1 : 0 < p₀ - 1 := sub_pos.mpr hp₀
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq_pos : 0 < q := hpq.symm.pos
  rcases isMuckenhouptWeight_iff.mp hw with ⟨hw_meas, hw_pos, _⟩
  obtain ⟨w', hw'_m, hw'_pos, hw_ae⟩ := exists_measurable_pos_ae_eq hw_meas hw_pos
  have hw'_wt : IsMuckenhouptWeight μ p w' := hw.congr_ae hw_ae
  have hκ' : muckenhouptConst μ p w' ≤ κ := muckenhouptConst_congr_ae hw_ae ▸ hκ
  let ν : Measure X := μ.withDensity w'
  have : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top (.of_forall fun x ↦ (hw'_pos x).2.ne)
  have hint_ν : ∀ u : X → ℝ≥0∞, ∫⁻ x, u x ^ p * w x ∂μ = ∫⁻ x, u x ^ p ∂ν := fun u ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw'_m.aemeasurable
      (.of_forall fun x ↦ (hw'_pos x).2)]
    exact lintegral_congr_ae (hw_ae.mono fun x hx ↦ by simp [hx, mul_comm])
  rw [hint_ν f, hint_ν g]
  set G_norm : ℝ≥0∞ := (∫⁻ x, g x ^ p ∂ν) ^ (1 / p)
  let B₁ : ℝ≥0 := muckenhouptMaximalBound D p κ + 1
  let B₂ : ℝ≥0 := muckenhouptMaximalBound D q (κ ^ (q - 1)) + 1
  let κ₀ : ℝ≥0 := (2 * B₂) * (2 * B₁) ^ (p₀ - 1)
  have hext_eq : (extrapolationBound D p₀ p N₀ κ : ℝ≥0∞) = (4 * N₀ κ₀ : ℝ≥0) := by
    rw [extrapolationBound_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hp₀, hp⟩).elim]
  rw [hext_eq]
  rcases eq_or_ne G_norm ∞ with hG_top | hG_fin
  · rcases eq_or_ne (N₀ κ₀) 0 with hN₀0 | hN₀_pos
    · have h1_le : muckenhouptConst μ p₀ (fun _ ↦ 1) ≤ κ₀ := by
        refine (muckenhouptConst_le_of_isMuckenhouptOneWith (isMuckenhouptOneWith_one_const μ 1)
          (.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩) hp₀).trans ?_
        rw [ENNReal.coe_one, ENNReal.one_le_coe_iff]
        have h2B₁ : (1 : ℝ≥0) ≤ 2 * B₁ :=
          (by norm_num : (1 : ℝ≥0) ≤ 2 * 1).trans (mul_le_mul_right le_add_self 2)
        have h2B₂ : (1 : ℝ≥0) ≤ 2 * B₂ :=
          (by norm_num : (1 : ℝ≥0) ≤ 2 * 1).trans (mul_le_mul_right le_add_self 2)
        exact (by simp : (1 : ℝ≥0) = 1 * 1 ^ (p₀ - 1)).trans_le
          (mul_le_mul h2B₂ (NNReal.rpow_le_rpow h2B₁ hp₀1.le) zero_le zero_le)
      have hf0 := h_p₀ (fun _ ↦ 1) κ₀
        (isMuckenhouptWeight_const μ hp₀ zero_lt_one ENNReal.one_lt_top) h1_le
      rw [hN₀0, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hf0
      have hf0_int : ∫⁻ x, f x ^ p₀ ∂μ = 0 := by
        simpa using (hf0.resolve_right fun h ↦ (one_div_pos.mpr hp₀_pos).not_gt h.2).1
      have hf_ae0 : ∀ᵐ x ∂μ, f x = 0 := by
        filter_upwards [(lintegral_eq_zero_iff' (hf.pow_const p₀)).mp hf0_int] with x hx
        exact ((ENNReal.rpow_eq_zero_iff.mp hx).resolve_right fun h ↦ hp₀_pos.not_gt h.2).1
      have hf_ν0 : ∀ᵐ x ∂ν, f x ^ p = 0 := by
        filter_upwards [(withDensity_absolutelyContinuous μ w').ae_le hf_ae0] with x hx
        simp [hx, ENNReal.zero_rpow_of_pos hp_pos]
      rw [lintegral_congr_ae hf_ν0, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    · have h4N_pos : ((4 * N₀ κ₀ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp [hN₀_pos]
      rw [hG_top, ENNReal.mul_top h4N_pos]; exact le_top
  obtain ⟨ψ, hψ_m, hψ_pos, hψ_norm⟩ := exists_measurable_pos_eLpNorm_le_one ν hp_pos
  obtain ⟨φ, hφ_m, hφ_pos, hφ_norm⟩ := exists_measurable_pos_eLpNorm_le_one ν hq_pos
  refine rpow_lintegral_rpow_le_of_forall_lintegral_mul_le hpq f fun h₂ hh₂_m hh₂_int ↦ ?_
  let ε_seq : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hε_tend : Tendsto (fun n : ℕ ↦ (ε_seq n : ℝ≥0∞)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ (ε_seq n : ℝ≥0∞)) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ by
      ext n; dsimp [ε_seq]
      rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), ENNReal.coe_natCast]]
    exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have h1ε_tend : Tendsto (fun n : ℕ ↦ (1 + (ε_seq n : ℝ≥0∞)) ^ 2) atTop (𝓝 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ 1 + (ε_seq n : ℝ≥0∞)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hε_tend
    rw [add_zero] at hadd
    simpa only [sq, mul_one] using ENNReal.Tendsto.mul hadd (.inr ENNReal.one_ne_top)
      hadd (.inr ENNReal.one_ne_top)
  have hleft : Tendsto (fun n : ℕ ↦ 4 * (1 + (ε_seq n : ℝ≥0∞)) ^ 2 * (N₀ κ₀ : ℝ≥0∞))
      atTop (𝓝 ((4 * 1 * (N₀ κ₀ : ℝ≥0∞)))) :=
    ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h1ε_tend (.inr (by norm_num)))
      (.inr ENNReal.coe_ne_top)
  rw [mul_one, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul] at hleft
  have hrhs_tend : Tendsto
      (fun n : ℕ ↦ 4 * (1 + (ε_seq n : ℝ≥0∞)) ^ 2 * (N₀ κ₀ : ℝ≥0∞) * (G_norm + (ε_seq n : ℝ≥0∞)))
      atTop (𝓝 (((4 * N₀ κ₀ : ℝ≥0) : ℝ≥0∞) * G_norm)) :=
    ENNReal.Tendsto.mul hleft (.inr hG_fin)
      (by simpa only [add_zero] using tendsto_const_nhds.add hε_tend) (.inr ENNReal.coe_ne_top)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tend fun n ↦
    extrapolation_pair_bound_eps hD hball hp₀ hp hf hg h_p₀ hw'_m hw'_pos hw'_wt hκ'
      hψ_m (fun x ↦ (hψ_pos x).1) hψ_norm hφ_m (fun x ↦ (hφ_pos x).1) hφ_norm hG_fin
      hh₂_m hh₂_int (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))

/-- **Rubio de Francia universal extrapolation theorem** (existential monotone-bound form): if
`1 < p₀`, `1 < p`, and `N₀ : ℝ≥0 → ℝ≥0` is monotone, there exists a monotone function
`N_p : ℝ≥0 → ℝ≥0` depending only on `D`, `p₀`, `p`, and `N₀` (independent of `f` and `g`) such that
every `μ`-almost everywhere measurable pair `(f, g)` satisfying the weighted $L^{p_0}$ estimate for
all `w₀ ∈ A_{p₀}(μ)` also satisfies the weighted $L^p$ estimate with bound `N_p` for all
`w ∈ A_p(μ)`. -/
theorem exists_extrapolation_bound {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p₀ p : ℝ} (hp₀ : 1 < p₀) (hp : 1 < p) {N₀ : ℝ≥0 → ℝ≥0} (hN₀ : Monotone N₀) :
    ∃ N_p : ℝ≥0 → ℝ≥0, Monotone N_p ∧ ∀ {f g : X → ℝ≥0∞},
      AEMeasurable f μ → AEMeasurable g μ →
      (∀ (w₀ : X → ℝ≥0∞) (κ₀ : ℝ≥0), IsMuckenhouptWeight μ p₀ w₀ →
        muckenhouptConst μ p₀ w₀ ≤ κ₀ →
        (∫⁻ x, f x ^ p₀ * w₀ x ∂μ) ^ (1 / p₀) ≤
          (N₀ κ₀ : ℝ≥0∞) * (∫⁻ x, g x ^ p₀ * w₀ x ∂μ) ^ (1 / p₀)) →
      ∀ (w : X → ℝ≥0∞) (κ : ℝ≥0), IsMuckenhouptWeight μ p w →
        muckenhouptConst μ p w ≤ κ →
        (∫⁻ x, f x ^ p * w x ∂μ) ^ (1 / p) ≤
          (N_p κ : ℝ≥0∞) * (∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) :=
  ⟨extrapolationBound D p₀ p N₀, extrapolationBound_mono D p₀ p hN₀,
    fun hf hg h_p₀ _ _ hw hκ ↦ rubio_de_francia_extrapolation hD hball hp₀ hp N₀ hf hg h_p₀ hw hκ⟩

end ExtrapolationAndFactorization

/-! ### 5. Full-Range Fefferman–Stein Vector-Valued Maximal Inequality and Witnesses -/

section FeffermanSteinAndWitnesses

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]


/-- **Full-range Fefferman–Stein vector-valued maximal inequality** (`L^p(ℓ^r)` seminorm form,
uncentered operator): for any `1 < p` and `1 < r` (without requiring `r ≤ p`), there exists
`C : ℝ≥0` (`0 < C`) depending only on `p`, `r`, and `D` such that
`(∫⁻ x, (∑' i, uncenteredMaximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ) ^ (1 / p) ≤
  C * (∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ) ^ (1 / p)`. -/
theorem exists_rpow_lintegral_rpow_tsum_uncenteredMaximalFunction_le
    {ι F : Type*} [Countable ι] [ENorm F] {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : ι → X → F), (∀ i, AEMeasurable (fun x ↦ ‖f i x‖ₑ) μ) →
      (∫⁻ x, (∑' i, TauCeti.uncenteredMaximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ) ^ (1 / p) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  let N₀ : ℝ≥0 → ℝ≥0 := muckenhouptMaximalBound D r
  let C : ℝ≥0 := extrapolationBound D r p N₀ 1 + 1
  refine ⟨C, by dsimp [C]; positivity, fun f hf ↦ ?_⟩
  let F_lhs : X → ℝ≥0∞ := fun x ↦ (∑' i, TauCeti.uncenteredMaximalFunction μ (f i) x ^ r) ^ (1 / r)
  let G_rhs : X → ℝ≥0∞ := fun x ↦ (∑' i, ‖f i x‖ₑ ^ r) ^ (1 / r)
  have hF_m : AEMeasurable F_lhs μ :=
    (AEMeasurable.tsum (L := SummationFilter.unconditional ι) fun i ↦
      ((TauCeti.measurable_uncenteredMaximalFunction μ (f i)).pow_const r).aemeasurable).pow_const _
  have hG_m : AEMeasurable G_rhs μ :=
    (AEMeasurable.tsum (L := SummationFilter.unconditional ι) fun i ↦
      (hf i).pow_const r).pow_const _
  have h_diag : ∀ (w₀ : X → ℝ≥0∞) (κ₀ : ℝ≥0), IsMuckenhouptWeight μ r w₀ →
      muckenhouptConst μ r w₀ ≤ κ₀ →
      (∫⁻ x, F_lhs x ^ r * w₀ x ∂μ) ^ (1 / r) ≤
        (N₀ κ₀ : ℝ≥0∞) * (∫⁻ x, G_rhs x ^ r * w₀ x ∂μ) ^ (1 / r) := by
    intro w₀ κ₀ hw₀ hκ₀
    rcases isMuckenhouptWeight_iff.mp hw₀ with ⟨hw₀_m, hw₀_pos, _⟩
    have hF_r : ∀ x, F_lhs x ^ r = ∑' i, TauCeti.uncenteredMaximalFunction μ (f i) x ^ r :=
      fun x ↦ by
        dsimp [F_lhs]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
    have hG_r : ∀ x, G_rhs x ^ r = ∑' i, ‖f i x‖ₑ ^ r := fun x ↦ by
      dsimp [G_rhs]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
    have hsum_int : ∫⁻ x, F_lhs x ^ r * w₀ x ∂μ ≤
        (N₀ κ₀ : ℝ≥0∞) ^ r * ∫⁻ x, G_rhs x ^ r * w₀ x ∂μ := by
      simp_rw [hF_r, hG_r, ← ENNReal.tsum_mul_right]
      have hm1 : ∀ i, AEMeasurable
          (fun x ↦ TauCeti.uncenteredMaximalFunction μ (f i) x ^ r * w₀ x) μ := fun i ↦
        ((TauCeti.measurable_uncenteredMaximalFunction μ (f i)).pow_const r).aemeasurable.mul hw₀_m
      have hm2 : ∀ i, AEMeasurable (fun x ↦ ‖f i x‖ₑ ^ r * w₀ x) μ :=
        fun i ↦ ((hf i).pow_const r).mul hw₀_m
      rw [lintegral_tsum hm1, lintegral_tsum hm2, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun i ↦ ?_
      have hi := lintegral_rpow_uncenteredMaximalFunction_withDensity_le hD hball hr hw₀ hκ₀ (hf i)
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw₀_m
          (hw₀_pos.mono fun _ s ↦ s.2),
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw₀_m
          (hw₀_pos.mono fun _ s ↦ s.2)] at hi
      simpa only [Pi.mul_apply, mul_comm (w₀ _), N₀] using hi
    exact (ENNReal.rpow_le_rpow hsum_int (by positivity)).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
  have hext := rubio_de_francia_extrapolation hD hball hr hp N₀ hF_m hG_m h_diag
    (isMuckenhouptWeight_const μ hp zero_lt_one ENNReal.one_lt_top)
    (muckenhouptConst_le_of_isMuckenhouptOneWith (isMuckenhouptOneWith_one_const μ 1)
      (.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩) hp)
  have hFp : ∀ x, F_lhs x ^ p * 1 =
      (∑' i, TauCeti.uncenteredMaximalFunction μ (f i) x ^ r) ^ (p / r) := fun x ↦ by
    dsimp [F_lhs]; rw [mul_one, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hGp : ∀ x, G_rhs x ^ p * 1 = (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) := fun x ↦ by
    dsimp [G_rhs]; rw [mul_one, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  simp_rw [hFp, hGp] at hext
  exact hext.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr le_self_add) _)

/-- **Full-range Fefferman–Stein vector-valued maximal inequality** (integral power form,
uncentered operator). -/
theorem exists_lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le
    {ι F : Type*} [Countable ι] [ENorm F] {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : ι → X → F), (∀ i, AEMeasurable (fun x ↦ ‖f i x‖ₑ) μ) →
      ∫⁻ x, (∑' i, TauCeti.uncenteredMaximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ ≤
        (C : ℝ≥0∞) ^ p * ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_rpow_lintegral_rpow_tsum_uncenteredMaximalFunction_le (ι := ι) (F := F) hD hball hp hr
  exact ⟨C, hC_pos, fun f hf ↦ rpow_fefferman_stein_of_seminorm hp (hC f hf)⟩

/-- **Full-range Fefferman–Stein vector-valued maximal inequality** (`L^p(ℓ^r)` seminorm form,
centered operator). -/
theorem exists_rpow_lintegral_rpow_tsum_maximalFunction_le
    {ι F : Type*} [Countable ι] [ENorm F] {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : ι → X → F), (∀ i, AEMeasurable (fun x ↦ ‖f i x‖ₑ) μ) →
      (∫⁻ x, (∑' i, TauCeti.maximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ) ^ (1 / p) ≤
        (C : ℝ≥0∞) * (∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ) ^ (1 / p) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_rpow_lintegral_rpow_tsum_uncenteredMaximalFunction_le (ι := ι) (F := F) hD hball hp hr
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  exact (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
    (tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow
      (TauCeti.maximalFunction_le_uncenteredMaximalFunction μ (f i) x) hr_pos.le)
    (by positivity [zero_lt_one.trans hp])) (by positivity [zero_lt_one.trans hp])).trans (hC f hf)

/-- **Full-range Fefferman–Stein vector-valued maximal inequality** (integral power form, centered
operator). -/
theorem exists_lintegral_rpow_tsum_maximalFunction_rpow_le
    {ι F : Type*} [Countable ι] [ENorm F] {D : ℝ≥0} {μ : Measure X} [SigmaFinite μ]
    (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : ι → X → F), (∀ i, AEMeasurable (fun x ↦ ‖f i x‖ₑ) μ) →
      ∫⁻ x, (∑' i, TauCeti.maximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ ≤
        (C : ℝ≥0∞) ^ p * ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_rpow_lintegral_rpow_tsum_maximalFunction_le (ι := ι) (F := F) hD hball hp hr
  exact ⟨C, hC_pos, fun f hf ↦ rpow_fefferman_stein_of_seminorm hp (hC f hf)⟩


end FeffermanSteinAndWitnesses

end MeasureTheory

end
