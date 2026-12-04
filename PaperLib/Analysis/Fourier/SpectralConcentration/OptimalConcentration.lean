/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralConcentration.Basic
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

import PaperLib.MeasureTheory.Function.Equimeasurable
import PaperLib.MeasureTheory.Function.MaximalRearrangement
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Paley–Wiener Rearrangement Concentration and Quotient Antitonicity

For bandwidth $B \in \mathbb{R}$ and window length $s \ge 0$, the interval concentration function
`MeasureTheory.Lp.paleyWienerConcentration B s` ($\lambda_B(s)$) records the supremum of
$\int_{-s/2}^{s/2} |f(x)|^2\,\mathrm{d}x$ over unit-norm functions $f \in \mathrm{PW}^2_B$.
Donoho and Stark (1989) conjectured that symmetric intervals maximize the $L^2$-concentration of
Paley–Wiener functions among all measurable subsets $S \subset \mathbb{R}$ of a given finite
Lebesgue measure, in the decreasing-rearrangement form
\[
  \int_{(0, s]} (|g|^2)^*(x)\,\mathrm{d}x \le \lambda_B(s)\,\|g\|_{L^2(\mathbb{R})}^2
  \qquad (B > 0,\; s \ge 0,\; g \in \mathrm{PW}^2_B).
\]

Building on `PaperLib.Analysis.Fourier.SpectralConcentration.Basic`,
`TauCeti.MeasureTheory.Function.DecreasingRearrangement`,
`PaperLib.MeasureTheory.Function.Equimeasurable`, and
`PaperLib.MeasureTheory.Function.MaximalRearrangement`, this module provides under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional rearrangement bounds, integrability, and sharpness**:
   * `PaperLib.MeasureTheory.Lp.lintegral_decreasingRearrangement_norm_sq_le_two_mul_mul`: linear
     and unit-norm upper bound $\int_{(0, s]} (|g|^2)^* \le \min(2Bs, 1)\,\|g\|^2$ for $B \ge 0$,
     $s \ge 0$, and $g \in \mathrm{PW}^2_B$.
   * `PaperLib.MeasureTheory.Lp.exists_not_isPaleyWiener_lintegral_decreasingRearrangement_gt`:
     sharpness witness showing the bandlimited hypothesis `Lp.IsPaleyWiener B g` cannot be dropped
     for any $B \in \mathbb{R}$ and $s > 0$.
   * `PaperLib.MeasureTheory.Lp.exists_isPaleyWiener_gt_smaller_bandwidth`: strict bandwidth
     separation showing that for any $0 < B_1 < B_2$ there exist $s > 0$ and unit-norm
     $g \in \mathrm{PW}^2_{B_2}$ whose rearrangement concentration on $(0, s]$ strictly exceeds
     $\lambda_{B_1}(s)$.
   * `PaperLib.MeasureTheory.Lp.integrableOn_Ioi_toReal_decreasingRearrangement_norm_sq`,
     `PaperLib.MeasureTheory.Lp.integrableOn_Ioc_toReal_decreasingRearrangement_norm_sq`,
     `PaperLib.MeasureTheory.Lp.integrableOn_Ioo_toReal_decreasingRearrangement_norm_sq`: Bochner
     integrability on $(0, \infty)$, $(0, s]$, and $(0, s)$ of the real-valued decreasing
     rearrangement of $|g|^2$ for any $g \in L^2(\mathbb{R}, \mathbb{C})$.
2. **Optimal Paley–Wiener rearrangement concentration property and conditional consequences**:
   * `PaperLib.MeasureTheory.Lp.OptimalPaleyWienerConcentration`: the Donoho–Stark optimal
     rearrangement concentration property for $B > 0$, $s \ge 0$, and $g \in \mathrm{PW}^2_B$.
   * `PaperLib.MeasureTheory.Lp.setIntegral_norm_sq_le_paleyWienerConcentration`: conditional
     homogeneous concentration bound $\int_S |g|^2 \le \lambda_B(|S|)\,\|g\|^2$ for every
     measurable set $S \subset \mathbb{R}$ of finite Lebesgue measure via the Hardy–Littlewood
     rearrangement inequality.
   * `PaperLib.MeasureTheory.Lp.antitoneOn_paleyWienerConcentration_div`,
     `PaperLib.MeasureTheory.Lp.deriv_paleyWienerConcentration_le_div`: conditional antitonicity
     of $s \mapsto \lambda_B(s)/s$ on $(0, \infty)$ (proved via
     `Measure.antitone_maximalRearrangement` on $[-b/2, b/2]$) and the derivative–quotient
     inequality $\lambda_B'(s) \le \lambda_B(s)/s$.

## Main definitions

* `PaperLib.MeasureTheory.Lp.OptimalPaleyWienerConcentration`

## Main results

* `PaperLib.MeasureTheory.Lp.lintegral_decreasingRearrangement_norm_sq_le_two_mul_mul`
* `PaperLib.MeasureTheory.Lp.exists_not_isPaleyWiener_lintegral_decreasingRearrangement_gt`
* `PaperLib.MeasureTheory.Lp.exists_isPaleyWiener_gt_smaller_bandwidth`
* `PaperLib.MeasureTheory.Lp.integrableOn_Ioi_toReal_decreasingRearrangement_norm_sq`
* `PaperLib.MeasureTheory.Lp.integrableOn_Ioc_toReal_decreasingRearrangement_norm_sq`
* `PaperLib.MeasureTheory.Lp.integrableOn_Ioo_toReal_decreasingRearrangement_norm_sq`
* `PaperLib.MeasureTheory.Lp.setIntegral_norm_sq_le_paleyWienerConcentration`
* `PaperLib.MeasureTheory.Lp.antitoneOn_paleyWienerConcentration_div`
* `PaperLib.MeasureTheory.Lp.deriv_paleyWienerConcentration_le_div`

## References

* R. E. A. C. Paley and N. Wiener, *Fourier Transforms in the Complex Domain*, Colloquium
  Publications, vol. 19, American Mathematical Society, 1934, `doi:10.1090/coll/019`.
* D. Slepian and H. O. Pollak, *Prolate Spheroidal Wave Functions, Fourier Analysis and
  Uncertainty - I*, Bell System Technical Journal **40** (1961), 43–63,
  `doi:10.1002/j.1538-7305.1961.tb03976.x`.
* D. L. Donoho and P. B. Stark, *Uncertainty Principles and Signal Recovery*, SIAM J. Appl. Math.
  **49** (1989), no. 3, 906–931, `doi:10.1137/0149053`.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics, vol. 249,
  Springer, 2014, `doi:10.1007/978-1-4939-1194-3`.
-/

public noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory.Lp

section Helpers

private lemma aemeasurable_enorm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    AEMeasurable (fun y : ℝ ↦ ‖g y‖ₑ ^ 2) volume :=
  ((Lp.memLp g).aestronglyMeasurable.eNorm).pow_const 2

private lemma enorm_sq_eq_ofReal (g : Lp ℂ 2 (volume : Measure ℝ)) (y : ℝ) :
    ‖g y‖ₑ ^ 2 = ENNReal.ofReal (‖g y‖ ^ 2) := by
  rw [← ofReal_norm (g y), ← ENNReal.ofReal_pow (norm_nonneg _) 2]

private lemma setLIntegral_norm_sq_eq_ofReal (g : Lp ℂ 2 (volume : Measure ℝ)) (S : Set ℝ) :
    ∫⁻ x in S, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in S, ‖g x‖ ^ 2) := by
  simp_rw [enorm_sq_eq_ofReal]
  exact (ofReal_integral_eq_lintegral_ofReal ((Lp.memLp g).norm.integrable_sq.integrableOn)
    (.of_forall fun _ ↦ sq_nonneg _)).symm

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ y : ℝ, ‖g y‖ₑ ^ 2 = ENNReal.ofReal (‖g‖ ^ 2) := by
  simp_rw [enorm_sq_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).norm.integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _), _root_.MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]

private lemma setLIntegral_le_lintegral_Ioc_decreasingRearrangement
    {h : ℝ → ℝ≥0∞} (hh : AEMeasurable h volume) {S : Set ℝ} (hS : MeasurableSet S)
    (hSfin : volume S ≠ ⊤) :
    ∫⁻ x in S, h x ≤ ∫⁻ x in Set.Ioc 0 (volume.real S), volume.decreasingRearrangement h x := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ volume.real S) with h0 | hpos
  · have hS0 : volume S = 0 :=
      (ENNReal.toReal_eq_zero_iff (volume S)).1 h0.symm |>.resolve_right hSfin
    rw [Measure.restrict_eq_zero.2 hS0, lintegral_zero_measure]
    exact zero_le
  · let k : ℝ → ℝ≥0∞ := S.indicator fun _ ↦ 1
    have hk_meas : AEMeasurable k volume := (measurable_const.indicator hS).aemeasurable
    have hLHS : ∫⁻ x, h x * k x = ∫⁻ x in S, h x := by
      have hmul : (fun x ↦ h x * k x) = S.indicator h := by
        ext x; by_cases hx : x ∈ S <;> simp [k, hx]
      rw [hmul, lintegral_indicator hS]
    have hRHS : ∫⁻ x in Set.Ioi 0,
          volume.decreasingRearrangement h x * volume.decreasingRearrangement k x =
        ∫⁻ x in Set.Ioc 0 (volume.real S), volume.decreasingRearrangement h x := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hk_rearr : ∀ x > 0, volume.decreasingRearrangement k x =
          if x < volume.real S then 1 else 0 := fun x hx ↦ by
        rw [Measure.decreasingRearrangement_indicator]
        by_cases hlt : x < volume.real S
        · have hlt' : ENNReal.ofReal x < volume S := by
            rw [← ENNReal.ofReal_toReal hSfin]
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).2 hlt
          simp [hlt, hlt']
        · have hle' : volume S ≤ ENNReal.ofReal x := by
            rw [← ENNReal.ofReal_toReal hSfin]
            exact ENNReal.ofReal_le_ofReal (not_lt.1 hlt)
          simp [hlt, hle'.not_gt]
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 (volume.real S) ∪ Set.Ici (volume.real S) := by
        ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
        exact ⟨fun hx ↦ (lt_or_ge x (volume.real S)).imp (fun hlt ↦ ⟨hx, hlt⟩) id,
          fun h ↦ h.elim And.left fun hge ↦ hpos.trans_le hge⟩
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) (volume.real S)) (Set.Ici (volume.real S)) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2
      rw [hsplit, lintegral_union measurableSet_Ici hdisj]
      have hhead : ∫⁻ x in Set.Ioo 0 (volume.real S),
          volume.decreasingRearrangement h x * volume.decreasingRearrangement k x =
          ∫⁻ x in Set.Ioo 0 (volume.real S), volume.decreasingRearrangement h x := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        rw [hk_rearr x hx.1, ite_eq_left_iff.2 (fun h ↦ (h hx.2).elim), mul_one]
      have htail : ∫⁻ x in Set.Ici (volume.real S),
          volume.decreasingRearrangement h x * volume.decreasingRearrangement k x = 0 := by
        refine (setLIntegral_congr_fun measurableSet_Ici (g := fun _ ↦ 0) fun x hx ↦ ?_).trans
          lintegral_zero
        rw [hk_rearr x (hpos.trans_le hx), ite_eq_right_iff.2 (fun h ↦ (h.not_ge hx).elim),
          mul_zero]
      rw [hhead, htail, add_zero]
    have hhl :=
      _root_.MeasureTheory.lintegral_mul_le_lintegral_decreasingRearrangement_mul hh hk_meas
    rwa [hLHS, hRHS] at hhl

end Helpers

/-! ### 1. Unconditional Rearrangement Bounds, Integrability, and Sharpness -/

section UnconditionalBounds

/-- For `0 ≤ B`, `0 ≤ s`, and `g ∈ PW²_B`, the cumulative decreasing rearrangement integral of
`|g|²` over `(0, s]` is bounded above by `min (2 * B * s) 1 * ‖g‖ ^ 2`. -/
theorem lintegral_decreasingRearrangement_norm_sq_le_two_mul_mul
    {B s : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : Lp.IsPaleyWiener B g) :
    ∫⁻ x in Set.Ioc 0 s, volume.decreasingRearrangement (fun y : ℝ ↦ ‖g y‖ₑ ^ 2) x ≤
      ENNReal.ofReal (min (2 * B * s) 1 * ‖g‖ ^ 2) := by
  let h : ℝ → ℝ≥0∞ := fun y ↦ ‖g y‖ₑ ^ 2
  have hmeas : AEMeasurable h volume := aemeasurable_enorm_sq g
  have hbound1 : ∫⁻ x in Set.Ioc 0 s, volume.decreasingRearrangement h x ≤
      ENNReal.ofReal (2 * B * s * ‖g‖ ^ 2) := by
    have hae_le : h ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal (2 * B * ‖g‖ ^ 2) := by
      filter_upwards [hg.ae_norm_sq_le hB] with y hy
      rw [show h y = ENNReal.ofReal (‖g y‖ ^ 2) from enorm_sq_eq_ofReal g y]
      exact ENNReal.ofReal_le_ofReal hy
    have hess : essSup h volume ≤ ENNReal.ofReal (2 * B * ‖g‖ ^ 2) :=
      essSup_le_of_ae_le _ hae_le
    calc ∫⁻ x in Set.Ioc 0 s, volume.decreasingRearrangement h x
        ≤ ∫⁻ _ in Set.Ioc 0 s, ENNReal.ofReal (2 * B * ‖g‖ ^ 2) :=
          lintegral_mono fun x ↦ (volume.decreasingRearrangement_le_essSup h x).trans hess
      _ = ENNReal.ofReal (2 * B * ‖g‖ ^ 2) * ENNReal.ofReal s := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (2 * B * s * ‖g‖ ^ 2) := by
          rw [mul_comm, ← ENNReal.ofReal_mul hs, show s * (2 * B * ‖g‖ ^ 2) =
            2 * B * s * ‖g‖ ^ 2 by ring]
  have hbound2 : ∫⁻ x in Set.Ioc 0 s, volume.decreasingRearrangement h x ≤
      ENNReal.ofReal (1 * ‖g‖ ^ 2) := by
    calc ∫⁻ x in Set.Ioc 0 s, volume.decreasingRearrangement h x
        ≤ ∫⁻ x in Set.Ioi 0, volume.decreasingRearrangement h x :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∫⁻ y, h y := volume.lintegral_decreasingRearrangement hmeas
      _ = ENNReal.ofReal (1 * ‖g‖ ^ 2) := by
          dsimp only [h]
          rw [lintegral_enorm_sq_eq_ofReal_norm_sq, one_mul]
  rcases le_total (2 * B * s) 1 with hmin | hmin
  · rwa [min_eq_left hmin]
  · rwa [min_eq_right hmin]

/-- **Necessity of bandlimitedness**: for every `B : ℝ` and `s > 0`, there exists a unit-norm
`g ∈ L²(ℝ, ℂ)` outside `PW²_B` whose decreasing rearrangement integral over `(0, s]` strictly
exceeds `ENNReal.ofReal (Lp.paleyWienerConcentration B s * ‖g‖ ^ 2)`. -/
theorem exists_not_isPaleyWiener_lintegral_decreasingRearrangement_gt
    (B : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ g : Lp ℂ 2 (volume : Measure ℝ), ‖g‖ = 1 ∧ ¬ Lp.IsPaleyWiener B g ∧
      ENNReal.ofReal (Lp.paleyWienerConcentration B s * ‖g‖ ^ 2) <
        ∫⁻ x in Set.Ioc 0 s, volume.decreasingRearrangement (fun y : ℝ ↦ ‖g y‖ₑ ^ 2) x := by
  obtain ⟨g, hg_norm, hg_not, hgt⟩ :=
    Lp.exists_norm_eq_one_not_isPaleyWiener_integral_gt B hs
  let J : Set ℝ := Set.Icc (-s / 2) (s / 2)
  have hJ_real : volume.real J = s := by
    rw [measureReal_def, Real.volume_Icc]
    have hlen : s / 2 - -s / 2 = s := by ring
    rw [hlen, ENNReal.toReal_ofReal hs.le]
  have hJ_fin : volume J ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hrearr := setLIntegral_le_lintegral_Ioc_decreasingRearrangement
    (aemeasurable_enorm_sq g) measurableSet_Icc hJ_fin
  rw [hJ_real, setLIntegral_norm_sq_eq_ofReal] at hrearr
  have hint_pos : 0 < ∫ x in J, ‖g x‖ ^ 2 :=
    (Lp.paleyWienerConcentration_nonneg B s).trans_lt hgt
  have hstrict : ENNReal.ofReal (Lp.paleyWienerConcentration B s * ‖g‖ ^ 2) <
      ENNReal.ofReal (∫ x in J, ‖g x‖ ^ 2) := by
    rw [hg_norm, one_pow, mul_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hint_pos).2 hgt
  exact ⟨g, hg_norm, hg_not, hstrict.trans_le hrearr⟩

/-- **Strict bandwidth separation**: for any `0 < B₁ < B₂`, there exist `s > 0` and a unit-norm
`g ∈ PW²_{B₂}` whose decreasing rearrangement integral over `(0, s]` strictly exceeds
`ENNReal.ofReal (Lp.paleyWienerConcentration B₁ s * ‖g‖ ^ 2)`. -/
theorem exists_isPaleyWiener_gt_smaller_bandwidth
    {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₁₂ : B₁ < B₂) :
    ∃ (s : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)), 0 < s ∧ Lp.IsPaleyWiener B₂ g ∧ ‖g‖ = 1 ∧
      ENNReal.ofReal (Lp.paleyWienerConcentration B₁ s * ‖g‖ ^ 2) <
        ∫⁻ x in Set.Ioc 0 s, volume.decreasingRearrangement (fun y : ℝ ↦ ‖g y‖ₑ ^ 2) x := by
  have hB₂ : 0 < B₂ := hB₁.trans hB₁₂
  have hs_ex : ∃ s > 0, Lp.paleyWienerConcentration B₁ s < Lp.paleyWienerConcentration B₂ s := by
    by_contra hno
    push Not at hno
    have heq : ∀ s > 0, Lp.paleyWienerConcentration B₁ s = Lp.paleyWienerConcentration B₂ s :=
      fun s hs ↦ le_antisymm (Lp.paleyWienerConcentration_mono_left hB₁₂.le s) (hno s hs)
    let r : ℝ := B₂ / B₁
    have hr1 : 1 < r := (one_lt_div hB₁).2 hB₁₂
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hstep : ∀ s > 0,
        Lp.paleyWienerConcentration B₁ (r * s) = Lp.paleyWienerConcentration B₁ s := by
      intro s hs
      rw [← Lp.paleyWienerConcentration_dilate B₁ hr_pos s,
        show r * B₁ = B₂ by simp [r, div_mul_cancel₀ _ hB₁.ne'], heq s hs]
    have hpow : ∀ k : ℕ,
        Lp.paleyWienerConcentration B₁ (r ^ k) = Lp.paleyWienerConcentration B₁ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', hstep _ (pow_pos hr_pos k), ih]
    have htend1 : Tendsto (fun k : ℕ ↦ Lp.paleyWienerConcentration B₁ (r ^ k)) atTop (𝓝 1) :=
      (Lp.tendsto_paleyWienerConcentration_atTop hB₁).comp
        (tendsto_pow_atTop_atTop_of_one_lt hr1)
    have htend2 : Tendsto (fun k : ℕ ↦ Lp.paleyWienerConcentration B₁ (r ^ k)) atTop
        (𝓝 (Lp.paleyWienerConcentration B₁ 1)) := by
      simp_rw [hpow]
      exact tendsto_const_nhds
    exact (Lp.paleyWienerConcentration_lt_one B₁ 1).ne (tendsto_nhds_unique htend2 htend1)
  obtain ⟨s, hs, hlt⟩ := hs_ex
  obtain ⟨g, hg_pw, hg_norm, hgt⟩ := Lp.exists_paleyWiener_integral_gt hB₂ s hlt
  let J : Set ℝ := Set.Icc (-s / 2) (s / 2)
  have hJ_real : volume.real J = s := by
    rw [measureReal_def, Real.volume_Icc]
    have hlen : s / 2 - -s / 2 = s := by ring
    rw [hlen, ENNReal.toReal_ofReal hs.le]
  have hrearr := setLIntegral_le_lintegral_Ioc_decreasingRearrangement
    (aemeasurable_enorm_sq g) (S := J) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
  rw [hJ_real, setLIntegral_norm_sq_eq_ofReal] at hrearr
  have hint_pos : 0 < ∫ x in J, ‖g x‖ ^ 2 := (Lp.paleyWienerConcentration_nonneg B₁ s).trans_lt hgt
  have hstrict : ENNReal.ofReal (Lp.paleyWienerConcentration B₁ s * ‖g‖ ^ 2) <
      ENNReal.ofReal (∫ x in J, ‖g x‖ ^ 2) := by
    rw [hg_norm, one_pow, mul_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hint_pos).2 hgt
  exact ⟨s, g, hs, hg_pw, hg_norm, hstrict.trans_le hrearr⟩

/-- Bochner integrability on `(0, ∞)` of
`(volume.decreasingRearrangement (fun y ↦ ‖g y‖ₑ ^ 2) ·).toReal` for any `g ∈ L²(ℝ, ℂ)`. -/
theorem integrableOn_Ioi_toReal_decreasingRearrangement_norm_sq
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn
      (fun x : ℝ ↦ (volume.decreasingRearrangement (fun y : ℝ ↦ ‖g y‖ₑ ^ 2) x).toReal)
      (Set.Ioi 0) volume := by
  let h : ℝ → ℝ≥0∞ := fun y ↦ ‖g y‖ₑ ^ 2
  have hmeas_rearr : Measurable (volume.decreasingRearrangement h) :=
    volume.measurable_decreasingRearrangement h
  have htot : ∫⁻ x in Set.Ioi 0, volume.decreasingRearrangement h x = ENNReal.ofReal (‖g‖ ^ 2) := by
    rw [volume.lintegral_decreasingRearrangement (aemeasurable_enorm_sq g)]
    exact lintegral_enorm_sq_eq_ofReal_norm_sq g
  have hfin : ∫⁻ x in Set.Ioi 0, volume.decreasingRearrangement h x ≠ ⊤ := by
    rw [htot]; exact ENNReal.ofReal_ne_top
  exact integrable_toReal_of_lintegral_ne_top hmeas_rearr.aemeasurable hfin

/-- Bochner integrability on `(0, s]` of
`(volume.decreasingRearrangement (fun y ↦ ‖g y‖ₑ ^ 2) ·).toReal` for any `g ∈ L²(ℝ, ℂ)`. -/
theorem integrableOn_Ioc_toReal_decreasingRearrangement_norm_sq
    (g : Lp ℂ 2 (volume : Measure ℝ)) (s : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ (volume.decreasingRearrangement (fun y : ℝ ↦ ‖g y‖ₑ ^ 2) x).toReal)
      (Set.Ioc 0 s) volume :=
  (integrableOn_Ioi_toReal_decreasingRearrangement_norm_sq g).mono_set Ioc_subset_Ioi_self

/-- Bochner integrability on `(0, s)` of
`(volume.decreasingRearrangement (fun y ↦ ‖g y‖ₑ ^ 2) ·).toReal` for any `g ∈ L²(ℝ, ℂ)`. -/
theorem integrableOn_Ioo_toReal_decreasingRearrangement_norm_sq
    (g : Lp ℂ 2 (volume : Measure ℝ)) (s : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ (volume.decreasingRearrangement (fun y : ℝ ↦ ‖g y‖ₑ ^ 2) x).toReal)
      (Set.Ioo 0 s) volume :=
  (integrableOn_Ioi_toReal_decreasingRearrangement_norm_sq g).mono_set Ioo_subset_Ioi_self

end UnconditionalBounds

/-! ### 2. Optimal Paley–Wiener Concentration Property and Conditional Consequences -/

section ConditionalConsequences

/-- **Optimal Paley–Wiener rearrangement concentration property** (Donoho–Stark conjecture for
finite-measure subsets of `ℝ`). States that for every positive bandwidth `B > 0`, every `s ≥ 0`,
and every `g ∈ PW²_B`, the cumulative decreasing rearrangement integral of `|g|²` over `(0, s]` is
at most `Lp.paleyWienerConcentration B s * ‖g‖ ^ 2`. -/
def OptimalPaleyWienerConcentration : Prop :=
  ∀ {B s : ℝ}, 0 < B → 0 ≤ s → ∀ {g : Lp ℂ 2 (volume : Measure ℝ)},
    Lp.IsPaleyWiener B g →
    ∫⁻ x in Set.Ioc 0 s, volume.decreasingRearrangement (fun y : ℝ ↦ ‖g y‖ₑ ^ 2) x ≤
      ENNReal.ofReal (Lp.paleyWienerConcentration B s * ‖g‖ ^ 2)

private lemma lintegral_decreasingRearrangement_norm_sq_le_of_optimal
    (hconc : OptimalPaleyWienerConcentration)
    (B : ℝ) {s : ℝ} (hs : 0 ≤ s) {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : Lp.IsPaleyWiener B g) :
    ∫⁻ x in Set.Ioc 0 s, volume.decreasingRearrangement (fun y : ℝ ↦ ‖g y‖ₑ ^ 2) x ≤
      ENNReal.ofReal (Lp.paleyWienerConcentration B s * ‖g‖ ^ 2) := by
  rcases le_or_gt B 0 with hB | hB
  · have hg0 : g = 0 := hg.eq_zero_of_nonpos hB
    subst hg0
    have hae : (fun y : ℝ ↦ ‖(0 : Lp ℂ 2 (volume : Measure ℝ)) y‖ₑ ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with y hy
      rw [hy]
      simp
    rw [volume.decreasingRearrangement_congr_ae hae]
    have hzero : ∀ x : ℝ, volume.decreasingRearrangement (0 : ℝ → ℝ≥0∞) x = 0 := fun x ↦
      nonpos_iff_eq_zero.1 ((volume.decreasingRearrangement_le_essSup 0 x).trans
        (essSup_le_of_ae_le 0 (.of_forall fun _ ↦ le_rfl)))
    simp [hzero]
  · exact hconc hB hs hg

/-- **Measurable-set Paley–Wiener concentration inequality.** Conditional on
`OptimalPaleyWienerConcentration`, for every bandwidth `B : ℝ`, every measurable set `S ⊆ ℝ`
with `volume S ≠ ⊤`, and every `g ∈ PW²_B`,
`∫ x in S, ‖g x‖ ^ 2 ≤ Lp.paleyWienerConcentration B (volume.real S) * ‖g‖ ^ 2`. -/
theorem setIntegral_norm_sq_le_paleyWienerConcentration
    (hconc : OptimalPaleyWienerConcentration)
    (B : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hSfin : volume S ≠ ⊤)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : Lp.IsPaleyWiener B g) :
    ∫ x in S, ‖g x‖ ^ 2 ≤ Lp.paleyWienerConcentration B (volume.real S) * ‖g‖ ^ 2 := by
  have hle : ENNReal.ofReal (∫ x in S, ‖g x‖ ^ 2) ≤
      ENNReal.ofReal (Lp.paleyWienerConcentration B (volume.real S) * ‖g‖ ^ 2) := by
    rw [← setLIntegral_norm_sq_eq_ofReal]
    exact (setLIntegral_le_lintegral_Ioc_decreasingRearrangement
        (aemeasurable_enorm_sq g) hS hSfin).trans
      (lintegral_decreasingRearrangement_norm_sq_le_of_optimal hconc B
        ENNReal.toReal_nonneg hg)
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Lp.paleyWienerConcentration_nonneg B (volume.real S)) (sq_nonneg _))).1 hle

/-- **Antitonicity of the concentration quotient `s ↦ λ_B(s) / s` on `(0, ∞)`.** Conditional on
`OptimalPaleyWienerConcentration`, proved via
`MeasureTheory.Measure.antitone_maximalRearrangement` on `volume.restrict (Set.Icc (-b/2) (b/2))`.
-/
theorem antitoneOn_paleyWienerConcentration_div
    (hconc : OptimalPaleyWienerConcentration) (B : ℝ) :
    AntitoneOn (fun s : ℝ ↦ Lp.paleyWienerConcentration B s / s) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  rcases le_or_gt B 0 with hB | hB
  · simp [Lp.paleyWienerConcentration_of_nonpos_left hB]
  · rw [div_le_iff₀ hb0]
    rw [Lp.paleyWienerConcentration_def]
    refine csSup_le ?_ ?_
    · obtain ⟨f₀, hf₀⟩ := Lp.nonempty_isPaleyWiener_norm_eq_one hB
      exact ⟨_, ⟨f₀, hf₀, rfl⟩⟩
    · rintro _ ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩
      let J : Set ℝ := Set.Icc (-b / 2) (b / 2)
      let μ : Measure ℝ := volume.restrict J
      let h : ℝ → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ ^ 2
      have hμ_univ : μ univ = ENNReal.ofReal b := by
        rw [Measure.restrict_apply_univ, Real.volume_Icc]
        have hlen : b / 2 - -b / 2 = b := by ring
        rw [hlen]
      have hrearr_tail : ∀ s > b, μ.decreasingRearrangement h s = 0 := fun s hs ↦ by
        refine nonpos_iff_eq_zero.1 (μ.decreasingRearrangement_le_iff.2 ?_)
        exact (measure_mono (subset_univ _)).trans (hμ_univ ▸ ENNReal.ofReal_le_ofReal hs.le)
      have hIoc_eq_Ioi :
          ∫⁻ s in Set.Ioc 0 b, μ.decreasingRearrangement h s =
            ∫⁻ s in Set.Ioi 0, μ.decreasingRearrangement h s := by
        rw [← Ioc_union_Ioi_eq_Ioi hb0.le,
          lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
        have htail0 : ∫⁻ s in Set.Ioi b, μ.decreasingRearrangement h s = 0 :=
          (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) hrearr_tail).trans
            lintegral_zero
        rw [htail0, add_zero]
      have hmax_b : ENNReal.ofReal b * μ.maximalRearrangement h b =
          ENNReal.ofReal (∫ y in J, ‖f y‖ ^ 2) := by
        rw [μ.ofReal_mul_maximalRearrangement h b, hIoc_eq_Ioi,
          μ.lintegral_decreasingRearrangement (aemeasurable_enorm_sq f).restrict]
        dsimp only [μ, h]
        exact setLIntegral_norm_sq_eq_ofReal f J
      have hrearr_le : ∀ s : ℝ,
          μ.decreasingRearrangement h s ≤ volume.decreasingRearrangement h s :=
        fun s ↦ le_of_forall_lt fun c hc ↦ by
          rw [Measure.lt_decreasingRearrangement_iff] at hc ⊢
          exact hc.trans_le (Measure.restrict_apply_le _ _)
      have hmax_a : ENNReal.ofReal a * μ.maximalRearrangement h a ≤
          ENNReal.ofReal (Lp.paleyWienerConcentration B a) := by
        rw [μ.ofReal_mul_maximalRearrangement h a]
        calc ∫⁻ s in Set.Ioc 0 a, μ.decreasingRearrangement h s
            ≤ ∫⁻ s in Set.Ioc 0 a, volume.decreasingRearrangement h s :=
              lintegral_mono hrearr_le
          _ ≤ ENNReal.ofReal (Lp.paleyWienerConcentration B a * ‖f‖ ^ 2) :=
              hconc hB ha0.le hf_pw
          _ = ENNReal.ofReal (Lp.paleyWienerConcentration B a) := by rw [hf_norm, one_pow, mul_one]
      have hmax_ab : μ.maximalRearrangement h b ≤ μ.maximalRearrangement h a :=
        μ.antitone_maximalRearrangement h hab
      have h_enn : ENNReal.ofReal (∫ y in J, ‖f y‖ ^ 2) ≤
          ENNReal.ofReal (Lp.paleyWienerConcentration B a / a * b) := by
        have ha_pos_e : (ENNReal.ofReal a) ≠ 0 := (ENNReal.ofReal_pos.2 ha0).ne'
        have hma : μ.maximalRearrangement h a ≤
            (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (Lp.paleyWienerConcentration B a) := by
          calc μ.maximalRearrangement h a
              = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * μ.maximalRearrangement h a) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel ha_pos_e ENNReal.ofReal_ne_top, one_mul]
            _ ≤ (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (Lp.paleyWienerConcentration B a) :=
                mul_le_mul_right hmax_a _
        calc ENNReal.ofReal (∫ y in J, ‖f y‖ ^ 2)
            = ENNReal.ofReal b * μ.maximalRearrangement h b := hmax_b.symm
          _ ≤ ENNReal.ofReal b * μ.maximalRearrangement h a := mul_le_mul_right hmax_ab _
          _ ≤ ENNReal.ofReal b *
                ((ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (Lp.paleyWienerConcentration B a)) :=
              mul_le_mul_right hma _
          _ = ENNReal.ofReal (Lp.paleyWienerConcentration B a / a * b) := by
              rw [← ENNReal.ofReal_inv_of_pos ha0,
                ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le),
                ← ENNReal.ofReal_mul hb0.le,
                show b * (a⁻¹ * Lp.paleyWienerConcentration B a) =
                  Lp.paleyWienerConcentration B a / a * b by ring]
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (div_nonneg (Lp.paleyWienerConcentration_nonneg B a) ha0.le) hb0.le)).1 h_enn

/-- **Derivative–quotient inequality for `Lp.paleyWienerConcentration`.** Conditional on
`OptimalPaleyWienerConcentration`, at every `s > 0`,
`deriv (Lp.paleyWienerConcentration B) s ≤ Lp.paleyWienerConcentration B s / s` (using Mathlib's
zero convention at points of non-differentiability). -/
theorem deriv_paleyWienerConcentration_le_div
    (hconc : OptimalPaleyWienerConcentration) (B : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (Lp.paleyWienerConcentration B) s ≤ Lp.paleyWienerConcentration B s / s := by
  by_cases hdiff : DifferentiableAt ℝ (Lp.paleyWienerConcentration B) s
  · have hq_anti : AntitoneOn (fun t : ℝ ↦ Lp.paleyWienerConcentration B t / t) (Set.Ioi 0) :=
      antitoneOn_paleyWienerConcentration_div hconc B
    have hderiv_nonpos : deriv (fun t : ℝ ↦ Lp.paleyWienerConcentration B t / t) s ≤ 0 := by
      rw [← derivWithin_of_isOpen isOpen_Ioi hs]
      exact hq_anti.derivWithin_nonpos
    have hderiv_eq : HasDerivAt (fun t : ℝ ↦ Lp.paleyWienerConcentration B t / t)
        ((deriv (Lp.paleyWienerConcentration B) s * s -
          Lp.paleyWienerConcentration B s * 1) / s ^ 2) s :=
      hdiff.hasDerivAt.div (hasDerivAt_id s) hs.ne'
    rw [hderiv_eq.deriv, mul_one, div_nonpos_iff] at hderiv_nonpos
    rcases hderiv_nonpos with ⟨_, hden⟩ | ⟨hnum, _⟩
    · exact absurd hden (sq_pos_of_pos hs).not_ge
    · exact (le_div_iff₀ hs).2 (sub_nonpos.1 hnum)
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    exact div_nonneg (Lp.paleyWienerConcentration_nonneg B s) hs.le

end ConditionalConsequences

end PaperLib.MeasureTheory.Lp
