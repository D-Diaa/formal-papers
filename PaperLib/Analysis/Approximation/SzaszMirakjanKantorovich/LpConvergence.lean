module

public import PaperLib.Analysis.Approximation.SzaszMirakjanKantorovich.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# `L^p(ℝ_+)` Contractivity and Strong Convergence of the Szász–Mirakjan–Kantorovich Operator

This file establishes the global `L^p([0, ∞))` (`1 ≤ p < ∞`) theory of the univariate
Szász–Mirakjan–Kantorovich (SMK) operator `MeasureTheory.szaszKantorovichFn`, following
P. L. Butzer (1954), V. Totik (1983), F. Altomare and M. Campiti (1994), and F. Altomare,
M. Cappelletti Montano, and V. Leonessa (2013).

For `1 ≤ p < ∞` and `n ≥ 1`, we prove:
1. Uniform cell bounds and pointwise absolute summability of the SMK series on `x ≥ 0` for every
   `MemLp g p (volume.restrict (Set.Ici 0))`.
2. `L^p([0, ∞))` contractivity (`eLpNorm` and real-power Bochner integral forms) via continuous
   Jensen's inequality on each Kantorovich cell `[k / n, (k + 1) / n)`, discrete Jensen's
   inequality against the Poisson measure, and Tonelli's theorem with the Gamma/Erlang half-line
   weight identity `∫ x in Set.Ici 0, szaszWeight n k x = 1 / n`, together with `L^1([0, ∞))` mass
   preservation for nonnegative integrable functions.
3. The bundled continuous linear contraction `MeasureTheory.szaszKantorovichLp` on
   `Lp ℝ p (volume.restrict (Set.Ici 0))`, together with a.e. evaluation, positivity, and operator
   norm bound `‖szaszKantorovichLp p hp n‖ ≤ 1`.
4. Strong `L^p([0, ∞))` convergence `‖K_n g - g‖_{L^p(ℝ_+)} → 0` as `n → ∞` for all `1 ≤ p < ∞`
   and `g ∈ L^p(ℝ_+)`, proved under standard Lean axioms via Scheffé's lemma on nonnegative
   compactly supported continuous functions, bounded `L^1`-to-`L^p` interpolation, positive/negative
   part splitting, and density of `C_c(ℝ)` in `L^p(ℝ)`.
5. Concrete non-vacuity and sharpness witnesses: closed-form evaluation of `szaszKantorovichFn` on
   decaying exponentials `t ↦ exp (-r * t)` (`r > 0`) and failure of `L^∞(ℝ_+)` convergence on the
   step indicator `(Set.Ici 1).indicator 1`.

## Main declarations

* `MeasureTheory.summable_szaszKantorovich_abs_of_memLp`,
  `MeasureTheory.summable_szaszKantorovich_of_memLp`: pointwise summability for `MemLp` functions.
* `MeasureTheory.eLpNorm_szaszKantorovichFn_le`, `MeasureTheory.memLp_szaszKantorovichFn`,
  `MeasureTheory.integral_rpow_abs_szaszKantorovichFn_le`: `L^p(ℝ_+)` contractivity.
* `MeasureTheory.integral_Ici_szaszKantorovichFn_of_nonneg`: half-line mass preservation on `L^1_+`.
* `MeasureTheory.szaszKantorovichLp`: bundled continuous linear contraction on
  `Lp ℝ p (volume.restrict (Set.Ici 0))`.
* `MeasureTheory.tendsto_eLpNorm_szaszKantorovichFn_sub`,
  `MeasureTheory.tendsto_integral_rpow_abs_szaszKantorovichFn_sub`,
  `MeasureTheory.tendsto_szaszKantorovichLp`: strong `L^p(ℝ_+)` convergence as `n → ∞`.
* `MeasureTheory.szaszKantorovichFn_exp_neg_mul`, `MeasureTheory.memLp_exp_neg_mul_Ici`:
  closed-form exponential witness.
* `MeasureTheory.le_eLpNorm_top_szaszKantorovichFn_indicator_Ici_one`,
  `MeasureTheory.not_tendsto_eLpNorm_top_szaszKantorovichFn_indicator_Ici_one`: `p = ∞` sharpness
  counterexample.
-/

public section

open Filter Function Set Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Cell integrability, Jensen bounds, and summability for `MemLp` functions -/

private lemma memLp_szaszKantorovichCell {p : ℝ≥0∞} {g : ℝ → ℝ}
    (hg : MemLp g p (volume.restrict (Ici (0 : ℝ)))) (n k : ℕ) :
    MemLp g p (volume.restrict (szaszKantorovichCell n k)) := by
  have hrest :
      (volume.restrict (Ici (0 : ℝ))).restrict (szaszKantorovichCell n k) =
        volume.restrict (szaszKantorovichCell n k) :=
    Measure.restrict_restrict_of_subset (szaszKantorovichCell_subset_Ici n k)
  rw [← hrest]
  exact hg.restrict (szaszKantorovichCell n k)

/-- Any function in `MemLp g p (volume.restrict (Set.Ici 0))` with `1 ≤ p` is integrable on every
Kantorovich cell `[k / n, (k + 1) / n)` for `1 ≤ n`. -/
theorem integrableOn_szaszKantorovichCell_of_memLp {p : ℝ≥0∞} (hp1 : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict (Ici (0 : ℝ)))) (k : ℕ) :
    IntegrableOn g (szaszKantorovichCell n k) := by
  have hg_cell := memLp_szaszKantorovichCell hg n k
  have hfin : IsFiniteMeasure (volume.restrict (szaszKantorovichCell n k)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, volume_szaszKantorovichCell hn k]
      exact ENNReal.ofReal_lt_top⟩
  exact memLp_one_iff_integrable.mp (hg_cell.mono_exponent hp1)

private lemma rpow_cell_average_abs_le {p : ℝ} (hp1 : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    {g : ℝ → ℝ}
    (hg_cell : MemLp g (ENNReal.ofReal p) (volume.restrict (szaszKantorovichCell n k))) :
    ((n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t|) ^ p ≤
      (n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t| ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let μ_cell : Measure ℝ :=
    ENNReal.ofReal (n : ℝ) • volume.restrict (szaszKantorovichCell n k)
  have hprob : IsProbabilityMeasure μ_cell := by
    refine ⟨?_⟩
    simp only [μ_cell, smul_apply, Measure.restrict_apply_univ,
      volume_szaszKantorovichCell hn k, smul_eq_mul, ← ENNReal.ofReal_mul hn_pos.le]
    have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    rw [hmul, ENNReal.ofReal_one]
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_enn : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp1
  have hfin : IsFiniteMeasure (volume.restrict (szaszKantorovichCell n k)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, volume_szaszKantorovichCell hn k]
      exact ENNReal.ofReal_lt_top⟩
  have hint_abs_vol : Integrable (fun t ↦ |g t|) (volume.restrict (szaszKantorovichCell n k)) :=
    (memLp_one_iff_integrable.mp (hg_cell.mono_exponent hp_enn)).norm
  have hint_rpow_vol :
      Integrable (fun t ↦ |g t| ^ p) (volume.restrict (szaszKantorovichCell n k)) := by
    have hmeas : AEStronglyMeasurable (fun t ↦ |g t| ^ p)
        (volume.restrict (szaszKantorovichCell n k)) :=
      (hg_cell.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hlt := hg_cell.eLpNorm_lt_top
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg_cell.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le] at hlt
    have hrpow_lt :
        (∫⁻ t, ‖g t‖ₑ ^ p ∂volume.restrict (szaszKantorovichCell n k)) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt
      exact lt_irrefl ⊤ hlt
    refine (lintegral_mono fun t ↦ ?_).trans_lt hrpow_lt
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p),
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hint_abs : Integrable (fun t ↦ |g t|) μ_cell :=
    hint_abs_vol.smul_measure ENNReal.ofReal_ne_top
  have hint_rpow : Integrable ((fun u : ℝ ↦ u ^ p) ∘ fun t ↦ |g t|) μ_cell :=
    hint_rpow_vol.smul_measure ENNReal.ofReal_ne_top
  have hjensen :=
    (convexOn_rpow hp1).map_integral_le
      (continuousOn_id.rpow_const fun u _ ↦ Or.inr hp_pos.le)
      isClosed_Ici
      (ae_of_all _ fun t ↦ abs_nonneg (g t))
      hint_abs hint_rpow
  simpa [μ_cell, Function.comp_def, integral_smul_measure, ENNReal.toReal_ofReal hn_pos.le,
    smul_eq_mul] using hjensen

private lemma integral_rpow_szaszKantorovichCell_le {p : ℝ} (hp_pos : 0 < p) (n k : ℕ)
    {g : ℝ → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ)))) :
    (∫ t in szaszKantorovichCell n k, |g t| ^ p) ≤
      (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ)))).toReal ^ p := by
  have hg_cell := memLp_szaszKantorovichCell hg n k
  have hnn : 0 ≤ᵐ[volume.restrict (szaszKantorovichCell n k)] fun t ↦ |g t| ^ p :=
    ae_of_all _ fun t ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hmeas : AEStronglyMeasurable (fun t ↦ |g t| ^ p)
      (volume.restrict (szaszKantorovichCell n k)) :=
    (hg_cell.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlin_le :
      (∫⁻ t in szaszKantorovichCell n k, ENNReal.ofReal (|g t| ^ p)) ≤
        ∫⁻ t in Ici (0 : ℝ), ‖g t‖ₑ ^ p := by
    calc
      (∫⁻ t in szaszKantorovichCell n k, ENNReal.ofReal (|g t| ^ p))
          = ∫⁻ t in szaszKantorovichCell n k, ‖g t‖ₑ ^ p := by
              refine lintegral_congr fun t ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
      _ ≤ ∫⁻ t in Ici (0 : ℝ), ‖g t‖ₑ ^ p :=
            lintegral_mono_set (szaszKantorovichCell_subset_Ici n k)
  have heLp :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp_pos.le] at heLp
  have htop : (∫⁻ t in Ici (0 : ℝ), ‖g t‖ₑ ^ p) ≠ ⊤ := by
    intro h_eq_top
    have hlt := hg.eLpNorm_lt_top
    rw [heLp, h_eq_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt
    exact lt_irrefl ⊤ hlt
  have htoReal_le := ENNReal.toReal_mono htop hlin_le
  have htoReal_rhs :
      (∫⁻ t in Ici (0 : ℝ), ‖g t‖ₑ ^ p).toReal =
        (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ)))).toReal ^ p := by
    rw [heLp, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  rwa [htoReal_rhs] at htoReal_le

/-- Uniform upper bound on each Kantorovich cell integral `∫ t in I_{n, k}, |g t|` for
`MemLp g p (volume.restrict (Set.Ici 0))`. -/
theorem integral_abs_szaszKantorovichCell_le_of_memLp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : MemLp g p (volume.restrict (Ici (0 : ℝ)))) (k : ℕ) :
    (∫ t in szaszKantorovichCell n k, |g t|) ≤
      (n : ℝ) ^ (1 / p.toReal - 1) * (eLpNorm g p (volume.restrict (Ici (0 : ℝ)))).toReal := by
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_real
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  have hg_ofReal : MemLp g (ENNReal.ofReal p.toReal) (volume.restrict (Ici (0 : ℝ))) := by
    rwa [hofReal]
  have hg_cell := memLp_szaszKantorovichCell hg_ofReal n k
  have hj := rpow_cell_average_abs_le hp_real hn hg_cell
  have hcell_le := integral_rpow_szaszKantorovichCell_le hp_pos n k hg_ofReal
  rw [hofReal] at hcell_le
  have hrpow_le :
      ((n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t|) ^ p.toReal ≤
        (n : ℝ) * (eLpNorm g p (volume.restrict (Ici (0 : ℝ)))).toReal ^ p.toReal :=
    hj.trans (mul_le_mul_of_nonneg_left hcell_le hn_pos.le)
  have havg_nn : 0 ≤ (n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t| :=
    mul_nonneg hn_pos.le (integral_nonneg fun _ ↦ abs_nonneg _)
  have hroot :=
    Real.rpow_le_rpow (Real.rpow_nonneg havg_nn _) hrpow_le (one_div_nonneg.mpr hp_pos.le)
  rw [← Real.rpow_mul havg_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    Real.mul_rpow hn_pos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hroot
  have hdiv : ∫ t in szaszKantorovichCell n k, |g t| ≤
      ((n : ℝ) ^ (1 / p.toReal) *
        (eLpNorm g p (volume.restrict (Ici (0 : ℝ)))).toReal) / (n : ℝ) :=
    (le_div_iff₀' hn_pos).mpr hroot
  refine hdiv.trans_eq ?_
  rw [mul_div_right_comm, ← Real.rpow_sub_one hn_pos.ne']

/-- Pointwise summability of the absolute SMK series on `x ≥ 0` for any
`MemLp g p (volume.restrict (Set.Ici 0))` with `1 ≤ p < ∞` and `1 ≤ n`. -/
theorem summable_szaszKantorovich_abs_of_memLp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : MemLp g p (volume.restrict (Ici (0 : ℝ)))) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, |g t|) := by
  let C : ℝ :=
    (n : ℝ) ^ (1 / p.toReal - 1) * (eLpNorm g p (volume.restrict (Ici (0 : ℝ)))).toReal
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (szaszWeight_nonneg n k hx) (integral_nonneg fun _ ↦ abs_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left
      (integral_abs_szaszKantorovichCell_le_of_memLp hp1 hp hn hg k)
      (szaszWeight_nonneg n k hx))
    ((summable_szaszWeight n x).mul_right C)

/-- Pointwise summability of the SMK series on `x ≥ 0` for any
`MemLp g p (volume.restrict (Set.Ici 0))` with `1 ≤ p < ∞` and `1 ≤ n`. -/
theorem summable_szaszKantorovich_of_memLp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : MemLp g p (volume.restrict (Ici (0 : ℝ)))) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t) := by
  refine Summable.of_norm_bounded
    (summable_szaszKantorovich_abs_of_memLp hp1 hp hn hg hx) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszWeight_nonneg n k hx)]
  refine mul_le_mul_of_nonneg_left ?_ (szaszWeight_nonneg n k hx)
  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g

/-! ### `L^p(ℝ_+)` contractivity and `L^1(ℝ_+)` mass preservation -/

private lemma rpow_abs_szaszKantorovichFn_le_tsum {p : ℝ} (hp1 : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ → ℝ} (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ))))
    {x : ℝ} (hx : 0 ≤ x) :
    |szaszKantorovichFn n g x| ^ p ≤
      ∑' k : ℕ, szaszWeight n k x * ((n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t| ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_enn1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have habs_sum := summable_szaszKantorovich_abs_of_memLp hp_enn1 hp_top hn hg hx
  have hmod := abs_szaszKantorovichFn_le n hx habs_sum
  let a : ℕ → ℝ := fun k ↦ (n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t|
  let r : ℝ≥0 := ⟨(n : ℝ) * x, mul_nonneg (Nat.cast_nonneg n) hx⟩
  have hr_coe : (r : ℝ) = (n : ℝ) * x := rfl
  have hw_eq : ∀ k : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) =
      szaszWeight n k x := by
    intro k
    rw [hr_coe, szaszWeight_def, neg_mul]
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k :=
    fun k ↦ mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ ↦ abs_nonneg _)
  let B : ℝ := (n : ℝ) * ((n : ℝ) ^ (1 / (ENNReal.ofReal p).toReal - 1) *
    (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ)))).toReal)
  have hB : ∀ k : ℕ, a k ≤ B := fun k ↦
    mul_le_mul_of_nonneg_left
      (integral_abs_szaszKantorovichCell_le_of_memLp hp_enn1 hp_top hn hg k) (Nat.cast_nonneg n)
  have hint_a : Integrable a (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_szaszWeight n x).mul_right B)
    rw [hw_eq k, Real.norm_eq_abs, abs_of_nonneg (ha_nonneg k)]
    exact mul_le_mul_of_nonneg_left (hB k) (szaszWeight_nonneg n k hx)
  have hint_ap : Integrable ((fun u : ℝ ↦ u ^ p) ∘ a) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_szaszWeight n x).mul_right (B ^ p))
    rw [hw_eq k, Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (ha_nonneg k) p)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha_nonneg k) (hB k) hp_pos.le)
      (szaszWeight_nonneg n k hx)
  have hjensen_po :=
    (convexOn_rpow hp1).map_integral_le
      (continuousOn_id.rpow_const fun u _ ↦ Or.inr hp_pos.le)
      isClosed_Ici
      (ae_of_all _ ha_nonneg)
      hint_a hint_ap
  have hint_eq_a :
      (∫ k, a k ∂poissonMeasure r) = szaszKantorovichFn n (fun t ↦ |g t|) x := by
    have hhs := hasSum_integral_poissonMeasure hint_a
    rw [← hhs.tsum_eq, szaszKantorovichFn_apply, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [smul_eq_mul, hw_eq k, a]
    ring
  have hsum_ap : Summable (fun k : ℕ ↦ szaszWeight n k x * a k ^ p) := by
    have h := integrable_poissonMeasure_iff.mp hint_ap
    refine h.congr fun k ↦ ?_
    rw [hw_eq k, Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (ha_nonneg k) p)]
  have hint_eq_ap :
      (∫ k, ((fun u : ℝ ↦ u ^ p) ∘ a) k ∂poissonMeasure r) =
        ∑' k : ℕ, szaszWeight n k x * a k ^ p := by
    have hhs := hasSum_integral_poissonMeasure hint_ap
    rw [← hhs.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp [smul_eq_mul, hw_eq k]
  have hcell_le : ∀ k : ℕ,
      a k ^ p ≤ (n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t| ^ p :=
    fun k ↦ rpow_cell_average_abs_le hp1 hn (memLp_szaszKantorovichCell hg n k)
  have hsum_rhs :
      Summable (fun k : ℕ ↦
        szaszWeight n k x * ((n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t| ^ p)) := by
    let Cp : ℝ :=
      (n : ℝ) * (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ)))).toReal ^ p
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (szaszWeight_nonneg n k hx)
        (mul_nonneg (Nat.cast_nonneg n)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))
      (fun k ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (integral_rpow_szaszKantorovichCell_le hp_pos n k hg) (Nat.cast_nonneg n))
        (szaszWeight_nonneg n k hx))
      ((summable_szaszWeight n x).mul_right Cp)
  calc
    |szaszKantorovichFn n g x| ^ p
        ≤ (szaszKantorovichFn n (fun t ↦ |g t|) x) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hmod hp_pos.le
    _ = (∫ k, a k ∂poissonMeasure r) ^ p := by rw [hint_eq_a]
    _ ≤ ∫ k, ((fun u : ℝ ↦ u ^ p) ∘ a) k ∂poissonMeasure r := hjensen_po
    _ = ∑' k : ℕ, szaszWeight n k x * a k ^ p := hint_eq_ap
    _ ≤ ∑' k : ℕ,
          szaszWeight n k x * ((n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t| ^ p) :=
        hsum_ap.tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_left (hcell_le k) (szaszWeight_nonneg n k hx))
          hsum_rhs

/-- `L^p(ℝ_+)` seminorm contractivity of `szaszKantorovichFn` (`1 ≤ p < ∞`): for every `n : ℕ`
and `hg : MemLp g p (volume.restrict (Set.Ici 0))`,
`eLpNorm (szaszKantorovichFn n g) p (volume.restrict (Set.Ici 0)) ≤
  eLpNorm g p (volume.restrict (Set.Ici 0))`. -/
theorem eLpNorm_szaszKantorovichFn_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (n : ℕ)
    {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict (Ici (0 : ℝ)))) :
    eLpNorm (szaszKantorovichFn n g) p (volume.restrict (Ici (0 : ℝ))) ≤
      eLpNorm g p (volume.restrict (Ici (0 : ℝ))) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hzero : szaszKantorovichFn 0 g = 0 := funext fun x ↦ szaszKantorovichFn_zero_left g x
    rw [hzero, eLpNorm_zero]
    exact bot_le
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
    have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_real
    have hg_ofReal : MemLp g (ENNReal.ofReal p.toReal) (volume.restrict (Ici (0 : ℝ))) := by
      rwa [ENNReal.ofReal_toReal hp]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
        (measurable_szaszKantorovichFn n g).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp_pos.le)
    let F : ℕ → ℝ → ℝ≥0∞ := fun k x ↦
      ENNReal.ofReal (szaszWeight n k x) *
        (ENNReal.ofReal (n : ℝ) * ∫⁻ t in szaszKantorovichCell n k, ‖g t‖ₑ ^ p.toReal)
    have hF_meas : ∀ k : ℕ, AEMeasurable (F k) (volume.restrict (Ici (0 : ℝ))) := fun k ↦
      ((measurable_szaszWeight n k).ennreal_ofReal.mul measurable_const).aemeasurable
    have hpt : ∀ x ∈ Ici (0 : ℝ),
        ‖szaszKantorovichFn n g x‖ₑ ^ p.toReal ≤ ∑' k : ℕ, F k x := by
      intro x hx
      have hx_le := rpow_abs_szaszKantorovichFn_le_tsum hp_real hn hg_ofReal hx
      have hlhs : ‖szaszKantorovichFn n g x‖ₑ ^ p.toReal =
          ENNReal.ofReal (|szaszKantorovichFn n g x| ^ p.toReal) := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
      rw [hlhs]
      calc
        ENNReal.ofReal (|szaszKantorovichFn n g x| ^ p.toReal)
            ≤ ENNReal.ofReal (∑' k : ℕ,
                szaszWeight n k x *
                  ((n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t| ^ p.toReal)) :=
              ENNReal.ofReal_le_ofReal hx_le
        _ ≤ ∑' k : ℕ, ENNReal.ofReal
              (szaszWeight n k x *
                ((n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t| ^ p.toReal)) := by
              by_cases hsum : Summable (fun k : ℕ ↦
                  szaszWeight n k x *
                    ((n : ℝ) * ∫ t in szaszKantorovichCell n k, |g t| ^ p.toReal))
              · rw [ENNReal.ofReal_tsum_of_nonneg
                  (fun k ↦ mul_nonneg (szaszWeight_nonneg n k hx)
                    (mul_nonneg hn_pos.le
                      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))
                  hsum]
              · rw [tsum_eq_zero_of_not_summable hsum, ENNReal.ofReal_zero]
                exact bot_le
        _ ≤ ∑' k : ℕ, F k x := by
              refine tsum_le_tsum fun k ↦ ?_
              simp only [F]
              rw [ENNReal.ofReal_mul (szaszWeight_nonneg n k hx),
                ENNReal.ofReal_mul hn_pos.le]
              gcongr
              by_cases hint_k : IntegrableOn (fun t ↦ |g t| ^ p.toReal) (szaszKantorovichCell n k)
              · rw [ofReal_integral_eq_lintegral_ofReal hint_k
                  (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
                refine lintegral_mono fun t ↦ le_of_eq ?_
                rw [Real.eNorm_eq_ofReal_abs,
                  ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
              · rw [integral_undef hint_k, ENNReal.ofReal_zero]
                exact bot_le
    calc
      (∫⁻ x in Ici (0 : ℝ), ‖szaszKantorovichFn n g x‖ₑ ^ p.toReal)
          ≤ ∫⁻ x in Ici (0 : ℝ), ∑' k : ℕ, F k x :=
            setLIntegral_mono' measurableSet_Ici hpt
      _ = ∑' k : ℕ, ∫⁻ x in Ici (0 : ℝ), F k x :=
            lintegral_tsum hF_meas
      _ = ∑' k : ℕ, ∫⁻ t in szaszKantorovichCell n k, ‖g t‖ₑ ^ p.toReal := by
            refine tsum_congr fun k ↦ ?_
            simp only [F]
            rw [lintegral_mul_const _ (measurable_szaszWeight n k).ennreal_ofReal,
              lintegral_Ici_szaszWeight hn k, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
            have hmul : 1 / (n : ℝ) * (n : ℝ) = 1 := one_div_mul_cancel hn_ne
            rw [hmul, ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ t in ⋃ k : ℕ, szaszKantorovichCell n k, ‖g t‖ₑ ^ p.toReal := by
            rw [lintegral_iUnion (measurableSet_szaszKantorovichCell n)
              (pairwise_disjoint_szaszKantorovichCell hn)]
      _ = ∫⁻ t in Ici (0 : ℝ), ‖g t‖ₑ ^ p.toReal := by
            rw [iUnion_szaszKantorovichCell hn]

/-- Preservation of `MemLp` on `[0, ∞)` (`1 ≤ p < ∞`): if
`MemLp g p (volume.restrict (Set.Ici 0))`, then
`MemLp (szaszKantorovichFn n g) p (volume.restrict (Set.Ici 0))`. -/
theorem memLp_szaszKantorovichFn {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (n : ℕ)
    {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict (Ici (0 : ℝ)))) :
    MemLp (szaszKantorovichFn n g) p (volume.restrict (Ici (0 : ℝ))) :=
  (eLpNorm_szaszKantorovichFn_le hp1 hp n hg).trans_lt hg.eLpNorm_lt_top

private lemma integral_Ici_rpow_abs_eq_eLpNorm_rpow {p : ℝ} (hp1 : 1 ≤ p) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ)))) :
    (∫ x in Ici (0 : ℝ), |f x| ^ p) =
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ)))).toReal ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable]
  have hcongr : (∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (|f x| ^ p)) =
      ∫⁻ x in Ici (0 : ℝ), ‖f x‖ₑ ^ p := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  rw [hcongr, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Real-power Bochner integral contractivity of `szaszKantorovichFn` on `[0, ∞)`: for real
`1 ≤ p`, every `n : ℕ`, and `MemLp g (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))`,
`∫ x in Set.Ici 0, |szaszKantorovichFn n g x| ^ p ≤ ∫ x in Set.Ici 0, |g x| ^ p`. -/
theorem integral_rpow_abs_szaszKantorovichFn_le {p : ℝ} (hp1 : 1 ≤ p) (n : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ)))) :
    (∫ x in Ici (0 : ℝ), |szaszKantorovichFn n g x| ^ p) ≤
      ∫ x in Ici (0 : ℝ), |g x| ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_enn1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hKg := memLp_szaszKantorovichFn hp_enn1 hp_top n hg
  have htoReal := ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
    (eLpNorm_szaszKantorovichFn_le hp_enn1 hp_top n hg)
  have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal hp_pos.le
  rwa [← integral_Ici_rpow_abs_eq_eLpNorm_rpow hp1 hKg,
    ← integral_Ici_rpow_abs_eq_eLpNorm_rpow hp1 hg] at hrpow

/-- Half-line mass preservation on `L^1_+`: if `g` is integrable and a.e. nonnegative on
`Set.Ici 0` and `1 ≤ n`, then
`∫ x in Set.Ici 0, szaszKantorovichFn n g x = ∫ t in Set.Ici 0, g t`. -/
theorem integral_Ici_szaszKantorovichFn_of_nonneg {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ici (0 : ℝ)))
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g) :
    (∫ x in Ici (0 : ℝ), szaszKantorovichFn n g x) = ∫ t in Ici (0 : ℝ), g t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hg_mem : MemLp g 1 (volume.restrict (Ici (0 : ℝ))) :=
    memLp_one_iff_integrable.mpr hg_int
  have hKg_int : IntegrableOn (szaszKantorovichFn n g) (Ici (0 : ℝ)) :=
    memLp_one_iff_integrable.mp (memLp_szaszKantorovichFn le_rfl ENNReal.one_ne_top n hg_mem)
  have hKg_nn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] szaszKantorovichFn n g :=
    (ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ szaszKantorovichFn_nonneg n hg_nn hx
  have hcell_nn : ∀ k : ℕ, 0 ≤ ∫ t in szaszKantorovichCell n k, g t := by
    intro k
    refine setIntegral_nonneg_of_ae_restrict ?_
    have h' := (ae_restrict_iff' measurableSet_Ici).mp hg_nn
    exact (ae_restrict_iff' (measurableSet_szaszKantorovichCell n k)).mpr
      (h'.mono fun t ht htk ↦ ht (szaszKantorovichCell_subset_Ici n k htk))
  rw [integral_eq_lintegral_of_nonneg_ae hKg_nn hKg_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hg_nn hg_int.aestronglyMeasurable]
  congr 1
  let G : ℕ → ℝ → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal (szaszWeight n k x) *
      (ENNReal.ofReal (n : ℝ) * ∫⁻ t in szaszKantorovichCell n k, ENNReal.ofReal (g t))
  have hG_meas : ∀ k : ℕ, AEMeasurable (G k) (volume.restrict (Ici (0 : ℝ))) := fun k ↦
    ((measurable_szaszWeight n k).ennreal_ofReal.mul measurable_const).aemeasurable
  have hpt : ∀ x ∈ Ici (0 : ℝ),
      ENNReal.ofReal (szaszKantorovichFn n g x) = ∑' k : ℕ, G k x := by
    intro x hx
    have hsum := summable_szaszKantorovich_of_memLp le_rfl ENNReal.one_ne_top hn hg_mem hx
    rw [szaszKantorovichFn_apply, ENNReal.ofReal_mul hn_pos.le,
      ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (szaszWeight_nonneg n k hx) (hcell_nn k)) hsum,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [G]
    have hg_cell_nn : 0 ≤ᵐ[volume.restrict (szaszKantorovichCell n k)] g := by
      have h' := (ae_restrict_iff' measurableSet_Ici).mp hg_nn
      exact (ae_restrict_iff' (measurableSet_szaszKantorovichCell n k)).mpr
        (h'.mono fun t ht htk ↦ ht (szaszKantorovichCell_subset_Ici n k htk))
    have hg_cell_int : IntegrableOn g (szaszKantorovichCell n k) :=
      hg_int.mono_set (szaszKantorovichCell_subset_Ici n k)
    rw [ENNReal.ofReal_mul (szaszWeight_nonneg n k hx),
      ofReal_integral_eq_lintegral_ofReal hg_cell_int hg_cell_nn,
      ← mul_assoc, mul_comm (ENNReal.ofReal (n : ℝ)), mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ici hpt, lintegral_tsum hG_meas]
  calc
    (∑' k : ℕ, ∫⁻ x in Ici (0 : ℝ), G k x)
        = ∑' k : ℕ, ∫⁻ t in szaszKantorovichCell n k, ENNReal.ofReal (g t) := by
          refine tsum_congr fun k ↦ ?_
          simp only [G]
          rw [lintegral_mul_const _ (measurable_szaszWeight n k).ennreal_ofReal,
            lintegral_Ici_szaszWeight hn k, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hn_ne,
            ENNReal.ofReal_one, one_mul]
    _ = ∫⁻ t in ⋃ k : ℕ, szaszKantorovichCell n k, ENNReal.ofReal (g t) := by
          rw [lintegral_iUnion (measurableSet_szaszKantorovichCell n)
            (pairwise_disjoint_szaszKantorovichCell hn)]
    _ = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (g t) := by
          rw [iUnion_szaszKantorovichCell hn]

/-! ### Bundled continuous linear contraction on `Lp ℝ p (volume.restrict (Set.Ici 0))` -/

/-- Bundled continuous linear Szász–Mirakjan–Kantorovich contraction on
`Lp ℝ p (volume.restrict (Set.Ici 0))` for `1 ≤ p < ∞`. -/
noncomputable def szaszKantorovichLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ) :
    Lp ℝ p (volume.restrict (Ici (0 : ℝ))) →L[ℝ] Lp ℝ p (volume.restrict (Ici (0 : ℝ))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_szaszKantorovichFn Fact.out hp n (Lp.memLp f)).toLp (szaszKantorovichFn n f)
      map_add' := fun f₁ f₂ ↦ by
        rw [Lp.ext_iff]
        have h₁ := memLp_szaszKantorovichFn Fact.out hp n (Lp.memLp f₁)
        have h₂ := memLp_szaszKantorovichFn Fact.out hp n (Lp.memLp f₂)
        have h₁₂ := memLp_szaszKantorovichFn Fact.out hp n (Lp.memLp (f₁ + f₂))
        filter_upwards [h₁₂.coeFn_toLp, Lp.coeFn_add (h₁.toLp _) (h₂.toLp _),
          h₁.coeFn_toLp, h₂.coeFn_toLp,
          ae_restrict_mem measurableSet_Ici] with x hx₁₂ hx_add hx₁ hx₂ hx
        rw [hx₁₂, hx_add, Pi.add_apply, hx₁, hx₂,
          szaszKantorovichFn_congr_ae (Lp.coeFn_add f₁ f₂) x]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          exact szaszKantorovichFn_add n
            (integrableOn_szaszKantorovichCell_of_memLp Fact.out hn (Lp.memLp f₁))
            (integrableOn_szaszKantorovichCell_of_memLp Fact.out hn (Lp.memLp f₂))
            (summable_szaszKantorovich_of_memLp Fact.out hp hn (Lp.memLp f₁) hx)
            (summable_szaszKantorovich_of_memLp Fact.out hp hn (Lp.memLp f₂) hx)
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        have hf := memLp_szaszKantorovichFn Fact.out hp n (Lp.memLp f)
        have hcf := memLp_szaszKantorovichFn Fact.out hp n (Lp.memLp (c • f))
        filter_upwards [hcf.coeFn_toLp, Lp.coeFn_smul c (hf.toLp _),
          hf.coeFn_toLp] with x hxcf hx_sm hx
        rw [RingHom.id_apply, hxcf, hx_sm, Pi.smul_apply, smul_eq_mul, hx,
          szaszKantorovichFn_congr_ae (Lp.coeFn_smul c f) x]
        exact szaszKantorovichFn_smul n c f x }
    1
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_def, Lp.norm_def]
      have hf := memLp_szaszKantorovichFn Fact.out hp n (Lp.memLp f)
      rw [eLpNorm_congr_ae hf.coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
        (eLpNorm_szaszKantorovichFn_le Fact.out hp n (Lp.memLp f)))

/-- Almost-everywhere evaluation of `szaszKantorovichLp` on `Set.Ici 0`. -/
theorem coeFn_szaszKantorovichLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ)
    (f : Lp ℝ p (volume.restrict (Ici (0 : ℝ)))) :
    szaszKantorovichLp p hp n f =ᵐ[volume.restrict (Ici (0 : ℝ))] szaszKantorovichFn n f := by
  rw [szaszKantorovichLp, LinearMap.mkContinuous_apply]
  exact (memLp_szaszKantorovichFn Fact.out hp n (Lp.memLp f)).coeFn_toLp

@[simp]
theorem szaszKantorovichLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : Lp ℝ p (volume.restrict (Ici (0 : ℝ)))) :
    szaszKantorovichLp p hp 0 f = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_szaszKantorovichLp p hp 0 f,
    Lp.coeFn_zero ℝ p (volume.restrict (Ici (0 : ℝ)))] with x hx hx0
  rw [hx, hx0, Pi.zero_apply, szaszKantorovichFn_zero_left]

/-- Positivity of `szaszKantorovichLp` on the Banach lattice
`Lp ℝ p (volume.restrict (Set.Ici 0))`. -/
theorem szaszKantorovichLp_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ)
    {f : Lp ℝ p (volume.restrict (Ici (0 : ℝ)))} (hf : 0 ≤ f) :
    0 ≤ szaszKantorovichLp p hp n f := by
  rw [← Lp.coeFn_nonneg] at hf ⊢
  filter_upwards [coeFn_szaszKantorovichLp p hp n f,
    ae_restrict_mem measurableSet_Ici] with x hx hmem
  rw [hx]
  exact szaszKantorovichFn_nonneg n hf hmem

/-- Norm contractivity `‖szaszKantorovichLp p hp n f‖ ≤ ‖f‖`. -/
theorem norm_szaszKantorovichLp_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ)
    (f : Lp ℝ p (volume.restrict (Ici (0 : ℝ)))) :
    ‖szaszKantorovichLp p hp n f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_szaszKantorovichLp p hp n f)]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
    (eLpNorm_szaszKantorovichFn_le Fact.out hp n (Lp.memLp f))

/-- Operator norm bound `‖szaszKantorovichLp p hp n‖ ≤ 1`. -/
theorem norm_szaszKantorovichLp_le_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ) :
    ‖szaszKantorovichLp p hp n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_szaszKantorovichLp_apply_le p hp n f

/-! ### Strong `L^p(ℝ_+)` convergence as `n → ∞` -/

private lemma tendsto_l1_szaszKantorovichFn_of_hasCompactSupport_nonneg {h : ℝ → ℝ}
    (hcont : Continuous h) (hsupp : HasCompactSupport h) (hnn : ∀ x, 0 ≤ h x) :
    Tendsto (fun n : ℕ ↦ ∫ x in Ici (0 : ℝ), |szaszKantorovichFn n h x - h x|) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hbdd : ∀ x : ℝ, |h x| ≤ M := fun x ↦ by
    have hx : |h x| ≤ C := by simpa [Real.norm_eq_abs] using hC x
    exact hx.trans (le_max_left C 0)
  have hh_int : IntegrableOn h (Ici (0 : ℝ)) :=
    (memLp_one_iff_integrable.mp (hcont.memLp_of_hasCompactSupport hsupp)).integrableOn
  have hpt_tendsto : ∀ x ∈ Ici (0 : ℝ),
      Tendsto (fun n : ℕ ↦ max (h x - szaszKantorovichFn n h x) 0) atTop (𝓝 0) := by
    intro x hx
    have hKn := tendsto_szaszKantorovichFn_of_continuousOn_of_bdd
      hcont.continuousOn hM (fun t _ ↦ hbdd t) hx
    have hsub_lim : Tendsto (fun n : ℕ ↦ h x - szaszKantorovichFn n h x) atTop (𝓝 (h x - h x)) :=
      tendsto_const_nhds.sub hKn
    rw [sub_self] at hsub_lim
    have hmax_lim := hsub_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [max_self] at hmax_lim
  have hmax_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ x in Ici (0 : ℝ), max (h x - szaszKantorovichFn n h x) 0)
        atTop (𝓝 0) := by
    have hdc := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ici (0 : ℝ)))
      (F := fun n x ↦ max (h x - szaszKantorovichFn n h x) 0) (f := fun _ ↦ (0 : ℝ)) h
      (fun n ↦ ((hcont.measurable.sub (measurable_szaszKantorovichFn n h)).max
        measurable_const).aestronglyMeasurable)
      hh_int
      (fun n ↦ (ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ by
        have hKn_nn : 0 ≤ szaszKantorovichFn n h x :=
          szaszKantorovichFn_nonneg n (ae_of_all _ hnn) hx
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) (hnn x))
      ((ae_restrict_mem measurableSet_Ici).mono hpt_tendsto)
    rwa [integral_zero] at hdc
  have hscheffe : ∀ᶠ n : ℕ in atTop,
      (∫ x in Ici (0 : ℝ), |szaszKantorovichFn n h x - h x|) =
        2 * ∫ x in Ici (0 : ℝ), max (h x - szaszKantorovichFn n h x) 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hKn_int : IntegrableOn (szaszKantorovichFn n h) (Ici (0 : ℝ)) :=
      memLp_one_iff_integrable.mp
        (memLp_szaszKantorovichFn le_rfl ENNReal.one_ne_top n
          (memLp_one_iff_integrable.mpr hh_int))
    have hmax_int :
        IntegrableOn (fun x ↦ max (h x - szaszKantorovichFn n h x) 0) (Ici (0 : ℝ)) := by
      refine Integrable.mono' hh_int
        (((hcont.measurable.sub (measurable_szaszKantorovichFn n h)).max
          measurable_const).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ ?_)
      have hKn_nn : 0 ≤ szaszKantorovichFn n h x :=
        szaszKantorovichFn_nonneg n (ae_of_all _ hnn) hx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (hnn x)
    have hpt_id : ∀ x : ℝ,
        |szaszKantorovichFn n h x - h x| =
          2 * max (h x - szaszKantorovichFn n h x) 0 - (h x - szaszKantorovichFn n h x) := by
      intro x
      rw [abs_sub_comm]
      by_cases hge : 0 ≤ h x - szaszKantorovichFn n h x
      · rw [abs_of_nonneg hge, max_eq_left hge]
        ring
      · push Not at hge
        rw [abs_of_neg hge, max_eq_right hge.le]
        ring
    have hd_int : IntegrableOn (fun x ↦ h x - szaszKantorovichFn n h x) (Ici (0 : ℝ)) :=
      hh_int.sub hKn_int
    have hm2_int :
        IntegrableOn (fun x ↦ 2 * max (h x - szaszKantorovichFn n h x) 0) (Ici (0 : ℝ)) :=
      hmax_int.const_mul 2
    simp_rw [hpt_id]
    rw [integral_sub hm2_int hd_int, integral_const_mul, integral_sub hh_int hKn_int,
      integral_Ici_szaszKantorovichFn_of_nonneg hn hh_int (ae_of_all _ hnn),
      sub_self, sub_zero]
  simpa using (hmax_tendsto.const_mul 2).congr' (EventuallyEq.symm hscheffe)

private lemma tendsto_eLpNorm_szaszKantorovichFn_of_hasCompactSupport_nonneg
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {h : ℝ → ℝ}
    (hcont : Continuous h) (hsupp : HasCompactSupport h) (hnn : ∀ x, 0 ≤ h x) :
    Tendsto (fun n : ℕ ↦ eLpNorm (szaszKantorovichFn n h - h) p (volume.restrict (Ici (0 : ℝ))))
      atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_real
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hbdd : ∀ x : ℝ, |h x| ≤ M := fun x ↦ by
    have hx : |h x| ≤ C := by simpa [Real.norm_eq_abs] using hC x
    exact hx.trans (le_max_left C 0)
  have hh_ae : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |h t| ≤ M :=
    ae_of_all _ hbdd
  have hh_int : IntegrableOn h (Ici (0 : ℝ)) :=
    (memLp_one_iff_integrable.mp (hcont.memLp_of_hasCompactSupport hsupp)).integrableOn
  let Kconst : ℝ := (M + 1) ^ (p.toReal - 1)
  have hKconst_nn : 0 ≤ Kconst := Real.rpow_nonneg (by positivity) _
  have hpt_rpow : ∀ (n : ℕ) {x : ℝ}, x ∈ Ici (0 : ℝ) →
      |szaszKantorovichFn n h x - h x| ^ p.toReal ≤
        Kconst * |szaszKantorovichFn n h x - h x| := by
    intro n x hx
    have hKn_nn : 0 ≤ szaszKantorovichFn n h x :=
      szaszKantorovichFn_nonneg n (ae_of_all _ hnn) hx
    have hKn_le : szaszKantorovichFn n h x ≤ M :=
      (le_abs_self _).trans (abs_szaszKantorovichFn_le_of_ae_bdd n hM hh_ae hx)
    have hh_nn : 0 ≤ h x := hnn x
    have hh_le : h x ≤ M := (le_abs_self _).trans (hbdd x)
    have hdiff_le : |szaszKantorovichFn n h x - h x| ≤ M + 1 := by
      rw [abs_le]
      constructor <;> linarith
    rcases eq_or_lt_of_le (abs_nonneg (szaszKantorovichFn n h x - h x)) with heq | hpos
    · rw [← heq, Real.zero_rpow hp_pos.ne', mul_zero]
    · have hexp : p.toReal = (p.toReal - 1) + 1 := by ring
      rw [hexp, Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hpos.le hdiff_le (sub_nonneg.mpr hp_real)) hpos.le
  have hlin_tendsto :
      Tendsto (fun n : ℕ ↦
        ∫⁻ x in Ici (0 : ℝ), ‖(szaszKantorovichFn n h - h) x‖ₑ ^ p.toReal) atTop (𝓝 0) := by
    have hl1 := tendsto_l1_szaszKantorovichFn_of_hasCompactSupport_nonneg hcont hsupp hnn
    have hbound_tendsto :
        Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (Kconst * ∫ x in Ici (0 : ℝ), |szaszKantorovichFn n h x - h x|))
          atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hl1.const_mul Kconst)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
    have hKn_int : IntegrableOn (szaszKantorovichFn n h) (Ici (0 : ℝ)) :=
      memLp_one_iff_integrable.mp
        (memLp_szaszKantorovichFn le_rfl ENNReal.one_ne_top n
          (memLp_one_iff_integrable.mpr hh_int))
    have hdiff_int : IntegrableOn (fun x ↦ |szaszKantorovichFn n h x - h x|) (Ici (0 : ℝ)) :=
      (hKn_int.sub hh_int).norm
    have hdiff_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal |szaszKantorovichFn n h x - h x|) :=
      ((measurable_szaszKantorovichFn n h).sub hcont.measurable).norm.ennreal_ofReal
    rw [ENNReal.ofReal_mul hKconst_nn,
      ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← lintegral_const_mul _ hdiff_meas]
    refine setLIntegral_mono' measurableSet_Ici fun x hx ↦ ?_
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
      ← ENNReal.ofReal_mul hKconst_nn]
    exact ENNReal.ofReal_le_ofReal (hpt_rpow n hx)
  have hrpow_tendsto :
      Tendsto (fun n : ℕ ↦
        (∫⁻ x in Ici (0 : ℝ), ‖(szaszKantorovichFn n h - h) x‖ₑ ^ p.toReal) ^ (1 / p.toReal))
        atTop (𝓝 0) := by
    have hcont_rpow := ENNReal.continuous_rpow_const (y := 1 / p.toReal)
    have hcomp := (hcont_rpow.tendsto 0).comp hlin_tendsto
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] at hcomp
    exact hcomp
  refine hrpow_tendsto.congr fun n ↦ ?_
  symm
  exact eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    (((measurable_szaszKantorovichFn n h).sub hcont.measurable).aestronglyMeasurable)

private lemma tendsto_eLpNorm_szaszKantorovichFn_of_hasCompactSupport
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (szaszKantorovichFn n φ - φ) p (volume.restrict (Ici (0 : ℝ))))
      atTop (𝓝 0) := by
  let φ_pos : ℝ → ℝ := fun x ↦ max (φ x) 0
  let φ_neg : ℝ → ℝ := fun x ↦ max (-φ x) 0
  have hcont_pos : Continuous φ_pos := hcont.max continuous_const
  have hcont_neg : Continuous φ_neg := hcont.neg.max continuous_const
  have hsupp_pos : HasCompactSupport φ_pos := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
    intro x hx
    rw [mem_support] at hx
    have hne : φ x ≠ 0 := by
      intro h0
      apply hx
      simp [φ_pos, h0]
    exact subset_tsupport φ hne
  have hsupp_neg : HasCompactSupport φ_neg := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
    intro x hx
    rw [mem_support] at hx
    have hne : φ x ≠ 0 := by
      intro h0
      apply hx
      simp [φ_neg, h0]
    exact subset_tsupport φ hne
  have hpos_lim :=
    tendsto_eLpNorm_szaszKantorovichFn_of_hasCompactSupport_nonneg hp1 hp hcont_pos hsupp_pos
      (fun _ ↦ le_max_right _ _)
  have hneg_lim :=
    tendsto_eLpNorm_szaszKantorovichFn_of_hasCompactSupport_nonneg hp1 hp hcont_neg hsupp_neg
      (fun _ ↦ le_max_right _ _)
  have hsum_lim :
      Tendsto (fun n : ℕ ↦
        eLpNorm (szaszKantorovichFn n φ_pos - φ_pos) p (volume.restrict (Ici (0 : ℝ))) +
          eLpNorm (szaszKantorovichFn n φ_neg - φ_neg) p (volume.restrict (Ici (0 : ℝ))))
        atTop (𝓝 0) := by
    simpa using hpos_lim.add hneg_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hdecomp : φ = fun t ↦ φ_pos t - φ_neg t := by
    ext t
    simp only [φ_pos, φ_neg]
    by_cases ht : 0 ≤ φ t
    · have hneg_t : -φ t ≤ 0 := by linarith
      rw [max_eq_left ht, max_eq_right hneg_t, sub_zero]
    · push Not at ht
      have hneg_t : 0 ≤ -φ t := by linarith
      rw [max_eq_right ht.le, max_eq_left hneg_t]
      ring
  have hmem_pos : MemLp φ_pos p (volume.restrict (Ici (0 : ℝ))) :=
    (hcont_pos.memLp_of_hasCompactSupport hsupp_pos).restrict _
  have hmem_neg : MemLp φ_neg p (volume.restrict (Ici (0 : ℝ))) :=
    (hcont_neg.memLp_of_hasCompactSupport hsupp_neg).restrict _
  have hae_eq :
      szaszKantorovichFn n φ - φ =ᵐ[volume.restrict (Ici (0 : ℝ))]
        (szaszKantorovichFn n φ_pos - φ_pos) - (szaszKantorovichFn n φ_neg - φ_neg) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    simp only [Pi.sub_apply]
    have hKn_sub :
        szaszKantorovichFn n φ x =
          szaszKantorovichFn n φ_pos x - szaszKantorovichFn n φ_neg x := by
      conv_lhs => rw [hdecomp]
      exact szaszKantorovichFn_sub n
        (integrableOn_szaszKantorovichCell_of_memLp hp1 hn hmem_pos)
        (integrableOn_szaszKantorovichCell_of_memLp hp1 hn hmem_neg)
        (summable_szaszKantorovich_of_memLp hp1 hp hn hmem_pos hx)
        (summable_szaszKantorovich_of_memLp hp1 hp hn hmem_neg hx)
    have hφ_sub : φ x = φ_pos x - φ_neg x := congr_fun hdecomp x
    rw [hKn_sub, hφ_sub]
    ring
  rw [eLpNorm_congr_ae hae_eq]
  exact eLpNorm_sub_le
    (f := szaszKantorovichFn n φ_pos - φ_pos)
    (g := szaszKantorovichFn n φ_neg - φ_neg)
    (μ := volume.restrict (Ici (0 : ℝ))) hp1

/-- Strong `L^p(ℝ_+)` seminorm convergence (`1 ≤ p < ∞`): for every
`MemLp g p (volume.restrict (Set.Ici 0))`,
`eLpNorm (szaszKantorovichFn n g - g) p (volume.restrict (Set.Ici 0)) → 0` as `n → ∞`. -/
theorem tendsto_eLpNorm_szaszKantorovichFn_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict (Ici (0 : ℝ)))) :
    Tendsto (fun n : ℕ ↦ eLpNorm (szaszKantorovichFn n g - g) p (volume.restrict (Ici (0 : ℝ))))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε3_pos : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  have hg_ind : MemLp ((Ici (0 : ℝ)).indicator g) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).mpr hg
  obtain ⟨φ, hφ_supp, hφ_dist, hφ_cont, hφ_mem⟩ :=
    hg_ind.exists_hasCompactSupport_eLpNorm_sub_le hp hε3_pos.ne'
  have hφ_mem_Ici : MemLp φ p (volume.restrict (Ici (0 : ℝ))) := hφ_mem.restrict _
  have hgφ_le : eLpNorm (g - φ) p (volume.restrict (Ici (0 : ℝ))) ≤ ε / 3 := by
    have hcongr :
        eLpNorm (g - φ) p (volume.restrict (Ici (0 : ℝ))) =
          eLpNorm ((Ici (0 : ℝ)).indicator g - φ) p (volume.restrict (Ici (0 : ℝ))) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      simp [hx]
    rw [hcongr]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hφ_dist
  have hφ_lim := tendsto_eLpNorm_szaszKantorovichFn_of_hasCompactSupport hp1 hp hφ_cont hφ_supp
  obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp hφ_lim) (ε / 3) hε3_pos
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hae_decomp :
      szaszKantorovichFn n g - g =ᵐ[volume.restrict (Ici (0 : ℝ))]
        szaszKantorovichFn n (g - φ) + ((szaszKantorovichFn n φ - φ) + (φ - g)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    simp only [Pi.sub_apply, Pi.add_apply]
    have hsub := szaszKantorovichFn_sub n
      (integrableOn_szaszKantorovichCell_of_memLp hp1 hn1 hg)
      (integrableOn_szaszKantorovichCell_of_memLp hp1 hn1 hφ_mem_Ici)
      (summable_szaszKantorovich_of_memLp hp1 hp hn1 hg hx)
      (summable_szaszKantorovich_of_memLp hp1 hp hn1 hφ_mem_Ici hx)
    rw [show (fun t ↦ g t - φ t) = g - φ from rfl] at hsub
    linarith
  calc
    eLpNorm (szaszKantorovichFn n g - g) p (volume.restrict (Ici (0 : ℝ)))
        = eLpNorm (szaszKantorovichFn n (g - φ) + ((szaszKantorovichFn n φ - φ) + (φ - g)))
            p (volume.restrict (Ici (0 : ℝ))) := eLpNorm_congr_ae hae_decomp
    _ ≤ eLpNorm (szaszKantorovichFn n (g - φ)) p (volume.restrict (Ici (0 : ℝ))) +
          eLpNorm ((szaszKantorovichFn n φ - φ) + (φ - g)) p (volume.restrict (Ici (0 : ℝ))) :=
        eLpNorm_add_le hp1
    _ ≤ eLpNorm (g - φ) p (volume.restrict (Ici (0 : ℝ))) +
          (eLpNorm (szaszKantorovichFn n φ - φ) p (volume.restrict (Ici (0 : ℝ))) +
            eLpNorm (φ - g) p (volume.restrict (Ici (0 : ℝ)))) := by
        refine add_le_add (eLpNorm_szaszKantorovichFn_le hp1 hp n (hg.sub hφ_mem_Ici)) ?_
        exact eLpNorm_add_le hp1
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
        have hsymm : eLpNorm (φ - g) p (volume.restrict (Ici (0 : ℝ))) =
            eLpNorm (g - φ) p (volume.restrict (Ici (0 : ℝ))) := by
          rw [show φ - g = -(g - φ) by ext t; simp, eLpNorm_neg]
        rw [hsymm]
        exact add_le_add hgφ_le (add_le_add (hN₀ n hnN) hgφ_le)
    _ = ε := by
        rw [← add_assoc]
        by_cases htop : ε = ⊤
        · simp [htop]
        · lift ε to ℝ≥0 using htop
          norm_cast
          ext
          push_cast
          ring

/-- Strong convergence in real `p`-th power mean (`1 ≤ p`): for real `p ≥ 1` and
`MemLp g (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))`,
`∫ x in Set.Ici 0, |szaszKantorovichFn n g x - g x| ^ p → 0` as `n → ∞`. -/
theorem tendsto_integral_rpow_abs_szaszKantorovichFn_sub {p : ℝ} (hp1 : 1 ≤ p)
    {g : ℝ → ℝ} (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ)))) :
    Tendsto (fun n : ℕ ↦ ∫ x in Ici (0 : ℝ), |szaszKantorovichFn n g x - g x| ^ p)
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_enn1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have heLp_lim := tendsto_eLpNorm_szaszKantorovichFn_sub hp_enn1 hp_top hg
  have htoReal_lim :
      Tendsto (fun n : ℕ ↦
        (eLpNorm (szaszKantorovichFn n g - g) (ENNReal.ofReal p)
          (volume.restrict (Ici (0 : ℝ)))).toReal)
        atTop (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp_lim
    rwa [ENNReal.toReal_zero] at hc
  have hrpow_lim :
      Tendsto (fun n : ℕ ↦
        (eLpNorm (szaszKantorovichFn n g - g) (ENNReal.ofReal p)
          (volume.restrict (Ici (0 : ℝ)))).toReal ^ p)
        atTop (𝓝 0) := by
    have hcont_rpow : Continuous (fun u : ℝ ↦ u ^ p) :=
      Real.continuous_rpow_const hp_pos.le
    have hc := (hcont_rpow.tendsto 0).comp htoReal_lim
    rwa [Real.zero_rpow hp_pos.ne'] at hc
  refine hrpow_lim.congr fun n ↦ ?_
  have hmem_diff :
      MemLp (szaszKantorovichFn n g - g) (ENNReal.ofReal p) (volume.restrict (Ici (0 : ℝ))) :=
    (memLp_szaszKantorovichFn hp_enn1 hp_top n hg).sub hg
  exact (integral_Ici_rpow_abs_eq_eLpNorm_rpow hp1 hmem_diff).symm

/-- Strong operator topology convergence of `szaszKantorovichLp` on
`Lp ℝ p (volume.restrict (Set.Ici 0))`: for `1 ≤ p < ∞` and every
`f : Lp ℝ p (volume.restrict (Set.Ici 0))`, `szaszKantorovichLp p hp n f → f` as `n → ∞`. -/
theorem tendsto_szaszKantorovichLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : Lp ℝ p (volume.restrict (Ici (0 : ℝ)))) :
    Tendsto (fun n : ℕ ↦ szaszKantorovichLp p hp n f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → ℝ := (f : ℝ → ℝ)
  have heLp_lim := tendsto_eLpNorm_szaszKantorovichFn_sub Fact.out hp (Lp.memLp f)
  have htoReal_lim :
      Tendsto (fun n : ℕ ↦
        (eLpNorm (szaszKantorovichFn n g - g) p (volume.restrict (Ici (0 : ℝ)))).toReal)
        atTop (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp_lim
    rwa [ENNReal.toReal_zero] at hc
  refine htoReal_lim.congr fun n ↦ ?_
  rw [Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (szaszKantorovichLp p hp n f) f,
    coeFn_szaszKantorovichLp p hp n f] with x hx_sub hx_op
  rw [Pi.sub_apply, hx_sub, Pi.sub_apply, hx_op]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Decaying exponentials `t ↦ Real.exp (-r * t)` (`r > 0`) belong to
`MemLp · p (volume.restrict (Set.Ici 0))` for all `1 ≤ p ≤ ∞`. -/
theorem memLp_exp_neg_mul_Ici {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    MemLp (fun t : ℝ ↦ Real.exp (-r * t)) p (volume.restrict (Ici (0 : ℝ))) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-r * t))
      (volume.restrict (Ici (0 : ℝ))) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-r * t)).aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine memLp_top_of_bound hmeas 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ r * t := mul_nonneg hr.le ht
    linarith
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
    have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_real
    have hpr_neg : -(p.toReal * r) < 0 := neg_lt_zero.mpr (mul_pos hp_pos hr)
    have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(p.toReal * r) * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi hpr_neg 0
    have hint_Ici : IntegrableOn (fun t : ℝ ↦ Real.exp (-(p.toReal * r) * t)) (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr hint_Ioi
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas]
    have hcongr :
        (∫⁻ t in Ici (0 : ℝ), ‖Real.exp (-r * t)‖ₑ ^ p.toReal) =
          ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(p.toReal * r) * t)) := by
      refine lintegral_congr fun t ↦ ?_
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        show (-r * t) * p.toReal = -(p.toReal * r) * t by ring]
    rw [hcongr]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le)
      (by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_Ici
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_ne_top)

/-- Closed-form evaluation of `szaszKantorovichFn` on `t ↦ Real.exp (-r * t)` (`r > 0`, `1 ≤ n`):
`szaszKantorovichFn n (fun t ↦ exp (-r * t)) x =
  (n * (1 - exp (-r / n)) / r) * exp (-n * (1 - exp (-r / n)) * x)`. -/
theorem szaszKantorovichFn_exp_neg_mul {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    szaszKantorovichFn n (fun t ↦ Real.exp (-r * t)) x =
      ((n : ℝ) * (1 - Real.exp (-r / (n : ℝ))) / r) *
        Real.exp (-(n : ℝ) * (1 - Real.exp (-r / (n : ℝ))) * x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_ne : r ≠ 0 := hr.ne'
  have hcell_int : ∀ k : ℕ,
      (∫ t in szaszKantorovichCell n k, Real.exp (-r * t)) =
        ((1 - Real.exp (-r / (n : ℝ))) / r) * (Real.exp (-r / (n : ℝ))) ^ k := by
    intro k
    have hle : (k : ℝ) / (n : ℝ) ≤ ((k : ℝ) + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rw [szaszKantorovichCell_def, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle]
    have hderiv : ∀ t ∈ uIcc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)),
        HasDerivAt (fun u : ℝ ↦ (-1 / r) * Real.exp (-r * u)) (Real.exp (-r * t)) t := by
      intro t _
      have hd := (((hasDerivAt_id t).const_mul (-r)).exp).const_mul (-1 / r)
      refine hd.congr_deriv ?_
      simp only [id_eq]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-r * t)).intervalIntegrable _ _)]
    have hexp_k1 : Real.exp (-r * (((k : ℝ) + 1) / (n : ℝ))) =
        (Real.exp (-r / (n : ℝ))) ^ k * Real.exp (-r / (n : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have hexp_k : Real.exp (-r * ((k : ℝ) / (n : ℝ))) = (Real.exp (-r / (n : ℝ))) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp_k1, hexp_k]
    field_simp
    ring
  rw [szaszKantorovichFn_apply]
  have hsum :
      HasSum (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, Real.exp (-r * t))
        (((1 - Real.exp (-r / (n : ℝ))) / r) *
          Real.exp (-(n : ℝ) * (1 - Real.exp (-r / (n : ℝ))) * x)) := by
    have heq :
        (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, Real.exp (-r * t)) =
          fun k : ℕ ↦ (((1 - Real.exp (-r / (n : ℝ))) / r) * Real.exp (-(n : ℝ) * x)) *
            (((n : ℝ) * x * Real.exp (-r / (n : ℝ))) ^ k / (Nat.factorial k : ℝ)) := by
      ext k
      rw [hcell_int k, szaszWeight_def, mul_pow]
      ring
    rw [heq]
    have hexp_sum :=
      (NormedSpace.expSeries_div_hasSum_exp ((n : ℝ) * x * Real.exp (-r / (n : ℝ)))).mul_left
        (((1 - Real.exp (-r / (n : ℝ))) / r) * Real.exp (-(n : ℝ) * x))
    refine hexp_sum.congr_fun ?_ |>.trans_eq ?_
    · intro k; rfl
    · rw [← Real.exp_eq_exp_ℝ, mul_assoc, ← Real.exp_add]
      congr 1
      rw [show -(n : ℝ) * x + (n : ℝ) * x * Real.exp (-r / (n : ℝ)) =
        -(n : ℝ) * (1 - Real.exp (-r / (n : ℝ))) * x by ring]
  rw [hsum.tsum_eq]
  ring

/-- The step indicator `(Set.Ici 1).indicator (fun _ ↦ 1)` belongs to
`MemLp · ⊤ (volume.restrict (Set.Ici 0))`. -/
theorem memLp_top_indicator_Ici_one :
    MemLp ((Ici (1 : ℝ)).indicator fun _ ↦ (1 : ℝ)) ⊤ (volume.restrict (Ici (0 : ℝ))) := by
  refine memLp_top_of_bound
    ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Ici) 1
    (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ici (1 : ℝ) <;> simp [ht]

/-- Endpoint `p = ∞` sharpness bound: for the step indicator `g = 1_{[1, ∞)}` and every `n : ℕ`,
`eLpNorm (szaszKantorovichFn n g - g) ⊤ (volume.restrict (Set.Ici 0)) ≥ 1 / 2`. -/
theorem le_eLpNorm_top_szaszKantorovichFn_indicator_Ici_one (n : ℕ) :
    (1 / 2 : ℝ≥0∞) ≤
      eLpNorm
        (szaszKantorovichFn n ((Ici (1 : ℝ)).indicator fun _ ↦ (1 : ℝ)) -
          (Ici (1 : ℝ)).indicator fun _ ↦ (1 : ℝ))
        ⊤ (volume.restrict (Ici (0 : ℝ))) := by
  let g : ℝ → ℝ := (Ici (1 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  have hbdd : ∀ t ∈ Ici (0 : ℝ), |g t| ≤ 1 := by
    intro t _
    by_cases ht : t ∈ Ici (1 : ℝ) <;> simp [g, ht]
  have hcont : ContinuousOn (szaszKantorovichFn n g) (Ici (0 : ℝ)) :=
    continuousOn_szaszKantorovichFn_of_bdd n zero_le_one hbdd
  have hmeas_diff : AEStronglyMeasurable (szaszKantorovichFn n g - g)
      (volume.restrict (Ici (0 : ℝ))) :=
    (measurable_szaszKantorovichFn n g).aestronglyMeasurable.sub
      ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Ici)
  change (1 / 2 : ℝ≥0∞) ≤ eLpNorm (szaszKantorovichFn n g - g) ⊤ (volume.restrict (Ici (0 : ℝ)))
  rw [eLpNorm_exponent_top hmeas_diff]
  by_contra hlt
  push Not at hlt
  have htop : eLpNormEssSup (szaszKantorovichFn n g - g) (volume.restrict (Ici (0 : ℝ))) < ⊤ :=
    hlt.trans_le le_top
  let E : ℝ := (eLpNormEssSup (szaszKantorovichFn n g - g) (volume.restrict (Ici (0 : ℝ)))).toReal
  have hE_lt : E < 1 / 2 := by
    have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hlt' := (ENNReal.toReal_lt_toReal htop.ne hhalf_ne_top).mpr hlt
    have hhalf_toReal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rwa [hhalf_toReal] at hlt'
  have hae_le : ∀ᵐ x ∂volume.restrict (Ici (0 : ℝ)),
      |szaszKantorovichFn n g x - g x| ≤ E := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (szaszKantorovichFn n g - g)
      (volume.restrict (Ici (0 : ℝ)))] with x hx
    have hto := ENNReal.toReal_mono htop.ne hx
    simpa [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), E]
      using hto
  let ε : ℝ := 1 / 2 - E
  have hε_pos : 0 < ε := sub_pos.mpr hE_lt
  have hεE : ε + E = 1 / 2 := sub_add_cancel (1 / 2) E
  obtain ⟨δ₀, hδ₀_pos, hosc⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont 1 (by norm_num)) ε hε_pos
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hae_vol : ∀ᵐ x ∂volume, x ∈ Ici (0 : ℝ) → |szaszKantorovichFn n g x - g x| ≤ E :=
    (ae_restrict_iff' measurableSet_Ici).mp hae_le
  have hexists_pt : ∀ (a b : ℝ), a < b →
      ∃ x ∈ Ioo a b, x ∈ Ici (0 : ℝ) → |szaszKantorovichFn n g x - g x| ≤ E := by
    intro a b hab
    by_contra hnone
    have hsub : Ioo a b ⊆ {x : ℝ | ¬ (x ∈ Ici (0 : ℝ) → |szaszKantorovichFn n g x - g x| ≤ E)} := by
      intro x hx hok
      exact hnone ⟨x, hx, hok⟩
    have hnull : volume (Ioo a b) = 0 := measure_mono_null hsub (ae_iff.mp hae_vol)
    rw [Real.volume_Ioo] at hnull
    have hpos_ab : 0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hpos_ab.ne' hnull
  obtain ⟨x₁, hx₁_mem, hx₁_ae⟩ := hexists_pt (1 - δ) 1 (by linarith)
  obtain ⟨x₂, hx₂_mem, hx₂_ae⟩ := hexists_pt 1 (1 + δ) (by linarith)
  have hx₁_Ici : x₁ ∈ Ici (0 : ℝ) := by
    simp only [mem_Ici]
    linarith [hx₁_mem.1]
  have hx₂_Ici : x₂ ∈ Ici (0 : ℝ) := by
    simp only [mem_Ici]
    linarith [hx₂_mem.1]
  have hb₁ : |szaszKantorovichFn n g x₁ - g x₁| ≤ E := hx₁_ae hx₁_Ici
  have hb₂ : |szaszKantorovichFn n g x₂ - g x₂| ≤ E := hx₂_ae hx₂_Ici
  have hg₁ : g x₁ = 0 := indicator_of_notMem (by simp [mem_Ici]; linarith [hx₁_mem.2]) _
  have hg₂ : g x₂ = 1 := indicator_of_mem (by simp [mem_Ici]; linarith [hx₂_mem.1]) _
  rw [hg₁, sub_zero] at hb₁
  rw [hg₂] at hb₂
  have hc₁ : |szaszKantorovichFn n g 1 - szaszKantorovichFn n g x₁| < ε := by
    have hd : dist x₁ 1 < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hx₁_mem.2])]
      linarith [hx₁_mem.1]
    have h := hosc hx₁_Ici hd
    rwa [Real.dist_eq, abs_sub_comm] at h
  have hc₂ : |szaszKantorovichFn n g x₂ - szaszKantorovichFn n g 1| < ε := by
    have hd : dist x₂ 1 < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hx₂_mem.1])]
      linarith [hx₂_mem.2]
    have h := hosc hx₂_Ici hd
    rwa [Real.dist_eq] at h
  have h_abs_c : |szaszKantorovichFn n g 1| < 1 / 2 := by
    have htri : |szaszKantorovichFn n g 1| ≤
        |szaszKantorovichFn n g 1 - szaszKantorovichFn n g x₁| + |szaszKantorovichFn n g x₁| := by
      calc
        |szaszKantorovichFn n g 1| =
            |(szaszKantorovichFn n g 1 - szaszKantorovichFn n g x₁) +
              szaszKantorovichFn n g x₁| := by ring_nf
        _ ≤ |szaszKantorovichFn n g 1 - szaszKantorovichFn n g x₁| +
              |szaszKantorovichFn n g x₁| := abs_add_le _ _
    linarith
  have h_abs_c1 : |1 - szaszKantorovichFn n g 1| < 1 / 2 := by
    have htri : |1 - szaszKantorovichFn n g 1| ≤
        |szaszKantorovichFn n g x₂ - szaszKantorovichFn n g 1| +
          |1 - szaszKantorovichFn n g x₂| := by
      calc
        |1 - szaszKantorovichFn n g 1| =
            |(szaszKantorovichFn n g x₂ - szaszKantorovichFn n g 1) +
              (1 - szaszKantorovichFn n g x₂)| := by ring_nf
        _ ≤ |szaszKantorovichFn n g x₂ - szaszKantorovichFn n g 1| +
              |1 - szaszKantorovichFn n g x₂| := abs_add_le _ _
    rw [abs_sub_comm (szaszKantorovichFn n g x₂) 1] at hb₂
    linarith
  have h1 : (1 : ℝ) ≤ |szaszKantorovichFn n g 1| + |1 - szaszKantorovichFn n g 1| := by
    calc
      (1 : ℝ) = |szaszKantorovichFn n g 1 + (1 - szaszKantorovichFn n g 1)| := by norm_num
      _ ≤ |szaszKantorovichFn n g 1| + |1 - szaszKantorovichFn n g 1| := abs_add_le _ _
  linarith

/-- Endpoint `p = ∞` sharpness theorem: although `1_{[1, ∞)} ∈ L^∞(ℝ_+)`,
`szaszKantorovichFn n 1_{[1, ∞)}` does NOT converge to `1_{[1, ∞)}` in `L^∞(ℝ_+)`. -/
theorem not_tendsto_eLpNorm_top_szaszKantorovichFn_indicator_Ici_one :
    ¬ Tendsto
        (fun n : ℕ ↦
          eLpNorm
            (szaszKantorovichFn n ((Ici (1 : ℝ)).indicator fun _ ↦ (1 : ℝ)) -
              (Ici (1 : ℝ)).indicator fun _ ↦ (1 : ℝ))
            ⊤ (volume.restrict (Ici (0 : ℝ))))
        atTop (𝓝 0) := by
  intro htend
  have hpos : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  have hev := htend.eventually (Iio_mem_nhds hpos)
  obtain ⟨n, hn_lt⟩ := hev.exists
  exact hn_lt.not_ge (le_eLpNorm_top_szaszKantorovichFn_indicator_Ici_one n)

end MeasureTheory
