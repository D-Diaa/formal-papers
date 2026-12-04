module

public import PaperLib.Analysis.Nevanlinna.RadialMeasure
public import PaperLib.Analysis.Nevanlinna.IteratedOrderAsymptotics
public import PaperLib.Analysis.Nevanlinna.PointwiseGrowth
public import PaperLib.Analysis.Nevanlinna.ShiftProximity

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.Counting
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Pointwise Shift-Quotient Modulus Bounds for Finite $(p, q)$-Order Functions

This module establishes pointwise upper and lower modulus estimates outside an exceptional radial
set of finite radial logarithmic measure (`MeasureTheory.HasFiniteRadialLogMeasure`) for
shifted quotients `z ↦ f (z + ξ₁) / f (z + ξ₂)` of non-identically-zero meromorphic functions
of finite `(p, q)`-order:

1. **Classical order `(1, 1)` (`exists_hasFiniteRadialLogMeasure_shift_div_le_exp_rpow` and
   `exists_hasFiniteRadialLogMeasure_shift_div_rpow_of_pqOrder_one_one`)**:
   Combining the Poisson--Jensen formula on dyadic shells `[2^m, 2^{m+1}]` with pointwise Poisson
   kernel difference bounds, fractional `Real.posLog` bounds on Blaschke factor ratios, 1D
   fractional potential integral bounds, and `MeasureTheory.radialLogMeasure_markov_Icc`,
   we obtain
   `exp (-(‖z‖ ^ ((pqOrder 1 1 f).toReal - 1 + ε))) ≤ ‖f (z + ξ₁) / f (z + ξ₂)‖ ≤
   exp (‖z‖ ^ ((pqOrder 1 1 f).toReal - 1 + ε))` outside an exceptional radial set `S ⊆ (1, ∞)`
   of finite radial logarithmic measure.
2. **Higher `(p, q)`-order (`p ≥ 1`, `q ≥ 2`,
   `exists_hasFiniteRadialLogMeasure_shift_div_iteratedExp_of_pqOrder`)**:
   Using translation invariance and quotient submultiplicativity of `pqOrder` together with
   `exists_finiteMeasure_pointwise_norm_bounds_of_pqOrder`, we obtain two-sided pointwise bounds
   with upper envelope `Real.iteratedExp p ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q
   f).toReal + ε))` outside a set of finite radial logarithmic measure.
3. **Explicit examples (`exists_hasFiniteRadialLogMeasure_shift_div_rpow_cexp_sq` and
   `exists_hasFiniteRadialLogMeasure_shift_div_iteratedExp_cexp`)**:
   Instantiations for `z ↦ Complex.exp (z ^ 2)` at `(1, 1)` and `Complex.exp` at `(2, 2)`.

## Main declarations

* `ValueDistribution.exists_hasFiniteRadialLogMeasure_shift_div_le_exp_rpow`
* `ValueDistribution.exists_hasFiniteRadialLogMeasure_shift_div_rpow_of_pqOrder_one_one`
* `ValueDistribution.exists_hasFiniteRadialLogMeasure_shift_div_iteratedExp_of_pqOrder`
* `ValueDistribution.exists_hasFiniteRadialLogMeasure_shift_div_rpow_cexp_sq`
* `ValueDistribution.exists_hasFiniteRadialLogMeasure_shift_div_iteratedExp_cexp`
-/

public section

namespace ValueDistribution

open Complex Filter MeasureTheory MeromorphicOn Metric Real Set Topology

/-! ### Section 1: Codiscrete, Countability, and Poisson--Blaschke Estimates -/

section AuxiliaryBounds

private lemma eventually_codiscrete_comp_add {P : ℂ → Prop} (c : ℂ)
    (h : ∀ᶠ w in codiscrete ℂ, P w) : ∀ᶠ z in codiscrete ℂ, P (z + c) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ w in 𝓝[≠] (z + c), P w := h (z + c)
  change ∀ᶠ w in 𝓝[≠] z, P (w + c)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  have hcont : ContinuousAt (fun w : ℂ ↦ w + c) z := continuousAt_id.add continuousAt_const
  filter_upwards [hcont.preimage_mem_nhds hmem] with w hw hne
  exact hw (by simpa using hne)

private lemma not_eventuallyEq_codiscrete_zero_shift {f : ℂ → ℂ}
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) (c : ℂ) :
    ¬ (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] 0 := by
  intro h
  apply hf0
  change ∀ᶠ z in codiscrete ℂ, f z = 0
  simpa using eventually_codiscrete_comp_add (-c) h

private lemma eventually_codiscrete_ne_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 := by
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u hu ↦
    hf0 (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨u, hu⟩)
  exact hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u

private lemma countable_not_analytic_or_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) :
    {u : ℂ | ¬ (AnalyticAt ℂ f u ∧ f u ≠ 0)}.Countable := by
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u hu ↦
    hf0 (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨u, hu⟩)
  have hsub : {u : ℂ | ¬ (AnalyticAt ℂ f u ∧ f u ≠ 0)} ⊆
      ⋃ n : ℕ, Metric.closedBall (0 : ℂ) (n : ℝ) \
        {u : ℂ | AnalyticAt ℂ f u ∧ f u ≠ 0} := by
    intro u hu
    obtain ⟨n, hn⟩ := exists_nat_ge ‖u‖
    refine Set.mem_iUnion.mpr ⟨n, ?_, hu⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
  have hf_n : MeromorphicOn f (Metric.closedBall (0 : ℂ) (n : ℝ)) := fun x _ ↦ hf x
  have hmem : {u : ℂ | AnalyticAt ℂ f u ∧ f u ≠ 0} ∈
      codiscreteWithin (Metric.closedBall (0 : ℂ) (n : ℝ)) :=
    Filter.inter_mem hf_n.analyticAt_mem_codiscreteWithin
      (hf_n.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u)
  exact ((isCompact_closedBall (0 : ℂ) (n : ℝ)).finite_sdiff_of_mem_codiscreteWithin
    hmem).countable

private lemma divisor_eq_zero_of_analyticAt_ne_zero {f : ℂ → ℂ} {R : ℝ} {w : ℂ}
    (hf : Meromorphic f) (hw : w ∈ closedBall (0 : ℂ) R)
    (han : AnalyticAt ℂ f w) (hw0 : f w ≠ 0) :
    divisor f (closedBall (0 : ℂ) R) w = 0 := by
  have hord : meromorphicOrderAt f w = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero han.meromorphicAt).mp
      ⟨f w, hw0, han.continuousAt.continuousWithinAt.tendsto⟩
  rw [divisor_apply hf.meromorphicOn hw, hord]
  rfl

private lemma abs_poissonKernel_sub_le {w₁ w₂ ζ : ℂ} (h₁ : ζ ≠ w₁) (h₂ : ζ ≠ w₂) :
    |poissonKernel 0 w₁ ζ - poissonKernel 0 w₂ ζ| ≤
      2 * ‖ζ‖ * ‖w₁ - w₂‖ / (‖ζ - w₁‖ * ‖ζ - w₂‖) := by
  have hsub₁ : ζ - w₁ ≠ 0 := sub_ne_zero.mpr h₁
  have hsub₂ : ζ - w₂ ≠ 0 := sub_ne_zero.mpr h₂
  have hdiff : poissonKernel 0 w₁ ζ - poissonKernel 0 w₂ ζ =
      (2 * ζ * (w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))).re := by
    have hk₁ : poissonKernel 0 w₁ ζ = ((ζ + w₁) / (ζ - w₁)).re := by
      simpa [herglotzRieszKernel_def] using
        congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w₁)) ζ
    have hk₂ : poissonKernel 0 w₂ ζ = ((ζ + w₂) / (ζ - w₂)).re := by
      simpa [herglotzRieszKernel_def] using
        congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w₂)) ζ
    rw [hk₁, hk₂, ← Complex.sub_re]
    congr 1; field_simp [hsub₁, hsub₂]; ring
  rw [hdiff]
  calc |(2 * ζ * (w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))).re|
      ≤ ‖2 * ζ * (w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))‖ := Complex.abs_re_le_norm _
    _ = 2 * ‖ζ‖ * ‖w₁ - w₂‖ / (‖ζ - w₁‖ * ‖ζ - w₂‖) := by simp

private lemma abs_poissonKernel_sub_le_of_le_half {R : ℝ} {w₁ w₂ ζ : ℂ} (hR : 0 < R)
    (hζ : ‖ζ‖ = R) (hw₁ : ‖w₁‖ ≤ R / 2) (hw₂ : ‖w₂‖ ≤ R / 2) :
    |poissonKernel 0 w₁ ζ - poissonKernel 0 w₂ ζ| ≤ 8 * ‖w₁ - w₂‖ / R := by
  have hd₁ : R / 2 ≤ ‖ζ - w₁‖ := by
    have htri := norm_sub_norm_le ζ w₁
    rw [hζ] at htri
    linarith
  have hd₂ : R / 2 ≤ ‖ζ - w₂‖ := by
    have htri := norm_sub_norm_le ζ w₂
    rw [hζ] at htri
    linarith
  have h₁ : ζ ≠ w₁ := fun h ↦ by subst h; rw [sub_self, norm_zero] at hd₁; linarith
  have h₂ : ζ ≠ w₂ := fun h ↦ by subst h; rw [sub_self, norm_zero] at hd₂; linarith
  have hprod : (R / 2) * (R / 2) ≤ ‖ζ - w₁‖ * ‖ζ - w₂‖ :=
    mul_le_mul hd₁ hd₂ (by positivity) (by positivity)
  have hbase := abs_poissonKernel_sub_le h₁ h₂
  rw [hζ] at hbase
  calc |poissonKernel 0 w₁ ζ - poissonKernel 0 w₂ ζ|
      ≤ 2 * R * ‖w₁ - w₂‖ / (‖ζ - w₁‖ * ‖ζ - w₂‖) := hbase
    _ ≤ 2 * R * ‖w₁ - w₂‖ / ((R / 2) * (R / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ = 8 * ‖w₁ - w₂‖ / R := by field_simp [hR.ne']; ring

private lemma abs_planarPoissonIntegral_log_norm_sub_le {g : ℂ → ℂ} (hg : Meromorphic g)
    {R : ℝ} (hR : 1 ≤ R) {z c : ℂ} (hz : ‖z‖ ≤ R / 2) (hzc : ‖z + c‖ ≤ R / 2) :
    |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R (z + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R z| ≤
      (8 * ‖c‖ / R) *
        (2 * characteristic g ⊤ R +
          max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hz_not : z ∉ sphere (0 : ℂ) |R| := by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos]
    linarith
  have hzc_not : z + c ∉ sphere (0 : ℂ) |R| := by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos]
    linarith
  have hlog_int : CircleIntegrable (fun ζ ↦ Real.log ‖g ζ‖) 0 R :=
    hg.meromorphicOn.circleIntegrable_log_norm
  have hi₁ : CircleIntegrable (poissonKernel 0 (z + c) • fun ζ ↦ Real.log ‖g ζ‖) 0 R :=
    hlog_int.continuousOn_smul (TauCeti.continuousOn_poissonKernel (c := 0) hzc_not)
  have hi₂ : CircleIntegrable (poissonKernel 0 z • fun ζ ↦ Real.log ‖g ζ‖) 0 R :=
    hlog_int.continuousOn_smul (TauCeti.continuousOn_poissonKernel (c := 0) hz_not)
  have hdiff_eq :
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R (z + c) -
          TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R z =
        circleAverage
          (poissonKernel 0 (z + c) • (fun ζ ↦ Real.log ‖g ζ‖) -
            poissonKernel 0 z • fun ζ ↦ Real.log ‖g ζ‖) 0 R := by
    rw [TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def,
      ← circleAverage_sub hi₁ hi₂]
  have hrhs_int : CircleIntegrable
      ((8 * ‖c‖ / R) • fun ζ ↦ |Real.log ‖g ζ‖|) 0 R :=
    hlog_int.abs.const_smul (a := 8 * ‖c‖ / R)
  have hpt : ∀ ζ ∈ sphere (0 : ℂ) |R|,
      |(poissonKernel 0 (z + c) • (fun ζ ↦ Real.log ‖g ζ‖) -
          poissonKernel 0 z • fun ζ ↦ Real.log ‖g ζ‖) ζ| ≤
        ((8 * ‖c‖ / R) • fun ζ ↦ |Real.log ‖g ζ‖|) ζ := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by
      simpa [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] using hζ
    have hk := abs_poissonKernel_sub_le_of_le_half hR_pos hζ_norm hzc hz
    rw [add_sub_cancel_left] at hk
    change |poissonKernel 0 (z + c) ζ * Real.log ‖g ζ‖ -
        poissonKernel 0 z ζ * Real.log ‖g ζ‖| ≤
      (8 * ‖c‖ / R) * |Real.log ‖g ζ‖|
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have havg :
      |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R (z + c) -
          TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R z| ≤
        (8 * ‖c‖ / R) * (proximity g ⊤ R + proximity g 0 R) := by
    rw [hdiff_eq]
    refine abs_circleAverage_le_circleAverage_abs.trans ?_
    refine (circleAverage_mono (hi₁.sub hi₂).abs hrhs_int hpt).trans_eq ?_
    rw [circleAverage_smul, smul_eq_mul, circleAverage_abs_log_norm_eq hg]
  set K_g := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  have hprox_top : proximity g ⊤ R ≤ characteristic g ⊤ R := by
    have hN : 0 ≤ logCounting g ⊤ R := logCounting_nonneg hR
    change proximity g ⊤ R ≤ proximity g ⊤ R + logCounting g ⊤ R
    linarith
  have hprox_zero : proximity g 0 R ≤ characteristic g ⊤ R + K_g := by
    have hN : 0 ≤ logCounting g⁻¹ ⊤ R := logCounting_nonneg hR
    have hinv : characteristic g⁻¹ ⊤ R ≤ characteristic g ⊤ R + K_g := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hg (R := R))).1]
    rw [← proximity_inv]
    have : proximity g⁻¹ ⊤ R ≤ proximity g⁻¹ ⊤ R + logCounting g⁻¹ ⊤ R := by linarith
    exact this.trans hinv
  exact havg.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma log_norm_blaschkeDenom_ratio_le {R : ℝ} {a w₁ w₂ : ℂ} (hR : 0 < R)
    (ha : ‖a‖ < R) (hw₁ : ‖w₁‖ ≤ 2 * R / 3) (hw₂ : ‖w₂‖ ≤ 2 * R / 3) :
    Real.log (‖(R : ℂ) ^ 2 - starRingEnd ℂ a * w₁‖ /
        ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * w₂‖) ≤
      3 * ‖w₁ - w₂‖ / R := by
  set d₁ := (R : ℂ) ^ 2 - starRingEnd ℂ a * w₁
  set d₂ := (R : ℂ) ^ 2 - starRingEnd ℂ a * w₂
  have hd₂_ge : R ^ 2 / 3 ≤ ‖d₂‖ := by
    have hnorm_sq : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have htri : ‖(R : ℂ) ^ 2‖ ≤ ‖d₂‖ + ‖starRingEnd ℂ a * w₂‖ := by
      simpa [d₂] using norm_add_le d₂ (starRingEnd ℂ a * w₂)
    have hmul : ‖starRingEnd ℂ a * w₂‖ ≤ R * (2 * R / 3) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul ha.le hw₂ (norm_nonneg _) hR.le
    linarith
  have hd₂_pos : 0 < ‖d₂‖ := lt_of_lt_of_le (by positivity) hd₂_ge
  have hdiff : ‖d₁‖ - ‖d₂‖ ≤ R * ‖w₁ - w₂‖ := by
    have h1 : d₁ = d₂ - starRingEnd ℂ a * (w₁ - w₂) := by dsimp [d₁, d₂]; ring
    have h2 : ‖d₁‖ ≤ ‖d₂‖ + ‖starRingEnd ℂ a * (w₁ - w₂)‖ := by
      rw [h1]; exact norm_sub_le _ _
    have h3 : ‖starRingEnd ℂ a * (w₁ - w₂)‖ ≤ R * ‖w₁ - w₂‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
    linarith
  have hd₁_pos : 0 < ‖d₁‖ := by
    have hnorm_sq : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have htri : ‖(R : ℂ) ^ 2‖ ≤ ‖d₁‖ + ‖starRingEnd ℂ a * w₁‖ := by
      simpa [d₁] using norm_add_le d₁ (starRingEnd ℂ a * w₁)
    have hmul : ‖starRingEnd ℂ a * w₁‖ ≤ R * (2 * R / 3) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul ha.le hw₁ (norm_nonneg _) hR.le
    linarith [show (0 : ℝ) < R ^ 2 / 3 by positivity]
  have hratio : ‖d₁‖ / ‖d₂‖ ≤ 1 + 3 * ‖w₁ - w₂‖ / R := by
    calc ‖d₁‖ / ‖d₂‖ ≤ (‖d₂‖ + R * ‖w₁ - w₂‖) / ‖d₂‖ :=
          div_le_div_of_nonneg_right (by linarith) hd₂_pos.le
      _ = 1 + (R * ‖w₁ - w₂‖) / ‖d₂‖ := by rw [add_div, div_self hd₂_pos.ne']
      _ ≤ 1 + (R * ‖w₁ - w₂‖) / (R ^ 2 / 3) := by gcongr
      _ = 1 + 3 * ‖w₁ - w₂‖ / R := by congr 1; field_simp [hR.ne']
  calc Real.log (‖d₁‖ / ‖d₂‖) ≤ Real.log (1 + 3 * ‖w₁ - w₂‖ / R) :=
        Real.log_le_log (div_pos hd₁_pos hd₂_pos) hratio
    _ ≤ 3 * ‖w₁ - w₂‖ / R := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 3 * ‖w₁ - w₂‖ / R)]

private lemma log_norm_sub_le_rpow_neg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {w₁ w₂ a : ℂ} (h₁ : w₁ ≠ a) (h₂ : w₂ ≠ a) :
    Real.log ‖w₁ - a‖ - Real.log ‖w₂ - a‖ ≤
      (‖w₁ - w₂‖ ^ α / α) * ‖w₂ - a‖ ^ (-α) := by
  have hn₁ : 0 < ‖w₁ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  have hn₂ : 0 < ‖w₂ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h₂)
  have htri : ‖w₁ - a‖ ≤ ‖w₂ - a‖ + ‖w₁ - w₂‖ := by
    simpa [show (w₂ - a) + (w₁ - w₂) = w₁ - a by ring] using norm_add_le (w₂ - a) (w₁ - w₂)
  have hdiv : ‖w₁ - a‖ / ‖w₂ - a‖ ≤ 1 + ‖w₁ - w₂‖ / ‖w₂ - a‖ := by
    calc ‖w₁ - a‖ / ‖w₂ - a‖ ≤ (‖w₂ - a‖ + ‖w₁ - w₂‖) / ‖w₂ - a‖ :=
          div_le_div_of_nonneg_right htri hn₂.le
      _ = 1 + ‖w₁ - w₂‖ / ‖w₂ - a‖ := by rw [add_div, div_self hn₂.ne']
  have h1 := Real.log_le_log (div_pos hn₁ hn₂) hdiv
  have h2 : Real.log (1 + ‖w₁ - w₂‖ / ‖w₂ - a‖) ≤
      Real.posLog (1 + ‖w₁ - w₂‖ / ‖w₂ - a‖) := by
    rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    exact le_sup_right
  have h3 := Real.posLog_one_add_le_rpow_div
    (div_nonneg (norm_nonneg (w₁ - w₂)) hn₂.le) hα₀ hα₁
  have hrpow : (‖w₁ - w₂‖ / ‖w₂ - a‖) ^ α / α =
      (‖w₁ - w₂‖ ^ α / α) * ‖w₂ - a‖ ^ (-α) := by
    rw [Real.div_rpow (norm_nonneg (w₁ - w₂)) hn₂.le, Real.rpow_neg hn₂.le, div_eq_mul_inv]
    ring
  rw [← Real.log_div hn₁.ne' hn₂.ne']
  linarith

private lemma divisor_mul_blaschke_diff_le_radial {r R α : ℝ} {c a z : ℂ} (d : ℤ)
    (hr : 0 < r) (hcr : ‖c‖ < r) (hrR : 3 * r < R) (ha : ‖a‖ < R)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hz : ‖z‖ = r) (hna : r ≠ ‖a‖) (hnac : r ≠ ‖a - c‖) :
    (d : ℝ) * (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) ≤
      |(d : ℝ)| * (3 * ‖c‖ / R +
        (‖c‖ ^ α / α) * (|r - ‖a‖| ^ (-α) + |r - ‖a - c‖| ^ (-α))) := by
  have hR : 0 < R := by linarith
  have hz_le : ‖z‖ ≤ 2 * R / 3 := by linarith
  have hzc_le : ‖z + c‖ ≤ 2 * R / 3 := (norm_add_le z c).trans (by linarith)
  have hzc_leR : ‖z + c‖ ≤ R := hzc_le.trans (by linarith)
  have hz_leR : ‖z‖ ≤ R := hz_le.trans (by linarith)
  have hza : z ≠ a := fun h ↦ hna (by rw [← hz, h])
  have hzca : z + c ≠ a := fun h ↦ hnac (by rw [← hz, show z = a - c by linear_combination h])
  have hdz : (R : ℂ) ^ 2 - starRingEnd ℂ a * z ≠ 0 := denom_blaschkeFactor_ne_zero hR ha hz_leR
  have hdzc : (R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c) ≠ 0 :=
    denom_blaschkeFactor_ne_zero hR ha hzc_leR
  have hlog_z : Real.log ‖blaschkeFactor R a z‖ =
      Real.log R + Real.log ‖z - a‖ - Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := by
    rw [blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.log_div (mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza)))
        (norm_ne_zero_iff.mpr hdz),
      Real.log_mul hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))]
  have hlog_zc : Real.log ‖blaschkeFactor R a (z + c)‖ =
      Real.log R + Real.log ‖z + c - a‖ -
        Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ := by
    rw [blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.log_div (mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzca)))
        (norm_ne_zero_iff.mpr hdzc),
      Real.log_mul hR.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzca))]
  have hrad₁ : |r - ‖a‖| ^ (-α) ≥ ‖z - a‖ ^ (-α) := by
    have hpos : 0 < |r - ‖a‖| := abs_pos.mpr (sub_ne_zero.mpr hna)
    have hle : |r - ‖a‖| ≤ ‖z - a‖ := by simpa [hz] using abs_norm_sub_norm_le z a
    exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  have hrad₂ : |r - ‖a - c‖| ^ (-α) ≥ ‖z - (a - c)‖ ^ (-α) := by
    have hpos : 0 < |r - ‖a - c‖| := abs_pos.mpr (sub_ne_zero.mpr hnac)
    have hle : |r - ‖a - c‖| ≤ ‖z - (a - c)‖ := by
      simpa [hz] using abs_norm_sub_norm_le z (a - c)
    exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  have hnum₁ : Real.log ‖z + c - a‖ - Real.log ‖z - a‖ ≤
      (‖c‖ ^ α / α) * |r - ‖a‖| ^ (-α) := by
    have h := log_norm_sub_le_rpow_neg hα₀ hα₁ hzca hza
    rw [add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left hrad₁
      (div_nonneg (Real.rpow_nonneg (norm_nonneg c) α) hα₀.le))
  have hnum₂ : Real.log ‖z - a‖ - Real.log ‖z + c - a‖ ≤
      (‖c‖ ^ α / α) * |r - ‖a - c‖| ^ (-α) := by
    have h := log_norm_sub_le_rpow_neg hα₀ hα₁ hza hzca
    have hsub1 : z - (z + c) = -c := by ring
    have hsub2 : z - (a - c) = z + c - a := by ring
    rw [hsub1, norm_neg] at h
    rw [hsub2] at hrad₂
    exact h.trans (mul_le_mul_of_nonneg_left hrad₂
      (div_nonneg (Real.rpow_nonneg (norm_nonneg c) α) hα₀.le))
  have hden₁ : Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ -
      Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ ≤ 3 * ‖c‖ / R := by
    rw [← Real.log_div (norm_ne_zero_iff.mpr hdz) (norm_ne_zero_iff.mpr hdzc)]
    simpa [show z - (z + c) = -c by ring, norm_neg] using
      log_norm_blaschkeDenom_ratio_le hR ha hz_le hzc_le
  have hden₂ : Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ -
      Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ≤ 3 * ‖c‖ / R := by
    rw [← Real.log_div (norm_ne_zero_iff.mpr hdzc) (norm_ne_zero_iff.mpr hdz)]
    simpa [add_sub_cancel_left] using log_norm_blaschkeDenom_ratio_le hR ha hzc_le hz_le
  have h1_nn : 0 ≤ (‖c‖ ^ α / α) * |r - ‖a‖| ^ (-α) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg c) α) hα₀.le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have h2_nn : 0 ≤ (‖c‖ ^ α / α) * |r - ‖a - c‖| ^ (-α) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg c) α) hα₀.le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  rcases le_or_gt 0 d with hd | hd
  · have hd_eq : (d : ℝ) = |(d : ℝ)| := (abs_of_nonneg (Int.cast_nonneg hd)).symm
    conv_lhs => rw [hd_eq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith
  · have hd_eq : (d : ℝ) = -|(d : ℝ)| := by
      rw [abs_of_neg (Int.cast_lt_zero.mpr hd), neg_neg]
    calc (d : ℝ) * (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖)
        = |(d : ℝ)| *
            (Real.log ‖blaschkeFactor R a z‖ - Real.log ‖blaschkeFactor R a (z + c)‖) := by
          conv_lhs => rw [hd_eq]
          ring
      _ ≤ |(d : ℝ)| *
            (3 * ‖c‖ / R +
              (‖c‖ ^ α / α) * (|r - ‖a‖| ^ (-α) + |r - ‖a - c‖| ^ (-α))) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          linarith

end AuxiliaryBounds

/-! ### Section 2: Fractional Potential Integrals and Dyadic Markov Estimates -/

section FractionalPotential

private lemma intervalIntegrable_abs_rpow_neg_of_le {α a b : ℝ} (hα : α < 1) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-α)) volume a b := by
  have hint : -1 < -α := by linarith
  by_cases ha : 0 ≤ a
  · refine (intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b) hint).congr_ae ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [abs_of_nonneg (ha.trans hy.1.le)]
  · by_cases hb : b ≤ 0
    · have hnonneg : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-α)) volume (-b) (-a) := by
        refine (intervalIntegral.intervalIntegrable_rpow' (a := -b) (b := -a) hint).congr_ae ?_
        rw [uIoc_of_le (neg_le_neg hab)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [abs_of_nonneg ((neg_nonneg.mpr hb).trans hy.1.le)]
      rw [IntervalIntegrable.iff_comp_neg]
      simpa [abs_neg] using hnonneg.symm
    · push Not at ha hb
      have h1 : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-α)) volume a 0 := by
        have hnonneg : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-α)) volume 0 (-a) := by
          refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := -a) hint).congr_ae ?_
          rw [uIoc_of_le (neg_nonneg.mpr ha.le)]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          rw [abs_of_nonneg hy.1.le]
        rw [IntervalIntegrable.iff_comp_neg]
        simpa [abs_neg] using hnonneg.symm
      have h2 : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-α)) volume 0 b := by
        refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) hint).congr_ae ?_
        rw [uIoc_of_le hb.le]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [abs_of_nonneg hy.1.le]
      exact h1.trans h2

private lemma intervalIntegrable_abs_sub_rpow_neg {α : ℝ} (hα : α < 1) {a b : ℝ} (hab : a ≤ b)
    (u : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |t - u| ^ (-α)) volume a b := by
  simpa using (intervalIntegrable_abs_rpow_neg_of_le hα (a := a - u) (b := b - u)
    (sub_le_sub_right hab u)).comp_sub_right u

private lemma intervalIntegral_abs_rpow_neg_nonneg_le {α a b : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ y in a..b, |y| ^ (-α) ≤ (b - a) ^ (1 - α) / (1 - α) := by
  have hp_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hp_le1 : 1 - α ≤ 1 := by linarith
  have hcongr : ∫ y in a..b, |y| ^ (-α) = ∫ y in a..b, y ^ (-α) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hab] at hy
    rw [abs_of_nonneg (ha.trans hy.1)]
  rw [hcongr, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -α)),
    show -α + 1 = 1 - α by ring]
  have hsub : b ^ (1 - α) - a ^ (1 - α) ≤ (b - a) ^ (1 - α) := by
    have hr := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hp_pos.le hp_le1
    rw [add_sub_cancel] at hr
    linarith
  exact div_le_div_of_nonneg_right hsub hp_pos.le

private lemma intervalIntegral_abs_sub_rpow_neg_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ∫ t in a..b, |t - u| ^ (-α) ≤ 2 * (b - a) ^ (1 - α) / (1 - α) := by
  set a' := a - u
  set b' := b - u
  have ha'b' : a' ≤ b' := sub_le_sub_right hab u
  have hdiff : b' - a' = b - a := by dsimp [a', b']; ring
  have hp_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hcomp : ∫ t in a..b, |t - u| ^ (-α) = ∫ y in a'..b', |y| ^ (-α) := by
    simpa [a', b'] using intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ |y| ^ (-α)) u
  rw [hcomp]
  have hrhs_nn : 0 ≤ (b - a) ^ (1 - α) / (1 - α) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hp_pos.le
  have h2_eq : 2 * (b - a) ^ (1 - α) / (1 - α) = 2 * ((b - a) ^ (1 - α) / (1 - α)) := by ring
  by_cases ha' : 0 ≤ a'
  · have h1 := intervalIntegral_abs_rpow_neg_nonneg_le hα₀ hα₁ ha' ha'b'
    rw [hdiff] at h1
    linarith [h1, h2_eq, hrhs_nn]
  · by_cases hb' : b' ≤ 0
    · have hneg : ∫ y in a'..b', |y| ^ (-α) = ∫ y in (-b')..(-a'), |y| ^ (-α) := by
        simpa [abs_neg] using
          intervalIntegral.integral_comp_neg (fun y : ℝ ↦ |y| ^ (-α)) (a := a') (b := b')
      rw [hneg]
      have h1 := intervalIntegral_abs_rpow_neg_nonneg_le hα₀ hα₁ (neg_nonneg.mpr hb')
        (neg_le_neg ha'b')
      rw [show -a' - -b' = b - a by rw [← hdiff]; ring] at h1
      linarith [h1, h2_eq, hrhs_nn]
    · push Not at ha' hb'
      have hsplit :
          ∫ y in a'..b', |y| ^ (-α) =
            (∫ y in a'..0, |y| ^ (-α)) + ∫ y in 0..b', |y| ^ (-α) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_abs_rpow_neg_of_le hα₁ ha'.le)
          (intervalIntegrable_abs_rpow_neg_of_le hα₁ hb'.le)).symm
      have hleft : ∫ y in a'..0, |y| ^ (-α) ≤ (b - a) ^ (1 - α) / (1 - α) := by
        have hneg : ∫ y in a'..0, |y| ^ (-α) = ∫ y in 0..(-a'), |y| ^ (-α) := by
          simpa [abs_neg] using
            intervalIntegral.integral_comp_neg (fun y : ℝ ↦ |y| ^ (-α)) (a := a') (b := 0)
        rw [hneg]
        have h1 := intervalIntegral_abs_rpow_neg_nonneg_le hα₀ hα₁ le_rfl (neg_nonneg.mpr ha'.le)
        rw [sub_zero] at h1
        have h2 : (-a') ^ (1 - α) ≤ (b - a) ^ (1 - α) :=
          Real.rpow_le_rpow (neg_nonneg.mpr ha'.le) (by linarith) hp_pos.le
        exact h1.trans (div_le_div_of_nonneg_right h2 hp_pos.le)
      have hright : ∫ y in 0..b', |y| ^ (-α) ≤ (b - a) ^ (1 - α) / (1 - α) := by
        have h1 := intervalIntegral_abs_rpow_neg_nonneg_le hα₀ hα₁ le_rfl hb'.le
        rw [sub_zero] at h1
        have h2 : b' ^ (1 - α) ≤ (b - a) ^ (1 - α) :=
          Real.rpow_le_rpow hb'.le (by linarith) hp_pos.le
        exact h1.trans (div_le_div_of_nonneg_right h2 hp_pos.le)
      linarith [hsplit, hleft, hright, h2_eq]

private lemma dyadic_shell_markov_measure_le {S_m : Finset ℂ} {w : ℂ → ℝ}
    (hw : ∀ a ∈ S_m, 0 ≤ w a) {c : ℂ} {α a b threshold : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (ha : 1 ≤ a) (hab : a ≤ b) (hthr : 0 < threshold) :
    radialLogMeasure
        {t ∈ Set.Icc a b |
          threshold ≤ ∑ u ∈ S_m, w u * (|t - ‖u‖| ^ (-α) + |t - ‖u - c‖| ^ (-α))} ≤
      ENNReal.ofReal
        ((a⁻¹ * ((∑ u ∈ S_m, w u) * (4 * (b - a) ^ (1 - α) / (1 - α)))) / threshold) := by
  let g_m : ℝ → ℝ := fun t ↦ ∑ u ∈ S_m, w u * (|t - ‖u‖| ^ (-α) + |t - ‖u - c‖| ^ (-α))
  have hg_nn : ∀ t ∈ Set.Icc a b, 0 ≤ g_m t := fun t _ ↦
    Finset.sum_nonneg fun u hu ↦ mul_nonneg (hw u hu)
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hg_meas : AEMeasurable g_m (volume.restrict (Set.Icc a b)) := by
    have hm : Measurable g_m := by
      refine Finset.measurable_sum S_m fun u _ ↦ Measurable.const_mul ?_ (w u)
      exact ((continuous_id.sub continuous_const).abs.measurable.pow_const _).add
        ((continuous_id.sub continuous_const).abs.measurable.pow_const _)
    exact hm.aemeasurable
  have hint_term : ∀ u ∈ S_m,
      IntervalIntegrable (fun t : ℝ ↦ w u * (|t - ‖u‖| ^ (-α) + |t - ‖u - c‖| ^ (-α)))
        volume a b := fun u _ ↦
    ((intervalIntegrable_abs_sub_rpow_neg hα₁ hab ‖u‖).add
      (intervalIntegrable_abs_sub_rpow_neg hα₁ hab ‖u - c‖)).const_mul (w u)
  have hint_gm : IntervalIntegrable g_m volume a b := by
    have heq : g_m =
        ∑ u ∈ S_m, fun t : ℝ ↦ w u * (|t - ‖u‖| ^ (-α) + |t - ‖u - c‖| ^ (-α)) := by
      ext t; simp [g_m, Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum S_m hint_term
  have hg_int : IntegrableOn g_m (Set.Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint_gm
  have hmarkov := radialLogMeasure_markov_Icc ha hab hthr hg_nn hg_meas hg_int
  have hdiv_int_on : IntegrableOn (fun t ↦ g_m t / t) (Set.Icc a b) := by
    have hinv_meas : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹) (volume.restrict (Set.Icc a b)) :=
      (continuousOn_inv₀.mono (show Set.Icc a b ⊆ {(0 : ℝ)}ᶜ from fun t ht ↦
        (lt_of_lt_of_le zero_lt_one (ha.trans ht.1)).ne')).aestronglyMeasurable
        measurableSet_Icc
    have hinv_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖t⁻¹‖ ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht1 : 1 ≤ t := ha.trans ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ht1))]
      exact inv_le_one_of_one_le₀ ht1
    simpa only [IntegrableOn, div_eq_inv_mul] using hg_int.bdd_mul hinv_meas hinv_bdd
  have hint_div : IntervalIntegrable (fun t ↦ g_m t / t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdiv_int_on
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hint_le : ∫ t in a..b, g_m t / t ≤
      a⁻¹ * ((∑ u ∈ S_m, w u) * (4 * (b - a) ^ (1 - α) / (1 - α))) := by
    have hmono : ∫ t in a..b, g_m t / t ≤ ∫ t in a..b, a⁻¹ * g_m t := by
      refine intervalIntegral.integral_mono_on hab hint_div (hint_gm.const_mul a⁻¹) fun t ht ↦ ?_
      rw [div_eq_mul_inv, mul_comm (g_m t) t⁻¹]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ha_pos ht.1) (hg_nn t ht)
    have hgm_int_le : ∫ t in a..b, g_m t ≤
        (∑ u ∈ S_m, w u) * (4 * (b - a) ^ (1 - α) / (1 - α)) := by
      have heq : ∫ t in a..b, g_m t =
          ∑ u ∈ S_m, ∫ t in a..b, w u * (|t - ‖u‖| ^ (-α) + |t - ‖u - c‖| ^ (-α)) :=
        intervalIntegral.integral_finsetSum hint_term
      rw [heq, Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (intervalIntegrable_abs_sub_rpow_neg hα₁ hab ‖u‖)
          (intervalIntegrable_abs_sub_rpow_neg hα₁ hab ‖u - c‖)]
      have h1 := intervalIntegral_abs_sub_rpow_neg_le hα₀ hα₁ hab ‖u‖
      have h2 := intervalIntegral_abs_sub_rpow_neg_le hα₀ hα₁ hab ‖u - c‖
      have h4_eq : 4 * (b - a) ^ (1 - α) / (1 - α) =
          2 * (2 * (b - a) ^ (1 - α) / (1 - α)) := by ring
      exact mul_le_mul_of_nonneg_left (by linarith [h1, h2, h4_eq]) (hw u hu)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hgm_int_le (inv_nonneg.mpr ha_pos.le))
  refine hmarkov.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hint_le hthr.le

end FractionalPotential

/-! ### Section 3: Main Pointwise Shift-Quotient Theorems -/

section MainTheorems

private lemma log_shift_div_le_dyadic {g : ℂ → ℂ} (hg : Meromorphic g)
    (hntop : ∀ u : ℂ, meromorphicOrderAt g u ≠ ⊤) {R α : ℝ} {c z : ℂ} {m : ℕ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hm2 : 2 ≤ m) (hc4 : 4 * ‖c‖ + 1 ≤ (2 : ℝ) ^ m)
    (hR_gt : 3 * (2 : ℝ) ^ (m + 1) < R)
    (hsph : ∀ ζ ∈ sphere (0 : ℂ) R, divisor g Set.univ ζ = 0)
    (hz_low : (2 : ℝ) ^ m ≤ ‖z‖) (hz_up : ‖z‖ ≤ (2 : ℝ) ^ (m + 1))
    (hz_an : AnalyticAt ℂ g z ∧ g z ≠ 0) (hzc_an : AnalyticAt ℂ g (z + c) ∧ g (z + c) ≠ 0)
    (hna : ∀ a ∈ (divisor g (closedBall 0 R) |>.finiteSupport
      (isCompact_closedBall 0 R)).toFinset, ‖z‖ ≠ ‖a‖)
    (hnac : ∀ a ∈ (divisor g (closedBall 0 R) |>.finiteSupport
      (isCompact_closedBall 0 R)).toFinset, ‖z‖ ≠ ‖a - c‖)
    {M_bound : ℝ}
    (hM_bound :
      (2 * characteristic g ⊤ R +
          max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| ≤ M_bound) ∧
      (∑ a ∈ (divisor g (closedBall 0 R) |>.finiteSupport
        (isCompact_closedBall 0 R)).toFinset,
          |(divisor g (closedBall 0 R) a : ℝ)|) ≤ 2 * M_bound) :
    Real.log ‖g (z + c) / g z‖ ≤
      (3 * ‖c‖ / (2 : ℝ) ^ m) * M_bound +
        (‖c‖ ^ α / α) * ∑ a ∈ (divisor g (closedBall 0 R) |>.finiteSupport
            (isCompact_closedBall 0 R)).toFinset,
          |(divisor g (closedBall 0 R) a : ℝ)| *
            (|‖z‖ - ‖a‖| ^ (-α) + |‖z‖ - ‖a - c‖| ^ (-α)) := by
  have hm_pow : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
    have hpow : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
    exact_mod_cast hpow
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hr_pos : 0 < ‖z‖ := h2m_pos.trans_le hz_low
  have hcr : ‖c‖ < ‖z‖ := by linarith
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hz_half : ‖z‖ ≤ R / 2 := by
    have : (2 : ℝ) ^ (m + 1) ≤ R / 3 := by linarith
    linarith
  have hzc_half : ‖z + c‖ ≤ R / 2 := by
    have hnorm_c : ‖c‖ ≤ (2 : ℝ) ^ m / 4 := by linarith
    have hpow_succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    have htri : ‖z + c‖ ≤ ‖z‖ + ‖c‖ := norm_add_le z c
    linarith
  let D_m := divisor g (closedBall (0 : ℂ) R)
  have hD_fin : D_m.support.Finite := D_m.finiteSupport (isCompact_closedBall 0 R)
  let S_m := hD_fin.toFinset
  have hD_eq : ∀ u ∈ closedBall (0 : ℂ) R, D_m u = divisor g Set.univ u := fun u hu ↦ by
    rw [divisor_apply hg.meromorphicOn hu, divisor_apply hg.meromorphicOn (mem_univ u)]
  have hsph_cb : ∀ ζ ∈ sphere (0 : ℂ) R, D_m ζ = 0 := fun ζ hζ ↦ by
    rw [hD_eq ζ (sphere_subset_closedBall hζ), hsph ζ hζ]
  have hS_ball : ∀ a ∈ S_m, ‖a‖ < R := fun a ha ↦ by
    have ha_supp : a ∈ D_m.support := hD_fin.mem_toFinset.mp ha
    have ha_le : ‖a‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using D_m.supportWithinDomain ha_supp
    refine ha_le.lt_of_ne fun heq ↦ ha_supp (hsph_cb a ?_)
    simpa [mem_sphere, dist_zero_right] using heq
  have hz_ball : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have hzc_ball : z + c ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have hpj_z := poisson_jensen_formula hR_pos hg.meromorphicOn (fun u _ ↦ hntop u)
    hsph_cb hz_ball hz_an.1 hz_an.2
  have hpj_zc := poisson_jensen_formula hR_pos hg.meromorphicOn (fun u _ ↦ hntop u)
    hsph_cb hzc_ball hzc_an.1 hzc_an.2
  have hfinsum_eq : ∀ w : ℂ,
      (∑ᶠ a ∈ ball (0 : ℂ) R, (D_m a : ℝ) * Real.log ‖blaschkeFactor R a w‖) =
        ∑ a ∈ S_m, (D_m a : ℝ) * Real.log ‖blaschkeFactor R a w‖ := fun w ↦ by
    refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
      (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
    simp only [mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
    exact hD_fin.mem_toFinset.mpr ha.2.1
  rw [hfinsum_eq z] at hpj_z
  rw [hfinsum_eq (z + c)] at hpj_zc
  have hdiff : Real.log ‖g (z + c) / g z‖ =
      (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R (z + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R z) +
      ∑ a ∈ S_m, (D_m a : ℝ) *
        (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) := by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hzc_an.2) (norm_ne_zero_iff.mpr hz_an.2)]
    have hsum : ∑ a ∈ S_m, (D_m a : ℝ) * Real.log ‖blaschkeFactor R a (z + c)‖ -
        ∑ a ∈ S_m, (D_m a : ℝ) * Real.log ‖blaschkeFactor R a z‖ =
        ∑ a ∈ S_m, (D_m a : ℝ) *
          (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hP_bd := abs_planarPoissonIntegral_log_norm_sub_le hg hR1 hz_half hzc_half
  have hP_coeff : 8 * ‖c‖ / R ≤ 2 * ‖c‖ / (2 : ℝ) ^ m := by
    have h6m : 6 * (2 : ℝ) ^ m < R := by
      calc 6 * (2 : ℝ) ^ m = 3 * (2 : ℝ) ^ (m + 1) := by ring
        _ < R := hR_gt
    calc 8 * ‖c‖ / R ≤ 8 * ‖c‖ / (6 * (2 : ℝ) ^ m) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h6m.le
      _ ≤ 12 * ‖c‖ / (6 * (2 : ℝ) ^ m) :=
          div_le_div_of_nonneg_right (by linarith [norm_nonneg c]) (by positivity)
      _ = 2 * ‖c‖ / (2 : ℝ) ^ m := by ring
  have hP_le :
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R (z + c) -
          TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R z ≤
        (2 * ‖c‖ / (2 : ℝ) ^ m) * M_bound := by
    refine (le_abs_self _).trans (hP_bd.trans ?_)
    exact mul_le_mul hP_coeff hM_bound.1 (by
      have hT0 : 0 ≤ characteristic g ⊤ R := characteristic_nonneg hR1
      have hK0 : 0 ≤ max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖| :=
        le_max_of_le_left (abs_nonneg _)
      linarith) (by positivity)
  have hB_le :
      ∑ a ∈ S_m, (D_m a : ℝ) *
          (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) ≤
        ∑ a ∈ S_m, |(D_m a : ℝ)| *
          (3 * ‖c‖ / R + (‖c‖ ^ α / α) * (|‖z‖ - ‖a‖| ^ (-α) + |‖z‖ - ‖a - c‖| ^ (-α))) :=
    Finset.sum_le_sum fun a ha ↦ divisor_mul_blaschke_diff_le_radial (D_m a) hr_pos hcr
      (by linarith) (hS_ball a ha) hα₀ hα₁.le rfl (hna a ha) (hnac a ha)
  have hB_split :
      (∑ a ∈ S_m, |(D_m a : ℝ)| *
          (3 * ‖c‖ / R + (‖c‖ ^ α / α) * (|‖z‖ - ‖a‖| ^ (-α) + |‖z‖ - ‖a - c‖| ^ (-α)))) =
        (3 * ‖c‖ / R) * (∑ a ∈ S_m, |(D_m a : ℝ)|) +
          (‖c‖ ^ α / α) * ∑ a ∈ S_m, |(D_m a : ℝ)| *
            (|‖z‖ - ‖a‖| ^ (-α) + |‖z‖ - ‖a - c‖| ^ (-α)) := by
    symm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hW_bd : (3 * ‖c‖ / R) * (∑ a ∈ S_m, |(D_m a : ℝ)|) ≤
      (‖c‖ / (2 : ℝ) ^ m) * M_bound := by
    have h3R : 3 * ‖c‖ / R ≤ ‖c‖ / (2 * (2 : ℝ) ^ m) := by
      have h6m : 6 * (2 : ℝ) ^ m < R := by
        calc 6 * (2 : ℝ) ^ m = 3 * (2 : ℝ) ^ (m + 1) := by ring
          _ < R := hR_gt
      calc 3 * ‖c‖ / R ≤ 3 * ‖c‖ / (6 * (2 : ℝ) ^ m) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h6m.le
        _ = ‖c‖ / (2 * (2 : ℝ) ^ m) := by ring
    calc (3 * ‖c‖ / R) * (∑ a ∈ S_m, |(D_m a : ℝ)|)
        ≤ (‖c‖ / (2 * (2 : ℝ) ^ m)) * (2 * M_bound) :=
          mul_le_mul h3R hM_bound.2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      _ = (‖c‖ / (2 : ℝ) ^ m) * M_bound := by ring
  have hPW : (2 * ‖c‖ / (2 : ℝ) ^ m) * M_bound + (‖c‖ / (2 : ℝ) ^ m) * M_bound =
      (3 * ‖c‖ / (2 : ℝ) ^ m) * M_bound := by ring
  linarith [hdiff, hP_le, hB_le, hB_split, hW_bd, hPW]

/-- **One-sided pointwise shift-quotient modulus bound at order `(1, 1)`**:
for any meromorphic function `g : ℂ → ℂ` with `¬ g =ᶠ[codiscrete ℂ] 0` and `pqOrder 1 1 g < ⊤`,
any shift `c : ℂ`, and any `ε > 0`, there exists an exceptional radial set `S ⊆ (1, ∞)` of
finite radial logarithmic measure (`MeasureTheory.HasFiniteRadialLogMeasure S`) such that for all
`z : ℂ` with `1 < ‖z‖` and `‖z‖ ∉ S`,
`‖g (z + c) / g z‖ ≤ Real.exp (‖z‖ ^ ((pqOrder 1 1 g).toReal - 1 + ε))`. -/
theorem exists_hasFiniteRadialLogMeasure_shift_div_le_exp_rpow
    {g : ℂ → ℂ} (hg : Meromorphic g) (hg0 : ¬ g =ᶠ[codiscrete ℂ] 0)
    (hfin : pqOrder 1 1 g < ⊤) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      MeasureTheory.HasFiniteRadialLogMeasure S ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ S →
        ‖g (z + c) / g z‖ ≤ Real.exp (‖z‖ ^ ((pqOrder 1 1 g).toReal - 1 + ε)) := by
  classical
  have hntop : ∀ u : ℂ, meromorphicOrderAt g u ≠ ⊤ := fun u hu ↦
    hg0 (hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨u, hu⟩)
  set ρ : ℝ := (pqOrder 1 1 g).toReal
  have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ₀ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  set α : ℝ := 1 - δ
  have hα₀ : 0 < α := by dsimp [α]; linarith
  have hα₁ : α < 1 := by dsimp [α]; linarith
  set σ : ℝ := ρ + δ / 2
  have hσ_pos : 0 < σ := by positivity
  have hpq_lt : pqOrder 1 1 g < ENNReal.ofReal σ := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hσ_pos).mpr (by dsimp [ρ, σ]; linarith)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (eventually_characteristic_le_iteratedExp_rpow_of_pqOrder_lt le_rfl le_rfl hpq_lt)
  set K : ℝ := max 1 K₁
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_char : ∀ r : ℝ, K ≤ r → characteristic g ⊤ r ≤ r ^ σ := fun r hr ↦ by
    simpa [Real.iteratedExp_zero, Real.iteratedLog_zero] using
      hK₁ r ((le_max_right 1 K₁).trans hr)
  set C_g : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  have hC_g_nn : 0 ≤ C_g := le_max_of_le_left (abs_nonneg _)
  set B₁ : ℝ := 2 * 16 ^ σ + C_g
  have hB₁_nn : 0 ≤ B₁ := by positivity
  set C_tot : ℝ := 3 * ‖c‖ * B₁ + ‖c‖ ^ α / α
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  set e : ℝ := ρ - 1 + 2 * δ
  set C_tot' : ℝ := C_tot * 2 ^ |e|
  have hC_tot'_nn : 0 ≤ C_tot' := mul_nonneg hC_tot_nn (Real.rpow_nonneg (by norm_num) _)
  have hgap_pos : 0 < ε - 2 * δ := by linarith
  have hlim_neg : Tendsto (fun r : ℝ ↦ C_tot' * r ^ (-(ε - 2 * δ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hgap_pos).const_mul C_tot'
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hlim_neg.eventually (Iic_mem_nhds zero_lt_one))
  let m₀ : ℕ := max 2 (max (Nat.ceil (max K (4 * ‖c‖ + 1))) (Nat.ceil K₂))
  have hm₀_ge2 : 2 ≤ m₀ := le_max_left _ _
  have hm₀_K : max K (4 * ‖c‖ + 1) ≤ (2 : ℝ) ^ m₀ := by
    have h1 : Nat.ceil (max K (4 * ‖c‖ + 1)) ≤ m₀ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : (m₀ : ℝ) ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := m₀)).le
    exact (Nat.le_ceil _).trans ((by exact_mod_cast h1 : _ ≤ (m₀ : ℝ)).trans h2)
  have hm₀_K₂ : K₂ ≤ (2 : ℝ) ^ m₀ := by
    have h1 : Nat.ceil K₂ ≤ m₀ := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (m₀ : ℝ) ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := m₀)).le
    exact (Nat.le_ceil _).trans ((by exact_mod_cast h1 : _ ≤ (m₀ : ℝ)).trans h2)
  let pickR : ℕ → ℝ := fun m ↦
    (exists_radius_no_divisor_on_sphere hg
      (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ (m + 1))
      (by
        have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
        linarith : 3 * (2 : ℝ) ^ (m + 1) < 4 * (2 : ℝ) ^ (m + 1))).choose
  have hpickR_spec : ∀ m : ℕ,
      pickR m ∈ Set.Ioo (3 * (2 : ℝ) ^ (m + 1)) (4 * (2 : ℝ) ^ (m + 1)) ∧
      ∀ ζ ∈ sphere (0 : ℂ) (pickR m), divisor g Set.univ ζ = 0 :=
    fun m ↦ (exists_radius_no_divisor_on_sphere hg
      (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ (m + 1))
      (by
        have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
        linarith : 3 * (2 : ℝ) ^ (m + 1) < 4 * (2 : ℝ) ^ (m + 1))).choose_spec
  let E_shell : ℕ → Set ℝ := fun m ↦
    if m₀ ≤ m then
      let R_m := pickR m
      let D_m := divisor g (closedBall (0 : ℂ) R_m)
      let S_m := (D_m.finiteSupport (isCompact_closedBall (0 : ℂ) R_m)).toFinset
      {t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) |
        ((2 : ℝ) ^ m) ^ e ≤
          ∑ a ∈ S_m, |(D_m a : ℝ)| * (|t - ‖a‖| ^ (-α) + |t - ‖a - c‖| ^ (-α))}
    else ∅
  have hg_shift : Meromorphic (fun w ↦ g (w + c)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hg
  have hg_shift0 : ¬ (fun w ↦ g (w + c)) =ᶠ[codiscrete ℂ] 0 :=
    not_eventuallyEq_codiscrete_zero_shift hg0 c
  let S_bad₁ : Set ℝ := (fun w : ℂ ↦ ‖w‖) '' {w : ℂ | ¬ (AnalyticAt ℂ g w ∧ g w ≠ 0)}
  let S_bad₂ : Set ℝ :=
    (fun w : ℂ ↦ ‖w‖) '' {w : ℂ | ¬ (AnalyticAt ℂ g (w + c) ∧ g (w + c) ≠ 0)}
  let S : Set ℝ :=
    (Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀) ∪ S_bad₁ ∪ S_bad₂ ∪ ⋃ m : ℕ, E_shell m) ∩ Set.Ioi (1 : ℝ)
  have hm_char_bd : ∀ m : ℕ, m₀ ≤ m →
      (2 * characteristic g ⊤ (pickR m) + C_g ≤ B₁ * ((2 : ℝ) ^ m) ^ σ) ∧
      (∑ a ∈ (divisor g (closedBall 0 (pickR m)) |>.finiteSupport
          (isCompact_closedBall 0 (pickR m))).toFinset,
          |(divisor g (closedBall 0 (pickR m)) a : ℝ)|) ≤
        2 * (B₁ * ((2 : ℝ) ^ m) ^ σ) := by
    intro m hm
    have hpow_le : (2 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm
    have h2m_K : K ≤ (2 : ℝ) ^ m := (le_max_left K _).trans (hm₀_K.trans hpow_le)
    have h2m1 : 1 ≤ (2 : ℝ) ^ m := hK1.trans h2m_K
    have hR_Ioo := (hpickR_spec m).1
    have hR_gt : 3 * (2 : ℝ) ^ (m + 1) < pickR m := hR_Ioo.1
    have hR_lt : pickR m < 4 * (2 : ℝ) ^ (m + 1) := hR_Ioo.2
    have hpow_succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    have hR1 : 1 ≤ pickR m := by linarith
    have hR_pos : 0 < pickR m := zero_lt_one.trans_le hR1
    have h2R_K : K ≤ 2 * pickR m := by linarith
    have h2R_le16 : 2 * pickR m ≤ 16 * (2 : ℝ) ^ m := by
      have : 2 * pickR m < 8 * (2 : ℝ) ^ (m + 1) := by linarith
      linarith [show (8 : ℝ) * (2 : ℝ) ^ (m + 1) = 16 * (2 : ℝ) ^ m by ring]
    have hT_mono : characteristic g ⊤ (pickR m) ≤ characteristic g ⊤ (2 * pickR m) :=
      characteristic_monotoneOn hg hR_pos (mem_Ioi.mpr (by linarith)) (by linarith)
    have hT2R : characteristic g ⊤ (2 * pickR m) ≤ 16 ^ σ * ((2 : ℝ) ^ m) ^ σ := by
      calc characteristic g ⊤ (2 * pickR m) ≤ (2 * pickR m) ^ σ := hK_char _ h2R_K
        _ ≤ (16 * (2 : ℝ) ^ m) ^ σ := Real.rpow_le_rpow (by positivity) h2R_le16 hσ_pos.le
        _ = 16 ^ σ * ((2 : ℝ) ^ m) ^ σ := Real.mul_rpow (by norm_num) (by positivity)
    have hpow_ge1 : 1 ≤ ((2 : ℝ) ^ m) ^ σ := Real.one_le_rpow h2m1 hσ_pos.le
    have h2T : 2 * characteristic g ⊤ (2 * pickR m) + C_g ≤ B₁ * ((2 : ℝ) ^ m) ^ σ := by
      dsimp [B₁]
      nlinarith
    have hD_fin := (divisor g (closedBall (0 : ℂ) (pickR m))).finiteSupport
      (isCompact_closedBall 0 (pickR m))
    have hW := (sum_abs_divisor_closedBall_le_characteristic hg hR1
      (by linarith : pickR m < 2 * pickR m) hD_fin).2
    have hfrac : 2 * pickR m / (2 * pickR m - pickR m) = 2 := by
      rw [show 2 * pickR m - pickR m = pickR m by ring, mul_div_cancel_right₀ _ hR_pos.ne']
    rw [hfrac] at hW
    exact ⟨by linarith, hW.trans (mul_le_mul_of_nonneg_left h2T zero_le_two)⟩
  have hE_meas_le : ∀ m : ℕ,
      radialLogMeasure (E_shell m) ≤
        ENNReal.ofReal ((8 * B₁ / δ) * ((2 : ℝ) ^ (-(δ / 2))) ^ m) := fun m ↦ by
    dsimp [E_shell]
    split_ifs with hm
    · have hm_pow : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
        have hpow : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (hm₀_ge2.trans hm)
        exact_mod_cast hpow
      have h2m1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by linarith
      have hhab : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        have : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
        linarith
      have hthr : 0 < ((2 : ℝ) ^ m) ^ e := Real.rpow_pos_of_pos (by positivity) _
      have hmk := dyadic_shell_markov_measure_le (fun _ _ ↦ abs_nonneg _)
        hα₀ hα₁ h2m1 hhab hthr (c := c)
        (S_m := (divisor g (closedBall (0 : ℂ) (pickR m)) |>.finiteSupport
          (isCompact_closedBall 0 (pickR m))).toFinset)
        (w := fun a ↦ |(divisor g (closedBall (0 : ℂ) (pickR m)) a : ℝ)|)
      refine hmk.trans (ENNReal.ofReal_le_ofReal ?_)
      have hW_bd := (hm_char_bd m hm).2
      have hdiff_pow : (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m = (2 : ℝ) ^ m := by ring
      have h1α : 1 - α = δ := by dsimp [α]; ring
      rw [hdiff_pow, h1α]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hexp1 : ((2 : ℝ) ^ m) ^ σ * ((2 : ℝ) ^ m) ^ δ / ((2 : ℝ) ^ m) ^ e *
          ((2 : ℝ) ^ m)⁻¹ = ((2 : ℝ) ^ m) ^ (-(δ / 2)) := by
        rw [← Real.rpow_add h2m_pos, ← Real.rpow_sub h2m_pos, ← Real.rpow_neg_one,
          ← Real.rpow_add h2m_pos]
        congr 1
        dsimp [σ, e]
        ring
      have hgeom : ((2 : ℝ) ^ m) ^ (-(δ / 2)) = ((2 : ℝ) ^ (-(δ / 2))) ^ m := by
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(δ / 2))) m, ← Real.rpow_mul zero_le_two, mul_comm]
      calc (((2 : ℝ) ^ m)⁻¹ * ((∑ a ∈ _, _) * (4 * ((2 : ℝ) ^ m) ^ δ / δ))) /
            ((2 : ℝ) ^ m) ^ e
          ≤ (((2 : ℝ) ^ m)⁻¹ * ((2 * (B₁ * ((2 : ℝ) ^ m) ^ σ)) *
              (4 * ((2 : ℝ) ^ m) ^ δ / δ))) / ((2 : ℝ) ^ m) ^ e := by
            gcongr
        _ = (8 * B₁ / δ) *
              (((2 : ℝ) ^ m) ^ σ * ((2 : ℝ) ^ m) ^ δ / ((2 : ℝ) ^ m) ^ e * ((2 : ℝ) ^ m)⁻¹) := by
            ring
        _ = (8 * B₁ / δ) * ((2 : ℝ) ^ (-(δ / 2))) ^ m := by rw [hexp1, hgeom]
    · simp only [measure_empty, zero_le]
  have hsummable : Summable (fun m : ℕ ↦ (8 * B₁ / δ) * ((2 : ℝ) ^ (-(δ / 2))) ^ m) := by
    have hlt1 : (2 : ℝ) ^ (-(δ / 2)) < 1 := by
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (half_pos hδ₀))
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hlt1).mul_left _
  have hE_fin : HasFiniteRadialLogMeasure (⋃ m : ℕ, E_shell m) :=
    HasFiniteRadialLogMeasure.iUnion_of_summable hsummable hE_meas_le
  have hS_bad₁_cnt : S_bad₁.Countable := (countable_not_analytic_or_zero hg hg0).image _
  have hS_bad₂_cnt : S_bad₂.Countable := by
    have hcnt : {w : ℂ | ¬ (AnalyticAt ℂ (fun u ↦ g (u + c)) w ∧
        (fun u ↦ g (u + c)) w ≠ 0)}.Countable :=
      countable_not_analytic_or_zero hg_shift hg_shift0
    refine (hcnt.image (fun w : ℂ ↦ ‖w‖)).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w, fun ⟨han, hne⟩ ↦ hw ⟨?_, hne⟩, rfl⟩
    simpa [sub_add_cancel] using han.comp_sub c
  have hS_fin : HasFiniteRadialLogMeasure S := by
    refine HasFiniteRadialLogMeasure.mono ?_ Set.inter_subset_left
    exact ((((hasFiniteRadialLogMeasure_Icc 1 ((2 : ℝ) ^ m₀)).mono
      Set.Ioc_subset_Icc_self).union (hasFiniteRadialLogMeasure_countable hS_bad₁_cnt)).union
      (hasFiniteRadialLogMeasure_countable hS_bad₂_cnt)).union hE_fin
  refine ⟨S, Set.inter_subset_right, hS_fin, fun z hz1 hzS ↦ ?_⟩
  have hz_not_union :
      ‖z‖ ∉ Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀) ∪ S_bad₁ ∪ S_bad₂ ∪ ⋃ m : ℕ, E_shell m :=
    fun h ↦ hzS ⟨h, hz1⟩
  have hm₀_lt_z : (2 : ℝ) ^ m₀ < ‖z‖ := by
    by_contra! hle
    exact hz_not_union (Or.inl (Or.inl (Or.inl ⟨hz1, hle⟩)))
  have hz_not_bad₁ : ‖z‖ ∉ S_bad₁ := fun h ↦ hz_not_union (Or.inl (Or.inl (Or.inr h)))
  have hz_not_bad₂ : ‖z‖ ∉ S_bad₂ := fun h ↦ hz_not_union (Or.inl (Or.inr h))
  have hz_an : AnalyticAt ℂ g z ∧ g z ≠ 0 := by
    by_contra hbad
    exact hz_not_bad₁ ⟨z, hbad, rfl⟩
  have hzc_an : AnalyticAt ℂ g (z + c) ∧ g (z + c) ≠ 0 := by
    by_contra hbad
    exact hz_not_bad₂ ⟨z, hbad, rfl⟩
  let n : ℕ := Nat.floor ‖z‖
  have hn_pos : n ≠ 0 := by
    have : 1 ≤ n := Nat.floor_pos.mpr hz1.le
    omega
  let m : ℕ := Nat.log 2 n
  have hz_low : (2 : ℝ) ^ m ≤ ‖z‖ := by
    have h1 : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn_pos
    exact h1.trans (Nat.floor_le (norm_nonneg z))
  have hz_up : ‖z‖ ≤ (2 : ℝ) ^ (m + 1) := by
    have h1 : n + 1 ≤ 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast h1
    exact (Nat.lt_floor_add_one ‖z‖).le.trans h2
  have hm_ge_m₀ : m₀ ≤ m := by
    by_contra! hlt
    have hm1 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ m₀ := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlt
    linarith
  have hm2 : 2 ≤ m := hm₀_ge2.trans hm_ge_m₀
  have hpow_le : (2 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm_ge_m₀
  have hc4 : 4 * ‖c‖ + 1 ≤ (2 : ℝ) ^ m := (le_max_right K _).trans (hm₀_K.trans hpow_le)
  let R_m := pickR m
  have hR_Ioo := (hpickR_spec m).1
  have hsph := (hpickR_spec m).2
  let D_m := divisor g (closedBall (0 : ℂ) R_m)
  have hD_fin : D_m.support.Finite := D_m.finiteSupport (isCompact_closedBall 0 R_m)
  have hna : ∀ a ∈ hD_fin.toFinset, ‖z‖ ≠ ‖a‖ := fun a ha heq ↦ by
    have ha_supp : a ∈ D_m.support := hD_fin.mem_toFinset.mp ha
    have ha_cb : a ∈ closedBall (0 : ℂ) R_m := D_m.supportWithinDomain ha_supp
    have ha_bad : ¬ (AnalyticAt ℂ g a ∧ g a ≠ 0) := fun ⟨han, hne⟩ ↦
      ha_supp (divisor_eq_zero_of_analyticAt_ne_zero hg ha_cb han hne)
    exact hz_not_bad₁ ⟨a, ha_bad, heq.symm⟩
  have hnac : ∀ a ∈ hD_fin.toFinset, ‖z‖ ≠ ‖a - c‖ := fun a ha heq ↦ by
    have ha_supp : a ∈ D_m.support := hD_fin.mem_toFinset.mp ha
    have ha_cb : a ∈ closedBall (0 : ℂ) R_m := D_m.supportWithinDomain ha_supp
    have ha_bad : ¬ (AnalyticAt ℂ g ((a - c) + c) ∧ g ((a - c) + c) ≠ 0) :=
      fun ⟨han, hne⟩ ↦ by
        rw [sub_add_cancel] at han hne
        exact ha_supp (divisor_eq_zero_of_analyticAt_ne_zero hg ha_cb han hne)
    exact hz_not_bad₂ ⟨a - c, ha_bad, heq.symm⟩
  have hz_not_Em : ‖z‖ ∉ E_shell m := fun h ↦ hz_not_union (Or.inr (Set.mem_iUnion.mpr ⟨m, h⟩))
  have hz_lt_thr :
      ∑ a ∈ hD_fin.toFinset,
          |(D_m a : ℝ)| * (|‖z‖ - ‖a‖| ^ (-α) + |‖z‖ - ‖a - c‖| ^ (-α)) <
        ((2 : ℝ) ^ m) ^ e := by
    by_contra! hge
    apply hz_not_Em
    dsimp [E_shell]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm_ge_m₀ h)]
    exact ⟨⟨hz_low, hz_up⟩, hge⟩
  have hM_bd := hm_char_bd m hm_ge_m₀
  have hlog_bd := log_shift_div_le_dyadic hg hntop hα₀ hα₁ hm2 hc4 hR_Ioo.1 hsph
    hz_low hz_up hz_an hzc_an hna hnac hM_bd
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    have hpow : (2 : ℕ) ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow
    linarith
  have hterm1 :
      (3 * ‖c‖ / (2 : ℝ) ^ m) * (B₁ * ((2 : ℝ) ^ m) ^ σ) ≤
        3 * ‖c‖ * B₁ * ((2 : ℝ) ^ m) ^ e := by
    have hmul : (3 * ‖c‖ / (2 : ℝ) ^ m) * (B₁ * ((2 : ℝ) ^ m) ^ σ) =
        3 * ‖c‖ * B₁ * ((2 : ℝ) ^ m) ^ (σ - 1) := by
      rw [Real.rpow_sub h2m_pos, Real.rpow_one]
      ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le h2m1 (by dsimp [σ, e]; linarith)
  have hterm2 :
      (‖c‖ ^ α / α) * ∑ a ∈ hD_fin.toFinset,
          |(D_m a : ℝ)| * (|‖z‖ - ‖a‖| ^ (-α) + |‖z‖ - ‖a - c‖| ^ (-α)) ≤
        (‖c‖ ^ α / α) * ((2 : ℝ) ^ m) ^ e :=
    mul_le_mul_of_nonneg_left hz_lt_thr.le
      (div_nonneg (Real.rpow_nonneg (norm_nonneg c) α) hα₀.le)
  have h2me_le : ((2 : ℝ) ^ m) ^ e ≤ 2 ^ |e| * ‖z‖ ^ e := by
    rcases le_or_gt 0 e with he_nn | he_neg
    · have h1 : ((2 : ℝ) ^ m) ^ e ≤ ‖z‖ ^ e := Real.rpow_le_rpow h2m_pos.le hz_low he_nn
      have h2 : 1 ≤ (2 : ℝ) ^ |e| := Real.one_le_rpow (by norm_num) (abs_nonneg e)
      nlinarith [Real.rpow_nonneg (norm_nonneg z) e]
    · have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
      have hdiv2 : ‖z‖ / 2 ≤ (2 : ℝ) ^ m := by
        have hsucc : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
        linarith
      have h1 : ((2 : ℝ) ^ m) ^ e ≤ (‖z‖ / 2) ^ e :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hdiv2 he_neg.le
      have h2 : (‖z‖ / 2) ^ e = 2 ^ |e| * ‖z‖ ^ e := by
        rw [Real.div_rpow hz_pos.le zero_le_two, abs_of_neg he_neg, Real.rpow_neg zero_le_two,
          div_eq_mul_inv, mul_comm]
      exact h1.trans_eq h2
  have hlog_z_bd : Real.log ‖g (z + c) / g z‖ ≤ C_tot' * ‖z‖ ^ e := by
    calc Real.log ‖g (z + c) / g z‖
        ≤ 3 * ‖c‖ * B₁ * ((2 : ℝ) ^ m) ^ e + (‖c‖ ^ α / α) * ((2 : ℝ) ^ m) ^ e := by
          linarith [hlog_bd, hterm1, hterm2]
      _ = C_tot * ((2 : ℝ) ^ m) ^ e := by dsimp [C_tot]; ring
      _ ≤ C_tot * (2 ^ |e| * ‖z‖ ^ e) := mul_le_mul_of_nonneg_left h2me_le hC_tot_nn
      _ = C_tot' * ‖z‖ ^ e := by dsimp [C_tot']; ring
  have hz_ge_K₂ : K₂ ≤ ‖z‖ := hm₀_K₂.trans hm₀_lt_z.le
  have hK₂_z : C_tot' * ‖z‖ ^ (-(ε - 2 * δ)) ≤ 1 := hK₂ ‖z‖ hz_ge_K₂
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
  have hfinal_log : Real.log ‖g (z + c) / g z‖ ≤ ‖z‖ ^ (ρ - 1 + ε) := by
    have hrpow_pos : 0 < ‖z‖ ^ (ρ - 1 + ε) := Real.rpow_pos_of_pos hz_pos _
    have hexp_eq : C_tot' * ‖z‖ ^ e = (C_tot' * ‖z‖ ^ (-(ε - 2 * δ))) * ‖z‖ ^ (ρ - 1 + ε) := by
      rw [mul_assoc C_tot', ← Real.rpow_add hz_pos]
      congr 2
      dsimp [e]
      ring
    rw [hexp_eq] at hlog_z_bd
    exact hlog_z_bd.trans (mul_le_of_le_one_left hrpow_pos.le hK₂_z)
  have hdiv_pos : 0 < ‖g (z + c) / g z‖ :=
    norm_pos_iff.mpr (div_ne_zero hzc_an.2 hz_an.2)
  rw [← Real.exp_log hdiv_pos]
  exact Real.exp_le_exp.mpr hfinal_log

/-- **Pointwise shift-quotient modulus bounds at classical order `(1, 1)`**:
for any meromorphic function `f : ℂ → ℂ` with `¬ f =ᶠ[codiscrete ℂ] 0` and `pqOrder 1 1 f < ⊤`,
any shifts `ξ₁ ξ₂ : ℂ`, and any `ε > 0`, there exists an exceptional radial set `S ⊆ (1, ∞)` of
finite radial logarithmic measure (`MeasureTheory.HasFiniteRadialLogMeasure S`) such that for all
`z : ℂ` with `1 < ‖z‖` and `‖z‖ ∉ S`,
`Real.exp (-(‖z‖ ^ ((pqOrder 1 1 f).toReal - 1 + ε))) ≤ ‖f (z + ξ₁) / f (z + ξ₂)‖ ≤
Real.exp (‖z‖ ^ ((pqOrder 1 1 f).toReal - 1 + ε))`. -/
theorem exists_hasFiniteRadialLogMeasure_shift_div_rpow_of_pqOrder_one_one
    {f : ℂ → ℂ} (hf : Meromorphic f) (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0)
    (hfin : pqOrder 1 1 f < ⊤) (ξ₁ ξ₂ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      MeasureTheory.HasFiniteRadialLogMeasure S ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ S →
        Real.exp (-(‖z‖ ^ ((pqOrder 1 1 f).toReal - 1 + ε))) ≤
            ‖f (z + ξ₁) / f (z + ξ₂)‖ ∧
          ‖f (z + ξ₁) / f (z + ξ₂)‖ ≤
            Real.exp (‖z‖ ^ ((pqOrder 1 1 f).toReal - 1 + ε)) := by
  let g₁ : ℂ → ℂ := fun w ↦ f (w + ξ₂)
  let g₂ : ℂ → ℂ := fun w ↦ f (w + ξ₁)
  have hg₁ : Meromorphic g₁ := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hg₂ : Meromorphic g₂ := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hg₁0 : ¬ g₁ =ᶠ[codiscrete ℂ] 0 := not_eventuallyEq_codiscrete_zero_shift hf0 ξ₂
  have hg₂0 : ¬ g₂ =ᶠ[codiscrete ℂ] 0 := not_eventuallyEq_codiscrete_zero_shift hf0 ξ₁
  have hord₁ : pqOrder 1 1 g₁ = pqOrder 1 1 f := pqOrder_shift 1 1 le_rfl le_rfl hf ξ₂
  have hord₂ : pqOrder 1 1 g₂ = pqOrder 1 1 f := pqOrder_shift 1 1 le_rfl le_rfl hf ξ₁
  obtain ⟨S₁, hS₁_sub, hS₁_fin, hS₁_bd⟩ :=
    exists_hasFiniteRadialLogMeasure_shift_div_le_exp_rpow hg₁ hg₁0 (hord₁ ▸ hfin) (ξ₁ - ξ₂) hε
  obtain ⟨S₂, hS₂_sub, hS₂_fin, hS₂_bd⟩ :=
    exists_hasFiniteRadialLogMeasure_shift_div_le_exp_rpow hg₂ hg₂0 (hord₂ ▸ hfin) (ξ₂ - ξ₁) hε
  let S₀ : Set ℝ :=
    ((fun w : ℂ ↦ ‖w‖) '' ({w : ℂ | g₁ w = 0} ∪ {w : ℂ | g₂ w = 0})) ∩ Set.Ioi (1 : ℝ)
  have hcnt₁ : {w : ℂ | g₁ w = 0}.Countable := by
    refine (countable_not_analytic_or_zero hg₁ hg₁0).mono ?_
    exact fun _ hw h ↦ h.2 hw
  have hcnt₂ : {w : ℂ | g₂ w = 0}.Countable := by
    refine (countable_not_analytic_or_zero hg₂ hg₂0).mono ?_
    exact fun _ hw h ↦ h.2 hw
  have hS₀_cnt : S₀.Countable := ((hcnt₁.union hcnt₂).image _).mono Set.inter_subset_left
  let S : Set ℝ := S₁ ∪ S₂ ∪ S₀
  have hS_sub : S ⊆ Set.Ioi (1 : ℝ) :=
    Set.union_subset (Set.union_subset hS₁_sub hS₂_sub) Set.inter_subset_right
  have hS_fin : HasFiniteRadialLogMeasure S :=
    (hS₁_fin.union hS₂_fin).union (hasFiniteRadialLogMeasure_countable hS₀_cnt)
  refine ⟨S, hS_sub, hS_fin, fun z hz1 hzS ↦ ?_⟩
  have hzS₁ : ‖z‖ ∉ S₁ := fun h ↦ hzS (Or.inl (Or.inl h))
  have hzS₂ : ‖z‖ ∉ S₂ := fun h ↦ hzS (Or.inl (Or.inr h))
  have hzS₀ : ‖z‖ ∉ S₀ := fun h ↦ hzS (Or.inr h)
  have hg₁_ne : g₁ z ≠ 0 := fun h0 ↦ hzS₀ ⟨⟨z, Or.inl h0, rfl⟩, hz1⟩
  have hg₂_ne : g₂ z ≠ 0 := fun h0 ↦ hzS₀ ⟨⟨z, Or.inr h0, rfl⟩, hz1⟩
  have hup₁ := hS₁_bd z hz1 hzS₁
  have hup₂ := hS₂_bd z hz1 hzS₂
  have heq₁ : g₁ (z + (ξ₁ - ξ₂)) / g₁ z = f (z + ξ₁) / f (z + ξ₂) := by
    simp only [g₁, add_assoc, sub_add_cancel]
  have heq₂ : g₂ (z + (ξ₂ - ξ₁)) / g₂ z = f (z + ξ₂) / f (z + ξ₁) := by
    simp only [g₂, add_assoc, sub_add_cancel]
  rw [heq₁, hord₁] at hup₁
  rw [heq₂, hord₂] at hup₂
  have hpos : 0 < ‖f (z + ξ₁) / f (z + ξ₂)‖ :=
    norm_pos_iff.mpr (div_ne_zero hg₂_ne hg₁_ne)
  have hinv : ‖f (z + ξ₁) / f (z + ξ₂)‖⁻¹ = ‖f (z + ξ₂) / f (z + ξ₁)‖ := by
    rw [← norm_inv, inv_div]
  rw [Real.exp_neg]
  exact ⟨inv_le_of_inv_le₀ hpos (hinv ▸ hup₂), hup₁⟩

/-- **Pointwise shift-quotient modulus bounds for higher `(p, q)`-orders (`p ≥ 1`, `q ≥ 2`)**:
for any meromorphic function `f : ℂ → ℂ` with `¬ f =ᶠ[codiscrete ℂ] 0` and `pqOrder p q f < ⊤`,
any shifts `ξ₁ ξ₂ : ℂ`, and any `ε > 0`, there exists an exceptional radial set `S ⊆ (1, ∞)` of
finite radial logarithmic measure (`MeasureTheory.HasFiniteRadialLogMeasure S`) such that for all
`z : ℂ` with `1 < ‖z‖` and `‖z‖ ∉ S`,
`(Real.iteratedExp p ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q f).toReal + ε)))⁻¹ ≤
‖f (z + ξ₁) / f (z + ξ₂)‖ ≤
Real.iteratedExp p ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q f).toReal + ε))`. -/
theorem exists_hasFiniteRadialLogMeasure_shift_div_iteratedExp_of_pqOrder
    {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) (hfin : pqOrder p q f < ⊤) (ξ₁ ξ₂ : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      MeasureTheory.HasFiniteRadialLogMeasure S ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ S →
        (Real.iteratedExp p
          ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q f).toReal + ε)))⁻¹ ≤
            ‖f (z + ξ₁) / f (z + ξ₂)‖ ∧
          ‖f (z + ξ₁) / f (z + ξ₂)‖ ≤
            Real.iteratedExp p
              ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q f).toReal + ε)) := by
  let g₁ : ℂ → ℂ := fun z ↦ f (z + ξ₁)
  let g₂ : ℂ → ℂ := fun z ↦ f (z + ξ₂)
  let g : ℂ → ℂ := fun z ↦ f (z + ξ₁) / f (z + ξ₂)
  have hg₁ : Meromorphic g₁ := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hg₂ : Meromorphic g₂ := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hg : Meromorphic g := hg₁.div hg₂
  have hg0 : ¬ g =ᶠ[codiscrete ℂ] 0 := by
    intro hzero
    have hne₂ : ∀ᶠ z in codiscrete ℂ, g₂ z ≠ 0 :=
      eventually_codiscrete_comp_add ξ₂ (eventually_codiscrete_ne_zero hf hf0)
    have h₁zero : g₁ =ᶠ[codiscrete ℂ] 0 := by
      filter_upwards [hzero, hne₂] with z hz hz₂
      exact (div_eq_zero_iff.mp hz).resolve_right hz₂
    exact not_eventuallyEq_codiscrete_zero_shift hf0 ξ₁ h₁zero
  have hord₁ : pqOrder p q g₁ = pqOrder p q f := pqOrder_shift p q hp (by omega) hf ξ₁
  have hord₂ : pqOrder p q g₂ = pqOrder p q f := pqOrder_shift p q hp (by omega) hf ξ₂
  have hord_le : pqOrder p q g ≤ pqOrder p q f := by
    have hdiv : pqOrder p q (g₁ / g₂) ≤ max (pqOrder p q g₁) (pqOrder p q g₂) :=
      pqOrder_div_le p q hg₁ hg₂ hp
    have hdiv_eq : g₁ / g₂ = g := rfl
    rw [hdiv_eq, hord₁, hord₂, max_self] at hdiv
    exact hdiv
  have hfin_g : pqOrder p q g < ⊤ := hord_le.trans_lt hfin
  obtain ⟨S₁, hS₁_sub, _, hS₁_fin, hS₁_bd⟩ :=
    exists_finiteMeasure_pointwise_norm_bounds_of_pqOrder hp (by omega : 1 ≤ q) hg hg0 hfin_g hε
  let B : ℝ := Real.iteratedExp (q - 1) 1
  let S : Set ℝ := S₁ ∪ Set.Ioc (1 : ℝ) B
  have hS_sub : S ⊆ Set.Ioi (1 : ℝ) := Set.union_subset hS₁_sub Set.Ioc_subset_Ioi_self
  have hS_fin : HasFiniteRadialLogMeasure S :=
    hS₁_fin.union ((hasFiniteRadialLogMeasure_Icc 1 B).mono Set.Ioc_subset_Icc_self)
  refine ⟨S, hS_sub, hS_fin, fun z hz1 hzS ↦ ?_⟩
  have hzS₁ : ‖z‖ ∉ S₁ := fun h ↦ hzS (Or.inl h)
  have hz_gt_B : B < ‖z‖ := by
    by_contra! hle
    exact hzS (Or.inr ⟨hz1, hle⟩)
  have hlog_ge1 : 1 ≤ Real.iteratedLog (q - 1) ‖z‖ :=
    Real.one_le_iteratedLog (j := q - 1) (k := q - 1) le_rfl hz_gt_B.le
  have htoReal_le : (pqOrder p q g).toReal ≤ (pqOrder p q f).toReal :=
    ENNReal.toReal_mono hfin.ne hord_le
  have hrpow_le :
      (Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q g).toReal + ε) ≤
        (Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q f).toReal + ε) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
  have hexp_le :
      Real.iteratedExp p ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q g).toReal + ε)) ≤
        Real.iteratedExp p ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q f).toReal + ε)) :=
    (Real.strictMono_iteratedExp p).monotone hrpow_le
  have hexp_pos :
      0 < Real.iteratedExp p ((Real.iteratedLog (q - 1) ‖z‖) ^ ((pqOrder p q g).toReal + ε)) :=
    Real.iteratedExp_pos hp _
  obtain ⟨hlo, hhi⟩ := hS₁_bd z hz1 hzS₁
  exact ⟨(inv_anti₀ hexp_pos hexp_le).trans hlo, hhi.trans hexp_le⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for order `(1, 1)`: `z ↦ Complex.exp (z ^ 2)` has classical order `2`,
so `Complex.exp ((z + ξ₁) ^ 2) / Complex.exp ((z + ξ₂) ^ 2)` satisfies two-sided exponential
bounds with exponent `1 + ε` outside a set of finite radial logarithmic measure. -/
theorem exists_hasFiniteRadialLogMeasure_shift_div_rpow_cexp_sq (ξ₁ ξ₂ : ℂ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      MeasureTheory.HasFiniteRadialLogMeasure S ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ S →
        Real.exp (-(‖z‖ ^ ((1 : ℝ) + ε))) ≤
            ‖Complex.exp ((z + ξ₁) ^ 2) / Complex.exp ((z + ξ₂) ^ 2)‖ ∧
          ‖Complex.exp ((z + ξ₁) ^ 2) / Complex.exp ((z + ξ₂) ^ 2)‖ ≤
            Real.exp (‖z‖ ^ ((1 : ℝ) + ε)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2)
  have hf : Meromorphic f := fun z ↦
    ((show Differentiable ℂ f by fun_prop).analyticAt z).meromorphicAt
  have hf0 : ¬ f =ᶠ[codiscrete ℂ] 0 := by
    intro hzero
    have hzero' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 :=
      (mem_codiscrete_iff_forall_mem_nhdsNE.mp hzero) 0
    obtain ⟨w, hw⟩ := hzero'.exists
    exact Complex.exp_ne_zero (w ^ 2) hw
  have hord : pqOrder 1 1 f = 2 := by
    rw [pqOrder_one_one_eq_nevanlinnaOrder, nevanlinnaOrder_cexp_pow (n := 2) (by omega)]
    norm_num
  have hfin : pqOrder 1 1 f < ⊤ := by rw [hord]; exact ENNReal.coe_lt_top
  simpa [f, hord, show (2 : ℝ) - 1 + ε = (1 : ℝ) + ε by ring] using
    exists_hasFiniteRadialLogMeasure_shift_div_rpow_of_pqOrder_one_one hf hf0 hfin ξ₁ ξ₂ hε

/-- Non-vacuity witness for higher `(p, q)`-order (`p = q = 2`): `Complex.exp` has
`pqOrder 2 2 Complex.exp ≤ 1 < ⊤`, yielding two-sided `exp_2 ((log ‖z‖) ^ (1 + ε))` shift
quotient bounds outside a set of finite radial logarithmic measure. -/
theorem exists_hasFiniteRadialLogMeasure_shift_div_iteratedExp_cexp (ξ₁ ξ₂ : ℂ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S ⊆ Set.Ioi (1 : ℝ),
      MeasureTheory.HasFiniteRadialLogMeasure S ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ S →
        (Real.iteratedExp 2 ((Real.log ‖z‖) ^ ((1 : ℝ) + ε)))⁻¹ ≤
            ‖Complex.exp (z + ξ₁) / Complex.exp (z + ξ₂)‖ ∧
          ‖Complex.exp (z + ξ₁) / Complex.exp (z + ξ₂)‖ ≤
            Real.iteratedExp 2 ((Real.log ‖z‖) ^ ((1 : ℝ) + ε)) := by
  have hf : Meromorphic Complex.exp := fun z ↦
    (Complex.differentiable_exp.analyticAt z).meromorphicAt
  have hf0 : ¬ Complex.exp =ᶠ[codiscrete ℂ] 0 := fun h ↦
    isTranscendental_exp.not_eventuallyEq_codiscrete_const ⟨0, h⟩
  have hord11 : pqOrder 1 1 Complex.exp = 1 := by
    rw [pqOrder_one_one_eq_nevanlinnaOrder, nevanlinnaOrder_cexp]
  have hchar_le : ∀ᶠ r : ℝ in atTop, characteristic Complex.exp ⊤ r ≤ r ^ (2 : ℝ) := by
    have hlt2 : pqOrder 1 1 Complex.exp < ENNReal.ofReal 2 := by
      rw [hord11, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two
    filter_upwards [eventually_characteristic_le_iteratedExp_rpow_of_pqOrder_lt le_rfl le_rfl
      hlt2] with r hr
    simpa [Real.iteratedExp_zero, Real.iteratedLog_zero] using hr
  have hord22_le : pqOrder 2 2 Complex.exp ≤ ENNReal.ofReal 1 := by
    rw [pqOrder_le_ofReal_iff zero_le_one]
    intro σ' hσ'
    have hlim : Tendsto (fun r : ℝ ↦ 2 * (Real.log r) ^ (1 - σ')) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < σ' - 1)).comp
        tendsto_log_atTop).const_mul 2
    filter_upwards [eventually_gt_atTop (Real.exp 1), hchar_le,
      hlim.eventually (Iic_mem_nhds zero_lt_one)] with r hr_exp hcr hdiv
    have hr_pos : 0 < r := (Real.exp_pos 1).trans hr_exp
    have hlog_pos : 0 < Real.log r :=
      zero_lt_one.trans ((Real.lt_log_iff_exp_lt hr_pos).mpr hr_exp)
    have hpow_pos : 0 < (Real.log r) ^ σ' := Real.rpow_pos_of_pos hlog_pos σ'
    have hmul : 2 * Real.log r ≤ (Real.log r) ^ σ' := by
      have h1 : 2 * Real.log r = (2 * (Real.log r) ^ (1 - σ')) * (Real.log r) ^ σ' := by
        rw [mul_assoc, ← Real.rpow_add hlog_pos, sub_add_cancel, Real.rpow_one]
      rw [h1]
      exact mul_le_of_le_one_left hpow_pos.le hdiv
    have hr2_le : r ^ (2 : ℝ) ≤ Real.exp ((Real.log r) ^ σ') := by
      rw [Real.rpow_def_of_pos hr_pos, mul_comm]
      exact Real.exp_le_exp.mpr hmul
    have hlog2_pos : 0 < Real.log (Real.log r) :=
      Real.log_pos ((Real.lt_log_iff_exp_lt hr_pos).mpr hr_exp)
    have hrhs_eq :
        Real.iteratedExp 2 (σ' * Real.iteratedLog 2 r) = Real.exp ((Real.log r) ^ σ') := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Real.iteratedExp_succ, Real.iteratedExp_one,
        Real.iteratedLog_succ, Real.iteratedLog_one, mul_comm σ',
        ← Real.rpow_def_of_pos hlog_pos]
    exact hcr.trans (hr2_le.trans_eq hrhs_eq.symm)
  have hfin : pqOrder 2 2 Complex.exp < ⊤ := hord22_le.trans_lt ENNReal.ofReal_lt_top
  have htoReal_le : (pqOrder 2 2 Complex.exp).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hord22_le
    simpa using h
  obtain ⟨S₁, hS₁_sub, hS₁_fin, hS₁_bd⟩ :=
    exists_hasFiniteRadialLogMeasure_shift_div_iteratedExp_of_pqOrder (p := 2) (q := 2)
      (by omega) (by omega) hf hf0 hfin ξ₁ ξ₂ hε
  let S : Set ℝ := S₁ ∪ Set.Ioc (1 : ℝ) (Real.exp 1)
  have hS_sub : S ⊆ Set.Ioi (1 : ℝ) := Set.union_subset hS₁_sub Set.Ioc_subset_Ioi_self
  have hS_fin : HasFiniteRadialLogMeasure S :=
    hS₁_fin.union ((hasFiniteRadialLogMeasure_Icc 1 (Real.exp 1)).mono Set.Ioc_subset_Icc_self)
  refine ⟨S, hS_sub, hS_fin, fun z hz1 hzS ↦ ?_⟩
  have hzS₁ : ‖z‖ ∉ S₁ := fun h ↦ hzS (Or.inl h)
  have hz_gt_e : Real.exp 1 < ‖z‖ := by
    by_contra! hle
    exact hzS (Or.inr ⟨hz1, hle⟩)
  have hlog_ge1 : 1 ≤ Real.log ‖z‖ :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans hz1)).mpr hz_gt_e.le
  have hrpow_le :
      (Real.log ‖z‖) ^ ((pqOrder 2 2 Complex.exp).toReal + ε) ≤
        (Real.log ‖z‖) ^ ((1 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
  have hexp_le :
      Real.iteratedExp 2 ((Real.log ‖z‖) ^ ((pqOrder 2 2 Complex.exp).toReal + ε)) ≤
        Real.iteratedExp 2 ((Real.log ‖z‖) ^ ((1 : ℝ) + ε)) :=
    (Real.strictMono_iteratedExp 2).monotone hrpow_le
  have hexp_pos :
      0 < Real.iteratedExp 2 ((Real.log ‖z‖) ^ ((pqOrder 2 2 Complex.exp).toReal + ε)) :=
    Real.iteratedExp_pos (by omega) _
  obtain ⟨hlo, hhi⟩ := hS₁_bd z hz1 hzS₁
  simp only [Nat.reduceSub, Real.iteratedLog_one] at hlo hhi
  exact ⟨(inv_anti₀ hexp_pos hexp_le).trans hlo, hhi.trans hexp_le⟩

end MainTheorems

end ValueDistribution

