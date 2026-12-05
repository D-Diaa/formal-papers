/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HilbertOperator.Kernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.IntegralOperator.WeightedSchur
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Classical Hilbert Integral and Series Operators with Sharp Norm `π / sin (π / p)`

This module constructs and computes the exact operator norms of the classical continuous and
discrete Hilbert operators on `(0, ∞)` and `ℕ+` for every `1 < p < ∞`:

1. **Continuous Hilbert integral operator**: `PaperLib.MeasureTheory.hilbertIntegralOp` acts on
   `Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure` by
   `(H f)(x) = ∫ y in Set.Ioi 0, ((x + y)⁻¹ : 𝕜) * f y` a.e.
   (`PaperLib.MeasureTheory.coeFn_hilbertIntegralOp`). Applying weighted Schur's test
   (`MeasureTheory.lintegral_rpow_lintegral_mul_le_weighted`) with power weights
   `h₁(x) = h₂(x) = x ^ (-(1 / (p * q)))` and Euler's Mellin transform
   (`TauCeti.integral_rpow_div_add`) yields the upper bound `‖H‖ ≤ π / sin (π / p)`, and
   truncated scale-invariant power functions `1_{(1, R)} x ^ (-1 / p)` give the matching lower
   bound, establishing `PaperLib.MeasureTheory.norm_hilbertIntegralOp_eq`:
   `‖hilbertIntegralOp 𝕜 hp‖ = Real.pi / Real.sin (Real.pi / p)`.
2. **Discrete Hilbert series operator**: `PaperLib.MeasureTheory.hilbertSeriesOp` acts on
   `lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)` by
   `(H̃ a)_n = ∑' m : ℕ+, (((m : ℝ) + (n : ℝ))⁻¹ : 𝕜) * a m`
   (`PaperLib.MeasureTheory.hilbertSeriesOp_apply`). Embedding sequences as piecewise-constant
   functions on unit intervals `(m - 1, m]` and using monotonicity `(m + n)⁻¹ ≤ (x + y)⁻¹`
   transfers the continuous estimate to `‖H̃‖ ≤ π / sin (π / p)`, while the test sequence
   `m ^ (-(1 + δ) / p)` (`δ → 0⁺`) via Minkowski's inequality gives
   `PaperLib.MeasureTheory.norm_hilbertSeriesOp_eq`:
   `‖hilbertSeriesOp 𝕜 hp‖ = Real.pi / Real.sin (Real.pi / p)`.
3. **Hilbert-space `p = 2` witnesses and `p = 1` sharpness**: concrete evaluation at `p = 2` gives
   `‖H‖ = π` and `‖H̃‖ = π` (`PaperLib.MeasureTheory.norm_hilbertIntegralOp_two`,
   `PaperLib.MeasureTheory.norm_hilbertSeriesOp_two`), and explicit counterexamples on
   `L¹(0, ∞)` and `ℓ¹(ℕ+)` witness sharpness at the endpoint `p = 1`
   (`PaperLib.MeasureTheory.not_exists_hilbertIntegralOp_one`,
   `PaperLib.MeasureTheory.not_exists_hilbertSeriesOp_one`).

## Main definitions

* `PaperLib.MeasureTheory.hilbertIntegralOp`: Hilbert integral operator on `L^p(0, ∞)`.
* `PaperLib.MeasureTheory.hilbertSeriesOp`: discrete Hilbert series operator on `ℓ^p(ℕ+)`.

## Main results

* `PaperLib.MeasureTheory.eLpNorm_hilbertIntegralOp_le`,
  `PaperLib.MeasureTheory.hilbertIntegral_lintegral_le`,
  `PaperLib.MeasureTheory.integrableOn_hilbertIntegralOp`,
  `PaperLib.MeasureTheory.memLp_hilbertIntegral`, `PaperLib.MeasureTheory.coeFn_hilbertIntegralOp`,
  `PaperLib.MeasureTheory.hilbertIntegralOp_eq_iff`,
  `PaperLib.MeasureTheory.norm_hilbertIntegralOp_le`,
  `PaperLib.MeasureTheory.norm_hilbertIntegralOp_eq`
* `PaperLib.MeasureTheory.eLpNorm_hilbertSeries_le`, `PaperLib.MeasureTheory.hilbertSeries_tsum_le`,
  `PaperLib.MeasureTheory.summable_hilbertSeriesOp`, `PaperLib.MeasureTheory.memℓp_hilbertSeries`,
  `PaperLib.MeasureTheory.hilbertSeriesOp_apply`, `PaperLib.MeasureTheory.norm_hilbertSeriesOp_le`,
  `PaperLib.MeasureTheory.norm_hilbertSeriesOp_eq`
* `PaperLib.MeasureTheory.norm_hilbertIntegralOp_two`,
  `PaperLib.MeasureTheory.norm_hilbertSeriesOp_two`,
  `PaperLib.MeasureTheory.hilbertIntegralOp_two_ne_zero`,
  `PaperLib.MeasureTheory.hilbertSeriesOp_two_ne_zero`,
  `PaperLib.MeasureTheory.not_memLp_one_hilbertIntegral`,
  `PaperLib.MeasureTheory.not_exists_hilbertIntegralOp_one`,
  `PaperLib.MeasureTheory.not_memℓp_one_hilbertSeries`,
  `PaperLib.MeasureTheory.not_exists_hilbertSeriesOp_one`

## References

* I. Schur, *Bemerkungen zur Theorie der beschränkten Bilinearformen mit unendlich vielen
  Veränderlichen*, J. Reine Angew. Math. (1911), DOI `10.1515/crll.1911.140.1`.
* E. F. Beckenbach and R. Bellman, *Inequalities*, Springer-Verlag, Berlin (1961),
  DOI `10.1007/978-3-642-64971-4`.
* D. S. Mitrinović, *Analytic Inequalities*, Springer-Verlag, Berlin (1970),
  DOI `10.1007/978-3-642-99970-3`.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press (1971), DOI `10.1515/9781400883882`.
* L. Grafakos, *Classical Fourier Analysis*, Springer (2014), DOI `10.1007/978-1-4939-1194-3`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Section 1: Continuous Hilbert integral operator on `L^p(0, ∞)` -/

section HilbertIntegralOp

private lemma ae_posLebesgue_mem_Ioi : ∀ᵐ x ∂posLebesgueMeasure, x ∈ Ioi (0 : ℝ) :=
  posLebesgueMeasure_def ▸ ae_restrict_mem measurableSet_Ioi

private lemma sin_pi_div_conj {p q : ℝ} (hpq : p.HolderConjugate q) :
    Real.sin (Real.pi / q) = Real.sin (Real.pi / p) := by
  have h1 : 1 / q = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one; rw [one_div, one_div] at *; linarith
  rw [div_eq_mul_inv, ← one_div, h1, mul_one_sub, Real.sin_pi_sub, mul_one_div]

private lemma hilbert_row_bound {p q : ℝ} (hpq : p.HolderConjugate q) {x : ℝ} (hx : 0 < x) :
    ∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * ENNReal.ofReal (y ^ (-(1 / (p * q)))) ^ q
        ∂posLebesgueMeasure ≤ ENNReal.ofReal (Real.pi / Real.sin (Real.pi / p)) *
        ENNReal.ofReal (x ^ (-(1 / (p * q)))) ^ q := by
  have hq0 : 0 < q := hpq.symm.pos
  have hq_inv : 0 < 1 / q := one_div_pos.2 hq0
  have hq_lt : 1 / q < 1 := (div_lt_one hq0).2 hpq.symm.lt
  have hpow_eq (z : ℝ) (hz : 0 < z) :
      (z ^ (-(1 / (p * q)))) ^ q = z ^ (1 / q - 1) := by
    rw [← Real.rpow_mul hz.le]
    congr 1
    have hinv : 1 / q - 1 = -(1 / p) := by
      have := hpq.inv_add_inv_eq_one
      rw [one_div, one_div] at *
      linarith
    rw [hinv]
    field_simp
  have hker_eq :
      (fun y ↦ ENNReal.ofReal ((x + y)⁻¹) * ENNReal.ofReal (y ^ (-(1 / (p * q)))) ^ q) =ᵐ[
          posLebesgueMeasure]
        fun y ↦ ENNReal.ofReal (y ^ (1 / q - 1) / (y + x)) := by
    filter_upwards [ae_posLebesgue_mem_Ioi] with y (hy : 0 < y)
    have hy_pow : 0 ≤ y ^ (-(1 / (p * q))) := Real.rpow_nonneg hy.le _
    rw [ENNReal.ofReal_rpow_of_nonneg hy_pow hq0.le, hpow_eq y hy,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_comm, ← div_eq_mul_inv, add_comm x y]
  have hint := TauCeti.integrableOn_rpow_div_add (1 / q) x hq_inv hq_lt hx
  have hval := TauCeti.integral_rpow_div_add (1 / q) x hq_inv hq_lt hx
  have hnn : 0 ≤ᵐ[posLebesgueMeasure] fun y : ℝ ↦ y ^ (1 / q - 1) / (y + x) := by
    filter_upwards [ae_posLebesgue_mem_Ioi] with y (hy : 0 < y)
    positivity
  rw [lintegral_congr_ae hker_eq, posLebesgueMeasure_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (by rwa [← posLebesgueMeasure_def]),
    hval, mul_one_div, sin_pi_div_conj hpq, mul_comm,
    ENNReal.ofReal_mul (div_nonneg Real.pi_pos.le (TauCeti.sin_pi_div_pos hpq.lt).le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.le _) hq0.le, hpow_eq x hx]

/-- Extended-real Schur bound for the continuous Hilbert kernel `(x + y)⁻¹` on `(0, ∞)`. -/
theorem eLpNorm_hilbertIntegralOp_le {p : ℝ} (hp : 1 < p) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g posLebesgueMeasure) :
    (∫⁻ x, (∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * g y ∂posLebesgueMeasure) ^ p
        ∂posLebesgueMeasure) ^ (1 / p) ≤
      ENNReal.ofReal (Real.pi / Real.sin (Real.pi / p)) *
        (∫⁻ y, g y ^ p ∂posLebesgueMeasure) ^ (1 / p) := by
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let K_enn : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal ((x + y)⁻¹)
  let h : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x ^ (-(1 / (p * q))))
  have hK_aem : AEMeasurable (Function.uncurry K_enn)
      (posLebesgueMeasure.prod posLebesgueMeasure) :=
    ((measurable_fst.add measurable_snd).inv).ennreal_ofReal.aemeasurable
  have hh_aem : AEMeasurable h posLebesgueMeasure :=
    (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
  have hh_pos : ∀ᵐ x ∂posLebesgueMeasure, 0 < h x :=
    ae_posLebesgue_mem_Ioi.mono fun x (hx : 0 < x) ↦
      ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx _)
  have hh_top : ∀ᵐ x ∂posLebesgueMeasure, h x ≠ ∞ := .of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have hδ : 1 / q + 1 / p = 1 := by
    simpa only [one_div, add_comm] using hpq.inv_add_inv_eq_one
  let C : ℝ := Real.pi / Real.sin (Real.pi / p)
  have hrow : ∀ᵐ x ∂posLebesgueMeasure,
      ∫⁻ y, K_enn x y ^ (1 / q * q) * h y ^ q ∂posLebesgueMeasure ≤
        ENNReal.ofReal C * h x ^ q := by
    filter_upwards [ae_posLebesgue_mem_Ioi] with x (hx : 0 < x)
    have hq_one : (1 / q * q : ℝ) = 1 := one_div_mul_cancel hq0.ne'
    simp_rw [hq_one, ENNReal.rpow_one]
    exact hilbert_row_bound hpq hx
  have hcol : ∀ᵐ y ∂posLebesgueMeasure,
      ∫⁻ x, K_enn x y ^ (1 / p * p) * h x ^ p ∂posLebesgueMeasure ≤
        ENNReal.ofReal C * h y ^ p := by
    filter_upwards [ae_posLebesgue_mem_Ioi] with y (hy : 0 < y)
    have hp_one : (1 / p * p : ℝ) = 1 := one_div_mul_cancel hp0.ne'
    simp_rw [hp_one, ENNReal.rpow_one]
    have hcomm : (fun x ↦ K_enn x y * h x ^ p) = fun x ↦ K_enn y x * h x ^ p := by
      ext x; simp only [K_enn, add_comm x y]
    rw [hcomm]
    have hsym := hilbert_row_bound hpq.symm hy
    rw [mul_comm q p, sin_pi_div_conj hpq] at hsym
    simpa only [C, K_enn, h] using hsym
  have hmain := lintegral_rpow_lintegral_mul_le_weighted hK_aem hp hpq le_rfl
    (by positivity) (by positivity) hδ hh_aem hh_pos hh_top hh_aem hrow hcol hg
  have hC_comb :
      (ENNReal.ofReal C) ^ (1 / q) * (ENNReal.ofReal C) ^ (1 / p) = ENNReal.ofReal C := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hδ, ENNReal.rpow_one]
  simpa only [hC_comb] using hmain

private lemma norm_ofReal_inv_add {𝕜 : Type*} [RCLike 𝕜] {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ‖(((x + y)⁻¹ : ℝ) : 𝕜)‖ₑ = ENNReal.ofReal ((x + y)⁻¹) := by
  rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]

private lemma lintegral_enorm_rpow_posLebesgue {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
    (∫⁻ y, ‖f y‖ₑ ^ p ∂posLebesgueMeasure) ^ (1 / p) = ‖f‖ₑ := by
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp.le]

private lemma integrable_norm_rpow_posLebesgue {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
    Integrable (fun x ↦ ‖f x‖ ^ p) posLebesgueMeasure := by
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hmem := Lp.memLp f
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp.le] at hmem
  have hlt : ∫⁻ x, ‖f x‖ₑ ^ p ∂posLebesgueMeasure < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp)).1 hmem
  refine ⟨((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le] using hlt

private lemma lp_norm_rpow_eq_integral_posLebesgue {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    (g : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
    ‖g‖ ^ p = ∫ x in Ioi (0 : ℝ), ‖g x‖ ^ p := by
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable g), ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  have heq : (fun x ↦ ‖g x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (‖g x‖ ^ p) := by
    ext x; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_posLebesgue hp g)
    (.of_forall fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  exact congrArg (fun μ ↦ ∫ x, ‖g x‖ ^ p ∂μ) posLebesgueMeasure_def

/-- `L^p(0, ∞)` extended-real bound for `x ↦ ∫ y in Ioi 0, ((x + y)⁻¹ : 𝕜) * f y`. -/
lemma hilbertIntegral_lintegral_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
    (∫⁻ x, ‖∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y‖ₑ ^ p ∂posLebesgueMeasure) ^
        (1 / p) ≤ ENNReal.ofReal (Real.pi / Real.sin (Real.pi / p)) * ‖f‖ₑ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmono :
      (∫⁻ x, ‖∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y‖ₑ ^ p ∂posLebesgueMeasure) ^
          (1 / p) ≤
        (∫⁻ x, (∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * ‖f y‖ₑ ∂posLebesgueMeasure) ^ p
            ∂posLebesgueMeasure) ^ (1 / p) := by
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [ae_posLebesgue_mem_Ioi] with x (hx : 0 < x)
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    rw [← posLebesgueMeasure_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_posLebesgue_mem_Ioi] with y (hy : 0 < y)
    rw [eNorm_mul, norm_ofReal_inv_add hx hy]
  exact hmono.trans ((eLpNorm_hilbertIntegralOp_le hp (Lp.aestronglyMeasurable f).eNorm).trans_eq
    (by rw [lintegral_enorm_rpow_posLebesgue hp0 f]))

/-- Fiberwise integrability of `y ↦ ((x + y)⁻¹ : 𝕜) * f y` on `(0, ∞)` for a.e. `x > 0`
and every `f ∈ L^p(0, ∞)` (`1 < p`). -/
theorem integrableOn_hilbertIntegralOp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
    ∀ᵐ x ∂posLebesgueMeasure,
      IntegrableOn (fun y ↦ (((x + y)⁻¹ : ℝ) : 𝕜) * f y) (Set.Ioi (0 : ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbound := (eLpNorm_hilbertIntegralOp_le hp (Lp.aestronglyMeasurable f).eNorm).trans_eq
    (by rw [lintegral_enorm_rpow_posLebesgue hp0 f])
  have hlt_top :
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * ‖f y‖ₑ ∂posLebesgueMeasure) ^ p
          ∂posLebesgueMeasure < ∞ := by
    have hpow := hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
    rwa [ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp0)] at hpow
  have hmeas_outer :
      AEMeasurable (fun x ↦ (∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * ‖f y‖ₑ ∂posLebesgueMeasure) ^ p)
        posLebesgueMeasure := by
    have hm : Measurable (Function.uncurry fun x y : ℝ ↦ ENNReal.ofReal ((x + y)⁻¹)) :=
      ((measurable_fst.add measurable_snd).inv).ennreal_ofReal
    exact ((hm.aemeasurable.mul
      (Lp.aestronglyMeasurable f).eNorm.comp_snd).lintegral_prod_right').pow_const p
  have hae_fin := ae_lt_top' hmeas_outer hlt_top.ne
  filter_upwards [hae_fin, ae_posLebesgue_mem_Ioi] with x hx_fin (hx_pos : 0 < x)
  have hF_lt : ∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * ‖f y‖ₑ ∂posLebesgueMeasure < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos hp0).1 hx_fin
  have hmeas_y : AEStronglyMeasurable (fun y ↦ (((x + y)⁻¹ : ℝ) : 𝕜) * f y)
      posLebesgueMeasure := (RCLike.continuous_ofReal.measurable.comp
      ((measurable_const.add measurable_id).inv)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  dsimp only [IntegrableOn]
  rw [← posLebesgueMeasure_def]
  refine ⟨hmeas_y, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun y ↦ ‖(((x + y)⁻¹ : ℝ) : 𝕜) * f y‖ₑ) =ᵐ[posLebesgueMeasure]
      fun y ↦ ENNReal.ofReal ((x + y)⁻¹) * ‖f y‖ₑ := by
    filter_upwards [ae_posLebesgue_mem_Ioi] with y (hy : 0 < y)
    rw [eNorm_mul, norm_ofReal_inv_add hx_pos hy]
  rw [lintegral_congr_ae heq]
  exact hF_lt

/-- `L^p(0, ∞)` membership of `x ↦ ∫ y in Ioi 0, ((x + y)⁻¹ : 𝕜) * f y` (`1 < p`). -/
lemma memLp_hilbertIntegral {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
    MemLp (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y) (ENNReal.ofReal p)
      posLebesgueMeasure := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hprod_meas :
      AEStronglyMeasurable (Function.uncurry fun x y : ℝ ↦ (((x + y)⁻¹ : ℝ) : 𝕜) * f y)
        (posLebesgueMeasure.prod posLebesgueMeasure) := by
    have hk : Measurable (Function.uncurry fun x y : ℝ ↦ (((x + y)⁻¹ : ℝ) : 𝕜)) :=
      RCLike.continuous_ofReal.measurable.comp ((measurable_fst.add measurable_snd).inv)
    exact hk.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hmeas_int :
      AEStronglyMeasurable (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y)
        posLebesgueMeasure := by
    rw [← posLebesgueMeasure_def]
    exact hprod_meas.integral_prod_right'
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top hmeas_int,
    ENNReal.toReal_ofReal hp0.le]
  exact (hilbertIntegral_lintegral_le hp f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

private lemma setIntegral_Ioi_eq_posLebesgue {𝕜 : Type*} [RCLike 𝕜] (g : ℝ → 𝕜) :
    ∫ y in Set.Ioi (0 : ℝ), g y = ∫ y, g y ∂posLebesgueMeasure :=
  congrArg (fun μ ↦ ∫ y, g y ∂μ) posLebesgueMeasure_def.symm

/-- **Classical continuous Hilbert integral operator**
`(H f)(x) = ∫ y in Set.Ioi 0, ((x + y)⁻¹ : 𝕜) * f y` on `L^p(0, ∞)` for `1 < p < ∞`. -/
def hilbertIntegralOp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure →L[𝕜]
      Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure :=
  let C : ℝ := Real.pi / Real.sin (Real.pi / p)
  have hC : 0 ≤ C := div_nonneg Real.pi_pos.le (TauCeti.sin_pi_div_pos hp).le
  LinearMap.mkContinuous
    { toFun f := (memLp_hilbertIntegral hp f).toLp
        (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y)
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [integrableOn_hilbertIntegralOp hp f,
          integrableOn_hilbertIntegralOp hp g] with x hf hg
        rw [Pi.add_apply, ← integral_add hf hg]
        dsimp only [IntegrableOn] at hf hg
        rw [setIntegral_Ioi_eq_posLebesgue, setIntegral_Ioi_eq_posLebesgue]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
        dsimp only
        rw [setIntegral_Ioi_eq_posLebesgue, setIntegral_Ioi_eq_posLebesgue]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    C fun f ↦ by
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
      refine (Lp.norm_toLp _ (memLp_hilbertIntegral hp f)).trans_le
        (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (norm_nonneg f)) ?_)
      rw [ENNReal.ofReal_mul hC, ofReal_norm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top
          (memLp_hilbertIntegral hp f).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      exact hilbertIntegral_lintegral_le hp f

/-- Almost-everywhere evaluation formula for `PaperLib.MeasureTheory.hilbertIntegralOp`. -/
theorem coeFn_hilbertIntegralOp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (f : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure) :
    hilbertIntegralOp 𝕜 hp f =ᵐ[posLebesgueMeasure]
      fun x ↦ ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y :=
  MemLp.coeFn_toLp (memLp_hilbertIntegral hp f)

/-- Equality characterization for `PaperLib.MeasureTheory.hilbertIntegralOp`. -/
theorem hilbertIntegralOp_eq_iff {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {f g : Lp 𝕜 (ENNReal.ofReal p) posLebesgueMeasure} :
    hilbertIntegralOp 𝕜 hp f = g ↔
      (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y) =ᵐ[posLebesgueMeasure] g :=
  ⟨fun h ↦ h ▸ (coeFn_hilbertIntegralOp hp f).symm,
    fun h ↦ Lp.ext ((coeFn_hilbertIntegralOp hp f).trans h)⟩

/-- Upper operator norm bound `‖hilbertIntegralOp 𝕜 hp‖ ≤ π / sin (π / p)`. -/
theorem norm_hilbertIntegralOp_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    ‖hilbertIntegralOp 𝕜 hp‖ ≤ Real.pi / Real.sin (Real.pi / p) := by
  unfold hilbertIntegralOp
  exact LinearMap.mkContinuous_norm_le _
    (div_nonneg Real.pi_pos.le (TauCeti.sin_pi_div_pos hp).le) _

private lemma tendsto_integral_Ioo_hilbert_core {p : ℝ} (hp : 1 < p) :
    Tendsto (fun k : ℕ ↦ ∫ t in Ioo (1 / (k + 2 : ℝ)) (k + 2 : ℝ), t ^ (-1 / p) / (1 + t))
      atTop (𝓝 (Real.pi / Real.sin (Real.pi / p))) := by
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq_inv : 0 < 1 / q := one_div_pos.2 hpq.symm.pos
  have hq_lt : 1 / q < 1 := (div_lt_one hpq.symm.pos).2 hpq.symm.lt
  have hexp : 1 / q - 1 = -1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [neg_div, one_div, one_div] at *
    linarith
  let g : ℝ → ℝ := fun t ↦ t ^ (-1 / p) / (1 + t)
  have hg_int : Integrable g posLebesgueMeasure := by
    rw [posLebesgueMeasure_def]
    have h := TauCeti.integrableOn_rpow_div_add (1 / q) 1 hq_inv hq_lt one_pos
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [g, hexp, add_comm 1 t]
  have hval : ∫ t, g t ∂posLebesgueMeasure = Real.pi / Real.sin (Real.pi / p) := by
    rw [posLebesgueMeasure_def]
    have hcongr : ∫ t in Ioi (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), t ^ (1 / q - 1) / (t + 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [g, hexp, add_comm 1 t]
    rw [hcongr, TauCeti.integral_rpow_div_add (1 / q) 1 hq_inv hq_lt one_pos,
      Real.one_rpow, one_mul, mul_one_div, sin_pi_div_conj hpq]
  rw [← hval]
  let G : ℕ → ℝ → ℝ := fun k ↦ (Ioo (1 / (k + 2 : ℝ)) (k + 2 : ℝ)).indicator g
  have heq_G (k : ℕ) :
      ∫ t in Ioo (1 / (k + 2 : ℝ)) (k + 2 : ℝ), g t = ∫ t, G k t ∂posLebesgueMeasure := by
    have hsub : Ioo (1 / (k + 2 : ℝ)) (k + 2 : ℝ) ⊆ Ioi 0 := fun t ht ↦
      lt_trans (by positivity) ht.1
    rw [posLebesgueMeasure_def, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioi]
    congr 1; ext t; dsimp only [G]
    by_cases ht : t ∈ Ioo (1 / (k + 2 : ℝ)) (k + 2 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hsub ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht]
      · rw [Set.indicator_of_notMem ht0]
  change Tendsto (fun k : ℕ ↦ ∫ t in Ioo (1 / (k + 2 : ℝ)) (k + 2 : ℝ), g t) atTop _
  simp_rw [heq_G]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖g t‖)
    (fun k ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioo) hg_int.norm (fun k ↦ ?_) ?_
  · filter_upwards with t
    dsimp only [G]
    by_cases ht : t ∈ Ioo (1 / (k + 2 : ℝ)) (k + 2 : ℝ)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _
  · filter_upwards [ae_posLebesgue_mem_Ioi] with t (ht : 0 < t)
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt t⁻¹
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt t
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨max k₁ k₂, fun k hk ↦ ?_⟩)
    have ht1 : 1 / (k + 2 : ℝ) < t := by
      have hk1 : t⁻¹ < (k + 2 : ℝ) := hk₁.trans_le (by
        have : (k₁ : ℝ) ≤ k := Nat.cast_le.2 (le_trans (le_max_left _ _) hk); linarith)
      rw [one_div, inv_lt_comm₀ (by positivity) ht]; exact hk1
    have ht2 : t < (k + 2 : ℝ) := hk₂.trans_le (by
      have : (k₂ : ℝ) ≤ k := Nat.cast_le.2 (le_trans (le_max_right _ _) hk); linarith)
    dsimp only [G]
    rw [Set.indicator_of_mem (s := Ioo (1 / (k + 2 : ℝ)) (k + 2 : ℝ)) ⟨ht1, ht2⟩]

private lemma integral_Ioo_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Ioo a b, x⁻¹ = Real.log (b / a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact integral_inv_of_pos ha (ha.trans_le hab)

private lemma norm_hilbert_test_fn {𝕜 : Type*} [RCLike 𝕜] {p R : ℝ} (hp : 1 < p) (hR : 1 < R) :
    let fFun : ℝ → 𝕜 := (Ioo (1 : ℝ) R).indicator fun y ↦ ((y ^ (-1 / p) : ℝ) : 𝕜)
    ∃ (hf : MemLp fFun (ENNReal.ofReal p) posLebesgueMeasure),
      ‖hf.toLp fFun‖ ^ p = Real.log R := by
  intro fFun
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hmeas : AEStronglyMeasurable fFun posLebesgueMeasure :=
    (RCLike.continuous_ofReal.measurable.comp
      (measurable_id.pow_const _)).aestronglyMeasurable.indicator measurableSet_Ioo
  have hsub : Ioo (1 : ℝ) R ⊆ Ioi 0 := fun x hx ↦ zero_lt_one.trans hx.1
  have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 1 R) :=
    (ContinuousOn.integrableOn_Icc (continuousOn_id.inv₀ fun x hx ↦ by
      dsimp; linarith [hx.1])).mono_set Ioo_subset_Icc_self
  have heq : (fun x ↦ ‖fFun x‖ ^ p) = (Ioo (1 : ℝ) R).indicator (fun x : ℝ ↦ x⁻¹) := by
    ext x
    by_cases hx : x ∈ Ioo (1 : ℝ) R
    · have hx0 : 0 < x := zero_lt_one.trans hx.1
      dsimp only [fFun]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le, neg_div, neg_mul,
        one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
    · simp [fFun, hx, hp0.ne']
  have hint_pow : Integrable (fun x ↦ ‖fFun x‖ ^ p) posLebesgueMeasure := by
    rw [heq, posLebesgueMeasure_def, integrable_indicator_iff measurableSet_Ioo]
    dsimp only [IntegrableOn]
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub]
    exact hint_inv
  have hpow_lint : ∫⁻ x, ‖fFun x‖ₑ ^ p ∂posLebesgueMeasure = ENNReal.ofReal (Real.log R) := by
    have heq_enn : (fun x ↦ ‖fFun x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (‖fFun x‖ ^ p) := by
      ext x; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [heq_enn, ← ofReal_integral_eq_lintegral_ofReal hint_pow (.of_forall fun _ ↦ by positivity),
      heq, posLebesgueMeasure_def, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub,
      integral_Ioo_inv zero_lt_one hR.le, div_one]
  have hf : MemLp fFun (ENNReal.ofReal p) posLebesgueMeasure := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top hmeas,
      ENNReal.toReal_ofReal hp0.le, hpow_lint]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨hf, ?_⟩
  rw [Lp.norm_toLp _ hf, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hp0.le, hpow_lint, ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.toReal_ofReal (Real.log_nonneg hR.le)]

private lemma hilbert_test_fn_pointwise_lower {p δ₀ M₀ R x : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ < 1) (hM₀ : 1 < M₀) (hx : x ∈ Ioo δ₀⁻¹ (R / M₀)) :
    x ^ (-1 / p) * (∫ t in Ioo δ₀ M₀, t ^ (-1 / p) / (1 + t)) ≤
      ∫ y in Set.Ioi 0, (x + y)⁻¹ * ((Ioo (1 : ℝ) R).indicator (fun y ↦ y ^ (-1 / p)) y) := by
  have hx_pos : 0 < x := lt_trans (inv_pos.2 hδ₀) hx.1
  have h1R : 1 < R := by
    have h1 : 1 < R / M₀ := ((one_lt_inv₀ hδ₀).2 hδ₁).trans (hx.1.trans hx.2)
    have h2 : M₀ < R := by simpa using (lt_div_iff₀ (zero_lt_one.trans hM₀)).1 h1
    exact hM₀.trans h2
  have hsub : Ioo (1 : ℝ) R ⊆ Ioi 0 := fun y hy ↦ zero_lt_one.trans hy.1
  have heq_ind :
      (Ioi (0 : ℝ)).indicator (fun y ↦ (x + y)⁻¹ *
        (Ioo (1 : ℝ) R).indicator (fun y ↦ y ^ (-1 / p)) y) =
        (Ioo (1 : ℝ) R).indicator (fun y ↦ (x + y)⁻¹ * y ^ (-1 / p)) := by
    ext y
    by_cases hy : y ∈ Ioo (1 : ℝ) R
    · simp [hy, hsub hy]
    · by_cases hy' : y ∈ Ioi (0 : ℝ) <;> simp [hy, hy']
  rw [← integral_indicator measurableSet_Ioi, heq_ind, integral_indicator measurableSet_Ioo]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun y : ℝ ↦ (x + y)⁻¹ * y ^ (-1 / p)) hx_pos.ne' (a := 1 / x) (b := R / x)
  simp only [mul_one_div_cancel hx_pos.ne', mul_div_cancel₀ _ hx_pos.ne'] at hcomp
  have h1x_le : 1 / x ≤ R / x := div_le_div_of_nonneg_right h1R.le hx_pos.le
  have hscaled : ∫ y in (1 : ℝ)..R, (x + y)⁻¹ * y ^ (-1 / p) =
      x • ∫ t in (1 / x)..(R / x), (x + x * t)⁻¹ * (x * t) ^ (-1 / p) := by
    rw [hcomp, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  conv_rhs =>
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1R.le, hscaled,
      ← intervalIntegral.integral_smul, intervalIntegral.integral_of_le h1x_le,
      integral_Ioc_eq_integral_Ioo]
  simp_rw [smul_eq_mul]
  have hcongr :
      ∫ t in Ioo (1 / x) (R / x), x * ((x + x * t)⁻¹ * (x * t) ^ (-1 / p)) =
        ∫ t in Ioo (1 / x) (R / x), x ^ (-1 / p) * (t ^ (-1 / p) / (1 + t)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans (by positivity) ht.1
    rw [Real.mul_rpow hx_pos.le ht_pos.le]
    have hx_add : x + x * t = x * (1 + t) := by ring
    rw [hx_add, mul_inv, mul_assoc, ← mul_assoc x x⁻¹ _, mul_inv_cancel₀ hx_pos.ne', one_mul,
      div_eq_mul_inv]
    ring
  rw [hcongr, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx_pos.le _)
  have hsub_t : Ioo δ₀ M₀ ⊆ Ioo (1 / x) (R / x) := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · have hlt : 1 / x < δ₀ := (div_lt_iff₀ hx_pos).2 (by
        have h1 : 1 / δ₀ < x := one_div δ₀ ▸ hx.1
        have h2 := (div_lt_iff₀ hδ₀).1 h1
        linarith)
      exact hlt.trans ht.1
    · have hlt : M₀ < R / x := (lt_div_iff₀ hx_pos).2 (by
        have h2 := (lt_div_iff₀ (zero_lt_one.trans hM₀)).1 hx.2
        linarith)
      exact ht.2.trans hlt
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / p) / (1 + t)) (Ioo (1 / x) (R / x)) := by
    refine ContinuousOn.integrableOn_Icc (fun t ht ↦ ?_) |>.mono_set Ioo_subset_Icc_self
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    exact (ContinuousAt.div (Real.continuousAt_rpow_const t (-1 / p) (Or.inl ht_pos.ne'))
      (continuousAt_const.add continuousAt_id) (by dsimp; linarith)).continuousWithinAt
  refine setIntegral_mono_set hint_t ?_ (ae_of_all _ fun _ ht ↦ hsub_t ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht_pos : 0 < t := lt_trans (by positivity) ht.1
  positivity

/-- **Exact operator norm of the continuous Hilbert integral operator**:
`‖hilbertIntegralOp 𝕜 hp‖ = Real.pi / Real.sin (Real.pi / p)` for all `1 < p`. -/
theorem norm_hilbertIntegralOp_eq (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    ‖hilbertIntegralOp 𝕜 hp‖ = Real.pi / Real.sin (Real.pi / p) := by
  refine le_antisymm (norm_hilbertIntegralOp_le hp) ?_
  have hp0 : 0 < p := zero_lt_one.trans hp
  let C := Real.pi / Real.sin (Real.pi / p)
  have hC_pos : 0 < C := div_pos Real.pi_pos (TauCeti.sin_pi_div_pos hp)
  have hpow_le : C ^ p ≤ ‖hilbertIntegralOp 𝕜 hp‖ ^ p := by
    let m : ℝ := min (1 / 2 : ℝ) C
    have hm_pos : 0 < m := lt_min (by norm_num) hC_pos
    have hη_bound : ∀ η ∈ Ioo 0 m, (C - η) ^ p * (1 - η) ≤ ‖hilbertIntegralOp 𝕜 hp‖ ^ p := by
      rintro η ⟨hη0, hηm⟩
      have hη1 : η < 1 := hηm.trans_le ((min_le_left _ _).trans (by norm_num))
      have hηC : η < C := hηm.trans_le (min_le_right _ _)
      obtain ⟨k, hk⟩ :=
        (Metric.tendsto_nhds.1 (tendsto_integral_Ioo_hilbert_core hp) η hη0).exists
      let δ₀ : ℝ := 1 / (k + 2 : ℝ)
      let M₀ : ℝ := (k + 2 : ℝ)
      have hδ₀ : 0 < δ₀ := by positivity
      have hδ₁ : δ₀ < 1 := (div_lt_one (by positivity)).2 (by linarith)
      have hM₀ : 1 < M₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      let c : ℝ := ∫ t in Ioo δ₀ M₀, t ^ (-1 / p) / (1 + t)
      have hc_gt : C - η < c := by rw [Real.dist_eq, abs_sub_lt_iff] at hk; linarith [hk.2]
      have hc_nn : 0 ≤ c := (sub_pos.2 hηC).le.trans hc_gt.le
      let L : ℝ := Real.log M₀ + Real.log δ₀⁻¹
      have hL_pos : 0 < L := add_pos (Real.log_pos hM₀) (Real.log_pos ((one_lt_inv₀ hδ₀).2 hδ₁))
      let R : ℝ := max (Real.exp (L / η)) (M₀ * δ₀⁻¹ + 2)
      have hR_exp : Real.exp (L / η) ≤ R := le_max_left _ _
      have hR_gt : 1 < R := (Real.one_lt_exp_iff.2 (div_pos hL_pos hη0)).trans_le hR_exp
      have hRM₀ : δ₀⁻¹ < R / M₀ := (lt_div_iff₀ (zero_lt_one.trans hM₀)).2
        (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      have hsub_dom : Ioo δ₀⁻¹ (R / M₀) ⊆ Ioi 0 := fun x hx ↦ lt_trans (inv_pos.2 hδ₀) hx.1
      let fFun : ℝ → 𝕜 := (Ioo (1 : ℝ) R).indicator fun y ↦ ((y ^ (-1 / p) : ℝ) : 𝕜)
      obtain ⟨hf, hfnorm⟩ := norm_hilbert_test_fn (𝕜 := 𝕜) hp hR_gt
      let f := hf.toLp fFun
      have hnorm_Hp :
          c ^ p * (Real.log (R / M₀) - Real.log δ₀⁻¹) ≤ ‖hilbertIntegralOp 𝕜 hp f‖ ^ p := by
        have hcoe := coeFn_hilbertIntegralOp hp f
        have hHf_pow :
            ‖hilbertIntegralOp 𝕜 hp f‖ ^ p = ∫ x in Ioi 0, ‖hilbertIntegralOp 𝕜 hp f x‖ ^ p :=
          lp_norm_rpow_eq_integral_posLebesgue hp0 (hilbertIntegralOp 𝕜 hp f)
        have hdom_lower :
            ∫ x in Ioo δ₀⁻¹ (R / M₀), c ^ p * x⁻¹ ≤
              ∫ x in Ioi 0, ‖hilbertIntegralOp 𝕜 hp f x‖ ^ p := by
          have hint_dom : IntegrableOn (fun x : ℝ ↦ c ^ p * x⁻¹) (Ioo δ₀⁻¹ (R / M₀)) :=
            ((ContinuousOn.integrableOn_Icc (f := fun x : ℝ ↦ x⁻¹)
              (continuousOn_id.inv₀ fun x hx ↦ by
                dsimp; linarith [hx.1, inv_pos.2 hδ₀])).mono_set Ioo_subset_Icc_self).const_mul
              (c ^ p)
          have hint_big : IntegrableOn (fun x ↦ ‖hilbertIntegralOp 𝕜 hp f x‖ ^ p) (Ioi 0) :=
            (congrArg (fun μ ↦ Integrable (fun x ↦ ‖hilbertIntegralOp 𝕜 hp f x‖ ^ p) μ)
              posLebesgueMeasure_def).mp
              (integrable_norm_rpow_posLebesgue hp0 (hilbertIntegralOp 𝕜 hp f))
          have hsub_int : ∫ x in Ioo δ₀⁻¹ (R / M₀), c ^ p * x⁻¹ ≤
              ∫ x in Ioo δ₀⁻¹ (R / M₀), ‖hilbertIntegralOp 𝕜 hp f x‖ ^ p := by
            refine setIntegral_mono_ae_restrict hint_dom (hint_big.mono_set hsub_dom) ?_
            have hcoe' : ∀ᵐ x ∂(volume.restrict (Ioo δ₀⁻¹ (R / M₀))),
                hilbertIntegralOp 𝕜 hp f x =
                  ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y := by
              have h1 := ae_restrict_of_ae (μ := posLebesgueMeasure) (s := Ioo δ₀⁻¹ (R / M₀)) hcoe
              have h2 : posLebesgueMeasure.restrict (Ioo δ₀⁻¹ (R / M₀)) =
                  volume.restrict (Ioo δ₀⁻¹ (R / M₀)) := by
                rw [posLebesgueMeasure_def, Measure.restrict_restrict measurableSet_Ioo,
                  inter_eq_left.2 hsub_dom]
              exact (congrArg (fun μ ↦ ∀ᵐ x ∂μ, hilbertIntegralOp 𝕜 hp f x =
                ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y) h2).mp h1
            filter_upwards [ae_restrict_mem measurableSet_Ioo, hcoe'] with x hx hfx
            have hx_pos : 0 < x := lt_trans (inv_pos.2 hδ₀) hx.1
            have hint_f : ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y =
                ((∫ y in Set.Ioi 0, (x + y)⁻¹ *
                  ((Ioo (1 : ℝ) R).indicator (fun y ↦ y ^ (-1 / p)) y) : ℝ) : 𝕜) := by
              rw [← integral_ofReal, setIntegral_Ioi_eq_posLebesgue,
                setIntegral_Ioi_eq_posLebesgue]
              refine integral_congr_ae ?_
              filter_upwards [hf.coeFn_toLp] with y hy
              rw [hy]
              by_cases hy_mem : y ∈ Ioo (1 : ℝ) R
              · simp only [Set.indicator_of_mem hy_mem, RCLike.ofReal_mul]
              · simp only [Set.indicator_of_notMem hy_mem, mul_zero, RCLike.ofReal_zero]
            rw [hfx, hint_f, RCLike.norm_ofReal]
            have hpt := hilbert_test_fn_pointwise_lower (p := p) hδ₀ hδ₁ hM₀ hx
            rw [mul_comm] at hpt
            have hpt_nn : 0 ≤ c * x ^ (-1 / p) := mul_nonneg hc_nn (Real.rpow_nonneg hx_pos.le _)
            have hpow_pt := Real.rpow_le_rpow hpt_nn (hpt.trans (le_abs_self _)) hp0.le
            have hx_pow : (x ^ (-1 / p)) ^ p = x⁻¹ := by
              rw [← Real.rpow_mul hx_pos.le, neg_div, neg_mul, one_div_mul_cancel hp0.ne',
                Real.rpow_neg_one]
            rw [Real.mul_rpow hc_nn (Real.rpow_nonneg hx_pos.le _), hx_pow] at hpow_pt
            exact hpow_pt
          exact hsub_int.trans (setIntegral_mono_set hint_big
            (.of_forall fun _ ↦ by positivity) (ae_of_all _ fun _ hx ↦ hsub_dom hx))
        rw [hHf_pow]
        refine le_trans ?_ hdom_lower
        rw [integral_const_mul, integral_Ioo_inv (inv_pos.2 hδ₀) hRM₀.le,
          Real.log_div (div_pos (zero_lt_one.trans hR_gt) (zero_lt_one.trans hM₀)).ne'
            (inv_pos.2 hδ₀).ne']
      have hlog_eq : Real.log (R / M₀) - Real.log δ₀⁻¹ = Real.log R - L := by
        rw [Real.log_div (zero_lt_one.trans hR_gt).ne' (zero_lt_one.trans hM₀).ne']
        dsimp only [L]; ring
      have hlog_ge : (1 - η) * Real.log R ≤ Real.log R - L := by
        have hL_le : L ≤ Real.log R * η := (div_le_iff₀ hη0).1
          (by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hR_exp)
        linarith
      have hnorm_all : c ^ p * (1 - η) * ‖f‖ ^ p ≤ ‖hilbertIntegralOp 𝕜 hp‖ ^ p * ‖f‖ ^ p := by
        have hle1 : c ^ p * ((1 - η) * Real.log R) ≤ ‖hilbertIntegralOp 𝕜 hp f‖ ^ p :=
          (mul_le_mul_of_nonneg_left hlog_ge (Real.rpow_nonneg hc_nn p)).trans
            (hlog_eq ▸ hnorm_Hp)
        have hle2 : ‖hilbertIntegralOp 𝕜 hp f‖ ^ p ≤ (‖hilbertIntegralOp 𝕜 hp‖ * ‖f‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) ((hilbertIntegralOp 𝕜 hp).le_opNorm f) hp0.le
        rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hle2
        rw [hfnorm] at hle2 ⊢
        linarith [hle1, hle2]
      have hle_c : c ^ p * (1 - η) ≤ ‖hilbertIntegralOp 𝕜 hp‖ ^ p :=
        le_of_mul_le_mul_right hnorm_all (by rw [hfnorm]; exact Real.log_pos hR_gt)
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.2 hηC.le) hc_gt.le hp0.le) (sub_nonneg.2 hη1.le)).trans hle_c
    have htend_lhs :
        Tendsto (fun η : ℝ ↦ (C - η) ^ p * (1 - η)) (nhdsWithin 0 (Ioi 0)) (𝓝 (C ^ p * 1)) := by
      have hcont : Continuous fun η : ℝ ↦ (C - η) ^ p * (1 - η) :=
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp0.le).mul
          (continuous_const.sub continuous_id)
      simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    rw [mul_one] at htend_lhs
    have hnb : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto htend_lhs (mem_of_superset
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hm_pos))) hη_bound)
  exact (Real.rpow_le_rpow_iff hC_pos.le (norm_nonneg _) hp0).1 hpow_le

end HilbertIntegralOp

/-! ### Section 2: Discrete Hilbert series operator on `ℓ^p(ℕ+)` -/

section HilbertSeriesOp

private local instance instMeasurableSpacePNatClassical : MeasurableSpace ℕ+ := ⊤

private local instance instMeasurableSingletonClassPNatClassical : MeasurableSingletonClass ℕ+ :=
  ⟨fun _ ↦ trivial⟩

private def unitIoc (n : ℕ+) : Set ℝ := Set.Ioc ((n : ℝ) - 1) (n : ℝ)

private lemma pairwise_disjoint_unitIoc :
    Pairwise fun m n ↦ Disjoint (unitIoc m) (unitIoc n) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm ((lt_or_gt_of_ne hmn).resolve_left hlt)).symm
  have hle : (m : ℝ) ≤ (n : ℝ) - 1 := by
    have : (m : ℕ) + 1 ≤ (n : ℕ) := hlt
    have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    dsimp only [unitIoc] at hx₁ hx₂
    linarith [hx₁.2, hx₂.1]

private lemma unitIoc_subset_Ioi (n : ℕ+) : unitIoc n ⊆ Ioi (0 : ℝ) := by
  intro x hx
  dsimp only [unitIoc] at hx
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  change 0 < x
  linarith [hx.1]

private lemma iUnion_unitIoc : (⋃ n : ℕ+, unitIoc n) = Ioi (0 : ℝ) := by
  ext x
  simp only [mem_iUnion, unitIoc, mem_Ioc, mem_Ioi]
  refine ⟨fun ⟨n, hn1, _⟩ ↦ by linarith [(by exact_mod_cast n.pos : (1 : ℝ) ≤ n)], fun hx ↦ ?_⟩
  refine ⟨⟨Nat.ceil x, Nat.ceil_pos.2 hx⟩, ?_, Nat.le_ceil x⟩
  by_contra hle
  have hle' : x ≤ ((Nat.ceil x - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.ceil_pos.2 hx), Nat.cast_one]; exact not_lt.1 hle
  have := Nat.ceil_le.2 hle'
  have := Nat.ceil_pos.2 hx
  omega

private lemma measurableSet_unitIoc (n : ℕ+) : MeasurableSet (unitIoc n) := measurableSet_Ioc

private lemma posLebesgueMeasure_unitIoc (n : ℕ+) : posLebesgueMeasure (unitIoc n) = 1 := by
  rw [posLebesgueMeasure_def, Measure.restrict_apply (measurableSet_unitIoc n),
    inter_eq_left.2 (unitIoc_subset_Ioi n), unitIoc, Real.volume_Ioc]
  norm_num

private def stepLift (g : ℕ+ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  if hx : 0 < x then g ⟨Nat.ceil x, Nat.ceil_pos.2 hx⟩ else 0

private lemma stepLift_eq_of_mem (g : ℕ+ → ℝ≥0∞) {n : ℕ+} {x : ℝ} (hx : x ∈ unitIoc n) :
    stepLift g x = g n := by
  have hx0 : 0 < x := unitIoc_subset_Ioi n hx
  have hceil : Nat.ceil x = (n : ℕ) := by
    rw [Nat.ceil_eq_iff n.ne_zero, Nat.cast_sub n.pos, Nat.cast_one]; exact hx
  rw [stepLift, dite_eq_left hx0]
  have hsub : (⟨Nat.ceil x, Nat.ceil_pos.2 hx0⟩ : ℕ+) = n := Subtype.ext hceil
  exact congrArg g hsub

private lemma measurable_stepLift (g : ℕ+ → ℝ≥0∞) : Measurable (stepLift g) := by
  classical
  intro s _
  have heq : stepLift g ⁻¹' s =
      (⋃ m : ℕ+, if g m ∈ s then unitIoc m else ∅) ∪
        (if (0 : ℝ≥0∞) ∈ s then (Ioi (0 : ℝ))ᶜ else ∅) := by
    ext x
    simp only [mem_preimage, mem_union, mem_iUnion]
    by_cases hx : 0 < x
    · have hx' : x ∈ ⋃ n : ℕ+, unitIoc n := by rw [iUnion_unitIoc]; exact hx
      obtain ⟨m₀, hm₀⟩ := mem_iUnion.1 hx'
      rw [stepLift_eq_of_mem g hm₀]
      have hfalse : ¬ x ∈ (if (0 : ℝ≥0∞) ∈ s then (Ioi (0 : ℝ))ᶜ else ∅) := by
        split_ifs with h0
        · simp [hx]
        · exact Set.notMem_empty _
      simp only [hfalse, or_false]
      refine ⟨fun hgm ↦ ⟨m₀, by simp only [hgm, ↓reduceIte]; exact hm₀⟩, fun ⟨m, hm⟩ ↦ ?_⟩
      split_ifs at hm with hgm
      · exact (by by_contra hne; exact (pairwise_disjoint_unitIoc hne).le_bot ⟨hm, hm₀⟩ :
          m = m₀) ▸ hgm
      · simp at hm
    · have hfalse : ¬ ∃ m : ℕ+, x ∈ (if g m ∈ s then unitIoc m else ∅) := by
        rintro ⟨m, hm⟩
        split_ifs at hm
        · exact hx (unitIoc_subset_Ioi m hm)
        · simp at hm
      rw [stepLift, dite_eq_right hx]
      simp only [hfalse, false_or]
      split_ifs with h0
      · simp [h0, not_lt.1 hx]
      · simp [h0]
  rw [heq]
  refine MeasurableSet.union (MeasurableSet.iUnion fun m ↦ ?_) ?_
  · split_ifs
    · exact measurableSet_unitIoc m
    · exact MeasurableSet.empty
  · split_ifs
    · exact measurableSet_Ioi.compl
    · exact MeasurableSet.empty

private lemma restrict_unitIoc_posLebesgue (n : ℕ+) :
    posLebesgueMeasure.restrict (unitIoc n) = volume.restrict (unitIoc n) := by
  rw [posLebesgueMeasure_def, Measure.restrict_restrict (measurableSet_unitIoc n),
    inter_eq_left.2 (unitIoc_subset_Ioi n)]

private lemma lintegral_stepLift_rpow (g : ℕ+ → ℝ≥0∞) {p : ℝ} (_hp : 0 < p) :
    ∫⁻ x, stepLift g x ^ p ∂posLebesgueMeasure = ∑' m : ℕ+, g m ^ p := by
  have h1 : ∫⁻ x, stepLift g x ^ p ∂posLebesgueMeasure =
      ∫⁻ x in ⋃ n : ℕ+, unitIoc n, stepLift g x ^ p ∂volume := by
    rw [posLebesgueMeasure_def, iUnion_unitIoc]
  rw [h1, lintegral_iUnion measurableSet_unitIoc pairwise_disjoint_unitIoc]
  refine tsum_congr fun m ↦ ?_
  have heq : Set.EqOn (fun x ↦ stepLift g x ^ p) (fun _ ↦ g m ^ p) (unitIoc m) := fun x hx ↦ by
    dsimp only
    rw [stepLift_eq_of_mem g hx]
  rw [setLIntegral_congr_fun (measurableSet_unitIoc m) heq, setLIntegral_const, unitIoc,
    Real.volume_Ioc, show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring, ENNReal.ofReal_one, mul_one]

/-- Extended-real Schur bound for the discrete Hilbert matrix `((m + n)⁻¹)` on `ℕ+`. -/
theorem eLpNorm_hilbertSeries_le {p : ℝ} (hp : 1 < p) (g : ℕ+ → ℝ≥0∞) :
    (∑' n : ℕ+, (∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * g m) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (Real.pi / Real.sin (Real.pi / p)) * (∑' m : ℕ+, g m ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let G : ℝ → ℝ≥0∞ := stepLift g
  have hG_meas : AEMeasurable G posLebesgueMeasure := (measurable_stepLift g).aemeasurable
  have hpt (n : ℕ+) {x : ℝ} (hx : x ∈ unitIoc n) :
      ∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * g m ≤
        ∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * G y ∂posLebesgueMeasure := by
    have hrow_term (m : ℕ+) :
        ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * g m ≤
          ∫⁻ y in unitIoc m, ENNReal.ofReal ((x + y)⁻¹) * G y ∂posLebesgueMeasure := by
      have hconst : ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * g m =
          ∫⁻ _ in unitIoc m, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * g m
            ∂posLebesgueMeasure := by
        rw [setLIntegral_const, posLebesgueMeasure_unitIoc, mul_one]
      rw [hconst]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitIoc m)] with y hy
      have hy_pos : 0 < y := unitIoc_subset_Ioi m hy
      have hx_pos : 0 < x := unitIoc_subset_Ioi n hx
      have hle_sum : x + y ≤ (m : ℝ) + (n : ℝ) := by
        dsimp only [unitIoc] at hx hy
        linarith [hx.2, hy.2]
      have hinv : ((m : ℝ) + (n : ℝ))⁻¹ ≤ (x + y)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact hle_sum
      dsimp only [G]
      rw [stepLift_eq_of_mem g hy]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) le_rfl
    calc ∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * g m
        ≤ ∑' m : ℕ+, ∫⁻ y in unitIoc m, ENNReal.ofReal ((x + y)⁻¹) * G y ∂posLebesgueMeasure :=
          _root_.tsum_le_tsum hrow_term
      _ = ∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * G y ∂posLebesgueMeasure := by
          have h1 : ∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * G y ∂posLebesgueMeasure =
              ∫⁻ y in ⋃ m : ℕ+, unitIoc m, ENNReal.ofReal ((x + y)⁻¹) * G y ∂volume := by
            rw [posLebesgueMeasure_def, iUnion_unitIoc]
          rw [h1, lintegral_iUnion measurableSet_unitIoc pairwise_disjoint_unitIoc]
          refine tsum_congr fun m ↦ ?_
          rw [restrict_unitIoc_posLebesgue m]
  have hsum_le :
      ∑' n : ℕ+, (∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * g m) ^ p ≤
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * G y ∂posLebesgueMeasure) ^ p
          ∂posLebesgueMeasure := by
    have h1 : ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * G y ∂posLebesgueMeasure) ^ p
          ∂posLebesgueMeasure = ∫⁻ x in ⋃ n : ℕ+, unitIoc n,
          (∫⁻ y, ENNReal.ofReal ((x + y)⁻¹) * G y ∂posLebesgueMeasure) ^ p ∂volume := by
      rw [posLebesgueMeasure_def, iUnion_unitIoc]
    rw [h1, lintegral_iUnion measurableSet_unitIoc pairwise_disjoint_unitIoc]
    refine _root_.tsum_le_tsum fun n ↦ ?_
    have hconst : (∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * g m) ^ p =
        ∫⁻ _ in unitIoc n, (∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * g m) ^ p
          ∂posLebesgueMeasure := by
      rw [setLIntegral_const, posLebesgueMeasure_unitIoc, mul_one]
    rw [hconst, ← restrict_unitIoc_posLebesgue n]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitIoc n)] with x hx
    exact ENNReal.rpow_le_rpow (hpt n hx) hp0.le
  have hmain := eLpNorm_hilbertIntegralOp_le hp hG_meas
  rw [lintegral_stepLift_rpow g hp0] at hmain
  exact (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans hmain

private lemma tsum_enorm_rpow_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) :
    (∑' m : ℕ+, ‖a m‖ₑ ^ p) ^ (1 / p) = ‖a‖ₑ := by
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [← lp.eLpNorm_count a, eLpNorm_count_eq_tsum hpe0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]

/-- `ℓ^p(ℕ+)` extended-real bound for `n ↦ ∑' m : ℕ+, ((m + n)⁻¹ : 𝕜) * a m`. -/
lemma hilbertSeries_tsum_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) :
    (∑' n : ℕ+, ‖∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (Real.pi / Real.sin (Real.pi / p)) * ‖a‖ₑ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmono :
      (∑' n : ℕ+, ‖∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m‖ₑ ^ p) ^ (1 / p) ≤
        (∑' n : ℕ+, (∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * ‖a m‖ₑ) ^ p) ^
          (1 / p) := by
    refine ENNReal.rpow_le_rpow (_root_.tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow ?_ hp0.le)
      (by positivity)
    refine eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun m ↦ ?_)
    rw [eNorm_mul, norm_ofReal_inv_add (by exact_mod_cast m.pos) (by exact_mod_cast n.pos)]
  exact hmono.trans ((eLpNorm_hilbertSeries_le hp fun m ↦ ‖a m‖ₑ).trans_eq
    (by rw [tsum_enorm_rpow_lp hp0 a]))

/-- Summability of `m ↦ (((m : ℝ) + (n : ℝ))⁻¹ : 𝕜) * a m` for every `a ∈ ℓ^p(ℕ+)` (`1 < p`). -/
theorem summable_hilbertSeriesOp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) (n : ℕ+) :
    Summable fun m : ℕ+ ↦ ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbound := (eLpNorm_hilbertSeries_le hp fun m ↦ ‖a m‖ₑ).trans_eq
    (by rw [tsum_enorm_rpow_lp hp0 a])
  have hlt :
      ∑' n' : ℕ+, (∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n' : ℝ))⁻¹) * ‖a m‖ₑ) ^ p < ∞ := by
    have hpow := hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
    rwa [ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp0)] at hpow
  have hterm : (∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * ‖a m‖ₑ) ^ p < ∞ :=
    (le_tsum _ n).trans_lt hlt
  have hsum_lt : ∑' m : ℕ+, ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * ‖a m‖ₑ < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos hp0).1 hterm
  have heq : (fun m : ℕ+ ↦ ‖((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m‖ₑ) =
      fun m : ℕ+ ↦ ENNReal.ofReal (((m : ℝ) + (n : ℝ))⁻¹) * ‖a m‖ₑ := by
    ext m
    rw [eNorm_mul, norm_ofReal_inv_add (by exact_mod_cast m.pos) (by exact_mod_cast n.pos)]
  refine Summable.of_norm (tsum_eNorm_ne_top_iff_summable_norm.1 ?_)
  rw [heq]
  exact hsum_lt.ne

/-- `ℓ^p(ℕ+)` membership of `n ↦ ∑' m : ℕ+, ((m + n)⁻¹ : 𝕜) * a m` (`1 < p`). -/
lemma memℓp_hilbertSeries {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) :
    Memℓp (fun n : ℕ+ ↦ ∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m)
      (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [memℓp_iff_eLpNorm_count_lt_top hpe0, eLpNorm_count_eq_tsum hpe0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  exact (hilbertSeries_tsum_le hp a).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

/-- **Classical discrete Hilbert series operator**
`(H̃ a)_n = ∑' m : ℕ+, (((m : ℝ) + (n : ℝ))⁻¹ : 𝕜) * a m` on `ℓ^p(ℕ+)` for `1 < p < ∞`. -/
def hilbertSeriesOp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p) →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p) :=
  let C : ℝ := Real.pi / Real.sin (Real.pi / p)
  have hC : 0 ≤ C := div_nonneg Real.pi_pos.le (TauCeti.sin_pi_div_pos hp).le
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ ∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m,
        memℓp_hilbertSeries hp a⟩
      map_add' a b := by
        ext n
        change (∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * (a + b) m) =
          (∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m) +
            (∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * b m)
        rw [← (summable_hilbertSeriesOp hp a n).tsum_add (summable_hilbertSeriesOp hp b n)]
        refine tsum_congr fun m ↦ ?_
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' c a := by
        ext n
        change (∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * (c • a) m) =
          c * (∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m)
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    C fun a ↦ by
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
      let y : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p) :=
        ⟨fun n ↦ ∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m, memℓp_hilbertSeries hp a⟩
      change ‖y‖ ≤ C * ‖a‖
      rw [← toReal_eNorm, ← ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg a))]
      refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_mul hC, ofReal_norm, ← lp.eLpNorm_count y,
        eLpNorm_count_eq_tsum hpe0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
      exact hilbertSeries_tsum_le hp a

/-- Coordinate evaluation of `PaperLib.MeasureTheory.hilbertSeriesOp`. -/
@[simp]
theorem hilbertSeriesOp_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (a : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) (n : ℕ+) :
    hilbertSeriesOp 𝕜 hp a n = ∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m := by rfl

/-- Upper operator norm bound `‖hilbertSeriesOp 𝕜 hp‖ ≤ π / sin (π / p)`. -/
theorem norm_hilbertSeriesOp_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    ‖hilbertSeriesOp 𝕜 hp‖ ≤ Real.pi / Real.sin (Real.pi / p) := by
  unfold hilbertSeriesOp
  exact LinearMap.mkContinuous_norm_le _
    (div_nonneg Real.pi_pos.le (TauCeti.sin_pi_div_pos hp).le) _

private def pnatSuccEquiv : ℕ ≃ ℕ+ where
  toFun := Nat.succPNat
  invFun n := (n : ℕ) - 1
  left_inv k := by simp [Nat.succPNat]
  right_inv n := Subtype.ext (by change (n : ℕ) - 1 + 1 = (n : ℕ); have := n.pos; omega)

private lemma summable_pnat_rpow_inv {s : ℝ} (hs : 1 < s) :
    Summable fun m : ℕ+ ↦ (m : ℝ) ^ (-s) := by
  have hnat : Summable fun m : ℕ ↦ (m : ℝ) ^ (-s) :=
    (Real.summable_nat_rpow_inv.2 hs).congr fun m ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]
  exact hnat.comp_injective Subtype.val_injective

private lemma hilbert_series_integral_lower {p δ : ℝ} (hp : 1 < p) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ (p - 1) / 2) (n : ℕ+) :
    (Real.pi / Real.sin (Real.pi * (1 - (1 + δ) / p))) * (n : ℝ) ^ (-(1 + δ) / p) ≤
      (∑' m : ℕ+, ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p)) +
        (2 * p.conjExponent) / (n : ℝ) := by
  let q := p.conjExponent
  let s := 1 - (1 + δ) / p
  change (Real.pi / Real.sin (Real.pi * s)) * (n : ℝ) ^ (-(1 + δ) / p) ≤
    (∑' m : ℕ+, ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p)) + (2 * q) / (n : ℝ)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hs_ge : 1 / (2 * q) ≤ s := by
    have hinv : 1 / q = 1 - 1 / p := by
      have := hpq.inv_add_inv_eq_one
      rw [one_div, one_div]
      linarith
    have hs_eq : s = 1 / q - δ / p := by dsimp [s]; rw [hinv]; ring
    have hδp : δ / p ≤ 1 / (2 * q) := by
      have hdiv_eq : (p - 1) / (2 * p) = 1 / (2 * q) := by
        have h1 : (p - 1) / p = 1 - 1 / p := by field_simp
        rw [show (p - 1) / (2 * p) = ((p - 1) / p) / 2 by ring, h1, ← hinv]
        ring
      calc δ / p ≤ ((p - 1) / 2) / p := div_le_div_of_nonneg_right hδ1 hp0.le
        _ = (p - 1) / (2 * p) := by ring
        _ = 1 / (2 * q) := hdiv_eq
    have hq_diff : 1 / q - 1 / (2 * q) = 1 / (2 * q) := by ring
    linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hs1 : s < 1 := by
    dsimp [s]
    linarith [div_pos (by linarith : 0 < 1 + δ) hp0]
  have hexp : s - 1 = -(1 + δ) / p := by dsimp [s]; ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (s - 1) / (y + n)) (Ioi 0) :=
    TauCeti.integrableOn_rpow_div_add s n hs0 hs1 hn_pos
  have hval : ∫ y in Ioi (0 : ℝ), y ^ (s - 1) / (y + n) =
      (n : ℝ) ^ (s - 1) * (Real.pi / Real.sin (Real.pi * s)) :=
    TauCeti.integral_rpow_div_add s n hs0 hs1 hn_pos
  have hsplit : ∫ y in Ioi (0 : ℝ), y ^ (s - 1) / (y + n) =
      (∫ y in Ioc (0 : ℝ) 1, y ^ (s - 1) / (y + n)) +
        ∫ y in Ioi (1 : ℝ), y ^ (s - 1) / (y + n) := by
    have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set (fun y hy ↦ hy.1)) (hint.mono_set (fun y hy ↦ zero_lt_one.trans hy))]
  have hIoc_le : ∫ y in Ioc (0 : ℝ) 1, y ^ (s - 1) / (y + n) ≤ (2 * q) / (n : ℝ) := by
    have hint_rpow : IntervalIntegrable (fun y : ℝ ↦ (n : ℝ)⁻¹ * y ^ (s - 1)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).const_mul _
    have hint_rpow_ioc : IntegrableOn (fun y : ℝ ↦ (n : ℝ)⁻¹ * y ^ (s - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint_rpow
    have hle1 : ∫ y in Ioc (0 : ℝ) 1, y ^ (s - 1) / (y + n) ≤
        ∫ y in Ioc (0 : ℝ) 1, (n : ℝ)⁻¹ * y ^ (s - 1) := by
      refine setIntegral_mono_ae_restrict (hint.mono_set fun _ hy ↦ hy.1) hint_rpow_ioc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := hy.1
      rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy0.le _)
      rw [inv_le_inv₀ (by positivity) hn_pos]
      linarith
    have hval1 : ∫ y in Ioc (0 : ℝ) 1, (n : ℝ)⁻¹ * y ^ (s - 1) = (n : ℝ)⁻¹ * (1 / s) := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < s - 1)), sub_add_cancel, Real.one_rpow,
        Real.zero_rpow hs0.ne', sub_zero, one_div]
    have h1s_le : 1 / s ≤ 2 * q := by
      rw [div_le_iff₀ hs0]
      have := mul_le_mul_of_nonneg_right hs_ge (by positivity : 0 ≤ 2 * q)
      simpa [mul_comm s (2 * q)] using (by linarith [show 1 / (2 * q) * (2 * q) = 1 by field_simp])
    rw [hval1] at hle1
    rw [div_eq_mul_inv, mul_comm (2 * q)]
    exact hle1.trans (mul_le_mul_of_nonneg_left h1s_le (inv_nonneg.2 hn_pos.le))
  let J : ℕ+ → Set ℝ := fun m ↦ Set.Ioc (m : ℝ) ((m : ℝ) + 1)
  have hJ_disj : Pairwise fun m₁ m₂ ↦ Disjoint (J m₁) (J m₂) := by
    intro m₁ m₂ hm
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact (this hm.symm ((lt_or_gt_of_ne hm).resolve_left hlt)).symm
    have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
    exact Set.disjoint_left.2 fun y hy₁ hy₂ ↦ by linarith [hy₁.2, hy₂.1]
  have hJ_union : (⋃ m : ℕ+, J m) = Ioi (1 : ℝ) := by
    ext y
    have hy_mem : y ∈ Ioi (1 : ℝ) ↔ y - 1 ∈ Ioi (0 : ℝ) := by simp
    rw [hy_mem, ← iUnion_unitIoc, mem_iUnion, mem_iUnion]
    refine exists_congr fun m ↦ ?_
    dsimp only [J, unitIoc]
    simp only [mem_Ioc]
    exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hIoi1_le : ∫ y in Ioi (1 : ℝ), y ^ (s - 1) / (y + n) ≤
      ∑' m : ℕ+, ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p) := by
    have hint1 : IntegrableOn (fun y : ℝ ↦ y ^ (s - 1) / (y + n)) (Ioi 1) :=
      hint.mono_set fun y hy ↦ zero_lt_one.trans hy
    rw [← hJ_union, integral_iUnion (fun _ ↦ measurableSet_Ioc) hJ_disj (by rwa [hJ_union])]
    have hterm (m : ℕ+) :
        ∫ y in J m, y ^ (s - 1) / (y + n) ≤
          ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast m.pos
      have hsub : J m ⊆ Ioi 0 := fun y hy ↦ hm_pos.trans hy.1
      have hconst : ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p) =
          ∫ _ in J m, ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        dsimp only [J]
        rw [Real.volume_Ioc, show (m : ℝ) + 1 - (m : ℝ) = 1 by ring,
          ENNReal.toReal_ofReal zero_le_one, one_mul]
      rw [hconst]
      refine setIntegral_mono_ae_restrict (hint.mono_set hsub) (integrableOn_const (by
        dsimp only [J]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy_pos : 0 < y := hm_pos.trans hy.1
      rw [div_eq_mul_inv, mul_comm, hexp]
      refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hy_pos.le _) (by positivity)
      · rw [inv_le_inv₀ (by positivity) (by positivity)]
        linarith [hy.1]
      · exact Real.rpow_le_rpow_of_nonpos hm_pos hy.1.le (by
          rw [neg_div]
          exact neg_nonpos.2 (div_nonneg (by linarith) hp0.le))
    have hsum_rhs : Summable fun m : ℕ+ ↦ ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p) := by
      have hpow_sum : Summable fun m : ℕ+ ↦ (m : ℝ) ^ (-(1 + (1 + δ) / p)) :=
        summable_pnat_rpow_inv (by linarith [div_pos (by linarith : 0 < 1 + δ) hp0])
      refine hpow_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast m.pos
      have h1 : ((m : ℝ) + (n : ℝ))⁻¹ ≤ (m : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) hm_pos]
        linarith [hn_pos]
      calc ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p)
          ≤ (m : ℝ)⁻¹ * (m : ℝ) ^ (-(1 + δ) / p) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hm_pos.le _)
        _ = (m : ℝ) ^ (-(1 + (1 + δ) / p)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]
            congr 1
            ring
    have hsum_lhs : Summable fun m : ℕ+ ↦ ∫ y in J m, y ^ (s - 1) / (y + n) := by
      refine hsum_rhs.of_nonneg_of_le (fun m ↦ setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_)
        hterm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast m.pos
      have hy_pos : 0 < y := hm_pos.trans hy.1
      positivity
    exact hsum_lhs.tsum_le_tsum hterm hsum_rhs
  have hle_total : ∫ y in Ioi (0 : ℝ), y ^ (s - 1) / (y + n) ≤
      (∑' m : ℕ+, ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p)) + (2 * q) / (n : ℝ) := by
    rw [hsplit, add_comm]
    exact add_le_add hIoi1_le hIoc_le
  rw [hval, hexp, mul_comm] at hle_total
  exact hle_total

private def hilbertWeightSeq (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) :
    lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p) :=
  ⟨fun n : ℕ+ ↦ (((2 * p.conjExponent) / (n : ℝ) : ℝ) : 𝕜), by
    change Memℓp _ (ENNReal.ofReal p)
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hq0 : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
    rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0),
      ENNReal.toReal_ofReal hp0.le]
    have heq : (fun n : ℕ+ ↦ ‖(((2 * p.conjExponent) / (n : ℝ) : ℝ) : 𝕜)‖ ^ p) =
        fun n : ℕ+ ↦ (2 * p.conjExponent) ^ p * (n : ℝ) ^ (-p) := by
      ext n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast n.pos
      rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity), div_eq_mul_inv,
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hn_pos.le,
        ← Real.rpow_neg hn_pos.le]
    rw [heq]; exact (summable_pnat_rpow_inv hp).mul_left _⟩

private lemma hilbertWeightSeq_apply (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) (n : ℕ+) :
    hilbertWeightSeq 𝕜 hp n = (((2 * p.conjExponent) / (n : ℝ) : ℝ) : 𝕜) := rfl

private def hilbertTestSeq (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) (δ : ℝ)
    (hδ0 : 0 < δ) : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p) :=
  ⟨fun m : ℕ+ ↦ (((m : ℝ) ^ (-(1 + δ) / p) : ℝ) : 𝕜), by
    change Memℓp _ (ENNReal.ofReal p)
    have hp0 : 0 < p := zero_lt_one.trans hp
    rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0),
      ENNReal.toReal_ofReal hp0.le]
    have heq : (fun m : ℕ+ ↦ ‖(((m : ℝ) ^ (-(1 + δ) / p) : ℝ) : 𝕜)‖ ^ p) =
        fun m : ℕ+ ↦ (m : ℝ) ^ (-(1 + δ)) := by
      ext m
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast m.pos
      rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hm_pos.le _),
        ← Real.rpow_mul hm_pos.le, div_mul_cancel₀ _ hp0.ne']
    rw [heq]; exact summable_pnat_rpow_inv (by linarith)⟩

private lemma hilbertTestSeq_apply (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp : 1 < p) (δ : ℝ)
    (hδ0 : 0 < δ) (m : ℕ+) :
    hilbertTestSeq 𝕜 hp δ hδ0 m = (((m : ℝ) ^ (-(1 + δ) / p) : ℝ) : 𝕜) := rfl

private lemma hilbertSeriesOp_delta_bound (𝕜 : Type*) [RCLike 𝕜] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < (p - 1) / 2) :
    Real.pi / Real.sin (Real.pi * (1 - (1 + δ) / p)) ≤
      ‖hilbertSeriesOp 𝕜 hp‖ + ‖hilbertWeightSeq 𝕜 hp‖ / ‖hilbertTestSeq 𝕜 hp δ hδ0‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_pos_enn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hq0 : 0 < p.conjExponent := (Real.HolderConjugate.conjExponent hp).symm.pos
  let s := 1 - (1 + δ) / p
  let Cδ := Real.pi / Real.sin (Real.pi * s)
  have hs0 : 0 < s := by have : (1 + δ) / p < 1 := (div_lt_one hp0).2 (by linarith); linarith
  have hs1 : s < 1 := by dsimp [s]; linarith [div_pos (by linarith : 0 < 1 + δ) hp0]
  have hsin_pos : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0)
      ((mul_lt_iff_lt_one_right Real.pi_pos).2 hs1)
  have hCδ_nn : 0 ≤ Cδ := div_nonneg Real.pi_pos.le hsin_pos.le
  have hpt (n : ℕ+) :
      ‖(Cδ : 𝕜) • hilbertTestSeq 𝕜 hp δ hδ0 n‖ ≤
        ‖hilbertSeriesOp 𝕜 hp (hilbertTestSeq 𝕜 hp δ hδ0) n‖ + ‖hilbertWeightSeq 𝕜 hp n‖ := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hlhs : ‖(Cδ : 𝕜) • hilbertTestSeq 𝕜 hp δ hδ0 n‖ = Cδ * (n : ℝ) ^ (-(1 + δ) / p) := by
      rw [hilbertTestSeq_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hCδ_nn,
        RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hrhs1 : ∑' m : ℕ+, ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p) ≤
        ‖hilbertSeriesOp 𝕜 hp (hilbertTestSeq 𝕜 hp δ hδ0) n‖ := by
      rw [hilbertSeriesOp_apply]
      have hsum_real :
          Summable fun m : ℕ+ ↦ ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p) := by
        refine (summable_hilbertSeriesOp hp (hilbertTestSeq 𝕜 hp δ hδ0) n).norm.congr fun m ↦ ?_
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast m.pos
        rw [hilbertTestSeq_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
          RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
      have heq_sum :
          ∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * hilbertTestSeq 𝕜 hp δ hδ0 m =
            ((∑' m : ℕ+, ((m : ℝ) + (n : ℝ))⁻¹ * (m : ℝ) ^ (-(1 + δ) / p) : ℝ) : 𝕜) := by
        have hmap := (RCLike.ofRealCLM (K := 𝕜)).map_tsum hsum_real
        simpa only [hilbertTestSeq_apply, RCLike.ofRealCLM_apply, RCLike.ofReal_mul] using
          hmap.symm
      rw [heq_sum, RCLike.norm_ofReal]
      exact le_abs_self _
    have hrhs2 : ‖hilbertWeightSeq 𝕜 hp n‖ = (2 * p.conjExponent) / (n : ℝ) := by
      rw [hilbertWeightSeq_apply, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    rw [hlhs, hrhs2]
    dsimp only [Cδ, s]
    exact (hilbert_series_integral_lower hp hδ0 hδ1.le n).trans (add_le_add hrhs1 le_rfl)
  have hnorm_ineq :
      Cδ * ‖hilbertTestSeq 𝕜 hp δ hδ0‖ ≤
        ‖hilbertSeriesOp 𝕜 hp (hilbertTestSeq 𝕜 hp δ hδ0)‖ + ‖hilbertWeightSeq 𝕜 hp‖ := by
    have h1 : ‖(Cδ : 𝕜) • hilbertTestSeq 𝕜 hp δ hδ0‖ ≤
        ‖lp.toNorm (hilbertSeriesOp 𝕜 hp (hilbertTestSeq 𝕜 hp δ hδ0)) +
          lp.toNorm (hilbertWeightSeq 𝕜 hp)‖ := by
      refine lp.norm_mono hp_pos_enn fun n ↦ ?_
      have hto (x : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)) : lp.toNorm x n = ‖x n‖ := rfl
      rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, hto, hto,
        Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hpt n
    have h2 : ‖lp.toNorm (hilbertSeriesOp 𝕜 hp (hilbertTestSeq 𝕜 hp δ hδ0)) +
          lp.toNorm (hilbertWeightSeq 𝕜 hp)‖ ≤
        ‖hilbertSeriesOp 𝕜 hp (hilbertTestSeq 𝕜 hp δ hδ0)‖ + ‖hilbertWeightSeq 𝕜 hp‖ :=
      (norm_add_le _ _).trans_eq (by rw [lp.norm_toNorm, lp.norm_toNorm])
    have hsm : ‖(Cδ : 𝕜) • hilbertTestSeq 𝕜 hp δ hδ0‖ = Cδ * ‖hilbertTestSeq 𝕜 hp δ hδ0‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hCδ_nn]
    exact hsm ▸ h1.trans h2
  have ha_ge_one : 1 ≤ ‖hilbertTestSeq 𝕜 hp δ hδ0‖ := by
    have h1 := lp.norm_apply_le_norm hp_pos_enn (hilbertTestSeq 𝕜 hp δ hδ0) (1 : ℕ+)
    have ha1 : ‖hilbertTestSeq 𝕜 hp δ hδ0 (1 : ℕ+)‖ = 1 := by
      rw [hilbertTestSeq_apply]; simp
    exact ha1 ▸ h1
  have ha_pos : 0 < ‖hilbertTestSeq 𝕜 hp δ hδ0‖ := lt_of_lt_of_le zero_lt_one ha_ge_one
  have hdiv := div_le_div_of_nonneg_right
    (hnorm_ineq.trans (add_le_add ((hilbertSeriesOp 𝕜 hp).le_opNorm _) le_rfl)) ha_pos.le
  rw [mul_div_cancel_right₀ _ ha_pos.ne', add_div, mul_div_cancel_right₀ _ ha_pos.ne'] at hdiv
  exact hdiv

/-- **Exact operator norm of the discrete Hilbert series operator**:
`‖hilbertSeriesOp 𝕜 hp‖ = Real.pi / Real.sin (Real.pi / p)` for all `1 < p`. -/
theorem norm_hilbertSeriesOp_eq (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    ‖hilbertSeriesOp 𝕜 hp‖ = Real.pi / Real.sin (Real.pi / p) := by
  refine le_antisymm (norm_hilbertSeriesOp_le hp) ?_
  have hp0 : 0 < p := zero_lt_one.trans hp
  let C := Real.pi / Real.sin (Real.pi / p)
  have htend_norm : Tendsto (fun δ : ℝ ↦ if h : 0 < δ then ‖hilbertTestSeq 𝕜 hp δ h‖ else 1)
      (nhdsWithin 0 (Ioi 0)) atTop := by
    rw [tendsto_atTop]
    intro M
    let M' : ℝ := max M 1
    obtain ⟨K, hK⟩ := (tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop
      (M' ^ p + 1)).exists
    let S : ℝ := ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ)⁻¹
    have hS_gt : M' ^ p + 1 ≤ S := by simpa [S, one_div] using hK
    let fsum : ℝ → ℝ := fun δ ↦ ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ))
    have hfsum_cont : Continuous fsum := continuous_finsetSum _ fun k _ ↦
        (Real.continuous_const_rpow (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)).comp
          (continuous_const.add continuous_id).neg
    have hev_sum : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), M' ^ p < fsum δ := by
      have ht := hfsum_cont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
      rw [ContinuousWithinAt, show fsum 0 = S from by
        simp only [fsum, S, add_zero, Real.rpow_neg_one]] at ht
      exact ht (Ioi_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hev_sum] with δ (hδ0 : 0 < δ) hδ_sum
    rw [dite_eq_left hδ0]
    have hpow_le : fsum δ ≤ ‖hilbertTestSeq 𝕜 hp δ hδ0‖ ^ p := by
      have hnorm_pow := lp.norm_rpow_eq_tsum (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0)
        (hilbertTestSeq 𝕜 hp δ hδ0)
      rw [ENNReal.toReal_ofReal hp0.le] at hnorm_pow
      rw [hnorm_pow]
      let sK : Finset ℕ+ := (Finset.range K).map ⟨pnatSuccEquiv, pnatSuccEquiv.injective⟩
      have heq_sum : fsum δ = ∑ m ∈ sK, ‖hilbertTestSeq 𝕜 hp δ hδ0 m‖ ^ p := by
        dsimp only [fsum, sK]
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ)) = ‖hilbertTestSeq 𝕜 hp δ hδ0 k.succPNat‖ ^ p
        rw [hilbertTestSeq_apply, RCLike.norm_ofReal,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne']
        rfl
      rw [heq_sum]
      have hsum_p := (lp.memℓp (hilbertTestSeq 𝕜 hp δ hδ0)).summable
        (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0)
      rw [ENNReal.toReal_ofReal hp0.le] at hsum_p
      exact hsum_p.sum_le_tsum sK (fun _ _ ↦ by positivity)
    exact (le_max_left M 1).trans
      ((Real.rpow_lt_rpow_iff (by positivity) (norm_nonneg _) hp0).1
        (hδ_sum.trans_le hpow_le)).le
  have htend_rhs :
      Tendsto (fun δ : ℝ ↦ ‖hilbertSeriesOp 𝕜 hp‖ +
        ‖hilbertWeightSeq 𝕜 hp‖ / if h : 0 < δ then ‖hilbertTestSeq 𝕜 hp δ h‖ else 1)
        (nhdsWithin 0 (Ioi 0)) (𝓝 ‖hilbertSeriesOp 𝕜 hp‖) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop htend_norm)
  have htend_lhs :
      Tendsto (fun δ : ℝ ↦ Real.pi / Real.sin (Real.pi * (1 - (1 + δ) / p)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 C) := by
    have hcont :
        ContinuousAt (fun δ : ℝ ↦ Real.pi / Real.sin (Real.pi * (1 - (1 + δ) / p))) 0 := by
      refine ContinuousAt.div continuousAt_const (Real.continuous_sin.continuousAt.comp ?_) ?_
      · fun_prop
      · simp only [add_zero, mul_one_sub, Real.sin_pi_sub, mul_one_div]
        exact (TauCeti.sin_pi_div_pos hp).ne'
    simpa only [C, add_zero, mul_one_sub, Real.sin_pi_sub, mul_one_div] using
      (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  have hnb : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      Real.pi / Real.sin (Real.pi * (1 - (1 + δ) / p)) ≤
        ‖hilbertSeriesOp 𝕜 hp‖ +
          ‖hilbertWeightSeq 𝕜 hp‖ / if h : 0 < δ then ‖hilbertTestSeq 𝕜 hp δ h‖ else 1 := by
    filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : 0 < (p - 1) / 2))]
      with δ (hδ0 : 0 < δ) hδ1
    simpa only [dite_eq_left hδ0] using hilbertSeriesOp_delta_bound 𝕜 hp hδ0 hδ1
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hev

end HilbertSeriesOp

/-! ### Section 3: Concrete `p = 2` witnesses and `p = 1` sharpness -/

section Witnesses

local instance instFactOneLeOfRealTwo : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩

/-- Concrete `p = 2` witness: continuous Hilbert integral operator on `L²(0, ∞)` has norm `π`. -/
theorem norm_hilbertIntegralOp_two (𝕜 : Type*) [RCLike 𝕜] :
    ‖hilbertIntegralOp 𝕜 (p := 2) (by norm_num)‖ = Real.pi := by
  rw [norm_hilbertIntegralOp_eq, Real.sin_pi_div_two, div_one]

/-- Concrete `p = 2` witness: discrete Hilbert series operator on `ℓ²(ℕ+)` has norm `π`. -/
theorem norm_hilbertSeriesOp_two (𝕜 : Type*) [RCLike 𝕜] :
    ‖hilbertSeriesOp 𝕜 (p := 2) (by norm_num)‖ = Real.pi := by
  rw [norm_hilbertSeriesOp_eq, Real.sin_pi_div_two, div_one]

/-- Non-triviality witness: `hilbertIntegralOp 𝕜 (p := 2) ≠ 0`. -/
theorem hilbertIntegralOp_two_ne_zero (𝕜 : Type*) [RCLike 𝕜] :
    hilbertIntegralOp 𝕜 (p := 2) (by norm_num) ≠ 0 :=
  fun h0 ↦ Real.pi_pos.ne (by simpa [h0] using norm_hilbertIntegralOp_two 𝕜)

/-- Non-triviality witness: `hilbertSeriesOp 𝕜 (p := 2) ≠ 0`. -/
theorem hilbertSeriesOp_two_ne_zero (𝕜 : Type*) [RCLike 𝕜] :
    hilbertSeriesOp 𝕜 (p := 2) (by norm_num) ≠ 0 :=
  fun h0 ↦ Real.pi_pos.ne (by simpa [h0] using norm_hilbertSeriesOp_two 𝕜)

/-- Sharpness at `p = 1` (continuous): the indicator `1_{(1, 2]}` lies in `L¹(0, ∞)`, yet
`x ↦ ∫ y in Ioi 0, ((x + y)⁻¹ : 𝕜) * 1_{(1, 2]}(y)` does not belong to `L¹(0, ∞)`. -/
theorem not_memLp_one_hilbertIntegral (𝕜 : Type*) [RCLike 𝕜] :
    ¬ MemLp (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        (((x + y)⁻¹ : ℝ) : 𝕜) * ((Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : 𝕜)) y))
      1 posLebesgueMeasure := by
  intro hmem
  rw [memLp_one_iff_integrable] at hmem
  have hnot_inv : ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi 2) := by
    have hiff := integrableOn_Ioi_rpow_iff (t := (2 : ℝ)) (s := -1) (by norm_num)
    simpa [Real.rpow_neg_one] using hiff.not.2 (lt_irrefl (-1 : ℝ))
  have hdom : IntegrableOn (fun x : ℝ ↦ (2 : ℝ)⁻¹ * x⁻¹) (Ioi 2) := by
    have hsub : Ioi (2 : ℝ) ⊆ Ioi 0 := fun _ hx ↦ zero_lt_two.trans hx
    have hnorm_sub : IntegrableOn (fun x : ℝ ↦ ‖∫ y in Set.Ioi (0 : ℝ),
        (((x + y)⁻¹ : ℝ) : 𝕜) * ((Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : 𝕜)) y)‖) (Ioi 2) :=
      hmem.norm.mono_measure (posLebesgueMeasure_def ▸ Measure.restrict_mono hsub le_rfl)
    refine hnorm_sub.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 2 < x)
    have hx0 : 0 < x := zero_lt_two.trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hx0.le))]
    have heq_int : ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) *
        ((Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : 𝕜)) y) =
        ((∫ y in Set.Ioc (1 : ℝ) 2, (x + y)⁻¹ : ℝ) : 𝕜) := by
      have hsub12 : Set.Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun y hy ↦ zero_lt_one.trans hy.1
      rw [← integral_ofReal, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext y
      by_cases hy : y ∈ Set.Ioc (1 : ℝ) 2
      · simp [hy, hsub12 hy]
      · by_cases hy' : y ∈ Set.Ioi (0 : ℝ) <;> simp [hy, hy']
    rw [heq_int, RCLike.norm_ofReal, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
      fun y hy ↦ by have : 0 < y := zero_lt_one.trans hy.1; positivity)]
    have h12_ge : (x + 2)⁻¹ ≤ ∫ y in Set.Ioc (1 : ℝ) 2, (x + y)⁻¹ := by
      have hconst : (x + 2)⁻¹ = ∫ _ in Set.Ioc (1 : ℝ) 2, (x + 2)⁻¹ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc]; norm_num
      rw [hconst]
      refine setIntegral_mono_ae_restrict (integrableOn_const (by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_ ?_
      · refine ContinuousOn.integrableOn_Icc (fun y hy ↦ ?_) |>.mono_set Ioc_subset_Icc_self
        exact ((continuousAt_const.add continuousAt_id).inv₀
          (by dsimp; linarith [hy.1, hx])).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [inv_le_inv₀ (by linarith [hy.1, hx]) (by linarith [hy.1])]; linarith [hy.2]
    have h2x : (2 : ℝ)⁻¹ * x⁻¹ ≤ (x + 2)⁻¹ := by
      rw [← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]; linarith
    exact h2x.trans h12_ge
  exact hnot_inv ((hdom.const_mul (2 : ℝ)).congr (ae_of_all _ fun x ↦ by ring))

/-- Sharpness at `p = 1` (continuous operator): there exists no bounded linear operator on
`L¹(0, ∞)` represented a.e. by the Hilbert integral kernel `(x + y)⁻¹`. -/
theorem not_exists_hilbertIntegralOp_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ T : Lp 𝕜 1 posLebesgueMeasure →L[𝕜] Lp 𝕜 1 posLebesgueMeasure,
      ∀ f : Lp 𝕜 1 posLebesgueMeasure, (T f : ℝ → 𝕜) =ᵐ[posLebesgueMeasure]
          fun x ↦ ∫ y in Set.Ioi (0 : ℝ), (((x + y)⁻¹ : ℝ) : 𝕜) * f y := by
  rintro ⟨T, hT⟩
  have hsub12 : Set.Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun y hy ↦ zero_lt_one.trans hy.1
  have hvol12 : posLebesgueMeasure (Set.Ioc (1 : ℝ) 2) ≠ ∞ := by
    rw [posLebesgueMeasure_def, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 hsub12,
      Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let f₀ : Lp 𝕜 1 posLebesgueMeasure :=
    indicatorConstLp (1 : ℝ≥0∞) measurableSet_Ioc hvol12 (1 : 𝕜)
  have hmem : MemLp (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
      (((x + y)⁻¹ : ℝ) : 𝕜) * ((Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : 𝕜)) y))
      1 posLebesgueMeasure := by
    have hcoe := indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := posLebesgueMeasure)
      (hs := measurableSet_Ioc) (hμs := hvol12) (c := (1 : 𝕜))
    have hae : (T f₀ : ℝ → 𝕜) =ᵐ[posLebesgueMeasure] fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        (((x + y)⁻¹ : ℝ) : 𝕜) * ((Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : 𝕜)) y) := by
      refine (hT f₀).trans (.of_forall fun x ↦ ?_)
      dsimp only
      rw [setIntegral_Ioi_eq_posLebesgue, setIntegral_Ioi_eq_posLebesgue]
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with y hy
      rw [hy]
    rw [memLp_iff]
    simpa only [eLpNorm_congr_ae hae] using Lp.eLpNorm_lt_top (T f₀)
  exact not_memLp_one_hilbertIntegral 𝕜 hmem

/-- Sharpness at `p = 1` (discrete): the unit basis vector `lp.single 1 1 1` lies in `ℓ¹(ℕ+)`, yet
its discrete Hilbert transform `n ↦ (1 + n)⁻¹` does not belong to `ℓ¹(ℕ+)`. -/
theorem not_memℓp_one_hilbertSeries (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Memℓp (fun n : ℕ+ ↦ ∑' m : ℕ+,
      ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) *
        (lp.single (E := fun _ : ℕ+ ↦ 𝕜) 1 (1 : ℕ+) (1 : 𝕜)) m) 1 := by
  intro hmem
  rw [memℓp_gen_iff (by norm_num)] at hmem
  have heq : (fun n : ℕ+ ↦ ‖∑' m : ℕ+,
      ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) *
        (lp.single (E := fun _ : ℕ+ ↦ 𝕜) 1 (1 : ℕ+) (1 : 𝕜)) m‖ ^
        (1 : ℝ≥0∞).toReal) = fun n : ℕ+ ↦ ((1 : ℝ) + (n : ℝ))⁻¹ := by
    ext n
    rw [tsum_eq_single (1 : ℕ+) fun m hm ↦ by
      rw [lp.single_apply_ne (E := fun _ : ℕ+ ↦ 𝕜) 1 (1 : ℕ+) (1 : 𝕜) hm, mul_zero]]
    rw [lp.single_apply_self (E := fun _ : ℕ+ ↦ 𝕜), mul_one, ENNReal.toReal_one, Real.rpow_one,
      PNat.one_coe, Nat.cast_one, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  rw [heq] at hmem
  have hnat : Summable fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ := by
    refine (pnatSuccEquiv.summable_iff.2 hmem).congr fun k ↦ ?_
    change ((1 : ℝ) + ((k.succPNat : ℕ+) : ℝ))⁻¹ = ((k : ℝ) + 2)⁻¹
    rw [Nat.succPNat_coe]; push_cast; ring
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 2).1 (hnat.congr fun k ↦ by push_cast; ring))

/-- Sharpness at `p = 1` (discrete operator): there exists no bounded linear operator on `ℓ¹(ℕ+)`
acting coordinatewise by `∑' m, (m + n)⁻¹ * a m`. -/
theorem not_exists_hilbertSeriesOp_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∃ T : lp (fun _ : ℕ+ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ+ ↦ 𝕜) 1,
      ∀ (a : lp (fun _ : ℕ+ ↦ 𝕜) 1) (n : ℕ+),
        T a n = ∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a m := by
  rintro ⟨T, hT⟩
  let a₀ : lp (fun _ : ℕ+ ↦ 𝕜) 1 := lp.single 1 (1 : ℕ+) (1 : 𝕜)
  have heq : (fun n : ℕ+ ↦ ∑' m : ℕ+, ((((m : ℝ) + (n : ℝ))⁻¹ : ℝ) : 𝕜) * a₀ m) = ⇑(T a₀) :=
    funext fun n ↦ (hT a₀ n).symm
  exact not_memℓp_one_hilbertSeries 𝕜 (heq ▸ lp.memℓp (T a₀))

end Witnesses

end PaperLib.MeasureTheory
