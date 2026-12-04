/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.ArchProductZeta

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.NormalFamilies
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume

/-!
# Integrability and Holomorphicity of Archimedean Product Zeta Integrals

For a number field `F` and a unitary `S`-local character `χ : SLocalUnitaryChar F S_f`, this
module establishes vertical-strip majorants, absolute integrability
(`integrable_archZetaIntegrand`), linearity (`archProductZeta_add`), and holomorphicity on
`{s : ℂ | 0 < s.re}` (`analyticOnNhd_archProductZeta_re_pos`) for `archProductZeta χ φ s` on
an arbitrary Schwartz test function `φ : ArchSLocalTestFn F = 𝓢(mixedSpace F, ℂ)`.

## Main results

* `IdelicZeta.integrable_archZetaIntegrand`: `x ↦ φ x * archZetaWeight χ s x` is integrable on
  `mixedSpace F` for every `φ : ArchSLocalTestFn F` and `0 < s.re`.
* `IdelicZeta.archProductZeta_add`: additivity of `archProductZeta χ · s` on `0 < s.re`.
* `IdelicZeta.analyticOnNhd_archProductZeta_re_pos`: `archProductZeta χ φ` is complex analytic
  on `{s : ℂ | 0 < s.re}`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding SchwartzMap Set
open scoped BigOperators FourierTransform LineDeriv NNReal Real Topology

namespace IdelicZeta

attribute [local instance] Classical.propDecidable

/-! ### 1. Vertical-Strip Majorants, Integrability, and Holomorphicity on `Re s > 0` -/

section IntegrabilityHolomorphic

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

private def realStripMajorant (K : ℕ) (a b t : ℝ) : ℝ :=
  (1 + |t|) ^ (-(K : ℝ)) * max (|t| ^ (a - 1)) (|t| ^ (b - 1))

private def complexStripMajorant (K : ℕ) (a b : ℝ) (z : ℂ) : ℝ :=
  (1 + ‖z‖) ^ (-(K : ℝ)) * max (‖z‖ ^ (2 * a - 2)) (‖z‖ ^ (2 * b - 2))

private lemma realStripMajorant_nonneg (K : ℕ) (a b t : ℝ) :
    0 ≤ realStripMajorant K a b t :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg t) _))

private lemma complexStripMajorant_nonneg (K : ℕ) (a b : ℝ) (z : ℂ) :
    0 ≤ complexStripMajorant K a b z :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg z) _))

private lemma integrable_realStripMajorant {K : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hK : ⌈b⌉₊ + 2 ≤ K) : Integrable (realStripMajorant K a b) volume := by
  have hmeas : AEStronglyMeasurable (realStripMajorant K a b) volume :=
    (((continuous_const.add continuous_abs).measurable.pow_const _).mul
      ((continuous_abs.measurable.pow_const _).max
        (continuous_abs.measurable.pow_const _))).aestronglyMeasurable
  have hint_pos : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).1
  have hint_neg : IntegrableOn (fun t : ℝ ↦ |t| ^ (a - 1)) (Ioc (-1) 0) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ (-t) ^ (a - 1)) (Ioc (-1) 0) :=
      (by simpa [neg_zero] using hint_pos.comp_neg :
        IntegrableOn (fun t : ℝ ↦ (-t) ^ (a - 1)) (Ico (-1) 0)).congr_set_ae
        (Ico_ae_eq_Ioc (μ := volume)).symm
    exact hcomp.congr_fun (fun t ht ↦ by rw [abs_of_nonpos ht.2]) measurableSet_Ioc
  have hint_Ioc : IntegrableOn (realStripMajorant K a b) (Ioc (-1) 1) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ |t| ^ (a - 1)) (Ioc (-1) 1) := by
      rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
      exact hint_neg.union (hint_pos.congr_fun (fun t ht ↦ by rw [abs_of_pos ht.1])
        measurableSet_Ioc)
    have hae_ne : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (-1) 1), t ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    refine h1.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with t ht ht0
    have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    rw [Real.norm_of_nonneg (realStripMajorant_nonneg K a b t)]
    have hpow : max (|t| ^ (a - 1)) (|t| ^ (b - 1)) ≤ |t| ^ (a - 1) :=
      max_le le_rfl (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ht0) habs (by linarith))
    have hpre : (1 + |t|) ^ (-(K : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t])
        (neg_nonpos.mpr (Nat.cast_nonneg K))
    calc (1 + |t|) ^ (-(K : ℝ)) * max (|t| ^ (a - 1)) (|t| ^ (b - 1))
        ≤ 1 * (|t| ^ (a - 1)) := mul_le_mul hpre hpow
          (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg t) _)) zero_le_one
      _ = |t| ^ (a - 1) := one_mul _
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  have hint_Iio : IntegrableOn (fun t : ℝ ↦ |t| ^ (-2 : ℝ)) (Iio (-1)) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ (-t) ^ (-2 : ℝ)) (Iio (-1)) := by
      simpa using hint_Ioi.comp_neg
    exact hcomp.congr_fun (fun t ht ↦ by rw [abs_of_neg (ht.trans (by norm_num : (-1 : ℝ) < 0))])
      measurableSet_Iio
  have hint_out : IntegrableOn (realStripMajorant K a b) (Ioc (-1) 1)ᶜ := by
    have hcompl : (Ioc (-1 : ℝ) 1)ᶜ = Iic (-1) ∪ Ioi 1 := Set.compl_Ioc
    have h1 : IntegrableOn (fun t : ℝ ↦ |t| ^ (-2 : ℝ)) (Ioc (-1) 1)ᶜ := by
      rw [hcompl]
      exact (hint_Iio.congr_set_ae (Iio_ae_eq_Iic (μ := volume)).symm).union
        (hint_Ioi.congr_fun (fun t ht ↦ by rw [abs_of_pos (zero_lt_one.trans ht)])
          measurableSet_Ioi)
    refine h1.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with t ht
    have hge : 1 ≤ |t| := by
      rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (h1.trans (by norm_num))]
        exact (by norm_num : (1 : ℝ) ≤ -(-1)).trans (neg_le_neg h1)
      · rw [abs_of_pos (zero_lt_one.trans h2)]; exact h2.le
    rw [Real.norm_of_nonneg (realStripMajorant_nonneg K a b t)]
    have hpow : max (|t| ^ (a - 1)) (|t| ^ (b - 1)) ≤ |t| ^ (b - 1) :=
      max_le (Real.rpow_le_rpow_of_exponent_le hge (by linarith)) le_rfl
    have hpre : (1 + |t|) ^ (-(K : ℝ)) ≤ |t| ^ (-(K : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hge) (by linarith)
        (neg_nonpos.mpr (Nat.cast_nonneg K))
    have hexp : b - 1 - (K : ℝ) ≤ -2 := by
      have hbK : b + 2 ≤ (K : ℝ) := by
        have := Nat.le_ceil b
        exact_mod_cast (show (⌈b⌉₊ + 2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK).trans' (by linarith)
      linarith
    calc (1 + |t|) ^ (-(K : ℝ)) * max (|t| ^ (a - 1)) (|t| ^ (b - 1))
        ≤ |t| ^ (-(K : ℝ)) * |t| ^ (b - 1) := mul_le_mul hpre hpow
          (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg t) _)) (by positivity)
      _ = |t| ^ (b - 1 - (K : ℝ)) := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hge)]; congr 1; ring
      _ ≤ |t| ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge hexp
  rw [← integrableOn_univ, ← union_compl_self (Ioc (-1 : ℝ) 1)]
  exact hint_Ioc.union hint_out

private lemma integrable_complexStripMajorant {K : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hK : 2 * ⌈b⌉₊ + 4 ≤ K) : Integrable (complexStripMajorant K a b) volume := by
  have hm_norm : Measurable (fun z : ℂ ↦ ‖z‖) := continuous_norm.measurable
  have hmeas : AEStronglyMeasurable (complexStripMajorant K a b) volume :=
    (((measurable_const.add hm_norm).pow_const _).mul
      ((hm_norm.pow_const _).max (hm_norm.pow_const _))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, ← Complex.lintegral_comp_polarCoord_symm]
  let radF : ℝ → ℝ := fun r ↦
    (1 + r) ^ (-(K : ℝ)) * max (r ^ (2 * a - 1)) (r ^ (2 * b - 1))
  have hrad_int : IntegrableOn radF (Ioi 0) := by
    have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (2 * a - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * a - 1)).1
    have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    have hmeas_r : AEStronglyMeasurable radF volume :=
      (((measurable_const.add measurable_id).pow_const _).mul
        ((measurable_id.pow_const _).max (measurable_id.pow_const _))).aestronglyMeasurable
    have hIoc : IntegrableOn radF (Ioc 0 1) := by
      refine h1.mono' hmeas_r.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hr.1]) _)
        (le_max_of_le_left (Real.rpow_nonneg hr.1.le _)))]
      calc (1 + r) ^ (-(K : ℝ)) * max (r ^ (2 * a - 1)) (r ^ (2 * b - 1))
          ≤ 1 * (r ^ (2 * a - 1)) := mul_le_mul
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hr.1])
              (neg_nonpos.mpr (Nat.cast_nonneg K)))
            (max_le le_rfl (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith)))
            (le_max_of_le_left (Real.rpow_nonneg hr.1.le _)) zero_le_one
        _ = r ^ (2 * a - 1) := one_mul _
    have hIoi : IntegrableOn radF (Ioi 1) := by
      refine h2.mono' hmeas_r.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := zero_lt_one.trans hr
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (le_max_of_le_left (Real.rpow_nonneg hr0.le _)))]
      have hexp : 2 * b - 1 - (K : ℝ) ≤ -2 := by
        have hbK : 2 * b + 4 ≤ (K : ℝ) := by
          have := Nat.le_ceil b
          have hK' : (2 * ⌈b⌉₊ + 4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          linarith
        linarith
      calc (1 + r) ^ (-(K : ℝ)) * max (r ^ (2 * a - 1)) (r ^ (2 * b - 1))
          ≤ r ^ (-(K : ℝ)) * r ^ (2 * b - 1) := mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hr0 (by linarith)
              (neg_nonpos.mpr (Nat.cast_nonneg K)))
            (max_le (Real.rpow_le_rpow_of_exponent_le hr.le (by linarith)) le_rfl)
            (le_max_of_le_left (Real.rpow_nonneg hr0.le _)) (Real.rpow_nonneg hr0.le _)
        _ = r ^ (2 * b - 1 - (K : ℝ)) := by
            rw [← Real.rpow_add hr0]; congr 1; ring
        _ ≤ r ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr.le hexp
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hIoc.union hIoi
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ radF p.1 * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hrad_int.mul_prod (integrableOn_const (by simp))
  refine lt_of_eq_of_lt (setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    fun p hp ↦ ?_) hprod.2
  have hr : 0 < p.1 := hp.1
  have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have hval : p.1 * complexStripMajorant K a b (Complex.polarCoord.symm p) = radF p.1 * 1 := by
    dsimp only [complexStripMajorant, radF]
    rw [hnorm_p, mul_one, ← mul_assoc, mul_comm p.1, mul_assoc]
    congr 1
    rcases le_total p.1 1 with hle | hge
    · rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge hr hle (by linarith)),
        max_eq_left (Real.rpow_le_rpow_of_exponent_ge hr hle (by linarith))]
      calc p.1 * p.1 ^ (2 * a - 2) = p.1 ^ (1 : ℝ) * p.1 ^ (2 * a - 2) := by rw [Real.rpow_one]
        _ = p.1 ^ (1 + (2 * a - 2)) := (Real.rpow_add hr _ _).symm
        _ = p.1 ^ (2 * a - 1) := by congr 1; ring
    · rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hge (by linarith)),
        max_eq_right (Real.rpow_le_rpow_of_exponent_le hge (by linarith))]
      calc p.1 * p.1 ^ (2 * b - 2) = p.1 ^ (1 : ℝ) * p.1 ^ (2 * b - 2) := by rw [Real.rpow_one]
        _ = p.1 ^ (1 + (2 * b - 2)) := (Real.rpow_add hr _ _).symm
        _ = p.1 ^ (2 * b - 1) := by congr 1; ring
  have hnn_c : 0 ≤ complexStripMajorant K a b (Complex.polarCoord.symm p) :=
    complexStripMajorant_nonneg K a b _
  have hnn_r : 0 ≤ radF p.1 * 1 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (le_max_of_le_left (Real.rpow_nonneg hr.le _))) zero_le_one
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hnn_c, smul_eq_mul,
    ← ENNReal.ofReal_mul hr.le, hval, Real.norm_of_nonneg hnn_r]

private lemma exists_schwartz_prod_decay (φ : ArchSLocalTestFn F) (K : ℕ) :
    ∃ C ≥ 0, ∀ x : mixedSpace F,
      ‖φ x‖ ≤ C *
        (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (-(K : ℝ))) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (-(K : ℝ))) := by
  let d : ℕ := Fintype.card {w : InfinitePlace F // w.IsReal} +
    Fintype.card {w : InfinitePlace F // w.IsComplex}
  let M : ℕ := d * K
  let S : ℝ := 2 ^ M * (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ M 0 φ)
  let C : ℝ := S * ((d + 1 : ℝ) ^ M)
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  have hsum_le :
      (∑ w : {w : InfinitePlace F // w.IsReal}, |x.1 w|) +
        (∑ w : {w : InfinitePlace F // w.IsComplex}, ‖x.2 w‖) ≤
      (d : ℝ) * ‖x‖ := by
    have hR : ∑ w : {w : InfinitePlace F // w.IsReal}, |x.1 w| ≤
        (Fintype.card {w : InfinitePlace F // w.IsReal} : ℝ) * ‖x‖ := by
      calc ∑ _w : {w : InfinitePlace F // w.IsReal}, |x.1 _w|
          ≤ ∑ _w : {w : InfinitePlace F // w.IsReal}, ‖x‖ :=
            Finset.sum_le_sum fun w _ ↦
              (Real.norm_eq_abs (x.1 w) ▸ norm_le_pi_norm x.1 w).trans (norm_fst_le x)
        _ = (Fintype.card {w : InfinitePlace F // w.IsReal} : ℝ) * ‖x‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hC : ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖x.2 w‖ ≤
        (Fintype.card {w : InfinitePlace F // w.IsComplex} : ℝ) * ‖x‖ := by
      calc ∑ _w : {w : InfinitePlace F // w.IsComplex}, ‖x.2 _w‖
          ≤ ∑ _w : {w : InfinitePlace F // w.IsComplex}, ‖x‖ :=
            Finset.sum_le_sum fun w _ ↦ (norm_le_pi_norm x.2 w).trans (norm_snd_le x)
        _ = (Fintype.card {w : InfinitePlace F // w.IsComplex} : ℝ) * ‖x‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [d]; push_cast; linarith
  set B : ℝ := 1 + (∑ w : {w : InfinitePlace F // w.IsReal}, |x.1 w|) +
    (∑ w : {w : InfinitePlace F // w.IsComplex}, ‖x.2 w‖)
  have hB_pos : 0 < B := by positivity
  have hprodR : ∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ≤
      B ^ Fintype.card {w : InfinitePlace F // w.IsReal} := by
    calc ∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|)
        ≤ ∏ _w : {w : InfinitePlace F // w.IsReal}, B := by
          gcongr with w _
          have hle := Finset.single_le_sum (f := fun w' ↦ |x.1 w'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
          have hC_nn : 0 ≤ ∑ w' : {w : InfinitePlace F // w.IsComplex}, ‖x.2 w'‖ :=
            Finset.sum_nonneg fun w' _ ↦ norm_nonneg (x.2 w')
          dsimp only [B]; linarith
      _ = B ^ Fintype.card {w : InfinitePlace F // w.IsReal} := by
          rw [Finset.prod_const, Finset.card_univ]
  have hprodC : ∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ≤
      B ^ Fintype.card {w : InfinitePlace F // w.IsComplex} := by
    calc ∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖)
        ≤ ∏ _w : {w : InfinitePlace F // w.IsComplex}, B := by
          gcongr with w _
          have hle := Finset.single_le_sum (f := fun w' ↦ ‖x.2 w'‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ w)
          have hR_nn : 0 ≤ ∑ w' : {w : InfinitePlace F // w.IsReal}, |x.1 w'| :=
            Finset.sum_nonneg fun w' _ ↦ abs_nonneg (x.1 w')
          dsimp only [B]; linarith
      _ = B ^ Fintype.card {w : InfinitePlace F // w.IsComplex} := by
          rw [Finset.prod_const, Finset.card_univ]
  have hprod_pow :
      ((∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|)) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖))) ^ K ≤
      ((d + 1 : ℝ) * (1 + ‖x‖)) ^ M := by
    have h1 : (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|)) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖)) ≤ B ^ d := by
      rw [pow_add]
      exact mul_le_mul hprodR hprodC (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    have hB_le : B ≤ (d + 1 : ℝ) * (1 + ‖x‖) := by
      dsimp only [B]; nlinarith [norm_nonneg x]
    calc ((∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|)) *
          (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖))) ^ K
        ≤ (B ^ d) ^ K := pow_le_pow_left₀ (by positivity) h1 K
      _ = B ^ M := by rw [← pow_mul]
      _ ≤ ((d + 1 : ℝ) * (1 + ‖x‖)) ^ M := pow_le_pow_left₀ hB_pos.le hB_le M
  have hschwartz : (1 + ‖x‖) ^ M * ‖φ x‖ ≤ S := by
    have h0 : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := φ.norm_le_seminorm ℝ _
    have hM : ‖x‖ ^ M * ‖φ x‖ ≤ SchwartzMap.seminorm ℝ M 0 φ := by
      simpa [norm_iteratedFDeriv_zero] using φ.le_seminorm ℝ M 0 x
    have hpow_le : (1 + ‖x‖) ^ M ≤ 2 ^ M * (1 + ‖x‖ ^ M) := by
      rcases le_total ‖x‖ 1 with hx | hx
      · calc (1 + ‖x‖) ^ M ≤ (1 + 1) ^ M := by gcongr
          _ = 2 ^ M * 1 := by ring
          _ ≤ 2 ^ M * (1 + ‖x‖ ^ M) :=
              mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg x) M]) (by positivity)
      · calc (1 + ‖x‖) ^ M ≤ (‖x‖ + ‖x‖) ^ M := by gcongr
          _ = 2 ^ M * ‖x‖ ^ M := by rw [← two_mul, mul_pow]
          _ ≤ 2 ^ M * (1 + ‖x‖ ^ M) := by nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) M]
    calc (1 + ‖x‖) ^ M * ‖φ x‖
        ≤ 2 ^ M * (1 + ‖x‖ ^ M) * ‖φ x‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      _ = 2 ^ M * (‖φ x‖ + ‖x‖ ^ M * ‖φ x‖) := by ring
      _ ≤ S := mul_le_mul_of_nonneg_left (add_le_add h0 hM) (by positivity)
  have hφ_le : ‖φ x‖ *
      ((∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|)) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖))) ^ K ≤ C := by
    calc ‖φ x‖ * ((∏ w, (1 + |x.1 w|)) * (∏ w, (1 + ‖x.2 w‖))) ^ K
        ≤ ‖φ x‖ * ((d + 1 : ℝ) * (1 + ‖x‖)) ^ M :=
          mul_le_mul_of_nonneg_left hprod_pow (norm_nonneg _)
      _ = ((d + 1 : ℝ) ^ M) * ((1 + ‖x‖) ^ M * ‖φ x‖) := by rw [mul_pow]; ring
      _ ≤ ((d + 1 : ℝ) ^ M) * S := mul_le_mul_of_nonneg_left hschwartz (by positivity)
      _ = C := mul_comm _ _
  have hrpowR : (∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) ^ (-(K : ℝ))) =
      ((∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|)) ^ K)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hrpowC : (∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) ^ (-(K : ℝ))) =
      ((∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖)) ^ K)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hrpowR, hrpowC, mul_assoc, ← mul_inv, ← mul_pow]
  have hposR : 0 < ∏ w : {w : InfinitePlace F // w.IsReal}, (1 + |x.1 w|) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have hposC : 0 < ∏ w : {w : InfinitePlace F // w.IsComplex}, (1 + ‖x.2 w‖) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  exact (le_div_iff₀ (pow_pos (mul_pos hposR hposC) K)).mpr hφ_le

private def archStripMajorant (C : ℝ) (K : ℕ) (a b : ℝ) (x : mixedSpace F) : ℝ :=
  C * (∏ w : {w : InfinitePlace F // w.IsReal}, realStripMajorant K a b (x.1 w)) *
    (∏ w : {w : InfinitePlace F // w.IsComplex}, complexStripMajorant K a b (x.2 w))

private lemma integrable_archStripMajorant {C a b : ℝ} {K : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hK : 2 * ⌈b⌉₊ + 4 ≤ K) : Integrable (archStripMajorant (F := F) C K a b) volume := by
  have hKR : ⌈b⌉₊ + 2 ≤ K := by omega
  have h1 : Integrable (fun x₁ : {w : InfinitePlace F // w.IsReal} → ℝ ↦
      ∏ w, realStripMajorant K a b (x₁ w)) volume :=
    Integrable.fintype_prod fun _ ↦ integrable_realStripMajorant ha hab hKR
  have h2 : Integrable (fun x₂ : {w : InfinitePlace F // w.IsComplex} → ℂ ↦
      ∏ w, complexStripMajorant K a b (x₂ w)) volume :=
    Integrable.fintype_prod fun _ ↦ integrable_complexStripMajorant ha hab hK
  rw [Measure.volume_eq_prod]
  have hfun : archStripMajorant (F := F) C K a b = fun x : mixedSpace F ↦
      C * ((∏ w : {w : InfinitePlace F // w.IsReal}, realStripMajorant K a b (x.1 w)) *
        (∏ w : {w : InfinitePlace F // w.IsComplex}, complexStripMajorant K a b (x.2 w))) := by
    ext x; dsimp only [archStripMajorant]; ring
  rw [hfun]
  exact (h1.mul_prod h2).const_mul C

private lemma measurable_archZetaRealWeight (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsReal}) (s : ℂ) :
    Measurable (archZetaRealWeight χ w s) := by
  have hsign : Measurable (fun t : ℝ ↦ (SignType.sign t : ℂ) ^ (χ.realParity w).val) := by
    have heq : (fun t : ℝ ↦ (SignType.sign t : ℂ)) =
        fun t : ℝ ↦ if 0 < t then (1 : ℂ) else if t < 0 then (-1 : ℂ) else 0 := by
      ext t; rcases lt_trichotomy t 0 with h | rfl | h
      · simp [h, not_lt.2 h.le, sign_neg h]
      · simp
      · simp [h, sign_pos h]
    exact (heq ▸ Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const)).pow_const _
  have habs : Measurable (fun t : ℝ ↦ ((|t| : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp continuous_abs.measurable
  exact hsign.mul (habs.pow_const _)

private lemma measurable_archZetaComplexWeight (χ : SLocalUnitaryChar F S_f)
    (w : {w : InfinitePlace F // w.IsComplex}) (s : ℂ) :
    Measurable (archZetaComplexWeight χ w s) := by
  have hnorm : Measurable (fun z : ℂ ↦ (‖z‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp continuous_norm.measurable
  exact ((measurable_id.div hnorm).pow_const _).mul (hnorm.pow_const _)

private lemma measurable_archZetaWeight (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    Measurable (archZetaWeight χ s) := by
  classical
  have hfun : archZetaWeight χ s = fun x : mixedSpace F ↦
      (∏ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ w s (x.1 w)) *
      (∏ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ w s (x.2 w)) := by
    ext x
    rw [archZetaWeight_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  rw [hfun]
  exact (Finset.measurable_prod _ fun w _ ↦
    (measurable_archZetaRealWeight χ w s).comp ((measurable_pi_apply w).comp measurable_fst)).mul
    (Finset.measurable_prod _ fun w _ ↦
      (measurable_archZetaComplexWeight χ w s).comp ((measurable_pi_apply w).comp measurable_snd))

private lemma ae_archCoord_ne_zero :
    ∀ᵐ x : mixedSpace F,
      (∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0) ∧
      (∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0) := by
  classical
  rw [eventually_and, eventually_all, eventually_all]
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [ae_iff]
    have hset : {x : mixedSpace F | ¬ x.1 w ≠ 0} =
        (Set.univ.pi (Function.update (fun _ : {w : InfinitePlace F // w.IsReal} ↦ Set.univ)
          w {0})) ×ˢ Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, not_not, mem_prod, mem_univ, and_true, Set.mem_pi]
      refine ⟨fun hx i _ ↦ ?_, fun h ↦ by simpa using h w (mem_univ w)⟩
      by_cases hi : i = w
      · subst hi; simp [hx]
      · simp [hi]
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi_pi,
      Finset.prod_eq_zero (Finset.mem_univ w) (by simp), zero_mul]
  · rw [ae_iff]
    have hset : {x : mixedSpace F | ¬ x.2 w ≠ 0} =
        Set.univ ×ˢ (Set.univ.pi (Function.update
          (fun _ : {w : InfinitePlace F // w.IsComplex} ↦ Set.univ) w {0})) := by
      ext x
      simp only [Set.mem_ofPred_eq, not_not, mem_prod, mem_univ, true_and, Set.mem_pi]
      refine ⟨fun hx i _ ↦ ?_, fun h ↦ by simpa using h w (mem_univ w)⟩
      by_cases hi : i = w
      · subst hi; simp [hx]
      · simp [hi]
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi_pi,
      Finset.prod_eq_zero (Finset.mem_univ w) (by simp), mul_zero]

private lemma norm_archZetaWeight_le_strip (χ : SLocalUnitaryChar F S_f) {a b : ℝ}
    {s : ℂ} (hs : s.re ∈ Icc a b) {x : mixedSpace F}
    (hxR : ∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0)
    (hxC : ∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0) :
    ‖archZetaWeight χ s x‖ ≤
      (∏ w : {w : InfinitePlace F // w.IsReal}, max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1))) *
      (∏ w : {w : InfinitePlace F // w.IsComplex},
        max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2))) := by
  classical
  rw [archZetaWeight_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, norm_mul,
    norm_prod, norm_prod]
  gcongr with w _ w _
  · rw [archZetaRealWeight_def]
    have hsign : ‖(SignType.sign (x.1 w) : ℂ) ^ (χ.realParity w).val‖ = 1 := by
      rcases lt_or_gt_of_ne (hxR w) with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    rw [norm_mul, hsign, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr (hxR w))]
    simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_self, add_zero, one_re]
    rcases le_total |x.1 w| 1 with hle | hge
    · exact (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hxR w)) hle
        (by linarith [hs.1, hs.2])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hge
        (by linarith [hs.2])).trans (le_max_right _ _)
  · rw [archZetaComplexWeight_def]
    have hang : ‖(x.2 w / (‖x.2 w‖ : ℂ)) ^ χ.complexAngularFreq w‖ = 1 := by
      simp [div_self (norm_ne_zero_iff.mpr (hxC w))]
    rw [norm_mul, hang, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr (hxC w))]
    simp only [sub_re, mul_re, add_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_self, add_zero]
    rcases le_total ‖x.2 w‖ 1 with hle | hge
    · exact (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (hxC w)) hle
        (by linarith [hs.1, hs.2])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hge
        (by linarith [hs.2])).trans (le_max_right _ _)

private lemma exists_strip_majorant_archZetaIntegrand (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ Φ : mixedSpace F → ℝ, Integrable Φ volume ∧
      ∀ s : ℂ, s.re ∈ Icc a b → ∀ᵐ x : mixedSpace F, ‖φ x * archZetaWeight χ s x‖ ≤ Φ x := by
  let K : ℕ := 2 * ⌈b⌉₊ + 4
  obtain ⟨C, hC_nn, hC⟩ := exists_schwartz_prod_decay φ K
  refine ⟨archStripMajorant (F := F) C K a b, integrable_archStripMajorant ha hab le_rfl,
    fun s hs ↦ ?_⟩
  filter_upwards [ae_archCoord_ne_zero (F := F)] with x ⟨hxR, hxC⟩
  rw [norm_mul]
  have hw := norm_archZetaWeight_le_strip χ hs hxR hxC
  have hφ := hC x
  dsimp only [archStripMajorant, realStripMajorant, complexStripMajorant]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  calc ‖φ x‖ * ‖archZetaWeight χ s x‖
      ≤ (C * (∏ w, (1 + |x.1 w|) ^ (-(K : ℝ))) * (∏ w, (1 + ‖x.2 w‖) ^ (-(K : ℝ)))) *
          ((∏ w, max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1))) *
            (∏ w, max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2)))) :=
        mul_le_mul hφ hw (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- For any Schwartz test function `φ : ArchSLocalTestFn F` and `0 < s.re`, the archimedean
zeta integrand `x ↦ φ x * archZetaWeight χ s x` is integrable on `mixedSpace F`. -/
theorem integrable_archZetaIntegrand (χ : SLocalUnitaryChar F S_f) (φ : ArchSLocalTestFn F)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : mixedSpace F ↦ φ x * archZetaWeight χ s x) volume := by
  obtain ⟨Φ, hΦ_int, hΦ⟩ := exists_strip_majorant_archZetaIntegrand χ φ hs le_rfl
  exact hΦ_int.mono'
    ((φ.continuous.measurable.mul (measurable_archZetaWeight χ s)).aestronglyMeasurable)
    (hΦ s ⟨le_rfl, le_rfl⟩)

/-- Additivity of `archProductZeta` in the Schwartz test function for `0 < s.re`. -/
theorem archProductZeta_add (χ : SLocalUnitaryChar F S_f) (φ ψ : ArchSLocalTestFn F)
    {s : ℂ} (hs : 0 < s.re) :
    archProductZeta χ (φ + ψ) s = archProductZeta χ φ s + archProductZeta χ ψ s := by
  rw [archProductZeta_def, archProductZeta_def, archProductZeta_def, ← mul_add,
    ← integral_add (integrable_archZetaIntegrand χ φ hs) (integrable_archZetaIntegrand χ ψ hs)]
  congr 1
  refine integral_congr_ae (.of_forall fun _ ↦ ?_)
  simp only [_root_.add_apply, add_mul]

private def archLogNorm (x : mixedSpace F) : ℝ :=
  (∑ w : {w : InfinitePlace F // w.IsReal}, Real.log |x.1 w|) +
    2 * (∑ w : {w : InfinitePlace F // w.IsComplex}, Real.log ‖x.2 w‖)

private lemma hasDerivAt_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (f' : ι → ℂ) (s : ℂ) (hf : ∀ i ∈ S, HasDerivAt (f i) (f' i) s) :
    HasDerivAt (fun z : ℂ ↦ ∏ i ∈ S, f i z)
      (∑ i ∈ S, f' i * ∏ j ∈ S.erase i, f j s) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact hasDerivAt_const s 1
  | @insert i S hi ih =>
    have hfun : (fun z : ℂ ↦ ∏ j ∈ insert i S, f j z) =
        fun z : ℂ ↦ f i z * ∏ j ∈ S, f j z := by
      ext z; exact Finset.prod_insert hi
    rw [hfun, Finset.sum_insert hi, Finset.erase_insert hi]
    convert (hf i (Finset.mem_insert_self i S)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) using 1
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hij, Finset.prod_insert (by simp [hi])]; ring

private lemma hasDerivAt_archZetaWeight (χ : SLocalUnitaryChar F S_f) {x : mixedSpace F}
    (hxR : ∀ w : {w : InfinitePlace F // w.IsReal}, x.1 w ≠ 0)
    (hxC : ∀ w : {w : InfinitePlace F // w.IsComplex}, x.2 w ≠ 0) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ archZetaWeight χ z x)
      ((archLogNorm x : ℂ) * archZetaWeight χ s x) s := by
  classical
  have hfun : (fun z : ℂ ↦ archZetaWeight χ z x) = fun z : ℂ ↦
      (∏ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ w z (x.1 w)) *
      (∏ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ w z (x.2 w)) := by
    ext z
    rw [archZetaWeight_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  have hdR : ∀ w : {w : InfinitePlace F // w.IsReal},
      HasDerivAt (fun z : ℂ ↦ archZetaRealWeight χ w z (x.1 w))
        ((Real.log |x.1 w| : ℂ) * archZetaRealWeight χ w s (x.1 w)) s := fun w ↦ by
    have hpos : 0 < |x.1 w| := abs_pos.mpr (hxR w)
    have hd1 : HasDerivAt (fun z : ℂ ↦ ((|x.1 w| : ℝ) : ℂ) ^ (z + (χ.realImagShift w : ℂ) * I - 1))
        (((|x.1 w| : ℝ) : ℂ) ^ (s + (χ.realImagShift w : ℂ) * I - 1) *
          Complex.log ((|x.1 w| : ℝ) : ℂ) * 1) s :=
      (((hasDerivAt_id' s).add_const ((χ.realImagShift w : ℂ) * I)).sub_const (1 : ℂ)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
    rw [← Complex.ofReal_log hpos.le, mul_one] at hd1
    convert hd1.const_mul ((SignType.sign (x.1 w) : ℂ) ^ (χ.realParity w).val) using 1
    · rfl
    · change (Real.log |x.1 w| : ℂ) *
        ((SignType.sign (x.1 w) : ℂ) ^ (χ.realParity w).val *
          ((|x.1 w| : ℝ) : ℂ) ^ (s + (χ.realImagShift w : ℂ) * I - 1)) = _
      ring
  have hdC : ∀ w : {w : InfinitePlace F // w.IsComplex},
      HasDerivAt (fun z : ℂ ↦ archZetaComplexWeight χ w z (x.2 w))
        ((2 * (Real.log ‖x.2 w‖ : ℂ)) * archZetaComplexWeight χ w s (x.2 w)) s := fun w ↦ by
    have hpos : 0 < ‖x.2 w‖ := norm_pos_iff.mpr (hxC w)
    have hlin : HasDerivAt (fun z : ℂ ↦ 2 * (z + (χ.complexImagShift w : ℂ) * I) - 2) 2 s := by
      simpa using (((hasDerivAt_id' s).add_const _).const_mul (2 : ℂ)).sub_const (2 : ℂ)
    have hd1 : HasDerivAt (fun z : ℂ ↦
          ((‖x.2 w‖ : ℝ) : ℂ) ^ (2 * (z + (χ.complexImagShift w : ℂ) * I) - 2))
        (((‖x.2 w‖ : ℝ) : ℂ) ^ (2 * (s + (χ.complexImagShift w : ℂ) * I) - 2) *
          Complex.log ((‖x.2 w‖ : ℝ) : ℂ) * 2) s :=
      hlin.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
    rw [← Complex.ofReal_log hpos.le] at hd1
    convert hd1.const_mul ((x.2 w / (‖x.2 w‖ : ℂ)) ^ χ.complexAngularFreq w) using 1
    · rfl
    · change (2 * (Real.log ‖x.2 w‖ : ℂ)) *
        ((x.2 w / (‖x.2 w‖ : ℂ)) ^ χ.complexAngularFreq w *
          ((‖x.2 w‖ : ℝ) : ℂ) ^ (2 * (s + (χ.complexImagShift w : ℂ) * I) - 2)) = _
      ring
  have hprodR := hasDerivAt_finset_prod Finset.univ
    (fun w : {w : InfinitePlace F // w.IsReal} ↦ fun z : ℂ ↦
      archZetaRealWeight χ w z (x.1 w))
    (fun w ↦ (Real.log |x.1 w| : ℂ) * archZetaRealWeight χ w s (x.1 w)) s
    (fun w _ ↦ hdR w)
  have hprodC := hasDerivAt_finset_prod Finset.univ
    (fun w : {w : InfinitePlace F // w.IsComplex} ↦ fun z : ℂ ↦
      archZetaComplexWeight χ w z (x.2 w))
    (fun w ↦ (2 * (Real.log ‖x.2 w‖ : ℂ)) * archZetaComplexWeight χ w s (x.2 w)) s
    (fun w _ ↦ hdC w)
  have htot := hprodR.mul hprodC
  rw [hfun]
  convert htot using 1
  have hlhs : ((archLogNorm x : ℂ) * archZetaWeight χ s x) =
      ((∑ i : {w : InfinitePlace F // w.IsReal}, (Real.log |x.1 i| : ℂ)) *
        ∏ i : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ i s (x.1 i)) *
      (∏ i : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ i s (x.2 i)) +
      (∏ i : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ i s (x.1 i)) *
      ((2 * ∑ i : {w : InfinitePlace F // w.IsComplex}, (Real.log ‖x.2 i‖ : ℂ)) *
        ∏ i : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ i s (x.2 i)) := by
    change ((archLogNorm x : ℂ) *
      ((∏ᶠ w : {w : InfinitePlace F // w.IsReal}, archZetaRealWeight χ w s (x.1 w)) *
        ∏ᶠ w : {w : InfinitePlace F // w.IsComplex}, archZetaComplexWeight χ w s (x.2 w))) = _
    dsimp only [archLogNorm]
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    push_cast; ring
  rw [hlhs]
  congr 1
  · congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
    congr 1
    exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl
  · congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hmul : (2 : ℂ) * (Real.log ‖x.2 i‖ : ℂ) *
        (archZetaComplexWeight χ i s (x.2 i) *
          ∏ x_1 ∈ Finset.univ.erase i, archZetaComplexWeight χ x_1 s (x.2 x_1)) =
        2 * (Real.log ‖x.2 i‖ : ℂ) * archZetaComplexWeight χ i s (x.2 i) *
          ∏ x_1 ∈ Finset.univ.erase i, archZetaComplexWeight χ x_1 s (x.2 x_1) := by ring
    rw [hmul]
    congr 1
    exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl

private lemma abs_real_log_le_rpow_pair {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    |Real.log u| ≤ α⁻¹ * (u ^ α + u ^ (-α)) := by
  rcases le_total 1 u with hge | hle
  · rw [abs_of_nonneg (Real.log_nonneg hge)]
    have h1 : Real.log u = α⁻¹ * Real.log (u ^ α) := by
      rw [Real.log_rpow hu, inv_mul_cancel_left₀ hα.ne']
    have h2 : Real.log (u ^ α) ≤ u ^ α :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu α)).trans (by linarith)
    calc Real.log u = α⁻¹ * Real.log (u ^ α) := h1
      _ ≤ α⁻¹ * (u ^ α + u ^ (-α)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hu.le (-α)]) (by positivity)
  · rw [abs_of_nonpos (Real.log_nonpos hu.le hle), ← Real.log_inv]
    have h1 : Real.log u⁻¹ = α⁻¹ * Real.log (u ^ (-α)) := by
      rw [Real.rpow_neg hu.le, ← Real.inv_rpow hu.le,
        Real.log_rpow (inv_pos.mpr hu), inv_mul_cancel_left₀ hα.ne']
    have h2 : Real.log (u ^ (-α)) ≤ u ^ (-α) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-α))).trans (by linarith)
    calc Real.log u⁻¹ = α⁻¹ * Real.log (u ^ (-α)) := h1
      _ ≤ α⁻¹ * (u ^ α + u ^ (-α)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hu.le α]) (by positivity)

private lemma finset_prod_le_prod {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i S))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self i S)).trans (hfg i (Finset.mem_insert_self i S)))

private lemma finset_one_le_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 1 ≤ f i) : 1 ≤ ∏ i ∈ S, f i := by
  simpa using finset_prod_le_prod S (fun _ ↦ 1) f (fun _ _ ↦ zero_le_one) hf

private lemma finset_single_le_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 1 ≤ f i) {i : ι} (hi : i ∈ S) : f i ≤ ∏ j ∈ S, f j := by
  classical
  rw [← Finset.mul_prod_erase S f hi]
  exact le_mul_of_one_le_right (zero_le_one.trans (hf i hi))
    (finset_one_le_prod (S.erase i) f fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))

/-- The archimedean zeta integral `archProductZeta χ φ` is complex analytic on
`{s : ℂ | 0 < s.re}` for every `φ : ArchSLocalTestFn F`. -/
theorem analyticOnNhd_archProductZeta_re_pos (χ : SLocalUnitaryChar F S_f)
    (φ : ArchSLocalTestFn F) :
    AnalyticOnNhd ℂ (archProductZeta χ φ) {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s₀ hs₀ ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  change 0 < s₀.re at hs₀
  let r : ℝ := s₀.re / 2
  have hr : 0 < r := half_pos hs₀
  let a : ℝ := s₀.re / 4
  let b : ℝ := 2 * s₀.re + 2
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  let K : ℕ := 2 * ⌈b⌉₊ + 4
  obtain ⟨C, hC_nn, hC⟩ := exists_schwartz_prod_decay φ K
  let d : ℕ := Fintype.card {w : InfinitePlace F // w.IsReal} +
    Fintype.card {w : InfinitePlace F // w.IsComplex}
  let C' : ℝ := C * (2 * (d : ℝ) * a⁻¹ * 2 ^ d)
  let bound : mixedSpace F → ℝ := archStripMajorant (F := F) C' K a b
  have hbound_int : Integrable bound volume := integrable_archStripMajorant ha hab le_rfl
  have hm_log : Measurable (archLogNorm (F := F)) :=
    (Finset.measurable_sum _ fun w _ ↦
      Real.measurable_log.comp (continuous_abs.measurable.comp
        ((measurable_pi_apply w).comp measurable_fst))).add
      (measurable_const.mul (Finset.measurable_sum _ fun w _ ↦
        Real.measurable_log.comp (continuous_norm.measurable.comp
          ((measurable_pi_apply w).comp measurable_snd))))
  have hd : HasDerivAt (fun s : ℂ ↦ ∫ x : mixedSpace F, φ x * archZetaWeight χ s x)
      (∫ x : mixedSpace F, φ x * ((archLogNorm x : ℂ) * archZetaWeight χ s₀ x)) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z (x : mixedSpace F) ↦ φ x * ((archLogNorm x : ℂ) * archZetaWeight χ z x))
      (Metric.ball_mem_nhds s₀ hr)
      (.of_forall fun z ↦
        (φ.continuous.measurable.mul (measurable_archZetaWeight χ z)).aestronglyMeasurable)
      (integrable_archZetaIntegrand χ φ hs₀)
      ((φ.continuous.measurable.mul ((Complex.continuous_ofReal.measurable.comp
        hm_log).mul (measurable_archZetaWeight χ s₀))).aestronglyMeasurable)
      ?_ hbound_int ?_).2
    · filter_upwards [ae_archCoord_ne_zero (F := F)] with x ⟨hxR, hxC⟩ z hz
      have hz_re : z.re ∈ Icc (s₀.re / 2) (s₀.re + s₀.re / 2) := by
        have habs_re : |z.re - s₀.re| < r :=
          (Complex.abs_re_le_norm (z - s₀)).trans_lt
            (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
        rw [abs_lt] at habs_re
        dsimp only [r] at habs_re
        exact ⟨by linarith, by linarith⟩
      have hlog_le : |archLogNorm x| ≤ 2 * (d : ℝ) * a⁻¹ *
          ((∏ w : {w : InfinitePlace F // w.IsReal}, (|x.1 w| ^ a + |x.1 w| ^ (-a))) *
            (∏ w : {w : InfinitePlace F // w.IsComplex},
              (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a))))) := by
        have h1_ge_R : ∀ w : {w : InfinitePlace F // w.IsReal}, 1 ≤ |x.1 w| ^ a + |x.1 w| ^ (-a) :=
          fun w ↦ by
            rcases le_total 1 |x.1 w| with hge | hle
            · linarith [Real.one_le_rpow hge ha.le, Real.rpow_nonneg (abs_nonneg (x.1 w)) (-a)]
            · have hinv : 1 ≤ |x.1 w| ^ (-a) := by
                rw [Real.rpow_neg (abs_nonneg _), ← Real.inv_rpow (abs_nonneg _)]
                exact Real.one_le_rpow ((one_le_inv₀ (abs_pos.mpr (hxR w))).mpr hle) ha.le
              linarith [Real.rpow_nonneg (abs_nonneg (x.1 w)) a]
        have h1_ge_C : ∀ w : {w : InfinitePlace F // w.IsComplex},
            1 ≤ ‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a)) := fun w ↦ by
          rcases le_total 1 ‖x.2 w‖ with hge | hle
          · linarith [Real.one_le_rpow hge (by positivity : 0 ≤ 2 * a),
              Real.rpow_nonneg (norm_nonneg (x.2 w)) (-(2 * a))]
          · have hinv : 1 ≤ ‖x.2 w‖ ^ (-(2 * a)) := by
              rw [Real.rpow_neg (norm_nonneg _), ← Real.inv_rpow (norm_nonneg _)]
              exact Real.one_le_rpow ((one_le_inv₀ (norm_pos_iff.mpr (hxC w))).mpr hle)
                (by positivity)
            linarith [Real.rpow_nonneg (norm_nonneg (x.2 w)) (2 * a)]
        set PR := ∏ w : {w : InfinitePlace F // w.IsReal}, (|x.1 w| ^ a + |x.1 w| ^ (-a))
        set PC := ∏ w : {w : InfinitePlace F // w.IsComplex},
          (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a)))
        have hPR_ge : 1 ≤ PR := finset_one_le_prod Finset.univ _ fun w _ ↦ h1_ge_R w
        have hPC_ge : 1 ≤ PC := finset_one_le_prod Finset.univ _ fun w _ ↦ h1_ge_C w
        have hlogR : ∀ w : {w : InfinitePlace F // w.IsReal},
            abs (Real.log |x.1 w|) ≤ a⁻¹ * (PR * PC) := fun w ↦ by
          have hle := abs_real_log_le_rpow_pair (abs_pos.mpr (hxR w)) ha
          have hterm : |x.1 w| ^ a + |x.1 w| ^ (-a) ≤ PR :=
            finset_single_le_prod Finset.univ _ (fun w' _ ↦ h1_ge_R w') (Finset.mem_univ w)
          calc abs (Real.log |x.1 w|) ≤ a⁻¹ * (|x.1 w| ^ a + |x.1 w| ^ (-a)) := hle
            _ ≤ a⁻¹ * PR := mul_le_mul_of_nonneg_left hterm (by positivity)
            _ ≤ a⁻¹ * (PR * PC) := mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_right (by positivity) hPC_ge) (by positivity)
        have hlogC : ∀ w : {w : InfinitePlace F // w.IsComplex},
            2 * |Real.log ‖x.2 w‖| ≤ 2 * a⁻¹ * (PR * PC) := fun w ↦ by
          have hle := abs_real_log_le_rpow_pair (norm_pos_iff.mpr (hxC w))
            (by positivity : 0 < 2 * a)
          have hterm : ‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a)) ≤ PC :=
            finset_single_le_prod Finset.univ _ (fun w' _ ↦ h1_ge_C w') (Finset.mem_univ w)
          have h2a : (2 * a)⁻¹ = a⁻¹ * 2⁻¹ := mul_inv_rev 2 a
          have ha_inv : 0 ≤ a⁻¹ := by positivity
          have hPC_le : PC ≤ PR * PC := le_mul_of_one_le_left (by positivity) hPR_ge
          calc 2 * |Real.log ‖x.2 w‖|
              ≤ 2 * ((2 * a)⁻¹ * (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a)))) :=
                mul_le_mul_of_nonneg_left hle zero_le_two
            _ = a⁻¹ * (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a))) := by rw [h2a]; ring
            _ ≤ a⁻¹ * PC := mul_le_mul_of_nonneg_left hterm ha_inv
            _ ≤ 2 * a⁻¹ * (PR * PC) := by nlinarith
        dsimp only [archLogNorm]
        calc abs ((∑ w, Real.log |x.1 w|) + 2 * (∑ w, Real.log ‖x.2 w‖))
            ≤ (∑ w, abs (Real.log |x.1 w|)) + (∑ w, 2 * |Real.log ‖x.2 w‖|) := by
              rw [← Finset.mul_sum]
              refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
              rw [abs_mul, abs_of_pos zero_lt_two]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
          _ ≤ (∑ _w : {w : InfinitePlace F // w.IsReal}, a⁻¹ * (PR * PC)) +
                (∑ _w : {w : InfinitePlace F // w.IsComplex}, 2 * a⁻¹ * (PR * PC)) :=
              add_le_add (Finset.sum_le_sum fun w _ ↦ hlogR w)
                (Finset.sum_le_sum fun w _ ↦ hlogC w)
          _ ≤ (∑ _w : {w : InfinitePlace F // w.IsReal}, 2 * a⁻¹ * (PR * PC)) +
                (∑ _w : {w : InfinitePlace F // w.IsComplex}, 2 * a⁻¹ * (PR * PC)) := by
              refine add_le_add (Finset.sum_le_sum fun _ _ ↦ ?_) le_rfl
              have hnn : 0 ≤ a⁻¹ * (PR * PC) := by positivity
              nlinarith
          _ = 2 * (d : ℝ) * a⁻¹ * (PR * PC) := by
              rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
                nsmul_eq_mul, nsmul_eq_mul]
              dsimp only [d]; push_cast; ring
      have hw_strip := norm_archZetaWeight_le_strip χ
        (a := s₀.re / 2) (b := s₀.re + s₀.re / 2) hz_re hxR hxC
      have hR_pair : ∀ w : {w : InfinitePlace F // w.IsReal},
          (|x.1 w| ^ a + |x.1 w| ^ (-a)) *
            max (|x.1 w| ^ (s₀.re / 2 - 1)) (|x.1 w| ^ (s₀.re + s₀.re / 2 - 1)) ≤
          2 * max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1)) := fun w ↦ by
        rcases le_total |x.1 w| 1 with hle | hge
        · have h1 : |x.1 w| ^ a + |x.1 w| ^ (-a) ≤ 2 * |x.1 w| ^ (-a) := by
            linarith [Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hxR w)) hle
              (by linarith : -a ≤ a)]
          have h2 : max (|x.1 w| ^ (s₀.re / 2 - 1)) (|x.1 w| ^ (s₀.re + s₀.re / 2 - 1)) ≤
              |x.1 w| ^ (s₀.re / 2 - 1) :=
            max_le le_rfl (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hxR w)) hle
              (by linarith : s₀.re / 2 - 1 ≤ s₀.re + s₀.re / 2 - 1))
          calc (|x.1 w| ^ a + |x.1 w| ^ (-a)) *
                max (|x.1 w| ^ (s₀.re / 2 - 1)) (|x.1 w| ^ (s₀.re + s₀.re / 2 - 1))
              ≤ (2 * |x.1 w| ^ (-a)) * |x.1 w| ^ (s₀.re / 2 - 1) :=
                mul_le_mul h1 h2 (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _))
                  (by positivity)
            _ = 2 * |x.1 w| ^ (a - 1) := by
                rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr (hxR w))]; congr 2; dsimp only [a]; ring
            _ ≤ 2 * max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1)) :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
        · have h1 : |x.1 w| ^ a + |x.1 w| ^ (-a) ≤ 2 * |x.1 w| ^ a := by
            linarith [Real.rpow_le_rpow_of_exponent_le hge (by linarith : -a ≤ a)]
          have h2 : max (|x.1 w| ^ (s₀.re / 2 - 1)) (|x.1 w| ^ (s₀.re + s₀.re / 2 - 1)) ≤
              |x.1 w| ^ (s₀.re + s₀.re / 2 - 1) :=
            max_le (Real.rpow_le_rpow_of_exponent_le hge (by linarith)) le_rfl
          calc (|x.1 w| ^ a + |x.1 w| ^ (-a)) *
                max (|x.1 w| ^ (s₀.re / 2 - 1)) (|x.1 w| ^ (s₀.re + s₀.re / 2 - 1))
              ≤ (2 * |x.1 w| ^ a) * |x.1 w| ^ (s₀.re + s₀.re / 2 - 1) :=
                mul_le_mul h1 h2 (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _))
                  (by positivity)
            _ = 2 * |x.1 w| ^ (a + s₀.re + s₀.re / 2 - 1) := by
                rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr (hxR w))]; congr 2; ring
            _ ≤ 2 * |x.1 w| ^ (b - 1) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hge (by dsimp only [a, b]; linarith)) zero_le_two
            _ ≤ 2 * max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1)) :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
      have hC_pair : ∀ w : {w : InfinitePlace F // w.IsComplex},
          (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a))) *
            max (‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2)) (‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2)) ≤
          2 * max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2)) := fun w ↦ by
        rcases le_total ‖x.2 w‖ 1 with hle | hge
        · have h1 : ‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a)) ≤ 2 * ‖x.2 w‖ ^ (-(2 * a)) := by
            linarith [Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (hxC w)) hle
              (by linarith : -(2 * a) ≤ 2 * a)]
          have h2 : max (‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2))
                (‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2)) ≤
              ‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2) :=
            max_le le_rfl (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (hxC w)) hle
              (by ring_nf; linarith [hs₀] :
                2 * (s₀.re / 2) - 2 ≤ 2 * (s₀.re + s₀.re / 2) - 2))
          calc (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a))) *
                max (‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2))
                  (‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2))
              ≤ (2 * ‖x.2 w‖ ^ (-(2 * a))) * ‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2) :=
                mul_le_mul h1 h2 (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg _) _))
                  (by positivity)
            _ = 2 * ‖x.2 w‖ ^ (2 * a - 2) := by
                rw [mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr (hxC w))]
                congr 2; dsimp only [a]; ring
            _ ≤ 2 * max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2)) :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
        · have h1 : ‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a)) ≤ 2 * ‖x.2 w‖ ^ (2 * a) := by
            linarith [Real.rpow_le_rpow_of_exponent_le hge (by linarith : -(2 * a) ≤ 2 * a)]
          have h2 : max (‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2))
                (‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2)) ≤
              ‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2) :=
            max_le (Real.rpow_le_rpow_of_exponent_le hge (by linarith)) le_rfl
          calc (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a))) *
                max (‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2))
                  (‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2))
              ≤ (2 * ‖x.2 w‖ ^ (2 * a)) * ‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2) :=
                mul_le_mul h1 h2 (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg _) _))
                  (by positivity)
            _ = 2 * ‖x.2 w‖ ^ (2 * a + 2 * (s₀.re + s₀.re / 2) - 2) := by
                rw [mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr (hxC w))]; congr 2; ring
            _ ≤ 2 * ‖x.2 w‖ ^ (2 * b - 2) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hge
                  (by dsimp only [a, b]; ring_nf; linarith [hs₀]))
                zero_le_two
            _ ≤ 2 * max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2)) :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
      have hprodR_pair :
          (∏ w : {w : InfinitePlace F // w.IsReal}, (|x.1 w| ^ a + |x.1 w| ^ (-a))) *
            (∏ w : {w : InfinitePlace F // w.IsReal},
              max (|x.1 w| ^ (s₀.re / 2 - 1)) (|x.1 w| ^ (s₀.re + s₀.re / 2 - 1))) ≤
          2 ^ Fintype.card {w : InfinitePlace F // w.IsReal} *
            ∏ w : {w : InfinitePlace F // w.IsReal},
              max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        exact finset_prod_le_prod Finset.univ _ _ (fun _ _ ↦ by positivity) fun w _ ↦ hR_pair w
      have hprodC_pair :
          (∏ w : {w : InfinitePlace F // w.IsComplex},
              (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a)))) *
            (∏ w : {w : InfinitePlace F // w.IsComplex},
              max (‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2)) (‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2))) ≤
          2 ^ Fintype.card {w : InfinitePlace F // w.IsComplex} *
            ∏ w : {w : InfinitePlace F // w.IsComplex},
              max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        exact finset_prod_le_prod Finset.univ _ _ (fun _ _ ↦ by positivity) fun w _ ↦ hC_pair w
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hstep1 : |archLogNorm x| * ‖archZetaWeight χ z x‖ ≤
          2 * (d : ℝ) * a⁻¹ * 2 ^ d *
            (∏ w : {w : InfinitePlace F // w.IsReal},
              max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1))) *
            (∏ w : {w : InfinitePlace F // w.IsComplex},
              max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2))) := by
        calc |archLogNorm x| * ‖archZetaWeight χ z x‖
            ≤ (2 * (d : ℝ) * a⁻¹ *
                ((∏ w, (|x.1 w| ^ a + |x.1 w| ^ (-a))) *
                  (∏ w, (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a)))))) *
              ((∏ w, max (|x.1 w| ^ (s₀.re / 2 - 1)) (|x.1 w| ^ (s₀.re + s₀.re / 2 - 1))) *
                (∏ w, max (‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2))
                  (‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2)))) :=
              mul_le_mul hlog_le hw_strip (norm_nonneg _) (by positivity)
          _ = 2 * (d : ℝ) * a⁻¹ *
                (((∏ w, (|x.1 w| ^ a + |x.1 w| ^ (-a))) *
                  (∏ w, max (|x.1 w| ^ (s₀.re / 2 - 1)) (|x.1 w| ^ (s₀.re + s₀.re / 2 - 1)))) *
                ((∏ w, (‖x.2 w‖ ^ (2 * a) + ‖x.2 w‖ ^ (-(2 * a)))) *
                  (∏ w, max (‖x.2 w‖ ^ (2 * (s₀.re / 2) - 2))
                    (‖x.2 w‖ ^ (2 * (s₀.re + s₀.re / 2) - 2))))) := by ring
          _ ≤ 2 * (d : ℝ) * a⁻¹ *
                ((2 ^ Fintype.card {w : InfinitePlace F // w.IsReal} *
                  ∏ w, max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1))) *
                (2 ^ Fintype.card {w : InfinitePlace F // w.IsComplex} *
                  ∏ w, max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hprodR_pair hprodC_pair (by positivity) (by positivity)) (by positivity)
          _ = _ := by dsimp only [d]; rw [pow_add]; ring
      dsimp only [bound, archStripMajorant, C', realStripMajorant, complexStripMajorant]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      calc ‖φ x‖ * (|archLogNorm x| * ‖archZetaWeight χ z x‖)
          ≤ (C * (∏ w, (1 + |x.1 w|) ^ (-(K : ℝ))) * (∏ w, (1 + ‖x.2 w‖) ^ (-(K : ℝ)))) *
              (2 * (d : ℝ) * a⁻¹ * 2 ^ d *
                (∏ w, max (|x.1 w| ^ (a - 1)) (|x.1 w| ^ (b - 1))) *
                (∏ w, max (‖x.2 w‖ ^ (2 * a - 2)) (‖x.2 w‖ ^ (2 * b - 2)))) :=
            mul_le_mul (hC x) hstep1 (by positivity) (by positivity)
        _ = _ := by ring
    · filter_upwards [ae_archCoord_ne_zero (F := F)] with x ⟨hxR, hxC⟩ z _
      exact (hasDerivAt_archZetaWeight χ hxR hxC z).const_mul (φ x)
  have hfun : archProductZeta χ φ = fun s : ℂ ↦
      ((2 / Real.pi : ℝ) : ℂ) ^ InfinitePlace.nrComplexPlaces F *
        ∫ x : mixedSpace F, φ x * archZetaWeight χ s x :=
    funext (archProductZeta_def χ φ)
  rw [hfun]
  exact (hd.const_mul (((2 / Real.pi : ℝ) : ℂ) ^
    InfinitePlace.nrComplexPlaces F)).differentiableAt.differentiableWithinAt

end IntegrabilityHolomorphic

end IdelicZeta
