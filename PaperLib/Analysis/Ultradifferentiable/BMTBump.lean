/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.BMTWeight
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Braun–Meise–Taylor Non-Quasianalytic Bump and Cutoff Functions

Constructs compactly supported $C^\infty$ bump and cutoff functions in the Roumieu
ultradifferentiable class defined by a non-quasianalytic BMT weight `ω` and its Young conjugate
`φ^*(t) = youngConjugate ω t`:

1. `Ultradifferentiable.summable_exp_neg_youngConjugate_diff`: summability of
   `k ↦ exp(-(youngConjugate ω (k + 1) - youngConjugate ω k))` under `¬ IsQuasianalyticBMTWeight ω`.
2. `Ultradifferentiable.exists_bmt_unit_bump`: Hörmander infinite box-convolution BMT bump on
   `[-R, R]` with `∫ u = 1` and uniform `C^∞` convergence of partial convolutions.
3. `Ultradifferentiable.exists_bmt_bump_on_Ioo`, `Ultradifferentiable.exists_bmt_cutoff_on_Icc`:
   compactly supported BMT bump and cutoff functions on arbitrary real intervals.
-/

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped Convolution Nat Real

namespace Ultradifferentiable

@[expose] public section

/-! ### Part 1: Summability of `exp (-(φ^*(k + 1) - φ^*(k)))` in the non-quasianalytic case -/

section NonQuasianalyticSummable

private lemma youngConjugate_diff_nonneg {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (k : ℕ) :
    0 ≤ youngConjugate ω (k + 1 : ℝ) - youngConjugate ω k :=
  sub_nonneg.mpr (monotone_youngConjugate hω (by linarith))

private lemma youngConjugate_diff_mono {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {j k : ℕ} (hjk : j ≤ k) :
    youngConjugate ω (j + 1 : ℝ) - youngConjugate ω j ≤
      youngConjugate ω (k + 1 : ℝ) - youngConjugate ω k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    have hconv := (convexOn_univ_youngConjugate hω).slope_mono_adjacent
      (Set.mem_univ (m : ℝ)) (Set.mem_univ ((m + 2 : ℕ) : ℝ))
      (by linarith : (m : ℝ) < (m : ℝ) + 1) (by push_cast; linarith)
    rw [show ((m : ℝ) + 1) - m = 1 by ring,
      show ((m + 2 : ℕ) : ℝ) - ((m : ℝ) + 1) = 1 by push_cast; ring, div_one, div_one] at hconv
    simpa [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring] using hconv

private lemma youngConjugate_nat_sub_zero_eq_sum {ω : ℝ → ℝ} (n : ℕ) :
    youngConjugate ω n - youngConjugate ω 0 =
      ∑ j ∈ Finset.range n, (youngConjugate ω (j + 1 : ℝ) - youngConjugate ω j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring

private lemma count_le_bmt_of_le_exp {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {t : ℝ} (ht : 1 ≤ t)
    {n : ℕ} (hn : ∀ j ∈ Finset.range n,
      Real.exp (youngConjugate ω (j + 1 : ℝ) - youngConjugate ω j) ≤ t) :
    (n : ℝ) ≤ ω (Real.exp 1 * t) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hsum_le : ∑ j ∈ Finset.range n, (youngConjugate ω (j + 1 : ℝ) - youngConjugate ω j) ≤
      (n : ℝ) * Real.log t :=
    (Finset.sum_le_sum fun j hj ↦ by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hn j hj)).trans_eq
      (by simp [nsmul_eq_mul])
  have hconj_le : youngConjugate ω n ≤ youngConjugate ω 0 + (n : ℝ) * Real.log t := by
    linarith [youngConjugate_nat_sub_zero_eq_sum (ω := ω) n]
  have hlow := le_youngConjugate hω (add_nonneg zero_le_one (Real.log_nonneg ht)) n
  rw [Real.exp_add, Real.exp_log ht0] at hlow
  linarith [hlow.trans hconj_le, youngConjugate_zero_nonpos hω]

private lemma integrableOn_bmt_dilated_div_sq {ω : ℝ → ℝ}
    (hnqa : ¬ IsQuasianalyticBMTWeight ω) :
    IntegrableOn (fun t : ℝ ↦ ω (Real.exp 1 * t) / t ^ 2) (Set.Ici 1) := by
  have hint_sub : IntegrableOn (fun u : ℝ ↦ ω u / u ^ 2) (Set.Ioi (Real.exp 1)) :=
    ((not_isQuasianalyticBMTWeight_iff ω).mp hnqa).mono_set
      (Set.Ioi_subset_Ici (Real.one_le_exp zero_le_one))
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hcomp :
      IntegrableOn (fun t : ℝ ↦ Real.exp 1 ^ 2 * (ω (Real.exp 1 * t) / (Real.exp 1 * t) ^ 2))
        (Set.Ioi 1) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ ω u / u ^ 2) 1 he_pos).mpr
      (by simpa [mul_one] using hint_sub)).const_mul (Real.exp 1 ^ 2)
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact hcomp.congr_fun (fun t ht ↦ by field_simp [(zero_lt_one.trans ht).ne', he_pos.ne'])
    measurableSet_Ioi

/-- Summability of `k ↦ exp (-(youngConjugate ω (k + 1) - youngConjugate ω k))` for every
non-quasianalytic BMT weight `ω`. -/
theorem summable_exp_neg_youngConjugate_diff {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hnqa : ¬ IsQuasianalyticBMTWeight ω) :
    Summable fun k : ℕ ↦ Real.exp (-(youngConjugate ω (k + 1 : ℝ) - youngConjugate ω k)) := by
  let θ : ℕ → ℝ := fun k ↦ youngConjugate ω (k + 1 : ℝ) - youngConjugate ω k
  let a : ℕ → ℝ := fun k ↦ Real.exp (-θ k)
  let g : ℝ → ℝ := fun t ↦ ω (Real.exp 1 * t) / t ^ 2
  have hbound : ∀ K : ℕ, ∑ k ∈ Finset.range K, a k ≤ ∫ t in Set.Ici (1 : ℝ), g t := fun K ↦ by
    let f : ℕ → ℝ → ℝ := fun k t ↦ if Real.exp (θ k) ≤ t then t ^ (-2 : ℝ) else 0
    have hf_int : ∀ k : ℕ, IntegrableOn (f k) (Set.Ici 1) := fun k ↦ by
      have heq_on : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ici (Real.exp (θ k))) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact integrableOn_Ioi_rpow_of_lt (by norm_num) (Real.exp_pos _)
      exact (heq_on.integrable_indicator measurableSet_Ici).integrableOn.congr_fun
        (fun t _ ↦ by simp [f, Set.indicator, Set.mem_Ici]) measurableSet_Ici
    have hf_eval : ∀ k : ℕ, ∫ t in Set.Ici (1 : ℝ), f k t = a k := fun k ↦ by
      have h1le : 1 ≤ Real.exp (θ k) := Real.one_le_exp (youngConjugate_diff_nonneg hω k)
      have heq : (Set.Ici (1 : ℝ)).indicator (f k) =
          (Set.Ici (Real.exp (θ k))).indicator (fun t : ℝ ↦ t ^ (-2 : ℝ)) := by
        ext t; by_cases ht1 : 1 ≤ t <;> by_cases htk : Real.exp (θ k) ≤ t <;>
          simp [f, Set.indicator, Set.mem_Ici, ht1, htk]
        linarith
      rw [← integral_indicator measurableSet_Ici, heq, integral_indicator measurableSet_Ici,
        integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by norm_num) (Real.exp_pos _),
        show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg (Real.exp_pos _).le, Real.rpow_one,
        ← Real.exp_neg]
      dsimp [a]; ring
    rw [show ∑ k ∈ Finset.range K, a k = ∫ t in Set.Ici (1 : ℝ), ∑ k ∈ Finset.range K, f k t by
      rw [integral_finsetSum _ (fun k _ ↦ hf_int k)]
      exact Finset.sum_congr rfl fun k _ ↦ (hf_eval k).symm]
    refine setIntegral_mono_on (integrable_finsetSum _ fun k _ ↦ hf_int k)
      (integrableOn_bmt_dilated_div_sq hnqa) measurableSet_Ici fun t ht ↦ ?_
    have ht1 : 1 ≤ t := ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    let S := (Finset.range K).filter (fun k ↦ Real.exp (θ k) ≤ t)
    have hsum_f : ∑ k ∈ Finset.range K, f k t = (S.card : ℝ) / t ^ 2 := by
      rw [Finset.sum_congr rfl (fun k hk ↦ show f k t = (if k ∈ S then (1 : ℝ) else 0) *
          t ^ (-2 : ℝ) by simp only [f, S, Finset.mem_filter, hk, true_and]; split_ifs <;> ring),
        ← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Real.rpow_neg ht0.le,
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    have hcard_le : (S.card : ℝ) ≤ ω (Real.exp 1 * t) := by
      by_cases hne : S.Nonempty
      · let m := S.max' hne
        have hm_exp : Real.exp (θ m) ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
        have hcard_le_m : S.card ≤ m + 1 := by
          simpa [Finset.card_range] using Finset.card_le_card fun k hk ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S k hk))
        exact (Nat.cast_le.mpr hcard_le_m).trans (count_le_bmt_of_le_exp hω ht1 fun j hj ↦
          (Real.exp_le_exp.mpr (youngConjugate_diff_mono hω
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).trans hm_exp)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        exact hω.nonneg (mul_nonneg (Real.exp_pos 1).le ht0.le)
    rw [hsum_f]
    exact div_le_div_of_nonneg_right hcard_le (sq_nonneg t)
  exact summable_of_sum_range_le (fun k ↦ (Real.exp_pos _).le) hbound

end NonQuasianalyticSummable

/-! ### Part 1 (cont.): Hörmander infinite box convolution, BMT bumps, and cutoffs -/

section BoxConvolution

private lemma support_iteratedDeriv_subset_tsupport {f : ℝ → ℝ} (m : ℕ) :
    Function.support (iteratedDeriv m f) ⊆ tsupport f := fun x hx ↦
  support_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) m fun h0 ↦
    hx (by rw [iteratedDeriv_eq_iteratedFDeriv, h0]; simp)

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m f) :=
  hf.of_isClosed_subset isClosed_closure
    (closure_minimal (support_iteratedDeriv_subset_tsupport m) isClosed_closure)

private lemma integral_eq_intervalIntegral_of_support {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hs : Function.support f ⊆ Set.Icc (-R) R) : ∫ x, f x = ∫ x in (-R)..R, f x := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  congr 1; ext x; by_cases hx : x ∈ Set.Icc (-R) R
  · simp [hx]
  · simp [hx, notMem_support.mp (mt (fun h ↦ hs h) hx)]

private noncomputable def boxKernel (r x : ℝ) : ℝ :=
  (2 * r)⁻¹ • Set.indicator (Set.Icc (-r) r) (1 : ℝ → ℝ) x

private lemma boxKernel_eq_indicator (r : ℝ) :
    boxKernel r = (Set.Icc (-r) r).indicator (fun _ ↦ (2 * r)⁻¹) := by
  ext x; by_cases hx : x ∈ Set.Icc (-r) r <;> simp [boxKernel, hx]

private lemma boxKernel_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ boxKernel r x := by
  rw [boxKernel_eq_indicator]
  by_cases hx : x ∈ Set.Icc (-r) r
  · simp only [Set.indicator_of_mem hx]; positivity
  · simp [hx]

private lemma boxKernel_le {r : ℝ} (hr : 0 < r) (x : ℝ) : boxKernel r x ≤ (2 * r)⁻¹ := by
  rw [boxKernel_eq_indicator]
  by_cases hx : x ∈ Set.Icc (-r) r
  · simp [hx]
  · simp only [Set.indicator_of_notMem hx]; exact inv_nonneg.mpr (by linarith)

private lemma support_boxKernel_subset (r : ℝ) :
    Function.support (boxKernel r) ⊆ Set.Icc (-r) r := fun _ hx ↦
  by_contra fun hnot ↦ hx (by simp [boxKernel, Set.indicator_of_notMem hnot])

private lemma hasCompactSupport_boxKernel (r : ℝ) : HasCompactSupport (boxKernel r) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_boxKernel_subset r)

private lemma integrable_boxKernel (r : ℝ) : Integrable (boxKernel r) volume := by
  rw [boxKernel_eq_indicator, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (hs := measure_Icc_lt_top.ne)

private lemma integral_boxKernel {r : ℝ} (hr : 0 < r) : ∫ x, boxKernel r x = 1 := by
  rw [boxKernel_eq_indicator, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const, smul_eq_mul]
  have h2r : (2 * r) ≠ 0 := by positivity
  calc (r - -r) * (2 * r)⁻¹ = (2 * r) * (2 * r)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ h2r

private lemma convolution_boxKernel_eq {f : ℝ → ℝ} (_hf : Integrable f volume) {r : ℝ}
    (hr : 0 < r) (x : ℝ) :
    (f ⋆ boxKernel r) x = (2 * r)⁻¹ * ∫ y in (x - r)..(x + r), f y := by
  rw [convolution_lsmul_swap]
  have hrew : (fun t ↦ f (x - t) • boxKernel r t) =
      (Set.Icc (-r) r).indicator (fun t ↦ (2 * r)⁻¹ * f (x - t)) := by
    ext t; by_cases ht : t ∈ Set.Icc (-r) r <;> simp [boxKernel, ht, mul_comm]
  rw [hrew, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left]
  simp [sub_neg_eq_add]

private lemma continuous_convolution_boxKernel {f : ℝ → ℝ} (hf : Integrable f volume)
    {r : ℝ} (hr : 0 < r) : Continuous (f ⋆ boxKernel r) := by
  have hprim := intervalIntegral.continuous_primitive (fun _ _ ↦ hf.intervalIntegrable) 0
  have heq : (f ⋆ boxKernel r) = fun x : ℝ ↦
      (2 * r)⁻¹ * ((∫ y in (0 : ℝ)..(x + r), f y) - (∫ y in (0 : ℝ)..(x - r), f y)) := by
    ext x; rw [convolution_boxKernel_eq hf hr x]
    exact congrArg _ (intervalIntegral.integral_interval_sub_left
      hf.intervalIntegrable hf.intervalIntegrable).symm
  rw [heq]
  exact continuous_const.mul ((hprim.comp (continuous_id.add continuous_const)).sub
    (hprim.comp (continuous_id.sub continuous_const)))

private lemma integrable_convolution_boxKernel {f : ℝ → ℝ} (hf : Integrable f volume) (r : ℝ) :
    Integrable (f ⋆ boxKernel r) volume :=
  hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_boxKernel r)

private lemma hasCompactSupport_convolution_boxKernel {f : ℝ → ℝ} (hcf : HasCompactSupport f)
    (r : ℝ) : HasCompactSupport (f ⋆ boxKernel r) :=
  hcf.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hasCompactSupport_boxKernel r)

private lemma support_convolution_boxKernel_subset {f : ℝ → ℝ} {S r : ℝ}
    (hs : Function.support f ⊆ Set.Icc (-S) S) :
    Function.support (f ⋆ boxKernel r) ⊆ Set.Icc (-(S + r)) (S + r) := by
  intro z hz
  rcases Set.mem_add.mp (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
    (f := f) (g := boxKernel r) (μ := volume) hz) with ⟨x, hx, y, hy, rfl⟩
  exact ⟨by linarith [(hs hx).1, (support_boxKernel_subset r hy).1],
    by linarith [(hs hx).2, (support_boxKernel_subset r hy).2]⟩

private lemma integral_convolution_boxKernel {f : ℝ → ℝ} (hf : Integrable f volume)
    {r : ℝ} (hr : 0 < r) : ∫ x, (f ⋆ boxKernel r) x = ∫ x, f x := by
  rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf (integrable_boxKernel r),
    ContinuousLinearMap.lsmul_apply, smul_eq_mul, integral_boxKernel hr, mul_one]

private lemma convolution_boxKernel_nonneg {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y)
    {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ (f ⋆ boxKernel r) x := by
  rw [convolution_def]
  exact integral_nonneg fun t ↦ by
    simpa [ContinuousLinearMap.lsmul_apply] using mul_nonneg (hf t) (boxKernel_nonneg hr (x - t))

private lemma abs_convolution_boxKernel_le {f : ℝ → ℝ} (hf : Integrable f volume)
    {M r : ℝ} (hr : 0 < r) (hM : ∀ y, |f y| ≤ M) (x : ℝ) :
    |(f ⋆ boxKernel r) x| ≤ M := by
  rw [convolution_boxKernel_eq hf hr x, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := x - r)
    (b := x + r) fun y _ ↦ by simpa [Real.norm_eq_abs] using hM y
  rw [Real.norm_eq_abs, show (x + r) - (x - r) = 2 * r by ring,
    abs_of_pos (mul_pos two_pos hr)] at hint
  calc (2 * r)⁻¹ * |∫ y in (x - r)..(x + r), f y|
      ≤ (2 * r)⁻¹ * (M * (2 * r)) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = M := by field_simp [(mul_pos two_pos hr).ne']

private lemma convolution_boxKernel_assoc {f : ℝ → ℝ} (hf : Integrable f volume)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (f ⋆ boxKernel r₁) ⋆ boxKernel r₂ = f ⋆ (boxKernel r₁ ⋆ boxKernel r₂) := by
  have hL : ∀ x y z : ℝ,
      ContinuousLinearMap.lsmul ℝ ℝ ((ContinuousLinearMap.lsmul ℝ ℝ x) y) z =
        ContinuousLinearMap.lsmul ℝ ℝ x ((ContinuousLinearMap.lsmul ℝ ℝ y) z) :=
    fun x y z ↦ by simp [mul_assoc]
  have hnorm : (fun x ↦ |boxKernel r₁ x|) ⋆[ContinuousLinearMap.mul ℝ ℝ]
      (fun x ↦ |boxKernel r₂ x|) = boxKernel r₁ ⋆ boxKernel r₂ := by
    ext x; simp only [convolution_def, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    congr 1; ext t
    rw [abs_of_nonneg (boxKernel_nonneg hr₁ t), abs_of_nonneg (boxKernel_nonneg hr₂ (x - t))]
  ext x
  refine convolution_assoc (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) hL
    hf.aestronglyMeasurable (integrable_boxKernel r₁).aestronglyMeasurable
    (integrable_boxKernel r₂).aestronglyMeasurable
    (hf.ae_convolution_exists _ (integrable_boxKernel r₁))
    ((integrable_boxKernel r₁).norm.ae_convolution_exists _ (integrable_boxKernel r₂).norm) ?_
  change ConvolutionExistsAt (fun x ↦ |f x|)
    ((fun x ↦ |boxKernel r₁ x|) ⋆[ContinuousLinearMap.mul ℝ ℝ] fun x ↦ |boxKernel r₂ x|)
    x (ContinuousLinearMap.mul ℝ ℝ) volume
  rw [hnorm]
  exact ((hasCompactSupport_boxKernel r₁).convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (hasCompactSupport_boxKernel r₂)).convolutionExists_right _ hf.norm.locallyIntegrable
    (continuous_convolution_boxKernel (integrable_boxKernel r₁) hr₂) x

private lemma convolution_boxKernel_comm {f : ℝ → ℝ} (hf : Integrable f volume)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (f ⋆ boxKernel r₁) ⋆ boxKernel r₂ = (f ⋆ boxKernel r₂) ⋆ boxKernel r₁ := by
  rw [convolution_boxKernel_assoc hf hr₁ hr₂, convolution_boxKernel_assoc hf hr₂ hr₁]
  congr 1
  exact convolution_symm (ContinuousLinearMap.lsmul ℝ ℝ) (by ext; simp)

private lemma hasDerivAt_convolution_boxKernel {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_cont : Continuous f) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (f ⋆ boxKernel r) ((2 * r)⁻¹ * (f (x + r) - f (x - r))) x := by
  have heq : (f ⋆ boxKernel r) = fun y : ℝ ↦
      (2 * r)⁻¹ * ((∫ t in (0 : ℝ)..(y + r), f t) - (∫ t in (0 : ℝ)..(y - r), f t)) := by
    ext y; rw [convolution_boxKernel_eq hf_int hr y]
    exact congrArg _ (intervalIntegral.integral_interval_sub_left
      hf_int.intervalIntegrable hf_int.intervalIntegrable).symm
  have hd (c : ℝ) : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..(y + c), f t) (f (x + c)) x := by
    have hF := intervalIntegral.integral_hasDerivAt_right (hf_int.intervalIntegrable (a := 0))
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 (x + c))) hf_cont.continuousAt
    simpa [Function.comp_def] using hF.comp x ((hasDerivAt_id x).add_const c)
  rw [heq]
  have hd_minus := hd (-r)
  simp only [← sub_eq_add_neg] at hd_minus
  exact ((hd r).sub hd_minus).const_mul (2 * r)⁻¹

private lemma iteratedDeriv_comp_add_const_real {f : ℝ → ℝ} (m : ℕ) (a x : ℝ) :
    iteratedDeriv m (fun y ↦ f (y + a)) x = iteratedDeriv m f (x + a) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv m (fun y ↦ f (y + a)) =
      fun y ↦ iteratedDeriv m f (y + a) from funext ih]
    exact deriv_comp_add_const (iteratedDeriv m f) a x

private lemma contDiff_succ_convolution_boxKernel {f : ℝ → ℝ} (hf_int : Integrable f volume)
    {m : ℕ} (hf_cd : ContDiff ℝ m f) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (m + 1 : ℕ) (f ⋆ boxKernel r) ∧
      ∀ x : ℝ, iteratedDeriv (m + 1) (f ⋆ boxKernel r) x =
        (2 * r)⁻¹ * (iteratedDeriv m f (x + r) - iteratedDeriv m f (x - r)) := by
  have hderiv : ∀ x : ℝ, deriv (f ⋆ boxKernel r) x = (2 * r)⁻¹ * (f (x + r) - f (x - r)) :=
    fun x ↦ (hasDerivAt_convolution_boxKernel hf_int hf_cd.continuous hr x).deriv
  have hderiv_cd : ContDiff ℝ m (deriv (f ⋆ boxKernel r)) := by
    rw [show deriv (f ⋆ boxKernel r) = fun x ↦ (2 * r)⁻¹ * (f (x + r) - f (x - r)) from
      funext hderiv]
    exact contDiff_const.mul ((hf_cd.comp (contDiff_id.add contDiff_const)).sub
      (hf_cd.comp (contDiff_id.sub contDiff_const)))
  refine ⟨contDiff_succ_iff_deriv.mpr ⟨fun x ↦
    (hasDerivAt_convolution_boxKernel hf_int hf_cd.continuous hr x).differentiableAt,
    fun h ↦ absurd h (by simp), hderiv_cd⟩, fun x ↦ ?_⟩
  rw [iteratedDeriv_succ', show deriv (f ⋆ boxKernel r) =
    fun y ↦ (2 * r)⁻¹ * (f (y + r) - f (y - r)) from funext hderiv,
    iteratedDeriv_const_mul_field]
  congr 1
  have hplus : ContDiffAt ℝ m (fun y ↦ f (y + r)) x :=
    (hf_cd.comp (contDiff_id.add contDiff_const)).contDiffAt
  have hminus : ContDiffAt ℝ m (fun y ↦ f (y - r)) x :=
    (hf_cd.comp (contDiff_id.sub contDiff_const)).contDiffAt
  change iteratedDeriv m ((fun y ↦ f (y + r)) - (fun y ↦ f (y - r))) x = _
  rw [iteratedDeriv_sub hplus hminus, iteratedDeriv_comp_add_const_real m r x,
    show (fun y ↦ f (y - r)) = fun y ↦ f (y + (-r)) from funext fun y ↦ by ring_nf,
    iteratedDeriv_comp_add_const_real m (-r) x, ← sub_eq_add_neg]

private lemma iteratedDeriv_convolution_boxKernel {f : ℝ → ℝ} (hcf : HasCompactSupport f)
    {m : ℕ} (hf_cd : ContDiff ℝ (m + 1 : ℕ) f) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv m (f ⋆ boxKernel r) = (iteratedDeriv m f) ⋆ boxKernel r := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_cont := hf_cd.continuous_iteratedDeriv (m := m)
      (by exact_mod_cast (by omega : m ≤ m + 1 + 1))
    have hm_cd1 : ContDiff ℝ 1 (iteratedDeriv m f) :=
      ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := m)).mp
        (hf_cd.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 1 + 1)))).2
    ext x
    rw [iteratedDeriv_succ, ih (hf_cd.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 1 + 1))),
      (hasDerivAt_convolution_boxKernel (hm_cont.integrable_of_hasCompactSupport
        (hasCompactSupport_iteratedDeriv hcf m)) hm_cd1.continuous hr x).deriv]
    have hm1_cont := hf_cd.continuous_iteratedDeriv (m := m + 1)
      (by exact_mod_cast (by omega : m + 1 ≤ m + 1 + 1))
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hm_cd1.differentiable one_ne_zero y).hasDerivAt.congr_deriv
          (by rw [← iteratedDeriv_succ])) (hm1_cont.intervalIntegrable (x - r) (x + r)),
      convolution_boxKernel_eq (hm1_cont.integrable_of_hasCompactSupport
        (hasCompactSupport_iteratedDeriv hcf (m + 1))) hr x]

private lemma abs_convolution_boxKernel_sub_self_le {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_cd1 : ContDiff ℝ 1 g) {L r : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hderiv : ∀ y : ℝ, |deriv g y| ≤ L) (x : ℝ) :
    |(g ⋆ boxKernel r) x - g x| ≤ r * L := by
  rw [convolution_boxKernel_eq hg_int hr x]
  have hconst : g x = (2 * r)⁻¹ * ∫ _y in (x - r)..(x + r), g x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have h2r : 2 * r ≠ 0 := by positivity
    calc g x = (2 * r)⁻¹ * ((2 * r) * g x) := by field_simp [h2r]
      _ = (2 * r)⁻¹ * (((x + r) - (x - r)) • g x) := by rw [smul_eq_mul]; congr 2; ring
  calc |((2 * r)⁻¹ * ∫ y in (x - r)..(x + r), g y) - g x|
      = |(2 * r)⁻¹ * ((∫ y in (x - r)..(x + r), g y) - (∫ _y in (x - r)..(x + r), g x))| := by
          conv_lhs => rw [hconst]; rw [← mul_sub]
    _ = (2 * r)⁻¹ * |∫ y in (x - r)..(x + r), (g y - g x)| := by
          rw [intervalIntegral.integral_sub (hg_cd1.continuous.intervalIntegrable _ _)
            intervalIntegrable_const, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    _ ≤ r * L := by
          have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y ↦ g y - g x)
            (a := x - r) (b := x + r) fun y hy ↦ by
              have hy' : y ∈ Set.Icc (x - r) (x + r) := by
                simpa [Set.uIcc_of_le (by linarith : x - r ≤ x + r)] using
                  Set.uIoc_subset_uIcc hy
              have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (x := x) (y := y)
                (fun z _ ↦ hg_cd1.differentiable one_ne_zero z)
                (fun z _ ↦ by simpa [Real.norm_eq_abs] using hderiv z) convex_univ trivial trivial
              have hdist : ‖y - x‖ ≤ r := by
                rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
              exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hL)
          rw [Real.norm_eq_abs] at hint
          rw [show (x + r) - (x - r) = 2 * r by ring, abs_of_pos (mul_pos two_pos hr)] at hint
          calc (2 * r)⁻¹ * |∫ y in (x - r)..(x + r), (g y - g x)|
              ≤ (2 * r)⁻¹ * ((L * r) * (2 * r)) := mul_le_mul_of_nonneg_left hint (by positivity)
            _ = r * L := by field_simp [(mul_pos two_pos hr).ne']

private noncomputable def boxConvSeq (b : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => boxKernel (b 0)
  | k + 1 => (boxConvSeq b k) ⋆ boxKernel (b (k + 1))

private noncomputable def applyBoxPrefix (b : ℕ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | m + 1, g => (applyBoxPrefix b m g) ⋆ boxKernel (b (m + 1))

private noncomputable def boxConvTail (b : ℕ → ℝ) (m : ℕ) : ℕ → ℝ → ℝ
  | 0 => boxKernel (b 0)
  | n + 1 => (boxConvTail b m n) ⋆ boxKernel (b (m + n + 1))

private lemma applyBoxPrefix_comm_right (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) {f : ℝ → ℝ}
    (hf_int : Integrable f volume) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    applyBoxPrefix b m (f ⋆ boxKernel r) = (applyBoxPrefix b m f) ⋆ boxKernel r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [applyBoxPrefix]
    rw [ih, convolution_boxKernel_comm _ (hb (m + 1)) hr]
    clear ih
    induction m with
    | zero => exact hf_int
    | succ m ihm => exact integrable_convolution_boxKernel ihm (b (m + 1))

private lemma boxConvSeq_add_eq_applyBoxPrefix (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (m n : ℕ) :
    boxConvSeq b (m + n) = applyBoxPrefix b m (boxConvTail b m n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]; dsimp [boxConvTail]
    induction m with
    | zero => rfl
    | succ m ih => dsimp [boxConvSeq, applyBoxPrefix]; rw [ih]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by ring]
    dsimp [boxConvSeq, boxConvTail]; rw [ih]
    have htail_int : Integrable (boxConvTail b m n) volume := by
      clear ih
      induction n with
      | zero => exact integrable_boxKernel (b 0)
      | succ n ihn => exact integrable_convolution_boxKernel ihn (b (m + n + 1))
    exact (applyBoxPrefix_comm_right b hb htail_int (hb (m + n + 1)) m).symm

private lemma boxConvTail_props (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (m n : ℕ) :
    Integrable (boxConvTail b m n) volume ∧
      HasCompactSupport (boxConvTail b m n) ∧
      (∀ x, 0 ≤ boxConvTail b m n x) ∧
      (∀ x, |boxConvTail b m n x| ≤ (2 * b 0)⁻¹) ∧
      (1 ≤ n → Continuous (boxConvTail b m n)) := by
  induction n with
  | zero =>
    refine ⟨integrable_boxKernel (b 0), hasCompactSupport_boxKernel (b 0),
      boxKernel_nonneg (hb 0), fun x ↦ ?_, fun h ↦ (Nat.not_succ_le_zero 0 h).elim⟩
    dsimp [boxConvTail]; rw [abs_of_nonneg (boxKernel_nonneg (hb 0) x)]; exact boxKernel_le (hb 0) x
  | succ n ih =>
    rcases ih with ⟨hint, hsupp, hnn, hbd, _⟩
    exact ⟨integrable_convolution_boxKernel hint _,
      hasCompactSupport_convolution_boxKernel hsupp _,
      convolution_boxKernel_nonneg hnn (hb _),
      abs_convolution_boxKernel_le hint (hb _) hbd,
      fun _ ↦ continuous_convolution_boxKernel hint (hb _)⟩

private lemma applyBoxPrefix_contDiff_and_bound (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) :
    ∀ (m : ℕ) {w : ℝ → ℝ}, Integrable w volume → Continuous w →
      ∀ M ≥ (0 : ℝ), (∀ x, |w x| ≤ M) →
      ContDiff ℝ m (applyBoxPrefix b m w) ∧
        ∀ x, |iteratedDeriv m (applyBoxPrefix b m w) x| ≤
          M * ∏ j ∈ Finset.Icc 1 m, (b j)⁻¹ := by
  intro m; induction m with
  | zero =>
    intro w _ hw_cont M _ hM
    exact ⟨contDiff_zero.mpr hw_cont, fun x ↦ by simpa [applyBoxPrefix] using hM x⟩
  | succ m ih =>
    intro w hw_int hw_cont M hM0 hM
    rcases ih hw_int hw_cont M hM0 hM with ⟨hcd_m, hbd_m⟩
    have hpre_int : Integrable (applyBoxPrefix b m w) volume := by
      clear ih hcd_m hbd_m
      induction m with
      | zero => exact hw_int
      | succ m ihm => exact integrable_convolution_boxKernel ihm _
    have hbm1 := hb (m + 1)
    obtain ⟨hcd_succ, hid⟩ := contDiff_succ_convolution_boxKernel hpre_int hcd_m hbm1
    refine ⟨hcd_succ, fun x ↦ ?_⟩
    change |iteratedDeriv (m + 1) ((applyBoxPrefix b m w) ⋆ boxKernel (b (m + 1))) x| ≤ _
    rw [hid x, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    have hdiff : |iteratedDeriv m (applyBoxPrefix b m w) (x + b (m + 1)) -
        iteratedDeriv m (applyBoxPrefix b m w) (x - b (m + 1))| ≤
        2 * (M * ∏ j ∈ Finset.Icc 1 m, (b j)⁻¹) :=
      (abs_sub _ _).trans ((add_le_add (hbd_m _) (hbd_m _)).trans_eq (by ring))
    have hprod : ∏ j ∈ Finset.Icc 1 (m + 1), (b j)⁻¹ =
        (∏ j ∈ Finset.Icc 1 m, (b j)⁻¹) * (b (m + 1))⁻¹ := by
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext j; simp; omega,
        Finset.prod_insert (by simp), mul_comm]
    rw [hprod]
    calc (2 * b (m + 1))⁻¹ * _
        ≤ (2 * b (m + 1))⁻¹ * (2 * (M * ∏ j ∈ Finset.Icc 1 m, (b j)⁻¹)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = M * ((∏ j ∈ Finset.Icc 1 m, (b j)⁻¹) * (b (m + 1))⁻¹) := by field_simp [hbm1.ne']

private lemma boxConvSeq_props (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (k : ℕ) :
    Integrable (boxConvSeq b k) volume ∧ HasCompactSupport (boxConvSeq b k) ∧
      (∀ x, 0 ≤ boxConvSeq b k x) ∧ ∫ x, boxConvSeq b k x = 1 ∧
      Function.support (boxConvSeq b k) ⊆
        Set.Icc (-∑ j ∈ Finset.range (k + 1), b j) (∑ j ∈ Finset.range (k + 1), b j) := by
  induction k with
  | zero =>
    exact ⟨integrable_boxKernel _, hasCompactSupport_boxKernel _, boxKernel_nonneg (hb 0),
      integral_boxKernel (hb 0), by simpa [boxConvSeq] using support_boxKernel_subset (b 0)⟩
  | succ k ih =>
    rcases ih with ⟨hint, hsupp, hnn, hinteg, hsub⟩
    exact ⟨integrable_convolution_boxKernel hint _, hasCompactSupport_convolution_boxKernel hsupp _,
      convolution_boxKernel_nonneg hnn (hb _),
      (integral_convolution_boxKernel hint (hb _)).trans hinteg, by
      simpa [boxConvSeq, Finset.sum_range_succ] using
        support_convolution_boxKernel_subset (r := b (k + 1)) hsub⟩

private lemma boxConvSeq_contDiff_and_bound (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
    {m k : ℕ} (hk : m + 1 ≤ k) :
    ContDiff ℝ m (boxConvSeq b k) ∧ ∀ x, |iteratedDeriv m (boxConvSeq b k) x| ≤
      (2 * b 0)⁻¹ * ∏ j ∈ Finset.Icc 1 m, (b j)⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = m + n := ⟨k - m, by omega⟩
  obtain ⟨hint, _, _, hbd, hcont⟩ := boxConvTail_props b hb m n
  rw [boxConvSeq_add_eq_applyBoxPrefix b hb m n]
  have hb0 := hb 0
  exact applyBoxPrefix_contDiff_and_bound b hb m hint (hcont (by omega)) (2 * b 0)⁻¹
    (by positivity) hbd

/-- Hörmander's infinite box-convolution BMT bump function: for any non-quasianalytic BMT weight
`ω`, there exist `R > 0`, `C > 0`, and `u ∈ C^∞(ℝ, ℝ)` obtained as the uniform `C^∞` limit of
iterated box convolutions with `0 ≤ u`, `tsupport u ⊆ [-R, R]`, `∫ u = 1`, and
`|iteratedDeriv m u x| ≤ C * Real.exp (youngConjugate ω m)` for all `m : ℕ` and `x : ℝ`. -/
theorem exists_bmt_unit_bump {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hnqa : ¬ IsQuasianalyticBMTWeight ω) :
    ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∃ u : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ (∀ x, 0 ≤ u x) ∧
        tsupport u ⊆ Set.Icc (-R) R ∧ ∫ x, u x = 1 ∧
        ∀ m : ℕ, ∀ x : ℝ, |iteratedDeriv m u x| ≤ C * Real.exp (youngConjugate ω m) := by
  let b : ℕ → ℝ := fun j ↦ match j with
    | 0 => 1
    | k + 1 => Real.exp (-(youngConjugate ω (k + 1 : ℝ) - youngConjugate ω k))
  have hb_pos : ∀ j, 0 < b j := fun j ↦ match j with
    | 0 => zero_lt_one
    | _ + 1 => Real.exp_pos _
  have hb_sum : Summable b := by
    rw [← summable_nat_add_iff 1]
    simpa [b] using summable_exp_neg_youngConjugate_diff hω hnqa
  let R : ℝ := ∑' j, b j
  have hR_pos : 0 < R := (hb_pos 0).trans_le (hb_sum.le_tsum 0 (fun j _ ↦ (hb_pos j).le))
  let u_seq : ℕ → ℝ → ℝ := boxConvSeq b
  have hprod_eq : ∀ m : ℕ,
      (2 * b 0)⁻¹ * ∏ j ∈ Finset.Icc 1 m, (b j)⁻¹ =
        ((2 : ℝ)⁻¹ * Real.exp (ω 1)) * Real.exp (youngConjugate ω m) := by
    intro m
    have hprod_exp : ∏ j ∈ Finset.Icc 1 m, (b j)⁻¹ =
        Real.exp (youngConjugate ω m - youngConjugate ω 0) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext j; simp; omega,
          Finset.prod_insert (by simp), ih]
        have hstep : (b (m + 1))⁻¹ =
            Real.exp (youngConjugate ω ((m + 1 : ℕ) : ℝ) - youngConjugate ω m) := by
          dsimp [b]; rw [Real.exp_neg, inv_inv]; push_cast; rfl
        rw [hstep, ← Real.exp_add]; congr 1; push_cast; ring
    rw [show b 0 = 1 from rfl, mul_one, hprod_exp, youngConjugate_zero hω,
      sub_neg_eq_add, Real.exp_add]
    ring
  have hdiff_step : ∀ m k : ℕ, m + 2 ≤ k → ∀ x : ℝ,
      |iteratedDeriv m (u_seq (k + 1)) x - iteratedDeriv m (u_seq k) x| ≤
        (((2 : ℝ)⁻¹ * Real.exp (ω 1)) * Real.exp (youngConjugate ω (m + 1 : ℕ))) * b (k + 1) := by
    intro m k hk x
    obtain ⟨hcd_m1, hbd_m1⟩ := boxConvSeq_contDiff_and_bound b hb_pos (m := m + 1) (k := k) hk
    obtain ⟨_, hsupp_k, _, _, _⟩ := boxConvSeq_props b hb_pos k
    have hm_int : Integrable (iteratedDeriv m (u_seq k)) volume :=
      (hcd_m1.continuous_iteratedDeriv (m := m)
        (by exact_mod_cast Nat.le_succ m)).integrable_of_hasCompactSupport
        (hasCompactSupport_iteratedDeriv hsupp_k m)
    have hM0 : 0 ≤ (2 * b 0)⁻¹ * ∏ j ∈ Finset.Icc 1 (m + 1), (b j)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (hb_pos 0).le))
        (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hb_pos j).le)
    have hiter : iteratedDeriv m (u_seq (k + 1)) x =
        (iteratedDeriv m (u_seq k) ⋆ boxKernel (b (k + 1))) x :=
      congrFun (iteratedDeriv_convolution_boxKernel hsupp_k hcd_m1 (hb_pos (k + 1))) x
    rw [hiter]
    refine (abs_convolution_boxKernel_sub_self_le hm_int
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hcd_m1).2 (hb_pos (k + 1)) hM0
      (fun y ↦ by rw [← iteratedDeriv_succ]; exact hbd_m1 y) x).trans_eq ?_
    rw [hprod_eq (m + 1)]; ring
  let g_diff : ℕ → ℕ → ℝ → ℝ := fun m n x ↦
    iteratedDeriv m (u_seq (n + 1 + (m + 2))) x - iteratedDeriv m (u_seq (n + (m + 2))) x
  let v : ℕ → ℝ → ℝ := fun m x ↦ iteratedDeriv m (u_seq (m + 2)) x + ∑' n : ℕ, g_diff m n x
  have hv_tendsto : ∀ m : ℕ, TendstoUniformly (fun k ↦ iteratedDeriv m (u_seq k)) (v m) atTop := by
    intro m
    let M₁ : ℝ := ((2 : ℝ)⁻¹ * Real.exp (ω 1)) * Real.exp (youngConjugate ω (m + 1 : ℕ))
    have hsumm_tail : Summable (fun n ↦ M₁ * b (n + m + 3)) :=
      (hb_sum.comp_injective (add_left_injective (m + 3))).mul_left M₁
    have hbd_tail : ∀ n : ℕ, ∀ x ∈ (Set.univ : Set ℝ), ‖g_diff m n x‖ ≤ M₁ * b (n + m + 3) :=
      fun n x _ ↦ by
        have hds := hdiff_step m (n + (m + 2)) (by omega) x
        rw [show n + (m + 2) + 1 = n + 1 + (m + 2) by ring] at hds
        rw [show n + m + 3 = n + 1 + (m + 2) by ring]
        simpa [g_diff, Real.norm_eq_abs, M₁] using hds
    have hconst_unif : TendstoUniformlyOn (fun (_ : ℕ) x ↦ iteratedDeriv m (u_seq (m + 2)) x)
        (fun x ↦ iteratedDeriv m (u_seq (m + 2)) x) atTop Set.univ :=
      Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by
        simpa using hε
    have htend_shift : TendstoUniformlyOn
        (fun N x ↦ iteratedDeriv m (u_seq (N + (m + 2))) x) (v m) atTop Set.univ := by
      have heq_part : (fun N x ↦ iteratedDeriv m (u_seq (N + (m + 2))) x) =
          fun N x ↦ iteratedDeriv m (u_seq (m + 2)) x + ∑ n ∈ Finset.range N, g_diff m n x := by
        ext N x
        have htel := Finset.sum_range_sub (fun n ↦ iteratedDeriv m (u_seq (n + (m + 2))) x) N
        simp only [Nat.zero_add] at htel
        change _ = iteratedDeriv m (u_seq (m + 2)) x + ∑ n ∈ Finset.range N, g_diff m n x
        rw [show ∑ n ∈ Finset.range N, g_diff m n x = _ from htel]; ring
      rw [heq_part]
      exact hconst_unif.add (tendstoUniformlyOn_tsum_nat hsumm_tail hbd_tail)
    refine tendstoUniformlyOn_univ.mp ?_
    rw [Metric.tendstoUniformlyOn_iff] at htend_shift ⊢
    intro ε hε; obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_shift ε hε)
    rw [eventually_atTop]
    exact ⟨N + (m + 2), fun k hk x hx ↦ by
      rw [show k = (k - (m + 2)) + (m + 2) by omega]
      exact hN (k - (m + 2)) (by omega) x hx⟩
  let u : ℝ → ℝ := v 0
  have hv_cont : ∀ m : ℕ, Continuous (v m) := fun m ↦
    (hv_tendsto m).continuous ((eventually_ge_atTop (m + 1)).frequently.mono fun k hk ↦
      (boxConvSeq_contDiff_and_bound b hb_pos hk).1.continuous_iteratedDeriv (m := m) le_rfl)
  have hv_hasDeriv : ∀ m : ℕ, ∀ x : ℝ, HasDerivAt (v m) (v (m + 1) x) x := fun m x ↦ by
    refine hasDerivAt_of_tendstoUniformly (hv_tendsto (m + 1)) ?_
      (fun y ↦ (hv_tendsto m).tendsto_at y) x
    filter_upwards [eventually_ge_atTop (m + 2)] with k hk y
    have hcd1 := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
      (boxConvSeq_contDiff_and_bound b hb_pos (m := m + 1) hk).1).2
    exact (hcd1.differentiable one_ne_zero y).hasDerivAt.congr_deriv (by rw [← iteratedDeriv_succ])
  have hv_cd : ∀ m j : ℕ, ContDiff ℝ m (v j) ∧ iteratedDeriv m (v j) = v (j + m) := by
    intro m; induction m with
    | zero => intro j; exact ⟨contDiff_zero.mpr (hv_cont j), rfl⟩
    | succ m ih =>
      intro j
      have hderiv_j : deriv (v j) = v (j + 1) := funext fun x ↦ (hv_hasDeriv j x).deriv
      have hcd_j : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (v j) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hv_hasDeriv j x).differentiableAt,
          fun h ↦ absurd h WithTop.coe_ne_top, by rw [hderiv_j]; exact (ih (j + 1)).1⟩
      exact ⟨hcd_j, by rw [iteratedDeriv_succ', hderiv_j, (ih (j + 1)).2]; congr 1; ring⟩
  have hu_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u :=
    contDiff_infty.mpr fun m ↦ (hv_cd m 0).1
  have hu_iter : ∀ m : ℕ, iteratedDeriv m u = v m := fun m ↦ by
    rw [show u = v 0 from rfl, (hv_cd m 0).2, zero_add]
  have hu_supp : Function.support u ⊆ Set.Icc (-R) R := fun x hx ↦ by
    by_contra hnot; apply hx
    have hzero_k : ∀ k : ℕ, u_seq k x = 0 := fun k ↦ by
      by_contra hxk
      have hsub := (boxConvSeq_props b hb_pos k).2.2.2.2 hxk
      have hsum_le := hb_sum.sum_le_tsum (Finset.range (k + 1)) (fun j _ ↦ (hb_pos j).le)
      exact hnot ⟨by linarith [hsub.1], by linarith [hsub.2]⟩
    exact tendsto_nhds_unique
      (by simpa [u, iteratedDeriv_zero] using (hv_tendsto 0).tendsto_at x) (by simp [hzero_k])
  have hu_int_eq : ∫ x, u x = 1 := by
    have hu_int : Integrable u volume := hu_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hu_supp)
    have hint_seq : ∀ k : ℕ, ∫ x in (-R)..R, u_seq k x = 1 := fun k ↦ by
      rw [← integral_eq_intervalIntegral_of_support hR_pos.le (fun y hy ↦ by
        have h1 := (boxConvSeq_props b hb_pos k).2.2.2.2 hy
        have hsum_le := hb_sum.sum_le_tsum (Finset.range (k + 1)) (fun j _ ↦ (hb_pos j).le)
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)]
      exact (boxConvSeq_props b hb_pos k).2.2.2.1
    have htend_int :
        Tendsto (fun k ↦ ∫ x in (-R)..R, u_seq k x) atTop (𝓝 (∫ x in (-R)..R, u x)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hε' : 0 < ε / (2 * R + 1) := by positivity
      filter_upwards [Metric.tendstoUniformly_iff.mp (hv_tendsto 0) (ε / (2 * R + 1)) hε']
        with k hk
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        (boxConvSeq_props b hb_pos k).1.intervalIntegrable hu_int.intervalIntegrable]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x ↦ u_seq k x - u x)
        (a := -R) (b := R) fun x _ ↦ by
          have hkx : dist (u x) (u_seq k x) < ε / (2 * R + 1) := by simpa [u] using hk x
          rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]; exact hkx.le
      rw [Real.norm_eq_abs, show R - -R = 2 * R by ring,
        abs_of_pos (mul_pos two_pos hR_pos)] at h1
      calc |∫ x in (-R)..R, (u_seq k x - u x)| ≤ (ε / (2 * R + 1)) * (2 * R) := h1
        _ < (ε / (2 * R + 1)) * (2 * R + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
        _ = ε := by field_simp [(by positivity : (2 * R + 1) ≠ 0)]
    rw [integral_eq_intervalIntegral_of_support hR_pos.le hu_supp]
    exact tendsto_nhds_unique htend_int (by simp [hint_seq])
  refine ⟨R, hR_pos, (2 : ℝ)⁻¹ * Real.exp (ω 1), by positivity, u, hu_cd,
    fun x ↦ ge_of_tendsto (by simpa [u, iteratedDeriv_zero] using (hv_tendsto 0).tendsto_at x)
      (Eventually.of_forall fun k ↦ (boxConvSeq_props b hb_pos k).2.2.1 x),
    closure_minimal hu_supp isClosed_Icc, hu_int_eq, fun m x ↦ ?_⟩
  rw [hu_iter m]
  refine le_of_tendsto ((hv_tendsto m).tendsto_at x).abs ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with k hk
  have hbd := (boxConvSeq_contDiff_and_bound b hb_pos hk).2 x
  rwa [hprod_eq m] at hbd

private lemma iteratedDeriv_comp_affine_real {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (lam c : ℝ) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y ↦ f (lam * (y - c))) x =
      lam ^ m * iteratedDeriv m f (lam * (x - c)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv m (fun y ↦ f (lam * (y - c))) =
      fun y ↦ lam ^ m * iteratedDeriv m f (lam * (y - c)) from funext ih, deriv_const_mul_field]
    have hcdm : ContDiff ℝ 1 (iteratedDeriv m f) :=
      ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := m)).mp
        (hf.of_le (by norm_cast; exact le_top))).2
    change lam ^ m * deriv (iteratedDeriv m f ∘ fun y ↦ lam * (y - c)) x = _
    rw [((hcdm.differentiable one_ne_zero _).hasDerivAt.comp x
      (by simpa using ((hasDerivAt_id x).sub_const c).const_mul lam)).deriv]
    ring

/-- Existence of a compactly supported non-negative BMT bump function on any nonempty open
interval `(a, b)` whenever `ω` is a non-quasianalytic BMT weight. -/
theorem exists_bmt_bump_on_Ioo {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hnqa : ¬ IsQuasianalyticBMTWeight ω) {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      tsupport ψ ⊆ Set.Ioo a b ∧ (0 < ∫ x, ψ x) ∧
      ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ m : ℕ, ∀ x : ℝ,
        |iteratedDeriv m ψ x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (m * h)) := by
  obtain ⟨R, hR, C₀, hC₀, u, hu_cd, hu_nn, hu_tsupp, hu_int, hu_bd⟩ :=
    exists_bmt_unit_bump hω hnqa
  let mid : ℝ := (a + b) / 2
  let rad : ℝ := (b - a) / 2
  have hrad : 0 < rad := by dsimp [rad]; linarith
  let lam : ℝ := (R + 1) / rad
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let ψ : ℝ → ℝ := fun x ↦ lam * u (lam * (x - mid))
  have hψ_supp : Function.support ψ ⊆ Set.Icc (mid - R / lam) (mid + R / lam) := fun x hx ↦ by
    have hmem := hu_tsupp (subset_tsupport u fun h0 ↦ hx (by dsimp [ψ]; rw [h0, mul_zero]))
    have h1 : (-R) / lam ≤ x - mid := (div_le_iff₀' hlam).mpr (by linarith [hmem.1])
    have h2 : x - mid ≤ R / lam := (le_div_iff₀' hlam).mpr (by linarith [hmem.2])
    rw [neg_div] at h1; exact ⟨by linarith, by linarith⟩
  have hRlam : R / lam < rad := by
    dsimp [lam]; rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity : 0 < R + 1)]; nlinarith
  have hψ_int : ∫ x, ψ x = 1 := by
    dsimp [ψ]; rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ u (lam * y)) mid,
      Measure.integral_comp_mul_left u lam, abs_of_pos (inv_pos.mpr hlam), smul_eq_mul,
      hu_int, mul_one, mul_inv_cancel₀ hlam.ne']
  obtain ⟨C₁, hC₁, h', hh', hscale⟩ :=
    exists_const_mul_exp_youngConjugate_le hω (B := max lam 1) (h := 1) (by positivity) zero_lt_one
  refine ⟨ψ, contDiff_const.mul (hu_cd.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))),
    fun x ↦ mul_nonneg hlam.le (hu_nn _), (closure_minimal hψ_supp isClosed_Icc).trans fun x hx ↦
      ⟨by dsimp [mid, rad] at *; linarith [hx.1], by dsimp [mid, rad] at *; linarith [hx.2]⟩,
    by linarith, lam * C₀ * C₁, by positivity, h', zero_lt_one.trans hh', fun m x ↦ ?_⟩
  have hid : iteratedDeriv m ψ x = lam * lam ^ m * iteratedDeriv m u (lam * (x - mid)) := by
    dsimp [ψ]; rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine_real hu_cd lam mid m x]
    ring
  rw [hid, abs_mul, abs_of_nonneg (mul_nonneg hlam.le (pow_nonneg hlam.le m))]
  have hsc := hscale m
  simp only [inv_one, one_mul, mul_one] at hsc
  calc lam * lam ^ m * |iteratedDeriv m u (lam * (x - mid))|
      ≤ lam * lam ^ m * (C₀ * Real.exp (youngConjugate ω m)) :=
        mul_le_mul_of_nonneg_left (hu_bd m _) (by positivity)
    _ = lam * C₀ * (lam ^ m * Real.exp (youngConjugate ω m)) := by ring
    _ ≤ lam * C₀ * ((max lam 1) ^ m * Real.exp (youngConjugate ω m)) := by
        gcongr; exact le_max_left lam 1
    _ ≤ lam * C₀ * (C₁ * Real.exp (h'⁻¹ * youngConjugate ω (m * h'))) := by gcongr
    _ = (lam * C₀ * C₁) * Real.exp (h'⁻¹ * youngConjugate ω (m * h')) := by ring

private lemma iteratedDeriv_convolution_left {ρ g : ℝ → ℝ} (hρ_supp : HasCompactSupport ρ)
    (hρ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hg_loc : LocallyIntegrable g volume)
    (m : ℕ) :
    iteratedDeriv m (ρ ⋆ g) = (iteratedDeriv m ρ) ⋆ g := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext x; rw [iteratedDeriv_succ, ih]
    have hcd_m : ContDiff ℝ 1 (iteratedDeriv m ρ) :=
      ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := m)).mp
        (hρ_cd.of_le (by norm_cast; exact le_top))).2
    rw [((hasCompactSupport_iteratedDeriv hρ_supp m).hasDerivAt_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hcd_m hg_loc x).deriv, ← iteratedDeriv_succ]

/-- Existence of a BMT cutoff function `Ψ : ℝ → ℝ` equal to `1` on `[c, d]`, supported in
`(a, b)`, and bounded between `0` and `1` whenever `a < c ≤ d < b` and `ω` is non-quasianalytic. -/
theorem exists_bmt_cutoff_on_Icc {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hnqa : ¬ IsQuasianalyticBMTWeight ω) {a c d b : ℝ} (hac : a < c) (hcd : c ≤ d)
    (hdb : d < b) :
    ∃ Ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ ∧ (∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) ∧
      Set.EqOn Ψ 1 (Set.Icc c d) ∧ tsupport Ψ ⊆ Set.Ioo a b ∧
      ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ m : ℕ, ∀ x : ℝ,
        |iteratedDeriv m Ψ x| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (m * h)) := by
  let δ : ℝ := min (c - a) (b - d) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)]
  obtain ⟨ψ, hψ_cd, hψ_nn, hψ_tsupp, hψ_int_pos, Cψ, hCψ, h, hh, hψ_bd⟩ :=
    exists_bmt_bump_on_Ioo hω hnqa (a := -δ / 2) (b := δ / 2) (by linarith)
  let I : ℝ := ∫ x, ψ x
  have hI_pos : 0 < I := hψ_int_pos
  let ρ : ℝ → ℝ := fun x ↦ I⁻¹ * ψ x
  have hρ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := contDiff_const.mul hψ_cd
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ mul_nonneg (inv_pos.mpr hI_pos).le (hψ_nn x)
  have hρ_int_eq : ∫ x, ρ x = 1 := by
    dsimp [ρ, I]; rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  have hρ_supp_sub : Function.support ρ ⊆ Set.Icc (-δ / 2) (δ / 2) := fun x hx ↦
    let hm := hψ_tsupp (subset_tsupport ψ fun h0 ↦ hx (by simp [ρ, h0])); ⟨hm.1.le, hm.2.le⟩
  have hρ_compact : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hρ_supp_sub
  have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_compact
  let A : ℝ := c - δ
  let B : ℝ := d + δ
  let ind : ℝ → ℝ := (Set.Ioc A B).indicator 1
  have hind_int : Integrable ind volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by dsimp [A, B]; linarith : A ≤ B)).mp intervalIntegrable_const
  let Ψ : ℝ → ℝ := ρ ⋆ ind
  have hδ_le1 : δ ≤ (c - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ_le2 : δ ≤ (b - d) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hΨ_supp_sub : Function.support Ψ ⊆ Set.Icc (A - δ / 2) (B + δ / 2) := fun x hx ↦ by
    by_contra hnot; apply hx; dsimp [Ψ]; rw [convolution_def]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases ht : ρ t = 0
    · simp [ht]
    · have ht_icc := hρ_supp_sub ht
      have hxt : x - t ∉ Set.Ioc A B := fun hmem ↦
        hnot ⟨by linarith [hmem.1, ht_icc.1], by linarith [hmem.2, ht_icc.2]⟩
      simp [ind, hxt]
  refine ⟨Ψ, hρ_compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_cd
    hind_int.locallyIntegrable, fun x ↦ ?_, fun x hx ↦ ?_,
    (closure_minimal hΨ_supp_sub isClosed_Icc).trans fun x hx ↦
      ⟨by dsimp [A] at *; linarith [hx.1], by dsimp [B] at *; linarith [hx.2]⟩,
    max 1 δ * I⁻¹ * Cψ, by positivity, h, hh, fun m x ↦ ?_⟩
  · have hconv : Integrable (fun t ↦ ρ t * ind (x - t)) volume :=
      (hρ_compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_cd.continuous
        hind_int.locallyIntegrable x).integrable
    refine ⟨?_, ?_⟩
    · dsimp [Ψ]; rw [convolution_def]
      exact integral_nonneg fun t ↦ by
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        exact mul_nonneg (hρ_nn t) (by by_cases ht : x - t ∈ Set.Ioc A B <;> simp [ind, ht])
    · dsimp [Ψ]; rw [convolution_def, ← hρ_int_eq]
      refine integral_mono hconv hρ_int fun t ↦ ?_
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact mul_le_of_le_one_right (hρ_nn t)
        (by by_cases ht : x - t ∈ Set.Ioc A B <;> simp [ind, ht])
  · change Ψ x = 1
    dsimp [Ψ]; rw [← hρ_int_eq, convolution_def]
    congr 1; ext t; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases ht : ρ t = 0
    · simp [ht]
    · have ht_icc := hρ_supp_sub ht
      have hxt : x - t ∈ Set.Ioc A B := ⟨by dsimp [A]; linarith [hx.1, ht_icc.2],
        by dsimp [B]; linarith [hx.2, ht_icc.1]⟩
      simp [ind, hxt]
  · rw [congrFun (iteratedDeriv_convolution_left hρ_compact hρ_cd hind_int.locallyIntegrable m) x,
      convolution_def]
    have hρm_supp : Function.support (iteratedDeriv m ρ) ⊆ Set.Icc (-δ / 2) (δ / 2) := fun t ht ↦
      (closure_minimal hρ_supp_sub isClosed_Icc) (support_iteratedDeriv_subset_tsupport m ht)
    let M_m : ℝ := I⁻¹ * Cψ * Real.exp (h⁻¹ * youngConjugate ω (m * h))
    have hρm_bd : ∀ t : ℝ, |iteratedDeriv m ρ t| ≤ M_m := fun t ↦ by
      dsimp [ρ, M_m]; rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hI_pos),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (hψ_bd m t) (inv_pos.mpr hI_pos).le
    let env : ℝ → ℝ := (Set.Icc (-δ / 2) (δ / 2)).indicator (fun _ ↦ M_m)
    have henv_int : Integrable env volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hnorm_le : |∫ t, ContinuousLinearMap.lsmul ℝ ℝ (iteratedDeriv m ρ t) (ind (x - t))| ≤
        ∫ t, env t := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le henv_int (Eventually.of_forall fun t ↦ ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      by_cases ht : t ∈ Set.Icc (-δ / 2) (δ / 2)
      · have hind_le : |ind (x - t)| ≤ 1 := by
          by_cases hxt : x - t ∈ Set.Ioc A B <;> simp [ind, hxt]
        simpa [env, ht] using (mul_le_of_le_one_right (abs_nonneg _) hind_le).trans (hρm_bd t)
      · simp [env, ht, notMem_support.mp (mt (fun h ↦ hρm_supp h) ht)]
    have henv_eval : ∫ t, env t = δ * M_m := by
      dsimp [env]; rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
        smul_eq_mul]
      congr 1; ring
    refine hnorm_le.trans (henv_eval.le.trans ?_)
    calc δ * M_m ≤ max 1 δ * M_m := mul_le_mul_of_nonneg_right (le_max_right 1 δ) (by positivity)
      _ = (max 1 δ * I⁻¹ * Cψ) * Real.exp (h⁻¹ * youngConjugate ω (m * h)) := by dsimp [M_m]; ring

end BoxConvolution

end

end Ultradifferentiable
