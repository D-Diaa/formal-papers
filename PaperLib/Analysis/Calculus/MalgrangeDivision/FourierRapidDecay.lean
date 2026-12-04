/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Rapid-Decay Fourier Series Expansion for Smooth Functions Supported in `|t| ≤ 3/4`

This module constructs the smooth Fourier series expansion in the distinguished real coordinate `t`
for any globally $C^\infty$, compactly supported function `f : ℝ × E → ℝ` vanishing for
`3 / 4 < |t|`, over an arbitrary real normed space `E`. Repeated integration by parts in `t` yields
uniform super-polynomial decay in `1 + |(n : ℝ)|` of all `E`-derivatives of the Fourier
coefficients, paired with pointwise convergence on `t ∈ Set.Icc (-1 : ℝ) 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.MalgrangeDivision.exists_fourierExpansion_rapidDecay`: existence of smooth Fourier
  coefficient maps `c : ℤ → E → ℂ` with uniform super-polynomial decay bounds
  `(1 + |(n : ℝ)|) ^ K * ‖iteratedFDeriv ℝ d (c n) x‖ ≤ B` and pointwise Fourier convergence to
  `(f (t, x) : ℂ)` on `t ∈ Set.Icc (-1 : ℝ) 1`.

## Implementation notes

A private/unnamed `example` at the bottom of the module verifies non-vacuity on `E = ℝ` using a
smooth compactly supported bump equal to `1` at `(0, 0)`.

## References

* Y. Katznelson, *An Introduction to Harmonic Analysis* (2004), Cambridge University Press,
  doi:10.1017/cbo9781139165372.
* L. Nirenberg, *A proof of the Malgrange preparation theorem* (1971), Proceedings of Liverpool
  Singularities — Symposium I, pp. 97–105, Springer Berlin Heidelberg, doi:10.1007/bfb0066814.
* J. N. Mather, *Stability of $C^\infty$ Mappings: I. The Division Theorem* (1968), Annals of
  Mathematics 87(1), pp. 89–104, doi:10.2307/1970595.

## Tags

Fourier series, rapid decay, smooth functions, integration by parts, Malgrange division
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Interval Real Topology

namespace PaperLib.MalgrangeDivision

private noncomputable def partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  fderiv ℝ g q (1, 0)

private lemma contDiff_partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (partialT g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private lemma hasCompactSupport_partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} (hs : HasCompactSupport g) :
    HasCompactSupport (partialT g) := by
  refine HasCompactSupport.intro hs fun q hq ↦ ?_
  have hev : g =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq
  simp [partialT, hev.fderiv_eq]

private lemma partialT_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} (hsupp : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → g (t, x) = 0)
    (t : ℝ) (x : E) (ht : 3 / 4 < |t|) :
    partialT g (t, x) = 0 := by
  let U : Set (ℝ × E) := {q | 3 / 4 < |q.1|}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  have hev : g =ᶠ[𝓝 (t, x)] 0 := by
    filter_upwards [hU.mem_nhds ht] with q hq
    exact hsupp q.1 q.2 hq
  simp [partialT, hev.fderiv_eq]

private lemma partialT_iter_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hsupp : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → f (t, x) = 0) (K : ℕ) :
    ContDiff ℝ ∞ (partialT^[K] f) ∧
      HasCompactSupport (partialT^[K] f) ∧
      (∀ (t : ℝ) (x : E), 3 / 4 < |t| → (partialT^[K] f) (t, x) = 0) := by
  induction K with
  | zero => exact ⟨hf, hs, hsupp⟩
  | succ K ih =>
    rcases ih with ⟨hcd, hcs, hvan⟩
    rw [Function.iterate_succ_apply']
    exact ⟨contDiff_partialT hcd, hasCompactSupport_partialT hcs, partialT_vanish hvan⟩

private lemma summable_one_add_abs_inv_sq :
    Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|)⁻¹ ^ 2) := by
  have hnat : Summable (fun n : ℕ ↦ (1 + |((n : ℤ) : ℝ)|)⁻¹ ^ 2) := by
    have h0 := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    refine h0.congr fun n ↦ ?_
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [Int.cast_natCast, abs_of_nonneg hn, one_div]
    rw [abs_of_nonneg (by linarith), show ((n : ℝ) + 1) ^ (2 : ℝ) = (1 + (n : ℝ)) ^ 2 by
      norm_cast; ring, inv_pow]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun n ↦ ?_⟩
  simp

private lemma fourierCoeffOn_slice_smooth_and_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    (∀ n : ℤ, ContDiff ℝ ∞ (fun x : E ↦
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (g (t, x) : ℂ)) n)) ∧
    (∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℤ), ∀ d ≤ m, ∀ x : E,
      ‖iteratedFDeriv ℝ d (fun x' : E ↦
        fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (g (t, x') : ℂ)) n) x‖ ≤ B) := by
  let hab : (-1 : ℝ) < 1 := by norm_num
  let K : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure K := Measure.comap (Subtype.val : K → ℝ) volume
  have hemb : MeasurableEmbedding (Subtype.val : K → ℝ) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    have h1 : ν univ = (Measure.map (Subtype.val : K → ℝ) ν) univ := by
      rw [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ]
    rw [h1, map_comap_subtype_coe hK.measurableSet, Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  let F : ℤ → ℝ → E → ℂ := fun n t x ↦
    Complex.exp (Real.pi * Complex.I * (-n : ℤ) * (t : ℂ)) * (g (t, x) : ℂ)
  have hF_cd (n : ℤ) : ContDiff ℝ ∞ (fun q : ℝ × E ↦ F n q.1 q.2) := by
    have hlin : ContDiff ℝ ∞ (fun q : ℝ × E ↦ Real.pi * Complex.I * (-n : ℤ) * (q.1 : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
    exact ((contDiff_exp (𝕜 := ℂ).restrict_scalars ℝ).comp hlin).mul
      (Complex.ofRealCLM.contDiff.comp hg)
  -- Step 1: Differentiate under the integral sign on `K` via `Measure.comap`.
  have hcomap (n : ℤ) : ContDiff ℝ ∞ (fun x : E ↦ ∫ t in K, F n t x) ∧
      ∀ d x, iteratedFDeriv ℝ d (fun x' : E ↦ ∫ t in K, F n t x') x =
        ∫ t in K, iteratedFDeriv ℝ d (F n t) x := by
    let f : K → E → ℂ := fun y x ↦ F n (y : ℝ) x
    have hf : ∀ y : K, ContDiffOn ℝ ∞ (f y) univ := fun y ↦
      ((hF_cd n).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    have hjets : ∀ d : ℕ, ContinuousOn (fun q : K × E ↦ iteratedFDeriv ℝ d (f q.1) q.2)
        (univ ×ˢ univ) := fun d ↦
      ((ContDiff.continuous_iteratedFDeriv_prod_right (hF_cd n) d (by simp)).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousOn
    have heq_c (H : ℝ → ℂ) : ∫ t in K, H t = ∫ y : K, H (y : ℝ) ∂ν := by
      rw [← map_comap_subtype_coe hK.measurableSet volume, hemb.integral_map]
    have hcd := TauCeti.contDiffOn_integral_of_continuous_jets (μ := ν) isOpen_univ hf hjets
    refine ⟨contDiffOn_univ.mp (hcd.congr fun x _ ↦ heq_c fun t ↦ F n t x), fun d x ↦ ?_⟩
    have hid := TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := ν) isOpen_univ hf hjets
      d (mem_univ x)
    have hfun : (fun x' : E ↦ ∫ t in K, F n t x') = fun x' : E ↦ ∫ y : K, f y x' ∂ν :=
      funext fun x' ↦ heq_c fun t ↦ F n t x'
    rw [hfun, hid]
    have heq_d (H : ℝ → (E [×d]→L[ℝ] ℂ)) : ∫ t in K, H t = ∫ y : K, H (y : ℝ) ∂ν := by
      rw [← map_comap_subtype_coe hK.measurableSet volume, hemb.integral_map]
    exact (heq_d fun t ↦ iteratedFDeriv ℝ d (F n t) x).symm
  -- Step 2: Express `fourierCoeffOn` in terms of `F` and deduce smoothness and uniform bounds.
  have hfc_eq (n : ℤ) (x : E) :
      fourierCoeffOn hab (fun t ↦ (g (t, x) : ℂ)) n =
        (1 / 2 : ℝ) • ∫ t in K, F n t x := by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hab.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have h2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
    simp only [h2, Complex.real_smul, K]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [smul_eq_mul, fourier_coe_apply]
    simp only [F]
    congr 2
    push_cast
    field_simp
    ring
  have hfc_fun (n : ℤ) :
      (fun x' : E ↦ fourierCoeffOn hab (fun t ↦ (g (t, x') : ℂ)) n) =
        (1 / 2 : ℝ) • fun x' : E ↦ ∫ t in K, F n t x' := funext (hfc_eq n)
  refine ⟨fun n ↦ ?_, fun m ↦ ?_⟩
  · rw [hfc_fun n]
    exact (contDiff_const (c := (1 / 2 : ℝ))).smul (hcomap n).1
  · obtain ⟨B, hB0, hB⟩ := hs.exists_bound_iteratedFDeriv hg m
    refine ⟨B, hB0, fun n d hd x ↦ ?_⟩
    rw [hfc_fun n, iteratedFDeriv_const_smul_apply (((hcomap n).1.of_le (by simp)).contDiffAt),
      norm_smul, Real.norm_of_nonneg (by norm_num), (hcomap n).2 d x]
    have hpt (t : ℝ) : ‖iteratedFDeriv ℝ d (F n t) x‖ ≤ B := by
      let c : ℂ := Complex.exp (Real.pi * Complex.I * (-n : ℤ) * (t : ℂ))
      let M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
      have hM_norm : ‖M‖ ≤ 1 := by
        refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ c).trans ?_
        have hre : (Real.pi * Complex.I * (-n : ℤ) * (t : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.intCast_re, Complex.intCast_im]
        rw [Complex.norm_exp, hre, Real.exp_zero]
      have hgx : ContDiffAt ℝ d (fun x' : E ↦ (g (t, x') : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.comp
          (hg.comp (contDiff_const.prodMk contDiff_id))).of_le (by simp) |>.contDiffAt
      have heq_f : F n t = M ∘ fun x' ↦ (g (t, x') : ℂ) := funext fun x' ↦ rfl
      rw [heq_f, M.iteratedFDeriv_comp_left hgx le_rfl]
      refine (M.norm_compContinuousMultilinearMap_le _).trans ?_
      have h_ofReal : ‖iteratedFDeriv ℝ d (fun x' : E ↦ (g (t, x') : ℂ)) x‖ =
          ‖iteratedFDeriv ℝ d (fun x' : E ↦ g (t, x')) x‖ := by
        change ‖iteratedFDeriv ℝ d (Complex.ofRealLI ∘ fun x' : E ↦ g (t, x')) x‖ = _
        exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (((hg.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffAt) le_rfl
      rw [h_ofReal]
      calc ‖M‖ * ‖iteratedFDeriv ℝ d (fun x' : E ↦ g (t, x')) x‖
          ≤ 1 * ‖iteratedFDeriv ℝ d (fun x' : E ↦ g (t, x')) x‖ :=
            mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ d (fun x' : E ↦ g (t, x')) x‖ := one_mul _
        _ ≤ ‖iteratedFDeriv ℝ d g (t, x)‖ :=
            hg.contDiffAt.norm_iteratedFDeriv_prod_right_le d (by simp)
        _ ≤ B := hB d hd (t, x)
    have hnorm := norm_setIntegral_le_of_norm_le_const (hK.measure_lt_top (μ := volume))
      fun t _ ↦ hpt t
    have hvol : volume.real K = 2 := by
      rw [Measure.real_def]
      simp [K, Real.volume_Icc]
      norm_num
    rw [hvol] at hnorm
    linarith

private lemma fourierCoeffOn_partialT_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → g (t, x) = 0)
    {n : ℤ} (hn : n ≠ 0) (x : E) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (g (t, x) : ℂ)) n =
      (Real.pi * Complex.I * n)⁻¹ *
        fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (partialT g (t, x) : ℂ)) n := by
  let hab : (-1 : ℝ) < 1 := by norm_num
  have hderiv : ∀ t ∈ [[-1, 1]], HasDerivAt (fun s : ℝ ↦ (g (s, x) : ℂ))
      (partialT g (t, x) : ℂ) t := by
    intro t _
    have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hgd : HasFDerivAt g (fderiv ℝ g (t, x)) (t, x) :=
      (hg.differentiable (by simp) (t, x)).hasFDerivAt
    have hreal : HasDerivAt (fun s : ℝ ↦ g (s, x)) (partialT g (t, x)) t := by
      simpa [partialT, Function.comp_def] using hgd.comp_hasDerivAt t hp
    exact hreal.ofReal_comp
  have hint : IntervalIntegrable (fun t : ℝ ↦ (partialT g (t, x) : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp ((contDiff_partialT hg).continuous.comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable (-1) 1
  have hibp := fourierCoeffOn_of_hasDerivAt hab hn hderiv hint
  have hg_pos1 : g (1, x) = 0 := hsupp 1 x (by norm_num)
  have hg_neg1 : g (-1, x) = 0 := hsupp (-1) x (by norm_num)
  rw [hibp, hg_pos1, hg_neg1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  simp only [Complex.ofReal_zero, sub_self, mul_zero, zero_sub]
  field_simp [hpi, Complex.I_ne_zero, hnC]
  push_cast
  ring

private lemma fourierCoeffOn_partialT_iter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hsupp : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → f (t, x) = 0)
    {n : ℤ} (hn : n ≠ 0) (x : E) (K : ℕ) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (f (t, x) : ℂ)) n =
      (Real.pi * Complex.I * n)⁻¹ ^ K *
        fourierCoeffOn (by norm_num : (-1 : ℝ) < 1)
          (fun t ↦ ((partialT^[K] f) (t, x) : ℂ)) n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rcases partialT_iter_props hf hs hsupp K with ⟨hK_cd, _, hK_van⟩
    rw [ih, fourierCoeffOn_partialT_step hK_cd hK_van hn x, pow_succ',
      Function.iterate_succ_apply']
    ring

/-- **Rapid-decay Fourier expansion on `|t| ≤ 3/4`**: every globally $C^\infty$, compactly
supported map `f : ℝ × E → ℝ` vanishing for `3 / 4 < |t|` admits globally $C^\infty$ Fourier
coefficient maps `c : ℤ → E → ℂ` whose derivatives of every order decay super-polynomially in
`1 + |(n : ℝ)|` uniformly in `x : E` and whose Fourier series converges pointwise to
`(f (t, x) : ℂ)` for all `t ∈ Set.Icc (-1 : ℝ) 1` and `x : E`. -/
theorem exists_fourierExpansion_rapidDecay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hsupp : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → f (t, x) = 0) :
    ∃ c : ℤ → E → ℂ,
      (∀ n : ℤ, ContDiff ℝ ∞ (c n)) ∧
      (∀ (K m : ℕ), ∃ B : ℝ, 0 ≤ B ∧
        ∀ (n : ℤ), ∀ d ≤ m, ∀ x : E,
          (1 + |(n : ℝ)|) ^ K * ‖iteratedFDeriv ℝ d (c n) x‖ ≤ B) ∧
      (∀ (t : ℝ) (x : E), t ∈ Set.Icc (-1 : ℝ) 1 →
        HasSum (fun n : ℤ ↦ c n x * Complex.exp (Real.pi * Complex.I * n * t))
          (f (t, x) : ℂ)) := by
  -- Step 1: Define the slicewise Fourier coefficients on `[-1, 1]` and obtain base bounds.
  let hab : (-1 : ℝ) < 1 := by norm_num
  let c : ℤ → E → ℂ := fun n x ↦
    fourierCoeffOn hab (fun t ↦ (f (t, x) : ℂ)) n
  have hbase := fourierCoeffOn_slice_smooth_and_bounded hf hs
  -- Step 2: Establish super-polynomial decay in `(1 + |n|)` via `K`-fold integration by parts.
  have hdecay : ∀ (K m : ℕ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (n : ℤ), ∀ d ≤ m, ∀ x : E, (1 + |(n : ℝ)|) ^ K * ‖iteratedFDeriv ℝ d (c n) x‖ ≤ B := by
    intro K m
    obtain ⟨B₀, hB₀0, hB₀⟩ := hbase.2 m
    rcases partialT_iter_props hf hs hsupp K with ⟨hK_cd, hK_cs, _⟩
    obtain ⟨B_K, hBK0, hBK⟩ := (fourierCoeffOn_slice_smooth_and_bounded hK_cd hK_cs).2 m
    refine ⟨max B₀ B_K, le_trans hB₀0 (le_max_left _ _), fun n d hd x ↦ ?_⟩
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, abs_zero, add_zero, one_pow, one_mul]
      exact (hB₀ 0 d hd x).trans (le_max_left _ _)
    · let a : ℂ := (Real.pi * Complex.I * n)⁻¹ ^ K
      let M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ a
      let cK : E → ℂ := fun x' ↦
        fourierCoeffOn hab (fun t ↦ ((partialT^[K] f) (t, x') : ℂ)) n
      have hcK : ContDiff ℝ ∞ cK :=
        (fourierCoeffOn_slice_smooth_and_bounded hK_cd hK_cs).1 n
      have hfn : c n = M ∘ cK := by
        ext x'
        exact fourierCoeffOn_partialT_iter hf hs hsupp hn x' K
      have hcKd : ContDiffAt ℝ d cK x := (hcK.of_le (by simp)).contDiffAt
      rw [hfn, M.iteratedFDeriv_comp_left hcKd le_rfl]
      have hM_norm : ‖M‖ ≤ (Real.pi * |(n : ℝ)|)⁻¹ ^ K := by
        refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ a).trans_eq ?_
        have hden : ‖Real.pi * Complex.I * (n : ℂ)‖ = Real.pi * |(n : ℝ)| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
        dsimp [a]
        rw [norm_pow, norm_inv, hden]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        simpa using (show (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) by exact_mod_cast Int.one_le_abs hn)
      have hratio : (1 + |(n : ℝ)|) / (Real.pi * |(n : ℝ)|) ≤ 1 := by
        have hpi2 : 2 ≤ Real.pi := by linarith [Real.two_le_pi]
        rw [div_le_one (mul_pos Real.pi_pos (by linarith))]
        nlinarith
      have hpow_le : (1 + |(n : ℝ)|) ^ K * (Real.pi * |(n : ℝ)|)⁻¹ ^ K ≤ 1 := by
        rw [← mul_pow, ← div_eq_mul_inv]
        exact pow_le_one₀ (by positivity) hratio
      have hle_iter : ‖M.compContinuousMultilinearMap (iteratedFDeriv ℝ d cK x)‖ ≤
          (Real.pi * |(n : ℝ)|)⁻¹ ^ K * B_K :=
        (M.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul hM_norm (hBK n d hd x) (norm_nonneg _) (by positivity))
      calc (1 + |(n : ℝ)|) ^ K * ‖M.compContinuousMultilinearMap (iteratedFDeriv ℝ d cK x)‖
          ≤ (1 + |(n : ℝ)|) ^ K * ((Real.pi * |(n : ℝ)|)⁻¹ ^ K * B_K) :=
            mul_le_mul_of_nonneg_left hle_iter (by positivity)
        _ = ((1 + |(n : ℝ)|) ^ K * (Real.pi * |(n : ℝ)|)⁻¹ ^ K) * B_K := by ring
        _ ≤ 1 * B_K := mul_le_mul_of_nonneg_right hpow_le hBK0
        _ = B_K := one_mul _
        _ ≤ max B₀ B_K := le_max_right _ _
  -- Step 3: Lift each `t`-slice to `AddCircle 2` and deduce pointwise Fourier convergence.
  refine ⟨c, hbase.1, hdecay, fun t x ht ↦ ?_⟩
  have hT : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let φ : ℝ → ℂ := fun s ↦ (f (s, x) : ℂ)
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have hφ_per : φ (-1) = φ (-1 + (2 : ℝ)) := by
    have h1 : f (-1, x) = 0 := hsupp (-1) x (by norm_num)
    have h2 : f (-1 + (2 : ℝ), x) = 0 := hsupp (-1 + 2) x (by norm_num)
    simp [φ, h1, h2]
  let Φ : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc (2 : ℝ) (-1) φ,
      AddCircle.liftIoc_continuous hφ_per hφ_cont.continuousOn⟩
  have hcoeff (n : ℤ) : fourierCoeff Φ n = c n x := by
    change fourierCoeff (AddCircle.liftIoc (2 : ℝ) (-1) φ) n = _
    rw [fourierCoeff_liftIoc_eq]
    dsimp [c, φ]
    congr 1
    norm_num
  obtain ⟨B₂, _, hB₂⟩ := hdecay 2 0
  have hsumm : Summable (fourierCoeff Φ) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ ↦ B₂ * (1 + |(n : ℝ)|)⁻¹ ^ 2)
      (summable_one_add_abs_inv_sq.mul_left B₂) fun n ↦ ?_
    rw [hcoeff n]
    have hbd := hB₂ n 0 le_rfl x
    rw [norm_iteratedFDeriv_zero] at hbd
    have hpos : 0 < 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
    have hle : ‖c n x‖ ≤ B₂ / (1 + |(n : ℝ)|) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hpos 2)]
      linarith
    simpa [div_eq_mul_inv, inv_pow] using hle
  have hsum := has_pointwise_sum_fourier_series_of_summable hsumm (t : AddCircle (2 : ℝ))
  have hΦ_val : Φ (t : AddCircle (2 : ℝ)) = φ t := by
    change AddCircle.liftIoc (2 : ℝ) (-1) φ (t : AddCircle (2 : ℝ)) = φ t
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · rw [AddCircle.liftIoc_eq_liftIco hφ_per,
        AddCircle.liftIco_coe_apply (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Ico (-1) (-1 + 2))]
    · rw [AddCircle.liftIoc_coe_apply (⟨ht_gt, by linarith [ht.2]⟩ : t ∈ Set.Ioc (-1) (-1 + 2))]
  rw [hΦ_val] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [hcoeff n, smul_eq_mul, fourier_coe_apply]
  congr 1
  push_cast
  field_simp

-- Non-vacuity check for `PaperLib.MalgrangeDivision.exists_fourierExpansion_rapidDecay` on
-- `E = ℝ` using a smooth compactly supported bump equal to `1` near `(0, 0)`.
example :
    ∃ (f : ℝ × ℝ → ℝ) (c : ℤ → ℝ → ℂ),
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ (t x : ℝ), 3 / 4 < |t| → f (t, x) = 0) ∧
      f (0, 0) = 1 ∧
      (∀ n : ℤ, ContDiff ℝ ∞ (c n)) ∧
      (∀ (K m : ℕ), ∃ B : ℝ, 0 ≤ B ∧
        ∀ (n : ℤ), ∀ d ≤ m, ∀ x : ℝ,
          (1 + |(n : ℝ)|) ^ K * ‖iteratedFDeriv ℝ d (c n) x‖ ≤ B) ∧
      (∀ (t x : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
        HasSum (fun n : ℤ ↦ c n x * Complex.exp (Real.pi * Complex.I * n * t))
          (f (t, x) : ℂ)) ∧
      HasSum (fun n : ℤ ↦ c n 0) (1 : ℂ) := by
  let β : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 - 4 * t ^ 2)
  let f : ℝ × ℝ → ℝ := fun q ↦ β q.1 * β q.2
  have hβ_cd : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  have hβ_zero {t : ℝ} (ht : 3 / 4 < |t|) : β t = 0 := by
    have hsq : (3 / 4 : ℝ) ^ 2 < t ^ 2 := by
      have : (3 / 4 : ℝ) ^ 2 < |t| ^ 2 := sq_lt_sq' (by linarith) ht
      simpa [sq_abs] using this
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ_zero_ge {t : ℝ} (ht : 1 ≤ |t|) : β t = 0 := hβ_zero (by linarith)
  have hf_cd : ContDiff ℝ ∞ f :=
    (hβ_cd.comp contDiff_fst).mul (hβ_cd.comp contDiff_snd)
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) 1) fun q hq ↦ ?_
    rw [mem_closedBall_zero_iff, not_le, Prod.norm_def] at hq
    rcases lt_max_iff.mp hq with h1 | h2
    · simp [f, hβ_zero_ge (by simpa [Real.norm_eq_abs] using h1.le)]
    · simp [f, hβ_zero_ge (by simpa [Real.norm_eq_abs] using h2.le)]
  have hsupp : ∀ (t x : ℝ), 3 / 4 < |t| → f (t, x) = 0 := fun t x ht ↦ by
    simp [f, hβ_zero ht]
  have hf0 : f (0, 0) = 1 := by
    simp [f, β, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  obtain ⟨c, hc_cd, hdec, hsum⟩ := exists_fourierExpansion_rapidDecay hf_cd hf_cs hsupp
  refine ⟨f, c, hf_cd, hf_cs, hsupp, hf0, hc_cd, hdec, hsum, ?_⟩
  have h0 := hsum 0 0 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)
  simpa [hf0] using h0

end PaperLib.MalgrangeDivision
