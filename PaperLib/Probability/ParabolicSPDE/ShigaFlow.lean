module

public import PaperLib.Probability.ParabolicSPDE.ShigaKernel
public import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Tempered Heat Flow, Cutoffs, and Duhamel Taylor Expansion for Shiga's SPDE

This module develops the 1D tempered heat semigroup `shigaHeatFlow`, its exponential growth,
semigroup, symmetry, and joint space-time continuity properties, compactly supported smooth-cutoff
approximations for tempered initial profiles, and second-order Duhamel Taylor bounds for test
functions `φ ∈ C_c^\infty(ℝ)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti
open scoped Convolution ENNReal Laplacian NNReal Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Tempered 1D Heat Flow -/

section TemperedHeatFlow

/-- The 1D heat semigroup `P_t f(x) = ∫ K_t(x - y) f(y) dy` for `t > 0`, and `f(x)` for `t ≤ 0`. -/
def shigaHeatFlow (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < t then ∫ y : ℝ, heatKernel t (x - y) * f y else f x

@[simp] lemma shigaHeatFlow_zero (f : ℝ → ℝ) (x : ℝ) : shigaHeatFlow 0 f x = f x := by
  simp [shigaHeatFlow]

lemma shigaHeatFlow_of_pos {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    shigaHeatFlow t f x = ∫ y : ℝ, heatKernel t (x - y) * f y := by
  simp [shigaHeatFlow, ht]

lemma shigaHeatFlow_of_nonpos {t : ℝ} (ht : t ≤ 0) (f : ℝ → ℝ) (x : ℝ) :
    shigaHeatFlow t f x = f x := by
  simp [shigaHeatFlow, not_lt.2 ht]

lemma shigaHeatFlow_eq_convolution {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    shigaHeatFlow t f x = (heatKernel t ⋆ f) x := by
  rw [shigaHeatFlow_of_pos ht, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have h := integral_sub_left_eq_self (fun y : ℝ ↦ heatKernel t y * f (x - y)) (μ := volume) x
  simpa only [sub_sub_cancel] using h

@[simp] lemma shigaHeatFlow_const {t : ℝ} (c x : ℝ) :
    shigaHeatFlow t (fun _ ↦ c) x = c := by
  by_cases ht : 0 < t
  · rw [shigaHeatFlow_of_pos ht, integral_mul_const,
      integral_sub_left_eq_self (heatKernel t : ℝ → ℝ) (μ := volume) x,
      integral_heatKernel (E := ℝ) ht, one_mul]
  · simp [shigaHeatFlow, ht]

lemma shigaHeatFlow_nonneg {t : ℝ} {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ shigaHeatFlow t f x := by
  by_cases ht : 0 < t
  · rw [shigaHeatFlow_of_pos ht]
    exact integral_nonneg fun y ↦ mul_nonneg (heatKernel_pos ht _).le (hf y)
  · simp [shigaHeatFlow, ht, hf x]

lemma integrable_heatKernel_mul_of_exp_bound {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) {lam C : ℝ}
    (hC : ∀ y, |f y| ≤ C * exp (lam * |y|)) (x : ℝ) :
    Integrable (fun y : ℝ ↦ heatKernel t (x - y) * f y) := by
  have hdom : Integrable (fun y : ℝ ↦ C * (heatKernel t (x - y) * exp (lam * |y|))) :=
    (integrable_heatKernel_mul_exp_abs ht lam x).const_mul C
  refine hdom.mono' ?_ (.of_forall fun y ↦ ?_)
  · exact (((contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht _)]
    calc heatKernel t (x - y) * |f y|
        ≤ heatKernel t (x - y) * (C * exp (lam * |y|)) :=
          mul_le_mul_of_nonneg_left (hC y) (heatKernel_pos ht _).le
      _ = C * (heatKernel t (x - y) * exp (lam * |y|)) := by ring

lemma abs_shigaHeatFlow_le_of_exp_bound {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) {lam C : ℝ} (hlam : 0 ≤ lam) (hC0 : 0 ≤ C)
    (hC : ∀ y, |f y| ≤ C * exp (lam * |y|)) (x : ℝ) :
    |shigaHeatFlow t f x| ≤ 2 * C * exp (lam ^ 2 * t) * exp (lam * |x|) := by
  by_cases hpos : 0 < t
  · rw [shigaHeatFlow_of_pos hpos]
    have hint : Integrable (fun y : ℝ ↦ C * (heatKernel t (x - y) * exp (lam * |y|))) :=
      (integrable_heatKernel_mul_exp_abs hpos lam x).const_mul C
    calc |∫ y : ℝ, heatKernel t (x - y) * f y|
        ≤ ∫ y : ℝ, |heatKernel t (x - y) * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, C * (heatKernel t (x - y) * exp (lam * |y|)) := by
          refine integral_mono (integrable_heatKernel_mul_of_exp_bound hpos hf hC x).abs
            hint fun y ↦ ?_
          rw [abs_mul, abs_of_pos (heatKernel_pos hpos _)]
          calc heatKernel t (x - y) * |f y|
              ≤ heatKernel t (x - y) * (C * exp (lam * |y|)) :=
                mul_le_mul_of_nonneg_left (hC y) (heatKernel_pos hpos _).le
            _ = C * (heatKernel t (x - y) * exp (lam * |y|)) := by ring
      _ = C * ∫ y : ℝ, heatKernel t (x - y) * exp (lam * |y|) := integral_const_mul _ _
      _ ≤ C * (2 * exp (lam ^ 2 * t) * exp (lam * |x|)) :=
          mul_le_mul_of_nonneg_left (integral_heatKernel_mul_exp_abs_le hpos hlam x) hC0
      _ = 2 * C * exp (lam ^ 2 * t) * exp (lam * |x|) := by ring
  · have ht0 : t = 0 := le_antisymm (not_lt.mp hpos) ht
    subst ht0
    rw [shigaHeatFlow_zero, mul_zero, exp_zero, mul_one]
    have h1 := hC x
    have hnn : 0 ≤ C * exp (lam * |x|) := mul_nonneg hC0 (exp_pos _).le
    linarith

lemma abs_shigaHeatFlow_le_of_bounded {t : ℝ} {f : ℝ → ℝ}
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) (x : ℝ) :
    |shigaHeatFlow t f x| ≤ M := by
  by_cases ht : 0 < t
  · rw [shigaHeatFlow_eq_convolution ht]
    simpa [Real.norm_eq_abs] using
      norm_heatKernel_convolution_le (E := ℝ) (g := f) ht (ae_of_all _ fun y ↦ by
        simpa [Real.norm_eq_abs] using hM y) x
  · simp [shigaHeatFlow, ht, hM x]

lemma shigaHeatFlow_add {t : ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {lam C : ℝ}
    (hCf : ∀ y, |f y| ≤ C * exp (lam * |y|)) (hCg : ∀ y, |g y| ≤ C * exp (lam * |y|)) (x : ℝ) :
    shigaHeatFlow t (fun y ↦ f y + g y) x = shigaHeatFlow t f x + shigaHeatFlow t g x := by
  by_cases hpos : 0 < t
  · simp only [shigaHeatFlow_of_pos hpos, mul_add]
    exact integral_add (integrable_heatKernel_mul_of_exp_bound hpos hf hCf x)
      (integrable_heatKernel_mul_of_exp_bound hpos hg hCg x)
  · simp [shigaHeatFlow, hpos]

lemma shigaHeatFlow_sub {t : ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {lam C : ℝ}
    (hCf : ∀ y, |f y| ≤ C * exp (lam * |y|)) (hCg : ∀ y, |g y| ≤ C * exp (lam * |y|)) (x : ℝ) :
    shigaHeatFlow t (fun y ↦ f y - g y) x = shigaHeatFlow t f x - shigaHeatFlow t g x := by
  by_cases hpos : 0 < t
  · simp only [shigaHeatFlow_of_pos hpos, mul_sub]
    exact integral_sub (integrable_heatKernel_mul_of_exp_bound hpos hf hCf x)
      (integrable_heatKernel_mul_of_exp_bound hpos hg hCg x)
  · simp [shigaHeatFlow, hpos]

lemma shigaHeatFlow_semigroup {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) {lam C : ℝ} (hlam : 0 ≤ lam) (hC0 : 0 ≤ C)
    (hC : ∀ y, |f y| ≤ C * exp (lam * |y|)) (x : ℝ) :
    shigaHeatFlow s (shigaHeatFlow t f) x = shigaHeatFlow (s + t) f x := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : shigaHeatFlow 0 f = f := by ext y; simp
    rw [h0, add_zero]
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hstpos : 0 < s + t := add_pos hspos htpos
  rw [shigaHeatFlow_of_pos hspos, shigaHeatFlow_of_pos hstpos]
  simp_rw [shigaHeatFlow_of_pos htpos, ← integral_const_mul]
  have hprod : Integrable (Function.uncurry fun y z : ℝ ↦
      heatKernel s (x - y) * (heatKernel t (y - z) * f z)) (volume.prod volume) := by
    have haesm : AEStronglyMeasurable (Function.uncurry fun y z : ℝ ↦
        heatKernel s (x - y) * (heatKernel t (y - z) * f z)) (volume.prod volume) := by
      have hK1 : Continuous (fun p : ℝ × ℝ ↦ heatKernel s (x - p.1)) :=
        (contDiff_heatKernel s (k := 0)).continuous.comp (continuous_const.sub continuous_fst)
      have hK2 : Continuous (fun p : ℝ × ℝ ↦ heatKernel t (p.1 - p.2)) :=
        (contDiff_heatKernel t (k := 0)).continuous.comp (continuous_fst.sub continuous_snd)
      exact (hK1.aestronglyMeasurable).mul
        ((hK2.aestronglyMeasurable).mul (hf.comp_snd (μ := volume)))
    rw [integrable_prod_iff haesm]
    refine ⟨.of_forall fun y ↦ ?_, ?_⟩
    · simpa only [Function.uncurry_apply_pair] using
        (integrable_heatKernel_mul_of_exp_bound htpos hf hC y).const_mul (heatKernel s (x - y))
    have hdom : Integrable (fun y : ℝ ↦
        (2 * C * exp (lam ^ 2 * t)) * (heatKernel s (x - y) * exp (lam * |y|))) :=
      (integrable_heatKernel_mul_exp_abs hspos lam x).const_mul _
    refine hdom.mono' ?_ (.of_forall fun y ↦ ?_)
    · exact haesm.norm.integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hinner : ∀ z : ℝ, ‖heatKernel s (x - y) * (heatKernel t (y - z) * f z)‖ ≤
          (C * heatKernel s (x - y)) * (heatKernel t (y - z) * exp (lam * |z|)) := fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (heatKernel_pos hspos _),
          abs_of_pos (heatKernel_pos htpos _)]
        calc heatKernel s (x - y) * (heatKernel t (y - z) * |f z|)
            ≤ heatKernel s (x - y) * (heatKernel t (y - z) * (C * exp (lam * |z|))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hC z) (heatKernel_pos htpos _).le)
                (heatKernel_pos hspos _).le
          _ = (C * heatKernel s (x - y)) * (heatKernel t (y - z) * exp (lam * |z|)) := by ring
      have hint_y : Integrable (fun z : ℝ ↦
          ‖heatKernel s (x - y) * (heatKernel t (y - z) * f z)‖) :=
        ((integrable_heatKernel_mul_of_exp_bound htpos hf hC y).const_mul _).norm
      calc ∫ z : ℝ, ‖heatKernel s (x - y) * (heatKernel t (y - z) * f z)‖
          ≤ ∫ z : ℝ, (C * heatKernel s (x - y)) * (heatKernel t (y - z) * exp (lam * |z|)) :=
            integral_mono hint_y
              ((integrable_heatKernel_mul_exp_abs htpos lam y).const_mul _) hinner
        _ = (C * heatKernel s (x - y)) * ∫ z : ℝ, heatKernel t (y - z) * exp (lam * |z|) :=
            integral_const_mul _ _
        _ ≤ (C * heatKernel s (x - y)) * (2 * exp (lam ^ 2 * t) * exp (lam * |y|)) :=
            mul_le_mul_of_nonneg_left (integral_heatKernel_mul_exp_abs_le htpos hlam y)
              (mul_nonneg hC0 (heatKernel_pos hspos _).le)
        _ = (2 * C * exp (lam ^ 2 * t)) * (heatKernel s (x - y) * exp (lam * |y|)) := by ring
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hmul : (fun y : ℝ ↦ heatKernel s (x - y) * (heatKernel t (y - z) * f z)) =
      fun y : ℝ ↦ (heatKernel s (x - y) * heatKernel t (y - z)) * f z := by
    ext y; ring
  rw [hmul, integral_mul_const]
  congr 1
  have hck := congrFun (heatKernel_convolution_heatKernel (E := ℝ) hspos htpos) (x - z)
  rw [convolution_def] at hck
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hck
  rw [← hck]
  have hshift := integral_sub_left_eq_self
    (fun y : ℝ ↦ heatKernel s y * heatKernel t (x - z - y)) (μ := volume) x
  simpa only [sub_sub_sub_cancel_left, sub_sub_cancel] using hshift

lemma shigaHeatFlow_symm {t : ℝ} (ht : 0 ≤ t) {f φ : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) {lam C : ℝ} (hlam : 0 ≤ lam) (hC0 : 0 ≤ C)
    (hC : ∀ y, |f y| ≤ C * exp (lam * |y|))
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x : ℝ, shigaHeatFlow t f x * φ x = ∫ x : ℝ, f x * shigaHeatFlow t φ x := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hφ_int_exp : Integrable (fun x : ℝ ↦ |φ x| * exp (lam * |x|)) := by
    have hcont : Continuous (fun x : ℝ ↦ |φ x| * exp (lam * |x|)) :=
      (continuous_abs.comp hφ_cont).mul (continuous_exp.comp (continuous_const.mul continuous_abs))
    have hsupp : HasCompactSupport (fun x : ℝ ↦ |φ x| * exp (lam * |x|)) :=
      hφ_supp.norm.mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hprod : Integrable (Function.uncurry fun x y : ℝ ↦
      heatKernel t (x - y) * f y * φ x) (volume.prod volume) := by
    have haesm : AEStronglyMeasurable (Function.uncurry fun x y : ℝ ↦
        heatKernel t (x - y) * f y * φ x) (volume.prod volume) := by
      have hK : Continuous (fun p : ℝ × ℝ ↦ heatKernel t (p.1 - p.2)) :=
        (contDiff_heatKernel t (k := 0)).continuous.comp (continuous_fst.sub continuous_snd)
      exact ((hK.aestronglyMeasurable).mul (hf.comp_snd (μ := volume))).mul
        (hφ_cont.comp continuous_fst).aestronglyMeasurable
    rw [integrable_prod_iff haesm]
    refine ⟨.of_forall fun x ↦ ?_, ?_⟩
    · simpa only [Function.uncurry_apply_pair] using
        (integrable_heatKernel_mul_of_exp_bound htpos hf hC x).mul_const (φ x)
    refine (hφ_int_exp.const_mul (2 * C * exp (lam ^ 2 * t))).mono'
      haesm.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hbound : ∀ y : ℝ, ‖heatKernel t (x - y) * f y * φ x‖ ≤
        (C * |φ x|) * (heatKernel t (x - y) * exp (lam * |y|)) := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (heatKernel_pos htpos _)]
      calc heatKernel t (x - y) * |f y| * |φ x|
          ≤ heatKernel t (x - y) * (C * exp (lam * |y|)) * |φ x| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hC y) (heatKernel_pos htpos _).le) (abs_nonneg _)
        _ = (C * |φ x|) * (heatKernel t (x - y) * exp (lam * |y|)) := by ring
    calc ∫ y : ℝ, ‖heatKernel t (x - y) * f y * φ x‖
        ≤ ∫ y : ℝ, (C * |φ x|) * (heatKernel t (x - y) * exp (lam * |y|)) :=
          integral_mono
            (((integrable_heatKernel_mul_of_exp_bound htpos hf hC x).mul_const _).norm)
            ((integrable_heatKernel_mul_exp_abs htpos lam x).const_mul _) hbound
      _ = (C * |φ x|) * ∫ y : ℝ, heatKernel t (x - y) * exp (lam * |y|) := integral_const_mul _ _
      _ ≤ (C * |φ x|) * (2 * exp (lam ^ 2 * t) * exp (lam * |x|)) :=
          mul_le_mul_of_nonneg_left (integral_heatKernel_mul_exp_abs_le htpos hlam x)
            (mul_nonneg hC0 (abs_nonneg _))
      _ = 2 * C * exp (lam ^ 2 * t) * (|φ x| * exp (lam * |x|)) := by ring
  simp_rw [shigaHeatFlow_of_pos htpos, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hsym : heatKernel t (x - y) = heatKernel t (y - x) := by
    rw [← neg_sub y x, heatKernel_neg]
  rw [hsym]; ring

/-- Joint continuity of `(t, x) ↦ shigaHeatFlow t g x` on `ℝ≥0 × ℝ` for bounded continuous `g`. -/
lemma continuous_shigaHeatFlow_of_bounded {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) :
    Continuous (fun p : ℝ≥0 × ℝ ↦ shigaHeatFlow p.1 g p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  by_cases ht₀ : (0 : ℝ) < (t₀ : ℝ)
  · set t₁ : ℝ := (t₀ : ℝ) / 2
    set t₂ : ℝ := 2 * (t₀ : ℝ)
    have ht₁ : 0 < t₁ := half_pos ht₀
    have ht₂ : 0 < t₂ := by positivity
    let U : Set (ℝ≥0 × ℝ) :=
      {p | t₁ < (p.1 : ℝ) ∧ (p.1 : ℝ) < t₂ ∧ |p.2 - x₀| < 1}
    have hU : U ∈ 𝓝 (t₀, x₀) := by
      have h1 : IsOpen {p : ℝ≥0 × ℝ | t₁ < (p.1 : ℝ)} :=
        isOpen_lt continuous_const (NNReal.continuous_coe.comp continuous_fst)
      have h2 : IsOpen {p : ℝ≥0 × ℝ | (p.1 : ℝ) < t₂} :=
        isOpen_lt (NNReal.continuous_coe.comp continuous_fst) continuous_const
      have h3 : IsOpen {p : ℝ≥0 × ℝ | |p.2 - x₀| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
      exact (h1.inter (h2.inter h3)).mem_nhds ⟨by dsimp [t₁]; linarith,
        by dsimp [t₂]; linarith, by simp⟩
    let bound : ℝ → ℝ :=
      fun y ↦ M * (1 / √(4 * π * t₁)) * exp (1 / (4 * t₂)) * exp (-(y - x₀) ^ 2 / (8 * t₂))
    have hbound_int : Integrable bound := by
      have hg_int : Integrable (fun w : ℝ ↦ exp (-(1 / (8 * t₂)) * w ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have hshift : Integrable (fun y : ℝ ↦ exp (-(y - x₀) ^ 2 / (8 * t₂))) :=
        (hg_int.comp_sub_right x₀).congr (.of_forall fun y ↦ by dsimp; congr 1; ring)
      exact hshift.const_mul _
    have hlim : Tendsto (fun p : ℝ≥0 × ℝ ↦ ∫ y : ℝ, heatKernel (p.1 : ℝ) (p.2 - y) * g y)
        (𝓝 (t₀, x₀)) (𝓝 (∫ y : ℝ, heatKernel (t₀ : ℝ) (x₀ - y) * g y)) := by
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · refine Filter.Eventually.of_forall fun p ↦ ?_
        exact (((contDiff_heatKernel (p.1 : ℝ) (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).mul hg).aestronglyMeasurable
      · filter_upwards [hU] with p hp
        refine Filter.Eventually.of_forall fun y ↦ ?_
        have hp_pos : 0 < (p.1 : ℝ) := lt_trans ht₁ hp.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos hp_pos _), heatKernel1D_eq hp_pos]
        have hsqrt : 1 / √(4 * π * (p.1 : ℝ)) ≤ 1 / √(4 * π * t₁) :=
          one_div_le_one_div_of_le (sqrt_pos.2 (by positivity))
            (sqrt_le_sqrt (by nlinarith [pi_pos, hp.1]))
        have hsq : (y - x₀) ^ 2 / 2 - 1 ≤ (p.2 - y) ^ 2 := by
          have hab : |p.2 - x₀| ^ 2 ≤ 1 := by
            have := hp.2.2.le; nlinarith [abs_nonneg (p.2 - x₀)]
          rw [sq_abs] at hab
          nlinarith [sq_nonneg ((p.2 - y) + (p.2 - x₀))]
        have hexp : exp (-(p.2 - y) ^ 2 / (4 * (p.1 : ℝ))) ≤
            exp (1 / (4 * t₂)) * exp (-(y - x₀) ^ 2 / (8 * t₂)) := by
          rw [← exp_add, exp_le_exp]
          have h1 : -(p.2 - y) ^ 2 / (4 * (p.1 : ℝ)) ≤ -(p.2 - y) ^ 2 / (4 * t₂) := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hp.2.1])
          have h2 : -(p.2 - y) ^ 2 / (4 * t₂) ≤ (1 - (y - x₀) ^ 2 / 2) / (4 * t₂) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h3 : (1 - (y - x₀) ^ 2 / 2) / (4 * t₂) =
              1 / (4 * t₂) + -(y - x₀) ^ 2 / (8 * t₂) := by field_simp; ring
          linarith
        calc 1 / √(4 * π * (p.1 : ℝ)) * exp (-(p.2 - y) ^ 2 / (4 * (p.1 : ℝ))) * |g y|
            ≤ 1 / √(4 * π * t₁) * (exp (1 / (4 * t₂)) * exp (-(y - x₀) ^ 2 / (8 * t₂))) * M := by
              refine mul_le_mul (mul_le_mul hsqrt hexp (exp_pos _).le (by positivity))
                (hM y) (abs_nonneg _) (by positivity)
          _ = bound y := by dsimp only [bound]; ring
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        have hKcont : ContinuousAt (fun p : ℝ≥0 × ℝ ↦
            1 / √(4 * π * (p.1 : ℝ)) * exp (-(p.2 - y) ^ 2 / (4 * (p.1 : ℝ))) * g y) (t₀, x₀) := by
          have hc1 : ContinuousAt (fun p : ℝ≥0 × ℝ ↦ 1 / √(4 * π * (p.1 : ℝ))) (t₀, x₀) :=
            continuousAt_const.div
              ((continuous_sqrt.comp (continuous_const.mul
                (NNReal.continuous_coe.comp continuous_fst))).continuousAt)
              (sqrt_ne_zero'.2 (by positivity))
          have hc2 : ContinuousAt (fun p : ℝ≥0 × ℝ ↦
              exp (-(p.2 - y) ^ 2 / (4 * (p.1 : ℝ)))) (t₀, x₀) :=
            Real.continuous_exp.continuousAt.comp
              (((((continuous_snd.sub continuous_const).pow 2).neg).continuousAt).div
                ((continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)).continuousAt)
                (by positivity))
          exact (hc1.mul hc2).mul continuousAt_const
        have heq : (fun p : ℝ≥0 × ℝ ↦ heatKernel (p.1 : ℝ) (p.2 - y) * g y) =ᶠ[𝓝 (t₀, x₀)]
            fun p : ℝ≥0 × ℝ ↦
              1 / √(4 * π * (p.1 : ℝ)) * exp (-(p.2 - y) ^ 2 / (4 * (p.1 : ℝ))) * g y := by
          filter_upwards [hU] with p hp
          rw [heatKernel1D_eq (lt_trans ht₁ hp.1)]
        exact (hKcont.tendsto.congr' heq.symm).trans (by rw [heatKernel1D_eq ht₀])
    have hev : (fun p : ℝ≥0 × ℝ ↦ shigaHeatFlow (p.1 : ℝ) g p.2) =ᶠ[𝓝 (t₀, x₀)]
        fun p : ℝ≥0 × ℝ ↦ ∫ y : ℝ, heatKernel (p.1 : ℝ) (p.2 - y) * g y := by
      filter_upwards [hU] with p hp
      exact shigaHeatFlow_of_pos (lt_trans ht₁ hp.1) g p.2
    rw [ContinuousAt, shigaHeatFlow_of_pos ht₀]
    exact hlim.congr' hev.symm
  · have ht0 : t₀ = 0 := NNReal.eq (le_antisymm (not_lt.mp ht₀) t₀.2)
    subst ht0
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hconv := tendsto_heatKernel_convolution (E := ℝ) hg.aestronglyMeasurable
      (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM y) (hg.continuousAt (x := x₀))
    have hpos_ev := (Metric.tendsto_nhds.1 hconv) ε hε
    rw [Filter.eventually_prod_iff] at hpos_ev
    obtain ⟨P₁, hP₁, P₂, hP₂, hP⟩ := hpos_ev
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hP₁
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := hP₁
    rw [Filter.Eventually, Metric.mem_nhds_iff] at hP₂
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := hP₂
    obtain ⟨δ₃, hδ₃, hδ₃_sub⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := x₀)) ε hε
    let δ : ℝ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0, x₀) hδ) ?_
    rintro ⟨t, x⟩ htx
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at htx
    have ht_lt : (t : ℝ) < δ₁ := by
      have h1 : dist t (0 : ℝ≥0) < δ := htx.1
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at h1
      exact lt_of_lt_of_le h1 (min_le_left _ _)
    have hx_lt2 : dist x x₀ < δ₂ :=
      lt_of_lt_of_le htx.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hx_lt3 : dist x x₀ < δ₃ :=
      lt_of_lt_of_le htx.2 ((min_le_right _ _).trans (min_le_right _ _))
    change dist (shigaHeatFlow (t : ℝ) g x) (shigaHeatFlow (0 : ℝ) g x₀) < ε
    rw [shigaHeatFlow_zero]
    by_cases htpos : (0 : ℝ) < (t : ℝ)
    · rw [shigaHeatFlow_eq_convolution htpos]
      have htP₁ : P₁ (t : ℝ) := hδ₁_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]; exact ht_lt, htpos⟩
      have hxP₂ : P₂ x := hδ₂_sub hx_lt2
      exact hP htP₁ hxP₂
    · have ht_eq : (t : ℝ) = 0 := le_antisymm (not_lt.mp htpos) t.2
      rw [ht_eq, shigaHeatFlow_zero]
      exact hδ₃_sub hx_lt3

/-- Spatial smoothness / continuity of `x ↦ shigaHeatFlow t g x` for bounded measurable `g` and
`t > 0`. -/
lemma continuous_shigaHeatFlow_space_of_bounded {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    Continuous (fun x : ℝ ↦ shigaHeatFlow t g x) := by
  have heq : (fun x : ℝ ↦ shigaHeatFlow t g x) = (heatKernel t ⋆ g) := by
    ext x; exact shigaHeatFlow_eq_convolution ht g x
  have _ := hg
  rw [heq]
  exact (contDiff_heatKernel_convolution (E := ℝ) ht (.of_forall fun y ↦ by
    simpa [Real.norm_eq_abs] using hM y)).continuous

/-- Explicit piecewise-linear compactly supported cutoff equal to `1` on `[-R, R]` and `0` outside
`[-(R + 1), R + 1]`. -/
def shigaCutoff (R x : ℝ) : ℝ := max 0 (min 1 (R + 1 - |x|))

@[simp] lemma shigaCutoff_of_abs_le {R x : ℝ} (hx : |x| ≤ R) : shigaCutoff R x = 1 := by
  unfold shigaCutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

@[simp] lemma shigaCutoff_of_abs_ge {R x : ℝ} (hx : R + 1 ≤ |x|) : shigaCutoff R x = 0 := by
  unfold shigaCutoff
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma shigaCutoff_nonneg (R x : ℝ) : 0 ≤ shigaCutoff R x := le_max_left _ _

lemma shigaCutoff_le_one (R x : ℝ) : shigaCutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma continuous_shigaCutoff (R : ℝ) : Continuous (shigaCutoff R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

lemma hasCompactSupport_shigaCutoff (R : ℝ) : HasCompactSupport (shigaCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(max R 0 + 1))
    (b := max R 0 + 1)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have hlt : |x| < R + 1 := by
    by_contra hge
    exact hx (shigaCutoff_of_abs_ge (not_lt.mp hge))
  have hle : |x| ≤ max R 0 + 1 := by linarith [le_max_left R 0]
  exact abs_le.mp hle

/-- Exponential-tail error bound between `P_t f` and `P_t (f · shigaCutoff R)` for tempered `f`. -/
lemma abs_shigaHeatFlow_sub_cutoff_le {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |f x| * exp (-(1 / 2 : ℝ) * |x|) ≤ C)
    (R : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |shigaHeatFlow t f x - shigaHeatFlow t (fun y ↦ f y * shigaCutoff R y) x| ≤
      2 * C * exp (-R / 2) * exp t * exp |x| := by
  have hfg : ∀ y : ℝ, |f y| ≤ C * exp (1 * |y|) := fun y ↦ by
    have h1 := hC y
    have h2 : |f y| ≤ C * exp ((1 / 2 : ℝ) * |y|) := by
      have hpos : 0 < exp (-(1 / 2 : ℝ) * |y|) := exp_pos _
      calc |f y| = (|f y| * exp (-(1 / 2 : ℝ) * |y|)) * exp ((1 / 2 : ℝ) * |y|) := by
            rw [mul_assoc, ← exp_add]; ring_nf; simp
        _ ≤ C * exp ((1 / 2 : ℝ) * |y|) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    refine h2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC0)
    nlinarith [abs_nonneg y]
  have hfcut : ∀ y : ℝ, |f y * shigaCutoff R y| ≤ C * exp (1 * |y|) := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (shigaCutoff_nonneg R y)]
    calc |f y| * shigaCutoff R y ≤ |f y| * 1 :=
          mul_le_mul_of_nonneg_left (shigaCutoff_le_one R y) (abs_nonneg _)
      _ = |f y| := mul_one _
      _ ≤ C * exp (1 * |y|) := hfg y
  have hdiff_bound : ∀ y : ℝ,
      |f y - f y * shigaCutoff R y| ≤ (C * exp (-R / 2)) * exp (1 * |y|) := fun y ↦ by
    by_cases hy : |y| ≤ R
    · rw [shigaCutoff_of_abs_le hy, mul_one, sub_self, abs_zero]
      positivity
    · have hgt : R < |y| := lt_of_not_ge hy
      have hsub : |f y - f y * shigaCutoff R y| ≤ |f y| := by
        have h1 : f y - f y * shigaCutoff R y = f y * (1 - shigaCutoff R y) := by ring
        rw [h1, abs_mul, abs_of_nonneg (sub_nonneg.mpr (shigaCutoff_le_one R y))]
        exact mul_le_of_le_one_right (abs_nonneg (f y)) (by linarith [shigaCutoff_nonneg R y])
      have h2 : |f y| ≤ C * exp ((1 / 2 : ℝ) * |y|) := by
        calc |f y| = (|f y| * exp (-(1 / 2 : ℝ) * |y|)) * exp ((1 / 2 : ℝ) * |y|) := by
              rw [mul_assoc, ← exp_add]; ring_nf; simp
          _ ≤ C * exp ((1 / 2 : ℝ) * |y|) := mul_le_mul_of_nonneg_right (hC y) (exp_pos _).le
      refine hsub.trans (h2.trans ?_)
      rw [mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC0
      linarith
  have hcut_aesm : AEStronglyMeasurable (fun y ↦ f y * shigaCutoff R y) volume :=
    hf.mul (continuous_shigaCutoff R).aestronglyMeasurable
  rw [← shigaHeatFlow_sub hf hcut_aesm hfg hfcut x]
  have hres := abs_shigaHeatFlow_le_of_exp_bound ht
    (show AEStronglyMeasurable (fun y ↦ f y - f y * shigaCutoff R y) volume from
      hf.sub hcut_aesm)
    zero_le_one (mul_nonneg hC0 (exp_pos _).le) hdiff_bound x
  simpa only [one_pow, one_mul, mul_assoc] using hres

/-- Joint continuity of `(t, x) ↦ shigaHeatFlow t f x` on `ℝ≥0 × ℝ` for every continuous function
`f` with `exp (-(1/2)|x|)` growth bound (in particular, every tempered continuous function). -/
lemma continuous_shigaHeatFlow_of_tempered {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| * exp (-(1 / 2 : ℝ) * |x|) ≤ C) :
    Continuous (fun p : ℝ≥0 × ℝ ↦ shigaHeatFlow p.1 f p.2) := by
  have hC0 : 0 ≤ C := le_trans (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hC 0)
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let T : ℝ := (t₀ : ℝ) + 1
  let X : ℝ := |x₀| + 1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 2 * C * exp (-R / 2) * exp T * exp X < ε / 3 := by
    have htend : Tendsto (fun R : ℝ ↦ (2 * C * exp T * exp X) * exp (-R / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ exp (-R / 2)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp
            (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))).congr
          fun R ↦ by dsimp only [Function.comp_apply, id_eq]; rw [neg_div]
      simpa [mul_zero] using h1.const_mul (2 * C * exp T * exp X)
    obtain ⟨R, hR⟩ := (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
    exact ⟨R, by linarith⟩
  let g : ℝ → ℝ := fun y ↦ f y * shigaCutoff R y
  have hg_cont : Continuous g := hf.mul (continuous_shigaCutoff R)
  have hg_supp : HasCompactSupport g := (hasCompactSupport_shigaCutoff R).mul_left
  obtain ⟨M, hM⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  have hg_flow_cont : Continuous (fun p : ℝ≥0 × ℝ ↦ shigaHeatFlow p.1 g p.2) :=
    continuous_shigaHeatFlow_of_bounded hg_cont fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  have hU1 : {p : ℝ≥0 × ℝ | (p.1 : ℝ) < T ∧ |p.2| < X} ∈ 𝓝 (t₀, x₀) := by
    have h1 : IsOpen {p : ℝ≥0 × ℝ | (p.1 : ℝ) < T} :=
      isOpen_lt (NNReal.continuous_coe.comp continuous_fst) continuous_const
    have h2 : IsOpen {p : ℝ≥0 × ℝ | |p.2| < X} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    exact (h1.inter h2).mem_nhds ⟨by dsimp [T]; linarith, by dsimp [X]; linarith⟩
  have hU2 : {p : ℝ≥0 × ℝ | dist (shigaHeatFlow p.1 g p.2) (shigaHeatFlow t₀ g x₀) < ε / 3} ∈
      𝓝 (t₀, x₀) :=
    (Metric.tendsto_nhds.1 (hg_flow_cont.continuousAt (x := (t₀, x₀)))) (ε / 3) (by positivity)
  filter_upwards [hU1, hU2] with p hp1 hp2
  have herr_p : |shigaHeatFlow p.1 f p.2 - shigaHeatFlow p.1 g p.2| < ε / 3 := by
    have h1 := abs_shigaHeatFlow_sub_cutoff_le hf.aestronglyMeasurable hC0 hC R p.1.2 p.2
    have h2 : 2 * C * exp (-R / 2) * exp (p.1 : ℝ) * exp |p.2| ≤
        2 * C * exp (-R / 2) * exp T * exp X := by
      have hexp1 : exp (p.1 : ℝ) ≤ exp T := exp_le_exp.mpr hp1.1.le
      have hexp2 : exp |p.2| ≤ exp X := exp_le_exp.mpr hp1.2.le
      have hnn : 0 ≤ 2 * C * exp (-R / 2) := by positivity
      calc 2 * C * exp (-R / 2) * exp (p.1 : ℝ) * exp |p.2|
          ≤ 2 * C * exp (-R / 2) * exp T * exp |p.2| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hnn) (exp_pos _).le
        _ ≤ 2 * C * exp (-R / 2) * exp T * exp X :=
            mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hnn (exp_pos _).le)
    exact (h1.trans h2).trans_lt hR
  have herr_0 : |shigaHeatFlow t₀ f x₀ - shigaHeatFlow t₀ g x₀| < ε / 3 := by
    have h1 := abs_shigaHeatFlow_sub_cutoff_le hf.aestronglyMeasurable hC0 hC R t₀.2 x₀
    have h2 : 2 * C * exp (-R / 2) * exp (t₀ : ℝ) * exp |x₀| ≤
        2 * C * exp (-R / 2) * exp T * exp X := by
      have hexp1 : exp (t₀ : ℝ) ≤ exp T := exp_le_exp.mpr (by dsimp [T]; linarith)
      have hexp2 : exp |x₀| ≤ exp X := exp_le_exp.mpr (by dsimp [X]; linarith)
      have hnn : 0 ≤ 2 * C * exp (-R / 2) := by positivity
      calc 2 * C * exp (-R / 2) * exp (t₀ : ℝ) * exp |x₀|
          ≤ 2 * C * exp (-R / 2) * exp T * exp |x₀| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hnn) (exp_pos _).le
        _ ≤ 2 * C * exp (-R / 2) * exp T * exp X :=
            mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hnn (exp_pos _).le)
    exact (h1.trans h2).trans_lt hR
  rw [Real.dist_eq] at hp2 ⊢
  linarith [abs_sub_le (shigaHeatFlow p.1 f p.2) (shigaHeatFlow p.1 g p.2) (shigaHeatFlow t₀ f x₀),
    abs_sub_le (shigaHeatFlow p.1 g p.2) (shigaHeatFlow t₀ g x₀) (shigaHeatFlow t₀ f x₀),
    abs_sub_comm (shigaHeatFlow t₀ g x₀) (shigaHeatFlow t₀ f x₀)]

end TemperedHeatFlow

/-! ### Section 2: Duhamel Taylor Expansion for Smooth Compactly Supported Test Functions -/

section DuhamelTaylor

/-- In dimension `1`, the Euclidean Laplacian equals the iterated second derivative. -/
lemma laplacian_eq_deriv_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    Δ φ x = deriv (deriv φ) x := by
  let b : OrthonormalBasis (Fin 1) ℝ ℝ := OrthonormalBasis.singleton (Fin 1) ℝ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hdiff, Finset.univ_unique, Finset.sum_singleton]
  have hb0 : b default = (1 : ℝ) := OrthonormalBasis.singleton_apply default
  simp only [hb0, fderiv_apply_one_eq_deriv]

/-- Any continuous compactly supported function on `ℝ` is dominated by `C * exp (-|x|)`. -/
lemma exists_abs_le_exp_neg_of_hasCompactSupport {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |g x| ≤ C * exp (-|x|) := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hsupp
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hsupp.isBounded
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  refine ⟨M * exp (max R 0), by positivity, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · have hbx := hR hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hbx
    have hbx' : |x| ≤ max R 0 := hbx.trans (le_max_left _ _)
    have hexp1 : 1 ≤ exp (max R 0) * exp (-|x|) := by
      rw [← exp_add, one_le_exp_iff]; linarith
    calc |g x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (exp (max R 0) * exp (-|x|)) := mul_le_mul_of_nonneg_left hexp1 hM0
      _ = M * exp (max R 0) * exp (-|x|) := by ring
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    positivity

/-- Uniform exponential decay `|P_t g(x)| ≤ C * exp (-|x|)` for `t ∈ [0, 1]` and continuous
compactly supported `g`. -/
lemma exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport {g : ℝ → ℝ}
    (hg : Continuous g) (hsupp : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, |shigaHeatFlow t g x| ≤ C * exp (-|x|) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_abs_le_exp_neg_of_hasCompactSupport hg hsupp
  refine ⟨2 * C₀ * exp 1, by positivity, fun t ht x ↦ ?_⟩
  by_cases hpos : 0 < t
  · rw [shigaHeatFlow_of_pos hpos]
    have hdom_int : Integrable (fun y : ℝ ↦
        (C₀ * exp (-|x|)) * (heatKernel t (x - y) * exp |x - y|)) := by
      have h1 := integrable_heatKernel_mul_exp_abs hpos (1 : ℝ) 0
      have h2 : Integrable (fun y : ℝ ↦ heatKernel t (x - y) * exp |x - y|) := by
        have hshift := h1.comp_sub_left x
        refine hshift.congr (.of_forall fun y ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [zero_sub, heatKernel_neg, one_mul]
      exact h2.const_mul _
    have hg_int : Integrable (fun y : ℝ ↦ heatKernel t (x - y) * g y) := by
      obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hsupp
      refine ((integrable_heatKernel (E := ℝ) hpos).comp_sub_left x |>.const_mul M).mono'
        (((contDiff_heatKernel (E := ℝ) t (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).mul hg).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos hpos _)]
      have hMy : |g y| ≤ M := by simpa [Real.norm_eq_abs] using hM y
      have := mul_le_mul_of_nonneg_left hMy (heatKernel_pos hpos (x - y)).le
      linarith
    have hpt : ∀ y : ℝ, |heatKernel t (x - y) * g y| ≤
        (C₀ * exp (-|x|)) * (heatKernel t (x - y) * exp |x - y|) := fun y ↦ by
      rw [abs_mul, abs_of_pos (heatKernel_pos hpos _)]
      have htri : -|y| ≤ -|x| + |x - y| := by
        have h := abs_sub_abs_le_abs_sub x y; linarith
      have hexp : exp (-|y|) ≤ exp (-|x|) * exp |x - y| := by
        rw [← exp_add]; exact exp_le_exp.mpr htri
      calc heatKernel t (x - y) * |g y|
          ≤ heatKernel t (x - y) * (C₀ * exp (-|y|)) :=
            mul_le_mul_of_nonneg_left (hC₀ y) (heatKernel_pos hpos _).le
        _ ≤ heatKernel t (x - y) * (C₀ * (exp (-|x|) * exp |x - y|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC₀0)
              (heatKernel_pos hpos _).le
        _ = (C₀ * exp (-|x|)) * (heatKernel t (x - y) * exp |x - y|) := by ring
    have hint_shift : ∫ y : ℝ, heatKernel t (x - y) * exp |x - y| =
        ∫ w : ℝ, heatKernel t (0 - w) * exp (1 * |w|) := by
      have h := integral_sub_left_eq_self (fun w : ℝ ↦ heatKernel t w * exp |w|) (μ := volume) x
      rw [h]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [zero_sub, heatKernel_neg, one_mul]
    calc |∫ y : ℝ, heatKernel t (x - y) * g y|
        ≤ ∫ y : ℝ, |heatKernel t (x - y) * g y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, (C₀ * exp (-|x|)) * (heatKernel t (x - y) * exp |x - y|) :=
          integral_mono hg_int.abs hdom_int hpt
      _ = (C₀ * exp (-|x|)) * ∫ y : ℝ, heatKernel t (x - y) * exp |x - y| :=
          integral_const_mul _ _
      _ = (C₀ * exp (-|x|)) * ∫ w : ℝ, heatKernel t (0 - w) * exp (1 * |w|) := by rw [hint_shift]
      _ ≤ (C₀ * exp (-|x|)) * (2 * exp (1 ^ 2 * t) * exp (1 * |(0 : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (integral_heatKernel_mul_exp_abs_le hpos zero_le_one 0)
            (mul_nonneg hC₀0 (exp_pos _).le)
      _ ≤ (C₀ * exp (-|x|)) * (2 * exp 1 * 1) := by
          simp only [one_pow, one_mul, abs_zero, mul_zero, exp_zero]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht.2) (by norm_num)) zero_le_one)
            (mul_nonneg hC₀0 (exp_pos _).le)
      _ = 2 * C₀ * exp 1 * exp (-|x|) := by ring
  · have ht0 : t = 0 := le_antisymm (not_lt.mp hpos) ht.1
    subst ht0
    rw [shigaHeatFlow_zero]
    have h1 := hC₀ x
    have h2 : (1 : ℝ) ≤ 2 * exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc |g x| ≤ C₀ * exp (-|x|) := h1
      _ = 1 * (C₀ * exp (-|x|)) := (one_mul _).symm
      _ ≤ (2 * exp 1) * (C₀ * exp (-|x|)) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg hC₀0 (exp_pos _).le)
      _ = 2 * C₀ * exp 1 * exp (-|x|) := by ring

/-- First-order Duhamel bound for smooth compactly supported `φ`:
`|P_δ φ(x) - φ(x)| ≤ C * δ * exp (-|x|)` for `δ ∈ [0, 1]`. -/
lemma shigaHeatFlow_first_order_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      |shigaHeatFlow δ φ x - φ x| ≤ C * δ * exp (-|x|) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  obtain ⟨C, hC0, hC⟩ :=
    exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport
      hφ2.continuous_laplacian hsupp.laplacian
  refine ⟨C, hC0, fun δ hδ x ↦ ?_⟩
  by_cases hpos : 0 < δ
  · rw [shigaHeatFlow_eq_convolution hpos,
      heatKernel_convolution_sub_eq_integral (E := ℝ) hφ2 hsupp hpos x]
    have hbound : ∀ s ∈ uIoc 0 δ, ‖(heatKernel s ⋆ Δ φ) x‖ ≤ C * exp (-|x|) := fun s hs ↦ by
      rw [Set.uIoc_of_le hpos.le] at hs
      rw [Real.norm_eq_abs, ← shigaHeatFlow_eq_convolution hs.1]
      exact hC s ⟨hs.1.le, hs.2.trans hδ.2⟩ x
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpos] at h
    linarith
  · have hδ0 : δ = 0 := le_antisymm (not_lt.mp hpos) hδ.1
    subst hδ0; simp

/-- Second-order Duhamel Taylor bound for smooth compactly supported `φ`:
`|P_δ φ(x) - φ(x) - δ φ''(x)| ≤ C * δ ^ 2 * exp (-|x|)` for `δ ∈ [0, 1]`. -/
lemma shigaHeatFlow_taylor_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      |shigaHeatFlow δ φ x - φ x - δ * deriv (deriv φ) x| ≤ C * δ ^ 2 * exp (-|x|) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφ4 : ContDiff ℝ ((2 : WithTop ℕ∞) + 2) φ := hφ.of_le (by simp)
  have hΔφ2 : ContDiff ℝ 2 (Δ φ) := hφ4.laplacian (m := 2) le_rfl
  have hΔsupp : HasCompactSupport (Δ φ) := hsupp.laplacian
  obtain ⟨C, hC0, hC⟩ := exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport
    hΔφ2.continuous_laplacian hΔsupp.laplacian
  refine ⟨C, hC0, fun δ hδ x ↦ ?_⟩
  by_cases hpos : 0 < δ
  · rw [← laplacian_eq_deriv_deriv hφ2 x, shigaHeatFlow_eq_convolution hpos,
      heatKernel_convolution_sub_eq_integral (E := ℝ) hφ2 hsupp hpos x]
    have hconst : δ * Δ φ x = ∫ _s in (0 : ℝ)..δ, Δ φ x := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    obtain ⟨M₂, hM₂⟩ := hφ2.continuous_laplacian.bounded_above_of_compact_support hΔsupp
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ (heatKernel s ⋆ Δ φ) x) volume 0 δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le]
      have hcont : ContinuousOn (fun s : ℝ ↦ (heatKernel s ⋆ Δ φ) x) (Ioi 0) := fun s hs ↦
        (hasDerivAt_heatKernel_convolution (E := ℝ) hs (.of_forall hM₂)
          x).continuousAt.continuousWithinAt
      refine (integrableOn_const (C := M₂) measure_Ioc_lt_top.ne).mono'
        ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact norm_heatKernel_convolution_le (E := ℝ) hs.1 (.of_forall hM₂) x
    rw [hconst, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    have hbound : ∀ s ∈ uIoc 0 δ, ‖(heatKernel s ⋆ Δ φ) x - Δ φ x‖ ≤ C * δ * exp (-|x|) := by
      intro s hs
      rw [Set.uIoc_of_le hpos.le] at hs
      rw [Real.norm_eq_abs, heatKernel_convolution_sub_eq_integral (E := ℝ) hΔφ2 hΔsupp hs.1 x]
      have hinner : ∀ r ∈ uIoc 0 s, ‖(heatKernel r ⋆ Δ (Δ φ)) x‖ ≤ C * exp (-|x|) := fun r hr ↦ by
        rw [Set.uIoc_of_le hs.1.le] at hr
        rw [Real.norm_eq_abs, ← shigaHeatFlow_eq_convolution hr.1]
        exact hC r ⟨hr.1.le, (hr.2.trans hs.2).trans hδ.2⟩ x
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hinner
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs.1] at h
      calc |∫ r in (0 : ℝ)..s, (heatKernel r ⋆ Δ (Δ φ)) x|
          ≤ C * exp (-|x|) * s := h
        _ ≤ C * exp (-|x|) * δ :=
            mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hC0 (exp_pos _).le)
        _ = C * δ * exp (-|x|) := by ring
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpos] at h
    calc |∫ s in (0 : ℝ)..δ, ((heatKernel s ⋆ Δ φ) x - Δ φ x)|
        ≤ C * δ * exp (-|x|) * δ := h
      _ = C * δ ^ 2 * exp (-|x|) := by ring
  · have hδ0 : δ = 0 := le_antisymm (not_lt.mp hpos) hδ.1
    subst hδ0; simp

end DuhamelTaylor

end ProbabilityTheory.Shiga
