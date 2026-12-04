/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MomentKernel

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# Vector-Valued Complex Interpolation for Moment-Curve Decoupling

This module proves an `ℓ^2(P; L^p) → L^p` Riesz–Thorin complex interpolation theorem for finite
sums of Schwartz convolutions on `ℝ^k`, and applies it to interpolate `ℓ^2 L^p` moment-curve
decoupling between `p₀ = 2` and `p₁ = k(k + 1)`.

## Main declarations

- `MeasureTheory.schwartzConvSum_interp`: if `f ↦ ∑ i ∈ P, K i ⋆ f i` satisfies
  `ℓ^2 L^{p₀} → L^{p₀}` with norm `M₀` and `ℓ^2 L^{p₁} → L^{p₁}` with norm `M₁` on Schwartz
  families, then it satisfies `ℓ^2 L^p → L^p` with norm `M₀ ^ (1 - θ) * M₁ ^ θ` for
  `1 / p = (1 - θ) / p₀ + θ / p₁`.
- `MeasureTheory.momentTube_decoupling_interp`: interpolates `ℓ^2 L^p` moment-curve decoupling
  from endpoints `p₀` and `p₁` (at tube dilation `lam = 2`) to any `p ∈ [p₀, p₁]` (at `lam = 1`).
-/

public section

open scoped BigOperators ENNReal NNReal SchwartzMap FourierTransform Convolution
open MeasureTheory Complex

namespace MeasureTheory

section SchwartzConvHelpers

private noncomputable def convOp {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (u : EuclideanSpace ℝ (Fin k) → ℂ) : EuclideanSpace ℝ (Fin k) → ℂ :=
  (K : EuclideanSpace ℝ (Fin k) → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ] u

private lemma convOp_apply {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (u : EuclideanSpace ℝ (Fin k) → ℂ) (x : EuclideanSpace ℝ (Fin k)) :
    convOp K u x = ∫ t, K t * u (x - t) := by
  simp only [convOp, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

private lemma integrable_convOp_integrand {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {r : ℝ≥0∞} (hr : 1 ≤ r) {u : EuclideanSpace ℝ (Fin k) → ℂ} (hu : MemLp u r volume)
    (x : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun t ↦ K t * u (x - t)) volume := by
  have hsub := SchwartzMap.integrable_sub_smul K hr hu x
  have hcomp : (fun t ↦ K t * u (x - t)) =
      (fun y ↦ K (x - y) • u y) ∘ (fun t ↦ x - t) := by
    ext t
    simp [sub_sub_cancel]
  rw [hcomp]
  exact memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hsub).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x))

private lemma eLpNorm_convOp_le {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {r : ℝ≥0∞} (hr : 1 ≤ r) {u : EuclideanSpace ℝ (Fin k) → ℂ}
    (hu : AEStronglyMeasurable u volume) :
    eLpNorm (convOp K u) r volume ≤ eLpNorm K 1 volume * eLpNorm u r volume := by
  have h := eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℂ ℂ)
    K.continuous.aestronglyMeasurable hu hr
  refine h.trans ?_
  have hop : ‖ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)‖ₑ ≤ 1 := ContinuousLinearMap.opENorm_lsmul_le
  calc ‖ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)‖ₑ * eLpNorm K 1 volume * eLpNorm u r volume
      ≤ 1 * eLpNorm K 1 volume * eLpNorm u r volume := by gcongr
    _ = eLpNorm K 1 volume * eLpNorm u r volume := by rw [one_mul]

private lemma memLp_convOp {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {r : ℝ≥0∞} (hr : 1 ≤ r) {u : EuclideanSpace ℝ (Fin k) → ℂ} (hu : MemLp u r volume) :
    MemLp (convOp K u) r volume :=
  memLp_iff.mpr <| (eLpNorm_convOp_le K hr hu.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (K.memLp 1 volume).eLpNorm_lt_top hu.eLpNorm_lt_top)

private lemma convOp_sub {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {r : ℝ≥0∞} (hr : 1 ≤ r) {u v : EuclideanSpace ℝ (Fin k) → ℂ}
    (hu : MemLp u r volume) (hv : MemLp v r volume) (x : EuclideanSpace ℝ (Fin k)) :
    convOp K (u - v) x = convOp K u x - convOp K v x := by
  rw [convOp_apply, convOp_apply, convOp_apply,
    ← integral_sub (integrable_convOp_integrand K hr hu x) (integrable_convOp_integrand K hr hv x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [Pi.sub_apply, mul_sub]

private lemma convOp_smul {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (c : ℂ) (u : EuclideanSpace ℝ (Fin k) → ℂ) (x : EuclideanSpace ℝ (Fin k)) :
    convOp K (c • u) x = c * convOp K u x := by
  rw [convOp_apply, convOp_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [Pi.smul_apply]
  ring

private lemma convOp_eq_zero_of_ae_zero {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {u : EuclideanSpace ℝ (Fin k) → ℂ} (hu : u =ᵐ[volume] 0) (x : EuclideanSpace ℝ (Fin k)) :
    convOp K u x = 0 := by
  rw [convOp_apply]
  refine integral_eq_zero_of_ae ?_
  have hcomp : (fun t ↦ u (x - t)) =ᵐ[volume] 0 :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hu
  filter_upwards [hcomp] with t ht
  simp [ht]

private lemma convOp_finset_sum {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {r : ℝ≥0∞} (hr : 1 ≤ r) {α : Type*} (s : Finset α)
    {u : α → EuclideanSpace ℝ (Fin k) → ℂ} (hu : ∀ a ∈ s, MemLp (u a) r volume)
    (x : EuclideanSpace ℝ (Fin k)) :
    convOp K (fun y ↦ ∑ a ∈ s, u a y) x = ∑ a ∈ s, convOp K (u a) x := by
  rw [convOp_apply]
  simp_rw [convOp_apply, Finset.mul_sum]
  exact integral_finsetSum s fun a ha ↦ integrable_convOp_integrand K hr (hu a ha) x

private lemma rpow_half_sum_sq_add_le {ι : Type*} (P : Finset ι) (a b : ι → ℝ≥0∞) :
    (∑ i ∈ P, (a i + b i) ^ 2) ^ (1 / 2 : ℝ) ≤
      (∑ i ∈ P, a i ^ 2) ^ (1 / 2 : ℝ) + (∑ i ∈ P, b i ^ 2) ^ (1 / 2 : ℝ) := by
  by_cases htop : (∃ i ∈ P, a i = ⊤) ∨ (∃ i ∈ P, b i = ⊤)
  · rcases htop with ⟨i, hi, ha⟩ | ⟨i, hi, hb⟩
    · have hA : (∑ j ∈ P, a j ^ 2) ^ (1 / 2 : ℝ) = ⊤ := by
        have hsum : ∑ j ∈ P, a j ^ 2 = ⊤ :=
          top_le_iff.mp ((by simp [ha] : (⊤ : ℝ≥0∞) ≤ a i ^ 2).trans
            (Finset.single_le_sum (f := fun j ↦ a j ^ 2) (fun _ _ ↦ bot_le) hi))
        rw [hsum, ENNReal.top_rpow_of_pos (by norm_num)]
      rw [hA, top_add]
      exact le_top
    · have hB : (∑ j ∈ P, b j ^ 2) ^ (1 / 2 : ℝ) = ⊤ := by
        have hsum : ∑ j ∈ P, b j ^ 2 = ⊤ :=
          top_le_iff.mp ((by simp [hb] : (⊤ : ℝ≥0∞) ≤ b i ^ 2).trans
            (Finset.single_le_sum (f := fun j ↦ b j ^ 2) (fun _ _ ↦ bot_le) hi))
        rw [hsum, ENNReal.top_rpow_of_pos (by norm_num)]
      rw [hB, add_top]
      exact le_top
  · push Not at htop
    rcases htop with ⟨ha_top, hb_top⟩
    let ar : ι → ℝ := fun i ↦ (a i).toReal
    let br : ι → ℝ := fun i ↦ (b i).toReal
    have hA_eq : ∑ i ∈ P, a i ^ 2 = ENNReal.ofReal (∑ i ∈ P, ar i ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_top i hi)]
    have hB_eq : ∑ i ∈ P, b i ^ 2 = ENNReal.ofReal (∑ i ∈ P, br i ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb_top i hi)]
    have hAB_eq : ∑ i ∈ P, (a i + b i) ^ 2 = ENNReal.ofReal (∑ i ∈ P, (ar i + br i) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ENNReal.ofReal_pow (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ha_top i hi), ENNReal.ofReal_toReal (hb_top i hi)]
    rw [hAB_eq, hA_eq, hB_eq,
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
      ← ENNReal.ofReal_add (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hcs : ∑ i ∈ P, ar i * br i ≤
        Real.sqrt (∑ i ∈ P, ar i ^ 2) * Real.sqrt (∑ i ∈ P, br i ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq P ar br
      have hnonneg : 0 ≤ ∑ i ∈ P, ar i * br i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (Real.le_sqrt hnonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).mpr hsq
    refine (Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩)
    have hsqA : Real.sqrt (∑ i ∈ P, ar i ^ 2) ^ 2 = ∑ i ∈ P, ar i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsqB : Real.sqrt (∑ i ∈ P, br i ^ 2) ^ 2 = ∑ i ∈ P, br i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hexpand : ∑ i ∈ P, (ar i + br i) ^ 2 =
        (∑ i ∈ P, ar i ^ 2) + 2 * (∑ i ∈ P, ar i * br i) + (∑ i ∈ P, br i ^ 2) := by
      simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexpand, add_sq, hsqA, hsqB]
    linarith

private lemma eLpNorm_convSum_le_of_schwartz {k : ℕ} {ι : Type*} (P : Finset ι)
    (K : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr_top : r ≠ ∞)
    {M : ℝ≥0}
    (hS : ∀ f : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (f i) x) r volume ≤
        (M : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (f i) r volume ^ 2) ^ (1 / 2 : ℝ))
    {g : ι → EuclideanSpace ℝ (Fin k) → ℂ} (hg : ∀ i ∈ P, MemLp (g i) r volume) :
    eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) r volume ≤
      (M : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (g i) r volume ^ 2) ^ (1 / 2 : ℝ) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let C_K : ℝ≥0∞ := ∑ i ∈ P, eLpNorm (K i) 1 volume
  have hCK_ne_top : C_K ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (K i).memLp 1 volume |>.eLpNorm_lt_top.ne
  let B : ℝ := 1 + C_K.toReal + (M : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ)
  have hB_pos : 0 < B := by
    have : 0 ≤ C_K.toReal := ENNReal.toReal_nonneg
    have : 0 ≤ (M : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) := by positivity
    linarith
  let η : ℝ := (ε : ℝ) / B
  have hη_pos : 0 < η := div_pos (NNReal.coe_pos.mpr hε) hB_pos
  have hex : ∀ i, ∃ φ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      i ∈ P → eLpNorm (g i - ⇑φ) r volume ≤ ENNReal.ofReal η := fun i ↦ by
    by_cases hi : i ∈ P
    · obtain ⟨h, hh_supp, hh_smooth, hh_dist⟩ :=
        (hg i hi).exist_eLpNorm_sub_le hr_top hr hη_pos
      exact ⟨hh_supp.toSchwartzMap hh_smooth, fun _ ↦ hh_dist⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose f hf using hex
  have hsplit : (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) =
      (fun x ↦ ∑ i ∈ P, convOp (K i) (f i) x) +
        ∑ i ∈ P, convOp (K i) (g i - ⇑(f i)) := by
    ext x
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [convOp_sub (K i) hr (hg i hi) ((f i).memLp r volume) x, add_sub_cancel]
  have htri : eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) r volume ≤
      eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (f i) x) r volume +
        ∑ i ∈ P, eLpNorm (convOp (K i) (g i - ⇑(f i))) r volume := by
    rw [hsplit]
    exact (eLpNorm_add_le hr).trans (add_le_add_right (eLpNorm_sum_le hr) _)
  have herr_sum : ∑ i ∈ P, eLpNorm (convOp (K i) (g i - ⇑(f i))) r volume ≤
      C_K * ENNReal.ofReal η := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hmeas := ((hg i hi).sub ((f i).memLp r volume)).aestronglyMeasurable
    exact (eLpNorm_convOp_le (K i) hr hmeas).trans (mul_le_mul_right (hf i hi) _)
  have hf_le : ∀ i ∈ P, eLpNorm (f i) r volume ≤ eLpNorm (g i) r volume + ENNReal.ofReal η := by
    intro i hi
    have hEq : (f i : EuclideanSpace ℝ (Fin k) → ℂ) = g i - (g i - ⇑(f i)) := by
      ext x; simp
    rw [hEq]
    exact (eLpNorm_sub_le hr).trans (add_le_add_right (hf i hi) _)
  have hl2_le : (∑ i ∈ P, eLpNorm (f i) r volume ^ 2) ^ (1 / 2 : ℝ) ≤
      (∑ i ∈ P, eLpNorm (g i) r volume ^ 2) ^ (1 / 2 : ℝ) +
        (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal η := by
    have h1 : (∑ i ∈ P, eLpNorm (f i) r volume ^ 2) ^ (1 / 2 : ℝ) ≤
        (∑ i ∈ P, (eLpNorm (g i) r volume + ENNReal.ofReal η) ^ 2) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (bot_le) (hf_le i hi) 2)
        (by norm_num)
    refine h1.trans ((rpow_half_sum_sq_add_le P _ _).trans ?_)
    gcongr
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one]
  have hB_bound : ((M : ℝ≥0∞) * (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) + C_K) * ENNReal.ofReal η ≤
      (ε : ℝ≥0∞) := by
    have hcoef : (M : ℝ≥0∞) * (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) + C_K ≤ ENNReal.ofReal B := by
      have hcard_eq : (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal ((P.card : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num)]
      rw [hcard_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hCK_ne_top,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg M),
        ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [B]; linarith)
    calc ((M : ℝ≥0∞) * (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) + C_K) * ENNReal.ofReal η
        ≤ ENNReal.ofReal B * ENNReal.ofReal η := mul_le_mul_left hcoef _
      _ = ENNReal.ofReal (B * η) := (ENNReal.ofReal_mul hB_pos.le).symm
      _ = ENNReal.ofReal (ε : ℝ) := by
            dsimp only [η]
            rw [mul_div_cancel₀ _ hB_pos.ne']
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  calc eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) r volume
      ≤ (M : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (f i) r volume ^ 2) ^ (1 / 2 : ℝ) +
          C_K * ENNReal.ofReal η := htri.trans (add_le_add (hS f) herr_sum)
    _ ≤ (M : ℝ≥0∞) * ((∑ i ∈ P, eLpNorm (g i) r volume ^ 2) ^ (1 / 2 : ℝ) +
          (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal η) + C_K * ENNReal.ofReal η := by gcongr
    _ = (M : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (g i) r volume ^ 2) ^ (1 / 2 : ℝ) +
          ((M : ℝ≥0∞) * (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) + C_K) * ENNReal.ofReal η := by ring
    _ ≤ (M : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (g i) r volume ^ 2) ^ (1 / 2 : ℝ) + (ε : ℝ≥0∞) := by
          gcongr

end SchwartzConvHelpers

section ThreeLinesInterp

private noncomputable def powSign (w c : ℂ) : ℂ :=
  c / (‖c‖ : ℂ) * Complex.exp (w * (Real.log ‖c‖ : ℂ))

private lemma powSign_one (c : ℂ) : powSign 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [powSign, one_mul, ← Complex.ofReal_exp, Real.exp_log hpos,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

private lemma powSign_zero_right (w : ℂ) : powSign w 0 = 0 := by simp [powSign]

private lemma norm_powSign_le (w c : ℂ) : ‖powSign w c‖ ≤ ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign_zero_right, Real.rpow_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [powSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul, Real.rpow_def_of_pos hpos]
    simp [mul_comm]

private lemma norm_powSign_le_exp (w c : ℂ) :
    ‖powSign w c‖ ≤ Real.exp (|w.re| * |Real.log ‖c‖|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign_zero_right]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [powSign, norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne', one_mul]
    gcongr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans (abs_mul _ _).le

private noncomputable def interpSlope (a₀ a₁ θ : ℝ) : ℝ :=
  (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

private noncomputable def interpExpo (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ :=
  1 + (z - θ) * (interpSlope a₀ a₁ θ : ℂ)

private lemma re_interpExpo (a₀ a₁ θ : ℝ) (z : ℂ) :
    (interpExpo a₀ a₁ θ z).re = 1 + (z.re - θ) * interpSlope a₀ a₁ θ := by
  simp [interpExpo]

private lemma interpExpo_self (a₀ a₁ θ : ℝ) : interpExpo a₀ a₁ θ θ = 1 := by
  simp [interpExpo]

private lemma re_interpExpo_mul {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    (interpExpo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rw [re_interpExpo, interpSlope]
  rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.mpr hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp
  · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]
    ring

private lemma re_interpExpo_nonneg {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (interpExpo a₀ a₁ θ z).re := by
  have h := re_interpExpo_mul ha₀ ha₁ hθ z
  obtain ⟨hθ0, hθ1⟩ := hθ
  have ha : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by
    have := sub_pos.mpr hθ1
    positivity
  rcases ha.eq_or_lt with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.mpr hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp [re_interpExpo, interpSlope]
  · have : 0 ≤ (1 - z.re) * a₀ + z.re * a₁ := by
      have := hz.1
      have := sub_nonneg.mpr hz.2
      positivity
    nlinarith

private lemma abs_re_interpExpo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    |(interpExpo a₀ a₁ θ z).re| ≤ 1 + |interpSlope a₀ a₁ θ| := by
  rw [re_interpExpo]
  have h1 : |z.re - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
  calc _ ≤ |(1 : ℝ)| + |(z.re - θ) * interpSlope a₀ a₁ θ| := abs_add_le _ _
    _ ≤ 1 + 1 * |interpSlope a₀ a₁ θ| := by
        rw [abs_one, abs_mul]
        gcongr
    _ = _ := by ring

private lemma norm_powSign_interpExpo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    ‖powSign (interpExpo a₀ a₁ θ z) c‖ ≤
      Real.exp ((1 + |interpSlope a₀ a₁ θ|) * |Real.log ‖c‖|) :=
  (norm_powSign_le_exp _ _).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (abs_re_interpExpo_le hθ hz) (abs_nonneg _)))

private noncomputable def fiberInd {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (c : ℂ) : SimpleFunc γ ℂ :=
  (SimpleFunc.const γ (1 : ℂ)).restrict (u ⁻¹' {c})

private lemma fiberInd_apply {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (c : ℂ) (x : γ) :
    fiberInd u c x = if u x = c then 1 else 0 := by
  simp only [fiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), SimpleFunc.coe_const]
  by_cases h : u x = c <;> simp [h]

private lemma smul_fiberInd {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (a c : ℂ) :
    a • fiberInd u c = (SimpleFunc.const γ a).restrict (u ⁻¹' {c}) := by
  ext x
  simp [fiberInd_apply, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), Set.indicator]

private lemma map_apply_eq_sum_fiberInd {γ : Type*} [MeasurableSpace γ]
    (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) (x : γ) :
    u.map ψ x = ∑ c ∈ u.range, ψ c * fiberInd u c x := by
  rw [u.map_apply_eq_sum_restrict_const]
  simp_rw [← smul_fiberInd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma ofReal_re_interpExpo_mul_inv {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (interpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re * s⁻¹ =
      ENNReal.ofReal (1 - z.re) * s₀⁻¹ + ENNReal.ofReal z.re * s₁⁻¹ := by
  have h₀ : s₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hs₀
  have h₁ : s₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hs₁
  have hz1 : 0 ≤ 1 - z.re := sub_nonneg.mpr hz.2
  have hre := re_interpExpo_mul (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ z
  have hnn := re_interpExpo_nonneg (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz
  have h0 : (0 : ℝ) ≤ (s₀⁻¹).toReal := ENNReal.toReal_nonneg
  have h1 : (0 : ℝ) ≤ (s₁⁻¹).toReal := ENNReal.toReal_nonneg
  rw [TauCeti.inv_eq_ofReal_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs,
    ← ENNReal.ofReal_mul hnn, hre,
    ENNReal.ofReal_add (mul_nonneg hz1 h0) (mul_nonneg hz.1 h1),
    ENNReal.ofReal_mul hz1, ENNReal.ofReal_mul hz.1,
    ENNReal.ofReal_toReal h₀, ENNReal.ofReal_toReal h₁]

private lemma eLpNorm_map_powSign_le_one {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    (u : SimpleFunc γ ℂ) {s t : ℝ≥0∞} {w : ℂ}
    (hw : 0 ≤ w.re) (ht : t⁻¹ = ENNReal.ofReal w.re * s⁻¹) (hu : eLpNorm u s ρ ≤ 1) :
    eLpNorm (u.map (powSign w)) t ρ ≤ 1 :=
  (TauCeti.eLpNorm_le_eLpNorm_rpow hw (u.map _).aestronglyMeasurable ht
    (ae_of_all _ fun x ↦ norm_powSign_le w (u x))).trans (ENNReal.rpow_le_one hu hw)

private lemma eLpNorm_map_powSign_expo_le_one_re_zero {γ : Type*} [MeasurableSpace γ]
    {ρ : Measure γ} (u : SimpleFunc γ ℂ) {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 0) :
    eLpNorm (u.map (powSign (interpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₀ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSign_le_one u
    (re_interpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz') ?_ hu
  rw [ofReal_re_interpExpo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp

private lemma eLpNorm_map_powSign_expo_le_one_re_one {γ : Type*} [MeasurableSpace γ]
    {ρ : Measure γ} (u : SimpleFunc γ ℂ) {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 1) :
    eLpNorm (u.map (powSign (interpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₁ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSign_le_one u
    (re_interpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz') ?_ hu
  rw [ofReal_re_interpExpo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp

private lemma memLp_fiberInd {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    (u : SimpleFunc γ ℂ) {t : ℝ≥0∞} {w c : ℂ} (hc : c ≠ 0)
    (hu : MemLp (u.map (powSign w)) t ρ) : MemLp (fiberInd u c) t ρ := by
  have hne : powSign w c ≠ 0 := by
    have : (c / (‖c‖ : ℂ)) ≠ 0 :=
      div_ne_zero hc (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))
    simpa [powSign] using this
  refine hu.of_le_mul (fiberInd u c).aestronglyMeasurable (c := ‖powSign w c‖⁻¹)
    (ae_of_all _ fun x ↦ ?_)
  rw [fiberInd_apply, SimpleFunc.map_apply]
  split_ifs with h
  · rw [h, norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · simp only [norm_zero]
    positivity

private lemma simpleFunc_three_lines {k : ℕ} {ι : Type*} (P : Finset ι)
    (K : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ g : ι → EuclideanSpace ℝ (Fin k) → ℂ, (∀ i ∈ P, MemLp (g i) p₀ volume) →
      eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) p₀ volume ≤
        (M₀ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (g i) p₀ volume ^ 2) ^ (1 / 2 : ℝ))
    (h₁ : ∀ g : ι → EuclideanSpace ℝ (Fin k) → ℂ, (∀ i ∈ P, MemLp (g i) p₁ volume) →
      eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) p₁ volume ≤
        (M₁ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (g i) p₁ volume ^ 2) ^ (1 / 2 : ℝ))
    {s : ι → SimpleFunc (EuclideanSpace ℝ (Fin k)) ℂ}
    (hs_mem : ∀ i ∈ P, MemLp (s i) p volume)
    (hs_norm : (∑ i ∈ P, eLpNorm (s i) p volume ^ 2) ^ (1 / 2 : ℝ) ≤ 1)
    {h : SimpleFunc (EuclideanSpace ℝ (Fin k)) ℂ}
    (hh_norm : eLpNorm h p.conjExponent volume ≤ 1) :
    ‖∫ y, (∑ i ∈ P, convOp (K i) (s i) y) * h y‖ ≤
      (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
  have hp₀_ne : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₁_ne : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₀ hp₁ (Set.Ioo_subset_Icc_self hθ) hp
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_top : p ≠ ∞ := by
    rw [ne_eq, TauCeti.eq_top_iff_of_inv_eq hθ hp]
    exact fun h ↦ hp₀_top h.1
  have hconj₀ := ENNReal.HolderConjugate.conjExponent hp₀
  have hconj₁ := ENNReal.HolderConjugate.conjExponent hp₁
  have hconj := ENNReal.HolderConjugate.conjExponent hp1
  have hp' : p.conjExponent⁻¹ =
      ENNReal.ofReal (1 - θ) * p₀.conjExponent⁻¹ + ENNReal.ofReal θ * p₁.conjExponent⁻¹ :=
    TauCeti.inv_conjExponent_eq_of_inv_eq hp₀ hp₁ (Set.Ioo_subset_Icc_self hθ) hp
  have hp₀'_ne : p₀.conjExponent ≠ 0 := hconj₀.symm.ne_zero
  have hp₁'_ne : p₁.conjExponent ≠ 0 := hconj₁.symm.ne_zero
  -- Normalize each component `s i` with constant `L^p` norm `a i`.
  let a : ι → ℝ := fun i ↦ (eLpNorm (s i) p volume).toReal
  let u : ι → SimpleFunc (EuclideanSpace ℝ (Fin k)) ℂ := fun i ↦ (((a i)⁻¹ : ℝ) : ℂ) • s i
  have ha_ofReal : ∀ i ∈ P, ENNReal.ofReal (a i) = eLpNorm (s i) p volume := fun i hi ↦
    ENNReal.ofReal_toReal (hs_mem i hi).eLpNorm_lt_top.ne
  have hu_norm : ∀ i ∈ P, eLpNorm (u i) p volume ≤ 1 := fun i hi ↦ by
    rcases eq_or_ne (eLpNorm (s i) p volume) 0 with h0 | hne
    · have ha0 : a i = 0 := by simp [a, h0]
      simp [u, ha0]
    · have ha_pos : 0 < a i := ENNReal.toReal_pos hne (hs_mem i hi).eLpNorm_lt_top.ne
      rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), ENNReal.ofReal_inv_of_pos ha_pos,
        ha_ofReal i hi, ENNReal.inv_mul_cancel hne (hs_mem i hi).eLpNorm_lt_top.ne]
  -- Define analytic exponent families `Pexp` and `Qexp`.
  let Pexp : ℂ → ℂ := interpExpo (p₀⁻¹).toReal (p₁⁻¹).toReal θ
  let Qexp : ℂ → ℂ := interpExpo (p₀.conjExponent⁻¹).toReal (p₁.conjExponent⁻¹).toReal θ
  -- Show fibre indicators lie in `L^{p₀}` and `L^{p₀'}`, so pairwise products are integrable.
  have hfib_u : ∀ i ∈ P, ∀ c ∈ (u i).range, c ≠ 0 → MemLp (fiberInd (u i) c) p₀ volume := by
    intro i hi c _ hc
    refine memLp_fiberInd (u i) (w := Pexp 0) hc (memLp_iff.mpr ?_)
    exact (eLpNorm_map_powSign_expo_le_one_re_zero (u i) hp₀_ne hp₁_ne hθ hp
      (hu_norm i hi) (by simp)).trans_lt ENNReal.one_lt_top
  have hfib_h : ∀ d ∈ h.range, d ≠ 0 → MemLp (fiberInd h d) p₀.conjExponent volume := by
    intro d _ hd
    refine memLp_fiberInd h (w := Qexp 0) hd (memLp_iff.mpr ?_)
    exact (eLpNorm_map_powSign_expo_le_one_re_zero h hp₀'_ne hp₁'_ne hθ hp'
      hh_norm (by simp)).trans_lt ENNReal.one_lt_top
  have hint : ∀ i ∈ P, ∀ c ∈ (u i).range, c ≠ 0 → ∀ d ∈ h.range, d ≠ 0 →
      Integrable (fun y ↦ convOp (K i) (fiberInd (u i) c) y * fiberInd h d y) volume := by
    intro i hi c hc hc0 d hd hd0
    exact (memLp_convOp (K i) hp₀ (hfib_u i hi c hc hc0)).integrable_mul (hfib_h d hd hd0)
  -- Build the holomorphic function `Φ(z)`.
  let I : ι → ℂ → ℂ → ℂ := fun i c d ↦
    ∫ y, convOp (K i) (fiberInd (u i) c) y * fiberInd h d y
  let Φ : ℂ → ℂ := fun z ↦
    ∑ i ∈ P, ∑ c ∈ (u i).range, ∑ d ∈ h.range,
      ((a i : ℝ) : ℂ) * powSign (Pexp z) c * powSign (Qexp z) d * I i c d
  have hΦ : ∀ z, Φ z =
      ∫ y, (∑ i ∈ P, convOp (K i) ((((a i : ℝ) : ℂ) • (u i).map (powSign (Pexp z))) :
        EuclideanSpace ℝ (Fin k) → ℂ) y) * h.map (powSign (Qexp z)) y := fun z ↦ by
    have hconv_i : ∀ i ∈ P, ∀ y,
        convOp (K i) ((((a i : ℝ) : ℂ) • (u i).map (powSign (Pexp z))) :
          EuclideanSpace ℝ (Fin k) → ℂ) y =
        ∑ c ∈ (u i).range, ((a i : ℝ) : ℂ) * powSign (Pexp z) c *
          convOp (K i) (fiberInd (u i) c) y := fun i hi y ↦ by
      rw [convOp_smul]
      have hdecomp : ⇑((u i).map (powSign (Pexp z))) =
          fun t ↦ ∑ c ∈ (u i).range, powSign (Pexp z) c * fiberInd (u i) c t :=
        funext fun t ↦ map_apply_eq_sum_fiberInd (u i) _ t
      rw [hdecomp]
      have hmem_c : ∀ c ∈ (u i).range,
          MemLp (fun t ↦ powSign (Pexp z) c * fiberInd (u i) c t) p₀ volume := by
        intro c hc
        rcases eq_or_ne c 0 with rfl | hc0
        · simp [powSign_zero_right]
        · exact (hfib_u i hi c hc hc0).const_mul _
      rw [convOp_finset_sum (K i) hp₀ (u i).range hmem_c y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change ((a i : ℝ) : ℂ) * convOp (K i) (powSign (Pexp z) c • ⇑(fiberInd (u i) c)) y = _
      rw [convOp_smul]
      ring
    have hterm : ∀ i ∈ P, ∀ c ∈ (u i).range, ∀ d ∈ h.range,
        Integrable (fun y ↦ ((a i : ℝ) : ℂ) * powSign (Pexp z) c * powSign (Qexp z) d *
          (convOp (K i) (fiberInd (u i) c) y * fiberInd h d y)) volume := by
      intro i hi c hc d hd
      rcases eq_or_ne c 0 with rfl | hc0
      · simp [powSign_zero_right]
      rcases eq_or_ne d 0 with rfl | hd0
      · simp [powSign_zero_right]
      exact (hint i hi c hc hc0 d hd hd0).const_mul _
    have hpoint : ∀ y,
        (∑ i ∈ P, convOp (K i) ((((a i : ℝ) : ℂ) • (u i).map (powSign (Pexp z))) :
          EuclideanSpace ℝ (Fin k) → ℂ) y) * h.map (powSign (Qexp z)) y =
        ∑ i ∈ P, ∑ c ∈ (u i).range, ∑ d ∈ h.range,
          ((a i : ℝ) : ℂ) * powSign (Pexp z) c * powSign (Qexp z) d *
            (convOp (K i) (fiberInd (u i) c) y * fiberInd h d y) := fun y ↦ by
      rw [Finset.sum_congr rfl fun i hi ↦ hconv_i i hi y, map_apply_eq_sum_fiberInd h,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    simp_rw [hpoint]
    rw [integral_finsetSum P fun i hi ↦ integrable_finsetSum _ fun c hc ↦
      integrable_finsetSum _ fun d hd ↦ hterm i hi c hc d hd]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum _ fun c hc ↦ integrable_finsetSum _ fun d hd ↦ hterm i hi c hc d hd]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [integral_finsetSum _ fun d hd ↦ hterm i hi c hc d hd]
    exact Finset.sum_congr rfl fun d _ ↦ (integral_const_mul _ _).symm
  -- Holomorphicity and strip boundedness of `Φ`.
  have hdiff : Differentiable ℂ Φ := by
    simp only [Φ, Pexp, Qexp, interpExpo, powSign]
    fun_prop
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ i ∈ P, ∑ c ∈ (u i).range, ∑ d ∈ h.range,
      ‖((a i : ℝ) : ℂ)‖ *
        Real.exp ((1 + |interpSlope (p₀⁻¹).toReal (p₁⁻¹).toReal θ|) * |Real.log ‖c‖|) *
        Real.exp ((1 + |interpSlope (p₀.conjExponent⁻¹).toReal
          (p₁.conjExponent⁻¹).toReal θ|) * |Real.log ‖d‖|) * ‖I i c d‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun c _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)))
    rw [norm_mul, norm_mul, norm_mul]
    gcongr
    · exact norm_powSign_interpExpo_le hθ hz' c
    · exact norm_powSign_interpExpo_le hθ hz' d
  -- Boundary estimate on `Re z = 0`.
  have hb₀ : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ (M₀ : ℝ) := by
    intro z hz
    rw [hΦ]
    let gz : ι → EuclideanSpace ℝ (Fin k) → ℂ :=
      fun i ↦ ⇑(((a i : ℝ) : ℂ) • (u i).map (powSign (Pexp z)))
    have hgz_le : ∀ i ∈ P, eLpNorm (gz i) p₀ volume ≤ eLpNorm (s i) p volume := fun i hi ↦ by
      have hu_z := eLpNorm_map_powSign_expo_le_one_re_zero (u i) hp₀_ne hp₁_ne hθ hp
        (hu_norm i hi) hz
      dsimp only [gz]
      rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ha_ofReal i hi]
      exact (mul_le_mul_right hu_z _).trans_eq (mul_one _)
    have hgz_mem : ∀ i ∈ P, MemLp (gz i) p₀ volume := fun i hi ↦
      memLp_iff.mpr ((hgz_le i hi).trans_lt (hs_mem i hi).eLpNorm_lt_top)
    have hhz : eLpNorm (h.map (powSign (Qexp z))) p₀.conjExponent volume ≤ 1 :=
      eLpNorm_map_powSign_expo_le_one_re_zero h hp₀'_ne hp₁'_ne hθ hp' hh_norm hz
    have hle : ‖∫ y, (∑ i ∈ P, convOp (K i) (gz i) y) * h.map (powSign (Qexp z)) y‖ₑ ≤
        (M₀ : ℝ≥0∞) := by
      calc ‖∫ y, (∑ i ∈ P, convOp (K i) (gz i) y) * h.map (powSign (Qexp z)) y‖ₑ
          ≤ eLpNorm (fun y ↦ ∑ i ∈ P, convOp (K i) (gz i) y) p₀ volume *
              eLpNorm (h.map (powSign (Qexp z))) p₀.conjExponent volume :=
            TauCeti.enorm_integral_mul_le
        _ ≤ ((M₀ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (gz i) p₀ volume ^ 2) ^ (1 / 2 : ℝ)) * 1 := by
            gcongr
            exact h₀ gz hgz_mem
        _ ≤ (M₀ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (s i) p volume ^ 2) ^ (1 / 2 : ℝ) * 1 := by
            gcongr with i hi
            exact hgz_le i hi
        _ ≤ (M₀ : ℝ≥0∞) * 1 * 1 := by gcongr
        _ = (M₀ : ℝ≥0∞) := by simp
    exact_mod_cast eNorm_le_coe.mp hle
  -- Boundary estimate on `Re z = 1`.
  have hb₁ : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ (M₁ : ℝ) := by
    intro z hz
    rw [hΦ]
    let gz : ι → EuclideanSpace ℝ (Fin k) → ℂ :=
      fun i ↦ ⇑(((a i : ℝ) : ℂ) • (u i).map (powSign (Pexp z)))
    have hgz_le : ∀ i ∈ P, eLpNorm (gz i) p₁ volume ≤ eLpNorm (s i) p volume := fun i hi ↦ by
      have hu_z := eLpNorm_map_powSign_expo_le_one_re_one (u i) hp₀_ne hp₁_ne hθ hp
        (hu_norm i hi) hz
      dsimp only [gz]
      rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ha_ofReal i hi]
      exact (mul_le_mul_right hu_z _).trans_eq (mul_one _)
    have hgz_mem : ∀ i ∈ P, MemLp (gz i) p₁ volume := fun i hi ↦
      memLp_iff.mpr ((hgz_le i hi).trans_lt (hs_mem i hi).eLpNorm_lt_top)
    have hhz : eLpNorm (h.map (powSign (Qexp z))) p₁.conjExponent volume ≤ 1 :=
      eLpNorm_map_powSign_expo_le_one_re_one h hp₀'_ne hp₁'_ne hθ hp' hh_norm hz
    have hle : ‖∫ y, (∑ i ∈ P, convOp (K i) (gz i) y) * h.map (powSign (Qexp z)) y‖ₑ ≤
        (M₁ : ℝ≥0∞) := by
      calc ‖∫ y, (∑ i ∈ P, convOp (K i) (gz i) y) * h.map (powSign (Qexp z)) y‖ₑ
          ≤ eLpNorm (fun y ↦ ∑ i ∈ P, convOp (K i) (gz i) y) p₁ volume *
              eLpNorm (h.map (powSign (Qexp z))) p₁.conjExponent volume :=
            TauCeti.enorm_integral_mul_le
        _ ≤ ((M₁ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (gz i) p₁ volume ^ 2) ^ (1 / 2 : ℝ)) * 1 := by
            gcongr
            exact h₁ gz hgz_mem
        _ ≤ (M₁ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (s i) p volume ^ 2) ^ (1 / 2 : ℝ) * 1 := by
            gcongr with i hi
            exact hgz_le i hi
        _ ≤ (M₁ : ℝ≥0∞) * 1 * 1 := by gcongr
        _ = (M₁ : ℝ≥0∞) := by simp
    exact_mod_cast eNorm_le_coe.mp hle
  -- Apply Hadamard's three-lines theorem at `z = θ`.
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) zero_lt_one (by simp [Complex.HadamardThreeLines.verticalClosedStrip,
      hθ.1.le, hθ.2.le]) hdiff.diffContOnCl hbdd hb₀ hb₁
  have hval : Φ (θ : ℂ) = ∫ y, (∑ i ∈ P, convOp (K i) (s i) y) * h y := by
    rw [hΦ]
    have hmap_h : h.map (powSign (Qexp (θ : ℂ))) = h := by
      ext y
      simp only [SimpleFunc.map_apply, Qexp, interpExpo_self, powSign_one]
    rw [hmap_h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    refine congrArg (· * h y) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hmap_u : (u i).map (powSign (Pexp (θ : ℂ))) = u i := by
      ext t
      simp only [SimpleFunc.map_apply, Pexp, interpExpo_self, powSign_one]
    rw [hmap_u]
    rcases eq_or_ne (eLpNorm (s i) p volume) 0 with h0 | hne
    · have ha0 : a i = 0 := by simp [a, h0]
      have hs0 : (s i : EuclideanSpace ℝ (Fin k) → ℂ) =ᵐ[volume] 0 :=
        (eLpNorm_eq_zero_iff hp_ne).mp h0
      rw [convOp_eq_zero_of_ae_zero (K i) hs0 y]
      have hzero : (((a i : ℝ) : ℂ) • ⇑(u i)) = (0 : EuclideanSpace ℝ (Fin k) → ℂ) := by
        ext t; simp [ha0]
      rw [hzero, convOp_eq_zero_of_ae_zero (K i) Filter.EventuallyEq.rfl y]
    · have ha_ne : a i ≠ 0 := (ENNReal.toReal_pos hne (hs_mem i hi).eLpNorm_lt_top.ne).ne'
      have hEq : (((a i : ℝ) : ℂ) • ⇑(u i)) = ⇑(s i) := by
        ext t
        simp only [u, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ ha_ne, Complex.ofReal_one, one_mul]
      rw [hEq]
  rw [hval] at key
  simpa using key

private lemma eLpNorm_convSum_simple {k : ℕ} {ι : Type*} (P : Finset ι)
    (K : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ g : ι → EuclideanSpace ℝ (Fin k) → ℂ, (∀ i ∈ P, MemLp (g i) p₀ volume) →
      eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) p₀ volume ≤
        (M₀ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (g i) p₀ volume ^ 2) ^ (1 / 2 : ℝ))
    (h₁ : ∀ g : ι → EuclideanSpace ℝ (Fin k) → ℂ, (∀ i ∈ P, MemLp (g i) p₁ volume) →
      eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) p₁ volume ≤
        (M₁ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (g i) p₁ volume ^ 2) ^ (1 / 2 : ℝ))
    (s : ι → SimpleFunc (EuclideanSpace ℝ (Fin k)) ℂ)
    (hs_mem : ∀ i ∈ P, MemLp (s i) p volume) :
    eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (s i) x) p volume ≤
      ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
        (∑ i ∈ P, eLpNorm (s i) p volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₀ hp₁ (Set.Ioo_subset_Icc_self hθ) hp
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_top : p ≠ ∞ := by
    rw [ne_eq, TauCeti.eq_top_iff_of_inv_eq hθ hp]
    exact fun h ↦ hp₀_top h.1
  have hconj := ENNReal.HolderConjugate.conjExponent hp1
  have hsum_mem : MemLp (fun x ↦ ∑ i ∈ P, convOp (K i) (s i) x) p volume := by
    have hEq : (fun x ↦ ∑ i ∈ P, convOp (K i) (s i) x) = ∑ i ∈ P, convOp (K i) (s i) := by
      ext x; simp
    rw [hEq]
    exact memLp_iff.mpr <| (eLpNorm_sum_le hp1).trans_lt <|
      ENNReal.sum_lt_top.mpr fun i hi ↦ (memLp_convOp (K i) hp1 (hs_mem i hi)).eLpNorm_lt_top
  refine hsum_mem.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top
    (q' := p.conjExponent) hp_top fun h hh_mem ↦ ?_
  let A : ℝ≥0∞ := (∑ i ∈ P, eLpNorm (s i) p volume ^ 2) ^ (1 / 2 : ℝ)
  have hA_top : A ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    exact ENNReal.sum_ne_top.mpr fun i hi ↦
      ENNReal.pow_ne_top (hs_mem i hi).eLpNorm_lt_top.ne
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hsum0 : ∑ i ∈ P, eLpNorm (s i) p volume ^ 2 = 0 := by
      have := congrArg (· ^ (2 : ℝ)) hA0
      dsimp only [A] at this
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.zero_rpow_of_pos (by norm_num)] at this
      exact this
    have hall0 : ∀ i ∈ P, eLpNorm (s i) p volume = 0 := fun i hi ↦ by
      have hsq := (Finset.sum_eq_zero_iff.mp hsum0 i hi)
      simpa [sq] using hsq
    have hzero : ∀ y, ∑ i ∈ P, convOp (K i) (s i) y = 0 := fun y ↦
      Finset.sum_eq_zero fun i hi ↦
        convOp_eq_zero_of_ae_zero (K i) ((eLpNorm_eq_zero_iff hp_ne).mp (hall0 i hi)) y
    simp [hzero]
  rcases eq_or_ne (eLpNorm h p.conjExponent volume) 0 with hh0 | hh0
  · have hh_ae : (h : EuclideanSpace ℝ (Fin k) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff hconj.symm.ne_zero).mp hh0
    rw [integral_eq_zero_of_ae (hh_ae.mono fun y hy ↦ by simp [hy])]
    simp
  have hh_top : eLpNorm h p.conjExponent volume ≠ ∞ := hh_mem.eLpNorm_lt_top.ne
  let aR : ℝ := A.toReal
  let bR : ℝ := (eLpNorm h p.conjExponent volume).toReal
  have haR_pos : 0 < aR := ENNReal.toReal_pos hA0 hA_top
  have hbR_pos : 0 < bR := ENNReal.toReal_pos hh0 hh_top
  let s' : ι → SimpleFunc (EuclideanSpace ℝ (Fin k)) ℂ := fun i ↦ (((aR⁻¹ : ℝ) : ℂ) • s i)
  let h' : SimpleFunc (EuclideanSpace ℝ (Fin k)) ℂ := (((bR⁻¹ : ℝ) : ℂ) • h)
  have hs'_mem : ∀ i ∈ P, MemLp (s' i) p volume := fun i hi ↦ (hs_mem i hi).const_smul _
  have hs'_norm : (∑ i ∈ P, eLpNorm (s' i) p volume ^ 2) ^ (1 / 2 : ℝ) ≤ 1 := by
    have hterm : ∀ i ∈ P, eLpNorm (s' i) p volume ^ 2 =
        (ENNReal.ofReal aR⁻¹) ^ 2 * eLpNorm (s i) p volume ^ 2 := fun i _ ↦ by
      rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr haR_pos.le), mul_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_inv_of_pos haR_pos, ENNReal.ofReal_toReal hA_top,
      ENNReal.inv_mul_cancel hA0 hA_top]
  have hh'_norm : eLpNorm h' p.conjExponent volume ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hbR_pos.le), ENNReal.ofReal_inv_of_pos hbR_pos,
      ENNReal.ofReal_toReal hh_top, ENNReal.inv_mul_cancel hh0 hh_top]
  have hkey := simpleFunc_three_lines P K hp₀ hp₀_top hp₁ hθ hp h₀ h₁
    hs'_mem hs'_norm hh'_norm
  have hscale : ∫ y, (∑ i ∈ P, convOp (K i) (s' i) y) * h' y =
      ((aR⁻¹ * bR⁻¹ : ℝ) : ℂ) * ∫ y, (∑ i ∈ P, convOp (K i) (s i) y) * h y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hsum_s' : ∑ i ∈ P, convOp (K i) (s' i) y =
        ((aR⁻¹ : ℝ) : ℂ) * ∑ i ∈ P, convOp (K i) (s i) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [s']
      rw [FunLike.coe_smul, convOp_smul]
    dsimp only
    rw [hsum_s']
    simp only [h', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hkey
  have hle : ‖∫ y, (∑ i ∈ P, convOp (K i) (s i) y) * h y‖ ≤
      (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * aR * bR := by
    refine ((le_div_iff₀' (by positivity)).mpr hkey).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
    ring
  calc ‖∫ y, (∑ i ∈ P, convOp (K i) (s i) y) * h y‖ₑ
      = ENNReal.ofReal ‖∫ y, (∑ i ∈ P, convOp (K i) (s i) y) * h y‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * aR * bR) :=
          ENNReal.ofReal_le_ofReal hle
    _ = ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * A * eLpNorm h p.conjExponent volume := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal hA_top, ENNReal.ofReal_toReal hh_top]
          congr 2
          rw [← NNReal.coe_rpow, ← NNReal.coe_rpow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]

/-- **Vector-valued Riesz–Thorin interpolation for finite sums of Schwartz convolutions.**
If `f ↦ ∑ i ∈ P, K i ⋆ f i` satisfies `ℓ^2(P; L^{p₀}) → L^{p₀}` with norm `M₀` and
`ℓ^2(P; L^{p₁}) → L^{p₁}` with norm `M₁` on Schwartz families, then for `0 < θ < 1` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, it satisfies `ℓ^2(P; L^p) → L^p` with norm
`M₀ ^ (1 - θ) * M₁ ^ θ`. -/
theorem schwartzConvSum_interp {k : ℕ} {ι : Type*} (P : Finset ι)
    (K : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁) (hp₁_top : p₁ ≠ ∞)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      eLpNorm (fun x ↦ ∑ i ∈ P, ((K i : EuclideanSpace ℝ (Fin k) → ℂ)
        ⋆[ContinuousLinearMap.lsmul ℂ ℂ] f i) x) p₀ volume ≤
        (M₀ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (f i) p₀ volume ^ 2) ^ (1 / 2 : ℝ))
    (h₁ : ∀ f : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      eLpNorm (fun x ↦ ∑ i ∈ P, ((K i : EuclideanSpace ℝ (Fin k) → ℂ)
        ⋆[ContinuousLinearMap.lsmul ℂ ℂ] f i) x) p₁ volume ≤
        (M₁ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (f i) p₁ volume ^ 2) ^ (1 / 2 : ℝ))
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    eLpNorm (fun x ↦ ∑ i ∈ P, ((K i : EuclideanSpace ℝ (Fin k) → ℂ)
      ⋆[ContinuousLinearMap.lsmul ℂ ℂ] f i) x) p volume ≤
      ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) *
        (∑ i ∈ P, eLpNorm (f i) p volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₀ hp₁ (Set.Ioo_subset_Icc_self hθ) hp
  have hp_top : p ≠ ∞ := by
    rw [ne_eq, TauCeti.eq_top_iff_of_inv_eq hθ hp]
    exact fun h ↦ hp₀_top h.1
  have h₀' : ∀ g : ι → EuclideanSpace ℝ (Fin k) → ℂ, (∀ i ∈ P, MemLp (g i) p₀ volume) →
      eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) p₀ volume ≤
        (M₀ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (g i) p₀ volume ^ 2) ^ (1 / 2 : ℝ) :=
    fun g hg ↦ eLpNorm_convSum_le_of_schwartz P K hp₀ hp₀_top h₀ (g := g) hg
  have h₁' : ∀ g : ι → EuclideanSpace ℝ (Fin k) → ℂ, (∀ i ∈ P, MemLp (g i) p₁ volume) →
      eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (g i) x) p₁ volume ≤
        (M₁ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (g i) p₁ volume ^ 2) ^ (1 / 2 : ℝ) :=
    fun g hg ↦ eLpNorm_convSum_le_of_schwartz P K hp₁ hp₁_top h₁ (g := g) hg
  let Mθ : ℝ≥0 := M₀ ^ (1 - θ) * M₁ ^ θ
  change eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (f i) x) p volume ≤
    (Mθ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (f i) p volume ^ 2) ^ (1 / 2 : ℝ)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let C_K : ℝ≥0∞ := ∑ i ∈ P, eLpNorm (K i) 1 volume
  have hCK_ne_top : C_K ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (K i).memLp 1 volume |>.eLpNorm_lt_top.ne
  let B : ℝ := 1 + C_K.toReal + (Mθ : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ)
  have hB_pos : 0 < B := by
    have : 0 ≤ C_K.toReal := ENNReal.toReal_nonneg
    have : 0 ≤ (Mθ : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) := by positivity
    linarith
  let η : ℝ := (ε : ℝ) / B
  have hη_pos : 0 < η := div_pos (NNReal.coe_pos.mpr hε) hB_pos
  have hη_ne : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hex : ∀ i, ∃ s : SimpleFunc (EuclideanSpace ℝ (Fin k)) ℂ,
      eLpNorm (⇑(f i) - ⇑s) p volume < ENNReal.ofReal η ∧ MemLp s p volume := fun i ↦
    ((f i).memLp p volume).exists_simpleFunc_eLpNorm_sub_lt hp_top hη_ne
  choose s hs_dist hs_mem using hex
  have hsplit : (fun x ↦ ∑ i ∈ P, convOp (K i) (f i) x) =
      (fun x ↦ ∑ i ∈ P, convOp (K i) (s i) x) +
        ∑ i ∈ P, convOp (K i) (⇑(f i) - ⇑(s i)) := by
    ext x
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [convOp_sub (K i) hp1 ((f i).memLp p volume) (hs_mem i) x, add_sub_cancel]
  have htri : eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (f i) x) p volume ≤
      eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (s i) x) p volume +
        ∑ i ∈ P, eLpNorm (convOp (K i) (⇑(f i) - ⇑(s i))) p volume := by
    rw [hsplit]
    exact (eLpNorm_add_le hp1).trans (add_le_add_right (eLpNorm_sum_le hp1) _)
  have herr_sum : ∑ i ∈ P, eLpNorm (convOp (K i) (⇑(f i) - ⇑(s i))) p volume ≤
      C_K * ENNReal.ofReal η := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (eLpNorm_convOp_le (K i) hp1
      (((f i).memLp p volume).sub (hs_mem i)).aestronglyMeasurable).trans
      (mul_le_mul_right (hs_dist i).le _)
  have hs_le : ∀ i ∈ P, eLpNorm (s i) p volume ≤ eLpNorm (f i) p volume + ENNReal.ofReal η := by
    intro i _
    have hEq : (s i : EuclideanSpace ℝ (Fin k) → ℂ) = ⇑(f i) - (⇑(f i) - ⇑(s i)) := by
      ext x; simp
    rw [hEq]
    exact (eLpNorm_sub_le hp1).trans (add_le_add_right (hs_dist i).le _)
  have hl2_le : (∑ i ∈ P, eLpNorm (s i) p volume ^ 2) ^ (1 / 2 : ℝ) ≤
      (∑ i ∈ P, eLpNorm (f i) p volume ^ 2) ^ (1 / 2 : ℝ) +
        (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal η := by
    have h1 : (∑ i ∈ P, eLpNorm (s i) p volume ^ 2) ^ (1 / 2 : ℝ) ≤
        (∑ i ∈ P, (eLpNorm (f i) p volume + ENNReal.ofReal η) ^ 2) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (bot_le) (hs_le i hi) 2)
        (by norm_num)
    refine h1.trans ((rpow_half_sum_sq_add_le P _ _).trans ?_)
    gcongr
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one]
  have hB_bound : ((Mθ : ℝ≥0∞) * (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) + C_K) * ENNReal.ofReal η ≤
      (ε : ℝ≥0∞) := by
    have hcoef : (Mθ : ℝ≥0∞) * (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) + C_K ≤ ENNReal.ofReal B := by
      have hcard_eq : (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal ((P.card : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num)]
      rw [hcard_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hCK_ne_top,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg Mθ),
        ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [B]; linarith)
    calc ((Mθ : ℝ≥0∞) * (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) + C_K) * ENNReal.ofReal η
        ≤ ENNReal.ofReal B * ENNReal.ofReal η := mul_le_mul_left hcoef _
      _ = ENNReal.ofReal (B * η) := (ENNReal.ofReal_mul hB_pos.le).symm
      _ = ENNReal.ofReal (ε : ℝ) := by
            dsimp only [η]
            rw [mul_div_cancel₀ _ hB_pos.ne']
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hsimple := eLpNorm_convSum_simple P K hp₀ hp₀_top hp₁ hθ hp h₀' h₁'
    s (fun i _ ↦ hs_mem i)
  calc eLpNorm (fun x ↦ ∑ i ∈ P, convOp (K i) (f i) x) p volume
      ≤ (Mθ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (s i) p volume ^ 2) ^ (1 / 2 : ℝ) +
          C_K * ENNReal.ofReal η := htri.trans (add_le_add hsimple herr_sum)
    _ ≤ (Mθ : ℝ≥0∞) * ((∑ i ∈ P, eLpNorm (f i) p volume ^ 2) ^ (1 / 2 : ℝ) +
          (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal η) + C_K * ENNReal.ofReal η := by gcongr
    _ = (Mθ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (f i) p volume ^ 2) ^ (1 / 2 : ℝ) +
          ((Mθ : ℝ≥0∞) * (P.card : ℝ≥0∞) ^ (1 / 2 : ℝ) + C_K) * ENNReal.ofReal η := by ring
    _ ≤ (Mθ : ℝ≥0∞) * (∑ i ∈ P, eLpNorm (f i) p volume ^ 2) ^ (1 / 2 : ℝ) + (ε : ℝ≥0∞) := by
          gcongr

end ThreeLinesInterp

section MomentTubeInterpolation

/-- **Moment-curve decoupling interpolation**: if `momentTube k 2 δ I` (`I ∈ P`) satisfies
`ℓ^2 L^{p₀}` decoupling with constant `D₀ ≥ 0` and `ℓ^2 L^{p₁}` decoupling with constant `D₁ ≥ 0`
(`1 ≤ p₀ ≤ p ≤ p₁`), then `momentTube k 1 δ I` satisfies `ℓ^2 L^p` decoupling with constant
`max D₀ D₁ * ‖schwartzUnitKernel k‖₁`. -/
theorem momentTube_decoupling_interp {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (P : Finset (Set ℝ))
    {p₀ p p₁ : ℝ} (hp₀ : 1 ≤ p₀) (hp₀p : p₀ ≤ p) (hpp₁ : p ≤ p₁)
    {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hdec₀ : ∀ g : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      (∀ I ∈ P, tsupport (𝓕 (g I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k 2 δ I) →
      eLpNorm (∑ I ∈ P, g I) (ENNReal.ofReal p₀) volume ≤
        ENNReal.ofReal D₀ *
          (∑ I ∈ P, eLpNorm (g I) (ENNReal.ofReal p₀) volume ^ 2) ^ (1 / 2 : ℝ))
    (hdec₁ : ∀ g : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      (∀ I ∈ P, tsupport (𝓕 (g I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k 2 δ I) →
      eLpNorm (∑ I ∈ P, g I) (ENNReal.ofReal p₁) volume ≤
        ENNReal.ofReal D₁ *
          (∑ I ∈ P, eLpNorm (g I) (ENNReal.ofReal p₁) volume ^ 2) ^ (1 / 2 : ℝ))
    (f : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hf : ∀ I ∈ P, tsupport (𝓕 (f I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k 1 δ I) :
    eLpNorm (∑ I ∈ P, f I) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (max D₀ D₁) * eLpNorm (schwartzUnitKernel k) 1 volume *
        (∑ I ∈ P, eLpNorm (f I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  let K : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun I ↦ momentTubeKernel k hδ I
  let C_K : ℝ≥0 := (eLpNorm (schwartzUnitKernel k) 1 volume).toNNReal
  have hCK_coe : (C_K : ℝ≥0∞) = eLpNorm (schwartzUnitKernel k) 1 volume :=
    ENNReal.coe_toNNReal ((schwartzUnitKernel k).memLp 1 volume).eLpNorm_lt_top.ne
  have hreprod : (∑ I ∈ P, (f I : EuclideanSpace ℝ (Fin k) → ℂ)) =
      fun x ↦ ∑ I ∈ P, ((K I : EuclideanSpace ℝ (Fin k) → ℂ)
        ⋆[ContinuousLinearMap.lsmul ℂ ℂ] f I) x := by
    ext x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [← SchwartzMap.convolution_apply,
      momentTubeKernel_convolution_eq_self hδ I (f I) (hf I hI)]
  have hconv_bound : ∀ {r : ℝ} (hr : 1 ≤ r) {D : ℝ} (hD : 0 ≤ D),
      (∀ g : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        (∀ I ∈ P, tsupport (𝓕 (g I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k 2 δ I) →
        eLpNorm (∑ I ∈ P, g I) (ENNReal.ofReal r) volume ≤
          ENNReal.ofReal D *
            (∑ I ∈ P, eLpNorm (g I) (ENNReal.ofReal r) volume ^ 2) ^ (1 / 2 : ℝ)) →
      ∀ g : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        eLpNorm (fun x ↦ ∑ I ∈ P, ((K I : EuclideanSpace ℝ (Fin k) → ℂ)
          ⋆[ContinuousLinearMap.lsmul ℂ ℂ] g I) x) (ENNReal.ofReal r) volume ≤
          ((D.toNNReal * C_K : ℝ≥0) : ℝ≥0∞) *
            (∑ I ∈ P, eLpNorm (g I) (ENNReal.ofReal r) volume ^ 2) ^ (1 / 2 : ℝ) := by
    intro r hr D hD hdec g
    let gK : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
      fun I ↦ SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (K I) (g I)
    have hEq : (fun x ↦ ∑ I ∈ P, ((K I : EuclideanSpace ℝ (Fin k) → ℂ)
        ⋆[ContinuousLinearMap.lsmul ℂ ℂ] g I) x) = ∑ I ∈ P, (gK I : _ → ℂ) := by
      ext x
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      exact (SchwartzMap.convolution_apply (ContinuousLinearMap.lsmul ℂ ℂ) (K I) (g I) x).symm
    have hsupp : ∀ I ∈ P, tsupport (𝓕 (gK I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
        momentTube k 2 δ I := fun I _ ↦
      tsupport_fourier_momentTubeKernel_convolution_subset hδ I (g I)
    have hnorm : ∀ I ∈ P, eLpNorm (gK I) (ENNReal.ofReal r) volume ≤
        (C_K : ℝ≥0∞) * eLpNorm (g I) (ENNReal.ofReal r) volume := fun I _ ↦ by
      have hconv_coe : (gK I : EuclideanSpace ℝ (Fin k) → ℂ) =
          (K I : EuclideanSpace ℝ (Fin k) → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ] g I :=
        funext (SchwartzMap.convolution_apply (ContinuousLinearMap.lsmul ℂ ℂ) (K I) (g I))
      rw [hconv_coe, hCK_coe]
      exact eLpNorm_momentTubeKernel_convolution_le hδ I (g I).continuous.aestronglyMeasurable
        (ENNReal.one_le_ofReal.mpr hr)
    rw [hEq]
    refine (hdec gK hsupp).trans ?_
    have hsum_le : (∑ I ∈ P, eLpNorm (gK I) (ENNReal.ofReal r) volume ^ 2) ^ (1 / 2 : ℝ) ≤
        (C_K : ℝ≥0∞) * (∑ I ∈ P, eLpNorm (g I) (ENNReal.ofReal r) volume ^ 2) ^ (1 / 2 : ℝ) := by
      have hsq : ∑ I ∈ P, eLpNorm (gK I) (ENNReal.ofReal r) volume ^ 2 ≤
          (C_K : ℝ≥0∞) ^ 2 * ∑ I ∈ P, eLpNorm (g I) (ENNReal.ofReal r) volume ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun I hI ↦ ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (bot_le) (hnorm I hI) 2
      refine (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    have hD_eq : ENNReal.ofReal D = (D.toNNReal : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal D hD]
    rw [hD_eq, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right hsum_le _
  have hM₀_le : (D₀.toNNReal : ℝ≥0∞) ≤ ENNReal.ofReal (max D₀ D₁) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal D₀ hD₀]
    exact ENNReal.ofReal_le_ofReal (le_max_left D₀ D₁)
  have hM₁_le : (D₁.toNNReal : ℝ≥0∞) ≤ ENNReal.ofReal (max D₀ D₁) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal D₁ hD₁]
    exact ENNReal.ofReal_le_ofReal (le_max_right D₀ D₁)
  rcases eq_or_lt_of_le hp₀p with rfl | hlt₀
  · rw [hreprod]
    refine (hconv_bound hp₀ hD₀ hdec₀ f).trans ?_
    rw [ENNReal.coe_mul, hCK_coe]
    gcongr
  rcases eq_or_lt_of_le hpp₁ with rfl | hlt₁
  · rw [hreprod]
    refine (hconv_bound (hp₀.trans hlt₀.le) hD₁ hdec₁ f).trans ?_
    rw [ENNReal.coe_mul, hCK_coe]
    gcongr
  have hIoo : ENNReal.ofReal p ∈ Set.Ioo (ENNReal.ofReal p₀) (ENNReal.ofReal p₁) :=
    ⟨(ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt₀,
     (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt₁⟩
  have hp₀_ne : ENNReal.ofReal p₀ ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨θ, hθ, hinv⟩ := TauCeti.exists_inv_eq_of_mem_Ioo hp₀_ne hIoo
  have h0_op := hconv_bound hp₀ hD₀ hdec₀
  have h1_op := hconv_bound (hp₀.trans (hlt₀.le.trans hlt₁.le)) hD₁ hdec₁
  have hinterp := schwartzConvSum_interp P K
    (ENNReal.one_le_ofReal.mpr hp₀) ENNReal.ofReal_ne_top
    (ENNReal.one_le_ofReal.mpr (hp₀.trans (hlt₀.le.trans hlt₁.le))) ENNReal.ofReal_ne_top
    hθ hinv h0_op h1_op f
  rw [hreprod]
  refine hinterp.trans ?_
  have hconst : (((D₀.toNNReal * C_K) ^ (1 - θ) * (D₁.toNNReal * C_K) ^ θ : ℝ≥0) : ℝ≥0∞) ≤
      ENNReal.ofReal (max D₀ D₁) * eLpNorm (schwartzUnitKernel k) 1 volume := by
    rw [← hCK_coe, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
      NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal D₀ hD₀, Real.coe_toNNReal D₁ hD₁,
      Real.mul_rpow hD₀ (NNReal.coe_nonneg C_K), Real.mul_rpow hD₁ (NNReal.coe_nonneg C_K)]
    have hCK_pow : (C_K : ℝ) ^ (1 - θ) * (C_K : ℝ) ^ θ = (C_K : ℝ) := by
      rcases eq_or_lt_of_le (NNReal.coe_nonneg C_K) with h0 | hpos
      · rw [← h0, Real.zero_rpow (sub_pos.mpr hθ.2).ne', Real.zero_rpow hθ.1.ne', zero_mul]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    have hD_max : D₀ ^ (1 - θ) * D₁ ^ θ ≤ max D₀ D₁ := by
      have h1 : D₀ ^ (1 - θ) ≤ (max D₀ D₁) ^ (1 - θ) :=
        Real.rpow_le_rpow hD₀ (le_max_left D₀ D₁) (sub_nonneg.mpr hθ.2.le)
      have h2 : D₁ ^ θ ≤ (max D₀ D₁) ^ θ :=
        Real.rpow_le_rpow hD₁ (le_max_right D₀ D₁) hθ.1.le
      refine (mul_le_mul h1 h2 (Real.rpow_nonneg hD₁ _)
        (Real.rpow_nonneg (hD₀.trans (le_max_left _ _)) _)).trans_eq ?_
      rcases eq_or_lt_of_le (hD₀.trans (le_max_left D₀ D₁)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (sub_pos.mpr hθ.2).ne', Real.zero_rpow hθ.1.ne', zero_mul]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    have hrearr : D₀ ^ (1 - θ) * (C_K : ℝ) ^ (1 - θ) * (D₁ ^ θ * (C_K : ℝ) ^ θ) =
        (D₀ ^ (1 - θ) * D₁ ^ θ) * ((C_K : ℝ) ^ (1 - θ) * (C_K : ℝ) ^ θ) := by ring
    rw [hrearr, hCK_pow, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (hD₀.trans (le_max_left D₀ D₁))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD_max (NNReal.coe_nonneg C_K))
  gcongr

end MomentTubeInterpolation

end MeasureTheory
