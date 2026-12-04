/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SemmesLength

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Pullback Green's Theorem and Outer Boundary Limit for Beltrami Solutions

This module provides the contour-integration primitives required for the mollified pullback Stokes
identity in Semmes's Beltrami–Cauchy jump representation theorem:

1. **`semmesRectBoundaryIntegral`**: counterclockwise rectangular boundary integral with standard
   Cauchy–Goursat vanishing, norm bound, additivity, annulus invariance, and exact value
   `2 * Real.pi * I` for `w ↦ w⁻¹`.
2. **`rectPullbackIntegral`**: rectangular pullback integral of a holomorphic 1-form `G(w) dw`
   along a `C²` map `u : ℂ → ℂ`, proving:
   - `rectPullbackIntegral_eq_zero_of_contDiff` (via Clairaut symmetry `IsSymmSndFDerivAt`,
     FTC, and Fubini);
   - `rectPullbackIntegral_sub` (linearity in `G`);
   - `rectPullbackIntegral_eq_of_annulus` (annulus invariance for four sub-rectangles);
   - `rectPullbackIntegral_eq_rectBoundaryIntegral_of_differentiableOn` (identification with
     `semmesRectBoundaryIntegral (fun z ↦ G (u z) * deriv u z)` when `u` is holomorphic on the
     boundary).
3. **Outer boundary limit as `B → ∞`**: for a compact Beltrami solution `ρ` satisfying Gehring's
   reverse Hölder inequality, `F₁` holomorphic on `Eᶜ` vanishing at `∞`, and `w₀ ∈ Eᶜ`,
   `semmesRectBoundaryIntegral (fun z ↦ dslope F₁ w₀ (ρ z) * deriv ρ z) (-B) B (-B) B` converges
   to `-(F₁ w₀ * (2 * Real.pi * I))` as `B → ∞`.
-/

@[expose] public section

open MeasureTheory Measure Filter Topology Set Metric
open scoped ENNReal NNReal ComplexOrder

namespace Complex

open PaperLib.Complex

section RectBoundaryIntegral

/-- Counterclockwise rectangular boundary integral of `f : ℂ → ℂ` around `[a₁, a₂] × [b₁, b₂]`. -/
noncomputable def semmesRectBoundaryIntegral (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) : ℂ :=
  (∫ x : ℝ in a₁..a₂, f ((x : ℂ) + (b₁ : ℂ) * I)) -
    (∫ x : ℝ in a₁..a₂, f ((x : ℂ) + (b₂ : ℂ) * I)) +
    I * (∫ y : ℝ in b₁..b₂, f ((a₂ : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in b₁..b₂, f ((a₁ : ℂ) + (y : ℂ) * I))

theorem semmesRectBoundaryIntegral_def (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) :
    semmesRectBoundaryIntegral f a₁ a₂ b₁ b₂ =
      (∫ x : ℝ in a₁..a₂, f ((x : ℂ) + (b₁ : ℂ) * I)) -
        (∫ x : ℝ in a₁..a₂, f ((x : ℂ) + (b₂ : ℂ) * I)) +
        I * (∫ y : ℝ in b₁..b₂, f ((a₂ : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in b₁..b₂, f ((a₁ : ℂ) + (y : ℂ) * I)) := rfl

private lemma norm_rect_comb_le (x y z w : ℂ) :
    ‖x - y + I * z - I * w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
  calc ‖x - y + I * z - I * w‖ ≤ ‖x - y + I * z‖ + ‖I * w‖ := norm_sub_le _ _
    _ ≤ (‖x - y‖ + ‖I * z‖) + ‖I * w‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
        simp only [norm_mul, Complex.norm_I, one_mul]; linarith [norm_sub_le x y]

/-- Cauchy–Goursat vanishing of `semmesRectBoundaryIntegral` for a holomorphic function on a
closed rectangle. -/
theorem semmesRectBoundaryIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hf : DifferentiableOn ℂ f (Set.Icc a₁ a₂ ×ℂ Set.Icc b₁ b₂)) :
    semmesRectBoundaryIntegral f a₁ a₂ b₁ b₂ = 0 := by
  simpa only [semmesRectBoundaryIntegral, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((a₁ : ℂ) + (b₁ : ℂ) * I)
      ((a₂ : ℂ) + (b₂ : ℂ) * I) (by simpa [Set.uIcc_of_le ha, Set.uIcc_of_le hb] using hf)

/-- `ML`-type norm estimate for `semmesRectBoundaryIntegral`. -/
theorem semmesRectBoundaryIntegral_norm_le {f : ℂ → ℂ} {a₁ a₂ b₁ b₂ Ch Cv : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (h1 : ∀ x ∈ Set.uIoc a₁ a₂, ‖f ((x : ℂ) + (b₁ : ℂ) * I)‖ ≤ Ch)
    (h2 : ∀ x ∈ Set.uIoc a₁ a₂, ‖f ((x : ℂ) + (b₂ : ℂ) * I)‖ ≤ Ch)
    (h3 : ∀ y ∈ Set.uIoc b₁ b₂, ‖f ((a₂ : ℂ) + (y : ℂ) * I)‖ ≤ Cv)
    (h4 : ∀ y ∈ Set.uIoc b₁ b₂, ‖f ((a₁ : ℂ) + (y : ℂ) * I)‖ ≤ Cv) :
    ‖semmesRectBoundaryIntegral f a₁ a₂ b₁ b₂‖ ≤ 2 * (a₂ - a₁) * Ch + 2 * (b₂ - b₁) * Cv := by
  unfold semmesRectBoundaryIntegral
  have hab := abs_of_nonneg (sub_nonneg.mpr ha)
  have hcd := abs_of_nonneg (sub_nonneg.mpr hb)
  linarith [norm_rect_comb_le (∫ x in a₁..a₂, f ((x : ℂ) + (b₁ : ℂ) * I))
      (∫ x in a₁..a₂, f ((x : ℂ) + (b₂ : ℂ) * I))
      (∫ y in b₁..b₂, f ((a₂ : ℂ) + (y : ℂ) * I))
      (∫ y in b₁..b₂, f ((a₁ : ℂ) + (y : ℂ) * I)),
    hab ▸ intervalIntegral.norm_integral_le_of_norm_le_const h1,
    hab ▸ intervalIntegral.norm_integral_le_of_norm_le_const h2,
    hcd ▸ intervalIntegral.norm_integral_le_of_norm_le_const h3,
    hcd ▸ intervalIntegral.norm_integral_le_of_norm_le_const h4]

/-- Constant multiplication pulls out of `semmesRectBoundaryIntegral`. -/
theorem semmesRectBoundaryIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) :
    semmesRectBoundaryIntegral (fun z ↦ c * f z) a₁ a₂ b₁ b₂ =
      c * semmesRectBoundaryIntegral f a₁ a₂ b₁ b₂ := by
  unfold semmesRectBoundaryIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- Additivity of `semmesRectBoundaryIntegral` for continuous functions on a boundary set `S`. -/
theorem semmesRectBoundaryIntegral_congr_add {f g h : ℂ → ℂ} {S : Set ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hbh : ∀ s ∈ ({b₁, b₂} : Set ℝ), ∀ x ∈ Set.Icc a₁ a₂, (x : ℂ) + (s : ℂ) * I ∈ S)
    (hbv : ∀ s ∈ ({a₁, a₂} : Set ℝ), ∀ y ∈ Set.Icc b₁ b₂, (s : ℂ) + (y : ℂ) * I ∈ S)
    (heq : ∀ w ∈ S, h w = f w + g w) :
    semmesRectBoundaryIntegral h a₁ a₂ b₁ b₂ =
      semmesRectBoundaryIntegral f a₁ a₂ b₁ b₂ + semmesRectBoundaryIntegral g a₁ a₂ b₁ b₂ := by
  have hch : ∀ s ∈ ({b₁, b₂} : Set ℝ), (∫ x in a₁..a₂, h ((x : ℂ) + (s : ℂ) * I)) =
      (∫ x in a₁..a₂, f ((x : ℂ) + (s : ℂ) * I)) +
        ∫ x in a₁..a₂, g ((x : ℂ) + (s : ℂ) * I) := fun s hs ↦ by
    have hi : ∀ {F : ℂ → ℂ}, ContinuousOn F S →
        IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (s : ℂ) * I)) volume a₁ a₂ := fun hF ↦
      (hF.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        (hbh s hs)).intervalIntegrable_of_Icc ha
    rw [← intervalIntegral.integral_add (hi hf) (hi hg)]
    exact intervalIntegral.integral_congr fun x hx ↦ heq _ (hbh s hs x (Set.uIcc_of_le ha ▸ hx))
  have hcv : ∀ s ∈ ({a₁, a₂} : Set ℝ), (∫ y in b₁..b₂, h ((s : ℂ) + (y : ℂ) * I)) =
      (∫ y in b₁..b₂, f ((s : ℂ) + (y : ℂ) * I)) +
        ∫ y in b₁..b₂, g ((s : ℂ) + (y : ℂ) * I) := fun s hs ↦ by
    have hi : ∀ {F : ℂ → ℂ}, ContinuousOn F S →
        IntervalIntegrable (fun y : ℝ ↦ F ((s : ℂ) + (y : ℂ) * I)) volume b₁ b₂ := fun hF ↦
      (hF.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (hbv s hs)).intervalIntegrable_of_Icc hb
    rw [← intervalIntegral.integral_add (hi hf) (hi hg)]
    exact intervalIntegral.integral_congr fun y hy ↦ heq _ (hbv s hs y (Set.uIcc_of_le hb ▸ hy))
  unfold semmesRectBoundaryIntegral
  rw [hch b₁ (Or.inl rfl), hch b₂ (Or.inr rfl), hcv a₂ (Or.inr rfl), hcv a₁ (Or.inl rfl)]
  ring

private lemma split3_intervalIntegral {φ : ℝ → ℂ} {a b c d : ℝ}
    (h1 : IntervalIntegrable φ volume a b) (h2 : IntervalIntegrable φ volume b c)
    (h3 : IntervalIntegrable φ volume c d) :
    (∫ t in a..d, φ t) = (∫ t in a..b, φ t) + (∫ t in b..c, φ t) + ∫ t in c..d, φ t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Annulus invariance of `semmesRectBoundaryIntegral` for a holomorphic function on four
sub-rectangles forming `[-B, B]² \ (-A, A) × (-ε, ε)`. -/
theorem semmesRectBoundaryIntegral_eq_of_differentiableOn_annulus {f : ℂ → ℂ}
    {A ε B : ℝ} (hA : 0 < A) (hε : 0 < ε) (hAB : A < B) (hεB : ε < B)
    (hbot : DifferentiableOn ℂ f (Set.Icc (-B) B ×ℂ Set.Icc (-B) (-ε)))
    (htop : DifferentiableOn ℂ f (Set.Icc (-B) B ×ℂ Set.Icc ε B))
    (hleft : DifferentiableOn ℂ f (Set.Icc (-B) (-A) ×ℂ Set.Icc (-ε) ε))
    (hright : DifferentiableOn ℂ f (Set.Icc A B ×ℂ Set.Icc (-ε) ε)) :
    semmesRectBoundaryIntegral f (-B) B (-B) B =
      semmesRectBoundaryIntegral f (-A) A (-ε) ε := by
  have hsh : ∀ {c₁ c₂ s : ℝ}, s ∈ Set.Icc c₁ c₂ →
      ContinuousOn f (Set.Icc (-B) B ×ℂ Set.Icc c₁ c₂) →
      (∫ x in -B..B, f ((x : ℂ) + (s : ℂ) * I)) =
        (∫ x in -B..-A, f ((x : ℂ) + (s : ℂ) * I)) +
          (∫ x in -A..A, f ((x : ℂ) + (s : ℂ) * I)) +
          ∫ x in A..B, f ((x : ℂ) + (s : ℂ) * I) := fun {_ _ s} hs hc ↦ by
    have hcx : ContinuousOn (fun x : ℝ ↦ f ((x : ℂ) + (s : ℂ) * I)) (Set.Icc (-B) B) :=
      hc.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun _ hx ↦ ⟨by simpa using hx, by simpa using hs⟩
    exact split3_intervalIntegral
      ((hcx.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hcx.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
        (by linarith))
      ((hcx.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))
  have hv : ∀ {a₁ a₂ b₁ b₂ x : ℝ}, b₁ ≤ b₂ → x ∈ Set.Icc a₁ a₂ →
      ContinuousOn f (Set.Icc a₁ a₂ ×ℂ Set.Icc b₁ b₂) →
      IntervalIntegrable (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) volume b₁ b₂ := fun hb hx hc ↦
    (hc.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun _ hy ↦ ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable_of_Icc hb
  have hs1 := hsh ⟨by linarith, le_rfl⟩ hbot.continuousOn
  have hs2 := hsh ⟨le_rfl, by linarith⟩ htop.continuousOn
  have hs3 := split3_intervalIntegral (hv (by linarith) ⟨by linarith, le_rfl⟩ hbot.continuousOn)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ hright.continuousOn)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ htop.continuousOn)
  have hs4 := split3_intervalIntegral (hv (by linarith) ⟨le_rfl, by linarith⟩ hbot.continuousOn)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ hleft.continuousOn)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ htop.continuousOn)
  refine sub_eq_zero.mp (Eq.trans
    (by simp only [semmesRectBoundaryIntegral]; rw [hs1, hs2, hs3, hs4]; ring)
    (show semmesRectBoundaryIntegral f (-B) B (-B) (-ε) +
        semmesRectBoundaryIntegral f (-B) B ε B +
        semmesRectBoundaryIntegral f (-B) (-A) (-ε) ε +
        semmesRectBoundaryIntegral f A B (-ε) ε = 0 by
      rw [semmesRectBoundaryIntegral_eq_zero_of_differentiableOn (by linarith) (by linarith) hbot,
        semmesRectBoundaryIntegral_eq_zero_of_differentiableOn (by linarith) (by linarith) htop,
        semmesRectBoundaryIntegral_eq_zero_of_differentiableOn (by linarith) (by linarith) hleft,
        semmesRectBoundaryIntegral_eq_zero_of_differentiableOn (by linarith) (by linarith) hright]
      ring))

/-- Exact value of the rectangular boundary integral of `w ↦ w⁻¹` around `[-B, B]²` for `1 < B`. -/
theorem semmesRectBoundaryIntegral_inv {B : ℝ} (hB : 1 < B) :
    semmesRectBoundaryIntegral (fun w : ℂ ↦ w⁻¹) (-B) B (-B) B = 2 * Real.pi * I := by
  have hinv : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) {0}ᶜ :=
    fun _ hw ↦ (differentiableAt_inv hw).differentiableWithinAt
  rw [semmesRectBoundaryIntegral_eq_of_differentiableOn_annulus zero_lt_one zero_lt_one hB hB
    (hinv.mono fun w hw h0 ↦ by have := hw.2.2; rw [h0] at this; norm_num at this)
    (hinv.mono fun w hw h0 ↦ by have := hw.2.1; rw [h0] at this; norm_num at this)
    (hinv.mono fun w hw h0 ↦ by have := hw.1.2; rw [h0] at this; norm_num at this)
    (hinv.mono fun w hw h0 ↦ by have := hw.1.1; rw [h0] at this; norm_num at this)]
  have hne : ∀ (s x : ℝ), s ≠ 0 → (x : ℂ) + (s : ℂ) * I ≠ 0 := fun s x hs h0 ↦
    hs (by simpa using congrArg Complex.im h0)
  have hint : ∀ s : ℝ, s ≠ 0 →
      IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (s : ℂ) * I)⁻¹) volume (-1) 1 := fun s hs ↦
    ((Complex.continuous_ofReal.add continuous_const).inv₀ (hne s · hs)).intervalIntegrable _ _
  have hhoriz : (∫ x in (-1 : ℝ)..1, ((x : ℂ) + ((-1 : ℝ) : ℂ) * I)⁻¹) -
      (∫ x in (-1 : ℝ)..1, ((x : ℂ) + ((1 : ℝ) : ℂ) * I)⁻¹) = Real.pi * I := by
    rw [← intervalIntegral.integral_sub (hint (-1) (by norm_num)) (hint 1 one_ne_zero),
      show (∫ x in (-1 : ℝ)..1,
          (((x : ℂ) + ((-1 : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + ((1 : ℝ) : ℂ) * I)⁻¹)) =
          (2 * I) * ∫ x in (-1 : ℝ)..1, (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have h3 : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
        rw [inv_sub_inv (hne (-1) x (by norm_num)) (hne 1 x one_ne_zero),
          show ((x : ℂ) + ((-1 : ℝ) : ℂ) * I) * ((x : ℂ) + ((1 : ℝ) : ℂ) * I) = 1 + (x : ℂ) ^ 2 by
            push_cast; linear_combination -Complex.I_sq]
        push_cast; field_simp [h3]; ring,
      intervalIntegral.integral_ofReal,
      show (∫ x : ℝ in (-1 : ℝ)..1, (1 + x ^ 2)⁻¹) = Real.pi / 2 by
        have h := integral_inv_one_add_sq (a := (-1 : ℝ)) (b := 1)
        rw [Real.arctan_one, Real.arctan_neg, Real.arctan_one] at h; linarith]
    push_cast; ring
  have hrot : ∀ (s : ℝ), I * (∫ y in (-1 : ℝ)..1, ((s : ℂ) + (y : ℂ) * I)⁻¹) =
      ∫ y in (-1 : ℝ)..1, ((y : ℂ) + ((-s : ℝ) : ℂ) * I)⁻¹ := fun s ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show (s : ℂ) + (y : ℂ) * I = ((y : ℂ) + ((-s : ℝ) : ℂ) * I) * I by
        rw [Complex.ofReal_neg]; linear_combination (s : ℂ) * Complex.I_sq,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
  unfold semmesRectBoundaryIntegral
  rw [hrot 1, hrot (-1), neg_neg]
  linear_combination 2 * hhoriz

end RectBoundaryIntegral

section RectPullbackIntegral

/-- Pullback of the holomorphic 1-form `G(w) dw` along a map `u : ℂ → ℂ` integrated around the
counterclockwise boundary of `[a₁, a₂] × [b₁, b₂]`. -/
noncomputable def rectPullbackIntegral (G u : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) : ℂ :=
  (∫ x : ℝ in a₁..a₂,
      G (u ((x : ℂ) + (b₁ : ℂ) * I)) * fderiv ℝ u ((x : ℂ) + (b₁ : ℂ) * I) 1) -
    (∫ x : ℝ in a₁..a₂,
      G (u ((x : ℂ) + (b₂ : ℂ) * I)) * fderiv ℝ u ((x : ℂ) + (b₂ : ℂ) * I) 1) +
    (∫ y : ℝ in b₁..b₂,
      G (u ((a₂ : ℂ) + (y : ℂ) * I)) * fderiv ℝ u ((a₂ : ℂ) + (y : ℂ) * I) I) -
    (∫ y : ℝ in b₁..b₂,
      G (u ((a₁ : ℂ) + (y : ℂ) * I)) * fderiv ℝ u ((a₁ : ℂ) + (y : ℂ) * I) I)

theorem rectPullbackIntegral_def (G u : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) :
    rectPullbackIntegral G u a₁ a₂ b₁ b₂ =
      (∫ x : ℝ in a₁..a₂,
          G (u ((x : ℂ) + (b₁ : ℂ) * I)) * fderiv ℝ u ((x : ℂ) + (b₁ : ℂ) * I) 1) -
        (∫ x : ℝ in a₁..a₂,
          G (u ((x : ℂ) + (b₂ : ℂ) * I)) * fderiv ℝ u ((x : ℂ) + (b₂ : ℂ) * I) 1) +
        (∫ y : ℝ in b₁..b₂,
          G (u ((a₂ : ℂ) + (y : ℂ) * I)) * fderiv ℝ u ((a₂ : ℂ) + (y : ℂ) * I) I) -
        (∫ y : ℝ in b₁..b₂,
          G (u ((a₁ : ℂ) + (y : ℂ) * I)) * fderiv ℝ u ((a₁ : ℂ) + (y : ℂ) * I) I) := rfl

/-- **Pullback Green's theorem for a `C²` map `u : ℂ → ℂ` and holomorphic `G`**: if `G` is
holomorphic on an open set `V` containing `u([a₁, a₂] × [b₁, b₂])`, then
`rectPullbackIntegral G u a₁ a₂ b₁ b₂ = 0`. -/
theorem rectPullbackIntegral_eq_zero_of_contDiff {G u : ℂ → ℂ} {V : Set ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hu : ContDiff ℝ 2 u) (hV : IsOpen V)
    (hG : DifferentiableOn ℂ G V)
    (hmap : MapsTo u (Set.Icc a₁ a₂ ×ℂ Set.Icc b₁ b₂) V) :
    rectPullbackIntegral G u a₁ a₂ b₁ b₂ = 0 := by
  have hG_an : AnalyticOnNhd ℂ G V := (analyticOnNhd_iff_differentiableOn hV).mpr hG
  have hG_cont : ContinuousOn G V := hG.continuousOn
  have hdG_cont : ContinuousOn (deriv G) V := hG_an.deriv.continuousOn
  have hu_cont : Continuous u := hu.continuous
  have hdu_c1 : ContDiff ℝ 1 (fderiv ℝ u) :=
    hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdu_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv two_ne_zero
  have hd2u_cont : Continuous (fderiv ℝ (fderiv ℝ u)) := hdu_c1.continuous_fderiv one_ne_zero
  let P : ℝ → ℝ → ℂ := fun x y ↦
    G (u ((x : ℂ) + (y : ℂ) * I)) * fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1
  let Q : ℝ → ℝ → ℂ := fun x y ↦
    G (u ((x : ℂ) + (y : ℂ) * I)) * fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I
  let M : ℝ → ℝ → ℂ := fun x y ↦
    deriv G (u ((x : ℂ) + (y : ℂ) * I)) * fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I *
        fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1 +
      G (u ((x : ℂ) + (y : ℂ) * I)) * fderiv ℝ (fderiv ℝ u) ((x : ℂ) + (y : ℂ) * I) I 1
  have hmem_rect : ∀ x ∈ Icc a₁ a₂, ∀ y ∈ Icc b₁ b₂,
      (x : ℂ) + (y : ℂ) * I ∈ Icc a₁ a₂ ×ℂ Icc b₁ b₂ := fun x hx y hy ↦
    ⟨by simpa using hx, by simpa using hy⟩
  have hP_cont : ContinuousOn (fun p : ℝ × ℝ ↦ P p.1 p.2) (Icc a₁ a₂ ×ˢ Icc b₁ b₂) := by
    have hγ : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hm : MapsTo (u ∘ fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
        (Icc a₁ a₂ ×ˢ Icc b₁ b₂) V := fun p hp ↦ hmap (hmem_rect p.1 hp.1 p.2 hp.2)
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ G (u ((p.1 : ℂ) + (p.2 : ℂ) * I)))
        (Icc a₁ a₂ ×ˢ Icc b₁ b₂) :=
      hG_cont.comp (hu_cont.comp hγ).continuousOn hm
    have h2 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) 1) :=
      (hdu_cont.comp hγ).clm_apply continuous_const
    exact h1.mul h2.continuousOn
  have hQ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.1 p.2) (Icc a₁ a₂ ×ˢ Icc b₁ b₂) := by
    have hγ : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hm : MapsTo (u ∘ fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
        (Icc a₁ a₂ ×ˢ Icc b₁ b₂) V := fun p hp ↦ hmap (hmem_rect p.1 hp.1 p.2 hp.2)
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ G (u ((p.1 : ℂ) + (p.2 : ℂ) * I)))
        (Icc a₁ a₂ ×ˢ Icc b₁ b₂) :=
      hG_cont.comp (hu_cont.comp hγ).continuousOn hm
    have h2 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) I) :=
      (hdu_cont.comp hγ).clm_apply continuous_const
    exact h1.mul h2.continuousOn
  have hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (Icc a₁ a₂ ×ˢ Icc b₁ b₂) := by
    have hγ : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hm : MapsTo (u ∘ fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
        (Icc a₁ a₂ ×ˢ Icc b₁ b₂) V := fun p hp ↦ hmap (hmem_rect p.1 hp.1 p.2 hp.2)
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv G (u ((p.1 : ℂ) + (p.2 : ℂ) * I)))
        (Icc a₁ a₂ ×ˢ Icc b₁ b₂) :=
      hdG_cont.comp (hu_cont.comp hγ).continuousOn hm
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ G (u ((p.1 : ℂ) + (p.2 : ℂ) * I)))
        (Icc a₁ a₂ ×ˢ Icc b₁ b₂) :=
      hG_cont.comp (hu_cont.comp hγ).continuousOn hm
    have h3 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) I) :=
      (hdu_cont.comp hγ).clm_apply continuous_const
    have h4 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) 1) :=
      (hdu_cont.comp hγ).clm_apply continuous_const
    have h5 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ u) ((p.1 : ℂ) + (p.2 : ℂ) * I) I 1) :=
      ((hd2u_cont.comp hγ).clm_apply continuous_const).clm_apply continuous_const
    exact ((h1.mul h3.continuousOn).mul h4.continuousOn).add (h2.mul h5.continuousOn)
  have hd_P : ∀ x ∈ Icc a₁ a₂, ∀ y ∈ Icc b₁ b₂, HasDerivAt (fun t : ℝ ↦ P x t) (M x y) y := by
    intro x hx y hy
    set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hγy : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const I).const_add (x : ℂ)
    have huz : HasFDerivAt u (fderiv ℝ u z) z := (hu.differentiable two_ne_zero z).hasFDerivAt
    have hGz : HasDerivAt G (deriv G (u z)) (u z) :=
      (hG.differentiableAt (hV.mem_nhds (hmap (hmem_rect x hx y hy)))).hasDerivAt
    have hGu : HasDerivAt (fun t : ℝ ↦ G (u ((x : ℂ) + (t : ℂ) * I)))
        (deriv G (u z) * fderiv ℝ u z I) y := by
      have h1 := (hGz.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y (huz.comp_hasDerivAt y hγy)
      have heq : (ContinuousLinearMap.restrictScalars ℝ
            (ContinuousLinearMap.toSpanSingleton ℂ (deriv G (u z)))) (fderiv ℝ u z I) =
          deriv G (u z) * fderiv ℝ u z I := by
        simp [mul_comm]
      rw [heq] at h1
      exact h1
    have hduz : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
      (hdu_c1.differentiable one_ne_zero z).hasFDerivAt
    have hd1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u ((x : ℂ) + (t : ℂ) * I) 1)
        (fderiv ℝ (fderiv ℝ u) z I 1) y :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp_hasDerivAt y
        (hduz.comp_hasDerivAt y hγy)
    exact hGu.mul hd1
  have hd_Q : ∀ y ∈ Icc b₁ b₂, ∀ x ∈ Icc a₁ a₂, HasDerivAt (fun s : ℝ ↦ Q s y) (M x y) x := by
    intro y hy x hx
    set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hγx : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * I) 1 x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa using h1.add_const ((y : ℂ) * I)
    have huz : HasFDerivAt u (fderiv ℝ u z) z := (hu.differentiable two_ne_zero z).hasFDerivAt
    have hGz : HasDerivAt G (deriv G (u z)) (u z) :=
      (hG.differentiableAt (hV.mem_nhds (hmap (hmem_rect x hx y hy)))).hasDerivAt
    have hGu : HasDerivAt (fun s : ℝ ↦ G (u ((s : ℂ) + (y : ℂ) * I)))
        (deriv G (u z) * fderiv ℝ u z 1) x := by
      have h1 := (hGz.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x (huz.comp_hasDerivAt x hγx)
      have heq : (ContinuousLinearMap.restrictScalars ℝ
            (ContinuousLinearMap.toSpanSingleton ℂ (deriv G (u z)))) (fderiv ℝ u z 1) =
          deriv G (u z) * fderiv ℝ u z 1 := by
        simp [mul_comm]
      rw [heq] at h1
      exact h1
    have hduz : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
      (hdu_c1.differentiable one_ne_zero z).hasFDerivAt
    have hdI : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u ((s : ℂ) + (y : ℂ) * I) I)
        (fderiv ℝ (fderiv ℝ u) z 1 I) x :=
      (ContinuousLinearMap.apply ℝ ℂ I).hasFDerivAt.comp_hasDerivAt x
        (hduz.comp_hasDerivAt x hγx)
    have hsymm : fderiv ℝ (fderiv ℝ u) z 1 I = fderiv ℝ (fderiv ℝ u) z I 1 :=
      ((hu.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq 1 I
    have hM_eq : deriv G (u z) * fderiv ℝ u z 1 * fderiv ℝ u z I +
        G (u z) * fderiv ℝ (fderiv ℝ u) z 1 I = M x y := by
      dsimp only [M, z]
      rw [hsymm]
      ring
    rw [← hM_eq]
    exact hGu.mul hdI
  have hP_int : ∀ s ∈ Icc b₁ b₂, IntervalIntegrable (fun x : ℝ ↦ P x s) volume a₁ a₂ :=
    fun s hs ↦ by
      have hc : ContinuousOn (fun x : ℝ ↦ P x s) (Icc a₁ a₂) := by
        change ContinuousOn ((fun p : ℝ × ℝ ↦ P p.1 p.2) ∘ fun x : ℝ ↦ (x, s)) (Icc a₁ a₂)
        exact hP_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, hs⟩
      exact hc.intervalIntegrable_of_Icc ha
  have hQ_int : ∀ s ∈ Icc a₁ a₂, IntervalIntegrable (fun y : ℝ ↦ Q s y) volume b₁ b₂ :=
    fun s hs ↦ by
      have hc : ContinuousOn (fun y : ℝ ↦ Q s y) (Icc b₁ b₂) := by
        change ContinuousOn ((fun p : ℝ × ℝ ↦ Q p.1 p.2) ∘ fun y : ℝ ↦ (s, y)) (Icc b₁ b₂)
        exact hQ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hy ↦ ⟨hs, hy⟩
      exact hc.intervalIntegrable_of_Icc hb
  have hhoriz : (∫ x in a₁..a₂, P x b₁) - (∫ x in a₁..a₂, P x b₂) =
      -(∫ x in Icc a₁ a₂, ∫ y in Icc b₁ b₂, M x y) := by
    rw [← intervalIntegral.integral_sub (hP_int b₁ ⟨le_rfl, hb⟩) (hP_int b₂ ⟨hb, le_rfl⟩),
      intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hMy : ContinuousOn (fun y : ℝ ↦ M x y) (Icc b₁ b₂) := by
      change ContinuousOn ((fun p : ℝ × ℝ ↦ M p.1 p.2) ∘ fun y : ℝ ↦ (x, y)) (Icc b₁ b₂)
      exact hM_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hd_P x hx y (uIcc_of_le hb ▸ hy)) (hMy.intervalIntegrable_of_Icc hb)
    rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc] at hftc
    rw [hftc, neg_sub]
  have hvert : (∫ y in b₁..b₂, Q a₂ y) - (∫ y in b₁..b₂, Q a₁ y) =
      ∫ y in Icc b₁ b₂, ∫ x in Icc a₁ a₂, M x y := by
    rw [← intervalIntegral.integral_sub (hQ_int a₂ ⟨ha, le_rfl⟩) (hQ_int a₁ ⟨le_rfl, ha⟩),
      intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hMx : ContinuousOn (fun x : ℝ ↦ M x y) (Icc a₁ a₂) := by
      change ContinuousOn ((fun p : ℝ × ℝ ↦ M p.1 p.2) ∘ fun x : ℝ ↦ (x, y)) (Icc a₁ a₂)
      exact hM_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, hy⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hd_Q y hy x (uIcc_of_le ha ▸ hx)) (hMx.intervalIntegrable_of_Icc ha)
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc] at hftc
    exact hftc.symm
  have hMint : Integrable (fun p : ℝ × ℝ ↦ M p.1 p.2)
      ((volume.restrict (Icc a₁ a₂)).prod (volume.restrict (Icc b₁ b₂))) := by
    rw [Measure.prod_restrict]
    exact hM_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hswap : (∫ y in Icc b₁ b₂, ∫ x in Icc a₁ a₂, M x y) =
      ∫ x in Icc a₁ a₂, ∫ y in Icc b₁ b₂, M x y :=
    (MeasureTheory.integral_integral_swap hMint).symm
  have hcomb : rectPullbackIntegral G u a₁ a₂ b₁ b₂ =
      ((∫ x in a₁..a₂, P x b₁) - (∫ x in a₁..a₂, P x b₂)) +
        ((∫ y in b₁..b₂, Q a₂ y) - (∫ y in b₁..b₂, Q a₁ y)) := by
    simp only [rectPullbackIntegral, P, Q]; ring
  rw [hcomb, hhoriz, hvert, hswap, neg_add_cancel]

/-- Linearity (difference) in the 1-form coefficient `G` of `rectPullbackIntegral`. -/
theorem rectPullbackIntegral_sub {G₁ G₂ u : ℂ → ℂ} {S : Set ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hu : ContDiff ℝ 1 u)
    (hG₁ : ContinuousOn G₁ S) (hG₂ : ContinuousOn G₂ S)
    (hbh : ∀ s ∈ ({b₁, b₂} : Set ℝ), ∀ x ∈ Icc a₁ a₂, u ((x : ℂ) + (s : ℂ) * I) ∈ S)
    (hbv : ∀ s ∈ ({a₁, a₂} : Set ℝ), ∀ y ∈ Icc b₁ b₂, u ((s : ℂ) + (y : ℂ) * I) ∈ S) :
    rectPullbackIntegral (fun w ↦ G₁ w - G₂ w) u a₁ a₂ b₁ b₂ =
      rectPullbackIntegral G₁ u a₁ a₂ b₁ b₂ - rectPullbackIntegral G₂ u a₁ a₂ b₁ b₂ := by
  have hdu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hch : ∀ s ∈ ({b₁, b₂} : Set ℝ),
      (∫ x in a₁..a₂, (G₁ (u ((x : ℂ) + (s : ℂ) * I)) - G₂ (u ((x : ℂ) + (s : ℂ) * I))) *
          fderiv ℝ u ((x : ℂ) + (s : ℂ) * I) 1) =
        (∫ x in a₁..a₂, G₁ (u ((x : ℂ) + (s : ℂ) * I)) * fderiv ℝ u ((x : ℂ) + (s : ℂ) * I) 1) -
          ∫ x in a₁..a₂, G₂ (u ((x : ℂ) + (s : ℂ) * I)) *
            fderiv ℝ u ((x : ℂ) + (s : ℂ) * I) 1 := fun s hs ↦ by
    have hi : ∀ {G : ℂ → ℂ}, ContinuousOn G S →
        IntervalIntegrable (fun x : ℝ ↦ G (u ((x : ℂ) + (s : ℂ) * I)) *
          fderiv ℝ u ((x : ℂ) + (s : ℂ) * I) 1) volume a₁ a₂ := fun hG ↦
      ((hG.comp (hu.continuous.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn
          (hbh s hs)).mul
        ((hdu.comp (Complex.continuous_ofReal.add continuous_const)).clm_apply
          continuous_const).continuousOn).intervalIntegrable_of_Icc ha
    rw [← intervalIntegral.integral_sub (hi hG₁) (hi hG₂)]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hcv : ∀ s ∈ ({a₁, a₂} : Set ℝ),
      (∫ y in b₁..b₂, (G₁ (u ((s : ℂ) + (y : ℂ) * I)) - G₂ (u ((s : ℂ) + (y : ℂ) * I))) *
          fderiv ℝ u ((s : ℂ) + (y : ℂ) * I) I) =
        (∫ y in b₁..b₂, G₁ (u ((s : ℂ) + (y : ℂ) * I)) * fderiv ℝ u ((s : ℂ) + (y : ℂ) * I) I) -
          ∫ y in b₁..b₂, G₂ (u ((s : ℂ) + (y : ℂ) * I)) *
            fderiv ℝ u ((s : ℂ) + (y : ℂ) * I) I := fun s hs ↦ by
    have hi : ∀ {G : ℂ → ℂ}, ContinuousOn G S →
        IntervalIntegrable (fun y : ℝ ↦ G (u ((s : ℂ) + (y : ℂ) * I)) *
          fderiv ℝ u ((s : ℂ) + (y : ℂ) * I) I) volume b₁ b₂ := fun hG ↦
      ((hG.comp (hu.continuous.comp (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).continuousOn (hbv s hs)).mul
        ((hdu.comp (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).clm_apply
          continuous_const).continuousOn).intervalIntegrable_of_Icc hb
    rw [← intervalIntegral.integral_sub (hi hG₁) (hi hG₂)]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  unfold rectPullbackIntegral
  rw [hch b₁ (Or.inl rfl), hch b₂ (Or.inr rfl), hcv a₂ (Or.inr rfl), hcv a₁ (Or.inl rfl)]
  ring

/-- Annulus invariance of `rectPullbackIntegral` for a `C²` map `u` sending the four annular
rectangles into an open set `V` on which `G` is holomorphic. -/
theorem rectPullbackIntegral_eq_of_annulus {G u : ℂ → ℂ} {V : Set ℂ} {A ε B : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hAB : A < B) (hεB : ε < B)
    (hu : ContDiff ℝ 2 u) (hV : IsOpen V) (hG : DifferentiableOn ℂ G V)
    (hbot : MapsTo u (Icc (-B) B ×ℂ Icc (-B) (-ε)) V)
    (htop : MapsTo u (Icc (-B) B ×ℂ Icc ε B) V)
    (hleft : MapsTo u (Icc (-B) (-A) ×ℂ Icc (-ε) ε) V)
    (hright : MapsTo u (Icc A B ×ℂ Icc (-ε) ε) V) :
    rectPullbackIntegral G u (-B) B (-B) B = rectPullbackIntegral G u (-A) A (-ε) ε := by
  have hdu : Continuous (fderiv ℝ u) := hu.continuous_fderiv two_ne_zero
  let P : ℂ → ℂ := fun z ↦ G (u z) * fderiv ℝ u z 1
  let Q : ℂ → ℂ := fun z ↦ G (u z) * fderiv ℝ u z I
  have hP_cont : ∀ {R : Set ℂ}, MapsTo u R V → ContinuousOn P R := fun hm ↦
    (hG.continuousOn.comp hu.continuous.continuousOn hm).mul
      (hdu.clm_apply continuous_const).continuousOn
  have hQ_cont : ∀ {R : Set ℂ}, MapsTo u R V → ContinuousOn Q R := fun hm ↦
    (hG.continuousOn.comp hu.continuous.continuousOn hm).mul
      (hdu.clm_apply continuous_const).continuousOn
  have hsh : ∀ {c₁ c₂ s : ℝ}, s ∈ Icc c₁ c₂ →
      MapsTo u (Icc (-B) B ×ℂ Icc c₁ c₂) V →
      (∫ x in -B..B, P ((x : ℂ) + (s : ℂ) * I)) =
        (∫ x in -B..-A, P ((x : ℂ) + (s : ℂ) * I)) +
          (∫ x in -A..A, P ((x : ℂ) + (s : ℂ) * I)) +
          ∫ x in A..B, P ((x : ℂ) + (s : ℂ) * I) := fun {_ _ s} hs hm ↦ by
    have hcx : ContinuousOn (fun x : ℝ ↦ P ((x : ℂ) + (s : ℂ) * I)) (Icc (-B) B) :=
      (hP_cont hm).comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun _ hx ↦ ⟨by simpa using hx, by simpa using hs⟩
    exact split3_intervalIntegral
      ((hcx.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hcx.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
        (by linarith))
      ((hcx.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))
  have hv : ∀ {a₁ a₂ b₁ b₂ x : ℝ}, b₁ ≤ b₂ → x ∈ Icc a₁ a₂ →
      MapsTo u (Icc a₁ a₂ ×ℂ Icc b₁ b₂) V →
      IntervalIntegrable (fun y : ℝ ↦ Q ((x : ℂ) + (y : ℂ) * I)) volume b₁ b₂ := fun hb hx hm ↦
    ((hQ_cont hm).comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun _ hy ↦ ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable_of_Icc hb
  have hs1 := hsh ⟨by linarith, le_rfl⟩ hbot
  have hs2 := hsh ⟨le_rfl, by linarith⟩ htop
  have hs3 := split3_intervalIntegral (hv (by linarith) ⟨by linarith, le_rfl⟩ hbot)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ hright)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ htop)
  have hs4 := split3_intervalIntegral (hv (by linarith) ⟨le_rfl, by linarith⟩ hbot)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ hleft)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ htop)
  refine sub_eq_zero.mp (Eq.trans
    (by simp only [rectPullbackIntegral]; rw [hs1, hs2, hs3, hs4]; ring)
    (show rectPullbackIntegral G u (-B) B (-B) (-ε) +
        rectPullbackIntegral G u (-B) B ε B +
        rectPullbackIntegral G u (-B) (-A) (-ε) ε +
        rectPullbackIntegral G u A B (-ε) ε = 0 by
      rw [rectPullbackIntegral_eq_zero_of_contDiff (by linarith) (by linarith) hu hV hG hbot,
        rectPullbackIntegral_eq_zero_of_contDiff (by linarith) (by linarith) hu hV hG htop,
        rectPullbackIntegral_eq_zero_of_contDiff (by linarith) (by linarith) hu hV hG hleft,
        rectPullbackIntegral_eq_zero_of_contDiff (by linarith) (by linarith) hu hV hG hright]
      ring))

/-- When `u : ℂ → ℂ` is complex-differentiable along all four sides of `[a₁, a₂] × [b₁, b₂]`,
`rectPullbackIntegral G u` agrees with `semmesRectBoundaryIntegral (fun z ↦ G (u z) * deriv u z)`.
-/
theorem rectPullbackIntegral_eq_rectBoundaryIntegral_of_differentiableAt {G u : ℂ → ℂ}
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hbh : ∀ s ∈ ({b₁, b₂} : Set ℝ), ∀ x ∈ Icc a₁ a₂,
      DifferentiableAt ℂ u ((x : ℂ) + (s : ℂ) * I))
    (hbv : ∀ s ∈ ({a₁, a₂} : Set ℝ), ∀ y ∈ Icc b₁ b₂,
      DifferentiableAt ℂ u ((s : ℂ) + (y : ℂ) * I)) :
    rectPullbackIntegral G u a₁ a₂ b₁ b₂ =
      semmesRectBoundaryIntegral (fun z ↦ G (u z) * deriv u z) a₁ a₂ b₁ b₂ := by
  have hfderiv_eq : ∀ {z : ℂ}, DifferentiableAt ℂ u z →
      fderiv ℝ u z 1 = deriv u z ∧ fderiv ℝ u z I = I * deriv u z := fun hd ↦ by
    have h := (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    constructor
    · rw [h]; simp
    · rw [h]; simp
  have h1 : ∀ s ∈ ({b₁, b₂} : Set ℝ),
      (∫ x in a₁..a₂, G (u ((x : ℂ) + (s : ℂ) * I)) * fderiv ℝ u ((x : ℂ) + (s : ℂ) * I) 1) =
        ∫ x in a₁..a₂, G (u ((x : ℂ) + (s : ℂ) * I)) * deriv u ((x : ℂ) + (s : ℂ) * I) :=
    fun s hs ↦ intervalIntegral.integral_congr fun x hx ↦ by
      rw [(hfderiv_eq (hbh s hs x (uIcc_of_le ha ▸ hx))).1]
  have h2 : ∀ s ∈ ({a₁, a₂} : Set ℝ),
      (∫ y in b₁..b₂, G (u ((s : ℂ) + (y : ℂ) * I)) * fderiv ℝ u ((s : ℂ) + (y : ℂ) * I) I) =
        I * ∫ y in b₁..b₂, G (u ((s : ℂ) + (y : ℂ) * I)) * deriv u ((s : ℂ) + (y : ℂ) * I) :=
    fun s hs ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [(hfderiv_eq (hbv s hs y (uIcc_of_le hb ▸ hy))).2]
      ring
  unfold rectPullbackIntegral semmesRectBoundaryIntegral
  rw [h1 b₁ (Or.inl rfl), h1 b₂ (Or.inr rfl), h2 a₂ (Or.inr rfl), h2 a₁ (Or.inl rfl)]

end RectPullbackIntegral

section OuterBoundaryLimit

/-- **Outer boundary limit for the Beltrami pullback of `dslope F₁ w₀`**: if `ρ` is a compact
Beltrami solution satisfying Gehring's reverse Hölder estimate, `E` is compact, `F₁` is
holomorphic on `Eᶜ` with `F₁ w → 0` as `w → ∞`, and `w₀ ∈ Eᶜ`, then
`semmesRectBoundaryIntegral (fun z ↦ dslope F₁ w₀ (ρ z) * deriv ρ z) (-B) B (-B) B`
converges to `-(F₁ w₀ * (2 * Real.pi * I))` as `B → ∞`. -/
theorem tendsto_outer_rectBoundaryIntegral_dslope {k p C_G : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    {E : Set ℂ} (hE_comp : IsCompact E)
    {F₁ : ℂ → ℂ} (hF₁_diff : DifferentiableOn ℂ F₁ Eᶜ)
    (hF₁_zero : Tendsto F₁ (cocompact ℂ) (𝓝 0))
    {w₀ : ℂ} (hw₀ : w₀ ∈ Eᶜ) :
    Tendsto (fun B : ℝ ↦
        semmesRectBoundaryIntegral
          (fun z : ℂ ↦ dslope F₁ w₀ (ρ z) * deriv (ρ : ℂ → ℂ) z) (-B) B (-B) B)
      atTop (𝓝 (-(F₁ w₀ * (2 * Real.pi * I)))) := by
  let ν : ℂ → ℂ := planarWirtingerDerivBar (ρ : ℂ → ℂ)
  obtain ⟨Rμ, hRμ⟩ :=
    hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R' : ℝ := max Rμ 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hν_supp : ∀ᵐ z : ℂ ∂volume, z ∉ closedBall (0 : ℂ) R' → ν z = 0 := by
    refine Eventually.of_forall fun z hz ↦ ?_
    have hnot : z ∉ tsupport μ := fun hm ↦
      hz (closedBall_subset_closedBall (le_max_left Rμ 1) (hRμ hm))
    exact planarWirtingerDerivBar_of_differentiableAt
      (hρ.differentiableOn_compl_tsupport.differentiableAt
        ((isClosed_tsupport μ).isOpen_compl.mem_nhds hnot))
  have hν_mem2 : MemLp ν 2 volume := (beurlingL2_planarWirtingerDerivBar_beltrami hρ hG).1
  have hν_int : Integrable ν volume := by
    have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R')) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have h1 : IntegrableOn ν (closedBall (0 : ℂ) R') volume :=
      (hν_mem2.restrict _).integrable one_le_two
    have hind : Integrable ((closedBall (0 : ℂ) R').indicator ν) volume :=
      IntegrableOn.integrable_indicator h1 measurableSet_closedBall
    refine hind.congr ?_
    filter_upwards [hν_supp] with z hz
    by_cases hm : z ∈ closedBall (0 : ℂ) R'
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm, hz hm]
  set M_ν : ℝ := ∫ z : ℂ, ‖ν z‖
  have hMν_nn : 0 ≤ M_ν := integral_nonneg fun _ ↦ norm_nonneg _
  set C₁ : ℝ := 2 * Real.pi⁻¹ * M_ν
  set C₂ : ℝ := 4 * Real.pi⁻¹ * M_ν
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hρ_rep : ∀ z : ℂ, ρ z = z + TauCeti.cauchyTransform ν z :=
    beltrami_eq_id_add_cauchyTransform hρ hG
  have hρ_sub_le : ∀ z : ℂ, 2 * R' ≤ ‖z‖ → ‖ρ z - z‖ ≤ C₁ / ‖z‖ := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
    rw [hρ_rep z, add_sub_cancel_left]
    exact norm_cauchyTransform_le_of_ae_support_closedBall hν_int hν_supp hz_pos hz
  have hdρ_sub_le : ∀ z : ℂ, 2 * R' ≤ ‖z‖ → ‖deriv (ρ : ℂ → ℂ) z - 1‖ ≤ C₂ / ‖z‖ ^ 2 :=
    fun z hz ↦ by
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
      have hsep : ∀ w ∈ closedBall (0 : ℂ) R', ‖z‖ / 2 ≤ ‖z - w‖ := fun w hw ↦ by
        rw [mem_closedBall_zero_iff] at hw
        have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
        linarith
      have hdT := hasDerivAt_cauchyTransform_of_ae_support_subset hν_int hν_supp
        (half_pos hz_pos) hsep
      have hdρ : HasDerivAt (ρ : ℂ → ℂ) (1 + deriv (TauCeti.cauchyTransform ν) z) z := by
        have h1 : (ρ : ℂ → ℂ) = fun w ↦ w + TauCeti.cauchyTransform ν w := funext hρ_rep
        rw [h1]
        exact (hasDerivAt_id z).add (hdT.deriv ▸ hdT)
      rw [hdρ.deriv, add_sub_cancel_left]
      exact norm_deriv_cauchyTransform_le_of_ae_support_closedBall hν_int hν_supp hz_pos hz
  obtain ⟨RE, hRE⟩ := (ρ.isCompact_preimage.mpr hE_comp).isBounded.subset_closedBall (0 : ℂ)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  rcases mem_cocompact.mp (Metric.tendsto_nhds.mp hF₁_zero (δ / 64) (by positivity)) with
    ⟨K, hKc, hKsub⟩
  obtain ⟨RK, hRK⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
  set C_err : ℝ := ‖F₁ w₀‖ * (2 * C₂ + 2 * C₁ + 2 * ‖w₀‖)
  have hCerr_nn : 0 ≤ C_err := by positivity
  set B₀ : ℝ := max (max (2 * R' + 2) (max RE 0 + 2))
    (max (max (2 * max RK 0 + 2 * C₁ + 2) (2 * ‖w₀‖ + 2 * C₁ + 2))
      (max (Real.sqrt (max C₂ 1) + 2) (32 * C_err / δ + 2)))
  filter_upwards [Filter.Ioi_mem_atTop B₀] with B hB
  have hB_gt1 : 1 < B := by
    have : 2 * R' + 2 < B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hB
    linarith
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
  have hB_R' : 2 * R' + 2 < B :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hB
  have hB_RE : max RE 0 + 2 < B :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hB
  have hB_RK : 2 * max RK 0 + 2 * C₁ + 2 < B :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hB
  have hB_w0 : 2 * ‖w₀‖ + 2 * C₁ + 2 < B :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hB
  have hB_C2 : Real.sqrt (max C₂ 1) + 2 < B :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hB
  have hB_err : 32 * C_err / δ + 2 < B :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hB
  have hC2_div : C₂ / B ^ 2 ≤ 1 := by
    have hsq : max C₂ 1 ≤ B ^ 2 := by
      have h1 : Real.sqrt (max C₂ 1) ≤ B := by linarith
      calc max C₂ 1 = (Real.sqrt (max C₂ 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ B ^ 2 := by gcongr
    rw [div_le_one (by positivity)]
    exact (le_max_left C₂ 1).trans hsq
  have hC1_div : C₁ / B ≤ B / 4 := by
    have h1 : 4 * C₁ ≤ B ^ 2 := by
      have : 2 * C₁ ≤ B := by linarith [norm_nonneg w₀]
      nlinarith
    rw [div_le_div_iff₀ hB_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  set S : Set ℂ := {z : ℂ | B ≤ ‖z‖}
  have hS_out : ∀ z ∈ S, z ∉ tsupport μ ∧ z ∉ ρ ⁻¹' E ∧ z ≠ 0 := fun z hz ↦ by
    have hzB : B ≤ ‖z‖ := hz
    have h1 : z ∉ tsupport μ := fun hm ↦ by
      have hle := mem_closedBall_zero_iff.mp (hRμ hm)
      have : Rμ ≤ R' := le_max_left _ _
      linarith
    have h2 : z ∉ ρ ⁻¹' E := fun hm ↦ by
      have hle := mem_closedBall_zero_iff.mp (hRE hm)
      have : RE ≤ max RE 0 := le_max_left _ _
      linarith
    have h3 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzB; linarith
    exact ⟨h1, h2, h3⟩
  have hρ_lower : ∀ z ∈ S, ‖z‖ / 2 ≤ ‖ρ z‖ := fun z hz ↦ by
    have hzB : B ≤ ‖z‖ := hz
    have hz_ge : 2 * R' ≤ ‖z‖ := by linarith
    have hsub := hρ_sub_le z hz_ge
    have htri : ‖z‖ ≤ ‖ρ z‖ + ‖ρ z - z‖ := by
      calc ‖z‖ = ‖ρ z + (z - ρ z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ρ z‖ + ‖z - ρ z‖ := norm_add_le _ _
        _ = ‖ρ z‖ + ‖ρ z - z‖ := by rw [norm_sub_rev]
    have hdiv : C₁ / ‖z‖ ≤ C₁ / B := div_le_div_of_nonneg_left hC₁_nn hB_pos hzB
    linarith
  have hρ_sub_w0 : ∀ z ∈ S, ‖z‖ / 2 ≤ ‖ρ z - w₀‖ := fun z hz ↦ by
    have hzB : B ≤ ‖z‖ := hz
    have hz_ge : 2 * R' ≤ ‖z‖ := by linarith
    have hsub := hρ_sub_le z hz_ge
    have htri : ‖z‖ ≤ ‖ρ z - w₀‖ + ‖ρ z - z‖ + ‖w₀‖ := by
      have h1 : z = (ρ z - w₀) - (ρ z - z) + w₀ := by ring
      calc ‖z‖ = ‖(ρ z - w₀) - (ρ z - z) + w₀‖ := by conv_lhs => rw [h1]
        _ ≤ ‖(ρ z - w₀) - (ρ z - z)‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ ‖ρ z - w₀‖ + ‖ρ z - z‖ + ‖w₀‖ := add_le_add (norm_sub_le _ _) le_rfl
    have hC1_le1 : C₁ / ‖z‖ ≤ C₁ := by
      have hge1 : (1 : ℝ) ≤ ‖z‖ := le_trans hB_gt1.le hzB
      exact (div_le_div_of_nonneg_left hC₁_nn zero_lt_one hge1).trans_eq (div_one C₁)
    linarith
  have hnorm_side : ∀ z ∈ S,
      ‖dslope F₁ w₀ (ρ z) * deriv (ρ : ℂ → ℂ) z + F₁ w₀ * z⁻¹‖ ≤
        δ / (16 * B) + C_err / B ^ 2 := fun z hz ↦ by
    have hz_geB : B ≤ ‖z‖ := hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hB_pos hz_geB
    have hz_ge : 2 * R' ≤ ‖z‖ := by linarith
    have hz_ne : z ≠ 0 := (hS_out z hz).2.2
    have hρw0_pos : 0 < ‖ρ z - w₀‖ := lt_of_lt_of_le (half_pos hz_pos) (hρ_sub_w0 z hz)
    have hρw0_ne : ρ z - w₀ ≠ 0 := norm_pos_iff.mp hρw0_pos
    have hsub := hρ_sub_le z hz_ge
    have hdsub := hdρ_sub_le z hz_ge
    have hd_bd : ‖deriv (ρ : ℂ → ℂ) z‖ ≤ 2 := by
      have h1 : ‖deriv (ρ : ℂ → ℂ) z‖ - 1 ≤ ‖deriv (ρ : ℂ → ℂ) z - 1‖ := by
        simpa using norm_sub_norm_le (deriv (ρ : ℂ → ℂ) z) 1
      have hdiv : C₂ / ‖z‖ ^ 2 ≤ C₂ / B ^ 2 :=
        div_le_div_of_nonneg_left hC₂_nn (by positivity) (by gcongr)
      linarith [hC2_div]
    have hF1_small : ‖F₁ (ρ z)‖ < δ / 64 := by
      have hnotK : ρ z ∉ K := fun hm ↦ by
        have hle := mem_closedBall_zero_iff.mp (hRK hm)
        have hlow := hρ_lower z hz
        have hRK_le : RK ≤ max RK 0 := le_max_left _ _
        linarith
      have := hKsub hnotK
      simpa [dist_zero_right] using this
    have halg : dslope F₁ w₀ (ρ z) * deriv (ρ : ℂ → ℂ) z + F₁ w₀ * z⁻¹ =
        F₁ (ρ z) * deriv (ρ : ℂ → ℂ) z / (ρ z - w₀) +
          F₁ w₀ * ((z * (1 - deriv (ρ : ℂ → ℂ) z) + (ρ z - z) - w₀) / (z * (ρ z - w₀))) := by
      rw [dslope_of_ne _ (sub_ne_zero.mp hρw0_ne), slope_def_field]
      field_simp [hz_ne, hρw0_ne]
      ring
    rw [halg]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_mul]
      have hnum : ‖F₁ (ρ z)‖ * ‖deriv (ρ : ℂ → ℂ) z‖ ≤ (δ / 64) * 2 :=
        mul_le_mul hF1_small.le hd_bd (norm_nonneg _) (by positivity)
      have hden : B / 2 ≤ ‖ρ z - w₀‖ := (by linarith : B / 2 ≤ ‖z‖ / 2).trans (hρ_sub_w0 z hz)
      exact (div_le_div₀ (by positivity) hnum (half_pos hB_pos) hden).trans_eq
        (by field_simp [hB_pos.ne']; ring)
    · rw [norm_mul, norm_div, norm_mul]
      have hnum_in : ‖z * (1 - deriv (ρ : ℂ → ℂ) z) + (ρ z - z) - w₀‖ ≤
          C₂ + C₁ + ‖w₀‖ := by
        have h1 : ‖z * (1 - deriv (ρ : ℂ → ℂ) z)‖ ≤ C₂ := by
          rw [norm_mul, norm_sub_rev]
          have hge1 : (1 : ℝ) ≤ ‖z‖ := le_trans hB_gt1.le hz_geB
          calc ‖z‖ * ‖deriv (ρ : ℂ → ℂ) z - 1‖
              ≤ ‖z‖ * (C₂ / ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hdsub (norm_nonneg _)
            _ = C₂ / ‖z‖ := by field_simp [hz_pos.ne']
            _ ≤ C₂ / 1 := div_le_div_of_nonneg_left hC₂_nn zero_lt_one hge1
            _ = C₂ := div_one C₂
        have h2 : ‖ρ z - z‖ ≤ C₁ := by
          have hge1 : (1 : ℝ) ≤ ‖z‖ := le_trans hB_gt1.le hz_geB
          exact hsub.trans ((div_le_div_of_nonneg_left hC₁_nn zero_lt_one hge1).trans_eq
            (div_one C₁))
        calc ‖z * (1 - deriv (ρ : ℂ → ℂ) z) + (ρ z - z) - w₀‖
            ≤ ‖z * (1 - deriv (ρ : ℂ → ℂ) z) + (ρ z - z)‖ + ‖w₀‖ := norm_sub_le _ _
          _ ≤ ‖z * (1 - deriv (ρ : ℂ → ℂ) z)‖ + ‖ρ z - z‖ + ‖w₀‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ C₂ + C₁ + ‖w₀‖ := by linarith
      have hden : B ^ 2 / 2 ≤ ‖z‖ * ‖ρ z - w₀‖ := by
        have h2 : B / 2 ≤ ‖ρ z - w₀‖ := (by linarith : B / 2 ≤ ‖z‖ / 2).trans (hρ_sub_w0 z hz)
        calc B ^ 2 / 2 = B * (B / 2) := by ring
          _ ≤ ‖z‖ * ‖ρ z - w₀‖ := mul_le_mul hz_geB h2 (by positivity) (norm_nonneg _)
      calc ‖F₁ w₀‖ * (‖z * (1 - deriv (ρ : ℂ → ℂ) z) + (ρ z - z) - w₀‖ / (‖z‖ * ‖ρ z - w₀‖))
          ≤ ‖F₁ w₀‖ * ((C₂ + C₁ + ‖w₀‖) / (B ^ 2 / 2)) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hnum_in (by positivity) hden) (norm_nonneg _)
        _ = C_err / B ^ 2 := by
            dsimp only [C_err]; field_simp [hB_pos.ne']
  have hS_cont1 : ContinuousOn (fun z : ℂ ↦ dslope F₁ w₀ (ρ z) * deriv (ρ : ℂ → ℂ) z) S := by
    have hρ_an : AnalyticOnNhd ℂ (ρ : ℂ → ℂ) (tsupport μ)ᶜ :=
      (analyticOnNhd_iff_differentiableOn (isClosed_tsupport μ).isOpen_compl).mpr
        hρ.differentiableOn_compl_tsupport
    have hdρ_cont : ContinuousOn (deriv (ρ : ℂ → ℂ)) S :=
      hρ_an.deriv.continuousOn.mono fun z hz ↦ (hS_out z hz).1
    have hdsl_diff : DifferentiableOn ℂ (dslope F₁ w₀) Eᶜ :=
      (Complex.differentiableOn_dslope (hE_comp.isClosed.isOpen_compl.mem_nhds hw₀)).mpr hF₁_diff
    have hm : MapsTo (ρ : ℂ → ℂ) S Eᶜ := fun z hz ↦ (hS_out z hz).2.1
    exact (hdsl_diff.continuousOn.comp ρ.continuous.continuousOn hm).mul hdρ_cont
  have hS_cont2 : ContinuousOn (fun z : ℂ ↦ F₁ w₀ * z⁻¹) S :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun z hz ↦ (hS_out z hz).2.2)
  have habs_B : ∀ s ∈ ({-B, B} : Set ℝ), |s| = B := fun s hs ↦
    hs.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos hB_pos]) (fun h ↦ by rw [h, abs_of_pos hB_pos])
  have hbh_B : ∀ s ∈ ({-B, B} : Set ℝ), ∀ x ∈ Icc (-B) B, (x : ℂ) + (s : ℂ) * I ∈ S :=
    fun s hs x _ ↦ by
      change B ≤ ‖(x : ℂ) + (s : ℂ) * I‖
      simpa [habs_B s hs] using Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * I)
  have hbv_B : ∀ s ∈ ({-B, B} : Set ℝ), ∀ y ∈ Icc (-B) B, (s : ℂ) + (y : ℂ) * I ∈ S :=
    fun s hs y _ ↦ by
      change B ≤ ‖(s : ℂ) + (y : ℂ) * I‖
      simpa [habs_B s hs] using Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I)
  have hadd : semmesRectBoundaryIntegral
        (fun z : ℂ ↦ dslope F₁ w₀ (ρ z) * deriv (ρ : ℂ → ℂ) z + F₁ w₀ * z⁻¹) (-B) B (-B) B =
      semmesRectBoundaryIntegral
        (fun z : ℂ ↦ dslope F₁ w₀ (ρ z) * deriv (ρ : ℂ → ℂ) z) (-B) B (-B) B +
        F₁ w₀ * (2 * Real.pi * I) := by
    rw [semmesRectBoundaryIntegral_congr_add (by linarith) (by linarith) hS_cont1 hS_cont2
      hbh_B hbv_B (fun _ _ ↦ rfl), semmesRectBoundaryIntegral_const_mul,
      semmesRectBoundaryIntegral_inv hB_gt1]
  rw [dist_eq_norm, sub_neg_eq_add, ← hadd]
  have hml := semmesRectBoundaryIntegral_norm_le
    (f := fun z : ℂ ↦ dslope F₁ w₀ (ρ z) * deriv (ρ : ℂ → ℂ) z + F₁ w₀ * z⁻¹)
    (Ch := δ / (16 * B) + C_err / B ^ 2) (Cv := δ / (16 * B) + C_err / B ^ 2)
    (by linarith) (by linarith)
    (fun x hx ↦ hnorm_side _ (hbh_B (-B) (Or.inl rfl) x (uIoc_subset_uIcc hx |> fun h ↦ by
      rwa [uIcc_of_le (by linarith)] at h)))
    (fun x hx ↦ hnorm_side _ (hbh_B B (Or.inr rfl) x (uIoc_subset_uIcc hx |> fun h ↦ by
      rwa [uIcc_of_le (by linarith)] at h)))
    (fun y hy ↦ hnorm_side _ (hbv_B B (Or.inr rfl) y (uIoc_subset_uIcc hy |> fun h ↦ by
      rwa [uIcc_of_le (by linarith)] at h)))
    (fun y hy ↦ hnorm_side _ (hbv_B (-B) (Or.inl rfl) y (uIoc_subset_uIcc hy |> fun h ↦ by
      rwa [uIcc_of_le (by linarith)] at h)))
  have hB_simp : 2 * (B - -B) * (δ / (16 * B) + C_err / B ^ 2) +
      2 * (B - -B) * (δ / (16 * B) + C_err / B ^ 2) = δ / 2 + 8 * C_err / B := by
    field_simp [hB_pos.ne']
    ring
  have htail : 8 * C_err / B < δ / 2 := by
    have h1 : 32 * C_err / δ < B := by linarith
    have h2 : 32 * C_err < B * δ := by
      have := (div_lt_iff₀ hδ).mp h1; linarith
    rw [div_lt_iff₀ hB_pos]
    linarith
  calc ‖semmesRectBoundaryIntegral
          (fun z : ℂ ↦ dslope F₁ w₀ (ρ z) * deriv (ρ : ℂ → ℂ) z + F₁ w₀ * z⁻¹) (-B) B (-B) B‖
      ≤ 2 * (B - -B) * (δ / (16 * B) + C_err / B ^ 2) +
          2 * (B - -B) * (δ / (16 * B) + C_err / B ^ 2) := hml
    _ = δ / 2 + 8 * C_err / B := hB_simp
    _ < δ := by linarith

end OuterBoundaryLimit

end Complex
