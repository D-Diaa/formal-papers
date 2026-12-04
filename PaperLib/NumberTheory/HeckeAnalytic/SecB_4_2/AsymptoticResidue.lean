/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeCompletion
public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeLogDeriv
public import TauCeti.Analysis.Contour.Residue.Theorem

import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeAnalytic
import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeResidues
import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeZeroDensity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Asymptotic Residue Theorem on Vertical Strips for Completed Hecke `L`-Functions

This module formalizes Section B.4.2.1:

1. `TauCeti.LFunctions.IsVerticalStripSchwartz`: entire functions with rapid vertical decay
   uniformly on every compact vertical strip `a ≤ s.re ≤ b`.
2. `TauCeti.LFunctions.asymptotic_residue_theorem_strip`: general Asymptotic Residue Theorem on a
   vertical strip `a < s.re < b` via exhaustion by rectangles `[a, b] × [t_lo n, t_hi n]`.
3. Logarithmic-derivative identities, functional equation, residue evaluations, strip bounds, and
   vertical integrability for `completedHeckeL ψ`.
4. `TauCeti.LFunctions.asymptotic_residue_formula_completedHeckeL` and
   `TauCeti.LFunctions.folded_asymptotic_residue_formula_completedHeckeL`: the exact contour-shift
   and functional-equation-folded residue identities for every `PrimitiveRayClassCharacter K`,
   every vertical-strip Schwartz function `Φ`, and every `a > 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Metric NumberField NumberField.InfinitePlace
  Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField Real

namespace TauCeti.LFunctions

/-! ### 1. Uniform vertical-strip Schwartz functions -/

/-- An entire function `Φ : ℂ → ℂ` is uniformly Schwartz on vertical strips if for every
`a b : ℝ` and `m : ℕ`, `‖Φ s‖ ≤ C / (1 + |s.im|) ^ m` uniformly on `a ≤ s.re ≤ b`. -/
def IsVerticalStripSchwartz (Φ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Φ ∧
  ∀ (a b : ℝ) (m : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Φ s‖ ≤ C / (1 + |s.im|) ^ m

theorem isVerticalStripSchwartz_def (Φ : ℂ → ℂ) :
    IsVerticalStripSchwartz Φ ↔
      Differentiable ℂ Φ ∧
      ∀ (a b : ℝ) (m : ℕ), ∃ C : ℝ, 0 ≤ C ∧
        ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Φ s‖ ≤ C / (1 + |s.im|) ^ m :=
  Iff.rfl

/-- Reflection `s ↦ Φ (1 - s)` preserves `IsVerticalStripSchwartz`. -/
theorem IsVerticalStripSchwartz.one_sub {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) :
    IsVerticalStripSchwartz (fun s ↦ Φ (1 - s)) := by
  refine ⟨hΦ.1.comp (differentiable_const (1 : ℂ) |>.sub differentiable_id), fun a b m ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hΦ.2 (1 - b) (1 - a) m
  refine ⟨C, hC0, fun s hsa hsb ↦ ?_⟩
  have h1 := hC (1 - s) (by simp; linarith) (by simp; linarith)
  simpa using h1

/-- Translation `s ↦ Φ (s - c)` preserves `IsVerticalStripSchwartz`. -/
theorem IsVerticalStripSchwartz.comp_sub_const {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ)
    (c : ℂ) : IsVerticalStripSchwartz (fun s ↦ Φ (s - c)) := by
  refine ⟨hΦ.1.comp (differentiable_id.sub_const c), fun a b m ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hΦ.2 (a - c.re) (b - c.re) m
  refine ⟨C * (1 + |c.im|) ^ m, by positivity, fun s hsa hsb ↦ ?_⟩
  have h1 := hC (s - c) (by simp; linarith) (by simp; linarith)
  have htri : 1 + |s.im| ≤ (1 + |(s - c).im|) * (1 + |c.im|) := by
    have him : |s.im| ≤ |(s - c).im| + |c.im| := by
      have : s.im = (s - c).im + c.im := by simp
      rw [this]; exact abs_add_le _ _
    nlinarith [abs_nonneg (s - c).im, abs_nonneg c.im]
  have hpow : (1 + |s.im|) ^ m ≤ (1 + |(s - c).im|) ^ m * (1 + |c.im|) ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri m
  have hden_pos : (0 : ℝ) < (1 + |(s - c).im|) ^ m := by positivity
  have hden2_pos : (0 : ℝ) < (1 + |s.im|) ^ m := by positivity
  calc ‖Φ (s - c)‖ ≤ C / (1 + |(s - c).im|) ^ m := h1
    _ = C * (1 + |c.im|) ^ m / ((1 + |(s - c).im|) ^ m * (1 + |c.im|) ^ m) := by
        field_simp [hden_pos.ne', show (1 + |c.im|) ^ m ≠ 0 by positivity]
    _ ≤ C * (1 + |c.im|) ^ m / (1 + |s.im|) ^ m :=
        div_le_div_of_nonneg_left (by positivity) hden2_pos hpow

/-- Every vertical-strip Schwartz function is integrable on every vertical line `Re s = a`. -/
theorem IsVerticalStripSchwartz.integrable_vertical {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ)
    (a : ℝ) : Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, hC0, hC⟩ := hΦ.2 a a 2
  have hcont : Continuous (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I)) :=
    hΦ.1.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hb := hC ((a : ℂ) + (t : ℂ) * I) (by simp) (by simp)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add] at hb
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  exact hb.trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) hC0)

/-! ### 2. General Asymptotic Residue Theorem on Vertical Strips -/

/-- **Asymptotic Residue Theorem on vertical strips**: if `g(s) = Φ(s) * f(s)` is holomorphic on
an open strip containing `[a, b] × ℝ` away from a discrete set `P ⊆ {s | a < s.re < b}`,
meromorphic at each `p ∈ P`, vertically integrable on `Re s = a` and `Re s = b`, has vanishing
horizontal integrals along zero-avoiding heights `t_lo n → -∞`, `t_hi n → +∞`, and has a summable
residue series over `P`, then the difference of the two vertical line integrals equals the sum of
all residues in the strip. -/
theorem asymptotic_residue_theorem_strip {a b a' b' : ℝ} (hab : a < b) (ha' : a' < a)
    (hb' : b < b') {f Φ : ℂ → ℂ} {P : Set ℂ}
    (hP_strip : P ⊆ {s : ℂ | a < s.re ∧ s.re < b})
    (hP_fin : ∀ R : ℝ, (P ∩ {s : ℂ | |s.im| ≤ R}).Finite)
    (hdiff : DifferentiableOn ℂ (fun s ↦ Φ s * f s) ((Set.Ioo a' b' ×ℂ Set.univ) \ P))
    (hmero : ∀ p ∈ P, MeromorphicAt (fun s ↦ Φ s * f s) p)
    (hint_a : Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I) * f ((a : ℂ) + (t : ℂ) * I)))
    (hint_b : Integrable (fun t : ℝ ↦ Φ ((b : ℂ) + (t : ℂ) * I) * f ((b : ℂ) + (t : ℂ) * I)))
    {t_lo t_hi : ℕ → ℝ}
    (hlo_bot : Tendsto t_lo atTop atBot) (hhi_top : Tendsto t_hi atTop atTop)
    (hlo_lt_hi : ∀ n : ℕ, t_lo n < t_hi n)
    (havoid : ∀ n : ℕ, ∀ p ∈ P, p.im ≠ t_lo n ∧ p.im ≠ t_hi n)
    (hhoriz_hi : Tendsto (fun n : ℕ ↦
      ∫ x in a..b, Φ ((x : ℂ) + (t_hi n : ℂ) * I) * f ((x : ℂ) + (t_hi n : ℂ) * I)) atTop (𝓝 0))
    (hhoriz_lo : Tendsto (fun n : ℕ ↦
      ∫ x in a..b, Φ ((x : ℂ) + (t_lo n : ℂ) * I) * f ((x : ℂ) + (t_lo n : ℂ) * I)) atTop (𝓝 0))
    (hsum : Summable (fun p : P ↦ TauCeti.Contour.residue (fun s ↦ Φ s * f s) p)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((b : ℂ) + (t : ℂ) * I) * f ((b : ℂ) + (t : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) * f ((a : ℂ) + (t : ℂ) * I)) =
      ∑' p : P, TauCeti.Contour.residue (fun s ↦ Φ s * f s) p := by
  classical
  let g : ℂ → ℂ := fun s ↦ Φ s * f s
  let S_n : ℕ → Finset ℂ := fun n ↦
    ((hP_fin (max |t_lo n| |t_hi n| + 1)).toFinset).filter
      (fun p ↦ t_lo n < p.im ∧ p.im < t_hi n)
  have hrect : ∀ n : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (t_lo n)..(t_hi n), g ((b : ℂ) + (y : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (t_lo n)..(t_hi n), g ((a : ℂ) + (y : ℂ) * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, g ((x : ℂ) + (t_lo n : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, g ((x : ℂ) + (t_hi n : ℂ) * I)) =
      ∑ p ∈ S_n n, TauCeti.Contour.residue g p := by
    intro n
    set z : ℂ := (a : ℂ) + (t_lo n : ℂ) * I
    set w : ℂ := (b : ℂ) + (t_hi n : ℂ) * I
    have hz_re : z.re = a := by simp [z]
    have hz_im : z.im = t_lo n := by simp [z]
    have hw_re : w.re = b := by simp [w]
    have hw_im : w.im = t_hi n := by simp [w]
    set R : ℝ := max |t_lo n| |t_hi n| + 1
    set U : Set ℂ := Set.Ioo a' b' ×ℂ Set.Ioo (t_lo n - 1 / 2) (t_hi n + 1 / 2)
    have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hrect_sub : Complex.Rectangle z w ⊆ U := by
      intro s hs
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
        uIcc_of_le hab.le, uIcc_of_le (hlo_lt_hi n).le] at hs
      exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    set S : Finset ℂ := (hP_fin R).toFinset
    have hmem_S : ∀ s : ℂ, s ∈ S ↔ s ∈ P ∧ |s.im| ≤ R := fun s ↦ Set.Finite.mem_toFinset _
    have hU_diff : DifferentiableOn ℂ g (U \ (↑S : Set ℂ)) := by
      refine hdiff.mono fun s ⟨hsU, hsS⟩ ↦ ?_
      refine ⟨⟨hsU.1, trivial⟩, fun hsP ↦ hsS (Finset.mem_coe.mpr ((hmem_S s).mpr ⟨hsP, ?_⟩))⟩
      rw [abs_le]
      have h1 : -max |t_lo n| |t_hi n| ≤ t_lo n := by
        linarith [neg_abs_le (t_lo n), le_max_left |t_lo n| |t_hi n|]
      have h2 : t_hi n ≤ max |t_lo n| |t_hi n| :=
        (le_abs_self (t_hi n)).trans (le_max_right |t_lo n| |t_hi n|)
      exact ⟨by linarith [hsU.2.1], by linarith [hsU.2.2]⟩
    have hS_mero : ∀ s ∈ S, s ∈ U → MeromorphicAt g s := fun s hs _ ↦
      hmero s ((hmem_S s).mp hs).1
    have hfr_avoid : ∀ s ∈ frontier (Complex.Rectangle z w), s ∉ (↑S : Set ℂ) := by
      intro s hs hsS
      have hsP : s ∈ P := ((hmem_S s).mp (Finset.mem_coe.mp hsS)).1
      have hre_s := hP_strip hsP
      have hav := havoid n s hsP
      rw [Complex.frontier_rectangle, hz_re, hw_re, hz_im, hw_im,
        uIcc_of_le hab.le, uIcc_of_le (hlo_lt_hi n).le] at hs
      rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
      · rcases him with him | him
        · exact hav.1 him
        · exact hav.2 (Set.mem_singleton_iff.mp him)
      · rcases hre with hre | hre
        · linarith [hre_s.1]
        · rw [Set.mem_singleton_iff] at hre; linarith [hre_s.2]
    have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ∉ (↑S : Set ℂ) :=
      fun t _ ↦ hfr_avoid _ (Complex.rectBoundary_mem_frontier t)
    have hcont_fr : ContinuousOn g (frontier (Complex.Rectangle z w)) :=
      (hU_diff.mono fun s hs ↦
        ⟨hrect_sub ((Complex.isClosed_rectangle z w).frontier_subset hs),
          hfr_avoid s hs⟩).continuousOn
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hU_diff hS_mero
      (Complex.isPiecewiseC1On_rectBoundary z w)
      (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
      (by simp) hoff (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    rw [Complex.integral_rectBoundary hcont_fr, hz_re, hw_re, hz_im, hw_im] at hres
    have hsum_eq : ∑ p ∈ S,
          TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 p *
            TauCeti.Contour.residue g p =
        ∑ p ∈ S_n n, TauCeti.Contour.residue g p := by
      have hfilt : ∑ p ∈ S,
            TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 p *
              TauCeti.Contour.residue g p =
          ∑ p ∈ S_n n,
            TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 p *
              TauCeti.Contour.residue g p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpS hpnot ↦ ?_
        have hnot_rect : p ∉ Complex.Rectangle z w := by
          intro hmem
          have hnot_fr : p ∉ frontier (Complex.Rectangle z w) := fun hfr ↦
            hfr_avoid p hfr (Finset.mem_coe.mpr hpS)
          have hint : p ∈ interior (Complex.Rectangle z w) := by
            have := closure_sdiff_frontier (s := Complex.Rectangle z w)
            rw [(Complex.isClosed_rectangle z w).closure_eq] at this
            rw [← this]; exact ⟨hmem, hnot_fr⟩
          rw [Complex.interior_rectangle (by linarith [hz_re, hw_re])
            (by linarith [hz_im, hw_im, hlo_lt_hi n]), hz_im, hw_im] at hint
          exact hpnot (Finset.mem_filter.mpr ⟨hpS, hint.2⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot_rect, zero_mul]
      rw [hfilt]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hpS, hlo_p, hhi_p⟩ := Finset.mem_filter.mp hp
      have hre_p := hP_strip ((hmem_S p).mp hpS).1
      have hwin : TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 p = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one
          ⟨⟨by linarith [hz_re, hre_p.1], by linarith [hw_re, hre_p.2]⟩,
           ⟨by linarith [hz_im], by linarith [hw_im]⟩⟩
      rw [hwin, one_mul]
    rw [hsum_eq] at hres
    have h2piI_ne : 2 * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hdiv := congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·) hres
    rw [← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hdiv
    rw [← hdiv]
    have hsmulI : ∀ c : ℂ, I • c = I * c := fun _ ↦ rfl
    simp only [hsmulI]
    have hIcancel : (2 * (Real.pi : ℂ) * I)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in t_lo n..t_hi n, g ((b : ℂ) + (y : ℂ) * I)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in t_lo n..t_hi n, g ((a : ℂ) + (y : ℂ) * I)) +
          (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, g ((x : ℂ) + (t_lo n : ℂ) * I)) -
          (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in a..b, g ((x : ℂ) + (t_hi n : ℂ) * I))
        = (2 * (Real.pi : ℂ) * I)⁻¹ *
            ((∫ x in a..b, g ((x : ℂ) + (t_lo n : ℂ) * I)) -
              (∫ x in a..b, g ((x : ℂ) + (t_hi n : ℂ) * I)) +
              I * (∫ y in t_lo n..t_hi n, g ((b : ℂ) + (y : ℂ) * I)) -
              I * (∫ y in t_lo n..t_hi n, g ((a : ℂ) + (y : ℂ) * I))) := by
          rw [← hIcancel]; ring
      _ = _ := rfl
  have hlim_b : Tendsto (fun n ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in t_lo n..t_hi n, g ((b : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, g ((b : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral hint_b hlo_bot hhi_top).const_mul _
  have hlim_a : Tendsto (fun n ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in t_lo n..t_hi n, g ((a : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, g ((a : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral hint_a hlo_bot hhi_top).const_mul _
  have hlim_lo : Tendsto (fun n ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ x in a..b, g ((x : ℂ) + (t_lo n : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz_lo.const_mul (2 * (Real.pi : ℂ) * I)⁻¹
  have hlim_hi : Tendsto (fun n ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ x in a..b, g ((x : ℂ) + (t_hi n : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz_hi.const_mul (2 * (Real.pi : ℂ) * I)⁻¹
  have hlim_lhs := ((hlim_b.sub hlim_a).add hlim_lo).sub hlim_hi
  simp only [add_zero, sub_zero] at hlim_lhs
  have hlim_rhs : Tendsto (fun n ↦ ∑ p ∈ S_n n, TauCeti.Contour.residue g p) atTop
      (𝓝 (∑' p : P, TauCeti.Contour.residue g p)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hsum.hasSum) ε hε
    have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ F, |(p : ℂ).im| < M := by
      rcases F.eq_empty_or_nonempty with hempty | hne
      · exact ⟨1, zero_le_one, by simp [hempty]⟩
      · obtain ⟨pm, hpm, hmax⟩ := Finset.exists_max_image F (fun p : P ↦ |(p : ℂ).im|) hne
        exact ⟨|(pm : ℂ).im| + 1, by positivity, fun p hp ↦ by linarith [hmax p hp]⟩
    obtain ⟨M, hM0, hM⟩ := hM_ex
    have hev_lo : ∀ᶠ n in atTop, t_lo n < -M := tendsto_atBot.mp hlo_bot (-M - 1) |>.mono
      fun n hn ↦ by linarith
    have hev_hi : ∀ᶠ n in atTop, M < t_hi n := tendsto_atTop.mp hhi_top (M + 1) |>.mono
      fun n hn ↦ by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo_M, hhi_M⟩ := hN n hn
    have hmem_Sn_P : ∀ x ∈ S_n n, x ∈ P := fun x hx ↦
      ((hP_fin (max |t_lo n| |t_hi n| + 1)).mem_toFinset.mp (Finset.mem_filter.mp hx).1).1
    let S_sub : Finset P := (S_n n).attach.map
      ⟨fun x : {y // y ∈ S_n n} ↦ ⟨x.1, hmem_Sn_P x.1 x.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun q : P ↦ (q : ℂ)) h)⟩
    have hsum_sub : ∑ p ∈ S_n n, TauCeti.Contour.residue g p =
        ∑ p ∈ S_sub, TauCeti.Contour.residue g p := by
      dsimp only [S_sub]; rw [Finset.sum_map]
      exact (Finset.sum_attach (S_n n) (fun p ↦ TauCeti.Contour.residue g p)).symm
    have hF_sub : F ⊆ S_sub := by
      intro p hp
      have hp_im := abs_lt.mp (hM p hp)
      have hp_mem : (p : ℂ) ∈ S_n n := by
        refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨p.2, ?_⟩,
          by linarith, by linarith⟩
        have h1 : |(p : ℂ).im| ≤ |t_hi n| := by
          rw [abs_of_pos (by linarith : 0 < t_hi n)]; linarith [hM p hp]
        exact h1.trans ((le_max_right |t_lo n| |t_hi n|).trans (by linarith))
      rw [Finset.mem_map]
      exact ⟨⟨p.1, hp_mem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    rw [hsum_sub]
    exact hF S_sub hF_sub
  exact tendsto_nhds_unique (hlim_lhs.congr hrect) hlim_rhs

/-! ### 3. Logarithmic derivative of `completedHeckeL ψ` — identities, residues, and bounds -/

variable {K : Type*} [Field K] [NumberField K]

/-- Exact relation between `logDeriv (completedHeckeL ψ)` and `logDeriv (entireHeckeL ψ)` away
from `{0, 1}` and zeros of `entireHeckeL ψ`. -/
theorem logDeriv_completedHeckeL_eq_logDeriv_entireHeckeL (ψ : PrimitiveRayClassCharacter K)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hξ : entireHeckeL ψ s ≠ 0) :
    logDeriv (completedHeckeL ψ) s =
      logDeriv (entireHeckeL ψ) s -
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) := by
  by_cases h1 : ψ = 1
  · subst h1
    simp only [↓reduceIte]
    have hpoly_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have hmem : {z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1} ∈ 𝓝 s :=
      Filter.inter_mem (isOpen_ne.mem_nhds hs0) (isOpen_ne.mem_nhds hs1)
    have hev : completedHeckeL (1 : PrimitiveRayClassCharacter K) =ᶠ[𝓝 s]
        fun z ↦ entireHeckeL (1 : PrimitiveRayClassCharacter K) z / (z * (z - 1)) := by
      filter_upwards [hmem] with z ⟨hz0, hz1⟩
      rw [entireHeckeL_one_eq_mul_completedHeckeL hz0 hz1]
      have hz_ne : z * (z - 1) ≠ 0 := mul_ne_zero hz0 (sub_ne_zero.mpr hz1)
      rw [mul_div_cancel_left₀ _ hz_ne]
    have hld : logDeriv (completedHeckeL (1 : PrimitiveRayClassCharacter K)) s =
        logDeriv (fun z ↦ entireHeckeL (1 : PrimitiveRayClassCharacter K) z /
          (z * (z - 1))) s := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    have hpoly_diff : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z - 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.sub_const 1)
    have hld_poly : logDeriv (fun z : ℂ ↦ z * (z - 1)) s = s⁻¹ + (s - 1)⁻¹ := by
      rw [logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s hs0
        (sub_ne_zero.mpr hs1) differentiableAt_id (differentiableAt_id.sub_const 1),
        logDeriv_apply, logDeriv_apply]
      simp [one_div]
    rw [hld, logDeriv_fun_div (f := entireHeckeL 1) (g := fun z : ℂ ↦ z * (z - 1))
      s hξ hpoly_ne ((differentiable_entireHeckeL 1) s) hpoly_diff, hld_poly]
  · simp only [h1, ↓reduceIte, sub_zero]
    have heq : completedHeckeL ψ = entireHeckeL ψ :=
      funext fun z ↦ (entireHeckeL_of_ne_one h1 z).symm
    rw [heq]

/-- On `Re s > 1`, `logDeriv (completedHeckeL ψ) s` decomposes cleanly into the conductor,
archimedean gamma factor, and finite `L`-function logarithmic derivatives. -/
theorem logDeriv_completedHeckeL_eq_of_one_lt_re (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 1 < s.re) :
    logDeriv (completedHeckeL ψ) s =
      (Real.log (analyticConductor ψ) : ℂ) / 2 +
        logDeriv (heckeGammaFactor ψ) s +
        logDeriv (heckeL ψ) s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hξ : entireHeckeL ψ s ≠ 0 := entireHeckeL_ne_zero_of_one_le_re ψ hs.le
  rw [logDeriv_completedHeckeL_eq_logDeriv_entireHeckeL ψ hs0 hs1 hξ,
    logDeriv_entireHeckeL_eq_logDeriv_heckeL ψ hξ hs_nat (Or.inr hs1)]
  ring

/-- **Functional equation for `logDeriv (completedHeckeL ψ)`** (Equation B.4.2.3):
`Λ'/Λ(1 - s, ψ) = -Λ'/Λ(s, ψ⁻¹)` away from `{0, 1}` and zeros of `entireHeckeL ψ⁻¹`. -/
theorem logDeriv_completedHeckeL_one_sub (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hξ : entireHeckeL ψ⁻¹ s ≠ 0) :
    logDeriv (completedHeckeL ψ) (1 - s) = -logDeriv (completedHeckeL ψ⁻¹) s := by
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s1 : 1 - s ≠ 1 := fun h ↦ hs0 (by linear_combination -h)
  have hW : rootNumber ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rootNumber]; norm_num)
  have hξ_1s : entireHeckeL ψ (1 - s) ≠ 0 := by
    rw [entireHeckeL_one_sub]; exact mul_ne_zero hW hξ
  have hld_ξ : logDeriv (entireHeckeL ψ) (1 - s) = -logDeriv (entireHeckeL ψ⁻¹) s := by
    have heq : (fun w : ℂ ↦ entireHeckeL ψ (1 - w)) = fun w ↦ rootNumber ψ * entireHeckeL ψ⁻¹ w :=
      funext (entireHeckeL_one_sub ψ)
    have h1 : logDeriv (fun w : ℂ ↦ entireHeckeL ψ (1 - w)) s =
        -logDeriv (entireHeckeL ψ) (1 - s) := by
      rw [logDeriv_fun_comp (f := entireHeckeL ψ) (g := fun w : ℂ ↦ 1 - w)
        ((differentiable_entireHeckeL ψ) (1 - s))
        (differentiableAt_const _ |>.sub differentiableAt_id),
        show deriv (fun w : ℂ ↦ 1 - w) s = -1 by simp]
      ring
    have h2 : logDeriv (fun w : ℂ ↦ rootNumber ψ * entireHeckeL ψ⁻¹ w) s =
        logDeriv (entireHeckeL ψ⁻¹) s :=
      logDeriv_const_mul (f := entireHeckeL ψ⁻¹) s (rootNumber ψ) hW
    rw [heq] at h1
    linear_combination (h2.symm.trans h1)
  rw [logDeriv_completedHeckeL_eq_logDeriv_entireHeckeL ψ h1s0 h1s1 hξ_1s,
    logDeriv_completedHeckeL_eq_logDeriv_entireHeckeL ψ⁻¹ hs0 hs1 hξ, hld_ξ]
  have hinv_iff : ψ⁻¹ = 1 ↔ ψ = 1 :=
    ⟨fun h ↦ by rw [← inv_inv ψ, h, PrimitiveRayClassCharacter.inv_one],
     fun h ↦ by rw [h, PrimitiveRayClassCharacter.inv_one]⟩
  by_cases h1 : ψ = 1
  · subst h1
    simp only [PrimitiveRayClassCharacter.inv_one, ↓reduceIte]
    have hsub : (1 - s) - 1 = -s := by ring
    have hneg : (1 - s)⁻¹ = -(s - 1)⁻¹ := by
      rw [← inv_neg]; congr 1; ring
    rw [hsub, inv_neg, hneg]
    ring
  · have h1' : ψ⁻¹ ≠ 1 := fun h ↦ h1 (hinv_iff.mp h)
    simp only [h1, h1', ↓reduceIte]
    ring

/-- Differentiability of `logDeriv (completedHeckeL ψ)` away from `{0, 1}` and zeros of
`entireHeckeL ψ`. -/
theorem differentiableAt_logDeriv_completedHeckeL (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hξ : entireHeckeL ψ s ≠ 0) :
    DifferentiableAt ℂ (logDeriv (completedHeckeL ψ)) s := by
  have hmem : ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) ∩
      {z : ℂ | entireHeckeL ψ z ≠ 0} ∈ 𝓝 s :=
    Filter.inter_mem (Filter.inter_mem (isOpen_ne.mem_nhds hs0) (isOpen_ne.mem_nhds hs1))
      ((differentiable_entireHeckeL ψ).continuous.continuousAt.eventually_ne hξ)
  have hev : logDeriv (completedHeckeL ψ) =ᶠ[𝓝 s] fun z ↦
      deriv (entireHeckeL ψ) z / entireHeckeL ψ z -
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (z⁻¹ + (z - 1)⁻¹) 0) := by
    filter_upwards [hmem] with z ⟨⟨hz0, hz1⟩, hzξ⟩
    rw [logDeriv_completedHeckeL_eq_logDeriv_entireHeckeL ψ hz0 hz1 hzξ, logDeriv_apply]
  have han : AnalyticAt ℂ (entireHeckeL ψ) s := (differentiable_entireHeckeL ψ).analyticAt s
  have hd_ξ : DifferentiableAt ℂ (fun z ↦ deriv (entireHeckeL ψ) z / entireHeckeL ψ z) s :=
    han.deriv.differentiableAt.div han.differentiableAt hξ
  have hd_pole : DifferentiableAt ℂ
      (fun z ↦ @ite ℂ (ψ = 1) (Classical.propDecidable _) (z⁻¹ + (z - 1)⁻¹) 0) s := by
    split_ifs
    · exact (differentiableAt_id.inv hs0).add
        ((differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hs1))
    · exact differentiableAt_const 0
  exact (hd_ξ.sub hd_pole).congr_of_eventuallyEq hev

/-- Meromorphicity and residue of `s ↦ Φ s * logDeriv (completedHeckeL ψ) s` at `s = 0`. -/
theorem meromorphicAt_and_residue_mul_logDeriv_completedHeckeL_zero
    (ψ : PrimitiveRayClassCharacter K) {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) :
    let g : ℂ → ℂ := fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s
    MeromorphicAt g 0 ∧
      TauCeti.Contour.residue g 0 = @ite ℂ (ψ = 1) (Classical.propDecidable _) (-Φ 0) 0 := by
  intro g
  have hmem : {z : ℂ | z ≠ 1} ∩ {z : ℂ | entireHeckeL ψ z ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (isOpen_ne.mem_nhds zero_ne_one)
      ((differentiable_entireHeckeL ψ).continuous.continuousAt.eventually_ne
        (entireHeckeL_zero_ne_zero ψ))
  have hdiff : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g s := by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s ⟨hs1, hξ⟩ hs0
    exact (hΦ s).mul (differentiableAt_logDeriv_completedHeckeL ψ hs0 hs1 hξ)
  have hξ_cont : ContinuousAt (fun z ↦ deriv (entireHeckeL ψ) z / entireHeckeL ψ z) 0 := by
    have han := (differentiable_entireHeckeL ψ).analyticAt 0
    exact (han.deriv.differentiableAt.div han.differentiableAt
      (entireHeckeL_zero_ne_zero ψ)).continuousAt
  have htend : Tendsto (fun s : ℂ ↦ (s - 0) * g s) (𝓝[≠] 0)
      (𝓝 (@ite ℂ (ψ = 1) (Classical.propDecidable _) (-Φ 0) 0)) := by
    have hid0 : Tendsto (fun s : ℂ ↦ s) (𝓝[≠] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hreg : ContinuousAt (fun s : ℂ ↦
        deriv (entireHeckeL ψ) s / entireHeckeL ψ s -
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s - 1)⁻¹ 0)) 0 := by
      refine hξ_cont.sub ?_
      split_ifs
      · exact (continuousAt_id.sub continuousAt_const).inv₀ (by norm_num)
      · exact continuousAt_const
    have hlim : Tendsto (fun s : ℂ ↦
        Φ s * (s * (deriv (entireHeckeL ψ) s / entireHeckeL ψ s -
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s - 1)⁻¹ 0)) -
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0))) (𝓝[≠] 0)
        (𝓝 (@ite ℂ (ψ = 1) (Classical.propDecidable _) (-Φ 0) 0)) := by
      have ht1 := (hΦ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        ((hid0.mul (hreg.tendsto.mono_left nhdsWithin_le_nhds)).sub
          (tendsto_const_nhds (x := @ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0)))
      convert ht1 using 2
      split_ifs <;> ring
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s ⟨hs1, hξ⟩ hs0
    dsimp only [g]
    rw [sub_zero, logDeriv_completedHeckeL_eq_logDeriv_entireHeckeL ψ hs0 hs1 hξ, logDeriv_apply]
    have hs0' : s ≠ 0 := hs0
    split_ifs
    · have hmul : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0'
      calc Φ s * (s * (deriv (entireHeckeL ψ) s / entireHeckeL ψ s - (s - 1)⁻¹) - 1)
          = Φ s * (s * (deriv (entireHeckeL ψ) s / entireHeckeL ψ s - (s - 1)⁻¹) - s * s⁻¹) := by
            rw [hmul]
        _ = s * (Φ s * (deriv (entireHeckeL ψ) s / entireHeckeL ψ s - (s⁻¹ + (s - 1)⁻¹))) := by
            ring
    · ring
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff htend
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩

/-- Meromorphicity and residue of `s ↦ Φ s * logDeriv (completedHeckeL ψ) s` at `s = 1`. -/
theorem meromorphicAt_and_residue_mul_logDeriv_completedHeckeL_one
    (ψ : PrimitiveRayClassCharacter K) {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) :
    let g : ℂ → ℂ := fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s
    MeromorphicAt g 1 ∧
      TauCeti.Contour.residue g 1 = @ite ℂ (ψ = 1) (Classical.propDecidable _) (-Φ 1) 0 := by
  intro g
  have hmem : {z : ℂ | z ≠ 0} ∩ {z : ℂ | entireHeckeL ψ z ≠ 0} ∈ 𝓝 (1 : ℂ) :=
    Filter.inter_mem (isOpen_ne.mem_nhds one_ne_zero)
      ((differentiable_entireHeckeL ψ).continuous.continuousAt.eventually_ne
        (entireHeckeL_one_ne_zero ψ))
  have hdiff : ∀ᶠ s in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ g s := by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s ⟨hs0, hξ⟩ hs1
    exact (hΦ s).mul (differentiableAt_logDeriv_completedHeckeL ψ hs0 hs1 hξ)
  have hξ_cont : ContinuousAt (fun z ↦ deriv (entireHeckeL ψ) z / entireHeckeL ψ z) 1 := by
    have han := (differentiable_entireHeckeL ψ).analyticAt 1
    exact (han.deriv.differentiableAt.div han.differentiableAt
      (entireHeckeL_one_ne_zero ψ)).continuousAt
  have htend : Tendsto (fun s : ℂ ↦ (s - 1) * g s) (𝓝[≠] 1)
      (𝓝 (@ite ℂ (ψ = 1) (Classical.propDecidable _) (-Φ 1) 0)) := by
    have hsub0 : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] 1) (𝓝 0) := by
      simpa using ((continuous_sub_right (1 : ℂ)).continuousAt (x := (1 : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hreg : ContinuousAt (fun s : ℂ ↦
        deriv (entireHeckeL ψ) s / entireHeckeL ψ s -
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) s⁻¹ 0)) 1 := by
      refine hξ_cont.sub ?_
      split_ifs
      · exact continuousAt_id.inv₀ one_ne_zero
      · exact continuousAt_const
    have hlim : Tendsto (fun s : ℂ ↦
        Φ s * ((s - 1) * (deriv (entireHeckeL ψ) s / entireHeckeL ψ s -
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) s⁻¹ 0)) -
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0))) (𝓝[≠] 1)
        (𝓝 (@ite ℂ (ψ = 1) (Classical.propDecidable _) (-Φ 1) 0)) := by
      have ht1 := (hΦ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        ((hsub0.mul (hreg.tendsto.mono_left nhdsWithin_le_nhds)).sub
          (tendsto_const_nhds (x := @ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0)))
      convert ht1 using 2
      split_ifs <;> ring
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s ⟨hs0, hξ⟩ hs1
    dsimp only [g]
    rw [logDeriv_completedHeckeL_eq_logDeriv_entireHeckeL ψ hs0 hs1 hξ, logDeriv_apply]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    split_ifs
    · have hmul : (s - 1) * (s - 1)⁻¹ = 1 := mul_inv_cancel₀ hs1'
      calc Φ s * ((s - 1) * (deriv (entireHeckeL ψ) s / entireHeckeL ψ s - s⁻¹) - 1)
          = Φ s * ((s - 1) * (deriv (entireHeckeL ψ) s / entireHeckeL ψ s - s⁻¹) -
              (s - 1) * (s - 1)⁻¹) := by rw [hmul]
        _ = (s - 1) * (Φ s * (deriv (entireHeckeL ψ) s / entireHeckeL ψ s -
              (s⁻¹ + (s - 1)⁻¹))) := by ring
    · ring
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff htend
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩

/-- Meromorphicity and residue of `s ↦ Φ s * logDeriv (completedHeckeL ψ) s` at every nontrivial
zero `ρ` (`heckeZeroMult ψ ρ ≠ 0`). -/
theorem meromorphicAt_and_residue_mul_logDeriv_completedHeckeL_nontrivial_zero
    (ψ : PrimitiveRayClassCharacter K) {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) {ρ : ℂ}
    (hρ : heckeZeroMult ψ ρ ≠ 0) :
    let g : ℂ → ℂ := fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s
    MeromorphicAt g ρ ∧
      TauCeti.Contour.residue g ρ = (heckeZeroMult ψ ρ : ℂ) * Φ ρ := by
  intro g
  have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hρ
  have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hre
  have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre
  have hmem : {z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1} ∈ 𝓝 ρ :=
    Filter.inter_mem (isOpen_ne.mem_nhds hρ0) (isOpen_ne.mem_nhds hρ1)
  set n : ℕ := heckeZeroMult ψ ρ
  have hord : analyticOrderAt (entireHeckeL ψ) ρ = (n : ℕ∞) := by
    have hne : analyticOrderAt (entireHeckeL ψ) ρ ≠ ⊤ := by
      have han : AnalyticOnNhd ℂ (entireHeckeL ψ) univ :=
        fun w _ ↦ (differentiable_entireHeckeL ψ).analyticAt w
      have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
        ⟨0, mem_univ 0, entireHeckeL_zero_ne_zero ψ⟩ (mem_univ ρ)
      rw [((differentiable_entireHeckeL ψ).analyticAt ρ).meromorphicOrderAt_eq] at hm
      intro h; exact hm (by simp [h])
    dsimp only [n]; rw [heckeZeroMult_def]; dsimp only [analyticOrderNatAt]
    exact (ENat.natCast_toNat hne).symm
  obtain ⟨h, hh_an, hh_ne, hfev⟩ :=
    (((differentiable_entireHeckeL ψ).analyticAt ρ).analyticOrderAt_eq_natCast).mp hord
  have hopen_h : {s : ℂ | DifferentiableAt ℂ h s ∧ h s ≠ 0} ∈ 𝓝 ρ := by
    filter_upwards [hh_an.eventually_analyticAt, hh_an.continuousAt.eventually_ne hh_ne]
      with s h1 h2
    exact ⟨h1.differentiableAt, h2⟩
  have hopen_eq : {s : ℂ | entireHeckeL ψ =ᶠ[𝓝 s] fun z ↦ (z - ρ) ^ n * h z} ∈ 𝓝 ρ := by
    obtain ⟨U, hU_sub, hU_open, hρU⟩ := _root_.mem_nhds_iff.mp hfev
    refine Filter.mem_of_superset (hU_open.mem_nhds hρU) fun s hs ↦ ?_
    filter_upwards [hU_open.mem_nhds hs] with z hz
    simpa [smul_eq_mul] using hU_sub hz
  have hev_ne : ∀ᶠ s in 𝓝[≠] ρ, entireHeckeL ψ s ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hopen_h, nhdsWithin_le_nhds hopen_eq,
      self_mem_nhdsWithin] with s ⟨_, hhn⟩ heq hsρ
    rw [heq.eq_of_nhds]
    exact mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hsρ)) hhn
  have hdiff : ∀ᶠ s in 𝓝[≠] ρ, DifferentiableAt ℂ g s := by
    filter_upwards [nhdsWithin_le_nhds hmem, hev_ne] with s ⟨hs0, hs1⟩ hξ
    exact (hΦ s).mul (differentiableAt_logDeriv_completedHeckeL ψ hs0 hs1 hξ)
  have hh_ld_cont : ContinuousAt (fun z ↦ deriv h z / h z) ρ :=
    (hh_an.deriv.differentiableAt.div hh_an.differentiableAt hh_ne).continuousAt
  have hpole_cont : ContinuousAt
      (fun s : ℂ ↦ @ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) ρ := by
    split_ifs
    · exact (continuousAt_id.inv₀ hρ0).add
        ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hρ1))
    · exact continuousAt_const
  have htend : Tendsto (fun s : ℂ ↦ (s - ρ) * g s) (𝓝[≠] ρ) (𝓝 ((n : ℂ) * Φ ρ)) := by
    have hsub0 : Tendsto (fun s : ℂ ↦ s - ρ) (𝓝[≠] ρ) (𝓝 0) := by
      simpa using ((continuous_sub_right ρ).continuousAt (x := ρ)).tendsto.mono_left
        nhdsWithin_le_nhds
    have ht_inner : Tendsto (fun s : ℂ ↦
        (n : ℂ) + (s - ρ) * (deriv h s / h s -
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0)))
        (𝓝[≠] ρ) (𝓝 (n : ℂ)) := by
      have h1 := (tendsto_const_nhds (x := (n : ℂ))).add
        (hsub0.mul ((hh_ld_cont.sub hpole_cont).tendsto.mono_left nhdsWithin_le_nhds))
      simpa using h1
    have ht_all := ht_inner.mul (hΦ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine ht_all.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hmem, nhdsWithin_le_nhds hopen_h,
      nhdsWithin_le_nhds hopen_eq, self_mem_nhdsWithin, hev_ne] with s ⟨hs0, hs1⟩ ⟨hhd, hhn⟩
      heq hsρ hξ
    dsimp only [g]
    rw [logDeriv_completedHeckeL_eq_logDeriv_entireHeckeL ψ hs0 hs1 hξ]
    have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
    have hld_ξ : logDeriv (entireHeckeL ψ) s = (n : ℂ) * (s - ρ)⁻¹ + deriv h s / h s := by
      rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← logDeriv_apply,
        logDeriv_fun_mul (f := fun z : ℂ ↦ (z - ρ) ^ n) (g := h) s (pow_ne_zero n hsρ') hhn
          ((differentiableAt_id.sub_const ρ).pow n) hhd, logDeriv_apply (f := h)]
      congr 1
      have hhd_pow : HasDerivAt (fun z : ℂ ↦ (z - ρ) ^ n) ((n : ℂ) * (s - ρ) ^ (n - 1)) s := by
        simpa using ((hasDerivAt_id s).sub_const ρ).fun_pow n
      rw [logDeriv_apply, hhd_pow.deriv]
      have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hρ
      have hpow : (s - ρ) ^ n = (s - ρ) ^ (n - 1) * (s - ρ) := by
        rw [← pow_succ, Nat.sub_add_cancel hn_pos]
      rw [hpow]; field_simp [hsρ', pow_ne_zero (n - 1) hsρ']
    rw [hld_ξ]; field_simp [hsρ']; ring
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff htend
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩

/-- Absolute summability of the nontrivial zero sum `∑' ρ, m_ψ(ρ) * Φ ρ` for every
vertical-strip Schwartz function `Φ`. -/
theorem summable_heckeZeroMult_mul_of_isVerticalStripSchwartz
    (ψ : PrimitiveRayClassCharacter K) {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) :
    Summable (fun ρ : ℂ ↦ (heckeZeroMult ψ ρ : ℂ) * Φ ρ) := by
  obtain ⟨C, hC0, hC⟩ := hΦ.2 0 1 2
  have hdom : Summable (fun ρ : ℂ ↦ C * ((heckeZeroMult ψ ρ : ℝ) / (1 + (0 - ρ.im) ^ 2))) :=
    (summable_heckeZeroMult_div_one_add_sq ψ 0).mul_left C
  refine Summable.of_norm_bounded hdom fun ρ ↦ ?_
  by_cases hm : heckeZeroMult ψ ρ = 0
  · rw [hm]; simp
  · have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
    have hbd := hC ρ hre.1.le hre.2.le
    have hsq : 1 + (0 - ρ.im) ^ 2 ≤ (1 + |ρ.im|) ^ 2 := by
      rw [zero_sub, neg_sq]; nlinarith [abs_nonneg ρ.im, sq_abs ρ.im]
    rw [norm_mul, Complex.norm_natCast]
    calc (heckeZeroMult ψ ρ : ℝ) * ‖Φ ρ‖
        ≤ (heckeZeroMult ψ ρ : ℝ) * (C / (1 + |ρ.im|) ^ 2) := by gcongr
      _ ≤ (heckeZeroMult ψ ρ : ℝ) * (C / (1 + (0 - ρ.im) ^ 2)) := by
          gcongr
      _ = C * ((heckeZeroMult ψ ρ : ℝ) / (1 + (0 - ρ.im) ^ 2)) := by ring

/-- Uniform bound on `‖logDeriv (heckeL ψ) s‖` in any right half-plane `Re s ≥ a` with `a > 1`. -/
theorem exists_norm_logDeriv_heckeL_le_of_one_lt (ψ : PrimitiveRayClassCharacter K) {a : ℝ}
    (ha : 1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → ‖logDeriv (heckeL ψ) s‖ ≤ C := by
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have habs : idealAbscissaOfAbsConv K f < ((a : ℂ).re : EReal) :=
    idealAbscissaOfAbsConv_lt_re_of_bounded
      (fun A ↦ by
        dsimp only [f]
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact ψ.character.toUnitaryIdealWeight.norm_le_one A) (by simpa using ha)
  have hsum_a := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (f := f) habs
  refine ⟨∑' A : (Ideal (𝓞 K))⁰, ‖idealTerm K f.vonMangoldtTransform (a : ℂ) A‖,
    tsum_nonneg fun _ ↦ norm_nonneg _, fun s hs ↦ ?_⟩
  rw [logDeriv_heckeL_eq_neg_tsum_vonMangoldt ψ (ha.trans_le hs), norm_neg]
  have hterm : ∀ A : (Ideal (𝓞 K))⁰,
      ‖idealTerm K f.vonMangoldtTransform s A‖ ≤
        ‖idealTerm K f.vonMangoldtTransform (a : ℂ) A‖ := fun A ↦ by
    rw [idealTerm_def, idealTerm_def, norm_div, norm_div]
    have hpos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
    have hge1 : (1 : ℝ) ≤ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) :=
      Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hpos a)
      (Real.rpow_le_rpow_of_exponent_le hge1 hs)
  have hsum_s : Summable (fun A : (Ideal (𝓞 K))⁰ ↦ ‖idealTerm K f.vonMangoldtTransform s A‖) :=
    hsum_a.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_s).trans (hsum_s.tsum_le_tsum hterm hsum_a.norm)

/-- Helper: uniform logarithmic bound on `‖Complex.digamma w‖` in any positive vertical strip
`0 < a₀ ≤ w.re ≤ b₀`. -/
private theorem exists_norm_digamma_le_strip {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hab : a₀ ≤ b₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, a₀ ≤ w.re → w.re ≤ b₀ →
      ‖Complex.digamma w‖ ≤ C * (Real.log (|w.im| + 4) + 1) := by
  have hlogb : 0 ≤ Real.log (b₀ + 4) := Real.log_nonneg (by linarith)
  set C : ℝ := 2 / a₀ ^ 2 + 1 / (2 * a₀) + |Real.log a₀| + Real.log (b₀ + 4) + 4
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun w hlo hhi ↦ ?_⟩
  have hw_pos : 0 < w.re := ha₀.trans_le hlo
  have hw_norm_lo : a₀ ≤ ‖w‖ := hlo.trans (Complex.re_le_norm w)
  have hw_norm_pos : 0 < ‖w‖ := ha₀.trans_le hw_norm_lo
  have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    have : |w.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hw_pos.le
    linarith
  have hsec := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (s := w) (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hsec
  have hsec' : ‖Complex.digamma w - Complex.log w + (2 * w)⁻¹‖ ≤ 2 / a₀ ^ 2 := by
    refine hsec.trans ?_
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by nlinarith)
  have hinv : ‖(2 * w)⁻¹‖ ≤ 1 / (2 * a₀) := by
    rw [norm_inv, norm_mul, Complex.norm_two, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hlog_bd : ‖Complex.log w‖ ≤
      |Real.log a₀| + Real.log (b₀ + 4) + Real.log (|w.im| + 4) + 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
    rw [Complex.log_re, Complex.log_im] at h1
    have harg_le : |w.arg| ≤ 2 := by
      have : |w.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hw_pos.le
      linarith [Real.pi_lt_four]
    have habs_log : |Real.log ‖w‖| ≤ |Real.log a₀| + Real.log (b₀ + 4) + Real.log (|w.im| + 4) := by
      rw [abs_le]
      constructor
      · have h2 : Real.log a₀ ≤ Real.log ‖w‖ := Real.log_le_log ha₀ hw_norm_lo
        have h4 : 0 ≤ Real.log (|w.im| + 4) := Real.log_nonneg (by linarith [abs_nonneg w.im])
        linarith [neg_abs_le (Real.log a₀)]
      · have hw_hi : ‖w‖ ≤ (b₀ + 4) * (|w.im| + 4) := by
          have htri := Complex.norm_le_abs_re_add_abs_im w
          rw [abs_of_pos hw_pos] at htri
          nlinarith [abs_nonneg w.im]
        have h2 : Real.log ‖w‖ ≤ Real.log ((b₀ + 4) * (|w.im| + 4)) :=
          Real.log_le_log hw_norm_pos hw_hi
        rw [Real.log_mul (by linarith) (by positivity)] at h2
        linarith [abs_nonneg (Real.log a₀)]
    linarith
  have htri : ‖Complex.digamma w‖ ≤
      ‖Complex.digamma w - Complex.log w + (2 * w)⁻¹‖ + ‖Complex.log w‖ + ‖(2 * w)⁻¹‖ := by
    have hdecomp : Complex.digamma w =
        (Complex.digamma w - Complex.log w + (2 * w)⁻¹) + (Complex.log w - (2 * w)⁻¹) := by ring
    calc ‖Complex.digamma w‖
        = ‖(Complex.digamma w - Complex.log w + (2 * w)⁻¹) + (Complex.log w - (2 * w)⁻¹)‖ :=
          congrArg norm hdecomp
      _ ≤ ‖Complex.digamma w - Complex.log w + (2 * w)⁻¹‖ + ‖Complex.log w - (2 * w)⁻¹‖ :=
          norm_add_le _ _
      _ ≤ ‖Complex.digamma w - Complex.log w + (2 * w)⁻¹‖ + (‖Complex.log w‖ + ‖(2 * w)⁻¹‖) := by
          gcongr; exact norm_sub_le _ _
      _ = _ := by ring
  have hlog4 : (0 : ℝ) ≤ Real.log (|w.im| + 4) := Real.log_nonneg (by linarith [abs_nonneg w.im])
  have hC_ge1 : 1 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ 2 / a₀ ^ 2 := by positivity
    have h2 : 0 ≤ 1 / (2 * a₀) := by positivity
    have h3 : 0 ≤ |Real.log a₀| := abs_nonneg _
    linarith
  have hC_ge : 2 / a₀ ^ 2 + 1 / (2 * a₀) + |Real.log a₀| + Real.log (b₀ + 4) + 2 ≤ C := by
    dsimp [C]; linarith
  calc ‖Complex.digamma w‖
      ≤ (2 / a₀ ^ 2 + 1 / (2 * a₀) + |Real.log a₀| + Real.log (b₀ + 4) + 2) +
          Real.log (|w.im| + 4) := by linarith
    _ ≤ C + C * Real.log (|w.im| + 4) := by nlinarith
    _ = C * (Real.log (|w.im| + 4) + 1) := by ring

/-- Uniform logarithmic bound on `‖logDeriv (heckeGammaFactor ψ) s‖` in any positive vertical
strip `0 < a₀ ≤ s.re ≤ b₀`. -/
theorem exists_norm_logDeriv_heckeGammaFactor_le_strip (ψ : PrimitiveRayClassCharacter K)
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hab : a₀ ≤ b₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a₀ ≤ s.re → s.re ≤ b₀ →
      ‖logDeriv (heckeGammaFactor ψ) s‖ ≤ C * (Real.log (|s.im| + 4) + 1) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_digamma_le_strip (a₀ := a₀ / 2) (b₀ := b₀ / 2)
    (by positivity) (by linarith)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_digamma_le_strip (a₀ := (a₀ + 1) / 2) (b₀ := (b₀ + 1) / 2)
    (by positivity) (by linarith)
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_norm_digamma_le_strip ha₀ hab
  set D : ℝ := max C₁ (max C₂ C₃) + 5
  have hD0 : 0 ≤ D := by
    have : 0 ≤ max C₁ (max C₂ C₃) := le_trans hC₁0 (le_max_left _ _)
    linarith
  refine ⟨(Module.finrank ℚ K : ℝ) * D, by positivity, fun s hlo hhi ↦ ?_⟩
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs2 : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := fun n h ↦ hs_nat (2 * n) (by push_cast; exact h)
  have hs1 : ∀ n : ℕ, s + 1 ≠ -(2 * (n : ℂ)) := fun n h ↦
    hs_nat (2 * n + 1) (by push_cast; linear_combination h)
  have hlogπ : 0 ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ 3 :=
    ⟨Real.log_nonneg (by linarith [Real.pi_gt_three]),
      (Real.log_le_sub_one_of_pos Real.pi_pos).trans (by linarith [Real.pi_lt_four])⟩
  have hlog2π : 0 ≤ Real.log (2 * Real.pi) ∧ Real.log (2 * Real.pi) ≤ 4 :=
    ⟨Real.log_nonneg (by linarith [Real.pi_gt_three]), by
      rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
      linarith [Real.log_le_sub_one_of_pos zero_lt_two, hlogπ.2]⟩
  have hR1 : ‖logDeriv Gammaℝ s‖ ≤ D * (Real.log (|s.im| + 4) + 1) := by
    rw [Complex.logDeriv_Gammaℝ hs2]
    have hd := hC₁ (s / 2) (by simp; linarith) (by simp; linarith)
    have him : |(s / 2).im| ≤ |s.im| := by
      simp only [Complex.div_ofNat_im, abs_div, abs_two]; linarith [abs_nonneg s.im]
    have hd' : ‖Complex.digamma (s / 2)‖ ≤ C₁ * (Real.log (|s.im| + 4) + 1) := hd.trans (by gcongr)
    have hlog4 : 0 ≤ Real.log (|s.im| + 4) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hC1_le : C₁ ≤ D - 5 := by linarith [le_max_left C₁ (max C₂ C₃)]
    have hsub : ‖Complex.digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2‖ ≤
        ‖Complex.digamma (s / 2)‖ / 2 + Real.log Real.pi / 2 :=
      (norm_sub_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogπ.1])
    nlinarith
  have hR2 : ‖logDeriv Gammaℝ (s + 1)‖ ≤ D * (Real.log (|s.im| + 4) + 1) := by
    rw [Complex.logDeriv_Gammaℝ hs1]
    have hd := hC₂ ((s + 1) / 2) (by simp; linarith) (by simp; linarith)
    have him : |((s + 1) / 2).im| ≤ |s.im| := by
      simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, add_zero, abs_div, abs_two]
      linarith [abs_nonneg s.im]
    have hd' : ‖Complex.digamma ((s + 1) / 2)‖ ≤ C₂ * (Real.log (|s.im| + 4) + 1) :=
      hd.trans (by gcongr)
    have hlog4 : 0 ≤ Real.log (|s.im| + 4) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hC2_le : C₂ ≤ D - 5 := by
      linarith [(le_max_left C₂ C₃).trans (le_max_right C₁ (max C₂ C₃))]
    have hsub : ‖Complex.digamma ((s + 1) / 2) / 2 - (Real.log Real.pi : ℂ) / 2‖ ≤
        ‖Complex.digamma ((s + 1) / 2)‖ / 2 + Real.log Real.pi / 2 :=
      (norm_sub_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogπ.1])
    nlinarith
  have hC : ‖logDeriv Gammaℂ s‖ ≤ 2 * D * (Real.log (|s.im| + 4) + 1) := by
    rw [Complex.logDeriv_Gammaℂ hs_nat]
    have hd := hC₃ s hlo hhi
    have hlog4 : 0 ≤ Real.log (|s.im| + 4) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hC3_le : C₃ ≤ D - 5 := by
      linarith [(le_max_right C₂ C₃).trans (le_max_right C₁ (max C₂ C₃))]
    have hsub : ‖Complex.digamma s - (Real.log (2 * Real.pi) : ℂ)‖ ≤
        ‖Complex.digamma s‖ + Real.log (2 * Real.pi) :=
      (norm_sub_le _ _).trans
        (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog2π.1])
    nlinarith
  rw [logDeriv_heckeGammaFactor ψ hs_nat]
  have hS_le : ψ.conductor.infinitePart.card ≤ nrRealPlaces K := by
    classical
    convert Finset.card_le_univ ψ.conductor.infinitePart
  have hdeg : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcast :
      ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) +
        (ψ.conductor.infinitePart.card : ℝ) + 2 * (nrComplexPlaces K : ℝ) =
      (Module.finrank ℚ K : ℝ) := by
    have hsub : (nrRealPlaces K - ψ.conductor.infinitePart.card) +
        ψ.conductor.infinitePart.card = nrRealPlaces K := Nat.sub_add_cancel hS_le
    exact_mod_cast (by omega : (nrRealPlaces K - ψ.conductor.infinitePart.card) +
      ψ.conductor.infinitePart.card + 2 * nrComplexPlaces K = Module.finrank ℚ K)
  calc ‖((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) * logDeriv Gammaℝ s +
        (ψ.conductor.infinitePart.card : ℂ) * logDeriv Gammaℝ (s + 1) +
        (nrComplexPlaces K : ℂ) * logDeriv Gammaℂ s‖
      ≤ ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) * ‖logDeriv Gammaℝ s‖ +
        (ψ.conductor.infinitePart.card : ℝ) * ‖logDeriv Gammaℝ (s + 1)‖ +
        (nrComplexPlaces K : ℝ) * ‖logDeriv Gammaℂ s‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, Complex.norm_natCast, le_refl]
        · simp only [norm_mul, Complex.norm_natCast, le_refl]
    _ ≤ ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) *
          (D * (Real.log (|s.im| + 4) + 1)) +
        (ψ.conductor.infinitePart.card : ℝ) * (D * (Real.log (|s.im| + 4) + 1)) +
        (nrComplexPlaces K : ℝ) * (2 * D * (Real.log (|s.im| + 4) + 1)) := by gcongr
    _ = (((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℝ) +
          (ψ.conductor.infinitePart.card : ℝ) + 2 * (nrComplexPlaces K : ℝ)) *
          (D * (Real.log (|s.im| + 4) + 1)) := by ring
    _ = (Module.finrank ℚ K : ℝ) * D * (Real.log (|s.im| + 4) + 1) := by rw [hcast]; ring

/-- Vertical integrability of `Φ * logDeriv (heckeL ψ)` on `Re s = a` for `a > 1`. -/
theorem integrable_mul_logDeriv_heckeL_vertical (ψ : PrimitiveRayClassCharacter K)
    {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) {a : ℝ} (ha : 1 < a) :
    Integrable (fun t : ℝ ↦
      Φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨CL, hCL0, hCL⟩ := exists_norm_logDeriv_heckeL_le_of_one_lt ψ ha
  obtain ⟨CΦ, hCΦ0, hCΦ⟩ := hΦ.2 a a 2
  have hline : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ ↦
      Φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)) := by
    refine (hΦ.1.continuous.comp hline).mul ?_
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hld := differentiableAt_logDeriv_heckeL ψ (s := (a : ℂ) + (t : ℂ) * I)
      (by simp; linarith)
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
      (entireHeckeL_ne_zero_of_one_le_re ψ (by simp; linarith))
    exact ContinuousAt.comp (g := logDeriv (heckeL ψ))
      (f := fun u : ℝ ↦ (a : ℂ) + (u : ℂ) * I) hld.continuousAt (hline.continuousAt (x := t))
  refine (integrable_inv_one_add_sq.const_mul (CΦ * CL)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul]
  have h1 := hCΦ ((a : ℂ) + (t : ℂ) * I) (by simp) (by simp)
  have h2 := hCL ((a : ℂ) + (t : ℂ) * I) (by simp)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add] at h1
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  calc ‖Φ ((a : ℂ) + (t : ℂ) * I)‖ * ‖logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)‖
      ≤ (CΦ / (1 + |t|) ^ 2) * CL := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ (CΦ / (1 + t ^ 2)) * CL := by gcongr
    _ = CΦ * CL * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring

/-- Vertical integrability of `Φ(1 - s) * logDeriv (heckeL ψ)` on `Re s = a` for `a > 1`. -/
theorem integrable_one_sub_mul_logDeriv_heckeL_vertical (ψ : PrimitiveRayClassCharacter K)
    {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) {a : ℝ} (ha : 1 < a) :
    Integrable (fun t : ℝ ↦
      Φ (1 - ((a : ℂ) + (t : ℂ) * I)) * logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)) :=
  integrable_mul_logDeriv_heckeL_vertical ψ hΦ.one_sub ha

/-- Helper: continuity of `logDeriv (heckeGammaFactor ψ)` on the right half-plane `0 < s.re`. -/
private theorem continuousAt_logDeriv_heckeGammaFactor_of_re_pos (ψ : PrimitiveRayClassCharacter K)
    {s₀ : ℂ} (hs₀ : 0 < s₀.re) : ContinuousAt (logDeriv (heckeGammaFactor ψ)) s₀ := by
  have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 s₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀
  have hcont_digamma : ∀ {w : ℂ}, 0 < w.re → ContinuousAt Complex.digamma w := fun {w} hw ↦ by
    have hne : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiff_on : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz ↦
      (Complex.differentiableAt_Gamma z fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre
        have hz' : 0 < z.re := hz
        linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    have han := (hdiff_on.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) w hw
    have hld : DifferentiableAt ℂ Complex.digamma w :=
      han.deriv.differentiableAt.div han.differentiableAt (Complex.Gamma_ne_zero hne)
    exact hld.continuousAt
  have hev : logDeriv (heckeGammaFactor ψ) =ᶠ[𝓝 s₀] fun s ↦
      ((nrRealPlaces K - ψ.conductor.infinitePart.card : ℕ) : ℂ) *
        (Complex.digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2) +
      (ψ.conductor.infinitePart.card : ℂ) *
        (Complex.digamma ((s + 1) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) +
      (nrComplexPlaces K : ℂ) *
        (Complex.digamma s - (Real.log (2 * Real.pi) : ℂ)) := by
    filter_upwards [hopen] with s hs
    have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
      have hre := congrArg Complex.re hn; simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs2 : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := fun n h ↦ hs_nat (2 * n) (by push_cast; exact h)
    have hs1 : ∀ n : ℕ, s + 1 ≠ -(2 * (n : ℂ)) := fun n h ↦
      hs_nat (2 * n + 1) (by push_cast; linear_combination h)
    rw [logDeriv_heckeGammaFactor ψ hs_nat, Complex.logDeriv_Gammaℝ hs2,
      Complex.logDeriv_Gammaℝ hs1, Complex.logDeriv_Gammaℂ hs_nat]
  refine ContinuousAt.congr ?_ hev.symm
  have hc1 : ContinuousAt (fun s : ℂ ↦ Complex.digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2)
      s₀ :=
    ((ContinuousAt.comp (g := Complex.digamma) (f := fun s : ℂ ↦ s / 2)
      (hcont_digamma (by simp; linarith)) (continuousAt_id.div_const 2)).div_const 2).sub
      continuousAt_const
  have hc2 : ContinuousAt
      (fun s : ℂ ↦ Complex.digamma ((s + 1) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) s₀ :=
    ((ContinuousAt.comp (g := Complex.digamma) (f := fun s : ℂ ↦ (s + 1) / 2)
      (hcont_digamma (by simp; linarith))
      ((continuousAt_id.add continuousAt_const).div_const 2)).div_const 2).sub continuousAt_const
  have hc3 : ContinuousAt (fun s : ℂ ↦ Complex.digamma s - (Real.log (2 * Real.pi) : ℂ)) s₀ :=
    (hcont_digamma hs₀).sub continuousAt_const
  exact ((continuousAt_const.mul hc1).add (continuousAt_const.mul hc2)).add
    (continuousAt_const.mul hc3)

/-- Vertical integrability of `Φ * logDeriv (heckeGammaFactor ψ)` on `Re s = a` for `a > 0`. -/
theorem integrable_mul_logDeriv_heckeGammaFactor_vertical (ψ : PrimitiveRayClassCharacter K)
    {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦
      Φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (heckeGammaFactor ψ) ((a : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨CG, hCG0, hCG⟩ := exists_norm_logDeriv_heckeGammaFactor_le_strip ψ ha le_rfl
  obtain ⟨CΦ, hCΦ0, hCΦ⟩ := hΦ.2 a a 3
  have hline : Continuous (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ ↦
      Φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (heckeGammaFactor ψ) ((a : ℂ) + (t : ℂ) * I)) := by
    refine (hΦ.1.continuous.comp hline).mul ?_
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hΓ := continuousAt_logDeriv_heckeGammaFactor_of_re_pos ψ (s₀ := (a : ℂ) + (t : ℂ) * I)
      (by simp [ha])
    exact ContinuousAt.comp (g := logDeriv (heckeGammaFactor ψ))
      (f := fun u : ℝ ↦ (a : ℂ) + (u : ℂ) * I) hΓ (hline.continuousAt (x := t))
  refine (integrable_inv_one_add_sq.const_mul (5 * CΦ * CG)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul]
  have h1 := hCΦ ((a : ℂ) + (t : ℂ) * I) (by simp) (by simp)
  have h2 := hCG ((a : ℂ) + (t : ℂ) * I) (by simp) (by simp)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add] at h1 h2
  have hlog_le : Real.log (|t| + 4) + 1 ≤ 5 * (1 + |t|) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < |t| + 4 by positivity)
    linarith [abs_nonneg t]
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  have hpos1 : (0 : ℝ) < 1 + |t| := by positivity
  calc ‖Φ ((a : ℂ) + (t : ℂ) * I)‖ * ‖logDeriv (heckeGammaFactor ψ) ((a : ℂ) + (t : ℂ) * I)‖
      ≤ (CΦ / (1 + |t|) ^ 3) * (CG * (Real.log (|t| + 4) + 1)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ (CΦ / (1 + |t|) ^ 3) * (CG * (5 * (1 + |t|))) := by gcongr
    _ = 5 * CΦ * CG / (1 + |t|) ^ 2 := by
        rw [pow_succ]; field_simp [hpos1.ne']
    _ ≤ 5 * CΦ * CG / (1 + t ^ 2) := by gcongr
    _ = 5 * CΦ * CG * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]

/-- Vertical integrability of `Φ(1 - s) * logDeriv (heckeGammaFactor ψ)` on `Re s = a` (`a > 0`). -/
theorem integrable_one_sub_mul_logDeriv_heckeGammaFactor_vertical
    (ψ : PrimitiveRayClassCharacter K) {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) {a : ℝ}
    (ha : 0 < a) :
    Integrable (fun t : ℝ ↦
      Φ (1 - ((a : ℂ) + (t : ℂ) * I)) *
        logDeriv (heckeGammaFactor ψ) ((a : ℂ) + (t : ℂ) * I)) :=
  integrable_mul_logDeriv_heckeGammaFactor_vertical ψ hΦ.one_sub ha

/-- Vertical integrability of `Φ * logDeriv (completedHeckeL ψ)` on `Re s = a` for `a > 1`. -/
theorem integrable_mul_logDeriv_completedHeckeL_vertical (ψ : PrimitiveRayClassCharacter K)
    {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) {a : ℝ} (ha : 1 < a) :
    Integrable (fun t : ℝ ↦
      Φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (completedHeckeL ψ) ((a : ℂ) + (t : ℂ) * I)) := by
  have heq : (fun t : ℝ ↦
      Φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (completedHeckeL ψ) ((a : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ ↦
        ((Real.log (analyticConductor ψ) : ℂ) / 2) * Φ ((a : ℂ) + (t : ℂ) * I) +
        Φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (heckeGammaFactor ψ) ((a : ℂ) + (t : ℂ) * I) +
        Φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I) := by
    funext t
    rw [logDeriv_completedHeckeL_eq_of_one_lt_re ψ (by simp [ha])]
    ring
  rw [heq]
  exact (((hΦ.integrable_vertical a).const_mul _).add
    (integrable_mul_logDeriv_heckeGammaFactor_vertical ψ hΦ (by linarith))).add
    (integrable_mul_logDeriv_heckeL_vertical ψ hΦ ha)

/-- Vertical integrability of `Φ * logDeriv (completedHeckeL ψ)` on `Re s = 1 - a` (`a > 1`). -/
theorem integrable_mul_logDeriv_completedHeckeL_vertical_one_sub
    (ψ : PrimitiveRayClassCharacter K) {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) {a : ℝ}
    (ha : 1 < a) :
    Integrable (fun t : ℝ ↦
      Φ (((1 - a : ℝ) : ℂ) + (t : ℂ) * I) *
        logDeriv (completedHeckeL ψ) (((1 - a : ℝ) : ℂ) + (t : ℂ) * I)) := by
  have hint := (integrable_mul_logDeriv_completedHeckeL_vertical ψ⁻¹ hΦ.one_sub ha).neg.comp_neg
  refine hint.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp [Function.comp_def]
  have hs0 : (a : ℂ) + ((-t : ℝ) : ℂ) * I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hs1 : (a : ℂ) + ((-t : ℝ) : ℂ) * I ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hξ : entireHeckeL ψ⁻¹ ((a : ℂ) + ((-t : ℝ) : ℂ) * I) ≠ 0 :=
    entireHeckeL_ne_zero_of_one_le_re ψ⁻¹ (by simp; linarith)
  have h1s : 1 - ((a : ℂ) + ((-t : ℝ) : ℂ) * I) = ((1 - a : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  have hfe := logDeriv_completedHeckeL_one_sub ψ hs0 hs1 hξ
  rw [h1s] at hfe
  rw [h1s, hfe]
  ring

/-- Helper: `logConductorHeight ψ T ≤ (1 + |T|) * logConductorHeight ψ 0`. -/
private theorem logConductorHeight_le_mul_zero (ψ : PrimitiveRayClassCharacter K) (T : ℝ) :
    logConductorHeight ψ T ≤ (1 + |T|) * logConductorHeight ψ 0 := by
  rw [logConductorHeight_def, logConductorHeight_def, abs_zero, zero_add]
  have hlogD : 0 ≤ Real.log (analyticConductor ψ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
  have hdeg : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := one_lt_log_four.le
  have hlogT : Real.log (|T| + 4) ≤ (1 + |T|) * Real.log 4 := by
    have hmul : |T| + 4 ≤ 4 * (1 + |T|) := by linarith [abs_nonneg T]
    have h1 : Real.log (|T| + 4) ≤ Real.log (4 * (1 + |T|)) :=
      Real.log_le_log (by positivity) hmul
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 : Real.log (1 + |T|) ≤ |T| := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + |T| by positivity)
      linarith
    nlinarith [abs_nonneg T]
  nlinarith [abs_nonneg T]

/-! ### 4. Asymptotic Residue Formula and Folded Formula for `completedHeckeL ψ` -/

/-- **Asymptotic Residue Formula for `completedHeckeL ψ`** (Equation B.4.2.2):
for every `PrimitiveRayClassCharacter K`, every vertical-strip Schwartz function `Φ`, and every
`a > 1`, the difference of the vertical integrals along `Re s = a` and `Re s = 1 - a` equals
`-δ_ψ (Φ 0 + Φ 1) + ∑' ρ, m_ψ(ρ) * Φ ρ`. -/
theorem asymptotic_residue_formula_completedHeckeL (ψ : PrimitiveRayClassCharacter K)
    {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) {a : ℝ} (ha : 1 < a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) *
          logDeriv (completedHeckeL ψ) ((a : ℂ) + (t : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, Φ (((1 - a : ℝ) : ℂ) + (t : ℂ) * I) *
          logDeriv (completedHeckeL ψ) (((1 - a : ℝ) : ℂ) + (t : ℂ) * I)) =
      -(@ite ℂ (ψ = 1) (Classical.propDecidable _) (Φ 0 + Φ 1) 0) +
        ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * Φ ρ := by
  classical
  -- Step 1: Choose zero-avoiding horizontal heights `t_hi n ∈ [n+1, n+2]` and
  -- `t_lo n ∈ [-(n+2), -(n+1)]` via `exists_im_mem_Icc_norm_logDeriv_heckeL_le`.
  have hhi_ex : ∀ n : ℕ, ∃ t : ℝ, ((n : ℝ) + 1) ≤ t ∧ t ≤ ((n : ℝ) + 1) + 1 ∧
      ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
        entireHeckeL ψ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧
        ‖logDeriv (heckeL ψ) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          2000000 * (logConductorHeight ψ ((n : ℝ) + 1)) ^ 2 := fun n ↦
    exists_im_mem_Icc_norm_logDeriv_heckeL_le ψ (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hlo_ex : ∀ n : ℕ, ∃ t : ℝ, -((n : ℝ) + 2) ≤ t ∧ t ≤ -((n : ℝ) + 2) + 1 ∧
      ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
        entireHeckeL ψ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧
        ‖logDeriv (heckeL ψ) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          2000000 * (logConductorHeight ψ (-((n : ℝ) + 2))) ^ 2 := fun n ↦
    exists_im_mem_Icc_norm_logDeriv_heckeL_le ψ (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  choose t_hi hhi_lo hhi_hi hhi_bd using hhi_ex
  choose t_lo hlo_lo hlo_hi hlo_bd using hlo_ex
  -- Step 2: Uniform horizontal bound on `logDeriv (completedHeckeL ψ)` across `[1 - a, a]`.
  obtain ⟨CL_right, hCL_right0, hCL_right⟩ :=
    exists_norm_logDeriv_heckeL_le_of_one_lt ψ (a := 3 / 2) (by norm_num)
  obtain ⟨CL_left, hCL_left0, hCL_left⟩ :=
    exists_norm_logDeriv_heckeL_le_of_one_lt ψ⁻¹ (a := 3 / 2) (by norm_num)
  obtain ⟨CG_right, hCG_right0, hCG_right⟩ :=
    exists_norm_logDeriv_heckeGammaFactor_le_strip ψ (a₀ := 3 / 2) (b₀ := max a 3)
      (by norm_num) (le_trans (by norm_num) (le_max_right a 3))
  obtain ⟨CG_left, hCG_left0, hCG_left⟩ :=
    exists_norm_logDeriv_heckeGammaFactor_le_strip ψ⁻¹ (a₀ := 3 / 2) (b₀ := max a 3)
      (by norm_num) (le_trans (by norm_num) (le_max_right a 3))
  set logD : ℝ := Real.log (analyticConductor ψ)
  have hlogD0 : 0 ≤ logD := Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
  have hlogD_norm : ‖(logD : ℂ) / 2‖ = logD / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogD0, Complex.norm_two]
  -- Helper: bound `‖logDeriv (completedHeckeL ψ) (σ + t * I)‖` for `σ ∈ [1 - a, a]`, `|t| ≥ 1`,
  -- given a bound on `logDeriv (heckeL ψ)` on `[-1/2, 3]`.
  have h_horiz_pt : ∀ (t T_ref : ℝ), 1 ≤ |t| →
      (∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
        entireHeckeL ψ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧
        ‖logDeriv (heckeL ψ) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          2000000 * (logConductorHeight ψ T_ref) ^ 2) →
      ∀ σ : ℝ, 1 - a ≤ σ → σ ≤ a →
        ‖logDeriv (completedHeckeL ψ) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          2000000 * (logConductorHeight ψ T_ref) ^ 2 +
            (Module.finrank ℚ K : ℝ) * (25 * Real.log (|t| + 4) + 1) +
            logD / 2 + CL_right + CL_left +
            (CG_right + CG_left) * (Real.log (|t| + 4) + 1) := by
    intro t T_ref ht1 hmid σ hσ_lo hσ_hi
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hlogt0 : 0 ≤ Real.log (|t| + 4) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hLref0 : 0 ≤ logConductorHeight ψ T_ref := by linarith [one_lt_logConductorHeight ψ T_ref]
    by_cases h1 : -(1 / 2 : ℝ) ≤ σ ∧ σ ≤ 3
    · have hs_norm : 1 ≤ ‖s‖ := ht1.trans (hs_im ▸ Complex.abs_im_le_norm s)
      have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
      have hs1_norm : 1 ≤ ‖s - 1‖ :=
        ht1.trans (by simpa [s] using Complex.abs_im_le_norm (s - 1))
      have hs1 : s ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
      have hs_nat : ∀ k : ℕ, s ≠ -(k : ℂ) := fun k hk ↦ by
        have him := congrArg Complex.im hk
        simp only [hs_im, Complex.neg_im, Complex.natCast_im, neg_zero] at him
        rw [him, abs_zero] at ht1; linarith
      obtain ⟨hξ, hL⟩ := hmid σ h1.1 h1.2
      rw [logDeriv_completedHeckeL_eq_logDeriv_entireHeckeL ψ hs0 hs1 hξ,
        logDeriv_entireHeckeL_eq_logDeriv_heckeL ψ hξ hs_nat (Or.inr hs1)]
      have hsimpl : logDeriv (heckeL ψ) s +
            (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) +
            (logD : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s -
            (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) =
          logDeriv (heckeL ψ) s + (logD : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s := by ring
      rw [hsimpl]
      have hΓ := norm_logDeriv_heckeGammaFactor_le ψ (s := s) (by linarith) (by linarith) hs0
      rw [hs_im] at hΓ
      have hinv : ‖s‖⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hs_norm
      have hΓ' : ‖logDeriv (heckeGammaFactor ψ) s‖ ≤
          (Module.finrank ℚ K : ℝ) * (25 * Real.log (|t| + 4) + 1) :=
        hΓ.trans (by gcongr)
      have htri : ‖logDeriv (heckeL ψ) s + (logD : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s‖ ≤
          ‖logDeriv (heckeL ψ) s‖ + logD / 2 + ‖logDeriv (heckeGammaFactor ψ) s‖ := by
        rw [← hlogD_norm]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      nlinarith
    · push Not at h1
      by_cases hgt : 3 < σ
      · rw [logDeriv_completedHeckeL_eq_of_one_lt_re ψ (by simp [s]; linarith)]
        have hL := hCL_right s (by simp [s]; linarith)
        have hΓ := hCG_right s (by simp [s]; linarith)
          (by rw [hs_re]; exact hσ_hi.trans (le_max_left a 3))
        rw [hs_im] at hΓ
        have htri : ‖(logD : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s + logDeriv (heckeL ψ) s‖ ≤
            logD / 2 + ‖logDeriv (heckeGammaFactor ψ) s‖ + ‖logDeriv (heckeL ψ) s‖ := by
          rw [← hlogD_norm]
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]
      · push Not at hgt
        have hlt : σ < -(1 / 2 : ℝ) := by
          by_contra hge; push Not at hge; exact absurd hgt (not_le.mpr (h1 hge))
        have h1s_re : 3 / 2 < (1 - s).re := by simp [s]; linarith
        have h1s_le : (1 - s).re ≤ max a 3 := by
          simp only [Complex.sub_re, Complex.one_re, hs_re]
          linarith [le_max_left a 3]
        have hs0 : 1 - s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
        have hs1 : 1 - s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
        have hξ : entireHeckeL ψ⁻¹ (1 - s) ≠ 0 :=
          entireHeckeL_ne_zero_of_one_le_re ψ⁻¹ (by linarith)
        have hfe := logDeriv_completedHeckeL_one_sub ψ hs0 hs1 hξ
        rw [sub_sub_cancel] at hfe
        rw [hfe, norm_neg, logDeriv_completedHeckeL_eq_of_one_lt_re ψ⁻¹ (by linarith)]
        have hL := hCL_left (1 - s) h1s_re.le
        have hΓ := hCG_left (1 - s) h1s_re.le h1s_le
        have h1s_im : |(1 - s).im| = |t| := by simp [s]
        rw [h1s_im] at hΓ
        have hDinv : analyticConductor ψ⁻¹ = analyticConductor ψ := analyticConductor_inv ψ
        rw [hDinv]
        have htri : ‖(logD : ℂ) / 2 + logDeriv (heckeGammaFactor ψ⁻¹) (1 - s) +
            logDeriv (heckeL ψ⁻¹) (1 - s)‖ ≤
            logD / 2 + ‖logDeriv (heckeGammaFactor ψ⁻¹) (1 - s)‖ +
              ‖logDeriv (heckeL ψ⁻¹) (1 - s)‖ := by
          rw [← hlogD_norm]
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]
  -- Step 3: Show horizontal integrals vanish as `n → ∞` using `hΦ` decay `m = 4`.
  obtain ⟨CΦ, hCΦ0, hCΦ⟩ := hΦ.2 (1 - a) a 4
  set L₀ : ℝ := logConductorHeight ψ 0
  have hL₀_gt : 1 < L₀ := one_lt_logConductorHeight ψ 0
  set K_const : ℝ := 2000000 * (3 * L₀) ^ 2 +
    (Module.finrank ℚ K : ℝ) * 26 + logD / 2 + CL_right + CL_left + (CG_right + CG_left) * 2
  have hK0 : 0 ≤ K_const := by positivity
  have hhoriz_vanish : ∀ (t_seq T_seq : ℕ → ℝ),
      (∀ n : ℕ, (n : ℝ) + 1 ≤ |t_seq n| ∧ |t_seq n| ≤ (n : ℝ) + 2 ∧
        logConductorHeight ψ (T_seq n) ≤ 3 * ((n : ℝ) + 1) * L₀ ∧
        ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
          entireHeckeL ψ ((σ : ℂ) + (t_seq n : ℂ) * I) ≠ 0 ∧
          ‖logDeriv (heckeL ψ) ((σ : ℂ) + (t_seq n : ℂ) * I)‖ ≤
            2000000 * (logConductorHeight ψ (T_seq n)) ^ 2) →
      Tendsto (fun n : ℕ ↦ ∫ x in (1 - a)..a,
        Φ ((x : ℂ) + (t_seq n : ℂ) * I) *
          logDeriv (completedHeckeL ψ) ((x : ℂ) + (t_seq n : ℂ) * I)) atTop (𝓝 0) := by
    intro t_seq T_seq hseq
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖∫ x in (1 - a)..a,
          Φ ((x : ℂ) + (t_seq n : ℂ) * I) *
            logDeriv (completedHeckeL ψ) ((x : ℂ) + (t_seq n : ℂ) * I)‖ ≤
        (CΦ * (K_const * 6) * |a - (1 - a)|) * (((n : ℝ) + 1) ^ 2)⁻¹ := fun n ↦ by
      obtain ⟨ht_lo, ht_hi, hLT, hmid⟩ := hseq n
      have ht1 : 1 ≤ |t_seq n| := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlog_le : Real.log (|t_seq n| + 4) ≤ 6 * ((n : ℝ) + 1) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < |t_seq n| + 4 by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hseg : ‖∫ x in (1 - a)..a,
            Φ ((x : ℂ) + (t_seq n : ℂ) * I) *
              logDeriv (completedHeckeL ψ) ((x : ℂ) + (t_seq n : ℂ) * I)‖ ≤
          ((CΦ / ((n : ℝ) + 1) ^ 4) * (K_const * 6 * ((n : ℝ) + 1) ^ 2)) * |a - (1 - a)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        rw [uIoc_of_le (by linarith : 1 - a ≤ a)] at hx
        rw [norm_mul]
        have h1 : ‖Φ ((x : ℂ) + (t_seq n : ℂ) * I)‖ ≤ CΦ / ((n : ℝ) + 1) ^ 4 := by
          have h0 := hCΦ ((x : ℂ) + (t_seq n : ℂ) * I) (by simp; linarith [hx.1])
            (by simpa using hx.2)
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
            Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add] at h0
          have hpow : ((n : ℝ) + 1) ^ 4 ≤ (1 + |t_seq n|) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
          exact h0.trans (div_le_div_of_nonneg_left hCΦ0 (by positivity) hpow)
        have h2 := h_horiz_pt (t_seq n) (T_seq n) ht1 hmid x hx.1.le hx.2
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hn1_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have hsq_L : (logConductorHeight ψ (T_seq n)) ^ 2 ≤ (3 * L₀) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
          have hpos : 0 ≤ logConductorHeight ψ (T_seq n) := by
            linarith [one_lt_logConductorHeight ψ (T_seq n)]
          nlinarith
        have h2' : ‖logDeriv (completedHeckeL ψ) ((x : ℂ) + (t_seq n : ℂ) * I)‖ ≤
            K_const * 6 * ((n : ℝ) + 1) ^ 2 := by
          refine h2.trans ?_
          dsimp only [K_const]
          have hlog_nn : 0 ≤ Real.log (|t_seq n| + 4) :=
            Real.log_nonneg (by linarith [abs_nonneg (t_seq n)])
          have hdeg_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact mul_le_mul h1 h2' (norm_nonneg _) (by positivity)
      refine hseg.trans_eq ?_
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    have h0 : Tendsto (fun n : ℕ ↦ (CΦ * (K_const * 6) * |a - (1 - a)|) *
        (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
      simpa [one_div, inv_pow] using ht.const_mul (CΦ * (K_const * 6) * |a - (1 - a)|)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd h0
  have hhoriz_hi := hhoriz_vanish t_hi (fun n ↦ (n : ℝ) + 1) fun n ↦ by
    have hpos : 0 < t_hi n := by linarith [hhi_lo n, Nat.cast_nonneg (α := ℝ) n]
    refine ⟨by rw [abs_of_pos hpos]; exact hhi_lo n,
      by rw [abs_of_pos hpos]; linarith [hhi_hi n], ?_, hhi_bd n⟩
    have h := logConductorHeight_le_mul_zero ψ ((n : ℝ) + 1)
    rw [abs_of_pos (by positivity)] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hhoriz_lo := hhoriz_vanish t_lo (fun n ↦ -((n : ℝ) + 2)) fun n ↦ by
    have hneg : t_lo n < 0 := by linarith [hlo_hi n, Nat.cast_nonneg (α := ℝ) n]
    refine ⟨by rw [abs_of_neg hneg]; linarith [hlo_hi n],
      by rw [abs_of_neg hneg]; linarith [hlo_lo n], ?_, hlo_bd n⟩
    rw [logConductorHeight_neg]
    have h := logConductorHeight_le_mul_zero ψ ((n : ℝ) + 2)
    rw [abs_of_pos (by positivity)] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  -- Step 4: Apply `asymptotic_residue_theorem_strip` with pole set `P = {0, 1} ∪ {ρ | m_ψ(ρ) ≠ 0}`.
  set Z : Set ℂ := {ρ : ℂ | heckeZeroMult ψ ρ ≠ 0}
  set P : Set ℂ := insert (0 : ℂ) (insert (1 : ℂ) Z)
  have hP_strip : P ⊆ {s : ℂ | 1 - a < s.re ∧ s.re < a} := by
    intro s hs
    rcases hs with rfl | rfl | hsZ
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hsZ
      exact ⟨by linarith, by linarith⟩
  have hP_fin : ∀ R : ℝ, (P ∩ {s : ℂ | |s.im| ≤ R}).Finite := fun R ↦ by
    have hZ : (Z ∩ {s : ℂ | |s.im| ≤ R}).Finite := by
      have h0 := finite_heckeZeroMult_ne_zero_im_le ψ 0 R
      refine h0.subset fun s ⟨hsZ, hsim⟩ ↦ ?_
      exact ⟨hsZ, by simpa using hsim⟩
    refine ((hZ.insert (1 : ℂ)).insert (0 : ℂ)).subset fun s ⟨hsP, hsim⟩ ↦ ?_
    rcases hsP with rfl | rfl | hsZ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hsZ, hsim⟩)
  have hdiff : DifferentiableOn ℂ (fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s)
      ((Set.Ioo (1 - a - 1) (a + 1) ×ℂ Set.univ) \ P) := fun s ⟨_, hsP⟩ ↦ by
    have hs0 : s ≠ 0 := fun h ↦ hsP (Or.inl h)
    have hs1 : s ≠ 1 := fun h ↦ hsP (Or.inr (Or.inl h))
    have hξ : entireHeckeL ψ s ≠ 0 := fun h0 ↦
      hsP (Or.inr (Or.inr ((heckeZeroMult_ne_zero_iff ψ s).mpr h0)))
    exact ((hΦ.1 s).mul
      (differentiableAt_logDeriv_completedHeckeL ψ hs0 hs1 hξ)).differentiableWithinAt
  have hmero : ∀ p ∈ P, MeromorphicAt (fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s) p := by
    intro p hp
    rcases hp with rfl | rfl | hpZ
    · exact (meromorphicAt_and_residue_mul_logDeriv_completedHeckeL_zero ψ hΦ.1).1
    · exact (meromorphicAt_and_residue_mul_logDeriv_completedHeckeL_one ψ hΦ.1).1
    · exact (meromorphicAt_and_residue_mul_logDeriv_completedHeckeL_nontrivial_zero ψ hΦ.1 hpZ).1
  have havoid : ∀ n : ℕ, ∀ p ∈ P, p.im ≠ t_lo n ∧ p.im ≠ t_hi n := by
    intro n p hp
    have ht_lo_neg : t_lo n ≤ -1 := by linarith [hlo_hi n, Nat.cast_nonneg (α := ℝ) n]
    have ht_hi_pos : 1 ≤ t_hi n := by linarith [hhi_lo n, Nat.cast_nonneg (α := ℝ) n]
    rcases hp with rfl | rfl | hpZ
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hpZ
      have hξ0 : entireHeckeL ψ p = 0 := (heckeZeroMult_ne_zero_iff ψ p).mp hpZ
      constructor
      · intro heq
        have hpeq : p = (p.re : ℂ) + (t_lo n : ℂ) * I := by apply Complex.ext <;> simp [heq]
        rw [hpeq] at hξ0
        exact (hlo_bd n p.re (by linarith) (by linarith)).1 hξ0
      · intro heq
        have hpeq : p = (p.re : ℂ) + (t_hi n : ℂ) * I := by apply Complex.ext <;> simp [heq]
        rw [hpeq] at hξ0
        exact (hhi_bd n p.re (by linarith) (by linarith)).1 hξ0
  have hsum_Z := summable_heckeZeroMult_mul_of_isVerticalStripSchwartz ψ hΦ
  have hres_P : ∀ p : P, TauCeti.Contour.residue (fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s) p =
      (if (p : ℂ) = 0 then @ite ℂ (ψ = 1) (Classical.propDecidable _) (-Φ 0) 0
       else if (p : ℂ) = 1 then @ite ℂ (ψ = 1) (Classical.propDecidable _) (-Φ 1) 0
       else (heckeZeroMult ψ p : ℂ) * Φ p) := fun p ↦ by
    rcases p.2 with h0 | h1 | hpZ
    · rw [h0]; simp only [↓reduceIte]
      exact (meromorphicAt_and_residue_mul_logDeriv_completedHeckeL_zero ψ hΦ.1).2
    · rw [h1]; simp only [one_ne_zero, ↓reduceIte]
      exact (meromorphicAt_and_residue_mul_logDeriv_completedHeckeL_one ψ hΦ.1).2
    · have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hpZ
      have hp0 : (p : ℂ) ≠ 0 := fun h ↦ by simp [h] at hre
      have hp1 : (p : ℂ) ≠ 1 := fun h ↦ by simp [h] at hre
      simp only [hp0, hp1, ↓reduceIte]
      exact (meromorphicAt_and_residue_mul_logDeriv_completedHeckeL_nontrivial_zero ψ hΦ.1 hpZ).2
  have hsum_P : Summable (fun p : P ↦
      TauCeti.Contour.residue (fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s) p) := by
    have hZ_sub : Summable (fun p : P ↦ (heckeZeroMult ψ p : ℂ) * Φ p) :=
      hsum_Z.comp_injective Subtype.val_injective
    have hfin_diff : Set.Finite {p : P |
        TauCeti.Contour.residue (fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s) p ≠
          (heckeZeroMult ψ p : ℂ) * Φ p} := by
      refine (Set.Finite.insert (⟨0, Or.inl rfl⟩ : P)
        (Set.finite_singleton (⟨1, Or.inr (Or.inl rfl)⟩ : P))).subset fun p hp ↦ ?_
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Subtype.ext_iff] at hnot
      have hval := hres_P p
      simp only [hnot.1, hnot.2, ↓reduceIte] at hval
      exact hp hval
    exact hZ_sub.congr_cofinite (by
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      exact hfin_diff.subset fun p hp ↦ fun h ↦ hp h.symm)
  have hlo_bot : Tendsto t_lo atTop atBot :=
    tendsto_atBot_mono hlo_hi
      ((tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atBot_add tendsto_const_nhds)
  have hhi_top : Tendsto t_hi atTop atTop :=
    tendsto_atTop_mono hhi_lo (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmain := asymptotic_residue_theorem_strip (a := 1 - a) (b := a) (a' := 1 - a - 1)
    (b' := a + 1) (by linarith) (by linarith) (by linarith) hP_strip hP_fin hdiff hmero
    (integrable_mul_logDeriv_completedHeckeL_vertical_one_sub ψ hΦ ha)
    (integrable_mul_logDeriv_completedHeckeL_vertical ψ hΦ ha)
    hlo_bot hhi_top
    (fun n ↦ by linarith [hlo_hi n, hhi_lo n, Nat.cast_nonneg (α := ℝ) n])
    havoid hhoriz_hi hhoriz_lo hsum_P
  rw [hmain]
  -- Evaluate `∑' p : P, residue g p` by splitting off `{0, 1}` from `P`.
  let e0 : P := ⟨0, Or.inl rfl⟩
  let e1 : P := ⟨1, Or.inr (Or.inl rfl)⟩
  have he01 : e0 ≠ e1 := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  let S01 : Finset P := {e0, e1}
  have hsplit := hsum_P.sum_add_tsum_compl (s := S01)
  have hfin_sum : ∑ p ∈ S01,
        TauCeti.Contour.residue (fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s) p =
      -(@ite ℂ (ψ = 1) (Classical.propDecidable _) (Φ 0 + Φ 1) 0) := by
    dsimp only [S01]
    rw [Finset.sum_pair he01, hres_P e0, hres_P e1]
    simp only [e0, e1, ↓reduceIte, one_ne_zero]
    split_ifs <;> ring
  have htsum_compl : ∑' p : ↑((S01 : Set P)ᶜ),
        TauCeti.Contour.residue (fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s) p.1 =
      ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * Φ ρ := by
    have hcomp_eq : ∀ p : ↑((S01 : Set P)ᶜ),
        TauCeti.Contour.residue (fun s ↦ Φ s * logDeriv (completedHeckeL ψ) s) p.1 =
          (heckeZeroMult ψ p.1.1 : ℂ) * Φ p.1.1 := fun p ↦ by
      have hp0 : (p.1 : ℂ) ≠ 0 := fun h ↦ p.2 (by simp [S01, e0, Subtype.ext_iff, h])
      have hp1 : (p.1 : ℂ) ≠ 1 := fun h ↦ p.2 (by simp [S01, e1, Subtype.ext_iff, h])
      rw [hres_P p.1]; simp [hp0, hp1]
    simp_rw [hcomp_eq]
    have hinj : Function.Injective (fun p : ↑((S01 : Set P)ᶜ) ↦ (p.1 : ℂ)) :=
      Subtype.val_injective.comp Subtype.val_injective
    refine (tsum_eq_tsum_of_ne_zero_bij (fun p ↦ (p.1.1 : ℂ)) ?_ ?_ ?_).symm
    · intro x y h; exact Subtype.ext (hinj h)
    · intro ρ hρ
      have hm : heckeZeroMult ψ ρ ≠ 0 := fun h0 ↦ hρ (by dsimp only; rw [h0]; simp)
      have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
      have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hre
      have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre
      exact ⟨⟨⟨⟨ρ, Or.inr (Or.inr hm)⟩, by simp [S01, e0, e1, Subtype.ext_iff, hρ0, hρ1]⟩, hρ⟩, rfl⟩
    · intro _; rfl
  rw [← hsplit, hfin_sum, htsum_compl]

/-- **Folded Asymptotic Residue Formula** (Equation B.4.2.4):
using `logDeriv (completedHeckeL ψ) (1 - s) = -logDeriv (completedHeckeL ψ⁻¹) s` and
decomposing `completedHeckeL` on `Re s = a > 1` separates the conductor, finite, and gamma terms. -/
theorem folded_asymptotic_residue_formula_completedHeckeL (ψ : PrimitiveRayClassCharacter K)
    {Φ : ℂ → ℂ} (hΦ : IsVerticalStripSchwartz Φ) {a : ℝ} (ha : 1 < a) :
    -(@ite ℂ (ψ = 1) (Classical.propDecidable _) (Φ 0 + Φ 1) 0) +
      ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * Φ ρ =
    ((Real.log (analyticConductor ψ) : ℂ) / 2) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I)) +
       ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, Φ (1 - ((a : ℂ) + (t : ℂ) * I)))) +
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * I) * logDeriv (heckeL ψ) ((a : ℂ) + (t : ℂ) * I)) +
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, Φ (1 - ((a : ℂ) + (t : ℂ) * I)) *
        logDeriv (heckeL ψ⁻¹) ((a : ℂ) + (t : ℂ) * I)) +
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, (Φ ((a : ℂ) + (t : ℂ) * I) + Φ (1 - ((a : ℂ) + (t : ℂ) * I))) *
        logDeriv (heckeGammaFactor ψ) ((a : ℂ) + (t : ℂ) * I)) := by
  rw [← asymptotic_residue_formula_completedHeckeL ψ hΦ ha]
  have hsplit : ∀ (χ : PrimitiveRayClassCharacter K) (Ψ : ℂ → ℂ), IsVerticalStripSchwartz Ψ →
      ∫ t : ℝ, Ψ ((a : ℂ) + (t : ℂ) * I) * logDeriv (completedHeckeL χ) ((a : ℂ) + (t : ℂ) * I) =
      ((Real.log (analyticConductor χ) : ℂ) / 2) * (∫ t : ℝ, Ψ ((a : ℂ) + (t : ℂ) * I)) +
      (∫ t : ℝ, Ψ ((a : ℂ) + (t : ℂ) * I) *
        logDeriv (heckeGammaFactor χ) ((a : ℂ) + (t : ℂ) * I)) +
      (∫ t : ℝ, Ψ ((a : ℂ) + (t : ℂ) * I) * logDeriv (heckeL χ) ((a : ℂ) + (t : ℂ) * I)) :=
    fun χ Ψ hΨ ↦ by
      let s : ℝ → ℂ := fun t ↦ (a : ℂ) + (t : ℂ) * I
      let f1 : ℝ → ℂ := fun t ↦ ((Real.log (analyticConductor χ) : ℂ) / 2) * Ψ (s t)
      let f2 : ℝ → ℂ := fun t ↦ Ψ (s t) * logDeriv (heckeGammaFactor χ) (s t)
      let f3 : ℝ → ℂ := fun t ↦ Ψ (s t) * logDeriv (heckeL χ) (s t)
      have hpt : (fun t : ℝ ↦ Ψ (s t) * logDeriv (completedHeckeL χ) (s t)) =
          fun t ↦ (f1 + f2) t + f3 t := funext fun t ↦ by
        dsimp [f1, f2, f3, s]
        rw [logDeriv_completedHeckeL_eq_of_one_lt_re χ (by simp [ha])]; ring
      have hi1 : Integrable f1 := (hΨ.integrable_vertical a).const_mul _
      have hi2 : Integrable f2 :=
        integrable_mul_logDeriv_heckeGammaFactor_vertical χ hΨ (by linarith)
      have hi3 : Integrable f3 := integrable_mul_logDeriv_heckeL_vertical χ hΨ ha
      rw [hpt, integral_add (hi1.add hi2) hi3]
      change (∫ t : ℝ, f1 t + f2 t) + ∫ t : ℝ, f3 t = _
      rw [integral_add hi1 hi2]; simp only [f1, f2, f3, s, integral_const_mul]
  have hleft_fold :
      -(∫ t : ℝ, Φ (((1 - a : ℝ) : ℂ) + (t : ℂ) * I) *
          logDeriv (completedHeckeL ψ) (((1 - a : ℝ) : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, Φ (1 - ((a : ℂ) + (t : ℂ) * I)) *
        logDeriv (completedHeckeL ψ⁻¹) ((a : ℂ) + (t : ℂ) * I) := by
    rw [← integral_neg_eq_self, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hs0 : (a : ℂ) + t * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hs1 : (a : ℂ) + t * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hξ : entireHeckeL ψ⁻¹ ((a : ℂ) + t * I) ≠ 0 :=
      entireHeckeL_ne_zero_of_one_le_re ψ⁻¹ (by simp; linarith)
    have h1s : ((1 - a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = 1 - ((a : ℂ) + t * I) := by push_cast; ring
    rw [h1s, logDeriv_completedHeckeL_one_sub ψ hs0 hs1 hξ]; ring
  have hsplit_ψ := hsplit ψ Φ hΦ
  have hsplit_ψinv := hsplit ψ⁻¹ (fun s ↦ Φ (1 - s)) hΦ.one_sub
  rw [analyticConductor_inv,
    show heckeGammaFactor ψ⁻¹ = heckeGammaFactor ψ from funext (heckeGammaFactor_inv ψ)]
    at hsplit_ψinv
  have hgam_add :
      (∫ t : ℝ, Φ ((a : ℂ) + t * I) * logDeriv (heckeGammaFactor ψ) ((a : ℂ) + t * I)) +
      (∫ t : ℝ, Φ (1 - ((a : ℂ) + t * I)) * logDeriv (heckeGammaFactor ψ) ((a : ℂ) + t * I)) =
      ∫ t : ℝ, (Φ ((a : ℂ) + t * I) + Φ (1 - ((a : ℂ) + t * I))) *
        logDeriv (heckeGammaFactor ψ) ((a : ℂ) + t * I) := by
    rw [← integral_add (integrable_mul_logDeriv_heckeGammaFactor_vertical ψ hΦ (by linarith))
      (integrable_one_sub_mul_logDeriv_heckeGammaFactor_vertical ψ hΦ (by linarith))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hsub_add : ∀ c x y : ℂ, c * x - c * y = c * x + c * (-y) := fun _ _ _ ↦ by ring
  rw [hsub_add, hleft_fold, hsplit_ψ, hsplit_ψinv, ← hgam_add]; ring

end TauCeti.LFunctions
end
end
