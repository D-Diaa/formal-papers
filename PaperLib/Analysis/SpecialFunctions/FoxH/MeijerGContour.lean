/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# The Meijer $G$-Function via Mellin--Barnes Contour Integrals

This module develops the vertical-line Mellin--Barnes theory of the Meijer $G$-function
$$G_{p,q}^{m,n}\!\left(z \;\middle|\;
  \begin{matrix} a_1,\dots,a_n ; a_{n+1},\dots,a_p \\
  b_1,\dots,b_m ; b_{m+1},\dots,b_q \end{matrix}\right)$$
represented by four complex parameter lists `(an ap bm bq : List ℂ)`:

* `an = [a₁, …, aₙ]` contributing numerator factors `∏_{a ∈ an} Γ(1 - a + s)`,
* `ap = [a_{n+1}, …, aₚ]` contributing denominator factors `∏_{a ∈ ap} Γ(a - s)`,
* `bm = [b₁, …, bₘ]` contributing numerator factors `∏_{b ∈ bm} Γ(b - s)`,
* `bq = [b_{m+1}, …, b_q]` contributing denominator factors `∏_{b ∈ bq} Γ(1 - b + s)`.

## Main declarations

* `Complex.meijerGLineKernel`, `Complex.meijerGIntegrand`, `Complex.MeijerGSeparates`,
  `Complex.meijerGLine`, `Complex.meijerGLineAbscissa`, `Complex.meijerGContour`: Mellin--Barnes
  kernel, integrand, pole-separation predicate, vertical-line integral, canonical separating
  abscissa, and abscissa-selected Meijer $G$-function.
* `Complex.meijerGSeparates_meijerGLineAbscissa`: whenever a separating abscissa exists,
  `meijerGLineAbscissa an bm` separates `an` and `bm`.
* `Complex.integrable_meijerGIntegrand_of_pos`: vertical Bochner integrability under
  `MeijerGSeparates an bm σ`, `ap.length + bq.length < an.length + bm.length`, and `0 < x`.
* `Complex.meijerGLine_eq_of_separates`, `Complex.meijerGContour_eq_meijerGLine`: invariance of the
  vertical Mellin--Barnes integral across all separating abscissae on `(0, ∞)`.
* `Complex.meijerGLine_inv`, `Complex.meijerGContour_inv`, `Complex.meijerGLine_mul_rpow`,
  `Complex.meijerGContour_mul_rpow`: reciprocal-argument inversion and power-shift identities
  (Gradshteyn--Ryzhik 9.31.2 and 9.31.5).
* `Complex.meijerGContour_exp_neg`, `Complex.meijerGContour_exp_neg_one`,
  `Complex.meijerGContour_one_add_rpow_neg`:
  closed-form evaluations $G_{0,1}^{1,0}(x \mid - ; 0) = e^{-x}$ and
  $G_{1,1}^{1,1}(x \mid 1 - a ; 0) = \Gamma(a)(1 + x)^{-a}$.
* `Complex.intervalIntegral_zero_rpow_mul_meijerGLine`,
  `Complex.intervalIntegral_rpow_mul_meijerGLine`: power-weighted interval integration formulas.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real Interval

namespace Complex

/-! ### Definitions and Canonical Separating Abscissa -/

section Definitions

/-- Mellin--Barnes Gamma ratio kernel for the Meijer $G$-function with parameter lists
`(an ap bm bq : List ℂ)`:
`(∏_{a ∈ an} Γ(1 - a + s) * ∏_{b ∈ bm} Γ(b - s)) /
  (∏_{a ∈ ap} Γ(a - s) * ∏_{b ∈ bq} Γ(1 - b + s))`. -/
noncomputable def meijerGLineKernel (an ap bm bq : List ℂ) (s : ℂ) : ℂ :=
  ((an.map fun a ↦ Gamma (1 - a + s)).prod * (bm.map fun b ↦ Gamma (b - s)).prod) /
    ((ap.map fun a ↦ Gamma (a - s)).prod * (bq.map fun b ↦ Gamma (1 - b + s)).prod)

theorem meijerGLineKernel_def (an ap bm bq : List ℂ) (s : ℂ) :
    meijerGLineKernel an ap bm bq s =
      ((an.map fun a ↦ Gamma (1 - a + s)).prod * (bm.map fun b ↦ Gamma (b - s)).prod) /
        ((ap.map fun a ↦ Gamma (a - s)).prod * (bq.map fun b ↦ Gamma (1 - b + s)).prod) := by rfl

/-- Mellin--Barnes integrand `meijerGLineKernel an ap bm bq s * z ^ s` of Meijer $G$. -/
noncomputable def meijerGIntegrand (an ap bm bq : List ℂ) (z s : ℂ) : ℂ :=
  meijerGLineKernel an ap bm bq s * z ^ s

theorem meijerGIntegrand_def (an ap bm bq : List ℂ) (z s : ℂ) :
    meijerGIntegrand an ap bm bq z s = meijerGLineKernel an ap bm bq s * z ^ s := by rfl

/-- Vertical-line pole-separation condition for the Mellin--Barnes contour `Re s = σ`: all poles of
`Γ(1 - a + s)` (`a ∈ an`) lie strictly left of `Re s = σ`, and all poles of `Γ(b - s)` (`b ∈ bm`)
lie strictly right of `Re s = σ`. -/
def MeijerGSeparates (an bm : List ℂ) (σ : ℝ) : Prop :=
  (∀ a ∈ an, a.re - 1 < σ) ∧ (∀ b ∈ bm, σ < b.re)

@[simp, grind =]
theorem meijerGSeparates_iff (an bm : List ℂ) (σ : ℝ) :
    MeijerGSeparates an bm σ ↔ (∀ a ∈ an, a.re - 1 < σ) ∧ (∀ b ∈ bm, σ < b.re) :=
  Iff.rfl

/-- Vertical Mellin--Barnes integral of the Meijer $G$-integrand along the line `Re s = σ`:
`(2 * π)⁻¹ * ∫ t : ℝ, meijerGIntegrand an ap bm bq z (σ + t * I)`. -/
noncomputable def meijerGLine (an ap bm bq : List ℂ) (σ : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, meijerGIntegrand an ap bm bq z ((σ : ℂ) + (t : ℂ) * I)

theorem meijerGLine_def (an ap bm bq : List ℂ) (σ : ℝ) (z : ℂ) :
    meijerGLine an ap bm bq σ z =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, meijerGIntegrand an ap bm bq z ((σ : ℂ) + (t : ℂ) * I) := by
  rfl

/-- Constructive canonical vertical abscissa separating `an` and `bm` whenever the separating strip
is nonempty. -/
noncomputable def meijerGLineAbscissa (an bm : List ℂ) : ℝ :=
  match an, bm with
  | [], [] => 0
  | [], b :: bs => bs.foldl (fun acc x ↦ min acc x.re) b.re - 1
  | a :: as, [] => as.foldl (fun acc x ↦ max acc (x.re - 1)) (a.re - 1) + 1
  | a :: as, b :: bs =>
      (as.foldl (fun acc x ↦ max acc (x.re - 1)) (a.re - 1) +
        bs.foldl (fun acc x ↦ min acc x.re) b.re) / 2

private lemma le_foldl_max_re_sub_one (l : List ℂ) (init : ℝ) :
    init ≤ l.foldl (fun acc x ↦ max acc (x.re - 1)) init ∧
      ∀ x ∈ l, x.re - 1 ≤ l.foldl (fun acc x ↦ max acc (x.re - 1)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ hx ↦ False.elim (List.not_mem_nil hx)⟩
  | cons c cs ih =>
    obtain ⟨h₀, hcs⟩ := ih (max init (c.re - 1))
    refine ⟨(le_max_left _ _).trans h₀, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (le_max_right _ _).trans h₀
    · exact hcs x hx'

private lemma foldl_max_re_sub_one_lt {l : List ℂ} {init σ : ℝ} (h₀ : init < σ)
    (hl : ∀ x ∈ l, x.re - 1 < σ) :
    l.foldl (fun acc x ↦ max acc (x.re - 1)) init < σ := by
  induction l generalizing init with
  | nil => exact h₀
  | cons c cs ih =>
    exact ih (max_lt h₀ (hl c List.mem_cons_self)) fun x hx ↦ hl x (List.mem_cons_of_mem c hx)

private lemma foldl_min_re_le (l : List ℂ) (init : ℝ) :
    l.foldl (fun acc x ↦ min acc x.re) init ≤ init ∧
      ∀ x ∈ l, l.foldl (fun acc x ↦ min acc x.re) init ≤ x.re := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ hx ↦ False.elim (List.not_mem_nil hx)⟩
  | cons c cs ih =>
    obtain ⟨h₀, hcs⟩ := ih (min init c.re)
    refine ⟨h₀.trans (min_le_left _ _), fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h₀.trans (min_le_right _ _)
    · exact hcs x hx'

private lemma lt_foldl_min_re {l : List ℂ} {init σ : ℝ} (h₀ : σ < init)
    (hl : ∀ x ∈ l, σ < x.re) :
    σ < l.foldl (fun acc x ↦ min acc x.re) init := by
  induction l generalizing init with
  | nil => exact h₀
  | cons c cs ih =>
    exact ih (lt_min h₀ (hl c List.mem_cons_self)) fun x hx ↦ hl x (List.mem_cons_of_mem c hx)

/-- Whenever `an` and `bm` admit at least one separating abscissa, `meijerGLineAbscissa an bm`
separates `an` and `bm`. -/
theorem meijerGSeparates_meijerGLineAbscissa {an bm : List ℂ}
    (h : ∃ σ, MeijerGSeparates an bm σ) :
    MeijerGSeparates an bm (meijerGLineAbscissa an bm) := by
  obtain ⟨σ, h_an, h_bm⟩ := h
  cases an with
  | nil =>
    cases bm with
    | nil => exact ⟨fun _ ha ↦ False.elim (List.not_mem_nil ha),
        fun _ hb ↦ False.elim (List.not_mem_nil hb)⟩
    | cons b bs =>
      obtain ⟨hb₀, hbs⟩ := foldl_min_re_le bs b.re
      refine ⟨fun _ ha ↦ False.elim (List.not_mem_nil ha), fun y hy ↦ ?_⟩
      dsimp only [meijerGLineAbscissa]
      rcases List.mem_cons.mp hy with rfl | hy'
      · linarith
      · linarith [hbs y hy']
  | cons a as =>
    cases bm with
    | nil =>
      obtain ⟨ha₀, has⟩ := le_foldl_max_re_sub_one as (a.re - 1)
      refine ⟨fun x hx ↦ ?_, fun _ hb ↦ False.elim (List.not_mem_nil hb)⟩
      dsimp only [meijerGLineAbscissa]
      rcases List.mem_cons.mp hx with rfl | hx'
      · linarith
      · linarith [has x hx']
    | cons b bs =>
      obtain ⟨ha₀, has⟩ := le_foldl_max_re_sub_one as (a.re - 1)
      obtain ⟨hb₀, hbs⟩ := foldl_min_re_le bs b.re
      have hL : as.foldl (fun acc x ↦ max acc (x.re - 1)) (a.re - 1) < σ :=
        foldl_max_re_sub_one_lt (h_an a List.mem_cons_self)
          fun x hx ↦ h_an x (List.mem_cons_of_mem a hx)
      have hU : σ < bs.foldl (fun acc x ↦ min acc x.re) b.re :=
        lt_foldl_min_re (h_bm b List.mem_cons_self)
          fun y hy ↦ h_bm y (List.mem_cons_of_mem b hy)
      dsimp only [meijerGLineAbscissa]
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · linarith
        · linarith [has x hx']
      · rcases List.mem_cons.mp hy with rfl | hy'
        · linarith
        · linarith [hbs y hy']

/-- The Meijer $G$-function defined along the canonical separating vertical line
`Re s = meijerGLineAbscissa an bm` when a separating abscissa exists, and `0` otherwise. -/
noncomputable def meijerGContour (an ap bm bq : List ℂ) (z : ℂ) : ℂ := by
  classical
  exact if ∃ σ, MeijerGSeparates an bm σ then
    meijerGLine an ap bm bq (meijerGLineAbscissa an bm) z
  else 0

theorem meijerGContour_def (an ap bm bq : List ℂ) (z : ℂ) :
    meijerGContour an ap bm bq z = by
      classical
      exact if ∃ σ, MeijerGSeparates an bm σ then
        meijerGLine an ap bm bq (meijerGLineAbscissa an bm) z
      else 0 := by
  rfl

/-- Evaluation of `meijerGContour` when `an` and `bm` admit a separating abscissa. -/
theorem meijerGContour_of_exists_separates {an ap bm bq : List ℂ} {z : ℂ}
    (h : ∃ σ, MeijerGSeparates an bm σ) :
    meijerGContour an ap bm bq z = meijerGLine an ap bm bq (meijerGLineAbscissa an bm) z := by
  rw [meijerGContour_def]
  classical
  exact ite_eq_left h

/-- When no real abscissa separates `an` and `bm`, `meijerGContour` evaluates to `0`. -/
theorem meijerGContour_of_not_exists_separates {an ap bm bq : List ℂ} {z : ℂ}
    (h : ¬ ∃ σ, MeijerGSeparates an bm σ) :
    meijerGContour an ap bm bq z = 0 := by
  rw [meijerGContour_def]
  classical
  exact ite_eq_right h

end Definitions

/-! ### Vertical Exponential Decay, Integrability, and Abscissa Invariance -/

section IntegrabilityAndInvariance

private lemma list_prod_inv_eq {α : Type*} (l : List α) (f : α → ℂ) :
    ((l.map f).prod)⁻¹ = (l.map fun x ↦ (f x)⁻¹).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.prod_cons, mul_inv, ih, List.map_cons,
      List.prod_cons, mul_comm]

private lemma meijerGLineKernel_eq_mul_inv (an ap bm bq : List ℂ) (s : ℂ) :
    meijerGLineKernel an ap bm bq s =
      (an.map fun a ↦ Gamma (1 - a + s)).prod *
        (bm.map fun b ↦ Gamma (b - s)).prod *
        (ap.map fun a ↦ (Gamma (a - s))⁻¹).prod *
        (bq.map fun b ↦ (Gamma (1 - b + s))⁻¹).prod := by
  rw [meijerGLineKernel_def, div_eq_mul_inv, mul_inv, list_prod_inv_eq, list_prod_inv_eq]
  ring

private lemma differentiableAt_list_prod {α : Type*} (l : List α) (f : α → ℂ → ℂ) {s : ℂ}
    (hf : ∀ x ∈ l, DifferentiableAt ℂ (f x) s) :
    DifferentiableAt ℂ (fun z ↦ (l.map fun x ↦ f x z).prod) s := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact differentiableAt_const (1 : ℂ)
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf x List.mem_cons_self).mul (ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy))

private lemma differentiableAt_Gamma_of_re_pos {g : ℂ → ℂ} {s : ℂ}
    (hg : DifferentiableAt ℂ g s) (hre : 0 < (g s).re) :
    DifferentiableAt ℂ (fun z ↦ Gamma (g z)) s := by
  have hne : ∀ m : ℕ, g s ≠ -↑m := by
    rintro m hm
    have : (g s).re ≤ 0 := by rw [hm]; simp
    linarith
  exact (Complex.differentiableAt_Gamma (g s) hne).comp s hg

private lemma differentiableOn_meijerGLineKernel_neg {an ap bm bq : List ℂ} {α β : ℝ}
    (hsep : ∀ σ ∈ Ioo α β, MeijerGSeparates an bm σ) :
    DifferentiableOn ℂ (fun s ↦ meijerGLineKernel an ap bm bq (-s))
      {s : ℂ | -β < s.re ∧ s.re < -α} := by
  intro s hs
  have h_neg : -s.re ∈ Ioo α β := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨h_an, h_bm⟩ := hsep (-s.re) h_neg
  have hd1 : DifferentiableAt ℂ (fun z ↦ (an.map fun a ↦ Gamma (1 - a + -z)).prod) s :=
    differentiableAt_list_prod an (fun a z ↦ Gamma (1 - a + -z)) fun a ha ↦
      differentiableAt_Gamma_of_re_pos (differentiableAt_const _ |>.add differentiableAt_id.neg)
        (by have := h_an a ha; simp only [add_re, sub_re, one_re, neg_re]; linarith)
  have hd2 : DifferentiableAt ℂ (fun z ↦ (bm.map fun b ↦ Gamma (b - -z)).prod) s :=
    differentiableAt_list_prod bm (fun b z ↦ Gamma (b - -z)) fun b hb ↦
      differentiableAt_Gamma_of_re_pos (differentiableAt_const _ |>.sub differentiableAt_id.neg)
        (by have := h_bm b hb; simp only [sub_re, neg_re]; linarith)
  have hd3 : DifferentiableAt ℂ (fun z ↦ (ap.map fun a ↦ (Gamma (a - -z))⁻¹).prod) s :=
    differentiableAt_list_prod ap (fun a z ↦ (Gamma (a - -z))⁻¹) fun a _ ↦
      (Complex.differentiable_one_div_Gamma.differentiableAt).comp s
        (differentiableAt_const _ |>.sub differentiableAt_id.neg)
  have hd4 : DifferentiableAt ℂ (fun z ↦ (bq.map fun b ↦ (Gamma (1 - b + -z))⁻¹).prod) s :=
    differentiableAt_list_prod bq (fun b z ↦ (Gamma (1 - b + -z))⁻¹) fun b _ ↦
      (Complex.differentiable_one_div_Gamma.differentiableAt).comp s
        (differentiableAt_const _ |>.add differentiableAt_id.neg)
  have hd : DifferentiableWithinAt ℂ
      (fun z ↦ (an.map fun a ↦ Gamma (1 - a + -z)).prod *
        (bm.map fun b ↦ Gamma (b - -z)).prod *
        (ap.map fun a ↦ (Gamma (a - -z))⁻¹).prod *
        (bq.map fun b ↦ (Gamma (1 - b + -z))⁻¹).prod)
      {s : ℂ | -β < s.re ∧ s.re < -α} s :=
    (((hd1.mul hd2).mul hd3).mul hd4).differentiableWithinAt
  exact hd.congr (fun z _ ↦ meijerGLineKernel_eq_mul_inv an ap bm bq (-z))
    (meijerGLineKernel_eq_mul_inv an ap bm bq (-s))

private lemma exists_pow_le_exp_mul (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u → u ^ m ≤ C * Real.exp (δ * u) := by
  let η : ℝ := δ / (m + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  refine ⟨(η ^ m)⁻¹, inv_pos.mpr (pow_pos hη m), fun u hu ↦ ?_⟩
  have h1 : (η * u) ^ m ≤ Real.exp (δ * u) := by
    calc (η * u) ^ m
        ≤ (Real.exp (η * u)) ^ m := pow_le_pow_left₀ (by positivity)
          ((le_add_of_nonneg_left zero_le_one).trans
            (by simpa [add_comm] using Real.add_one_le_exp (η * u))) m
      _ = Real.exp (↑m * (η * u)) := (Real.exp_nat_mul (η * u) m).symm
      _ ≤ Real.exp (δ * u) := Real.exp_le_exp.mpr <| by
          have hm : (m : ℝ) * η ≤ δ := by
            dsimp only [η]
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            linarith
          nlinarith
  calc u ^ m = (η ^ m)⁻¹ * (η * u) ^ m := by
        rw [mul_pow, inv_mul_cancel_left₀ (pow_ne_zero m hη.ne')]
    _ ≤ (η ^ m)⁻¹ * Real.exp (δ * u) := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma exists_norm_Gamma_affine_le {α₀ α₁ d δ : ℝ}
    (hα : ∀ α ∈ Icc α₀ α₁, 0 < α) (hδ : 0 < δ) :
    ∃ C > 0, ∀ α ∈ Icc α₀ α₁, ∀ t : ℝ,
      ‖Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I)‖ ≤ C * Real.exp (-(π / 2 - δ) * |t|) := by
  rcases lt_or_ge α₁ α₀ with hlt | hle
  · exact ⟨1, one_pos, fun _ ha _ ↦ absurd (ha.1.trans ha.2) hlt.not_ge⟩
  let T : ℝ := 2 * |d| + 2
  obtain ⟨_, c₂, _, hc₂, hstrip⟩ := exists_vertical_strip_Gamma_bounds α₀ α₁
  let m : ℕ := ⌈max 0 (α₁ - 1 / 2)⌉₊
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_pow_le_exp_mul m hδ
  let C_tail : ℝ := c₂ * 2 ^ m * Cp * Real.exp (π * |d| / 2)
  have hCt_pos : 0 < C_tail := by positivity
  let K : Set (ℝ × ℝ) := Icc α₀ α₁ ×ˢ Icc (-T) T
  have hK_ne : K.Nonempty := ⟨(α₀, 0), ⟨le_rfl, hle⟩,
    ⟨by dsimp only [T]; linarith [abs_nonneg d], by dsimp only [T]; linarith [abs_nonneg d]⟩⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖Gamma ((p.1 : ℂ) + ((p.2 - d : ℝ) : ℂ) * I)‖) K := by
    refine ContinuousOn.norm fun p hp ↦ ?_
    have hre : 0 < (((p.1 : ℂ) + ((p.2 - d : ℝ) : ℂ) * I)).re := by simpa using hα p.1 hp.1
    have hne : ∀ m : ℕ, (p.1 : ℂ) + ((p.2 - d : ℝ) : ℂ) * I ≠ -↑m := fun m hm ↦ by
      have : (((p.1 : ℂ) + ((p.2 - d : ℝ) : ℂ) * I)).re ≤ 0 := by rw [hm]; simp
      linarith
    have hg : ContinuousAt Gamma ((p.1 : ℂ) + ((p.2 - d : ℝ) : ℂ) * I) :=
      (Complex.differentiableAt_Gamma _ hne).continuousAt
    have hmap : Continuous fun r : ℝ × ℝ ↦ (r.1 : ℂ) + ((r.2 - d : ℝ) : ℂ) * I := by fun_prop
    exact (hg.comp_of_eq hmap.continuousAt rfl).continuousWithinAt
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hcont
  let M : ℝ := ‖Gamma ((p_max.1 : ℂ) + ((p_max.2 - d : ℝ) : ℂ) * I)‖ + 1
  have hM_pos : 0 < M := by positivity
  let C_box : ℝ := M * Real.exp (|π / 2 - δ| * T)
  refine ⟨max C_tail C_box, lt_max_of_lt_left hCt_pos, fun α hα_mem t ↦ ?_⟩
  rcases le_or_gt |t| T with htT | htT
  · have h1 : ‖Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I)‖ ≤ M := by
      have hmem : (α, t) ∈ K := ⟨hα_mem, abs_le.mp htT⟩
      have hle_max : ‖Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I)‖ ≤
          ‖Gamma ((p_max.1 : ℂ) + ((p_max.2 - d : ℝ) : ℂ) * I)‖ := hp_max hmem
      linarith
    have hexp : 1 ≤ Real.exp (|π / 2 - δ| * T) * Real.exp (-(π / 2 - δ) * |t|) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have habs : (π / 2 - δ) * |t| ≤ |π / 2 - δ| * T := by
        calc (π / 2 - δ) * |t| ≤ |π / 2 - δ| * |t| :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg t)
          _ ≤ |π / 2 - δ| * T := mul_le_mul_of_nonneg_left htT (abs_nonneg _)
      rw [show |π / 2 - δ| * T + -(π / 2 - δ) * |t| = |π / 2 - δ| * T - (π / 2 - δ) * |t| by ring]
      linarith
    calc ‖Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I)‖
        ≤ M * 1 := by linarith
      _ ≤ M * (Real.exp (|π / 2 - δ| * T) * Real.exp (-(π / 2 - δ) * |t|)) :=
          mul_le_mul_of_nonneg_left hexp hM_pos.le
      _ = C_box * Real.exp (-(π / 2 - δ) * |t|) := by dsimp only [C_box]; ring
      _ ≤ max C_tail C_box * Real.exp (-(π / 2 - δ) * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hd_lo : |t| - |d| ≤ |t - d| := abs_sub_abs_le_abs_sub t d
    have hd_hi : |t - d| ≤ 2 * |t| := by
      have := abs_sub_le t 0 d
      simp only [sub_zero, zero_sub, abs_neg] at this
      dsimp only [T] at htT
      linarith [abs_nonneg d]
    have hy1 : 1 ≤ |t - d| := by dsimp only [T] at htT; linarith [abs_nonneg d]
    have hup := (hstrip α hα_mem (t - d) hy1).2
    have hexp_m : α - 1 / 2 ≤ (m : ℝ) :=
      (by linarith [hα_mem.2] : α - 1 / 2 ≤ α₁ - 1 / 2).trans (le_max_right 0 _) |>.trans
        (Nat.le_ceil _)
    have hrpow : |t - d| ^ (α - 1 / 2) ≤ 2 ^ m * (Cp * Real.exp (δ * |t|)) := by
      calc |t - d| ^ (α - 1 / 2)
          ≤ |t - d| ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 hexp_m
        _ = |t - d| ^ m := Real.rpow_natCast _ m
        _ ≤ (2 * |t|) ^ m := pow_le_pow_left₀ (abs_nonneg _) hd_hi m
        _ = 2 ^ m * |t| ^ m := mul_pow 2 |t| m
        _ ≤ 2 ^ m * (Cp * Real.exp (δ * |t|)) :=
            mul_le_mul_of_nonneg_left (hCp |t| (abs_nonneg t)) (by positivity)
    have hexp_y : Real.exp (-π * |t - d| / 2) ≤
        Real.exp (π * |d| / 2) * Real.exp (-π * |t| / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc ‖Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I)‖
        ≤ c₂ * (2 ^ m * (Cp * Real.exp (δ * |t|))) *
            (Real.exp (π * |d| / 2) * Real.exp (-π * |t| / 2)) := by
          refine hup.trans ?_
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul hrpow hexp_y (Real.exp_pos _).le (by positivity)) hc₂.le).trans_eq
            (by ring)
      _ = C_tail * (Real.exp (δ * |t|) * Real.exp (-π * |t| / 2)) := by dsimp only [C_tail]; ring
      _ = C_tail * Real.exp (-(π / 2 - δ) * |t|) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ max C_tail C_box * Real.exp (-(π / 2 - δ) * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma exists_norm_inv_Gamma_affine_le (α₀ α₁ d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ α ∈ Icc α₀ α₁, ∀ t : ℝ,
      ‖(Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I))⁻¹‖ ≤ C * Real.exp ((π / 2 + δ) * |t|) := by
  rcases lt_or_ge α₁ α₀ with hlt | hle
  · exact ⟨1, one_pos, fun _ ha _ ↦ absurd (ha.1.trans ha.2) hlt.not_ge⟩
  let T : ℝ := 2 * |d| + 2
  obtain ⟨c₁, _, hc₁, _, hstrip⟩ := exists_vertical_strip_Gamma_bounds α₀ α₁
  let m : ℕ := ⌈max 0 (1 / 2 - α₀)⌉₊
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_pow_le_exp_mul m hδ
  let C_tail : ℝ := c₁⁻¹ * 2 ^ m * Cp * Real.exp (π * |d| / 2)
  have hCt_pos : 0 < C_tail := by positivity
  let K : Set (ℝ × ℝ) := Icc α₀ α₁ ×ˢ Icc (-T) T
  have hK_ne : K.Nonempty := ⟨(α₀, 0), ⟨le_rfl, hle⟩,
    ⟨by dsimp only [T]; linarith [abs_nonneg d], by dsimp only [T]; linarith [abs_nonneg d]⟩⟩
  have hcont : Continuous fun p : ℝ × ℝ ↦
      ‖(Gamma ((p.1 : ℂ) + ((p.2 - d : ℝ) : ℂ) * I))⁻¹‖ :=
    continuous_norm.comp <| Complex.differentiable_one_div_Gamma.continuous.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + ((p.2 - d : ℝ) : ℂ) * I)
  obtain ⟨p_max, _, hp_max⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hcont.continuousOn
  let M : ℝ := ‖(Gamma ((p_max.1 : ℂ) + ((p_max.2 - d : ℝ) : ℂ) * I))⁻¹‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨max C_tail M, lt_max_of_lt_left hCt_pos, fun α hα_mem t ↦ ?_⟩
  rcases le_or_gt |t| T with htT | htT
  · have hmem : (α, t) ∈ K := ⟨hα_mem, abs_le.mp htT⟩
    have hle_max : ‖(Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I))⁻¹‖ ≤
        ‖(Gamma ((p_max.1 : ℂ) + ((p_max.2 - d : ℝ) : ℂ) * I))⁻¹‖ := hp_max hmem
    have hexp1 : 1 ≤ Real.exp ((π / 2 + δ) * |t|) :=
      Real.one_le_exp (mul_nonneg (by linarith [Real.pi_pos]) (abs_nonneg t))
    calc ‖(Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I))⁻¹‖
        ≤ M * 1 := by linarith
      _ ≤ max C_tail M * Real.exp ((π / 2 + δ) * |t|) :=
          mul_le_mul (le_max_right _ _) hexp1 zero_le_one (by positivity)
  · have hd_hi : |t - d| ≤ |t| + |d| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le t 0 d
    have hd_2t : |t - d| ≤ 2 * |t| := by dsimp only [T] at htT; linarith [abs_nonneg d]
    have ht_pos : 0 < |t| := by dsimp only [T] at htT; linarith [abs_nonneg d]
    have hy1 : 1 ≤ |t - d| := by
      have := abs_sub_abs_le_abs_sub t d
      dsimp only [T] at htT; linarith [abs_nonneg d]
    have hlo := (hstrip α hα_mem (t - d) hy1).1
    have hexp_m : -(m : ℝ) ≤ α - 1 / 2 := by
      have h1 : (1 / 2 - α : ℝ) ≤ 1 / 2 - α₀ := by linarith [hα_mem.1]
      have h2 : (1 / 2 - α : ℝ) ≤ m :=
        (h1.trans (le_max_right 0 _)).trans (Nat.le_ceil _)
      linarith
    have hy_pos : 0 < |t - d| := by linarith
    have hrpow_lo : ((2 * |t|) ^ m)⁻¹ ≤ |t - d| ^ (α - 1 / 2) := by
      calc ((2 * |t|) ^ m)⁻¹
          ≤ (|t - d| ^ m)⁻¹ := inv_anti₀ (pow_pos hy_pos m) (pow_le_pow_left₀ hy_pos.le hd_2t m)
        _ = |t - d| ^ (-(m : ℝ)) := by rw [Real.rpow_neg hy_pos.le, Real.rpow_natCast]
        _ ≤ |t - d| ^ (α - 1 / 2) := Real.rpow_le_rpow_of_exponent_le hy1 hexp_m
    have hexp_lo : Real.exp (-π * |d| / 2) * Real.exp (-π * |t| / 2) ≤
        Real.exp (-π * |t - d| / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hprod_lo : c₁ * ((2 * |t|) ^ m)⁻¹ *
        (Real.exp (-π * |d| / 2) * Real.exp (-π * |t| / 2)) ≤
        ‖Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I)‖ := by
      refine le_trans ?_ hlo
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hrpow_lo hexp_lo (by positivity) (by positivity)) hc₁.le
    rw [norm_inv]
    calc ‖Gamma ((α : ℂ) + ((t - d : ℝ) : ℂ) * I)‖⁻¹
        ≤ (c₁ * ((2 * |t|) ^ m)⁻¹ *
            (Real.exp (-π * |d| / 2) * Real.exp (-π * |t| / 2)))⁻¹ :=
          inv_anti₀ (by positivity) hprod_lo
      _ = c₁⁻¹ * (2 ^ m * |t| ^ m) * Real.exp (π * |d| / 2) * Real.exp (π * |t| / 2) := by
          rw [mul_pow, mul_inv, mul_inv, inv_inv, mul_inv, ← Real.exp_neg, ← Real.exp_neg]
          ring_nf
      _ ≤ c₁⁻¹ * (2 ^ m * (Cp * Real.exp (δ * |t|))) *
            Real.exp (π * |d| / 2) * Real.exp (π * |t| / 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hCp |t| (abs_nonneg t)) (by positivity))
                (by positivity))
              (by positivity))
            (by positivity)
      _ = C_tail * (Real.exp (δ * |t|) * Real.exp (π * |t| / 2)) := by dsimp only [C_tail]; ring
      _ = C_tail * Real.exp ((π / 2 + δ) * |t|) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ max C_tail M * Real.exp ((π / 2 + δ) * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma exists_norm_prod_an_le (an : List ℂ) {σ₁ σ₂ δ : ℝ}
    (hsep : ∀ σ ∈ Icc σ₁ σ₂, ∀ a ∈ an, a.re - 1 < σ) (hδ : 0 < δ) :
    ∃ C > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖(an.map fun a ↦ Gamma (1 - a + ((σ : ℂ) + (t : ℂ) * I))).prod‖ ≤
        C * Real.exp (-(an.length : ℝ) * (π / 2 - δ) * |t|) := by
  induction an with
  | nil =>
    refine ⟨1, one_pos, fun _ _ t ↦ ?_⟩
    simp
  | cons a as ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_Gamma_affine_le
      (α₀ := 1 - a.re + σ₁) (α₁ := 1 - a.re + σ₂) (d := a.im)
      (fun α hα ↦ by
        have hmem : α - (1 - a.re) ∈ Icc σ₁ σ₂ := ⟨by linarith [hα.1], by linarith [hα.2]⟩
        have := hsep (α - (1 - a.re)) hmem a List.mem_cons_self
        linarith) hδ
    obtain ⟨C₂, hC₂, h₂⟩ := ih (fun σ hσ x hx ↦ hsep σ hσ x (List.mem_cons_of_mem a hx))
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun σ hσ t ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    have harg : (1 : ℂ) - a + ((σ : ℂ) + (t : ℂ) * I) =
        ((1 - a.re + σ : ℝ) : ℂ) + ((t - a.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp; ring
    rw [harg]
    have hb₁ := h₁ (1 - a.re + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t
    have hb₂ := h₂ σ hσ t
    calc ‖Gamma (((1 - a.re + σ : ℝ) : ℂ) + ((t - a.im : ℝ) : ℂ) * I)‖ *
          ‖(as.map fun x ↦ Gamma (1 - x + ((σ : ℂ) + (t : ℂ) * I))).prod‖
        ≤ (C₁ * Real.exp (-(π / 2 - δ) * |t|)) *
            (C₂ * Real.exp (-(as.length : ℝ) * (π / 2 - δ) * |t|)) :=
          mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * (Real.exp (-(π / 2 - δ) * |t|) *
            Real.exp (-(as.length : ℝ) * (π / 2 - δ) * |t|)) := by ring
      _ = C₁ * C₂ * Real.exp (-((as.length : ℝ) + 1) * (π / 2 - δ) * |t|) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma exists_norm_prod_bm_le (bm : List ℂ) {σ₁ σ₂ δ : ℝ}
    (hsep : ∀ σ ∈ Icc σ₁ σ₂, ∀ b ∈ bm, σ < b.re) (hδ : 0 < δ) :
    ∃ C > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖(bm.map fun b ↦ Gamma (b - ((σ : ℂ) + (t : ℂ) * I))).prod‖ ≤
        C * Real.exp (-(bm.length : ℝ) * (π / 2 - δ) * |t|) := by
  induction bm with
  | nil =>
    refine ⟨1, one_pos, fun _ _ t ↦ ?_⟩
    simp
  | cons b bs ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_Gamma_affine_le
      (α₀ := b.re - σ₂) (α₁ := b.re - σ₁) (d := b.im)
      (fun α hα ↦ by
        have hmem : b.re - α ∈ Icc σ₁ σ₂ := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have := hsep (b.re - α) hmem b List.mem_cons_self
        linarith) hδ
    obtain ⟨C₂, hC₂, h₂⟩ := ih (fun σ hσ x hx ↦ hsep σ hσ x (List.mem_cons_of_mem b hx))
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun σ hσ t ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    have harg : b - ((σ : ℂ) + (t : ℂ) * I) =
        ((b.re - σ : ℝ) : ℂ) - ((t - b.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [harg, norm_Gamma_sub_mul_I]
    have hb₁ := h₁ (b.re - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ t
    have hb₂ := h₂ σ hσ t
    calc ‖Gamma (((b.re - σ : ℝ) : ℂ) + ((t - b.im : ℝ) : ℂ) * I)‖ *
          ‖(bs.map fun x ↦ Gamma (x - ((σ : ℂ) + (t : ℂ) * I))).prod‖
        ≤ (C₁ * Real.exp (-(π / 2 - δ) * |t|)) *
            (C₂ * Real.exp (-(bs.length : ℝ) * (π / 2 - δ) * |t|)) :=
          mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * (Real.exp (-(π / 2 - δ) * |t|) *
            Real.exp (-(bs.length : ℝ) * (π / 2 - δ) * |t|)) := by ring
      _ = C₁ * C₂ * Real.exp (-((bs.length : ℝ) + 1) * (π / 2 - δ) * |t|) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma exists_norm_prod_ap_le (ap : List ℂ) (σ₁ σ₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖(ap.map fun a ↦ (Gamma (a - ((σ : ℂ) + (t : ℂ) * I)))⁻¹).prod‖ ≤
        C * Real.exp ((ap.length : ℝ) * (π / 2 + δ) * |t|) := by
  induction ap with
  | nil =>
    refine ⟨1, one_pos, fun _ _ _ ↦ ?_⟩
    simp
  | cons a as ih =>
    obtain ⟨C₁, hC₁, h₁⟩ :=
      exists_norm_inv_Gamma_affine_le (a.re - σ₂) (a.re - σ₁) a.im hδ
    obtain ⟨C₂, hC₂, h₂⟩ := ih
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun σ hσ t ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    have harg : a - ((σ : ℂ) + (t : ℂ) * I) =
        ((a.re - σ : ℝ) : ℂ) - ((t - a.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hnorm : ‖(Gamma (a - ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ =
        ‖(Gamma (((a.re - σ : ℝ) : ℂ) + ((t - a.im : ℝ) : ℂ) * I))⁻¹‖ := by
      rw [harg, norm_inv, norm_inv, norm_Gamma_sub_mul_I]
    rw [hnorm]
    have hb₁ := h₁ (a.re - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ t
    have hb₂ := h₂ σ hσ t
    calc ‖(Gamma (((a.re - σ : ℝ) : ℂ) + ((t - a.im : ℝ) : ℂ) * I))⁻¹‖ *
          ‖(as.map fun x ↦ (Gamma (x - ((σ : ℂ) + (t : ℂ) * I)))⁻¹).prod‖
        ≤ (C₁ * Real.exp ((π / 2 + δ) * |t|)) *
            (C₂ * Real.exp ((as.length : ℝ) * (π / 2 + δ) * |t|)) :=
          mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * (Real.exp ((π / 2 + δ) * |t|) *
            Real.exp ((as.length : ℝ) * (π / 2 + δ) * |t|)) := by ring
      _ = C₁ * C₂ * Real.exp (((as.length : ℝ) + 1) * (π / 2 + δ) * |t|) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma exists_norm_prod_bq_le (bq : List ℂ) (σ₁ σ₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖(bq.map fun b ↦ (Gamma (1 - b + ((σ : ℂ) + (t : ℂ) * I)))⁻¹).prod‖ ≤
        C * Real.exp ((bq.length : ℝ) * (π / 2 + δ) * |t|) := by
  induction bq with
  | nil =>
    refine ⟨1, one_pos, fun _ _ _ ↦ ?_⟩
    simp
  | cons b bs ih =>
    obtain ⟨C₁, hC₁, h₁⟩ :=
      exists_norm_inv_Gamma_affine_le (1 - b.re + σ₁) (1 - b.re + σ₂) b.im hδ
    obtain ⟨C₂, hC₂, h₂⟩ := ih
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun σ hσ t ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    have harg : (1 : ℂ) - b + ((σ : ℂ) + (t : ℂ) * I) =
        ((1 - b.re + σ : ℝ) : ℂ) + ((t - b.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp; ring
    rw [harg]
    have hb₁ := h₁ (1 - b.re + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t
    have hb₂ := h₂ σ hσ t
    calc ‖(Gamma (((1 - b.re + σ : ℝ) : ℂ) + ((t - b.im : ℝ) : ℂ) * I))⁻¹‖ *
          ‖(bs.map fun x ↦ (Gamma (1 - x + ((σ : ℂ) + (t : ℂ) * I)))⁻¹).prod‖
        ≤ (C₁ * Real.exp ((π / 2 + δ) * |t|)) *
            (C₂ * Real.exp ((bs.length : ℝ) * (π / 2 + δ) * |t|)) :=
          mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * (Real.exp ((π / 2 + δ) * |t|) *
            Real.exp ((bs.length : ℝ) * (π / 2 + δ) * |t|)) := by ring
      _ = C₁ * C₂ * Real.exp (((bs.length : ℝ) + 1) * (π / 2 + δ) * |t|) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma exists_norm_meijerGLineKernel_le_exp {an ap bm bq : List ℂ} {σ₁ σ₂ : ℝ}
    (hsep : ∀ σ ∈ Icc σ₁ σ₂, MeijerGSeparates an bm σ)
    (hlen : ap.length + bq.length < an.length + bm.length) :
    ∃ C > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ,
      ‖meijerGLineKernel an ap bm bq ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * Real.exp (-(π / 4) * |t|) := by
  let N : ℝ := (an.length : ℝ) + bm.length
  let D : ℝ := (ap.length : ℝ) + bq.length
  have hND : D + 1 ≤ N := by
    dsimp only [N, D]
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr hlen
  let δ : ℝ := π / (4 * (N + D + 1))
  have hδ : 0 < δ := div_pos Real.pi_pos (by positivity)
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_norm_prod_an_le an (fun σ hσ ↦ (hsep σ hσ).1) hδ
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_norm_prod_bm_le bm (fun σ hσ ↦ (hsep σ hσ).2) hδ
  obtain ⟨C₃, hC₃, hb₃⟩ := exists_norm_prod_ap_le ap σ₁ σ₂ hδ
  obtain ⟨C₄, hC₄, hb₄⟩ := exists_norm_prod_bq_le bq σ₁ σ₂ hδ
  refine ⟨C₁ * C₂ * C₃ * C₄, by positivity, fun σ hσ t ↦ ?_⟩
  rw [meijerGLineKernel_eq_mul_inv, norm_mul, norm_mul, norm_mul]
  have hprod : ‖(an.map fun a ↦ Gamma (1 - a + ((σ : ℂ) + (t : ℂ) * I))).prod‖ *
        ‖(bm.map fun b ↦ Gamma (b - ((σ : ℂ) + (t : ℂ) * I))).prod‖ *
        ‖(ap.map fun a ↦ (Gamma (a - ((σ : ℂ) + (t : ℂ) * I)))⁻¹).prod‖ *
        ‖(bq.map fun b ↦ (Gamma (1 - b + ((σ : ℂ) + (t : ℂ) * I)))⁻¹).prod‖ ≤
      C₁ * C₂ * C₃ * C₄ * Real.exp (((-(N - D) * (π / 2) + (N + D) * δ)) * |t|) := by
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul (hb₁ σ hσ t) (hb₂ σ hσ t) (norm_nonneg _)
      (by positivity)) (hb₃ σ hσ t) (norm_nonneg _) (by positivity))
      (hb₄ σ hσ t) (norm_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    calc (C₁ * Real.exp (-(an.length : ℝ) * (π / 2 - δ) * |t|)) *
          (C₂ * Real.exp (-(bm.length : ℝ) * (π / 2 - δ) * |t|)) *
          (C₃ * Real.exp ((ap.length : ℝ) * (π / 2 + δ) * |t|)) *
          (C₄ * Real.exp ((bq.length : ℝ) * (π / 2 + δ) * |t|))
        = C₁ * C₂ * C₃ * C₄ * (Real.exp (-(an.length : ℝ) * (π / 2 - δ) * |t|) *
            Real.exp (-(bm.length : ℝ) * (π / 2 - δ) * |t|) *
            Real.exp ((ap.length : ℝ) * (π / 2 + δ) * |t|) *
            Real.exp ((bq.length : ℝ) * (π / 2 + δ) * |t|)) := by ring
      _ = C₁ * C₂ * C₃ * C₄ * Real.exp (((-(N - D) * (π / 2) + (N + D) * δ)) * |t|) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [N, D]; ring
  refine hprod.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hrate : -(N - D) * (π / 2) + (N + D) * δ ≤ -(π / 4) := by
    have h1 : (N + D) * δ ≤ π / 4 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos, show (0 : ℝ) ≤ N by positivity, show (0 : ℝ) ≤ D by positivity]
    nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_right hrate (abs_nonneg t)

private lemma integrable_exp_neg_quarter_pi_abs :
    Integrable (fun t : ℝ ↦ Real.exp (-(π / 4) * |t|)) volume := by
  have hη : 0 < π / 4 := by positivity
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(π / 4) * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -(π / 4)) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-(π / 4) * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := π / 4) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma exists_Ioo_separates {an bm : List ℂ} {σ₁ σ₂ : ℝ}
    (h₁ : MeijerGSeparates an bm σ₁) (h₂ : MeijerGSeparates an bm σ₂) :
    ∃ α β : ℝ, σ₁ ∈ Ioo α β ∧ σ₂ ∈ Ioo α β ∧ ∀ σ ∈ Ioo α β, MeijerGSeparates an bm σ := by
  let α : ℝ := match an with
    | [] => min σ₁ σ₂ - 1
    | a :: as => as.foldl (fun acc x ↦ max acc (x.re - 1)) (a.re - 1)
  let β : ℝ := match bm with
    | [] => max σ₁ σ₂ + 1
    | b :: bs => bs.foldl (fun acc x ↦ min acc x.re) b.re
  have hα_lt : α < min σ₁ σ₂ := by
    cases an with
    | nil => dsimp only [α]; linarith
    | cons a as =>
      exact foldl_max_re_sub_one_lt (lt_min (h₁.1 a List.mem_cons_self) (h₂.1 a List.mem_cons_self))
        fun x hx ↦ lt_min (h₁.1 x (List.mem_cons_of_mem a hx)) (h₂.1 x (List.mem_cons_of_mem a hx))
  have hβ_gt : max σ₁ σ₂ < β := by
    cases bm with
    | nil => dsimp only [β]; linarith
    | cons b bs =>
      exact lt_foldl_min_re (max_lt (h₁.2 b List.mem_cons_self) (h₂.2 b List.mem_cons_self))
        fun y hy ↦ max_lt (h₁.2 y (List.mem_cons_of_mem b hy)) (h₂.2 y (List.mem_cons_of_mem b hy))
  refine ⟨α, β, ⟨hα_lt.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hβ_gt⟩,
    ⟨hα_lt.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hβ_gt⟩, fun σ hσ ↦ ⟨?_, ?_⟩⟩
  · cases an with
    | nil => exact fun _ ha ↦ False.elim (List.not_mem_nil ha)
    | cons a as =>
      obtain ⟨ha₀, has⟩ := le_foldl_max_re_sub_one as (a.re - 1)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha₀.trans_lt hσ.1
      · exact (has x hx').trans_lt hσ.1
  · cases bm with
    | nil => exact fun _ hb ↦ False.elim (List.not_mem_nil hb)
    | cons b bs =>
      obtain ⟨hb₀, hbs⟩ := foldl_min_re_le bs b.re
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hσ.2.trans_le hb₀
      · exact hσ.2.trans_le (hbs y hy')

private lemma continuous_meijerGLineKernel_line {an ap bm bq : List ℂ} {σ : ℝ}
    (hsep : MeijerGSeparates an bm σ) :
    Continuous fun t : ℝ ↦ meijerGLineKernel an ap bm bq ((σ : ℂ) + (t : ℂ) * I) := by
  obtain ⟨α, β, hσ_mem, _, hIoo⟩ := exists_Ioo_separates hsep hsep
  have hopen : IsOpen {s : ℂ | -β < s.re ∧ s.re < -α} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hdiff := differentiableOn_meijerGLineKernel_neg (ap := ap) (bq := bq) hIoo
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hmem : -((σ : ℂ) + (t : ℂ) * I) ∈ {s : ℂ | -β < s.re ∧ s.re < -α} := by
    change -β < (-((σ : ℂ) + (t : ℂ) * I)).re ∧ (-((σ : ℂ) + (t : ℂ) * I)).re < -α
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    exact ⟨by linarith [hσ_mem.2], by linarith [hσ_mem.1]⟩
  have hmap : Continuous fun y : ℝ ↦ -((σ : ℂ) + (y : ℂ) * I) := by fun_prop
  have hc : ContinuousAt
      (fun y : ℝ ↦ meijerGLineKernel an ap bm bq (-(-((σ : ℂ) + (y : ℂ) * I)))) t :=
    (hdiff.differentiableAt (hopen.mem_nhds hmem)).continuousAt.comp_of_eq hmap.continuousAt rfl
  exact hc.congr (.of_forall fun y ↦ by simp)

/-- Vertical Bochner integrability of the Meijer $G$-integrand for `0 < x` when `Re s = σ`
separates `an` and `bm` and `ap.length + bq.length < an.length + bm.length`. -/
theorem integrable_meijerGIntegrand_of_pos {an ap bm bq : List ℂ} {σ x : ℝ}
    (hsep : MeijerGSeparates an bm σ) (hlen : ap.length + bq.length < an.length + bm.length)
    (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ meijerGIntegrand an ap bm bq (x : ℂ) ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_meijerGLineKernel_le_exp (ap := ap) (bq := bq)
    (σ₁ := σ) (σ₂ := σ)
    (fun τ hτ ↦ by obtain rfl : τ = σ := le_antisymm hτ.2 hτ.1; exact hsep) hlen
  have hcont : Continuous fun t : ℝ ↦
      meijerGIntegrand an ap bm bq (x : ℂ) ((σ : ℂ) + (t : ℂ) * I) := by
    have heq : (fun t : ℝ ↦ meijerGIntegrand an ap bm bq (x : ℂ) ((σ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ meijerGLineKernel an ap bm bq ((σ : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) := by
      ext t; exact meijerGIntegrand_def _ _ _ _ _ _
    rw [heq]
    refine (continuous_meijerGLineKernel_line hsep).mul ?_
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hfun : (fun t : ℝ ↦ (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ exp (log (x : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) := by
      ext t; exact cpow_def_of_ne_zero hx0 _
    rw [hfun]
    fun_prop
  refine (integrable_exp_neg_quarter_pi_abs.const_mul (C * x ^ σ)).mono'
    hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [meijerGIntegrand_def, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
  rw [hre]
  calc ‖meijerGLineKernel an ap bm bq ((σ : ℂ) + (t : ℂ) * I)‖ * x ^ σ
      ≤ (C * Real.exp (-(π / 4) * |t|)) * x ^ σ :=
        mul_le_mul_of_nonneg_right (hbd σ ⟨le_rfl, le_rfl⟩ t) (Real.rpow_nonneg hx.le σ)
    _ = C * x ^ σ * Real.exp (-(π / 4) * |t|) := by ring

private lemma verticalIntegrable_meijerGLineKernel_neg {an ap bm bq : List ℂ} {σ : ℝ}
    (hsep : MeijerGSeparates an bm σ) (hlen : ap.length + bq.length < an.length + bm.length) :
    VerticalIntegrable (fun s ↦ meijerGLineKernel an ap bm bq (-s)) (-σ) := by
  have hint := integrable_meijerGIntegrand_of_pos (ap := ap) (bq := bq) hsep hlen one_pos
  refine hint.comp_neg.congr (.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [meijerGIntegrand_def, ofReal_one, one_cpow, mul_one]
  congr 1
  push_cast; ring

/-- Bridge between `meijerGLine` at real argument `(x : ℂ)` and `mellinInv` of the reflected kernel
`s ↦ meijerGLineKernel an ap bm bq (-s)` at abscissa `-σ`. -/
theorem meijerGLine_ofReal_eq_mellinInv (an ap bm bq : List ℂ) (σ x : ℝ) :
    meijerGLine an ap bm bq σ (x : ℂ) =
      mellinInv (-σ) (fun s ↦ meijerGLineKernel an ap bm bq (-s)) x := by
  rw [meijerGLine_def, mellinInv, one_div, real_smul]
  have hcast : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; rfl
  rw [hcast]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [meijerGIntegrand_def]
  have hs : -(((-σ : ℝ) : ℂ) + (t : ℂ) * I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hs, mul_comm]

/-- Contour-shift invariance of `meijerGLine` on `(0, ∞)` across any two separating abscissae
`σ₁` and `σ₂` when `ap.length + bq.length < an.length + bm.length`. -/
theorem meijerGLine_eq_of_separates {an ap bm bq : List ℂ} {σ₁ σ₂ x : ℝ}
    (hlen : ap.length + bq.length < an.length + bm.length)
    (h₁ : MeijerGSeparates an bm σ₁) (h₂ : MeijerGSeparates an bm σ₂) (hx : 0 < x) :
    meijerGLine an ap bm bq σ₁ (x : ℂ) = meijerGLine an ap bm bq σ₂ (x : ℂ) := by
  rw [meijerGLine_ofReal_eq_mellinInv, meijerGLine_ofReal_eq_mellinInv]
  obtain ⟨α, β, hσ₁_mem, hσ₂_mem, hIoo⟩ := exists_Ioo_separates h₁ h₂
  have hsub : Icc (min σ₁ σ₂) (max σ₁ σ₂) ⊆ Ioo α β := fun τ hτ ↦
    ⟨(lt_min hσ₁_mem.1 hσ₂_mem.1).trans_le hτ.1, hτ.2.trans_lt (max_lt hσ₁_mem.2 hσ₂_mem.2)⟩
  obtain ⟨C, hC, hbd⟩ := exists_norm_meijerGLineKernel_le_exp (ap := ap) (bq := bq)
    (fun τ hτ ↦ hIoo τ (hsub hτ)) hlen
  refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip
    (a := -β) (b := -α) ⟨by linarith [hσ₁_mem.2], by linarith [hσ₁_mem.1]⟩
    ⟨by linarith [hσ₂_mem.2], by linarith [hσ₂_mem.1]⟩ hx
    (differentiableOn_meijerGLineKernel_neg hIoo)
    (verticalIntegrable_meijerGLineKernel_neg h₁ hlen)
    (verticalIntegrable_meijerGLineKernel_neg h₂ hlen) fun ε hε ↦ ?_
  have hlim : Tendsto (fun T : ℝ ↦ C * Real.exp (-(π / 4) * T)) atTop (𝓝 0) := by
    have hneg : -(π / 4) < 0 := by linarith [Real.pi_pos]
    have h0 : Tendsto (fun T : ℝ ↦ C * (Real.exp (-(π / 4) * T))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hneg)).const_mul C
    simpa only [mul_zero] using h0
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max T₀ 0, fun t ht c hc ↦ ?_⟩
  have hneg_c : -c ∈ Icc (min σ₁ σ₂) (max σ₁ σ₂) := by
    have hmin : min (-σ₁) (-σ₂) = -max σ₁ σ₂ := min_neg_neg σ₁ σ₂
    have hmax : max (-σ₁) (-σ₂) = -min σ₁ σ₂ := max_neg_neg σ₁ σ₂
    exact ⟨by linarith [hc.2, hmax], by linarith [hc.1, hmin]⟩
  have hs : -((c : ℂ) + (t : ℂ) * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
  rw [hs]
  have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
  exact (hbd (-c) hneg_c (-t)).trans (by rw [abs_neg]; exact hdist.le)

/-- On `(0, ∞)`, `meijerGContour` agrees with `meijerGLine` at any separating abscissa `σ`
when `ap.length + bq.length < an.length + bm.length`. -/
theorem meijerGContour_eq_meijerGLine {an ap bm bq : List ℂ} {σ x : ℝ}
    (hlen : ap.length + bq.length < an.length + bm.length)
    (hsep : MeijerGSeparates an bm σ) (hx : 0 < x) :
    meijerGContour an ap bm bq (x : ℂ) = meijerGLine an ap bm bq σ (x : ℂ) := by
  rw [meijerGContour_of_exists_separates ⟨σ, hsep⟩]
  exact meijerGLine_eq_of_separates hlen (meijerGSeparates_meijerGLineAbscissa ⟨σ, hsep⟩) hsep hx

end IntegrabilityAndInvariance

/-! ### Functional Identities: Reciprocal Argument and Power Shift -/

section FunctionalIdentities

private lemma meijerGLineKernel_map_one_sub (an ap bm bq : List ℂ) (s : ℂ) :
    meijerGLineKernel (bm.map (1 - ·)) (bq.map (1 - ·)) (an.map (1 - ·)) (ap.map (1 - ·)) (-s) =
      meijerGLineKernel an ap bm bq s := by
  rw [meijerGLineKernel_def, meijerGLineKernel_def]
  simp only [List.map_map, Function.comp_def]
  have h1 : (bm.map fun x ↦ Gamma (1 - (1 - x) + -s)) = bm.map fun b ↦ Gamma (b - s) :=
    List.map_congr_left fun b _ ↦ by ring_nf
  have h2 : (an.map fun x ↦ Gamma (1 - x - -s)) = an.map fun a ↦ Gamma (1 - a + s) :=
    List.map_congr_left fun a _ ↦ by ring_nf
  have h3 : (bq.map fun x ↦ Gamma (1 - x - -s)) = bq.map fun b ↦ Gamma (1 - b + s) :=
    List.map_congr_left fun b _ ↦ by ring_nf
  have h4 : (ap.map fun x ↦ Gamma (1 - (1 - x) + -s)) = ap.map fun a ↦ Gamma (a - s) :=
    List.map_congr_left fun a _ ↦ by ring_nf
  rw [h1, h2, h3, h4, mul_comm ((bm.map _).prod), mul_comm ((bq.map _).prod)]

/-- Equivalence of `MeijerGSeparates` under the parameter reflection `a ↦ 1 - a`, `σ ↦ -σ`. -/
theorem meijerGSeparates_map_one_sub (an bm : List ℂ) (σ : ℝ) :
    MeijerGSeparates (bm.map (1 - ·)) (an.map (1 - ·)) (-σ) ↔ MeijerGSeparates an bm σ := by
  simp only [meijerGSeparates_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, sub_re, one_re]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun a ha ↦ by linarith [h₂ a ha], fun b hb ↦ by linarith [h₁ b hb]⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun b hb ↦ by linarith [h₂ b hb], fun a ha ↦ by linarith [h₁ a ha]⟩⟩

private lemma foldl_max_map_one_sub (l : List ℂ) (init : ℝ) :
    (l.map (1 - ·)).foldl (fun acc x ↦ max acc (x.re - 1)) (-init) =
      -l.foldl (fun acc x ↦ min acc x.re) init := by
  induction l generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, sub_re, one_re,
      show 1 - c.re - 1 = -c.re by ring, max_neg_neg]
    exact ih (min init c.re)

private lemma foldl_min_map_one_sub (l : List ℂ) (init : ℝ) :
    (l.map (1 - ·)).foldl (fun acc x ↦ min acc x.re) (-init) =
      -l.foldl (fun acc x ↦ max acc (x.re - 1)) init := by
  induction l generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, sub_re, one_re,
      show 1 - c.re = -(c.re - 1) by ring, min_neg_neg]
    exact ih (max init (c.re - 1))

/-- Negation symmetry of `meijerGLineAbscissa` under `(an, bm) ↦ (1 - bm, 1 - an)`. -/
theorem meijerGLineAbscissa_map_one_sub (an bm : List ℂ) :
    meijerGLineAbscissa (bm.map (1 - ·)) (an.map (1 - ·)) = -meijerGLineAbscissa an bm := by
  cases an with
  | nil =>
    cases bm with
    | nil => simp [meijerGLineAbscissa]
    | cons b bs =>
      simp only [List.map_nil, List.map_cons, meijerGLineAbscissa, sub_re, one_re,
        show 1 - b.re - 1 = -b.re by ring, foldl_max_map_one_sub]
      ring
  | cons a as =>
    cases bm with
    | nil =>
      simp only [List.map_nil, List.map_cons, meijerGLineAbscissa, sub_re, one_re,
        show 1 - a.re = -(a.re - 1) by ring, foldl_min_map_one_sub]
      ring
    | cons b bs =>
      simp only [List.map_cons, meijerGLineAbscissa, sub_re, one_re,
        show 1 - b.re - 1 = -b.re by ring, show 1 - a.re = -(a.re - 1) by ring,
        foldl_max_map_one_sub, foldl_min_map_one_sub]
      ring

/-- Reciprocal-argument identity for `meijerGLine` on `(0, ∞)` (Gradshteyn--Ryzhik 9.31.2):
replacing `x` by `x⁻¹`, `σ` by `-σ`, and `(an, ap, bm, bq)` by `(1 - bm, 1 - bq, 1 - an, 1 - ap)`
leaves the contour integral unchanged. -/
theorem meijerGLine_inv (an ap bm bq : List ℂ) (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    meijerGLine (bm.map (1 - ·)) (bq.map (1 - ·)) (an.map (1 - ·)) (ap.map (1 - ·))
      (-σ) ((x⁻¹ : ℝ) : ℂ) = meijerGLine an ap bm bq σ (x : ℂ) := by
  rw [meijerGLine_def, meijerGLine_def]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [meijerGIntegrand_def, meijerGIntegrand_def]
  have hs : ((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = -((σ : ℂ) + (t : ℂ) * I) := by
    push_cast; ring
  have hpow : ((x⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr hx).ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log (inv_pos.mpr hx).le,
      ← ofReal_log hx.le, Real.log_inv, ofReal_neg, neg_mul_neg]
  rw [hs, meijerGLineKernel_map_one_sub, hpow]

/-- Reciprocal-argument identity for `meijerGContour` on `(0, ∞)` (Gradshteyn--Ryzhik 9.31.2). -/
theorem meijerGContour_inv (an ap bm bq : List ℂ) {x : ℝ} (hx : 0 < x) :
    meijerGContour (bm.map (1 - ·)) (bq.map (1 - ·)) (an.map (1 - ·)) (ap.map (1 - ·))
      ((x⁻¹ : ℝ) : ℂ) = meijerGContour an ap bm bq (x : ℂ) := by
  have heq : (∃ τ, MeijerGSeparates (bm.map (1 - ·)) (an.map (1 - ·)) τ) ↔
      (∃ σ, MeijerGSeparates an bm σ) :=
    ⟨fun ⟨τ, hτ⟩ ↦ ⟨-τ, (meijerGSeparates_map_one_sub an bm (-τ)).mp (by simpa using hτ)⟩,
     fun ⟨σ, hσ⟩ ↦ ⟨-σ, (meijerGSeparates_map_one_sub an bm σ).mpr hσ⟩⟩
  by_cases h : ∃ σ, MeijerGSeparates an bm σ
  · rw [meijerGContour_of_exists_separates (heq.mpr h), meijerGContour_of_exists_separates h,
      meijerGLineAbscissa_map_one_sub, meijerGLine_inv _ _ _ _ _ hx]
  · rw [meijerGContour_of_not_exists_separates (mt heq.mp h),
      meijerGContour_of_not_exists_separates h]

private lemma meijerGLineKernel_map_add (an ap bm bq : List ℂ) (s : ℂ) (ρ : ℂ) :
    meijerGLineKernel (an.map (· + ρ)) (ap.map (· + ρ)) (bm.map (· + ρ)) (bq.map (· + ρ)) (s + ρ) =
      meijerGLineKernel an ap bm bq s := by
  rw [meijerGLineKernel_def, meijerGLineKernel_def]
  simp only [List.map_map, Function.comp_def]
  have h1 : (an.map fun a ↦ Gamma (1 - (a + ρ) + (s + ρ))) = an.map fun a ↦ Gamma (1 - a + s) :=
    List.map_congr_left fun a _ ↦ by ring_nf
  have h2 : (bm.map fun b ↦ Gamma (b + ρ - (s + ρ))) = bm.map fun b ↦ Gamma (b - s) :=
    List.map_congr_left fun b _ ↦ by ring_nf
  have h3 : (ap.map fun a ↦ Gamma (a + ρ - (s + ρ))) = ap.map fun a ↦ Gamma (a - s) :=
    List.map_congr_left fun a _ ↦ by ring_nf
  have h4 : (bq.map fun b ↦ Gamma (1 - (b + ρ) + (s + ρ))) = bq.map fun b ↦ Gamma (1 - b + s) :=
    List.map_congr_left fun b _ ↦ by ring_nf
  rw [h1, h2, h3, h4]

/-- Translation invariance of `MeijerGSeparates` under simultaneous shift of parameters and
abscissa by `ρ : ℝ`. -/
theorem meijerGSeparates_map_add (an bm : List ℂ) (σ ρ : ℝ) :
    MeijerGSeparates (an.map (· + (ρ : ℂ))) (bm.map (· + (ρ : ℂ))) (σ + ρ) ↔
      MeijerGSeparates an bm σ := by
  simp only [meijerGSeparates_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, add_re, ofReal_re]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun a ha ↦ by linarith [h₁ a ha], fun b hb ↦ by linarith [h₂ b hb]⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun a ha ↦ by linarith [h₁ a ha], fun b hb ↦ by linarith [h₂ b hb]⟩⟩

private lemma foldl_max_map_add (l : List ℂ) (init ρ : ℝ) :
    (l.map (· + (ρ : ℂ))).foldl (fun acc x ↦ max acc (x.re - 1)) (init + ρ) =
      l.foldl (fun acc x ↦ max acc (x.re - 1)) init + ρ := by
  induction l generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, add_re, ofReal_re,
      show c.re + ρ - 1 = (c.re - 1) + ρ by ring, max_add_add_right]
    exact ih (max init (c.re - 1))

private lemma foldl_min_map_add (l : List ℂ) (init ρ : ℝ) :
    (l.map (· + (ρ : ℂ))).foldl (fun acc x ↦ min acc x.re) (init + ρ) =
      l.foldl (fun acc x ↦ min acc x.re) init + ρ := by
  induction l generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, add_re, ofReal_re, min_add_add_right]
    exact ih (min init c.re)

/-- Translation covariance of `meijerGLineAbscissa` when `an ≠ []` or `bm ≠ []`. -/
theorem meijerGLineAbscissa_map_add {an bm : List ℂ} (ρ : ℝ) (hne : an ≠ [] ∨ bm ≠ []) :
    meijerGLineAbscissa (an.map (· + (ρ : ℂ))) (bm.map (· + (ρ : ℂ))) =
      meijerGLineAbscissa an bm + ρ := by
  cases an with
  | nil =>
    cases bm with
    | nil => exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr hne)
    | cons b bs =>
      simp only [List.map_nil, List.map_cons, meijerGLineAbscissa, add_re, ofReal_re,
        foldl_min_map_add]
      ring
  | cons a as =>
    cases bm with
    | nil =>
      simp only [List.map_nil, List.map_cons, meijerGLineAbscissa, add_re, ofReal_re,
        show a.re + ρ - 1 = (a.re - 1) + ρ by ring, foldl_max_map_add]
      ring
    | cons b bs =>
      simp only [List.map_cons, meijerGLineAbscissa, add_re, ofReal_re,
        show a.re + ρ - 1 = (a.re - 1) + ρ by ring, foldl_max_map_add, foldl_min_map_add]
      ring

/-- Power-multiplier shift identity for `meijerGLine` on `(0, ∞)` (Gradshteyn--Ryzhik 9.31.5):
multiplying by `x ^ ρ` shifts all parameters and the vertical abscissa `σ` by `+ ρ`. -/
theorem meijerGLine_mul_rpow (an ap bm bq : List ℂ) (σ ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    ((x ^ ρ : ℝ) : ℂ) * meijerGLine an ap bm bq σ (x : ℂ) =
      meijerGLine (an.map (· + (ρ : ℂ))) (ap.map (· + (ρ : ℂ)))
        (bm.map (· + (ρ : ℂ))) (bq.map (· + (ρ : ℂ))) (σ + ρ) (x : ℂ) := by
  rw [meijerGLine_def, meijerGLine_def, mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [meijerGIntegrand_def, meijerGIntegrand_def]
  have hs : ((σ + ρ : ℝ) : ℂ) + (t : ℂ) * I = ((σ : ℂ) + (t : ℂ) * I) + (ρ : ℂ) := by
    push_cast; ring
  have hpow : ((x ^ ρ : ℝ) : ℂ) * (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) =
      (x : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + (ρ : ℂ)) := by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    rw [ofReal_cpow hx.le, cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0,
      cpow_def_of_ne_zero hx0, ← exp_add]
    congr 1; ring
  rw [hs, meijerGLineKernel_map_add, ← mul_assoc, mul_right_comm, hpow, mul_comm]

/-- Power-multiplier shift identity for `meijerGContour` on `(0, ∞)` (Gradshteyn--Ryzhik 9.31.5)
when at least one of `an` or `bm` is nonempty. -/
theorem meijerGContour_mul_rpow {an ap bm bq : List ℂ} {ρ x : ℝ}
    (hne : an ≠ [] ∨ bm ≠ []) (hx : 0 < x) :
    ((x ^ ρ : ℝ) : ℂ) * meijerGContour an ap bm bq (x : ℂ) =
      meijerGContour (an.map (· + (ρ : ℂ))) (ap.map (· + (ρ : ℂ)))
        (bm.map (· + (ρ : ℂ))) (bq.map (· + (ρ : ℂ))) (x : ℂ) := by
  have heq : (∃ τ, MeijerGSeparates (an.map (· + (ρ : ℂ))) (bm.map (· + (ρ : ℂ))) τ) ↔
      (∃ σ, MeijerGSeparates an bm σ) :=
    ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ - ρ, (meijerGSeparates_map_add an bm (τ - ρ) ρ).mp (by simpa using hτ)⟩,
     fun ⟨σ, hσ⟩ ↦ ⟨σ + ρ, (meijerGSeparates_map_add an bm σ ρ).mpr hσ⟩⟩
  by_cases h : ∃ σ, MeijerGSeparates an bm σ
  · rw [meijerGContour_of_exists_separates h, meijerGContour_of_exists_separates (heq.mpr h),
      meijerGLineAbscissa_map_add ρ hne, meijerGLine_mul_rpow _ _ _ _ _ _ hx]
  · rw [meijerGContour_of_not_exists_separates h,
      meijerGContour_of_not_exists_separates (mt heq.mp h), mul_zero]

end FunctionalIdentities

/-! ### Special Evaluations, Power-Law Interval Integrals, and Incomplete Beta Bridge -/

section EvaluationsAndIntegrals

/-- Exponential evaluation: $G_{0,1}^{1,0}(x \mid - ; 0) = e^{-x}$ for every `0 < x`. -/
theorem meijerGContour_exp_neg {x : ℝ} (hx : 0 < x) :
    meijerGContour [] [] [0] [] (x : ℂ) = (Real.exp (-x) : ℂ) := by
  have hsep : MeijerGSeparates [] [0] (-1) :=
    ⟨fun _ ha ↦ False.elim (List.not_mem_nil ha),
     fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; norm_num⟩
  rw [meijerGContour_of_exists_separates ⟨-1, hsep⟩, show meijerGLineAbscissa [] [0] = -1 by
    simp [meijerGLineAbscissa], meijerGLine_ofReal_eq_mellinInv, neg_neg]
  have hker : (fun s : ℂ ↦ meijerGLineKernel [] [] [0] [] (-s)) = Gamma := by
    ext s; simp [meijerGLineKernel_def]
  rw [hker, Complex.mellinInv_Gamma one_pos hx]

/-- Concrete benchmark evaluation at `x = 1`: `meijerGContour [] [] [0] [] 1 = exp (-1)`. -/
theorem meijerGContour_exp_neg_one :
    meijerGContour [] [] [0] [] 1 = (Real.exp (-1) : ℂ) := by
  simpa using meijerGContour_exp_neg one_pos

private lemma mellin_one_add_rpow_neg {a : ℝ} {s : ℂ} :
    mellin (fun w : ℝ ↦ (((1 + w) ^ (-a) : ℝ) : ℂ)) s = betaIntegral s ((a : ℂ) - s) := by
  let g : ℝ → ℂ := fun w ↦ (w : ℂ) ^ (s - 1) * (((1 + w) ^ (-a) : ℝ) : ℂ)
  have himg : (fun u : ℝ ↦ u / (1 - u)) '' Ioo (0 : ℝ) 1 = Ioi 0 := by
    simpa using TauCeti.image_div_one_sub_Ioo (zero_lt_one : (0 : ℝ) < 1)
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo
    (fun u hu ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt hu.2)).hasDerivWithinAt)
    (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self) g
  rw [himg] at hjac
  have hmellin : mellin (fun w : ℝ ↦ (((1 + w) ^ (-a) : ℝ) : ℂ)) s = ∫ w in Ioi 0, g w := by
    rw [mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by simp [g, smul_eq_mul]
  rw [hmellin, hjac, betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set (Ioo_ae_eq_Ioc' Real.volume_singleton)]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hw0 : 0 < u / (1 - u) := div_pos hu0 hu1
  have h1w : 1 + u / (1 - u) = (1 - u)⁻¹ := by field_simp [hu1.ne']; ring
  dsimp only [g]
  rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu1)), real_smul, h1w,
    Real.inv_rpow hu1.le, Real.rpow_neg hu1.le, inv_inv]
  have hcu : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
  have hc1u : ((1 - u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu1.ne'
  have hcw : ((u / (1 - u) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw0.ne'
  have hsub : (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
  rw [hsub, ofReal_cpow hu1.le a,
    show (((1 - u) ^ 2)⁻¹ : ℝ) = (1 - u) ^ (-2 : ℝ) by
      rw [Real.rpow_neg hu1.le, Real.rpow_two],
    ofReal_cpow hu1.le (-2), cpow_def_of_ne_zero hcw, cpow_def_of_ne_zero hcu,
    cpow_def_of_ne_zero hc1u, cpow_def_of_ne_zero hc1u, cpow_def_of_ne_zero hc1u,
    ← ofReal_log hw0.le, ← ofReal_log hu0.le, ← ofReal_log hu1.le,
    Real.log_div hu0.ne' hu1.ne']
  push_cast
  rw [← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

/-- Binomial power evaluation: $G_{1,1}^{1,1}(x \mid 1 - a ; 0) = \Gamma(a)(1 + x)^{-a}$ for
`0 < a` and `0 < x`. -/
theorem meijerGContour_one_add_rpow_neg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    meijerGContour [1 - (a : ℂ)] [] [0] [] (x : ℂ) = ((Real.Gamma a * (1 + x) ^ (-a) : ℝ) : ℂ) := by
  have hsep : MeijerGSeparates [1 - (a : ℂ)] [0] (-a / 2) := by
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hz; simp; linarith
    · obtain rfl := List.mem_singleton.mp hz; simp; linarith
  have hlen : ([] : List ℂ).length + ([] : List ℂ).length <
      [1 - (a : ℂ)].length + [(0 : ℂ)].length := by simp
  rw [meijerGContour_eq_meijerGLine hlen hsep hx, meijerGLine_ofReal_eq_mellinInv, neg_div, neg_neg]
  let f : ℝ → ℂ := fun u ↦ ((Real.Gamma a * (1 + u) ^ (-a) : ℝ) : ℂ)
  have hf_conv : MellinConvergent f ((a / 2 : ℝ) : ℂ) := by
    have hreal := (TauCeti.integrableOn_rpow_mul_one_add_rpow (half_pos ha) (half_pos ha)).const_mul
      |Real.Gamma a|
    have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (((a / 2 : ℝ) : ℂ) - 1) • f u) (Ioi 0) := by
      intro u hu
      have hu0 : 0 < u := hu
      have h1u : 0 < 1 + u := by linarith
      have hpow : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ (((a / 2 : ℝ) : ℂ) - 1)) u :=
        continuousAt_ofReal_cpow_const u _ (Or.inr hu0.ne')
      have hf_at : ContinuousAt f u :=
        continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
            continuousAt_const (Or.inl (by dsimp; linarith))))
      exact (hpow.smul hf_at).continuousWithinAt
    refine hreal.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu0 : 0 < u := hu
    have h1u : 0 < 1 + u := by linarith
    dsimp only [f]
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hu0, norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos h1u _)]
    have hre : (((a / 2 : ℝ) : ℂ) - 1).re = a / 2 - 1 := by simp
    rw [hre, show -(a / 2 + a / 2) = -a by ring]
    ring_nf; exact le_rfl
  have hmellin_line : ∀ t : ℝ, mellin f (((a / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      meijerGLineKernel [1 - (a : ℂ)] [] [0] [] (-(((a / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    intro t
    set s : ℂ := ((a / 2 : ℝ) : ℂ) + (t : ℂ) * I
    have hs_re : 0 < s.re := by simp [s]; linarith
    have hsa_re : 0 < ((a : ℂ) - s).re := by simp [s]; linarith
    have hf_pull : mellin f s = (Real.Gamma a : ℂ) *
        mellin (fun w : ℝ ↦ (((1 + w) ^ (-a) : ℝ) : ℂ)) s := by
      rw [mellin, mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      dsimp only [f, smul_eq_mul]; push_cast; ring
    rw [hf_pull, mellin_one_add_rpow_neg,
      betaIntegral_eq_Gamma_mul_div s ((a : ℂ) - s) hs_re hsa_re,
      show s + ((a : ℂ) - s) = (a : ℂ) by ring, Complex.Gamma_ofReal,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne')]
    simp only [meijerGLineKernel_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, div_one]
    have h1 : (1 : ℂ) - (1 - (a : ℂ)) + -s = (a : ℂ) - s := by ring
    have h2 : (0 : ℂ) - -s = s := by ring
    rw [h1, h2, mul_comm]
  have hFf_vert : VerticalIntegrable (mellin f) (a / 2) := by
    refine (verticalIntegrable_meijerGLineKernel_neg (ap := []) (bq := []) hsep hlen).congr ?_
    filter_upwards with t
    simpa [neg_div] using (hmellin_line t).symm
  have hfx : ContinuousAt f x := by
    dsimp only [f]
    exact continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
        continuousAt_const (Or.inl (by dsimp; linarith))))
  have heq_inv : mellinInv (a / 2) (fun s ↦ meijerGLineKernel [1 - (a : ℂ)] [] [0] [] (-s)) x =
      mellinInv (a / 2) (mellin f) x := by
    rw [mellinInv, mellinInv]
    congr 1
    exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [hmellin_line t])
  rw [heq_inv, mellinInv_mellin_eq (a / 2) f hx hf_conv hFf_vert hfx]

private lemma cpow_rpow_factor {d w α β : ℝ} (hd : 0 < d) (hw : 0 < w) (s : ℂ) :
    ((d ^ (β - 1) : ℝ) : ℂ) * ((w * d ^ α : ℝ) : ℂ) ^ s =
      (d : ℂ) ^ (((β : ℝ) : ℂ) + (α : ℂ) * s - 1) * (w : ℂ) ^ s := by
  have hwd : 0 < w * d ^ α := mul_pos hw (Real.rpow_pos_of_pos hd α)
  rw [ofReal_cpow hd.le, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hd.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hwd.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hd.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw.ne'),
    ← ofReal_log hd.le, ← ofReal_log hwd.le, ← ofReal_log hw.le,
    Real.log_mul hw.ne' (Real.rpow_pos_of_pos hd α).ne', Real.log_rpow hd]
  push_cast
  rw [← exp_add, ← exp_add]
  congr 1
  ring

private lemma meijerGLineKernel_cons_ratio (an ap bm bq : List ℂ) {α β σ t : ℝ}
    (hα : 0 < α) (hβ : 0 < β + α * σ) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * I
    (((β : ℝ) : ℂ) + (α : ℂ) * s)⁻¹ * meijerGLineKernel an ap bm bq s =
      (α : ℂ)⁻¹ *
        meijerGLineKernel ((1 - (β / α : ℝ) : ℂ) :: an) ap bm ((-(β / α : ℝ) : ℂ) :: bq) s := by
  intro s
  set z : ℂ := ((β / α : ℝ) : ℂ) + s
  have hz_re : 0 < z.re := by
    simp only [z, s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    rw [div_add' _ _ _ hα.ne', mul_comm σ α]
    exact div_pos hβ hα
  have hz_ne : z ≠ 0 := fun h ↦ hz_re.ne' (by simp [h])
  have hrec : z⁻¹ = Gamma z / Gamma (z + 1) := by
    have hG : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos hz_re
    rw [Gamma_add_one z hz_ne]
    field_simp
  have hlin : ((β : ℝ) : ℂ) + (α : ℂ) * s = (α : ℂ) * z := by
    dsimp only [z]
    have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
    push_cast; field_simp [hαc]
  have ha1 : (1 : ℂ) - (1 - (β / α : ℝ) : ℂ) + s = z := by dsimp only [z]; ring
  have hb1 : (1 : ℂ) - (-(β / α : ℝ) : ℂ) + s = z + 1 := by dsimp only [z]; ring
  rw [hlin, mul_inv, mul_assoc, hrec]
  congr 1
  rw [meijerGLineKernel_def, meijerGLineKernel_def]
  simp only [List.map_cons, List.prod_cons, ha1, hb1]
  ring

/-- Power-weighted integral of `meijerGLine` from `0` to `u` (`0 < u`) when `0 < β + α * σ`. -/
theorem intervalIntegral_zero_rpow_mul_meijerGLine {an ap bm bq : List ℂ}
    {u α β σ w : ℝ} (hu : 0 < u) (hα : 0 < α)
    (hsep : MeijerGSeparates an bm σ) (hlen : ap.length + bq.length < an.length + bm.length)
    (hβ : 0 < β + α * σ) (hw : 0 < w) :
    (∫ d in (0 : ℝ)..u,
      ((d ^ (β - 1) : ℝ) : ℂ) * meijerGLine an ap bm bq σ ((w * d ^ α : ℝ) : ℂ)) =
      (α : ℂ)⁻¹ * (((u ^ β : ℝ) : ℂ) *
        meijerGLine ((1 - (β / α : ℝ) : ℂ) :: an) ap bm ((-(β / α : ℝ) : ℂ) :: bq) σ
          ((w * u ^ α : ℝ) : ℂ)) := by
  let F : ℝ → ℝ → ℂ := fun d t ↦
    ((d ^ (β - 1) : ℝ) : ℂ) *
      meijerGIntegrand an ap bm bq ((w * d ^ α : ℝ) : ℂ) ((σ : ℂ) + (t : ℂ) * I)
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (uIoc 0 u)).prod volume), p.1 ∈ uIoc 0 u :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (uIoc 0 u)) (ν := volume)).ae
      (ae_restrict_mem measurableSet_uIoc)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (uIoc 0 u)).prod volume) := by
    let G : ℝ × ℝ → ℂ := fun p ↦ ((p.1 ^ (β - 1) : ℝ) : ℂ) *
      (meijerGLineKernel an ap bm bq ((σ : ℂ) + (p.2 : ℂ) * I) *
        Complex.exp (((Real.log (w * p.1 ^ α) : ℝ) : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)))
    have hker_m : Measurable fun p : ℝ × ℝ ↦
        meijerGLineKernel an ap bm bq ((σ : ℂ) + (p.2 : ℂ) * I) :=
      (continuous_meijerGLineKernel_line hsep).measurable.comp measurable_snd
    have hp_m : Measurable fun p : ℝ × ℝ ↦
        Complex.exp (((Real.log (w * p.1 ^ α) : ℝ) : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.measurable_ofReal.comp
          (Real.measurable_log.comp (measurable_const.mul (measurable_fst.pow_const _)))).mul
          (measurable_const.add ((Complex.measurable_ofReal.comp measurable_snd).mul
            measurable_const)))
    have hG_meas : Measurable G :=
      (Complex.measurable_ofReal.comp (measurable_fst.pow_const _)).mul (hker_m.mul hp_m)
    refine hG_meas.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with p hp
    rw [uIoc_of_le hu.le] at hp
    have hwd : 0 < w * p.1 ^ α := mul_pos hw (Real.rpow_pos_of_pos hp.1 α)
    dsimp only [Function.uncurry, F, G]
    rw [meijerGIntegrand_def, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hwd.ne'),
      ← ofReal_log hwd.le]
  have hp_int : Integrable (fun d : ℝ ↦ d ^ (β - 1 + α * σ))
      (volume.restrict (uIoc 0 u)) := by
    rw [uIoc_of_le hu.le]
    exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u)
      (by linarith : -1 < β - 1 + α * σ)).1
  have hq_int : Integrable
      (fun t : ℝ ↦ ‖meijerGIntegrand an ap bm bq (w : ℂ) ((σ : ℂ) + (t : ℂ) * I)‖) volume :=
    (integrable_meijerGIntegrand_of_pos hsep hlen hw).norm
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (uIoc 0 u)).prod volume) := by
    refine (hp_int.smul_prod hq_int).mono' hF_meas ?_
    filter_upwards [hae] with p hp
    rw [uIoc_of_le hu.le] at hp
    have hd : 0 < p.1 := hp.1
    dsimp only [Function.uncurry, F, smul_eq_mul]
    rw [meijerGIntegrand_def, meijerGIntegrand_def, mul_left_comm, cpow_rpow_factor hd hw,
      norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hd]
    have hre : (((β : ℝ) : ℂ) + (α : ℂ) * ((σ : ℂ) + (p.2 : ℂ) * I) - 1).re =
        β - 1 + α * σ := by simp; ring
    rw [hre]; ring_nf; exact le_rfl
  have hpull : (∫ d in (0 : ℝ)..u,
      ((d ^ (β - 1) : ℝ) : ℂ) * meijerGLine an ap bm bq σ ((w * d ^ α : ℝ) : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ d in (0 : ℝ)..u, ∫ t : ℝ, F d t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (.of_forall fun d _ ↦ ?_)
    dsimp only [F]
    rw [meijerGLine_def, mul_left_comm, ← integral_const_mul]
  rw [hpull, MeasureTheory.intervalIntegral_integral_swap hF_int, meijerGLine_def, ← mul_assoc,
    mul_left_comm ((α : ℂ)⁻¹ * ((u ^ β : ℝ) : ℂ)) (2 * Real.pi : ℂ)⁻¹]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  let r : ℂ := ((β : ℝ) : ℂ) + (α : ℂ) * s - 1
  have hr_re : -1 < r.re := by simp [r, s]; linarith
  have hr1_ne : r + 1 ≠ 0 := fun h ↦ by
    have : 0 < (r + 1).re := by simp [r, s]; linarith
    rw [h, zero_re] at this; exact lt_irrefl 0 this
  have hd_congr : (∫ d in (0 : ℝ)..u, F d t) =
      (∫ d in (0 : ℝ)..u, (d : ℂ) ^ r) * (meijerGLineKernel an ap bm bq s * (w : ℂ) ^ s) := by
    rw [← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_of_le hu.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun d hd ↦ ?_
    dsimp only [F]
    rw [meijerGIntegrand_def, mul_left_comm, cpow_rpow_factor hd.1 hw s, mul_left_comm]
  rw [hd_congr, integral_cpow (Or.inl hr_re), ofReal_zero, zero_cpow hr1_ne, sub_zero,
    show r + 1 = ((β : ℝ) : ℂ) + (α : ℂ) * s by dsimp only [r]; ring]
  have hu_pow : (u : ℂ) ^ (((β : ℝ) : ℂ) + (α : ℂ) * s) * (w : ℂ) ^ s =
      ((u ^ β : ℝ) : ℂ) * ((w * u ^ α : ℝ) : ℂ) ^ s := by
    have h := cpow_rpow_factor (α := α) (β := β + 1) hu hw s
    rw [show ((β + 1 : ℝ) : ℂ) + (α : ℂ) * s - 1 = ((β : ℝ) : ℂ) + (α : ℂ) * s by
      push_cast; ring] at h
    simpa [add_sub_cancel_right] using h.symm
  rw [div_eq_mul_inv]
  calc (u : ℂ) ^ (((β : ℝ) : ℂ) + (α : ℂ) * s) * (((β : ℝ) : ℂ) + (α : ℂ) * s)⁻¹ *
        (meijerGLineKernel an ap bm bq s * (w : ℂ) ^ s)
      = ((u : ℂ) ^ (((β : ℝ) : ℂ) + (α : ℂ) * s) * (w : ℂ) ^ s) *
          ((((β : ℝ) : ℂ) + (α : ℂ) * s)⁻¹ * meijerGLineKernel an ap bm bq s) := by ring
    _ = (((u ^ β : ℝ) : ℂ) * ((w * u ^ α : ℝ) : ℂ) ^ s) * ((α : ℂ)⁻¹ *
          meijerGLineKernel ((1 - (β / α : ℝ) : ℂ) :: an) ap bm ((-(β / α : ℝ) : ℂ) :: bq) s) := by
        rw [hu_pow, meijerGLineKernel_cons_ratio an ap bm bq hα hβ]
    _ = ((α : ℂ)⁻¹ * ((u ^ β : ℝ) : ℂ)) *
          meijerGIntegrand ((1 - (β / α : ℝ) : ℂ) :: an) ap bm ((-(β / α : ℝ) : ℂ) :: bq)
            ((w * u ^ α : ℝ) : ℂ) s := by
        rw [meijerGIntegrand_def]; ring

private lemma intervalIntegrable_zero_rpow_mul_meijerGLine {an ap bm bq : List ℂ}
    {u α β σ w : ℝ} (hu : 0 < u)
    (hsep : MeijerGSeparates an bm σ) (hlen : ap.length + bq.length < an.length + bm.length)
    (hβ : 0 < β + α * σ) (hw : 0 < w) :
    IntervalIntegrable
      (fun d : ℝ ↦ ((d ^ (β - 1) : ℝ) : ℂ) * meijerGLine an ap bm bq σ ((w * d ^ α : ℝ) : ℂ))
      volume 0 u := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le]
  have hp : IntegrableOn (fun d : ℝ ↦ d ^ (β - 1 + α * σ)) (Ioc 0 u) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u)
      (by linarith : -1 < β - 1 + α * σ)).1
  have hcont_g : ContinuousOn (fun d : ℝ ↦
      ((d ^ (β - 1) : ℝ) : ℂ) * meijerGLine an ap bm bq σ ((w * d ^ α : ℝ) : ℂ)) (Ioc 0 u) := by
    have h1 : ContinuousOn (fun d : ℝ ↦ ((d ^ (β - 1) : ℝ) : ℂ)) (Ioc 0 u) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun d hd ↦ Or.inl hd.1.ne')
    have h2 : ContinuousOn (fun d : ℝ ↦
        meijerGLine an ap bm bq σ ((w * d ^ α : ℝ) : ℂ)) (Ioc 0 u) := by
      have hm := MeasureTheory.continuousOn_mellinInv
        (verticalIntegrable_meijerGLineKernel_neg (ap := ap) (bq := bq) hsep hlen)
      have harg : ContinuousOn (fun d : ℝ ↦ w * d ^ α) (Ioc 0 u) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun d hd ↦ Or.inl hd.1.ne')
      have hcomp := hm.comp harg fun d hd ↦ mul_pos hw (Real.rpow_pos_of_pos hd.1 α)
      refine hcomp.congr fun d hd ↦ ?_
      exact meijerGLine_ofReal_eq_mellinInv an ap bm bq σ (w * d ^ α)
    exact h1.mul h2
  let K : ℝ := (2 * Real.pi)⁻¹ *
    ∫ t : ℝ, ‖meijerGIntegrand an ap bm bq (w : ℂ) ((σ : ℂ) + (t : ℂ) * I)‖
  refine (hp.const_mul K).mono' (hcont_g.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
  have hd_pos : 0 < d := hd.1
  have hnorm_line : ‖meijerGLine an ap bm bq σ ((w * d ^ α : ℝ) : ℂ)‖ ≤ K * d ^ (α * σ) := by
    dsimp only [K]
    rw [meijerGLine_def, norm_mul, norm_inv,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbd_int : (∫ t : ℝ, ‖meijerGIntegrand an ap bm bq ((w * d ^ α : ℝ) : ℂ)
        ((σ : ℂ) + (t : ℂ) * I)‖) =
        (∫ t : ℝ, ‖meijerGIntegrand an ap bm bq (w : ℂ) ((σ : ℂ) + (t : ℂ) * I)‖) *
          d ^ (α * σ) := by
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [meijerGIntegrand_def, norm_mul]
      have hwd : 0 < w * d ^ α := mul_pos hw (Real.rpow_pos_of_pos hd_pos α)
      have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      rw [norm_cpow_eq_rpow_re_of_pos hwd, norm_cpow_eq_rpow_re_of_pos hw, hre,
        Real.mul_rpow hw.le (Real.rpow_nonneg hd_pos.le α), ← Real.rpow_mul hd_pos.le]
      ring
    calc ‖∫ t : ℝ, meijerGIntegrand an ap bm bq ((w * d ^ α : ℝ) : ℂ) ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t : ℝ, ‖meijerGIntegrand an ap bm bq ((w * d ^ α : ℝ) : ℂ)
            ((σ : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
      _ = (∫ t : ℝ, ‖meijerGIntegrand an ap bm bq (w : ℂ) ((σ : ℂ) + (t : ℂ) * I)‖) *
            d ^ (α * σ) := hbd_int
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
  calc d ^ (β - 1) * ‖meijerGLine an ap bm bq σ ((w * d ^ α : ℝ) : ℂ)‖
      ≤ d ^ (β - 1) * (K * d ^ (α * σ)) :=
        mul_le_mul_of_nonneg_left hnorm_line (Real.rpow_nonneg hd_pos.le _)
    _ = K * (d ^ (β - 1) * d ^ (α * σ)) := by ring
    _ = K * d ^ (β - 1 + α * σ) := by rw [← Real.rpow_add hd_pos]

/-- Power-weighted integral of `meijerGLine` over `[r₀, r₂]` (`0 < r₀ ≤ r₂`) when
`0 < β + α * σ` and `0 < α`. -/
theorem intervalIntegral_rpow_mul_meijerGLine {an ap bm bq : List ℂ}
    {r₀ r₂ α β σ w : ℝ} (hr₀ : 0 < r₀) (hr₀₂ : r₀ ≤ r₂) (hα : 0 < α)
    (hsep : MeijerGSeparates an bm σ) (hlen : ap.length + bq.length < an.length + bm.length)
    (hβ : 0 < β + α * σ) (hw : 0 < w) :
    (∫ d in r₀..r₂,
      ((d ^ (β - 1) : ℝ) : ℂ) * meijerGLine an ap bm bq σ ((w * d ^ α : ℝ) : ℂ)) =
      (α : ℂ)⁻¹ * (((r₂ ^ β : ℝ) : ℂ) *
        meijerGLine ((1 - (β / α : ℝ) : ℂ) :: an) ap bm ((-(β / α : ℝ) : ℂ) :: bq) σ
          ((w * r₂ ^ α : ℝ) : ℂ)) -
      (α : ℂ)⁻¹ * (((r₀ ^ β : ℝ) : ℂ) *
        meijerGLine ((1 - (β / α : ℝ) : ℂ) :: an) ap bm ((-(β / α : ℝ) : ℂ) :: bq) σ
          ((w * r₀ ^ α : ℝ) : ℂ)) := by
  have hr₂ : 0 < r₂ := hr₀.trans_le hr₀₂
  have hi₀ := intervalIntegrable_zero_rpow_mul_meijerGLine hr₀ hsep hlen hβ hw
  have hi₂ := intervalIntegrable_zero_rpow_mul_meijerGLine hr₂ hsep hlen hβ hw
  have hi := hi₀.symm.trans hi₂
  have hsub := intervalIntegral.integral_add_adjacent_intervals hi₀ hi
  rw [← intervalIntegral_zero_rpow_mul_meijerGLine hr₂ hα hsep hlen hβ hw,
    ← intervalIntegral_zero_rpow_mul_meijerGLine hr₀ hα hsep hlen hβ hw, ← hsub]
  ring

end EvaluationsAndIntegrals

end Complex
