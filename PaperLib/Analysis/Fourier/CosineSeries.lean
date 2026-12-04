/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Completeness of the Fourier cosine system on an interval and `W₀^⊥` mean characterization

On an interval `[a, b]` with `a < b`, the cosine modes `x ↦ cos (k π (x - a) / (b - a))` for
`k = 0, 1, 2, …` are the eigenfunctions of `-d²/dx²` with homogeneous Neumann boundary conditions.
This file establishes their orthogonality and $L^2$ norm (`TauCeti.integral_cos_mul_cos_eq_zero`,
`TauCeti.integral_cos_sq`), their $L^2(a, b)$ completeness via even reflection about `a`
(`TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero`), the mean-constancy characterization of
functions orthogonal to all positive-frequency cosine modes
(`TauCeti.ae_eq_const_of_forall_pos_integral_mul_cos_eq_zero`), and the bivariate Fubini
characterization of the orthogonal complement $W_0^\perp$ of zero-mean temporal functions in
$L^2((a, b) \times S)$ (`TauCeti.ae_eq_const_integral_of_forall_pos_integral_mul_cos_eq_zero`,
`TauCeti.ae_eq_const_integral_of_forall_zeroMean_integral_mul_eq_zero`,
`TauCeti.ae_eq_zero_integral_of_forall_zeroMean_integral_mul_eq_zero`).

## Main declarations

* `TauCeti.integral_cos_mul_cos_eq_zero`: orthogonality of distinct cosine modes on `[a, b]`.
* `TauCeti.integral_cos_sq`: exact $L^2$ norm squared of `x ↦ cos (k π (x - a) / (b - a))` on
  `[a, b]`, equal to `b - a` for `k = 0` and `(b - a) / 2` for `k > 0`.
* `TauCeti.evenExtension`: even reflection of a function about `a` (as a complex-valued map),
  with `@[simp, grind =]` evaluation lemmas on `(a, ∞)` and `(-∞, a]`.
* `TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero`: $L^2$ completeness of the full cosine
  system `{cos (k π (x - a) / (b - a)) : k ∈ ℕ}` on `(a, b]`.
* `TauCeti.ae_eq_const_of_forall_pos_integral_mul_cos_eq_zero`: a function in $L^2(a, b)$
  orthogonal to `cos (k π (x - a) / (b - a))` for all `k ≥ 1` is a.e. equal to its mean
  `(∫ x in a..b, g x) / (b - a)`.
* `TauCeti.memLp_integral_of_memLp_prod`: $L^2$-regularity of spatial means of bivariate $L^2$
  functions over finite-measure slices.
* `TauCeti.ae_eq_const_integral_of_forall_pos_integral_mul_cos_eq_zero`: bivariate spatial-mean
  constancy under orthogonality to all positive-frequency cosine modes.
* `TauCeti.ae_eq_const_integral_of_forall_zeroMean_integral_mul_eq_zero` and
  `TauCeti.ae_eq_zero_integral_of_forall_zeroMean_integral_mul_eq_zero`: Fubini characterization of
  $W_0^\perp$ in $L^2((a, b) \times S)$.
* `TauCeti.not_ae_eq_const_cos_pi_mul` and
  `TauCeti.forall_pos_integral_const_mul_cos_eq_zero`: nontrivial witnesses separating the
  hypotheses and conclusion.
-/

@[expose] public section

open MeasureTheory Set Complex intervalIntegral
open scoped Real Interval

namespace TauCeti

section Orthogonality

variable {a b : ℝ}

/-- Rescaling the affine variable `x ↦ k * π * (x - a) / (b - a)` to `u ∈ [0, π]` reduces
integrals of cosine products on `[a, b]` to standard integrals on `[0, π]`. -/
private theorem integral_cos_mul_cos_scale (hab : a ≠ b) (m n : ℕ) :
    ∫ x in a..b,
        Real.cos (m * π * (x - a) / (b - a)) * Real.cos (n * π * (x - a) / (b - a)) =
      (b - a) / π * ∫ u in (0 : ℝ)..π, Real.cos (m * u) * Real.cos (n * u) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hpi : π / (b - a) ≠ 0 := div_ne_zero Real.pi_ne_zero hba
  let c : ℝ := π / (b - a)
  have hsub := intervalIntegral.integral_comp_mul_sub
    (fun t : ℝ ↦ Real.cos (m * t) * Real.cos (n * t)) (a := a) (b := b) hpi (c * a)
  have hleft : c * a - c * a = 0 := sub_self _
  have hright : c * b - c * a = π := by
    simp only [c]
    rw [← mul_sub, div_mul_cancel₀ _ hba]
  have hf : ∀ x : ℝ, c * x - c * a = c * (x - a) := fun x ↦ by ring
  rw [hleft, hright] at hsub
  have hsub' : ∫ x in a..b,
      Real.cos (m * (c * (x - a))) * Real.cos (n * (c * (x - a))) =
      c⁻¹ • ∫ x in (0 : ℝ)..π, Real.cos (m * x) * Real.cos (n * x) := by
    refine Eq.trans ?_ hsub
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hf]
  have hrhs : ∫ x in a..b,
      Real.cos (m * π * (x - a) / (b - a)) * Real.cos (n * π * (x - a) / (b - a)) =
      ∫ x in a..b,
        Real.cos (m * (c * (x - a))) * Real.cos (n * (c * (x - a))) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [c]
    ring_nf
  rw [hrhs, hsub', smul_eq_mul, inv_div]

/-- On `[0, π]`, the integral of `cos (k * u)` vanishes for every nonzero integer `k`. -/
private theorem integral_cos_int_mul_zero_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ u in (0 : ℝ)..π, Real.cos (k * u) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u) hk' (a := 0) (b := π)
  rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, Real.sin_int_mul_pi, smul_zero] at h
  exact h

/-- **Orthogonality of the Fourier cosine system on an interval.** For distinct natural numbers
`m ≠ n`, the cosine modes `cos (m π (x - a) / (b - a))` and `cos (n π (x - a) / (b - a))` are
orthogonal on `[a, b]`. -/
theorem integral_cos_mul_cos_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in a..b,
        Real.cos (m * π * (x - a) / (b - a)) * Real.cos (n * π * (x - a) / (b - a)) = 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [integral_cos_mul_cos_scale hab m n]
    have htrig : ∀ u : ℝ,
        Real.cos (m * u) * Real.cos (n * u) =
          (Real.cos (((m : ℤ) + n : ℤ) * u) + Real.cos (((m : ℤ) - n : ℤ) * u)) / 2 := by
      intro u
      have h1 := Real.cos_add (m * u) (n * u)
      have h2 := Real.cos_sub (m * u) (n * u)
      have ha : (((m : ℤ) + n : ℤ) : ℝ) * u = (m : ℝ) * u + (n : ℝ) * u := by
        push_cast; ring
      have hs : (((m : ℤ) - n : ℤ) : ℝ) * u = (m : ℝ) * u - (n : ℝ) * u := by
        push_cast; ring
      rw [ha, hs, h1, h2]
      ring
    simp_rw [htrig, intervalIntegral.integral_div]
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ Real.cos (((m : ℤ) + n : ℤ) * u)) volume 0 π :=
      (Continuous.comp Real.continuous_cos (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ Real.cos (((m : ℤ) - n : ℤ) * u)) volume 0 π :=
      (Continuous.comp Real.continuous_cos (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2]
    have hadd : (m : ℤ) + n ≠ 0 := by omega
    have hsub : (m : ℤ) - n ≠ 0 := by omega
    rw [integral_cos_int_mul_zero_pi hadd, integral_cos_int_mul_zero_pi hsub]
    simp

/-- **$L^2$ norm squared of a Fourier cosine mode on `[a, b]`.** For `k = 0`, the integral of
`cos (0 * π * (x - a) / (b - a)) ^ 2` over `a..b` is `b - a`; for `k > 0`, it is `(b - a) / 2`. -/
theorem integral_cos_sq (k : ℕ) :
    ∫ x in a..b, Real.cos (k * π * (x - a) / (b - a)) ^ 2 =
      if k = 0 then b - a else (b - a) / 2 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp
    · have hsq : ∀ u : ℝ, Real.cos (k * u) ^ 2 = (1 + Real.cos (((2 * k : ℕ) : ℤ) * u)) / 2 := by
        intro u
        have h := Real.cos_two_mul (k * u)
        have h2 : (((2 * k : ℕ) : ℤ) : ℝ) * u = 2 * ((k : ℝ) * u) := by push_cast; ring
        rw [h2, h]
        ring
      have hscale := integral_cos_mul_cos_scale hab k k
      simp_rw [← sq] at hscale
      rw [hscale]
      simp_rw [hsq, intervalIntegral.integral_div]
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 π :=
        continuous_const.intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun u : ℝ ↦ Real.cos (((2 * k : ℕ) : ℤ) * u)) volume 0 π :=
        (Continuous.comp Real.continuous_cos (by fun_prop)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, mul_one, integral_cos_int_mul_zero_pi (by omega), add_zero]
      field_simp [Real.pi_ne_zero]

/-- Specialization of `TauCeti.integral_cos_sq` for `k = 0`. -/
@[grind =]
theorem integral_cos_sq_zero :
    ∫ x in a..b, Real.cos ((0 : ℕ) * π * (x - a) / (b - a)) ^ 2 = b - a := by
  simp

/-- Specialization of `TauCeti.integral_cos_sq` for `0 < k`. -/
theorem integral_cos_sq_pos {k : ℕ} (hk : 0 < k) :
    ∫ x in a..b, Real.cos (k * π * (x - a) / (b - a)) ^ 2 = (b - a) / 2 := by
  simp [integral_cos_sq, hk.ne']

end Orthogonality

section Completeness

variable {a b : ℝ}

/-- The even reflection of `g : ℝ → ℝ` about `a`, valued in `ℂ`: equal to `(g x : ℂ)` on
`(a, ∞)` and `(g (2 * a - x) : ℂ)` on `(-∞, a]`. -/
noncomputable def evenExtension (a : ℝ) (g : ℝ → ℝ) : ℝ → ℂ := by
  classical
  exact (Ioi a).piecewise (fun x ↦ (g x : ℂ)) fun x ↦ (g (2 * a - x) : ℂ)

theorem evenExtension_def (a : ℝ) (g : ℝ → ℝ) :
    evenExtension a g =
      let := Classical.propDecidable
      (Ioi a).piecewise (fun x ↦ (g x : ℂ)) fun x ↦ (g (2 * a - x) : ℂ) := by
  classical
  rfl

@[simp, grind =]
theorem evenExtension_of_lt {g : ℝ → ℝ} {x : ℝ} (hx : a < x) :
    evenExtension a g x = (g x : ℂ) := by
  classical
  rw [evenExtension, Set.piecewise_eq_of_mem _ _ _ (by simpa using hx)]

@[simp, grind =]
theorem evenExtension_of_le {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ a) :
    evenExtension a g x = (g (2 * a - x) : ℂ) := by
  classical
  rw [evenExtension, Set.piecewise_eq_of_notMem _ _ _ (by simpa using hx)]

/-- The sum of a Fourier monomial on `[2a - b, b]` at `y` and at its reflection `2a - y` about `a`
is a multiple of `cos (n π (y - a) / (b - a))`. -/
private theorem fourier_add_fourier_reflect (hab : a < b) (n : ℤ) (y : ℝ) :
    fourier (-n) (y : AddCircle (b - (2 * a - b))) +
        fourier (-n) ((2 * a - y : ℝ) : AddCircle (b - (2 * a - b))) =
      2 * exp (-(π * I * n * a / (b - a))) * (Real.cos (n * π * (y - a) / (b - a)) : ℂ) := by
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.ne')
  set C : ℂ := -(π * I * n * a / (b - a))
  set Y : ℂ := ((n * π * (y - a) / (b - a) : ℝ) : ℂ)
  have hrhs : 2 * exp C * ((exp (Y * I) + exp (-Y * I)) / 2) =
      exp (C + -Y * I) + exp (C + Y * I) := by
    rw [exp_add, exp_add]
    ring
  rw [fourier_coe_apply, fourier_coe_apply, ofReal_cos, cos, hrhs]
  congr 2 <;>
  · simp only [C, Y]
    push_cast
    rw [show (b : ℂ) - (2 * a - b) = 2 * (b - a) by ring]
    field_simp
    ring

/-- Orthogonality to the cosines `cos (k π (x - a) / (b - a))` for `k : ℕ` extends to every integer
frequency, since `cos` is even. -/
private theorem integral_mul_cos_intCast_eq_zero {g : ℝ → ℝ}
    (h : ∀ k : ℕ, ∫ x in a..b, g x * Real.cos (k * π * (x - a) / (b - a)) = 0)
    (n : ℤ) : ∫ x in a..b, g x * Real.cos (n * π * (x - a) / (b - a)) = 0 := by
  rcases n with k | k
  · simpa using h k
  · have hk := h (k + 1)
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul, neg_div, Real.cos_neg]
    simpa using hk

/-- The even extension of a function square integrable on `(a, b]` is square integrable on
`(2a - b, b]`. -/
private theorem memLp_evenExtension (hab : a < b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    MemLp (evenExtension a g) 2 (volume.restrict (Ioc (2 * a - b) b)) := by
  classical
  have hset1 : Ioi a ∩ Ioc (2 * a - b) b = Ioc a b := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.1], hx.2⟩⟩
  have hset2 : (Ioi a)ᶜ ∩ Ioc (2 * a - b) b = Ioc (2 * a - b) a := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
  rw [evenExtension_def]
  refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Ioi, hset1]
    exact hg.ofReal
  · rw [Measure.restrict_restrict measurableSet_Ioi.compl, hset2]
    have hmp : MeasurePreserving (fun x ↦ 2 * a - x) (volume.restrict (Ioc (2 * a - b) a))
        (volume.restrict (Ico a b)) := by
      have := ((volume : Measure ℝ).measurePreserving_sub_left (2 * a)).restrict_preimage
        (measurableSet_Ico (a := a) (b := b))
      rwa [preimage_const_sub_Ico, show 2 * a - a = a by ring] at this
    have hg' : MemLp g 2 (volume.restrict (Ico a b)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact hg'.ofReal.comp_measurePreserving hmp

/-- Integrating a continuous `F` against the even extension of `g` over `[2a - b, b]` folds the
left half onto `[a, b]` by the substitution `x = 2a - y`. -/
private theorem integral_mul_evenExtension (hab : a < b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) {F : ℝ → ℂ} (hFc : Continuous F) :
    ∫ x in (2 * a - b)..b, F x * evenExtension a g x =
      ∫ y in a..b, (F y + F (2 * a - y)) * (g y : ℂ) := by
  have hgi : IntervalIntegrable (fun x ↦ (g x : ℂ)) volume a b := by
    have : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (by simp)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
      (hg.ofReal.integrable one_le_two)
  have hgi' : IntervalIntegrable (fun x ↦ (g (2 * a - x) : ℂ)) volume (2 * a - b) a := by
    simpa [show 2 * a - a = a by ring] using (hgi.comp_sub_left (2 * a)).symm
  have hleft : ∫ x in (2 * a - b)..a, F x * evenExtension a g x =
      ∫ y in a..b, F (2 * a - y) * (g y : ℂ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x ↦ F x * (g (2 * a - x) : ℂ)) (a := a) (b := b) (2 * a)
    simp only [sub_sub_cancel, show 2 * a - a = a by ring] at hsub
    rw [hsub]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [evenExtension_of_le hx.2]
  have hright : ∫ x in a..b, F x * evenExtension a g x = ∫ y in a..b, F y * (g y : ℂ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le hab.le] at hx
    rw [evenExtension_of_lt hx.1]
  have hint1 : IntervalIntegrable (fun y ↦ F y * (g y : ℂ)) volume a b :=
    hgi.continuousOn_mul hFc.continuousOn
  have hint2 : IntervalIntegrable (fun y ↦ F (2 * a - y) * (g y : ℂ)) volume a b :=
    hgi.continuousOn_mul (hFc.comp (continuous_const.sub continuous_id)).continuousOn
  have hintL : IntervalIntegrable (fun x ↦ F x * evenExtension a g x) volume (2 * a - b) a := by
    refine (hgi'.continuousOn_mul hFc.continuousOn).congr_ae ?_
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [evenExtension_of_le hx.2]
  have hintR : IntervalIntegrable (fun x ↦ F x * evenExtension a g x) volume a b := by
    refine hint1.congr_ae ?_
    rw [uIoc_of_le hab.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [evenExtension_of_lt hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
    ← intervalIntegral.integral_add hint2 hint1]
  congr 1 with y
  ring

/-- The Fourier coefficients on `[2a - b, b]` of the even extension of `g` about `a` are multiples
of the integrals of `g` against `cos (n π (x - a) / (b - a))` over `[a, b]`; under orthogonality
to all of these they vanish. -/
private theorem fourierCoeffOn_evenExtension_eq_zero (hab : a < b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (hZ : ∀ n : ℤ, ∫ x in a..b, g x * Real.cos (n * π * (x - a) / (b - a)) = 0) (n : ℤ) :
    fourierCoeffOn (by linarith : 2 * a - b < b) (evenExtension a g) n = 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul]
  rw [integral_mul_evenExtension hab hg
    (F := fun x : ℝ ↦ fourier (-n) (x : AddCircle (b - (2 * a - b))))
    ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' _))]
  have hpt : ∀ y : ℝ, (fourier (-n) (y : AddCircle (b - (2 * a - b))) +
      fourier (-n) ((2 * a - y : ℝ) : AddCircle (b - (2 * a - b)))) * (g y : ℂ) =
        2 * exp (-(π * I * n * a / (b - a))) *
          ((g y * Real.cos (n * π * (y - a) / (b - a)) : ℝ) : ℂ) := fun y ↦ by
    rw [fourier_add_fourier_reflect hab n y, ofReal_mul]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hZ n]
  simp

/-- **Completeness of the Fourier cosine system.** A function `g` square integrable on `(a, b]` with

`∫ x in a..b, g x * cos (k π (x - a) / (b - a)) = 0` for every `k : ℕ`

vanishes almost everywhere on `(a, b]`. For `a < b` these cosines are the Neumann eigenfunctions
of `-d²/dx²` on `(a, b)`, so this is the completeness half of the Fourier cosine expansion. For
`b ≤ a` the interval `(a, b]` is empty, the restricted measure is zero, and the conclusion holds
trivially. -/
theorem ae_eq_zero_of_forall_integral_mul_cos_eq_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (h : ∀ k : ℕ, ∫ x in a..b, g x * Real.cos (k * π * (x - a) / (b - a)) = 0) :
    g =ᵐ[volume.restrict (Ioc a b)] 0 := by
  by_cases hab : a < b
  · have : IsFiniteMeasure (volume.restrict (Ioc (2 * a - b) b)) :=
      isFiniteMeasure_restrict.2 (by simp)
    have heint : IntegrableOn (evenExtension a g) (Ioc (2 * a - b) b) :=
      (memLp_evenExtension hab hg).integrable one_le_two
    have hzero := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_left (by linarith : 2 * a - b ≤ a))
      (heint.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero _
        (fourierCoeffOn_evenExtension_eq_zero hab hg (integral_mul_cos_intCast_eq_zero h)))
    filter_upwards [hzero, ae_restrict_mem measurableSet_Ioc] with x hx hxm
    rw [Pi.zero_apply, evenExtension_of_lt hxm.1] at hx
    exact_mod_cast hx
  · simp [Ioc_eq_empty_of_le (le_of_not_gt hab), Filter.EventuallyEq]

/-- **Mean-constancy from orthogonality to positive cosine modes.** If `a < b`, `g` is square
integrable on `(a, b]`, and `∫ x in a..b, g x * cos (k π (x - a) / (b - a)) = 0` for all `k ≥ 1`,
then `g` is almost everywhere equal on `(a, b]` to its interval average
`(∫ x in a..b, g x) / (b - a)`. -/
theorem ae_eq_const_of_forall_pos_integral_mul_cos_eq_zero (hab : a < b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (h : ∀ k : ℕ, 0 < k → ∫ x in a..b, g x * Real.cos (k * π * (x - a) / (b - a)) = 0) :
    g =ᵐ[volume.restrict (Ioc a b)] fun _ ↦ (∫ x in a..b, g x) / (b - a) := by
  set c : ℝ := (∫ x in a..b, g x) / (b - a)
  have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (by simp)
  have hgi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 (hg.integrable one_le_two)
  have hconst : MemLp (fun _ : ℝ ↦ c) 2 (volume.restrict (Ioc a b)) := memLp_const c
  have hdiff : ∀ k : ℕ,
      ∫ x in a..b, (g x - c) * Real.cos (k * π * (x - a) / (b - a)) = 0 := by
    intro k
    have hcos_cont : Continuous (fun x : ℝ ↦ Real.cos (k * π * (x - a) / (b - a))) :=
      Real.continuous_cos.comp (by fun_prop)
    have hcos_int : IntervalIntegrable
        (fun x ↦ c * Real.cos (k * π * (x - a) / (b - a))) volume a b :=
      (hcos_cont.const_mul c).intervalIntegrable _ _
    have hg_cos : IntervalIntegrable
        (fun x ↦ g x * Real.cos (k * π * (x - a) / (b - a))) volume a b :=
      hgi.mul_continuousOn hcos_cont.continuousOn
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hg_cos hcos_int]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hcba : (b - a) * c = ∫ x in a..b, g x := by
        simp only [c]; exact mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')
      simp [hcba]
    · rw [h k hk, zero_sub, neg_eq_zero, intervalIntegral.integral_const_mul]
      have hortho : ∫ x in a..b, Real.cos (k * π * (x - a) / (b - a)) = 0 := by
        simpa using integral_cos_mul_cos_eq_zero (a := a) (b := b) hk.ne'
      rw [hortho, mul_zero]
  have hzero := ae_eq_zero_of_forall_integral_mul_cos_eq_zero (hg.sub hconst) hdiff
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

end Completeness

section BivariateMeanCharacterization

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : ℝ} {s : Set α}

/-- If `F : ℝ × α → ℝ` belongs to `L²((volume.restrict (Ioc a b)).prod (μ.restrict s))` and
`IsFiniteMeasure (μ.restrict s)`, then the spatial mean `t ↦ ∫ x in s, F (t, x) ∂μ` belongs to
`L²(volume.restrict (Ioc a b))`. -/
theorem memLp_integral_of_memLp_prod [IsFiniteMeasure (μ.restrict s)] {F : ℝ × α → ℝ}
    (hF : MemLp F 2 ((volume.restrict (Ioc a b)).prod (μ.restrict s))) :
    MemLp (fun t ↦ ∫ x in s, F (t, x) ∂μ) 2 (volume.restrict (Ioc a b)) := by
  have hfinI : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have hF_int : Integrable F ((volume.restrict (Ioc a b)).prod (μ.restrict s)) :=
    hF.integrable one_le_two
  have hmeas : AEStronglyMeasurable (fun t ↦ ∫ x in s, F (t, x) ∂μ)
      (volume.restrict (Ioc a b)) :=
    hF_int.aestronglyMeasurable.integral_prod_right'
  rw [memLp_two_iff_integrable_sq hmeas]
  have hFsq : Integrable (fun p : ℝ × α ↦ F p ^ 2)
      ((volume.restrict (Ioc a b)).prod (μ.restrict s)) := hF.integrable_sq
  have hslice_int : Integrable (fun t ↦ ∫ x in s, F (t, x) ^ 2 ∂μ)
      (volume.restrict (Ioc a b)) :=
    hFsq.integral_prod_left
  refine (hslice_int.const_mul ((μ.restrict s).real univ)).mono' (hmeas.pow 2) ?_
  filter_upwards [hF_int.prod_right_ae, hFsq.prod_right_ae] with t ht ht_sq
  have hL2_t : MemLp (fun x ↦ F (t, x)) (ENNReal.ofReal 2) (μ.restrict s) := by
    simpa only [ENNReal.ofReal_ofNat] using
      (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr ht_sq
  have h1_t : MemLp (fun _ : α ↦ (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict s) := memLp_const 1
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1_t hL2_t
  have hle_abs : ‖∫ x in s, F (t, x) ∂μ‖ ≤ ∫ x in s, ‖(1 : ℝ)‖ * ‖F (t, x)‖ ∂μ := by
    simpa only [norm_one, one_mul] using norm_integral_le_integral_norm fun x ↦ F (t, x)
  have hcs' : ‖∫ x in s, F (t, x) ∂μ‖ ≤
      ((μ.restrict s).real univ) ^ (1 / 2 : ℝ) * (∫ x in s, F (t, x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    refine hle_abs.trans (hcs.trans_eq ?_)
    simp [Real.norm_eq_abs]
  have hnonneg : 0 ≤ ((μ.restrict s).real univ) ^ (1 / 2 : ℝ) *
      (∫ x in s, F (t, x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by positivity
  have hsq_le : ‖(∫ x in s, F (t, x) ∂μ) ^ 2‖ ≤
      (((μ.restrict s).real univ) ^ (1 / 2 : ℝ) *
        (∫ x in s, F (t, x) ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [Real.norm_eq_abs, abs_sq]
    have hsq1 : (∫ x in s, F (t, x) ∂μ) ^ 2 = ‖∫ x in s, F (t, x) ∂μ‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    rw [hsq1]
    exact pow_le_pow_left₀ (norm_nonneg _) hcs' 2
  refine hsq_le.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x ↦ sq_nonneg _)]
  norm_num

/-- **Bivariate mean-constancy from cosine orthogonality.** If `a < b`, `μ.restrict s` is finite,
and `F : ℝ × α → ℝ` is in `L²((volume.restrict (Ioc a b)).prod (μ.restrict s))` with spatial mean
orthogonal to `cos (k π (t - a) / (b - a))` for every `k ≥ 1`, then `t ↦ ∫ x in s, F (t, x) ∂μ`
is almost everywhere constant on `(a, b]`. -/
theorem ae_eq_const_integral_of_forall_pos_integral_mul_cos_eq_zero
    [IsFiniteMeasure (μ.restrict s)] (hab : a < b) {F : ℝ × α → ℝ}
    (hF : MemLp F 2 ((volume.restrict (Ioc a b)).prod (μ.restrict s)))
    (h : ∀ k : ℕ, 0 < k →
      ∫ t in a..b, (∫ x in s, F (t, x) ∂μ) * Real.cos (k * π * (t - a) / (b - a)) = 0) :
    (fun t ↦ ∫ x in s, F (t, x) ∂μ) =ᵐ[volume.restrict (Ioc a b)]
      fun _ ↦ (b - a)⁻¹ * ∫ t in a..b, ∫ x in s, F (t, x) ∂μ := by
  simpa only [div_eq_inv_mul] using
    ae_eq_const_of_forall_pos_integral_mul_cos_eq_zero hab (memLp_integral_of_memLp_prod hF) h

/-- **Fubini characterization of `W₀^⊥`.** Let `a < b`, let `μ` be `SFinite`, and let
`μ.restrict s` be finite. If `F : ℝ × α → ℝ` is in
`L²((volume.restrict (Ioc a b)).prod (μ.restrict s))` and is orthogonal on `(a, b] ×ˢ s` to every
product `f(t) 1_s(x)` with `f ∈ L²(a, b)` satisfying `∫ t in a..b, f t = 0`, then the spatial mean
`t ↦ ∫ x in s, F (t, x) ∂μ` is almost everywhere constant on `(a, b]`. -/
theorem ae_eq_const_integral_of_forall_zeroMean_integral_mul_eq_zero
    [SFinite μ] [IsFiniteMeasure (μ.restrict s)] (hab : a < b) {F : ℝ × α → ℝ}
    (hF : MemLp F 2 ((volume.restrict (Ioc a b)).prod (μ.restrict s)))
    (hW0 : ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Ioc a b)) → (∫ t in a..b, f t = 0) →
      ∫ p in (Ioc a b) ×ˢ s, F p * f p.1 ∂(volume.prod μ) = 0) :
    (fun t ↦ ∫ x in s, F (t, x) ∂μ) =ᵐ[volume.restrict (Ioc a b)]
      fun _ ↦ (b - a)⁻¹ * ∫ t in a..b, ∫ x in s, F (t, x) ∂μ := by
  have hfinI : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.2 (by simp)
  refine ae_eq_const_integral_of_forall_pos_integral_mul_cos_eq_zero hab hF fun k hk ↦ ?_
  let f : ℝ → ℝ := fun t ↦ Real.cos (k * π * (t - a) / (b - a))
  have hf_cont : Continuous f := Real.continuous_cos.comp (by fun_prop)
  have hf_L2 : MemLp f 2 (volume.restrict (Ioc a b)) :=
    (hf_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self 2)
  have hf_mean : ∫ t in a..b, f t = 0 := by
    simpa [f] using integral_cos_mul_cos_eq_zero (a := a) (b := b) hk.ne'
  have hprod_eq := hW0 f hf_L2 hf_mean
  have hprod_L2 : MemLp (fun p : ℝ × α ↦ f p.1) 2
      ((volume.restrict (Ioc a b)).prod (μ.restrict s)) :=
    hf_L2.comp_fst (μ.restrict s)
  have hmul_int : Integrable (fun p : ℝ × α ↦ F p * f p.1)
      ((volume.restrict (Ioc a b)).prod (μ.restrict s)) := by
    have : ENNReal.HolderTriple 2 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
    exact hF.integrable_mul hprod_L2
  have hfubini : ∫ p in (Ioc a b) ×ˢ s, F p * f p.1 ∂(volume.prod μ) =
      ∫ t in a..b, (∫ x in s, F (t, x) ∂μ) * f t := by
    rw [← Measure.prod_restrict, integral_prod _ hmul_int, intervalIntegral.integral_of_le hab.le]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    exact integral_mul_const (f t) fun x ↦ F (t, x)
  rw [← hfubini, hprod_eq]

/-- **Mean-zero specialization of `W₀^⊥`.** Under the hypotheses of
`TauCeti.ae_eq_const_integral_of_forall_zeroMean_integral_mul_eq_zero`, if in addition the total
integral `∫ p in (Ioc a b) ×ˢ s, F p ∂(volume.prod μ)` vanishes, then `t ↦ ∫ x in s, F (t, x) ∂μ`
vanishes almost everywhere on `(a, b]`. -/
theorem ae_eq_zero_integral_of_forall_zeroMean_integral_mul_eq_zero
    [SFinite μ] [IsFiniteMeasure (μ.restrict s)] (hab : a < b) {F : ℝ × α → ℝ}
    (hF : MemLp F 2 ((volume.restrict (Ioc a b)).prod (μ.restrict s)))
    (hW0 : ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Ioc a b)) → (∫ t in a..b, f t = 0) →
      ∫ p in (Ioc a b) ×ˢ s, F p * f p.1 ∂(volume.prod μ) = 0)
    (htot : ∫ p in (Ioc a b) ×ˢ s, F p ∂(volume.prod μ) = 0) :
    (fun t ↦ ∫ x in s, F (t, x) ∂μ) =ᵐ[volume.restrict (Ioc a b)] 0 := by
  have hfinI : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have hF_int : Integrable F ((volume.restrict (Ioc a b)).prod (μ.restrict s)) :=
    hF.integrable one_le_two
  have hconst := ae_eq_const_integral_of_forall_zeroMean_integral_mul_eq_zero hab hF hW0
  have hiter : ∫ t in a..b, ∫ x in s, F (t, x) ∂μ = 0 := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_prod _ hF_int, Measure.prod_restrict]
    exact htot
  filter_upwards [hconst] with t ht
  simpa only [hiter, mul_zero, Pi.zero_apply] using ht

end BivariateMeanCharacterization

section Witnesses

/-- **Nontrivial negative witness:** the first positive cosine mode `x ↦ cos (π * x)` on `(0, 1]`
is not almost everywhere constant. -/
theorem not_ae_eq_const_cos_pi_mul :
    ¬ ∃ c : ℝ, (fun x : ℝ ↦ Real.cos (π * x)) =ᵐ[volume.restrict (Ioc 0 1)] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have hint0 : ∫ x in (0 : ℝ)..1, Real.cos (π * x) = 0 := by
    have h := integral_cos_mul_cos_eq_zero (a := (0 : ℝ)) (b := 1) (m := 1) (n := 0) one_ne_zero
    simp only [Nat.cast_one, one_mul, sub_zero, div_one, Nat.cast_zero, zero_mul, Real.cos_zero,
      mul_one] at h
    exact h
  have hintc : ∫ x in (0 : ℝ)..1, Real.cos (π * x) = c := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hc,
      MeasureTheory.integral_const]
    simp
  have hc0 : c = 0 := hintc.symm.trans hint0
  have hsq0 : ∫ x in (0 : ℝ)..1, Real.cos (π * x) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hsq_ae : (fun x : ℝ ↦ Real.cos (π * x) ^ 2) =ᵐ[volume.restrict (Ioc 0 1)] fun _ ↦ 0 := by
      filter_upwards [hc] with x hx
      simp [hx, hc0]
    rw [integral_congr_ae hsq_ae, MeasureTheory.integral_zero]
  have hsq_pos : ∫ x in (0 : ℝ)..1, Real.cos (π * x) ^ 2 = 1 / 2 := by
    have h := integral_cos_sq_pos (a := (0 : ℝ)) (b := 1) one_pos
    simpa using h
  linarith

/-- **Nontrivial positive witness:** every constant function on `[a, b]` is orthogonal to all
positive cosine modes `cos (k π (x - a) / (b - a))` (`k ≥ 1`). -/
theorem forall_pos_integral_const_mul_cos_eq_zero (a b c : ℝ) (k : ℕ) (hk : 0 < k) :
    ∫ x in a..b, c * Real.cos (k * π * (x - a) / (b - a)) = 0 := by
  rw [intervalIntegral.integral_const_mul]
  have hortho : ∫ x in a..b, Real.cos (k * π * (x - a) / (b - a)) = 0 := by
    simpa using integral_cos_mul_cos_eq_zero (a := a) (b := b) hk.ne'
  rw [hortho, mul_zero]

end Witnesses

end TauCeti
