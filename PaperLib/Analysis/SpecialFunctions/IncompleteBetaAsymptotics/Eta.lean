module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Temme Deviation Map for the Incomplete Beta Function

This module defines the Bernoulli Kullback–Leibler divergence `TauCeti.temmeBetaKL`, Temme's signed
deviation `TauCeti.temmeBetaEta`, and the smooth integral kernel `TauCeti.temmeJ` on
`(0, 1) × (0, 1)`, establishing positivity, strict monotonicity, boundary limits, joint `C^∞`
regularity, and the local Taylor expansion near the saddle point `x = x₀`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace TauCeti

/-! ### Kullback–Leibler divergence and Temme's deviation `η(x, x₀)` -/

/-- Bernoulli Kullback–Leibler divergence
`-(x₀ * log (x / x₀) + (1 - x₀) * log ((1 - x) / (1 - x₀)))` on `(0, 1) × (0, 1)`, totalized by
`0` outside `(0, 1) × (0, 1)`. -/
def temmeBetaKL (x x₀ : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 ∧ x₀ ∈ Ioo (0 : ℝ) 1 then
    -(x₀ * Real.log (x / x₀) + (1 - x₀) * Real.log ((1 - x) / (1 - x₀)))
  else 0

/-- Definitional unfolding of `TauCeti.temmeBetaKL`. -/
theorem temmeBetaKL_def (x x₀ : ℝ) :
    temmeBetaKL x x₀ =
      if x ∈ Ioo (0 : ℝ) 1 ∧ x₀ ∈ Ioo (0 : ℝ) 1 then
        -(x₀ * Real.log (x / x₀) + (1 - x₀) * Real.log ((1 - x) / (1 - x₀)))
      else 0 := by rw [temmeBetaKL]

@[simp, grind =]
theorem temmeBetaKL_self (x : ℝ) : temmeBetaKL x x = 0 := by
  rw [temmeBetaKL_def]; split_ifs with h
  · simp [div_self h.1.1.ne', div_self (sub_pos.mpr h.1.2).ne']
  · rfl

/-- Nonnegativity of `TauCeti.temmeBetaKL`. -/
theorem temmeBetaKL_nonneg (x x₀ : ℝ) : 0 ≤ temmeBetaKL x x₀ := by
  rw [temmeBetaKL_def]; split_ifs with h
  · rcases h with ⟨⟨hx0, hx1⟩, ⟨h0, h1⟩⟩
    have h1x0 : 0 < 1 - x₀ := sub_pos.mpr h1
    have h1l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx0 h0)) h0.le
    have h2l := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hx1) h1x0)) h1x0.le
    have halg : x₀ * (x / x₀ - 1) + (1 - x₀) * ((1 - x) / (1 - x₀) - 1) = 0 := by
      field_simp [h0.ne', h1x0.ne']; ring
    linarith
  · exact le_rfl

/-- Strict positivity of `TauCeti.temmeBetaKL x x₀` on `(0, 1) × (0, 1)` off the diagonal. -/
theorem temmeBetaKL_pos {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hne : x ≠ x₀) : 0 < temmeBetaKL x x₀ := by
  have h1x0 : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
  have hne1 : x / x₀ ≠ 1 := by rwa [ne_eq, div_eq_one_iff_eq hx₀.1.ne']
  have hne2 : (1 - x) / (1 - x₀) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq h1x0.ne']; exact fun h ↦ hne (by linarith)
  have h1l := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hx.1 hx₀.1) hne1) hx₀.1
  have h2l := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos (sub_pos.mpr hx.2) h1x0) hne2) h1x0
  have halg : x₀ * (x / x₀ - 1) + (1 - x₀) * ((1 - x) / (1 - x₀) - 1) = 0 := by
    field_simp [hx₀.1.ne', h1x0.ne']; ring
  rw [temmeBetaKL_def, ite_eq_left ⟨hx, hx₀⟩]; linarith

/-- Vanishing characterization of `TauCeti.temmeBetaKL` on `(0, 1) × (0, 1)`. -/
theorem temmeBetaKL_eq_zero_iff {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    temmeBetaKL x x₀ = 0 ↔ x = x₀ :=
  ⟨fun h ↦ by_contra fun hne ↦ (temmeBetaKL_pos hx hx₀ hne).ne' h,
   fun h ↦ by subst h; exact temmeBetaKL_self x⟩

/-- Derivative of `t ↦ temmeBetaKL t x₀` on `(0, 1)`. -/
theorem hasDerivAt_temmeBetaKL {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ temmeBetaKL t x₀) ((x - x₀) / (x * (1 - x))) x := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h1 : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
  have hd1 : HasDerivAt (fun t : ℝ ↦ x₀ * Real.log (t / x₀)) (x₀ * x⁻¹) x := by
    refine (((hasDerivAt_id' x).div_const x₀).log (div_pos hx.1 hx₀.1).ne').const_mul
      x₀ |>.congr_deriv (by field_simp [hx.1.ne', hx₀.1.ne'])
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - x₀) * Real.log ((1 - t) / (1 - x₀)))
      (-(1 - x₀) / (1 - x)) x := by
    have hs : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 - x₀)) (-1 / (1 - x₀)) x := by
      simpa using ((hasDerivAt_const x 1).sub (hasDerivAt_id' x)).div_const (1 - x₀)
    refine ((hs.log (div_pos hx1 h1).ne').const_mul (1 - x₀)).congr_deriv ?_
    field_simp [hx1.ne', h1.ne']
  refine ((hd1.add hd2).neg.congr_deriv (by field_simp [hx.1.ne', hx1.ne']; ring)
    ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  rw [temmeBetaKL_def, ite_eq_left ⟨ht, hx₀⟩]; rfl

/-- Temme's signed deviation `η(x, x₀)` satisfying
`-(1 / 2) * η ^ 2 = x₀ * log (x / x₀) + (1 - x₀) * log ((1 - x) / (1 - x₀))` with
`sign η = sign (x - x₀)` on `(0, 1) × (0, 1)`, totalized by `0` outside `(0, 1) × (0, 1)`. -/
def temmeBetaEta (x x₀ : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 ∧ x₀ ∈ Ioo (0 : ℝ) 1 then
    if x < x₀ then -Real.sqrt (2 * temmeBetaKL x x₀) else Real.sqrt (2 * temmeBetaKL x x₀)
  else 0

/-- Definitional unfolding of `TauCeti.temmeBetaEta`. -/
theorem temmeBetaEta_def (x x₀ : ℝ) :
    temmeBetaEta x x₀ =
      if x ∈ Ioo (0 : ℝ) 1 ∧ x₀ ∈ Ioo (0 : ℝ) 1 then
        if x < x₀ then -Real.sqrt (2 * temmeBetaKL x x₀) else Real.sqrt (2 * temmeBetaKL x x₀)
      else 0 := by rw [temmeBetaEta]

@[simp, grind =]
theorem temmeBetaEta_self (x : ℝ) : temmeBetaEta x x = 0 := by
  rw [temmeBetaEta_def]; split_ifs <;> simp [temmeBetaKL_self]

/-- Totalized value of `TauCeti.temmeBetaEta` outside `(0, 1) × (0, 1)`. -/
theorem temmeBetaEta_of_notMem {x x₀ : ℝ} (h : ¬(x ∈ Ioo (0 : ℝ) 1 ∧ x₀ ∈ Ioo (0 : ℝ) 1)) :
    temmeBetaEta x x₀ = 0 := by rw [temmeBetaEta_def, ite_eq_right h]

/-- Defining quadratic KL equation `-(1 / 2) * η ^ 2 = x₀ * log (x / x₀) + ...` on `(0, 1)^2`. -/
theorem neg_half_mul_temmeBetaEta_sq {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    -(1 / 2 : ℝ) * temmeBetaEta x x₀ ^ 2 =
      x₀ * Real.log (x / x₀) + (1 - x₀) * Real.log ((1 - x) / (1 - x₀)) := by
  have hkl : 0 ≤ 2 * temmeBetaKL x x₀ := by linarith [temmeBetaKL_nonneg x x₀]
  rw [temmeBetaEta_def, ite_eq_left ⟨hx, hx₀⟩]
  split_ifs <;> (try simp only [neg_sq]) <;>
    rw [Real.sq_sqrt hkl, temmeBetaKL_def, ite_eq_left ⟨hx, hx₀⟩] <;> ring

/-- Sign characterization `η(x, x₀) < 0 ↔ x < x₀` on `(0, 1) × (0, 1)`. -/
theorem temmeBetaEta_neg_iff {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    temmeBetaEta x x₀ < 0 ↔ x < x₀ := by
  rw [temmeBetaEta_def, ite_eq_left ⟨hx, hx₀⟩]; split_ifs with hlt
  · simp only [hlt, iff_true, neg_lt_zero, Real.sqrt_pos]; linarith [temmeBetaKL_pos hx hx₀ hlt.ne]
  · simp only [hlt, iff_false, not_lt]; exact Real.sqrt_nonneg _

/-- Sign characterization `0 < η(x, x₀) ↔ x₀ < x` on `(0, 1) × (0, 1)`. -/
theorem temmeBetaEta_pos_iff {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    0 < temmeBetaEta x x₀ ↔ x₀ < x := by
  rw [temmeBetaEta_def, ite_eq_left ⟨hx, hx₀⟩]; split_ifs with hlt
  · exact iff_of_false (not_lt.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))) (not_lt.mpr hlt.le)
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · simp [temmeBetaKL_self]
    · simp only [hgt, iff_true, Real.sqrt_pos]; linarith [temmeBetaKL_pos hx hx₀ hgt.ne']

/-- Diagonal characterization `η(x, x₀) = 0 ↔ x = x₀` on `(0, 1) × (0, 1)`. -/
theorem temmeBetaEta_eq_zero_iff {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    temmeBetaEta x x₀ = 0 ↔ x = x₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact temmeBetaEta_self x⟩
  rcases lt_trichotomy x x₀ with hlt | heq | hgt
  · exact absurd h ((temmeBetaEta_neg_iff hx hx₀).mpr hlt).ne
  · exact heq
  · exact absurd h ((temmeBetaEta_pos_iff hx hx₀).mpr hgt).ne'

/-- Positivity of the sign ratio `η(x, x₀) / (x - x₀)` on `(0, 1) × (0, 1)` for `x ≠ x₀`. -/
theorem temmeBetaEta_div_sub_pos {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hne : x ≠ x₀) : 0 < temmeBetaEta x x₀ / (x - x₀) := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact div_pos_of_neg_of_neg ((temmeBetaEta_neg_iff hx hx₀).mpr hlt) (sub_neg.mpr hlt)
  · exact div_pos ((temmeBetaEta_pos_iff hx hx₀).mpr hgt) (sub_pos.mpr hgt)

/-- Integral kernel `J(x, x₀) = ∫ θ in 0..1, 2 θ / (u(θ) (1 - u(θ)))` along the segment
`u(θ) = x₀ + θ (x - x₀)`, satisfying `2 * temmeBetaKL x x₀ = (x - x₀) ^ 2 * temmeJ x x₀`. -/
def temmeJ (x x₀ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, 2 * θ / ((x₀ + θ * (x - x₀)) * (1 - (x₀ + θ * (x - x₀))))

/-- Definitional unfolding of `TauCeti.temmeJ`. -/
theorem temmeJ_def (x x₀ : ℝ) :
    temmeJ x x₀ =
      ∫ θ in (0 : ℝ)..1, 2 * θ / ((x₀ + θ * (x - x₀)) * (1 - (x₀ + θ * (x - x₀)))) := by
  rw [temmeJ]

/-- Convex combination `x₀ + θ * (x - x₀)` stays inside `(0, 1)` for `x, x₀ ∈ (0, 1)` and
`θ ∈ [0, 1]`. -/
theorem convex_seg_mem_Ioo {x x₀ θ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : x₀ + θ * (x - x₀) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 0 < (1 - θ) * x₀ + θ * x := by
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
    · simpa using hx₀.1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2) hx₀.1.le) (mul_pos hθ0 hx.1)
  have h2 : (1 - θ) * x₀ + θ * x < 1 := by
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
    · simpa using hx.2
    · linarith [mul_lt_of_lt_one_right (sub_pos.mpr hθ1) hx₀.2, mul_le_of_le_one_right hθ.1 hx.2.le]
  exact ⟨by linarith, by linarith⟩

private lemma temmeJ_ge_four {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    4 ≤ temmeJ x x₀ := by
  have hcont : ContinuousOn
      (fun θ : ℝ ↦ 2 * θ / ((x₀ + θ * (x - x₀)) * (1 - (x₀ + θ * (x - x₀))))) (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦
      have hm := convex_seg_mem_Ioo hx hx₀ hθ; mul_ne_zero hm.1.ne' (sub_pos.mpr hm.2).ne'
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun θ : ℝ ↦ 8 * θ).intervalIntegrable 0 1)
    (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    fun θ hθ ↦ by
      rcases eq_or_lt_of_le hθ.1 with rfl | _
      · simp
      · have hm := convex_seg_mem_Ioo hx hx₀ hθ
        set u := x₀ + θ * (x - x₀)
        rw [le_div_iff₀ (mul_pos hm.1 (sub_pos.mpr hm.2))]
        nlinarith [sq_nonneg (u - 1 / 2)]
  have h8 : ∫ θ in (0 : ℝ)..1, 8 * θ = 4 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  dsimp only [temmeJ]; linarith

/-- Strict positivity of `TauCeti.temmeJ x x₀` on `(0, 1) × (0, 1)`. -/
theorem temmeJ_pos {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    0 < temmeJ x x₀ := by linarith [temmeJ_ge_four hx hx₀]

private lemma two_mul_temmeBetaKL_eq {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : 2 * temmeBetaKL x x₀ = (x - x₀) ^ 2 * temmeJ x x₀ := by
  let g : ℝ → ℝ := fun θ ↦ 2 * temmeBetaKL (x₀ + θ * (x - x₀)) x₀
  let g' : ℝ → ℝ := fun θ ↦
    (x - x₀) ^ 2 * (2 * θ / ((x₀ + θ * (x - x₀)) * (1 - (x₀ + θ * (x - x₀)))))
  have hderiv : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' θ) θ := fun θ hθ ↦ by
    have hm := convex_seg_mem_Ioo hx hx₀ hθ
    have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s * (x - x₀)) (x - x₀) θ := by
      simpa using ((hasDerivAt_id' θ).mul_const (x - x₀)).const_add x₀
    refine (((hasDerivAt_temmeBetaKL hm hx₀).comp θ hlin).const_mul 2).congr_deriv ?_
    dsimp only [g']; field_simp [hm.1.ne', (sub_pos.mpr hm.2).ne']; ring
  have hcont : ContinuousOn g' (Icc 0 1) := ContinuousOn.mul continuousOn_const <|
    ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦
      have hm := convex_seg_mem_Ioo hx hx₀ hθ; mul_ne_zero hm.1.ne' (sub_pos.mpr hm.2).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ ↦ hderiv θ (by simpa [uIcc_of_le zero_le_one] using hθ))
    (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  have hg0 : g 0 = 0 := by simp [g, temmeBetaKL_self]
  have hg1 : g 1 = 2 * temmeBetaKL x x₀ := by simp [g]
  rw [hg1, hg0, sub_zero] at hftc
  simpa only [g', temmeJ, intervalIntegral.integral_const_mul] using hftc.symm

/-- Factorization `temmeBetaEta x x₀ = (x - x₀) * √(temmeJ x x₀)` on `(0, 1) × (0, 1)`. -/
theorem temmeBetaEta_eq_sub_mul_sqrt_temmeJ {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : temmeBetaEta x x₀ = (x - x₀) * Real.sqrt (temmeJ x x₀) := by
  have hsq : Real.sqrt (2 * temmeBetaKL x x₀) = |x - x₀| * Real.sqrt (temmeJ x x₀) := by
    rw [two_mul_temmeBetaKL_eq hx hx₀, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [temmeBetaEta_def, ite_eq_left ⟨hx, hx₀⟩, hsq]; split_ifs with hlt
  · rw [abs_of_neg (sub_neg.mpr hlt)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]

/-- Global lower slope bound `2 * |x - x₀| ≤ |η(x, x₀)|` on `(0, 1) × (0, 1)`. -/
theorem two_mul_abs_sub_le_abs_temmeBetaEta {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : 2 * |x - x₀| ≤ |temmeBetaEta x x₀| := by
  rw [temmeBetaEta_eq_sub_mul_sqrt_temmeJ hx hx₀, abs_mul,
    abs_of_pos (Real.sqrt_pos.mpr (temmeJ_pos hx hx₀))]
  have h2 : 2 ≤ Real.sqrt (temmeJ x x₀) := by
    rw [Real.le_sqrt (by norm_num) (temmeJ_pos hx hx₀).le]; linarith [temmeJ_ge_four hx hx₀]
  nlinarith [abs_nonneg (x - x₀)]

/-- Joint `C^∞` smoothness of `TauCeti.temmeJ` on `(0, 1) × (0, 1)`. -/
theorem contDiffOn_temmeJ :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ temmeJ p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  let u : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.2 + q.2 * (q.1.1 - q.1.2)
  have hu_cont : Continuous u := by dsimp only [u]; fun_prop
  let W : Set ((ℝ × ℝ) × ℝ) := {q | 0 < u q ∧ u q < 1}
  have hW : IsOpen W := (isOpen_lt continuous_const hu_cont).inter
    (isOpen_lt hu_cont continuous_const)
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ 2 * q.2 / (u q * (1 - u q))
  have hF : ContDiffOn ℝ ∞ F W :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ 2 * q.2) W).div
      (by dsimp only [u]; fun_prop) fun q hq ↦ mul_ne_zero hq.1.ne' (sub_pos.mpr hq.2).ne'
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure unitInterval))
    (g := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) continuous_subtype_val hW hF
    (U := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) fun p hp θ ↦ convex_seg_mem_Ioo hp.1 hp.2 θ.2).congr
    fun p _ ↦ ?_
  dsimp only [temmeJ, F, u]; rw [TauCeti.intervalIntegral_eq_integral_unitInterval]; simp

/-- Joint `C^∞` smoothness of `TauCeti.temmeBetaEta` on `(0, 1) × (0, 1)`. -/
theorem contDiffOn_temmeBetaEta :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ temmeBetaEta p.1 p.2) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  have hsqrt : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sqrt (temmeJ p.1 p.2))
      (Ioo 0 1 ×ˢ Ioo 0 1) := fun p hp ↦
    ((contDiffOn_temmeJ.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).sqrt
      (temmeJ_pos hp.1 hp.2).ne').contDiffWithinAt
  exact ((contDiff_fst.sub contDiff_snd).contDiffOn.mul hsqrt).congr
    fun p hp ↦ temmeBetaEta_eq_sub_mul_sqrt_temmeJ hp.1 hp.2

/-- Diagonal evaluation `temmeJ x₀ x₀ = 1 / (x₀ * (1 - x₀))`. -/
theorem temmeJ_self (x₀ : ℝ) : temmeJ x₀ x₀ = 1 / (x₀ * (1 - x₀)) := by
  have heq : temmeJ x₀ x₀ = ∫ θ in (0 : ℝ)..1, (2 / (x₀ * (1 - x₀))) * θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp only [sub_self, mul_zero, add_zero]; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_id]; ring

/-- Unified derivative `∂_x temmeBetaEta x x₀ = 1 / (x * (1 - x) * √(temmeJ x x₀))` on
`(0, 1) × (0, 1)`. -/
theorem hasDerivAt_temmeBetaEta_aux {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ temmeBetaEta t x₀) (1 / (x * (1 - x) * Real.sqrt (temmeJ x x₀))) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ temmeBetaEta t x₀)
      (deriv (fun t : ℝ ↦ temmeBetaEta t x₀) x) x :=
    (((contDiffOn_temmeBetaEta.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨hx, hx₀⟩)).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)).hasDerivAt
  have hJ_ne : Real.sqrt (temmeJ x x₀) ≠ 0 := (Real.sqrt_pos.mpr (temmeJ_pos hx hx₀)).ne'
  have hx_ne : x * (1 - x) ≠ 0 := mul_ne_zero hx.1.ne' (sub_pos.mpr hx.2).ne'
  rcases eq_or_ne x x₀ with rfl | hne
  · have hJ_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sqrt (temmeJ t x)) x :=
      ((contDiffOn_temmeJ.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, hx⟩)).sqrt
        (temmeJ_pos hx hx).ne').comp x (contDiffAt_id.prodMk contDiffAt_const)
    have hmul := ((hasDerivAt_id' x).sub_const x).mul (hJ_cd.differentiableAt (by simp)).hasDerivAt
    have hval : 1 * Real.sqrt (temmeJ x x) +
          (x - x) * deriv (fun t : ℝ ↦ Real.sqrt (temmeJ t x)) x =
        1 / (x * (1 - x) * Real.sqrt (temmeJ x x)) := by
      rw [sub_self, zero_mul, add_zero, one_mul]; field_simp [hJ_ne, hx_ne]
      rw [Real.sq_sqrt (temmeJ_pos hx hx).le, temmeJ_self x]
    refine (hmul.congr_deriv hval).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact temmeBetaEta_eq_sub_mul_sqrt_temmeJ ht hx
  · have hsq_d := ((hd.pow 2).const_mul (1 / 2 : ℝ))
    have hkl_d : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * temmeBetaEta t x₀ ^ 2)
        ((x - x₀) / (x * (1 - x))) x := by
      refine (hasDerivAt_temmeBetaKL hx hx₀).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      have h1 := neg_half_mul_temmeBetaEta_sq ht hx₀
      rw [temmeBetaKL_def, ite_eq_left ⟨ht, hx₀⟩]; linarith
    have heq := hsq_d.unique hkl_d
    rw [temmeBetaEta_eq_sub_mul_sqrt_temmeJ hx hx₀] at heq
    have hdv : deriv (fun t : ℝ ↦ temmeBetaEta t x₀) x =
        1 / (x * (1 - x) * Real.sqrt (temmeJ x x₀)) := by
      have hne' : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
      norm_num at heq; field_simp at heq ⊢; linarith
    exact hdv ▸ hd

/-- Derivative of `t ↦ temmeBetaEta t x₀` on `(0, 1)` away from `x₀`. -/
theorem hasDerivAt_temmeBetaEta_of_ne {x x₀ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hne : x ≠ x₀) :
    HasDerivAt (fun t : ℝ ↦ temmeBetaEta t x₀)
      ((x - x₀) / (temmeBetaEta x x₀ * x * (1 - x))) x := by
  refine (hasDerivAt_temmeBetaEta_aux hx hx₀).congr_deriv ?_
  rw [temmeBetaEta_eq_sub_mul_sqrt_temmeJ hx hx₀]
  field_simp [(Real.sqrt_pos.mpr (temmeJ_pos hx hx₀)).ne',
    mul_ne_zero hx.1.ne' (sub_pos.mpr hx.2).ne', sub_ne_zero.mpr hne]

/-- Derivative of `t ↦ temmeBetaEta t x₀` at the saddle point `t = x₀`. -/
theorem hasDerivAt_temmeBetaEta_self {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ temmeBetaEta t x₀) (1 / Real.sqrt (x₀ * (1 - x₀))) x₀ := by
  refine (hasDerivAt_temmeBetaEta_aux hx₀ hx₀).congr_deriv ?_
  have hpos : 0 < x₀ * (1 - x₀) := mul_pos hx₀.1 (sub_pos.mpr hx₀.2)
  rw [temmeJ_self x₀, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- Strict monotonicity of `x ↦ temmeBetaEta x x₀` on `(0, 1)`. -/
theorem strictMonoOn_temmeBetaEta {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun x : ℝ ↦ temmeBetaEta x x₀) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (contDiffOn_temmeBetaEta.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, hx₀⟩) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hasDerivAt_temmeBetaEta_aux hx hx₀).deriv]
  exact div_pos one_pos (mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2))
    (Real.sqrt_pos.mpr (temmeJ_pos hx hx₀)))

/-- Asymptotic limit `temmeBetaEta x x₀ → -∞` as `x → 0⁺`. -/
theorem tendsto_temmeBetaEta_nhdsGT_zero {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun x : ℝ ↦ temmeBetaEta x x₀) (𝓝[>] 0) atBot := by
  have hdiv : Tendsto (fun x : ℝ ↦ x / x₀) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(continuousAt_id.div_const x₀).tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp),
      eventually_mem_nhdsWithin.mono fun _ hx ↦ div_pos hx hx₀.1⟩
  have hlog : Tendsto (fun x : ℝ ↦ -x₀ * Real.log (x / x₀) - 1) (𝓝[>] 0) atTop :=
    (((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp hdiv).const_mul_atTop
      hx₀.1).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))) |>.congr fun x ↦ by
      dsimp only [Function.comp_apply]; ring
  have hkl : Tendsto (fun x : ℝ ↦ temmeBetaKL x x₀) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ hlog
    filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
    have h1x0 : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
    have hm2 : (1 - x₀) * Real.log ((1 - x) / (1 - x₀)) ≤ x₀ - x :=
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr
        (hx.2.trans hx₀.2)) h1x0)) h1x0.le).trans_eq (by field_simp [h1x0.ne']; ring)
    rw [temmeBetaKL_def, ite_eq_left ⟨⟨hx.1, hx.2.trans hx₀.2⟩, hx₀⟩]; linarith [hx.1, hx₀.2]
  refine (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp
    (hkl.const_mul_atTop two_pos))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
  dsimp only [Function.comp_apply]
  rw [temmeBetaEta_def, ite_eq_left ⟨⟨hx.1, hx.2.trans hx₀.2⟩, hx₀⟩, ite_eq_left hx.2]

/-- Asymptotic limit `temmeBetaEta x x₀ → +∞` as `x → 1⁻`. -/
theorem tendsto_temmeBetaEta_nhdsLT_one {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun x : ℝ ↦ temmeBetaEta x x₀) (𝓝[<] 1) atTop := by
  have hdiv : Tendsto (fun x : ℝ ↦ (1 - x) / (1 - x₀)) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuousAt_const.sub continuousAt_id).div_const (1 - x₀)).tendsto.mono_left
        nhdsWithin_le_nhds |>.trans_eq (by simp),
        eventually_mem_nhdsWithin.mono fun _ hx ↦ div_pos (sub_pos.mpr hx) (sub_pos.mpr hx₀.2)⟩
  have hlog : Tendsto (fun x : ℝ ↦ -(1 - x₀) * Real.log ((1 - x) / (1 - x₀)) - 1)
      (𝓝[<] 1) atTop :=
    (((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp hdiv).const_mul_atTop
      (sub_pos.mpr hx₀.2)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))) |>.congr fun x ↦ by
      dsimp only [Function.comp_apply]; ring
  have hkl : Tendsto (fun x : ℝ ↦ temmeBetaKL x x₀) (𝓝[<] 1) atTop := by
    refine tendsto_atTop_mono' _ ?_ hlog
    filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
    have hm1 : x₀ * Real.log (x / x₀) ≤ x - x₀ :=
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (div_pos (hx₀.1.trans hx.1) hx₀.1)) hx₀.1.le).trans_eq (by field_simp [hx₀.1.ne'])
    rw [temmeBetaKL_def, ite_eq_left ⟨⟨hx₀.1.trans hx.1, hx.2⟩, hx₀⟩]; linarith [hx.2, hx₀.1]
  refine (Real.tendsto_sqrt_atTop.comp (hkl.const_mul_atTop two_pos)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
  dsimp only [Function.comp_apply]
  rw [temmeBetaEta_def, ite_eq_left ⟨⟨hx₀.1.trans hx.1, hx.2⟩, hx₀⟩,
    ite_eq_right (not_lt.mpr hx.1.le)]

/-- Local first-order Taylor bound for `temmeBetaEta x x₀` near the saddle point `x = x₀`. -/
theorem temmeBetaEta_taylor_near_self {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ r > 0, Ioo (x₀ - r) (x₀ + r) ⊆ Ioo 0 1 ∧
      ∀ x ∈ Ioo (x₀ - r) (x₀ + r),
        |temmeBetaEta x x₀ - (x - x₀) / Real.sqrt (x₀ * (1 - x₀))| ≤ C * (x - x₀) ^ 2 := by
  let s₀ : ℝ := Real.sqrt (x₀ * (1 - x₀))
  let r : ℝ := min (x₀ / 2) ((1 - x₀) / 2)
  have hr : 0 < r := lt_min (half_pos hx₀.1) (half_pos (sub_pos.mpr hx₀.2))
  have hsub : Icc (x₀ - r) (x₀ + r) ⊆ Ioo 0 1 := fun x hx ↦
    ⟨by linarith [hx.1, min_le_left (x₀ / 2) ((1 - x₀) / 2), hx₀.1],
      by linarith [hx.2, min_le_right (x₀ / 2) ((1 - x₀) / 2), hx₀.2]⟩
  let h : ℝ → ℝ := fun x ↦ Real.sqrt (temmeJ x x₀) - 1 / s₀
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.sqrt (temmeJ x x₀)) (Ioo 0 1) :=
    fun x hx ↦ ((contDiffOn_temmeJ.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨hx, hx₀⟩)).sqrt (temmeJ_pos hx hx₀).ne' |>.comp x
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hh_cd : ContDiffOn ℝ 1 h (Ioo 0 1) := (hsqrt_cd.of_le (by simp)).sub contDiffOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hh_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub)
  refine ⟨max M 1, by positivity, r, hr, fun _ hx ↦ hsub ⟨hx.1.le, hx.2.le⟩, fun x hx ↦ ?_⟩
  have hη : temmeBetaEta x x₀ - (x - x₀) / s₀ = (x - x₀) * (h x - h x₀) := by
    rw [temmeBetaEta_eq_sub_mul_sqrt_temmeJ (hsub ⟨hx.1.le, hx.2.le⟩) hx₀]
    have h0 : Real.sqrt (temmeJ x₀ x₀) = 1 / s₀ := by
      rw [temmeJ_self x₀, Real.sqrt_div zero_le_one, Real.sqrt_one]
    dsimp only [h]; rw [h0]; ring
  have hmvt : |h x - h x₀| ≤ M * |x - x₀| := by
    have hd : ∀ y ∈ Icc (x₀ - r) (x₀ + r),
        HasDerivWithinAt h (deriv h y) (Icc (x₀ - r) (x₀ + r)) y := fun y hy ↦
      ((hh_cd.differentiableOn one_ne_zero y (hsub hy)).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub hy))).hasDerivAt.hasDerivWithinAt
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hM
        (x := x₀) (y := x) ⟨by linarith, by linarith⟩ ⟨hx.1.le, hx.2.le⟩
  rw [hη, abs_mul]
  calc |x - x₀| * |h x - h x₀| ≤ |x - x₀| * (M * |x - x₀|) :=
        mul_le_mul_of_nonneg_left hmvt (abs_nonneg _)
    _ = M * (x - x₀) ^ 2 := by rw [← sq_abs]; ring
    _ ≤ max M 1 * (x - x₀) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

end TauCeti
