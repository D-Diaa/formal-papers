module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Term Large-Argument Asymptotics of `Real.besselI` and Modified Bessel Ratios

Real-variable two-term large-argument asymptotic expansion of `Real.besselI ν x` across all
real orders `ν : ℝ`, asymptotic expansions of the first-kind ratio `I_ν(x) / I_{ν + 1}(x)` and
the combined ratio `(I_ν(x) / I_{ν + 1}(x)) * (K_{ν + 1}(x) / K_ν(x))`, and concrete
half-integer exact identities and exponent/domain sharpness witnesses.

## Main declarations

* `Real.exists_abs_besselI_sub_two_term_le`: for every `ν : ℝ`,
  `|I_ν(x) - (2 * π * x) ^ (-1 / 2) * exp x * (1 - (4 * ν ^ 2 - 1) / (8 * x))|` is bounded by
  `C * x ^ (-5 / 2) * exp x` for `1 ≤ x`.
* `Real.tendsto_mul_sqrt_mul_exp_neg_mul_besselI_sub_one`: second-order limit
  `x * (√(2 * π * x) * exp (-x) * I_ν(x) - 1) → -(4 * ν ^ 2 - 1) / 8` as `x → ∞`.
* `Real.exists_abs_besselI_div_sub_le`, `Real.exists_abs_besselI_div_sub_le_of_neg_two_lt`:
  two-term large-argument bound for `I_ν(x) / I_{ν + 1}(x) = 1 + (2 * ν + 1) / (2 * x) + O(x⁻²)`.
* `Real.exists_abs_bessel_ratio_prod_sub_le`,
  `Real.exists_abs_bessel_ratio_prod_sub_le_of_neg_two_lt`,
  `Real.tendsto_mul_bessel_ratio_prod_sub_one`: two-term expansion and limit
  `x * ((I_ν / I_{ν + 1}) * (K_{ν + 1} / K_ν)(x) - 1) → 2 * ν + 1` as `x → ∞`.
* `Real.sqrt_mul_exp_neg_mul_besselI_three_halves`,
  `Real.not_exists_abs_besselI_sub_leading_le_five_halves`,
  `Real.exists_besselI_neg_three_halves_eq_zero`: half-integer witness, sharpness of the `-5 / 2`
  remainder exponent whenever `|ν| ≠ 1 / 2`, and zero-crossing witness at `ν = -3 / 2`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Laplace-integral representation and second-order Taylor error on `(0, 1/2]` -/

private lemma abs_one_sub_rpow_sub_one_sub_le (α : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |(1 - t) ^ α - (1 - α * t)| ≤
      |α| * |α - 1| * max 1 ((2 : ℝ) ^ (2 - α)) * t ^ 2 := by
  let M : ℝ := |α| * |α - 1| * max 1 ((2 : ℝ) ^ (2 - α))
  let h : ℝ → ℝ := fun s ↦ (1 - s) ^ α - (1 - α * s)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt h (-α * ((1 - s) ^ (α - 1) - 1)) s := by
    intro s hs
    have h1s : 1 - s ≠ 0 := by linarith [hs.2, ht1]
    have h1 := ((hasDerivAt_id' s).const_sub 1).rpow_const (p := α) (Or.inl h1s)
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 - α * u) (-α) s := by
      simpa using ((hasDerivAt_id' s).const_mul α).const_sub (1 : ℝ)
    exact (h1.sub h2).congr_deriv (by ring)
  have hsub_bd : ∀ s ∈ Icc (0 : ℝ) (1 / 2 : ℝ),
      |(1 - s) ^ (α - 1) - 1| ≤ |α - 1| * max 1 ((2 : ℝ) ^ (2 - α)) * s := by
    intro s hs
    let M₁ : ℝ := |α - 1| * max 1 ((2 : ℝ) ^ (2 - α))
    let q : ℝ → ℝ := fun u ↦ (1 - u) ^ (α - 1)
    have hq_deriv : ∀ u ∈ Icc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt q (-(α - 1) * (1 - u) ^ (α - 2)) u := fun u hu ↦ by
      have h1u : 1 - u ≠ 0 := by linarith [hu.2]
      have hd := ((hasDerivAt_id' u).const_sub 1).rpow_const (p := α - 1) (Or.inl h1u)
      exact hd.congr_deriv (by rw [show α - 1 - 1 = α - 2 by ring]; ring)
    have hq_bd : ∀ u ∈ Icc (0 : ℝ) (1 / 2 : ℝ), ‖-(α - 1) * (1 - u) ^ (α - 2)‖ ≤ M₁ := by
      intro u hu
      have h1u_pos : 0 < 1 - u := by linarith [hu.2]
      have h1u_le : 1 - u ≤ 1 := by linarith [hu.1]
      have h1u_ge : (1 / 2 : ℝ) ≤ 1 - u := by linarith [hu.2]
      have hrpow : (1 - u) ^ (α - 2) ≤ max 1 ((2 : ℝ) ^ (2 - α)) := by
        rcases le_or_gt 0 (α - 2) with hα | hα
        · exact (rpow_le_one h1u_pos.le h1u_le hα).trans (le_max_left _ _)
        · have hle := rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1u_ge hα.le
          have hhalf : (1 / 2 : ℝ) ^ (α - 2) = (2 : ℝ) ^ (2 - α) := by
            rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_sub]
          rw [hhalf] at hle
          exact hle.trans (le_max_right _ _)
      rw [norm_eq_abs, abs_mul, abs_neg, abs_of_pos (rpow_pos_of_pos h1u_pos _)]
      exact mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q)
      (f' := fun u ↦ -(α - 1) * (1 - u) ^ (α - 2)) (s := Icc (0 : ℝ) (1 / 2)) (C := M₁)
      (fun u hu ↦ (hq_deriv u hu).hasDerivWithinAt) hq_bd (convex_Icc _ _)
      (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Icc 0 (1 / 2)) hs
    simpa [q, M₁, norm_eq_abs, sub_zero, one_rpow, abs_of_nonneg hs.1] using hmv
  have hbound : ∀ s ∈ Icc (0 : ℝ) t, ‖-α * ((1 - s) ^ (α - 1) - 1)‖ ≤ M * t := by
    intro s hs
    have hs_half : s ∈ Icc (0 : ℝ) (1 / 2 : ℝ) := ⟨hs.1, hs.2.trans ht1⟩
    rw [norm_eq_abs, abs_mul, abs_neg]
    calc |α| * |(1 - s) ^ (α - 1) - 1|
        ≤ |α| * (|α - 1| * max 1 ((2 : ℝ) ^ (2 - α)) * s) :=
          mul_le_mul_of_nonneg_left (hsub_bd s hs_half) (abs_nonneg α)
      _ ≤ |α| * (|α - 1| * max 1 ((2 : ℝ) ^ (2 - α)) * t) := by
          gcongr; exact hs.2
      _ = M * t := by dsimp only [M]; ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h)
    (f' := fun s ↦ -α * ((1 - s) ^ (α - 1) - 1)) (s := Icc (0 : ℝ) t) (C := M * t)
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbound (convex_Icc _ _)
    (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0)
  have hh0 : h 0 = 0 := by simp [h]
  simp only [hh0, sub_zero, norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0] at hmv
  calc |h t| ≤ M * t * t := hmv
    _ = M * t ^ 2 := by ring

private lemma besselI_eq_laplace_integral' {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    besselI ν x = (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) *
      ∫ u in (0 : ℝ)..(2 * x), exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2) := by
  rw [besselI_eq_poisson_integral hν hx]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ exp (x - u) * ((2 * u / x) * (1 - u / (2 * x))) ^ (ν - 1 / 2))
    hx.ne' x
  have hbounds : x * (-1 : ℝ) + x = 0 ∧ x * (1 : ℝ) + x = 2 * x := by constructor <;> ring
  rw [hbounds.1, hbounds.2, smul_eq_mul] at hsub
  have hmatch : ∫ s in (-1 : ℝ)..1, exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
      x⁻¹ * ∫ u in (0 : ℝ)..(2 * x),
        exp (x - u) * ((2 * u / x) * (1 - u / (2 * x))) ^ (ν - 1 / 2) := by
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have he1 : x - (x * s + x) = -x * s := by ring
    have he2 : 2 * (x * s + x) / x * (1 - (x * s + x) / (2 * x)) = 1 - s ^ 2 := by
      field_simp [hx.ne']; ring
    rw [he1, he2]
  have hcongr : ∫ u in (0 : ℝ)..(2 * x),
        exp (x - u) * ((2 * u / x) * (1 - u / (2 * x))) ^ (ν - 1 / 2) =
      (exp x * (2 / x) ^ (ν - 1 / 2)) * ∫ u in (0 : ℝ)..(2 * x),
        exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * x),
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * x),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hu.1.le
    have h1u : 0 ≤ 1 - u / (2 * x) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hu.2.le
    rw [exp_sub, div_eq_mul_inv, show exp x * (exp u)⁻¹ = exp x * exp (-u) by rw [exp_neg],
      show 2 * u / x = (2 / x) * u by ring,
      mul_rpow (mul_nonneg (by positivity) hu0) h1u,
      mul_rpow (by positivity : (0 : ℝ) ≤ 2 / x) hu0]
    ring
  rw [hmatch, hcongr]
  have hpref : (x / 2) ^ ν / (Gamma (ν + 1 / 2) * sqrt π) *
        (x⁻¹ * (exp x * (2 / x) ^ (ν - 1 / 2))) =
      (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) := by
    have h2x : (2 / x) ^ (ν - 1 / 2) = (x / 2) ^ (-(ν - 1 / 2)) := by
      rw [← inv_div, inv_rpow (half_pos hx).le, rpow_neg (half_pos hx).le]
    have hpow : (x / 2) ^ ν * (2 / x) ^ (ν - 1 / 2) = (x / 2) ^ (1 / 2 : ℝ) := by
      rw [h2x, ← rpow_add (half_pos hx)]; ring_nf
    have hsqrt_eq : (x / 2) ^ (1 / 2 : ℝ) * x⁻¹ / sqrt π = (2 * π * x) ^ (-(1 / 2 : ℝ)) := by
      rw [rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π * x), ← sqrt_eq_rpow, ← sqrt_eq_rpow,
        div_eq_mul_inv, sqrt_div hx.le]
      have hsq : sqrt (2 * π * x) = sqrt 2 * sqrt π * sqrt x := by
        rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsq]
      have h2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
      have hp : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have hsx : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
      have hxsq : x = sqrt x * sqrt x := (mul_self_sqrt hx.le).symm
      calc sqrt x / sqrt 2 * x⁻¹ / sqrt π
          = sqrt x / sqrt 2 * (sqrt x * sqrt x)⁻¹ / sqrt π := by nth_rw 2 [hxsq]
        _ = (sqrt 2 * sqrt π * sqrt x)⁻¹ := by field_simp [h2, hp, hsx]
    have hG : Gamma (ν + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have hp : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    calc (x / 2) ^ ν / (Gamma (ν + 1 / 2) * sqrt π) * (x⁻¹ * (exp x * (2 / x) ^ (ν - 1 / 2)))
        = ((x / 2) ^ ν * (2 / x) ^ (ν - 1 / 2) * x⁻¹ / sqrt π) * exp x / Gamma (ν + 1 / 2) := by
            field_simp [hG, hp]
      _ = (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) := by rw [hpow, hsqrt_eq]
  rw [← hpref]; ring

private lemma intervalIntegrable_one_sub_div_rpow' {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2)) volume x (2 * x) := by
  have hint : IntervalIntegrable (fun w : ℝ ↦ w ^ (ν - 1 / 2)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ν - 1 / 2)
  have h1 : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (ν - 1 / 2)) volume (1 / 2) 1 := by
    have h : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (ν - 1 / 2)) volume 1 (1 / 2) := by
      have hsub := hint.comp_sub_left 1
      rwa [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
    exact h.symm
  have h2 :
      IntervalIntegrable (fun u : ℝ ↦ (1 - u * (2 * x)⁻¹) ^ (ν - 1 / 2)) volume x (2 * x) := by
    have h := h1.comp_mul_right (c := (2 * x)⁻¹)
    rwa [div_inv_eq_mul, div_inv_eq_mul, show (1 / 2 : ℝ) * (2 * x) = x by ring, one_mul] at h
  simpa only [div_eq_mul_inv] using h2

private lemma integrableOn_laplace_besselI' {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2))
      (Ioc 0 (2 * x)) := by
  have hsplit : Ioc (0 : ℝ) (2 * x) = Ioc 0 x ∪ Ioc x (2 * x) :=
    (Ioc_union_Ioc_eq_Ioc hx.le (by linarith)).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hg : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (ν - 1 / 2)) (Ioc 0 x) := by
      have h := (Real.GammaIntegral_convergent (s := ν + 1 / 2) (by linarith)).mono_set
        (Ioc_subset_Ioi_self : Ioc (0 : ℝ) x ⊆ Ioi 0)
      refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioc
      rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2)) (Icc 0 x) := by
      refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_
      have : u / (2 * x) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * x)]; linarith [hu.2]
      linarith
    exact hg.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  · have hpow_int : IntervalIntegrable (fun u : ℝ ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2))
        volume x (2 * x) := intervalIntegrable_one_sub_div_rpow' hν x
    have hpow_on : IntegrableOn (fun u : ℝ ↦ (1 - u / (2 * x)) ^ (ν - 1 / 2)) (Ioc x (2 * x)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hpow_int
    have hcont : ContinuousOn (fun u : ℝ ↦ exp (-u) * u ^ (ν - 1 / 2)) (Icc x (2 * x)) :=
      (continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hx.trans_le hu.1).ne')
    exact hpow_on.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc
      Ioc_subset_Icc_self |>.congr_fun (fun u _ ↦ mul_comm _ _) measurableSet_Ioc

private lemma exists_laplace_two_term_error_bound {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ K > 0, ∀ x : ℝ, 1 ≤ x →
      |(∫ u in (0 : ℝ)..(2 * x),
          exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2)) -
        Gamma (ν + 1 / 2) * (1 - (4 * ν ^ 2 - 1) / (8 * x))| ≤ K * x ^ (-(2 : ℝ)) := by
  set α : ℝ := ν - 1 / 2
  have hν_pos : 0 < ν + 1 / 2 := by linarith
  have hν3_pos : 0 < ν + 3 / 2 := by linarith
  have hν5_pos : 0 < ν + 5 / 2 := by linarith
  have hG1 : Gamma (ν + 1 / 2) = ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ α := by
    rw [Gamma_eq_integral hν_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp [α]; rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]
  have hG3 : Gamma (ν + 3 / 2) = ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (α + 1) := by
    rw [Gamma_eq_integral hν3_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp [α]; rw [show ν + 3 / 2 - 1 = ν - 1 / 2 + 1 by ring]
  have hG5 : Gamma (ν + 5 / 2) = ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (α + 2) := by
    rw [Gamma_eq_integral hν5_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp [α]; rw [show ν + 5 / 2 - 1 = ν - 1 / 2 + 2 by ring]
  have hI1 : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ α) (Ioi 0) :=
    (GammaIntegral_convergent hν_pos).congr_fun
      (fun u _ ↦ by dsimp [α]; rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring]) measurableSet_Ioi
  have hI3 : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (α + 1)) (Ioi 0) :=
    (GammaIntegral_convergent hν3_pos).congr_fun
      (fun u _ ↦ by dsimp [α]; rw [show ν + 3 / 2 - 1 = ν - 1 / 2 + 1 by ring]) measurableSet_Ioi
  have hI5 : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (α + 2)) (Ioi 0) :=
    (GammaIntegral_convergent hν5_pos).congr_fun
      (fun u _ ↦ by dsimp [α]; rw [show ν + 5 / 2 - 1 = ν - 1 / 2 + 2 by ring]) measurableSet_Ioi
  let M₂ : ℝ := |α| * |α - 1| * max 1 ((2 : ℝ) ^ (2 - α))
  let C₁ : ℝ := M₂ / 4 * Gamma (ν + 5 / 2)
  let k : ℕ := Nat.ceil (max 0 (ν + 5 / 2))
  let C₂ : ℝ := max 1 ((2 : ℝ) ^ α) * (2 * ((1 / 2 : ℝ) ^ (ν + 1 / 2) / (ν + 1 / 2))) *
    (k.factorial : ℝ)
  let C₃ : ℝ := (1 + |α| / 2) * Gamma (ν + 5 / 2)
  have hC₁ : 0 ≤ C₁ := by
    have := Gamma_pos_of_pos hν5_pos
    have : 0 ≤ M₂ := mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (le_trans zero_le_one (le_max_left _ _))
    positivity
  have hC₂ : 0 < C₂ := by
    have hmax : (0 : ℝ) < max 1 ((2 : ℝ) ^ α) := lt_max_of_lt_left zero_lt_one
    positivity
  have hC₃ : 0 < C₃ := by have := Gamma_pos_of_pos hν5_pos; positivity
  refine ⟨C₁ + C₂ + C₃, by linarith, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let f : ℝ → ℝ := fun u ↦ exp (-u) * u ^ α
  let g : ℝ → ℝ := fun u ↦ (1 - u / (2 * x)) ^ α
  let p : ℝ → ℝ := fun u ↦ 1 - α * (u / (2 * x))
  have hfg_int : IntegrableOn (fun u ↦ f u * g u) (Ioc 0 (2 * x)) :=
    integrableOn_laplace_besselI' hν hx
  have hfg_1 : IntegrableOn (fun u ↦ f u * g u) (Ioc 0 x) :=
    hfg_int.mono_set (Ioc_subset_Ioc_right (by linarith))
  have hfg_2 : IntegrableOn (fun u ↦ f u * g u) (Ioc x (2 * x)) :=
    hfg_int.mono_set (Ioc_subset_Ioc_left hx.le)
  have hfp_eq : EqOn (fun u ↦ f u * p u)
      (fun u ↦ exp (-u) * u ^ α - (α / (2 * x)) * (exp (-u) * u ^ (α + 1))) (Ioi 0) :=
    fun u (hu : 0 < u) ↦ by
      dsimp [f, p]
      rw [rpow_add_one hu.ne']
      ring
  have hfp_int : IntegrableOn (fun u ↦ f u * p u) (Ioi 0) :=
    (hI1.sub (hI3.const_mul (α / (2 * x)))).congr_fun hfp_eq.symm measurableSet_Ioi
  have hfp_1 : IntegrableOn (fun u ↦ f u * p u) (Ioc 0 x) :=
    hfp_int.mono_set Ioc_subset_Ioi_self
  have hfp_tail : IntegrableOn (fun u ↦ f u * p u) (Ioi x) :=
    hfp_int.mono_set (Ioi_subset_Ioi hx.le)
  have hfp_val : ∫ u in Ioi (0 : ℝ), f u * p u =
      Gamma (ν + 1 / 2) * (1 - (4 * ν ^ 2 - 1) / (8 * x)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfp_eq,
      integral_sub hI1 (hI3.const_mul (α / (2 * x))), integral_const_mul, ← hG1, ← hG3]
    have hG_step : Gamma (ν + 3 / 2) = (ν + 1 / 2) * Gamma (ν + 1 / 2) := by
      rw [show ν + 3 / 2 = ν + 1 / 2 + 1 by ring]
      exact Gamma_add_one hν_pos.ne'
    rw [hG_step]
    dsimp only [α]
    field_simp [hx.ne']
    ring
  have hsplit_fg : ∫ u in (0 : ℝ)..(2 * x), f u * g u =
      (∫ u in Ioc (0 : ℝ) x, f u * g u) + ∫ u in Ioc x (2 * x), f u * g u := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * x),
      ← Ioc_union_Ioc_eq_Ioc hx.le (by linarith : x ≤ 2 * x),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hfg_1 hfg_2]
  have hsplit_fp : Gamma (ν + 1 / 2) * (1 - (4 * ν ^ 2 - 1) / (8 * x)) =
      (∫ u in Ioc (0 : ℝ) x, f u * p u) + ∫ u in Ioi x, f u * p u := by
    rw [← hfp_val, ← Ioc_union_Ioi_eq_Ioi hx.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hfp_1 hfp_tail]
  have hdiff : (∫ u in (0 : ℝ)..(2 * x), f u * g u) -
        Gamma (ν + 1 / 2) * (1 - (4 * ν ^ 2 - 1) / (8 * x)) =
      (∫ u in Ioc (0 : ℝ) x, f u * (g u - p u)) +
      (∫ u in Ioc x (2 * x), f u * g u) - ∫ u in Ioi x, f u * p u := by
    rw [hsplit_fg, hsplit_fp,
      show (∫ u in Ioc (0 : ℝ) x, f u * (g u - p u)) =
        (∫ u in Ioc (0 : ℝ) x, f u * g u) - ∫ u in Ioc (0 : ℝ) x, f u * p u by
        rw [← integral_sub hfg_1 hfp_1]; congr 1; ext u; ring]
    ring
  -- Bound Term 1 on (0, x]: |∫ f (g - p)| ≤ C₁ * x ^ (-2)
  have hT1 : |∫ u in Ioc (0 : ℝ) x, f u * (g u - p u)| ≤ C₁ * x ^ (-(2 : ℝ)) := by
    have hM₂ : 0 ≤ M₂ := mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (le_trans zero_le_one (le_max_left _ _))
    have hbd1 : ∀ u ∈ Ioc (0 : ℝ) x,
        ‖f u * (g u - p u)‖ ≤ (M₂ / 4 * x ^ (-(2 : ℝ))) * (exp (-u) * u ^ (α + 2)) :=
      fun u hu ↦ by
        have hu0 : 0 < u := hu.1
        have ht0 : 0 ≤ u / (2 * x) := div_nonneg hu0.le (by positivity)
        have ht1 : u / (2 * x) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * x)]; linarith [hu.2]
        have hg_sub := abs_one_sub_rpow_sub_one_sub_le α ht0 ht1
        have hf_nn : 0 ≤ f u := mul_nonneg (exp_pos _).le (rpow_nonneg hu0.le _)
        have hx2_eq : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
          rw [rpow_neg hx.le, rpow_two]
        have hu_pow : u ^ α * u ^ 2 = u ^ (α + 2) := by
          rw [← rpow_two u, ← rpow_add hu0]
        rw [norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
        calc f u * |g u - p u|
            ≤ f u * (M₂ * (u / (2 * x)) ^ 2) := mul_le_mul_of_nonneg_left hg_sub hf_nn
          _ = (M₂ / 4 * (x ^ 2)⁻¹) * (exp (-u) * (u ^ α * u ^ 2)) := by
              dsimp [f]; field_simp [hx.ne']; norm_num
          _ = (M₂ / 4 * x ^ (-(2 : ℝ))) * (exp (-u) * u ^ (α + 2)) := by
              rw [← hx2_eq, hu_pow]
    have hmaj_int : IntegrableOn
        (fun u ↦ (M₂ / 4 * x ^ (-(2 : ℝ))) * (exp (-u) * u ^ (α + 2))) (Ioc 0 x) :=
      (hI5.mono_set Ioc_subset_Ioi_self).const_mul _
    have hint_diff : IntegrableOn (fun u ↦ f u * (g u - p u)) (Ioc 0 x) := by
      refine (hfg_1.sub hfp_1).congr_fun (fun u _ ↦ ?_) measurableSet_Ioc
      dsimp only [Pi.sub_apply]; ring
    calc |∫ u in Ioc (0 : ℝ) x, f u * (g u - p u)|
        ≤ ∫ u in Ioc (0 : ℝ) x, ‖f u * (g u - p u)‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun u ↦ f u * (g u - p u)) (μ := volume.restrict (Ioc 0 x))
      _ ≤ ∫ u in Ioc (0 : ℝ) x, (M₂ / 4 * x ^ (-(2 : ℝ))) * (exp (-u) * u ^ (α + 2)) :=
          setIntegral_mono_on hint_diff.norm hmaj_int measurableSet_Ioc hbd1
      _ = (M₂ / 4 * x ^ (-(2 : ℝ))) * ∫ u in Ioc (0 : ℝ) x, exp (-u) * u ^ (α + 2) :=
          integral_const_mul _ _
      _ ≤ (M₂ / 4 * x ^ (-(2 : ℝ))) * ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (α + 2) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hI5 ?_ Ioc_subset_Ioi_self.eventuallySubset)
            (mul_nonneg (div_nonneg hM₂ (by norm_num)) (rpow_nonneg hx.le _))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (exp_pos _).le (rpow_nonneg hu.le _)
      _ = C₁ * x ^ (-(2 : ℝ)) := by rw [← hG5]; dsimp [C₁]; ring
  -- Bound Term 2 on (x, 2x]: 0 ≤ ∫ f * g ≤ C₂ * x ^ (-2)
  have hT2_nn : 0 ≤ ∫ u in Ioc x (2 * x), f u * g u := by
    refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ mul_nonneg
      (mul_nonneg (exp_pos _).le (rpow_nonneg (hx.trans hu.1).le _))
      (rpow_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; exact hu.2) _)
  have hT2 : ∫ u in Ioc x (2 * x), f u * g u ≤ C₂ * x ^ (-(2 : ℝ)) := by
    have hk_ge : ν + 5 / 2 ≤ (k : ℝ) :=
      le_trans (le_max_right (0 : ℝ) (ν + 5 / 2)) (Nat.le_ceil _)
    have hexp_le {u : ℝ} (hu0 : 0 < u) : exp (-u) ≤ (k.factorial : ℝ) * u ^ (-(k : ℝ)) := by
      have hpow_le : u ^ k / k.factorial ≤ exp u := Real.pow_div_factorial_le_exp u hu0.le k
      have hk_pos : (0 : ℝ) < k.factorial := by positivity
      have hu_pos : 0 < u ^ k := pow_pos hu0 k
      calc exp (-u)
          = (exp u)⁻¹ := exp_neg u
        _ ≤ (u ^ k / k.factorial)⁻¹ := inv_anti₀ (div_pos hu_pos hk_pos) hpow_le
        _ = (k.factorial : ℝ) * u ^ (-(k : ℝ)) := by
            rw [inv_div, div_eq_mul_inv, rpow_neg hu0.le, rpow_natCast, mul_comm]
    have hpow_int : IntervalIntegrable (fun u : ℝ ↦ (1 - u / (2 * x)) ^ α) volume x (2 * x) :=
      intervalIntegrable_one_sub_div_rpow' hν x
    have hpow_val : ∫ u in Ioc x (2 * x), (1 - u / (2 * x)) ^ α =
        2 * x * ((1 / 2 : ℝ) ^ (ν + 1 / 2) / (ν + 1 / 2)) := by
      rw [← intervalIntegral.integral_of_le (by linarith : x ≤ 2 * x)]
      have hc_ne : -(2 * x)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun w : ℝ ↦ w ^ α) (a := x) (b := 2 * x) hc_ne 1
      have h0 : -(2 * x)⁻¹ * x + 1 = 1 / 2 := by field_simp [hx.ne']; ring
      have h1 : -(2 * x)⁻¹ * (2 * x) + 1 = 0 := by field_simp [hx.ne']; ring
      have hcongr : ∫ u in x..(2 * x), (1 - u / (2 * x)) ^ α =
          ∫ u in x..(2 * x), (-(2 * x)⁻¹ * u + 1) ^ α :=
        intervalIntegral.integral_congr fun u _ ↦ by congr 1; ring
      rw [hcongr, hcomp, h0, h1, smul_eq_mul, intervalIntegral.integral_symm,
        integral_rpow (Or.inl (by dsimp [α]; linarith : -1 < α)),
        zero_rpow (by dsimp [α]; linarith : α + 1 ≠ 0), sub_zero,
        show α + 1 = ν + 1 / 2 by dsimp [α]; ring]
      field_simp [hx.ne', hν_pos.ne']
    let B : ℝ := max 1 ((2 : ℝ) ^ α) * (k.factorial : ℝ) * x ^ (α - k)
    have hbd2 : ∀ u ∈ Ioc x (2 * x), f u * g u ≤ B * g u := fun u hu ↦ by
      have hu0 : 0 < u := hx.trans hu.1
      have hg_nn : 0 ≤ g u :=
        rpow_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; exact hu.2) _
      have hu_rpow : u ^ (α - k) ≤ max 1 ((2 : ℝ) ^ α) * x ^ (α - k) := by
        have h_eq : u ^ (α - k) = (u / x) ^ (α - k) * x ^ (α - k) := by
          rw [div_rpow hu0.le hx.le, div_mul_cancel₀ _ (rpow_pos_of_pos hx _).ne']
        have hux_ge : 1 ≤ u / x := (one_le_div hx).mpr hu.1.le
        have hux_le : u / x ≤ 2 := (div_le_iff₀ hx).mpr (by linarith [hu.2])
        have hpow_ux : (u / x) ^ (α - k) ≤ max 1 ((2 : ℝ) ^ α) := by
          rcases le_or_gt 0 (α - k) with h_e | h_e
          · have h1 : (u / x) ^ (α - k) ≤ 2 ^ (α - k) :=
              rpow_le_rpow (by positivity) hux_le h_e
            have h2 : (2 : ℝ) ^ (α - k) ≤ 2 ^ α :=
              rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            exact (h1.trans h2).trans (le_max_right _ _)
          · exact (rpow_le_one_of_one_le_of_nonpos hux_ge h_e.le).trans (le_max_left _ _)
        rw [h_eq]
        exact mul_le_mul_of_nonneg_right hpow_ux (rpow_nonneg hx.le _)
      have hf_le : f u ≤ B := by
        calc f u
            = exp (-u) * u ^ α := rfl
          _ ≤ ((k.factorial : ℝ) * u ^ (-(k : ℝ))) * u ^ α :=
              mul_le_mul_of_nonneg_right (hexp_le hu0) (rpow_nonneg hu0.le _)
          _ = (k.factorial : ℝ) * u ^ (α - k) := by
              rw [mul_assoc, ← rpow_add hu0]; congr 2; ring
          _ ≤ (k.factorial : ℝ) * (max 1 ((2 : ℝ) ^ α) * x ^ (α - k)) :=
              mul_le_mul_of_nonneg_left hu_rpow (by positivity)
          _ = B := by dsimp [B]; ring
      exact mul_le_mul_of_nonneg_right hf_le hg_nn
    have hg_on : IntegrableOn g (Ioc x (2 * x)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hpow_int
    have hx_neg : x ^ (ν + 1 / 2 - k) ≤ x ^ (-(2 : ℝ)) := by
      have hexp : ν + 1 / 2 - (k : ℝ) ≤ -2 := by linarith
      exact rpow_le_rpow_of_exponent_le hx1 hexp
    calc ∫ u in Ioc x (2 * x), f u * g u
        ≤ ∫ u in Ioc x (2 * x), B * g u :=
          setIntegral_mono_on hfg_2 (hg_on.const_mul B) measurableSet_Ioc hbd2
      _ = B * ∫ u in Ioc x (2 * x), g u := integral_const_mul B _
      _ = max 1 ((2 : ℝ) ^ α) * (2 * ((1 / 2 : ℝ) ^ (ν + 1 / 2) / (ν + 1 / 2))) *
            (k.factorial : ℝ) * (x ^ (α - k) * x) := by
          rw [hpow_val]; dsimp [B]; ring
      _ = C₂ * x ^ (ν + 1 / 2 - k) := by
          dsimp [C₂, α]; rw [← rpow_add_one hx.ne']; congr 2; ring
      _ ≤ C₂ * x ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hx_neg hC₂.le
  -- Bound Term 3 on (x, ∞): |∫ f * p| ≤ C₃ * x ^ (-2)
  have hT3 : |∫ u in Ioi x, f u * p u| ≤ C₃ * x ^ (-(2 : ℝ)) := by
    have hbd3 : ∀ u ∈ Ioi x,
        ‖f u * p u‖ ≤ ((1 + |α| / 2) * x ^ (-(2 : ℝ))) * (exp (-u) * u ^ (α + 2)) :=
      fun u hu ↦ by
        have hu0 : 0 < u := hx.trans hu
        have hf_nn : 0 ≤ f u := mul_nonneg (exp_pos _).le (rpow_nonneg hu0.le _)
        have hux : 1 ≤ u / x := (one_le_div hx).mpr hu.le
        have hux1 : 1 ≤ (u / x) ^ 2 := one_le_pow₀ hux
        have hux2 : u / x ≤ (u / x) ^ 2 := by nlinarith
        have hp_bd : |p u| ≤ (1 + |α| / 2) * (u / x) ^ 2 := by
          dsimp only [p]
          calc |1 - α * (u / (2 * x))|
              ≤ |1| + |α * (u / (2 * x))| := abs_sub _ _
            _ = 1 + (|α| / 2) * (u / x) := by
                rw [abs_one, abs_mul, abs_div, abs_of_pos hu0,
                  abs_of_pos (by positivity : 0 < 2 * x)]
                ring
            _ ≤ (u / x) ^ 2 + (|α| / 2) * (u / x) ^ 2 := by
                gcongr
            _ = (1 + |α| / 2) * (u / x) ^ 2 := by ring
        have hx2_eq : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
          rw [rpow_neg hx.le, rpow_two]
        have hu_pow : u ^ α * u ^ 2 = u ^ (α + 2) := by
          rw [← rpow_two u, ← rpow_add hu0]
        rw [norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
        calc f u * |p u|
            ≤ f u * ((1 + |α| / 2) * (u / x) ^ 2) := mul_le_mul_of_nonneg_left hp_bd hf_nn
          _ = ((1 + |α| / 2) * (x ^ 2)⁻¹) * (exp (-u) * (u ^ α * u ^ 2)) := by
              dsimp [f]; field_simp [hx.ne']
          _ = ((1 + |α| / 2) * x ^ (-(2 : ℝ))) * (exp (-u) * u ^ (α + 2)) := by
              rw [← hx2_eq, hu_pow]
    have hmaj_int : IntegrableOn
        (fun u ↦ ((1 + |α| / 2) * x ^ (-(2 : ℝ))) * (exp (-u) * u ^ (α + 2))) (Ioi x) :=
      (hI5.mono_set (Ioi_subset_Ioi hx.le)).const_mul _
    calc |∫ u in Ioi x, f u * p u|
        ≤ ∫ u in Ioi x, ‖f u * p u‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun u ↦ f u * p u) (μ := volume.restrict (Ioi x))
      _ ≤ ∫ u in Ioi x, ((1 + |α| / 2) * x ^ (-(2 : ℝ))) * (exp (-u) * u ^ (α + 2)) :=
          setIntegral_mono_on hfp_tail.norm hmaj_int measurableSet_Ioi hbd3
      _ = ((1 + |α| / 2) * x ^ (-(2 : ℝ))) * ∫ u in Ioi x, exp (-u) * u ^ (α + 2) :=
          integral_const_mul _ _
      _ ≤ ((1 + |α| / 2) * x ^ (-(2 : ℝ))) * ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (α + 2) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hI5 ?_ (.of_forall fun _ h ↦ Ioi_subset_Ioi hx.le h))
            (mul_nonneg (by positivity) (rpow_nonneg hx.le _))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (exp_pos _).le (rpow_nonneg hu.le _)
      _ = C₃ * x ^ (-(2 : ℝ)) := by rw [← hG5]; dsimp [C₃]; ring
  rw [hdiff]
  have htri : |(∫ u in Ioc (0 : ℝ) x, f u * (g u - p u)) +
      (∫ u in Ioc x (2 * x), f u * g u) - ∫ u in Ioi x, f u * p u| ≤
      |∫ u in Ioc (0 : ℝ) x, f u * (g u - p u)| +
      |∫ u in Ioc x (2 * x), f u * g u| + |∫ u in Ioi x, f u * p u| := by
    calc |(∫ u in Ioc (0 : ℝ) x, f u * (g u - p u)) +
          (∫ u in Ioc x (2 * x), f u * g u) - ∫ u in Ioi x, f u * p u|
        ≤ |(∫ u in Ioc (0 : ℝ) x, f u * (g u - p u)) +
            ∫ u in Ioc x (2 * x), f u * g u| + |∫ u in Ioi x, f u * p u| := abs_sub _ _
      _ ≤ |∫ u in Ioc (0 : ℝ) x, f u * (g u - p u)| +
            |∫ u in Ioc x (2 * x), f u * g u| + |∫ u in Ioi x, f u * p u| := by
          gcongr; exact abs_add_le _ _
  rw [abs_of_nonneg hT2_nn] at htri
  linarith

private lemma exists_abs_besselI_sub_two_term_le_of_gt {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x * (1 - (4 * ν ^ 2 - 1) / (8 * x))| ≤
        C * x ^ (-(5 : ℝ) / 2) * exp x := by
  obtain ⟨K, hK, hbd⟩ := exists_laplace_two_term_error_bound hν
  have hG : 0 < Gamma (ν + 1 / 2) := Gamma_pos_of_pos (by linarith)
  refine ⟨K / Gamma (ν + 1 / 2) / (2 * π) ^ (1 / 2 : ℝ), by positivity, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [besselI_eq_laplace_integral' hν hx]
  let I : ℝ := ∫ u in (0 : ℝ)..(2 * x),
    exp (-u) * u ^ (ν - 1 / 2) * (1 - u / (2 * x)) ^ (ν - 1 / 2)
  let c : ℝ := 1 - (4 * ν ^ 2 - 1) / (8 * x)
  have hpref : (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) * I -
      (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x * c =
      (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) *
        (I - Gamma (ν + 1 / 2) * c) := by
    have hG' : Gamma ((2 * ν + 1) / 2) ≠ 0 := by
      rw [show (2 * ν + 1) / 2 = ν + 1 / 2 by ring]; exact hG.ne'
    field_simp [hG.ne', hG']
  have hpow : (2 * π * x) ^ (-(1 / 2 : ℝ)) * x ^ (-(2 : ℝ)) =
      (2 * π) ^ (-(1 / 2 : ℝ)) * x ^ (-(5 : ℝ) / 2) := by
    rw [mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) hx.le, mul_assoc, ← rpow_add hx]
    congr 2; norm_num
  have hI_bd : |I - Gamma (ν + 1 / 2) * c| ≤ K * x ^ (-(2 : ℝ)) := by
    simpa [I, c] using hbd x hx1
  calc |(2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) * I -
        (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x * c|
      = (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) *
          |I - Gamma (ν + 1 / 2) * c| := by
        rw [hpref, abs_mul, abs_of_pos (by positivity)]
    _ ≤ (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) * (K * x ^ (-(2 : ℝ))) := by
        gcongr
    _ = K / Gamma (ν + 1 / 2) / (2 * π) ^ (1 / 2 : ℝ) * x ^ (-(5 : ℝ) / 2) * exp x := by
        rw [show (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x / Gamma (ν + 1 / 2) *
              (K * x ^ (-(2 : ℝ))) =
            K / Gamma (ν + 1 / 2) * ((2 * π * x) ^ (-(1 / 2 : ℝ)) * x ^ (-(2 : ℝ))) *
              exp x by ring,
          hpow, rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π)]
        ring

/-! ### Two-term large-argument expansion and second-order limit of `Real.besselI` -/

/-- **Two-term large-argument asymptotic bound for `Real.besselI`**: for every real order `ν : ℝ`,
there exists `C > 0` such that for all `1 ≤ x`,
`|I_ν(x) - (2 * π * x) ^ (-1 / 2) * exp x * (1 - (4 * ν ^ 2 - 1) / (8 * x))|`
is at most `C * x ^ (-5 / 2) * exp x`. -/
theorem exists_abs_besselI_sub_two_term_le (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x * (1 - (4 * ν ^ 2 - 1) / (8 * x))| ≤
        C * x ^ (-(5 : ℝ) / 2) * exp x := by
  have step_down : ∀ μ : ℝ,
      (∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |besselI (μ + 2) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x *
          (1 - (4 * (μ + 2) ^ 2 - 1) / (8 * x))| ≤ C * x ^ (-(5 : ℝ) / 2) * exp x) →
      (∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |besselI μ x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x *
          (1 - (4 * μ ^ 2 - 1) / (8 * x))| ≤ C * x ^ (-(5 : ℝ) / 2) * exp x) := by
    intro μ ⟨C₂, hC₂, h₂⟩
    obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_besselI_sub_leading_le_large (μ + 1)
    let D : ℝ := 2 * |μ + 1| * C₁ + C₂
    refine ⟨D, by positivity, fun x hx1 ↦ ?_⟩
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hrec := besselI_sub_besselI (μ + 1) hx.ne'
    rw [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring] at hrec
    have hI : besselI μ x = 2 * (μ + 1) / x * besselI (μ + 1) x + besselI (μ + 2) x := by
      linarith
    have hrew : besselI μ x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x *
          (1 - (4 * μ ^ 2 - 1) / (8 * x)) =
        2 * (μ + 1) / x * (besselI (μ + 1) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) +
          (besselI (μ + 2) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x *
            (1 - (4 * (μ + 2) ^ 2 - 1) / (8 * x))) := by
      rw [hI]
      set P : ℝ := (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x
      have hpoly : 2 * (μ + 1) / x * P + P * (1 - (4 * (μ + 2) ^ 2 - 1) / (8 * x)) =
          P * (1 - (4 * μ ^ 2 - 1) / (8 * x)) := by
        field_simp [hx.ne']; ring
      linear_combination -hpoly
    have hx_52 : x⁻¹ * x ^ (-(3 / 2 : ℝ)) = x ^ (-(5 : ℝ) / 2) := by
      rw [← rpow_neg_one x, ← rpow_add hx]; congr 1; norm_num
    rw [hrew]
    calc |2 * (μ + 1) / x * (besselI (μ + 1) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) +
          (besselI (μ + 2) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x *
            (1 - (4 * (μ + 2) ^ 2 - 1) / (8 * x)))|
        ≤ (2 * |μ + 1| * x⁻¹) * (C₁ * x ^ (-(3 / 2 : ℝ)) * exp x) +
            C₂ * x ^ (-(5 : ℝ) / 2) * exp x := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (h₂ x hx1))
          rw [abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hx, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (h₁ x hx1) (by positivity)
      _ = D * x ^ (-(5 : ℝ) / 2) * exp x := by
          have h1 : (2 * |μ + 1| * x⁻¹) * (C₁ * x ^ (-(3 / 2 : ℝ)) * exp x) +
              C₂ * x ^ (-(5 : ℝ) / 2) * exp x =
              (2 * |μ + 1| * C₁ * (x⁻¹ * x ^ (-(3 / 2 : ℝ))) +
                C₂ * x ^ (-(5 : ℝ) / 2)) * exp x := by ring
          rw [h1, hx_52]; dsimp [D]; ring
  suffices h : ∀ k : ℕ, ∀ μ : ℝ, -(1 / 2 : ℝ) - 2 * (k : ℝ) < μ →
      ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
        |besselI μ x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x *
          (1 - (4 * μ ^ 2 - 1) / (8 * x))| ≤ C * x ^ (-(5 : ℝ) / 2) * exp x by
    obtain ⟨k, hk⟩ := exists_nat_gt (-(1 / 2 : ℝ) - ν)
    exact h k ν (by linarith [show (k : ℝ) ≤ 2 * (k : ℝ) by linarith])
  intro k
  induction k with
  | zero => intro μ hμ; exact exists_abs_besselI_sub_two_term_le_of_gt (by linarith)
  | succ k ih =>
    intro μ hμ
    exact step_down μ (ih (μ + 2) (by push_cast at hμ ⊢; linarith))

/-- **Second-order large-argument limit for `Real.besselI`**: for every real order `ν : ℝ`,
`x * (√(2 * π * x) * exp (-x) * I_ν(x) - 1) → -(4 * ν ^ 2 - 1) / 8` as `x → ∞`. -/
theorem tendsto_mul_sqrt_mul_exp_neg_mul_besselI_sub_one (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ x * (sqrt (2 * π * x) * exp (-x) * besselI ν x - 1)) atTop
      (𝓝 (-(4 * ν ^ 2 - 1) / 8)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselI_sub_two_term_le ν
  have hlim : Tendsto (fun x : ℝ ↦ C * sqrt (2 * π) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (C * sqrt (2 * π))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlead : sqrt (2 * π * x) * exp (-x) * ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) = 1 := by
    rw [rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π * x), ← sqrt_eq_rpow,
      mul_mul_mul_comm, mul_inv_cancel₀ (sqrt_pos.mpr (by positivity)).ne',
      ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hpow : sqrt (2 * π * x) * x ^ (-(5 : ℝ) / 2) = sqrt (2 * π) / x ^ 2 := by
    rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_eq_rpow x, mul_assoc, ← rpow_add hx,
      show (1 / 2 : ℝ) + -(5 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
      rpow_neg hx.le, rpow_natCast, ← div_eq_mul_inv]
  have hrew : x * (sqrt (2 * π * x) * exp (-x) * besselI ν x - 1) - (-(4 * ν ^ 2 - 1) / 8) =
      x * (sqrt (2 * π * x) * exp (-x)) *
        (besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x * (1 - (4 * ν ^ 2 - 1) / (8 * x))) := by
    have h1 : x * (sqrt (2 * π * x) * exp (-x)) *
        ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x * (1 - (4 * ν ^ 2 - 1) / (8 * x))) =
        x - (4 * ν ^ 2 - 1) / 8 := by
      have h2 : x * (sqrt (2 * π * x) * exp (-x)) *
          ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x * (1 - (4 * ν ^ 2 - 1) / (8 * x))) =
          x * (sqrt (2 * π * x) * exp (-x) * ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x)) *
            (1 - (4 * ν ^ 2 - 1) / (8 * x)) := by ring
      rw [h2, hlead, mul_one]
      field_simp [hx.ne']
    linear_combination h1
  rw [norm_eq_abs, hrew, abs_mul, abs_of_pos (by positivity)]
  calc x * (sqrt (2 * π * x) * exp (-x)) *
        |besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x * (1 - (4 * ν ^ 2 - 1) / (8 * x))|
      ≤ x * (sqrt (2 * π * x) * exp (-x)) * (C * x ^ (-(5 : ℝ) / 2) * exp x) :=
        mul_le_mul_of_nonneg_left (hbd x hx1) (by positivity)
    _ = C * x * (sqrt (2 * π * x) * x ^ (-(5 : ℝ) / 2)) * (exp (-x) * exp x) := by ring
    _ = C * sqrt (2 * π) * x⁻¹ := by
        rw [hpow, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        field_simp [hx.ne']

/-! ### Two-term asymptotics for `I_ν / I_{ν + 1}` and `(I_ν / I_{ν + 1}) * (K_{ν + 1} / K_ν)` -/

private lemma exists_abs_besselI_div_sub_le_of_lower (ν : ℝ) {R m : ℝ} (hR : 1 ≤ R) (hm : 0 < m)
    (hlow : ∀ x : ℝ, R ≤ x → m ≤ sqrt (2 * π * x) * exp (-x) * besselI (ν + 1) x) :
    ∃ C > 0, ∀ x : ℝ, R ≤ x →
      0 < besselI (ν + 1) x ∧
        |besselI ν x / besselI (ν + 1) x - (1 + (2 * ν + 1) / (2 * x))| ≤ C / x ^ 2 := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_besselI_sub_two_term_le ν
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_besselI_sub_two_term_le (ν + 1)
  let K : ℝ := |2 * ν + 1| * |4 * (ν + 1) ^ 2 - 1| / 16 +
    (C₁ + (1 + |2 * ν + 1| / 2) * C₂) * sqrt (2 * π)
  refine ⟨K / m, by positivity, fun x hxR ↦ ?_⟩
  have hx1 : 1 ≤ x := hR.trans hxR
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  set P : ℝ := sqrt (2 * π * x) * exp (-x)
  have hP_pos : 0 < P := by positivity
  set a : ℝ := P * besselI ν x
  set b : ℝ := P * besselI (ν + 1) x
  have hb_ge : m ≤ b := hlow x hxR
  have hb_pos : 0 < b := hm.trans_le hb_ge
  have hI_pos : 0 < besselI (ν + 1) x :=
    pos_of_mul_pos_right hb_pos hP_pos.le
  refine ⟨hI_pos, ?_⟩
  have hlead : P * ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) = 1 := by
    dsimp only [P]
    rw [rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π * x), ← sqrt_eq_rpow,
      mul_mul_mul_comm, mul_inv_cancel₀ (sqrt_pos.mpr (by positivity)).ne',
      ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hscale (C : ℝ) : P * (C * x ^ (-(5 : ℝ) / 2) * exp x) = C * sqrt (2 * π) / x ^ 2 := by
    dsimp only [P]
    have hpow : sqrt (2 * π * x) * x ^ (-(5 : ℝ) / 2) = sqrt (2 * π) / x ^ 2 := by
      rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_eq_rpow x, mul_assoc, ← rpow_add hx,
        show (1 / 2 : ℝ) + -(5 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
        rpow_neg hx.le, rpow_natCast, ← div_eq_mul_inv]
    calc sqrt (2 * π * x) * exp (-x) * (C * x ^ (-(5 : ℝ) / 2) * exp x)
        = C * (sqrt (2 * π * x) * x ^ (-(5 : ℝ) / 2)) * (exp (-x) * exp x) := by ring
      _ = C * sqrt (2 * π) / x ^ 2 := by
          rw [hpow, ← exp_add, neg_add_cancel, exp_zero, mul_one]; ring
  have hεa : |a - (1 - (4 * ν ^ 2 - 1) / (8 * x))| ≤ C₁ * sqrt (2 * π) / x ^ 2 := by
    have hrew : a - (1 - (4 * ν ^ 2 - 1) / (8 * x)) =
        P * (besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x *
          (1 - (4 * ν ^ 2 - 1) / (8 * x))) := by
      dsimp only [a]; rw [mul_sub, ← mul_assoc, hlead, one_mul]
    rw [hrew, abs_mul, abs_of_pos hP_pos]
    exact (mul_le_mul_of_nonneg_left (hbd₁ x hx1) hP_pos.le).trans_eq (hscale C₁)
  have hεb : |b - (1 - (4 * (ν + 1) ^ 2 - 1) / (8 * x))| ≤ C₂ * sqrt (2 * π) / x ^ 2 := by
    have hrew : b - (1 - (4 * (ν + 1) ^ 2 - 1) / (8 * x)) =
        P * (besselI (ν + 1) x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x *
          (1 - (4 * (ν + 1) ^ 2 - 1) / (8 * x))) := by
      dsimp only [b]; rw [mul_sub, ← mul_assoc, hlead, one_mul]
    rw [hrew, abs_mul, abs_of_pos hP_pos]
    exact (mul_le_mul_of_nonneg_left (hbd₂ x hx1) hP_pos.le).trans_eq (hscale C₂)
  have hratio : besselI ν x / besselI (ν + 1) x - (1 + (2 * ν + 1) / (2 * x)) =
      (a - (1 + (2 * ν + 1) / (2 * x)) * b) / b := by
    dsimp only [a, b]
    field_simp [hP_pos.ne', hI_pos.ne', hx.ne']
  have hnum : |a - (1 + (2 * ν + 1) / (2 * x)) * b| ≤ K / x ^ 2 := by
    have hrew : a - (1 + (2 * ν + 1) / (2 * x)) * b =
        (2 * ν + 1) * (4 * (ν + 1) ^ 2 - 1) / (16 * x ^ 2) +
          (a - (1 - (4 * ν ^ 2 - 1) / (8 * x))) -
          (1 + (2 * ν + 1) / (2 * x)) * (b - (1 - (4 * (ν + 1) ^ 2 - 1) / (8 * x))) := by
      field_simp [hx.ne']; ring
    have h12 : |1 + (2 * ν + 1) / (2 * x)| ≤ 1 + |2 * ν + 1| / 2 := by
      calc |1 + (2 * ν + 1) / (2 * x)|
          ≤ |1| + |(2 * ν + 1) / (2 * x)| := abs_add_le _ _
        _ = 1 + |2 * ν + 1| / (2 * x) := by
            rw [abs_one, abs_div, abs_of_pos (by positivity : 0 < 2 * x)]
        _ ≤ 1 + |2 * ν + 1| / 2 := by
            gcongr; linarith
    rw [hrew]
    calc |(2 * ν + 1) * (4 * (ν + 1) ^ 2 - 1) / (16 * x ^ 2) +
            (a - (1 - (4 * ν ^ 2 - 1) / (8 * x))) -
            (1 + (2 * ν + 1) / (2 * x)) * (b - (1 - (4 * (ν + 1) ^ 2 - 1) / (8 * x)))|
        ≤ |(2 * ν + 1) * (4 * (ν + 1) ^ 2 - 1) / (16 * x ^ 2) +
              (a - (1 - (4 * ν ^ 2 - 1) / (8 * x)))| +
            |(1 + (2 * ν + 1) / (2 * x)) *
              (b - (1 - (4 * (ν + 1) ^ 2 - 1) / (8 * x)))| := abs_sub _ _
      _ ≤ |(2 * ν + 1) * (4 * (ν + 1) ^ 2 - 1) / (16 * x ^ 2)| +
            |a - (1 - (4 * ν ^ 2 - 1) / (8 * x))| +
            |1 + (2 * ν + 1) / (2 * x)| *
              |b - (1 - (4 * (ν + 1) ^ 2 - 1) / (8 * x))| := by
          rw [abs_mul]; gcongr; exact abs_add_le _ _
      _ ≤ |2 * ν + 1| * |4 * (ν + 1) ^ 2 - 1| / (16 * x ^ 2) +
            C₁ * sqrt (2 * π) / x ^ 2 +
            (1 + |2 * ν + 1| / 2) * (C₂ * sqrt (2 * π) / x ^ 2) := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 16 * x ^ 2)]
          gcongr
      _ = K / x ^ 2 := by dsimp [K]; ring
  rw [hratio, abs_div, abs_of_pos hb_pos]
  calc |a - (1 + (2 * ν + 1) / (2 * x)) * b| / b
      ≤ (K / x ^ 2) / m := div_le_div₀ (by positivity) hnum hm hb_ge
    _ = (K / m) / x ^ 2 := by ring

/-- **Two-term large-argument expansion of `I_ν(x) / I_{ν + 1}(x)`**: for every real order
`ν : ℝ`, there exist `R ≥ 1` and `C > 0` such that for all `x ≥ R`, `0 < I_{ν + 1}(x)` and
`|I_ν(x) / I_{ν + 1}(x) - (1 + (2 * ν + 1) / (2 * x))| ≤ C / x ^ 2`. -/
theorem exists_abs_besselI_div_sub_le (ν : ℝ) :
    ∃ R ≥ (1 : ℝ), ∃ C > 0, ∀ x : ℝ, R ≤ x →
      0 < besselI (ν + 1) x ∧
        |besselI ν x / besselI (ν + 1) x - (1 + (2 * ν + 1) / (2 * x))| ≤ C / x ^ 2 := by
  have hev : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) < sqrt (2 * π * x) * exp (-x) * besselI (ν + 1) x :=
    (tendsto_sqrt_mul_exp_neg_mul_besselI (ν + 1)).eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let R : ℝ := max 1 R₀
  have hR : 1 ≤ R := le_max_left 1 R₀
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselI_div_sub_le_of_lower ν hR (by norm_num : (0 : ℝ) < 1 / 2)
    fun x hxR ↦ (hR₀ x ((le_max_right 1 R₀).trans hxR)).le
  exact ⟨R, hR, C, hC, hbd⟩

/-- **Global `1 ≤ x` two-term expansion of `I_ν(x) / I_{ν + 1}(x)` for `-2 < ν`**:
for every `-2 < ν`, there exists `C > 0` such that for all `1 ≤ x`,
`|I_ν(x) / I_{ν + 1}(x) - (1 + (2 * ν + 1) / (2 * x))| ≤ C / x ^ 2`. -/
theorem exists_abs_besselI_div_sub_le_of_neg_two_lt {ν : ℝ} (hν : -2 < ν) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselI ν x / besselI (ν + 1) x - (1 + (2 * ν + 1) / (2 * x))| ≤ C / x ^ 2 := by
  have hev : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) < sqrt (2 * π * x) * exp (-x) * besselI (ν + 1) x :=
    (tendsto_sqrt_mul_exp_neg_mul_besselI (ν + 1)).eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  let R : ℝ := max 1 R₀
  have hR : 1 ≤ R := le_max_left 1 R₀
  let g : ℝ → ℝ := fun x ↦ sqrt (2 * π * x) * exp (-x) * besselI (ν + 1) x
  have hg_cont : ContinuousOn g (Icc 1 R) := by
    refine (((continuous_sqrt.comp (continuous_const.mul continuous_id)).mul
      (continuous_exp.comp continuous_neg)).continuousOn).mul fun x hx ↦ ?_
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    exact ((continuousAt_besselI (Or.inl hxpos.ne')).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hne : (Icc (1 : ℝ) R).Nonempty := ⟨1, left_mem_Icc.mpr hR⟩
  obtain ⟨xmin, hxmin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  have hxmin_pos : 0 < xmin := lt_of_lt_of_le zero_lt_one hxmin.1
  have hgxmin : 0 < g xmin :=
    mul_pos (mul_pos (sqrt_pos.mpr (by positivity)) (exp_pos _))
      (besselI_pos (by linarith) hxmin_pos)
  let m : ℝ := min (1 / 2) (g xmin)
  have hm : 0 < m := lt_min (by norm_num) hgxmin
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselI_div_sub_le_of_lower ν le_rfl hm fun x hx1 ↦ by
    by_cases hxR : R ≤ x
    · exact (min_le_left _ _).trans (hR₀ x ((le_max_right 1 R₀).trans hxR)).le
    · push Not at hxR
      exact (min_le_right _ _).trans (hmin ⟨hx1, hxR.le⟩)
  exact ⟨C, hC, fun x hx1 ↦ (hbd x hx1).2⟩

private lemma exists_abs_besselK_div_sub_le (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |besselK (ν + 1) x / besselK ν x - (1 + (2 * ν + 1) / (2 * x))| ≤ C / x ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_deriv_div_besselK_add_one_add_inv_two_mul_le ν
  refine ⟨C, hC, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hK : besselK ν x ≠ 0 := (besselK_pos ν hx).ne'
  have hd := deriv_besselK ν hx
  have hrew : besselK (ν + 1) x / besselK ν x - (1 + (2 * ν + 1) / (2 * x)) =
      -(deriv (besselK ν) x / besselK ν x + 1 + 1 / (2 * x)) := by
    rw [hd]
    field_simp [hK, hx.ne']
    ring
  rw [hrew, abs_neg]
  exact hbd x hx1

private lemma abs_bessel_ratio_prod_sub_le_of_bounds {ν x C₁ C₂ : ℝ} (hx1 : 1 ≤ x)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : |besselI ν x / besselI (ν + 1) x - (1 + (2 * ν + 1) / (2 * x))| ≤ C₁ / x ^ 2)
    (h₂ : |besselK (ν + 1) x / besselK ν x - (1 + (2 * ν + 1) / (2 * x))| ≤ C₂ / x ^ 2) :
    |(besselI ν x / besselI (ν + 1) x) * (besselK (ν + 1) x / besselK ν x) -
        (1 + (2 * ν + 1) / x)| ≤
      (C₁ * (1 + |2 * ν + 1| / 2 + C₂) + (1 + |2 * ν + 1| / 2) * C₂ +
        (2 * ν + 1) ^ 2 / 4) / x ^ 2 := by
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  set P₁ : ℝ := besselI ν x / besselI (ν + 1) x
  set P₂ : ℝ := besselK (ν + 1) x / besselK ν x
  set L : ℝ := 1 + (2 * ν + 1) / (2 * x)
  have hL_bd : |L| ≤ 1 + |2 * ν + 1| / 2 := by
    dsimp only [L]
    calc |1 + (2 * ν + 1) / (2 * x)|
        ≤ |1| + |(2 * ν + 1) / (2 * x)| := abs_add_le _ _
      _ = 1 + |2 * ν + 1| / (2 * x) := by
          rw [abs_one, abs_div, abs_of_pos (by positivity : 0 < 2 * x)]
      _ ≤ 1 + |2 * ν + 1| / 2 := by
          gcongr; linarith
  have hC₂_x : C₂ / x ^ 2 ≤ C₂ := by
    have hxsq : 1 ≤ x ^ 2 := one_le_pow₀ hx1
    exact div_le_self hC₂ hxsq
  have hP₂_bd : |P₂| ≤ 1 + |2 * ν + 1| / 2 + C₂ := by
    calc |P₂|
        = |(P₂ - L) + L| := by ring_nf
      _ ≤ |P₂ - L| + |L| := abs_add_le _ _
      _ ≤ C₂ / x ^ 2 + (1 + |2 * ν + 1| / 2) := add_le_add h₂ hL_bd
      _ ≤ C₂ + (1 + |2 * ν + 1| / 2) := by linarith
      _ = 1 + |2 * ν + 1| / 2 + C₂ := by ring
  have hrew : P₁ * P₂ - (1 + (2 * ν + 1) / x) =
      (P₁ - L) * P₂ + L * (P₂ - L) + (2 * ν + 1) ^ 2 / (4 * x ^ 2) := by
    dsimp only [L]; field_simp [hx.ne']; ring
  rw [hrew]
  calc |(P₁ - L) * P₂ + L * (P₂ - L) + (2 * ν + 1) ^ 2 / (4 * x ^ 2)|
      ≤ |(P₁ - L) * P₂ + L * (P₂ - L)| + |(2 * ν + 1) ^ 2 / (4 * x ^ 2)| := abs_add_le _ _
    _ ≤ |P₁ - L| * |P₂| + |L| * |P₂ - L| + (2 * ν + 1) ^ 2 / (4 * x ^ 2) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ (2 * ν + 1) ^ 2 / (4 * x ^ 2))]
        gcongr
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ (C₁ / x ^ 2) * (1 + |2 * ν + 1| / 2 + C₂) + (1 + |2 * ν + 1| / 2) * (C₂ / x ^ 2) +
          (2 * ν + 1) ^ 2 / (4 * x ^ 2) := by
        gcongr
    _ = (C₁ * (1 + |2 * ν + 1| / 2 + C₂) + (1 + |2 * ν + 1| / 2) * C₂ +
          (2 * ν + 1) ^ 2 / 4) / x ^ 2 := by ring

/-- **Two-term large-argument expansion of the combined modified Bessel ratio**:
for every real order `ν : ℝ`, there exist `R ≥ 1` and `C > 0` such that for all `x ≥ R`,
`0 < I_{ν + 1}(x)` and
`|(I_ν(x) / I_{ν + 1}(x)) * (K_{ν + 1}(x) / K_ν(x)) - (1 + (2 * ν + 1) / x)| ≤ C / x ^ 2`. -/
theorem exists_abs_bessel_ratio_prod_sub_le (ν : ℝ) :
    ∃ R ≥ (1 : ℝ), ∃ C > 0, ∀ x : ℝ, R ≤ x →
      0 < besselI (ν + 1) x ∧
        |(besselI ν x / besselI (ν + 1) x) * (besselK (ν + 1) x / besselK ν x) -
          (1 + (2 * ν + 1) / x)| ≤ C / x ^ 2 := by
  obtain ⟨R, hR, C₁, hC₁, hbd₁⟩ := exists_abs_besselI_div_sub_le ν
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_besselK_div_sub_le ν
  refine ⟨R, hR, C₁ * (1 + |2 * ν + 1| / 2 + C₂) + (1 + |2 * ν + 1| / 2) * C₂ +
    (2 * ν + 1) ^ 2 / 4, by positivity, fun x hxR ↦ ?_⟩
  obtain ⟨hpos, h₁⟩ := hbd₁ x hxR
  exact ⟨hpos, abs_bessel_ratio_prod_sub_le_of_bounds (hR.trans hxR) hC₁.le hC₂.le h₁
    (hbd₂ x (hR.trans hxR))⟩

/-- **Global `1 ≤ x` two-term expansion of the combined modified Bessel ratio for `-2 < ν`**:
for every `-2 < ν`, there exists `C > 0` such that for all `1 ≤ x`,
`|(I_ν(x) / I_{ν + 1}(x)) * (K_{ν + 1}(x) / K_ν(x)) - (1 + (2 * ν + 1) / x)| ≤ C / x ^ 2`. -/
theorem exists_abs_bessel_ratio_prod_sub_le_of_neg_two_lt {ν : ℝ} (hν : -2 < ν) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |(besselI ν x / besselI (ν + 1) x) * (besselK (ν + 1) x / besselK ν x) -
        (1 + (2 * ν + 1) / x)| ≤ C / x ^ 2 := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_besselI_div_sub_le_of_neg_two_lt hν
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_besselK_div_sub_le ν
  refine ⟨C₁ * (1 + |2 * ν + 1| / 2 + C₂) + (1 + |2 * ν + 1| / 2) * C₂ +
    (2 * ν + 1) ^ 2 / 4, by positivity, fun x hx1 ↦ ?_⟩
  exact abs_bessel_ratio_prod_sub_le_of_bounds hx1 hC₁.le hC₂.le (hbd₁ x hx1) (hbd₂ x hx1)

/-- **Second-order asymptotic limit of the combined modified Bessel ratio**: for every real order
`ν : ℝ`,
`x * ((I_ν(x) / I_{ν + 1}(x)) * (K_{ν + 1}(x) / K_ν(x)) - 1) → 2 * ν + 1` as `x → ∞`. -/
theorem tendsto_mul_bessel_ratio_prod_sub_one (ν : ℝ) :
    Tendsto (fun x : ℝ ↦
        x * ((besselI ν x / besselI (ν + 1) x) * (besselK (ν + 1) x / besselK ν x) - 1))
      atTop (𝓝 (2 * ν + 1)) := by
  obtain ⟨R, hR, C, hC, hbd⟩ := exists_abs_bessel_ratio_prod_sub_le ν
  have hlim : Tendsto (fun x : ℝ ↦ C * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop R] with x hxR
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one (hR.trans hxR)
  have hrew : x * ((besselI ν x / besselI (ν + 1) x) *
        (besselK (ν + 1) x / besselK ν x) - 1) - (2 * ν + 1) =
      x * ((besselI ν x / besselI (ν + 1) x) * (besselK (ν + 1) x / besselK ν x) -
        (1 + (2 * ν + 1) / x)) := by
    field_simp [hx.ne']; ring
  rw [norm_eq_abs, hrew, abs_mul, abs_of_pos hx]
  calc x * |(besselI ν x / besselI (ν + 1) x) * (besselK (ν + 1) x / besselK ν x) -
          (1 + (2 * ν + 1) / x)|
      ≤ x * (C / x ^ 2) := mul_le_mul_of_nonneg_left (hbd x hxR).2 hx.le
    _ = C * x⁻¹ := by field_simp [hx.ne']

/-! ### Half-integer exact identity, exponent sharpness, and zero-crossing witnesses -/

/-- Exact asymptotic normalization witness at `ν = 3 / 2`:
`√(2 * π * x) * exp (-x) * I_{3/2}(x) = 1 - 1 / x + (1 + 1 / x) * exp (-2 * x)` for `0 < x`. -/
theorem sqrt_mul_exp_neg_mul_besselI_three_halves {x : ℝ} (hx : 0 < x) :
    sqrt (2 * π * x) * exp (-x) * besselI (3 / 2) x =
      1 - 1 / x + (1 + 1 / x) * exp (-2 * x) := by
  have hrec := besselI_sub_besselI (1 / 2 : ℝ) hx.ne'
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring] at hrec
  have hI : besselI (3 / 2) x = besselI (-1 / 2) x - (1 / x) * besselI (1 / 2) x := by
    linarith
  rw [hI, mul_sub, show sqrt (2 * π * x) * exp (-x) * ((1 / x) * besselI (1 / 2) x) =
      (1 / x) * (sqrt (2 * π * x) * exp (-x) * besselI (1 / 2) x) by ring,
    sqrt_mul_exp_neg_mul_besselI_neg_one_half hx,
    sqrt_mul_exp_neg_mul_besselI_one_half hx]
  ring

/-- Sharpness of the `-3 / 2` leading-order remainder exponent in `Real.besselI`: whenever
`|ν| ≠ 1 / 2`, no constant `C : ℝ` satisfies
`|I_ν(x) - (2 * π * x) ^ (-1 / 2) * exp x| ≤ C * x ^ (-5 / 2) * exp x` for all `x ≥ 1`. -/
theorem not_exists_abs_besselI_sub_leading_le_five_halves {ν : ℝ} (hν : |ν| ≠ 1 / 2) :
    ¬ ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| ≤
        C * x ^ (-(5 : ℝ) / 2) * exp x := by
  rintro ⟨C, hbd⟩
  have hlim_lhs : Tendsto (fun x : ℝ ↦ |x * (sqrt (2 * π * x) * exp (-x) * besselI ν x - 1)|)
      atTop (𝓝 |-(4 * ν ^ 2 - 1) / 8|) :=
    (tendsto_mul_sqrt_mul_exp_neg_mul_besselI_sub_one ν).abs
  have hlim_rhs : Tendsto (fun x : ℝ ↦ C * sqrt (2 * π) * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (C * sqrt (2 * π))
  have hle_ev : ∀ᶠ x : ℝ in atTop,
      |x * (sqrt (2 * π * x) * exp (-x) * besselI ν x - 1)| ≤ C * sqrt (2 * π) * x⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlead : sqrt (2 * π * x) * exp (-x) * ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) = 1 := by
      rw [rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π * x), ← sqrt_eq_rpow,
        mul_mul_mul_comm, mul_inv_cancel₀ (sqrt_pos.mpr (by positivity)).ne',
        ← exp_add, neg_add_cancel, exp_zero, mul_one]
    have hpow : sqrt (2 * π * x) * x ^ (-(5 : ℝ) / 2) = sqrt (2 * π) / x ^ 2 := by
      rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_eq_rpow x, mul_assoc, ← rpow_add hx,
        show (1 / 2 : ℝ) + -(5 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
        rpow_neg hx.le, rpow_natCast, ← div_eq_mul_inv]
    have hrew : x * (sqrt (2 * π * x) * exp (-x) * besselI ν x - 1) =
        x * (sqrt (2 * π * x) * exp (-x)) *
          (besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) := by
      linear_combination x * hlead
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    calc x * (sqrt (2 * π * x) * exp (-x)) *
          |besselI ν x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x|
        ≤ x * (sqrt (2 * π * x) * exp (-x)) * (C * x ^ (-(5 : ℝ) / 2) * exp x) :=
          mul_le_mul_of_nonneg_left (hbd x hx1) (by positivity)
      _ = C * x * (sqrt (2 * π * x) * x ^ (-(5 : ℝ) / 2)) * (exp (-x) * exp x) := by ring
      _ = C * sqrt (2 * π) * x⁻¹ := by
          rw [hpow, ← exp_add, neg_add_cancel, exp_zero, mul_one]
          field_simp [hx.ne']
  have hle : |-(4 * ν ^ 2 - 1) / 8| ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_ev
  have hzero : -(4 * ν ^ 2 - 1) / 8 = 0 := abs_nonpos_iff.mp hle
  have hsq : |ν| ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
  exact hν ((sq_eq_sq₀ (abs_nonneg ν) (by norm_num)).mp hsq)

/-- Domain-threshold witness for `I_ν(x) / I_{ν + 1}(x)`: at order `-3 / 2`, `I_{-3/2}(1) < 0`
while `I_{-3/2}(x) > 0` for sufficiently large `x`, so `I_{-3/2}` has a root `x₀ > 1`. -/
theorem exists_besselI_neg_three_halves_eq_zero :
    ∃ x₀ : ℝ, 1 < x₀ ∧ besselI (-3 / 2) x₀ = 0 := by
  have hev : ∀ᶠ x : ℝ in atTop,
      (1 / 2 : ℝ) < sqrt (2 * π * x) * exp (-x) * besselI (-3 / 2) x :=
    (tendsto_sqrt_mul_exp_neg_mul_besselI (-3 / 2)).eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨x₁, hx₁⟩ := (hev.and (eventually_gt_atTop (1 : ℝ))).exists
  have hx₁_gt : 1 < x₁ := hx₁.2
  have hx₁_pos : 0 < besselI (-3 / 2) x₁ := by
    have h1 : (0 : ℝ) < sqrt (2 * π * x₁) * exp (-x₁) * besselI (-3 / 2) x₁ := by
      linarith [hx₁.1]
    exact pos_of_mul_pos_right h1 (by positivity)
  have hcont : ContinuousOn (besselI (-3 / 2)) (Icc 1 x₁) := fun x hx ↦
    ((continuousAt_besselI (Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne')).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (besselI (-3 / 2) 1) (besselI (-3 / 2) x₁) :=
    ⟨besselI_neg_three_halves_one_neg.le, hx₁_pos.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hx₁_gt.le hcont h0_mem
  have hx₀_ne : x₀ ≠ 1 := fun h ↦ by
    rw [h] at hx₀_eq
    linarith [besselI_neg_three_halves_one_neg]
  exact ⟨x₀, lt_of_le_of_ne hx₀_mem.1 hx₀_ne.symm, hx₀_eq⟩

end Real

end
