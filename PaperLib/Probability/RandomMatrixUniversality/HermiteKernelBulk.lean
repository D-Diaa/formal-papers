module

public import PaperLib.Probability.RandomMatrixUniversality.HermiteBulkLimit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Bulk Hermite Kernel Asymptotics

Under standard Lean axioms, derivation of uniform bulk diagonal and off-diagonal asymptotics for
the finite-`N`
Hermite correlation kernel `hermiteKernel N x y` from the `O(N^{-5/4})` Plancherel--Rotach
asymptotic in `HermiteBulkLimit`.

## Main declarations

* `ProbabilityTheory.hermiteKernel_neg`: exact evenness `K_N(-x, -y) = K_N(x, y)`.
* `ProbabilityTheory.exists_abs_hermiteKernel_diag_angle_sub_le`: uniform `O(N^{-1/2})` bulk
  diagonal convergence in angular coordinates `x = √(2 N) cos θ`.
* `ProbabilityTheory.exists_abs_hermiteKernel_diag_sub_semicircle_le`: uniform `O(N^{-1/2})` bulk
  diagonal convergence `|K_N(x, x) - √(2 N) ρ_sc(x / √(N / 2))| ≤ C / √N` on
  `|x / √(2 N)| ≤ 1 - δ`.
* `ProbabilityTheory.exists_abs_hermiteKernel_offDiag_sub_sin_le`: uniform bulk off-diagonal
  Plancherel--Rotach kernel asymptotic
  `|K_N(x₁, x₂) - sin(Φ_N(θ₁) - Φ_N(θ₂)) / (π (x₁ - x₂))| ≤ C (1 / (N |x₁ - x₂|) + 1 / √N)`.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Exact symmetry and trigonometric / phase helpers -/

/-- The finite-`N` Hermite kernel is invariant under simultaneous reflection `(x, y) ↦ (-x, -y)`. -/
theorem hermiteKernel_neg (N : ℕ) (x y : ℝ) :
    hermiteKernel N (-x) (-y) = hermiteKernel N x y := by
  simp only [hermiteKernel_def, TauCeti.hermiteFunction_neg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ j * TauCeti.hermiteFunction j x * ((-1 : ℝ) ^ j * TauCeti.hermiteFunction j y)
      = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
          (TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j y) := by ring
    _ = TauCeti.hermiteFunction j x * TauCeti.hermiteFunction j y := by rw [hsq, one_mul]

private lemma sin_ge_of_mem_Icc {δ θ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hθ : θ ∈ Icc δ (Real.pi - δ)) : Real.sin δ ≤ Real.sin θ := by
  rcases le_total θ (Real.pi / 2) with hhalf | hhalf
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hθ.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hθ.2])
      (by linarith [hθ.2])

private lemma trig_diag_identity (Φ θ : ℝ) :
    Real.cos (Φ + θ) ^ 2 - Real.cos Φ * Real.cos (Φ + 2 * θ) = Real.sin θ ^ 2 := by
  have h1 : Real.cos (Φ + 2 * θ) =
      Real.cos (Φ + θ) * Real.cos θ - Real.sin (Φ + θ) * Real.sin θ := by
    rw [show Φ + 2 * θ = (Φ + θ) + θ by ring, Real.cos_add]
  have h2 : Real.cos Φ =
      Real.cos (Φ + θ) * Real.cos θ + Real.sin (Φ + θ) * Real.sin θ := by
    nth_rw 1 [show Φ = (Φ + θ) - θ by ring]
    exact Real.cos_sub (Φ + θ) θ
  rw [h1, h2]
  have hcs1 := Real.cos_sq_add_sin_sq (Φ + θ)
  have hcs2 := Real.cos_sq_add_sin_sq θ
  linear_combination -(Real.cos (Φ + θ) ^ 2) * hcs2 + (Real.sin θ ^ 2) * hcs1

private lemma trig_offdiag_identity (Φ₁ Φ₂ θ₁ θ₂ : ℝ) :
    Real.cos Φ₁ * Real.cos (Φ₂ + θ₂) - Real.cos (Φ₁ + θ₁) * Real.cos Φ₂ =
      Real.sin (Φ₁ - Φ₂) * Real.sin ((θ₁ + θ₂) / 2) * Real.cos ((θ₁ - θ₂) / 2) +
        Real.cos (Φ₁ - Φ₂) * Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2) +
        Real.sin (Φ₁ + Φ₂ + (θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2) := by
  set A := Φ₁ - Φ₂
  set B := Φ₁ + Φ₂
  set p := (θ₁ + θ₂) / 2
  set q := (θ₁ - θ₂) / 2
  have h1 : Real.cos Φ₁ * Real.cos (Φ₂ + θ₂) =
      (Real.cos (A + q - p) + Real.cos (B + p - q)) / 2 := by
    rw [show A + q - p = Φ₁ - (Φ₂ + θ₂) by simp only [A, p, q]; ring,
      show B + p - q = Φ₁ + (Φ₂ + θ₂) by simp only [B, p, q]; ring,
      Real.cos_sub Φ₁ (Φ₂ + θ₂), Real.cos_add Φ₁ (Φ₂ + θ₂)]
    ring
  have h2 : Real.cos (Φ₁ + θ₁) * Real.cos Φ₂ =
      (Real.cos (A + q + p) + Real.cos (B + p + q)) / 2 := by
    rw [show A + q + p = (Φ₁ + θ₁) - Φ₂ by simp only [A, p, q]; ring,
      show B + p + q = (Φ₁ + θ₁) + Φ₂ by simp only [B, p, q]; ring,
      Real.cos_sub (Φ₁ + θ₁) Φ₂, Real.cos_add (Φ₁ + θ₁) Φ₂]
    ring
  rw [h1, h2, Real.cos_sub (A + q) p, Real.cos_add (A + q) p, Real.sin_add A q,
    Real.cos_sub (B + p) q, Real.cos_add (B + p) q]
  ring

/-- Derivative of `hermiteBulkPhase N`: `Φ_N'(θ) = -(2 N sin² θ + 1 / 2)`. -/
theorem hasDerivAt_hermiteBulkPhase (N : ℕ) (θ : ℝ) :
    HasDerivAt (hermiteBulkPhase N) (-(2 * (N : ℝ) * Real.sin θ ^ 2 + 1 / 2)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ((N : ℝ) / 2) * Real.sin (2 * t))
      (((N : ℝ) / 2) * (Real.cos (2 * θ) * 2)) θ := by
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
      simpa using (hasDerivAt_id' θ).const_mul (2 : ℝ)
    exact ((Real.hasDerivAt_sin (2 * θ)).comp θ h2t).const_mul ((N : ℝ) / 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ ((N : ℝ) + 1 / 2) * t) ((N : ℝ) + 1 / 2) θ := by
    simpa using (hasDerivAt_id' θ).const_mul ((N : ℝ) + 1 / 2)
  have hfull := (h1.sub h2).add_const (Real.pi / 4)
  have heq : hermiteBulkPhase N = fun t : ℝ ↦
      ((N : ℝ) / 2) * Real.sin (2 * t) - ((N : ℝ) + 1 / 2) * t + Real.pi / 4 :=
    funext fun t ↦ hermiteBulkPhase_def N t
  rw [heq]
  convert hfull using 1
  rw [Real.cos_two_mul']
  linear_combination -(N : ℝ) * Real.cos_sq_add_sin_sq θ

private lemma plRotach_amp_le {δ θ : ℝ} {N : ℕ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hN : 1 ≤ N) (hθ : θ ∈ Icc δ (Real.pi - δ)) :
    Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) * (Real.sin θ) ^ (-(1 : ℝ) / 2) ≤
      (Real.sqrt (2 / Real.pi) * (Real.sin δ) ^ (-(1 : ℝ) / 2)) / (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hsin_ge : Real.sin δ ≤ Real.sin θ := sin_ge_of_mem_Icc hδ0 hδpi hθ
  have hsin_p : 0 < Real.sin θ := lt_of_lt_of_le hsinδ hsin_ge
  have h2m : (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [Real.mul_rpow two_pos.le hNpos.le]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hNpos.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  have hsinm : (Real.sin θ) ^ (-(1 : ℝ) / 2) ≤ (Real.sin δ) ^ (-(1 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hsin_p.le, Real.rpow_neg hsinδ.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hsinδ.le hsin_ge (by norm_num))
  have hNinv : (N : ℝ) ^ (-(1 : ℝ) / 4) = 1 / (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [neg_div, Real.rpow_neg hNpos.le, ← one_div]
  have hstep1 : Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) ≤
      Real.sqrt (2 / Real.pi) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
    mul_le_mul_of_nonneg_left h2m (Real.sqrt_nonneg _)
  calc _ ≤ (Real.sqrt (2 / Real.pi) * (N : ℝ) ^ (-(1 : ℝ) / 4)) * (Real.sin δ) ^ (-(1 : ℝ) / 2) :=
        mul_le_mul hstep1 hsinm (Real.rpow_nonneg hsin_p.le _) (by positivity)
    _ = (Real.sqrt (2 / Real.pi) * (Real.sin δ) ^ (-(1 : ℝ) / 2)) / (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [hNinv]; ring

private lemma plRotach_prod_err {N : ℕ} (hN : 1 ≤ N) {A₀ Cmax u v eu ev : ℝ}
    (hA₀ : 0 ≤ A₀) (hC : 0 ≤ Cmax)
    (hu : |u| ≤ A₀ / (N : ℝ) ^ ((1 : ℝ) / 4)) (hv : |v| ≤ A₀ / (N : ℝ) ^ ((1 : ℝ) / 4))
    (heu : |eu| ≤ Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) (hev : |ev| ≤ Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) :
    |(u + eu) * (v + ev) - u * v| ≤ (2 * A₀ * Cmax + Cmax ^ 2) / (N : ℝ) ^ ((3 : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow1 : 1 / (N : ℝ) ^ ((1 : ℝ) / 4) * (1 / (N : ℝ) ^ ((5 : ℝ) / 4)) =
      1 / (N : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [one_div_mul_one_div, ← Real.rpow_add hNpos]; congr 2; norm_num
  have hpow2 : (1 / (N : ℝ) ^ ((5 : ℝ) / 4)) ^ 2 ≤ 1 / (N : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [div_pow, one_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    have hexp : (5 : ℝ) / 4 * (2 : ℕ) = (5 : ℝ) / 2 := by norm_num
    rw [hexp]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num))
  rw [show (u + eu) * (v + ev) - u * v = u * ev + v * eu + eu * ev by ring]
  have htri : |u * ev + v * eu + eu * ev| ≤ |u| * |ev| + |v| * |eu| + |eu| * |ev| := by
    have h1 := abs_add_le (u * ev + v * eu) (eu * ev)
    have h2 := abs_add_le (u * ev) (v * eu)
    rw [abs_mul] at h1
    rw [abs_mul, abs_mul] at h2
    linarith
  have hm1 : |u| * |ev| ≤ (A₀ / (N : ℝ) ^ ((1 : ℝ) / 4)) * (Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) :=
    mul_le_mul hu hev (abs_nonneg _) (by positivity)
  have hm2 : |v| * |eu| ≤ (A₀ / (N : ℝ) ^ ((1 : ℝ) / 4)) * (Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) :=
    mul_le_mul hv heu (abs_nonneg _) (by positivity)
  have hm3 : |eu| * |ev| ≤ (Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) * (Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) :=
    mul_le_mul heu hev (abs_nonneg _) (by positivity)
  calc _ ≤ (A₀ / (N : ℝ) ^ ((1 : ℝ) / 4)) * (Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) +
          (A₀ / (N : ℝ) ^ ((1 : ℝ) / 4)) * (Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) +
          (Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) * (Cmax / (N : ℝ) ^ ((5 : ℝ) / 4)) := by linarith
    _ = 2 * A₀ * Cmax * (1 / (N : ℝ) ^ ((1 : ℝ) / 4) * (1 / (N : ℝ) ^ ((5 : ℝ) / 4))) +
          Cmax ^ 2 * (1 / (N : ℝ) ^ ((5 : ℝ) / 4)) ^ 2 := by ring
    _ ≤ 2 * A₀ * Cmax * (1 / (N : ℝ) ^ ((3 : ℝ) / 2)) +
          Cmax ^ 2 * (1 / (N : ℝ) ^ ((3 : ℝ) / 2)) := by
        rw [hpow1]; exact add_le_add_right (mul_le_mul_of_nonneg_left hpow2 (sq_nonneg Cmax)) _
    _ = (2 * A₀ * Cmax + Cmax ^ 2) / (N : ℝ) ^ ((3 : ℝ) / 2) := by ring

private lemma plRotach_base_sq {N : ℕ} (hN : 1 ≤ N) :
    (Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4)) ^ 2 =
      Real.sqrt (2 / (N : ℝ)) / Real.pi := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity),
    ← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul (by positivity)]
  have hexp : -(1 : ℝ) / 4 * (2 : ℕ) = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul two_pos.le,
    Real.sqrt_div two_pos.le]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  calc 2 / Real.pi * (Real.sqrt 2 * Real.sqrt (N : ℝ))⁻¹
      = (Real.sqrt 2 * Real.sqrt 2) / (Real.pi * Real.sqrt 2 * Real.sqrt (N : ℝ)) := by
        rw [hs2]; ring
    _ = Real.sqrt 2 / Real.sqrt (N : ℝ) / Real.pi := by
        field_simp [Real.pi_ne_zero, hs2_ne, hsN_ne]

private lemma plRotach_sq_prefactor {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    (Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
      (Real.sin θ) ^ (-(1 : ℝ) / 2)) ^ 2 =
      Real.sqrt (2 / (N : ℝ)) / (Real.pi * Real.sin θ) := by
  rw [mul_pow, plRotach_base_sq hN, ← Real.rpow_natCast ((Real.sin θ) ^ _),
    ← Real.rpow_mul hsin.le]
  have hexp : -(1 : ℝ) / 2 * (2 : ℕ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]; ring

private lemma hermiteKernel_diag_semicircle_eq {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (hsin : 0 ≤ Real.sin θ) :
    Real.sqrt (2 * (N : ℝ)) *
        stdSemicircleDensity (Real.sqrt (2 * (N : ℝ)) * Real.cos θ /
          Real.sqrt ((N : ℝ) / 2)) =
      Real.sqrt (2 * (N : ℝ)) * Real.sin θ / Real.pi := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hratio : Real.sqrt (2 * (N : ℝ)) * Real.cos θ / Real.sqrt ((N : ℝ) / 2) =
      2 * Real.cos θ := by
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_div hNpos.le]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    calc Real.sqrt 2 * Real.sqrt (N : ℝ) * Real.cos θ / (Real.sqrt (N : ℝ) / Real.sqrt 2)
        = (Real.sqrt 2 * Real.sqrt 2) * Real.cos θ * (Real.sqrt (N : ℝ) / Real.sqrt (N : ℝ)) := by
          field_simp [hs2_ne, hsN_ne]
      _ = 2 * Real.cos θ := by rw [hs2, div_self hsN_ne, mul_one]
  rw [hratio, stdSemicircleDensity_def]
  have h4 : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
    linear_combination -4 * Real.cos_sq_add_sin_sq θ
  rw [h4, Real.sqrt_sq (by linarith)]
  field_simp [Real.pi_ne_zero]

/-! ### Uniform bulk diagonal convergence of `hermiteKernel` -/

/-- **Uniform bulk diagonal convergence (angle form)**: for `0 < δ < π / 2`, there exist `C > 0`
and `N₀ ≥ 5` such that for all `N ≥ N₀` and `θ ∈ [δ, π - δ]`,
`|hermiteKernel N (√(2 N) cos θ) (√(2 N) cos θ) - √(2 N) sin θ / π| ≤ C / √N`. -/
theorem exists_abs_hermiteKernel_diag_angle_sub_le {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    ∃ C > 0, ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ θ ∈ Icc δ (Real.pi - δ),
      |hermiteKernel N (Real.sqrt (2 * (N : ℝ)) * Real.cos θ)
          (Real.sqrt (2 * (N : ℝ)) * Real.cos θ) -
        Real.sqrt (2 * (N : ℝ)) * Real.sin θ / Real.pi| ≤ C / Real.sqrt (N : ℝ) := by
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  obtain ⟨C₀, hC₀, N₀, _, hPR₀⟩ := exists_abs_hermiteFunction_sub_plancherelRotach_le hδ0 hδpi 0
  obtain ⟨C₁, hC₁, N₁, _, hPR₁⟩ := exists_abs_hermiteFunction_sub_plancherelRotach_le hδ0 hδpi 1
  obtain ⟨C₂, hC₂, N₂, _, hPR₂⟩ := exists_abs_hermiteFunction_sub_plancherelRotach_le hδ0 hδpi 2
  set Cmax : ℝ := max C₀ (max C₁ C₂)
  set A₀ : ℝ := Real.sqrt (2 / Real.pi) * (Real.sin δ) ^ (-(1 : ℝ) / 2)
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hA₀_pos : 0 < A₀ := by positivity
  set C : ℝ := 4 * A₀ * Cmax + 2 * Cmax ^ 2 + Real.sqrt 2 / (Real.pi * Real.sin δ) + 1
  refine ⟨C, by positivity, max 5 (max N₀ (max N₁ N₂)), le_max_left _ _, fun N hN θ hθ ↦ ?_⟩
  have hN2 : 2 ≤ N := le_trans (by omega : 2 ≤ 5) ((le_max_left 5 _).trans hN)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsin_ge : Real.sin δ ≤ Real.sin θ := sin_ge_of_mem_Icc hδ0 hδpi hθ
  have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le hsinδ hsin_ge
  set x : ℝ := Real.sqrt (2 * (N : ℝ)) * Real.cos θ
  set amp : ℝ := Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
    (Real.sin θ) ^ (-(1 : ℝ) / 2)
  set Φ : ℝ := hermiteBulkPhase N θ
  set e₀ : ℝ := TauCeti.hermiteFunction N x - amp * Real.cos Φ
  set e₁ : ℝ := TauCeti.hermiteFunction (N - 1) x - amp * Real.cos (Φ + θ)
  set e₂ : ℝ := TauCeti.hermiteFunction (N - 2) x - amp * Real.cos (Φ + 2 * θ)
  have he₀ : |e₀| ≤ Cmax / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    have h := hPR₀ N (((le_max_left _ _).trans (le_max_right 5 _)).trans hN) θ hθ
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have he₁ : |e₁| ≤ Cmax / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    have h := hPR₁ N ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right 5 _)).trans hN) θ hθ
    simp only [Nat.cast_one, one_mul] at h
    exact h.trans (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  have he₂ : |e₂| ≤ Cmax / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    have h := hPR₂ N ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right 5 _)).trans hN) θ hθ
    simp only [Nat.cast_ofNat] at h
    exact h.trans (div_le_div_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  have hamp_le : amp ≤ A₀ / (N : ℝ) ^ ((1 : ℝ) / 4) := plRotach_amp_le hδ0 hδpi hN1 hθ
  have hamp_nn : 0 ≤ amp := by positivity
  have hcos_bd : ∀ φ : ℝ, |amp * Real.cos φ| ≤ A₀ / (N : ℝ) ^ ((1 : ℝ) / 4) := fun φ ↦ by
    rw [abs_mul, abs_of_nonneg hamp_nn]
    exact (mul_le_of_le_one_right hamp_nn (Real.abs_cos_le_one φ)).trans hamp_le
  have h1_err := plRotach_prod_err hN1 hA₀_pos.le hCmax_pos.le
    (hcos_bd (Φ + θ)) (hcos_bd (Φ + θ)) he₁ he₁
  have h2_err := plRotach_prod_err hN1 hA₀_pos.le hCmax_pos.le
    (hcos_bd Φ) (hcos_bd (Φ + 2 * θ)) he₀ he₂
  have hsqrt_gap : 0 ≤ (N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) ∧
      (N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) ≤ 1 := by
    have hNm1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hle : Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) ≤ (N : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩
    have hge : (N : ℝ) - 1 ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    exact ⟨by linarith, by linarith⟩
  have hmain_id : (N : ℝ) * ((amp * Real.cos (Φ + θ)) * (amp * Real.cos (Φ + θ)) -
      (amp * Real.cos Φ) * (amp * Real.cos (Φ + 2 * θ))) =
      Real.sqrt (2 * (N : ℝ)) * Real.sin θ / Real.pi := by
    have hfac : (amp * Real.cos (Φ + θ)) * (amp * Real.cos (Φ + θ)) -
        (amp * Real.cos Φ) * (amp * Real.cos (Φ + 2 * θ)) =
        amp ^ 2 * (Real.cos (Φ + θ) ^ 2 - Real.cos Φ * Real.cos (Φ + 2 * θ)) := by ring
    rw [hfac, trig_diag_identity, plRotach_sq_prefactor hN1 hsin_pos,
      Real.sqrt_div two_pos.le, Real.sqrt_mul two_pos.le]
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    calc (N : ℝ) * (Real.sqrt 2 / Real.sqrt (N : ℝ) / (Real.pi * Real.sin θ) * Real.sin θ ^ 2)
        = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
            (Real.sqrt 2 / Real.sqrt (N : ℝ) / (Real.pi * Real.sin θ) * Real.sin θ ^ 2) := by
          rw [hsqN]
      _ = Real.sqrt 2 * Real.sqrt (N : ℝ) * Real.sin θ / Real.pi := by
          field_simp [Real.pi_ne_zero, hsin_pos.ne', hsN_ne]
  have hN_div : (N : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 2) = 1 / Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hNpos.le,
      ← Real.rpow_neg hNpos.le]
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]; congr 1; norm_num
  have hamp2_le : amp ^ 2 ≤ Real.sqrt 2 / (Real.pi * Real.sin δ * Real.sqrt (N : ℝ)) := by
    rw [plRotach_sq_prefactor hN1 hsin_pos, Real.sqrt_div two_pos.le, div_div]
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) (by positivity) ?_
    have : Real.pi * Real.sin δ * Real.sqrt (N : ℝ) ≤ Real.pi * Real.sin θ * Real.sqrt (N : ℝ) := by
      gcongr
    linarith [show Real.sqrt (N : ℝ) * (Real.pi * Real.sin θ) =
      Real.pi * Real.sin θ * Real.sqrt (N : ℝ) by ring]
  have hψ₀ : TauCeti.hermiteFunction N x = amp * Real.cos Φ + e₀ := by simp only [e₀]; ring
  have hψ₁ : TauCeti.hermiteFunction (N - 1) x = amp * Real.cos (Φ + θ) + e₁ := by
    simp only [e₁]; ring
  have hψ₂ : TauCeti.hermiteFunction (N - 2) x = amp * Real.cos (Φ + 2 * θ) + e₂ := by
    simp only [e₂]; ring
  rw [hermiteKernel_diag_eq hN2 x, ← hmain_id, sq, hψ₀, hψ₁, hψ₂]
  set M₁ := (amp * Real.cos (Φ + θ)) * (amp * Real.cos (Φ + θ))
  set M₂ := (amp * Real.cos Φ) * (amp * Real.cos (Φ + 2 * θ))
  set P₁ := (amp * Real.cos (Φ + θ) + e₁) * (amp * Real.cos (Φ + θ) + e₁)
  set P₂ := (amp * Real.cos Φ + e₀) * (amp * Real.cos (Φ + 2 * θ) + e₂)
  have hdecomp : (N : ℝ) * P₁ - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) * (amp * Real.cos Φ + e₀) *
      (amp * Real.cos (Φ + 2 * θ) + e₂) - (N : ℝ) * (M₁ - M₂) =
      (N : ℝ) * (P₁ - M₁) - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) * (P₂ - M₂) +
      ((N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) * M₂ := by simp only [P₂]; ring
  rw [hdecomp]
  have hM₂_le : |M₂| ≤ amp ^ 2 := by
    simp only [M₂, abs_mul]
    rw [abs_of_nonneg hamp_nn]
    calc amp * |Real.cos Φ| * (amp * |Real.cos (Φ + 2 * θ)|)
        ≤ amp * 1 * (amp * 1) := by gcongr <;> exact Real.abs_cos_le_one _
      _ = amp ^ 2 := by ring
  have hsqrt_le_N : Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) ≤ (N : ℝ) := by linarith [hsqrt_gap.1]
  have h3_bound : ((N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) * |M₂| ≤
      1 * (Real.sqrt 2 / (Real.pi * Real.sin δ * Real.sqrt (N : ℝ))) :=
    mul_le_mul hsqrt_gap.2 (hM₂_le.trans hamp2_le) (abs_nonneg _) zero_le_one
  calc |(N : ℝ) * (P₁ - M₁) - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) * (P₂ - M₂) +
          ((N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) * M₂|
      ≤ |(N : ℝ) * (P₁ - M₁)| + |Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) * (P₂ - M₂)| +
        |((N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) * M₂| := by
        refine (abs_add_le _ _).trans ?_; gcongr; exact abs_sub _ _
    _ = (N : ℝ) * |P₁ - M₁| + Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) * |P₂ - M₂| +
        ((N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) * |M₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hNpos, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg hsqrt_gap.1]
    _ ≤ (N : ℝ) * ((2 * A₀ * Cmax + Cmax ^ 2) / (N : ℝ) ^ ((3 : ℝ) / 2)) +
        (N : ℝ) * ((2 * A₀ * Cmax + Cmax ^ 2) / (N : ℝ) ^ ((3 : ℝ) / 2)) +
        1 * (Real.sqrt 2 / (Real.pi * Real.sin δ * Real.sqrt (N : ℝ))) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1_err hNpos.le)
          (mul_le_mul hsqrt_le_N h2_err (abs_nonneg _) hNpos.le)) h3_bound
    _ = (4 * A₀ * Cmax + 2 * Cmax ^ 2) * ((N : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 2)) +
        (Real.sqrt 2 / (Real.pi * Real.sin δ)) / Real.sqrt (N : ℝ) := by ring
    _ = (4 * A₀ * Cmax + 2 * Cmax ^ 2 + Real.sqrt 2 / (Real.pi * Real.sin δ)) /
        Real.sqrt (N : ℝ) := by rw [hN_div]; ring
    _ ≤ C / Real.sqrt (N : ℝ) := by gcongr; simp only [C]; linarith

/-- **Uniform bulk diagonal convergence**: for any `0 < δ < 1`, there exist `C > 0` and `N₀ ≥ 5`
such that for all `N ≥ N₀` and all `x : ℝ` with `|x / √(2 N)| ≤ 1 - δ`,
`|hermiteKernel N x x - √(2 N) * stdSemicircleDensity (x / √(N / 2))| ≤ C / √N`. -/
theorem exists_abs_hermiteKernel_diag_sub_semicircle_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ x : ℝ,
      |x / Real.sqrt (2 * (N : ℝ))| ≤ 1 - δ →
        |hermiteKernel N x x -
          Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity (x / Real.sqrt ((N : ℝ) / 2))| ≤
          C / Real.sqrt (N : ℝ) := by
  set α : ℝ := Real.arccos (1 - δ)
  have hα0 : 0 < α := by
    have hlt : 1 - δ < 1 := by linarith
    have h1 := Real.strictAntiOn_arccos ⟨by linarith, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
    simpa [α, Real.arccos_one] using h1
  have hαpi : α < Real.pi / 2 := by
    have hpos : (0 : ℝ) < 1 - δ := by linarith
    have h1 := Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hpos
    simpa [α, Real.arccos_zero] using h1
  obtain ⟨C, hC, N₀, hN₀, hbd⟩ := exists_abs_hermiteKernel_diag_angle_sub_le hα0 hαpi
  refine ⟨C, hC, N₀, hN₀, fun N hN x hx ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set t : ℝ := x / Real.sqrt (2 * (N : ℝ))
  have htabs := abs_le.mp hx
  set θ : ℝ := Real.arccos t
  have hθ_mem : θ ∈ Icc α (Real.pi - α) := by
    constructor
    · exact Real.arccos_le_arccos htabs.2
    · rw [← Real.arccos_neg (1 - δ)]
      exact Real.arccos_le_arccos htabs.1
  have hx_eq : x = Real.sqrt (2 * (N : ℝ)) * Real.cos θ := by
    rw [Real.cos_arccos (by linarith) (by linarith)]
    simp only [t]; field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * (N : ℝ))).ne']
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg t) (Real.arccos_le_pi t)
  rw [hx_eq, hermiteKernel_diag_semicircle_eq hN1 hsin_nn]
  exact hbd N hN θ hθ_mem

/-! ### Uniform bulk off-diagonal Plancherel--Rotach kernel estimate -/

/-- **Uniform bulk off-diagonal Hermite kernel asymptotic**: for `0 < δ < π / 2`, there exist
`C > 0` and `N₀ ≥ 3` such that for all `N ≥ N₀` and all distinct `θ₁, θ₂ ∈ [δ, π - δ]` with
`x₁ = √(2 N) cos θ₁` and `x₂ = √(2 N) cos θ₂`,
`|K_N(x₁, x₂) - sin(Φ_N(θ₁) - Φ_N(θ₂)) / (π (x₁ - x₂))| ≤
  C * (1 / (N * |x₁ - x₂|) + 1 / √N)`. -/
theorem exists_abs_hermiteKernel_offDiag_sub_sin_le {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi / 2) :
    ∃ C > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ θ₁ ∈ Icc δ (Real.pi - δ), ∀ θ₂ ∈ Icc δ (Real.pi - δ), θ₁ ≠ θ₂ →
        let x₁ : ℝ := Real.sqrt (2 * (N : ℝ)) * Real.cos θ₁
        let x₂ : ℝ := Real.sqrt (2 * (N : ℝ)) * Real.cos θ₂
        |hermiteKernel N x₁ x₂ -
            Real.sin (hermiteBulkPhase N θ₁ - hermiteBulkPhase N θ₂) /
              (Real.pi * (x₁ - x₂))| ≤
          C * (1 / ((N : ℝ) * |x₁ - x₂|) + 1 / Real.sqrt (N : ℝ)) := by
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  obtain ⟨C₀, hC₀, N₀, _, hPR₀⟩ := exists_abs_hermiteFunction_sub_plancherelRotach_le hδ0 hδpi 0
  obtain ⟨C₁, hC₁, N₁, _, hPR₁⟩ := exists_abs_hermiteFunction_sub_plancherelRotach_le hδ0 hδpi 1
  set Cmax : ℝ := max C₀ C₁
  set A₀ : ℝ := Real.sqrt (2 / Real.pi) * (Real.sin δ) ^ (-(1 : ℝ) / 2)
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hA₀_pos : 0 < A₀ := by positivity
  set C_err : ℝ := 2 * (2 * A₀ * Cmax + Cmax ^ 2)
  set C_ang : ℝ := (2 + 1 / Real.sin δ) / (2 * Real.pi * Real.sin δ ^ 2)
  set C : ℝ := C_err + C_ang + 1
  refine ⟨C, by positivity, max 3 (max N₀ N₁), le_max_left _ _, fun N hN θ₁ hθ₁ θ₂ hθ₂ hne ↦ ?_⟩
  intro x₁ x₂
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsin₁ : 0 < Real.sin θ₁ := lt_of_lt_of_le hsinδ (sin_ge_of_mem_Icc hδ0 hδpi hθ₁)
  have hsin₂ : 0 < Real.sin θ₂ := lt_of_lt_of_le hsinδ (sin_ge_of_mem_Icc hδ0 hδpi hθ₂)
  have hcos_ne : Real.cos θ₁ ≠ Real.cos θ₂ := fun heq ↦
    hne (Real.injOn_cos ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
      ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩ heq)
  have hx_ne : x₁ ≠ x₂ := fun heq ↦ hcos_ne (mul_left_cancel₀ hs2N_pos.ne' heq)
  have hx_sub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne
  set amp : ℝ → ℝ := fun θ ↦ Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4) *
    (Real.sin θ) ^ (-(1 : ℝ) / 2)
  set Φ₁ := hermiteBulkPhase N θ₁
  set Φ₂ := hermiteBulkPhase N θ₂
  set a₁ := amp θ₁ * Real.cos Φ₁
  set b₁ := amp θ₁ * Real.cos (Φ₁ + θ₁)
  set a₂ := amp θ₂ * Real.cos Φ₂
  set b₂ := amp θ₂ * Real.cos (Φ₂ + θ₂)
  set ea₁ := TauCeti.hermiteFunction N x₁ - a₁
  set eb₁ := TauCeti.hermiteFunction (N - 1) x₁ - b₁
  set ea₂ := TauCeti.hermiteFunction N x₂ - a₂
  set eb₂ := TauCeti.hermiteFunction (N - 1) x₂ - b₂
  have hea₁ : |ea₁| ≤ Cmax / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    have h := hPR₀ N (((le_max_left _ _).trans (le_max_right 3 _)).trans hN) θ₁ hθ₁
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have heb₁ : |eb₁| ≤ Cmax / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    have h := hPR₁ N (((le_max_right _ _).trans (le_max_right 3 _)).trans hN) θ₁ hθ₁
    simp only [Nat.cast_one, one_mul] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have hea₂ : |ea₂| ≤ Cmax / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    have h := hPR₀ N (((le_max_left _ _).trans (le_max_right 3 _)).trans hN) θ₂ hθ₂
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have heb₂ : |eb₂| ≤ Cmax / (N : ℝ) ^ ((5 : ℝ) / 4) := by
    have h := hPR₁ N (((le_max_right _ _).trans (le_max_right 3 _)).trans hN) θ₂ hθ₂
    simp only [Nat.cast_one, one_mul] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have hab_bd : ∀ θ ∈ Icc δ (Real.pi - δ), ∀ φ : ℝ,
      |amp θ * Real.cos φ| ≤ A₀ / (N : ℝ) ^ ((1 : ℝ) / 4) := fun θ hθ φ ↦ by
    have hsin_p : 0 < Real.sin θ := lt_of_lt_of_le hsinδ (sin_ge_of_mem_Icc hδ0 hδpi hθ)
    have hamp_nn : 0 ≤ amp θ := by
      simp only [amp]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg hsin_p.le _)
    rw [abs_mul, abs_of_nonneg hamp_nn]
    exact (mul_le_of_le_one_right hamp_nn (Real.abs_cos_le_one φ)).trans
      (plRotach_amp_le hδ0 hδpi hN1 hθ)
  have hnum_err :
      |(TauCeti.hermiteFunction N x₁ * TauCeti.hermiteFunction (N - 1) x₂ -
          TauCeti.hermiteFunction (N - 1) x₁ * TauCeti.hermiteFunction N x₂) -
        (a₁ * b₂ - b₁ * a₂)| ≤ C_err / (N : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show (TauCeti.hermiteFunction N x₁ * TauCeti.hermiteFunction (N - 1) x₂ -
        TauCeti.hermiteFunction (N - 1) x₁ * TauCeti.hermiteFunction N x₂) -
        (a₁ * b₂ - b₁ * a₂) =
        ((a₁ + ea₁) * (b₂ + eb₂) - a₁ * b₂) - ((b₁ + eb₁) * (a₂ + ea₂) - b₁ * a₂) by
          simp only [ea₁, eb₁, ea₂, eb₂]; ring]
    calc _ ≤ |(a₁ + ea₁) * (b₂ + eb₂) - a₁ * b₂| + |(b₁ + eb₁) * (a₂ + ea₂) - b₁ * a₂| :=
            abs_sub _ _
      _ ≤ (2 * A₀ * Cmax + Cmax ^ 2) / (N : ℝ) ^ ((3 : ℝ) / 2) +
          (2 * A₀ * Cmax + Cmax ^ 2) / (N : ℝ) ^ ((3 : ℝ) / 2) :=
          add_le_add (plRotach_prod_err hN1 hA₀_pos.le hCmax_pos.le
              (hab_bd θ₁ hθ₁ _) (hab_bd θ₂ hθ₂ _) hea₁ heb₂)
            (plRotach_prod_err hN1 hA₀_pos.le hCmax_pos.le
              (hab_bd θ₁ hθ₁ _) (hab_bd θ₂ hθ₂ _) heb₁ hea₂)
      _ = C_err / (N : ℝ) ^ ((3 : ℝ) / 2) := by simp only [C_err]; ring
  have hamp_prod : Real.sqrt ((N : ℝ) / 2) * (amp θ₁ * amp θ₂) =
      1 / (Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) := by
    have hsin_prod : (Real.sin θ₁) ^ (-(1 : ℝ) / 2) * (Real.sin θ₂) ^ (-(1 : ℝ) / 2) =
        1 / Real.sqrt (Real.sin θ₁ * Real.sin θ₂) := by
      rw [neg_div, Real.rpow_neg hsin₁.le, Real.rpow_neg hsin₂.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul hsin₁.le]; ring
    calc Real.sqrt ((N : ℝ) / 2) * (amp θ₁ * amp θ₂)
        = Real.sqrt ((N : ℝ) / 2) *
          ((Real.sqrt (2 / Real.pi) * (2 * (N : ℝ)) ^ (-(1 : ℝ) / 4)) ^ 2 *
            ((Real.sin θ₁) ^ (-(1 : ℝ) / 2) * (Real.sin θ₂) ^ (-(1 : ℝ) / 2))) := by
          simp only [amp]; ring
      _ = Real.sqrt ((N : ℝ) / 2) * ((Real.sqrt (2 / (N : ℝ)) / Real.pi) *
            (1 / Real.sqrt (Real.sin θ₁ * Real.sin θ₂))) := by
          rw [plRotach_base_sq hN1, hsin_prod]
      _ = 1 / (Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) := by
          have h1 : Real.sqrt ((N : ℝ) / 2) * Real.sqrt (2 / (N : ℝ)) = 1 := by
            rw [← Real.sqrt_mul (by positivity),
              show (N : ℝ) / 2 * (2 / (N : ℝ)) = 1 by field_simp [hNpos.ne'], Real.sqrt_one]
          have hne : Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂) ≠ 0 := by positivity
          field_simp [hne]; linarith [h1]
  have hmain_bound :
      |Real.sqrt ((N : ℝ) / 2) * (a₁ * b₂ - b₁ * a₂) / (x₁ - x₂) -
        Real.sin (Φ₁ - Φ₂) / (Real.pi * (x₁ - x₂))| ≤ C_ang / Real.sqrt (N : ℝ) := by
    have hrew : Real.sqrt ((N : ℝ) / 2) * (a₁ * b₂ - b₁ * a₂) =
        (Real.cos Φ₁ * Real.cos (Φ₂ + θ₂) - Real.cos (Φ₁ + θ₁) * Real.cos Φ₂) /
          (Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) := by
      calc Real.sqrt ((N : ℝ) / 2) * (a₁ * b₂ - b₁ * a₂)
          = (Real.sqrt ((N : ℝ) / 2) * (amp θ₁ * amp θ₂)) *
            (Real.cos Φ₁ * Real.cos (Φ₂ + θ₂) - Real.cos (Φ₁ + θ₁) * Real.cos Φ₂) := by
            simp only [a₁, a₂, b₁, b₂]; ring
        _ = _ := by rw [hamp_prod]; ring
    set p := (θ₁ + θ₂) / 2
    set q := (θ₁ - θ₂) / 2
    have hx_trig : x₁ - x₂ = -(2 * Real.sqrt (2 * (N : ℝ)) * Real.sin p * Real.sin q) := by
      have hcos : Real.cos θ₁ - Real.cos θ₂ = -(2 * Real.sin p * Real.sin q) := by
        rw [show θ₁ = p + q by simp only [p, q]; ring,
          show θ₂ = p - q by simp only [p, q]; ring, Real.cos_add, Real.cos_sub]; ring
      simp only [x₁, x₂]; linear_combination Real.sqrt (2 * (N : ℝ)) * hcos
    have hp_mem : p ∈ Icc δ (Real.pi - δ) :=
      ⟨by simp only [p]; linarith [hθ₁.1, hθ₂.1], by simp only [p]; linarith [hθ₁.2, hθ₂.2]⟩
    have hsinp_ge : Real.sin δ ≤ Real.sin p := sin_ge_of_mem_Icc hδ0 hδpi hp_mem
    have hsinp_pos : 0 < Real.sin p := lt_of_lt_of_le hsinδ hsinp_ge
    have hsinq_ne : Real.sin q ≠ 0 := by
      intro h0; rw [h0, mul_zero, neg_zero] at hx_trig; exact hx_sub_ne hx_trig
    have hsqrt_sin_pos : 0 < Real.sqrt (Real.sin θ₁ * Real.sin θ₂) := by positivity
    have hden_ge : Real.sin δ ≤ Real.sqrt (Real.sin θ₁ * Real.sin θ₂) :=
      Real.le_sqrt_of_sq_le (by
        have h1 := sin_ge_of_mem_Icc hδ0 hδpi hθ₁
        have h2 := sin_ge_of_mem_Icc hδ0 hδpi hθ₂
        nlinarith)
    have hratio_gap :
        |Real.sin p * Real.cos q / Real.sqrt (Real.sin θ₁ * Real.sin θ₂) - 1| ≤
          |Real.sin q| / Real.sin δ ^ 2 := by
      have hsin_prod_id : Real.sin θ₁ * Real.sin θ₂ = Real.sin p ^ 2 - Real.sin q ^ 2 := by
        rw [show θ₁ = p + q by simp only [p, q]; ring,
          show θ₂ = p - q by simp only [p, q]; ring, Real.sin_add, Real.sin_sub]
        linear_combination Real.sin p ^ 2 * Real.cos_sq_add_sin_sq q -
          Real.sin q ^ 2 * Real.cos_sq_add_sin_sq p
      have hsq_diff : (Real.sin p * Real.cos q) ^ 2 - Real.sin θ₁ * Real.sin θ₂ =
          Real.sin q ^ 2 * Real.cos p ^ 2 := by
        rw [hsin_prod_id]
        linear_combination Real.sin p ^ 2 * Real.cos_sq_add_sin_sq q -
          Real.sin q ^ 2 * Real.cos_sq_add_sin_sq p
      have hcosq_nn : 0 ≤ Real.cos q := by
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> simp only [q] <;>
          linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
      have hsum_ge : Real.sin δ ≤
          Real.sin p * Real.cos q + Real.sqrt (Real.sin θ₁ * Real.sin θ₂) := by
        linarith [mul_nonneg hsinp_pos.le hcosq_nn]
      have hnum : |Real.sin p * Real.cos q - Real.sqrt (Real.sin θ₁ * Real.sin θ₂)| ≤
          Real.sin q ^ 2 / Real.sin δ := by
        have hfac : (Real.sin p * Real.cos q - Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) *
            (Real.sin p * Real.cos q + Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) =
            Real.sin q ^ 2 * Real.cos p ^ 2 := by
          rw [← hsq_diff, show (Real.sin p * Real.cos q - Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) *
            (Real.sin p * Real.cos q + Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) =
            (Real.sin p * Real.cos q) ^ 2 - (Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) ^ 2 by ring,
            Real.sq_sqrt (by positivity)]
        rw [le_div_iff₀ hsinδ]
        calc _ ≤ |Real.sin p * Real.cos q - Real.sqrt (Real.sin θ₁ * Real.sin θ₂)| *
              (Real.sin p * Real.cos q + Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) :=
              mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
          _ = |(Real.sin p * Real.cos q - Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) *
              (Real.sin p * Real.cos q + Real.sqrt (Real.sin θ₁ * Real.sin θ₂))| := by
              rw [abs_mul, abs_of_pos (lt_of_lt_of_le hsinδ hsum_ge)]
          _ = Real.sin q ^ 2 * Real.cos p ^ 2 := by rw [hfac, abs_of_nonneg (by positivity)]
          _ ≤ Real.sin q ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one p)
      rw [show Real.sin p * Real.cos q / Real.sqrt (Real.sin θ₁ * Real.sin θ₂) - 1 =
        (Real.sin p * Real.cos q - Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) /
          Real.sqrt (Real.sin θ₁ * Real.sin θ₂) by field_simp [hsqrt_sin_pos.ne'],
        abs_div, abs_of_pos hsqrt_sin_pos]
      calc _ ≤ (Real.sin q ^ 2 / Real.sin δ) / Real.sin δ :=
            div_le_div₀ (by positivity) hnum hsinδ hden_ge
        _ = |Real.sin q| ^ 2 / Real.sin δ ^ 2 := by rw [div_div, sq_abs]; ring
        _ ≤ |Real.sin q| / Real.sin δ ^ 2 := by
            gcongr; rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one q)
    have hsplit : Real.sqrt ((N : ℝ) / 2) * (a₁ * b₂ - b₁ * a₂) / (x₁ - x₂) -
        Real.sin (Φ₁ - Φ₂) / (Real.pi * (x₁ - x₂)) =
        Real.sin (Φ₁ - Φ₂) *
          (Real.sin p * Real.cos q / Real.sqrt (Real.sin θ₁ * Real.sin θ₂) - 1) /
          (Real.pi * (x₁ - x₂)) +
        (Real.cos (Φ₁ - Φ₂) * Real.sin p + Real.sin (Φ₁ + Φ₂ + p)) * Real.sin q /
          (Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂) * (x₁ - x₂)) := by
      rw [hrew, trig_offdiag_identity Φ₁ Φ₂ θ₁ θ₂]
      change (Real.sin (Φ₁ - Φ₂) * Real.sin p * Real.cos q +
          Real.cos (Φ₁ - Φ₂) * Real.sin p * Real.sin q +
          Real.sin (Φ₁ + Φ₂ + p) * Real.sin q) /
          (Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂)) / (x₁ - x₂) -
        Real.sin (Φ₁ - Φ₂) / (Real.pi * (x₁ - x₂)) = _
      field_simp [Real.pi_ne_zero, hsqrt_sin_pos.ne', hx_sub_ne]
      ring
    rw [hsplit]
    have habs_x : |x₁ - x₂| = 2 * Real.sqrt (2 * (N : ℝ)) * Real.sin p * |Real.sin q| := by
      rw [hx_trig, abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hs2N_pos, abs_of_pos hsinp_pos]
    have hsq2N_ge : Real.sqrt (N : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hterm1 : |Real.sin (Φ₁ - Φ₂) *
        (Real.sin p * Real.cos q / Real.sqrt (Real.sin θ₁ * Real.sin θ₂) - 1) /
        (Real.pi * (x₁ - x₂))| ≤
        (1 / Real.sin δ) / (2 * Real.pi * Real.sin δ ^ 2 * Real.sqrt (N : ℝ)) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, habs_x]
      have hnum_le : |Real.sin (Φ₁ - Φ₂)| *
          |Real.sin p * Real.cos q / Real.sqrt (Real.sin θ₁ * Real.sin θ₂) - 1| ≤
          |Real.sin q| / Real.sin δ ^ 2 := by
        calc _ ≤ 1 * (|Real.sin q| / Real.sin δ ^ 2) :=
              mul_le_mul (Real.abs_sin_le_one _) hratio_gap (abs_nonneg _) zero_le_one
          _ = |Real.sin q| / Real.sin δ ^ 2 := one_mul _
      have hden_pos : 0 < Real.pi * (2 * Real.sqrt (2 * (N : ℝ)) * Real.sin p * |Real.sin q|) :=
        by positivity
      calc _ ≤ (|Real.sin q| / Real.sin δ ^ 2) /
              (Real.pi * (2 * Real.sqrt (2 * (N : ℝ)) * Real.sin p * |Real.sin q|)) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = 1 / (2 * Real.pi * Real.sin δ ^ 2 * Real.sin p * Real.sqrt (2 * (N : ℝ))) := by
            have hq : |Real.sin q| ≠ 0 := abs_ne_zero.mpr hsinq_ne
            field_simp [hq]
        _ ≤ 1 / (2 * Real.pi * Real.sin δ ^ 2 * Real.sin δ * Real.sqrt (N : ℝ)) := by gcongr
        _ = (1 / Real.sin δ) / (2 * Real.pi * Real.sin δ ^ 2 * Real.sqrt (N : ℝ)) := by
            field_simp [hsinδ.ne']
    have hterm2 : |(Real.cos (Φ₁ - Φ₂) * Real.sin p + Real.sin (Φ₁ + Φ₂ + p)) * Real.sin q /
        (Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂) * (x₁ - x₂))| ≤
        2 / (2 * Real.pi * Real.sin δ ^ 2 * Real.sqrt (N : ℝ)) := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos hsqrt_sin_pos, habs_x]
      have hnum_le : |Real.cos (Φ₁ - Φ₂) * Real.sin p + Real.sin (Φ₁ + Φ₂ + p)| ≤ 2 := by
        have h1 : |Real.cos (Φ₁ - Φ₂) * Real.sin p| ≤ 1 := by
          rw [abs_mul]
          calc _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
                (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        exact (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (Φ₁ + Φ₂ + p)])
      have hden_pos : 0 < Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂) *
          (2 * Real.sqrt (2 * (N : ℝ)) * Real.sin p * |Real.sin q|) := by positivity
      calc _ ≤ 2 * |Real.sin q| / (Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂) *
              (2 * Real.sqrt (2 * (N : ℝ)) * Real.sin p * |Real.sin q|)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnum_le (abs_nonneg _)) hden_pos.le
        _ = 2 / (2 * Real.pi * Real.sqrt (Real.sin θ₁ * Real.sin θ₂) *
              Real.sin p * Real.sqrt (2 * (N : ℝ))) := by
            have hq : |Real.sin q| ≠ 0 := abs_ne_zero.mpr hsinq_ne
            field_simp [hq]
        _ ≤ 2 / (2 * Real.pi * Real.sin δ * Real.sin δ * Real.sqrt (N : ℝ)) := by gcongr
        _ = 2 / (2 * Real.pi * Real.sin δ ^ 2 * Real.sqrt (N : ℝ)) := by ring
    calc _ ≤ (1 / Real.sin δ) / (2 * Real.pi * Real.sin δ ^ 2 * Real.sqrt (N : ℝ)) +
            2 / (2 * Real.pi * Real.sin δ ^ 2 * Real.sqrt (N : ℝ)) :=
          (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = C_ang / Real.sqrt (N : ℝ) := by simp only [C_ang]; ring
  rw [hermiteKernel_christoffel_darboux hN1 hx_ne]
  have htri :
      |Real.sqrt ((N : ℝ) / 2) *
          (TauCeti.hermiteFunction N x₁ * TauCeti.hermiteFunction (N - 1) x₂ -
            TauCeti.hermiteFunction (N - 1) x₁ * TauCeti.hermiteFunction N x₂) / (x₁ - x₂) -
        Real.sin (Φ₁ - Φ₂) / (Real.pi * (x₁ - x₂))| ≤
      |Real.sqrt ((N : ℝ) / 2) *
          ((TauCeti.hermiteFunction N x₁ * TauCeti.hermiteFunction (N - 1) x₂ -
            TauCeti.hermiteFunction (N - 1) x₁ * TauCeti.hermiteFunction N x₂) -
            (a₁ * b₂ - b₁ * a₂)) / (x₁ - x₂)| +
      |Real.sqrt ((N : ℝ) / 2) * (a₁ * b₂ - b₁ * a₂) / (x₁ - x₂) -
        Real.sin (Φ₁ - Φ₂) / (Real.pi * (x₁ - x₂))| := by
    have heq : Real.sqrt ((N : ℝ) / 2) *
          (TauCeti.hermiteFunction N x₁ * TauCeti.hermiteFunction (N - 1) x₂ -
            TauCeti.hermiteFunction (N - 1) x₁ * TauCeti.hermiteFunction N x₂) / (x₁ - x₂) -
        Real.sin (Φ₁ - Φ₂) / (Real.pi * (x₁ - x₂)) =
        Real.sqrt ((N : ℝ) / 2) *
          ((TauCeti.hermiteFunction N x₁ * TauCeti.hermiteFunction (N - 1) x₂ -
            TauCeti.hermiteFunction (N - 1) x₁ * TauCeti.hermiteFunction N x₂) -
            (a₁ * b₂ - b₁ * a₂)) / (x₁ - x₂) +
        (Real.sqrt ((N : ℝ) / 2) * (a₁ * b₂ - b₁ * a₂) / (x₁ - x₂) -
          Real.sin (Φ₁ - Φ₂) / (Real.pi * (x₁ - x₂))) := by ring
    rw [heq]; exact abs_add_le _ _
  have hfirst :
      |Real.sqrt ((N : ℝ) / 2) *
          ((TauCeti.hermiteFunction N x₁ * TauCeti.hermiteFunction (N - 1) x₂ -
            TauCeti.hermiteFunction (N - 1) x₁ * TauCeti.hermiteFunction N x₂) -
            (a₁ * b₂ - b₁ * a₂)) / (x₁ - x₂)| ≤
        C_err / ((N : ℝ) * |x₁ - x₂|) := by
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt_le : Real.sqrt ((N : ℝ) / 2) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hpow : Real.sqrt (N : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 2) = 1 / (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hNpos.le,
        ← Real.rpow_add hNpos]
      have hexp : (1 : ℝ) / 2 + -((3 : ℝ) / 2) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one, ← one_div]
    calc _ ≤ Real.sqrt (N : ℝ) * (C_err / (N : ℝ) ^ ((3 : ℝ) / 2)) / |x₁ - x₂| := by gcongr
      _ = C_err * (Real.sqrt (N : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 2)) / |x₁ - x₂| := by ring
      _ = C_err / ((N : ℝ) * |x₁ - x₂|) := by rw [hpow]; ring
  calc _ ≤ C_err / ((N : ℝ) * |x₁ - x₂|) + C_ang / Real.sqrt (N : ℝ) :=
          htri.trans (add_le_add hfirst hmain_bound)
    _ ≤ C * (1 / ((N : ℝ) * |x₁ - x₂|)) + C * (1 / Real.sqrt (N : ℝ)) := by
          have h1 : C_err ≤ C := by simp only [C]; linarith [show 0 ≤ C_ang by positivity]
          have h2 : C_ang ≤ C := by simp only [C]; linarith [show 0 ≤ C_err by positivity]
          calc C_err / ((N : ℝ) * |x₁ - x₂|) + C_ang / Real.sqrt (N : ℝ)
              = C_err * (1 / ((N : ℝ) * |x₁ - x₂|)) + C_ang * (1 / Real.sqrt (N : ℝ)) := by ring
            _ ≤ C * (1 / ((N : ℝ) * |x₁ - x₂|)) + C * (1 / Real.sqrt (N : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
                  (mul_le_mul_of_nonneg_right h2 (by positivity))
    _ = C * (1 / ((N : ℝ) * |x₁ - x₂|) + 1 / Real.sqrt (N : ℝ)) := by ring

end ProbabilityTheory

end
