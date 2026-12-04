module

public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiEquiv

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Fourier Symmetries, Polar Injectivity, and Dimension Formula for Weak Jacobi Forms

Establishes the Fourier-coefficient symmetries of weight-`0` weak Jacobi forms under sign flip
(`TauCeti.weakJacobiCoeffMap_neg`) and elliptic lattice shifts (`TauCeti.weakJacobiCoeffMap_shift`,
`TauCeti.weakJacobiCoeffMap_eq_zero_of_shift_neg`), proves polar injectivity
(`TauCeti.weakJacobiSubmodule_eq_zero_of_polar_vanish`): for `m ≥ 1`, any weight-`0` index-`m` weak
Jacobi form whose polar Fourier coefficients `(n, l) ∈ jacobiPolarIndexSet m` vanish is identically
zero, and evaluates the closed-form dimension
(`TauCeti.finrank_weakJacobiSubmodule_eq_weakJacobiDimNat`).

## Main declarations

- `TauCeti.weakJacobiCoeffMap_neg`
- `TauCeti.weakJacobiCoeffMap_shift`, `TauCeti.weakJacobiCoeffMap_eq_zero_of_shift_neg`
- `TauCeti.weakJacobiSubmodule_eq_zero_of_polar_vanish`
- `TauCeti.finrank_weakJacobiSubmodule_eq_weakJacobiDimNat`
-/

public section

open Complex Filter Finset MeasureTheory Topology
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. Fourier Coefficient Symmetries -/

section FourierSymmetries

/-- Evenness of Fourier coefficients: $c(n, -\ell) = c(n, \ell)$. -/
theorem weakJacobiCoeffMap_neg (m : ℕ) (φ : weakJacobiSubmodule m) (n : ℕ) (l : ℤ) :
    weakJacobiCoeffMap m φ n (-l) = weakJacobiCoeffMap m φ n l := by
  have hφ := (mem_weakJacobiSubmodule_iff).mp φ.2
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp
    (isWeakJacobiExpansion_weakJacobiCoeffMap φ)
  have hexp : IsWeakJacobiExpansion φ.1 (fun k r ↦ weakJacobiCoeffMap m φ k (-r)) :=
    (isWeakJacobiExpansion_iff _ _).mpr ⟨fun k z ↦ f k (-z), fun k z ↦ by
      have h1 := (Equiv.neg ℤ).hasSum_iff.mpr (hf k (-z))
      refine h1.congr_fun fun r ↦ ?_
      simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg]; congr 2; ring,
      fun τ z ↦ by rw [← hφ.even τ z]; exact hq τ (-z)⟩
  exact congrFun (congrFun (weakJacobiCoeffMap_eq φ hexp).symm n) l

private lemma integral_exp_int_zero_one (k : ℤ) :
    ∫ x in (0 : ℝ)..1, exp (2 * π * I * (k : ℂ) * (x : ℂ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false]
    have hc : (2 * π * I * (k : ℂ) : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, Int.cast_ne_zero.mpr hk]
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := (1 : ℝ)) hc
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero] at h
    have hexp1 : exp (2 * π * I * (k : ℂ)) = 1 := by
      rw [mul_comm (2 * π * I), exp_int_mul_two_pi_mul_I]
    rw [hexp1, sub_self, zero_div] at h
    exact h

private lemma integral_periodic_shift {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hper : ∀ z : ℂ, g (z + 1) = g z) (w : ℂ) :
    ∫ x in (0 : ℝ)..1, g ((x : ℂ) + w) = ∫ x in (0 : ℝ)..1, g (x : ℂ) := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0
    (1 + (w.im : ℂ) * I) (hg.differentiableOn.mono (Set.subset_univ _))
  have hw_re : (1 + (w.im : ℂ) * I).re = 1 := by simp
  have hw_im : (1 + (w.im : ℂ) * I).im = w.im := by simp
  rw [Complex.zero_re, Complex.zero_im, hw_re, hw_im] at hrect
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero, zero_add] at hrect
  have hvert : (∫ y in (0 : ℝ)..w.im, g (1 + (y : ℂ) * I)) =
      ∫ y in (0 : ℝ)..w.im, g ((y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [add_comm (1 : ℂ), hper ((y : ℂ) * I)]
  rw [hvert, add_sub_cancel_right] at hrect
  have him : (∫ x in (0 : ℝ)..1, g ((x : ℂ) + (w.im : ℂ) * I)) =
      ∫ x in (0 : ℝ)..1, g (x : ℂ) := (sub_eq_zero.mp hrect).symm
  have hperR : Function.Periodic (fun x : ℝ ↦ g ((x : ℂ) + (w.im : ℂ) * I)) 1 := fun x ↦ by
    simp only [Complex.ofReal_add, Complex.ofReal_one]
    rw [show (x : ℂ) + 1 + (w.im : ℂ) * I = ((x : ℂ) + (w.im : ℂ) * I) + 1 by ring, hper]
  have hre : (∫ x in (0 : ℝ)..1, g ((x : ℂ) + w)) =
      ∫ x in (0 : ℝ)..1, g ((x : ℂ) + (w.im : ℂ) * I) := by
    have h1 : (fun x : ℝ ↦ g ((x : ℂ) + w)) =
        fun x : ℝ ↦ g (((x + w.re : ℝ) : ℂ) + (w.im : ℂ) * I) := funext fun x ↦ by
      congr 1; apply Complex.ext <;> simp
    rw [h1, intervalIntegral.integral_comp_add_right
      (f := fun x : ℝ ↦ g ((x : ℂ) + (w.im : ℂ) * I)) w.re]
    simpa [add_comm] using hperR.intervalIntegral_add_eq w.re 0
  rw [hre, him]

private lemma eq_of_powerSeries_eq_large_im {a b : ℕ → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (ha : ∀ n, ‖a n‖ ≤ C * R ^ n) (hb : ∀ n, ‖b n‖ ≤ C * R ^ n)
    (heq : ∀ τ : ℍ, R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 →
      ∑' n : ℕ, a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n = ∑' n : ℕ, b n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) :
    a = b := by
  have hqR_tend : Tendsto (fun τ : ℍ ↦ R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) atImInfty (𝓝 0) := by
    have hq0 := tendsto_qParam_atImInfty.norm
    rw [norm_zero] at hq0
    simpa using hq0.const_mul R
  have hsum : ∀ (u : ℕ → ℂ), (∀ n, ‖u n‖ ≤ C * R ^ n) →
      ∀ (q : ℂ), R * ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖u n * q ^ n‖ := fun u hu q hq ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, norm_pow]
      calc ‖u n‖ * ‖q‖ ^ n ≤ (C * R ^ n) * ‖q‖ ^ n :=
            mul_le_mul_of_nonneg_right (hu n) (by positivity)
        _ = C * (R * ‖q‖) ^ n := by rw [mul_pow]; ring)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left C)
  have hstep : ∀ n : ℕ, a n = b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hdiff_bd : ∀ k : ℕ, ‖a k - b k‖ ≤ 2 * C * R ^ k := fun k ↦
        (norm_sub_le _ _).trans (by linarith [ha k, hb k])
      have hlim : Tendsto (fun τ : ℍ ↦ ∑' k : ℕ, (a (n + 1 + k) - b (n + 1 + k)) *
          𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1)) atImInfty (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hq0 := tendsto_qParam_atImInfty.norm
        rw [norm_zero] at hq0
        refine squeeze_zero_norm' (a := fun τ : ℍ ↦
            (4 * C * R ^ (n + 1)) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ?_
          (by simpa using hq0.const_mul (4 * C * R ^ (n + 1)))
        have hev : ∀ᶠ τ : ℍ in atImInfty, R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 / 2 :=
          hqR_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [hev] with τ hτ
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hgeom : Summable fun k : ℕ ↦
            (2 * C * R ^ (n + 1) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) * (1 / 2 : ℝ) ^ k :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hle : ∀ k : ℕ, ‖(a (n + 1 + k) - b (n + 1 + k)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1)‖ ≤
            (2 * C * R ^ (n + 1) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) * (1 / 2 : ℝ) ^ k := fun k ↦ by
          rw [norm_mul, norm_pow, pow_succ']
          have hpow : (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ k ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_left₀ (by positivity) hτ.le k
          calc ‖a (n + 1 + k) - b (n + 1 + k)‖ *
                (‖𝕢 (1 : ℝ) (τ : ℂ)‖ * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ k)
              ≤ (2 * C * R ^ (n + 1 + k)) * (‖𝕢 (1 : ℝ) (τ : ℂ)‖ * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ k) :=
                mul_le_mul_of_nonneg_right (hdiff_bd (n + 1 + k)) (by positivity)
            _ = (2 * C * R ^ (n + 1) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ k := by
                rw [pow_add, mul_pow]; ring
            _ ≤ (2 * C * R ^ (n + 1) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) * (1 / 2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
        have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom
        calc ‖∑' k, (a (n + 1 + k) - b (n + 1 + k)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1)‖
            ≤ ∑' k, ‖(a (n + 1 + k) - b (n + 1 + k)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1)‖ :=
              norm_tsum_le_tsum_norm hsn
          _ ≤ ∑' k, (2 * C * R ^ (n + 1) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) * (1 / 2 : ℝ) ^ k :=
              hsn.tsum_le_tsum hle hgeom
          _ = (2 * C * R ^ (n + 1) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) * (1 - 1 / 2)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ = (4 * C * R ^ (n + 1)) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ := by ring
      have hev_const : ∀ᶠ τ : ℍ in atImInfty,
          ∑' k : ℕ, (a (n + 1 + k) - b (n + 1 + k)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) =
            -(a n - b n) := by
        have hev : ∀ᶠ τ : ℍ in atImInfty, R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 :=
          hqR_tend.eventually (gt_mem_nhds zero_lt_one)
        filter_upwards [hev] with τ hτ
        have hsa := (hsum a ha _ hτ).of_norm
        have hsb := (hsum b hb _ hτ).of_norm
        have hsub0 : ∑' k : ℕ, (a k - b k) * 𝕢 (1 : ℝ) (τ : ℂ) ^ k = 0 := by
          simp_rw [sub_mul]
          rw [hsa.tsum_sub hsb, heq τ hτ, sub_self]
        have hsdiff : Summable fun k : ℕ ↦ (a k - b k) * 𝕢 (1 : ℝ) (τ : ℂ) ^ k := by
          simpa only [sub_mul] using hsa.sub hsb
        rw [← hsdiff.sum_add_tsum_nat_add (n + 1)] at hsub0
        have hhead : ∑ k ∈ Finset.range (n + 1), (a k - b k) * 𝕢 (1 : ℝ) (τ : ℂ) ^ k =
            (a n - b n) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n := by
          rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
            rw [ih k (Finset.mem_range.mp hk), sub_self, zero_mul], zero_add]
        rw [hhead] at hsub0
        have hfac : 𝕢 (1 : ℝ) (τ : ℂ) ^ n * ((a n - b n) +
            ∑' k : ℕ, (a (n + 1 + k) - b (n + 1 + k)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1)) = 0 := by
          rw [mul_add, ← tsum_mul_left, mul_comm (𝕢 (1 : ℝ) (τ : ℂ) ^ n)]
          have hterm : ∀ k : ℕ, 𝕢 (1 : ℝ) (τ : ℂ) ^ n *
              ((a (n + 1 + k) - b (n + 1 + k)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1)) =
              (a (k + (n + 1)) - b (k + (n + 1))) * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + (n + 1)) := fun k ↦ by
            rw [show n + 1 + k = k + (n + 1) by omega,
              show 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + (n + 1)) =
                𝕢 (1 : ℝ) (τ : ℂ) ^ n * 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) by
                  rw [← pow_add]; congr 1; omega]
            ring
          simp_rw [hterm]
          exact hsub0
        have hsum0 : (a n - b n) + ∑' k : ℕ, (a (n + 1 + k) - b (n + 1 + k)) *
            𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left
            (pow_ne_zero n (Function.Periodic.qParam_ne_zero (τ : ℂ)))
        linear_combination hsum0
      have h0 : -(a n - b n) = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_const.mono fun _ h ↦ h.symm)) hlim
      linear_combination -h0
  exact funext hstep

private lemma integral_weakJacobi_eq_tsum {m : ℕ} (φ : weakJacobiSubmodule m)
    {C R : ℝ} (hR : 1 ≤ R)
    (hcsum : ∀ n : ℕ, Summable fun l : ℤ ↦ ‖weakJacobiCoeffMap m φ n l‖)
    (hcbd_sum : ∀ n : ℕ, ∑' l : ℤ, ‖weakJacobiCoeffMap m φ n l‖ ≤ C * R ^ n)
    (r : ℤ) (τ : ℍ) (hτ : R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1) :
    ∫ x in (0 : ℝ)..1, φ.1 τ (x : ℂ) * exp (-2 * π * I * (r : ℂ) * (x : ℂ)) =
      ∑' n : ℕ, weakJacobiCoeffMap m φ n r * 𝕢 (1 : ℝ) (τ : ℂ) ^ n := by
  set c := weakJacobiCoeffMap m φ
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp
    (isWeakJacobiExpansion_weakJacobiCoeffMap φ)
  have hf_real_cont : ∀ n : ℕ, Continuous fun x : ℝ ↦ f n (x : ℂ) := fun n ↦ by
    have hcont : Continuous fun x : ℝ ↦ ∑' j : ℤ, c n j * exp (2 * π * I * (j : ℂ) * (x : ℂ)) :=
      continuous_tsum (fun j ↦ by fun_prop) (hcsum n) fun j x ↦ by
        rw [norm_mul, Complex.norm_exp,
          show (2 * π * I * (j : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
          Real.exp_zero, mul_one]
    exact hcont.congr fun x ↦ (hf n (x : ℂ)).tsum_eq
  set μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun n x ↦
    (f n (x : ℂ) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) * exp (-2 * π * I * (r : ℂ) * (x : ℂ))
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (((hf_real_cont n).mul continuous_const).mul (by fun_prop)).continuousOn.integrableOn_Icc
      |>.mono_set Set.Ioc_subset_Icc_self
  have hF_bd : ∀ n : ℕ, ∀ x : ℝ, ‖F n x‖ ≤ C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n := fun n x ↦ by
    simp only [F, norm_mul, norm_pow]
    have hexp2 : ‖exp (-2 * π * I * (r : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hexp2, mul_one]
    have hf_le : ‖f n (x : ℂ)‖ ≤ C * R ^ n := by
      have hsn : Summable fun j : ℤ ↦ ‖c n j * exp (2 * π * I * (j : ℂ) * (x : ℂ))‖ :=
        (hcsum n).congr fun j ↦ by
          rw [norm_mul, Complex.norm_exp,
            show (2 * π * I * (j : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
            Real.exp_zero, mul_one]
      calc ‖f n (x : ℂ)‖ = ‖∑' j : ℤ, c n j * exp (2 * π * I * (j : ℂ) * (x : ℂ))‖ := by
            rw [(hf n (x : ℂ)).tsum_eq]
        _ ≤ ∑' j : ℤ, ‖c n j * exp (2 * π * I * (j : ℂ) * (x : ℂ))‖ :=
            norm_tsum_le_tsum_norm hsn
        _ = ∑' j : ℤ, ‖c n j‖ := tsum_congr fun j ↦ by
            rw [norm_mul, Complex.norm_exp,
              show (2 * π * I * (j : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
              Real.exp_zero, mul_one]
        _ ≤ C * R ^ n := hcbd_sum n
    calc _ ≤ (C * R ^ n) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n :=
          mul_le_mul_of_nonneg_right hf_le (by positivity)
      _ = C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n := by rw [mul_pow]; ring
  have hF_sum : Summable fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hτ).mul_left C)
    calc ∫ x, ‖F n x‖ ∂μ ≤ ∫ _x, C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n ∂μ :=
          integral_mono (hF_int n).norm (integrable_const _) (hF_bd n)
      _ = C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n := by simp [μ, Measure.real, Real.volume_Ioc]
  have htsum_pt : ∀ x : ℝ, ∑' n : ℕ, F n x =
      φ.1 τ (x : ℂ) * exp (-2 * π * I * (r : ℂ) * (x : ℂ)) := fun x ↦
    ((hq τ (x : ℂ)).mul_right _).tsum_eq
  have hterm : ∀ n : ℕ, ∫ x, F n x ∂μ = c n r * 𝕢 (1 : ℝ) (τ : ℂ) ^ n := fun n ↦ by
    let H : ℤ → ℝ → ℂ := fun j x ↦
      (c n j * exp (2 * π * I * (j : ℂ) * (x : ℂ)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) *
        exp (-2 * π * I * (r : ℂ) * (x : ℂ))
    have hH_int : ∀ j : ℤ, Integrable (H j) μ := fun j ↦
      (by dsimp only [H]; fun_prop : Continuous (H j)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hH_sum : Summable fun j : ℤ ↦ ∫ x, ‖H j x‖ ∂μ := by
      have hnorm : ∀ (j : ℤ) (x : ℝ), ‖H j x‖ = ‖c n j‖ * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n := fun j x ↦ by
        simp only [H, norm_mul, norm_pow, Complex.norm_exp,
          show (2 * π * I * (j : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
          show (-2 * π * I * (r : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
          Real.exp_zero, mul_one]
      simp_rw [hnorm]
      have hconst : ∀ j : ℤ, ∫ _x, ‖c n j‖ * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n ∂μ =
          ‖c n j‖ * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n := fun j ↦ by
        simp [μ, Measure.real, Real.volume_Ioc]
      simp_rw [hconst]
      exact (hcsum n).mul_right _
    have hH_pt : ∀ x : ℝ, ∑' j : ℤ, H j x = F n x := fun x ↦
      (((hf n (x : ℂ)).mul_right (𝕢 (1 : ℝ) (τ : ℂ) ^ n)).mul_right _).tsum_eq
    have hH_val : ∀ j : ℤ, ∫ x, H j x ∂μ =
        if j = r then c n r * 𝕢 (1 : ℝ) (τ : ℂ) ^ n else 0 := fun j ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hre : ∀ x : ℝ, H j x = (c n j * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) *
          exp (2 * π * I * ((j - r : ℤ) : ℂ) * (x : ℂ)) := fun x ↦ by
        calc H j x
            = (c n j * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) *
                (exp (2 * π * I * (j : ℂ) * (x : ℂ)) *
                  exp (-2 * π * I * (r : ℂ) * (x : ℂ))) := by simp only [H]; ring
          _ = (c n j * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) *
                exp (2 * π * I * ((j - r : ℤ) : ℂ) * (x : ℂ)) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      simp_rw [hre]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_zero_one]
      by_cases hjr : j = r
      · subst hjr; simp
      · simp [hjr, sub_eq_zero.not.mpr hjr]
    have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_sum
    simp_rw [hH_val, hH_pt] at h1
    rw [tsum_ite_eq] at h1
    exact h1.symm
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  simp_rw [hterm, htsum_pt] at h1
  exact h1.symm

private lemma shifted_powerSeries_eq_of_eq {u v : ℕ → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hu : ∀ n, ‖u n‖ ≤ C * R ^ n) (hv : ∀ n, ‖v n‖ ≤ C * R ^ n) (k : ℕ)
    (heq : ∀ τ : ℍ, R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 →
      ∑' n : ℕ, u n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n =
        𝕢 (1 : ℝ) (τ : ℂ) ^ k * ∑' n : ℕ, v n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) :
    (∀ n < k, u n = 0) ∧ (∀ n : ℕ, u (n + k) = v n) := by
  let b : ℕ → ℂ := fun n ↦ if k ≤ n then v (n - k) else 0
  have hb_bd : ∀ n : ℕ, ‖b n‖ ≤ C * R ^ n := fun n ↦ by
    simp only [b]; split_ifs with hkn
    · exact (hv (n - k)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (Nat.sub_le n k)) hC)
    · rw [norm_zero]; positivity
  have hub : u = b := by
    refine eq_of_powerSeries_eq_large_im hC hR hu hb_bd fun τ hτ ↦ ?_
    rw [heq τ hτ]
    have hsum_v : Summable fun n : ℕ ↦ v n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_mul, norm_pow]
        calc ‖v n‖ * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n ≤ (C * R ^ n) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n :=
              mul_le_mul_of_nonneg_right (hv n) (by positivity)
          _ = C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n := by rw [mul_pow]; ring)
        ((summable_geometric_of_lt_one (by positivity) hτ).mul_left C)).of_norm
    have hshift : HasSum (fun n : ℕ ↦ b n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
        (𝕢 (1 : ℝ) (τ : ℂ) ^ k * ∑' n : ℕ, v n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) := by
      rw [← hasSum_nat_add_iff' k]
      have hzero : ∑ i ∈ Finset.range k, b i * 𝕢 (1 : ℝ) (τ : ℂ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp only [b, Finset.mem_range] at hi ⊢
          simp only [show ¬ (k ≤ i) by omega, ite_false, zero_mul]
      rw [hzero, sub_zero]
      refine (hsum_v.hasSum.mul_left (𝕢 (1 : ℝ) (τ : ℂ) ^ k)).congr_fun fun n ↦ ?_
      simp only [b, show k ≤ n + k by omega, ite_true, Nat.add_sub_cancel, pow_add]; ring
    exact hshift.tsum_eq.symm
  exact ⟨fun n hlt ↦ by
    have h := congrFun hub n
    simp only [b, show ¬ (k ≤ n) by omega, ite_false] at h; exact h,
    fun n ↦ by
      have h := congrFun hub (n + k)
      simp only [b, show k ≤ n + k by omega, ite_true, Nat.add_sub_cancel] at h; exact h⟩

private lemma weakJacobiCoeffMap_shift_aux (m : ℕ) (φ : weakJacobiSubmodule m)
    (lam : ℤ) (l : ℤ) :
    let c := weakJacobiCoeffMap m φ
    let l' : ℤ := l + 2 * (m : ℤ) * lam
    let d : ℤ := lam * l + (m : ℤ) * lam ^ 2
    (∀ n : ℕ, (n : ℤ) + d < 0 → c n l = 0) ∧
    (∀ (n n' : ℕ), (n' : ℤ) = (n : ℤ) + d → c n' l' = c n l) := by
  intro c l' d
  have hφ := (mem_weakJacobiSubmodule_iff).mp φ.2
  obtain ⟨C, R, hC, hR, hcsum, hcbd_sum⟩ := weakJacobi_coeff_bound φ
  have hcbd : ∀ (r : ℤ) (n : ℕ), ‖c n r‖ ≤ C * R ^ n := fun r n ↦
    ((hcsum n).le_tsum r fun _ _ ↦ norm_nonneg _).trans (hcbd_sum n)
  have hcontour : ∀ τ : ℍ, R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 →
      ∑' n : ℕ, c n l * 𝕢 (1 : ℝ) (τ : ℂ) ^ n =
        𝕢 (1 : ℝ) (τ : ℂ) ^ (-d) * ∑' n : ℕ, c n l' * 𝕢 (1 : ℝ) (τ : ℂ) ^ n := by
    intro τ hτ
    rw [← integral_weakJacobi_eq_tsum φ hR hcsum hcbd_sum l τ hτ,
      ← integral_weakJacobi_eq_tsum φ hR hcsum hcbd_sum l' τ hτ]
    let g : ℂ → ℂ := fun z ↦ φ.1 τ z * exp (-2 * π * I * (l : ℂ) * z)
    have hg_diff : Differentiable ℂ g :=
      (((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.1 τ).mul (by fun_prop)
    have hg_per : ∀ z : ℂ, g (z + 1) = g z := fun z ↦ by
      have h1 := ((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.2.2.1 0 1 τ z
      simp only [Int.cast_zero, Int.cast_one, zero_mul, add_zero, zero_pow two_ne_zero,
        mul_zero, Complex.exp_zero, one_mul] at h1
      simp only [g, h1, mul_add, mul_one, Complex.exp_add]
      have hexp : exp (-2 * π * I * (l : ℂ)) = 1 := by
        rw [show -2 * π * I * (l : ℂ) = ((-l : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
          exp_int_mul_two_pi_mul_I]
      rw [hexp, mul_one]
    rw [← integral_periodic_shift hg_diff hg_per ((lam : ℂ) * (τ : ℂ))]
    have hshift : ∀ x : ℝ, g ((x : ℂ) + (lam : ℂ) * (τ : ℂ)) =
        𝕢 (1 : ℝ) (τ : ℂ) ^ (-d) * (φ.1 τ (x : ℂ) * exp (-2 * π * I * (l' : ℂ) * (x : ℂ))) := by
      intro x
      have hell := ((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.2.2.1 lam 0 τ (x : ℂ)
      simp only [Int.cast_zero, add_zero] at hell
      simp only [g, hell, Function.Periodic.qParam, Complex.ofReal_one, div_one,
        ← Complex.exp_int_mul]
      calc exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * (x : ℂ))) *
              φ.1 τ (x : ℂ) * exp (-2 * π * I * (l : ℂ) * ((x : ℂ) + (lam : ℂ) * (τ : ℂ)))
          = φ.1 τ (x : ℂ) * (exp (-2 * π * I * (m : ℂ) *
                ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * (x : ℂ))) *
              exp (-2 * π * I * (l : ℂ) * ((x : ℂ) + (lam : ℂ) * (τ : ℂ)))) := by ring
        _ = φ.1 τ (x : ℂ) * (exp (((-d : ℤ) : ℂ) * (2 * π * I * (τ : ℂ))) *
              exp (-2 * π * I * (l' : ℂ) * (x : ℂ))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; simp only [d, l']; push_cast; ring
        _ = exp (((-d : ℤ) : ℂ) * (2 * π * I * (τ : ℂ))) *
              (φ.1 τ (x : ℂ) * exp (-2 * π * I * (l' : ℂ) * (x : ℂ))) := by ring
    simp_rw [hshift, intervalIntegral.integral_const_mul]
  rcases le_or_gt 0 d with hd0 | hd0
  · set dN : ℕ := d.toNat with hdN_def
    have hd_eq : d = (dN : ℤ) := by omega
    have ⟨_, hsh⟩ := shifted_powerSeries_eq_of_eq hC hR (hcbd l') (hcbd l) dN fun τ hτ ↦ by
      have hqne := Function.Periodic.qParam_ne_zero (h := (1 : ℝ)) (τ : ℂ)
      have h1 := congrArg (fun t ↦ 𝕢 (1 : ℝ) (τ : ℂ) ^ dN * t) (hcontour τ hτ)
      rw [hd_eq, ← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero dN hqne),
        one_mul] at h1
      exact h1.symm
    exact ⟨fun n hlt ↦ by omega, fun n n' hnn' ↦ by
      rw [show n' = n + dN by omega]; exact hsh n⟩
  · set k : ℕ := (-d).toNat with hk_def
    have hdk : d = -(k : ℤ) := by omega
    have ⟨hzero, hsh⟩ := shifted_powerSeries_eq_of_eq hC hR (hcbd l) (hcbd l') k fun τ hτ ↦ by
      simpa [hdk, neg_neg, zpow_natCast] using hcontour τ hτ
    exact ⟨fun n hlt ↦ hzero n (by omega), fun n n' hnn' ↦ by
      rw [show n = n' + k by omega]; exact (hsh n').symm⟩

/-- Elliptic-shift invariance of Fourier coefficients: if `n' = n + lam * l + m * lam^2` then
$c(n', \ell + 2 m \lambda) = c(n, \ell)$. -/
theorem weakJacobiCoeffMap_shift (m : ℕ) (φ : weakJacobiSubmodule m)
    {n n' : ℕ} {l lam : ℤ} (h : (n' : ℤ) = (n : ℤ) + lam * l + (m : ℤ) * lam ^ 2) :
    weakJacobiCoeffMap m φ n' (l + 2 * (m : ℤ) * lam) = weakJacobiCoeffMap m φ n l :=
  (weakJacobiCoeffMap_shift_aux m φ lam l).2 n n' (by linarith)

/-- Vanishing of Fourier coefficients whose elliptic shift lands at a negative `q`-power:
if `n + lam * l + m * lam^2 < 0` then $c(n, \ell) = 0$. -/
theorem weakJacobiCoeffMap_eq_zero_of_shift_neg (m : ℕ) (φ : weakJacobiSubmodule m)
    {n : ℕ} {l lam : ℤ} (h : (n : ℤ) + lam * l + (m : ℤ) * lam ^ 2 < 0) :
    weakJacobiCoeffMap m φ n l = 0 :=
  (weakJacobiCoeffMap_shift_aux m φ lam l).1 n (by linarith)

end FourierSymmetries

/-! ### 2. Polar Injectivity -/

section PolarInjectivity

private lemma differentiableOn_finsetProd' {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert i s hi ih =>
    have heq : (fun z ↦ ∏ j ∈ insert i s, f j z) = fun z ↦ f i z * ∏ j ∈ s, f j z :=
      funext fun z ↦ Finset.prod_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma coeff_eq_zero_of_polar_all {m : ℕ} (hm : 1 ≤ m) (φ : weakJacobiSubmodule m)
    (hpol : ∀ p ∈ jacobiPolarIndexSet m, weakJacobiCoeffMap m φ p.1 p.2 = 0)
    (n : ℕ) (l : ℤ) (hlt : 4 * (m : ℤ) * (n : ℤ) < l ^ 2) :
    weakJacobiCoeffMap m φ n l = 0 := by
  have hmZ : (0 : ℤ) < 2 * (m : ℤ) := by omega
  let q : ℤ := (l + (m : ℤ)) / (2 * (m : ℤ))
  let r : ℤ := (l + (m : ℤ)) % (2 * (m : ℤ)) - (m : ℤ)
  have hlr : l + 2 * (m : ℤ) * (-q) = r := by
    have hdiv := Int.mul_ediv_add_emod (l + (m : ℤ)) (2 * (m : ℤ))
    dsimp only [q, r]; linarith
  have hr_ge : -(m : ℤ) ≤ r := by
    have := Int.emod_nonneg (l + (m : ℤ)) hmZ.ne'
    dsimp only [r]; omega
  have hr_lt : r < (m : ℤ) := by
    have := Int.emod_lt_of_pos (l + (m : ℤ)) hmZ
    dsimp only [r]; omega
  let n'Z : ℤ := (n : ℤ) + (-q) * l + (m : ℤ) * (-q) ^ 2
  have hdisc : 4 * (m : ℤ) * n'Z - r ^ 2 = 4 * (m : ℤ) * (n : ℤ) - l ^ 2 := by
    have hq_eq : r = l - 2 * (m : ℤ) * q := by linarith
    dsimp only [n'Z]; rw [hq_eq]; ring
  rcases lt_or_ge n'Z 0 with hneg | hnonneg
  · exact weakJacobiCoeffMap_eq_zero_of_shift_neg m φ hneg
  · lift n'Z to ℕ using hnonneg with n' hn'Z
    have hshift := weakJacobiCoeffMap_shift m φ (n := n) (n' := n') (l := l) (lam := -q) hn'Z
    rw [hlr] at hshift
    rw [← hshift]
    have hdisc' : 4 * (m : ℤ) * (n' : ℤ) - r ^ 2 < 0 := by linarith
    rcases lt_trichotomy r 0 with hr_neg | hr0 | hr_pos
    · exact hpol (n', r) ((mem_jacobiPolarIndexSet_iff hm).mpr ⟨hr_ge, by omega, hdisc'⟩)
    · rw [hr0] at hdisc'; exfalso; nlinarith
    · rw [← weakJacobiCoeffMap_neg m φ n' r]
      exact hpol (n', -r) ((mem_jacobiPolarIndexSet_iff hm).mpr
        ⟨by omega, by omega, by rwa [neg_sq]⟩)

private lemma torsion_factor_tendsto_zero {m : ℕ} (hm : 1 ≤ m) (φ : weakJacobiSubmodule m)
    (hhol : ∀ (n : ℕ) (l : ℤ), 4 * (m : ℤ) * (n : ℤ) < l ^ 2 → weakJacobiCoeffMap m φ n l = 0)
    {p : ℕ} (hp : Nat.Prime p) (hpm : 2 * m < p) {a b : ℕ} (ha1 : 1 ≤ a) (hap : a < p) :
    Tendsto (fun τ : ℍ ↦
      exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
        φ.1 τ (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (p : ℂ))) atImInfty (𝓝 0) := by
  set c := weakJacobiCoeffMap m φ
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp
    (isWeakJacobiExpansion_weakJacobiCoeffMap φ)
  obtain ⟨C, R, hC, hR, hcsum, hcbd_sum⟩ := weakJacobi_coeff_bound φ
  set r : ℝ := (a : ℝ) / (p : ℝ) with hr_def
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hr0 : 0 < r := by rw [hr_def]; positivity
  have hr1 : r < 1 := by rw [hr_def, div_lt_one hp_pos]; exact_mod_cast hap
  have hexp_pos : ∀ (n : ℕ) (l : ℤ), c n l ≠ 0 →
      (1 : ℝ) / (4 * (m : ℝ) * (p : ℝ) ^ 2) ≤ (n : ℝ) + r * (l : ℝ) + (m : ℝ) * r ^ 2 := by
    intro n l hne
    have hdisc : l ^ 2 ≤ 4 * (m : ℤ) * (n : ℤ) := by
      by_contra hlt; push Not at hlt; exact hne (hhol n l hlt)
    have hndiv : (p : ℤ) * l + 2 * (m : ℤ) * (a : ℤ) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ 2 * (m : ℤ) * (a : ℤ) := ⟨-l, by linarith⟩
      have hdvdN : p ∣ 2 * m * a := by exact_mod_cast hdvd
      rcases hp.dvd_mul.mp hdvdN with h2m | ha_dvd
      · exact absurd (Nat.le_of_dvd (by omega) h2m) (by omega)
      · exact absurd (Nat.le_of_dvd (by omega) ha_dvd) (by omega)
    have hsqZ : (1 : ℤ) ≤ ((p : ℤ) * l + 2 * (m : ℤ) * (a : ℤ)) ^ 2 := by
      have hpos : (0 : ℤ) < ((p : ℤ) * l + 2 * (m : ℤ) * (a : ℤ)) ^ 2 := sq_pos_of_ne_zero hndiv
      omega
    have hsqR : (1 : ℝ) ≤ ((p : ℝ) * (l : ℝ) + 2 * (m : ℝ) * (a : ℝ)) ^ 2 := by exact_mod_cast hsqZ
    have hdiscR : (l : ℝ) ^ 2 ≤ 4 * (m : ℝ) * (n : ℝ) := by exact_mod_cast hdisc
    have hid : (n : ℝ) + r * (l : ℝ) + (m : ℝ) * r ^ 2 =
        ((p : ℝ) ^ 2 * (4 * (m : ℝ) * (n : ℝ) - (l : ℝ) ^ 2) +
          ((p : ℝ) * (l : ℝ) + 2 * (m : ℝ) * (a : ℝ)) ^ 2) / (4 * (m : ℝ) * (p : ℝ) ^ 2) := by
      rw [hr_def]; field_simp [hp_pos.ne', (show (m : ℝ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0))]
      ring
    rw [hid]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hexp_lin : ∀ (n : ℕ) (l : ℤ), 16 * m ≤ n → c n l ≠ 0 →
      (n : ℝ) / 4 ≤ (n : ℝ) + r * (l : ℝ) + (m : ℝ) * r ^ 2 := by
    intro n l hn hne
    have hdisc : l ^ 2 ≤ 4 * (m : ℤ) * (n : ℤ) := by
      by_contra hlt; push Not at hlt; exact hne (hhol n l hlt)
    have hdiscR : (l : ℝ) ^ 2 ≤ 4 * (m : ℝ) * (n : ℝ) := by exact_mod_cast hdisc
    have hmn : 16 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hlr : -(r * (l : ℝ)) ≤ (n : ℝ) / 2 := by
      have hsq : (r * (l : ℝ)) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
        calc (r * (l : ℝ)) ^ 2 = r ^ 2 * (l : ℝ) ^ 2 := by ring
          _ ≤ 1 * (4 * (m : ℝ) * (n : ℝ)) :=
              mul_le_mul hr2 hdiscR (sq_nonneg _) zero_le_one
          _ ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (r * (l : ℝ) + (n : ℝ) / 2)]
    nlinarith
  set δ : ℝ := 1 / (4 * (m : ℝ) * (p : ℝ) ^ 2) with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have him_tend : Tendsto UpperHalfPlane.im atImInfty atTop :=
    Filter.tendsto_atTop.mpr fun A ↦ (UpperHalfPlane.atImInfty_mem _).mpr ⟨A, fun _ h ↦ h⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let g_bound : ℍ → ℝ := fun τ ↦
    (∑ n ∈ Finset.range (16 * m), C * R ^ n) * Real.exp (-2 * π * δ * τ.im) +
      2 * C * (R * Real.exp (-(π / 2) * τ.im)) ^ (16 * m)
  have hg_tend : Tendsto g_bound atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℍ ↦ Real.exp (-2 * π * δ * τ.im)) atImInfty (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Tendsto.const_mul_atTop_of_neg (r := -2 * π * δ) (by nlinarith [Real.pi_pos])
          tendsto_id).comp him_tend)
    have h2 : Tendsto (fun τ : ℍ ↦ Real.exp (-(π / 2) * τ.im)) atImInfty (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Tendsto.const_mul_atTop_of_neg (r := -(π / 2)) (by linarith [Real.pi_pos])
          tendsto_id).comp him_tend)
    have h3 : Tendsto (fun τ : ℍ ↦ 2 * C * (R * Real.exp (-(π / 2) * τ.im)) ^ (16 * m))
        atImInfty (𝓝 0) := by
      have hp0 := ((h2.const_mul R).pow (16 * m)).const_mul (2 * C)
      simpa [zero_pow (show 16 * m ≠ 0 by omega)] using hp0
    have h1' := h1.const_mul (∑ n ∈ Finset.range (16 * m), C * R ^ n)
    simpa only [mul_zero, add_zero] using h1'.add h3
  refine squeeze_zero_norm' (a := g_bound) ?_ hg_tend
  have hev : ∀ᶠ τ : ℍ in atImInfty, R * Real.exp (-(π / 2) * τ.im) < 1 / 2 := by
    have h2 : Tendsto (fun τ : ℍ ↦ R * Real.exp (-(π / 2) * τ.im)) atImInfty (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        ((Tendsto.const_mul_atTop_of_neg (r := -(π / 2)) (by linarith [Real.pi_pos])
          tendsto_id).comp him_tend)).const_mul R
    exact h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev] with τ hτ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  set z : ℂ := ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (p : ℂ)
  have hterm_norm : ∀ (n : ℕ) (l : ℤ),
      ‖exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
        (c n l * exp (2 * π * I * (l : ℂ) * z) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)‖ =
      ‖c n l‖ * Real.exp (-2 * π * ((n : ℝ) + r * (l : ℝ) + (m : ℝ) * r ^ 2) * τ.im) := by
    intro n l
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    have hmul : exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
        (c n l * exp (2 * π * I * (l : ℂ) * z) * exp ((n : ℂ) * (2 * π * I * (τ : ℂ)))) =
        c n l * exp (2 * π * I * (((n : ℂ) + ((a : ℂ) / (p : ℂ)) * (l : ℂ) +
          (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2) * (τ : ℂ) + (l : ℂ) * (b : ℂ) / (p : ℂ))) := by
      calc exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
              (c n l * exp (2 * π * I * (l : ℂ) * z) * exp ((n : ℂ) * (2 * π * I * (τ : ℂ))))
          = c n l * (exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
              (exp (2 * π * I * (l : ℂ) * z) * exp ((n : ℂ) * (2 * π * I * (τ : ℂ))))) := by ring
        _ = c n l * exp (2 * π * I * (((n : ℂ) + ((a : ℂ) / (p : ℂ)) * (l : ℂ) +
              (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2) * (τ : ℂ) + (l : ℂ) * (b : ℂ) / (p : ℂ))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; simp only [z]; ring
    rw [hmul, norm_mul, Complex.norm_exp]
    congr 2
    have hcast : ((n : ℂ) + ((a : ℂ) / (p : ℂ)) * (l : ℂ) +
        (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2) =
        (((n : ℝ) + r * (l : ℝ) + (m : ℝ) * r ^ 2 : ℝ) : ℂ) := by
      simp only [hr_def]; push_cast; rfl
    have hcast2 : (l : ℂ) * (b : ℂ) / (p : ℂ) = (((l : ℝ) * (b : ℝ) / (p : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hcast2]
    simp [Complex.mul_re, -Complex.ofReal_pow]; ring
  have hsum_term : HasSum (fun n : ℕ ↦
      exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
        (f n z * 𝕢 (1 : ℝ) (τ : ℂ) ^ n))
      (exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) * φ.1 τ z) :=
    (hq τ z).mul_left _
  let majorant : ℕ → ℝ := fun n ↦
    if n < 16 * m then (C * R ^ n) * Real.exp (-2 * π * δ * τ.im)
    else C * (R * Real.exp (-(π / 2) * τ.im)) ^ n
  have hmaj_bd : ∀ n : ℕ,
      ‖exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
        (f n z * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)‖ ≤ majorant n := fun n ↦ by
    have hfn_sum : HasSum (fun l : ℤ ↦
        exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
          (c n l * exp (2 * π * I * (l : ℂ) * z) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n))
        (exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
          (f n z * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)) :=
      ((hf n z).mul_right (𝕢 (1 : ℝ) (τ : ℂ) ^ n)).mul_left _
    rw [← hfn_sum.tsum_eq]
    have hpiτ : 0 < π * τ.im := mul_pos Real.pi_pos τ.im_pos
    simp only [majorant]
    split_ifs with hn
    · have hle_l : ∀ l : ℤ,
          ‖exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
            (c n l * exp (2 * π * I * (l : ℂ) * z) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)‖ ≤
          ‖c n l‖ * Real.exp (-2 * π * δ * τ.im) := fun l ↦ by
        rw [hterm_norm]
        by_cases h0 : c n l = 0
        · simp [h0]
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          have h1 := hexp_pos n l h0
          nlinarith
      have hsl := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_l ((hcsum n).mul_right _)
      calc ‖∑' l : ℤ, exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
              (c n l * exp (2 * π * I * (l : ℂ) * z) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)‖
          ≤ ∑' l : ℤ, ‖exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
              (c n l * exp (2 * π * I * (l : ℂ) * z) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)‖ :=
            norm_tsum_le_tsum_norm hsl
        _ ≤ ∑' l : ℤ, ‖c n l‖ * Real.exp (-2 * π * δ * τ.im) :=
            hsl.tsum_le_tsum hle_l ((hcsum n).mul_right _)
        _ = (∑' l : ℤ, ‖c n l‖) * Real.exp (-2 * π * δ * τ.im) := tsum_mul_right
        _ ≤ (C * R ^ n) * Real.exp (-2 * π * δ * τ.im) :=
            mul_le_mul_of_nonneg_right (hcbd_sum n) (Real.exp_pos _).le
    · have hge : 16 * m ≤ n := Nat.le_of_not_lt hn
      have hle_l : ∀ l : ℤ,
          ‖exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
            (c n l * exp (2 * π * I * (l : ℂ) * z) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)‖ ≤
          ‖c n l‖ * Real.exp (-(π / 2) * τ.im) ^ n := fun l ↦ by
        rw [hterm_norm]
        by_cases h0 : c n l = 0
        · simp [h0]
        · rw [← Real.exp_nat_mul]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          have h1 := hexp_lin n l hge h0
          nlinarith
      have hsl := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_l ((hcsum n).mul_right _)
      calc ‖∑' l : ℤ, exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
              (c n l * exp (2 * π * I * (l : ℂ) * z) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)‖
          ≤ ∑' l : ℤ, ‖exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
              (c n l * exp (2 * π * I * (l : ℂ) * z) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)‖ :=
            norm_tsum_le_tsum_norm hsl
        _ ≤ ∑' l : ℤ, ‖c n l‖ * Real.exp (-(π / 2) * τ.im) ^ n :=
            hsl.tsum_le_tsum hle_l ((hcsum n).mul_right _)
        _ = (∑' l : ℤ, ‖c n l‖) * Real.exp (-(π / 2) * τ.im) ^ n := tsum_mul_right
        _ ≤ (C * R ^ n) * Real.exp (-(π / 2) * τ.im) ^ n :=
            mul_le_mul_of_nonneg_right (hcbd_sum n) (by positivity)
        _ = C * (R * Real.exp (-(π / 2) * τ.im)) ^ n := by rw [mul_pow]; ring
  have hmaj_sum : Summable majorant := by
    rw [← summable_nat_add_iff (16 * m)]
    have htail : (fun k : ℕ ↦ majorant (k + 16 * m)) =
        fun k ↦ (C * (R * Real.exp (-(π / 2) * τ.im)) ^ (16 * m)) *
          (R * Real.exp (-(π / 2) * τ.im)) ^ k := funext fun k ↦ by
      simp only [majorant, show ¬ (k + 16 * m < 16 * m) by omega, ite_false, pow_add]; ring
    rw [htail]
    exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj_bd hmaj_sum
  calc ‖exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) * φ.1 τ z‖
      ≤ ∑' n : ℕ, ‖exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
          (f n z * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)‖ := by
        rw [← hsum_term.tsum_eq]; exact norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, majorant n := hsn.tsum_le_tsum hmaj_bd hmaj_sum
    _ = (∑ n ∈ Finset.range (16 * m), majorant n) + ∑' k : ℕ, majorant (k + 16 * m) :=
        (hmaj_sum.sum_add_tsum_nat_add (16 * m)).symm
    _ ≤ g_bound τ := by
        have hhead : ∑ n ∈ Finset.range (16 * m), majorant n =
            (∑ n ∈ Finset.range (16 * m), C * R ^ n) * Real.exp (-2 * π * δ * τ.im) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun n hn ↦ by
            simp only [majorant, Finset.mem_range.mp hn, ite_true]
        have htail : ∑' k : ℕ, majorant (k + 16 * m) ≤
            2 * C * (R * Real.exp (-(π / 2) * τ.im)) ^ (16 * m) := by
          have hrew : (fun k : ℕ ↦ majorant (k + 16 * m)) =
              fun k ↦ (C * (R * Real.exp (-(π / 2) * τ.im)) ^ (16 * m)) *
                (R * Real.exp (-(π / 2) * τ.im)) ^ k := funext fun k ↦ by
            simp only [majorant, show ¬ (k + 16 * m < 16 * m) by omega, ite_false, pow_add]; ring
          rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
          have hinv : (1 - R * Real.exp (-(π / 2) * τ.im))⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          calc (C * (R * Real.exp (-(π / 2) * τ.im)) ^ (16 * m)) *
                (1 - R * Real.exp (-(π / 2) * τ.im))⁻¹
              ≤ (C * (R * Real.exp (-(π / 2) * τ.im)) ^ (16 * m)) * 2 :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 2 * C * (R * Real.exp (-(π / 2) * τ.im)) ^ (16 * m) := by ring
        rw [hhead]; simp only [g_bound]; linarith

/-- **Polar injectivity** for weight-`0` weak Jacobi forms of index `m ≥ 1`: if all polar Fourier
coefficients `(n, l) ∈ jacobiPolarIndexSet m` vanish, then `φ = 0`. -/
theorem weakJacobiSubmodule_eq_zero_of_polar_vanish {m : ℕ} (hm : 1 ≤ m)
    (φ : weakJacobiSubmodule m)
    (hpol : ∀ p ∈ jacobiPolarIndexSet m, weakJacobiCoeffMap m φ p.1 p.2 = 0) :
    φ = 0 := by
  have hφ := (mem_weakJacobiSubmodule_iff).mp φ.2
  have hhol : ∀ (n : ℕ) (l : ℤ), 4 * (m : ℤ) * (n : ℤ) < l ^ 2 →
      weakJacobiCoeffMap m φ n l = 0 := coeff_eq_zero_of_polar_all hm φ hpol
  have htorsion_zero : ∀ {p : ℕ}, Nat.Prime p → 2 * m < p → ∀ τ : ℍ,
      ∃ a b : Fin p, (a.1 ≠ 0 ∨ b.1 ≠ 0) ∧
        φ.1 τ (((a.1 : ℂ) * (τ : ℂ) + (b.1 : ℂ)) / (p : ℂ)) = 0 := by
    intro p hp hpm
    have hp_pos : (0 : ℂ) ≠ (p : ℂ) := by exact_mod_cast hp.ne_zero.symm
    let Iset : Finset (Fin p × Fin p) := Finset.univ.filter fun ab ↦ ab.1.1 ≠ 0 ∨ ab.2.1 ≠ 0
    let ψ : ℤ → ℤ → ℍ → ℂ := fun a b τ ↦
      exp (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) *
        φ.1 τ (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (p : ℂ))
    have hψ_b_shift : ∀ (a b k : ℤ) (τ : ℍ), ψ a (b + k * (p : ℤ)) τ = ψ a b τ := fun a b k τ ↦ by
      simp only [ψ]
      congr 1
      have harg : ((a : ℂ) * (τ : ℂ) + ((b + k * (p : ℤ) : ℤ) : ℂ)) / (p : ℂ) =
          ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (p : ℂ) + (0 : ℤ) * (τ : ℂ) + (k : ℂ) := by
        push_cast; field_simp [hp_pos.symm]; ring
      rw [harg, ((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.2.2.1 0 k τ]
      simp
    have hψ_S : ∀ (a b : ℤ) (τ : ℍ),
        ψ a b (ModularGroup.S • τ) ^ (p ^ 2) = ψ b (-a) τ ^ (p ^ 2) := fun a b τ ↦ by
      have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
      have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
        rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]
      have hS10 : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by simp [ModularGroup.S]
      have hS11 : ((ModularGroup.S 1 1 : ℤ) : ℂ) = 0 := by simp [ModularGroup.S]
      have hmod := ((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.2.1 ModularGroup.S τ
        (((b : ℂ) * (τ : ℂ) + ((-a : ℤ) : ℂ)) / (p : ℂ))
      rw [hS10, hS11, one_mul, add_zero, mul_one] at hmod
      have harg : ((a : ℂ) * (-1 / (τ : ℂ)) + (b : ℂ)) / (p : ℂ) =
          (((b : ℂ) * (τ : ℂ) + ((-a : ℤ) : ℂ)) / (p : ℂ)) / (τ : ℂ) := by
        push_cast; field_simp [hτ0, hp_pos.symm]; ring
      simp only [ψ]
      rw [hScoe, harg, hmod, ← mul_assoc, ← Complex.exp_add, mul_pow, mul_pow,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      have hdiff : ((p ^ 2 : ℕ) : ℂ) * (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 *
              (-1 / (τ : ℂ)) +
            2 * π * I * (m : ℂ) * (((b : ℂ) * (τ : ℂ) + ((-a : ℤ) : ℂ)) / (p : ℂ)) ^ 2 /
              (τ : ℂ)) =
          ((p ^ 2 : ℕ) : ℂ) * (2 * π * I * (m : ℂ) * ((b : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) +
            (((-2 * (m : ℤ) * a * b : ℤ) : ℂ) * (2 * π * I)) := by
        push_cast; field_simp [hτ0, hp_pos.symm]; ring
      rw [hdiff, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    have hψ_T : ∀ (a b : ℤ) (τ : ℍ),
        ψ a b (ModularGroup.T • τ) ^ (p ^ 2) = ψ a (a + b) τ ^ (p ^ 2) := fun a b τ ↦ by
      have hTcoe : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
        rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, ofReal_one, add_comm]
      have hT10 : ((ModularGroup.T 1 0 : ℤ) : ℂ) = 0 := by simp [ModularGroup.T]
      have hT11 : ((ModularGroup.T 1 1 : ℤ) : ℂ) = 1 := by simp [ModularGroup.T]
      have hmod := ((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.2.1 ModularGroup.T τ
        (((a : ℂ) * (τ : ℂ) + ((a + b : ℤ) : ℂ)) / (p : ℂ))
      rw [hT10, hT11] at hmod
      simp only [zero_mul, zero_add, div_one, mul_zero, Complex.exp_zero, one_mul] at hmod
      have harg : ((a : ℂ) * ((τ : ℂ) + 1) + (b : ℂ)) / (p : ℂ) =
          ((a : ℂ) * (τ : ℂ) + ((a + b : ℤ) : ℂ)) / (p : ℂ) := by push_cast; ring
      simp only [ψ]
      rw [hTcoe, harg, hmod, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      have hdiff : ((p ^ 2 : ℕ) : ℂ) *
            (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * ((τ : ℂ) + 1)) =
          ((p ^ 2 : ℕ) : ℂ) * (2 * π * I * (m : ℂ) * ((a : ℂ) / (p : ℂ)) ^ 2 * (τ : ℂ)) +
            (((m : ℤ) * a ^ 2 : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; field_simp [hp_pos.symm]
      rw [hdiff, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    let Φ : ℍ → ℂ := fun τ ↦ ∏ ab ∈ Iset, ψ ab.1.1 ab.2.1 τ ^ (p ^ 2)
    have hΦ_S : Φ ∣[(0 : ℤ)] ModularGroup.S = Φ := by
      ext τ
      simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, Φ]
      let σ : Fin p × Fin p → Fin p × Fin p := fun ab ↦
        (ab.2, ⟨(p - ab.1.1) % p, Nat.mod_lt _ hp.pos⟩)
      refine (Finset.prod_congr rfl fun ab _ ↦ ?_).trans
        (Finset.prod_bij (fun ab _ ↦ σ ab) ?_ ?_ ?_ fun _ _ ↦ rfl)
      · rw [hψ_S]
        have hmod : (-((ab.1.1 : ℕ) : ℤ)) =
            (((p - ab.1.1) % p : ℕ) : ℤ) + (-(if ab.1.1 = 0 then 0 else 1) : ℤ) * (p : ℤ) := by
          by_cases h0 : ab.1.1 = 0
          · simp [h0]
          · have hlt : p - ab.1.1 < p := by omega
            simp only [h0, ite_false, Nat.mod_eq_of_lt hlt]
            have hle : ab.1.1 ≤ p := ab.1.2.le
            omega
        rw [hmod, hψ_b_shift]
      · intro ab hab
        simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and, σ] at hab ⊢
        rcases hab with h1 | h2
        · right
          have hlt : p - ab.1.1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
        · left; exact h2
      · intro ab₁ _ ab₂ _ hEq
        have h2 : ab₁.2 = ab₂.2 := by simpa [σ] using congrArg Prod.fst hEq
        have h1' : (p - ab₁.1.1) % p = (p - ab₂.1.1) % p := by
          simpa [σ] using congrArg (fun x : Fin p × Fin p ↦ x.2.1) hEq
        have h1 : ab₁.1 = ab₂.1 := by
          ext
          by_cases ha1 : ab₁.1.1 = 0 <;> by_cases ha2 : ab₂.1.1 = 0
          · omega
          · rw [ha1, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : p - ab₂.1.1 < p)] at h1'; omega
          · rw [ha2, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : p - ab₁.1.1 < p)] at h1'; omega
          · rw [Nat.mod_eq_of_lt (by omega : p - ab₁.1.1 < p),
              Nat.mod_eq_of_lt (by omega : p - ab₂.1.1 < p)] at h1'; omega
        exact Prod.ext h1 h2
      · intro cd hcd
        refine ⟨(⟨(p - cd.2.1) % p, Nat.mod_lt _ hp.pos⟩, cd.1), ?_, ?_⟩
        · simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and] at hcd ⊢
          rcases hcd with h1 | h2
          · right; exact h1
          · left; rw [Nat.mod_eq_of_lt (by omega : p - cd.2.1 < p)]; omega
        · ext
          · rfl
          · dsimp only [σ]
            by_cases h0 : cd.2.1 = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : p - cd.2.1 < p),
                Nat.sub_sub_self cd.2.2.le, Nat.mod_eq_of_lt cd.2.2]
    have hΦ_T : Φ ∣[(0 : ℤ)] ModularGroup.T = Φ := by
      ext τ
      simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, Φ]
      let σ : Fin p × Fin p → Fin p × Fin p := fun ab ↦
        (ab.1, ⟨(ab.1.1 + ab.2.1) % p, Nat.mod_lt _ hp.pos⟩)
      refine (Finset.prod_congr rfl fun ab _ ↦ ?_).trans
        (Finset.prod_bij (fun ab _ ↦ σ ab) ?_ ?_ ?_ fun _ _ ↦ rfl)
      · rw [hψ_T]
        have hmod : ((ab.1.1 : ℕ) : ℤ) + ((ab.2.1 : ℕ) : ℤ) =
            (((ab.1.1 + ab.2.1) % p : ℕ) : ℤ) + (((ab.1.1 + ab.2.1) / p : ℕ) : ℤ) * (p : ℤ) := by
          have h1 : ab.1.1 + ab.2.1 = (ab.1.1 + ab.2.1) % p + ((ab.1.1 + ab.2.1) / p) * p := by
            linarith [Nat.mod_add_div (ab.1.1 + ab.2.1) p, mul_comm p ((ab.1.1 + ab.2.1) / p)]
          exact_mod_cast h1
        rw [hmod, hψ_b_shift]
      · intro ab hab
        simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and, σ] at hab ⊢
        by_cases ha : ab.1.1 = 0
        · right; rw [ha, zero_add, Nat.mod_eq_of_lt ab.2.2]
          exact hab.resolve_left (not_not.mpr ha)
        · left; exact ha
      · intro ab₁ _ ab₂ _ hEq
        have h1 : ab₁.1 = ab₂.1 := by simpa [σ] using congrArg Prod.fst hEq
        have h2' : (ab₁.1.1 + ab₁.2.1) % p = (ab₂.1.1 + ab₂.2.1) % p := by
          simpa [σ] using congrArg (fun x : Fin p × Fin p ↦ x.2.1) hEq
        rw [h1] at h2'
        have h2 : ab₁.2 = ab₂.2 := by
          ext
          have hlt1 := ab₁.2.2; have hlt2 := ab₂.2.2
          have hmod1 := Nat.div_add_mod (ab₂.1.1 + ab₁.2.1) p
          have hmod2 := Nat.div_add_mod (ab₂.1.1 + ab₂.2.1) p
          have hd1 : (ab₂.1.1 + ab₁.2.1) / p ≤ 1 := by
            rw [Nat.div_le_iff_le_mul_add_pred hp.pos]; omega
          have hd2 : (ab₂.1.1 + ab₂.2.1) / p ≤ 1 := by
            rw [Nat.div_le_iff_le_mul_add_pred hp.pos]; omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with h | h <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd2 with h' | h' <;>
            simp [h, h'] at hmod1 hmod2 <;> omega
        exact Prod.ext h1 h2
      · intro cd hcd
        refine ⟨(cd.1, ⟨(p + cd.2.1 - cd.1.1) % p, Nat.mod_lt _ hp.pos⟩), ?_, ?_⟩
        · simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and] at hcd ⊢
          by_cases ha : cd.1.1 = 0
          · right; rw [ha, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt cd.2.2]
            exact hcd.resolve_left (not_not.mpr ha)
          · left; exact ha
        · ext
          · rfl
          · dsimp only [σ]
            rw [Nat.add_mod cd.1.1, Nat.mod_mod, ← Nat.add_mod,
              show cd.1.1 + (p + cd.2.1 - cd.1.1) = p + cd.2.1 by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt cd.2.2]
    have hΦ_holo : MDiff Φ := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      refine differentiableOn_finsetProd' Iset fun ab _ ↦ DifferentiableOn.pow ?_ (p ^ 2)
      have hexp : DifferentiableOn ℂ (fun τ : ℂ ↦
          exp (2 * π * I * (m : ℂ) * ((ab.1.1 : ℂ) / (p : ℂ)) ^ 2 * τ)) {τ : ℂ | 0 < τ.im} := by
        fun_prop
      have hφ_line : DifferentiableOn ℂ (fun τ : ℂ ↦
          φ.1 (UpperHalfPlane.ofComplex τ) (((ab.1.1 : ℂ) / (p : ℂ)) * τ +
            ((ab.2.1 : ℂ) / (p : ℂ)))) {τ : ℂ | 0 < τ.im} := by
        have hdecomp : φ.1 = (eichlerZagierMap m (weakJacobiEquiv m φ)).1 := by
          rw [eichlerZagierMap_weakJacobiEquiv]
        rw [hdecomp]
        simp_rw [eichlerZagierMap_apply]
        refine DifferentiableOn.fun_sum fun j _ ↦ ?_
        have hg_j : DifferentiableOn ℂ (fun τ : ℂ ↦
            weakJacobiEquiv m φ j (UpperHalfPlane.ofComplex τ)) {τ : ℂ | 0 < τ.im} :=
          UpperHalfPlane.mdifferentiable_iff.mp (weakJacobiEquiv m φ j).holo'
        exact (hg_j.mul ((differentiableOn_jacobiPhiNegTwo_line _ _).pow (j : ℕ))).mul
          ((differentiableOn_jacobiPhiZero_line _ _).pow (m - (j : ℕ)))
      refine (hexp.mul hφ_line).congr fun τ hτ ↦ ?_
      have hof : (UpperHalfPlane.ofComplex τ : ℂ) = τ :=
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hτ)
      simp only [ψ, hof, Pi.mul_apply, Int.cast_natCast]; congr 2; rw [add_div, mul_div_right_comm]
    have hΦ_tend : Tendsto Φ atImInfty (𝓝 0) := by
      have hfac_tend : ∀ ab ∈ Iset, ∃ L : ℂ,
          Tendsto (fun τ : ℍ ↦ ψ ab.1.1 ab.2.1 τ ^ (p ^ 2)) atImInfty (𝓝 L) := fun ab hab ↦ by
        by_cases ha0 : ab.1.1 = 0
        · obtain ⟨c, hc⟩ := ((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.2.2.2
          obtain ⟨f, _, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp hc
          refine ⟨(f 0 ((ab.2.1 : ℂ) / (p : ℂ))) ^ (p ^ 2), ?_⟩
          have h := (tendsto_of_hasSum_qParam fun τ ↦ hq τ ((ab.2.1 : ℂ) / (p : ℂ))).pow (p ^ 2)
          refine h.congr fun τ ↦ ?_
          simp [ψ, ha0]
        · refine ⟨0, ?_⟩
          have h := (torsion_factor_tendsto_zero hm φ hhol hp hpm
            (Nat.pos_of_ne_zero ha0) ab.1.2 (b := ab.2.1)).pow (p ^ 2)
          simpa [ψ, zero_pow (pow_ne_zero 2 hp.ne_zero)] using h
      have h10_mem : (⟨1, hp.one_lt⟩, ⟨0, hp.pos⟩) ∈ Iset := by simp [Iset]
      have h10_zero : Tendsto (fun τ : ℍ ↦ ψ 1 0 τ ^ (p ^ 2)) atImInfty (𝓝 0) := by
        have h := (torsion_factor_tendsto_zero hm φ hhol hp hpm le_rfl hp.one_lt (b := 0)).pow
          (p ^ 2)
        simpa [ψ, zero_pow (pow_ne_zero 2 hp.ne_zero)] using h
      have hrest : ∃ L : ℂ, Tendsto (fun τ : ℍ ↦
          ∏ ab ∈ Iset.erase (⟨1, hp.one_lt⟩, ⟨0, hp.pos⟩), ψ ab.1.1 ab.2.1 τ ^ (p ^ 2))
          atImInfty (𝓝 L) := by
        choose L hL using fun ab : Iset ↦ hfac_tend ab.1 ab.2
        have hprod := tendsto_finsetProd (Iset.erase (⟨1, hp.one_lt⟩, ⟨0, hp.pos⟩))
          (f := fun ab τ ↦ ψ ab.1.1 ab.2.1 τ ^ (p ^ 2))
          (a := fun ab ↦ if h : ab ∈ Iset then L ⟨ab, h⟩ else 0) fun ab hab ↦ by
            have hm' := Finset.mem_of_mem_erase hab
            simpa only [hm', ↓reduceDIte] using hL ⟨ab, hm'⟩
        exact ⟨_, hprod⟩
      obtain ⟨L, hL⟩ := hrest
      have hmul : Tendsto (fun τ : ℍ ↦ ψ 1 0 τ ^ (p ^ 2) *
          ∏ ab ∈ Iset.erase (⟨1, hp.one_lt⟩, ⟨0, hp.pos⟩), ψ ab.1.1 ab.2.1 τ ^ (p ^ 2))
          atImInfty (𝓝 0) := by simpa using h10_zero.mul hL
      refine hmul.congr fun τ ↦ ?_
      simpa only [Φ, Nat.cast_one, Nat.cast_zero] using
        Finset.mul_prod_erase Iset (fun ab ↦ ψ ab.1.1 ab.2.1 τ ^ (p ^ 2)) h10_mem
    let ΦMF : ModularForm 𝒮ℒ 0 :=
      { toFun := Φ
        slash_action_eq' := fun γ hγ ↦ by
          obtain ⟨γ', rfl⟩ := hγ
          exact SlashInvariantForm.slash_action_generators_SL2Z hΦ_S hΦ_T γ'
        holo' := hΦ_holo
        bdd_at_cusps' := fun {c} hc ↦ by
          rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
          intro γ _
          rw [SlashInvariantForm.slash_action_generators_SL2Z hΦ_S hΦ_T γ]
          exact isBoundedAtImInfty_of_tendsto hΦ_tend }
    obtain ⟨C0, hC0⟩ := ModularFormClass.levelOne_weight_zero_const ΦMF
    have hC0_zero : C0 = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun τ ↦ (congrFun hC0 τ).symm) hΦ_tend
    intro τ
    have hΦ0 : Φ τ = 0 := by
      have h1 : Φ τ = C0 := congrFun hC0 τ
      rwa [hC0_zero] at h1
    obtain ⟨ab, hab, hab0⟩ := Finset.prod_eq_zero_iff.mp hΦ0
    have hψ0 : ψ ab.1.1 ab.2.1 τ = 0 := eq_zero_of_pow_eq_zero hab0
    have hφ0 : φ.1 τ (((ab.1.1 : ℂ) * (τ : ℂ) + (ab.2.1 : ℂ)) / (p : ℂ)) = 0 :=
      (mul_eq_zero.mp hψ0).resolve_left (exp_ne_zero _)
    exact ⟨ab.1, ab.2, (Finset.mem_filter.mp hab).2, hφ0⟩
  ext τ z
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
  let Pseq : ℕ → ℕ := Nat.rec (Nat.find (Nat.exists_infinite_primes (2 * m + 1)))
    fun _ prev ↦ Nat.find (Nat.exists_infinite_primes (prev + 1))
  have hP_prime : ∀ k : ℕ, Nat.Prime (Pseq k) := fun k ↦ by
    cases k with
    | zero => exact (Nat.find_spec (Nat.exists_infinite_primes (2 * m + 1))).2
    | succ k => exact (Nat.find_spec (Nat.exists_infinite_primes (Pseq k + 1))).2
  have hP_strict : StrictMono Pseq := strictMono_nat_of_lt_succ fun k ↦ by
    have := (Nat.find_spec (Nat.exists_infinite_primes (Pseq k + 1))).1
    change Pseq k < Nat.find (Nat.exists_infinite_primes (Pseq k + 1))
    omega
  have hP_gt : ∀ k : ℕ, 2 * m < Pseq k := fun k ↦ by
    have h0 : 2 * m + 1 ≤ Pseq 0 := (Nat.find_spec (Nat.exists_infinite_primes (2 * m + 1))).1
    have hle : Pseq 0 ≤ Pseq k := hP_strict.monotone (Nat.zero_le k)
    omega
  choose a b hab_ne hab_zero using fun k : ℕ ↦ htorsion_zero (hP_prime k) (hP_gt k) τ
  let zseq : ℕ → ℂ := fun k ↦
    (((a k).1 : ℂ) * (τ : ℂ) + ((b k).1 : ℂ)) / Nat.cast (R := ℂ) (Pseq k)
  have hz_inj : Function.Injective zseq := fun j k hjk ↦ by
    by_contra hne
    have hp_ne : Pseq j ≠ Pseq k := fun h ↦ hne (hP_strict.injective h)
    have him : (zseq j).im = (zseq k).im := congrArg Complex.im hjk
    have hpj : (Pseq j : ℝ) ≠ 0 := by exact_mod_cast (hP_prime j).ne_zero
    have hpk : (Pseq k : ℝ) ≠ 0 := by exact_mod_cast (hP_prime k).ne_zero
    have him_eq : ((a j).1 : ℝ) / (Pseq j : ℝ) * τ.im = ((a k).1 : ℝ) / (Pseq k : ℝ) * τ.im := by
      have h1 : ∀ i : ℕ, (zseq i).im = ((a i).1 : ℝ) / (Pseq i : ℝ) * τ.im := fun i ↦ by
        simp only [zseq, div_eq_mul_inv,
          show (Nat.cast (R := ℂ) (Pseq i))⁻¹ = (((Pseq i : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_im, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
          Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im, zero_mul, add_zero,
          mul_zero]; ring
      exact (h1 j).symm.trans (him.trans (h1 k))
    have ha_rat : ((a j).1 : ℝ) / (Pseq j : ℝ) = ((a k).1 : ℝ) / (Pseq k : ℝ) :=
      mul_right_cancel₀ τ.im_pos.ne' him_eq
    have ha_mul : (a j).1 * Pseq k = (a k).1 * Pseq j := by
      exact_mod_cast (div_eq_div_iff hpj hpk).mp ha_rat
    have ha_zero_j : (a j).1 = 0 := by
      have hdvd : Pseq j ∣ (a j).1 * Pseq k := ⟨(a k).1, by linarith⟩
      rcases (hP_prime j).dvd_mul.mp hdvd with h1 | h2
      · by_contra hpos
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) h1) (not_le.mpr (a j).2)
      · exact absurd (((Nat.prime_dvd_prime_iff_eq (hP_prime j) (hP_prime k)).mp h2)) hp_ne
    have ha_zero_k : (a k).1 = 0 := by
      rw [ha_zero_j, zero_mul] at ha_mul
      exact (mul_eq_zero.mp ha_mul.symm).resolve_right (hP_prime j).ne_zero
    have hre : (zseq j).re = (zseq k).re := congrArg Complex.re hjk
    have hb_rat : ((b j).1 : ℝ) / (Pseq j : ℝ) = ((b k).1 : ℝ) / (Pseq k : ℝ) := by
      have h1 : ∀ i : ℕ, (a i).1 = 0 → (zseq i).re = ((b i).1 : ℝ) / (Pseq i : ℝ) := fun i hi ↦ by
        simp only [zseq, hi, Nat.cast_zero, zero_mul, zero_add, div_eq_mul_inv,
          show (Nat.cast (R := ℂ) (Pseq i))⁻¹ = (((Pseq i : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      exact (h1 j ha_zero_j).symm.trans (hre.trans (h1 k ha_zero_k))
    have hb_mul : (b j).1 * Pseq k = (b k).1 * Pseq j := by
      exact_mod_cast (div_eq_div_iff hpj hpk).mp hb_rat
    have hb_zero_j : (b j).1 = 0 := by
      have hdvd : Pseq j ∣ (b j).1 * Pseq k := ⟨(b k).1, by linarith⟩
      rcases (hP_prime j).dvd_mul.mp hdvd with h1 | h2
      · by_contra hpos
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) h1) (not_le.mpr (b j).2)
      · exact absurd (((Nat.prime_dvd_prime_iff_eq (hP_prime j) (hP_prime k)).mp h2)) hp_ne
    exact (hab_ne j).elim (fun h ↦ h ha_zero_j) (fun h ↦ h hb_zero_j)
  let K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)).continuousOn
  have hz_mem : ∀ k : ℕ, zseq k ∈ K := fun k ↦ by
    refine ⟨(((a k).1 : ℝ) / (Pseq k : ℝ), ((b k).1 : ℝ) / (Pseq k : ℝ)),
      ⟨⟨by positivity, (div_le_one (by exact_mod_cast (hP_prime k).pos)).mpr
        (by exact_mod_cast (a k).2.le)⟩,
       ⟨by positivity, (div_le_one (by exact_mod_cast (hP_prime k).pos)).mpr
        (by exact_mod_cast (b k).2.le)⟩⟩, ?_⟩
    simp only [zseq]; push_cast; ring
  have hle_K : Filter.map zseq atTop ≤ 𝓟 K :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hz_mem))
  obtain ⟨z₀, _, hcp⟩ := hK.exists_clusterPt hle_K
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, φ.1 τ w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    rw [ClusterPt, Filter.neBot_iff] at hcp
    have hinf : ∀ N : ℕ, ∃ k ≥ N, zseq k ∈ V := fun N ↦ by
      have hmem : V ∩ zseq '' Set.Ici N ∈ 𝓝 z₀ ⊓ Filter.map zseq atTop :=
        Filter.inter_mem_inf hV (Filter.mem_map.mpr
          (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ⟨k, hk, rfl⟩⟩))
      have hne : (V ∩ zseq '' Set.Ici N).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hmem
        exact hcp (Filter.empty_mem_iff_bot.mp hmem)
      obtain ⟨w, hwV, k, hkN, rfl⟩ := hne
      exact ⟨k, hkN, hwV⟩
    obtain ⟨k₁, _, hk₁V⟩ := hinf 0
    obtain ⟨k₂, hk₂, hk₂V⟩ := hinf (k₁ + 1)
    have hzero : ∀ k : ℕ, φ.1 τ (zseq k) = 0 := fun k ↦ hab_zero k
    by_cases h1 : zseq k₁ = z₀
    · have h2 : zseq k₂ ≠ z₀ := fun h ↦ by
        have := hz_inj (h.trans h1.symm); omega
      exact ⟨zseq k₂, hVU ⟨hk₂V, h2⟩, hzero k₂⟩
    · exact ⟨zseq k₁, hVU ⟨hk₁V, h1⟩, hzero k₁⟩
  have han : AnalyticOnNhd ℂ (φ.1 τ) Set.univ :=
    (((isWeakJacobiFormZero_iff m φ.1).mp hφ).2.1 τ).differentiableOn.analyticOnNhd isOpen_univ
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z₀) hfreq (Set.mem_univ z)

end PolarInjectivity

/-! ### 3. Closed-Form Dimension Formula -/

section DimensionFormula

/-- Closed-form dimension of the space of weight-`0`, index-`m` weak Jacobi forms:
`Module.finrank ℂ (weakJacobiSubmodule m) = weakJacobiDimNat m = (m^2 + 6 * m) / 12 + 1`. -/
theorem finrank_weakJacobiSubmodule_eq_weakJacobiDimNat (m : ℕ) :
    Module.finrank ℂ (weakJacobiSubmodule m) = weakJacobiDimNat m :=
  finrank_weakJacobiSubmodule m

end DimensionFormula

end TauCeti
