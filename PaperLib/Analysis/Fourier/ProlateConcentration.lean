/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.ProlateSpheroidal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Asymptotic Slepian Prolate Eigenvalue Concentration Bounds

Explicit non-asymptotic lower and upper bounds for `Fourier.prolateMaxEigenvalue N hN W` at
half-bandwidths `W = (2 K + 1) / (2 N)`.

## Main declarations

* `Fourier.cos_div_cos_ge_cosh_sqrt`, `Fourier.abs_eval_chebyshevT_le_one`,
  `Fourier.half_exp_le_eval_chebyshevT`.
* `Fourier.chebyshevTrigCoeffs`, `Fourier.chebyshevTrigCoeffs_zero`,
  `Fourier.trigPoly_chebyshevTrigCoeffs`, `Fourier.dirichletAvg`, `Fourier.dirichletAvg_def`,
  `Fourier.dirichletAvg_one`, `Fourier.boxcarConvCoeffs`, `Fourier.boxcarConvCoeffs_def`,
  `Fourier.boxcarConvCoeffs_zero`, `Fourier.trigPoly_boxcarConvCoeffs`,
  `Fourier.norm_dirichletAvg_le_one`, `Fourier.norm_dirichletAvg_le_inv`,
  `Fourier.four_fifths_le_norm_dirichletAvg`.
* `Fourier.one_sub_prolateMaxEigenvalue_le_exp`, `Fourier.prolateMaxEigenvalue_ge_krd`.
* `Fourier.shiftedSineCoeffs`, `Fourier.shiftedSineCoeffs_def`, `Fourier.shiftedSineCoeffs_norm_sq`,
  `Fourier.norm_trigPoly_shiftedSineCoeffs`, `Fourier.one_sub_prolateMaxEigenvalue_one_le`,
  `Fourier.one_sub_prolateMaxEigenvalue_le_exp_neg_pow_two`,
  `Fourier.one_sub_prolateMaxEigenvalue_dyadic`.
* `Fourier.prolateMaxEigenvalue_zero_sq_le`, `Fourier.prolateMaxEigenvalue_zero_lt`,
  `Fourier.prolateMaxEigenvalue_zero_lt_of_ge_32`.

## References

* D. Slepian, *Prolate spheroidal wave functions, Fourier analysis, and uncertainty — V:
  The discrete case*, Bell System Technical Journal 57 (1978), 1371–1430.
* S. Karnik, J. Romberg, and M. A. Davenport, *Improved bounds for the eigenvalues of prolate
  spheroidal wave functions and discrete prolate spheroidal sequences*, Applied and Computational
  Harmonic Analysis 55 (2021), 97–128.
-/

@[expose] public section

namespace Fourier

private lemma continuous_ii {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b

private lemma continuousOn_ii {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable

private lemma nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} (h0 : 0 ≤ g 0)
    (hd : ∀ x, HasDerivAt g (g' x) x) (hnn : ∀ x, 0 ≤ x → 0 ≤ g' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ g x :=
  h0.trans <| (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hnn t ht.le) le_rfl hx hx

private lemma norm_cexp_pi_I (x : ℝ) : ‖Complex.exp (Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  rw [show Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma cexp_two_pi_I_sub_one (θ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1 =
      2 * Complex.I * Complex.exp (Real.pi * Complex.I * (θ : ℂ)) *
        (Real.sin (Real.pi * θ) : ℂ) := by
  have h : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Real.pi * Complex.I * (θ : ℂ)) *
        (Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((-((Real.pi * θ : ℝ) : ℂ)) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show Real.pi * Complex.I * (θ : ℂ) + ((Real.pi * θ : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (θ : ℂ) by push_cast; ring,
      show Real.pi * Complex.I * (θ : ℂ) + (-((Real.pi * θ : ℝ) : ℂ)) * Complex.I = 0 by
        push_cast; ring, Complex.exp_zero]
  rw [h, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin]; ring

private lemma cexp_two_pi_I_add_one (θ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) + 1 =
      2 * Complex.exp (Real.pi * Complex.I * (θ : ℂ)) * (Real.cos (Real.pi * θ) : ℂ) := by
  have h : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) + 1 =
      Complex.exp (Real.pi * Complex.I * (θ : ℂ)) *
        (Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) +
          Complex.exp ((-((Real.pi * θ : ℝ) : ℂ)) * Complex.I)) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show Real.pi * Complex.I * (θ : ℂ) + ((Real.pi * θ : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (θ : ℂ) by push_cast; ring,
      show Real.pi * Complex.I * (θ : ℂ) + (-((Real.pi * θ : ℝ) : ℂ)) * Complex.I = 0 by
        push_cast; ring, Complex.exp_zero]
  rw [h, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]; ring

private lemma geom_sum_exp_two_pi_I (N : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * (u : ℂ)) =
      (Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * (u : ℂ)) - 1) /
        (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - 1) := by
  have hne : Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) ≠ 1 := fun h1 ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hu : u = (k : ℝ) := by
      exact_mod_cast mul_left_cancel₀ h2 (by linear_combination hk :
        (2 * Real.pi * Complex.I : ℂ) * (u : ℂ) = (2 * Real.pi * Complex.I) * (k : ℂ))
    have : (0 : ℤ) < k := by exact_mod_cast (hu ▸ hu0)
    have : k < 1 := by exact_mod_cast (hu ▸ hu1)
    omega
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)))]
  simp_rw [show ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) ^ k from fun k ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; ring]
  rw [geom_sum_eq hne, ← Complex.exp_nat_mul]

private lemma even_parseval_split {N : ℕ} (φ : Fin N → ℂ) (W : ℝ)
    (heven : ∀ f, ‖trigPoly φ (-f)‖ ^ 2 = ‖trigPoly φ f‖ ^ 2) :
    ∑ n : Fin N, ‖φ n‖ ^ 2 =
      (∫ f in (-W)..W, ‖trigPoly φ f‖ ^ 2) + 2 * ∫ f in W..(1 / 2 : ℝ), ‖trigPoly φ f‖ ^ 2 := by
  have hc : Continuous fun f : ℝ ↦ ‖trigPoly φ f‖ ^ 2 := (continuous_trigPoly φ).norm.pow 2
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (continuous_ii hc (-1 / 2) (-W)) (continuous_ii hc (-W) W)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (continuous_ii hc (-1 / 2) W) (continuous_ii hc W (1 / 2))
  have hneg := intervalIntegral.integral_comp_neg (f := fun f ↦ ‖trigPoly φ f‖ ^ 2) (a := W)
    (b := 1 / 2)
  simp only [heven, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hneg
  linarith [integral_norm_trigPoly_sq φ]

/-! ### 1. Hyperbolic, Trigonometric, and Chebyshev Polynomial Bounds -/

section ChebyshevBounds

private lemma cosh_le_exp_sq_div_two (y : ℝ) : Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 y with hy | hy
    · exact h y hy
    · simpa [Real.cosh_neg, neg_sq] using h (-y) (neg_nonneg.mpr hy)
  intro t ht
  have hsinh : ∀ s : ℝ, 0 ≤ s → Real.sinh s ≤ s * Real.cosh s := fun s hs ↦ by
    have h0 := nonneg_of_deriv_nonneg (g := fun x ↦ x * Real.cosh x - Real.sinh x) (by simp)
      (fun x ↦ by
        convert ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
          using 1
        · funext u; simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
        · simp only [id_eq]; ring)
      (fun x hx ↦ mul_nonneg hx (Real.sinh_nonneg_iff.mpr hx)) hs
    linarith
  have hdec := nonneg_of_deriv_nonneg (g := fun x ↦ 1 - Real.exp (-(x ^ 2 / 2)) * Real.cosh x)
    (by simp) (fun x ↦ by
      have hq : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-x) x := by
        convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; norm_num
      convert (hasDerivAt_const x (1 : ℝ)).sub (hq.exp.mul (Real.hasDerivAt_cosh x)) using 1; ring)
    (fun x hx ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hsinh x hx))) ht
  have hm := mul_le_mul_of_nonneg_left
    (show Real.exp (-(t ^ 2 / 2)) * Real.cosh t ≤ 1 by linarith) (Real.exp_pos (t ^ 2 / 2)).le
  simpa [← mul_assoc, ← Real.exp_add] using hm

/-- For `0 ≤ f ≤ W < 1 / 2`, `cosh (π √(W² - f²)) ≤ cos (π f) / cos (π W)`. -/
theorem cos_div_cos_ge_cosh_sqrt {f W : ℝ} (hf : 0 ≤ f) (hfW : f ≤ W) (hW : W < 1 / 2) :
    Real.cosh (Real.pi * Real.sqrt (W ^ 2 - f ^ 2)) ≤
      Real.cos (Real.pi * f) / Real.cos (Real.pi * W) := by
  set a := Real.pi * f; set b := Real.pi * W
  have hab : a ≤ b := mul_le_mul_of_nonneg_left hfW Real.pi_pos.le
  have hb_lt : b < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_pos : ∀ t ∈ Set.Icc a b, 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1, mul_nonneg Real.pi_pos.le hf],
      ht.2.trans_lt hb_lt⟩
  have htan_c : ContinuousOn Real.tan (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]; exact Real.continuousOn_tan.mono fun t ht ↦ (hcos_pos t ht).ne'
  have hmono := intervalIntegral.integral_mono_on hab (continuous_ii continuous_id a b)
    (continuousOn_ii htan_c) fun t ht ↦
      Real.le_tan ((mul_nonneg Real.pi_pos.le hf).trans ht.1) (ht.2.trans_lt hb_lt)
  dsimp only [id_eq] at hmono
  rw [integral_id, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ -Real.log (Real.cos x)) (fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht
        have hd := ((Real.hasDerivAt_cos t).log (hcos_pos t ht).ne').neg
        rw [show -(-Real.sin t / Real.cos t) = Real.tan t by rw [Real.tan_eq_sin_div_cos]; ring]
          at hd
        exact hd) (continuousOn_ii htan_c),
    sub_neg_eq_add, neg_add_eq_sub, ← Real.log_div (hcos_pos a ⟨le_rfl, hab⟩).ne'
      (hcos_pos b ⟨hab, le_rfl⟩).ne'] at hmono
  have hexp : Real.exp ((b ^ 2 - a ^ 2) / 2) ≤ Real.cos a / Real.cos b :=
    (Real.exp_le_exp.mpr hmono).trans_eq
      (Real.exp_log (div_pos (hcos_pos a ⟨le_rfl, hab⟩) (hcos_pos b ⟨hab, le_rfl⟩)))
  have hsq : (Real.pi * Real.sqrt (W ^ 2 - f ^ 2)) ^ 2 / 2 = (b ^ 2 - a ^ 2) / 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ W ^ 2 - f ^ 2)]; simp only [a, b]; ring
  exact (cosh_le_exp_sq_div_two _).trans (hsq.symm ▸ hexp)

/-- On `[-1, 1]`, the `M`-th Chebyshev polynomial of the first kind has magnitude at most `1`. -/
theorem abs_eval_chebyshevT_le_one (M : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ M).eval x| ≤ 1 := by
  have hx' := abs_le.mp hx
  rw [← Real.cos_arccos hx'.1 hx'.2, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _

/-- If `0 ≤ y` and `cosh y ≤ x`, then `(1 / 2) * exp (M * y) ≤ (T ℝ M).eval x`. -/
theorem half_exp_le_eval_chebyshevT (M : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hxy : Real.cosh y ≤ x) :
    (1 / 2 : ℝ) * Real.exp ((M : ℝ) * y) ≤ (Polynomial.Chebyshev.T ℝ M).eval x := by
  have h1x : 1 ≤ x := (Real.one_le_cosh y).trans hxy
  have ht : y ≤ Real.arcosh x := by
    rw [← Real.arcosh_cosh hy]
    exact (Real.arcosh_le_arcosh (Real.cosh_pos y) (by linarith)).mpr hxy
  have hcosh : Real.cosh ((M : ℝ) * y) ≤ Real.cosh ((M : ℝ) * Real.arcosh x) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg M) (hy.trans ht))]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg M)
  have heval : (Polynomial.Chebyshev.T ℝ M).eval x = Real.cosh ((M : ℝ) * Real.arcosh x) := by
    conv_lhs => rw [← Real.cosh_arcosh h1x]
    simpa only [Int.cast_natCast] using Polynomial.Chebyshev.T_real_cosh (Real.arcosh x) (M : ℤ)
  exact (by rw [Real.cosh_eq]; linarith [Real.exp_pos (-((M : ℝ) * y))] :
    (1 / 2 : ℝ) * Real.exp ((M : ℝ) * y) ≤ Real.cosh ((M : ℝ) * y)).trans
    (hcosh.trans_eq heval.symm)

end ChebyshevBounds

/-! ### 2. Dolph–Chebyshev and Boxcar-Convolved Trigonometric Polynomials -/

section DolphChebyshev

/-- Coefficient vector of length `M + 1` whose trigonometric polynomial equals
`exp (π i M f) * T_M (α cos (π f))`. -/
noncomputable def chebyshevTrigCoeffs : (M : ℕ) → ℝ → Fin (M + 1) → ℂ
  | 0, _ => fun _ ↦ 1
  | 1, α => fun _ ↦ (α : ℂ) / 2
  | M + 2, α =>
    let c1 := chebyshevTrigCoeffs (M + 1) α; let c0 := chebyshevTrigCoeffs M α
    fun k ↦ (α : ℂ) * ((if h : k.val < M + 2 then c1 ⟨k.val, h⟩ else 0) +
        (if h : 0 < k.val then c1 ⟨k.val - 1, by omega⟩ else 0)) -
      (if h : 0 < k.val ∧ k.val - 1 < M + 1 then c0 ⟨k.val - 1, h.2⟩ else 0)

/-- Zero-degree evaluation of `chebyshevTrigCoeffs`. -/
@[simp] theorem chebyshevTrigCoeffs_zero (α : ℝ) (k : Fin 1) :
    chebyshevTrigCoeffs 0 α k = 1 := rfl

/-- Exact evaluation of `trigPoly (chebyshevTrigCoeffs M α) f`. -/
theorem trigPoly_chebyshevTrigCoeffs (M : ℕ) (α f : ℝ) :
    trigPoly (chebyshevTrigCoeffs M α) f =
      Complex.exp (Real.pi * Complex.I * (M : ℂ) * (f : ℂ)) *
        (((Polynomial.Chebyshev.T ℝ M).eval (α * Real.cos (Real.pi * f)) : ℝ) : ℂ) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    match M with
    | 0 => simp [trigPoly_def, chebyshevTrigCoeffs]
    | 1 =>
      rw [trigPoly_def, Fin.sum_univ_two]
      simp only [chebyshevTrigCoeffs, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        mul_zero, zero_mul, Complex.exp_zero, mul_one, Polynomial.Chebyshev.T_one,
        Polynomial.eval_X, Complex.ofReal_mul]
      linear_combination ((α : ℂ) / 2) * cexp_two_pi_I_add_one f
    | M + 2 =>
      set c1 := chebyshevTrigCoeffs (M + 1) α; set c0 := chebyshevTrigCoeffs M α
      set e : ℕ → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (f : ℂ))
      have he_succ : ∀ k : ℕ, e (k + 1) = e 1 * e k := fun k ↦ by
        simp only [e, Nat.cast_add, Nat.cast_one, ← Complex.exp_add]; congr 1; ring
      have hs1 : ∑ k : Fin (M + 3), (if h : k.val < M + 2 then c1 ⟨k.val, h⟩ else 0) * e k.val =
          trigPoly c1 f := by rw [Fin.sum_univ_castSucc]; simp [trigPoly_def, e]
      have hs2 : ∑ k : Fin (M + 3), (if h : 0 < k.val then c1 ⟨k.val - 1, by omega⟩ else 0) *
          e k.val = e 1 * trigPoly c1 f := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul,
          zero_add, trigPoly_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h
        · have heq : (⟨k.succ.val - 1, by omega⟩ : Fin (M + 2)) = k := Fin.ext (by simp)
          rw [heq, Fin.val_succ, he_succ]; dsimp only [e]; ring
        · exfalso; exact h (Nat.succ_pos k.val)
      have hs3 : ∑ k : Fin (M + 3), (if h : 0 < k.val ∧ k.val - 1 < M + 1 then
          c0 ⟨k.val - 1, h.2⟩ else 0) * e k.val = e 1 * trigPoly c0 f := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, false_and, ↓reduceDIte,
          zero_mul, zero_add]
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬(0 < (Fin.last (M + 1)).succ.val ∧ (Fin.last (M + 1)).succ.val - 1 < M + 1) :=
          by simp
        simp only [hlast, ↓reduceDIte, zero_mul, add_zero, trigPoly_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h
        · have heq : (⟨k.castSucc.succ.val - 1, h.2⟩ : Fin (M + 1)) = k := Fin.ext (by simp)
          rw [heq, Fin.val_succ, Fin.val_castSucc, he_succ]; dsimp only [e]; ring
        · exfalso; exact h ⟨Nat.succ_pos _, by simp [k.is_lt]⟩
      rw [trigPoly_def, show ∑ k : Fin (M + 3), chebyshevTrigCoeffs (M + 2) α k * e k.val =
          ∑ k : Fin (M + 3), ((α : ℂ) * ((if h : k.val < M + 2 then c1 ⟨k.val, h⟩ else 0) *
            e k.val + (if h : 0 < k.val then c1 ⟨k.val - 1, by omega⟩ else 0) * e k.val) -
            (if h : 0 < k.val ∧ k.val - 1 < M + 1 then c0 ⟨k.val - 1, h.2⟩ else 0) * e k.val)
          from Finset.sum_congr rfl fun k _ ↦ by simp only [chebyshevTrigCoeffs, c1, c0]; ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hs1, hs2, hs3,
        ih (M + 1) (by omega), ih M (by omega),
        show ((M + 2 : ℕ) : ℤ) = (M : ℤ) + 2 by push_cast; ring, Polynomial.Chebyshev.T_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        show (M : ℤ) + 1 = ((M + 1 : ℕ) : ℤ) by push_cast; ring, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hph1 : Complex.exp (Real.pi * Complex.I * ((M + 1 : ℕ) : ℂ) * (f : ℂ)) * (e 1 + 1) =
          Complex.exp (Real.pi * Complex.I * ((M + 2 : ℕ) : ℂ) * (f : ℂ)) *
            (2 * (Real.cos (Real.pi * f) : ℂ)) := by
        rw [show e 1 + 1 = 2 * Complex.exp (Real.pi * Complex.I * (f : ℂ)) *
            (Real.cos (Real.pi * f) : ℂ) by simpa [e] using cexp_two_pi_I_add_one f]
        have ha : Complex.exp (Real.pi * Complex.I * ((M + 1 : ℕ) : ℂ) * (f : ℂ)) *
            Complex.exp (Real.pi * Complex.I * (f : ℂ)) =
            Complex.exp (Real.pi * Complex.I * ((M + 2 : ℕ) : ℂ) * (f : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination 2 * (Real.cos (Real.pi * f) : ℂ) * ha
      have hph0 : e 1 * Complex.exp (Real.pi * Complex.I * (M : ℂ) * (f : ℂ)) =
          Complex.exp (Real.pi * Complex.I * ((M + 2 : ℕ) : ℂ) * (f : ℂ)) := by
        simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring
      set T1 : ℂ :=
        (((Polynomial.Chebyshev.T ℝ (M + 1 : ℕ)).eval (α * Real.cos (Real.pi * f)) : ℝ) : ℂ)
      set T0 : ℂ :=
        (((Polynomial.Chebyshev.T ℝ (M : ℕ)).eval (α * Real.cos (Real.pi * f)) : ℝ) : ℂ)
      linear_combination (α : ℂ) * T1 * hph1 - T0 * hph0

/-- The normalized Dirichlet/boxcar exponential average `(1 / L) * ∑ k : Fin L, exp (2πikf)`. -/
noncomputable def dirichletAvg (L : ℕ) (f : ℝ) : ℂ :=
  (1 / (L : ℂ)) * ∑ k : Fin L, Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (f : ℂ))

/-- Unfolding formula for `dirichletAvg`. -/
theorem dirichletAvg_def (L : ℕ) (f : ℝ) : dirichletAvg L f =
    (1 / (L : ℂ)) * ∑ k : Fin L, Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (f : ℂ)) :=
  rfl

/-- Unit-length evaluation of `dirichletAvg`. -/
@[simp] theorem dirichletAvg_one (f : ℝ) : dirichletAvg 1 f = 1 := by simp [dirichletAvg]

private lemma norm_dirichletAvg_neg (L : ℕ) (f : ℝ) :
    ‖dirichletAvg L (-f)‖ = ‖dirichletAvg L f‖ := by
  have hconj : dirichletAvg L (-f) = star (dirichletAvg L f) := by
    simp only [dirichletAvg, Complex.star_def, map_mul, map_div₀, map_one, map_natCast, map_sum,
      ← Complex.exp_conj]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1
    simp only [map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
  rw [hconj, norm_star]

/-- Discrete convolution of `c : Fin (M + 1) → ℂ` with the normalized length-`L` boxcar filter. -/
noncomputable def boxcarConvCoeffs {M L : ℕ} (c : Fin (M + 1) → ℂ) : Fin (M + L) → ℂ := fun k ↦
  (1 / (L : ℂ)) * ∑ l : Fin L,
    if h : l.val ≤ k.val ∧ k.val - l.val < M + 1 then c ⟨k.val - l.val, h.2⟩ else 0

/-- Unfolding formula for `boxcarConvCoeffs`. -/
theorem boxcarConvCoeffs_def {M L : ℕ} (c : Fin (M + 1) → ℂ) (k : Fin (M + L)) :
    boxcarConvCoeffs (L := L) c k = (1 / (L : ℂ)) * ∑ l : Fin L,
      if h : l.val ≤ k.val ∧ k.val - l.val < M + 1 then c ⟨k.val - l.val, h.2⟩ else 0 := rfl

/-- Boxcar convolution of the zero coefficient vector vanishes identically. -/
@[simp] theorem boxcarConvCoeffs_zero {M L : ℕ} (k : Fin (M + L)) :
    boxcarConvCoeffs (L := L) (0 : Fin (M + 1) → ℂ) k = 0 := by simp [boxcarConvCoeffs]

/-- Convolution with the boxcar filter multiplies `trigPoly c f` by `dirichletAvg L f`. -/
theorem trigPoly_boxcarConvCoeffs {M L : ℕ} (c : Fin (M + 1) → ℂ) (f : ℝ) :
    trigPoly (boxcarConvCoeffs (L := L) c) f = trigPoly c f * dirichletAvg L f := by
  set e : ℕ → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (f : ℂ))
  have he_add : ∀ a b : ℕ, e (a + b) = e a * e b := fun a b ↦ by
    simp only [e, Nat.cast_add, ← Complex.exp_add]; congr 1; ring
  have hinner : ∀ l : Fin L, ∑ k : Fin (M + L),
      (if h : l.val ≤ k.val ∧ k.val - l.val < M + 1 then c ⟨k.val - l.val, h.2⟩ else 0) * e k.val =
      (∑ j : Fin (M + 1), c j * e j.val) * e l.val := fun l ↦ by
    rw [Finset.sum_mul, show ∑ j : Fin (M + 1), c j * e j.val * e l.val =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (M + L) ↦ l.val ≤ k.val ∧ k.val - l.val < M + 1),
          (if h : l.val ≤ k.val ∧ k.val - l.val < M + 1 then c ⟨k.val - l.val, h.2⟩ else 0) *
            e k.val from
      Finset.sum_bij (fun (j : Fin (M + 1)) _ ↦ ⟨j.val + l.val, by omega⟩)
        (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
        (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact
          ⟨⟨k.val - l.val, hk.2⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ ↦ by
          dsimp only; split_ifs with h
          · have heq : (⟨j.val + l.val - l.val, h.2⟩ : Fin (M + 1)) = j :=
              Fin.ext (Nat.add_sub_cancel j.val l.val)
            rw [heq, he_add]; ring
          · exfalso; exact h ⟨Nat.le_add_left _ _, by omega⟩),
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  calc trigPoly (boxcarConvCoeffs (L := L) c) f
      = ∑ k : Fin (M + L), ((1 / (L : ℂ)) * ∑ l : Fin L,
          if h : l.val ≤ k.val ∧ k.val - l.val < M + 1 then c ⟨k.val - l.val, h.2⟩ else 0) *
          e k.val := rfl
    _ = (1 / (L : ℂ)) * ∑ k : Fin (M + L), ∑ l : Fin L,
          (if h : l.val ≤ k.val ∧ k.val - l.val < M + 1 then c ⟨k.val - l.val, h.2⟩ else 0) *
            e k.val := by simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    _ = (1 / (L : ℂ)) * ∑ l : Fin L, (∑ j : Fin (M + 1), c j * e j.val) * e l.val := by
          rw [Finset.sum_comm]; simp_rw [hinner]
    _ = trigPoly c f * dirichletAvg L f := by
          rw [← Finset.mul_sum]; change (1 / (L : ℂ)) * ((∑ j : Fin (M + 1), c j * e j.val) *
            ∑ l : Fin L, e l.val) = (∑ j : Fin (M + 1), c j * e j.val) *
            ((1 / (L : ℂ)) * ∑ l : Fin L, e l.val); ring

/-- Uniform bound `‖dirichletAvg L f‖ ≤ 1` for all `L ≥ 1` and `f ∈ ℝ`. -/
theorem norm_dirichletAvg_le_one {L : ℕ} (hL : 1 ≤ L) (f : ℝ) : ‖dirichletAvg L f‖ ≤ 1 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  rw [dirichletAvg, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ k : Fin L, Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (f : ℂ))‖ ≤ L :=
    (norm_sum_le _ _).trans_eq <| (Finset.sum_congr rfl fun k _ ↦ by
      simpa only [show 2 * Real.pi * Complex.I * (k.val : ℂ) * (f : ℂ) =
        Real.pi * Complex.I * ((2 * (k.val : ℝ) * f : ℝ) : ℂ) by push_cast; ring] using
          norm_cexp_pi_I (2 * (k.val : ℝ) * f)).trans (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hLpos.le)).trans_eq
    (inv_mul_cancel₀ hLpos.ne')

private lemma norm_dirichletAvg_eq {L : ℕ} (hL : 1 ≤ L) {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    ‖dirichletAvg L f‖ =
      |Real.sin (Real.pi * (L : ℝ) * f)| / ((L : ℝ) * |Real.sin (Real.pi * f)|) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  rw [dirichletAvg, geom_sum_exp_two_pi_I L hf0 hf1,
    show 2 * Real.pi * Complex.I * (L : ℂ) * (f : ℂ) =
      2 * Real.pi * Complex.I * (((L : ℝ) * f : ℝ) : ℂ) by push_cast; ring,
    cexp_two_pi_I_sub_one ((L : ℝ) * f), cexp_two_pi_I_sub_one f, norm_mul, one_div, norm_inv,
    Complex.norm_natCast, norm_div]
  have hsin_ne : |Real.sin (Real.pi * f)| ≠ 0 := abs_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hf0) (by nlinarith [Real.pi_pos])).ne'
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, norm_cexp_pi_I, show Real.pi * ((L : ℝ) * f) = Real.pi * (L : ℝ) * f by ring]
  field_simp [hLpos.ne', hsin_ne]

/-- Decay bound `‖dirichletAvg L f‖ ≤ 1 / (2 L f)` on `(0, 1 / 2]`. -/
theorem norm_dirichletAvg_le_inv {L : ℕ} (hL : 1 ≤ L) {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) :
    ‖dirichletAvg L f‖ ≤ 1 / (2 * (L : ℝ) * f) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  rw [norm_dirichletAvg_eq hL hf0 (by linarith)]
  have hsin_ge : 2 * f ≤ Real.sin (Real.pi * f) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hf0.le) (by nlinarith [Real.pi_pos])
    rwa [show 2 / Real.pi * (Real.pi * f) = 2 * f by field_simp [Real.pi_ne_zero]] at h
  rw [abs_of_pos (by linarith : 0 < Real.sin (Real.pi * f))]
  exact (show |Real.sin (Real.pi * (L : ℝ) * f)| / ((L : ℝ) * Real.sin (Real.pi * f)) ≤
      1 / ((L : ℝ) * (2 * f)) by gcongr; exact Real.abs_sin_le_one _).trans_eq (by ring)

/-- Main-lobe lower bound `4 / 5 ≤ ‖dirichletAvg L f‖` for `0 ≤ f` with `L f ≤ 1 / 4`. -/
theorem four_fifths_le_norm_dirichletAvg {L : ℕ} (hL : 1 ≤ L) {f : ℝ}
    (hf0 : 0 ≤ f) (hLf : (L : ℝ) * f ≤ 1 / 4) : (4 / 5 : ℝ) ≤ ‖dirichletAvg L f‖ := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  rcases hf0.eq_or_lt with rfl | hf_pos
  · simp only [dirichletAvg, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_div]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), norm_one]; norm_num
  · have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    rw [norm_dirichletAvg_eq hL hf_pos (by nlinarith)]
    set x := Real.pi * (L : ℝ) * f
    have hx0 : 0 < x := by positivity
    have hx_le : x ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
    have hx1 : x < 1 := by linarith [Real.pi_lt_four]
    have hsin_x : (4 / 5 : ℝ) * x ≤ Real.sin x := by
      have := Real.sin_ge_sub_cube hx0.le; nlinarith [sq_nonneg x]
    have hsf : 0 < Real.sin (Real.pi * f) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hf_pos) (by nlinarith [Real.pi_pos])
    rw [abs_of_pos (by linarith : 0 < Real.sin x), abs_of_pos hsf, le_div_iff₀ (mul_pos hLpos hsf)]
    have := mul_le_mul_of_nonneg_left (Real.sin_le (by positivity : 0 ≤ Real.pi * f)) hLpos.le
    dsimp only [x] at hsin_x; linarith

end DolphChebyshev

/-! ### 3. Non-Asymptotic Prolate Concentration Lower Bounds -/

section ConcentrationBounds

/-- Universal exponential upper bound on `1 - prolateMaxEigenvalue` via the Dolph–Chebyshev
window convolved with an adaptive boxcar filter. -/
theorem one_sub_prolateMaxEigenvalue_le_exp {N K : ℕ} (hN : 2 ≤ N) (hK : 2 * K + 1 < N) :
    1 - prolateMaxEigenvalue N (lt_of_lt_of_le zero_lt_two hN)
        ((2 * (K : ℝ) + 1) / (2 * (N : ℝ))) ≤
      400 * Real.exp (-6 * (K : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set W : ℝ := (2 * (K : ℝ) + 1) / (2 * (N : ℝ)); have hW_pos : 0 < W := by positivity
  have hW_lt : W < 1 / 2 := by
    have : 2 * (K : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hK
    dsimp only [W]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hcosW_pos : 0 < Real.cos (Real.pi * W) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  set L : ℕ := max 1 ⌊1 / (4 * W)⌋₊; have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hL_le : L ≤ N - 1 := max_le (by omega) <| Nat.floor_le_of_le <| by
    rw [show 1 / (4 * W) = (N : ℝ) / (2 * (2 * (K : ℝ) + 1)) by
        dsimp only [W]; field_simp [hNpos.ne']; ring,
      div_le_iff₀ (by positivity), Nat.cast_sub (by omega), Nat.cast_one]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  set M : ℕ := N - L; have hML : M + L = N := by omega
  set T : ℝ → ℝ := fun f ↦
    (Polynomial.Chebyshev.T ℝ M).eval (Real.cos (Real.pi * f) / Real.cos (Real.pi * W))
  set φ : Fin N → ℂ := fun n ↦
    boxcarConvCoeffs (L := L) (chebyshevTrigCoeffs M (1 / Real.cos (Real.pi * W))) (n.cast hML.symm)
  have hnorm_trig : ∀ f : ℝ, ‖trigPoly φ f‖ = |T f| * ‖dirichletAvg L f‖ := fun f ↦ by
    have htr : trigPoly φ f = trigPoly
        (boxcarConvCoeffs (L := L) (chebyshevTrigCoeffs M (1 / Real.cos (Real.pi * W)))) f :=
      Finset.sum_equiv (finCongr hML.symm) (fun _ ↦ by simp) fun n _ ↦ by simp [φ]
    rw [htr, trigPoly_boxcarConvCoeffs, trigPoly_chebyshevTrigCoeffs, norm_mul, norm_mul,
      show Real.pi * Complex.I * (M : ℂ) * (f : ℂ) =
        Real.pi * Complex.I * (((M : ℝ) * f : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs, one_div_mul_eq_div]
  set g : ℝ → ℝ := fun f ↦ ‖trigPoly φ f‖ ^ 2
  have hg_c : Continuous g := (continuous_trigPoly φ).norm.pow 2
  have hg_ev : ∀ f : ℝ, g (-f) = g f := fun f ↦ by
    simp only [g, hnorm_trig, T, mul_neg, Real.cos_neg, norm_dirichletAvg_neg]
  set inB : ℝ := ∫ f in (-W)..W, g f; set outB : ℝ := 2 * ∫ f in W..(1 / 2 : ℝ), g f
  have hparseval : ∑ n : Fin N, ‖φ n‖ ^ 2 = inB + outB := even_parseval_split φ W hg_ev
  have hout_nn : 0 ≤ outB :=
    mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hW_lt.le fun _ _ ↦ sq_nonneg _)
  have hT_out : ∀ f ∈ Set.Icc W (1 / 2 : ℝ), |T f| ≤ 1 := fun f hf ↦
    abs_eval_chebyshevT_le_one M <| by
      rw [abs_of_nonneg (div_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, hf.1], by nlinarith [Real.pi_pos, hf.2]⟩) hcosW_pos.le),
        div_le_one hcosW_pos]
      exact Real.antitoneOn_cos ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos, hf.1], by nlinarith [Real.pi_pos, hf.2]⟩
        (mul_le_mul_of_nonneg_left hf.1 Real.pi_pos.le)
  have hout_div_W : outB ≤ 32 * W := by
    by_cases hW4 : W ≤ 1 / 4
    · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
      have hci : ContinuousOn (fun f : ℝ ↦ (f ^ 2)⁻¹) (Set.uIcc W (1 / 2)) := by
        rw [Set.uIcc_of_le hW_lt.le]
        exact (continuousOn_pow 2).inv₀ fun f hf ↦ pow_ne_zero 2 (hW_pos.trans_le hf.1).ne'
      have hint : ∫ f in W..(1 / 2 : ℝ), g f ≤
          (1 / (4 * (L : ℝ) ^ 2)) * ∫ f in W..(1 / 2 : ℝ), (f ^ 2)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hW_lt.le (continuous_ii hg_c _ _)
          (continuousOn_ii (hci.const_mul _)) fun f hf ↦ ?_
        have hf0 : 0 < f := hW_pos.trans_le hf.1; dsimp only [g]; rw [hnorm_trig]
        have hp := (mul_le_mul (hT_out f hf) (norm_dirichletAvg_le_inv hL_ge1 hf0 hf.2)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (pow_le_pow_left₀ (by positivity) hp 2).trans_eq
          (by field_simp [hLpos.ne', hf0.ne']; ring)
      have hftc : ∫ f in W..(1 / 2 : ℝ), (f ^ 2)⁻¹ = 1 / W - 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ -x⁻¹) (fun t ht ↦ by
            rw [Set.uIcc_of_le hW_lt.le] at ht
            have hd := (hasDerivAt_inv (hW_pos.trans_le ht.1).ne').neg
            rw [neg_neg] at hd; exact hd) (continuousOn_ii hci)]; norm_num; ring
      have hout_inv : outB ≤ 1 / (2 * (L : ℝ) ^ 2 * W) := by
        rw [hftc] at hint
        have := mul_le_mul_of_nonneg_left (show 1 / W - 2 ≤ 1 / W by linarith)
          (by positivity : 0 ≤ 1 / (4 * (L : ℝ) ^ 2))
        exact (show outB ≤ 2 * ((1 / (4 * (L : ℝ) ^ 2)) * (1 / W)) by dsimp only [outB]; linarith)
          |>.trans_eq (by field_simp [hLpos.ne', hW_pos.ne']; ring)
      have h14 : 1 ≤ 1 / (4 * W) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hL_ge : 1 / (8 * W) ≤ (L : ℝ) := by
        have hle : (⌊1 / (4 * W)⌋₊ : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_right 1 _
        have hdiv : 1 / (8 * W) = (1 / (4 * W)) / 2 := by field_simp [hW_pos.ne']; norm_num
        by_cases h2 : 1 / (4 * W) < 2
        · have : (1 : ℝ) ≤ (⌊1 / (4 * W)⌋₊ : ℝ) := by
            exact_mod_cast Nat.le_floor (by simpa using h14)
          linarith
        · push Not at h2; linarith [Nat.sub_one_lt_floor (1 / (4 * W))]
      have hLW : (1 / 8 : ℝ) ≤ (L : ℝ) * W := by
        have := mul_le_mul_of_nonneg_right hL_ge hW_pos.le
        rwa [show 1 / (8 * W) * W = 1 / 8 by field_simp [hW_pos.ne']] at this
      exact hout_inv.trans <| (div_le_iff₀ (by positivity)).mpr <| by
        nlinarith [show 2 * (L : ℝ) ^ 2 * W * (32 * W) = 64 * ((L : ℝ) * W) ^ 2 by ring]
    · push Not at hW4
      have hint := intervalIntegral.integral_mono_on hW_lt.le (continuous_ii hg_c _ _)
        (continuous_ii continuous_const _ _) (g := fun _ : ℝ ↦ (1 : ℝ)) fun f hf ↦ by
          dsimp only [g]; rw [hnorm_trig]
          have hp : |T f| * ‖dirichletAvg L f‖ ≤ 1 :=
            (mul_le_mul (hT_out f hf) (norm_dirichletAvg_le_one hL_ge1 f)
              (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
          exact (pow_le_pow_left₀ (by positivity) hp 2).trans_eq (one_pow 2)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint
      dsimp only [outB]; linarith
  have hMW : (K : ℝ) ≤ (M : ℝ) * W := by
    rw [show (M : ℝ) = (N : ℝ) - (L : ℝ) from Nat.cast_sub (by omega), sub_mul,
      show (N : ℝ) * W = (K : ℝ) + 1 / 2 by dsimp only [W]; field_simp [hNpos.ne']]
    by_cases hW4 : W ≤ 1 / 4
    · have h1 : 1 ≤ ⌊1 / (4 * W)⌋₊ :=
        Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
      have hLle : (L : ℝ) ≤ 1 / (4 * W) := by
        rw [show L = ⌊1 / (4 * W)⌋₊ by dsimp only [L]; omega]; exact Nat.floor_le (by positivity)
      have := mul_le_mul_of_nonneg_right hLle hW_pos.le
      rw [show 1 / (4 * W) * W = 1 / 4 by field_simp [hW_pos.ne']] at this; linarith
    · push Not at hW4
      have hfl0 : ⌊1 / (4 * W)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr (by rw [div_lt_one (by positivity)]; linarith)
      have hL1 : L = 1 := by dsimp only [L]; rw [hfl0]; rfl
      rw [hL1, Nat.cast_one, one_mul]; linarith
  set cExp : ℝ := Real.pi * Real.sqrt 15 / 2
  have hin_ge : (2 / 25 : ℝ) * W * Real.exp (6 * (K : ℝ)) ≤ inB := by
    have hin_even : inB = 2 * ∫ f in (0 : ℝ)..W, g f := by
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (continuous_ii hg_c (-W) 0) (continuous_ii hg_c 0 W)
      have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := W)
      simp only [hg_ev, neg_zero] at hcomp; dsimp only [inB]; linarith
    have hsub : ∫ f in (0 : ℝ)..(W / 4), g f ≤ ∫ f in (0 : ℝ)..W, g f := by
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (continuous_ii hg_c 0 (W / 4)) (continuous_ii hg_c (W / 4) W)
      linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
        (by linarith : W / 4 ≤ W) (f := g) fun _ _ ↦ sq_nonneg _]
    have hpt : ∀ f ∈ Set.Icc (0 : ℝ) (W / 4), (4 / 25 : ℝ) * Real.exp (cExp * (M : ℝ) * W) ≤ g f :=
      fun f hf ↦ by
        dsimp only [g]; rw [hnorm_trig]
        have hLf : (L : ℝ) * f ≤ 1 / 4 := by
          by_cases hL1 : L = 1
          · rw [hL1, Nat.cast_one, one_mul]; linarith [hf.2]
          · have hLle : (L : ℝ) ≤ 1 / (4 * W) := by
              rw [show L = ⌊1 / (4 * W)⌋₊ by dsimp only [L] at hL1 ⊢; omega]
              exact Nat.floor_le (by positivity)
            have hm := mul_le_mul hLle hf.2 hf.1 (by positivity)
            rw [show 1 / (4 * W) * (W / 4) = 1 / 16 by field_simp [hW_pos.ne']; ring] at hm
            linarith
        set y := Real.pi * (Real.sqrt 15 / 4) * W; have hy0 : 0 ≤ y := by positivity
        have hsqrt_le : Real.sqrt 15 / 4 * W ≤ Real.sqrt (W ^ 2 - f ^ 2) :=
          Real.le_sqrt_of_sq_le (by
            rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
            nlinarith [hf.1, hf.2])
        have hcosh : Real.cosh y ≤ Real.cos (Real.pi * f) / Real.cos (Real.pi * W) :=
          (Real.cosh_le_cosh.mpr (by
            rw [abs_of_nonneg hy0, abs_of_nonneg (by positivity)]
            dsimp only [y]; nlinarith [Real.pi_pos])).trans
            (cos_div_cos_ge_cosh_sqrt hf.1 (by linarith [hf.2]) hW_lt)
        have hprod := mul_le_mul ((half_exp_le_eval_chebyshevT M hy0 hcosh).trans (le_abs_self _))
          (four_fifths_le_norm_dirichletAvg hL_ge1 hf.1 hLf) (by norm_num) (by positivity)
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hprod 2)
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((M : ℝ) * y) =
          cExp * (M : ℝ) * W by simp only [cExp, y, Nat.cast_ofNat]; ring]; linarith
    have hint := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ W / 4)
      (continuous_ii continuous_const _ _) (continuous_ii hg_c _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have hc6 : (6 : ℝ) ≤ cExp := by
      have : (387 / 100 : ℝ) ≤ Real.sqrt 15 := Real.le_sqrt_of_sq_le (by norm_num)
      dsimp only [cExp]; nlinarith [Real.pi_gt_d2]
    have hexp : Real.exp (6 * (K : ℝ)) ≤ Real.exp (cExp * (M : ℝ) * W) := Real.exp_le_exp.mpr <| by
      have := mul_le_mul_of_nonneg_right hc6 (by positivity : 0 ≤ (M : ℝ) * W); linarith
    have := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (2 / 25 : ℝ) * W); linarith
  have hin_pos : 0 < inB := lt_of_lt_of_le (by positivity) hin_ge
  have hray := prolateMaxEigenvalue_ge_rayleigh (lt_of_lt_of_le zero_lt_two hN) W φ (by linarith)
  rw [hparseval] at hray
  have h1sub : 1 - prolateMaxEigenvalue N (lt_of_lt_of_le zero_lt_two hN) W ≤ outB / inB := by
    have : 1 - inB / (inB + outB) = outB / (inB + outB) := by
      field_simp [(show 0 < inB + outB by linarith).ne']; ring
    linarith [div_le_div_of_nonneg_left hout_nn hin_pos (by linarith : inB ≤ inB + outB)]
  refine h1sub.trans ((div_le_iff₀ hin_pos).mpr ?_)
  calc outB ≤ 32 * W := hout_div_W
    _ = 400 * Real.exp (-6 * (K : ℝ)) * ((2 / 25 : ℝ) * W * Real.exp (6 * (K : ℝ))) := by
      have : Real.exp (-6 * (K : ℝ)) * Real.exp (6 * (K : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      linear_combination -(32 * W) * this
    _ ≤ 400 * Real.exp (-6 * (K : ℝ)) * inB := mul_le_mul_of_nonneg_left hin_ge (by positivity)

/-- Karnik–Romberg–Davenport non-asymptotic lower bound for `prolateMaxEigenvalue` at
half-bandwidth `W = (2 K + 1) / (2 N)`. -/
theorem prolateMaxEigenvalue_ge_krd {N K : ℕ} (hN : 2 ≤ N) (hK : 2 * K + 1 < N) :
    1 - min
        (8 * Real.exp (-(2 * (K : ℝ) - 1) / ((2 / Real.pi ^ 2) * Real.log (4 * (N : ℝ)))))
        (10 * Real.exp (-(2 * (K : ℝ) - 6) /
          ((2 / Real.pi ^ 2) * Real.log (100 * (K : ℝ) + 75)))) ≤
      prolateMaxEigenvalue N (lt_of_lt_of_le zero_lt_two hN)
        ((2 * (K : ℝ) + 1) / (2 * (N : ℝ))) := by
  set lam := prolateMaxEigenvalue N (lt_of_lt_of_le zero_lt_two hN)
    ((2 * (K : ℝ) + 1) / (2 * (N : ℝ)))
  set d1 := (2 / Real.pi ^ 2) * Real.log (4 * (N : ℝ))
  set d2 := (2 / Real.pi ^ 2) * Real.log (100 * (K : ℝ) + 75)
  suffices h : 1 - lam ≤ min (8 * Real.exp (-(2 * (K : ℝ) - 1) / d1))
      (10 * Real.exp (-(2 * (K : ℝ) - 6) / d2)) by linarith
  have hlam_nn : 0 ≤ lam := prolateMaxEigenvalue_nonneg _ (by positivity)
  have h2pi2 : (1 / 5 : ℝ) < 2 / Real.pi ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (pow_pos Real.pi_pos 2)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd1_pos : 0 < d1 := mul_pos (by positivity) (Real.log_pos (by linarith))
  have hd2_pos : 0 < d2 := mul_pos (by positivity) (Real.log_pos (by
    linarith [Nat.cast_nonneg (α := ℝ) K]))
  have h50 : (50 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (50 : ℝ) ≤ (2.7 : ℝ) ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9).le 4)
  have hlog_ge : ∀ (m : ℕ) (x : ℝ), (2 : ℝ) ^ m ≤ x → (m : ℝ) * Real.log 2 ≤ Real.log x :=
    fun m x hx ↦ by rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hx
  refine le_min ?_ ?_
  · rcases lt_or_ge K 2 with hK2 | hK2
    · interval_cases K
      · linarith [Real.one_le_exp (show 0 ≤ -(2 * (0 : ℝ) - 1) / d1 by positivity)]
      · have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
        have h4 : (4 : ℝ) * Real.log 2 ≤ Real.log (4 * (N : ℝ)) := by
          simpa using hlog_ge 4 (4 * (N : ℝ)) (by linarith)
        have hd1 : (1 / 2 : ℝ) ≤ d1 := by
          have : (2.77 : ℝ) ≤ Real.log (4 * (N : ℝ)) := by linarith [Real.log_two_gt_d9]
          dsimp only [d1]; nlinarith
        have hexp2 : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
          rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul,
            le_inv_comm₀ (by norm_num) (pow_pos (Real.exp_pos 1) 2)]
          nlinarith [lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 2.72),
            Real.exp_pos 1]
        have harg : -2 ≤ -(2 * (1 : ℝ) - 1) / d1 := by rw [le_div_iff₀ hd1_pos]; nlinarith
        simp only [Nat.cast_one]; linarith [hexp2.trans (Real.exp_le_exp.mpr harg)]
    · have hK_r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
      have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast (show 6 ≤ N by omega)
      have h4 : (4 : ℝ) * Real.log 2 ≤ Real.log (4 * (N : ℝ)) := by
        simpa using hlog_ge 4 (4 * (N : ℝ)) (by linarith)
      have hd1 : (55 / 100 : ℝ) ≤ d1 := by
        have : (2.77 : ℝ) ≤ Real.log (4 * (N : ℝ)) := by linarith [Real.log_two_gt_d9]
        dsimp only [d1]; nlinarith
      have harg : 4 - 6 * (K : ℝ) ≤ -(2 * (K : ℝ) - 1) / d1 := by
        rw [le_div_iff₀ hd1_pos]; nlinarith
      refine (one_sub_prolateMaxEigenvalue_le_exp hN hK).trans ?_
      calc 400 * Real.exp (-6 * (K : ℝ)) = 8 * (50 * Real.exp (-6 * (K : ℝ))) := by ring
        _ ≤ 8 * (Real.exp 4 * Real.exp (-6 * (K : ℝ))) := by gcongr
        _ = 8 * Real.exp (4 - 6 * (K : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 8 * Real.exp (-(2 * (K : ℝ) - 1) / d1) := by gcongr
  · rcases lt_or_ge K 2 with hK2 | hK2
    · have hK1 : (K : ℝ) ≤ 1 := by exact_mod_cast (show K ≤ 1 by omega)
      linarith [Real.one_le_exp (div_nonneg (show 0 ≤ -(2 * (K : ℝ) - 6) by linarith) hd2_pos.le)]
    · have hK_r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
      have h8 : (8 : ℝ) * Real.log 2 ≤ Real.log (100 * (K : ℝ) + 75) := by
        simpa using hlog_ge 8 (100 * (K : ℝ) + 75) (by linarith)
      have hd2 : (1 : ℝ) ≤ d2 := by
        have : (5.54 : ℝ) ≤ Real.log (100 * (K : ℝ) + 75) := by linarith [Real.log_two_gt_d9]
        dsimp only [d2]; nlinarith
      have harg : 4 - 6 * (K : ℝ) ≤ -(2 * (K : ℝ) - 6) / d2 := by
        rw [le_div_iff₀ hd2_pos]; nlinarith
      refine (one_sub_prolateMaxEigenvalue_le_exp hN hK).trans ?_
      calc 400 * Real.exp (-6 * (K : ℝ)) = 10 * (40 * Real.exp (-6 * (K : ℝ))) := by ring
        _ ≤ 10 * (Real.exp 4 * Real.exp (-6 * (K : ℝ))) := by gcongr; linarith
        _ = 10 * Real.exp (4 - 6 * (K : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 10 * Real.exp (-(2 * (K : ℝ) - 6) / d2) := by gcongr

end ConcentrationBounds

/-! ### 4. Shifted-Sine Window and Exponential Bounds for Powers of Two -/

section ShiftedSine

/-- The unit-normalized shifted-sine taper `√(2 / N) * sin (π (n + 1/2) / N)` on `Fin N`. -/
noncomputable def shiftedSineCoeffs (N : ℕ) : Fin N → ℂ := fun n ↦
  ((Real.sqrt (2 / (N : ℝ)) * Real.sin (Real.pi * ((n.val : ℝ) + 1 / 2) / (N : ℝ)) : ℝ) : ℂ)

/-- Unfolding formula for `shiftedSineCoeffs`. -/
theorem shiftedSineCoeffs_def (N : ℕ) (n : Fin N) : shiftedSineCoeffs N n =
    ((Real.sqrt (2 / (N : ℝ)) * Real.sin (Real.pi * ((n.val : ℝ) + 1 / 2) / (N : ℝ)) : ℝ) : ℂ) :=
  rfl

/-- For `N ≥ 2`, the shifted-sine vector `shiftedSineCoeffs N` has unit `ℓ²` norm. -/
theorem shiftedSineCoeffs_norm_sq {N : ℕ} (hN : 2 ≤ N) :
    ∑ n : Fin N, ‖shiftedSineCoeffs N n‖ ^ 2 = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  simp_rw [show ∀ n : Fin N, ‖shiftedSineCoeffs N n‖ ^ 2 = (1 / (N : ℝ)) -
      (1 / (N : ℝ)) * Real.cos (2 * Real.pi * ((n.val : ℝ) + 1 / 2) / (N : ℝ)) from fun n ↦ by
    rw [shiftedSineCoeffs, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by positivity), Real.sin_sq_eq_half_sub,
      show 2 * (Real.pi * ((n.val : ℝ) + 1 / 2) / (N : ℝ)) =
        2 * Real.pi * ((n.val : ℝ) + 1 / 2) / (N : ℝ) by ring]; ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hcos_sum : ∑ n : Fin N, Real.cos (2 * Real.pi * ((n.val : ℝ) + 1 / 2) / (N : ℝ)) = 0 := by
    have hgeom := geom_sum_exp_two_pi_I N (by positivity : (0 : ℝ) < 1 / (N : ℝ))
      (by rw [div_lt_one hNpos]; exact_mod_cast (show 1 < N by omega))
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 2 * Real.pi * Complex.I * (N : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) =
        ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNc],
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div] at hgeom
    have hre := congrArg Complex.re (show Complex.exp (Real.pi * Complex.I / (N : ℂ)) *
        ∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ))
        = 0 by rw [hgeom, mul_zero])
    rw [Complex.zero_re, Finset.mul_sum, Complex.re_sum] at hre; rw [← hre]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.exp_add, show Real.pi * Complex.I / (N : ℂ) +
        2 * Real.pi * Complex.I * (n.val : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * ((n.val : ℝ) + 1 / 2) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; field_simp [hNc]; ring, Complex.exp_ofReal_mul_I_re]
  rw [hcos_sum, mul_zero, sub_zero, mul_one_div_cancel hNne]

/-- Closed-form magnitude of `trigPoly (shiftedSineCoeffs N) f` for `1 / (2 N) < f ≤ 1 / 2`. -/
theorem norm_trigPoly_shiftedSineCoeffs {N : ℕ} (hN : 2 ≤ N) {f : ℝ}
    (hf0 : 1 / (2 * (N : ℝ)) < f) (hf1 : f ≤ 1 / 2) :
    ‖trigPoly (shiftedSineCoeffs N) f‖ =
      Real.sqrt (2 / (N : ℝ)) *
        (|Real.cos (Real.pi * (N : ℝ) * f)| * Real.cos (Real.pi * f) *
          Real.sin (Real.pi / (2 * (N : ℝ)))) /
        (Real.sin (Real.pi * f) ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hBpos : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
  have hf_pos : 0 < f := hBpos.trans hf0
  set α : ℂ := Real.pi * Complex.I
  set u1 := f + 1 / (2 * (N : ℝ)); set u2 := f - 1 / (2 * (N : ℝ))
  have hu1_lt : u1 < 1 := by
    have : 1 / (2 * (N : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [u1]; linarith
  have hbranch : ∀ (s : ℝ), s = 1 ∨ s = -1 → 0 < f + s / (2 * (N : ℝ)) →
      f + s / (2 * (N : ℝ)) < 1 →
      Complex.exp ((s : ℂ) * α / (2 * (N : ℂ))) *
        ∑ n : Fin N, Complex.exp (2 * α * (n.val : ℂ) * ((f + s / (2 * (N : ℝ)) : ℝ) : ℂ)) =
        Complex.I * Complex.exp (α * ((N : ℂ) - 1) * (f : ℂ)) *
          (Real.cos (Real.pi * (N : ℝ) * f) : ℂ) /
          (Real.sin (Real.pi * (f + s / (2 * (N : ℝ)))) : ℂ) := fun s hs h0 h1 ↦ by
    have hsum := geom_sum_exp_two_pi_I N h0 h1
    rw [show ∑ n : Fin N, Complex.exp (2 * α * (n.val : ℂ) * ((f + s / (2 * (N : ℝ)) : ℝ) : ℂ)) =
        ∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) *
          ((f + s / (2 * (N : ℝ)) : ℝ) : ℂ)) from Finset.sum_congr rfl fun _ _ ↦ by
            congr 1; dsimp only [α]; ring, hsum, cexp_two_pi_I_sub_one]
    have hnum : Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) *
          ((f + s / (2 * (N : ℝ)) : ℝ) : ℂ)) - 1 =
        -2 * Complex.exp (α * (N : ℂ) * (f : ℂ)) * (Real.cos (Real.pi * (N : ℝ) * f) : ℂ) := by
      rw [show 2 * Real.pi * Complex.I * (N : ℂ) * ((f + s / (2 * (N : ℝ)) : ℝ) : ℂ) =
          2 * α * (N : ℂ) * (f : ℂ) + (s : ℂ) * α by
          dsimp only [α]; push_cast; field_simp [hNc],
        Complex.exp_add, show Complex.exp ((s : ℂ) * α) = -1 by
          rcases hs with rfl | rfl <;> simp [α, Complex.exp_neg, Complex.exp_pi_mul_I], mul_neg_one]
      have hc := cexp_two_pi_I_add_one ((N : ℝ) * f)
      rw [show Real.pi * ((N : ℝ) * f) = Real.pi * (N : ℝ) * f by ring] at hc
      have h1' : Complex.exp (2 * Real.pi * Complex.I * (((N : ℝ) * f : ℝ) : ℂ)) =
          Complex.exp (2 * α * (N : ℂ) * (f : ℂ)) := by congr 1; dsimp only [α]; push_cast; ring
      have h2' : Complex.exp (Real.pi * Complex.I * (((N : ℝ) * f : ℝ) : ℂ)) =
          Complex.exp (α * (N : ℂ) * (f : ℂ)) := by congr 1; dsimp only [α]; push_cast; ring
      rw [h1', h2'] at hc; linear_combination -hc
    set ss : ℂ := (Real.sin (Real.pi * (f + s / (2 * (N : ℝ)))) : ℂ)
    have hss : ss ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])).ne'
    have hden : Complex.exp (α * ((f + s / (2 * (N : ℝ)) : ℝ) : ℂ)) =
        Complex.exp (α * (f : ℂ)) * Complex.exp ((s : ℂ) * α / (2 * (N : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hNc]
    have htop : Complex.exp (α * (N : ℂ) * (f : ℂ)) =
        Complex.exp (α * ((N : ℂ) - 1) * (f : ℂ)) * Complex.exp (α * (f : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hdiv : Complex.exp ((s : ℂ) * α / (2 * (N : ℂ))) *
        ((-2 * (Complex.exp (α * ((N : ℂ) - 1) * (f : ℂ)) * Complex.exp (α * (f : ℂ))) *
          (Real.cos (Real.pi * (N : ℝ) * f) : ℂ)) /
        (2 * Complex.I * (Complex.exp (α * (f : ℂ)) *
          Complex.exp ((s : ℂ) * α / (2 * (N : ℂ)))) * ss)) =
        Complex.I * Complex.exp (α * ((N : ℂ) - 1) * (f : ℂ)) *
          (Real.cos (Real.pi * (N : ℝ) * f) : ℂ) / ss := by
      field_simp [hss, Complex.I_ne_zero, Complex.exp_ne_zero]; rw [Complex.I_sq]; ring
    dsimp only [α] at hnum hden htop hdiv ⊢
    rw [hnum, hden, htop]; exact hdiv
  have htrig : trigPoly (shiftedSineCoeffs N) f =
      ((Real.sqrt (2 / (N : ℝ)) : ℂ) / (2 * Complex.I)) *
        (Complex.exp ((1 : ℂ) * α / (2 * (N : ℂ))) *
          ∑ n : Fin N, Complex.exp (2 * α * (n.val : ℂ) * (u1 : ℂ)) -
        Complex.exp ((-1 : ℂ) * α / (2 * (N : ℂ))) *
          ∑ n : Fin N, Complex.exp (2 * α * (n.val : ℂ) * (u2 : ℂ))) := by
    rw [trigPoly_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    set θ : ℝ := Real.pi * ((n.val : ℝ) + 1 / 2) / (N : ℝ)
    simp only [shiftedSineCoeffs, Complex.ofReal_mul]
    rw [← Complex.exp_add, ← Complex.exp_add,
      show (1 : ℂ) * α / (2 * (N : ℂ)) + 2 * α * (n.val : ℂ) * (u1 : ℂ) =
        (θ : ℂ) * Complex.I + 2 * α * (n.val : ℂ) * (f : ℂ) by
        dsimp only [u1, θ, α]; push_cast; field_simp [hNc]; ring,
      show (-1 : ℂ) * α / (2 * (N : ℂ)) + 2 * α * (n.val : ℂ) * (u2 : ℂ) =
        (-(θ : ℂ)) * Complex.I + 2 * α * (n.val : ℂ) * (f : ℂ) by
        dsimp only [u2, θ, α]; push_cast; field_simp [hNc]; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_sin]
    dsimp only [α, θ]; field_simp [Complex.I_ne_zero]; ring
  have hb1 := hbranch 1 (Or.inl rfl) (by dsimp only [u1] at *; linarith) hu1_lt
  have hb2 := hbranch (-1) (Or.inr rfl)
    (by rw [show f + -1 / (2 * (N : ℝ)) = u2 by dsimp only [u2]; ring]; linarith)
    (by rw [show f + -1 / (2 * (N : ℝ)) = u2 by dsimp only [u2]; ring]; linarith)
  simp only [show f + 1 / (2 * (N : ℝ)) = u1 from rfl,
    show f + -1 / (2 * (N : ℝ)) = u2 by dsimp only [u2]; ring, Complex.ofReal_one,
    Complex.ofReal_neg] at hb1 hb2
  have hsu1 : 0 < Real.sin (Real.pi * u1) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by dsimp only [u1]; linarith))
      (by nlinarith [Real.pi_pos])
  have hsu2 : 0 < Real.sin (Real.pi * u2) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by dsimp only [u2]; linarith))
      (by nlinarith [Real.pi_pos, show u2 < 1 by dsimp only [u2]; linarith])
  have hreal : 1 / Real.sin (Real.pi * u1) - 1 / Real.sin (Real.pi * u2) =
      -(2 * Real.cos (Real.pi * f) * Real.sin (Real.pi / (2 * (N : ℝ)))) /
        (Real.sin (Real.pi * f) ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2) := by
    rw [div_sub_div _ _ hsu1.ne' hsu2.ne', one_mul, mul_one,
      show Real.pi * u1 = Real.pi * f + Real.pi / (2 * (N : ℝ)) by dsimp only [u1]; ring,
      show Real.pi * u2 = Real.pi * f - Real.pi / (2 * (N : ℝ)) by dsimp only [u2]; ring,
      Real.sin_sub, Real.sin_add]
    congr 1; · ring
    · nlinarith [Real.sin_sq_add_cos_sq (Real.pi * f),
        Real.sin_sq_add_cos_sq (Real.pi / (2 * (N : ℝ)))]
  have hclosed : trigPoly (shiftedSineCoeffs N) f =
      -Complex.exp (α * ((N : ℂ) - 1) * (f : ℂ)) *
        ((Real.sqrt (2 / (N : ℝ)) *
          (Real.cos (Real.pi * (N : ℝ) * f) * Real.cos (Real.pi * f) *
            Real.sin (Real.pi / (2 * (N : ℝ)))) /
          (Real.sin (Real.pi * f) ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2) : ℝ) : ℂ) := by
    rw [htrig, hb1, hb2,
      show Complex.I * Complex.exp (α * ((N : ℂ) - 1) * (f : ℂ)) *
            (Real.cos (Real.pi * (N : ℝ) * f) : ℂ) / (Real.sin (Real.pi * u1) : ℂ) -
          Complex.I * Complex.exp (α * ((N : ℂ) - 1) * (f : ℂ)) *
            (Real.cos (Real.pi * (N : ℝ) * f) : ℂ) / (Real.sin (Real.pi * u2) : ℂ) =
        Complex.I * Complex.exp (α * ((N : ℂ) - 1) * (f : ℂ)) *
          (Real.cos (Real.pi * (N : ℝ) * f) : ℂ) *
          (((1 / Real.sin (Real.pi * u1) - 1 / Real.sin (Real.pi * u2) : ℝ) : ℂ)) by
        push_cast; ring, hreal]; push_cast; field_simp [Complex.I_ne_zero]
  rw [hclosed, norm_mul, norm_neg, show α * ((N : ℂ) - 1) * (f : ℂ) =
      Real.pi * Complex.I * ((((N : ℝ) - 1) * f : ℝ) : ℂ) by dsimp only [α]; push_cast; ring,
    norm_cexp_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcos_nn : 0 ≤ Real.cos (Real.pi * f) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsinB : 0 < Real.sin (Real.pi / (2 * (N : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have h1lt : 1 < 2 * (N : ℝ) * f := by rwa [div_lt_iff₀ (by positivity), mul_comm] at hf0
  have hsin_lt : Real.sin (Real.pi / (2 * (N : ℝ))) < Real.sin (Real.pi * f) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (N : ℝ)) by positivity],
        by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  rw [abs_div, abs_of_pos (by nlinarith : 0 < Real.sin (Real.pi * f) ^ 2 -
      Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_mul, abs_mul, abs_of_nonneg hcos_nn, abs_of_pos hsinB]

/-- Explicit shifted-sine tail bound for `K = 1` (`W = 3 / (2 N)`) and `N ≥ 24`:
`1 - prolateMaxEigenvalue N _ (3 / (2 N)) ≤ exp (-4)`. -/
theorem one_sub_prolateMaxEigenvalue_one_le {N : ℕ} (hN : 24 ≤ N) :
    1 - prolateMaxEigenvalue N (by omega) (3 / (2 * (N : ℝ))) ≤ Real.exp (-4) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN24 : (24 : ℝ) ≤ N := by exact_mod_cast hN
  set W : ℝ := 3 / (2 * (N : ℝ)); set φ := shiftedSineCoeffs N
  have hW_pos : 0 < W := by positivity
  have hW_lt : W < 1 / 2 := by
    dsimp only [W]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hunit : ∑ n : Fin N, ‖φ n‖ ^ 2 = 1 := shiftedSineCoeffs_norm_sq (by omega)
  have heven : ∀ f : ℝ, ‖trigPoly φ (-f)‖ ^ 2 = ‖trigPoly φ f‖ ^ 2 := fun f ↦ by
    have hconj : trigPoly φ (-f) = star (trigPoly φ f) := by
      simp only [trigPoly_def, φ, shiftedSineCoeffs, Complex.star_def, map_sum, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 2
      simp only [map_ofNat, Complex.conj_I, map_natCast, Complex.ofReal_neg]; ring
    rw [hconj, norm_star]
  have hparseval := even_parseval_split φ W heven; rw [hunit] at hparseval
  have h1sub : 1 - prolateMaxEigenvalue N (by omega) W ≤
      2 * ∫ f in W..(1 / 2 : ℝ), ‖trigPoly φ f‖ ^ 2 := by
    linarith [prolateMaxEigenvalue_ge_unit (by omega) W φ hunit]
  set a := Real.sin (Real.pi * W); set b := Real.sin (Real.pi / (2 * (N : ℝ)))
  have hpiW_lt : Real.pi * W < 1 / 5 := by
    dsimp only [W]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have ha_ge : (99 / 100 : ℝ) * (Real.pi * W) ≤ a := by
    have h0 : 0 ≤ Real.pi * W := by positivity
    have h1 := Real.sin_ge_sub_cube h0
    have h2 : (Real.pi * W) ^ 2 ≤ 1 / 25 := by nlinarith
    have h3 : (Real.pi * W) ^ 3 ≤ (Real.pi * W) / 25 := by nlinarith
    dsimp only [a]; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hb_nn : 0 ≤ b := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have hb_le : b ≤ (34 / 100 : ℝ) * a := by
    have hb1 : b ≤ Real.pi / (2 * (N : ℝ)) := Real.sin_le (by positivity)
    have h3 : Real.pi * W = 3 * (Real.pi / (2 * (N : ℝ))) := by dsimp only [W]; ring
    linarith
  have hcont : ContinuousOn (fun f : ℝ ↦ Real.cos (Real.pi * f) / Real.sin (Real.pi * f) ^ 4)
      (Set.uIcc W (1 / 2)) := by
    rw [Set.uIcc_of_le hW_lt.le]
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 4).continuousOn
      fun f hf ↦ pow_ne_zero 4 (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (hW_pos.trans_le hf.1)) (by nlinarith [Real.pi_pos, hf.2])).ne'
  have hint : ∫ f in W..(1 / 2 : ℝ), ‖trigPoly φ f‖ ^ 2 ≤
      (2 / (N : ℝ) * b ^ 2 / (22 / 25 : ℝ) ^ 2) *
        ∫ f in W..(1 / 2 : ℝ), Real.cos (Real.pi * f) / Real.sin (Real.pi * f) ^ 4 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hW_lt.le
      (continuous_ii ((continuous_trigPoly φ).norm.pow 2) _ _)
      (continuousOn_ii (hcont.const_mul _)) fun f hf ↦ ?_
    have hf_gt : 1 / (2 * (N : ℝ)) < f := lt_of_lt_of_le (by
      dsimp only [W]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith) hf.1
    rw [norm_trigPoly_shiftedSineCoeffs (by omega) hf_gt hf.2, div_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    have hcos_nn : 0 ≤ Real.cos (Real.pi * f) := Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, hf.1], by nlinarith [Real.pi_pos, hf.2]⟩
    have ha_le : a ≤ Real.sin (Real.pi * f) := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, show 0 < Real.pi * W by positivity],
        by nlinarith [Real.pi_pos, hW_lt]⟩
      ⟨by nlinarith [Real.pi_pos, hf.1], by nlinarith [Real.pi_pos, hf.2]⟩
      (mul_le_mul_of_nonneg_left hf.1 Real.pi_pos.le)
    have hb_sf : b ≤ (34 / 100 : ℝ) * Real.sin (Real.pi * f) := hb_le.trans (by linarith)
    have hden2 : (22 / 25 : ℝ) ^ 2 * Real.sin (Real.pi * f) ^ 4 ≤
        (Real.sin (Real.pi * f) ^ 2 - b ^ 2) ^ 2 :=
      (by ring : (22 / 25 : ℝ) ^ 2 * Real.sin (Real.pi * f) ^ 4 =
        ((22 / 25 : ℝ) * Real.sin (Real.pi * f) ^ 2) ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (Real.sin (Real.pi * f))]) 2)
    have hnum : (|Real.cos (Real.pi * (N : ℝ) * f)| * Real.cos (Real.pi * f) * b) ^ 2 ≤
        Real.cos (Real.pi * f) * b ^ 2 := by
      rw [mul_pow, mul_pow]
      have hcN : |Real.cos (Real.pi * (N : ℝ) * f)| ^ 2 ≤ 1 := by
        nlinarith [Real.abs_cos_le_one (Real.pi * (N : ℝ) * f),
          abs_nonneg (Real.cos (Real.pi * (N : ℝ) * f))]
      have hcf : Real.cos (Real.pi * f) ^ 2 ≤ Real.cos (Real.pi * f) :=
        (sq (Real.cos (Real.pi * f))).symm ▸ mul_le_of_le_one_right hcos_nn (Real.cos_le_one _)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hcN hcf (sq_nonneg _) zero_le_one)
        (sq_nonneg b)).trans_eq (by ring)
    have hsin_pos : 0 < Real.sin (Real.pi * f) := ha_pos.trans_le ha_le
    calc 2 / (N : ℝ) * (|Real.cos (Real.pi * (N : ℝ) * f)| * Real.cos (Real.pi * f) * b) ^ 2 /
          (Real.sin (Real.pi * f) ^ 2 - b ^ 2) ^ 2
        ≤ (2 / (N : ℝ) * (Real.cos (Real.pi * f) * b ^ 2)) /
            ((22 / 25 : ℝ) ^ 2 * Real.sin (Real.pi * f) ^ 4) := by gcongr
      _ = 2 / (N : ℝ) * b ^ 2 / (22 / 25 : ℝ) ^ 2 *
            (Real.cos (Real.pi * f) / Real.sin (Real.pi * f) ^ 4) := by
          field_simp [hNpos.ne', hsin_pos.ne']
  have hftc : ∫ f in W..(1 / 2 : ℝ), Real.cos (Real.pi * f) / Real.sin (Real.pi * f) ^ 4 =
      (1 / (3 * Real.pi)) * ((a ^ 3)⁻¹ - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -(1 / (3 * Real.pi)) * (Real.sin (Real.pi * x) ^ 3)⁻¹)
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hW_lt.le] at ht
        have hst : Real.sin (Real.pi * t) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (hW_pos.trans_le ht.1)) (by nlinarith [Real.pi_pos, ht.2])).ne'
        have hin : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
            (Real.cos (Real.pi * t) * Real.pi) t := by
          simpa [Function.comp_def, mul_one] using
            (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
        have hd := ((hin.pow 3).inv (pow_ne_zero 3 hst)).const_mul (-(1 / (3 * Real.pi)))
        convert hd using 1; simp only [Pi.pow_apply]; field_simp [hst, Real.pi_ne_zero]; ring)
      (continuousOn_ii hcont),
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    dsimp only [a]; ring
  rw [hftc] at hint
  have hNa : (297 / 200 : ℝ) * Real.pi ≤ (N : ℝ) * a := by
    have h1 := mul_le_mul_of_nonneg_left ha_ge hNpos.le
    rwa [show (N : ℝ) * ((99 / 100 : ℝ) * (Real.pi * W)) = (297 / 200 : ℝ) * Real.pi by
      dsimp only [W]; field_simp [hNpos.ne']; ring] at h1
  have htail : 2 * ∫ f in W..(1 / 2 : ℝ), ‖trigPoly φ f‖ ^ 2 ≤ 15 / 1000 := by
    have h1 : (1 / (3 * Real.pi)) * ((a ^ 3)⁻¹ - 1) ≤ 1 / (3 * Real.pi * a ^ 3) := by
      have : (1 / (3 * Real.pi)) * ((a ^ 3)⁻¹ - 1) =
          1 / (3 * Real.pi * a ^ 3) - 1 / (3 * Real.pi) := by
        field_simp [Real.pi_ne_zero, ha_pos.ne']
      linarith [show (0 : ℝ) < 1 / (3 * Real.pi) by positivity]
    have h2 : 2 * ∫ f in W..(1 / 2 : ℝ), ‖trigPoly φ f‖ ^ 2 ≤
        4 * b ^ 2 / (3 * Real.pi * (N : ℝ) * a ^ 3 * (22 / 25 : ℝ) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity :
        0 ≤ 2 / (N : ℝ) * b ^ 2 / (22 / 25 : ℝ) ^ 2)
      exact (show 2 * ∫ f in W..(1 / 2 : ℝ), ‖trigPoly φ f‖ ^ 2 ≤
          2 * (2 / (N : ℝ) * b ^ 2 / (22 / 25 : ℝ) ^ 2 * (1 / (3 * Real.pi * a ^ 3))) by
        linarith).trans_eq (by field_simp [hNpos.ne', Real.pi_ne_zero, ha_pos.ne']; ring)
    refine h2.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have hb2 : b ^ 2 ≤ (34 / 100 : ℝ) ^ 2 * a ^ 2 :=
      (pow_le_pow_left₀ hb_nn hb_le 2).trans_eq (by ring)
    have hpi2 : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
    have hNa2 : (297 / 200 : ℝ) * 9.85 ≤ Real.pi * ((N : ℝ) * a) := by
      have := mul_le_mul_of_nonneg_left hNa Real.pi_pos.le; nlinarith
    have hcoef : 4 * (34 / 100 : ℝ) ^ 2 ≤
        (15 / 1000 : ℝ) * (3 * (Real.pi * ((N : ℝ) * a)) * (22 / 25 : ℝ) ^ 2) := by nlinarith
    have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg a)
    nlinarith [show 15 / 1000 * (3 * Real.pi * (N : ℝ) * a ^ 3 * (22 / 25 : ℝ) ^ 2) =
      15 / 1000 * (3 * (Real.pi * ((N : ℝ) * a)) * (22 / 25 : ℝ) ^ 2) * a ^ 2 by ring]
  have hexp4 : (15 / 1000 : ℝ) ≤ Real.exp (-4) := by
    rw [show (-4 : ℝ) = ((4 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (15 / 1000 : ℝ) ≤ (0.3678 : ℝ) ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) (lt_trans (by norm_num) Real.exp_neg_one_gt_d9).le 4)
  exact h1sub.trans (htail.trans hexp4)

/-- Unified exponential bound `1 - prolateMaxEigenvalue N _ ((2^m - 1) / (2 N)) ≤ exp (-2^m)`
for `m ≥ 2` (with `N ≥ 24` when `m = 2`, and `2^m < N` when `m ≥ 3`). -/
theorem one_sub_prolateMaxEigenvalue_le_exp_neg_pow_two {m N : ℕ} (hm : 2 ≤ m)
    (hN : if m = 2 then 24 ≤ N else 2 ^ m < N) :
    1 - prolateMaxEigenvalue N (if hm2 : m = 2 then by simp only [hm2, ite_true] at hN; omega
        else by simp only [hm2, ite_false] at hN; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hN)
        (((2 ^ m : ℕ) - 1 : ℝ) / (2 * (N : ℝ))) ≤
      Real.exp (-(2 ^ m : ℝ)) := by
  by_cases hm2 : m = 2
  · subst hm2; simp only [ite_true] at hN
    simpa only [show ((2 ^ 2 : ℕ) - 1 : ℝ) = 3 by norm_num,
      show (-(2 ^ 2 : ℝ)) = -4 by norm_num] using one_sub_prolateMaxEigenvalue_one_le hN
  · simp only [hm2, ite_false] at hN
    have hpow8 : 8 ≤ 2 ^ m := (by norm_num : 8 = 2 ^ 3).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    set K : ℕ := 2 ^ (m - 1) - 1
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
    have hK_lt : 2 * K + 1 < N := by dsimp only [K]; omega
    have hW_eq : (2 * (K : ℝ) + 1) / (2 * (N : ℝ)) = (((2 ^ m : ℕ) - 1 : ℝ) / (2 * (N : ℝ))) := by
      congr 1; have hcast : ((2 * K + 1 : ℕ) : ℝ) + 1 = ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp only [K]; omega : 2 * K + 1 + 1 = 2 ^ m)
      have hcast' : 2 * (K : ℝ) + 1 + 1 = ((2 ^ m : ℕ) : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast
      linarith
    have hbase := one_sub_prolateMaxEigenvalue_le_exp (by omega : 2 ≤ N) hK_lt
    rw [hW_eq] at hbase
    have h400 : (400 : ℝ) ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (400 : ℝ) ≤ (2 : ℝ) ^ 10).trans
        (pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le 10)
    have hK_cast : 6 * (K : ℝ) = 3 * (2 ^ m : ℝ) - 6 := by
      have : (2 * K + 2 : ℝ) = (2 ^ m : ℝ) := by
        exact_mod_cast (by dsimp only [K]; omega : 2 * K + 2 = 2 ^ m)
      linarith
    have h8R : (8 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast hpow8
    refine hbase.trans ?_
    calc 400 * Real.exp (-6 * (K : ℝ)) ≤ Real.exp 10 * Real.exp (-6 * (K : ℝ)) := by gcongr
      _ = Real.exp (16 - 3 * (2 ^ m : ℝ)) := by rw [← Real.exp_add]; congr 1; linarith
      _ ≤ Real.exp (-(2 ^ m : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- Dyadic corollary of `one_sub_prolateMaxEigenvalue_le_exp_neg_pow_two` for `N = 2 ^ (l + m)`
with `l ≥ 3` and `m ≥ 2`. -/
theorem one_sub_prolateMaxEigenvalue_dyadic {l m : ℕ} (hl : 3 ≤ l) (hm : 2 ≤ m) :
    1 - prolateMaxEigenvalue (2 ^ (l + m)) (by positivity)
        (((2 ^ m : ℕ) - 1 : ℝ) / (2 * ((2 ^ (l + m) : ℕ) : ℝ))) ≤
      Real.exp (-(2 ^ m : ℝ)) :=
  one_sub_prolateMaxEigenvalue_le_exp_neg_pow_two hm <| by
    split_ifs with hm2
    · subst hm2; exact (by norm_num : 24 ≤ 2 ^ 5).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)

end ShiftedSine

/-! ### 5. Upper Bound at Minimal Bandwidth `W = 1 / (2 N)` -/

section MinimalBandwidth

private lemma toeplitz_double_sum_eq (N : ℕ) (a : ℕ → ℝ) :
    ∑ m : Fin N, ∑ n : Fin N, a (if n.val ≤ m.val then m.val - n.val else n.val - m.val) =
      (N : ℝ) * a 0 + 2 * ∑ k ∈ Finset.Ico 1 N, ((N - k : ℕ) : ℝ) * a k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.sum_univ_castSucc]; rw [Finset.sum_add_distrib]
    have hsum1 : ∑ m : Fin N, a (N - m.val) = ∑ k ∈ Finset.Ico 1 (N + 1), a k :=
      Finset.sum_bij (fun m _ ↦ N - m.val) (fun m _ ↦ by rw [Finset.mem_Ico]; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; exact ⟨⟨N - k, by omega⟩, Finset.mem_univ _, by
          dsimp; omega⟩) (fun _ _ ↦ rfl)
    have hcol : ∑ m : Fin N, a (if (Fin.last N).val ≤ (m.castSucc).val
        then (m.castSucc).val - (Fin.last N).val else (Fin.last N).val - (m.castSucc).val) =
        ∑ k ∈ Finset.Ico 1 (N + 1), a k := hsum1 ▸ Finset.sum_congr rfl fun m _ ↦ by
      simp only [Fin.val_last, Fin.val_castSucc, show ¬N ≤ m.val by omega, ↓reduceIte]
    have hrow : ∑ n : Fin N, a (if (n.castSucc).val ≤ (Fin.last N).val
        then (Fin.last N).val - (n.castSucc).val else (n.castSucc).val - (Fin.last N).val) =
        ∑ k ∈ Finset.Ico 1 (N + 1), a k := hsum1 ▸ Finset.sum_congr rfl fun n _ ↦ by
      simp only [Fin.val_last, Fin.val_castSucc, show n.val ≤ N by omega, ↓reduceIte]
    have hico : ∑ k ∈ Finset.Ico 1 (N + 1), ((N + 1 - k : ℕ) : ℝ) * a k =
        ∑ k ∈ Finset.Ico 1 N, ((N - k : ℕ) : ℝ) * a k + ∑ k ∈ Finset.Ico 1 (N + 1), a k := by
      rcases N with _ | N
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1)]
        simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
        rw [← add_assoc, ← Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
        rw [show ((N + 1 + 1 - k : ℕ) : ℝ) = ((N + 1 - k : ℕ) : ℝ) + 1 by
          exact_mod_cast (show N + 1 + 1 - k = N + 1 - k + 1 by omega)]; ring
    rw [hcol, hrow]; simp only [Fin.val_castSucc, le_refl, ↓reduceIte, Nat.sub_self]
    rw [ih, hico]; push_cast; ring

private lemma antitoneOn_sinc_pi :
    AntitoneOn (fun t : ℝ ↦ Real.sinc (Real.pi * t)) (Set.Icc 0 1) := by
  intro a ha b hb hab; dsimp only
  rcases ha.1.eq_or_lt with rfl | ha_pos
  · simp only [mul_zero, Real.sinc_zero]
    rcases hb.1.eq_or_lt with rfl | hb_pos
    · simp
    · rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos hb_pos).ne',
        div_le_one (mul_pos Real.pi_pos hb_pos)]
      exact Real.sin_le (mul_pos Real.pi_pos hb_pos).le
  · have hEq : ∀ t ∈ Set.Icc a b,
        Real.sinc (Real.pi * t) = Real.sin (Real.pi * t) / (Real.pi * t) := fun t ht ↦
      Real.sinc_of_ne_zero (mul_pos Real.pi_pos (ha_pos.trans_le ht.1)).ne'
    rw [hEq a ⟨le_rfl, hab⟩, hEq b ⟨hab, le_rfl⟩]
    let g : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * t) / (Real.pi * t)
    have hderiv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt g ((Real.pi * t * Real.cos (Real.pi * t) - Real.sin (Real.pi * t)) /
          (Real.pi * t ^ 2)) t := fun t ht ↦ by
      have ht0 : t ≠ 0 := (ha_pos.trans ht.1).ne'
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
          (Real.cos (Real.pi * t) * Real.pi) t := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
      have hd := h1.div (by simpa using (hasDerivAt_id t).const_mul Real.pi)
        (mul_ne_zero Real.pi_ne_zero ht0)
      convert hd using 1; field_simp [Real.pi_ne_zero, ht0]
    exact (antitoneOn_of_deriv_nonpos (f := g) (convex_Icc a b)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
        (continuous_const.mul continuous_id).continuousOn fun t ht ↦
          (mul_pos Real.pi_pos (ha_pos.trans_le ht.1)).ne')
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hderiv t ht).deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have hpt0 : 0 < Real.pi * t := mul_pos Real.pi_pos (ha_pos.trans ht.1)
        rcases lt_or_ge (Real.pi * t) (Real.pi / 2) with hlt | hge
        · have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
          have htan := Real.lt_tan hpt0 hlt
          rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan; linarith
        · have hpt_le : Real.pi * t ≤ Real.pi := by nlinarith [Real.pi_pos, ht.2, hb.2]
          nlinarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos]),
            Real.sin_nonneg_of_nonneg_of_le_pi hpt0.le hpt_le])
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hcos : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := fun t ht ↦ by
    have h0 := nonneg_of_deriv_nonneg (g := fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
      (g' := fun u ↦ Real.sin u - (u - u ^ 3 / 6)) (by norm_num) (fun u ↦ by
        have hd := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
        convert hd using 1; norm_num; ring) (fun u hu ↦ by linarith [Real.sin_ge_sub_cube hu]) ht
    linarith
  have h0 := nonneg_of_deriv_nonneg (g := fun u ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u)
    (g' := fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) (by norm_num) (fun u ↦ by
      have hd := (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
      convert hd using 1
      · funext v; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
      · norm_num; ring) (fun u hu ↦ by linarith [hcos u hu]) hx
  linarith

private lemma integral_one_sub_mul_sinc_sq_le :
    2 * ∫ t in (0 : ℝ)..1, (1 - t) * Real.sinc (Real.pi * t) ^ 2 ≤ 676 / 1000 := by
  set g : ℝ → ℝ := fun t ↦ (1 - t) * Real.sinc (Real.pi * t) ^ 2
  have hg_c : Continuous g := by unfold g; fun_prop
  have hI1 : 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t ≤ 14843 / 24000 := by
    have hcP : Continuous fun t : ℝ ↦ (1 - t) * (1 - (7 / 5 : ℝ) * t ^ 2) ^ 2 := by fun_prop
    have hint : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t ≤
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t) * (1 - (7 / 5 : ℝ) * t ^ 2) ^ 2 :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (continuous_ii hg_c _ _) (continuous_ii hcP _ _) fun t ht ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
          rcases ht.1.eq_or_lt with rfl | ht_pos
          · simp
          · have hs_nn : 0 ≤ Real.sinc (Real.pi * t) := by
              rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos ht_pos).ne']
              exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
                (by nlinarith [Real.pi_pos, ht.2])) (by positivity)
            refine pow_le_pow_left₀ hs_nn ?_ 2
            rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos ht_pos).ne',
              div_le_iff₀ (mul_pos Real.pi_pos ht_pos)]
            have hpi_lo : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
            have hpi_hi : Real.pi ^ 4 < 98.5 := by
              have : Real.pi ^ 2 < 9.9225 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
              nlinarith [sq_nonneg Real.pi]
            have hcoeff : (7 / 5 : ℝ) ≤ Real.pi ^ 2 / 6 - (Real.pi ^ 4 / 120) * t ^ 2 := by
              nlinarith [show t ^ 2 ≤ 1 / 4 by nlinarith [ht.1, ht.2]]
            have hmul := mul_le_mul_of_nonneg_left (show 1 - (Real.pi ^ 2 / 6 -
              (Real.pi ^ 4 / 120) * t ^ 2) * t ^ 2 ≤ 1 - (7 / 5 : ℝ) * t ^ 2 by
                nlinarith [sq_nonneg t]) (mul_pos Real.pi_pos ht_pos).le
            linarith [sin_le_taylor5 (mul_pos Real.pi_pos ht_pos).le,
              show Real.pi * t - (Real.pi * t) ^ 3 / 6 + (Real.pi * t) ^ 5 / 120 =
                Real.pi * t * (1 - (Real.pi ^ 2 / 6 - (Real.pi ^ 4 / 120) * t ^ 2) * t ^ 2) by
                ring]
    have hftc : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t) * (1 - (7 / 5 : ℝ) * t ^ 2) ^ 2 =
        14843 / 48000 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦
          t - t ^ 2 / 2 - (14 / 15 : ℝ) * t ^ 3 + (7 / 10 : ℝ) * t ^ 4 +
            (49 / 125 : ℝ) * t ^ 5 - (49 / 150 : ℝ) * t ^ 6) (fun t _ ↦ by
          have hd := (((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).sub
            ((hasDerivAt_pow 3 t).const_mul (14 / 15 : ℝ))).add
            ((hasDerivAt_pow 4 t).const_mul (7 / 10 : ℝ))).add
            ((hasDerivAt_pow 5 t).const_mul (49 / 125 : ℝ))).sub
            ((hasDerivAt_pow 6 t).const_mul (49 / 150 : ℝ))
          convert hd using 1
          · funext v; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
          · norm_num; ring) (continuous_ii hcP _ _)]; norm_num
    linarith
  have hI2 : 2 * ∫ t in (1 / 2 : ℝ)..(3 / 4 : ℝ), g t ≤ 54 / 1000 := by
    have hcs : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹ - t⁻¹) (Set.uIcc (1 / 2) (3 / 4)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact ((continuousOn_pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])).sub
        (continuousOn_id.inv₀ fun t ht ↦ ne_of_gt (show (0 : ℝ) < t by linarith [ht.1]))
    have hint : ∫ t in (1 / 2 : ℝ)..(3 / 4 : ℝ), g t ≤
        (1 / Real.pi ^ 2) * ∫ t in (1 / 2 : ℝ)..(3 / 4 : ℝ), ((t ^ 2)⁻¹ - t⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
        (continuous_ii hg_c _ _) (continuousOn_ii (hcs.const_mul _)) fun t ht ↦ ?_
      have ht0 : 0 < t := by linarith [ht.1]
      dsimp only [g]; rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos ht0).ne', div_pow]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.sin_sq_le_one _)
        (by positivity)) (by linarith [ht.2])).trans_eq (by field_simp [Real.pi_ne_zero, ht0.ne'])
    have hftc : ∫ t in (1 / 2 : ℝ)..(3 / 4 : ℝ), ((t ^ 2)⁻¹ - t⁻¹) =
        2 / 3 - Real.log 3 + Real.log 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ -x⁻¹ - Real.log x)
        (fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have hd := (hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)).neg.sub
            (Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0))
          rw [neg_neg] at hd; exact hd) (continuousOn_ii hcs),
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_one, Real.log_four_eq]; ring
    rw [hftc] at hint
    have h2pi2 : 2 * (1 / Real.pi ^ 2) ≤ 203 / 1000 := by
      rw [mul_one_div, div_le_iff₀ (pow_pos Real.pi_pos 2)]; nlinarith [Real.pi_gt_d2]
    nlinarith [Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hI3 : 2 * ∫ t in (3 / 4 : ℝ)..(1 : ℝ), g t ≤ 1 / 288 := by
    have hc3 : Continuous fun t : ℝ ↦ (16 / 9 : ℝ) * (1 - t) ^ 3 := by fun_prop
    have hint : ∫ t in (3 / 4 : ℝ)..(1 : ℝ), g t ≤
        ∫ t in (3 / 4 : ℝ)..(1 : ℝ), (16 / 9 : ℝ) * (1 - t) ^ 3 :=
      intervalIntegral.integral_mono_on (by norm_num : (3 / 4 : ℝ) ≤ 1)
        (continuous_ii hg_c _ _) (continuous_ii hc3 _ _) fun t ht ↦ by
          have ht0 : 0 < t := by linarith [ht.1]
          dsimp only [g]; rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos ht0).ne']
          have hsin_le : Real.sin (Real.pi * t) ≤ Real.pi * (1 - t) := by
            rw [show Real.pi * t = Real.pi - Real.pi * (1 - t) by ring, Real.sin_pi_sub]
            exact Real.sin_le (mul_nonneg Real.pi_pos.le (by linarith [ht.2]))
          have hs : Real.sin (Real.pi * t) / (Real.pi * t) ≤ (1 - t) / t := by
            rw [div_le_div_iff₀ (mul_pos Real.pi_pos ht0) ht0]; nlinarith
          have hsnn : 0 ≤ Real.sin (Real.pi * t) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, ht.2])
          have ht2 : (9 / 16 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
          have hsq := (pow_le_pow_left₀ (div_nonneg hsnn (by positivity)) hs 2).trans
            (by rw [div_pow, div_le_iff₀ (pow_pos ht0 2)]; nlinarith [sq_nonneg (1 - t)] :
              ((1 - t) / t) ^ 2 ≤ (16 / 9 : ℝ) * (1 - t) ^ 2)
          exact (mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr ht.2)).trans_eq (by ring)
    have hftc : ∫ t in (3 / 4 : ℝ)..(1 : ℝ), (16 / 9 : ℝ) * (1 - t) ^ 3 = 1 / 576 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ -(4 / 9 : ℝ) * (1 - x) ^ 4) (fun t _ ↦ by
          convert (((hasDerivAt_id' t).const_sub (1 : ℝ)).pow 4).const_mul
            (-(4 / 9 : ℝ)) using 1; norm_num; ring) (continuous_ii hc3 _ _)]; norm_num
    linarith
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (continuous_ii hg_c 0 (1 / 2)) (continuous_ii hg_c (1 / 2) (3 / 4))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (continuous_ii hg_c 0 (3 / 4)) (continuous_ii hg_c (3 / 4) 1)
  change 2 * ∫ t in (0 : ℝ)..1, g t ≤ 676 / 1000; linarith

/-- Frobenius trace-square upper bound on `(prolateMaxEigenvalue N hN (1 / (2 N))) ^ 2`. -/
theorem prolateMaxEigenvalue_zero_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (prolateMaxEigenvalue N hN (1 / (2 * (N : ℝ)))) ^ 2 ≤ 1 / (N : ℝ) + 676 / 1000 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set W : ℝ := 1 / (2 * (N : ℝ))
  have hsq := prolateMaxEigenvalue_sq_le_trace_sq hN W
  set a : ℕ → ℝ := fun k ↦ (1 / (N : ℝ) ^ 2) * Real.sinc (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2
  have hentry : ∀ m n : Fin N, (prolateEntry W m.val n.val) ^ 2 =
      a (if n.val ≤ m.val then m.val - n.val else n.val - m.val) := fun m n ↦ by
    rw [prolateEntry_def, show 2 * W = 1 / (N : ℝ) by dsimp only [W]; field_simp [hNpos.ne'],
      mul_pow, one_div, inv_pow, ← one_div]; congr 1
    by_cases hnm : n.val ≤ m.val
    · simp only [hnm, ↓reduceIte, Nat.cast_sub hnm]
      congr 2; dsimp only [W]; field_simp [hNpos.ne']
    · simp only [hnm, ↓reduceIte, Nat.cast_sub (by omega : m.val ≤ n.val)]
      rw [show 2 * Real.pi * W * ((m.val : ℝ) - (n.val : ℝ)) =
        -(Real.pi * ((n.val : ℝ) - (m.val : ℝ)) / (N : ℝ)) by
          dsimp only [W]; field_simp [hNpos.ne']; ring, Real.sinc_neg]
  simp_rw [hentry] at hsq; rw [toeplitz_double_sum_eq] at hsq
  set g : ℝ → ℝ := fun t ↦ (1 - t) * Real.sinc (Real.pi * t) ^ 2
  have hg_c : Continuous g := by unfold g; fun_prop
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
    have hs_nn : 0 ≤ Real.sinc (Real.pi * y) := by
      rcases hy.1.eq_or_lt with rfl | hy_pos
      · simp
      · rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos hy_pos).ne']
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos, hy.2])) (by positivity)
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hs_nn (antitoneOn_sinc_pi hx hy hxy) 2)
      (sq_nonneg _) (sub_nonneg.mpr hx.2)
  have hsum_eq : (N : ℝ) * a 0 + 2 * ∑ k ∈ Finset.Ico 1 N, ((N - k : ℕ) : ℝ) * a k =
      1 / (N : ℝ) + 2 * ((1 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N, g ((k : ℝ) / (N : ℝ))) := by
    rw [show (N : ℝ) * a 0 = 1 / (N : ℝ) by
        simp only [a, Nat.cast_zero, mul_zero, zero_div, Real.sinc_zero, one_pow, mul_one]
        field_simp [hNpos.ne']]; congr 2; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
    simp only [a, g, Nat.cast_sub hk.2.le,
      show Real.pi * ((k : ℝ) / (N : ℝ)) = Real.pi * (k : ℝ) / (N : ℝ) by ring]
    field_simp [hNpos.ne']
  have hriemann : (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 N, g ((k : ℝ) / (N : ℝ)) ≤
      ∫ t in (0 : ℝ)..1, g t := by
    rw [Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.Ico 1 N, (1 / (N : ℝ)) * g ((k : ℝ) / (N : ℝ)) ≤
        ∫ t in (((k - 1 : ℕ) : ℝ) / (N : ℝ))..((k : ℝ) / (N : ℝ)), g t := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      have hkm : (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ≤ (k : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show k - 1 ≤ k by omega)) hNpos.le
      have hlen : (k : ℝ) / (N : ℝ) - ((k - 1 : ℕ) : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        rw [Nat.cast_sub hk.1]; field_simp [hNpos.ne']; ring
      have hm := intervalIntegral.integral_mono_on hkm
        (continuous_ii continuous_const (((k - 1 : ℕ) : ℝ) / (N : ℝ)) ((k : ℝ) / (N : ℝ)))
        (continuous_ii hg_c _ _) (f := fun _ ↦ g ((k : ℝ) / (N : ℝ))) fun t ht ↦
          hg_anti ⟨(by positivity : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / (N : ℝ)).trans ht.1,
            ht.2.trans (by rw [div_le_one hNpos]; exact_mod_cast hk.2.le)⟩
            ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast hk.2.le⟩ ht.2
      rwa [intervalIntegral.integral_const, smul_eq_mul, hlen] at hm
    have hbij : ∑ k ∈ Finset.Ico 1 N,
        ∫ t in (((k - 1 : ℕ) : ℝ) / (N : ℝ))..((k : ℝ) / (N : ℝ)), g t =
        ∫ t in (0 : ℝ)..(((N - 1 : ℕ) : ℝ) / (N : ℝ)), g t := by
      have h1 : ∑ k ∈ Finset.Ico 1 N,
          ∫ t in (((k - 1 : ℕ) : ℝ) / (N : ℝ))..((k : ℝ) / (N : ℝ)), g t =
          ∑ j ∈ Finset.range (N - 1),
            ∫ t in ((j : ℝ) / (N : ℝ))..(((j + 1 : ℕ) : ℝ) / (N : ℝ)), g t :=
        Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
          (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; exact ⟨j + 1, by rw [Finset.mem_Ico]; omega,
            by omega⟩)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [show k - 1 + 1 = k by omega])
      rw [h1, intervalIntegral.sum_integral_adjacent_intervals
        (fun _ _ ↦ continuous_ii hg_c _ _)]; simp
    have htail : 0 ≤ ∫ t in (((N - 1 : ℕ) : ℝ) / (N : ℝ))..(1 : ℝ), g t :=
      intervalIntegral.integral_nonneg (by rw [div_le_one hNpos]; exact_mod_cast Nat.sub_le N 1)
        fun t ht ↦ mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (continuous_ii hg_c 0 (((N - 1 : ℕ) : ℝ) / (N : ℝ)))
      (continuous_ii hg_c (((N - 1 : ℕ) : ℝ) / (N : ℝ)) 1)
    linarith [Finset.sum_le_sum hstep]
  rw [hsum_eq] at hsq; linarith [integral_one_sub_mul_sinc_sq_le]

/-- For `N ≥ 16`, the largest prolate eigenvalue at minimal half-bandwidth `W = 1 / (2 N)` is
strictly less than `1 - 14 / 100`. -/
theorem prolateMaxEigenvalue_zero_lt {N : ℕ} (hN : 16 ≤ N) :
    prolateMaxEigenvalue N (by omega) (1 / (2 * (N : ℝ))) < 1 - 14 / 100 := by
  have hsq := prolateMaxEigenvalue_zero_sq_le (show 1 ≤ N by omega)
  have hinv : 1 / (N : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hnn := prolateMaxEigenvalue_nonneg (N := N) (by omega) (W := 1 / (2 * (N : ℝ)))
    (by positivity)
  nlinarith [show (1 / 16 : ℝ) + 676 / 1000 < (1 - 14 / 100 : ℝ) ^ 2 by norm_num]

/-- For `N ≥ 32`, the largest prolate eigenvalue at minimal half-bandwidth `W = 1 / (2 N)` is
strictly less than `1 - 15 / 100`. -/
theorem prolateMaxEigenvalue_zero_lt_of_ge_32 {N : ℕ} (hN : 32 ≤ N) :
    prolateMaxEigenvalue N (by omega) (1 / (2 * (N : ℝ))) < 1 - 15 / 100 := by
  have hsq := prolateMaxEigenvalue_zero_sq_le (show 1 ≤ N by omega)
  have hinv : 1 / (N : ℝ) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hnn := prolateMaxEigenvalue_nonneg (N := N) (by omega) (W := 1 / (2 * (N : ℝ)))
    (by positivity)
  nlinarith [show (1 / 32 : ℝ) + 676 / 1000 < (1 - 15 / 100 : ℝ) ^ 2 by norm_num]

end MinimalBandwidth

end Fourier
