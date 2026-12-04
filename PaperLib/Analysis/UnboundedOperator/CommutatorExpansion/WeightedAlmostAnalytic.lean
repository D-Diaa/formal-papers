/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.AlmostAnalytic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted Almost-Analytic Extensions and Japanese-Bracket Bounds

This module defines the scalar Japanese bracket `HelfferSjostrand.japScalar`, constructs the
weighted order-`m` almost-analytic extension `HelfferSjostrand.weightedAlmostAnalyticExt` with
cutoff scale proportional to `japScalar x`, establishes linearity and support properties of its
$\partial_{\bar{z}}$ derivative `HelfferSjostrand.dbarWeightedAlmostAnalyticExt`, and proves
weighted $\partial_{\bar{z}}$ integral bounds in `y` and on `ℝ × ℝ`.

## Main declarations

* `HelfferSjostrand.japScalar`: scalar Japanese bracket $\langle x \rangle = \sqrt{1 + x^2}$
  with smoothness, derivative, positivity, scaling, and `zpow` monotonicity API.
* `HelfferSjostrand.weightedAlmostAnalyticExt`, `HelfferSjostrand.dbarWeightedAlmostAnalyticExt`,
  `HelfferSjostrand.dxWeightedAlmostAnalyticExt`, `HelfferSjostrand.dyWeightedAlmostAnalyticExt`:
  weighted order-`m` almost-analytic extension and its first-order partial and
  $\partial_{\bar{z}}$ derivatives.
* `HelfferSjostrand.dbarWeightedAlmostAnalyticExt_add`,
  `HelfferSjostrand.dbarWeightedAlmostAnalyticExt_sub`: linearity of
  `dbarWeightedAlmostAnalyticExt` on `C^{m+1}` symbols.
* `HelfferSjostrand.dbarWeightedBoundConst`,
  `HelfferSjostrand.integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd_le`,
  `HelfferSjostrand.integrable_dbarWeightedAlmostAnalyticExt_mul_inv_pow`,
  `HelfferSjostrand.integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_le`,
  `HelfferSjostrand.integral_norm_dbarWeightedAlmostAnalyticExt_le_of_one_le`: weighted
  $\partial_{\bar{z}}$ integral estimates in $y$ and on $\mathbb{R} \times \mathbb{R}$.

## Source correspondence

* W. Hunziker and I. M. Sigal (2000), *Time-dependent scattering theory of $n$-body quantum
  systems*, Rev. Math. Phys. 12(8), 1033–1084, Appendix B.
* E. B. Davies (1995), *Spectral Theory and Differential Operators*, Cambridge Univ. Press, §2.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace HelfferSjostrand

section JapaneseBracket

/-- Scalar Japanese bracket `⟨x⟩ = √(1 + x ^ 2)` on `ℝ`. -/
def japScalar (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)

theorem japScalar_def (x : ℝ) : japScalar x = Real.sqrt (1 + x ^ 2) := by rfl

/-- The scalar Japanese bracket is bounded below by `1`. -/
@[simp]
theorem one_le_japScalar (x : ℝ) : 1 ≤ japScalar x := by
  rw [japScalar_def]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])

/-- The scalar Japanese bracket is strictly positive everywhere. -/
@[simp]
theorem japScalar_pos (x : ℝ) : 0 < japScalar x := lt_of_lt_of_le zero_lt_one (one_le_japScalar x)

/-- The scalar Japanese bracket is everywhere nonzero. -/
theorem japScalar_ne_zero (x : ℝ) : japScalar x ≠ 0 := (japScalar_pos x).ne'

/-- Squaring `japScalar x` recovers `1 + x ^ 2`. -/
theorem japScalar_sq (x : ℝ) : japScalar x ^ 2 = 1 + x ^ 2 := by
  rw [japScalar_def]; exact Real.sq_sqrt (by positivity)

/-- `japScalar` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_japScalar : ContDiff ℝ (⊤ : ℕ∞) japScalar := by
  rw [show japScalar = fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) from funext japScalar_def]
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity

/-- `japScalar` is continuous on `ℝ`. -/
theorem continuous_japScalar : Continuous japScalar := contDiff_japScalar.continuous

/-- Pointwise derivative of `japScalar`: `(d/dx) ⟨x⟩ = x / ⟨x⟩`. -/
theorem hasDerivAt_japScalar (x : ℝ) : HasDerivAt japScalar (x / japScalar x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have hd := h1.sqrt (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)
  rw [show (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) = japScalar from
    funext fun t ↦ (japScalar_def t).symm] at hd
  convert hd using 1
  have hne : Real.sqrt (1 + x ^ 2) ≠ 0 := japScalar_def x ▸ japScalar_ne_zero x
  rw [japScalar_def]; field_simp [hne]

/-- `deriv japScalar x = x / japScalar x`. -/
theorem deriv_japScalar (x : ℝ) : deriv japScalar x = x / japScalar x :=
  (hasDerivAt_japScalar x).deriv

/-- `|x| ≤ japScalar x` for all `x : ℝ`. -/
theorem abs_le_japScalar (x : ℝ) : |x| ≤ japScalar x := by
  rw [japScalar_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])

/-- `(japScalar x)⁻¹ ≤ 1` for all `x : ℝ`. -/
theorem inv_japScalar_le_one (x : ℝ) : (japScalar x)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_japScalar x)

/-- `japScalar` is monotone in `|x|`. -/
theorem japScalar_mono_of_abs_le {x y : ℝ} (hxy : |x| ≤ |y|) : japScalar x ≤ japScalar y := by
  rw [japScalar_def, japScalar_def]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y])

/-- On `{|x| ≤ M * R}` with `1 ≤ R`, `japScalar x ≤ √(1 + M ^ 2) * R`. -/
theorem japScalar_le_sqrt_mul_of_abs_le {M R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ M * R) :
    japScalar x ≤ Real.sqrt (1 + M ^ 2) * R := by
  rw [japScalar_def]
  have hsq : x ^ 2 ≤ (M * R) ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h1R : (1 : ℝ) ≤ R ^ 2 := by nlinarith
  calc Real.sqrt (1 + x ^ 2)
      ≤ Real.sqrt ((1 + M ^ 2) * R ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt (1 + M ^ 2) * Real.sqrt (R ^ 2) := Real.sqrt_mul (by positivity) (R ^ 2)
    _ = Real.sqrt (1 + M ^ 2) * R := by rw [Real.sqrt_sq (by linarith)]

/-- On `{|x| ≤ M * R}` with `1 ≤ R`, `R⁻¹ ≤ √(1 + M ^ 2) * (japScalar x)⁻¹`. -/
theorem inv_le_sqrt_mul_inv_japScalar {M R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ M * R) :
    R⁻¹ ≤ Real.sqrt (1 + M ^ 2) * (japScalar x)⁻¹ := by
  have hJ := japScalar_le_sqrt_mul_of_abs_le hR hx
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by linarith) (japScalar_pos x), one_mul]
  exact hJ

/-- Integer powers `japScalar x ^ a` are monotone in `a : ℤ`. -/
theorem japScalar_zpow_mono {a b : ℤ} (hab : a ≤ b) (x : ℝ) : japScalar x ^ a ≤ japScalar x ^ b :=
  zpow_le_zpow_right₀ (one_le_japScalar x) hab

/-- For `1 ≤ n`, `japScalar x ^ (k - n - 1) ≤ japScalar x ^ (k - 2)`. -/
theorem japScalar_zpow_le_of_one_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : ℝ) :
    japScalar x ^ ((k : ℤ) - (n : ℤ) - 1) ≤ japScalar x ^ ((k : ℤ) - 2) :=
  japScalar_zpow_mono (by omega) x

end JapaneseBracket

section WeightedAlmostAnalyticDef

private lemma continuous_sum_range_w {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {n : ℕ} {f : ℕ → α → E}
    (hf : ∀ j, j < n → Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ Finset.range n, f j x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

private lemma deriv_hsCutoff_eq_zero_of_two_le_abs_w {y : ℝ} (hy : 2 ≤ |y|) :
    deriv hsCutoff y = 0 := by
  let s : ℝ := if 0 ≤ y then 1 else -1
  have h1 : Tendsto (fun n : ℕ ↦ y + s / ((n : ℝ) + 1)) atTop (𝓝 y) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := y)).add
      ((tendsto_const_nhds (x := s)).div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have ht := continuous_deriv_hsCutoff.continuousAt.tendsto.comp h1
  dsimp only [Function.comp_def] at ht
  have h0 : ∀ n : ℕ, deriv hsCutoff (y + s / ((n : ℝ) + 1)) = 0 := fun n ↦ by
    refine deriv_hsCutoff_eq_zero_of_two_lt_abs ?_
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp only [s]
    split_ifs with hy0
    · rw [abs_of_nonneg hy0] at hy
      rw [abs_of_pos (by positivity)]; linarith
    · rw [abs_of_neg (not_le.mp hy0)] at hy
      have hneg : y + (-1 : ℝ) / ((n : ℝ) + 1) < 0 := by rw [neg_div]; linarith
      rw [abs_of_neg hneg]; rw [neg_div]; linarith
  simp_rw [h0] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma continuous_taylorSum_w {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    Continuous (fun p : ℝ × ℝ ↦ ∑ j ∈ Finset.range (m + 1),
      (I * (p.2 : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f p.1) := by
  refine continuous_sum_range_w fun j hj ↦ ?_
  have hc := hf.continuous_iteratedDeriv j
    (Nat.cast_le.mpr ((Nat.lt_succ_iff.mp hj).trans (Nat.le_succ m)))
  exact (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow j).div_const
    _).mul (hc.comp continuous_fst)

/-- Weighted order-`m` almost-analytic extension of `f : ℝ → ℂ` with cutoff scale `japScalar x`:
`f̃_m^w(x, y) = hsCutoff(y / ⟨x⟩) * ∑ j ≤ m, ((I * y)^j / j!) * f^{(j)}(x)`. -/
def weightedAlmostAnalyticExt (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((hsCutoff (y / japScalar x) : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
    (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x

theorem weightedAlmostAnalyticExt_def (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    weightedAlmostAnalyticExt m f x y =
      ((hsCutoff (y / japScalar x) : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
        (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x := by rfl

/-- Cauchy–Riemann `∂_z̄ = (1/2)(∂_x + I ∂_y)` derivative of `weightedAlmostAnalyticExt m f`. -/
def dbarWeightedAlmostAnalyticExt (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((hsCutoff (y / japScalar x) : ℝ) : ℂ) * (2⁻¹ : ℂ) *
      ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ) * iteratedDeriv (m + 1) f x) +
    (2⁻¹ : ℂ) * ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) *
      ((-((x * y / japScalar x ^ 3 : ℝ) : ℂ)) + I * ((japScalar x)⁻¹ : ℂ)) *
      ∑ j ∈ Finset.range (m + 1),
        (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x

theorem dbarWeightedAlmostAnalyticExt_def (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    dbarWeightedAlmostAnalyticExt m f x y =
      ((hsCutoff (y / japScalar x) : ℝ) : ℂ) * (2⁻¹ : ℂ) *
          ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ) * iteratedDeriv (m + 1) f x) +
        (2⁻¹ : ℂ) * ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) *
          ((-((x * y / japScalar x ^ 3 : ℝ) : ℂ)) + I * ((japScalar x)⁻¹ : ℂ)) *
          ∑ j ∈ Finset.range (m + 1),
            (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x := by rfl

/-- Additivity of `dbarWeightedAlmostAnalyticExt` on `C^{m+1}` symbols. -/
theorem dbarWeightedAlmostAnalyticExt_add {m : ℕ} {f g : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hg : ContDiff ℝ (m + 1) g) (x y : ℝ) :
    dbarWeightedAlmostAnalyticExt m (fun t ↦ f t + g t) x y =
      dbarWeightedAlmostAnalyticExt m f x y + dbarWeightedAlmostAnalyticExt m g x y := by
  rw [show (fun t : ℝ ↦ f t + g t) = f + g from rfl, dbarWeightedAlmostAnalyticExt_def,
    dbarWeightedAlmostAnalyticExt_def, dbarWeightedAlmostAnalyticExt_def,
    iteratedDeriv_add hf.contDiffAt hg.contDiffAt]
  have hsum : (∑ j ∈ Finset.range (m + 1),
        (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j (f + g) x) =
      (∑ j ∈ Finset.range (m + 1),
        (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x) +
      (∑ j ∈ Finset.range (m + 1),
        (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j g x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : (j : WithTop ℕ∞) ≤ (m + 1 : ℕ) :=
      Nat.cast_le.mpr ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ m))
    rw [iteratedDeriv_add (hf.of_le hj_le).contDiffAt (hg.of_le hj_le).contDiffAt, mul_add]
  rw [hsum]; ring

/-- Linearity under subtraction of `dbarWeightedAlmostAnalyticExt` on `C^{m+1}` symbols. -/
theorem dbarWeightedAlmostAnalyticExt_sub {m : ℕ} {f g : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hg : ContDiff ℝ (m + 1) g) (x y : ℝ) :
    dbarWeightedAlmostAnalyticExt m (fun t ↦ f t - g t) x y =
      dbarWeightedAlmostAnalyticExt m f x y - dbarWeightedAlmostAnalyticExt m g x y := by
  have hfg : ContDiff ℝ (m + 1) (fun t ↦ f t - g t) := hf.sub hg
  have h := dbarWeightedAlmostAnalyticExt_add hfg hg x y
  simp only [sub_add_cancel] at h
  linear_combination -h

/-- Pointwise partial derivative of `weightedAlmostAnalyticExt m f` with respect to `x`. -/
def dxWeightedAlmostAnalyticExt (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((hsCutoff (y / japScalar x) : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
      (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv (j + 1) f x +
    ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) * (-((x * y / japScalar x ^ 3 : ℝ) : ℂ)) *
      ∑ j ∈ Finset.range (m + 1),
        (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x

theorem dxWeightedAlmostAnalyticExt_def (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    dxWeightedAlmostAnalyticExt m f x y =
      ((hsCutoff (y / japScalar x) : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
          (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv (j + 1) f x +
        ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) * (-((x * y / japScalar x ^ 3 : ℝ) : ℂ)) *
          ∑ j ∈ Finset.range (m + 1),
            (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x := by rfl

/-- Pointwise partial derivative of `weightedAlmostAnalyticExt m f` with respect to `y`. -/
def dyWeightedAlmostAnalyticExt (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) * ((japScalar x)⁻¹ : ℂ) *
      ∑ j ∈ Finset.range (m + 1),
        (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x +
    ((hsCutoff (y / japScalar x) : ℝ) : ℂ) * ∑ j ∈ Finset.range m,
      (I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x

theorem dyWeightedAlmostAnalyticExt_def (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    dyWeightedAlmostAnalyticExt m f x y =
      ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) * ((japScalar x)⁻¹ : ℂ) *
          ∑ j ∈ Finset.range (m + 1),
            (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x +
        ((hsCutoff (y / japScalar x) : ℝ) : ℂ) * ∑ j ∈ Finset.range m,
          (I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x := by rfl

/-- Cauchy–Riemann decomposition `2 ∂_z̄ f̃_m^w = ∂_x f̃_m^w + I ∂_y f̃_m^w`. -/
theorem two_mul_dbarWeightedAlmostAnalyticExt_eq (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    2 * dbarWeightedAlmostAnalyticExt m f x y =
      dxWeightedAlmostAnalyticExt m f x y + I * dyWeightedAlmostAnalyticExt m f x y := by
  rw [dbarWeightedAlmostAnalyticExt_def, dxWeightedAlmostAnalyticExt_def,
    dyWeightedAlmostAnalyticExt_def]
  have hsum :
      (∑ j ∈ Finset.range (m + 1),
          (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv (j + 1) f x) +
        I * (∑ j ∈ Finset.range m,
          (I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) =
      (I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ) * iteratedDeriv (m + 1) f x := by
    rw [Finset.sum_range_succ, Finset.mul_sum]
    have hneg : ∀ j ∈ Finset.range m,
        I * ((I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) =
        -((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv (j + 1) f x) := fun j _ ↦ by
      calc _ = ((I * I) * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) *
                iteratedDeriv (j + 1) f x := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]; ring
  have h2 := congrArg (((hsCutoff (y / japScalar x) : ℝ) : ℂ) * ·) hsum
  linear_combination -h2

/-- `weightedAlmostAnalyticExt m f` has partial derivative `dxWeightedAlmostAnalyticExt m f` in
its first variable whenever `f` is `C^{m+1}`. -/
theorem hasDerivAt_weightedAlmostAnalyticExt_fst {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ weightedAlmostAnalyticExt m f t y)
      (dxWeightedAlmostAnalyticExt m f x y) x := by
  simp_rw [weightedAlmostAnalyticExt_def]; rw [dxWeightedAlmostAnalyticExt_def]
  have harg : HasDerivAt (fun t : ℝ ↦ y / japScalar t) (-(x * y / japScalar x ^ 3)) x := by
    convert (hasDerivAt_const x y).div (hasDerivAt_japScalar x) (japScalar_ne_zero x) using 1
    have hne := japScalar_ne_zero x; field_simp [hne]; ring
  have hχ : HasDerivAt (fun t : ℝ ↦ ((hsCutoff (y / japScalar t) : ℝ) : ℂ))
      (((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) *
        (-((x * y / japScalar x ^ 3 : ℝ) : ℂ))) x := by
    simpa [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_neg] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((hsCutoff_contDiff.differentiable (by simp) _).hasDerivAt.comp x harg)
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
        (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f t)
      (∑ j ∈ Finset.range (m + 1),
        (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv (j + 1) f x) x := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hd : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv j
        (by exact_mod_cast Finset.mem_range.mp hj) x).hasDerivAt
    exact hd.const_mul _
  convert hχ.mul hsum using 1; ring

/-- `weightedAlmostAnalyticExt m f` has partial derivative `dyWeightedAlmostAnalyticExt m f` in
its second variable. -/
theorem hasDerivAt_weightedAlmostAnalyticExt_snd (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ weightedAlmostAnalyticExt m f x t)
      (dyWeightedAlmostAnalyticExt m f x y) y := by
  simp_rw [weightedAlmostAnalyticExt_def]; rw [dyWeightedAlmostAnalyticExt_def]
  have harg : HasDerivAt (fun t : ℝ ↦ t / japScalar x) ((japScalar x)⁻¹) y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const (japScalar x)
  have hχ : HasDerivAt (fun t : ℝ ↦ ((hsCutoff (t / japScalar x) : ℝ) : ℂ))
      (((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) * ((japScalar x)⁻¹ : ℂ)) y := by
    simpa [Function.comp_def, Complex.ofReal_mul] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
        ((hsCutoff_contDiff.differentiable (by simp) _).hasDerivAt.comp y harg)
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
        (I * (t : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x)
      (∑ j ∈ Finset.range m,
        (I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) y := by
    have hterm : ∀ j ∈ Finset.range (m + 1),
        HasDerivAt
          (fun t : ℝ ↦ (I * (t : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x)
          (if j = 0 then 0 else
            (I * (I * (y : ℂ)) ^ (j - 1) / (Nat.factorial (j - 1) : ℂ)) *
              iteratedDeriv j f x) y := fun j _ ↦ by
      cases j with
      | zero =>
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte]
        exact hasDerivAt_const y (f x)
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have ht : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I y := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
            (hasDerivAt_id y)).const_mul I
        have hpow : HasDerivAt (fun t : ℝ ↦ (I * (t : ℂ)) ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * (I * (y : ℂ)) ^ k * I) y := ht.pow (k + 1)
        have hmul := (hpow.div_const (Nat.factorial (k + 1) : ℂ)).mul_const
          (iteratedDeriv (k + 1) f x)
        have hcoeff : (((k + 1 : ℕ) : ℂ) * (I * (y : ℂ)) ^ k * I) /
            (Nat.factorial (k + 1) : ℂ) = I * (I * (y : ℂ)) ^ k / (Nat.factorial k : ℂ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp [hk0]
        rwa [hcoeff] at hmul
    convert HasDerivAt.fun_sum hterm using 1
    rw [Finset.sum_range_succ']; simp
  exact hχ.mul hsum

private lemma continuous_hsCutoff_div_japScalar :
    Continuous (fun p : ℝ × ℝ ↦ ((hsCutoff (p.2 / japScalar p.1) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp
    (hsCutoff_continuous.comp (continuous_snd.div (continuous_japScalar.comp continuous_fst)
      fun p ↦ japScalar_ne_zero p.1))

private lemma continuous_deriv_hsCutoff_div_japScalar :
    Continuous (fun p : ℝ × ℝ ↦ ((deriv hsCutoff (p.2 / japScalar p.1) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp
    (continuous_deriv_hsCutoff.comp (continuous_snd.div (continuous_japScalar.comp continuous_fst)
      fun p ↦ japScalar_ne_zero p.1))

/-- Joint continuity of `weightedAlmostAnalyticExt m f` on `ℝ × ℝ` for `f ∈ C^{m+1}`. -/
theorem continuous_weightedAlmostAnalyticExt {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    Continuous (Function.uncurry (weightedAlmostAnalyticExt m f)) := by
  rw [show Function.uncurry (weightedAlmostAnalyticExt m f) = fun p : ℝ × ℝ ↦
      ((hsCutoff (p.2 / japScalar p.1) : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
        (I * (p.2 : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f p.1 from
    funext fun p ↦ weightedAlmostAnalyticExt_def m f p.1 p.2]
  exact continuous_hsCutoff_div_japScalar.mul (continuous_taylorSum_w hf)

/-- Joint continuity of `dxWeightedAlmostAnalyticExt m f` on `ℝ × ℝ` for `f ∈ C^{m+1}`. -/
theorem continuous_dxWeightedAlmostAnalyticExt {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    Continuous (Function.uncurry (dxWeightedAlmostAnalyticExt m f)) := by
  rw [show Function.uncurry (dxWeightedAlmostAnalyticExt m f) = fun p : ℝ × ℝ ↦
      ((hsCutoff (p.2 / japScalar p.1) : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
          (I * (p.2 : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv (j + 1) f p.1 +
        ((deriv hsCutoff (p.2 / japScalar p.1) : ℝ) : ℂ) *
          (-((p.1 * p.2 / japScalar p.1 ^ 3 : ℝ) : ℂ)) *
          ∑ j ∈ Finset.range (m + 1),
            (I * (p.2 : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f p.1 from
    funext fun p ↦ dxWeightedAlmostAnalyticExt_def m f p.1 p.2]
  have hwt : Continuous (fun p : ℝ × ℝ ↦ (-((p.1 * p.2 / japScalar p.1 ^ 3 : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.comp ((continuous_fst.mul continuous_snd).div
      ((continuous_japScalar.comp continuous_fst).pow 3)
      fun p ↦ pow_ne_zero 3 (japScalar_ne_zero p.1))).neg
  refine (continuous_hsCutoff_div_japScalar.mul (continuous_sum_range_w fun j hj ↦ ?_)).add
    ((continuous_deriv_hsCutoff_div_japScalar.mul hwt).mul (continuous_taylorSum_w hf))
  have hc := hf.continuous_iteratedDeriv (j + 1)
    (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.lt_succ_iff.mp hj)))
  exact (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow j).div_const
    _).mul (hc.comp continuous_fst)

/-- Joint continuity of `dyWeightedAlmostAnalyticExt m f` on `ℝ × ℝ` for `f ∈ C^{m+1}`. -/
theorem continuous_dyWeightedAlmostAnalyticExt {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    Continuous (Function.uncurry (dyWeightedAlmostAnalyticExt m f)) := by
  rw [show Function.uncurry (dyWeightedAlmostAnalyticExt m f) = fun p : ℝ × ℝ ↦
      ((deriv hsCutoff (p.2 / japScalar p.1) : ℝ) : ℂ) * ((japScalar p.1)⁻¹ : ℂ) *
          ∑ j ∈ Finset.range (m + 1),
            (I * (p.2 : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f p.1 +
        ((hsCutoff (p.2 / japScalar p.1) : ℝ) : ℂ) * ∑ j ∈ Finset.range m,
          (I * (I * (p.2 : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f p.1 from
    funext fun p ↦ dyWeightedAlmostAnalyticExt_def m f p.1 p.2]
  have hinv : Continuous (fun p : ℝ × ℝ ↦ ((japScalar p.1)⁻¹ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_japScalar.comp continuous_fst)).inv₀
      fun p ↦ Complex.ofReal_ne_zero.mpr (japScalar_ne_zero p.1)
  refine ((continuous_deriv_hsCutoff_div_japScalar.mul hinv).mul (continuous_taylorSum_w hf)).add
    (continuous_hsCutoff_div_japScalar.mul (continuous_sum_range_w fun j hj ↦ ?_))
  have hc := hf.continuous_iteratedDeriv (j + 1)
    (Nat.cast_le.mpr ((Nat.succ_le_of_lt hj).trans (Nat.le_succ m)))
  exact ((continuous_const.mul ((continuous_const.mul
    (Complex.continuous_ofReal.comp continuous_snd)).pow j)).div_const _).mul
    (hc.comp continuous_fst)

/-- Joint continuity of `dbarWeightedAlmostAnalyticExt m f` on `ℝ × ℝ` for `f ∈ C^{m+1}`. -/
theorem continuous_dbarWeightedAlmostAnalyticExt {m : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) :
    Continuous (Function.uncurry (dbarWeightedAlmostAnalyticExt m f)) := by
  rw [show Function.uncurry (dbarWeightedAlmostAnalyticExt m f) = fun p : ℝ × ℝ ↦
      (2⁻¹ : ℂ) * (dxWeightedAlmostAnalyticExt m f p.1 p.2 +
        I * dyWeightedAlmostAnalyticExt m f p.1 p.2) from funext fun p ↦ by
    rw [Function.uncurry_apply_pair, ← two_mul_dbarWeightedAlmostAnalyticExt_eq]; ring]
  exact continuous_const.mul ((continuous_dxWeightedAlmostAnalyticExt hf).add
    (continuous_const.mul (continuous_dyWeightedAlmostAnalyticExt hf)))

/-- Continuity of `y ↦ dbarWeightedAlmostAnalyticExt m f x y` for each fixed `x : ℝ`. -/
theorem continuous_dbarWeightedAlmostAnalyticExt_snd (m : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    Continuous (fun y : ℝ ↦ dbarWeightedAlmostAnalyticExt m f x y) := by
  rw [show (fun y : ℝ ↦ dbarWeightedAlmostAnalyticExt m f x y) = fun y : ℝ ↦
      ((hsCutoff (y / japScalar x) : ℝ) : ℂ) * (2⁻¹ : ℂ) *
          ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ) * iteratedDeriv (m + 1) f x) +
        (2⁻¹ : ℂ) * ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) *
          ((-((x * y / japScalar x ^ 3 : ℝ) : ℂ)) + I * ((japScalar x)⁻¹ : ℂ)) *
          ∑ j ∈ Finset.range (m + 1),
            (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x from
    funext fun y ↦ dbarWeightedAlmostAnalyticExt_def m f x y]
  have hχ : Continuous (fun y : ℝ ↦ ((hsCutoff (y / japScalar x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hsCutoff_continuous.comp (continuous_id.div_const _))
  have hdχ : Continuous (fun y : ℝ ↦ ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_deriv_hsCutoff.comp (continuous_id.div_const _))
  have hwt : Continuous (fun y : ℝ ↦
      (-((x * y / japScalar x ^ 3 : ℝ) : ℂ)) + I * ((japScalar x)⁻¹ : ℂ)) :=
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).div_const _)).neg).add continuous_const
  refine ((hχ.mul continuous_const).mul ((((continuous_const.mul Complex.continuous_ofReal).pow
    m).div_const _).mul continuous_const)).add (((continuous_const.mul hdχ).mul hwt).mul
    (continuous_sum_range_w fun j _ ↦ (((continuous_const.mul Complex.continuous_ofReal).pow
      j).div_const _).mul continuous_const))

/-- On the real axis `y = 0`, `weightedAlmostAnalyticExt m f x 0 = f x`. -/
@[simp]
theorem weightedAlmostAnalyticExt_zero_right (m : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    weightedAlmostAnalyticExt m f x 0 = f x := by
  rw [weightedAlmostAnalyticExt_def, zero_div, hsCutoff_eq_one_of_abs_le_one (by simp),
    Complex.ofReal_one, one_mul, Finset.sum_range_succ']
  simp

/-- Inside the strip `|y| ≤ 1`, `weightedAlmostAnalyticExt` coincides with `almostAnalyticExt`. -/
theorem weightedAlmostAnalyticExt_eq_almostAnalyticExt_of_abs_le_one (m : ℕ) (f : ℝ → ℂ)
    (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    weightedAlmostAnalyticExt m f x y = almostAnalyticExt m f x y := by
  have hy_j : |y / japScalar x| ≤ 1 := by
    rw [abs_div, abs_of_pos (japScalar_pos x), div_le_one (japScalar_pos x)]
    exact hy.trans (one_le_japScalar x)
  rw [weightedAlmostAnalyticExt_def, almostAnalyticExt_def, hsCutoff_eq_one_of_abs_le_one hy_j,
    hsCutoff_eq_one_of_abs_le_one hy]

/-- Inside the open strip `|y| < 1`, `dbarWeightedAlmostAnalyticExt` coincides with
`dbarAlmostAnalyticExt`. -/
theorem dbarWeightedAlmostAnalyticExt_eq_dbarAlmostAnalyticExt_of_abs_lt_one (m : ℕ) (f : ℝ → ℂ)
    (x : ℝ) {y : ℝ} (hy : |y| < 1) :
    dbarWeightedAlmostAnalyticExt m f x y = dbarAlmostAnalyticExt m f x y := by
  have hy_j : |y / japScalar x| < 1 := by
    rw [abs_div, abs_of_pos (japScalar_pos x), div_lt_one (japScalar_pos x)]
    exact hy.trans_le (one_le_japScalar x)
  rw [dbarWeightedAlmostAnalyticExt_def, dbarAlmostAnalyticExt_def,
    hsCutoff_eq_one_of_abs_le_one hy_j.le, hsCutoff_eq_one_of_abs_le_one hy.le,
    deriv_hsCutoff_eq_zero_of_abs_lt_one hy_j, deriv_hsCutoff_eq_zero_of_abs_lt_one hy]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]; ring

/-- `weightedAlmostAnalyticExt m f x y` vanishes when `2 * japScalar x ≤ |y|`. -/
theorem weightedAlmostAnalyticExt_eq_zero_of_two_japScalar_le_abs (m : ℕ) (f : ℝ → ℂ) (x : ℝ)
    {y : ℝ} (hy : 2 * japScalar x ≤ |y|) : weightedAlmostAnalyticExt m f x y = 0 := by
  have hy_j : 2 ≤ |y / japScalar x| := by
    rw [abs_div, abs_of_pos (japScalar_pos x), le_div_iff₀ (japScalar_pos x)]; exact hy
  rw [weightedAlmostAnalyticExt_def, hsCutoff_eq_zero_of_two_le_abs hy_j, Complex.ofReal_zero,
    zero_mul]

/-- `dbarWeightedAlmostAnalyticExt m f x y` vanishes when `2 * japScalar x ≤ |y|`. -/
theorem dbarWeightedAlmostAnalyticExt_eq_zero_of_two_japScalar_le_abs (m : ℕ) (f : ℝ → ℂ)
    (x : ℝ) {y : ℝ} (hy : 2 * japScalar x ≤ |y|) :
    dbarWeightedAlmostAnalyticExt m f x y = 0 := by
  have hy_j : 2 ≤ |y / japScalar x| := by
    rw [abs_div, abs_of_pos (japScalar_pos x), le_div_iff₀ (japScalar_pos x)]; exact hy
  rw [dbarWeightedAlmostAnalyticExt_def, hsCutoff_eq_zero_of_two_le_abs hy_j,
    deriv_hsCutoff_eq_zero_of_two_le_abs_w hy_j, Complex.ofReal_zero]; ring

private lemma iteratedDeriv_eq_zero_of_notMem_tsupport {f : ℝ → ℂ} {x : ℝ} (hx : x ∉ tsupport f)
    (j : ℕ) : iteratedDeriv j f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(hev.iteratedDeriv j).eq_of_nhds]
  simp

/-- `weightedAlmostAnalyticExt m f x y` vanishes outside `tsupport f`. -/
theorem weightedAlmostAnalyticExt_eq_zero_of_notMem_tsupport (m : ℕ) {f : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ tsupport f) (y : ℝ) : weightedAlmostAnalyticExt m f x y = 0 := by
  rw [weightedAlmostAnalyticExt_def]; simp [iteratedDeriv_eq_zero_of_notMem_tsupport hx]

/-- `dbarWeightedAlmostAnalyticExt m f x y` vanishes outside `tsupport f`. -/
theorem dbarWeightedAlmostAnalyticExt_eq_zero_of_notMem_tsupport (m : ℕ) {f : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ tsupport f) (y : ℝ) : dbarWeightedAlmostAnalyticExt m f x y = 0 := by
  rw [dbarWeightedAlmostAnalyticExt_def]; simp [iteratedDeriv_eq_zero_of_notMem_tsupport hx]

end WeightedAlmostAnalyticDef

section WeightedNormBounds

/-- Uniform constant `C(m, p) ≥ 0` in the weighted `∂_z̄` integral bound for `p + 1 ≤ m`. -/
def dbarWeightedBoundConst (m p : ℕ) : ℝ :=
  max (2 * (2 : ℝ) ^ (m - (p + 1)) / (Nat.factorial m : ℝ)) (6 * hsDerivBound * (2 : ℝ) ^ m)

theorem dbarWeightedBoundConst_def (m p : ℕ) :
    dbarWeightedBoundConst m p =
      max (2 * (2 : ℝ) ^ (m - (p + 1)) / (Nat.factorial m : ℝ))
        (6 * hsDerivBound * (2 : ℝ) ^ m) := by rfl

/-- Nonnegativity of `dbarWeightedBoundConst m p`. -/
theorem dbarWeightedBoundConst_nonneg (m p : ℕ) : 0 ≤ dbarWeightedBoundConst m p := by
  rw [dbarWeightedBoundConst_def]
  exact le_max_of_le_right
    (mul_nonneg (mul_nonneg (by norm_num) hsDerivBound_nonneg) (by positivity))

private def dbarWeightedPointwiseBound (m p : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℝ :=
  ((2 : ℝ) ^ (m - (p + 1)) / (2 * (Nat.factorial m : ℝ))) *
      japScalar x ^ ((m : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv (m + 1) f x‖ +
    ∑ j ∈ Finset.range (m + 1),
      ((3 / 2 : ℝ) * hsDerivBound * (2 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
        japScalar x ^ ((j : ℤ) - (p : ℤ) - 2) * ‖iteratedDeriv j f x‖

private lemma dbarWeightedPointwiseBound_nonneg (m p : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    0 ≤ dbarWeightedPointwiseBound m p f x :=
  add_nonneg (mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg (japScalar_pos x).le _))
    (norm_nonneg _)) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hsDerivBound_nonneg) (by positivity)) (by positivity))
      (zpow_nonneg (japScalar_pos x).le _)) (norm_nonneg _))

private lemma norm_dbarWeighted_term1_le {m p : ℕ} (hpm : p + 1 ≤ m) (f : ℝ → ℂ) (x : ℝ)
    {y : ℝ} (hy : y ≠ 0) (hy_le : |y| ≤ 2 * japScalar x) :
    ‖((hsCutoff (y / japScalar x) : ℝ) : ℂ) * (2⁻¹ : ℂ) *
        ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ) * iteratedDeriv (m + 1) f x)‖ *
        |y|⁻¹ ^ (p + 1) ≤
      ((2 : ℝ) ^ (m - (p + 1)) / (2 * (Nat.factorial m : ℝ))) *
        japScalar x ^ ((m : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv (m + 1) f x‖ := by
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have hIy : ‖I * (y : ℂ)‖ = |y| := by simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  simp only [norm_mul, norm_div, norm_pow, norm_inv, hIy, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast, Complex.norm_ofNat]
  have hpow : |y| ^ m * |y|⁻¹ ^ (p + 1) = |y| ^ (m - (p + 1)) := by
    conv_lhs =>
      rw [(Nat.sub_add_cancel hpm).symm, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hy_pos.ne', one_pow, mul_one]
  have hzpow : (2 * japScalar x) ^ (m - (p + 1)) =
      (2 : ℝ) ^ (m - (p + 1)) * japScalar x ^ ((m : ℤ) - (p : ℤ) - 1) := by
    rw [mul_pow]; congr 1; rw [← zpow_natCast]; congr 1; omega
  have hχ : |hsCutoff (y / japScalar x)| ≤ 1 := by
    rw [abs_of_nonneg (hsCutoff_nonneg _)]; exact hsCutoff_le_one _
  have hprod_le : |hsCutoff (y / japScalar x)| * (|y| ^ m * |y|⁻¹ ^ (p + 1)) ≤
      (2 : ℝ) ^ (m - (p + 1)) * japScalar x ^ ((m : ℤ) - (p : ℤ) - 1) := by
    rw [hpow, ← hzpow]
    simpa only [one_mul] using
      mul_le_mul hχ (pow_le_pow_left₀ hy_pos.le hy_le (m - (p + 1))) (by positivity) zero_le_one
  calc |hsCutoff (y / japScalar x)| * (2 : ℝ)⁻¹ *
          (|y| ^ m / (Nat.factorial m : ℝ) * ‖iteratedDeriv (m + 1) f x‖) * |y|⁻¹ ^ (p + 1)
      = (1 / (2 * (Nat.factorial m : ℝ))) *
          (|hsCutoff (y / japScalar x)| * (|y| ^ m * |y|⁻¹ ^ (p + 1))) *
          ‖iteratedDeriv (m + 1) f x‖ := by ring
    _ ≤ (1 / (2 * (Nat.factorial m : ℝ))) *
          ((2 : ℝ) ^ (m - (p + 1)) * japScalar x ^ ((m : ℤ) - (p : ℤ) - 1)) *
          ‖iteratedDeriv (m + 1) f x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by positivity))
          (norm_nonneg _)
    _ = _ := by ring

private lemma norm_dbarWeighted_term2_le (m p : ℕ) (f : ℝ → ℂ) (x : ℝ) {y : ℝ} (hy : y ≠ 0)
    (hy_le : |y| ≤ 2 * japScalar x) :
    ‖(2⁻¹ : ℂ) * ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) *
        ((-((x * y / japScalar x ^ 3 : ℝ) : ℂ)) + I * ((japScalar x)⁻¹ : ℂ)) *
        ∑ j ∈ Finset.range (m + 1),
          (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x‖ *
        |y|⁻¹ ^ (p + 1) ≤
      ∑ j ∈ Finset.range (m + 1),
        ((3 / 2 : ℝ) * hsDerivBound * (2 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
          japScalar x ^ ((j : ℤ) - (p : ℤ) - 2) * ‖iteratedDeriv j f x‖ := by
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have hJx_pos : 0 < japScalar x := japScalar_pos x
  by_cases hy1 : |y| < japScalar x
  · have hy1_j : |y / japScalar x| < 1 := by
      rw [abs_div, abs_of_pos hJx_pos, div_lt_one hJx_pos]; exact hy1
    rw [deriv_hsCutoff_eq_zero_of_abs_lt_one hy1_j]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hsDerivBound_nonneg) (by positivity)) (by positivity))
      (zpow_nonneg hJx_pos.le _)) (norm_nonneg _)
  · have hinv_le : |y|⁻¹ ^ (p + 1) ≤ (japScalar x)⁻¹ ^ (p + 1) :=
      pow_le_pow_left₀ (inv_nonneg.mpr hy_pos.le) (inv_anti₀ hJx_pos (not_lt.mp hy1)) (p + 1)
    let W : ℂ := -((x * y / japScalar x ^ 3 : ℝ) : ℂ) + I * ((japScalar x)⁻¹ : ℂ)
    let S : ℂ := ∑ j ∈ Finset.range (m + 1),
      (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f x
    have hwt_le : ‖W‖ ≤ 3 * (japScalar x)⁻¹ := by
      have h1 : ‖-((x * y / japScalar x ^ 3 : ℝ) : ℂ)‖ =
          (|x| / japScalar x) * (|y| / japScalar x) * (japScalar x)⁻¹ := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
          abs_of_pos hJx_pos]; ring
      have h2 : ‖I * ((japScalar x)⁻¹ : ℂ)‖ = (japScalar x)⁻¹ := by
        rw [norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hJx_pos]
      have hm1 : (|x| / japScalar x) * (|y| / japScalar x) ≤ 2 := by
        simpa using mul_le_mul ((div_le_one hJx_pos).mpr (abs_le_japScalar x))
          ((div_le_iff₀ hJx_pos).mpr (by linarith [hy_le])) (by positivity) zero_le_one
      calc ‖W‖ ≤ ‖-((x * y / japScalar x ^ 3 : ℝ) : ℂ)‖ + ‖I * ((japScalar x)⁻¹ : ℂ)‖ :=
            norm_add_le _ _
        _ = ((|x| / japScalar x) * (|y| / japScalar x) + 1) * (japScalar x)⁻¹ := by
            rw [h1, h2]; ring
        _ ≤ 3 * (japScalar x)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr hJx_pos).le
    have hIy : ‖I * (y : ℂ)‖ = |y| := by simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    have hsum_le : ‖S‖ ≤ ∑ j ∈ Finset.range (m + 1),
        ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * japScalar x ^ j * ‖iteratedDeriv j f x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      simp only [norm_mul, norm_div, norm_pow, hIy, Complex.norm_natCast]
      have hpowj : |y| ^ j ≤ (2 : ℝ) ^ j * japScalar x ^ j := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hy_pos.le hy_le j
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpowj (by positivity))
        (norm_nonneg _)).trans_eq (by ring)
    have h12 := mul_le_mul (norm_deriv_hsCutoff_le (y / japScalar x)) hwt_le (norm_nonneg _)
      hsDerivBound_nonneg
    have h3 := mul_le_mul hsum_le hinv_le (by positivity)
      (Finset.sum_nonneg fun j _ ↦ by positivity)
    have hz_base : (japScalar x)⁻¹ * (japScalar x)⁻¹ ^ (p + 1) =
        japScalar x ^ (-((p : ℤ) + 2)) := by
      rw [← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1
    calc ‖(2⁻¹ : ℂ) * ((deriv hsCutoff (y / japScalar x) : ℝ) : ℂ) * W * S‖ * |y|⁻¹ ^ (p + 1)
        = (2⁻¹ : ℝ) * ((‖deriv hsCutoff (y / japScalar x)‖ * ‖W‖) *
            (‖S‖ * |y|⁻¹ ^ (p + 1))) := by
          have h2 : ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) := by norm_num
          rw [norm_mul, norm_mul, norm_mul, h2, Complex.norm_real]; ring
      _ ≤ (2⁻¹ : ℝ) * ((hsDerivBound * (3 * (japScalar x)⁻¹)) *
            ((∑ j ∈ Finset.range (m + 1),
              ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * japScalar x ^ j *
                ‖iteratedDeriv j f x‖) * (japScalar x)⁻¹ ^ (p + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h12 h3 (by positivity)
            (mul_nonneg hsDerivBound_nonneg (by positivity))) (by norm_num)
      _ = ((3 / 2 : ℝ) * hsDerivBound * japScalar x ^ (-((p : ℤ) + 2))) *
            ∑ j ∈ Finset.range (m + 1),
              ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * japScalar x ^ j *
                ‖iteratedDeriv j f x‖ := by rw [← hz_base]; ring
      _ = ∑ j ∈ Finset.range (m + 1),
            ((3 / 2 : ℝ) * hsDerivBound * (2 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
              japScalar x ^ ((j : ℤ) - (p : ℤ) - 2) * ‖iteratedDeriv j f x‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hzpow : japScalar x ^ (-((p : ℤ) + 2)) * japScalar x ^ j =
              japScalar x ^ ((j : ℤ) - (p : ℤ) - 2) := by
            rw [← zpow_natCast, ← zpow_add₀ (japScalar_ne_zero x)]; congr 1; omega
          calc _ = ((3 / 2 : ℝ) * hsDerivBound * (2 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
                  (japScalar x ^ (-((p : ℤ) + 2)) * japScalar x ^ j) * ‖iteratedDeriv j f x‖ := by
                ring
            _ = _ := by rw [hzpow]

/-- Pointwise bound on `‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1)` for
`p + 1 ≤ m` and `y ≠ 0`, supported inside `[-2 * japScalar x, 2 * japScalar x]`. -/
theorem norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_le {m p : ℕ} (hpm : p + 1 ≤ m)
    (f : ℝ → ℂ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1) ≤
      Set.indicator (Set.Icc (-2 * japScalar x) (2 * japScalar x))
        (fun _ ↦
          ((2 : ℝ) ^ (m - (p + 1)) / (2 * (Nat.factorial m : ℝ))) *
              japScalar x ^ ((m : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv (m + 1) f x‖ +
            ∑ j ∈ Finset.range (m + 1),
              ((3 / 2 : ℝ) * hsDerivBound * (2 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
                japScalar x ^ ((j : ℤ) - (p : ℤ) - 2) * ‖iteratedDeriv j f x‖) y := by
  change ‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1) ≤
    Set.indicator (Set.Icc (-2 * japScalar x) (2 * japScalar x))
      (fun _ ↦ dbarWeightedPointwiseBound m p f x) y
  by_cases hy2 : 2 * japScalar x ≤ |y|
  · rw [dbarWeightedAlmostAnalyticExt_eq_zero_of_two_japScalar_le_abs m f x hy2, norm_zero,
      zero_mul]
    by_cases hymem : y ∈ Set.Icc (-2 * japScalar x) (2 * japScalar x)
    · rw [Set.indicator_of_mem hymem]; exact dbarWeightedPointwiseBound_nonneg m p f x
    · rw [Set.indicator_of_notMem hymem]
  · have hy_le : |y| ≤ 2 * japScalar x := (not_le.mp hy2).le
    rw [Set.indicator_of_mem (by simpa [neg_mul] using abs_le.mp hy_le),
      dbarWeightedAlmostAnalyticExt_def]
    dsimp only [dbarWeightedPointwiseBound]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add (norm_dbarWeighted_term1_le hpm f x hy hy_le)
      (norm_dbarWeighted_term2_le m p f x hy hy_le)

private lemma aestronglyMeasurable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd
    (m p : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    AEStronglyMeasurable
      (fun y : ℝ ↦ ‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1)) volume :=
  ((continuous_dbarWeightedAlmostAnalyticExt_snd m f x).norm.measurable.mul
    ((continuous_abs.measurable.inv).pow_const (p + 1))).aestronglyMeasurable

/-- Integrability in `y` of `‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1)` for
`p + 1 ≤ m`. -/
theorem integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd {m p : ℕ}
    (hpm : p + 1 ≤ m) (f : ℝ → ℂ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ ‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1)) := by
  have hB_int : Integrable (Set.indicator (Set.Icc (-2 * japScalar x) (2 * japScalar x))
      (fun _ ↦ dbarWeightedPointwiseBound m p f x)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := ae_iff.mpr (by simp [ne_eq])
  refine hB_int.mono'
    (aestronglyMeasurable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd m p f x) ?_
  filter_upwards [hae] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
  exact norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_le hpm f x hy

/-- Vertical integral bound in `y` for `‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1)`
when `p + 1 ≤ m`. -/
theorem integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd_le {m p : ℕ}
    (hpm : p + 1 ≤ m) (f : ℝ → ℂ) (x : ℝ) :
    ∫ y : ℝ, ‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1) ≤
      dbarWeightedBoundConst m p * ∑ k ∈ Finset.range (m + 2),
        japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k f x‖ := by
  let B : ℝ → ℝ := Set.indicator (Set.Icc (-2 * japScalar x) (2 * japScalar x))
    (fun _ ↦ dbarWeightedPointwiseBound m p f x)
  have hB_int : Integrable B volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := ae_iff.mpr (by simp [ne_eq])
  have hmono := integral_mono_ae
    (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd hpm f x) hB_int
    (hae.mono fun y hy ↦ norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_le hpm f x hy)
  have hB_eval : ∫ y : ℝ, B y = (4 * japScalar x) * dbarWeightedPointwiseBound m p f x := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [japScalar_pos x])]; ring
  have h4_term1 :
      (4 * japScalar x) * (((2 : ℝ) ^ (m - (p + 1)) / (2 * (Nat.factorial m : ℝ))) *
        japScalar x ^ ((m : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv (m + 1) f x‖) ≤
      dbarWeightedBoundConst m p *
        (japScalar x ^ (((m + 1 : ℕ) : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv (m + 1) f x‖) := by
    have hJ : japScalar x * japScalar x ^ ((m : ℤ) - (p : ℤ) - 1) =
        japScalar x ^ (((m + 1 : ℕ) : ℤ) - (p : ℤ) - 1) := by
      nth_rw 1 [← zpow_one (japScalar x)]
      rw [← zpow_add₀ (japScalar_ne_zero x)]; congr 1; omega
    calc _ = (2 * (2 : ℝ) ^ (m - (p + 1)) / (Nat.factorial m : ℝ)) *
              (japScalar x ^ (((m + 1 : ℕ) : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv (m + 1) f x‖) := by
            rw [← hJ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (dbarWeightedBoundConst_def m p ▸ le_max_left _ _)
            (mul_nonneg (zpow_nonneg (japScalar_pos x).le _) (norm_nonneg _))
  have h4_term2 :
      (4 * japScalar x) * (∑ j ∈ Finset.range (m + 1),
        ((3 / 2 : ℝ) * hsDerivBound * (2 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
          japScalar x ^ ((j : ℤ) - (p : ℤ) - 2) * ‖iteratedDeriv j f x‖) ≤
      dbarWeightedBoundConst m p * ∑ j ∈ Finset.range (m + 1),
        japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv j f x‖ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hJ : japScalar x * japScalar x ^ ((j : ℤ) - (p : ℤ) - 2) =
        japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) := by
      nth_rw 1 [← zpow_one (japScalar x)]
      rw [← zpow_add₀ (japScalar_ne_zero x)]; congr 1; omega
    have hfac_ge : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hc_le : 6 * hsDerivBound * (2 : ℝ) ^ j / (Nat.factorial j : ℝ) ≤
        dbarWeightedBoundConst m p := by
      have hnum_nn : 0 ≤ 6 * hsDerivBound * (2 : ℝ) ^ j :=
        mul_nonneg (mul_nonneg (by norm_num) hsDerivBound_nonneg) (by positivity)
      calc 6 * hsDerivBound * (2 : ℝ) ^ j / (Nat.factorial j : ℝ)
          ≤ 6 * hsDerivBound * (2 : ℝ) ^ j / 1 :=
            div_le_div_of_nonneg_left hnum_nn zero_lt_one hfac_ge
        _ = 6 * hsDerivBound * (2 : ℝ) ^ j := div_one _
        _ ≤ 6 * hsDerivBound * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj_le)
              (mul_nonneg (by norm_num) hsDerivBound_nonneg)
        _ ≤ dbarWeightedBoundConst m p := dbarWeightedBoundConst_def m p ▸ le_max_right _ _
    calc _ = (6 * hsDerivBound * (2 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
              (japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv j f x‖) := by
            rw [← hJ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc_le
            (mul_nonneg (zpow_nonneg (japScalar_pos x).le _) (norm_nonneg _))
  refine hmono.trans ?_
  rw [hB_eval]; dsimp only [dbarWeightedPointwiseBound]; rw [mul_add]
  refine (add_le_add h4_term1 h4_term2).trans_eq ?_
  rw [show m + 2 = (m + 1) + 1 from rfl,
    Finset.sum_range_succ (fun k ↦ japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) *
      ‖iteratedDeriv k f x‖) (m + 1), mul_add, add_comm]

/-- Existential form of the uniform vertical `∂_z̄` integral bound in `y`. -/
theorem exists_integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd_le {m p : ℕ}
    (hpm : p + 1 ≤ m) :
    ∃ C ≥ 0, ∀ (f : ℝ → ℂ), ContDiff ℝ (m + 1) f → ∀ (x : ℝ),
      Integrable (fun y : ℝ ↦ ‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1)) ∧
      ∫ y : ℝ, ‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1) ≤
        C * ∑ k ∈ Finset.range (m + 2),
          japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k f x‖ :=
  ⟨dbarWeightedBoundConst m p, dbarWeightedBoundConst_nonneg m p, fun f _ x ↦
    ⟨integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd hpm f x,
      integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd_le hpm f x⟩⟩

/-- Strong measurability on `ℝ × ℝ` of `‖dbarWeightedAlmostAnalyticExt m f q.1 q.2‖ *
|q.2|⁻¹ ^ (p + 1)`. -/
theorem aestronglyMeasurable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow {m p : ℕ}
    {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ ‖dbarWeightedAlmostAnalyticExt m f q.1 q.2‖ * |q.2|⁻¹ ^ (p + 1))
      ((volume : Measure ℝ).prod volume) :=
  ((continuous_dbarWeightedAlmostAnalyticExt hf).norm.measurable.mul
    ((continuous_snd.abs).measurable.inv.pow_const (p + 1))).aestronglyMeasurable

/-- Strong measurability on `ℝ × ℝ` of `dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
(q.1 + I * q.2 - lam)⁻¹ ^ (p + 1)`. -/
theorem aestronglyMeasurable_dbarWeightedAlmostAnalyticExt_div_pow {m p : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (lam : ℝ) :
    AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦
        dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
          ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
      ((volume : Measure ℝ).prod volume) :=
  ((continuous_dbarWeightedAlmostAnalyticExt hf).measurable.mul
    ((((Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).sub
      continuous_const).measurable.inv.pow_const (p + 1))).aestronglyMeasurable

/-- Integrability on `ℝ × ℝ` of `‖dbarWeightedAlmostAnalyticExt m f q.1 q.2‖ * |q.2|⁻¹ ^ (p + 1)`
under Japanese-bracket `L^1` bounds on `f^{(k)}` (`0 ≤ k ≤ m + 1`). -/
theorem integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow {m p : ℕ}
    (hpm : p + 1 ≤ m) {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hf_int : ∀ k ∈ Finset.range (m + 2),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k f x‖)) :
    Integrable
      (fun q : ℝ × ℝ ↦ ‖dbarWeightedAlmostAnalyticExt m f q.1 q.2‖ * |q.2|⁻¹ ^ (p + 1))
      ((volume : Measure ℝ).prod volume) := by
  rw [integrable_prod_iff (aestronglyMeasurable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow hf)]
  refine ⟨Filter.Eventually.of_forall
    (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd hpm f), ?_⟩
  have hsum_int : Integrable (fun x : ℝ ↦ dbarWeightedBoundConst m p *
      ∑ k ∈ Finset.range (m + 2),
        japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k f x‖) :=
    (integrable_finsetSum _ hf_int).const_mul _
  have hmeas := (aestronglyMeasurable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow
    (p := p) hf).norm.integral_prod_right'
  refine hsum_int.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    show (fun y : ℝ ↦ ‖‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1)‖) =
      fun y : ℝ ↦ ‖dbarWeightedAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ (p + 1) from
      funext fun y ↦ Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
  exact integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd_le hpm f x

/-- Integrability on `ℝ × ℝ` of `dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
(q.1 + I * q.2 - lam)⁻¹ ^ (p + 1)` under Japanese-bracket `L^1` bounds on `f^{(k)}`. -/
theorem integrable_dbarWeightedAlmostAnalyticExt_mul_inv_pow {m p : ℕ}
    (hpm : p + 1 ≤ m) {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hf_int : ∀ k ∈ Finset.range (m + 2),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k f x‖))
    (lam : ℝ) :
    Integrable
      (fun q : ℝ × ℝ ↦
        dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
          ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
      ((volume : Measure ℝ).prod volume) := by
  refine (integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow hpm hf hf_int).mono'
    (aestronglyMeasurable_dbarWeightedAlmostAnalyticExt_div_pow hf lam) ?_
  have hzero : (volume : Measure ℝ).prod volume {q : ℝ × ℝ | q.2 = 0} = 0 := by
    rw [show {q : ℝ × ℝ | q.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) from by ext q; simp,
      Measure.prod_prod, measure_singleton, mul_zero]
  have hae : ∀ᵐ q : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), q.2 ≠ 0 :=
    ae_iff.mpr (by simpa [ne_eq, not_not] using hzero)
  filter_upwards [hae] with ⟨x, y⟩ hy
  have hden_ge : |y| ≤ ‖(x : ℂ) + I * (y : ℂ) - (lam : ℂ)‖ := by
    simpa using Complex.abs_im_le_norm ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))
  have hinv_le : ‖((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹‖ ≤ |y|⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (abs_pos.mpr hy) hden_ge
  rw [norm_mul, norm_pow]; gcongr

/-- Global `L^1(ℝ × ℝ)` estimate for `‖dbarWeightedAlmostAnalyticExt m f q.1 q.2‖ *
|q.2|⁻¹ ^ (p + 1)` in terms of the Japanese-bracket `L^1` norms of `f^{(k)}`. -/
theorem integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_le {m p : ℕ}
    (hpm : p + 1 ≤ m) {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hf_int : ∀ k ∈ Finset.range (m + 2),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k f x‖)) :
    ∫ q : ℝ × ℝ, ‖dbarWeightedAlmostAnalyticExt m f q.1 q.2‖ * |q.2|⁻¹ ^ (p + 1)
        ∂(volume.prod volume) ≤
      dbarWeightedBoundConst m p * ∑ k ∈ Finset.range (m + 2),
        ∫ x : ℝ, japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k f x‖ := by
  have hint := integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow hpm hf hf_int
  rw [MeasureTheory.integral_prod _ hint]
  have hsum_int : Integrable (fun x : ℝ ↦ dbarWeightedBoundConst m p *
      ∑ k ∈ Finset.range (m + 2),
        japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k f x‖) :=
    (integrable_finsetSum _ hf_int).const_mul _
  refine (integral_mono hint.integral_prod_left hsum_int
    (integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_snd_le hpm f)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ hf_int]

/-- Monotonicity of Japanese-bracket derivative integrability from weight `⟨x⟩^{k - 2}` to
`⟨x⟩^{k - n - 1}` when `1 ≤ n`. -/
theorem integrable_japScalar_sub_sub_one_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (n + 2) f)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - 2) * ‖iteratedDeriv k f x‖)) :
    ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - (n : ℤ) - 1) * ‖iteratedDeriv k f x‖) := by
  intro k hk
  refine (hf_int k hk).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((continuous_japScalar.zpow₀ _ fun x ↦ Or.inl (japScalar_ne_zero x)).mul
      (hf.continuous_iteratedDeriv k (Nat.cast_le.mpr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).norm).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg (japScalar_pos x).le _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (japScalar_zpow_le_of_one_le hn k x) (norm_nonneg _)

/-- Integrability on `ℝ × ℝ` of `‖dbarWeightedAlmostAnalyticExt (n + 1) f q.1 q.2‖ *
|q.2|⁻¹ ^ (n + 1)` for `1 ≤ n` under Japanese-bracket weight `⟨x⟩^{k - 2}`. -/
theorem integrable_norm_dbarWeightedAlmostAnalyticExt_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (n + 2) f)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - 2) * ‖iteratedDeriv k f x‖)) :
    Integrable
      (fun q : ℝ × ℝ ↦ ‖dbarWeightedAlmostAnalyticExt (n + 1) f q.1 q.2‖ * |q.2|⁻¹ ^ (n + 1))
      ((volume : Measure ℝ).prod volume) :=
  integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow (m := n + 1) (p := n) le_rfl hf
    (integrable_japScalar_sub_sub_one_of_one_le hn hf hf_int)

/-- Global `L^1(ℝ × ℝ)` estimate for `‖dbarWeightedAlmostAnalyticExt (n + 1) f q.1 q.2‖ *
|q.2|⁻¹ ^ (n + 1)` (`1 ≤ n`) in terms of `∑ k < n + 3, ∫ ⟨x⟩^{k - 2} ‖f^{(k)}(x)‖`. -/
theorem integral_norm_dbarWeightedAlmostAnalyticExt_le_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (n + 2) f)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - 2) * ‖iteratedDeriv k f x‖)) :
    ∫ q : ℝ × ℝ, ‖dbarWeightedAlmostAnalyticExt (n + 1) f q.1 q.2‖ * |q.2|⁻¹ ^ (n + 1)
        ∂(volume.prod volume) ≤
      dbarWeightedBoundConst (n + 1) n * ∑ k ∈ Finset.range (n + 3),
        ∫ x : ℝ, japScalar x ^ ((k : ℤ) - 2) * ‖iteratedDeriv k f x‖ := by
  have hf_int_n := integrable_japScalar_sub_sub_one_of_one_le hn hf hf_int
  refine (integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_le (m := n + 1) (p := n)
    le_rfl hf hf_int_n).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ integral_mono (hf_int_n k hk)
    (hf_int k hk) fun x ↦ mul_le_mul_of_nonneg_right (japScalar_zpow_le_of_one_le hn k x)
      (norm_nonneg _)) (dbarWeightedBoundConst_nonneg (n + 1) n)

private lemma integrable_japScalar_mul_norm_iteratedDeriv_of_hasCompactSupport
    {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f)
    (e : ℤ) {k : ℕ} (hk : k ≤ m + 1) :
    Integrable (fun x : ℝ ↦ japScalar x ^ e * ‖iteratedDeriv k f x‖) := by
  have hc := (continuous_japScalar.zpow₀ e fun x ↦ Or.inl (japScalar_ne_zero x)).mul
    (hf.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)).norm
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_)
  by_contra hx_not; exact hx (by simp [iteratedDeriv_eq_zero_of_notMem_tsupport hx_not])

/-- Integrability on `ℝ × ℝ` of `‖dbarWeightedAlmostAnalyticExt m f q.1 q.2‖ * |q.2|⁻¹ ^ (p + 1)`
for compactly supported `f ∈ C_c^{m+1}`. -/
theorem integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
    {m p : ℕ} (hpm : p + 1 ≤ m) {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hsupp : HasCompactSupport f) :
    Integrable
      (fun q : ℝ × ℝ ↦ ‖dbarWeightedAlmostAnalyticExt m f q.1 q.2‖ * |q.2|⁻¹ ^ (p + 1))
      ((volume : Measure ℝ).prod volume) :=
  integrable_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow hpm hf fun _ hk ↦
    integrable_japScalar_mul_norm_iteratedDeriv_of_hasCompactSupport hf hsupp _
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Integrability on `ℝ × ℝ` of `dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
(q.1 + I * q.2 - lam)⁻¹ ^ (p + 1)` for compactly supported `f ∈ C_c^{m+1}`. -/
theorem integrable_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport
    {m p : ℕ} (hpm : p + 1 ≤ m) {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hsupp : HasCompactSupport f) (lam : ℝ) :
    Integrable
      (fun q : ℝ × ℝ ↦
        dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
          ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
      ((volume : Measure ℝ).prod volume) :=
  integrable_dbarWeightedAlmostAnalyticExt_mul_inv_pow hpm hf (fun _ hk ↦
    integrable_japScalar_mul_norm_iteratedDeriv_of_hasCompactSupport hf hsupp _
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) lam

end WeightedNormBounds

end HelfferSjostrand
