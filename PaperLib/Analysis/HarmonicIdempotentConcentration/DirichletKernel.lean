module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.GapPeakingAmplify

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Symmetric Dirichlet Kernel Bounds and Elementary Taylor Estimates

This module collects self-contained analytic estimates for the symmetric Dirichlet kernel and
elementary real and complex remainder bounds:

- `AddCircle.symDirichlet`: the symmetric Dirichlet kernel
  $D_L(w) = 1 + 2 \sum_{k=1}^L \cos(2\pi k w)$, together with its Fourier-character factorization,
  exact sine identity, and pointwise bounds.
- `AddCircle.rpow_norm_add_unit_taylor`: first-order complex Taylor expansion of $\|u + v\|^p$
  around $u$ for $\|v\| = 1$ and $p > 2$.
- `AddCircle.integral_abs_symDirichlet_rpow_le`, `AddCircle.integral_abs_symDirichlet_rpow_ge`,
  `AddCircle.signed_dirichlet_integral_ge`, and `AddCircle.dirichlet_error_integral_le`:
  sharp order-of-magnitude $L^q$ and signed $L^{p-1}$ integral bounds for $D_L$ on $[-1/2, 1/2]$.
- `AddCircle.abs_log_one_add_sub_le` and `AddCircle.abs_exp_sub_exp_le`: elementary logarithm
  and exponential approximation bounds.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AddCircle

section DirichletKernel

/-! ### Part 1: Symmetric Dirichlet Kernel Properties -/

/-- Symmetric Dirichlet kernel of order $L$: $D_L(w) = 1 + 2 \sum_{k=1}^L \cos(2\pi k w)$. -/
@[expose]
noncomputable def symDirichlet (L : ℕ) (w : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (k : ℝ) * w)

/-- Complex exponential sum identity $e^{i\theta} + e^{-i\theta} = 2 \cos \theta$. -/
lemma exp_mul_I_add_exp_neg_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  · rw [Complex.add_im, Complex.ofReal_im, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring

/-- Continuity of `AddCircle.symDirichlet`. -/
lemma continuous_symDirichlet (L : ℕ) : Continuous (symDirichlet L) := by
  unfold symDirichlet
  refine continuous_const.add (continuous_const.mul ?_)
  induction L with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := rfl
    simp only [h0, Finset.sum_empty]
    exact continuous_const
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : L + 1 ∉ Finset.Icc 1 L := by simp
    have heq : (fun w : ℝ ↦ ∑ k ∈ Finset.Icc 1 (L + 1), Real.cos (2 * Real.pi * (k : ℝ) * w)) =
        fun w : ℝ ↦ Real.cos (2 * Real.pi * ((L + 1 : ℕ) : ℝ) * w) +
          ∑ k ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (k : ℝ) * w) := by
      ext w; rw [hIcc, Finset.sum_insert hnotmem]
    rw [heq]
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).add ih

/-- Evenness of `AddCircle.symDirichlet`. -/
lemma symDirichlet_even (L : ℕ) (w : ℝ) : symDirichlet L (-w) = symDirichlet L w := by
  unfold symDirichlet
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_neg, Real.cos_neg]

/-- Value of `AddCircle.symDirichlet` at $w = 0$. -/
lemma symDirichlet_zero (L : ℕ) : symDirichlet L 0 = 2 * (L : ℝ) + 1 := by
  unfold symDirichlet
  simp only [mul_zero, Real.cos_zero, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, mul_one]
  ring

private lemma fourier_neg_add_fourier (k : ℕ) (w : ℝ) :
    fourier (-(k : ℤ)) (w : UnitAddCircle) + fourier (k : ℤ) (w : UnitAddCircle) =
      ((2 * Real.cos (2 * Real.pi * (k : ℝ) * w) : ℝ) : ℂ) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  have h1 : 2 * Real.pi * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (w : ℂ) / (1 : ℝ) =
      -((2 * Real.pi * (k : ℝ) * w : ℝ) : ℂ) * Complex.I := by
    rw [Int.cast_neg]; push_cast; ring
  have h2 : 2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (w : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * (k : ℝ) * w : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, add_comm]
  exact exp_mul_I_add_exp_neg_mul_I (2 * Real.pi * (k : ℝ) * w)

/-- Fourier-character factorization of `AddCircle.symDirichlet`. -/
lemma symDirichlet_coe_eq_fourier (L : ℕ) (w : ℝ) :
    ((symDirichlet L w : ℝ) : ℂ) =
      fourier (-(L : ℤ)) (w : UnitAddCircle) *
        ∑ j ∈ Finset.range (2 * L + 1), fourier (j : ℤ) (w : UnitAddCircle) := by
  induction L with
  | zero =>
    unfold symDirichlet
    simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : L + 1 ∉ Finset.Icc 1 L := by simp
    have hstep_lhs : symDirichlet (L + 1) w =
        symDirichlet L w + 2 * Real.cos (2 * Real.pi * ((L + 1 : ℕ) : ℝ) * w) := by
      unfold symDirichlet
      rw [hIcc, Finset.sum_insert hnotmem]
      ring
    have hstep_rhs : fourier (-((L + 1 : ℕ) : ℤ)) (w : UnitAddCircle) *
          ∑ j ∈ Finset.range (2 * (L + 1) + 1), fourier (j : ℤ) (w : UnitAddCircle) =
        (fourier (-(L : ℤ)) (w : UnitAddCircle) *
          ∑ j ∈ Finset.range (2 * L + 1), fourier (j : ℤ) (w : UnitAddCircle)) +
          (fourier (-((L + 1 : ℕ) : ℤ)) (w : UnitAddCircle) +
            fourier (((L + 1 : ℕ) : ℤ)) (w : UnitAddCircle)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have hlen : 2 * (L + 1) + 1 = (2 * L + 1) + 1 + 1 := by omega
      rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : ∑ j ∈ Finset.range (2 * L + 1),
            fourier (-((L + 1 : ℕ) : ℤ)) (w : UnitAddCircle) *
              fourier (((j + 1 : ℕ) : ℤ)) (w : UnitAddCircle) =
          ∑ j ∈ Finset.range (2 * L + 1),
            fourier (-(L : ℤ)) (w : UnitAddCircle) * fourier (j : ℤ) (w : UnitAddCircle) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← fourier_add, ← fourier_add]
        have hidx : (-((L + 1 : ℕ) : ℤ)) + ((j + 1 : ℕ) : ℤ) = (-(L : ℤ)) + (j : ℤ) := by
          push_cast; ring
        rw [hidx]
      have hlast : fourier (-((L + 1 : ℕ) : ℤ)) (w : UnitAddCircle) *
            fourier (((2 * L + 1 + 1 : ℕ) : ℤ)) (w : UnitAddCircle) =
          fourier (((L + 1 : ℕ) : ℤ)) (w : UnitAddCircle) := by
        rw [← fourier_add]
        have hidx : (-((L + 1 : ℕ) : ℤ)) + ((2 * L + 1 + 1 : ℕ) : ℤ) = ((L + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hidx]
      have hfirst : fourier (-((L + 1 : ℕ) : ℤ)) (w : UnitAddCircle) *
            fourier ((0 : ℕ) : ℤ) (w : UnitAddCircle) =
          fourier (-((L + 1 : ℕ) : ℤ)) (w : UnitAddCircle) := by
        simp
      rw [hmid, hlast, hfirst]
      ring
    rw [hstep_lhs, Complex.ofReal_add, ih, hstep_rhs, fourier_neg_add_fourier]

/-- Exact sine identity $D_L(w) \sin(\pi w) = \sin(\pi (2 L + 1) w)$. -/
lemma symDirichlet_mul_sin (L : ℕ) (w : ℝ) :
    symDirichlet L w * Real.sin (Real.pi * w) =
      Real.sin (Real.pi * (2 * (L : ℝ) + 1) * w) := by
  induction L with
  | zero =>
    unfold symDirichlet
    simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : L + 1 ∉ Finset.Icc 1 L := by simp
    have hstep : symDirichlet (L + 1) w =
        symDirichlet L w + 2 * Real.cos (2 * Real.pi * ((L + 1 : ℕ) : ℝ) * w) := by
      unfold symDirichlet
      rw [hIcc, Finset.sum_insert hnotmem]
      ring
    rw [hstep, add_mul, ih]
    have htrig : 2 * Real.cos (2 * Real.pi * ((L + 1 : ℕ) : ℝ) * w) * Real.sin (Real.pi * w) =
        Real.sin (2 * Real.pi * ((L + 1 : ℕ) : ℝ) * w + Real.pi * w) -
          Real.sin (2 * Real.pi * ((L + 1 : ℕ) : ℝ) * w - Real.pi * w) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    rw [htrig]
    have h1 : 2 * Real.pi * ((L + 1 : ℕ) : ℝ) * w + Real.pi * w =
        Real.pi * (2 * ((L + 1 : ℕ) : ℝ) + 1) * w := by push_cast; ring
    have h2 : 2 * Real.pi * ((L + 1 : ℕ) : ℝ) * w - Real.pi * w =
        Real.pi * (2 * (L : ℝ) + 1) * w := by push_cast; ring
    rw [h1, h2]
    ring

/-- Uniform bound $|D_L(w)| \le 2 L + 1$. -/
lemma abs_symDirichlet_le (L : ℕ) (w : ℝ) :
    |symDirichlet L w| ≤ 2 * (L : ℝ) + 1 := by
  unfold symDirichlet
  have hsum : |∑ k ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (k : ℝ) * w)| ≤ (L : ℝ) := by
    calc |∑ k ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (k : ℝ) * w)|
      _ ≤ ∑ k ∈ Finset.Icc 1 L, |Real.cos (2 * Real.pi * (k : ℝ) * w)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 L, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _
      _ = (L : ℝ) := by simp
  calc |1 + 2 * ∑ k ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (k : ℝ) * w)|
    _ ≤ |1| + |2 * ∑ k ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (k : ℝ) * w)| :=
        abs_add_le _ _
    _ = 1 + 2 * |∑ k ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (k : ℝ) * w)| := by
        rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 1 + 2 * (L : ℝ) := by linarith
    _ = 2 * (L : ℝ) + 1 := by ring

/-- Pointwise decay $|D_L(w)| \le 1 / (2 w)$ for $0 < w \le 1 / 2$. -/
lemma abs_symDirichlet_le_inv_two_mul (L : ℕ) {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    |symDirichlet L w| ≤ 1 / (2 * w) := by
  have hsin_ge : 2 * w ≤ Real.sin (Real.pi * w) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hw0.le)
      (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * w) = 2 * w := by
      field_simp [Real.pi_pos.ne']
    rwa [heq] at h
  have hsin_pos : 0 < Real.sin (Real.pi * w) := lt_of_lt_of_le (by linarith) hsin_ge
  have hprod : |symDirichlet L w| * Real.sin (Real.pi * w) ≤ 1 := by
    rw [← abs_of_pos hsin_pos, ← abs_mul, symDirichlet_mul_sin]
    exact Real.abs_sin_le_one _
  have hle : |symDirichlet L w| * (2 * w) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hsin_ge (abs_nonneg _)) hprod
  exact (le_div_iff₀ (by linarith)).mpr hle

/-! ### Part 2: Elementary Logarithm, Exponential, and Complex Taylor Bounds -/

/-- Quadratic remainder bound $|\log(1 + u) - u| \le 2 u^2$ for $|u| \le 1 / 2$. -/
lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  have hub : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hlb_inv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
  rw [Real.log_inv] at hlb_inv
  have hlb : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := by linarith
  have hdiff : u - (1 - (1 + u)⁻¹) = u ^ 2 / (1 + u) := by
    field_simp [h1u_pos.ne']; ring
  have hfrac : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ h1u_pos]
    nlinarith [sq_nonneg u]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg u]

/-- Lipschitz bound $|e^a - e^b| \le e^M |a - b|$ for $a, b \le M$. -/
lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have aux : ∀ x y : ℝ, x ≤ y → y ≤ M →
      Real.exp y - Real.exp x ≤ Real.exp M * (y - x) := by
    intro x y hxy hyM
    have h1 : 1 - Real.exp (x - y) ≤ y - x := by
      linarith [Real.add_one_le_exp (x - y)]
    have h2 : Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [h2]
    calc Real.exp y * (1 - Real.exp (x - y))
      _ ≤ Real.exp y * (y - x) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
      _ ≤ Real.exp M * (y - x) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hyM) (by linarith)
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact aux a b hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact aux b a hba ha

/-- First-order Taylor expansion of $\|u + v\|^p$ for $p > 2$ and $\|v\| = 1$. -/
lemma rpow_norm_add_unit_taylor {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℂ, ‖v‖ = 1 →
      |‖u + v‖ ^ p - ‖u‖ ^ p - p * ‖u‖ ^ (p - 2) * (starRingEnd ℂ u * v).re| ≤
        C * (‖u‖ ^ (p - 2) + 1) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  let C₁ : ℝ := (9 * p * (p - 2) + p) * (3 / 2 : ℝ) ^ (p - 2)
  let C₂ : ℝ := (3 : ℝ) ^ p + (2 : ℝ) ^ p + p * (2 : ℝ) ^ (p - 1)
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by positivity : 0 < C₁) (le_max_left _ _), ?_⟩
  intro u v hv
  let b : ℝ := (starRingEnd ℂ u * v).re
  have hb_abs : |b| ≤ ‖u‖ := by
    calc |b| ≤ ‖starRingEnd ℂ u * v‖ := Complex.abs_re_le_norm _
      _ = ‖u‖ * ‖v‖ := by rw [norm_mul, Complex.norm_conj]
      _ = ‖u‖ := by rw [hv, mul_one]
  by_cases hu : ‖u‖ ≤ 2
  · have huv : ‖u + v‖ ≤ 3 := by
      calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
        _ ≤ 2 + 1 := by linarith
        _ = 3 := by norm_num
    have h1 : ‖u + v‖ ^ p ≤ (3 : ℝ) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) huv hp_pos.le
    have h2 : ‖u‖ ^ p ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hu hp_pos.le
    have h3 : |p * ‖u‖ ^ (p - 2) * b| ≤ p * (2 : ℝ) ^ (p - 1) := by
      have hnn : 0 ≤ ‖u‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
      rw [abs_mul, abs_mul, abs_of_pos hp_pos, abs_of_nonneg hnn]
      have hmul : ‖u‖ ^ (p - 2) * |b| ≤ ‖u‖ ^ (p - 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_left hb_abs hnn
      have hpow : ‖u‖ ^ (p - 2) * ‖u‖ ≤ (2 : ℝ) ^ (p - 1) := by
        by_cases hu0 : ‖u‖ = 0
        · rw [hu0, mul_zero]; positivity
        · rw [← Real.rpow_add_one hu0, show p - 2 + 1 = p - 1 by ring]
          exact Real.rpow_le_rpow (norm_nonneg _) hu hp1_pos.le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans hmul hpow) hp_pos.le
    have htri : |‖u + v‖ ^ p - ‖u‖ ^ p - p * ‖u‖ ^ (p - 2) * b| ≤ C₂ := by
      have ha1 := abs_sub (‖u + v‖ ^ p - ‖u‖ ^ p) (p * ‖u‖ ^ (p - 2) * b)
      have ha2 := abs_sub (‖u + v‖ ^ p) (‖u‖ ^ p)
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at ha2
      dsimp only [C₂]
      linarith
    have hnn : 0 ≤ ‖u‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
    calc |‖u + v‖ ^ p - ‖u‖ ^ p - p * ‖u‖ ^ (p - 2) * b|
      _ ≤ C₂ := htri
      _ ≤ max C₁ C₂ * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max C₁ C₂ * (‖u‖ ^ (p - 2) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (le_trans (by positivity : (0 : ℝ) ≤ C₁) (le_max_left _ _))
  · push Not at hu
    have hu_pos : 0 < ‖u‖ := by linarith
    let q : ℝ → ℝ := fun t ↦ ‖u‖ ^ 2 + 2 * b * t + t ^ 2
    have hq_norm : ∀ t : ℝ, ‖u + (t : ℂ) * v‖ ^ 2 = q t := fun t ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hvsq : v.re * v.re + v.im * v.im = 1 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, hv, one_pow]
      have husq : u.re * u.re + u.im * u.im = ‖u‖ ^ 2 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm]
      have hbre : b = u.re * v.re + u.im * v.im := by
        dsimp only [b]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      dsimp only [q]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      rw [hbre, ← husq]
      nlinarith [hvsq]
    have hq_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖u‖ ^ 2 / 4 ≤ q t ∧ q t ≤ (3 / 2 * ‖u‖) ^ 2 := fun t ht ↦ by
      have hb1 : -‖u‖ ≤ b := (abs_le.mp hb_abs).1
      have hb2 : b ≤ ‖u‖ := (abs_le.mp hb_abs).2
      dsimp only [q]
      constructor
      · nlinarith [ht.1, ht.2, sq_nonneg (‖u‖ - t)]
      · nlinarith [ht.1, ht.2]
    have hq_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < q t := fun t ht ↦
      lt_of_lt_of_le (by positivity) (hq_bounds t ht).1
    let g : ℝ → ℝ := fun t ↦ (q t) ^ (p / 2)
    let g' : ℝ → ℝ := fun t ↦ p * (q t) ^ (p / 2 - 1) * (b + t)
    let g'' : ℝ → ℝ := fun t ↦
      p * (p - 2) * (q t) ^ (p / 2 - 2) * (b + t) ^ 2 + p * (q t) ^ (p / 2 - 1)
    have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * b + 2 * t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ‖u‖ ^ 2 + 2 * b * s) (2 * b) t :=
        (((hasDerivAt_id t).const_mul (2 * b)).const_add (‖u‖ ^ 2)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
        (hasDerivAt_pow 2 t).congr_deriv (by ring)
      exact h1.add h2
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hr := (Real.hasDerivAt_rpow_const (Or.inl (hq_pos t ht).ne') (p := p / 2)).comp t
        (hq_deriv t)
      exact hr.congr_deriv (by dsimp only [g']; ring)
    have hg'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht ↦ by
      have hr := (Real.hasDerivAt_rpow_const (Or.inl (hq_pos t ht).ne') (p := p / 2 - 1)).comp t
        (hq_deriv t)
      have hmul := (hr.const_mul p).mul ((hasDerivAt_id t).const_add b)
      exact hmul.congr_deriv (by
        dsimp only [g'', Function.comp_apply, id_eq]
        rw [show p / 2 - 1 - 1 = p / 2 - 2 by ring]
        ring)
    have hg''_cont : ContinuousOn g'' (Set.Icc 0 1) := by
      have hqc : Continuous q := by unfold q; continuity
      have hqne : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ≠ 0 := fun t ht ↦ (hq_pos t ht).ne'
      have hp1 : ContinuousOn (fun t ↦ (q t) ^ (p / 2 - 2)) (Set.Icc 0 1) :=
        fun t ht ↦ (hqc.continuousWithinAt.rpow_const (Or.inl (hqne t ht)))
      have hp2 : ContinuousOn (fun t ↦ (q t) ^ (p / 2 - 1)) (Set.Icc 0 1) :=
        fun t ht ↦ (hqc.continuousWithinAt.rpow_const (Or.inl (hqne t ht)))
      exact (((continuousOn_const.mul hp1).mul
        ((continuous_const.add continuous_id).pow 2).continuousOn).add
        (continuousOn_const.mul hp2))
    have hg''_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g'' t| ≤ C₁ * ‖u‖ ^ (p - 2) := fun t ht ↦ by
      have hqp := hq_pos t ht
      have hqb := hq_bounds t ht
      have hbt : (b + t) ^ 2 ≤ 9 * q t := by
        have h1 : |b + t| ≤ 3 / 2 * ‖u‖ := by
          calc |b + t| ≤ |b| + |t| := abs_add_le b t
            _ ≤ ‖u‖ + 1 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
            _ ≤ 3 / 2 * ‖u‖ := by linarith
        have hsq : (b + t) ^ 2 ≤ (3 / 2 * ‖u‖) ^ 2 := by
          rw [← sq_abs (b + t)]
          exact sq_le_sq' (by linarith [abs_nonneg (b + t)]) h1
        nlinarith [hqb.1]
      have hqpow : (q t) ^ (p / 2 - 1) ≤ (3 / 2 : ℝ) ^ (p - 2) * ‖u‖ ^ (p - 2) := by
        have hle := Real.rpow_le_rpow hqp.le hqb.2 (show 0 ≤ p / 2 - 1 by linarith)
        have hsimp : ((3 / 2 * ‖u‖) ^ 2) ^ (p / 2 - 1) =
            (3 / 2 : ℝ) ^ (p - 2) * ‖u‖ ^ (p - 2) := by
          rw [← Real.rpow_natCast (3 / 2 * ‖u‖) 2, ← Real.rpow_mul (by positivity)]
          have hexp : ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 := by push_cast; ring
          rw [hexp, Real.mul_rpow (by norm_num) hu_pos.le]
        rwa [hsimp] at hle
      have hg''_nn : 0 ≤ g'' t := by
        dsimp only [g'']
        have h1 : 0 ≤ p * (p - 2) * (q t) ^ (p / 2 - 2) * (b + t) ^ 2 := by
          have : 0 ≤ (q t) ^ (p / 2 - 2) := Real.rpow_nonneg hqp.le _
          positivity
        have h2 : 0 ≤ p * (q t) ^ (p / 2 - 1) := by
          have : 0 ≤ (q t) ^ (p / 2 - 1) := Real.rpow_nonneg hqp.le _
          positivity
        linarith
      rw [abs_of_nonneg hg''_nn]
      have hstep : (q t) ^ (p / 2 - 2) * (b + t) ^ 2 ≤ 9 * (q t) ^ (p / 2 - 1) := by
        calc (q t) ^ (p / 2 - 2) * (b + t) ^ 2
          _ ≤ (q t) ^ (p / 2 - 2) * (9 * q t) :=
              mul_le_mul_of_nonneg_left hbt (Real.rpow_nonneg hqp.le _)
          _ = 9 * ((q t) ^ (p / 2 - 2) * q t) := by ring
          _ = 9 * (q t) ^ (p / 2 - 1) := by
              rw [← Real.rpow_add_one hqp.ne', show p / 2 - 2 + 1 = p / 2 - 1 by ring]
      dsimp only [g'', C₁]
      have hcomb : p * (p - 2) * (q t) ^ (p / 2 - 2) * (b + t) ^ 2 + p * (q t) ^ (p / 2 - 1) ≤
          (9 * p * (p - 2) + p) * (q t) ^ (p / 2 - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ p * (p - 2) by positivity)
        linarith
      calc p * (p - 2) * (q t) ^ (p / 2 - 2) * (b + t) ^ 2 + p * (q t) ^ (p / 2 - 1)
        _ ≤ (9 * p * (p - 2) + p) * (q t) ^ (p / 2 - 1) := hcomb
        _ ≤ (9 * p * (p - 2) + p) * ((3 / 2 : ℝ) ^ (p - 2) * ‖u‖ ^ (p - 2)) :=
            mul_le_mul_of_nonneg_left hqpow (by positivity)
        _ = (9 * p * (p - 2) + p) * (3 / 2 : ℝ) ^ (p - 2) * ‖u‖ ^ (p - 2) := by ring
    have hg'_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t - g' 0| ≤ C₁ * ‖u‖ ^ (p - 2) := fun t ht ↦ by
      have hint : IntervalIntegrable g'' volume 0 t :=
        (hg''_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hftc : ∫ s in (0 : ℝ)..t, g'' s = g' t - g' 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hg'_deriv s (by
            rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, le_trans hs.2 ht.2⟩)) hint
      rw [← hftc]
      have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := C₁ * ‖u‖ ^ (p - 2)) (f := g'') fun s hs ↦ by
          rw [Set.uIoc_of_le ht.1] at hs
          rw [Real.norm_eq_abs]
          exact hg''_bound s ⟨hs.1.le, le_trans hs.2 ht.2⟩
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hbnd
      exact le_trans hbnd (mul_le_of_le_one_right (by positivity) ht.2)
    have hg'_cont : ContinuousOn g' (Set.Icc 0 1) :=
      HasDerivAt.continuousOn fun t ht ↦ hg'_deriv t ht
    have hftc1 : ∫ t in (0 : ℝ)..1, (g' t - g' 0) = g 1 - g 0 - g' 0 := by
      have hint1 : IntervalIntegrable g' volume 0 1 :=
        hg'_cont.intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_sub hint1 (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      have hmain : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hg_deriv t (by rwa [Set.uIcc_of_le zero_le_one] at ht)) hint1
      rw [hmain]
    have hg_rem : |g 1 - g 0 - g' 0| ≤ C₁ * ‖u‖ ^ (p - 2) := by
      rw [← hftc1]
      have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C₁ * ‖u‖ ^ (p - 2)) (f := fun t ↦ g' t - g' 0) fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs]
          exact hg'_diff t ⟨ht.1.le, ht.2⟩
      simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hbnd
    have hg1 : g 1 = ‖u + v‖ ^ p := by
      dsimp only [g]
      have h1 := hq_norm 1
      simp only [Complex.ofReal_one, one_mul] at h1
      rw [← h1, ← Real.rpow_natCast ‖u + v‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have hg0 : g 0 = ‖u‖ ^ p := by
      dsimp only [g, q]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have hg'0 : g' 0 = p * ‖u‖ ^ (p - 2) * b := by
      dsimp only [g', q]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      have hexp : ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 := by push_cast; ring
      rw [hexp]
    rw [hg1, hg0, hg'0] at hg_rem
    calc |‖u + v‖ ^ p - ‖u‖ ^ p - p * ‖u‖ ^ (p - 2) * b|
      _ ≤ C₁ * ‖u‖ ^ (p - 2) := hg_rem
      _ ≤ max C₁ C₂ * ‖u‖ ^ (p - 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ max C₁ C₂ * (‖u‖ ^ (p - 2) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (le_trans (by positivity : (0 : ℝ) ≤ C₁) (le_max_left _ _))

/-! ### Part 3: Dirichlet Kernel $L^q$ and Signed $L^{p-1}$ Integral Bounds -/

/-- Symmetry of the integral of a continuous even function on $[-1/2, 1/2]$. -/
lemma integral_even_symm {f : ℝ → ℝ} (hc : Continuous f) (heven : ∀ w, f (-w) = f w) :
    ∫ w in (-1 / 2 : ℝ)..(1 / 2), f w = 2 * ∫ w in (0 : ℝ)..(1 / 2), f w := by
  have hleft : ∫ w in (-1 / 2 : ℝ)..0, f w = ∫ w in (0 : ℝ)..(1 / 2), f w := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := (-1 / 2 : ℝ)) (b := 0)
    simp_rw [heven] at h
    have h1 : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
    rwa [neg_zero, h1] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1 / 2) 0) (hc.intervalIntegrable 0 (1 / 2)), hleft]
  ring

/-- Upper $L^q$ bound on the symmetric Dirichlet kernel for $q > 1$. -/
lemma integral_abs_symDirichlet_rpow_le {q : ℝ} (hq : 1 < q) (L : ℕ) (hL : 1 ≤ L) :
    let N : ℝ := 2 * (L : ℝ) + 1
    ∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ q ≤
      (2 * q / (q - 1)) * N ^ (q - 1) := by
  intro N
  have hN_ge : (3 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hinv_le : 1 / N ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
  have hc : Continuous (fun w : ℝ ↦ |symDirichlet L w| ^ q) :=
    (continuous_symDirichlet L).abs.rpow_const fun _ ↦ Or.inr (by linarith)
  rw [integral_even_symm hc (fun w ↦ by rw [symDirichlet_even])]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / N))
    (hc.intervalIntegrable (1 / N) (1 / 2))]
  have h1 : ∫ w in (0 : ℝ)..(1 / N), |symDirichlet L w| ^ q ≤ N ^ (q - 1) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by positivity)
      (hc.intervalIntegrable 0 (1 / N)) (continuous_const.intervalIntegrable _ _) fun w _ ↦
        Real.rpow_le_rpow (abs_nonneg _) (abs_symDirichlet_le L w) (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have heq : 1 / N * N ^ q = N ^ (q - 1) := by
      rw [one_div, ← Real.rpow_neg_one N, ← Real.rpow_add hN_pos]; congr 1; ring
    rwa [heq] at hmono
  have h2 : ∫ w in (1 / N)..(1 / 2 : ℝ), |symDirichlet L w| ^ q ≤
      (1 / (q - 1)) * N ^ (q - 1) := by
    let G : ℝ → ℝ := fun w ↦ -(q - 1)⁻¹ * w ^ (1 - q)
    have hpow_int : ∫ w in (1 / N)..(1 / 2 : ℝ), w ^ (-q) = G (1 / 2) - G (1 / N) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w hw ↦ ?_) ?_
      · rw [Set.uIcc_of_le hinv_le] at hw
        have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw.1
        have hr := (Real.hasDerivAt_rpow_const (Or.inl hw_pos.ne') (p := 1 - q)).const_mul
          (-(q - 1)⁻¹)
        convert hr using 1
        have hexp : 1 - q - 1 = -q := by ring
        rw [hexp]
        have hne : q - 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      · refine ContinuousOn.intervalIntegrable_of_Icc hinv_le fun w hw ↦ ?_
        have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw.1
        exact continuousWithinAt_id.rpow_const (Or.inl hw_pos.ne')
    have hmono : ∫ w in (1 / N)..(1 / 2 : ℝ), |symDirichlet L w| ^ q ≤
        ∫ w in (1 / N)..(1 / 2 : ℝ), w ^ (-q) := by
      refine intervalIntegral.integral_mono_on hinv_le
        (hc.intervalIntegrable (1 / N) (1 / 2))
        (ContinuousOn.intervalIntegrable_of_Icc hinv_le fun w hw ↦
          continuousWithinAt_id.rpow_const
            (Or.inl (lt_of_lt_of_le (by positivity) hw.1).ne'))
        fun w hw ↦ ?_
      have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw.1
      calc |symDirichlet L w| ^ q
        _ ≤ (1 / (2 * w)) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _)
              (abs_symDirichlet_le_inv_two_mul L hw_pos hw.2) (by linarith)
        _ ≤ (1 / w) ^ q :=
            Real.rpow_le_rpow (by positivity)
              (one_div_le_one_div_of_le hw_pos (by linarith)) (by linarith)
        _ = w ^ (-q) := by rw [one_div, Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le]
    have hG_le : G (1 / 2) - G (1 / N) ≤ (1 / (q - 1)) * N ^ (q - 1) := by
      dsimp only [G]
      have hG1 : -(q - 1)⁻¹ * (1 / 2 : ℝ) ^ (1 - q) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))
          (Real.rpow_nonneg (by norm_num) _)
      have hG2 : -( -(q - 1)⁻¹ * (1 / N) ^ (1 - q)) = (1 / (q - 1)) * N ^ (q - 1) := by
        rw [neg_mul, neg_neg, one_div, one_div, Real.inv_rpow hN_pos.le,
          ← Real.rpow_neg hN_pos.le, show -(1 - q) = q - 1 by ring]
      linarith
    exact le_trans hmono (by rwa [hpow_int])
  have hsum : 2 * (N ^ (q - 1) + 1 / (q - 1) * N ^ (q - 1)) =
      2 * q / (q - 1) * N ^ (q - 1) := by
    have hne : q - 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  linarith

/-- Lower $L^p$ bound on the symmetric Dirichlet kernel for $p > 2$. -/
lemma integral_abs_symDirichlet_rpow_ge {p : ℝ} (hp : 2 < p) (L : ℕ) (hL : 1 ≤ L) :
    let N : ℝ := 2 * (L : ℝ) + 1
    (2 / Real.pi) ^ p * N ^ (p - 1) ≤
      ∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ p := by
  intro N
  have hN_ge : (3 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hc : Continuous (fun w : ℝ ↦ |symDirichlet L w| ^ p) :=
    (continuous_symDirichlet L).abs.rpow_const fun _ ↦ Or.inr (by linarith)
  rw [integral_even_symm hc (fun w ↦ by rw [symDirichlet_even])]
  have hle_half : 1 / (2 * N) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsplit : ∫ w in (0 : ℝ)..(1 / (2 * N)), |symDirichlet L w| ^ p ≤
      ∫ w in (0 : ℝ)..(1 / 2), |symDirichlet L w| ^ p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (1 / (2 * N))) (hc.intervalIntegrable (1 / (2 * N)) (1 / 2))]
    have hnn : 0 ≤ ∫ w in (1 / (2 * N))..(1 / 2 : ℝ), |symDirichlet L w| ^ p :=
      intervalIntegral.integral_nonneg hle_half fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    linarith
  have hpt : ∀ w ∈ Set.Icc (0 : ℝ) (1 / (2 * N)), (2 / Real.pi) * N ≤ |symDirichlet L w| := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
    · rw [symDirichlet_zero, abs_of_pos hN_pos]
      have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
      exact mul_le_of_le_one_left hN_pos.le h2pi
    · have hNw_le : Real.pi * N * w ≤ Real.pi / 2 := by
        have h1 : N * w ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left hw.2 hN_pos.le
          have heq : N * (1 / (2 * N)) = 1 / 2 := by field_simp [hN_pos.ne']
          rwa [heq] at this
        nlinarith [Real.pi_pos]
      have hsinN : 2 * N * w ≤ Real.sin (Real.pi * N * w) := by
        have h := Real.mul_le_sin (x := Real.pi * N * w) (by positivity) hNw_le
        have heq : 2 / Real.pi * (Real.pi * N * w) = 2 * N * w := by
          field_simp [Real.pi_pos.ne']
        rwa [heq] at h
      have hsin_le : Real.sin (Real.pi * w) ≤ Real.pi * w :=
        Real.sin_le (by positivity)
      have hsin_pos : 0 < Real.sin (Real.pi * w) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hw.2, hle_half, Real.pi_pos])
      have hmul : 2 * N * w ≤ |symDirichlet L w| * (Real.pi * w) := by
        have hD : symDirichlet L w * Real.sin (Real.pi * w) = Real.sin (Real.pi * N * w) :=
          symDirichlet_mul_sin L w
        have hD_nn : 0 ≤ symDirichlet L w := by
          nlinarith [hD, hsinN, hsin_pos, show (0 : ℝ) < 2 * N * w by positivity]
        rw [abs_of_nonneg hD_nn]
        calc 2 * N * w ≤ Real.sin (Real.pi * N * w) := hsinN
          _ = symDirichlet L w * Real.sin (Real.pi * w) := hD.symm
          _ ≤ symDirichlet L w * (Real.pi * w) := mul_le_mul_of_nonneg_left hsin_le hD_nn
      have heq : 2 * N * w = (2 / Real.pi * N) * (Real.pi * w) := by
        field_simp [Real.pi_pos.ne']
      rw [heq] at hmul
      exact le_of_mul_le_mul_right hmul (by positivity)
  have hcore : (1 / (2 * N)) * ((2 / Real.pi) * N) ^ p ≤
      ∫ w in (0 : ℝ)..(1 / (2 * N)), |symDirichlet L w| ^ p := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by positivity)
      (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable 0 (1 / (2 * N)))
      fun w hw ↦ Real.rpow_le_rpow (by positivity) (hpt w hw) (by linarith)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hmono
  have halg : 2 * ((1 / (2 * N)) * ((2 / Real.pi) * N) ^ p) =
      (2 / Real.pi) ^ p * N ^ (p - 1) := by
    rw [Real.mul_rpow (by positivity) hN_pos.le]
    have hpow : N⁻¹ * N ^ p = N ^ (p - 1) := by
      rw [← Real.rpow_neg_one N, ← Real.rpow_add hN_pos]; congr 1; ring
    calc 2 * (1 / (2 * N) * ((2 / Real.pi) ^ p * N ^ p))
      _ = (2 / Real.pi) ^ p * (N⁻¹ * N ^ p) := by field_simp [hN_pos.ne']
      _ = (2 / Real.pi) ^ p * N ^ (p - 1) := by rw [hpow]
  linarith

private lemma alternating_sum_nonneg : ∀ (n : ℕ) (b : ℕ → ℝ),
    (∀ i < n, 0 ≤ b i) → (∀ i, i + 1 < n → b (i + 1) ≤ b i) →
    0 ≤ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * b i := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hnn hdec
    match n with
    | 0 => simp
    | 1 => simpa using hnn 0 (by omega)
    | m + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hpair : 0 ≤ b 0 - b 1 := sub_nonneg.mpr (hdec 0 (by omega))
      have htail : 0 ≤ ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * b (i + 2) :=
        ih m (by omega) (fun i ↦ b (i + 2)) (fun i hi ↦ hnn (i + 2) (by omega))
          (fun i hi ↦ hdec (i + 2) (by omega))
      have hsum_eq : (∑ x ∈ Finset.range m, (-1 : ℝ) ^ (x + 1 + 1) * b (x + 1 + 1)) =
          ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * b (i + 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ, pow_succ]; ring
      rw [hsum_eq, pow_zero, one_mul, pow_one, neg_one_mul]
      linarith

private lemma symDirichlet_lobe_sign {L : ℕ} (hL : 2 ≤ L) {k : ℕ} (_hk : k ≤ L) {t : ℝ}
    (ht0 : 0 < t) (hhalf : (k : ℝ) / (2 * (L : ℝ) + 1) + t ≤ 1 / 2)
    (htN : t ≤ 1 / (2 * (L : ℝ) + 1)) :
    let N : ℝ := 2 * (L : ℝ) + 1
    symDirichlet L ((k : ℝ) / N + t) =
      (-1 : ℝ) ^ k * (Real.sin (Real.pi * N * t) / Real.sin (Real.pi * ((k : ℝ) / N + t))) ∧
    0 ≤ Real.sin (Real.pi * N * t) ∧ 0 < Real.sin (Real.pi * ((k : ℝ) / N + t)) := by
  intro N
  have hN_ge : (5 : ℝ) ≤ N := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hsin_den_pos : 0 < Real.sin (Real.pi * ((k : ℝ) / N + t)) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · exact mul_pos Real.pi_pos (add_pos_of_nonneg_of_pos (by positivity) ht0)
    · nlinarith [Real.pi_pos]
  have hsin_num_nn : 0 ≤ Real.sin (Real.pi * N * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by
        have h1 : N * t ≤ 1 := by
          have := mul_le_mul_of_nonneg_left htN hN_pos.le
          rwa [mul_one_div_cancel hN_pos.ne'] at this
        nlinarith [Real.pi_pos])
  have harg : Real.pi * N * ((k : ℝ) / N + t) = Real.pi * N * t + (k : ℕ) * Real.pi := by
    field_simp [hN_pos.ne']; ring
  have hsin_shift : Real.sin (Real.pi * N * ((k : ℝ) / N + t)) =
      (-1 : ℝ) ^ k * Real.sin (Real.pi * N * t) := by
    rw [harg, Real.sin_add_nat_mul_pi]
  have hmul := symDirichlet_mul_sin L ((k : ℝ) / N + t)
  change symDirichlet L ((k : ℝ) / N + t) * Real.sin (Real.pi * ((k : ℝ) / N + t)) =
    Real.sin (Real.pi * N * ((k : ℝ) / N + t)) at hmul
  have hdiv : symDirichlet L ((k : ℝ) / N + t) =
      (-1 : ℝ) ^ k * (Real.sin (Real.pi * N * t) / Real.sin (Real.pi * ((k : ℝ) / N + t))) := by
    rw [mul_div_assoc', eq_div_iff hsin_den_pos.ne', hmul, hsin_shift]
  exact ⟨hdiv, hsin_num_nn, hsin_den_pos⟩

private lemma symDirichlet_lobe_pointwise_dec {p : ℝ} (hp : 2 < p) {L : ℕ} (hL : 2 ≤ L)
    {k : ℕ} (hk : k < L) {t : ℝ} (ht0 : 0 ≤ t)
    (hhalf : ((k + 1 : ℕ) : ℝ) / (2 * (L : ℝ) + 1) + t ≤ 1 / 2)
    (htN : t ≤ 1 / (2 * (L : ℝ) + 1)) :
    let N : ℝ := 2 * (L : ℝ) + 1
    |symDirichlet L (((k + 1 : ℕ) : ℝ) / N + t)| ^ (p - 1) ≤
      |symDirichlet L ((k : ℝ) / N + t)| ^ (p - 1) := by
  intro N
  have hN_ge : (5 : ℝ) ≤ N := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [add_zero, add_zero]
    have hmul := symDirichlet_mul_sin L (((k + 1 : ℕ) : ℝ) / N)
    change symDirichlet L (((k + 1 : ℕ) : ℝ) / N) *
        Real.sin (Real.pi * (((k + 1 : ℕ) : ℝ) / N)) =
      Real.sin (Real.pi * N * (((k + 1 : ℕ) : ℝ) / N)) at hmul
    have harg : Real.pi * N * (((k + 1 : ℕ) : ℝ) / N) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      field_simp [hN_pos.ne']
    have hsin0 : Real.sin (Real.pi * N * (((k + 1 : ℕ) : ℝ) / N)) = 0 := by
      rw [harg, Real.sin_nat_mul_pi]
    have hsin_pos : 0 < Real.sin (Real.pi * (((k + 1 : ℕ) : ℝ) / N)) := by
      refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
      · exact mul_pos Real.pi_pos (div_pos (by positivity) hN_pos)
      · have hkL : ((k + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk
        have hlt : ((k + 1 : ℕ) : ℝ) / N < 1 := by
          rw [div_lt_one hN_pos]; dsimp only [N]; linarith
        nlinarith [Real.pi_pos]
    have hD0 : symDirichlet L (((k + 1 : ℕ) : ℝ) / N) = 0 := by
      rw [hsin0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right hsin_pos.ne'
    rw [hD0, abs_zero, Real.zero_rpow (by linarith)]
    exact Real.rpow_nonneg (abs_nonneg _) _
  · have hhalf0 : (k : ℝ) / N + t ≤ 1 / 2 := by
      have : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hN_pos.le
      linarith
    obtain ⟨hD1, hsn1, hsd1⟩ := symDirichlet_lobe_sign hL hk ht_pos hhalf htN
    obtain ⟨hD0, _, hsd0⟩ := symDirichlet_lobe_sign hL (Nat.le_of_lt hk) ht_pos hhalf0 htN
    have habs1 : |symDirichlet L (((k + 1 : ℕ) : ℝ) / N + t)| =
        Real.sin (Real.pi * N * t) / Real.sin (Real.pi * (((k + 1 : ℕ) : ℝ) / N + t)) := by
      rw [hD1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (div_nonneg hsn1 hsd1.le)]
    have habs0 : |symDirichlet L ((k : ℝ) / N + t)| =
        Real.sin (Real.pi * N * t) / Real.sin (Real.pi * ((k : ℝ) / N + t)) := by
      rw [hD0, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (div_nonneg hsn1 hsd0.le)]
    have hsin_le : Real.sin (Real.pi * ((k : ℝ) / N + t)) ≤
        Real.sin (Real.pi * (((k + 1 : ℕ) : ℝ) / N + t)) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos, show (0 : ℝ) ≤ (k : ℝ) / N + t by positivity])
        (by nlinarith [Real.pi_pos, hhalf]) ?_
      have : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hN_pos.le
      nlinarith [Real.pi_pos]
    rw [habs1, habs0]
    exact Real.rpow_le_rpow (div_nonneg hsn1 hsd1.le)
      (div_le_div_of_nonneg_left hsn1 hsd0 hsin_le) (by linarith)

private lemma symDirichlet_first_two_lobes_diff_ge {p : ℝ} (hp : 2 < p) {L : ℕ} (hL : 2 ≤ L) :
    let N : ℝ := 2 * (L : ℝ) + 1
    (1 / (16 * (4 : ℝ) ^ (p - 1))) * N ^ (p - 2) ≤
      (∫ t in (0 : ℝ)..(1 / N), |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1)) -
        (∫ t in (0 : ℝ)..(1 / N), |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1)) := by
  intro N
  have hN_ge : (5 : ℝ) ≤ N := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have h0L : 0 < L := by omega
  have hc0 : Continuous (fun t : ℝ ↦ |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1)) :=
    ((continuous_symDirichlet L).comp (continuous_const.add continuous_id)).abs.rpow_const
      fun _ ↦ Or.inr (by linarith)
  have hc1 : Continuous (fun t : ℝ ↦ |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1)) :=
    ((continuous_symDirichlet L).comp (continuous_const.add continuous_id)).abs.rpow_const
      fun _ ↦ Or.inr (by linarith)
  rw [← intervalIntegral.integral_sub (hc0.intervalIntegrable 0 (1 / N))
    (hc1.intervalIntegrable 0 (1 / N))]
  have hd_cont : Continuous (fun t : ℝ ↦
      |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) -
        |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1)) := hc0.sub hc1
  have hhalf_one : ∀ t : ℝ, t ≤ 1 / N → ((1 : ℕ) : ℝ) / N + t ≤ 1 / 2 := fun t ht ↦ by
    have h1 : ((1 : ℕ) : ℝ) / N + t ≤ 2 / N := by
      push_cast; rw [show (2 : ℝ) / N = 1 / N + 1 / N by ring]; linarith
    have h2N : 2 / N ≤ 1 / 2 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
    exact le_trans h1 h2N
  have hd_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / N),
      0 ≤ |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) -
        |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1) := fun t ht ↦
    sub_nonneg.mpr (symDirichlet_lobe_pointwise_dec hp hL h0L ht.1 (hhalf_one t ht.2) ht.2)
  have h84 : 1 / (8 * N) ≤ 1 / (4 * N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h41 : 1 / (4 * N) ≤ 1 / N := by
    rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith
  have hrestrict : ∫ t in (1 / (8 * N))..(1 / (4 * N)),
        (|symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) -
          |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1)) ≤
      ∫ t in (0 : ℝ)..(1 / N),
        (|symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) -
          |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1)) := by
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hd_cont.intervalIntegrable 0 (1 / (8 * N)))
      (hd_cont.intervalIntegrable (1 / (8 * N)) (1 / (4 * N)))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hd_cont.intervalIntegrable 0 (1 / (4 * N)))
      (hd_cont.intervalIntegrable (1 / (4 * N)) (1 / N))
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(1 / (8 * N)),
        (|symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) -
          |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1)) :=
      intervalIntegral.integral_nonneg (by positivity) fun t ht ↦
        hd_nn t ⟨ht.1, le_trans ht.2 (le_trans h84 h41)⟩
    have hnn2 : 0 ≤ ∫ t in (1 / (4 * N))..(1 / N),
        (|symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) -
          |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1)) :=
      intervalIntegral.integral_nonneg h41 fun t ht ↦
        hd_nn t ⟨le_trans (by positivity) ht.1, ht.2⟩
    linarith
  have hpt_core : ∀ t ∈ Set.Icc (1 / (8 * N)) (1 / (4 * N)),
      (1 / 2 : ℝ) * (N / 4) ^ (p - 1) ≤
        |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) -
          |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have htN : t ≤ 1 / N := le_trans ht.2 h41
    have hhalf1 : ((1 : ℕ) : ℝ) / N + t ≤ 1 / 2 := hhalf_one t htN
    have hhalf0 : ((0 : ℕ) : ℝ) / N + t ≤ 1 / 2 := by
      simp only [Nat.cast_zero, zero_div, zero_add]
      exact le_trans htN (by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith)
    obtain ⟨hD0, hsn0, hsd0⟩ := symDirichlet_lobe_sign hL (Nat.zero_le L) ht0 hhalf0 htN
    obtain ⟨hD1, _, hsd1⟩ := symDirichlet_lobe_sign hL (by omega) ht0 hhalf1 htN
    have habs0 : |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| =
        Real.sin (Real.pi * N * t) / Real.sin (Real.pi * (((0 : ℕ) : ℝ) / N + t)) := by
      rw [hD0, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (div_nonneg hsn0 hsd0.le)]
    have habs1 : |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| =
        Real.sin (Real.pi * N * t) / Real.sin (Real.pi * (((1 : ℕ) : ℝ) / N + t)) := by
      rw [hD1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (div_nonneg hsn0 hsd1.le)]
    have hsin0_le : Real.sin (Real.pi * (((0 : ℕ) : ℝ) / N + t)) ≤ 1 / N := by
      have h1 := Real.sin_le (show 0 ≤ Real.pi * (((0 : ℕ) : ℝ) / N + t) by positivity)
      have h2 : Real.pi * (((0 : ℕ) : ℝ) / N + t) ≤ 4 * (1 / (4 * N)) := by
        simp only [Nat.cast_zero, zero_div, zero_add]
        calc Real.pi * t ≤ 4 * t := mul_le_mul_of_nonneg_right Real.pi_lt_four.le ht0.le
          _ ≤ 4 * (1 / (4 * N)) := mul_le_mul_of_nonneg_left ht.2 (by norm_num)
      have h3 : 4 * (1 / (4 * N)) = 1 / N := by field_simp [hN_pos.ne']
      linarith
    have hsin1_ge : 2 / N ≤ Real.sin (Real.pi * (((1 : ℕ) : ℝ) / N + t)) := by
      have h1 := Real.mul_le_sin (x := Real.pi * (((1 : ℕ) : ℝ) / N + t))
        (by positivity) (by nlinarith [Real.pi_pos, hhalf1])
      have heq : 2 / Real.pi * (Real.pi * (((1 : ℕ) : ℝ) / N + t)) =
          2 / N + 2 * t := by push_cast; field_simp [Real.pi_pos.ne']
      rw [heq] at h1
      linarith
    have hsinN_ge : (1 / 4 : ℝ) ≤ Real.sin (Real.pi * N * t) := by
      have hNt_le : N * t ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left ht.2 hN_pos.le
        have heq : N * (1 / (4 * N)) = 1 / 4 := by field_simp [hN_pos.ne']
        rwa [heq] at this
      have hNt_ge : 1 / 8 ≤ N * t := by
        have := mul_le_mul_of_nonneg_left ht.1 hN_pos.le
        have heq : N * (1 / (8 * N)) = 1 / 8 := by field_simp [hN_pos.ne']
        rwa [heq] at this
      have h1 := Real.mul_le_sin (x := Real.pi * N * t) (by positivity)
        (by nlinarith [Real.pi_pos, hNt_le])
      have heq : 2 / Real.pi * (Real.pi * N * t) = 2 * (N * t) := by
        field_simp [Real.pi_pos.ne']
      rw [heq] at h1
      linarith
    have hratio : |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ≤
        (1 / 2 : ℝ) * |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| := by
      rw [habs0, habs1]
      have h2le : 2 * Real.sin (Real.pi * (((0 : ℕ) : ℝ) / N + t)) ≤
          Real.sin (Real.pi * (((1 : ℕ) : ℝ) / N + t)) := by
        have h2eq : 2 * (1 / N) = 2 / N := by ring
        linarith
      have hinv : 1 / Real.sin (Real.pi * (((1 : ℕ) : ℝ) / N + t)) ≤
          (1 / 2 : ℝ) * (1 / Real.sin (Real.pi * (((0 : ℕ) : ℝ) / N + t))) := by
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) h2le
      calc Real.sin (Real.pi * N * t) / Real.sin (Real.pi * (((1 : ℕ) : ℝ) / N + t))
        _ = Real.sin (Real.pi * N * t) *
              (1 / Real.sin (Real.pi * (((1 : ℕ) : ℝ) / N + t))) := by ring
        _ ≤ Real.sin (Real.pi * N * t) *
              ((1 / 2 : ℝ) * (1 / Real.sin (Real.pi * (((0 : ℕ) : ℝ) / N + t)))) :=
            mul_le_mul_of_nonneg_left hinv hsn0
        _ = (1 / 2 : ℝ) *
              (Real.sin (Real.pi * N * t) / Real.sin (Real.pi * (((0 : ℕ) : ℝ) / N + t))) := by
            ring
    have hpow_ratio : |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1) ≤
        (1 / 2 : ℝ) * |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) := by
      have h1 := Real.rpow_le_rpow (abs_nonneg _) hratio (show 0 ≤ p - 1 by linarith)
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at h1
      have hhalf_pow : (1 / 2 : ℝ) ^ (p - 1) ≤ 1 / 2 := by
        have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (show 1 ≤ p - 1 by linarith)
        simpa using this
      exact le_trans h1 (mul_le_mul_of_nonneg_right hhalf_pow (Real.rpow_nonneg (abs_nonneg _) _))
    have hD0_ge : N / 4 ≤ |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| := by
      rw [habs0]
      calc N / 4 = (1 / 4 : ℝ) / (1 / N) := by field_simp [hN_pos.ne']
        _ ≤ Real.sin (Real.pi * N * t) / (1 / N) :=
            div_le_div_of_nonneg_right hsinN_ge (by positivity)
        _ ≤ Real.sin (Real.pi * N * t) / Real.sin (Real.pi * (((0 : ℕ) : ℝ) / N + t)) :=
            div_le_div_of_nonneg_left hsn0 hsd0 hsin0_le
    have hD0_pow : (N / 4) ^ (p - 1) ≤
        |symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) hD0_ge (by linarith)
    linarith
  have hcore_int : (1 / (8 * N)) * ((1 / 2 : ℝ) * (N / 4) ^ (p - 1)) ≤
      ∫ t in (1 / (8 * N))..(1 / (4 * N)),
        (|symDirichlet L (((0 : ℕ) : ℝ) / N + t)| ^ (p - 1) -
          |symDirichlet L (((1 : ℕ) : ℝ) / N + t)| ^ (p - 1)) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) h84
      (continuous_const.intervalIntegrable _ _) (hd_cont.intervalIntegrable _ _) hpt_core
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : 1 / (4 * N) - 1 / (8 * N) = 1 / (8 * N) := by
      field_simp [hN_pos.ne']; ring
    rwa [hlen] at hmono
  have halg : (1 / (8 * N)) * ((1 / 2 : ℝ) * (N / 4) ^ (p - 1)) =
      (1 / (16 * (4 : ℝ) ^ (p - 1))) * N ^ (p - 2) := by
    rw [Real.div_rpow hN_pos.le (by norm_num)]
    have hpow : N⁻¹ * N ^ (p - 1) = N ^ (p - 2) := by
      rw [← Real.rpow_neg_one N, ← Real.rpow_add hN_pos]; congr 1; ring
    calc 1 / (8 * N) * (1 / 2 * (N ^ (p - 1) / (4 : ℝ) ^ (p - 1)))
      _ = 1 / (16 * (4 : ℝ) ^ (p - 1)) * (N⁻¹ * N ^ (p - 1)) := by
          field_simp [hN_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne']
          ring
      _ = 1 / (16 * (4 : ℝ) ^ (p - 1)) * N ^ (p - 2) := by rw [hpow]
  linarith

/-- Positive lower bound on the signed $L^{p-1}$ Dirichlet integral
$\int_{-1/2}^{1/2} |D_L(w)|^{p-2} D_L(w)\,dw \ge c_p N^{p-2}$ for $p > 2$ and $L \ge 2$. -/
lemma signed_dirichlet_integral_ge {p : ℝ} (hp : 2 < p) (L : ℕ) (hL : 2 ≤ L) :
    let N : ℝ := 2 * (L : ℝ) + 1
    (1 / (8 * (4 : ℝ) ^ (p - 1))) * N ^ (p - 2) ≤
      ∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ (p - 2) * symDirichlet L w := by
  intro N
  have hN_ge : (5 : ℝ) ≤ N := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  let f : ℝ → ℝ := fun w ↦ |symDirichlet L w| ^ (p - 2) * symDirichlet L w
  have hf_cont : Continuous f :=
    ((continuous_symDirichlet L).abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      (continuous_symDirichlet L)
  have hf_even : ∀ w, f (-w) = f w := fun w ↦ by
    dsimp only [f]; rw [symDirichlet_even]
  rw [show (∫ w in (-1 / 2 : ℝ)..(1 / 2), |symDirichlet L w| ^ (p - 2) * symDirichlet L w) =
      2 * ∫ w in (0 : ℝ)..(1 / 2), f w from integral_even_symm hf_cont hf_even]
  let a : ℕ → ℝ := fun k ↦
    if k < L then ∫ t in (0 : ℝ)..(1 / N), |symDirichlet L ((k : ℝ) / N + t)| ^ (p - 1)
    else ∫ t in (0 : ℝ)..(1 / (2 * N)), |symDirichlet L ((L : ℝ) / N + t)| ^ (p - 1)
  have hf_on_lobe : ∀ (k : ℕ) (hk : k ≤ L) (t : ℝ), 0 < t →
      (k : ℝ) / N + t ≤ 1 / 2 → t ≤ 1 / N →
      f ((k : ℝ) / N + t) = (-1 : ℝ) ^ k * |symDirichlet L ((k : ℝ) / N + t)| ^ (p - 1) := by
    intro k hk t ht0 hhalf htN
    obtain ⟨hD, hsn, hsd⟩ := symDirichlet_lobe_sign hL hk ht0 hhalf htN
    have hq_nn : 0 ≤ Real.sin (Real.pi * N * t) / Real.sin (Real.pi * ((k : ℝ) / N + t)) :=
      div_nonneg hsn hsd.le
    have habs : |symDirichlet L ((k : ℝ) / N + t)| =
        Real.sin (Real.pi * N * t) / Real.sin (Real.pi * ((k : ℝ) / N + t)) := by
      rw [hD, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hq_nn]
    dsimp only [f]
    rw [habs, hD]
    set q := Real.sin (Real.pi * N * t) / Real.sin (Real.pi * ((k : ℝ) / N + t))
    by_cases hq0 : q = 0
    · rw [hq0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
    · calc q ^ (p - 2) * ((-1 : ℝ) ^ k * q)
        _ = (-1 : ℝ) ^ k * (q ^ (p - 2) * q) := by ring
        _ = (-1 : ℝ) ^ k * q ^ (p - 1) := by
            rw [← Real.rpow_add_one hq0, show p - 2 + 1 = p - 1 by ring]
  have hlobe_int : ∀ k < L,
      ∫ w in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), f w = (-1 : ℝ) ^ k * a k := by
    intro k hk
    have hshift := intervalIntegral.integral_comp_add_left (f := f) ((k : ℝ) / N)
      (a := (0 : ℝ)) (b := 1 / N)
    have h1 : (k : ℝ) / N + 0 = (k : ℝ) / N := add_zero _
    have h2 : (k : ℝ) / N + 1 / N = ((k + 1 : ℕ) : ℝ) / N := by
      push_cast; rw [add_div]
    rw [h1, h2] at hshift
    rw [← hshift]
    have hcongr : ∫ t in (0 : ℝ)..(1 / N), f ((k : ℝ) / N + t) =
        ∫ t in (0 : ℝ)..(1 / N), (-1 : ℝ) ^ k * |symDirichlet L ((k : ℝ) / N + t)| ^ (p - 1) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by positivity)] at ht
      have hhalf : (k : ℝ) / N + t ≤ 1 / 2 := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk
        have hstep : (k : ℝ) / N + t ≤ (L : ℝ) / N := by
          calc (k : ℝ) / N + t ≤ (k : ℝ) / N + 1 / N := by linarith [ht.2]
            _ = ((k + 1 : ℕ) : ℝ) / N := h2
            _ ≤ (L : ℝ) / N := div_le_div_of_nonneg_right hk1 hN_pos.le
        have hLN : (L : ℝ) / N ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hN_pos (by norm_num)]; dsimp only [N]; linarith
        exact le_trans hstep hLN
      exact hf_on_lobe k (Nat.le_of_lt hk) t ht.1 hhalf ht.2
    rw [hcongr, intervalIntegral.integral_const_mul]
    simp only [a, hk, ↓reduceIte]
  have hlast_int : ∫ w in ((L : ℝ) / N)..(1 / 2 : ℝ), f w = (-1 : ℝ) ^ L * a L := by
    have hshift := intervalIntegral.integral_comp_add_left (f := f) ((L : ℝ) / N)
      (a := (0 : ℝ)) (b := 1 / (2 * N))
    have h1 : (L : ℝ) / N + 0 = (L : ℝ) / N := add_zero _
    have h2 : (L : ℝ) / N + 1 / (2 * N) = 1 / 2 := by
      dsimp only [N]; field_simp [hN_pos.ne']
    rw [h1, h2] at hshift
    rw [← hshift]
    have hcongr : ∫ t in (0 : ℝ)..(1 / (2 * N)), f ((L : ℝ) / N + t) =
        ∫ t in (0 : ℝ)..(1 / (2 * N)),
          (-1 : ℝ) ^ L * |symDirichlet L ((L : ℝ) / N + t)| ^ (p - 1) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by positivity)] at ht
      have hhalf : (L : ℝ) / N + t ≤ 1 / 2 := by linarith [ht.2, h2]
      have htN : t ≤ 1 / N := le_trans ht.2 (by
        rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith)
      exact hf_on_lobe L le_rfl t ht.1 hhalf htN
    rw [hcongr, intervalIntegral.integral_const_mul]
    simp only [a, lt_irrefl, ↓reduceIte]
  have hsum_split : ∫ w in (0 : ℝ)..(1 / 2), f w =
      ∑ k ∈ Finset.range (L + 1), (-1 : ℝ) ^ k * a k := by
    have hpart : ∀ n : ℕ, n ≤ L →
        ∫ w in (0 : ℝ)..((n : ℝ) / N), f w =
          ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * a k := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm), ← hlobe_int m hm]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    rw [Finset.sum_range_succ, ← hpart L le_rfl, ← hlast_int]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have ha_nn : ∀ k < L + 1, 0 ≤ a k := fun k _ ↦ by
    dsimp only [a]
    split_ifs
    · exact intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _
    · exact intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _
  have ha_dec : ∀ k, k + 1 < L + 1 → a (k + 1) ≤ a k := by
    intro k hk
    have hkL : k < L := by omega
    have hc_k : ∀ c : ℝ, Continuous (fun t : ℝ ↦ |symDirichlet L (c + t)| ^ (p - 1)) := fun c ↦
      ((continuous_symDirichlet L).comp (continuous_const.add continuous_id)).abs.rpow_const
        fun _ ↦ Or.inr (by linarith)
    by_cases hk1 : k + 1 < L
    · simp only [a, hk1, hkL, ↓reduceIte]
      refine intervalIntegral.integral_mono_on (by positivity)
        ((hc_k _).intervalIntegrable 0 (1 / N)) ((hc_k _).intervalIntegrable 0 (1 / N))
        fun t ht ↦ ?_
      have hhalf : ((k + 1 : ℕ) : ℝ) / N + t ≤ 1 / 2 := by
        have hk2 : ((k + 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk1
        have hstep : ((k + 1 : ℕ) : ℝ) / N + t ≤ (L : ℝ) / N := by
          calc ((k + 1 : ℕ) : ℝ) / N + t ≤ ((k + 1 : ℕ) : ℝ) / N + 1 / N := by linarith [ht.2]
            _ = ((k + 2 : ℕ) : ℝ) / N := by push_cast; rw [add_div]; ring
            _ ≤ (L : ℝ) / N := div_le_div_of_nonneg_right hk2 hN_pos.le
        have hLN : (L : ℝ) / N ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hN_pos (by norm_num)]; dsimp only [N]; linarith
        exact le_trans hstep hLN
      exact symDirichlet_lobe_pointwise_dec hp hL hkL ht.1 hhalf ht.2
    · have hk_eq : k + 1 = L := by omega
      simp only [a, hk1, hkL, ↓reduceIte]
      have h12 : 1 / (2 * N) ≤ 1 / N := by
        rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith
      have hfirst : ∫ t in (0 : ℝ)..(1 / (2 * N)), |symDirichlet L ((L : ℝ) / N + t)| ^ (p - 1) ≤
          ∫ t in (0 : ℝ)..(1 / (2 * N)), |symDirichlet L ((k : ℝ) / N + t)| ^ (p - 1) := by
        refine intervalIntegral.integral_mono_on (by positivity)
          ((hc_k _).intervalIntegrable 0 (1 / (2 * N)))
          ((hc_k _).intervalIntegrable 0 (1 / (2 * N)))
          fun t ht ↦ ?_
        have hhalf : ((k + 1 : ℕ) : ℝ) / N + t ≤ 1 / 2 := by
          rw [hk_eq]
          have h2 : (L : ℝ) / N + 1 / (2 * N) = 1 / 2 := by
            dsimp only [N]; field_simp [hN_pos.ne']
          linarith [ht.2]
        have hle := symDirichlet_lobe_pointwise_dec hp hL hkL ht.1 hhalf (le_trans ht.2 h12)
        rwa [hk_eq] at hle
      have hsecond : ∫ t in (0 : ℝ)..(1 / (2 * N)), |symDirichlet L ((k : ℝ) / N + t)| ^ (p - 1) ≤
          ∫ t in (0 : ℝ)..(1 / N), |symDirichlet L ((k : ℝ) / N + t)| ^ (p - 1) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hc_k _).intervalIntegrable 0 (1 / (2 * N)))
          ((hc_k _).intervalIntegrable (1 / (2 * N)) (1 / N))]
        have hnn : 0 ≤ ∫ t in (1 / (2 * N))..(1 / N),
            |symDirichlet L ((k : ℝ) / N + t)| ^ (p - 1) :=
          intervalIntegral.integral_nonneg h12 fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        linarith
      exact le_trans hfirst hsecond
  have hge_a01 : a 0 - a 1 ≤ ∫ w in (0 : ℝ)..(1 / 2), f w := by
    rw [hsum_split]
    have hlen : L + 1 = (L - 1) + 2 := by omega
    rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : 0 ≤ ∑ i ∈ Finset.range (L - 1), (-1 : ℝ) ^ i * a (i + 2) :=
      alternating_sum_nonneg (L - 1) (fun i ↦ a (i + 2))
        (fun i hi ↦ ha_nn (i + 2) (by omega))
        (fun i hi ↦ ha_dec (i + 2) (by omega))
    have hsum_eq : (∑ x ∈ Finset.range (L - 1), (-1 : ℝ) ^ (x + 1 + 1) * a (x + 1 + 1)) =
        ∑ i ∈ Finset.range (L - 1), (-1 : ℝ) ^ i * a (i + 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ, pow_succ]; ring
    rw [hsum_eq, pow_zero, one_mul, pow_one, neg_one_mul]
    linarith
  have ha01_ge : (1 / (16 * (4 : ℝ) ^ (p - 1))) * N ^ (p - 2) ≤ a 0 - a 1 := by
    have h0L : 0 < L := by omega
    have h1L : 1 < L := by omega
    simp only [a, h0L, h1L, ↓reduceIte]
    exact symDirichlet_first_two_lobes_diff_ge hp hL
  have h216 : (1 / (8 * (4 : ℝ) ^ (p - 1))) * N ^ (p - 2) =
      2 * ((1 / (16 * (4 : ℝ) ^ (p - 1))) * N ^ (p - 2)) := by ring
  linarith

/-- Remainder-integral bound $\int_{-1/2}^{1/2} (|D_L(w)|^{p-2} + 1)\,dw = o(N^{p-2})$ for
$p > 2$ and $L \ge 2$. -/
lemma dirichlet_error_integral_le {p : ℝ} (hp : 2 < p) (L : ℕ) (hL : 2 ≤ L) :
    let N : ℝ := 2 * (L : ℝ) + 1
    ∫ w in (-1 / 2 : ℝ)..(1 / 2), (|symDirichlet L w| ^ (p - 2) + 1) ≤
      2 * N ^ (p - 5 / 2) + N ^ ((p - 2) / 2) + 1 := by
  intro N
  have hN_ge : (5 : ℝ) ≤ N := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hc : Continuous (fun w : ℝ ↦ |symDirichlet L w| ^ (p - 2)) :=
    (continuous_symDirichlet L).abs.rpow_const fun _ ↦ Or.inr (by linarith)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num,
    one_mul]
  rw [integral_even_symm hc (fun w ↦ by rw [symDirichlet_even])]
  let c : ℝ := N ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hN_pos _
  have hc_lt_half : c ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ N := by linarith
    have hsq : (2 : ℝ) ≤ N ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h4r : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast 2 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [h4r] at h
    dsimp only [c]
    rw [Real.rpow_neg hN_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hsq
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 c)
    (hc.intervalIntegrable c (1 / 2))]
  have h1 : ∫ w in (0 : ℝ)..c, |symDirichlet L w| ^ (p - 2) ≤ N ^ (p - 5 / 2) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hc_pos.le
      (hc.intervalIntegrable 0 c) (continuous_const.intervalIntegrable _ _) fun w _ ↦
        Real.rpow_le_rpow (abs_nonneg _) (abs_symDirichlet_le L w) (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have heq : c * N ^ (p - 2) = N ^ (p - 5 / 2) := by
      dsimp only [c]; rw [← Real.rpow_add hN_pos]; congr 1; ring
    rwa [heq] at hmono
  have h2 : ∫ w in c..(1 / 2 : ℝ), |symDirichlet L w| ^ (p - 2) ≤
      (1 / 2 : ℝ) * N ^ ((p - 2) / 2) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hc_lt_half
      (hc.intervalIntegrable c (1 / 2)) (continuous_const.intervalIntegrable _ _) fun w hw ↦ by
        have hw_pos : 0 < w := lt_of_lt_of_le hc_pos hw.1
        have hle : |symDirichlet L w| ≤ N ^ (1 / 2 : ℝ) := by
          calc |symDirichlet L w| ≤ 1 / (2 * w) := abs_symDirichlet_le_inv_two_mul L hw_pos hw.2
            _ ≤ 1 / c := one_div_le_one_div_of_le hc_pos (by linarith [hw.1])
            _ = N ^ (1 / 2 : ℝ) := by
                dsimp only [c]; rw [one_div, Real.rpow_neg hN_pos.le, inv_inv]
        have hpow := Real.rpow_le_rpow (abs_nonneg _) hle (show 0 ≤ p - 2 by linarith)
        rwa [← Real.rpow_mul hN_pos.le, show (1 / 2 : ℝ) * (p - 2) = (p - 2) / 2 by ring] at hpow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN_pos.le _))
  linarith

end DirichletKernel

end AddCircle
