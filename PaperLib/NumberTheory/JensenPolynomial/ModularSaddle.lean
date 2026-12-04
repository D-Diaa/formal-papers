module

public import PaperLib.NumberTheory.JensenPolynomial.LaplaceSaddle
public import PaperLib.NumberTheory.ModularForms.EtaPartition
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# Analytic Carrier and Minor-Arc Bounds for Weakly Holomorphic Modular Forms

This module defines the analytic carrier `UpperHalfPlane.IsWeaklyHolomorphicSL2Z` of weakly
holomorphic modular forms of real weight $k \in \mathbb{R}$ and polar order $m > 0$ on
$\mathrm{SL}_2(\mathbb{Z})$ with unitary multiplier system and real Fourier coefficients, proves
the cusp-remainder bound, the reality $\varepsilon_S \in \{1, -1\}$ of the $S$-multiplier, the
horizontal Cauchy--Fourier integral representation, and the fundamental-domain minor-arc bound, and
instantiates the carrier on the reciprocal Ramanujan discriminant $\Delta(\tau)^{-1}$.

## Main Definitions

* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z`: weakly holomorphic modular forms of real weight $k$ and
  polar order $m > 0$ on $\mathrm{SL}_2(\mathbb{Z})$ with unitary multiplier system and real
  Fourier expansion $f(\tau) = \sum_{n=0}^\infty c(n) e^{2\pi i (n - m)\tau}$ ($c(0) \neq 0$).
* `UpperHalfPlane.mkReIm`: constructive point $x + i y \in \mathbb{H}$ for $y > 0$.

## Main Results

* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.exists_norm_cusp_rem_le`: rapid exponential decay of the
  non-polar tail $f(\tau) - c(0) e^{-2\pi i m \tau}$ for $\mathrm{Im}(\tau) \ge 2$.
* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.exists_real_S_mul`: reality $\varepsilon_S \in \{1, -1\}$
  of the $S$-transformation multiplier.
* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.fourier_coeff_eq_intervalIntegral`: horizontal-line
  Fourier coefficient integral on $[-1/2, 1/2] + i y$.
* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.exists_norm_minor_arc_le`: exponential minor-arc bound
  $\|f(x + i y)\| \le C_{\mathcal{D}} \, y^{-|k|} \, e^{\pi m / y}$ on $y \le |x| \le 1/2$.
* `ModularForm.isWeaklyHolomorphicSL2Z_inv_discriminant`: concrete instantiation for
  $\Delta(\tau)^{-1}$ ($k = -12$, $m = 1$, $c = N_{\mathrm{YZ}}$).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Manifold MatrixGroups Modular ModularGroup Polynomial Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### 1. Carrier Definition, Cusp Remainder, and Reality of the $S$-Multiplier -/

/-- A function $f : \mathbb{H} \to \mathbb{C}$ is a **weakly holomorphic modular form on
$\mathrm{SL}_2(\mathbb{Z})$ with unitary multiplier system and real Fourier coefficients** of real
weight $k \in \mathbb{R}$, polar order $m > 0$, and coefficient sequence $c : \mathbb{N} \to
\mathbb{R}$ if:
1. $f$ is holomorphic on $\mathbb{H}$ (`MDiff f`);
2. $m > 0$ and the principal polar coefficient $c(0)$ is nonzero;
3. $\|f(\gamma \cdot \tau)\| = \|\mathrm{denom}(\gamma, \tau)\|^k \|f(\tau)\|$ for every
   $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ and $\tau \in \mathbb{H}$;
4. there exists a unit-modulus constant $\varepsilon_S \in \mathbb{C}$ (`‖ε_S‖ = 1`) such that
   $f(-1/\tau) = \varepsilon_S (-i \tau)^k f(\tau)$ on $\mathbb{H}$;
5. $f(\tau) = \sum_{n=0}^\infty c(n) e^{2\pi i (n - m)\tau}$ converges pointwise on $\mathbb{H}$. -/
structure IsWeaklyHolomorphicSL2Z (f : ℍ → ℂ) (k m : ℝ) (c : ℕ → ℝ) : Prop where
  mdiff : MDiff f
  pole_pos : 0 < m
  lead_ne_zero : c 0 ≠ 0
  norm_smul : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    ‖f (γ • τ)‖ = ‖UpperHalfPlane.denom γ τ‖ ^ k * ‖f τ‖
  exists_S_mul : ∃ ε_S : ℂ, ‖ε_S‖ = 1 ∧
    ∀ τ : ℍ, f (ModularGroup.S • τ) = ε_S * (-Complex.I * (τ : ℂ)) ^ (k : ℂ) * f τ
  hasSum_fourier : ∀ τ : ℍ,
    HasSum (fun n : ℕ ↦
      (c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) * (τ : ℂ))) (f τ)

/-- Constructive point $x + i y \in \mathbb{H}$ for $x \in \mathbb{R}$ and $y > 0$. -/
noncomputable def mkReIm (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩

@[simp]
theorem coe_mkReIm (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ((mkReIm x hy : ℍ) : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := rfl

@[simp]
theorem re_mkReIm (x : ℝ) {y : ℝ} (hy : 0 < y) : (mkReIm x hy).re = x := by
  change ((mkReIm x hy : ℂ)).re = x; simp

@[simp]
theorem im_mkReIm (x : ℝ) {y : ℝ} (hy : 0 < y) : (mkReIm x hy).im = y := by
  change ((mkReIm x hy : ℂ)).im = y; simp

private lemma norm_cexp_two_pi_I_mul (a x y : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ =
      Real.exp (-2 * Real.pi * a * y) := by
  rw [Complex.norm_exp]
  congr 1
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ((-2 * Real.pi * a * y : ℝ) : ℂ) + ((2 * Real.pi * a * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hre]; simp

private lemma exists_coeff_exp_bound {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ, |c r| * Real.exp (-2 * Real.pi * ((r : ℝ) - m) * y₀) ≤ B := by
  have hsum := hf.hasSum_fourier (mkReIm 0 hy₀)
  have htend := hsum.summable.tendsto_atTop_zero
  have hbdd := (tendsto_order.mp (tendsto_norm_zero.comp htend)).2 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbdd
  let M₀ : ℝ := ∑ r ∈ Finset.range N,
    |c r| * Real.exp (-2 * Real.pi * ((r : ℝ) - m) * y₀)
  refine ⟨max 1 M₀, by positivity, fun r ↦ ?_⟩
  by_cases hr : r < N
  · refine (Finset.single_le_sum (f := fun j ↦
        |c j| * Real.exp (-2 * Real.pi * ((j : ℝ) - m) * y₀))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hr)).trans (le_max_right _ _)
  · have h1 : ‖(c r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) - (m : ℂ)) *
        ((mkReIm 0 hy₀ : ℍ) : ℂ))‖ < 1 := hN r (by omega)
    rw [coe_mkReIm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ((r : ℂ) - (m : ℂ)) = (((r : ℝ) - m : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_two_pi_I_mul] at h1
    exact h1.le.trans (le_max_left _ _)

/-- **Exponential Cusp-Remainder Bound**:
for any `IsWeaklyHolomorphicSL2Z f k m c`, the subleading cusp remainder
`f τ - c 0 * exp(-2π i m τ)` (summing `r ≥ 1`, which includes subleading polar terms `1 ≤ r < m`
when `m > 1`) is bounded by `C_cusp * exp(2π (m - 1) τ.im)` for all `τ.im ≥ 2`, exponentially
smaller than the leading polar term `exp(2π m τ.im)` by `exp(-2π τ.im)` for every `m > 0`. -/
theorem IsWeaklyHolomorphicSL2Z.exists_norm_cusp_rem_le {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    ∃ C_cusp : ℝ, 0 ≤ C_cusp ∧ ∀ τ : ℍ, 2 ≤ τ.im →
      ‖f τ - (c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)))‖ ≤
        C_cusp * Real.exp (2 * Real.pi * (m - 1) * τ.im) := by
  obtain ⟨B, hB0, hB⟩ := exists_coeff_exp_bound hf one_pos
  let q : ℝ := Real.exp (-2 * Real.pi)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  let C_cusp : ℝ := B * Real.exp (-2 * Real.pi * (m - 1)) / (1 - q)
  refine ⟨C_cusp, div_nonneg (by positivity) (by linarith), fun τ hτ2 ↦ ?_⟩
  let term : ℕ → ℂ := fun n ↦
    (c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) * (τ : ℂ))
  have h0 : term 0 = (c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ))) := by
    dsimp [term]; congr 2; ring
  have htail : HasSum (fun j : ℕ ↦ term (j + 1)) (f τ - term 0) := by
    have hs := (hasSum_nat_add_iff' 1).mpr (hf.hasSum_fourier τ)
    rwa [Finset.sum_range_one] at hs
  rw [← h0, ← htail.tsum_eq]
  have htau_eq : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I := (Complex.re_add_im τ).symm
  have hgeom : Summable (fun j : ℕ ↦
      B * Real.exp (-2 * Real.pi * (m - 1)) * Real.exp (2 * Real.pi * (m - 1) * τ.im) * q ^ j) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left _
  refine (norm_tsum_le_tsum_norm htail.summable.norm).trans
    ((Summable.tsum_le_tsum (fun j ↦ ?_) htail.summable.norm hgeom).trans ?_)
  · dsimp [term]
    rw [htau_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (((j + 1 : ℕ) : ℂ) - (m : ℂ)) = ((((j + 1 : ℕ) : ℝ) - m : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_two_pi_I_mul]
    have hexp_le : -2 * Real.pi * (((j + 1 : ℕ) : ℝ) - m) * τ.im ≤
        -2 * Real.pi * (((j + 1 : ℕ) : ℝ) - m) * 1 +
          (-2 * Real.pi * (m - 1)) + 2 * Real.pi * (m - 1) * τ.im + (-2 * Real.pi) * (j : ℝ) := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hpi : 0 < Real.pi := Real.pi_pos
      have hprod : 0 ≤ Real.pi * (j : ℝ) * (τ.im - 2) :=
        mul_nonneg (mul_nonneg hpi.le hj0) (by linarith)
      push_cast
      linarith
    calc
      |c (j + 1)| * Real.exp (-2 * Real.pi * (((j + 1 : ℕ) : ℝ) - m) * τ.im)
        ≤ |c (j + 1)| * Real.exp (-2 * Real.pi * (((j + 1 : ℕ) : ℝ) - m) * 1 +
            (-2 * Real.pi * (m - 1)) + 2 * Real.pi * (m - 1) * τ.im + (-2 * Real.pi) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (abs_nonneg _)
      _ = (|c (j + 1)| * Real.exp (-2 * Real.pi * (((j + 1 : ℕ) : ℝ) - m) * 1)) *
            Real.exp (-2 * Real.pi * (m - 1)) *
            Real.exp (2 * Real.pi * (m - 1) * τ.im) * q ^ j := by
          dsimp [q]; rw [Real.exp_add, Real.exp_add, Real.exp_add, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ B * Real.exp (-2 * Real.pi * (m - 1)) *
            Real.exp (2 * Real.pi * (m - 1) * τ.im) * q ^ j := by
          gcongr; exact hB (j + 1)
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
    exact le_of_eq (by dsimp [C_cusp]; ring)

/-- Along the imaginary axis $\tau = i y$ ($y > 0$), $f(i y)$ is real-valued
(`(f (mkReIm 0 hy)).im = 0`). -/
theorem IsWeaklyHolomorphicSL2Z.im_mkReIm_zero {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) {y : ℝ} (hy : 0 < y) :
    (f (mkReIm 0 hy)).im = 0 := by
  have him := Complex.hasSum_im (hf.hasSum_fourier (mkReIm 0 hy))
  have hzero : (fun n : ℕ ↦
      ((c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
        ((mkReIm 0 hy : ℍ) : ℂ))).im) = fun _ ↦ (0 : ℝ) := by
    ext n
    change ((c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
      ((0 : ℝ) + (y : ℂ) * Complex.I))).im = 0
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)) *
        ((0 : ℝ) + (y : ℂ) * Complex.I) = ((-2 * Real.pi * ((n : ℝ) - m) * y : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [hzero] at him
  exact him.unique hasSum_zero

/-- **Reality of the $S$-Multiplier**:
for any `IsWeaklyHolomorphicSL2Z f k m c` (which has real Fourier coefficients and $c(0) \neq 0$),
the unitary $S$-multiplier $\varepsilon_S$ belongs to $\{1, -1\} \subset \mathbb{R}$. -/
theorem IsWeaklyHolomorphicSL2Z.exists_real_S_mul {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    ∃ s_S : ℝ, (s_S = 1 ∨ s_S = -1) ∧
      ∀ τ : ℍ, f (ModularGroup.S • τ) = (s_S : ℂ) * (-Complex.I * (τ : ℂ)) ^ (k : ℂ) * f τ := by
  obtain ⟨ε_S, hε_norm, hε_eq⟩ := hf.exists_S_mul
  obtain ⟨C_cusp, hC0, hC_cusp⟩ := hf.exists_norm_cusp_rem_le
  have hc0_pos : 0 < |c 0| := abs_pos.mpr hf.lead_ne_zero
  let y : ℝ := max 2 (1 + Real.log (2 * (C_cusp + 1) / |c 0|) / (2 * Real.pi))
  have hy2 : 2 ≤ y := le_max_left _ _
  have hy_pos : 0 < y := by linarith
  have hy_inv_pos : 0 < y⁻¹ := inv_pos.mpr hy_pos
  have hS_im : ModularGroup.S • mkReIm 0 hy_pos = mkReIm 0 hy_inv_pos := by
    ext
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, coe_mkReIm, coe_mkReIm]
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_inv]
    field_simp [hy_ne, Complex.I_ne_zero]
    rw [Complex.I_sq]
  have hf_ne : f (mkReIm 0 hy_pos) ≠ 0 := by
    intro hfz
    have hb := hC_cusp (mkReIm 0 hy_pos) (by simpa using hy2)
    rw [hfz, zero_sub, norm_neg, coe_mkReIm, im_mkReIm, Complex.ofReal_zero, zero_add,
      show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((y : ℂ) * Complex.I)) =
        ((2 * Real.pi * m * y : ℝ) : ℂ) by push_cast; ring_nf; rw [Complex.I_sq]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.ofReal_re] at hb
    have hly : Real.log (2 * (C_cusp + 1) / |c 0|) ≤ 2 * Real.pi * y - 2 * Real.pi := by
      have h1 : Real.log (2 * (C_cusp + 1) / |c 0|) / (2 * Real.pi) ≤ y - 1 := by
        linarith [le_max_right 2 (1 + Real.log (2 * (C_cusp + 1) / |c 0|) / (2 * Real.pi))]
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
      linarith
    have hexp_gt : 2 * (C_cusp + 1) / |c 0| ≤ Real.exp (2 * Real.pi * y) := by
      have hle := Real.exp_le_exp.mpr hly
      rw [Real.exp_log (by positivity)] at hle
      exact hle.trans (Real.exp_le_exp.mpr (by linarith [Real.pi_pos]))
    have hmul : C_cusp * Real.exp (2 * Real.pi * (m - 1) * y) <
        |c 0| * Real.exp (2 * Real.pi * m * y) := by
      have heq : Real.exp (2 * Real.pi * m * y) =
          Real.exp (2 * Real.pi * (m - 1) * y) * Real.exp (2 * Real.pi * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      have hcr : 2 * (C_cusp + 1) ≤ |c 0| * Real.exp (2 * Real.pi * y) := by
        have := (div_le_iff₀ hc0_pos).mp hexp_gt; linarith
      nlinarith [Real.exp_pos (2 * Real.pi * (m - 1) * y)]
    linarith
  have him_lhs := hf.im_mkReIm_zero hy_inv_pos
  have him_arg := hf.im_mkReIm_zero hy_pos
  have hre_ne : (f (mkReIm 0 hy_pos)).re ≠ 0 := by
    intro hr0
    exact hf_ne (Complex.ext hr0 him_arg)
  have hS_eval := hε_eq (mkReIm 0 hy_pos)
  rw [hS_im, coe_mkReIm, Complex.ofReal_zero, zero_add,
    show -Complex.I * ((y : ℂ) * Complex.I) = (y : ℂ) by ring_nf; rw [Complex.I_sq]; ring,
    ← Complex.ofReal_cpow hy_pos.le] at hS_eval
  have him_eq := congr_arg Complex.im hS_eval
  rw [him_lhs, Complex.mul_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, him_arg] at him_eq
  have him_prod : (ε_S.im * y ^ k) * (f (mkReIm 0 hy_pos)).re = 0 := by linarith
  have hyk_ne : y ^ k ≠ 0 := (Real.rpow_pos_of_pos hy_pos k).ne'
  have hε_im : ε_S.im = 0 := by
    rcases mul_eq_zero.mp (mul_eq_zero.mp him_prod |>.resolve_right hre_ne) with h1 | h2
    · exact h1
    · exact absurd h2 hyk_ne
  have hε_coe : ε_S = (ε_S.re : ℂ) := Complex.ext rfl hε_im
  have habs1 : |ε_S.re| = 1 := by
    rw [hε_coe, Complex.norm_real, Real.norm_eq_abs] at hε_norm
    exact hε_norm
  refine ⟨ε_S.re, eq_or_eq_neg_of_abs_eq habs1, fun τ ↦ by rw [← hε_coe]; exact hε_eq τ⟩

/-! ### 2. Horizontal Fourier Extraction and Fundamental-Domain Minor-Arc Bound -/

private lemma integral_cexp_two_pi_I_int (m : ℤ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ x ∈ uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
      have hd := (((Complex.hasDerivAt_exp (c * (x : ℂ))).comp x
        ((Complex.ofRealCLM.hasDerivAt).const_mul c)).div_const c)
      simpa [mul_one, mul_div_cancel_right₀ _ hc] using hd
    rw [show (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hper : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
      have hsplit : c * ((1 / 2 : ℝ) : ℂ) =
          c * ((-1 / 2 : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- **Horizontal Fourier Coefficient Integral**:
for any `IsWeaklyHolomorphicSL2Z f k m c`, height `y > 0`, and index `n : ℕ`,
`(c n : ℂ) = ∫ x in (-1/2)..(1/2), f (x + i y) * exp(-2π i (n - m) (x + i y))`. -/
theorem IsWeaklyHolomorphicSL2Z.fourier_coeff_eq_intervalIntegral
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ} (hf : IsWeaklyHolomorphicSL2Z f k m c)
    {y : ℝ} (hy : 0 < y) (n : ℕ) :
    (c n : ℂ) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      f (mkReIm x hy) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
          ((x : ℂ) + (y : ℂ) * Complex.I))) := by
  obtain ⟨B, hB0, hB⟩ := exists_coeff_exp_bound hf (half_pos hy)
  let q : ℝ := Real.exp (-Real.pi * y)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let I_int : ℂ := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    f (mkReIm x hy) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
        ((x : ℂ) + (y : ℂ) * Complex.I)))
  have hf_cont : Continuous (fun x : ℝ ↦ f (mkReIm x hy)) := by
    refine hf.mdiff.continuous.comp (UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_)
    change Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)
    fun_prop
  let C_bd : ℝ := B * Real.exp (Real.pi * m * y) / (1 - q) *
    Real.exp (2 * Real.pi * ((n : ℝ) - m) * y)
  suffices hzero : ‖I_int - (c n : ℂ)‖ = 0 from (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  refine le_antisymm ?_ (norm_nonneg _)
  have hlim : Tendsto (fun N : ℕ ↦ C_bd * q ^ (N + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).comp
      (tendsto_add_atTop_nat 1)).const_mul C_bd
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop n] with N hNn
  let term (r : ℕ) (x : ℝ) : ℂ :=
    (c r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) - (m : ℂ)) *
      ((x : ℂ) + (y : ℂ) * Complex.I))
  let phase (x : ℝ) : ℂ :=
    Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
      ((x : ℂ) + (y : ℂ) * Complex.I)))
  have hpart : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (∑ r ∈ Finset.range (N + 1), term r x * phase x) = (c n : ℂ) := by
    rw [intervalIntegral.integral_finsetSum (fun r _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _)]
    have heval : ∀ r ∈ Finset.range (N + 1),
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), term r x * phase x) =
          if r = n then (c n : ℂ) else 0 := by
      intro r _
      have hint_eq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), term r x * phase x) =
          ((c r : ℂ) * Complex.exp (-2 * Real.pi * (((r : ℝ) - (n : ℝ) : ℝ) : ℂ) * (y : ℂ))) *
            ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [term, phase]
        rw [mul_assoc (c r : ℂ), ← Complex.exp_add, mul_assoc (c r : ℂ), ← Complex.exp_add]
        congr 2; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hint_eq, integral_cexp_two_pi_I_int]
      by_cases hrn : r = n
      · subst hrn
        rw [sub_self, sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
          mul_one]
        simp only [↓reduceIte, mul_one]
      · have hne : ((r : ℤ) - (n : ℤ)) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hrn)
        simp only [hne, hrn, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl heval, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  have hint_sub : I_int - (c n : ℂ) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (f (mkReIm x hy) - ∑ r ∈ Finset.range (N + 1), term r x) * phase x := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ f (mkReIm x hy) * phase x)
        volume (-1 / 2) (1 / 2) :=
      (hf_cont.mul (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x : ℝ ↦ ∑ r ∈ Finset.range (N + 1), term r x * phase x)
        volume (-1 / 2) (1 / 2) := by
      have hfn : (∑ r ∈ Finset.range (N + 1), fun x : ℝ ↦ term r x * phase x) =
          fun x : ℝ ↦ ∑ r ∈ Finset.range (N + 1), term r x * phase x := by
        ext x; simp
      exact hfn ▸ IntervalIntegrable.sum (μ := volume) (a := -1 / 2) (b := 1 / 2)
        (Finset.range (N + 1)) (f := fun r x ↦ term r x * phase x) fun r _ ↦
          Continuous.intervalIntegrable (by fun_prop) (-1 / 2) (1 / 2)
    change (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (mkReIm x hy) * phase x) - (c n : ℂ) = _
    rw [← hpart, ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [sub_mul, Finset.sum_mul]
  rw [hint_sub]
  have hbd_x : ∀ x ∈ uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖(f (mkReIm x hy) - ∑ r ∈ Finset.range (N + 1), term r x) * phase x‖ ≤
        C_bd * q ^ (N + 1) := by
    intro x _
    have htail : HasSum (fun j : ℕ ↦ term (j + (N + 1)) x)
        (f (mkReIm x hy) - ∑ r ∈ Finset.range (N + 1), term r x) :=
      (hasSum_nat_add_iff' (N + 1)).mpr (hf.hasSum_fourier (mkReIm x hy))
    have hph : ‖phase x‖ = Real.exp (2 * Real.pi * ((n : ℝ) - m) * y) := by
      dsimp [phase]
      have hexp := norm_cexp_two_pi_I_mul (-((n : ℝ) - m)) x y
      convert hexp using 2
      · push_cast; ring_nf
      · ring
    rw [norm_mul, hph, ← htail.tsum_eq]
    have hgeom : Summable (fun j : ℕ ↦
        B * Real.exp (Real.pi * m * y) * q ^ (N + 1) * q ^ j) :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left _
    have hq_pow : ∀ r : ℕ, Real.exp ((-Real.pi * y) * (r : ℝ)) = q ^ r := fun r ↦ by
      dsimp [q]; rw [mul_comm, Real.exp_nat_mul]
    have hts : ‖∑' j : ℕ, term (j + (N + 1)) x‖ ≤
        B * Real.exp (Real.pi * m * y) / (1 - q) * q ^ (N + 1) := by
      refine (norm_tsum_le_tsum_norm htail.summable.norm).trans
        ((Summable.tsum_le_tsum (fun j ↦ ?_) htail.summable.norm hgeom).trans ?_)
      · dsimp [term]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (((j + (N + 1) : ℕ) : ℂ) - (m : ℂ)) =
            ((((j + (N + 1) : ℕ) : ℝ) - m : ℝ) : ℂ) by push_cast; ring,
          norm_cexp_two_pi_I_mul]
        have hexp_eq : -2 * Real.pi * (((j + (N + 1) : ℕ) : ℝ) - m) * y =
            -2 * Real.pi * (((j + (N + 1) : ℕ) : ℝ) - m) * (y / 2) + Real.pi * m * y +
              (-Real.pi * y) * ((N + 1 : ℕ) : ℝ) + (-Real.pi * y) * (j : ℝ) := by
          push_cast; ring
        rw [hexp_eq, Real.exp_add, Real.exp_add, Real.exp_add, hq_pow (N + 1), hq_pow j]
        calc
          |c (j + (N + 1))| * (Real.exp (-2 * Real.pi * (((j + (N + 1) : ℕ) : ℝ) - m) * (y / 2)) *
              Real.exp (Real.pi * m * y) * q ^ (N + 1) * q ^ j)
            = (|c (j + (N + 1))| *
                Real.exp (-2 * Real.pi * (((j + (N + 1) : ℕ) : ℝ) - m) * (y / 2))) *
              Real.exp (Real.pi * m * y) * q ^ (N + 1) * q ^ j := by ring
          _ ≤ B * Real.exp (Real.pi * m * y) * q ^ (N + 1) * q ^ j := by
              gcongr; exact hB (j + (N + 1))
      · rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
        exact le_of_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hts (Real.exp_pos _).le).trans_eq (by dsimp [C_bd]; ring)
  have hlen : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd_x).trans_eq
    (by rw [hlen, mul_one])

private lemma exists_norm_fd_le {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    ∃ C_fd : ℝ, 0 ≤ C_fd ∧ ∀ w ∈ 𝒟, ‖f w‖ ≤ C_fd * Real.exp (2 * Real.pi * m * w.im) := by
  obtain ⟨C_cusp, hC0, hC_cusp⟩ := hf.exists_norm_cusp_rem_le
  obtain ⟨M_tr, hM_tr⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain 2)
    |>.exists_bound_of_continuousOn hf.mdiff.continuous.continuousOn
  let C_fd : ℝ := max 0 M_tr + (|c 0| + C_cusp)
  have hC_fd_nn : 0 ≤ C_fd := by positivity
  refine ⟨C_fd, hC_fd_nn, fun w hw ↦ ?_⟩
  rcases le_or_gt w.im 2 with hw2 | hw2
  · have hw_tr : w ∈ ModularGroup.truncatedFundamentalDomain 2 := ⟨hw, hw2⟩
    have hb : ‖f w‖ ≤ max 0 M_tr := (hM_tr w hw_tr).trans (le_max_right 0 M_tr)
    have hexp1 : 1 ≤ Real.exp (2 * Real.pi * m * w.im) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity) hf.pole_pos.le) w.im_pos.le)
    calc
      ‖f w‖ ≤ C_fd * 1 := by dsimp [C_fd]; linarith [abs_nonneg (c 0)]
      _ ≤ C_fd * Real.exp (2 * Real.pi * m * w.im) :=
          mul_le_mul_of_nonneg_left hexp1 hC_fd_nn
  · have hb := hC_cusp w hw2.le
    have hlead : ‖(c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ)))‖ =
        |c 0| * Real.exp (2 * Real.pi * m * w.im) := by
      have hw_eq : (w : ℂ) = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      congr 1
      have hexp := norm_cexp_two_pi_I_mul (-m) w.re w.im
      convert hexp using 2
      · push_cast; ring_nf
      · ring
    have hexp_le : Real.exp (2 * Real.pi * (m - 1) * w.im) ≤
        Real.exp (2 * Real.pi * m * w.im) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, w.im_pos])
    have htri : ‖f w‖ ≤ ‖f w - (c 0 : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ)))‖ +
        ‖(c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ)))‖ := by
      simpa using norm_add_le
        (f w - (c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ))))
        ((c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ))))
    calc
      ‖f w‖ ≤ C_cusp * Real.exp (2 * Real.pi * m * w.im) +
          |c 0| * Real.exp (2 * Real.pi * m * w.im) := by
        linarith [mul_le_mul_of_nonneg_left hexp_le hC0]
      _ ≤ C_fd * Real.exp (2 * Real.pi * m * w.im) := by
        dsimp [C_fd]; nlinarith [Real.exp_pos (2 * Real.pi * m * w.im), le_max_left (0 : ℝ) M_tr]

/-- **Fundamental-Domain Minor-Arc Estimate**:
for any `IsWeaklyHolomorphicSL2Z f k m c`, there exists $C_{\mathcal{D}} \ge 0$ such that for all
$0 < y \le 1 / 4$ and $y \le |x| \le 1 / 2$,
$\|f(x + i y)\| \le C_{\mathcal{D}} \, y^{-|k|} \, e^{\pi m / y}$. -/
theorem IsWeaklyHolomorphicSL2Z.exists_norm_minor_arc_le {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    ∃ C_fd : ℝ, 0 ≤ C_fd ∧ ∀ {y x : ℝ} (hy : 0 < y),
      y ≤ 1 / 4 → y ≤ |x| → |x| ≤ 1 / 2 →
        ‖f (mkReIm x hy)‖ ≤ C_fd * y ^ (-|k|) * Real.exp (Real.pi * m / y) := by
  obtain ⟨C_fd, hC_fd_nn, hfd_bound⟩ := exists_norm_fd_le hf
  refine ⟨C_fd, hC_fd_nn, fun {y x} hy hy_q hyx hx_half ↦ ?_⟩
  let τ : ℍ := mkReIm x hy
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have him_ge : 3 ≤ 4 * (g • τ).im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
  have him_half : 1 / 2 ≤ (g • τ).im := by nlinarith [(g • τ).im_pos]
  have him_eq : (g • τ).im = y / Complex.normSq (UpperHalfPlane.denom g τ) := by
    simpa [τ] using ModularGroup.im_smul_eq_div_normSq (g := g) (z := τ)
  have hnsq_pos : 0 < Complex.normSq (UpperHalfPlane.denom g τ) :=
    Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero g τ)
  have hden_pos : 0 < ‖UpperHalfPlane.denom g τ‖ :=
    norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero g τ)
  have hnsq_eq : Complex.normSq (UpperHalfPlane.denom g τ) =
      ((g 1 0 : ℝ) * x + (g 1 1 : ℝ)) ^ 2 + (g 1 0 : ℝ) ^ 2 * y ^ 2 := by
    rw [ModularGroup.denom_apply, coe_mkReIm]
    have hc : (g 1 0 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + (g 1 1 : ℂ) =
        (((g 1 0 : ℝ) * x + (g 1 1 : ℝ) : ℝ) : ℂ) +
          (((g 1 0 : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hc, Complex.normSq_add_mul_I]; ring
  have hc_ne : g 1 0 ≠ 0 := by
    intro hc0
    have hd_ne : g 1 1 ≠ 0 := by
      intro hd0
      have hdet : (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := g.2
      rw [Matrix.det_fin_two, hc0, hd0] at hdet
      norm_num at hdet
    have hd_sq : (1 : ℝ) ≤ (g 1 1 : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hd_ne)
    have hnsq_ge1 : 1 ≤ Complex.normSq (UpperHalfPlane.denom g τ) := by
      rw [hnsq_eq, hc0]; simp only [Int.cast_zero, zero_mul, zero_add, zero_pow two_ne_zero,
        add_zero]; exact hd_sq
    have him_le_y : (g • τ).im ≤ y := by
      rw [him_eq]; exact div_le_self hy.le hnsq_ge1
    linarith
  have hnsq_ge_2y2 : 2 * y ^ 2 ≤ Complex.normSq (UpperHalfPlane.denom g τ) := by
    rw [hnsq_eq]
    by_cases hc2 : 2 ≤ |g 1 0|
    · have hc_sq : (4 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ |(g 1 0 : ℝ)| := by exact_mod_cast hc2
        nlinarith [sq_abs (g 1 0 : ℝ)]
      nlinarith [sq_nonneg ((g 1 0 : ℝ) * x + (g 1 1 : ℝ)), sq_nonneg y]
    · have hc_abs1 : |g 1 0| = 1 := by
        have h1 : 1 ≤ |g 1 0| := Int.one_le_abs hc_ne
        omega
      have hc_sq1 : (g 1 0 : ℝ) ^ 2 = 1 := by
        have h1 : |(g 1 0 : ℝ)| = 1 := by exact_mod_cast hc_abs1
        rw [← sq_abs, h1, one_pow]
      by_cases hd0 : g 1 1 = 0
      · rw [hd0, Int.cast_zero, add_zero, mul_pow, hc_sq1, one_mul, one_mul]
        have hx2 : y ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ hy.le hyx 2
        linarith
      · have hd_ge1 : (1 : ℝ) ≤ |(g 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hd0
        have hcx_le : |(g 1 0 : ℝ) * x| ≤ 1 / 2 := by
          rw [abs_mul, show |(g 1 0 : ℝ)| = 1 by exact_mod_cast hc_abs1, one_mul]
          exact hx_half
        have hlin_ge : 1 / 2 ≤ |(g 1 0 : ℝ) * x + (g 1 1 : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (g 1 1 : ℝ) (-((g 1 0 : ℝ) * x))
          rw [sub_neg_eq_add, abs_neg, add_comm] at this
          linarith
        have hsq_ge : 1 / 4 ≤ ((g 1 0 : ℝ) * x + (g 1 1 : ℝ)) ^ 2 := by
          rw [← sq_abs]; nlinarith
        nlinarith [sq_nonneg ((g 1 0 : ℝ) * y)]
  have him_le : (g • τ).im ≤ 1 / (2 * y) := by
    rw [him_eq, div_le_div_iff₀ hnsq_pos (by positivity)]
    nlinarith
  have hden_ge_y : y ≤ ‖UpperHalfPlane.denom g τ‖ := by
    have hsq : y ^ 2 ≤ ‖UpperHalfPlane.denom g τ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; linarith [sq_nonneg y]
    nlinarith [hden_pos]
  have hden_le_one : ‖UpperHalfPlane.denom g τ‖ ≤ 1 := by
    have hnsq_le1 : Complex.normSq (UpperHalfPlane.denom g τ) ≤ 1 := by
      have hh : 1 / 2 ≤ y / Complex.normSq (UpperHalfPlane.denom g τ) := him_eq ▸ him_half
      have hdiv := (le_div_iff₀ hnsq_pos).mp hh
      linarith
    rw [Complex.normSq_eq_norm_sq] at hnsq_le1
    nlinarith [hden_pos]
  have hden_pow_le : ‖UpperHalfPlane.denom g τ‖ ^ (-k) ≤ y ^ (-|k|) := by
    have hy1 : y ≤ 1 := by linarith
    rcases le_or_gt 0 k with hk0 | hk0
    · rw [abs_of_nonneg hk0]
      exact Real.rpow_le_rpow_of_nonpos hy hden_ge_y (by linarith)
    · have h1 : ‖UpperHalfPlane.denom g τ‖ ^ (-k) ≤ 1 :=
        Real.rpow_le_one hden_pos.le hden_le_one (by linarith)
      have h2 : 1 ≤ y ^ (-|k|) := by
        rw [Real.rpow_neg hy.le, one_le_inv₀ (Real.rpow_pos_of_pos hy |k|)]
        exact Real.rpow_le_one hy.le hy1 (abs_nonneg k)
      exact h1.trans h2
  have hsmul := hf.norm_smul g τ
  have hftau : ‖f τ‖ = ‖UpperHalfPlane.denom g τ‖ ^ (-k) * ‖f (g • τ)‖ := by
    rw [hsmul, ← mul_assoc, ← Real.rpow_add hden_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hftau]
  have hexp_le : Real.exp (2 * Real.pi * m * (g • τ).im) ≤ Real.exp (Real.pi * m / y) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left him_le
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hf.pole_pos.le)
    exact h1.trans_eq (by field_simp [hy.ne'])
  calc
    ‖UpperHalfPlane.denom g τ‖ ^ (-k) * ‖f (g • τ)‖
      ≤ y ^ (-|k|) * (C_fd * Real.exp (2 * Real.pi * m * (g • τ).im)) :=
        mul_le_mul hden_pow_le (hfd_bound (g • τ) hg) (norm_nonneg _)
          (Real.rpow_nonneg hy.le _)
    _ ≤ y ^ (-|k|) * (C_fd * Real.exp (Real.pi * m / y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC_fd_nn)
          (Real.rpow_nonneg hy.le _)
    _ = C_fd * y ^ (-|k|) * Real.exp (Real.pi * m / y) := by ring

end UpperHalfPlane

/-! ### 3. Concrete Instantiation on $\Delta(\tau)^{-1}$ -/

namespace ModularForm

/-- The reciprocal Ramanujan discriminant $\tau \mapsto \Delta(\tau)^{-1}$ is a weakly holomorphic
modular form of weight $-12$ and polar order $1$ on $\mathrm{SL}_2(\mathbb{Z})$ with Fourier
coefficients given by the K3 Yau--Zaslow counts `ModularForm.yauZaslowNat`. -/
theorem isWeaklyHolomorphicSL2Z_inv_discriminant :
    UpperHalfPlane.IsWeaklyHolomorphicSL2Z
      (fun τ : ℍ ↦ (discriminant τ)⁻¹) (-12) 1 (fun n ↦ (yauZaslowNat n : ℝ)) where
  mdiff := CuspForm.discriminant.holo'.inv discriminant_ne_zero
  pole_pos := one_pos
  lead_ne_zero := by simp
  norm_smul γ τ := by
    have hsl : ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] γ) τ = CuspForm.discriminant τ :=
      congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩) τ
    have h1 : discriminant (γ • τ) * UpperHalfPlane.denom γ τ ^ (-12 : ℤ) = discriminant τ := by
      simpa only [ModularForm.SL_slash_apply, CuspForm.coe_discriminant] using hsl
    have hnorm := congr_arg Norm.norm h1
    rw [norm_mul, norm_zpow, zpow_neg, zpow_ofNat] at hnorm
    have hden : 0 < ‖UpperHalfPlane.denom γ τ‖ :=
      norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ τ)
    have hΔ1 : 0 < ‖discriminant (γ • τ)‖ := norm_pos_iff.mpr (discriminant_ne_zero _)
    have hΔ2 : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr (discriminant_ne_zero _)
    rw [norm_inv, norm_inv, show (-12 : ℝ) = ((-12 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
      zpow_neg, zpow_ofNat]
    field_simp [hden.ne', hΔ1.ne', hΔ2.ne'] at hnorm ⊢
    linarith
  exists_S_mul := by
    refine ⟨1, norm_one, fun τ ↦ ?_⟩
    have hsl : ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.S) τ =
        CuspForm.discriminant τ :=
      congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩) τ
    have h1 : discriminant (ModularGroup.S • τ) * (τ : ℂ) ^ (-12 : ℤ) = discriminant τ := by
      simpa only [ModularForm.SL_slash_apply, CuspForm.coe_discriminant,
        ModularGroup.denom_S] using hsl
    have hI12 : (-Complex.I) ^ 12 = (1 : ℂ) := by
      have h4 : (-Complex.I) ^ 4 = (1 : ℂ) :=
        calc
          (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = 1 := by rw [Complex.I_sq]; norm_num
      rw [show (12 : ℕ) = 4 * 3 by rfl, pow_mul, h4, one_pow]
    have hcpow : (-Complex.I * (τ : ℂ)) ^ ((-12 : ℝ) : ℂ) = ((τ : ℂ) ^ (12 : ℕ))⁻¹ := by
      rw [show ((-12 : ℝ) : ℂ) = ((-12 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
        zpow_neg, zpow_ofNat, mul_pow, hI12, one_mul]
    rw [one_mul, hcpow]
    have hτ_ne : (τ : ℂ) ^ (12 : ℕ) ≠ 0 := pow_ne_zero 12 τ.ne_zero
    have hΔ1 : discriminant (ModularGroup.S • τ) ≠ 0 := discriminant_ne_zero _
    have hΔ2 : discriminant τ ≠ 0 := discriminant_ne_zero _
    rw [zpow_neg, zpow_ofNat] at h1
    field_simp [hτ_ne, hΔ1, hΔ2] at h1 ⊢
    linear_combination h1.symm
  hasSum_fourier τ := by
    have hs := hasSum_inv_discriminant_yauZaslow τ
    refine hs.congr_fun fun n ↦ ?_
    rw [Complex.ofReal_natCast, coe_yauZaslowNat_complex]
    congr 1
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_int_mul]
    congr 1; push_cast; ring

end ModularForm

end
