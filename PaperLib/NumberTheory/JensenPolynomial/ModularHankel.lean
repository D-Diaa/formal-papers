module

public import PaperLib.NumberTheory.JensenPolynomial.PolarGaussianSaddle

/-!
# All-Orders Hankel Saddle-Point Asymptotics for Weakly Holomorphic Modular Forms

This module combines the fundamental-domain minor-arc and cusp-remainder bounds of
`PaperLib.NumberTheory.JensenPolynomial.ModularSaddle` with the universal one-parameter polar
Gaussian saddle expansion of `PaperLib.NumberTheory.JensenPolynomial.PolarGaussianSaddle` to
establish the all-orders Rademacher--Petersson--Brisebarre--Philibert asymptotic expansion for the
Fourier coefficients $c(n)$ of any weakly holomorphic modular form
`UpperHalfPlane.IsWeaklyHolomorphicSL2Z f k m c` of real weight $k \in \mathbb{R}$ and polar order
$m > 0$ on $\mathrm{SL}_2(\mathbb{Z})$.

## Main Definitions

* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.sMultiplierSign`: canonical sign $s_S \in \{1, -1\}$ of
  the unitary $S$-transformation multiplier.
* `UpperHalfPlane.modularSaddlePrefactor`: leading saddle-point prefactor
  $$P_{k, m}(s_S, c_0; n) = s_S \, c_0 \, \frac{m^{(1 - 2k)/4}}{\sqrt{2}} \,
    (n - m)^{(2k - 3)/4} \, \exp\!\left(4\pi\sqrt{m(n - m)}\right).$$

## Main Results

* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.isBigO_fourier_coeff_hankel_asymp`: for every
  $M \in \mathbb{N}$,
  $$\frac{c(n)}{P_{k, m}(s_S, c(0); n)}
    - \sum_{w=0}^M \beta_w(k) \left(4\pi\sqrt{m(n - m)}\right)^{-w}
    = O\!\left((n - m)^{-(M + 1)/2}\right).$$
* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.tendsto_div_modularSaddlePrefactor`: leading asymptotic
  equivalence $c(n) / P_{k, m}(s_S, c(0); n) \to 1$ as $n \to \infty$.
* `ModularForm.tendsto_yauZaslowNat_div_modularSaddlePrefactor`: concrete intended-domain
  instantiation on $\Delta(\tau)^{-1}$.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Manifold MatrixGroups Modular ModularGroup Polynomial Real UpperHalfPlane

namespace UpperHalfPlane

/-! ### 1. Canonical $S$-Multiplier Sign and Saddle-Point Prefactor -/

/-- Canonical sign $s_S \in \{1, -1\}$ of the unitary $S$-transformation multiplier of a weakly
holomorphic modular form with real Fourier coefficients. -/
noncomputable def IsWeaklyHolomorphicSL2Z.sMultiplierSign {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) : ℝ :=
  hf.exists_real_S_mul.choose

/-- `hf.sMultiplierSign` belongs to `{1, -1}`. -/
theorem IsWeaklyHolomorphicSL2Z.sMultiplierSign_eq_one_or_neg_one
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ} (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    hf.sMultiplierSign = 1 ∨ hf.sMultiplierSign = -1 := by
  rw [sMultiplierSign]
  exact hf.exists_real_S_mul.choose_spec.1

/-- `hf.sMultiplierSign` is nonzero. -/
theorem IsWeaklyHolomorphicSL2Z.sMultiplierSign_ne_zero
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ} (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    hf.sMultiplierSign ≠ 0 := by
  rcases hf.sMultiplierSign_eq_one_or_neg_one with h | h <;> simp [h]

/-- $|s_S| = 1$. -/
@[simp]
theorem IsWeaklyHolomorphicSL2Z.abs_sMultiplierSign
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ} (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    |hf.sMultiplierSign| = 1 := by
  rcases hf.sMultiplierSign_eq_one_or_neg_one with h | h <;> simp [h]

/-- `f (S • τ) = s_S * (-i τ)^k * f τ` for all `τ ∈ ℍ`. -/
theorem IsWeaklyHolomorphicSL2Z.smul_S_eq_sMultiplierSign
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ} (hf : IsWeaklyHolomorphicSL2Z f k m c) (τ : ℍ) :
    f (ModularGroup.S • τ) =
      (hf.sMultiplierSign : ℂ) * (-Complex.I * (τ : ℂ)) ^ (k : ℂ) * f τ := by
  rw [sMultiplierSign]
  exact hf.exists_real_S_mul.choose_spec.2 τ

/-- Inverted $S$-transformation identity:
$f(\tau) = s_S \, (-i \tau)^{-k} \, f(S \cdot \tau)$ for every $\tau \in \mathbb{H}$. -/
theorem IsWeaklyHolomorphicSL2Z.apply_eq_sMultiplierSign_mul_smul_S
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ} (hf : IsWeaklyHolomorphicSL2Z f k m c) (τ : ℍ) :
    f τ = (hf.sMultiplierSign : ℂ) * (-Complex.I * (τ : ℂ)) ^ (-(k : ℂ)) *
      f (ModularGroup.S • τ) := by
  have hS := hf.smul_S_eq_sMultiplierSign τ
  have hs_sq : (hf.sMultiplierSign : ℂ) * (hf.sMultiplierSign : ℂ) = 1 := by
    rcases hf.sMultiplierSign_eq_one_or_neg_one with h | h <;> simp [h]
  have hw_ne : -Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero
  have hc_mul : (-Complex.I * (τ : ℂ)) ^ (-(k : ℂ)) * (-Complex.I * (τ : ℂ)) ^ (k : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hw_ne, neg_add_cancel, Complex.cpow_zero]
  rw [hS]
  calc
    f τ = ((hf.sMultiplierSign : ℂ) * (hf.sMultiplierSign : ℂ)) *
        ((-Complex.I * (τ : ℂ)) ^ (-(k : ℂ)) * (-Complex.I * (τ : ℂ)) ^ (k : ℂ)) * f τ := by
      rw [hs_sq, hc_mul, one_mul, one_mul]
    _ = _ := by ring

/-- Leading Rademacher--Petersson--Brisebarre--Philibert saddle-point prefactor
$$P_{k, m}(s_S, c_0; n) = s_S \, c_0 \, \frac{m^{(1 - 2k)/4}}{\sqrt{2}} \,
  (n - m)^{(2k - 3)/4} \, \exp\!\left(4\pi\sqrt{m(n - m)}\right).$$ -/
noncomputable def modularSaddlePrefactor (k m s_S c₀ : ℝ) (n : ℕ) : ℝ :=
  s_S * c₀ * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) *
    ((n : ℝ) - m) ^ ((2 * k - 3) / 4) *
    Real.exp (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m)))

/-- Definitional unfolding of `UpperHalfPlane.modularSaddlePrefactor`. -/
theorem modularSaddlePrefactor_def (k m s_S c₀ : ℝ) (n : ℕ) :
    modularSaddlePrefactor k m s_S c₀ n =
      s_S * c₀ * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) *
        ((n : ℝ) - m) ^ ((2 * k - 3) / 4) *
        Real.exp (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) := by
  rw [modularSaddlePrefactor]

/-- For $m > 0$, $s_S \neq 0$, $c_0 \neq 0$, and $m < n$, `modularSaddlePrefactor` is nonzero. -/
theorem modularSaddlePrefactor_ne_zero {k m s_S c₀ : ℝ} {n : ℕ}
    (hm : 0 < m) (hs : s_S ≠ 0) (hc₀ : c₀ ≠ 0) (hnm : m < (n : ℝ)) :
    modularSaddlePrefactor k m s_S c₀ n ≠ 0 := by
  unfold modularSaddlePrefactor
  have h1 : m ^ ((1 - 2 * k) / 4) / Real.sqrt 2 ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hm _).ne' (Real.sqrt_pos.mpr two_pos).ne'
  have h2 : ((n : ℝ) - m) ^ ((2 * k - 3) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos (sub_pos.mpr hnm) _).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs hc₀) h1) h2) (Real.exp_pos _).ne'

/-! ### 2. Polar Major-Arc Rescaling to $J_k(\varepsilon_n)$ -/

private lemma div_saddle_y_eq {m : ℝ} {n : ℕ} (hm : 0 < m) (hnm : m < (n : ℝ)) :
    m / Real.sqrt (m / ((n : ℝ) - m)) = Real.sqrt (m * ((n : ℝ) - m)) := by
  have hsub_pos : 0 < (n : ℝ) - m := sub_pos.mpr hnm
  set y : ℝ := Real.sqrt (m / ((n : ℝ) - m))
  have hy : 0 < y := Real.sqrt_pos.mpr (div_pos hm hsub_pos)
  rw [div_eq_iff hy.ne']
  have h1 : y ^ 2 = m / ((n : ℝ) - m) := Real.sq_sqrt (div_nonneg hm.le hsub_pos.le)
  have h2 : (Real.sqrt (m * ((n : ℝ) - m)) * y) ^ 2 = m ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hm.le hsub_pos.le), h1]
    field_simp [hsub_pos.ne']
  nlinarith [mul_pos (Real.sqrt_pos.mpr (mul_pos hm hsub_pos)) hy]

private lemma cpow_ofReal_mul {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z ≠ 0) (k : ℝ) :
    ((y : ℂ) * z) ^ (-(k : ℂ)) = ((y ^ (-k) : ℝ) : ℂ) * z ^ (-(k : ℂ)) := by
  have hyz : (y : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') hz
  rw [Complex.cpow_def_of_ne_zero hyz, Complex.cpow_def_of_ne_zero hz,
    Complex.log_ofReal_mul hy hz, add_mul, Complex.exp_add, Real.rpow_def_of_pos hy,
    Complex.ofReal_exp]
  congr 2; push_cast; ring

private lemma polar_arc_integrand_eq (k m s_S c₀ : ℝ) {n : ℕ}
    (hm : 0 < m) (hnm : m < (n : ℝ)) (u : ℝ) :
    let y : ℝ := Real.sqrt (m / ((n : ℝ) - m))
    let μ : ℝ := Real.sqrt (m * ((n : ℝ) - m))
    let ε : ℝ := (4 * Real.pi * μ) ^ (-(1 / 2 : ℝ))
    have hy : 0 < y := Real.sqrt_pos.mpr (div_pos hm (sub_pos.mpr hnm))
    (s_S : ℂ) * (-Complex.I * ((mkReIm (y * ε * u) hy : ℍ) : ℂ)) ^ (-(k : ℂ)) *
        ((c₀ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
          ((ModularGroup.S • mkReIm (y * ε * u) hy : ℍ) : ℂ)))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
          (((y * ε * u : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      ((s_S * c₀ * y ^ (-k) * Real.exp (4 * Real.pi * μ) : ℝ) : ℂ) *
        polarGaussianIntegrand k ε u := by
  intro y μ ε hy
  have hsub_pos : 0 < (n : ℝ) - m := sub_pos.mpr hnm
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (mul_pos hm hsub_pos)
  have h4πμ_ε2 : 4 * Real.pi * μ * ε ^ 2 = 1 := by
    dsimp [ε]
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity : 0 ≤ 4 * Real.pi * μ),
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      mul_inv_cancel₀ (by positivity)]
  have hmy : m / y = μ := div_saddle_y_eq hm hnm
  have hnmy : ((n : ℝ) - m) * y = μ := by
    have h1 : y ^ 2 = m / ((n : ℝ) - m) := Real.sq_sqrt (div_nonneg hm.le hsub_pos.le)
    have h2 : (((n : ℝ) - m) * y) ^ 2 = m * ((n : ℝ) - m) := by
      rw [mul_pow, h1]; field_simp [hsub_pos.ne']
    nlinarith [Real.sq_sqrt (mul_nonneg hm.le hsub_pos.le), mul_pos hsub_pos hy, hμ_pos]
  let w : ℂ := 1 - Complex.I * (ε : ℂ) * (u : ℂ)
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have := congr_arg Complex.re h0; dsimp [w] at this; simp at this
  have hτ_eq : (((y * ε * u : ℝ) : ℂ) + (y : ℂ) * Complex.I) = Complex.I * (y : ℂ) * w := by
    dsimp [w]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hneg_I_τ : -Complex.I * ((mkReIm (y * ε * u) hy : ℍ) : ℂ) = (y : ℂ) * w := by
    rw [coe_mkReIm, hτ_eq]; ring_nf; rw [Complex.I_sq]; ring
  have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hS_τ : ((ModularGroup.S • mkReIm (y * ε * u) hy : ℍ) : ℂ) =
      Complex.I / ((y : ℂ) * w) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, coe_mkReIm, hτ_eq]
    field_simp [hy_c, hw_ne, Complex.I_ne_zero]; rw [Complex.I_sq]
  have hphase_eq : -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (Complex.I / ((y : ℂ) * w))) +
      -(2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)) * (Complex.I * (y : ℂ) * w)) =
      ((4 * Real.pi * μ : ℝ) : ℂ) + -((u : ℂ) ^ 2 / (2 * w)) := by
    have hm_eq : (m : ℂ) = ((μ * y : ℝ) : ℂ) := by
      congr 1; rw [← hmy, div_mul_cancel₀ _ hy.ne']
    have hnmy_c : (((n : ℝ) - m : ℝ) : ℂ) * (y : ℂ) = (μ : ℂ) := by
      rw [← Complex.ofReal_mul, hnmy]
    have hε2_c : (2 : ℂ) * (Real.pi : ℂ) * (μ : ℂ) * (ε : ℂ) ^ 2 = (1 / 2 : ℂ) := by
      have hhalf : 2 * Real.pi * μ * ε ^ 2 = 1 / 2 := by linarith [h4πμ_ε2]
      simpa using congr_arg (Complex.ofReal : ℝ → ℂ) hhalf
    rw [show (n : ℂ) - (m : ℂ) = (((n : ℝ) - m : ℝ) : ℂ) by push_cast; ring]
    have h1 : -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (Complex.I / ((y : ℂ) * w))) =
        2 * (Real.pi : ℂ) * (μ : ℂ) / w := by
      rw [hm_eq]; push_cast; field_simp [hy_c, hw_ne]; ring_nf; rw [Complex.I_sq]; ring
    have h2 : -(2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) - m : ℝ) : ℂ) *
        (Complex.I * (y : ℂ) * w)) = 2 * (Real.pi : ℂ) * (μ : ℂ) * w :=
      calc
        -(2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) - m : ℝ) : ℂ) * (Complex.I * (y : ℂ) * w))
          = -(2 * (Real.pi : ℂ) * (Complex.I ^ 2) * ((((n : ℝ) - m : ℝ) : ℂ) * (y : ℂ)) * w) := by
            ring
        _ = 2 * (Real.pi : ℂ) * (μ : ℂ) * w := by rw [Complex.I_sq, hnmy_c]; ring
    have hw_sum : 2 * (Real.pi : ℂ) * (μ : ℂ) / w + 2 * (Real.pi : ℂ) * (μ : ℂ) * w =
        4 * (Real.pi : ℂ) * (μ : ℂ) +
          (2 * (Real.pi : ℂ) * (μ : ℂ) * (ε : ℂ) ^ 2) * (-(u : ℂ) ^ 2 / w) := by
      have hw_ne' : (1 : ℂ) - Complex.I * (ε : ℂ) * (u : ℂ) ≠ 0 := hw_ne
      dsimp [w]; field_simp [hw_ne']; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, h2, hw_sum, hε2_c]; push_cast; field_simp [hw_ne]
  rw [hneg_I_τ, cpow_ofReal_mul hy hw_ne k, hS_τ, polarGaussianIntegrand_def]
  have hexp_mul : Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (Complex.I / ((y : ℂ) * w)))) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
        (((y * ε * u : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      ((Real.exp (4 * Real.pi * μ) : ℝ) : ℂ) * Complex.exp (-((u : ℂ) ^ 2 / (2 * w))) := by
    rw [hτ_eq, ← Complex.exp_add, hphase_eq, Complex.exp_add, Complex.ofReal_exp]
  calc
    (s_S : ℂ) * (((y ^ (-k) : ℝ) : ℂ) * w ^ (-(k : ℂ))) *
        ((c₀ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
          (Complex.I / ((y : ℂ) * w))))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
          (((y * ε * u : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      = (s_S : ℂ) * (c₀ : ℂ) * ((y ^ (-k) : ℝ) : ℂ) * w ^ (-(k : ℂ)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (Complex.I / ((y : ℂ) * w)))) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
              (((y * ε * u : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) := by ring
    _ = _ := by rw [hexp_mul]; dsimp [w]; push_cast; ring

private lemma polar_arc_eq_polarGaussianInt (k m s_S c₀ : ℝ) {n : ℕ}
    (hm : 0 < m) (hnm : m < (n : ℝ)) :
    let y : ℝ := Real.sqrt (m / ((n : ℝ) - m))
    let ε : ℝ := (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) ^ (-(1 / 2 : ℝ))
    have hy : 0 < y := Real.sqrt_pos.mpr (div_pos hm (sub_pos.mpr hnm))
    (∫ x in (-y)..y,
      (s_S : ℂ) * (-Complex.I * ((mkReIm x hy : ℍ) : ℂ)) ^ (-(k : ℂ)) *
        ((c₀ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
          ((ModularGroup.S • mkReIm x hy : ℍ) : ℂ)))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
          ((x : ℂ) + (y : ℂ) * Complex.I)))) =
      (modularSaddlePrefactor k m s_S c₀ n : ℂ) * polarGaussianInt k ε := by
  intro y ε hy
  have hsub_pos : 0 < (n : ℝ) - m := sub_pos.mpr hnm
  set μ : ℝ := Real.sqrt (m * ((n : ℝ) - m))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hyε_pos : 0 < y * ε := mul_pos hy hε_pos
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ ↦
      (s_S : ℂ) * (-Complex.I * ((mkReIm x hy : ℍ) : ℂ)) ^ (-(k : ℂ)) *
        ((c₀ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
          ((ModularGroup.S • mkReIm x hy : ℍ) : ℂ)))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
          ((x : ℂ) + (y : ℂ) * Complex.I))))
    (a := -1 / ε) (b := 1 / ε) hyε_pos.ne'
  rw [Complex.real_smul, show y * ε * (-1 / ε) = -y by field_simp [hε_pos.ne'],
    show y * ε * (1 / ε) = y by field_simp [hε_pos.ne']] at hcomp
  have hint_eq : (∫ x in (-y)..y,
      (s_S : ℂ) * (-Complex.I * ((mkReIm x hy : ℍ) : ℂ)) ^ (-(k : ℂ)) *
        ((c₀ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
          ((ModularGroup.S • mkReIm x hy : ℍ) : ℂ)))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
          ((x : ℂ) + (y : ℂ) * Complex.I)))) =
      ((y * ε : ℝ) : ℂ) * ∫ u in (-1 / ε)..(1 / ε),
        ((s_S * c₀ * y ^ (-k) * Real.exp (4 * Real.pi * μ) : ℝ) : ℂ) *
          polarGaussianIntegrand k ε u := by
    have hc := congr_arg (fun z : ℂ ↦ ((y * ε : ℝ) : ℂ) * z) hcomp.symm
    rw [← mul_assoc, Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hyε_pos.ne'), one_mul] at hc
    rw [hc]
    congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ polar_arc_integrand_eq k m s_S c₀ hm hnm u
  rw [hint_eq, intervalIntegral.integral_const_mul, polarGaussianInt_def,
    modularSaddlePrefactor_def]
  have hpref_re : y * ε * y ^ (-k) * Real.sqrt (2 * Real.pi) =
      (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) * ((n : ℝ) - m) ^ ((2 * k - 3) / 4) := by
    have hy_rpow : y = m ^ (1 / 2 : ℝ) * ((n : ℝ) - m) ^ (-(1 / 2 : ℝ)) := by
      dsimp [y]
      rw [Real.sqrt_eq_rpow, Real.div_rpow hm.le hsub_pos.le, Real.rpow_neg hsub_pos.le,
        div_eq_mul_inv]
    have hε_rpow : ε * Real.sqrt (2 * Real.pi) =
        (Real.sqrt 2)⁻¹ * m ^ (-(1 / 4 : ℝ)) * ((n : ℝ) - m) ^ (-(1 / 4 : ℝ)) := by
      dsimp [ε, μ]
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow (m * ((n : ℝ) - m)),
        ← Real.rpow_mul (mul_nonneg hm.le hsub_pos.le),
        show (1 / 2 : ℝ) * -(1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num,
        Real.mul_rpow hm.le hsub_pos.le,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
        ← Real.sqrt_eq_rpow (4 * Real.pi),
        show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring,
        Real.sqrt_mul two_pos.le, mul_inv]
      have hs2π : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs2π]
    have hy1k : y * y ^ (-k) = m ^ ((1 - k) / 2) * ((n : ℝ) - m) ^ ((k - 1) / 2) := by
      rw [show y * y ^ (-k) = y ^ (1 : ℝ) * y ^ (-k) by rw [Real.rpow_one],
        ← Real.rpow_add hy, hy_rpow,
        Real.mul_rpow (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hsub_pos.le _),
        ← Real.rpow_mul hm.le, ← Real.rpow_mul hsub_pos.le]
      congr 1 <;> congr 1 <;> ring
    calc
      y * ε * y ^ (-k) * Real.sqrt (2 * Real.pi)
        = (y * y ^ (-k)) * (ε * Real.sqrt (2 * Real.pi)) := by ring
      _ = (m ^ ((1 - k) / 2) * m ^ (-(1 / 4 : ℝ))) * (Real.sqrt 2)⁻¹ *
            (((n : ℝ) - m) ^ ((k - 1) / 2) * ((n : ℝ) - m) ^ (-(1 / 4 : ℝ))) := by
          rw [hy1k, hε_rpow]; ring
      _ = (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) * ((n : ℝ) - m) ^ ((2 * k - 3) / 4) := by
          rw [← Real.rpow_add hm, ← Real.rpow_add hsub_pos, div_eq_mul_inv]
          congr 2 <;> congr 1 <;> ring
  have hsq_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  calc
    ((y * ε : ℝ) : ℂ) *
        (((s_S * c₀ * y ^ (-k) * Real.exp (4 * Real.pi * μ) : ℝ) : ℂ) *
          ∫ u in (-1 / ε)..(1 / ε), polarGaussianIntegrand k ε u)
      = (((s_S * c₀ * (y * ε * y ^ (-k) * Real.sqrt (2 * Real.pi)) *
            Real.exp (4 * Real.pi * μ) : ℝ) : ℂ)) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            ∫ u in (-1 / ε)..(1 / ε), polarGaussianIntegrand k ε u) := by
        push_cast; field_simp [hsq_ne]
    _ = _ := by rw [hpref_re]; dsimp [μ]; push_cast; ring

/-! ### 3. Exponential Remainder Bounds on the Major Cusp Tail and Minor Arc -/

private lemma norm_fourier_phase_saddle {m : ℝ} {n : ℕ} (hm : 0 < m) (hnm : m < (n : ℝ))
    (x : ℝ) :
    let y : ℝ := Real.sqrt (m / ((n : ℝ) - m))
    let μ : ℝ := Real.sqrt (m * ((n : ℝ) - m))
    ‖Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
        ((x : ℂ) + (y : ℂ) * Complex.I)))‖ = Real.exp (2 * Real.pi * μ) := by
  intro y μ
  have hsub_pos : 0 < (n : ℝ) - m := sub_pos.mpr hnm
  have hy : 0 < y := Real.sqrt_pos.mpr (div_pos hm hsub_pos)
  have hnmy : ((n : ℝ) - m) * y = μ := by
    have h1 : y ^ 2 = m / ((n : ℝ) - m) := Real.sq_sqrt (div_nonneg hm.le hsub_pos.le)
    have h2 : (((n : ℝ) - m) * y) ^ 2 = m * ((n : ℝ) - m) := by
      rw [mul_pow, h1]; field_simp [hsub_pos.ne']
    nlinarith [Real.sq_sqrt (mul_nonneg hm.le hsub_pos.le), mul_pos hsub_pos hy,
      Real.sqrt_pos.mpr (mul_pos hm hsub_pos)]
  rw [Complex.norm_exp]; congr 1
  have hc : -(2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)) *
      ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ((2 * Real.pi * (((n : ℝ) - m) * y) : ℝ) : ℂ) +
        ((-2 * Real.pi * ((n : ℝ) - m) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hc, hnmy]; simp

private lemma norm_major_arc_cusp_pt_le {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) {C_cusp : ℝ} (hCc0 : 0 ≤ C_cusp)
    (hC_cusp : ∀ τ : ℍ, 2 ≤ τ.im →
      ‖f τ - (c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ)))‖ ≤
        C_cusp * Real.exp (2 * Real.pi * (m - 1) * τ.im))
    {n : ℕ} (hnm : m < (n : ℝ))
    (hy_q : Real.sqrt (m / ((n : ℝ) - m)) ≤ 1 / 4) :
    let y : ℝ := Real.sqrt (m / ((n : ℝ) - m))
    let μ : ℝ := Real.sqrt (m * ((n : ℝ) - m))
    have hy : 0 < y := Real.sqrt_pos.mpr (div_pos hf.pole_pos (sub_pos.mpr hnm))
    ∀ x ∈ uIoc (-y) y,
      ‖f (mkReIm x hy) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
            ((x : ℂ) + (y : ℂ) * Complex.I))) -
        (hf.sMultiplierSign : ℂ) * (-Complex.I * ((mkReIm x hy : ℍ) : ℂ)) ^ (-(k : ℂ)) *
          ((c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
            ((ModularGroup.S • mkReIm x hy : ℍ) : ℂ)))) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
            ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        (2 : ℝ) ^ |k| * C_cusp * y ^ (-|k|) *
          Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi / y) := by
  intro y μ hy x hx
  have hm := hf.pole_pos
  have hsub_pos : 0 < (n : ℝ) - m := sub_pos.mpr hnm
  have hy_q' : y ≤ 1 / 4 := hy_q
  have hy1 : y ≤ 1 := by linarith
  have hmy : m / y = μ := div_saddle_y_eq hm hnm
  rw [uIoc_of_le (by linarith)] at hx
  have hx_abs : |x| ≤ y := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hx2 : x ^ 2 ≤ y ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
  let τ : ℍ := mkReIm x hy
  have him_S : (ModularGroup.S • τ).im = y / (x ^ 2 + y ^ 2) := by
    have h1 := ModularGroup.im_smul_eq_div_normSq (g := ModularGroup.S) (z := τ)
    rw [ModularGroup.denom_S, coe_mkReIm, Complex.normSq_add_mul_I] at h1
    simpa [τ] using h1
  have him_S_lo : 1 / (2 * y) ≤ (ModularGroup.S • τ).im := by
    rw [him_S, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have him_S_hi : (ModularGroup.S • τ).im ≤ 1 / y := by
    rw [him_S, div_le_div_iff₀ (by positivity) hy]; nlinarith [sq_nonneg x]
  have him_S_ge2 : 2 ≤ (ModularGroup.S • τ).im :=
    ((le_div_iff₀ (by positivity : 0 < 2 * y)).mpr (by linarith)).trans him_S_lo
  rw [hf.apply_eq_sMultiplierSign_mul_smul_S τ, ← sub_mul, ← mul_sub,
    norm_mul, norm_mul, norm_mul, norm_fourier_phase_saddle hm hnm x,
    Complex.norm_real, Real.norm_eq_abs, hf.abs_sMultiplierSign, one_mul]
  have hcpow_bd : ‖(-Complex.I * (τ : ℂ)) ^ (-(k : ℂ))‖ ≤ (2 : ℝ) ^ |k| * y ^ (-|k|) := by
    have hw_eq : -Complex.I * (τ : ℂ) = (y : ℂ) * (1 - Complex.I * ((x / y : ℝ) : ℂ)) := by
      change -Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) = _
      push_cast; field_simp [hy.ne']; ring_nf; rw [Complex.I_sq]; ring
    have hw_ne : 1 - Complex.I * ((x / y : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.re h0; simp at this
    rw [hw_eq, cpow_ofReal_mul hy hw_ne k, norm_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg hy.le _),
      show -(k : ℂ) = ((-k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
    have hxy_sq : (x / y) ^ 2 ≤ 1 := by rw [div_pow, div_le_one (by positivity)]; exact hx2
    have hwn : ‖1 - Complex.I * ((x / y : ℝ) : ℂ)‖ = Real.sqrt (1 + (x / y) ^ 2) := by
      have hc : (1 : ℂ) - Complex.I * ((x / y : ℝ) : ℂ) =
          (1 : ℂ) + ((-(x / y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hc, Complex.norm_eq_sqrt_sq_add_sq]; simp
    rw [hwn]
    have hs1 : 1 ≤ Real.sqrt (1 + (x / y) ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg (x / y)])
    have hs2 : Real.sqrt (1 + (x / y) ^ 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hw_rpow : (Real.sqrt (1 + (x / y) ^ 2)) ^ (-k) ≤ (2 : ℝ) ^ |k| := by
      rcases le_or_gt 0 (-k) with hnk | hnk
      · rw [show -k = |k| by rw [abs_of_nonpos (by linarith)]]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hs2 (abs_nonneg k)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hs1 hnk.le).trans
          (Real.one_le_rpow (by norm_num) (abs_nonneg k))
    rw [mul_comm ((2 : ℝ) ^ |k|)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hy hy1 (neg_le_neg (le_abs_self k)))
      hw_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hy.le _)
  have hexp_s : Real.exp (2 * Real.pi * (m - 1) * (ModularGroup.S • τ).im) *
      Real.exp (2 * Real.pi * μ) ≤
      Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi / y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 2 * Real.pi * m * (ModularGroup.S • τ).im ≤ 2 * Real.pi * μ := by
      calc
        2 * Real.pi * m * (ModularGroup.S • τ).im ≤ 2 * Real.pi * m * (1 / y) :=
          mul_le_mul_of_nonneg_left him_S_hi (by positivity)
        _ = 2 * Real.pi * μ := by rw [mul_one_div, mul_div_assoc, hmy]
    have h2 : -2 * Real.pi * (ModularGroup.S • τ).im ≤ -(Real.pi / y) := by
      have := mul_le_mul_of_nonneg_left him_S_lo (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hdiv : 2 * Real.pi * (1 / (2 * y)) = Real.pi / y := by field_simp [hy.ne']
      linarith
    rw [neg_div]
    linarith
  have hcusp_bd : ‖f (ModularGroup.S • τ) -
        (c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
          ((ModularGroup.S • τ : ℍ) : ℂ)))‖ * Real.exp (2 * Real.pi * μ) ≤
      C_cusp * Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi / y) := by
    calc
      ‖f (ModularGroup.S • τ) - _‖ * Real.exp (2 * Real.pi * μ)
        ≤ (C_cusp * Real.exp (2 * Real.pi * (m - 1) * (ModularGroup.S • τ).im)) *
            Real.exp (2 * Real.pi * μ) :=
          mul_le_mul_of_nonneg_right (hC_cusp _ him_S_ge2) (Real.exp_pos _).le
      _ ≤ C_cusp * (Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi / y)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_s hCc0
      _ = _ := by ring
  calc
    ‖(-Complex.I * (τ : ℂ)) ^ (-(k : ℂ))‖ * ‖f (ModularGroup.S • τ) - _‖ *
        Real.exp (2 * Real.pi * μ)
      = ‖(-Complex.I * (τ : ℂ)) ^ (-(k : ℂ))‖ *
          (‖f (ModularGroup.S • τ) - _‖ * Real.exp (2 * Real.pi * μ)) := by ring
    _ ≤ ((2 : ℝ) ^ |k| * y ^ (-|k|)) *
          (C_cusp * Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi / y)) :=
        mul_le_mul hcpow_bd hcusp_bd (by positivity) (by positivity)
    _ = _ := by ring

private lemma norm_minor_arc_integrals_le {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) {C_fd : ℝ} (hCfd0 : 0 ≤ C_fd)
    (hC_fd : ∀ {y x : ℝ} (hy : 0 < y), y ≤ 1 / 4 → y ≤ |x| → |x| ≤ 1 / 2 →
      ‖f (mkReIm x hy)‖ ≤ C_fd * y ^ (-|k|) * Real.exp (Real.pi * m / y))
    {n : ℕ} (hnm : m < (n : ℝ))
    (hy_q : Real.sqrt (m / ((n : ℝ) - m)) ≤ 1 / 4) :
    let y : ℝ := Real.sqrt (m / ((n : ℝ) - m))
    let μ : ℝ := Real.sqrt (m * ((n : ℝ) - m))
    have hy : 0 < y := Real.sqrt_pos.mpr (div_pos hf.pole_pos (sub_pos.mpr hnm))
    let ig_f (x : ℝ) : ℂ := f (mkReIm x hy) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
        ((x : ℂ) + (y : ℂ) * Complex.I)))
    ‖∫ x in (-1 / 2 : ℝ)..(-y), ig_f x‖ + ‖∫ x in y..(1 / 2 : ℝ), ig_f x‖ ≤
      2 * C_fd * y ^ (-|k|) * Real.exp (3 * Real.pi * μ) := by
  intro y μ hy ig_f
  have hm := hf.pole_pos
  have hsub_pos : 0 < (n : ℝ) - m := sub_pos.mpr hnm
  have hy_q' : y ≤ 1 / 4 := hy_q
  have hyk_nn : 0 ≤ y ^ (-|k|) := Real.rpow_nonneg hy.le _
  have hmy : m / y = μ := div_saddle_y_eq hm hnm
  have hmin_pt : ∀ {x : ℝ}, y ≤ |x| → |x| ≤ 1 / 2 →
      ‖ig_f x‖ ≤ C_fd * y ^ (-|k|) * Real.exp (3 * Real.pi * μ) := fun {x} hyx hxh ↦ by
    dsimp [ig_f]
    rw [norm_mul, norm_fourier_phase_saddle hm hnm x]
    calc
      ‖f (mkReIm x hy)‖ * Real.exp (2 * Real.pi * μ)
        ≤ (C_fd * y ^ (-|k|) * Real.exp (Real.pi * m / y)) * Real.exp (2 * Real.pi * μ) :=
          mul_le_mul_of_nonneg_right (hC_fd hy hy_q' hyx hxh) (Real.exp_pos _).le
      _ = C_fd * y ^ (-|k|) * Real.exp (3 * Real.pi * μ) := by
          rw [mul_div_assoc, hmy, mul_assoc (C_fd * y ^ (-|k|)), ← Real.exp_add]; congr 2; ring
  have hC_nn : 0 ≤ C_fd * y ^ (-|k|) * Real.exp (3 * Real.pi * μ) :=
    mul_nonneg (mul_nonneg hCfd0 hyk_nn) (Real.exp_pos _).le
  have hmin_r : ‖∫ x in y..(1 / 2 : ℝ), ig_f x‖ ≤
      C_fd * y ^ (-|k|) * Real.exp (3 * Real.pi * μ) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C_fd * y ^ (-|k|) * Real.exp (3 * Real.pi * μ)) fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at hx
      exact hmin_pt (hx.1.le.trans (le_abs_self x)) ((abs_of_pos (hy.trans hx.1)).le.trans hx.2)
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - y)]
      exact mul_le_of_le_one_right hC_nn (by linarith)
  have hmin_l : ‖∫ x in (-1 / 2 : ℝ)..(-y), ig_f x‖ ≤
      C_fd * y ^ (-|k|) * Real.exp (3 * Real.pi * μ) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C_fd * y ^ (-|k|) * Real.exp (3 * Real.pi * μ)) fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at hx
      have hx_neg : x < 0 := lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hy)
      exact hmin_pt (by rw [abs_of_neg hx_neg]; linarith [hx.2])
        (by rw [abs_of_neg hx_neg]; linarith [hx.1])
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ -y - (-1 / 2))]
      exact mul_le_of_le_one_right hC_nn (by linarith)
  linarith [hmin_l, hmin_r]

private lemma norm_major_cusp_and_minor_le {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    ∃ (N₁ : ℕ) (C_exp : ℝ), 0 ≤ C_exp ∧ ∀ {n : ℕ}, N₁ ≤ n → (hnm : m < (n : ℝ)) →
      let y : ℝ := Real.sqrt (m / ((n : ℝ) - m))
      have hy : 0 < y := Real.sqrt_pos.mpr (div_pos hf.pole_pos (sub_pos.mpr hnm))
      ‖(c n : ℂ) - ∫ x in (-y)..y,
          (hf.sMultiplierSign : ℂ) * (-Complex.I * ((mkReIm x hy : ℍ) : ℂ)) ^ (-(k : ℂ)) *
            ((c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
              ((ModularGroup.S • mkReIm x hy : ℍ) : ℂ)))) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
              ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        C_exp * ((n : ℝ) - m) ^ (|k| / 2) *
          Real.exp (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) *
          Real.exp (-Real.pi * Real.sqrt (min m (1 / m) * ((n : ℝ) - m))) := by
  obtain ⟨C_cusp, hCc0, hC_cusp⟩ := hf.exists_norm_cusp_rem_le
  obtain ⟨C_fd, hCfd0, hC_fd⟩ := hf.exists_norm_minor_arc_le
  let N₁ : ℕ := Nat.ceil (17 * m + 1)
  have hm := hf.pole_pos
  let C_exp : ℝ := (2 * C_fd + 2 * (2 : ℝ) ^ |k| * C_cusp) * max 1 (m ^ (-|k| / 2))
  refine ⟨N₁, C_exp, by positivity, fun {n} hnN hnm ↦ ?_⟩
  intro y hy
  have hsub_pos : 0 < (n : ℝ) - m := sub_pos.mpr hnm
  have hn_ge : 17 * m + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnN)
  have hy_sq_le : y ^ 2 ≤ 1 / 16 := by
    dsimp [y]; rw [Real.sq_sqrt (div_nonneg hm.le hsub_pos.le), div_le_iff₀ hsub_pos]; linarith
  have hy_q : y ≤ 1 / 4 := by nlinarith [hy]
  set μ : ℝ := Real.sqrt (m * ((n : ℝ) - m))
  let ig_f (x : ℝ) : ℂ := f (mkReIm x hy) *
    Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
      ((x : ℂ) + (y : ℂ) * Complex.I)))
  let ig_lead (x : ℝ) : ℂ :=
    (hf.sMultiplierSign : ℂ) * (-Complex.I * ((mkReIm x hy : ℍ) : ℂ)) ^ (-(k : ℂ)) *
      ((c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
        ((ModularGroup.S • mkReIm x hy : ℍ) : ℂ)))) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
        ((x : ℂ) + (y : ℂ) * Complex.I)))
  have hcont_f : Continuous ig_f := by
    dsimp [ig_f]; refine (hf.mdiff.continuous.comp ?_).mul (by fun_prop)
    refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
    change Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I); fun_prop
  have hsplit_c : (c n : ℂ) = (∫ x in (-1 / 2 : ℝ)..(-y), ig_f x) +
      (∫ x in (-y)..y, ig_f x) + (∫ x in y..(1 / 2 : ℝ), ig_f x) := by
    rw [hf.fourier_coeff_eq_intervalIntegral hy n]
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) (-1 / 2) (-y))
      (hcont_f.intervalIntegrable (μ := volume) (-y) y)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) (-1 / 2) y)
      (hcont_f.intervalIntegrable (μ := volume) y (1 / 2))
    dsimp [ig_f] at hs1 hs2 ⊢; rw [← hs2, ← hs1]
  have hmaj_int : ‖(∫ x in (-y)..y, ig_f x) - ∫ x in (-y)..y, ig_lead x‖ ≤
      2 * (2 : ℝ) ^ |k| * C_cusp * y ^ (-|k|) *
        Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi / y) := by
    have hcont_lead : Continuous ig_lead := by
      dsimp [ig_lead]
      have hre_pos : ∀ x : ℝ, 0 < (-Complex.I * ((mkReIm x hy : ℍ) : ℂ)).re := fun x ↦ by
        rw [coe_mkReIm]
        have hc : -Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) =
            (y : ℂ) + ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [hc]; simpa using hy
      have hcont_S : Continuous (fun x : ℝ ↦ ((ModularGroup.S • mkReIm x hy : ℍ) : ℂ)) := by
        have hfn : (fun x : ℝ ↦ ((ModularGroup.S • mkReIm x hy : ℍ) : ℂ)) =
            fun x : ℝ ↦ -(((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) := by
          ext x; rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, coe_mkReIm, inv_neg]
        rw [hfn]; exact Continuous.neg (Continuous.inv₀ (by fun_prop) fun x ↦ (mkReIm x hy).ne_zero)
      refine ((continuous_const.mul (Continuous.cpow ?_ continuous_const
        fun x ↦ Or.inl (hre_pos x))).mul ?_).mul (by fun_prop)
      · change Continuous (fun x : ℝ ↦ -Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)); fun_prop
      · exact continuous_const.mul (Complex.continuous_exp.comp
          (Continuous.neg (continuous_const.mul hcont_S)))
    rw [← intervalIntegral.integral_sub (hcont_f.intervalIntegrable (μ := volume) _ _)
      (hcont_lead.intervalIntegrable (μ := volume) _ _)]
    have hyk_nn : 0 ≤ y ^ (-|k|) := Real.rpow_nonneg hy.le _
    have hC_maj_nn : 0 ≤ (2 : ℝ) ^ |k| * C_cusp * y ^ (-|k|) *
        Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi / y) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hCc0)
        hyk_nn) (Real.exp_pos _).le) (Real.exp_pos _).le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (2 : ℝ) ^ |k| * C_cusp * y ^ (-|k|) *
        Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi / y))
      (norm_major_arc_cusp_pt_le hf hCc0 hC_cusp hnm hy_q)).trans ?_
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - -y)]
    exact (mul_le_mul_of_nonneg_left (by linarith : y - -y ≤ 2) hC_maj_nn).trans_eq (by ring)
  have hy_pow_eq : y ^ (-|k|) ≤ max 1 (m ^ (-|k| / 2)) * ((n : ℝ) - m) ^ (|k| / 2) := by
    have heq : y ^ (-|k|) = m ^ (-|k| / 2) * ((n : ℝ) - m) ^ (|k| / 2) := by
      dsimp [y]
      rw [Real.sqrt_eq_rpow, Real.div_rpow hm.le hsub_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hsub_pos.le,
        Real.mul_rpow (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hsub_pos.le _),
        ← Real.rpow_mul hm.le, ← Real.rpow_mul hsub_pos.le]
      congr 1 <;> congr 1 <;> ring
    rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hsub_pos.le _)
  let α : ℝ := min m (1 / m)
  have hexp1 : Real.exp (3 * Real.pi * μ) ≤
      Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi * Real.sqrt (α * ((n : ℝ) - m))) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (min_le_left m (1 / m)) hsub_pos.le)
    nlinarith [Real.pi_pos]
  have hexp2 : Real.exp (-Real.pi / y) ≤ Real.exp (-Real.pi * Real.sqrt (α * ((n : ℝ) - m))) := by
    refine Real.exp_le_exp.mpr ?_
    have hinv_y : y⁻¹ = Real.sqrt ((1 / m) * ((n : ℝ) - m)) := by
      dsimp [y]; rw [← Real.sqrt_inv, inv_div, div_eq_inv_mul, one_div]
    have hs : Real.sqrt (α * ((n : ℝ) - m)) ≤ y⁻¹ := by
      rw [hinv_y]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (min_le_right m (1 / m)) hsub_pos.le)
    rw [neg_div, div_eq_mul_inv, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hs Real.pi_pos.le)
  have hmin_sum := norm_minor_arc_integrals_le hf hCfd0 hC_fd hnm hy_q
  have hyk_nn : 0 ≤ y ^ (-|k|) := Real.rpow_nonneg hy.le _
  rw [hsplit_c, show (∫ x in (-1 / 2 : ℝ)..(-y), ig_f x) + (∫ x in (-y)..y, ig_f x) +
      (∫ x in y..(1 / 2 : ℝ), ig_f x) - ∫ x in (-y)..y, ig_lead x =
    (∫ x in (-1 / 2 : ℝ)..(-y), ig_f x) + (∫ x in y..(1 / 2 : ℝ), ig_f x) +
      ((∫ x in (-y)..y, ig_f x) - ∫ x in (-y)..y, ig_lead x) by ring]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have hb1 : ‖∫ x in (-1 / 2 : ℝ)..(-y), ig_f x‖ + ‖∫ x in y..(1 / 2 : ℝ), ig_f x‖ ≤
      2 * C_fd * max 1 (m ^ (-|k| / 2)) * ((n : ℝ) - m) ^ (|k| / 2) *
        Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi * Real.sqrt (α * ((n : ℝ) - m))) := by
    calc
      _ ≤ 2 * C_fd * y ^ (-|k|) * Real.exp (3 * Real.pi * μ) := hmin_sum
      _ ≤ 2 * C_fd * (max 1 (m ^ (-|k| / 2)) * ((n : ℝ) - m) ^ (|k| / 2)) *
            (Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi * Real.sqrt (α * ((n : ℝ) - m)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy_pow_eq (by positivity)) hexp1
            (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hb2 : ‖(∫ x in (-y)..y, ig_f x) - ∫ x in (-y)..y, ig_lead x‖ ≤
      2 * (2 : ℝ) ^ |k| * C_cusp * max 1 (m ^ (-|k| / 2)) * ((n : ℝ) - m) ^ (|k| / 2) *
        Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi * Real.sqrt (α * ((n : ℝ) - m))) := by
    calc
      _ ≤ (2 * (2 : ℝ) ^ |k| * C_cusp) * y ^ (-|k|) *
            Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi / y) := hmaj_int
      _ ≤ (2 * (2 : ℝ) ^ |k| * C_cusp) * (max 1 (m ^ (-|k| / 2)) * ((n : ℝ) - m) ^ (|k| / 2)) *
            Real.exp (4 * Real.pi * μ) * Real.exp (-Real.pi * Real.sqrt (α * ((n : ℝ) - m))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hy_pow_eq (by positivity)) (Real.exp_pos _).le)
            hexp2 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  dsimp [C_exp, μ, α] at hb1 hb2 ⊢
  linarith [hb1, hb2]

/-! ### 4. All-Orders Hankel Asymptotic Expansion of Fourier Coefficients -/

private lemma abs_div_modularSaddlePrefactor_sub_hankel_le {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) (M : ℕ)
    {N₁ : ℕ} {C_exp : ℝ}
    (h_rem : ∀ {n : ℕ}, N₁ ≤ n → (hnm : m < (n : ℝ)) →
      let y : ℝ := Real.sqrt (m / ((n : ℝ) - m))
      have hy : 0 < y := Real.sqrt_pos.mpr (div_pos hf.pole_pos (sub_pos.mpr hnm))
      ‖(c n : ℂ) - ∫ x in (-y)..y,
          (hf.sMultiplierSign : ℂ) * (-Complex.I * ((mkReIm x hy : ℍ) : ℂ)) ^ (-(k : ℂ)) *
            ((c 0 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
              ((ModularGroup.S • mkReIm x hy : ℍ) : ℂ)))) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℂ) - (m : ℂ)) *
              ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        C_exp * ((n : ℝ) - m) ^ (|k| / 2) *
          Real.exp (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) *
          Real.exp (-Real.pi * Real.sqrt (min m (1 / m) * ((n : ℝ) - m))))
    {ε₀ C₀ : ℝ}
    (h_polar : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ‖polarGaussianInt k ε -
          ∑ w ∈ Finset.range (M + 1), (modularHankelCoeff k w : ℂ) * (ε : ℂ) ^ (2 * w)‖ ≤
        C₀ * ε ^ (2 * M + 2))
    {n : ℕ} (hn_ge1 : N₁ ≤ n) (hnm : m < (n : ℝ))
    (hε_le : (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) ^ (-(1 / 2 : ℝ)) ≤ ε₀) :
    |c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n -
        ∑ w ∈ Finset.range (M + 1),
          modularHankelCoeff k w *
            (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) ^ (-(w : ℝ))| ≤
      C_exp * (|c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2))⁻¹ *
          ((n : ℝ) - m) ^ (|k| / 2 - (2 * k - 3) / 4) *
          Real.exp (-Real.pi * Real.sqrt (min m (1 / m) * ((n : ℝ) - m))) +
        C₀ * (4 * Real.pi * Real.sqrt m) ^ (-((M : ℝ) + 1)) *
          ((n : ℝ) - m) ^ (-(((M : ℝ) + 1) / 2)) := by
  have hm := hf.pole_pos
  have hnm_pos : 0 < (n : ℝ) - m := sub_pos.mpr hnm
  set μ : ℝ := Real.sqrt (m * ((n : ℝ) - m))
  set ε : ℝ := (4 * Real.pi * μ) ^ (-(1 / 2 : ℝ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hpref_ne := modularSaddlePrefactor_ne_zero (k := k) hm hf.sMultiplierSign_ne_zero
    hf.lead_ne_zero hnm
  have hpol_id := polar_arc_eq_polarGaussianInt k m hf.sMultiplierSign (c 0) hm hnm
  have hrem_n := h_rem hn_ge1 hnm
  dsimp only at hpol_id hrem_n
  rw [hpol_id] at hrem_n
  let C_pref_inv : ℝ := (|c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2))⁻¹
  have hdiv_c : ‖((c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n : ℝ) : ℂ) -
      polarGaussianInt k ε‖ ≤
      C_exp * C_pref_inv * ((n : ℝ) - m) ^ (|k| / 2 - (2 * k - 3) / 4) *
        Real.exp (-Real.pi * Real.sqrt (min m (1 / m) * ((n : ℝ) - m))) := by
    have heq_d : ((c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n : ℝ) : ℂ) -
        polarGaussianInt k ε =
        ((c n : ℂ) - (modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n : ℂ) *
          polarGaussianInt k ε) /
          (modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n : ℂ) := by
      have hne_c : (modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hpref_ne
      push_cast; field_simp [hne_c]
    rw [heq_d, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have habs_pref : |modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n| =
        (|c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2)) *
          ((n : ℝ) - m) ^ ((2 * k - 3) / 4) * Real.exp (4 * Real.pi * μ) := by
      unfold modularSaddlePrefactor
      rw [abs_mul, abs_mul, abs_mul, abs_mul, hf.abs_sMultiplierSign, one_mul,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos hm _) (Real.sqrt_pos.mpr two_pos)),
        abs_of_pos (Real.rpow_pos_of_pos hnm_pos _), abs_of_pos (Real.exp_pos _)]
    rw [habs_pref]
    refine (div_le_div_of_nonneg_right hrem_n (by positivity)).trans_eq ?_
    dsimp [C_pref_inv, μ]
    have hpos_p : 0 < |c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) :=
      mul_pos (abs_pos.mpr hf.lead_ne_zero)
        (div_pos (Real.rpow_pos_of_pos hm _) (Real.sqrt_pos.mpr two_pos))
    have hpow_sub : ((n : ℝ) - m) ^ (|k| / 2) / ((n : ℝ) - m) ^ ((2 * k - 3) / 4) =
        ((n : ℝ) - m) ^ (|k| / 2 - (2 * k - 3) / 4) := (Real.rpow_sub hnm_pos _ _).symm
    have hexp_ne : Real.exp (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) ≠ 0 :=
      (Real.exp_pos _).ne'
    have hrpow_ne : ((n : ℝ) - m) ^ ((2 * k - 3) / 4) ≠ 0 := (Real.rpow_pos_of_pos hnm_pos _).ne'
    rw [show C_exp * ((n : ℝ) - m) ^ (|k| / 2) *
          Real.exp (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) *
          Real.exp (-Real.pi * Real.sqrt (min m (1 / m) * ((n : ℝ) - m))) /
        (|c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) *
          ((n : ℝ) - m) ^ ((2 * k - 3) / 4) *
          Real.exp (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m)))) =
        (C_exp / (|c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2))) *
          (((n : ℝ) - m) ^ (|k| / 2) / ((n : ℝ) - m) ^ ((2 * k - 3) / 4)) *
          Real.exp (-Real.pi * Real.sqrt (min m (1 / m) * ((n : ℝ) - m))) by
        field_simp [hpos_p.ne', hexp_ne, hrpow_ne],
      hpow_sub, div_eq_mul_inv]
  have hsum_eq : ∑ w ∈ Finset.range (M + 1), (modularHankelCoeff k w : ℂ) * (ε : ℂ) ^ (2 * w) =
      ((∑ w ∈ Finset.range (M + 1),
        modularHankelCoeff k w * (4 * Real.pi * μ) ^ (-(w : ℝ)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1; rw [← Complex.ofReal_pow]; congr 1; dsimp [ε]
    rw [← Real.rpow_natCast (_ ^ _) (2 * w),
      ← Real.rpow_mul (by positivity : 0 ≤ 4 * Real.pi * μ)]
    congr 1; push_cast; ring
  have hpol_bd := h_polar hε_pos hε_le
  rw [hsum_eq] at hpol_bd
  have hε_pow : ε ^ (2 * M + 2) =
      (4 * Real.pi * Real.sqrt m) ^ (-((M : ℝ) + 1)) *
        ((n : ℝ) - m) ^ (-(((M : ℝ) + 1) / 2)) := by
    dsimp [ε, μ]
    rw [← Real.rpow_natCast (_ ^ _) (2 * M + 2),
      ← Real.rpow_mul (by positivity : 0 ≤ 4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))),
      show -(1 / 2 : ℝ) * ((2 * M + 2 : ℕ) : ℝ) = -((M : ℝ) + 1) by push_cast; ring,
      Real.sqrt_mul hm.le, ← mul_assoc,
      Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi * Real.sqrt m) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow ((n : ℝ) - m), ← Real.rpow_mul hnm_pos.le,
      show (1 / 2 : ℝ) * -((M : ℝ) + 1) = -(((M : ℝ) + 1) / 2) by ring]
  have hc_norm : |c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n -
      ∑ w ∈ Finset.range (M + 1), modularHankelCoeff k w * (4 * Real.pi * μ) ^ (-(w : ℝ))| =
      ‖(((c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n : ℝ) : ℂ) -
          polarGaussianInt k ε) +
        (polarGaussianInt k ε -
          ((∑ w ∈ Finset.range (M + 1),
            modularHankelCoeff k w * (4 * Real.pi * μ) ^ (-(w : ℝ)) : ℝ) : ℂ))‖ := by
    rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hc_norm]
  exact ((norm_add_le _ _).trans (add_le_add hdiv_c hpol_bd)).trans_eq
    (by rw [hε_pow]; dsimp [C_pref_inv]; ring)

/-- **All-Orders Saddle-Point / Hankel Asymptotic Expansion of Modular Fourier Coefficients**:
for any weakly holomorphic modular form `hf : IsWeaklyHolomorphicSL2Z f k m c` of real weight $k$
and polar order $m > 0$ on $\mathrm{SL}_2(\mathbb{Z})$ with unitary multiplier system and real
Fourier coefficients, and for every truncation order $M \in \mathbb{N}$,
$$\frac{c(n)}{P_{k, m}(s_S, c(0); n)}
  - \sum_{w=0}^M \beta_w(k) \left(4\pi\sqrt{m(n - m)}\right)^{-w}
  = O\!\left((n - m)^{-(M + 1)/2}\right)$$
as $n \to \infty$, where $s_S = \mathrm{hf.sMultiplierSign} \in \{1, -1\}$,
$P_{k, m}$ is `UpperHalfPlane.modularSaddlePrefactor`, and $\beta_w(k)$ is
`UpperHalfPlane.modularHankelCoeff`. -/
theorem IsWeaklyHolomorphicSL2Z.isBigO_fourier_coeff_hankel_asymp
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ} (hf : IsWeaklyHolomorphicSL2Z f k m c) (M : ℕ) :
    (fun n : ℕ ↦
      c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n -
        ∑ w ∈ Finset.range (M + 1),
          modularHankelCoeff k w *
            (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) ^ (-(w : ℝ)))
      =O[atTop] (fun n : ℕ ↦ ((n : ℝ) - m) ^ (-(((M : ℝ) + 1) / 2))) := by
  have hm := hf.pole_pos
  obtain ⟨N₁, C_exp, hC_exp0, h_rem⟩ := norm_major_cusp_and_minor_le hf
  obtain ⟨ε₀, C₀, hε₀, hC₀, h_polar⟩ := exists_polarGaussianInt_asymp k M
  let α : ℝ := min m (1 / m)
  have hα_pos : 0 < α := lt_min hm (by positivity)
  let p_exp : ℝ := |k| / 2 - (2 * k - 3) / 4 + ((M : ℝ) + 1) / 2
  have hlim_exp : Tendsto (fun t : ℝ ↦
      t ^ (2 * |p_exp|) * Real.exp (-(Real.pi * Real.sqrt α * t))) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (2 * |p_exp|) (Real.pi * Real.sqrt α) (by positivity)
  obtain ⟨T_e, hT_e⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_exp).2 1 one_pos)
  let N₀ : ℕ := max N₁ (Nat.ceil (m + max 1 (max (T_e ^ 2) (1 / (16 * Real.pi ^ 2 * m * ε₀ ^ 4)))))
  rw [Asymptotics.isBigO_iff]
  let C_pref_inv : ℝ := (|c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2))⁻¹
  refine ⟨C_exp * C_pref_inv + C₀ * (4 * Real.pi * Real.sqrt m) ^ (-((M : ℝ) + 1)), ?_⟩
  rw [eventually_atTop]
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  have hn_ge1 : N₁ ≤ n := (le_max_left _ _).trans (by omega : N₀ ≤ n)
  have hceil_lt :
      Nat.ceil (m + max 1 (max (T_e ^ 2) (1 / (16 * Real.pi ^ 2 * m * ε₀ ^ 4)))) < n :=
    lt_of_le_of_lt (le_max_right N₁ _) (by omega : N₀ < n)
  have hn_ceil : m + max 1 (max (T_e ^ 2) (1 / (16 * Real.pi ^ 2 * m * ε₀ ^ 4))) < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hceil_lt)
  have hnm_ge1 : 1 ≤ (n : ℝ) - m := by
    have := le_max_left 1 (max (T_e ^ 2) (1 / (16 * Real.pi ^ 2 * m * ε₀ ^ 4))); linarith
  have hnm_pos : 0 < (n : ℝ) - m := by linarith
  have hnm : m < (n : ℝ) := by linarith
  have hε_le : (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) ^ (-(1 / 2 : ℝ)) ≤ ε₀ := by
    have h1 : 1 / (16 * Real.pi ^ 2 * m * ε₀ ^ 4) ≤ (n : ℝ) - m := by
      have := (le_max_right (T_e ^ 2) (1 / (16 * Real.pi ^ 2 * m * ε₀ ^ 4))).trans
        (le_max_right 1 _)
      linarith
    have h2 : ε₀ ^ (-4 : ℝ) ≤ (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) ^ (2 : ℝ) := by
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (mul_nonneg hm.le hnm_pos.le),
        show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε₀.le, Real.rpow_natCast,
        inv_le_iff_one_le_mul₀ (pow_pos hε₀ 4)]
      have hm1 := (div_le_iff₀ (by positivity : 0 < 16 * Real.pi ^ 2 * m * ε₀ ^ 4)).mp h1
      linarith [show ((4 * Real.pi) ^ 2 * (m * ((n : ℝ) - m))) * ε₀ ^ 4 =
        ((n : ℝ) - m) * (16 * Real.pi ^ 2 * m * ε₀ ^ 4) by ring]
    have hp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε₀ _) h2
      (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
    rw [← Real.rpow_mul hε₀.le,
      ← Real.rpow_mul (by positivity : 0 ≤ 4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))),
      show (-4 : ℝ) * -(1 / 4 : ℝ) = 1 by norm_num,
      show (2 : ℝ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_one] at hp
    exact hp
  have hbd_n := abs_div_modularSaddlePrefactor_sub_hankel_le hf M h_rem h_polar hn_ge1 hnm hε_le
  have hexp_tail_le : ((n : ℝ) - m) ^ (|k| / 2 - (2 * k - 3) / 4) *
      Real.exp (-Real.pi * Real.sqrt (α * ((n : ℝ) - m))) ≤
      ((n : ℝ) - m) ^ (-(((M : ℝ) + 1) / 2)) := by
    rw [← div_le_one (Real.rpow_pos_of_pos hnm_pos _), div_eq_mul_inv, mul_right_comm,
      ← Real.rpow_neg hnm_pos.le, neg_neg, ← Real.rpow_add hnm_pos]
    have hp_le : ((n : ℝ) - m) ^ p_exp ≤ (Real.sqrt ((n : ℝ) - m)) ^ (2 * |p_exp|) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnm_pos.le,
        show (1 / 2 : ℝ) * (2 * |p_exp|) = |p_exp| by ring]
      exact Real.rpow_le_rpow_of_exponent_le hnm_ge1 (le_abs_self p_exp)
    have ht_ge : T_e ≤ Real.sqrt ((n : ℝ) - m) := by
      have hsq : T_e ^ 2 ≤ (n : ℝ) - m := by
        have := (le_max_left (T_e ^ 2) (1 / (16 * Real.pi ^ 2 * m * ε₀ ^ 4))).trans
          (le_max_right 1 _)
        linarith
      rcases le_or_gt T_e 0 with hT0 | hT0
      · exact hT0.trans (Real.sqrt_nonneg _)
      · exact (Real.sqrt_sq hT0.le).symm.le.trans (Real.sqrt_le_sqrt hsq)
    have hlt1 := (hT_e (Real.sqrt ((n : ℝ) - m)) ht_ge).le
    rw [Real.sqrt_mul hα_pos.le, show -Real.pi * (Real.sqrt α * Real.sqrt ((n : ℝ) - m)) =
      -(Real.pi * Real.sqrt α * Real.sqrt ((n : ℝ) - m)) by ring]
    exact (mul_le_mul_of_nonneg_right hp_le (Real.exp_pos _).le).trans hlt1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hnm_pos.le _)]
  refine hbd_n.trans ?_
  calc
    C_exp * C_pref_inv * ((n : ℝ) - m) ^ (|k| / 2 - (2 * k - 3) / 4) *
        Real.exp (-Real.pi * Real.sqrt (α * ((n : ℝ) - m))) +
      C₀ * (4 * Real.pi * Real.sqrt m) ^ (-((M : ℝ) + 1)) *
        ((n : ℝ) - m) ^ (-(((M : ℝ) + 1) / 2))
      ≤ C_exp * C_pref_inv * ((n : ℝ) - m) ^ (-(((M : ℝ) + 1) / 2)) +
          C₀ * (4 * Real.pi * Real.sqrt m) ^ (-((M : ℝ) + 1)) *
            ((n : ℝ) - m) ^ (-(((M : ℝ) + 1) / 2)) := by
        rw [mul_assoc (C_exp * C_pref_inv)]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hexp_tail_le (by dsimp [C_pref_inv]; positivity)) le_rfl
    _ = _ := by ring

/-- **Leading Saddle-Point Asymptotic Equivalence**:
for any `hf : IsWeaklyHolomorphicSL2Z f k m c`,
$$c(n) \sim s_S \, c(0) \, \frac{m^{(1 - 2k)/4}}{\sqrt{2}} \, (n - m)^{(2k - 3)/4} \,
  \exp\!\left(4\pi\sqrt{m(n - m)}\right)$$
as $n \to \infty$ (`c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n → 1`). -/
theorem IsWeaklyHolomorphicSL2Z.tendsto_div_modularSaddlePrefactor
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ} (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    Tendsto (fun n : ℕ ↦ c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n)
      atTop (𝓝 1) := by
  have hO := hf.isBigO_fourier_coeff_hankel_asymp 0
  simp only [Finset.range_one, Finset.sum_singleton, modularHankelCoeff_zero, Nat.cast_zero,
    neg_zero, Real.rpow_zero, mul_one, zero_add] at hO
  have hlim0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((1 : ℝ) / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) - m) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1
  have hsub0 := hO.trans_tendsto hlim0
  simpa using hsub0.add_const (1 : ℝ)

end UpperHalfPlane

/-! ### 5. Concrete Non-Vacuity Witness on $\Delta(\tau)^{-1}$ -/

namespace ModularForm

/-- Concrete intended-domain non-vacuity witness for
`UpperHalfPlane.IsWeaklyHolomorphicSL2Z.tendsto_div_modularSaddlePrefactor`: the K3 Yau--Zaslow
coefficients $N_{\mathrm{YZ}}(n)$ of $\Delta(\tau)^{-1}$ are asymptotically equivalent to the
weight-$(-12)$, polar-order-$1$ Rademacher--Petersson saddle prefactor. -/
theorem tendsto_yauZaslowNat_div_modularSaddlePrefactor :
    Tendsto (fun n : ℕ ↦
      (yauZaslowNat n : ℝ) /
        UpperHalfPlane.modularSaddlePrefactor (-12) 1
          isWeaklyHolomorphicSL2Z_inv_discriminant.sMultiplierSign
          (yauZaslowNat 0 : ℝ) n)
      atTop (𝓝 1) :=
  isWeaklyHolomorphicSL2Z_inv_discriminant.tendsto_div_modularSaddlePrefactor

end ModularForm

end
