module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Fractional Laguerre Functions

This module defines the complex and real fractional Laguerre functions `Complex.fracLaguerre` and
`Real.fracLaguerre` of general index `μ` and parameter `a` via Kummer's confluent hypergeometric
function `₁F₁(-μ; a + 1; z)`:
$$L_\mu^{(a)}(z) = \frac{\Gamma(\mu + a + 1)}{\Gamma(\mu + 1)\,\Gamma(a + 1)}\,
M(-\mu,\, a + 1,\, z).$$
It develops their basic algebraic and analytic theory on `ℂ` and `ℝ`:

1. **Special values and polynomial specialization**: evaluation at `z = 0`, unit identity at
   `μ = 0` when `a + 1 ∉ -ℕ`, and exact coincidence with the generalized Laguerre polynomials
   `Polynomial.genLaguerre` when `μ = n : ℕ`.
2. **Power-series expansion**: convergent Gamma-ratio series representation
   `∑' k, Γ(μ + a + 1) / (Γ(μ - k + 1) Γ(a + 1 + k)) * (-z)^k / k!` for all `μ` and all
   `a + 1 ∉ -ℕ` (truncating automatically when `μ ∈ ℕ`).
3. **Kummer's first transformation**: exponential-prefactor relations linking
   `exp (-z) * M(-μ, a + 1, z)`, `exp (-z) * L_μ^{(a)}(z)`, and `M(μ + a + 1, a + 1, -z)`.
4. **Analyticity, differentiation, and Laguerre differential equation**: entireness on `ℂ`,
   `C^∞`-smoothness on `ℝ`, the index-shift derivative formula
   `d/dz L_μ^{(a)}(z) = -L_{μ - 1}^{(a + 1)}(z)`, and the Laguerre differential equation
   `z y'' + (a + 1 - z) y' + μ y = 0`.
5. **Real theory and concrete witnesses**: reality on the real axis (`Complex.fracLaguerre` on
   real inputs coincides with `Real.fracLaguerre`), explicit formula in terms of `Real.Gamma` and
   `Real.kummerM`, and explicit evaluations at `(μ, a) = (1, -1/2)` and `(1/2, -1/2)`.

## Main declarations

* `Complex.fracLaguerre`, `Complex.fracLaguerre_def`, `Complex.fracLaguerre_zero_right`,
  `Complex.fracLaguerre_zero_left`, `Complex.fracLaguerre_natCast`: complex fractional Laguerre
  function, defining equation, origin and zero-index values, and generalized Laguerre polynomial
  specialization.
* `Complex.hasSum_fracLaguerre`: convergent power-series expansion on `ℂ`.
* `Complex.exp_neg_mul_fracLaguerre_eq_kummerM`,
  `Complex.kummerM_add_neg_eq_mul_exp_neg_fracLaguerre`,
  `Complex.exp_neg_mul_kummerM_neg_eq_fracLaguerre`: Kummer-transformation identities on `ℂ`.
* `Complex.analyticOnNhd_fracLaguerre`, `Complex.hasDerivAt_fracLaguerre`,
  `Complex.deriv_fracLaguerre`, `Complex.fracLaguerre_ode`: complex entireness, derivative shift,
  and Laguerre ODE.
* `Real.fracLaguerre`, `Real.fracLaguerre_def`, `Real.complex_fracLaguerre_ofReal`,
  `Real.fracLaguerre_eq_gamma_div_mul_kummerM`, `Real.fracLaguerre_zero_right`,
  `Real.fracLaguerre_zero_left`, `Real.fracLaguerre_natCast`, `Real.hasSum_fracLaguerre`,
  `Real.exp_neg_mul_fracLaguerre_eq_kummerM`, `Real.kummerM_add_neg_eq_mul_exp_neg_fracLaguerre`,
  `Real.exp_neg_mul_kummerM_neg_eq_fracLaguerre`, `Real.hasDerivAt_fracLaguerre`,
  `Real.deriv_fracLaguerre`, `Real.contDiff_fracLaguerre`, `Real.continuous_fracLaguerre`,
  `Real.fracLaguerre_ode`: real-variable theory.
* `Real.fracLaguerre_one_neg_half`, `Real.fracLaguerre_half_neg_half_zero`: concrete witnesses at
  `(μ, a) = (1, -1/2)` and `(1/2, -1/2)`.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped ContDiff Nat Topology

namespace Complex

/-! ### Complex Fractional Laguerre Function -/

/-- Complex fractional Laguerre function
`L_μ^{(a)}(z) = Γ(μ + a + 1) / (Γ(μ + 1) * Γ(a + 1)) * ₁F₁(-μ; a + 1; z)`. -/
def fracLaguerre (μ a z : ℂ) : ℂ :=
  Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) * kummerM (-μ) (a + 1) z

/-- Defining formula for `Complex.fracLaguerre`. -/
theorem fracLaguerre_def (μ a z : ℂ) :
    fracLaguerre μ a z =
      Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) * kummerM (-μ) (a + 1) z :=
  (rfl)

private lemma eval_ascPochhammer_succ_left_ring {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    (ascPochhammer R (n + 1)).eval r = r * (ascPochhammer R n).eval (r + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_sub_add_one {R : Type*} [CommRing R] (r : R) (k : ℕ) :
    (ascPochhammer R k).eval (r - k + 1) = (-1 : R) ^ k * (ascPochhammer R k).eval (-r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift : r - ((k + 1 : ℕ) : R) + 1 = r - k := by
      push_cast; ring
    rw [hshift, eval_ascPochhammer_succ_left_ring,
      show r - (k : R) + 1 = r - k + 1 by ring, ih, pow_succ, ascPochhammer_succ_eval]
    ring

private lemma inv_Gamma_sub_add_one (μ : ℂ) (k : ℕ) :
    (Gamma (μ - k + 1))⁻¹ =
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-μ) * (Gamma (μ + 1))⁻¹ := by
  have hrec :
      ∀ (s : ℂ) (m : ℕ), (Gamma s)⁻¹ = (ascPochhammer ℂ m).eval s * (Gamma (s + m))⁻¹ := by
    intro s m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + m), ascPochhammer_succ_eval,
        Nat.cast_succ, add_assoc]
      ring
  have h := hrec (μ - k + 1) k
  rw [show μ - (k : ℂ) + 1 + k = μ + 1 by ring, ascPochhammer_eval_sub_add_one] at h
  exact h

private lemma add_natCast_ne_neg {s : ℂ} (hs : ∀ m : ℕ, s + m ≠ 0) (m : ℕ) : s ≠ -(m : ℂ) :=
  fun h ↦ hs m (by linear_combination h)

private lemma add_one_add_natCast_ne_zero {a : ℂ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (m : ℕ) :
    (a + 1 + 1) + m ≠ 0 := by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using ha (m + 1)

/-- Origin evaluation `Complex.fracLaguerre μ a 0 = Γ(μ + a + 1) / (Γ(μ + 1) * Γ(a + 1))`. -/
@[simp, grind =]
theorem fracLaguerre_zero_right (μ a : ℂ) :
    fracLaguerre μ a 0 = Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) := by
  rw [fracLaguerre_def, kummerM_zero_right, mul_one]

/-- Zero-index evaluation `Complex.fracLaguerre 0 a z = 1` whenever `a + 1 ∉ -ℕ`. -/
theorem fracLaguerre_zero_left {a : ℂ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (z : ℂ) :
    fracLaguerre 0 a z = 1 := by
  have hΓ : Gamma (a + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg ha)
  rw [fracLaguerre_def, zero_add, zero_add, neg_zero, kummerM_zero_left, Gamma_one, one_mul,
    mul_one, div_self hΓ]

/-- Specialization to generalized Laguerre polynomials: for `n : ℕ` and `a + 1 ∉ -ℕ`,
`Complex.fracLaguerre n a z = (Polynomial.genLaguerre ℂ a n).eval z`. -/
theorem fracLaguerre_natCast (n : ℕ) {a : ℂ} (ha : ∀ k : ℕ, a + 1 + k ≠ 0) (z : ℂ) :
    fracLaguerre (n : ℂ) a z = (Polynomial.genLaguerre ℂ a n).eval z := by
  have ha' : ∀ k : ℕ, a + 1 ≠ -(k : ℂ) := add_natCast_ne_neg ha
  have hΓa : Gamma (a + 1) ≠ 0 := Gamma_ne_zero ha'
  have hratio := Gamma_add_nat_div_Gamma_eq (n := n) (a + 1) ha'
  have hpoch : Gamma ((n : ℂ) + a + 1) / (Gamma ((n : ℂ) + 1) * Gamma (a + 1)) =
      (ascPochhammer ℂ n).eval (a + 1) / (n ! : ℂ) := by
    rw [show (n : ℂ) + a + 1 = a + 1 + n by ring, Gamma_nat_eq_factorial, ← hratio]
    field_simp [hΓa]
  rw [fracLaguerre_def, hpoch, Polynomial.genLaguerre_eval_eq_mul_kummerM n (fun k _ ↦ ha k) z]

/-- Convergent power-series expansion of `Complex.fracLaguerre μ a z` whenever `a + 1 ∉ -ℕ`.
When `μ = n : ℕ`, the terms with `k > n` vanish automatically via `Gamma (n - k + 1) = 0`. -/
theorem hasSum_fracLaguerre (μ : ℂ) {a : ℂ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (z : ℂ) :
    HasSum
      (fun k : ℕ ↦
        Gamma (μ + a + 1) / (Gamma (μ - k + 1) * Gamma (a + 1 + k)) * ((-z) ^ k / (k ! : ℂ)))
      (fracLaguerre μ a z) := by
  have ha' : ∀ m : ℕ, a + 1 ≠ -(m : ℂ) := add_natCast_ne_neg ha
  have hΓa : Gamma (a + 1) ≠ 0 := Gamma_ne_zero ha'
  have hsum := (hasSum_kummerM (-μ) ha z).mul_left
    (Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)))
  rw [← fracLaguerre_def] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hΓak : Gamma (a + 1 + k) = (ascPochhammer ℂ k).eval (a + 1) * Gamma (a + 1) :=
    (div_eq_iff hΓa).mp (Gamma_add_nat_div_Gamma_eq (n := k) (a + 1) ha')
  have hinv_μ : (ascPochhammer ℂ k).eval (-μ) * (Gamma (μ + 1))⁻¹ =
      (-1 : ℂ) ^ k * (Gamma (μ - k + 1))⁻¹ := by
    have h := congrArg (fun w : ℂ ↦ (-1 : ℂ) ^ k * w) (inv_Gamma_sub_add_one μ k)
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h
    exact h.symm
  have hneg_pow : (-z) ^ k = (-1 : ℂ) ^ k * z ^ k := by
    rw [neg_eq_neg_one_mul z, mul_pow]
  rw [hΓak, hneg_pow]
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination
    -(Gamma (μ + a + 1) * (Gamma (a + 1))⁻¹ * ((ascPochhammer ℂ k).eval (a + 1))⁻¹ *
      (k ! : ℂ)⁻¹ * z ^ k) * hinv_μ

/-- Kummer transformation for `Complex.fracLaguerre`:
`exp (-z) * L_μ^{(a)}(z) = Γ(μ + a + 1) / (Γ(μ + 1) * Γ(a + 1)) * M(μ + a + 1, a + 1, -z)`
whenever `a + 1 ∉ -ℕ`. -/
theorem exp_neg_mul_fracLaguerre_eq_kummerM (μ : ℂ) {a : ℂ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0)
    (z : ℂ) :
    exp (-z) * fracLaguerre μ a z =
      Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) * kummerM (μ + a + 1) (a + 1) (-z) := by
  rw [fracLaguerre_def, kummerM_kummer_transform (-μ) ha z,
    show a + 1 - -μ = μ + a + 1 by ring]
  calc
    exp (-z) * (Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) *
        (exp z * kummerM (μ + a + 1) (a + 1) (-z)))
      = Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) *
          ((exp (-z) * exp z) * kummerM (μ + a + 1) (a + 1) (-z)) := by ring
    _ = _ := by rw [← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- Inversion of the Kummer-transformed representation of `Complex.fracLaguerre`:
`M(μ + a + 1, a + 1, -z) = Γ(μ + 1) * Γ(a + 1) / Γ(μ + a + 1) * exp (-z) * L_μ^{(a)}(z)`. -/
theorem kummerM_add_neg_eq_mul_exp_neg_fracLaguerre {μ a : ℂ} (hμ : ∀ m : ℕ, μ + 1 + m ≠ 0)
    (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (hμa : ∀ m : ℕ, μ + a + 1 + m ≠ 0) (z : ℂ) :
    kummerM (μ + a + 1) (a + 1) (-z) =
      Gamma (μ + 1) * Gamma (a + 1) / Gamma (μ + a + 1) * exp (-z) * fracLaguerre μ a z := by
  have hGμ : Gamma (μ + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg hμ)
  have hGa : Gamma (a + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg ha)
  have hGμa : Gamma (μ + a + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg hμa)
  have h := exp_neg_mul_fracLaguerre_eq_kummerM μ ha z
  rw [mul_assoc _ (exp (-z)), h]
  field_simp [hGμ, hGa, hGμa]

/-- Direct proportionality between damped Kummer and damped fractional Laguerre functions:
`exp (-z) * M(-μ, a + 1, z) = Γ(μ + 1) * Γ(a + 1) / Γ(μ + a + 1) * exp (-z) * L_μ^{(a)}(z)`. -/
theorem exp_neg_mul_kummerM_neg_eq_fracLaguerre {μ a : ℂ} (hμ : ∀ m : ℕ, μ + 1 + m ≠ 0)
    (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (hμa : ∀ m : ℕ, μ + a + 1 + m ≠ 0) (z : ℂ) :
    exp (-z) * kummerM (-μ) (a + 1) z =
      Gamma (μ + 1) * Gamma (a + 1) / Gamma (μ + a + 1) * exp (-z) * fracLaguerre μ a z := by
  have hGμ : Gamma (μ + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg hμ)
  have hGa : Gamma (a + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg ha)
  have hGμa : Gamma (μ + a + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg hμa)
  rw [fracLaguerre_def]
  field_simp [hGμ, hGa, hGμa]

/-- `Complex.fracLaguerre μ a` is entire on `ℂ` whenever `a + 1 ∉ -ℕ`. -/
theorem analyticOnNhd_fracLaguerre (μ : ℂ) {a : ℂ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) :
    AnalyticOnNhd ℂ (fracLaguerre μ a) Set.univ := by
  rw [funext (fracLaguerre_def μ a)]
  exact analyticOnNhd_const.mul (analyticOnNhd_kummerM (-μ) ha)

/-- Index-shift derivative of `Complex.fracLaguerre` in `HasDerivAt` form:
`d/dz L_μ^{(a)}(z) = -L_{μ - 1}^{(a + 1)}(z)` whenever `a + 1 ∉ -ℕ`. -/
theorem hasDerivAt_fracLaguerre (μ : ℂ) {a : ℂ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (z : ℂ) :
    HasDerivAt (fracLaguerre μ a) (-fracLaguerre (μ - 1) (a + 1) z) z := by
  have ha0 : a + 1 ≠ 0 := by simpa using ha 0
  have hd := (hasDerivAt_kummerM (-μ) ha z).const_mul
    (Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)))
  rw [← funext (fracLaguerre_def μ a)] at hd
  refine hd.congr_deriv ?_
  have hμinv : μ * (Gamma (μ + 1))⁻¹ = (Gamma μ)⁻¹ :=
    (one_div_Gamma_eq_self_mul_one_div_Gamma_add_one μ).symm
  have hGa2 : Gamma (a + 1 + 1) = (a + 1) * Gamma (a + 1) := Gamma_add_one (a + 1) ha0
  rw [fracLaguerre_def, show μ - 1 + (a + 1) + 1 = μ + a + 1 by ring,
    show μ - 1 + 1 = μ by ring, show -(μ - 1) = -μ + 1 by ring, hGa2]
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination -(Gamma (μ + a + 1) * (Gamma (a + 1))⁻¹ * (a + 1)⁻¹ *
    kummerM (-μ + 1) (a + 1 + 1) z) * hμinv

/-- Index-shift derivative formula
`deriv (Complex.fracLaguerre μ a) z = -Complex.fracLaguerre (μ - 1) (a + 1) z` whenever
`a + 1 ∉ -ℕ`. -/
theorem deriv_fracLaguerre (μ : ℂ) {a : ℂ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (z : ℂ) :
    deriv (fracLaguerre μ a) z = -fracLaguerre (μ - 1) (a + 1) z :=
  (hasDerivAt_fracLaguerre μ ha z).deriv

/-- **Generalized Laguerre differential equation** on `ℂ`:
`z y''(z) + (a + 1 - z) y'(z) + μ y(z) = 0` for `y = Complex.fracLaguerre μ a` whenever
`a + 1 ∉ -ℕ`. -/
theorem fracLaguerre_ode (μ : ℂ) {a : ℂ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (z : ℂ) :
    z * deriv (deriv (fracLaguerre μ a)) z + (a + 1 - z) * deriv (fracLaguerre μ a) z +
      μ * fracLaguerre μ a z = 0 := by
  let C : ℂ := Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1))
  have ha1 : ∀ m : ℕ, (a + 1 + 1) + m ≠ 0 := add_one_add_natCast_ne_zero ha
  have hd1 : deriv (fracLaguerre μ a) z = C * deriv (kummerM (-μ) (a + 1)) z := by
    rw [funext (fracLaguerre_def μ a),
      deriv_const_mul _ (hasDerivAt_kummerM (-μ) ha z).differentiableAt]
  have hd2 : deriv (deriv (fracLaguerre μ a)) z =
      C * deriv (deriv (kummerM (-μ) (a + 1))) z := by
    have hfun : deriv (fracLaguerre μ a) = fun w ↦ C * deriv (kummerM (-μ) (a + 1)) w := by
      ext w
      rw [funext (fracLaguerre_def μ a),
        deriv_const_mul _ (hasDerivAt_kummerM (-μ) ha w).differentiableAt]
    have hdiff : DifferentiableAt ℂ (deriv (kummerM (-μ) (a + 1))) z := by
      have hdrv : deriv (kummerM (-μ) (a + 1)) =
          fun w ↦ (-μ) / (a + 1) * kummerM (-μ + 1) (a + 1 + 1) w :=
        funext (deriv_kummerM (-μ) ha)
      rw [hdrv]
      exact (hasDerivAt_kummerM (-μ + 1) ha1 z).differentiableAt.const_mul _
    rw [hfun, deriv_const_mul _ hdiff]
  have hode := kummerM_ode (-μ) ha z
  rw [hd2, hd1, fracLaguerre_def]
  linear_combination C * hode

end Complex

namespace Real

/-! ### Real Fractional Laguerre Function -/

/-- Real fractional Laguerre function
`L_μ^{(a)}(x) = Re(Complex.fracLaguerre μ a x)`. -/
def fracLaguerre (μ a x : ℝ) : ℝ :=
  (Complex.fracLaguerre (μ : ℂ) (a : ℂ) (x : ℂ)).re

/-- Defining formula for `Real.fracLaguerre`. -/
theorem fracLaguerre_def (μ a x : ℝ) :
    fracLaguerre μ a x = (Complex.fracLaguerre (μ : ℂ) (a : ℂ) (x : ℂ)).re :=
  (rfl)

private lemma add_natCast_ne_neg {s : ℝ} (hs : ∀ m : ℕ, s + m ≠ 0) (m : ℕ) : s ≠ -(m : ℝ) :=
  fun h ↦ hs m (by linear_combination h)

private lemma add_one_add_natCast_ne_zero {a : ℝ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (m : ℕ) :
    (a + 1 + 1) + m ≠ 0 := by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using ha (m + 1)

private lemma complex_fracLaguerre_eq_ofReal (μ a x : ℝ) :
    Complex.fracLaguerre (μ : ℂ) (a : ℂ) (x : ℂ) =
      ((Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) * kummerM (-μ) (a + 1) x : ℝ) :
        ℂ) := by
  rw [Complex.fracLaguerre_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_neg, ← complex_kummerM_ofReal]

/-- Every real-parameter, real-argument value of `Complex.fracLaguerre` is real and coincides with
`(Real.fracLaguerre μ a x : ℂ)`. -/
theorem complex_fracLaguerre_ofReal (μ a x : ℝ) :
    Complex.fracLaguerre (μ : ℂ) (a : ℂ) (x : ℂ) = (fracLaguerre μ a x : ℂ) := by
  rw [fracLaguerre_def, complex_fracLaguerre_eq_ofReal, Complex.ofReal_re]

/-- Closed-form expression for `Real.fracLaguerre` in terms of `Real.Gamma` and
`Real.kummerM`. -/
theorem fracLaguerre_eq_gamma_div_mul_kummerM (μ a x : ℝ) :
    fracLaguerre μ a x =
      Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) * kummerM (-μ) (a + 1) x :=
  Complex.ofReal_injective
    ((complex_fracLaguerre_ofReal μ a x).symm.trans (complex_fracLaguerre_eq_ofReal μ a x))

/-- Origin evaluation `Real.fracLaguerre μ a 0 = Γ(μ + a + 1) / (Γ(μ + 1) * Γ(a + 1))`. -/
@[simp, grind =]
theorem fracLaguerre_zero_right (μ a : ℝ) :
    fracLaguerre μ a 0 = Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) := by
  rw [fracLaguerre_eq_gamma_div_mul_kummerM, kummerM_zero_right, mul_one]

/-- Zero-index evaluation `Real.fracLaguerre 0 a x = 1` whenever `a + 1 ∉ -ℕ`. -/
theorem fracLaguerre_zero_left {a : ℝ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (x : ℝ) :
    fracLaguerre 0 a x = 1 := by
  have haC : ∀ m : ℕ, (a : ℂ) + 1 + m ≠ 0 := by
    intro m; exact_mod_cast ha m
  have h := Complex.fracLaguerre_zero_left haC (x : ℂ)
  rw [← Complex.ofReal_zero, complex_fracLaguerre_ofReal, ← Complex.ofReal_one] at h
  exact Complex.ofReal_injective h

/-- Specialization to generalized Laguerre polynomials: for `n : ℕ` and `a + 1 ∉ -ℕ`,
`Real.fracLaguerre n a x = (Polynomial.genLaguerre ℝ a n).eval x`. -/
theorem fracLaguerre_natCast (n : ℕ) {a : ℝ} (ha : ∀ k : ℕ, a + 1 + k ≠ 0) (x : ℝ) :
    fracLaguerre (n : ℝ) a x = (Polynomial.genLaguerre ℝ a n).eval x := by
  have haC : ∀ k : ℕ, (a : ℂ) + 1 + k ≠ 0 := by
    intro k; exact_mod_cast ha k
  have h := Complex.fracLaguerre_natCast n haC (x : ℂ)
  rw [← Complex.ofReal_natCast, complex_fracLaguerre_ofReal] at h
  have hmap : (Polynomial.genLaguerre ℂ (a : ℂ) n).eval (x : ℂ) =
      (((Polynomial.genLaguerre ℝ a n).eval x : ℝ) : ℂ) := by
    rw [show (a : ℂ) = Complex.ofRealHom a from rfl,
      show (x : ℂ) = Complex.ofRealHom x from rfl,
      ← Polynomial.map_genLaguerre Complex.ofRealHom a n, Polynomial.eval_map_apply]
    rfl
  exact Complex.ofReal_injective (h.trans hmap)

/-- Convergent power-series expansion of `Real.fracLaguerre μ a x` whenever `a + 1 ∉ -ℕ`. -/
theorem hasSum_fracLaguerre (μ : ℝ) {a : ℝ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (x : ℝ) :
    HasSum
      (fun k : ℕ ↦
        Gamma (μ + a + 1) / (Gamma (μ - k + 1) * Gamma (a + 1 + k)) * ((-x) ^ k / (k ! : ℝ)))
      (fracLaguerre μ a x) := by
  have haC : ∀ m : ℕ, (a : ℂ) + 1 + m ≠ 0 := by
    intro m; exact_mod_cast ha m
  have hC := Complex.hasSum_fracLaguerre (μ : ℂ) haC (x : ℂ)
  have hterm :
      (fun k : ℕ ↦
        Complex.Gamma ((μ : ℂ) + (a : ℂ) + 1) /
          (Complex.Gamma ((μ : ℂ) - k + 1) * Complex.Gamma ((a : ℂ) + 1 + k)) *
          ((-(x : ℂ)) ^ k / (k ! : ℂ))) =
      fun k : ℕ ↦
        (((Gamma (μ + a + 1) / (Gamma (μ - k + 1) * Gamma (a + 1 + k)) *
          ((-x) ^ k / (k ! : ℝ)) : ℝ)) : ℂ) := by
    ext k
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_natCast, ← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one]
  rw [hterm, complex_fracLaguerre_ofReal] at hC
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hC

/-- Kummer transformation for `Real.fracLaguerre`:
`exp (-x) * L_μ^{(a)}(x) = Γ(μ + a + 1) / (Γ(μ + 1) * Γ(a + 1)) * M(μ + a + 1, a + 1, -x)`
whenever `a + 1 ∉ -ℕ`. -/
theorem exp_neg_mul_fracLaguerre_eq_kummerM (μ : ℝ) {a : ℝ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0)
    (x : ℝ) :
    exp (-x) * fracLaguerre μ a x =
      Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) * kummerM (μ + a + 1) (a + 1) (-x) := by
  rw [fracLaguerre_eq_gamma_div_mul_kummerM, kummerM_kummer_transform (-μ) ha x,
    show a + 1 - -μ = μ + a + 1 by ring]
  calc
    exp (-x) * (Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) *
        (exp x * kummerM (μ + a + 1) (a + 1) (-x)))
      = Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1)) *
          ((exp (-x) * exp x) * kummerM (μ + a + 1) (a + 1) (-x)) := by ring
    _ = _ := by rw [← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- Inversion of the Kummer-transformed representation of `Real.fracLaguerre`:
`M(μ + a + 1, a + 1, -x) = Γ(μ + 1) * Γ(a + 1) / Γ(μ + a + 1) * exp (-x) * L_μ^{(a)}(x)`. -/
theorem kummerM_add_neg_eq_mul_exp_neg_fracLaguerre {μ a : ℝ} (hμ : ∀ m : ℕ, μ + 1 + m ≠ 0)
    (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (hμa : ∀ m : ℕ, μ + a + 1 + m ≠ 0) (x : ℝ) :
    kummerM (μ + a + 1) (a + 1) (-x) =
      Gamma (μ + 1) * Gamma (a + 1) / Gamma (μ + a + 1) * exp (-x) * fracLaguerre μ a x := by
  have hGμ : Gamma (μ + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg hμ)
  have hGa : Gamma (a + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg ha)
  have hGμa : Gamma (μ + a + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg hμa)
  have h := exp_neg_mul_fracLaguerre_eq_kummerM μ ha x
  rw [mul_assoc _ (exp (-x)), h]
  field_simp [hGμ, hGa, hGμa]

/-- Direct proportionality between damped Kummer and damped fractional Laguerre functions on `ℝ`:
`exp (-x) * M(-μ, a + 1, x) = Γ(μ + 1) * Γ(a + 1) / Γ(μ + a + 1) * exp (-x) * L_μ^{(a)}(x)`. -/
theorem exp_neg_mul_kummerM_neg_eq_fracLaguerre {μ a : ℝ} (hμ : ∀ m : ℕ, μ + 1 + m ≠ 0)
    (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (hμa : ∀ m : ℕ, μ + a + 1 + m ≠ 0) (x : ℝ) :
    exp (-x) * kummerM (-μ) (a + 1) x =
      Gamma (μ + 1) * Gamma (a + 1) / Gamma (μ + a + 1) * exp (-x) * fracLaguerre μ a x := by
  have hGμ : Gamma (μ + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg hμ)
  have hGa : Gamma (a + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg ha)
  have hGμa : Gamma (μ + a + 1) ≠ 0 := Gamma_ne_zero (add_natCast_ne_neg hμa)
  rw [fracLaguerre_eq_gamma_div_mul_kummerM]
  field_simp [hGμ, hGa, hGμa]

/-- Index-shift derivative of `Real.fracLaguerre` in `HasDerivAt` form:
`d/dx L_μ^{(a)}(x) = -L_{μ - 1}^{(a + 1)}(x)` whenever `a + 1 ∉ -ℕ`. -/
theorem hasDerivAt_fracLaguerre (μ : ℝ) {a : ℝ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (x : ℝ) :
    HasDerivAt (fracLaguerre μ a) (-fracLaguerre (μ - 1) (a + 1) x) x := by
  have haC : ∀ m : ℕ, (a : ℂ) + 1 + m ≠ 0 := by
    intro m; exact_mod_cast ha m
  have hc : HasDerivAt (fun t : ℝ ↦ Complex.fracLaguerre (μ : ℂ) (a : ℂ) (t : ℂ))
      (-Complex.fracLaguerre ((μ : ℂ) - 1) ((a : ℂ) + 1) (x : ℂ)) x := by
    simpa [mul_one] using (Complex.hasDerivAt_fracLaguerre (μ : ℂ) haC (x : ℂ)).comp_ofReal
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  change ((-Complex.fracLaguerre ((μ : ℂ) - 1) ((a : ℂ) + 1) (x : ℂ)).re) = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    complex_fracLaguerre_ofReal, Complex.neg_re, Complex.ofReal_re]

/-- Index-shift derivative formula
`deriv (Real.fracLaguerre μ a) x = -Real.fracLaguerre (μ - 1) (a + 1) x` whenever
`a + 1 ∉ -ℕ`. -/
theorem deriv_fracLaguerre (μ : ℝ) {a : ℝ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (x : ℝ) :
    deriv (fracLaguerre μ a) x = -fracLaguerre (μ - 1) (a + 1) x :=
  (hasDerivAt_fracLaguerre μ ha x).deriv

/-- `Real.fracLaguerre μ a` is `C^∞`-smooth on `ℝ` whenever `a + 1 ∉ -ℕ`. -/
theorem contDiff_fracLaguerre (μ : ℝ) {a : ℝ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) :
    ContDiff ℝ ∞ (fracLaguerre μ a) := by
  rw [funext (fracLaguerre_eq_gamma_div_mul_kummerM μ a)]
  exact contDiff_const.mul (contDiff_kummerM (-μ) ha)

/-- `Real.fracLaguerre μ a` is continuous on `ℝ` whenever `a + 1 ∉ -ℕ`. -/
theorem continuous_fracLaguerre (μ : ℝ) {a : ℝ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) :
    Continuous (fracLaguerre μ a) :=
  (contDiff_fracLaguerre μ ha).continuous

/-- **Generalized Laguerre differential equation** on `ℝ`:
`x y''(x) + (a + 1 - x) y'(x) + μ y(x) = 0` for `y = Real.fracLaguerre μ a` whenever
`a + 1 ∉ -ℕ`. -/
theorem fracLaguerre_ode (μ : ℝ) {a : ℝ} (ha : ∀ m : ℕ, a + 1 + m ≠ 0) (x : ℝ) :
    x * deriv (deriv (fracLaguerre μ a)) x + (a + 1 - x) * deriv (fracLaguerre μ a) x +
      μ * fracLaguerre μ a x = 0 := by
  let C : ℝ := Gamma (μ + a + 1) / (Gamma (μ + 1) * Gamma (a + 1))
  have ha1 : ∀ m : ℕ, (a + 1 + 1) + m ≠ 0 := add_one_add_natCast_ne_zero ha
  have hd1 : deriv (fracLaguerre μ a) x = C * deriv (kummerM (-μ) (a + 1)) x := by
    rw [funext (fracLaguerre_eq_gamma_div_mul_kummerM μ a),
      deriv_const_mul _ (hasDerivAt_kummerM (-μ) ha x).differentiableAt]
  have hd2 : deriv (deriv (fracLaguerre μ a)) x =
      C * deriv (deriv (kummerM (-μ) (a + 1))) x := by
    have hfun : deriv (fracLaguerre μ a) = fun t ↦ C * deriv (kummerM (-μ) (a + 1)) t := by
      ext t
      rw [funext (fracLaguerre_eq_gamma_div_mul_kummerM μ a),
        deriv_const_mul _ (hasDerivAt_kummerM (-μ) ha t).differentiableAt]
    have hdiff : DifferentiableAt ℝ (deriv (kummerM (-μ) (a + 1))) x := by
      have hdrv : deriv (kummerM (-μ) (a + 1)) =
          fun t ↦ (-μ) / (a + 1) * kummerM (-μ + 1) (a + 1 + 1) t :=
        funext (deriv_kummerM (-μ) ha)
      rw [hdrv]
      exact (hasDerivAt_kummerM (-μ + 1) ha1 x).differentiableAt.const_mul _
    rw [hfun, deriv_const_mul _ hdiff]
  have hode := kummerM_ode (-μ) ha x
  rw [hd2, hd1, fracLaguerre_eq_gamma_div_mul_kummerM]
  linear_combination C * hode

/-! ### Concrete Witnesses -/

/-- Concrete polynomial witness at `μ = 1`, `a = -1 / 2`:
`Real.fracLaguerre 1 (-1 / 2) x = 1 / 2 - x`. -/
theorem fracLaguerre_one_neg_half (x : ℝ) :
    fracLaguerre 1 (-1 / 2) x = 1 / 2 - x := by
  have ha : ∀ k : ℕ, (-1 / 2 : ℝ) + 1 + k ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := fracLaguerre_natCast 1 ha x
  rw [Nat.cast_one] at h1
  rw [h1, Polynomial.genLaguerre_one]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Concrete non-integer fractional witness at `μ = 1 / 2`, `a = -1 / 2`, `x = 0`:
`Real.fracLaguerre (1 / 2) (-1 / 2) 0 = 2 / Real.pi`. -/
theorem fracLaguerre_half_neg_half_zero :
    fracLaguerre (1 / 2) (-1 / 2) 0 = 2 / Real.pi := by
  rw [fracLaguerre_zero_right, show (1 / 2 : ℝ) + (-1 / 2) + 1 = 1 by norm_num,
    show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by rfl, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Gamma_one, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Gamma_one_half_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  field_simp [hpi.ne']
  linarith [hsq]

end Real

end
