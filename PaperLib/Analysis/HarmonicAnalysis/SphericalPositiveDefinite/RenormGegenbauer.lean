module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity

import PaperLib.Analysis.MvPolynomial.CircleZonal
import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Szegő Renormalized Gegenbauer Polynomials, Spherical Norms, and Poisson Kernel

Extends `PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical`,
`GegenbauerGenerating`, and `GegenbauerPositivity` uniformly down to parameter $\lambda = 0$
(corresponding to the unit circle $\mathbb{S}^1$, i.e. $d = 1$). All declarations are proved
under standard Lean axioms:

1. **Szegő renormalized Gegenbauer polynomials** `PaperLib.Polynomial.renormGegenbauerPoly lam n`
   with derivative scale `PaperLib.Polynomial.deltaGegenbauer lam` ($\delta_\lambda = 2\lambda$ for
   $\lambda \neq 0$, $\delta_0 = 2$): agreeing with `gegenbauerPoly ℝ lam n` for $\lambda \neq 0$,
   and with $C_0^0 = 1$, $C_n^0 = \frac{2}{n} T_n$ ($n \ge 1$) at $\lambda = 0$.
2. **Uniform derivative, integration, parity, positivity, and $L^\infty$ bounds**: the derivative
   identity $(C_{n+1}^\lambda)' = \delta_\lambda C_n^{\lambda + 1}$ and integral identity
   $\int_{-1}^x C_n^\lambda(u)\,du = \delta_{\lambda - 1}^{-1}(C_{n+1}^{\lambda - 1}(x) -
   (-1)^{n+1} C_{n+1}^{\lambda - 1}(1))$ hold uniformly for $\lambda \ge 1$ including $\lambda = 1$
   ($d = 3 \to d = 1$), together with the one-step ratio bound
   $C_{n+1}^{\lambda-1}(1) \le 2\lambda C_n^\lambda(1)$.
3. **Bridge to `sphericalGegenbauerPoly` and exact harmonic dimensions**: identifies
   $P_n^{(d+1)} = (C_n^{(d-1)/2}(1))^{-1} C_n^{(d-1)/2}$ for all $d \ge 1$, computes the exact
   spherical $L^2$ orthogonality and norm $\int_{S^d} (P_n^{(d+1)}(\langle u, e_0\rangle))^2 d\sigma
   = (\dim \mathcal{H}_n(\mathbb{R}^{d+1}))^{-1}$, and deduces the closed dimension formula
   $\dim \mathcal{H}_n(\mathbb{R}^{d+1}) = \frac{2n + d - 1}{d - 1} C_n^{(d-1)/2}(1)$ for $d \ge 2$
   (and $1$ for $n = 0$, $2$ for $n \ge 1$ when $d = 1$).
4. **Spherical Poisson kernel**: proves $\sum_{n=0}^\infty r^n \dim \mathcal{H}_n(\mathbb{R}^{d+1})
   P_n^{(d+1)}(x) = \frac{1 - r^2}{(1 - 2xr + r^2)^{(d+1)/2}} > 0$ for all $d \ge 1$,
   $x \in [-1, 1]$, and $r \in [0, 1)$, together with its unit sphere integral equal to `1`.

## Main declarations

* `PaperLib.Polynomial.deltaGegenbauer`, `PaperLib.Polynomial.deltaGegenbauer_def`,
  `PaperLib.Polynomial.deltaGegenbauer_zero`, `PaperLib.Polynomial.deltaGegenbauer_of_ne_zero`,
  `PaperLib.Polynomial.deltaGegenbauer_pos`, `PaperLib.Polynomial.renormGegenbauerPoly`,
  `PaperLib.Polynomial.renormGegenbauerPoly_def`, `PaperLib.Polynomial.renormGegenbauerPoly_zero`,
  `PaperLib.Polynomial.renormGegenbauerPoly_of_ne_zero`,
  `PaperLib.Polynomial.renormGegenbauerPoly_zero_param_succ`,
  `PaperLib.Polynomial.eval_one_renormGegenbauerPoly_pos`,
  `PaperLib.Polynomial.eval_one_renormGegenbauerPoly_zero_param_succ`,
  `PaperLib.Polynomial.renormGegenbauerPoly_eval_neg`,
  `PaperLib.Polynomial.abs_renormGegenbauerPoly_eval_le`,
  `PaperLib.Polynomial.derivative_renormGegenbauerPoly`,
  `PaperLib.Polynomial.integral_renormGegenbauerPoly`,
  `PaperLib.Polynomial.gegenbauerPoly_shift_sub`,
  `PaperLib.Polynomial.eval_one_renormGegenbauerPoly_step_le`.
* `PaperLib.Polynomial.sphericalGegenbauerPoly_eq_C_inv_mul_renormGegenbauerPoly`,
  `PaperLib.Polynomial.renormGegenbauerPoly_eq_C_mul_sphericalGegenbauerPoly`,
  `PaperLib.Polynomial.abs_sphericalGegenbauerPoly_eval_le`,
  `PaperLib.Polynomial.finrank_harmonicSubmodule_pos`,
  `PaperLib.Polynomial.integral_sphericalGegenbauerPoly_inner_mul_eq_zero`,
  `PaperLib.Polynomial.integral_sphericalGegenbauerPoly_inner_sq`,
  `PaperLib.Polynomial.finrank_harmonicSubmodule_eq_renorm`,
  `PaperLib.Polynomial.finrank_harmonicSubmodule_finTwo`,
  `PaperLib.Polynomial.finrank_mul_sphericalGegenbauerPoly_eq`,
  `PaperLib.Polynomial.hasSum_poissonKernel_sphere`,
  `PaperLib.Polynomial.poissonKernel_sphere_pos`,
  `PaperLib.Polynomial.integral_poissonKernel_sphere`.

## References

* Gábor Szegő, *Orthogonal Polynomials*, Colloquium Publications, vol. 23, American Mathematical
  Society, 1939, `doi:10.1090/coll/023`.
* George E. Andrews, Richard Askey, and Ranjan Roy, *Special Functions*, Cambridge University
  Press, 1999, `doi:10.1017/cbo9781107325937`.
* Yuan Xu, *An integral formula for generalized Gegenbauer polynomials and Jacobi polynomials*,
  Advances in Applied Mathematics (2002), `doi:10.1016/s0196-8858(02)00017-9`.
* D. Daley and E. Porcu, *Dimension walks and Schoenberg spectral measures*, Proceedings of the
  American Mathematical Society (2014), `doi:10.1090/s0002-9939-2014-11894-6`.
* Christian Berg and Emilio Porcu, *From Schoenberg Coefficients to Schoenberg Functions*,
  Constructive Approximation (2016), `doi:10.1007/s00365-016-9323-9`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti.Probability
open MvPolynomial (harmonicSubmodule)
open scoped Nat RealInnerProductSpace

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Szegő scaling $\delta_\lambda$ and renormalized Gegenbauer polynomials $C_n^\lambda$ -/

/-- Szegő Gegenbauer derivative factor: `deltaGegenbauer lam = 2` when `lam = 0`, and
`2 * lam` otherwise. -/
@[expose] def deltaGegenbauer (lam : ℝ) : ℝ :=
  if lam = 0 then 2 else 2 * lam

/-- Definitional formula for `PaperLib.Polynomial.deltaGegenbauer`. -/
theorem deltaGegenbauer_def (lam : ℝ) :
    deltaGegenbauer lam = if lam = 0 then 2 else 2 * lam := rfl

@[simp, grind =]
theorem deltaGegenbauer_zero : deltaGegenbauer 0 = 2 := by simp [deltaGegenbauer]

@[simp, grind =]
theorem deltaGegenbauer_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    deltaGegenbauer lam = 2 * lam := by simp [deltaGegenbauer, hlam]

/-- Positivity of `PaperLib.Polynomial.deltaGegenbauer lam` for all `0 ≤ lam`. -/
theorem deltaGegenbauer_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < deltaGegenbauer lam := by
  by_cases h0 : lam = 0
  · subst h0; simp
  · rw [deltaGegenbauer_of_ne_zero h0]; exact mul_pos two_pos (lt_of_le_of_ne hlam (Ne.symm h0))

/-- Szegő's renormalized classical Gegenbauer polynomial $C_n^\lambda \in \mathbb{R}[X]$, agreeing
with `gegenbauerPoly ℝ lam n` for `lam ≠ 0`, and given at `lam = 0` by $C_0^0 = 1$ and
$C_n^0 = \frac{2}{n} T_n$ ($n \ge 1$). -/
@[expose] def renormGegenbauerPoly (lam : ℝ) (n : ℕ) : ℝ[X] :=
  if lam = 0 then
    if n = 0 then 1 else C (2 / (n : ℝ)) * Chebyshev.T ℝ (n : ℤ)
  else
    gegenbauerPoly ℝ lam n

/-- Definitional formula for `PaperLib.Polynomial.renormGegenbauerPoly`. -/
theorem renormGegenbauerPoly_def (lam : ℝ) (n : ℕ) :
    renormGegenbauerPoly lam n =
      if lam = 0 then
        if n = 0 then 1 else C (2 / (n : ℝ)) * Chebyshev.T ℝ (n : ℤ)
      else
        gegenbauerPoly ℝ lam n := rfl

@[simp, grind =]
theorem renormGegenbauerPoly_zero (lam : ℝ) : renormGegenbauerPoly lam 0 = 1 := by
  by_cases h0 : lam = 0 <;> simp [renormGegenbauerPoly, h0]

@[simp, grind =]
theorem renormGegenbauerPoly_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    renormGegenbauerPoly lam n = gegenbauerPoly ℝ lam n := by
  simp [renormGegenbauerPoly, hlam]

@[simp, grind =]
theorem renormGegenbauerPoly_zero_param_succ (n : ℕ) :
    renormGegenbauerPoly 0 (n + 1) = C (2 / ((n : ℝ) + 1)) * Chebyshev.T ℝ ((n : ℤ) + 1) := by
  simp [renormGegenbauerPoly]

/-- Value at `x = 1` of `PaperLib.Polynomial.renormGegenbauerPoly lam n`: strictly positive
for all `0 ≤ lam` and `n : ℕ`. -/
theorem eval_one_renormGegenbauerPoly_pos {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    0 < (renormGegenbauerPoly lam n).eval 1 := by
  by_cases h0 : lam = 0
  · subst h0
    rcases n with _ | n
    · simp
    · rw [renormGegenbauerPoly_zero_param_succ, eval_mul, eval_C,
        Chebyshev.T_eval_one, mul_one]
      positivity
  · rw [renormGegenbauerPoly_of_ne_zero h0]
    exact eval_one_gegenbauerPoly_pos (lt_of_le_of_ne hlam (Ne.symm h0)) n

/-- Value at `x = 1` of `PaperLib.Polynomial.renormGegenbauerPoly 0 (n + 1)`: equals
`2 / (n + 1)`. -/
theorem eval_one_renormGegenbauerPoly_zero_param_succ (n : ℕ) :
    (renormGegenbauerPoly 0 (n + 1)).eval 1 = 2 / ((n : ℝ) + 1) := by
  rw [renormGegenbauerPoly_zero_param_succ, eval_mul, eval_C, Chebyshev.T_eval_one, mul_one]

/-- Parity symmetry `(renormGegenbauerPoly lam n).eval (-t) = (-1)^n * eval t`. -/
theorem renormGegenbauerPoly_eval_neg (lam : ℝ) (n : ℕ) (t : ℝ) :
    (renormGegenbauerPoly lam n).eval (-t) =
      (-1 : ℝ) ^ n * (renormGegenbauerPoly lam n).eval t := by
  by_cases h0 : lam = 0
  · subst h0
    rcases n with _ | n
    · simp
    · rw [renormGegenbauerPoly_zero_param_succ, eval_mul, eval_C, eval_mul, eval_C,
        Chebyshev.T_eval_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
        Int.cast_negOnePow_natCast]
      ring
  · rw [renormGegenbauerPoly_of_ne_zero h0, gegenbauerPoly_eval_neg]

/-- Uniform bound on `[-1, 1]` for `0 ≤ lam`: `|C_n^λ(t)| ≤ C_n^λ(1)`. -/
theorem abs_renormGegenbauerPoly_eval_le {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(renormGegenbauerPoly lam n).eval t| ≤ (renormGegenbauerPoly lam n).eval 1 := by
  by_cases h0 : lam = 0
  · subst h0
    rcases n with _ | n
    · simp
    · rw [renormGegenbauerPoly_zero_param_succ, eval_mul, eval_C, eval_mul, eval_C,
        Chebyshev.T_eval_one, mul_one, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 / ((n : ℝ) + 1))]
      have hT : |(Chebyshev.T ℝ ((n : ℤ) + 1)).eval t| ≤ 1 := by
        rw [← Real.cos_arccos ht.1 ht.2, Chebyshev.T_real_cos]
        exact Real.abs_cos_le_one _
      exact (mul_le_of_le_one_right (by positivity) hT)
  · rw [renormGegenbauerPoly_of_ne_zero h0]
    exact abs_gegenbauerPoly_eval_le_eval_one (lt_of_le_of_ne hlam (Ne.symm h0)) n ht

/-- Uniform derivative shift identity for `0 ≤ lam`:
`(renormGegenbauerPoly lam (n + 1)).derivative = C (deltaGegenbauer lam) *`
`renormGegenbauerPoly (lam + 1) n`. -/
theorem derivative_renormGegenbauerPoly {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    (renormGegenbauerPoly lam (n + 1)).derivative =
      C (deltaGegenbauer lam) * renormGegenbauerPoly (lam + 1) n := by
  have h1 : lam + 1 ≠ 0 := by linarith
  rw [renormGegenbauerPoly_of_ne_zero h1]
  by_cases h0 : lam = 0
  · subst h0
    rw [zero_add, deltaGegenbauer_zero, renormGegenbauerPoly_zero_param_succ,
      derivative_C_mul, Chebyshev.T_derivative_eq_U, Int.cast_add, Int.cast_natCast,
      Int.cast_one, add_sub_cancel_right, gegenbauerPoly_one_eq_chebyshevU]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [← mul_assoc, show C (2 / ((n : ℝ) + 1)) * ((n : ℝ[X]) + 1) = C 2 by
      rw [← C_eq_natCast, ← C_1, ← C_add, ← C_mul,
        show (2 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 2 by field_simp [hn1]]]
  · rw [renormGegenbauerPoly_of_ne_zero h0, deltaGegenbauer_of_ne_zero h0,
      derivative_gegenbauerPoly]

/-- Exact antiderivative identity on `[-1, x]` for `1 ≤ lam`:
`∫ u in -1..x, (renormGegenbauerPoly lam n).eval u = (deltaGegenbauer (lam - 1))⁻¹ *`
`((renormGegenbauerPoly (lam - 1) (n + 1)).eval x - (-1)^(n + 1) * eval 1)`. -/
theorem integral_renormGegenbauerPoly {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) (x : ℝ) :
    ∫ u in (-1 : ℝ)..x, (renormGegenbauerPoly lam n).eval u =
      (deltaGegenbauer (lam - 1))⁻¹ *
        ((renormGegenbauerPoly (lam - 1) (n + 1)).eval x -
          (-1 : ℝ) ^ (n + 1) * (renormGegenbauerPoly (lam - 1) (n + 1)).eval 1) := by
  have hlam1 : 0 ≤ lam - 1 := by linarith
  have hδ : deltaGegenbauer (lam - 1) ≠ 0 := (deltaGegenbauer_pos hlam1).ne'
  let P := renormGegenbauerPoly (lam - 1) (n + 1)
  have hderiv_P : P.derivative = C (deltaGegenbauer (lam - 1)) * renormGegenbauerPoly lam n := by
    simpa only [sub_add_cancel] using derivative_renormGegenbauerPoly hlam1 n
  have hF : ∀ u ∈ uIcc (-1 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ (deltaGegenbauer (lam - 1))⁻¹ * P.eval t)
        ((renormGegenbauerPoly lam n).eval u) u := fun u _ ↦ by
    have hd := (_root_.Polynomial.hasDerivAt P u).const_mul (deltaGegenbauer (lam - 1))⁻¹
    refine hd.congr_deriv ?_
    rw [hderiv_P, eval_mul, eval_C, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
  have hint : IntervalIntegrable (fun u : ℝ ↦ (renormGegenbauerPoly lam n).eval u)
      volume (-1) x := (renormGegenbauerPoly lam n).continuous.intervalIntegrable (-1) x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint,
    show P.eval (-1) = (-1 : ℝ) ^ (n + 1) * P.eval 1 from
      renormGegenbauerPoly_eval_neg (lam - 1) (n + 1) 1]
  ring

/-! ### Bridge to `sphericalGegenbauerPoly` and exact harmonic dimensions -/

/-- Exact proportionality between `sphericalGegenbauerPoly ℝ (d + 1) n` and
`renormGegenbauerPoly ((d - 1) / 2) n` for all `1 ≤ d` and `n : ℕ`. -/
theorem sphericalGegenbauerPoly_eq_C_inv_mul_renormGegenbauerPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    sphericalGegenbauerPoly ℝ (d + 1) n =
      C ((renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1)⁻¹ *
        renormGegenbauerPoly (((d : ℝ) - 1) / 2) n := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [show (1 : ℕ) + 1 = 2 by rfl, sphericalGegenbauerPoly_two_dim_eq_chebyshevT,
      show (((1 : ℕ) : ℝ) - 1) / 2 = 0 by norm_num]
    rcases n with _ | n
    · simp
    · rw [renormGegenbauerPoly_zero_param_succ, eval_mul, eval_C, Chebyshev.T_eval_one, mul_one,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]
      push_cast; rfl
  · have h3 : 3 ≤ d + 1 := by omega
    have hlam : ((d : ℝ) - 1) / 2 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ h3 n,
      show (((d + 1 : ℕ) : ℝ) - 2) / 2 = ((d : ℝ) - 1) / 2 by push_cast; ring,
      renormGegenbauerPoly_of_ne_zero hlam]

/-- Inverted proportionality `renormGegenbauerPoly ((d - 1) / 2) n = C (eval 1) * P_n^{(d+1)}`
for all `1 ≤ d` and `n : ℕ`. -/
theorem renormGegenbauerPoly_eq_C_mul_sphericalGegenbauerPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    renormGegenbauerPoly (((d : ℝ) - 1) / 2) n =
      C ((renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1) *
        sphericalGegenbauerPoly ℝ (d + 1) n := by
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpos : (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1 ≠ 0 :=
    (eval_one_renormGegenbauerPoly_pos hlam n).ne'
  rw [sphericalGegenbauerPoly_eq_C_inv_mul_renormGegenbauerPoly hd n, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hpos, map_one, one_mul]

/-- Positivity of the degree-`l` spherical harmonic dimension on $S^d \subset \mathbb{R}^{d+1}$ for
all `1 ≤ d` and `l : ℕ`. -/
theorem finrank_harmonicSubmodule_pos {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    0 < Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ l) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [MvPolynomial.finrank_harmonicSubmodule_fin_two l]
    split_ifs <;> decide
  · have hreal : (0 : ℝ) < (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ l) : ℝ) := by
      rw [MvPolynomial.finrank_harmonicSubmodule_fin_succ_eq_eval_one_gegenbauerPoly hd2 l]
      have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
      exact mul_pos (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith))
        (eval_one_gegenbauerPoly_pos hlam l)
    exact_mod_cast hreal

/-- Spherical orthogonality of `sphericalGegenbauerPoly ℝ (d + 1)` against `uniformSphereMeasure`
for `1 ≤ d` and `m ≠ n`. -/
theorem integral_sphericalGegenbauerPoly_inner_mul_eq_zero {d : ℕ} (hd : 1 ≤ d) {m n : ℕ}
    (hmn : m ≠ n) (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (sphericalGegenbauerPoly ℝ (d + 1) m).eval ⟪u.1, e₀.1⟫ *
          (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  have hd2 : 2 ≤ d + 1 := by omega
  let cm : ℝ := (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)
  let cn : ℝ := (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)
  have hcm : cm ≠ 0 := Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_pos hd m).ne'
  have hcn : cn ≠ 0 := Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_pos hd n).ne'
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (sphericalGegenbauerPoly ℝ (d + 1) m).eval ⟪u.1, e₀.1⟫ *
          (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫) =
      fun u ↦ (cm⁻¹ * cn⁻¹) *
        ((MvPolynomial.zonalHarmonic m e₀ :
            C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) u *
          (MvPolynomial.zonalHarmonic n e₀ :
            C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) u) := by
    ext u
    have hm := InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
      hd2 m e₀ u
    have hn := InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
      hd2 n e₀ u
    have hm' : (sphericalGegenbauerPoly ℝ (d + 1) m).eval ⟪u.1, e₀.1⟫ =
        cm⁻¹ * (MvPolynomial.zonalHarmonic m e₀ : C(_, ℝ)) u := by
      change (MvPolynomial.zonalHarmonic m e₀ : C(_, ℝ)) u = cm * _ at hm
      rw [hm]; field_simp [hcm]
    have hn' : (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫ =
        cn⁻¹ * (MvPolynomial.zonalHarmonic n e₀ : C(_, ℝ)) u := by
      change (MvPolynomial.zonalHarmonic n e₀ : C(_, ℝ)) u = cn * _ at hn
      rw [hn]; field_simp [hcn]
    rw [hm', hn']
    ring
  rw [hfun, integral_const_mul]
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      (MvPolynomial.zonalHarmonic m e₀).2 with ⟨pm, hpm, hpmeq⟩
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      (MvPolynomial.zonalHarmonic n e₀).2 with ⟨pn, hpn, hpneq⟩
  rw [← hpmeq, ← hpneq,
    MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hpm hpn hmn, mul_zero]

/-- Exact spherical `L²` norm of `sphericalGegenbauerPoly ℝ (d + 1) n` against
`uniformSphereMeasure` for `1 ≤ d`: equals `(dim H_n(ℝ^{d+1}))⁻¹`. -/
theorem integral_sphericalGegenbauerPoly_inner_sq {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ((sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)⁻¹ := by
  have hd2 : 2 ≤ d + 1 := by omega
  let cn : ℝ := (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)
  have hcn : cn ≠ 0 := Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_pos hd n).ne'
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        ((sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫) ^ 2) =
      fun u ↦ (cn⁻¹ * cn⁻¹) *
        ((MvPolynomial.zonalHarmonic n e₀ :
            C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) u *
          (MvPolynomial.zonalHarmonic n e₀ :
            C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) u) := by
    ext u
    have hn := InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
      hd2 n e₀ u
    have hn' : (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫ =
        cn⁻¹ * (MvPolynomial.zonalHarmonic n e₀ : C(_, ℝ)) u := by
      change (MvPolynomial.zonalHarmonic n e₀ : C(_, ℝ)) u = cn * _ at hn
      rw [hn]; field_simp [hcn]
    rw [hn']; ring
  rw [hfun, integral_const_mul, MvPolynomial.integral_zonalHarmonic_mul,
    MvPolynomial.zonalHarmonic_apply_self]
  change (cn⁻¹ * cn⁻¹) * cn = cn⁻¹
  field_simp [hcn]

/-- Closed harmonic dimension formula in terms of `renormGegenbauerPoly` for `2 ≤ d`:
`dim H_n(ℝ^{d+1}) = ((2n + d - 1) / (d - 1)) * C_n^{(d-1)/2}(1)`. -/
theorem finrank_harmonicSubmodule_eq_renorm {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) =
      ((2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1 := by
  have hlam : ((d : ℝ) - 1) / 2 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [MvPolynomial.finrank_harmonicSubmodule_fin_succ_eq_eval_one_gegenbauerPoly hd n,
    renormGegenbauerPoly_of_ne_zero hlam]

/-- Planar harmonic dimension for `d = 1`: `dim H_n(ℝ^2) = if n = 0 then 1 else 2`. -/
theorem finrank_harmonicSubmodule_finTwo (n : ℕ) :
    Module.finrank ℝ (harmonicSubmodule (Fin 2) ℝ n) = if n = 0 then 1 else 2 :=
  MvPolynomial.finrank_harmonicSubmodule_fin_two n

/-- Relation between `dim H_n(ℝ^{d+1}) * P_n^{(d+1)}(x)` and `renormGegenbauerPoly ((d-1)/2) n`
for `2 ≤ d`. -/
theorem finrank_mul_sphericalGegenbauerPoly_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (x : ℝ) :
    (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval x =
      ((2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlam0 : 0 ≤ ((d : ℝ) - 1) / 2 := by linarith
  have hpos := (eval_one_renormGegenbauerPoly_pos hlam0 n).ne'
  rw [finrank_harmonicSubmodule_eq_renorm hd n,
    sphericalGegenbauerPoly_eq_C_inv_mul_renormGegenbauerPoly (by omega : 1 ≤ d) n,
    eval_mul, eval_C]
  field_simp [hpos]

private lemma gegenbauer_shift_core (lam : ℝ) (k : ℕ)
    (hA1 : C (((k + 1 : ℕ) : ℝ) + lam) * gegenbauerPoly ℝ lam (k + 1) =
      C lam * (gegenbauerPoly ℝ (lam + 1) (k + 1) -
        if k + 1 < 2 then 0 else gegenbauerPoly ℝ (lam + 1) (k + 1 - 2)))
    (hB0 : C ((k : ℝ) + 2 * lam) * gegenbauerPoly ℝ lam k =
      C (2 * lam) * (gegenbauerPoly ℝ (lam + 1) k -
        if k = 0 then 0 else X * gegenbauerPoly ℝ (lam + 1) (k - 1))) :
    C ((k : ℝ) + 2) * gegenbauerPoly ℝ lam (k + 2) =
      C (2 * lam) * (X * gegenbauerPoly ℝ (lam + 1) (k + 1) - gegenbauerPoly ℝ (lam + 1) k) := by
  have hrec := gegenbauerPoly_recurrence ℝ lam k
  rw [smul_eq_C_mul] at hrec
  have hstep : C (2 * ((k : ℝ) + 1 + lam)) * X * gegenbauerPoly ℝ lam (k + 1) =
      C 2 * X * (C (((k + 1 : ℕ) : ℝ) + lam) * gegenbauerPoly ℝ lam (k + 1)) := by
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]; ring
  rw [hrec, hstep, hA1, hB0]
  rcases k with _ | k'
  · simp only [Nat.zero_add, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
      gegenbauerPoly_zero, map_mul, map_ofNat]; ring
  · simp only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
      show k' + 1 + 1 - 2 = k' by omega, Nat.succ_ne_zero,
      show k' + 1 - 1 = k' by omega, map_mul, map_ofNat]; ring

private lemma gegenbauer_shift_pair (lam : ℝ) (n : ℕ) :
    (C ((n : ℝ) + lam) * gegenbauerPoly ℝ lam n =
      C lam * (gegenbauerPoly ℝ (lam + 1) n -
        if n < 2 then 0 else gegenbauerPoly ℝ (lam + 1) (n - 2))) ∧
    (C ((n : ℝ) + 2 * lam) * gegenbauerPoly ℝ lam n =
      C (2 * lam) * (gegenbauerPoly ℝ (lam + 1) n -
        if n = 0 then 0 else X * gegenbauerPoly ℝ (lam + 1) (n - 1))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => constructor <;> simp
    | 1 =>
      constructor
      · simp only [Nat.cast_one, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
          gegenbauerPoly_one, map_add, map_mul, map_ofNat, map_one]; ring
      · simp only [Nat.cast_one, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, gegenbauerPoly_one,
          gegenbauerPoly_zero, mul_one, map_add, map_mul, map_ofNat, map_one]; ring
    | k + 2 =>
      have hn2 : (C ((k : ℝ) + 2) : ℝ[X]) ≠ 0 := by
        rw [Ne, C_eq_zero]; exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hrec1 := gegenbauerPoly_recurrence ℝ (lam + 1) k
      rw [smul_eq_C_mul] at hrec1
      have hcore := gegenbauer_shift_core lam k (ih (k + 1) (by omega)).1 (ih k (by omega)).2
      constructor
      · simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel,
          show ((k + 2 : ℕ) : ℝ) + lam = (k : ℝ) + 2 + lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : ℝ) + 2) * (gegenbauerPoly ℝ (lam + 1) (k + 2) -
            gegenbauerPoly ℝ (lam + 1) k) =
            C (2 * ((k : ℝ) + 2 + lam)) * (X * gegenbauerPoly ℝ (lam + 1) (k + 1) -
              gegenbauerPoly ℝ (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        simp only [map_mul, map_add, map_ofNat] at hcore hdiff ⊢
        linear_combination (C (k : ℝ) + 2 + C lam) * hcore - C lam * hdiff
      · simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
          show ((k + 2 : ℕ) : ℝ) + 2 * lam = (k : ℝ) + 2 + 2 * lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : ℝ) + 2) * (gegenbauerPoly ℝ (lam + 1) (k + 2) -
            X * gegenbauerPoly ℝ (lam + 1) (k + 1)) =
            C ((k : ℝ) + 2 + 2 * lam) * (X * gegenbauerPoly ℝ (lam + 1) (k + 1) -
              gegenbauerPoly ℝ (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        linear_combination C ((k : ℝ) + 2 + 2 * lam) * hcore - C (2 * lam) * hdiff

/-- Gegenbauer parameter-difference identity in `ℝ[X]`:
`C (n + lam) * C_n^λ = C lam * (C_n^{λ+1} - C_{n-2}^{λ+1})`. -/
theorem gegenbauerPoly_shift_sub (lam : ℝ) (n : ℕ) :
    C ((n : ℝ) + lam) * gegenbauerPoly ℝ lam n =
      C lam * (gegenbauerPoly ℝ (lam + 1) n -
        if n < 2 then 0 else gegenbauerPoly ℝ (lam + 1) (n - 2)) :=
  (gegenbauer_shift_pair lam n).1

/-- Uniform one-step parameter-drop ratio bound for `1 ≤ lam`:
`eval 1 (renormGegenbauerPoly (lam - 1) (n + 1)) ≤ (2 * lam) * eval 1 (renormGegenbauerPoly lam n)`.
-/
theorem eval_one_renormGegenbauerPoly_step_le {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) :
    (renormGegenbauerPoly (lam - 1) (n + 1)).eval 1 ≤
      (2 * lam) * (renormGegenbauerPoly lam n).eval 1 := by
  have hlam0 : 0 < lam := by linarith
  rcases eq_or_lt_of_le hlam with rfl | hlam1
  · rw [sub_self, renormGegenbauerPoly_zero_param_succ, eval_mul, eval_C,
      Chebyshev.T_eval_one, mul_one, renormGegenbauerPoly_of_ne_zero one_ne_zero,
      gegenbauerPoly_one_eq_chebyshevU, Chebyshev.U_eval_one, mul_one]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 2 / ((n : ℝ) + 1) ≤ 2 := div_le_self zero_le_two hn1
    have h2n : 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
    exact hdiv.trans h2n
  · have hlam_sub : 0 < lam - 1 := by linarith
    have hne1 : lam - 1 ≠ 0 := hlam_sub.ne'
    have hne2 : lam ≠ 0 := hlam0.ne'
    rw [renormGegenbauerPoly_of_ne_zero hne1, renormGegenbauerPoly_of_ne_zero hne2,
      eval_one_gegenbauerPoly_eq_gamma hlam_sub (n + 1),
      eval_one_gegenbauerPoly_eq_gamma hlam0 n]
    have h2m1_pos : 0 < 2 * lam - 1 := by linarith
    have h2m2_pos : 0 < 2 * lam - 2 := by linarith
    have hn2lam_pos : 0 < (n : ℝ) + 2 * lam - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hG1 : Real.Gamma (2 * lam) = (2 * lam - 1) * (2 * lam - 2) * Real.Gamma (2 * lam - 2) := by
      calc Real.Gamma (2 * lam)
          = Real.Gamma ((2 * lam - 1) + 1) := by ring_nf
        _ = (2 * lam - 1) * Real.Gamma (2 * lam - 1) := Real.Gamma_add_one h2m1_pos.ne'
        _ = (2 * lam - 1) * Real.Gamma ((2 * lam - 2) + 1) := by ring_nf
        _ = (2 * lam - 1) * ((2 * lam - 2) * Real.Gamma (2 * lam - 2)) := by
            rw [Real.Gamma_add_one h2m2_pos.ne']
        _ = (2 * lam - 1) * (2 * lam - 2) * Real.Gamma (2 * lam - 2) := by ring
    have hG2 : Real.Gamma ((n : ℝ) + 2 * lam) =
        ((n : ℝ) + 2 * lam - 1) * Real.Gamma ((n : ℝ) + 2 * lam - 1) := by
      calc Real.Gamma ((n : ℝ) + 2 * lam)
          = Real.Gamma (((n : ℝ) + 2 * lam - 1) + 1) := by ring_nf
        _ = ((n : ℝ) + 2 * lam - 1) * Real.Gamma ((n : ℝ) + 2 * lam - 1) :=
            Real.Gamma_add_one hn2lam_pos.ne'
    have hGnum_pos : 0 < Real.Gamma ((n : ℝ) + 2 * lam - 1) :=
      Real.Gamma_pos_of_pos hn2lam_pos
    have hGden_pos : 0 < Real.Gamma (2 * lam - 2) := Real.Gamma_pos_of_pos h2m2_pos
    have hfac_pos : 0 < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [show (((n + 1 : ℕ) : ℝ) + 2 * (lam - 1)) = (n : ℝ) + 2 * lam - 1 by push_cast; ring,
      show 2 * (lam - 1) = 2 * lam - 2 by ring,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hG1, hG2]
    have hLHS_eq : Real.Gamma ((n : ℝ) + 2 * lam - 1) /
          (((n : ℝ) + 1) * (n ! : ℝ) * Real.Gamma (2 * lam - 2)) =
        ((2 * lam - 1) * (2 * lam - 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2 * lam - 1))) *
          (((n : ℝ) + 2 * lam - 1) * Real.Gamma ((n : ℝ) + 2 * lam - 1) /
            ((n ! : ℝ) * ((2 * lam - 1) * (2 * lam - 2) * Real.Gamma (2 * lam - 2)))) := by
      field_simp [hGnum_pos.ne', hGden_pos.ne', hfac_pos.ne',
        h2m1_pos.ne', h2m2_pos.ne', hn2lam_pos.ne']
    rw [hLHS_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hden_ge : 2 * lam - 1 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2 * lam - 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (2 * lam - 1) * (2 * lam - 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2 * lam - 1))
        ≤ (2 * lam - 1) * (2 * lam - 2) / (2 * lam - 1) :=
          div_le_div_of_nonneg_left (by positivity) h2m1_pos hden_ge
      _ = 2 * lam - 2 := by field_simp [h2m1_pos.ne']
      _ ≤ 2 * lam := by linarith

/-! ### Spherical Poisson kernel -/

/-- Positivity of the spherical Poisson kernel `(1 - r^2) / (1 - 2 x r + r^2)^((d+1)/2)`
for `x ∈ [-1, 1]` and `0 ≤ r < 1`. -/
theorem poissonKernel_sphere_pos (d : ℕ) {x r : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (1 - r ^ 2) / (1 - 2 * x * r + r ^ 2) ^ (((d : ℝ) + 1) / 2) := by
  have hnum : 0 < 1 - r ^ 2 := by nlinarith
  have hquad : 0 < 1 - 2 * x * r + r ^ 2 := by
    have hxr : x * r ≤ r := mul_le_of_le_one_left hr0 hx.2
    nlinarith [sq_nonneg (1 - r)]
  exact div_pos hnum (Real.rpow_pos_of_pos hquad _)

/-- **Spherical Poisson kernel expansion** for all `1 ≤ d`, `x ∈ [-1, 1]`, and `0 ≤ r < 1`:
`∑_{n=0}^∞ r^n dim H_n(ℝ^{d+1}) P_n^{(d+1)}(x) = (1 - r^2) / (1 - 2 x r + r^2)^((d+1)/2)`. -/
theorem hasSum_poissonKernel_sphere {d : ℕ} (hd : 1 ≤ d) {x r : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ n * (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval x)
      ((1 - r ^ 2) / (1 - 2 * x * r + r ^ 2) ^ (((d : ℝ) + 1) / 2)) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · -- `d = 1`: planar circle Poisson kernel `1 + 2 ∑_{n ≥ 1} r^n T_n(x)`
    set θ : ℝ := Real.arccos x
    have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ < 1 := by
      have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hexp, mul_one]
      exact hr1
    have hgeom : HasSum (fun n : ℕ ↦ z ^ n) (1 - z)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hz_norm
    have hcomb : HasSum (fun n : ℕ ↦ (2 : ℂ) * z ^ n - if n = 0 then (1 : ℂ) else 0)
        (2 * (1 - z)⁻¹ - 1) :=
      (hgeom.const_smul (2 : ℂ)).sub (hasSum_ite_eq 0 (1 : ℂ))
    have hre := Complex.reCLM.hasSum hcomb
    have hz_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖z‖ = ‖(1 : ℂ)‖ := congrArg norm h.symm
      rw [norm_one] at this
      linarith
    have hrhs : (Complex.reCLM (2 * (1 - z)⁻¹ - 1)) =
        (1 - r ^ 2) / (1 - 2 * x * r + r ^ 2) ^ (((1 : ℝ) + 1) / 2) := by
      have hden_sq : Complex.normSq (1 - z) = 1 - 2 * x * r + r ^ 2 := by
        rw [Complex.normSq_apply]
        have hz_re : z.re = r * x := by
          dsimp [z]
          rw [mul_comm Complex.I (θ : ℂ), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, hcosθ]
        have hz_im : z.im = r * Real.sin θ := by
          dsimp [z]
          rw [mul_comm Complex.I (θ : ℂ), Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        have hsin_sq : Real.sin θ ^ 2 = 1 - x ^ 2 := by
          rw [← hcosθ]
          linear_combination Real.sin_sq_add_cos_sq θ
        rw [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hz_re, hz_im]
        calc (1 - r * x) * (1 - r * x) + (0 - r * Real.sin θ) * (0 - r * Real.sin θ)
            = 1 - 2 * x * r + r ^ 2 * (x ^ 2 + Real.sin θ ^ 2) := by ring
          _ = 1 - 2 * x * r + r ^ 2 := by rw [hsin_sq]; ring
      have hnum_eq : (2 * (1 - z)⁻¹ - 1) = (1 + z) * starRingEnd ℂ (1 - z) /
          ((Complex.normSq (1 - z) : ℝ) : ℂ) := by
        have hinv : (1 - z)⁻¹ = starRingEnd ℂ (1 - z) / ((Complex.normSq (1 - z) : ℝ) : ℂ) := by
          rw [Complex.inv_def, Complex.ofReal_inv, div_eq_mul_inv]
        rw [hinv]
        have hnsq_ne : ((Complex.normSq (1 - z) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Complex.normSq_pos.mpr hz_ne).ne'
        have hconj_mul : (1 - z) * starRingEnd ℂ (1 - z) = ((Complex.normSq (1 - z) : ℝ) : ℂ) :=
          Complex.mul_conj (1 - z)
        field_simp [hnsq_ne]
        linear_combination hconj_mul
      change (2 * (1 - z)⁻¹ - 1).re = _
      rw [hnum_eq, Complex.div_ofReal_re, hden_sq,
        show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one]
      have hprod_re : ((1 + z) * starRingEnd ℂ (1 - z)).re = 1 - r ^ 2 := by
        have hz_nsq : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
          have hz_norm_sq : ‖z‖ ^ 2 = r ^ 2 := by
            have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
              rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hexp, mul_one]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hz_norm_sq
          exact hz_norm_sq
        simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
          Complex.conj_re, Complex.sub_re, Complex.conj_im, Complex.sub_im, zero_add, zero_sub]
        linarith
      rw [hprod_re]
    rw [hrhs] at hre
    have hre' : HasSum (fun b : ℕ ↦ Complex.reCLM ((2 : ℂ) * z ^ b -
        if b = 0 then (1 : ℂ) else 0))
        ((1 - r ^ 2) / (1 - 2 * x * r + r ^ 2) ^ ((((1 : ℕ) : ℝ) + 1) / 2)) := by
      simpa only [Nat.cast_one] using hre
    refine hre'.congr_fun fun n ↦ ?_
    rw [show (1 : ℕ) + 1 = 2 by rfl, finrank_harmonicSubmodule_finTwo n,
      sphericalGegenbauerPoly_two_dim_eq_chebyshevT, ← hcosθ, Chebyshev.T_real_cos]
    have hpow : z ^ n = ((r ^ n : ℝ) : ℂ) * Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp [z]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2
      push_cast; ring
    change r ^ n * ((if n = 0 then 1 else 2 : ℕ) : ℝ) * Real.cos ((n : ℤ) * θ) =
      ((2 : ℂ) * z ^ n - if n = 0 then (1 : ℂ) else 0).re
    rw [hpow, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero, Int.cast_natCast]
    rcases n with _ | n <;> simp <;> ring
  · -- `2 ≤ d`: shift identity on `C_n^{λ+1}`
    set lam : ℝ := ((d : ℝ) - 1) / 2
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hlam : 0 < lam := by dsimp [lam]; linarith
    have hlam1 : 0 < lam + 1 := by linarith
    have ht_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
    have hG := hasSum_gegenbauerPoly_mul_pow hlam1 hx ht_abs
    have hG_shift : HasSum
        (fun n : ℕ ↦ (if n < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) (n - 2)).eval x) * r ^ n)
        (r ^ 2 * (1 - 2 * x * r + r ^ 2) ^ (-(lam + 1))) := by
      rw [← hasSum_nat_add_iff' 2]
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        show (0 : ℕ) < 2 by omega, ↓reduceIte, zero_mul, add_zero,
        show (1 : ℕ) < 2 by omega, show ∀ m : ℕ, ¬(m + 2 < 2) from fun m ↦ by omega,
        Nat.add_sub_cancel, sub_zero]
      exact (hG.mul_left (r ^ 2)).congr_fun fun m ↦ by rw [pow_add]; ring
    have hdiff := hG.sub hG_shift
    have hrhs : (1 - 2 * x * r + r ^ 2) ^ (-(lam + 1)) -
          r ^ 2 * (1 - 2 * x * r + r ^ 2) ^ (-(lam + 1)) =
        (1 - r ^ 2) / (1 - 2 * x * r + r ^ 2) ^ (((d : ℝ) + 1) / 2) := by
      have hexp : lam + 1 = ((d : ℝ) + 1) / 2 := by dsimp [lam]; ring
      rw [hexp, Real.rpow_neg (by
        have hxr : x * r ≤ r := mul_le_of_le_one_left hr0 hx.2
        nlinarith [sq_nonneg (1 - r)]), div_eq_mul_inv]
      ring
    rw [hrhs] at hdiff
    have hterm (n : ℕ) :
        (gegenbauerPoly ℝ (lam + 1) n).eval x * r ^ n -
          (if n < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) (n - 2)).eval x) * r ^ n =
        r ^ n * (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
          (sphericalGegenbauerPoly ℝ (d + 1) n).eval x := by
      have hsh := congrArg (eval x) (gegenbauerPoly_shift_sub lam n)
      simp only [eval_mul, eval_C, eval_sub] at hsh
      have hite : (if n < 2 then (0 : ℝ[X]) else gegenbauerPoly ℝ (lam + 1) (n - 2)).eval x =
          if n < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) (n - 2)).eval x := by
        split_ifs <;> simp
      rw [hite] at hsh
      have heq_coeff : ((n : ℝ) + lam) / lam = (2 * (n : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1) := by
        dsimp [lam]; field_simp [hlam.ne', (by linarith : (d : ℝ) - 1 ≠ 0)]; ring
      rw [mul_assoc, finrank_mul_sphericalGegenbauerPoly_eq hd2 n x, ← heq_coeff,
        show lam = ((d : ℝ) - 1) / 2 from rfl, renormGegenbauerPoly_of_ne_zero hlam.ne']
      calc (gegenbauerPoly ℝ (lam + 1) n).eval x * r ^ n -
            (if n < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) (n - 2)).eval x) * r ^ n
          = r ^ n * ((lam * ((gegenbauerPoly ℝ (lam + 1) n).eval x -
              if n < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) (n - 2)).eval x)) / lam) := by
              field_simp [hlam.ne']
        _ = r ^ n * (((n : ℝ) + lam) / lam * (gegenbauerPoly ℝ lam n).eval x) := by
              rw [← hsh]
              field_simp [hlam.ne']
    exact hdiff.congr_fun fun n ↦ (hterm n).symm

/-- Uniform `[-1, 1]` bound `|P_n^{(d+1)}(t)| ≤ 1` for `1 ≤ d` and `t ∈ [-1, 1]`. -/
theorem abs_sphericalGegenbauerPoly_eval_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(sphericalGegenbauerPoly ℝ (d + 1) n).eval t| ≤ 1 := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by linarith
  have hc_pos := eval_one_renormGegenbauerPoly_pos hlam n
  rw [sphericalGegenbauerPoly_eq_C_inv_mul_renormGegenbauerPoly hd n, eval_mul, eval_C, abs_mul,
    abs_inv, abs_of_pos hc_pos, ← div_eq_inv_mul, div_le_one hc_pos]
  exact abs_renormGegenbauerPoly_eval_le hlam n ht

/-- Unit sphere integral of the spherical Poisson kernel equals `1` for `1 ≤ d` and `0 ≤ r < 1`. -/
theorem integral_poissonKernel_sphere {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (1 - r ^ 2) / (1 - 2 * ⟪u.1, e₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 1 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let μ : Measure S := uniformSphereMeasure E
  let F : ℕ → S → ℝ := fun n u ↦
    r ^ n * (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
      (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫
  have hinner_mem (u : S) : ⟪u.1, e₀.1⟫ ∈ Icc (-1 : ℝ) 1 := by
    have hcs := abs_real_inner_le_norm u.1 e₀.1
    rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere e₀, mul_one] at hcs
    exact abs_le.mp hcs
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hsum1 := (hasSum_poissonKernel_sphere hd h1 hr0 hr1).summable
  have hsum1' : Summable (fun n : ℕ ↦
      r ^ n * (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)) := by
    simpa only [eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1), mul_one] using hsum1
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ u : S, ‖F n u‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hsum1'
    · have hpt : ∀ u : S, ‖F n u‖ ≤
          r ^ n * (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) := fun u ↦ by
        have hdim_nn : (0 : ℝ) ≤ (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) :=
          Nat.cast_nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 _),
          abs_of_nonneg hdim_nn]
        exact mul_le_of_le_one_right (by positivity)
          (abs_sphericalGegenbauerPoly_eval_le hd n (hinner_mem u))
      calc ∫ u : S, ‖F n u‖ ∂μ
          ≤ ∫ _ : S, r ^ n * (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ hpt)
        _ = r ^ n * (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) := by
            simp [μ]
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (by fun_prop : Continuous (F n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htsum_eq : (fun u : S ↦ (1 - r ^ 2) /
        (1 - 2 * ⟪u.1, e₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2)) =
      fun u : S ↦ ∑' n : ℕ, F n u := by
    ext u
    exact (hasSum_poissonKernel_sphere hd (hinner_mem u) hr0 hr1).tsum_eq.symm
  rw [htsum_eq, ← integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  have hterm (n : ℕ) : ∫ u : S, F n u ∂μ = if n = 0 then 1 else 0 := by
    rcases n with _ | m
    · simp [F, μ, MvPolynomial.finrank_harmonicSubmodule_of_le_one]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, F]
      rw [integral_const_mul]
      have horth := integral_sphericalGegenbauerPoly_inner_mul_eq_zero hd
        (Nat.succ_ne_zero m) e₀
      simp only [sphericalGegenbauerPoly_zero, eval_one, mul_one] at horth
      rw [horth, mul_zero]
  simp_rw [hterm]
  exact tsum_ite_eq 0 (fun _ : ℕ ↦ (1 : ℝ))

end PaperLib.Polynomial

end
