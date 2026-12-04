module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Local Rankin–Selberg and Asai Euler-Factor Pole Orders and Half-Plane Holomorphicity

Unconditional algebraic and complex-analytic theory of local unramified Rankin–Selberg and Asai
Euler-factor pole orders, quadratic sign-splitting multiplicity laws at `X = ±1` (`s = 0` and
`s = π i / log q`), Goldberg's simple-pole dichotomy and derivative-residue factorization, and
tempered right half-plane holomorphicity (`Re(s) > 0`), following Cartier (1979, *Proc. Symp. Pure
Math.* 33.1, pp. 111–155) and Goldberg (1994, *J. reine angew. Math.* 448, pp. 65–95, §§4–6,
Theorems 5.1–5.5).

## Mathematical overview

1. **Exact Polynomial Pole-Order Theory (`poleOrderAt`)**:
   Over any integral domain `K` with `(2 : K) ≠ 0`, we define `poleOrderAt P x₀ :=
   P.rootMultiplicity x₀`, establish non-vanishing, constant-term transfer, and multiplicativity,
   and prove `poleOrderAt (P.comp (X ^ 2)) x₀ = poleOrderAt P (x₀ ^ 2)` for every `x₀ ≠ 0`.
   Specializing to `x₀ = ±1` for `P⁺ * P⁻ = P_RS.comp (X ^ 2)` yields
   `poleOrderAt P⁺ 1 + poleOrderAt P⁻ 1 = poleOrderAt P_RS 1` and
   `poleOrderAt P⁺ (-1) + poleOrderAt P⁻ (-1) = poleOrderAt P_RS 1`, Goldberg's simple-pole
   dichotomy when `poleOrderAt P_RS 1 = 1`, and the derivative-residue factorization
   `(P⁺)'(1) P⁻(1) = 2 P_RS'(1)` (or `P⁺(1) (P⁻)'(1) = 2 P_RS'(1)`).
2. **Tempered Spectral Radius, Half-Plane Holomorphicity, and Imaginary-Axis Pole Lattice**:
   Over `ℂ`, for `q > 1` and spectral parameters `μ : Fin m → ℂ`, we construct `factoredInvEuler`
   and `factoredEuler`, prove that the Ramanujan–Petersson bound `∀ i, ‖μ i‖ ≤ 1` is necessary and
   sufficient for `factoredInvEuler q s μ` to be zero-free throughout `Re(s) > 0`, establish
   quantitative norm bounds and `DifferentiableOn ℂ` holomorphicity of `factoredEuler` on
   `{s : ℂ | 0 < s.re}`, and characterize the unitary imaginary-axis pole locus `imagAxisPoleLocus`,
   its `2 π i / log q` periodicity, and the `π i / log q` half-period shift exchanging `Asai⁺`/`⁻`.
3. **Concrete Non-Vacuity Witnesses and Sharpness Counterexamples**:
   Explicit witnesses at `q = 3` for the trivial (`μ₀ = 1`) and quadratic sign (`μ₀ = -1`)
   characters, plus sharpness counterexamples for non-tempered Arthur parameters (`μ₀ = 3` at
   `s = 1 > 0`) and reducible principal-series / `U(2)` parameters (`poleOrderAt P_RS 1 ≥ 2`).

## Main declarations

- `AsaiTensorFactorization.RankinSelbergPoles.poleOrderAt`,
  `AsaiTensorFactorization.RankinSelbergPoles.linearRevFactor`,
  `AsaiTensorFactorization.RankinSelbergPoles.spectralRevPoly`,
  `AsaiTensorFactorization.RankinSelbergPoles.coeff_zero_eq_one_of_signSplit`
- `AsaiTensorFactorization.RankinSelbergPoles.poleOrderAt_comp_X_sq_of_ne_zero`,
  `AsaiTensorFactorization.RankinSelbergPoles.poleOrderAt_comp_X_sq_one`,
  `AsaiTensorFactorization.RankinSelbergPoles.poleOrderAt_comp_X_sq_neg_one`,
  `AsaiTensorFactorization.RankinSelbergPoles.poleOrderAt_add_eq_of_signSplit_one`,
  `AsaiTensorFactorization.RankinSelbergPoles.poleOrderAt_add_eq_of_signSplit_neg_one`
- `AsaiTensorFactorization.RankinSelbergPoles.goldberg_simple_pole_dichotomy`,
  `AsaiTensorFactorization.RankinSelbergPoles.goldberg_simple_pole_xor`,
  `AsaiTensorFactorization.RankinSelbergPoles.goldberg_companion_pole_shift`,
  `AsaiTensorFactorization.RankinSelbergPoles.goldberg_simple_pole_deriv_factorization`
- `AsaiTensorFactorization.RankinSelbergPoles.factoredInvEuler`,
  `AsaiTensorFactorization.RankinSelbergPoles.factoredEuler`,
  `AsaiTensorFactorization.RankinSelbergPoles.imagPeriod`,
  `AsaiTensorFactorization.RankinSelbergPoles.imagHalfPeriod`,
  `AsaiTensorFactorization.RankinSelbergPoles.imagAxisPoleLocus`,
  `AsaiTensorFactorization.RankinSelbergPoles.norm_cpow_neg_eq_rpow`
- `AsaiTensorFactorization.RankinSelbergPoles.factoredInvEuler_ne_zero_of_re_pos`,
  `AsaiTensorFactorization.RankinSelbergPoles.norm_factoredInvEuler_ge_prod`,
  `AsaiTensorFactorization.RankinSelbergPoles.norm_factoredEuler_le_inv_prod`,
  `AsaiTensorFactorization.RankinSelbergPoles.differentiableOn_factoredEuler_rightHalfPlane`,
  `AsaiTensorFactorization.RankinSelbergPoles.zeroFree_rightHalfPlane_iff_tempered`
- `AsaiTensorFactorization.RankinSelbergPoles.mem_imagAxisPoleLocus_iff`,
  `AsaiTensorFactorization.RankinSelbergPoles.factoredEuler_add_imagHalfPeriod`,
  `AsaiTensorFactorization.RankinSelbergPoles.witness_trivial_char_analytic_q3`,
  `AsaiTensorFactorization.RankinSelbergPoles.witness_quad_sign_char_analytic_q3`,
  `AsaiTensorFactorization.RankinSelbergPoles.counterexample_nontempered_arthur`,
  `AsaiTensorFactorization.RankinSelbergPoles.counterexample_reducible_double_pole`
-/

@[expose] public section

namespace AsaiTensorFactorization.RankinSelbergPoles

open Polynomial

/-! ### Algebraic pole orders of reverse Euler polynomials -/

section CommRing

variable {K : Type*} [CommRing K]

/-- Algebraic pole order of the rational local Euler factor `P(X)⁻¹` at `X = x₀`, defined as the
root multiplicity `P.rootMultiplicity x₀` of `x₀` in the reverse Euler polynomial `P`. -/
noncomputable def poleOrderAt (P : Polynomial K) (x₀ : K) : ℕ := P.rootMultiplicity x₀

/-- Definitional unfolding of `poleOrderAt` as `Polynomial.rootMultiplicity`. -/
theorem poleOrderAt_def (P : Polynomial K) (x₀ : K) : poleOrderAt P x₀ = P.rootMultiplicity x₀ :=
  rfl

/-- By totalized Mathlib convention, the zero polynomial has `poleOrderAt 0 x₀ = 0`. -/
@[simp]
theorem poleOrderAt_zero (x₀ : K) : poleOrderAt (0 : Polynomial K) x₀ = 0 := by simp [poleOrderAt]

/-- Any constant polynomial `C c` has algebraic pole order `0` at every point `x₀`. -/
@[simp]
theorem poleOrderAt_C (c x₀ : K) : poleOrderAt (C c) x₀ = 0 := by simp [poleOrderAt]

/-- The unit polynomial `1` has algebraic pole order `0` everywhere. -/
@[simp]
theorem poleOrderAt_one (x₀ : K) : poleOrderAt (1 : Polynomial K) x₀ = 0 := by
  rw [← C_1]
  exact poleOrderAt_C 1 x₀

/-- Evaluation at `X = 0` of a normalized reverse Euler polynomial (`P.coeff 0 = 1`) equals `1`. -/
private lemma eval_zero_of_coeff_zero_eq_one {P : Polynomial K} (hP : P.coeff 0 = 1) :
    P.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, hP]

/-- Over a nontrivial ring, any normalized reverse Euler polynomial (`P.coeff 0 = 1`) is nonzero. -/
theorem ne_zero_of_coeff_zero_eq_one [Nontrivial K] {P : Polynomial K} (hP : P.coeff 0 = 1) :
    P ≠ 0 := by
  intro hzero
  rw [hzero, coeff_zero] at hP
  exact zero_ne_one hP

/-- For a nonzero polynomial `P`, `poleOrderAt P x₀ = 0` if and only if `P.eval x₀ ≠ 0`. -/
theorem poleOrderAt_eq_zero_iff {P : Polynomial K} (hP : P ≠ 0) (x₀ : K) :
    poleOrderAt P x₀ = 0 ↔ P.eval x₀ ≠ 0 := by
  rw [poleOrderAt_def, rootMultiplicity_eq_zero_iff, IsRoot.def]
  exact ⟨fun h hev => hP (h hev), fun hnev hev => False.elim (hnev hev)⟩

/-- For a nonzero polynomial `P`, `0 < poleOrderAt P x₀` if and only if `P.eval x₀ = 0`. -/
theorem poleOrderAt_pos_iff {P : Polynomial K} (hP : P ≠ 0) (x₀ : K) :
    0 < poleOrderAt P x₀ ↔ P.eval x₀ = 0 := by
  rw [poleOrderAt_def, rootMultiplicity_pos hP, IsRoot.def]

/-- Normalized reverse Euler polynomials (`P.coeff 0 = 1`) have zero pole order at `X = 0`. -/
theorem poleOrderAt_zero_point_of_coeff_zero_eq_one [Nontrivial K] {P : Polynomial K}
    (hP : P.coeff 0 = 1) : poleOrderAt P 0 = 0 := by
  rw [poleOrderAt_eq_zero_iff (ne_zero_of_coeff_zero_eq_one hP), eval_zero_of_coeff_zero_eq_one hP]
  exact one_ne_zero

/-- Precomposing with `-X` preserves the constant term `(P.comp (-X)).coeff 0 = P.coeff 0`. -/
private lemma coeff_zero_comp_neg_X (P : Polynomial K) : (P.comp (-X)).coeff 0 = P.coeff 0 := by
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_neg, eval_X, neg_zero, ← coeff_zero_eq_eval_zero]

/-- Precomposing with `X ^ 2` preserves the constant term `(P.comp (X ^ 2)).coeff 0 = P.coeff 0`. -/
private lemma coeff_zero_comp_X_sq (P : Polynomial K) : (P.comp (X ^ 2)).coeff 0 = P.coeff 0 := by
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, sq, zero_mul,
    ← coeff_zero_eq_eval_zero]

/-- Sign-involution identity: precomposing `P` with `-X` reflects `poleOrderAt` from `x₀` to
`-x₀`. -/
@[simp]
theorem poleOrderAt_comp_neg_X (P : Polynomial K) (x₀ : K) :
    poleOrderAt (P.comp (-X)) x₀ = poleOrderAt P (-x₀) := by
  have hlin : (-X : Polynomial K) = C (-1 : K) * X + C 0 := by simp
  have harg : (-1 : K) * x₀ + 0 = -x₀ := by ring
  rw [poleOrderAt_def, poleOrderAt_def, hlin]
  rw [rootMultiplicity_comp_C_mul_X_add_C P (-1) 0 x₀ isUnit_neg_one, harg]

/-- Under `P⁻ = P⁺.comp (-X)`, `poleOrderAt P⁻ 1 = poleOrderAt P⁺ (-1)`. -/
theorem poleOrderAt_sign_involution_one {P_plus P_minus : Polynomial K}
    (hsign : P_minus = P_plus.comp (-X)) : poleOrderAt P_minus 1 = poleOrderAt P_plus (-1) := by
  rw [hsign, poleOrderAt_comp_neg_X]

/-- Under `P⁻ = P⁺.comp (-X)`, `poleOrderAt P⁻ (-1) = poleOrderAt P⁺ 1`. -/
theorem poleOrderAt_sign_involution_neg_one {P_plus P_minus : Polynomial K}
    (hsign : P_minus = P_plus.comp (-X)) : poleOrderAt P_minus (-1) = poleOrderAt P_plus 1 := by
  rw [hsign, poleOrderAt_comp_neg_X, neg_neg]

/-- In any commutative ring with `(2 : K) ≠ 0`, `1` and `-1` are distinct (`(1 : K) ≠ -1`). -/
theorem one_ne_neg_one_of_two_ne_zero (h2 : (2 : K) ≠ 0) : (1 : K) ≠ -1 := by
  intro h1
  have hsum : (2 : K) = 0 := by
    calc
      (2 : K) = 1 - (-1) := by ring
      _ = 0 := sub_eq_zero.mpr h1
  exact h2 hsum

/-- Constant-term transfer for `P⁺ * P⁻ = P_RS.comp (X ^ 2)`: `P⁺(0) = P⁻(0) = 1` implies
`P_RS(0) = 1`. -/
theorem coeff_zero_eq_one_of_signSplit {P_plus P_minus P_RS : Polynomial K}
    (hplus : P_plus.coeff 0 = 1) (hminus : P_minus.coeff 0 = 1)
    (hfac : P_plus * P_minus = P_RS.comp (X ^ 2)) : P_RS.coeff 0 = 1 := by
  rw [← coeff_zero_comp_X_sq P_RS, ← hfac, mul_coeff_zero, hplus, hminus, one_mul]

/-- Non-vanishing of `P⁺`, `P⁻`, and `P_RS` in a normalized factorization
`P⁺ * P⁻ = P_RS.comp (X ^ 2)`. -/
theorem signSplit_factors_ne_zero [Nontrivial K] {P_plus P_minus P_RS : Polynomial K}
    (hplus : P_plus.coeff 0 = 1) (hminus : P_minus.coeff 0 = 1)
    (hfac : P_plus * P_minus = P_RS.comp (X ^ 2)) :
    P_plus ≠ 0 ∧ P_minus ≠ 0 ∧ P_RS ≠ 0 :=
  ⟨ne_zero_of_coeff_zero_eq_one hplus, ne_zero_of_coeff_zero_eq_one hminus,
   ne_zero_of_coeff_zero_eq_one (coeff_zero_eq_one_of_signSplit hplus hminus hfac)⟩

/-- Contrast at the ramified branch point `X = 0`: composing with `X ^ 2` doubles multiplicity. -/
theorem poleOrderAt_comp_X_sq_zero (P : Polynomial K) :
    poleOrderAt (P.comp (X ^ 2)) 0 = 2 * poleOrderAt P 0 := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  obtain ⟨Q, hPQ, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  set m := P.rootMultiplicity 0
  have hQ_eval : Q.eval 0 ≠ 0 := by
    rw [dvd_iff_isRoot, IsRoot.def] at hndvd
    exact hndvd
  set R := Q.comp (X ^ 2)
  have hR_eval : R.eval 0 ≠ 0 := by simpa [R, eval_comp] using hQ_eval
  have hR_nz : R ≠ 0 := fun h0 => hR_eval (by simp [h0])
  have hR_mult : R.rootMultiplicity 0 = 0 := rootMultiplicity_eq_zero hR_eval
  have hfactor : P.comp (X ^ 2) = R * (X - C 0) ^ (2 * m) := by
    calc
      P.comp (X ^ 2) = ((X - C 0) ^ m * Q).comp (X ^ 2) := by rw [← hPQ]
      _ = (X ^ 2) ^ m * R := by simp [R, mul_comp, pow_comp]
      _ = R * (X - C 0) ^ (2 * m) := by simp [pow_mul, mul_comm]
  rw [poleOrderAt_def, poleOrderAt_def, hfactor, rootMultiplicity_mul_X_sub_C_pow hR_nz, hR_mult,
    zero_add]

/-- Single linear reverse Euler factor `1 - α X` attached to a spectral eigenvalue `α : K`. -/
noncomputable def linearRevFactor (α : K) : Polynomial K := 1 - C α * X

/-- Factored reverse Euler polynomial `∏ i, (1 - μ_i X)` of a finite spectral tuple `μ`. -/
noncomputable def spectralRevPoly {m : ℕ} (μ : Fin m → K) : Polynomial K :=
  ∏ i : Fin m, linearRevFactor (μ i)

/-- Every linear reverse Euler factor `1 - α X` has constant term `1`. -/
@[simp]
theorem coeff_zero_linearRevFactor (α : K) : (linearRevFactor α).coeff 0 = 1 := by
  simp [linearRevFactor]

/-- Evaluation of `linearRevFactor α` at `x` equals `1 - α * x`. -/
@[simp]
theorem eval_linearRevFactor (α x : K) : (linearRevFactor α).eval x = 1 - α * x := by
  simp [linearRevFactor]

/-- Evaluation of `spectralRevPoly μ` at `x` equals `∏ i, (1 - μ_i * x)`. -/
@[simp]
theorem eval_spectralRevPoly {m : ℕ} (μ : Fin m → K) (x : K) :
    (spectralRevPoly μ).eval x = ∏ i : Fin m, (1 - μ i * x) := by
  unfold spectralRevPoly
  rw [eval_prod]
  simp [linearRevFactor]

/-- Every spectral reverse Euler polynomial `∏ i, (1 - μ_i X)` has constant term `1`. -/
@[simp]
theorem coeff_zero_spectralRevPoly {m : ℕ} (μ : Fin m → K) :
    (spectralRevPoly μ).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_spectralRevPoly]
  simp

/-- Over a nontrivial ring, every linear reverse Euler factor `1 - α X` is nonzero. -/
theorem linearRevFactor_ne_zero [Nontrivial K] (α : K) : linearRevFactor α ≠ 0 :=
  ne_zero_of_coeff_zero_eq_one (coeff_zero_linearRevFactor α)

/-- Over a nontrivial ring, every spectral reverse Euler polynomial `spectralRevPoly μ` is
nonzero. -/
theorem spectralRevPoly_ne_zero [Nontrivial K] {m : ℕ} (μ : Fin m → K) :
    spectralRevPoly μ ≠ 0 :=
  ne_zero_of_coeff_zero_eq_one (coeff_zero_spectralRevPoly μ)

/-- Precomposing `1 - α X` with `-X` flips the spectral parameter `α` to `-α`. -/
@[simp]
theorem linearRevFactor_comp_neg_X (α : K) :
    (linearRevFactor α).comp (-X) = linearRevFactor (-α) := by
  simp [linearRevFactor]

/-- Precomposing `spectralRevPoly μ` with `-X` negates every eigenvalue `μ i ↦ -μ i`. -/
@[simp]
theorem spectralRevPoly_comp_neg_X {m : ℕ} (μ : Fin m → K) :
    (spectralRevPoly μ).comp (-X) = spectralRevPoly (fun i => -μ i) := by
  unfold spectralRevPoly
  rw [prod_comp]
  exact Finset.prod_congr rfl fun i _ => linearRevFactor_comp_neg_X (μ i)

/-- Quadratic sign-splitting identity `(1 - α X)(1 + α X) = 1 - α^2 X^2`. -/
theorem linearRevFactor_mul_neg_eq_comp_X_sq (α : K) :
    linearRevFactor α * linearRevFactor (-α) = (linearRevFactor (α ^ 2)).comp (X ^ 2) := by
  simp only [linearRevFactor, map_neg, neg_mul, sub_neg_eq_add, sub_comp, one_comp, mul_comp,
    C_comp, X_comp]
  rw [map_pow]
  ring

/-- Quadratic sign-splitting identity for spectral reverse Euler polynomials:
`(∏ i, (1 - μ_i X)) * (∏ i, (1 + μ_i X)) = (∏ i, (1 - μ_i^2 Y))|_{Y = X^2}`. -/
theorem spectralRevPoly_mul_neg_eq_comp_X_sq {m : ℕ} (μ : Fin m → K) :
    spectralRevPoly μ * spectralRevPoly (fun i => -μ i) =
      (spectralRevPoly (fun i => μ i ^ 2)).comp (X ^ 2) := by
  unfold spectralRevPoly
  rw [← Finset.prod_mul_distrib, prod_comp]
  exact Finset.prod_congr rfl fun i _ => linearRevFactor_mul_neg_eq_comp_X_sq (μ i)

/-- Formal derivative identity at `X = 1` for `P⁺ * P⁻ = P_RS.comp (X ^ 2)`:
`(P⁺)'(1) P⁻(1) + P⁺(1) (P⁻)'(1) = 2 P_RS'(1)`. -/
theorem deriv_eval_one_of_signSplit {P_plus P_minus P_RS : Polynomial K}
    (hfac : P_plus * P_minus = P_RS.comp (X ^ 2)) :
    (derivative P_plus).eval 1 * P_minus.eval 1 +
        P_plus.eval 1 * (derivative P_minus).eval 1 =
      2 * (derivative P_RS).eval 1 := by
  have hx2 : (derivative (X ^ 2 : Polynomial K)).eval 1 = 2 := by
    rw [sq, derivative_mul, derivative_X]
    simp
    ring
  calc
    (derivative P_plus).eval 1 * P_minus.eval 1 + P_plus.eval 1 * (derivative P_minus).eval 1 =
        (derivative (P_plus * P_minus)).eval 1 := by
      rw [derivative_mul, eval_add, eval_mul, eval_mul]
    _ = (derivative (P_RS.comp (X ^ 2))).eval 1 := by rw [hfac]
    _ = (derivative P_RS).eval (1 ^ 2) * (derivative (X ^ 2 : Polynomial K)).eval 1 := by
      rw [derivative_comp, eval_mul, eval_comp, eval_pow, eval_X, mul_comm]
    _ = 2 * (derivative P_RS).eval 1 := by rw [one_pow, hx2, mul_comm]

/-- Characteristic-free simple-pole criterion over any commutative ring: for `P ≠ 0`,
`poleOrderAt P x₀ = 1` if and only if `P(x₀) = 0` and `P'(x₀) ≠ 0`. -/
theorem poleOrderAt_eq_one_iff_eval_zero_and_deriv_ne_zero {P : Polynomial K} (hP : P ≠ 0)
    (x₀ : K) : poleOrderAt P x₀ = 1 ↔ P.eval x₀ = 0 ∧ (derivative P).eval x₀ ≠ 0 := by
  constructor
  · intro hm
    obtain ⟨Q, hPQ, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP x₀
    rw [← poleOrderAt_def, hm, pow_one] at hPQ
    have hQ_eval : Q.eval x₀ ≠ 0 := by simpa [dvd_iff_isRoot, IsRoot.def] using hndvd
    have hev0 : P.eval x₀ = 0 := by simp [hPQ]
    have hder : (derivative P).eval x₀ = Q.eval x₀ := by
      rw [hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C]
      simp
    exact ⟨hev0, hder ▸ hQ_eval⟩
  · rintro ⟨hev0, hder_nz⟩
    rcases dvd_iff_isRoot.mpr hev0 with ⟨Q, hPQ⟩
    have hQ_nz : Q ≠ 0 := fun hQ0 => hP (by simp [hPQ, hQ0])
    have hder : (derivative P).eval x₀ = Q.eval x₀ := by
      rw [hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C]
      simp
    have hQ_eval : Q.eval x₀ ≠ 0 := by rwa [← hder]
    have hQ_mult : Q.rootMultiplicity x₀ = 0 := rootMultiplicity_eq_zero hQ_eval
    have hrew : P = Q * (X - C x₀) ^ 1 := by simpa [pow_one, mul_comm] using hPQ
    rw [poleOrderAt_def, hrew, rootMultiplicity_mul_X_sub_C_pow hQ_nz, hQ_mult, zero_add]

end CommRing

/-! ### Pole-order additivity, quadratic `X ^ 2` splitting, and Goldberg's pole dichotomy -/

section Domain

variable {K : Type*} [CommRing K] [IsDomain K]

/-- Over an integral domain, `poleOrderAt` is additive across nonzero polynomial products. -/
theorem poleOrderAt_mul {P Q : Polynomial K} (hP : P ≠ 0) (hQ : Q ≠ 0) (x₀ : K) :
    poleOrderAt (P * Q) x₀ = poleOrderAt P x₀ + poleOrderAt Q x₀ :=
  rootMultiplicity_mul (mul_ne_zero hP hQ)

/-- Over an integral domain, `poleOrderAt (P ^ n) x₀ = n * poleOrderAt P x₀` for `P ≠ 0`. -/
theorem poleOrderAt_pow {P : Polynomial K} (hP : P ≠ 0) (n : ℕ) (x₀ : K) :
    poleOrderAt (P ^ n) x₀ = n * poleOrderAt P x₀ := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, poleOrderAt_mul (pow_ne_zero k hP) hP x₀, ih, Nat.succ_mul]

/-- Over an integral domain, `poleOrderAt` of a finite product of nonzero polynomials equals the
sum of the individual pole orders. -/
theorem poleOrderAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial K)
    (hf : ∀ i ∈ s, f i ≠ 0) (x₀ : K) :
    poleOrderAt (∏ i ∈ s, f i) x₀ = ∑ i ∈ s, poleOrderAt (f i) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.sum_insert hat,
      poleOrderAt_mul ha (Finset.prod_ne_zero_iff.mpr ht) x₀, ih ht]

/-- Exact pole order at `X = 1` of a linear reverse Euler factor `1 - α X`. -/
theorem poleOrderAt_linearRevFactor_one [DecidableEq K] (α : K) :
    poleOrderAt (linearRevFactor α) 1 = if α = 1 then 1 else 0 := by
  split_ifs with hα
  · subst hα
    have hlin : linearRevFactor (1 : K) = C (-1 : K) * (X - C 1) := by simp [linearRevFactor]
    rw [poleOrderAt_def, hlin, rootMultiplicity_C_mul (neg_ne_zero.mpr one_ne_zero)]
    exact rootMultiplicity_X_sub_C_self
  · rw [poleOrderAt_eq_zero_iff (linearRevFactor_ne_zero α), eval_linearRevFactor, mul_one]
    exact sub_ne_zero.mpr (Ne.symm hα)

/-- Exact pole order at `X = -1` of a linear reverse Euler factor `1 - α X`. -/
theorem poleOrderAt_linearRevFactor_neg_one [DecidableEq K] (α : K) :
    poleOrderAt (linearRevFactor α) (-1) = if α = -1 then 1 else 0 := by
  have hcomp : poleOrderAt (linearRevFactor α) (-1) = poleOrderAt (linearRevFactor (-α)) 1 := by
    have h1 : (-1 : K) = -(1 : K) := rfl
    rw [h1, ← poleOrderAt_comp_neg_X, linearRevFactor_comp_neg_X]
  rw [hcomp, poleOrderAt_linearRevFactor_one (-α)]
  simp [neg_eq_iff_eq_neg]

/-- For `spectralRevPoly μ`, `poleOrderAt` at `X = 1` counts eigenvalues equal to `1`. -/
theorem poleOrderAt_spectralRevPoly_one [DecidableEq K] {m : ℕ} (μ : Fin m → K) :
    poleOrderAt (spectralRevPoly μ) 1 =
      (Finset.univ.filter (fun i : Fin m => μ i = 1)).card := by
  unfold spectralRevPoly
  rw [poleOrderAt_finset_prod Finset.univ _ (fun i _ => linearRevFactor_ne_zero (μ i)) 1]
  simp [poleOrderAt_linearRevFactor_one]

/-- For `spectralRevPoly μ`, `poleOrderAt` at `X = -1` counts eigenvalues equal to `-1`. -/
theorem poleOrderAt_spectralRevPoly_neg_one [DecidableEq K] {m : ℕ} (μ : Fin m → K) :
    poleOrderAt (spectralRevPoly μ) (-1) =
      (Finset.univ.filter (fun i : Fin m => μ i = -1)).card := by
  unfold spectralRevPoly
  rw [poleOrderAt_finset_prod Finset.univ _ (fun i _ => linearRevFactor_ne_zero (μ i)) (-1)]
  simp [poleOrderAt_linearRevFactor_neg_one]

/-- **Exact Quadratic Multiplicity Splitting Law (`x₀ ≠ 0`)**:
Over an integral domain `K` with `(2 : K) ≠ 0`, for every `P : K[X]` and `x₀ ≠ 0`,
`poleOrderAt (P.comp (X ^ 2)) x₀ = poleOrderAt P (x₀ ^ 2)`. -/
theorem poleOrderAt_comp_X_sq_of_ne_zero (h2 : (2 : K) ≠ 0) (P : Polynomial K) {x₀ : K}
    (hx₀ : x₀ ≠ 0) : poleOrderAt (P.comp (X ^ 2)) x₀ = poleOrderAt P (x₀ ^ 2) := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  obtain ⟨Q, hPQ, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP (x₀ ^ 2)
  set m := P.rootMultiplicity (x₀ ^ 2)
  have hQ_eval : Q.eval (x₀ ^ 2) ≠ 0 := by
    rw [dvd_iff_isRoot, IsRoot.def] at hndvd
    exact hndvd
  set R := (X + C x₀) ^ m * Q.comp (X ^ 2)
  have hfactor : P.comp (X ^ 2) = R * (X - C x₀) ^ m := by
    have hsq : (X : Polynomial K) ^ 2 - C (x₀ ^ 2) = (X + C x₀) * (X - C x₀) := by
      rw [map_pow]
      ring
    calc
      P.comp (X ^ 2) = ((X - C (x₀ ^ 2)) ^ m * Q).comp (X ^ 2) := by rw [← hPQ]
      _ = ((X ^ 2 - C (x₀ ^ 2)) ^ m) * Q.comp (X ^ 2) := by simp [mul_comp, pow_comp, sub_comp]
      _ = ((X + C x₀) ^ m * (X - C x₀) ^ m) * Q.comp (X ^ 2) := by rw [hsq, mul_pow]
      _ = R * (X - C x₀) ^ m := by
        dsimp only [R]
        ring
  have hR_eval : R.eval x₀ ≠ 0 := by
    have hev : R.eval x₀ = (2 * x₀) ^ m * Q.eval (x₀ ^ 2) := by
      simp [R, eval_mul, eval_pow, eval_add, eval_comp, two_mul]
    rw [hev]
    exact mul_ne_zero (pow_ne_zero m (mul_ne_zero h2 hx₀)) hQ_eval
  have hR_nz : R ≠ 0 := fun hR0 => hR_eval (by simp [hR0])
  rw [poleOrderAt_def, poleOrderAt_def, hfactor, rootMultiplicity_mul_X_sub_C_pow hR_nz,
    rootMultiplicity_eq_zero hR_eval, zero_add]

/-- **Exact Multiplicity Splitting at `X = 1` (`s = 0`)**:
`poleOrderAt (P_RS.comp (X ^ 2)) 1 = poleOrderAt P_RS 1` whenever `(2 : K) ≠ 0`. -/
theorem poleOrderAt_comp_X_sq_one (h2 : (2 : K) ≠ 0) (P_RS : Polynomial K) :
    poleOrderAt (P_RS.comp (X ^ 2)) 1 = poleOrderAt P_RS 1 := by
  simpa using poleOrderAt_comp_X_sq_of_ne_zero h2 P_RS (one_ne_zero (α := K))

/-- **Exact Multiplicity Splitting at `X = -1` (`s = π i / log q`)**:
`poleOrderAt (P_RS.comp (X ^ 2)) (-1) = poleOrderAt P_RS 1` whenever `(2 : K) ≠ 0`. -/
theorem poleOrderAt_comp_X_sq_neg_one (h2 : (2 : K) ≠ 0) (P_RS : Polynomial K) :
    poleOrderAt (P_RS.comp (X ^ 2)) (-1) = poleOrderAt P_RS 1 := by
  simpa using poleOrderAt_comp_X_sq_of_ne_zero h2 P_RS (neg_ne_zero.mpr (one_ne_zero (α := K)))

/-- **Additive Pole-Order Splitting at `X = 1` (`s = 0`)**:
For `P⁺ * P⁻ = P_RS(X ^ 2)` with `P⁺(0) = P⁻(0) = 1` and `(2 : K) ≠ 0`,
`poleOrderAt P⁺ 1 + poleOrderAt P⁻ 1 = poleOrderAt P_RS 1`. -/
theorem poleOrderAt_add_eq_of_signSplit_one (h2 : (2 : K) ≠ 0)
    {P_plus P_minus P_RS : Polynomial K} (hplus : P_plus.coeff 0 = 1)
    (hminus : P_minus.coeff 0 = 1) (hfac : P_plus * P_minus = P_RS.comp (X ^ 2)) :
    poleOrderAt P_plus 1 + poleOrderAt P_minus 1 = poleOrderAt P_RS 1 := by
  have hnz := signSplit_factors_ne_zero hplus hminus hfac
  rw [← poleOrderAt_mul hnz.1 hnz.2.1 1, hfac]
  exact poleOrderAt_comp_X_sq_one h2 P_RS

/-- **Additive Pole-Order Splitting at `X = -1` (`s = π i / log q`)**:
For `P⁺ * P⁻ = P_RS(X ^ 2)` with `P⁺(0) = P⁻(0) = 1` and `(2 : K) ≠ 0`,
`poleOrderAt P⁺ (-1) + poleOrderAt P⁻ (-1) = poleOrderAt P_RS 1`. -/
theorem poleOrderAt_add_eq_of_signSplit_neg_one (h2 : (2 : K) ≠ 0)
    {P_plus P_minus P_RS : Polynomial K} (hplus : P_plus.coeff 0 = 1)
    (hminus : P_minus.coeff 0 = 1) (hfac : P_plus * P_minus = P_RS.comp (X ^ 2)) :
    poleOrderAt P_plus (-1) + poleOrderAt P_minus (-1) = poleOrderAt P_RS 1 := by
  have hnz := signSplit_factors_ne_zero hplus hminus hfac
  rw [← poleOrderAt_mul hnz.1 hnz.2.1 (-1), hfac]
  exact poleOrderAt_comp_X_sq_neg_one h2 P_RS

/-- When `P⁻ = P⁺.comp (-X)` and `P⁺ * P⁻ = P_RS(X ^ 2)`, the pole orders of `P⁺` at `1` and `-1`
sum to `poleOrderAt P_RS 1`. -/
theorem poleOrderAt_plus_one_add_neg_one_of_involution (h2 : (2 : K) ≠ 0)
    {P_plus P_minus P_RS : Polynomial K} (hplus : P_plus.coeff 0 = 1)
    (hsign : P_minus = P_plus.comp (-X)) (hfac : P_plus * P_minus = P_RS.comp (X ^ 2)) :
    poleOrderAt P_plus 1 + poleOrderAt P_plus (-1) = poleOrderAt P_RS 1 := by
  have hminus : P_minus.coeff 0 = 1 := by rw [hsign, coeff_zero_comp_neg_X, hplus]
  rw [← poleOrderAt_sign_involution_one hsign]
  exact poleOrderAt_add_eq_of_signSplit_one h2 hplus hminus hfac

/-- **Goldberg Simple-Pole Dichotomy (Goldberg 1994, Theorem 5.2 / Corollary 5.5)**:
When `P⁺ * P⁻ = P_RS(X ^ 2)` with `P⁺(0) = P⁻(0) = 1`, `(2 : K) ≠ 0`, and `poleOrderAt P_RS 1 = 1`,
either `(poleOrderAt P⁺ 1 = 1 ∧ poleOrderAt P⁻ 1 = 0)` or
`(poleOrderAt P⁺ 1 = 0 ∧ poleOrderAt P⁻ 1 = 1)`. -/
theorem goldberg_simple_pole_dichotomy (h2 : (2 : K) ≠ 0)
    {P_plus P_minus P_RS : Polynomial K} (hplus : P_plus.coeff 0 = 1)
    (hminus : P_minus.coeff 0 = 1) (hfac : P_plus * P_minus = P_RS.comp (X ^ 2))
    (hsimple : poleOrderAt P_RS 1 = 1) :
    (poleOrderAt P_plus 1 = 1 ∧ poleOrderAt P_minus 1 = 0) ∨
      (poleOrderAt P_plus 1 = 0 ∧ poleOrderAt P_minus 1 = 1) := by
  have hsum : poleOrderAt P_plus 1 + poleOrderAt P_minus 1 = 1 :=
    (poleOrderAt_add_eq_of_signSplit_one h2 hplus hminus hfac).trans hsimple
  omega

/-- Exclusive-or (`Xor`) formulation of Goldberg's simple-pole dichotomy at `X = 1`. -/
theorem goldberg_simple_pole_xor (h2 : (2 : K) ≠ 0)
    {P_plus P_minus P_RS : Polynomial K} (hplus : P_plus.coeff 0 = 1)
    (hminus : P_minus.coeff 0 = 1) (hfac : P_plus * P_minus = P_RS.comp (X ^ 2))
    (hsimple : poleOrderAt P_RS 1 = 1) :
    Xor (poleOrderAt P_plus 1 = 1 ∧ poleOrderAt P_minus 1 = 0)
      (poleOrderAt P_plus 1 = 0 ∧ poleOrderAt P_minus 1 = 1) := by
  rcases goldberg_simple_pole_dichotomy h2 hplus hminus hfac hsimple with hleft | hright
  · exact Or.inl ⟨hleft, fun hright => by omega⟩
  · exact Or.inr ⟨hright, fun hleft => by omega⟩

/-- Mutual exclusion of poles at `X = 1`: when `poleOrderAt P_RS 1 = 1`, `P⁺` and `P⁻` cannot both
have positive pole order or both vanish at `X = 1`. -/
theorem goldberg_not_both_poles_at_one (h2 : (2 : K) ≠ 0)
    {P_plus P_minus P_RS : Polynomial K} (hplus : P_plus.coeff 0 = 1)
    (hminus : P_minus.coeff 0 = 1) (hfac : P_plus * P_minus = P_RS.comp (X ^ 2))
    (hsimple : poleOrderAt P_RS 1 = 1) :
    ¬ (0 < poleOrderAt P_plus 1 ∧ 0 < poleOrderAt P_minus 1) ∧
      ¬ (P_plus.eval 1 = 0 ∧ P_minus.eval 1 = 0) := by
  have hsum : poleOrderAt P_plus 1 + poleOrderAt P_minus 1 = 1 :=
    (poleOrderAt_add_eq_of_signSplit_one h2 hplus hminus hfac).trans hsimple
  have hnz := signSplit_factors_ne_zero hplus hminus hfac
  refine ⟨by omega, ?_⟩
  rintro ⟨hev1, hev2⟩
  have hp1 : 0 < poleOrderAt P_plus 1 := (poleOrderAt_pos_iff hnz.1 1).mpr hev1
  have hp2 : 0 < poleOrderAt P_minus 1 := (poleOrderAt_pos_iff hnz.2.1 1).mpr hev2
  omega

/-- **Goldberg Companion Pole-Shift Corollary**:
When `P⁻ = P⁺.comp (-X)`, `P⁺ * P⁻ = P_RS(X ^ 2)`, and `poleOrderAt P_RS 1 = 1`, whichever Asai
sign is regular at `X = 1` carries a simple pole shifted to `X = -1` (`s = π i / log q`). -/
theorem goldberg_companion_pole_shift (h2 : (2 : K) ≠ 0)
    {P_plus P_minus P_RS : Polynomial K} (hplus : P_plus.coeff 0 = 1)
    (hsign : P_minus = P_plus.comp (-X)) (hfac : P_plus * P_minus = P_RS.comp (X ^ 2))
    (hsimple : poleOrderAt P_RS 1 = 1) :
    (poleOrderAt P_plus 1 = 1 ∧ poleOrderAt P_minus 1 = 0 ∧
        poleOrderAt P_plus (-1) = 0 ∧ poleOrderAt P_minus (-1) = 1) ∨
      (poleOrderAt P_plus 1 = 0 ∧ poleOrderAt P_minus 1 = 1 ∧
        poleOrderAt P_plus (-1) = 1 ∧ poleOrderAt P_minus (-1) = 0) := by
  have hminus : P_minus.coeff 0 = 1 := by rw [hsign, coeff_zero_comp_neg_X, hplus]
  have hs1 := poleOrderAt_sign_involution_one hsign
  have hs2 := poleOrderAt_sign_involution_neg_one hsign
  rcases goldberg_simple_pole_dichotomy h2 hplus hminus hfac hsimple with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h1, h0, hs1.symm.trans h0, hs2.trans h1⟩
  · exact Or.inr ⟨h0, h1, hs1.symm.trans h1, hs2.trans h0⟩

/-- **Goldberg Simple-Pole Derivative and Residue Factorization**:
When `P⁺ * P⁻ = P_RS(X ^ 2)` with `P⁺(0) = P⁻(0) = 1`, `(2 : K) ≠ 0`, and `poleOrderAt P_RS 1 = 1`,
`2 * P_RS'(1) ≠ 0` and either `(P⁺)'(1) * P⁻(1) = 2 * P_RS'(1)` or
`P⁺(1) * (P⁻)'(1) = 2 * P_RS'(1)`. -/
theorem goldberg_simple_pole_deriv_factorization (h2 : (2 : K) ≠ 0)
    {P_plus P_minus P_RS : Polynomial K} (hplus : P_plus.coeff 0 = 1)
    (hminus : P_minus.coeff 0 = 1) (hfac : P_plus * P_minus = P_RS.comp (X ^ 2))
    (hsimple : poleOrderAt P_RS 1 = 1) :
    2 * (derivative P_RS).eval 1 ≠ 0 ∧
      ((P_plus.eval 1 = 0 ∧ P_minus.eval 1 ≠ 0 ∧
          (derivative P_plus).eval 1 * P_minus.eval 1 = 2 * (derivative P_RS).eval 1) ∨
       (P_plus.eval 1 ≠ 0 ∧ P_minus.eval 1 = 0 ∧
          P_plus.eval 1 * (derivative P_minus).eval 1 = 2 * (derivative P_RS).eval 1)) := by
  have hnz := signSplit_factors_ne_zero hplus hminus hfac
  have hrs_der : (derivative P_RS).eval 1 ≠ 0 :=
    ((poleOrderAt_eq_one_iff_eval_zero_and_deriv_ne_zero hnz.2.2 1).mp hsimple).2
  have hleib := deriv_eval_one_of_signSplit hfac
  refine ⟨mul_ne_zero h2 hrs_der, ?_⟩
  rcases goldberg_simple_pole_dichotomy h2 hplus hminus hfac hsimple with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · have hev1 : P_plus.eval 1 = 0 :=
      ((poleOrderAt_eq_one_iff_eval_zero_and_deriv_ne_zero hnz.1 1).mp h1).1
    have hnev2 : P_minus.eval 1 ≠ 0 := (poleOrderAt_eq_zero_iff hnz.2.1 1).mp h0
    exact Or.inl ⟨hev1, hnev2, by simpa [hev1] using hleib⟩
  · have hnev1 : P_plus.eval 1 ≠ 0 := (poleOrderAt_eq_zero_iff hnz.1 1).mp h0
    have hev2 : P_minus.eval 1 = 0 :=
      ((poleOrderAt_eq_one_iff_eval_zero_and_deriv_ne_zero hnz.2.1 1).mp h1).1
    exact Or.inr ⟨hnev1, hev2, by simpa [hev2] using hleib⟩

end Domain

/-! ### Arbitrary nonzero pole points over a field -/

section Field

variable {F : Type*} [Field F]

/-- Over a field `F`, at any nonzero `x₀ ≠ 0`, `poleOrderAt (1 - α X) x₀` equals `1` if `α = x₀⁻¹`
and `0` otherwise. -/
theorem poleOrderAt_linearRevFactor_of_ne_zero [DecidableEq F] (α : F) {x₀ : F} (hx₀ : x₀ ≠ 0) :
    poleOrderAt (linearRevFactor α) x₀ = if α = x₀⁻¹ then 1 else 0 := by
  split_ifs with hα
  · subst hα
    have hlin : linearRevFactor x₀⁻¹ = C (-x₀⁻¹) * (X - C x₀) := by
      have hcneg : C (-1 : F) = -1 := by simp
      rw [linearRevFactor, mul_sub, ← C_mul, neg_mul, inv_mul_cancel₀ hx₀, hcneg, map_neg]
      ring
    rw [poleOrderAt_def, hlin, rootMultiplicity_C_mul (neg_ne_zero.mpr (inv_ne_zero hx₀))]
    exact rootMultiplicity_X_sub_C_self
  · rw [poleOrderAt_eq_zero_iff (linearRevFactor_ne_zero α), eval_linearRevFactor]
    exact fun heq => hα (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp heq).symm)

end Field

/-! ### Tempered spectral radius and right half-plane holomorphicity (`Re(s) > 0`) -/

section AnalyticEuler

/-- Factored inverse local Euler product `∏ i, (1 - μ_i * q^{-s})` for residue cardinality `q : ℝ`,
complex variable `s : ℂ`, and spectral eigenvalues `μ : Fin m → ℂ`. -/
noncomputable def factoredInvEuler {m : ℕ} (q : ℝ) (s : ℂ) (μ : Fin m → ℂ) : ℂ :=
  ∏ i : Fin m, (1 - μ i * (q : ℂ) ^ (-s))

/-- Factored local Euler factor `(∏ i, (1 - μ_i * q^{-s}))⁻¹` over `ℂ`. -/
noncomputable def factoredEuler {m : ℕ} (q : ℝ) (s : ℂ) (μ : Fin m → ℂ) : ℂ :=
  (factoredInvEuler q s μ)⁻¹

/-- Vertical period `2 π i / log q` of unramified local Euler factors in the complex `s`-plane. -/
noncomputable def imagPeriod (q : ℝ) : ℂ := (2 * Real.pi * Complex.I) / (Real.log q : ℂ)

/-- Vertical half-period `π i / log q` sending `q^{-s} ↦ -q^{-s}` and exchanging `Asai⁺`/`Asai⁻`. -/
noncomputable def imagHalfPeriod (q : ℝ) : ℂ := (Real.pi * Complex.I) / (Real.log q : ℂ)

/-- Unitary imaginary-axis pole locus `{s ∈ ℂ | Re(s) = 0 ∧ factoredInvEuler q s μ = 0}`. -/
def imagAxisPoleLocus {m : ℕ} (q : ℝ) (μ : Fin m → ℂ) : Set ℂ :=
  {s : ℂ | s.re = 0 ∧ factoredInvEuler q s μ = 0}

/-- Empty (`m = 0`) factored inverse Euler product equals `1`. -/
@[simp]
theorem factoredInvEuler_zero_dim (q : ℝ) (s : ℂ) (μ : Fin 0 → ℂ) :
    factoredInvEuler q s μ = 1 := by simp [factoredInvEuler]

/-- Empty (`m = 0`) factored Euler factor equals `1`. -/
@[simp]
theorem factoredEuler_zero_dim (q : ℝ) (s : ℂ) (μ : Fin 0 → ℂ) :
    factoredEuler q s μ = 1 := by simp [factoredEuler]

/-- At `s = 0`, `factoredInvEuler q 0 μ = ∏ i, (1 - μ i)`. -/
@[simp]
theorem factoredInvEuler_zero_s {m : ℕ} (q : ℝ) (μ : Fin m → ℂ) :
    factoredInvEuler q 0 μ = ∏ i : Fin m, (1 - μ i) := by simp [factoredInvEuler]

/-- Single-factor (`m = 1`) evaluation of `factoredInvEuler`. -/
@[simp]
theorem factoredInvEuler_fin_one (q : ℝ) (s : ℂ) (μ : Fin 1 → ℂ) :
    factoredInvEuler q s μ = 1 - μ 0 * (q : ℂ) ^ (-s) := by simp [factoredInvEuler]

/-- Bridge identity `factoredInvEuler q s μ = (spectralRevPoly μ).eval (q^{-s})`. -/
theorem factoredInvEuler_eq_eval_spectralRevPoly {m : ℕ} (q : ℝ) (s : ℂ) (μ : Fin m → ℂ) :
    factoredInvEuler q s μ = (spectralRevPoly μ).eval ((q : ℂ) ^ (-s)) := by
  rw [eval_spectralRevPoly, factoredInvEuler]

/-- Analytic quadratic sign-splitting identity for `factoredInvEuler` (`0 < q`):
`factoredInvEuler q s μ * factoredInvEuler q s (-μ) = factoredInvEuler q (2 * s) (μ ^ 2)`. -/
theorem factoredInvEuler_mul_neg_eq_double_s {m : ℕ} {q : ℝ} (hq : 0 < q) (s : ℂ)
    (μ : Fin m → ℂ) :
    factoredInvEuler q s μ * factoredInvEuler q s (fun i => -μ i) =
      factoredInvEuler q (2 * s) (fun i => μ i ^ 2) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hsq : ((q : ℂ) ^ (-s)) ^ 2 = (q : ℂ) ^ (-(2 * s)) := by
    have h2s : -(2 * s) = -s + -s := by ring
    rw [sq, h2s, Complex.cpow_add (-s) (-s) hq0]
  rw [factoredInvEuler_eq_eval_spectralRevPoly, factoredInvEuler_eq_eval_spectralRevPoly,
    factoredInvEuler_eq_eval_spectralRevPoly, ← eval_mul, spectralRevPoly_mul_neg_eq_comp_X_sq,
    eval_comp, eval_pow, eval_X, hsq]

/-- Analytic quadratic sign-splitting identity for `factoredEuler` (`0 < q`). -/
theorem factoredEuler_mul_neg_eq_double_s {m : ℕ} {q : ℝ} (hq : 0 < q) (s : ℂ) (μ : Fin m → ℂ) :
    factoredEuler q s μ * factoredEuler q s (fun i => -μ i) =
      factoredEuler q (2 * s) (fun i => μ i ^ 2) := by
  unfold factoredEuler
  rw [← mul_inv, factoredInvEuler_mul_neg_eq_double_s hq s μ]

/-- Norm identity `‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re)` for `0 < q` via
`Complex.norm_cpow_eq_rpow_re_of_pos`. -/
theorem norm_cpow_neg_eq_rpow {q : ℝ} (hq : 0 < q) (s : ℂ) :
    ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq (-s), Complex.neg_re]

/-- Strict contraction `‖(q : ℂ) ^ (-s)‖ < 1` for `1 < q` and `0 < s.re`. -/
theorem norm_cpow_neg_lt_one {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ‖(q : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_cpow_neg_eq_rpow (zero_lt_one.trans hq) s]
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)

/-- Under `‖μ_i‖ ≤ 1`, `‖μ_i * q^{-s}‖ ≤ q^{-Re(s)} < 1` for `1 < q` and `0 < s.re`. -/
theorem norm_eigenvalue_mul_cpow_neg_lt_one {μ_i : ℂ} (hμ : ‖μ_i‖ ≤ 1) {q : ℝ} (hq : 1 < q)
    {s : ℂ} (hs : 0 < s.re) :
    ‖μ_i * (q : ℂ) ^ (-s)‖ ≤ q ^ (-s.re) ∧ ‖μ_i * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hle : ‖μ_i * (q : ℂ) ^ (-s)‖ ≤ q ^ (-s.re) := by
    rw [norm_mul, norm_cpow_neg_eq_rpow hq_pos s]
    calc
      ‖μ_i‖ * q ^ (-s.re) ≤ 1 * q ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hμ (Real.rpow_nonneg hq_pos.le (-s.re))
      _ = q ^ (-s.re) := one_mul _
  exact ⟨hle, hle.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs))⟩

/-- Two-sided norm bounds `1 - q^{-Re(s)} ≤ ‖1 - μ_i q^{-s}‖ ≤ 1 + q^{-Re(s)}` for `‖μ_i‖ ≤ 1`. -/
theorem single_factor_norm_bounds {μ_i : ℂ} (hμ : ‖μ_i‖ ≤ 1) {q : ℝ} (hq : 1 < q)
    {s : ℂ} (hs : 0 < s.re) :
    1 - q ^ (-s.re) ≤ ‖1 - μ_i * (q : ℂ) ^ (-s)‖ ∧
      ‖1 - μ_i * (q : ℂ) ^ (-s)‖ ≤ 1 + q ^ (-s.re) := by
  have hle := (norm_eigenvalue_mul_cpow_neg_lt_one hμ hq hs).1
  set w := μ_i * (q : ℂ) ^ (-s)
  have htri1 : (1 : ℝ) ≤ ‖1 - w‖ + ‖w‖ := by simpa using norm_add_le (1 - w) w
  have htri2 : ‖1 - w‖ ≤ 1 + ‖w‖ := by simpa using norm_sub_le (1 : ℂ) w
  exact ⟨by linarith, by linarith⟩

/-- Non-vanishing `1 - μ_i * q^{-s} ≠ 0` for `‖μ_i‖ ≤ 1`, `1 < q`, and `0 < s.re`. -/
theorem single_factor_ne_zero_of_re_pos {μ_i : ℂ} (hμ : ‖μ_i‖ ≤ 1) {q : ℝ} (hq : 1 < q)
    {s : ℂ} (hs : 0 < s.re) : 1 - μ_i * (q : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have hlt := (norm_eigenvalue_mul_cpow_neg_lt_one hμ hq hs).2
  have hnorm : (1 : ℝ) = ‖μ_i * (q : ℂ) ^ (-s)‖ := by
    simpa using congrArg norm (sub_eq_zero.mp hzero)
  linarith

/-- **Tempered Right Half-Plane Zero-Free Theorem**:
For `1 < q`, `0 < s.re`, and `∀ i, ‖μ i‖ ≤ 1`, `factoredInvEuler q s μ ≠ 0`. -/
theorem factoredInvEuler_ne_zero_of_re_pos {m : ℕ} {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re)
    {μ : Fin m → ℂ} (hμ : ∀ i : Fin m, ‖μ i‖ ≤ 1) : factoredInvEuler q s μ ≠ 0 := by
  unfold factoredInvEuler
  exact Finset.prod_ne_zero_iff.mpr fun i _ => single_factor_ne_zero_of_re_pos (hμ i) hq hs

/-- Under `∀ i, ‖μ i‖ ≤ 1`, `factoredEuler q s μ ≠ 0` throughout `0 < s.re`. -/
theorem factoredEuler_ne_zero_of_re_pos {m : ℕ} {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re)
    {μ : Fin m → ℂ} (hμ : ∀ i : Fin m, ‖μ i‖ ≤ 1) : factoredEuler q s μ ≠ 0 :=
  inv_ne_zero (factoredInvEuler_ne_zero_of_re_pos hq hs hμ)

/-- Monotonicity of finite products of nonnegative reals across arbitrary `Finset`. -/
private lemma real_finset_prod_le_prod {ι : Type*} (u : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ u, 0 ≤ f i) (hfg : ∀ i ∈ u, f i ≤ g i) : ∏ i ∈ u, f i ≤ ∏ i ∈ u, g i := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a t))
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t)) (ih hft hfgt) (Finset.prod_nonneg hft) hga

/-- **Quantitative Product Lower Bound on `‖factoredInvEuler q s μ‖`**:
For `1 < q`, `0 < s.re`, and `∀ i, ‖μ i‖ ≤ 1`,
`∏ i : Fin m, (1 - q ^ (-s.re)) ≤ ‖factoredInvEuler q s μ‖`. -/
theorem norm_factoredInvEuler_ge_prod {m : ℕ} {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re)
    {μ : Fin m → ℂ} (hμ : ∀ i : Fin m, ‖μ i‖ ≤ 1) :
    (∏ _i : Fin m, (1 - q ^ (-s.re))) ≤ ‖factoredInvEuler q s μ‖ := by
  unfold factoredInvEuler
  rw [norm_prod]
  have hpos : 0 < 1 - q ^ (-s.re) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs))
  exact real_finset_prod_le_prod Finset.univ _ _ (fun _ _ => hpos.le)
    (fun i _ => (single_factor_norm_bounds (hμ i) hq hs).1)

/-- Two-sided power bounds `(1 - q^{-Re(s)}) ^ m ≤ ‖factoredInvEuler q s μ‖ ≤ (1 + q^{-Re(s)}) ^ m`
in `0 < s.re`. -/
theorem norm_factoredInvEuler_bounds {m : ℕ} {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re)
    {μ : Fin m → ℂ} (hμ : ∀ i : Fin m, ‖μ i‖ ≤ 1) :
    (1 - q ^ (-s.re)) ^ m ≤ ‖factoredInvEuler q s μ‖ ∧
      ‖factoredInvEuler q s μ‖ ≤ (1 + q ^ (-s.re)) ^ m := by
  have hlow : (1 - q ^ (-s.re)) ^ m ≤ ‖factoredInvEuler q s μ‖ := by
    simpa using norm_factoredInvEuler_ge_prod hq hs hμ
  have hhigh : ‖factoredInvEuler q s μ‖ ≤ (1 + q ^ (-s.re)) ^ m := by
    unfold factoredInvEuler
    rw [norm_prod]
    calc
      (∏ i : Fin m, ‖1 - μ i * (q : ℂ) ^ (-s)‖) ≤ ∏ _i : Fin m, (1 + q ^ (-s.re)) :=
        real_finset_prod_le_prod Finset.univ _ _ (fun i _ => norm_nonneg _)
          (fun i _ => (single_factor_norm_bounds (hμ i) hq hs).2)
      _ = (1 + q ^ (-s.re)) ^ m := by simp
  exact ⟨hlow, hhigh⟩

/-- **Quantitative Upper Bound on `‖factoredEuler q s μ‖`**:
`‖factoredEuler q s μ‖ ≤ (∏ i : Fin m, (1 - q ^ (-s.re)))⁻¹` for `1 < q`, `0 < s.re`,
`∀ i, ‖μ i‖ ≤ 1`. -/
theorem norm_factoredEuler_le_inv_prod {m : ℕ} {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re)
    {μ : Fin m → ℂ} (hμ : ∀ i : Fin m, ‖μ i‖ ≤ 1) :
    ‖factoredEuler q s μ‖ ≤ (∏ _i : Fin m, (1 - q ^ (-s.re)))⁻¹ := by
  unfold factoredEuler
  rw [norm_inv]
  have h1 : 0 < 1 - q ^ (-s.re) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs))
  have hprod_pos : 0 < ∏ _i : Fin m, (1 - q ^ (-s.re)) := by simp [pow_pos h1 m]
  exact inv_anti₀ hprod_pos (norm_factoredInvEuler_ge_prod hq hs hμ)

/-- Two-sided norm bounds on `factoredEuler q s μ` throughout `0 < s.re`:
`((1 + q^{-Re(s)}) ^ m)⁻¹ ≤ ‖factoredEuler q s μ‖ ≤ ((1 - q^{-Re(s)}) ^ m)⁻¹`. -/
theorem norm_factoredEuler_bounds {m : ℕ} {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re)
    {μ : Fin m → ℂ} (hμ : ∀ i : Fin m, ‖μ i‖ ≤ 1) :
    ((1 + q ^ (-s.re)) ^ m)⁻¹ ≤ ‖factoredEuler q s μ‖ ∧
      ‖factoredEuler q s μ‖ ≤ ((1 - q ^ (-s.re)) ^ m)⁻¹ := by
  have hb := norm_factoredInvEuler_bounds hq hs hμ
  have h1 : 0 < 1 - q ^ (-s.re) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs))
  unfold factoredEuler
  rw [norm_inv]
  exact ⟨inv_anti₀ ((pow_pos h1 m).trans_le hb.1) hb.2, inv_anti₀ (pow_pos h1 m) hb.1⟩

/-- Uniform closed half-plane bounds on `‖factoredEuler q s μ‖` for `σ₀ ≤ s.re` (`0 < σ₀`). -/
theorem norm_factoredEuler_uniform_halfPlane_bounds {m : ℕ} {q σ₀ : ℝ} (hq : 1 < q)
    (hσ₀ : 0 < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) {μ : Fin m → ℂ} (hμ : ∀ i : Fin m, ‖μ i‖ ≤ 1) :
    ((1 + q ^ (-σ₀)) ^ m)⁻¹ ≤ ‖factoredEuler q s μ‖ ∧
      ‖factoredEuler q s μ‖ ≤ ((1 - q ^ (-σ₀)) ^ m)⁻¹ := by
  have hb := norm_factoredEuler_bounds hq (hσ₀.trans_le hs) hμ
  have hq_rpow : q ^ (-s.re) ≤ q ^ (-σ₀) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)
  have h1_σ : 0 < 1 - q ^ (-σ₀) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hσ₀))
  have hpos_plus : 0 < 1 + q ^ (-s.re) := by
    have hr : 0 ≤ q ^ (-s.re) := Real.rpow_nonneg (zero_lt_one.trans hq).le (-s.re)
    linarith
  have hup_pow : (1 - q ^ (-σ₀)) ^ m ≤ (1 - q ^ (-s.re)) ^ m :=
    pow_le_pow_left₀ h1_σ.le (by linarith) m
  have hdn_pow : (1 + q ^ (-s.re)) ^ m ≤ (1 + q ^ (-σ₀)) ^ m :=
    pow_le_pow_left₀ hpos_plus.le (by linarith) m
  exact ⟨(inv_anti₀ (pow_pos hpos_plus m) hdn_pow).trans hb.1,
    hb.2.trans (inv_anti₀ (pow_pos h1_σ m) hup_pow)⟩

/-- Finite-product complex differentiability helper via `Finset.induction_on`. -/
private lemma differentiable_complex_finset_prod {ι : Type*} (u : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ u, Differentiable ℂ (F i)) :
    Differentiable ℂ (fun s => ∏ i ∈ u, F i s) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Differentiable ℂ (F a) := hF a (Finset.mem_insert_self a t)
    have ht : Differentiable ℂ (fun s => ∏ i ∈ t, F i s) :=
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have heq : (fun s => ∏ i ∈ insert a t, F i s) = fun s => F a s * ∏ i ∈ t, F i s := by
      ext s
      exact Finset.prod_insert hat
    rw [heq]
    exact ha.mul ht

/-- For `0 < q`, `s ↦ factoredInvEuler q s μ` is entire (`Differentiable ℂ` on all of `ℂ`). -/
theorem differentiable_factoredInvEuler {m : ℕ} {q : ℝ} (hq : 0 < q) (μ : Fin m → ℂ) :
    Differentiable ℂ (fun s => factoredInvEuler q s μ) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  unfold factoredInvEuler
  refine differentiable_complex_finset_prod Finset.univ _ fun i _ => ?_
  have hpow : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl hq0)
  exact (differentiable_const (1 : ℂ)).sub ((differentiable_const (μ i)).mul hpow)

/-- **Tempered Right Half-Plane Holomorphicity (`DifferentiableAt ℂ`)**:
For `1 < q`, `0 < s.re`, and `∀ i, ‖μ i‖ ≤ 1`, `factoredEuler q · μ` is holomorphic at `s`. -/
theorem differentiableAt_factoredEuler_of_re_pos {m : ℕ} {q : ℝ} (hq : 1 < q) {s : ℂ}
    (hs : 0 < s.re) {μ : Fin m → ℂ} (hμ : ∀ i : Fin m, ‖μ i‖ ≤ 1) :
    DifferentiableAt ℂ (fun z => factoredEuler q z μ) s :=
  ((differentiable_factoredInvEuler (zero_lt_one.trans hq) μ) s).inv
    (factoredInvEuler_ne_zero_of_re_pos hq hs hμ)

/-- **Tempered Right Half-Plane Holomorphicity (`DifferentiableOn ℂ`)**:
For `1 < q` and `∀ i, ‖μ i‖ ≤ 1`, `factoredEuler q · μ` is holomorphic on `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_factoredEuler_rightHalfPlane {m : ℕ} {q : ℝ} (hq : 1 < q)
    {μ : Fin m → ℂ} (hμ : ∀ i : Fin m, ‖μ i‖ ≤ 1) :
    DifferentiableOn ℂ (fun z => factoredEuler q z μ) {z : ℂ | 0 < z.re} :=
  fun _ hs => (differentiableAt_factoredEuler_of_re_pos hq hs hμ).differentiableWithinAt

/-! ### Unitary imaginary axis (`Re(s) = 0`), periodicity, and half-period Asai sign shift -/

/-- The vertical period `imagPeriod q = 2 π i / log q` is purely imaginary (`Re = 0`). -/
@[simp]
theorem re_imagPeriod (q : ℝ) : (imagPeriod q).re = 0 := by
  unfold imagPeriod
  have hrewrite : (2 * (Real.pi : ℂ) * Complex.I) / (Real.log q : ℂ) =
      ((2 * Real.pi / Real.log q : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrewrite, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

/-- The vertical half-period `imagHalfPeriod q = π i / log q` is purely imaginary (`Re = 0`). -/
@[simp]
theorem re_imagHalfPeriod (q : ℝ) : (imagHalfPeriod q).re = 0 := by
  unfold imagHalfPeriod
  have hrewrite : ((Real.pi : ℂ) * Complex.I) / (Real.log q : ℂ) =
      ((Real.pi / Real.log q : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrewrite, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

/-- Twice `imagHalfPeriod q` equals `imagPeriod q`. -/
@[simp]
theorem two_mul_imagHalfPeriod (q : ℝ) : 2 * imagHalfPeriod q = imagPeriod q := by
  unfold imagHalfPeriod imagPeriod
  ring

/-- For `1 < q`, `0 < (imagHalfPeriod q).im` (`π / log q > 0`). -/
theorem im_imagHalfPeriod_pos {q : ℝ} (hq : 1 < q) : 0 < (imagHalfPeriod q).im := by
  unfold imagHalfPeriod
  have hrewrite : ((Real.pi : ℂ) * Complex.I) / (Real.log q : ℂ) =
      ((Real.pi / Real.log q : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrewrite, Complex.mul_I_im, Complex.ofReal_re]
  exact div_pos Real.pi_pos (Real.log_pos hq)

/-- Fundamental half-period evaluation `(q : ℂ) ^ (-imagHalfPeriod q) = -1` for `1 < q`. -/
theorem cpow_neg_imagHalfPeriod {q : ℝ} (hq : 1 < q) :
    (q : ℂ) ^ (-imagHalfPeriod q) = -1 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hlog : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_log hq_pos.le]
  unfold imagHalfPeriod
  have hexp : (Real.log q : ℂ) * -((Real.pi : ℂ) * Complex.I / (Real.log q : ℂ)) =
      -((Real.pi : ℂ) * Complex.I) := by field_simp [hlog]
  rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Fundamental full-period evaluation `(q : ℂ) ^ (-imagPeriod q) = 1` for `1 < q`. -/
theorem cpow_neg_imagPeriod {q : ℝ} (hq : 1 < q) : (q : ℂ) ^ (-imagPeriod q) = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hsplit : -imagPeriod q = -imagHalfPeriod q + -imagHalfPeriod q := by
    rw [← two_mul_imagHalfPeriod]
    ring
  rw [hsplit, Complex.cpow_add _ _ hq0, cpow_neg_imagHalfPeriod hq]
  norm_num

/-- **Half-Period Sign-Flip Law (`q^{-(s + π i / log q)} = -q^{-s}`)**:
For `1 < q`, shifting `s` vertically by `imagHalfPeriod q` negates `(q : ℂ) ^ (-s)`. -/
theorem cpow_neg_add_imagHalfPeriod {q : ℝ} (hq : 1 < q) (s : ℂ) :
    (q : ℂ) ^ (-(s + imagHalfPeriod q)) = -(q : ℂ) ^ (-s) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  rw [neg_add, Complex.cpow_add _ _ hq0, cpow_neg_imagHalfPeriod hq, mul_neg_one]

/-- **Vertical Periodicity Law (`q^{-(s + k · 2 π i / log q)} = q^{-s}`)** for `1 < q`, `k : ℤ`. -/
theorem cpow_neg_add_int_mul_imagPeriod {q : ℝ} (hq : 1 < q) (s : ℂ) (k : ℤ) :
    (q : ℂ) ^ (-(s + (k : ℂ) * imagPeriod q)) = (q : ℂ) ^ (-s) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hsplit : -(s + (k : ℂ) * imagPeriod q) = -s + (k : ℂ) * (-imagPeriod q) := by ring
  rw [hsplit, Complex.cpow_add _ _ hq0, Complex.cpow_int_mul, cpow_neg_imagPeriod hq, one_zpow,
    mul_one]

/-- Vertical periodicity of `factoredInvEuler` by integer multiples of `2 π i / log q`. -/
theorem factoredInvEuler_periodic {m : ℕ} {q : ℝ} (hq : 1 < q) (s : ℂ) (k : ℤ)
    (μ : Fin m → ℂ) :
    factoredInvEuler q (s + (k : ℂ) * imagPeriod q) μ = factoredInvEuler q s μ := by
  unfold factoredInvEuler
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cpow_neg_add_int_mul_imagPeriod hq s k]

/-- Vertical periodicity of `factoredEuler` by integer multiples of `2 π i / log q`. -/
theorem factoredEuler_periodic {m : ℕ} {q : ℝ} (hq : 1 < q) (s : ℂ) (k : ℤ) (μ : Fin m → ℂ) :
    factoredEuler q (s + (k : ℂ) * imagPeriod q) μ = factoredEuler q s μ := by
  unfold factoredEuler
  rw [factoredInvEuler_periodic hq s k μ]

/-- **Half-Period Asai Sign Exchange for `factoredInvEuler`**:
Shifting `s` by `π i / log q` sends `factoredInvEuler q s μ` to `factoredInvEuler q s (-μ)`. -/
theorem factoredInvEuler_add_imagHalfPeriod {m : ℕ} {q : ℝ} (hq : 1 < q) (s : ℂ)
    (μ : Fin m → ℂ) :
    factoredInvEuler q (s + imagHalfPeriod q) μ = factoredInvEuler q s (fun i => -μ i) := by
  unfold factoredInvEuler
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cpow_neg_add_imagHalfPeriod hq s]
  ring

/-- **Half-Period Asai Sign Exchange for `factoredEuler`**:
Shifting `s` by `π i / log q` exchanges `factoredEuler q s μ` (`Asai⁺`) with
`factoredEuler q s (-μ)` (`Asai⁻`). -/
theorem factoredEuler_add_imagHalfPeriod {m : ℕ} {q : ℝ} (hq : 1 < q) (s : ℂ) (μ : Fin m → ℂ) :
    factoredEuler q (s + imagHalfPeriod q) μ = factoredEuler q s (fun i => -μ i) := by
  unfold factoredEuler
  rw [factoredInvEuler_add_imagHalfPeriod hq s μ]

/-- Exact vanishing criterion (`0 < q`): `factoredInvEuler q s μ = 0 ↔ ∃ i, μ i = (q : ℂ) ^ s`. -/
theorem factoredInvEuler_eq_zero_iff {m : ℕ} {q : ℝ} (hq : 0 < q) (s : ℂ) (μ : Fin m → ℂ) :
    factoredInvEuler q s μ = 0 ↔ ∃ i : Fin m, μ i = (q : ℂ) ^ s := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hqs_nz : (q : ℂ) ^ s ≠ 0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl hq0)
  unfold factoredInvEuler
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    have hmul : μ i * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hi).symm
    rw [Complex.cpow_neg] at hmul
    exact ⟨i, (div_eq_one_iff_eq hqs_nz).mp (by simpa [div_eq_mul_inv] using hmul)⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [hi, Complex.cpow_neg, mul_inv_cancel₀ hqs_nz, sub_self]

/-- **Exact Characterization of the Unitary Imaginary-Axis Pole Locus**:
For `0 < q`, `s ∈ imagAxisPoleLocus q μ ↔ s.re = 0 ∧ ∃ i, μ i = (q : ℂ) ^ s`. -/
theorem mem_imagAxisPoleLocus_iff {m : ℕ} {q : ℝ} (hq : 0 < q) {s : ℂ} {μ : Fin m → ℂ} :
    s ∈ imagAxisPoleLocus q μ ↔ s.re = 0 ∧ ∃ i : Fin m, μ i = (q : ℂ) ^ s := by
  change s.re = 0 ∧ factoredInvEuler q s μ = 0 ↔ _
  rw [factoredInvEuler_eq_zero_iff hq s μ]

/-- Parameterization of `imagAxisPoleLocus` along `s = I * t` (`t : ℝ`). -/
theorem mul_I_mem_imagAxisPoleLocus_iff {m : ℕ} {q : ℝ} (hq : 0 < q) (t : ℝ) (μ : Fin m → ℂ) :
    Complex.I * (t : ℂ) ∈ imagAxisPoleLocus q μ ↔
      ∃ i : Fin m, μ i = (q : ℂ) ^ (Complex.I * (t : ℂ)) := by
  rw [mem_imagAxisPoleLocus_iff hq]
  have hre : (Complex.I * (t : ℂ)).re = 0 := by simp
  exact ⟨fun h => h.2, fun h => ⟨hre, h⟩⟩

/-- Any eigenvalue contributing a zero on `Re(s) = 0` lies on the unit circle `‖μ_i‖ = 1`. -/
theorem norm_eq_one_of_imagAxis_zero {q : ℝ} (hq : 0 < q) {s μ_i : ℂ} (hs : s.re = 0)
    (hz : 1 - μ_i * (q : ℂ) ^ (-s) = 0) : ‖μ_i‖ = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hqs_nz : (q : ℂ) ^ s ≠ 0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl hq0)
  have hmul : μ_i * ((q : ℂ) ^ s)⁻¹ = 1 := by
    rw [← Complex.cpow_neg]
    exact (sub_eq_zero.mp hz).symm
  have heq : μ_i = (q : ℂ) ^ s :=
    (div_eq_one_iff_eq hqs_nz).mp (by simpa [div_eq_mul_inv] using hmul)
  rw [heq, Complex.norm_cpow_eq_rpow_re_of_pos hq s, hs, Real.rpow_zero]

/-- Explicit logarithm-argument solution `(q : ℂ) ^ s = μ_i` with `s.re = log ‖μ_i‖ / log q`. -/
private lemma exists_cpow_eq_of_ne_zero {q : ℝ} (hq : 1 < q) {μ_i : ℂ} (hμ0 : μ_i ≠ 0) :
    ∃ s : ℂ, (q : ℂ) ^ s = μ_i ∧ s.re = Real.log ‖μ_i‖ / Real.log q := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hlog_nz : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  refine ⟨Complex.log μ_i / (Real.log q : ℂ), ?_, ?_⟩
  · rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_log hq_pos.le,
      mul_div_cancel₀ (Complex.log μ_i) hlog_nz, Complex.exp_log hμ0]
  · rw [Complex.div_ofReal_re, Complex.log_re]

/-- Every unit-circle eigenvalue `‖μ i‖ = 1` (`1 < q`) produces a pole in `imagAxisPoleLocus`. -/
theorem exists_mem_imagAxisPoleLocus_of_norm_eq_one {m : ℕ} {q : ℝ} (hq : 1 < q)
    {μ : Fin m → ℂ} (i : Fin m) (hi : ‖μ i‖ = 1) :
    ∃ s : ℂ, s ∈ imagAxisPoleLocus q μ ∧ μ i = (q : ℂ) ^ s := by
  have hμ0 : μ i ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hi
    exact zero_ne_one hi
  obtain ⟨s, hs_eq, hs_re⟩ := exists_cpow_eq_of_ne_zero hq hμ0
  have hre0 : s.re = 0 := by rw [hs_re, hi, Real.log_one, zero_div]
  exact ⟨s, (mem_imagAxisPoleLocus_iff (zero_lt_one.trans hq)).mpr ⟨hre0, i, hs_eq.symm⟩,
    hs_eq.symm⟩

/-- **Necessary and Sufficient Characterization of Right Half-Plane Zero-Freeness**:
For `1 < q`, `factoredInvEuler q s μ ≠ 0` for all `0 < s.re` **if and only if** `∀ i, ‖μ i‖ ≤ 1`. -/
theorem zeroFree_rightHalfPlane_iff_tempered {m : ℕ} {q : ℝ} (hq : 1 < q) (μ : Fin m → ℂ) :
    (∀ s : ℂ, 0 < s.re → factoredInvEuler q s μ ≠ 0) ↔ ∀ i : Fin m, ‖μ i‖ ≤ 1 := by
  constructor
  · intro hzf i
    by_contra hnot
    have hgt : 1 < ‖μ i‖ := lt_of_not_ge hnot
    have hμ0 : μ i ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hgt
      linarith
    obtain ⟨s, hs_eq, hs_re⟩ := exists_cpow_eq_of_ne_zero hq hμ0
    have hs_pos : 0 < s.re := by
      rw [hs_re]
      exact div_pos (Real.log_pos hgt) (Real.log_pos hq)
    exact hzf s hs_pos ((factoredInvEuler_eq_zero_iff (zero_lt_one.trans hq) s μ).mpr
      ⟨i, hs_eq.symm⟩)
  · exact fun hμ _ hs => factoredInvEuler_ne_zero_of_re_pos hq hs hμ

/-- Exact vertical lattice fiber (`1 < q`): `(q : ℂ) ^ s₁ = (q : ℂ) ^ s₂ ↔ ∃ k : ℤ, s₁ = s₂ +
k * imagPeriod q`. -/
theorem cpow_eq_cpow_iff_exists_int_imagPeriod {q : ℝ} (hq : 1 < q) (s₁ s₂ : ℂ) :
    (q : ℂ) ^ s₁ = (q : ℂ) ^ s₂ ↔ ∃ k : ℤ, s₁ = s₂ + (k : ℂ) * imagPeriod q := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hlog_nz : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0,
    ← Complex.ofReal_log hq_pos.le, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    unfold imagPeriod
    apply mul_left_cancel₀ hlog_nz
    calc
      (Real.log q : ℂ) * s₁ = (Real.log q : ℂ) * s₂ + k * (2 * Real.pi * Complex.I) := hk
      _ = (Real.log q : ℂ) *
            (s₂ + (k : ℂ) * (2 * Real.pi * Complex.I / (Real.log q : ℂ))) := by
        field_simp [hlog_nz]
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    unfold imagPeriod
    field_simp [hlog_nz]

/-- Vertical translation invariance of `imagAxisPoleLocus q μ` by `k * imagPeriod q` (`k : ℤ`). -/
theorem mem_imagAxisPoleLocus_add_int_mul_imagPeriod {m : ℕ} {q : ℝ} (hq : 1 < q) (s : ℂ)
    (k : ℤ) (μ : Fin m → ℂ) :
    s + (k : ℂ) * imagPeriod q ∈ imagAxisPoleLocus q μ ↔ s ∈ imagAxisPoleLocus q μ := by
  have hre : (s + (k : ℂ) * imagPeriod q).re = s.re := by
    simp [Complex.add_re, Complex.mul_re, re_imagPeriod]
  change (s + (k : ℂ) * imagPeriod q).re = 0 ∧
      factoredInvEuler q (s + (k : ℂ) * imagPeriod q) μ = 0 ↔
    s.re = 0 ∧ factoredInvEuler q s μ = 0
  rw [hre, factoredInvEuler_periodic hq s k μ]

/-- Half-period translation `s ↦ s + π i / log q` exchanges `imagAxisPoleLocus q (-μ)` and
`imagAxisPoleLocus q μ`. -/
theorem mem_imagAxisPoleLocus_add_imagHalfPeriod {m : ℕ} {q : ℝ} (hq : 1 < q) (s : ℂ)
    (μ : Fin m → ℂ) :
    s + imagHalfPeriod q ∈ imagAxisPoleLocus q μ ↔
      s ∈ imagAxisPoleLocus q (fun i => -μ i) := by
  have hre : (s + imagHalfPeriod q).re = s.re := by simp [Complex.add_re, re_imagHalfPeriod]
  change (s + imagHalfPeriod q).re = 0 ∧
      factoredInvEuler q (s + imagHalfPeriod q) μ = 0 ↔
    s.re = 0 ∧ factoredInvEuler q s (fun i => -μ i) = 0
  rw [hre, factoredInvEuler_add_imagHalfPeriod hq s μ]

end AnalyticEuler

/-! ### Concrete non-vacuity witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

/-- Trivial unramified character eigenvalue tuple (`m = 1`, `μ₀ = 1`). -/
def trivEig : Fin 1 → ℂ := fun _ => 1

/-- Quadratic unramified sign character eigenvalue tuple (`m = 1`, `μ₀ = -1`). -/
def quadSignEig : Fin 1 → ℂ := fun _ => -1

/-- Non-tempered Arthur-type eigenvalue tuple (`m = 1`, `μ₀ = 3` at `q = 3`). -/
def arthurNonTemperedEig : Fin 1 → ℂ := fun _ => 3

/-- Reducible principal-series `Asai⁺` reverse Euler polynomial `(1 - X)(1 + X) = 1 - X^2`. -/
noncomputable def reducibleAsaiPlusPoly : Polynomial ℂ := (1 - X) * (1 + X)

/-- Reducible principal-series `Asai⁻` reverse Euler polynomial `(1 - X)(1 + X) = 1 - X^2`. -/
noncomputable def reducibleAsaiMinusPoly : Polynomial ℂ := (1 - X) * (1 + X)

/-- Reducible principal-series Rankin–Selberg reverse Euler polynomial `(1 - X)^2`. -/
noncomputable def reducibleRSPoly : Polynomial ℂ := (1 - X) ^ 2

/-- Full rank-2 `U(2)` trivial-parameter `Asai⁺` reverse Euler polynomial `(1 - X)^3 (1 + X)`. -/
noncomputable def u2TrivialAsaiPlusPoly : Polynomial ℂ := (1 - X) ^ 3 * (1 + X)

/-- Full rank-2 `U(2)` trivial-parameter `Asai⁻` reverse Euler polynomial `(1 + X)^3 (1 - X)`. -/
noncomputable def u2TrivialAsaiMinusPoly : Polynomial ℂ := (1 + X) ^ 3 * (1 - X)

/-- Full rank-2 `U(2)` trivial-parameter Rankin–Selberg polynomial `(1 - X)^4`. -/
noncomputable def u2TrivialRSPoly : Polynomial ℂ := (1 - X) ^ 4

/-- **Witness 1a (Algebraic Pole Orders for the Trivial Character `μ₀ = 1`)**:
`Asai⁺` (`1 - X`) has simple pole at `X = 1` and `0` at `X = -1`, while `Asai⁻` (`1 + X`) is
regular at `X = 1` and carries its simple companion pole at `X = -1`. -/
theorem witness_trivial_char_poles :
    poleOrderAt (spectralRevPoly (fun i => trivEig i ^ 2)) 1 = 1 ∧
      poleOrderAt (spectralRevPoly trivEig) 1 = 1 ∧
      poleOrderAt (spectralRevPoly (fun i => -trivEig i)) 1 = 0 ∧
      poleOrderAt (spectralRevPoly (fun i => -trivEig i)) (-1) = 1 := by
  classical
  have hm1 : (-1 : ℂ) ≠ 1 := by norm_num
  simp [trivEig, poleOrderAt_spectralRevPoly_one, poleOrderAt_spectralRevPoly_neg_one, hm1]

/-- **Witness 1b (Analytic Evaluation for the Trivial Character at `q = 3`)**:
`Asai⁺` has a pole at `s = 0`, whereas `Asai⁻` is regular at `s = 0` (`= 1 / 2`) and has its
shifted pole at `s = π i / log 3`. -/
theorem witness_trivial_char_analytic_q3 :
    (0 : ℂ) ∈ imagAxisPoleLocus 3 trivEig ∧
      factoredEuler 3 0 (fun i => -trivEig i) = (1 / 2 : ℂ) ∧
      imagHalfPeriod 3 ∈ imagAxisPoleLocus 3 (fun i => -trivEig i) ∧
      factoredEuler 3 (imagHalfPeriod 3) trivEig = (1 / 2 : ℂ) := by
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have h3_gt : (1 : ℝ) < 3 := by norm_num
  have hpole0 : (0 : ℂ) ∈ imagAxisPoleLocus 3 trivEig :=
    (mem_imagAxisPoleLocus_iff h3_pos).mpr ⟨Complex.zero_re, 0, by simp [trivEig]⟩
  have hval0 : factoredEuler 3 0 (fun i => -trivEig i) = (1 / 2 : ℂ) := by
    unfold factoredEuler
    rw [factoredInvEuler_zero_s]
    simp [trivEig]
    norm_num
  have hpole_half : imagHalfPeriod 3 ∈ imagAxisPoleLocus 3 (fun i => -trivEig i) := by
    have hshift : (0 : ℂ) + imagHalfPeriod 3 ∈ imagAxisPoleLocus 3 (fun i => -trivEig i) := by
      rw [mem_imagAxisPoleLocus_add_imagHalfPeriod h3_gt 0 (fun i => -trivEig i)]
      simpa [neg_neg] using hpole0
    simpa using hshift
  have hval_half : factoredEuler 3 (imagHalfPeriod 3) trivEig = (1 / 2 : ℂ) := by
    simpa [hval0] using factoredEuler_add_imagHalfPeriod h3_gt 0 trivEig
  exact ⟨hpole0, hval0, hpole_half, hval_half⟩

/-- **Witness 2a (Algebraic Pole Orders for the Quadratic Sign Character `μ₀ = -1`)**:
Twisting by the unramified quadratic character flips the simple pole at `X = 1` to `Asai⁻`. -/
theorem witness_quad_sign_char_poles :
    poleOrderAt (spectralRevPoly (fun i => quadSignEig i ^ 2)) 1 = 1 ∧
      poleOrderAt (spectralRevPoly quadSignEig) 1 = 0 ∧
      poleOrderAt (spectralRevPoly (fun i => -quadSignEig i)) 1 = 1 ∧
      poleOrderAt (spectralRevPoly quadSignEig) (-1) = 1 := by
  classical
  have hm1 : (-1 : ℂ) ≠ 1 := by norm_num
  simp [quadSignEig, poleOrderAt_spectralRevPoly_one, poleOrderAt_spectralRevPoly_neg_one, hm1]

/-- **Witness 2b (Analytic Evaluation for the Quadratic Sign Character at `q = 3`)**:
`Asai⁺` equals `1 / 2` at `s = 0` with pole at `π i / log 3`, while `Asai⁻` has its pole at `0`. -/
theorem witness_quad_sign_char_analytic_q3 :
    factoredEuler 3 0 quadSignEig = (1 / 2 : ℂ) ∧
      (0 : ℂ) ∈ imagAxisPoleLocus 3 (fun i => -quadSignEig i) ∧
      imagHalfPeriod 3 ∈ imagAxisPoleLocus 3 quadSignEig := by
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have h3_gt : (1 : ℝ) < 3 := by norm_num
  have hval0 : factoredEuler 3 0 quadSignEig = (1 / 2 : ℂ) := by
    unfold factoredEuler
    rw [factoredInvEuler_zero_s]
    simp [quadSignEig]
    norm_num
  have hpole0 : (0 : ℂ) ∈ imagAxisPoleLocus 3 (fun i => -quadSignEig i) :=
    (mem_imagAxisPoleLocus_iff h3_pos).mpr ⟨Complex.zero_re, 0, by simp [quadSignEig]⟩
  have hpole_half : imagHalfPeriod 3 ∈ imagAxisPoleLocus 3 quadSignEig := by
    have hshift : (0 : ℂ) + imagHalfPeriod 3 ∈ imagAxisPoleLocus 3 quadSignEig :=
      (mem_imagAxisPoleLocus_add_imagHalfPeriod h3_gt 0 quadSignEig).mpr hpole0
    simpa using hshift
  exact ⟨hval0, hpole0, hpole_half⟩

/-- **Sharpness Counterexample 1 (Non-Tempered Arthur-Type Parameter `μ₀ = 3` at `q = 3`)**:
`‖μ₀‖ = 3 > 1` yields `factoredInvEuler 3 1 arthurNonTemperedEig = 0` inside `Re(s) > 0`, proving
necessity of `∀ i, ‖μ i‖ ≤ 1` for right half-plane holomorphicity. -/
theorem counterexample_nontempered_arthur :
    ‖arthurNonTemperedEig 0‖ = 3 ∧
      1 < ‖arthurNonTemperedEig 0‖ ∧
      0 < (1 : ℂ).re ∧
      factoredInvEuler 3 1 arthurNonTemperedEig = 0 := by
  have hnorm : ‖arthurNonTemperedEig 0‖ = 3 := by simp [arthurNonTemperedEig]
  have hzero : factoredInvEuler 3 1 arthurNonTemperedEig = 0 := by
    rw [factoredInvEuler_fin_one]
    simp [arthurNonTemperedEig, Complex.cpow_neg_one]
  exact ⟨hnorm, by linarith, by norm_num, hzero⟩

/-- Helper computing `poleOrderAt (1 - X) 1 = 1` and `poleOrderAt (1 + X) 1 = 0` over `ℂ`. -/
private lemma poleOrderAt_one_sub_and_one_add_complex :
    poleOrderAt (1 - X : Polynomial ℂ) 1 = 1 ∧ poleOrderAt (1 + X : Polynomial ℂ) 1 = 0 := by
  classical
  have hsub : (1 - X : Polynomial ℂ) = linearRevFactor (1 : ℂ) := by simp [linearRevFactor]
  have hadd : (1 + X : Polynomial ℂ) = linearRevFactor (-1 : ℂ) := by simp [linearRevFactor]
  have hm1 : (-1 : ℂ) ≠ 1 := by norm_num
  rw [hsub, hadd, poleOrderAt_linearRevFactor_one, poleOrderAt_linearRevFactor_one]
  simp [hm1]

/-- **Sharpness Counterexample 2a (Reducible Principal-Series Double-Pole Parameter)**:
For `P⁺ = P⁻ = (1 - X)(1 + X)` and `P_RS = (1 - X)^2`, `poleOrderAt P_RS 1 = 2` and **both** `P⁺`
and `P⁻` have simple poles at `X = 1`, proving necessity of `poleOrderAt P_RS 1 = 1` in Goldberg's
dichotomy. -/
theorem counterexample_reducible_double_pole :
    reducibleAsaiPlusPoly.coeff 0 = 1 ∧
      reducibleAsaiMinusPoly = reducibleAsaiPlusPoly.comp (-X) ∧
      reducibleAsaiPlusPoly * reducibleAsaiMinusPoly = reducibleRSPoly.comp (X ^ 2) ∧
      poleOrderAt reducibleRSPoly 1 = 2 ∧
      poleOrderAt reducibleAsaiPlusPoly 1 = 1 ∧
      poleOrderAt reducibleAsaiMinusPoly 1 = 1 := by
  have hc0 : reducibleAsaiPlusPoly.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [reducibleAsaiPlusPoly]
  have hsign : reducibleAsaiMinusPoly = reducibleAsaiPlusPoly.comp (-X) := by
    unfold reducibleAsaiMinusPoly reducibleAsaiPlusPoly
    simp only [mul_comp, sub_comp, add_comp, one_comp, X_comp]
    ring
  have hfac : reducibleAsaiPlusPoly * reducibleAsaiMinusPoly = reducibleRSPoly.comp (X ^ 2) := by
    unfold reducibleAsaiPlusPoly reducibleAsaiMinusPoly reducibleRSPoly
    simp only [pow_comp, sub_comp, one_comp, X_comp]
    ring
  have hp := poleOrderAt_one_sub_and_one_add_complex
  have hnz1 : (1 - X : Polynomial ℂ) ≠ 0 := by
    simpa [linearRevFactor] using linearRevFactor_ne_zero (1 : ℂ)
  have hnz2 : (1 + X : Polynomial ℂ) ≠ 0 := by
    simpa [linearRevFactor] using linearRevFactor_ne_zero (-1 : ℂ)
  have hrs : poleOrderAt reducibleRSPoly 1 = 2 := by
    unfold reducibleRSPoly
    rw [poleOrderAt_pow hnz1 2 1, hp.1]
  have hplus1 : poleOrderAt reducibleAsaiPlusPoly 1 = 1 := by
    unfold reducibleAsaiPlusPoly
    rw [poleOrderAt_mul hnz1 hnz2 1, hp.1, hp.2]
  exact ⟨hc0, hsign, hfac, hrs, hplus1, hplus1⟩

/-- **Sharpness Counterexample 2b (Rank-2 `U(2)` Trivial Satake Parameter on `M_2(ℂ)`)**:
For `P⁺ = (1 - X)^3 (1 + X)`, `P⁻ = (1 + X)^3 (1 - X)`, `P_RS = (1 - X)^4`, `poleOrderAt P_RS 1 =
4` and **both** `Asai⁺` (order `3`) and `Asai⁻` (order `1`) have poles at `X = 1`. -/
theorem counterexample_u2_trivial_parameter :
    u2TrivialAsaiPlusPoly.coeff 0 = 1 ∧
      u2TrivialAsaiMinusPoly = u2TrivialAsaiPlusPoly.comp (-X) ∧
      u2TrivialAsaiPlusPoly * u2TrivialAsaiMinusPoly = u2TrivialRSPoly.comp (X ^ 2) ∧
      poleOrderAt u2TrivialRSPoly 1 = 4 ∧
      poleOrderAt u2TrivialAsaiPlusPoly 1 = 3 ∧
      u2TrivialAsaiMinusPoly.eval 1 = 0 ∧
      poleOrderAt u2TrivialAsaiMinusPoly 1 = 1 := by
  have hc0 : u2TrivialAsaiPlusPoly.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [u2TrivialAsaiPlusPoly]
  have hsign : u2TrivialAsaiMinusPoly = u2TrivialAsaiPlusPoly.comp (-X) := by
    unfold u2TrivialAsaiMinusPoly u2TrivialAsaiPlusPoly
    simp only [mul_comp, pow_comp, sub_comp, add_comp, one_comp, X_comp]
    ring
  have hfac : u2TrivialAsaiPlusPoly * u2TrivialAsaiMinusPoly = u2TrivialRSPoly.comp (X ^ 2) := by
    unfold u2TrivialAsaiPlusPoly u2TrivialAsaiMinusPoly u2TrivialRSPoly
    simp only [pow_comp, sub_comp, one_comp, X_comp]
    ring
  have hp := poleOrderAt_one_sub_and_one_add_complex
  have hnz1 : (1 - X : Polynomial ℂ) ≠ 0 := by
    simpa [linearRevFactor] using linearRevFactor_ne_zero (1 : ℂ)
  have hnz2 : (1 + X : Polynomial ℂ) ≠ 0 := by
    simpa [linearRevFactor] using linearRevFactor_ne_zero (-1 : ℂ)
  have hrs : poleOrderAt u2TrivialRSPoly 1 = 4 := by
    unfold u2TrivialRSPoly
    rw [poleOrderAt_pow hnz1 4 1, hp.1]
  have hplus1 : poleOrderAt u2TrivialAsaiPlusPoly 1 = 3 := by
    unfold u2TrivialAsaiPlusPoly
    rw [poleOrderAt_mul (pow_ne_zero 3 hnz1) hnz2 1, poleOrderAt_pow hnz1 3 1, hp.1, hp.2]
  have hminus1 : poleOrderAt u2TrivialAsaiMinusPoly 1 = 1 := by
    unfold u2TrivialAsaiMinusPoly
    rw [poleOrderAt_mul (pow_ne_zero 3 hnz2) hnz1 1, poleOrderAt_pow hnz2 3 1, hp.2, hp.1]
  exact ⟨hc0, hsign, hfac, hrs, hplus1, by simp [u2TrivialAsaiMinusPoly], hminus1⟩

end WitnessesAndSharpness

end AsaiTensorFactorization.RankinSelbergPoles

end
