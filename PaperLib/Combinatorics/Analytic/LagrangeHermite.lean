module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Binomial

import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Hermite–Lagrange Inversion, Binomial Square-Root Expansions, and Analytic Convergence

1. **Formal Hermite–Lagrange series and division-free inversion**: over any commutative ring $R$,
   `PowerSeries.lagrangeHermiteSeries φ ψ := ∑_{n ≥ 0} [X^n](\psi \phi^n) X^n` satisfies, for
   $\phi(0) \in R^\times$ and $T = \text{lagrangeSeries } \phi\, h_\phi$:
   `(1 - X * (d⁄dX φ).subst T) * d⁄dX T = φ.subst T`,
   `φ.subst T * lagrangeHermiteSeries φ ψ = ψ.subst T * d⁄dX T`, and
   `(1 - X * (d⁄dX φ).subst T) * lagrangeHermiteSeries φ ψ = ψ.subst T`.
2. **Binomial expansions of `posSqrt (1 + C a * X)` and its reciprocal**: over any field $K$ of
   characteristic zero, we compute their coefficients via `Ring.choose (±1 / 2) n` and bridge to
   `catalan n` and `Nat.centralBinom n`.
3. **Real-analytic Hermite–Lagrange convergence bridge**: if real-analytic $\phi, \psi, u$ at $0$
   satisfy $u(0) = 0$, $\phi(0) \neq 0$, and $u(w) = w \phi(u(w))$ near $0$, then
   $w \mapsto \psi(u(w)) / (1 - w \phi'(u(w)))$ expands as `lagrangeHermiteSeries φ_ps ψ_ps` near
   $0$.

## Main declarations

- `PowerSeries.lagrangeHermiteSeries`, `PowerSeries.lagrangeHermiteSeries_def`,
  `PowerSeries.coeff_lagrangeHermiteSeries`, `PowerSeries.constantCoeff_lagrangeHermiteSeries`,
  `PowerSeries.map_lagrangeHermiteSeries`
- `PowerSeries.one_sub_X_mul_deriv_subst_mul_deriv_lagrangeSeries`,
  `PowerSeries.subst_lagrangeSeries_mul_lagrangeHermiteSeries`,
  `PowerSeries.one_sub_X_mul_deriv_subst_mul_lagrangeHermiteSeries`
- `PowerSeries.coeff_posSqrt_one_add_C_mul_X`, `PowerSeries.coeff_inv_posSqrt_one_add_C_mul_X`,
  `PowerSeries.catalan_eq_choose_half`, `PowerSeries.choose_neg_half_eq_centralBinom`
- `Real.hasFPowerSeriesAt_div_one_sub_mul_deriv_lagrangeHermite`,
  `Real.eventually_hasSum_lagrangeHermite`
-/

public section

open scoped PowerSeries Topology

namespace PowerSeries

/-! ### Formal Hermite–Lagrange series -/

section LagrangeHermiteDef

variable {R : Type*} [CommRing R]

/-- The formal Hermite–Lagrange (Goulden–Jackson) series
$\sum_{n=0}^\infty \bigl([X^n](\psi(X)\,\phi(X)^n)\bigr) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def lagrangeHermiteSeries (φ ψ : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (ψ * φ ^ n)

/-- Explicit unfolding formula for `PowerSeries.lagrangeHermiteSeries`. -/
theorem lagrangeHermiteSeries_def (φ ψ : R⟦X⟧) :
    lagrangeHermiteSeries φ ψ = PowerSeries.mk fun n ↦ coeff n (ψ * φ ^ n) := by rfl

/-- The `n`-th coefficient of `PowerSeries.lagrangeHermiteSeries φ ψ` is
`coeff n (ψ * φ ^ n)`. -/
@[simp, grind =]
theorem coeff_lagrangeHermiteSeries (φ ψ : R⟦X⟧) (n : ℕ) :
    coeff n (lagrangeHermiteSeries φ ψ) = coeff n (ψ * φ ^ n) := coeff_mk n _

/-- The constant coefficient of `PowerSeries.lagrangeHermiteSeries φ ψ` is `constantCoeff ψ`. -/
@[simp, grind =]
theorem constantCoeff_lagrangeHermiteSeries (φ ψ : R⟦X⟧) :
    constantCoeff (lagrangeHermiteSeries φ ψ) = constantCoeff ψ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lagrangeHermiteSeries, pow_zero, mul_one,
    coeff_zero_eq_constantCoeff_apply]

/-- Applying a ring homomorphism to coefficients commutes with
`PowerSeries.lagrangeHermiteSeries`. -/
@[simp]
theorem map_lagrangeHermiteSeries {S : Type*} [CommRing S] (f : R →+* S) (φ ψ : R⟦X⟧) :
    (lagrangeHermiteSeries φ ψ).map f = lagrangeHermiteSeries (φ.map f) (ψ.map f) := by
  ext n; rw [coeff_map, coeff_lagrangeHermiteSeries, coeff_lagrangeHermiteSeries, ← map_pow,
    ← map_mul, coeff_map]

/-- When $\phi = 1$, `PowerSeries.lagrangeHermiteSeries 1 ψ` reduces to `ψ`. -/
@[simp]
theorem lagrangeHermiteSeries_one_left (ψ : R⟦X⟧) : lagrangeHermiteSeries 1 ψ = ψ := by
  ext n; simp

/-- When $\psi = 0$, `PowerSeries.lagrangeHermiteSeries φ 0` is `0`. -/
@[simp]
theorem lagrangeHermiteSeries_zero_right (φ : R⟦X⟧) : lagrangeHermiteSeries φ 0 = 0 := by
  ext n; simp

end LagrangeHermiteDef

/-! ### Division-free Hermite–Lagrange inversion identities -/

section LagrangeHermiteInversion

variable {R : Type*} [CommRing R]

private theorem lagrangeSeries_congr' {φ₁ φ₂ : R⟦X⟧} (h : φ₁ = φ₂)
    (h₁ : IsUnit (constantCoeff φ₁)) (h₂ : IsUnit (constantCoeff φ₂)) :
    lagrangeSeries φ₁ h₁ = lagrangeSeries φ₂ h₂ := by subst h; rfl

/-- **Formal differential equation for the Lagrange solution series.** Over any commutative ring
$R$, for every $\phi \in R\llbracket X \rrbracket$ with $\phi(0) \in R^\times$, the solution
$T = T_\phi$ of $T = X \phi(T)$ satisfies $(1 - X \cdot \phi'(T)) \cdot T' = \phi(T)$. -/
theorem one_sub_X_mul_deriv_subst_mul_deriv_lagrangeSeries (φ : R⟦X⟧)
    (hφ : IsUnit (constantCoeff φ)) :
    (1 - X * (d⁄dX φ).subst (lagrangeSeries φ hφ)) * d⁄dX (lagrangeSeries φ hφ) =
      φ.subst (lagrangeSeries φ hφ) := by
  have hd := congrArg d⁄dX (lagrangeSeries_eq_X_mul_subst φ hφ)
  rw [Derivation.leibniz, derivative_X, derivative_subst (hasSubst_lagrangeSeries φ hφ),
    smul_eq_mul, smul_eq_mul, mul_one] at hd
  linear_combination hd

private theorem subst_lagrangeSeries_mul_lagrangeHermiteSeries_rat [Algebra ℚ R]
    (φ ψ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    φ.subst (lagrangeSeries φ hφ) * lagrangeHermiteSeries φ ψ =
      ψ.subst (lagrangeSeries φ hφ) * d⁄dX (lagrangeSeries φ hφ) := by
  let T : R⟦X⟧ := lagrangeSeries φ hφ
  have hT : HasSubst T := hasSubst_lagrangeSeries φ hφ
  let U : R⟦X⟧ˣ := (isUnit_iff_constantCoeff.2 hφ).unit
  have hU : (U : R⟦X⟧) = φ := IsUnit.unit_spec (isUnit_iff_constantCoeff.2 hφ)
  let ξ : R⟦X⟧ := ψ * ↑(U⁻¹)
  let G : R⟦X⟧ := PowerSeries.mk fun n ↦ match n with
    | 0 => 0
    | k + 1 => algebraMap ℚ R (1 / (k + 1 : ℚ)) * coeff k ξ
  have hcancel (n : ℕ) : algebraMap ℚ R (1 / (n + 1 : ℚ)) * ((n : R) + 1) = 1 := by
    rw [show ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) by simp, ← map_mul,
      one_div_mul_cancel (by positivity), map_one]
  have hG_deriv : d⁄dX G = ξ := by
    ext n; rw [coeff_derivative, coeff_mk]; dsimp only
    rw [mul_assoc, mul_comm (coeff n ξ), ← mul_assoc, hcancel n, one_mul]
  have hderiv_subst : d⁄dX (G.subst T) = lagrangeHermiteSeries φ ψ := by
    ext n; rw [coeff_derivative, coeff_lagrangeHermiteSeries,
      coeff_succ_subst_lagrangeSeries φ G hφ n, hG_deriv]
    have hpow : ξ * φ ^ (n + 1) = ψ * φ ^ n := by
      calc ξ * φ ^ (n + 1) = ψ * ((↑(U⁻¹) : R⟦X⟧) * φ) * φ ^ n := by
            simp only [ξ, pow_succ']; ring
        _ = ψ * φ ^ n := by rw [← hU, U.inv_mul, mul_one]
    rw [mul_assoc, mul_comm (coeff n _), ← mul_assoc, hcancel n, one_mul, hpow]
  have hsubst_unit : φ.subst T * (↑(U⁻¹) : R⟦X⟧).subst T = 1 := by
    rw [← coe_substAlgHom hT, ← map_mul, ← hU, U.mul_inv, map_one]
  have hξ_subst : ξ.subst T = ψ.subst T * (↑(U⁻¹) : R⟦X⟧).subst T := by
    rw [← coe_substAlgHom hT, map_mul]
  calc φ.subst T * lagrangeHermiteSeries φ ψ
    _ = φ.subst T * (ξ.subst T * d⁄dX T) := by
        rw [← hderiv_subst, derivative_subst hT, hG_deriv]
    _ = (φ.subst T * (↑(U⁻¹) : R⟦X⟧).subst T) * (ψ.subst T * d⁄dX T) := by
        rw [hξ_subst]; ring
    _ = ψ.subst T * d⁄dX T := by rw [hsubst_unit, one_mul]

private theorem map_subst_eq {S : Type*} [CommRing S] (f : R →+* S) {a : R⟦X⟧}
    (ha : HasSubst a) (g : R⟦X⟧) :
    PowerSeries.map f (g.subst a) = (PowerSeries.map f g).subst (PowerSeries.map f a) :=
  map_subst ha g

private theorem subst_lagrangeSeries_mul_lagrangeHermiteSeries_of_constantCoeff_eq_one
    (φ ψ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) (hφ1 : constantCoeff φ = 1) :
    φ.subst (lagrangeSeries φ hφ) * lagrangeHermiteSeries φ ψ =
      ψ.subst (lagrangeSeries φ hφ) * d⁄dX (lagrangeSeries φ hφ) := by
  let K := FractionRing (MvPolynomial (ℕ ⊕ ℕ) ℤ)
  have hKchar : CharZero K := ⟨fun m n hmn ↦ Nat.cast_injective
    (IsFractionRing.injective (MvPolynomial (ℕ ⊕ ℕ) ℤ) K
      (by simpa only [map_natCast] using hmn))⟩
  let Φ : (MvPolynomial (ℕ ⊕ ℕ) ℤ)⟦X⟧ :=
    PowerSeries.mk fun r ↦ if r = 0 then 1 else MvPolynomial.X (Sum.inl r)
  let Ψ : (MvPolynomial (ℕ ⊕ ℕ) ℤ)⟦X⟧ :=
    PowerSeries.mk fun r ↦ MvPolynomial.X (Sum.inr r)
  have hΦ : IsUnit (constantCoeff Φ) := (show constantCoeff Φ = 1 by simp [Φ]) ▸ isUnit_one
  let ι : MvPolynomial (ℕ ⊕ ℕ) ℤ →+* K := algebraMap (MvPolynomial (ℕ ⊕ ℕ) ℤ) K
  have hΦK : IsUnit (constantCoeff (Φ.map ι)) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    exact hΦ.map ι
  have hD : Φ.subst (lagrangeSeries Φ hΦ) * lagrangeHermiteSeries Φ Ψ =
      Ψ.subst (lagrangeSeries Φ hΦ) * d⁄dX (lagrangeSeries Φ hΦ) := by
    refine PowerSeries.ext fun n ↦ IsFractionRing.injective (MvPolynomial (ℕ ⊕ ℕ) ℤ) K ?_
    have hK := congrArg (coeff n)
      (subst_lagrangeSeries_mul_lagrangeHermiteSeries_rat (Φ.map ι) (Ψ.map ι) hΦK)
    have hL : ι (coeff n (Φ.subst (lagrangeSeries Φ hΦ) * lagrangeHermiteSeries Φ Ψ)) =
        coeff n ((Φ.map ι).subst (lagrangeSeries (Φ.map ι) hΦK) *
          lagrangeHermiteSeries (Φ.map ι) (Ψ.map ι)) := by
      rw [← coeff_map, map_mul, map_subst_eq ι (hasSubst_lagrangeSeries Φ hΦ),
        map_lagrangeSeries, map_lagrangeHermiteSeries]
    have hR : ι (coeff n (Ψ.subst (lagrangeSeries Φ hΦ) * d⁄dX (lagrangeSeries Φ hΦ))) =
        coeff n ((Ψ.map ι).subst (lagrangeSeries (Φ.map ι) hΦK) *
          d⁄dX (lagrangeSeries (Φ.map ι) hΦK)) := by
      rw [← coeff_map, map_mul, map_subst_eq ι (hasSubst_lagrangeSeries Φ hΦ),
        ← derivative_map, map_lagrangeSeries]
    exact hL.trans (hK.trans hR.symm)
  let evalHom : MvPolynomial (ℕ ⊕ ℕ) ℤ →+* R := MvPolynomial.eval₂Hom
    (Int.castRingHom R) (Sum.elim (fun r ↦ coeff r φ) (fun r ↦ coeff r ψ))
  have hΦ_map : Φ.map evalHom = φ := PowerSeries.ext fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · simp [Φ, coeff_zero_eq_constantCoeff, hφ1]
    · simp [Φ, hr, evalHom]
  have hΨ_map : Ψ.map evalHom = ψ := PowerSeries.ext fun r ↦ by simp [Ψ, evalHom]
  have hR := congrArg (PowerSeries.map evalHom) hD
  rwa [map_mul, map_mul, map_subst_eq evalHom (hasSubst_lagrangeSeries Φ hΦ),
    map_subst_eq evalHom (hasSubst_lagrangeSeries Φ hΦ), map_lagrangeHermiteSeries,
    ← derivative_map, map_lagrangeSeries, lagrangeSeries_congr' hΦ_map _ hφ,
    hΦ_map, hΨ_map] at hR

private theorem lagrangeHermiteSeries_smul_left (a : R) (φ ψ : R⟦X⟧) :
    lagrangeHermiteSeries (a • φ) ψ = rescale a (lagrangeHermiteSeries φ ψ) := by
  ext n; rw [coeff_lagrangeHermiteSeries, coeff_rescale, coeff_lagrangeHermiteSeries, smul_pow,
    mul_smul_comm, map_smul, smul_eq_mul]

/-- **Division-free Hermite–Lagrange inversion (derivative form).** Over *any* commutative ring
$R$, for every $\phi, \psi \in R\llbracket X \rrbracket$ with $\phi(0) \in R^\times$, the Lagrange
solution series $T = T_\phi$ satisfies
$\phi(T) \cdot \sum_{n=0}^\infty \bigl([X^n](\psi \phi^n)\bigr) X^n = \psi(T) \cdot T'$. -/
theorem subst_lagrangeSeries_mul_lagrangeHermiteSeries (φ ψ : R⟦X⟧)
    (hφ : IsUnit (constantCoeff φ)) :
    φ.subst (lagrangeSeries φ hφ) * lagrangeHermiteSeries φ ψ =
      ψ.subst (lagrangeSeries φ hφ) * d⁄dX (lagrangeSeries φ hφ) := by
  let u : Rˣ := hφ.unit
  let φ₁ : R⟦X⟧ := C (↑(u⁻¹) : R) * φ
  have hφ₁0 : constantCoeff φ₁ = 1 := by
    rw [map_mul, constantCoeff_C, ← IsUnit.unit_spec hφ, Units.inv_mul]
  have hφ₁ : IsUnit (constantCoeff φ₁) := hφ₁0 ▸ isUnit_one
  have hφ_eq : φ = (u : R) • φ₁ := by simp [φ₁, smul_eq_C_mul, ← mul_assoc, ← map_mul]
  let T₁ : R⟦X⟧ := lagrangeSeries φ₁ hφ₁
  have hT₁0 : constantCoeff T₁ = 0 := constantCoeff_lagrangeSeries φ₁ hφ₁
  have hresc_subst (f : R⟦X⟧) :
      rescale (u : R) (f.subst T₁) = f.subst (rescale (u : R) T₁) := by
    rw [rescale_eq_subst,
      subst_comp_subst_apply (.of_constantCoeff_zero' hT₁0) (HasSubst.smul_X' (u : R)),
      ← rescale_eq_subst]
  have hT₁_res0 : constantCoeff (rescale (u : R) T₁) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hT₁0]
  have hT₁_res : HasSubst (rescale (u : R) T₁) := .of_constantCoeff_zero' hT₁_res0
  have hT_eq : lagrangeSeries φ hφ = rescale (u : R) T₁ := by
    refine ((eq_lagrangeSeries_iff φ hφ).mpr ⟨hT₁_res0, ?_⟩).symm
    have h1 := congrArg (rescale (u : R)) (lagrangeSeries_eq_X_mul_subst φ₁ hφ₁)
    calc rescale (u : R) T₁ = rescale (u : R) X * rescale (u : R) (φ₁.subst T₁) := by
          simpa only [map_mul] using h1
      _ = (C (u : R) * X) * φ₁.subst (rescale (u : R) T₁) := by
          rw [hresc_subst]; simp [rescale_X]
      _ = X * ((u : R) • φ₁.subst (rescale (u : R) T₁)) := by rw [smul_eq_C_mul]; ring
      _ = X * φ.subst (rescale (u : R) T₁) := by rw [← subst_smul hT₁_res, ← hφ_eq]
  have hnorm :
      φ₁.subst (rescale (u : R) T₁) * rescale (u : R) (lagrangeHermiteSeries φ₁ ψ) =
      ψ.subst (rescale (u : R) T₁) * rescale (u : R) (d⁄dX T₁) := by
    have h := congrArg (rescale (u : R))
      (subst_lagrangeSeries_mul_lagrangeHermiteSeries_of_constantCoeff_eq_one φ₁ ψ hφ₁ hφ₁0)
    rwa [map_mul, map_mul, hresc_subst, hresc_subst] at h
  have hφ_subst :
      φ.subst (rescale (u : R) T₁) = C (u : R) * φ₁.subst (rescale (u : R) T₁) := by
    rw [hφ_eq, subst_smul hT₁_res, smul_eq_C_mul]
  calc φ.subst (lagrangeSeries φ hφ) * lagrangeHermiteSeries φ ψ
    _ = C (u : R) * (φ₁.subst (rescale (u : R) T₁) *
          rescale (u : R) (lagrangeHermiteSeries φ₁ ψ)) := by
        rw [hT_eq, hφ_subst, hφ_eq, lagrangeHermiteSeries_smul_left, mul_assoc]
    _ = C (u : R) * (ψ.subst (rescale (u : R) T₁) * rescale (u : R) (d⁄dX T₁)) := by
        rw [hnorm]
    _ = ψ.subst (rescale (u : R) T₁) * (C (u : R) * rescale (u : R) (d⁄dX T₁)) := by ring
    _ = ψ.subst (lagrangeSeries φ hφ) * d⁄dX (lagrangeSeries φ hφ) := by
        rw [← derivative_rescale, ← hT_eq]

/-- **Division-free Hermite–Lagrange inversion (Goulden–Jackson form).** Over *any* commutative
ring $R$, for every $\phi, \psi \in R\llbracket X \rrbracket$ with $\phi(0) \in R^\times$, the
Lagrange solution series $T = T_\phi$ satisfies
$(1 - X \cdot \phi'(T)) \cdot \sum_{n=0}^\infty \bigl([X^n](\psi \phi^n)\bigr) X^n = \psi(T)$. -/
theorem one_sub_X_mul_deriv_subst_mul_lagrangeHermiteSeries (φ ψ : R⟦X⟧)
    (hφ : IsUnit (constantCoeff φ)) :
    (1 - X * (d⁄dX φ).subst (lagrangeSeries φ hφ)) * lagrangeHermiteSeries φ ψ =
      ψ.subst (lagrangeSeries φ hφ) := by
  let T : R⟦X⟧ := lagrangeSeries φ hφ
  have hunit : IsUnit (φ.subst T) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero (constantCoeff_lagrangeSeries φ hφ)]
    simpa [Algebra.algebraMap_self] using hφ
  refine hunit.mul_left_cancel ?_
  calc φ.subst T * ((1 - X * (d⁄dX φ).subst T) * lagrangeHermiteSeries φ ψ)
    _ = (1 - X * (d⁄dX φ).subst T) * (φ.subst T * lagrangeHermiteSeries φ ψ) := by ring
    _ = (1 - X * (d⁄dX φ).subst T) * (ψ.subst T * d⁄dX T) := by
        rw [subst_lagrangeSeries_mul_lagrangeHermiteSeries φ ψ hφ]
    _ = ψ.subst T * ((1 - X * (d⁄dX φ).subst T) * d⁄dX T) := by ring
    _ = ψ.subst T * φ.subst T := by rw [one_sub_X_mul_deriv_subst_mul_deriv_lagrangeSeries φ hφ]
    _ = φ.subst T * ψ.subst T := mul_comm _ _

end LagrangeHermiteInversion

/-! ### Binomial expansions of `posSqrt (1 + C a * X)` and its reciprocal -/

section SqrtBinomial

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem descPochhammer_smeval_succ (r : K) (n : ℕ) :
    (descPochhammer ℤ (n + 1)).smeval r = (r - (n : K)) * (descPochhammer ℤ n).smeval r := by
  rw [descPochhammer_succ_right, mul_comm, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]

private theorem succ_mul_choose_eq (r : K) (n : ℕ) :
    ((n + 1 : ℕ) : K) * Ring.choose r (n + 1) = (r - (n : K)) * Ring.choose r n := by
  apply mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : K) ≠ 0)
  have h1 : (n.factorial : K) * (((n + 1 : ℕ) : K) * Ring.choose r (n + 1)) =
      ((n + 1).factorial : K) * Ring.choose r (n + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; ring
  rw [h1, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    descPochhammer_smeval_succ, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  ring

private theorem coeff_eq_choose_mul_pow_of_ode {F : K⟦X⟧} {a r : K} (h0 : constantCoeff F = 1)
    (hode : 2 * (1 + C a * X) * d⁄dX F = C (2 * r * a) * F) (n : ℕ) :
    coeff n F = Ring.choose r n * a ^ n := by
  induction n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, h0, Ring.choose_zero_right, pow_zero, mul_one]
  | succ n ih =>
    have hcoeff := congrArg (coeff n) hode
    have hlhs : coeff n (2 * (1 + C a * X) * d⁄dX F) =
        2 * (((n : K) + 1) * coeff (n + 1) F + a * (n : K) * coeff n F) := by
      have hre : 2 * (1 + C a * X) * d⁄dX F = 2 • (d⁄dX F + C a * (X * d⁄dX F)) := by
        rw [nsmul_eq_mul]; push_cast; ring
      rw [hre, map_nsmul, map_add, coeff_derivative, coeff_C_mul, nsmul_eq_mul, Nat.cast_ofNat]
      cases n with
      | zero => simp
      | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
    rw [hlhs, coeff_C_mul, ih] at hcoeff
    have hrec := succ_mul_choose_eq r n
    have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := K)) hn1)
    push_cast at hrec; rw [pow_succ]
    linear_combination hcoeff - 2 * a ^ (n + 1) * hrec

omit [CharZero K] in
private theorem derivative_one_add_C_mul_X (a : K) : d⁄dX (1 + C a * X : K⟦X⟧) = C a := by
  rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, derivative_C,
    derivative_X, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, add_zero]

/-- **Binomial expansion of `posSqrt (1 + C a * X)`.** Over any field $K$ of characteristic zero
and for every $a \in K$ and $n \in \mathbb{N}$, $[X^n]\sqrt{1 + a X} = \binom{1/2}{n} a^n$. -/
theorem coeff_posSqrt_one_add_C_mul_X (a : K) (n : ℕ) :
    coeff n (posSqrt (1 + C a * X : K⟦X⟧)) = Ring.choose (1 / 2 : K) n * a ^ n := by
  refine coeff_eq_choose_mul_pow_of_ode (constantCoeff_posSqrt _) ?_ n
  have hode := two_mul_self_mul_derivative_posSqrt (f := (1 + C a * X : K⟦X⟧)) (by simp)
  rw [derivative_one_add_C_mul_X, mul_comm (posSqrt _)] at hode
  simpa only [show 2 * (1 / 2 : K) * a = a by ring] using hode

/-- **Binomial expansion of `(posSqrt (1 + C a * X))⁻¹`.** Over any field $K$ of characteristic
zero and for every $a \in K$ and $n \in \mathbb{N}$,
$[X^n](1 + a X)^{-1/2} = \binom{-1/2}{n} a^n$. -/
theorem coeff_inv_posSqrt_one_add_C_mul_X (a : K) (n : ℕ) :
    coeff n (↑((isUnit_posSqrt (1 + C a * X : K⟦X⟧)).unit⁻¹) : K⟦X⟧) =
      Ring.choose (-1 / 2 : K) n * a ^ n := by
  let S : K⟦X⟧ := posSqrt (1 + C a * X)
  let U : K⟦X⟧ˣ := (isUnit_posSqrt (1 + C a * X : K⟦X⟧)).unit
  have hU : (U : K⟦X⟧) = S := IsUnit.unit_spec (isUnit_posSqrt (1 + C a * X : K⟦X⟧))
  have hinv_mul : (↑(U⁻¹) : K⟦X⟧) * S = 1 := by rw [← hU, U.inv_mul]
  have h0 : constantCoeff (↑(U⁻¹) : K⟦X⟧) = 1 := by
    have hc := congrArg constantCoeff hinv_mul
    rw [map_mul, constantCoeff_posSqrt, mul_one, map_one] at hc
    exact hc
  refine coeff_eq_choose_mul_pow_of_ode h0 ?_ n
  have hd1 : d⁄dX ((↑(U⁻¹) : K⟦X⟧) * S) = 0 := by
    rw [hinv_mul, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd1
  have hdS : 2 * S * d⁄dX S = C a := by
    have h := derivative_posSqrt (f := (1 + C a * X : K⟦X⟧)) (by simp)
    rwa [derivative_one_add_C_mul_X] at h
  have hS_sq : S ^ 2 = 1 + C a * X := posSqrt_sq (by simp)
  have hsub : S * d⁄dX (↑(U⁻¹) : K⟦X⟧) = -((↑(U⁻¹) : K⟦X⟧) * d⁄dX S) := by
    linear_combination hd1
  calc 2 * (1 + C a * X) * d⁄dX (↑(U⁻¹) : K⟦X⟧)
    _ = 2 * S * (S * d⁄dX (↑(U⁻¹) : K⟦X⟧)) := by rw [← hS_sq]; ring
    _ = -(↑(U⁻¹) : K⟦X⟧) * (2 * S * d⁄dX S) := by rw [hsub]; ring
    _ = C (2 * (-1 / 2 : K) * a) * (↑(U⁻¹) : K⟦X⟧) := by
        rw [hdS, show 2 * (-1 / 2 : K) * a = -a by ring, map_neg]; ring

/-- **Catalan–binomial bridge.** Over any field $K$ of characteristic zero and for every
$n \in \mathbb{N}$, $C_n = (-1)^n \cdot 2^{2n+1} \cdot \binom{1/2}{n + 1}$. -/
theorem catalan_eq_choose_half (n : ℕ) :
    (catalan n : K) = (-1 : K) ^ n * (2 : K) ^ (2 * n + 1) * Ring.choose (1 / 2 : K) (n + 1) := by
  have h2 := coeff_posSqrt_one_add_C_mul_X (K := K) 4 (n + 1)
  rw [show (1 + C (4 : K) * X : K⟦X⟧) = 1 + 4 * X by rw [map_ofNat],
    coeff_succ_posSqrt_one_add_four_mul_X (R := K) n] at h2
  have hpow4 : (4 : K) ^ (n + 1) = (2 : K) * (2 : K) ^ (2 * n + 1) := by
    rw [show (4 : K) = (2 : K) ^ 2 by norm_num, ← pow_mul, mul_comm (2 : K), ← pow_succ,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
  have hsign : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by rw [← mul_pow]; norm_num
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  calc (2 : K) * (catalan n : K)
    _ = ((-1 : K) ^ n * (-1 : K) ^ n) * ((2 : K) * (catalan n : K)) := by rw [hsign, one_mul]
    _ = (-1 : K) ^ n * (2 * (-1 : K) ^ n * (catalan n : K)) := by ring
    _ = (-1 : K) ^ n * (Ring.choose (1 / 2 : K) (n + 1) * (4 : K) ^ (n + 1)) := by rw [h2]
    _ = (2 : K) * ((-1 : K) ^ n * (2 : K) ^ (2 * n + 1) * Ring.choose (1 / 2 : K) (n + 1)) := by
        rw [hpow4]; ring

/-- **Central-binomial bridge.** Over any field $K$ of characteristic zero and for every
$n \in \mathbb{N}$, $\binom{-1/2}{n} = (-1)^n \cdot \frac{\binom{2n}{n}}{4^n}$. -/
theorem choose_neg_half_eq_centralBinom (n : ℕ) :
    Ring.choose (-1 / 2 : K) n = (-1 : K) ^ n * (n.centralBinom : K) / (4 : K) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ((n + 1 : ℕ) : K) * ((n + 1).centralBinom : K) =
        2 * (2 * (n : K) + 1) * (n.centralBinom : K) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hrec := succ_mul_choose_eq (-1 / 2 : K) n
    have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h4n : (4 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h4s : (4 : K) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
    apply mul_left_cancel₀ hn1; apply mul_right_cancel₀ h4s
    rw [hrec, ih, mul_assoc ((n + 1 : ℕ) : K), div_mul_cancel₀ _ h4s]
    have h4split : (-1 / 2 - (n : K)) * ((-1 : K) ^ n * (n.centralBinom : K) / (4 : K) ^ n) *
        (4 : K) ^ (n + 1) = (-1 / 2 - (n : K)) *
          ((-1 : K) ^ n * (n.centralBinom : K) / (4 : K) ^ n * (4 : K) ^ n) * 4 := by
      rw [pow_succ (4 : K)]; ring
    rw [h4split, div_mul_cancel₀ _ h4n, pow_succ (-1 : K)]
    push_cast at hstep ⊢; linear_combination (-1 : K) ^ n * hstep

end SqrtBinomial

end PowerSeries

/-! ### Real-analytic Hermite–Lagrange convergence bridge -/

namespace Real

private theorem taylorSeries_eq_of_hasFPowerSeriesAt_ofScalars {f : ℝ → ℝ} {f_ps : ℝ⟦X⟧}
    (hf : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n f_ps) 0) :
    TauCeti.taylorSeries f 0 = f_ps := by
  ext n; rw [hf.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

private theorem hasFPowerSeriesAt_taylorSeries {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ PowerSeries.coeff n (TauCeti.taylorSeries f 0)) 0 := by
  convert hf.hasFPowerSeriesAt using 2; ext n
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

private theorem taylorSeries_deriv_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    TauCeti.taylorSeries (deriv f) 0 = PowerSeries.derivative (TauCeti.taylorSeries f 0) := by
  ext n
  rw [hf.deriv.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_derivative, hf.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0),
    (by positivity : ((n : ℝ) + 1) ≠ 0)]

private theorem coeff_pow_eq_sum_composition {q : ℝ⟦X⟧}
    (hq0 : PowerSeries.constantCoeff q = 0) (d n : ℕ) :
    PowerSeries.coeff n (q ^ d) =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, ↓reduceIte]
      have hu : Finset.univ.filter (fun c : Composition 0 ↦ c.length = 0) =
          {⟨[], by simp, by simp⟩} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Composition.ext (List.eq_nil_of_length_eq_zero h),
          fun h ↦ by subst h; rfl⟩
      rw [hu, Finset.sum_singleton]; simp
    | succ n =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      refine (Finset.sum_eq_zero fun c hc ↦ ?_).symm
      have hs := c.blocks_sum
      rw [List.eq_nil_of_length_eq_zero (Finset.mem_filter.mp hc).2] at hs; simp at hs
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hterm : ∑ x ∈ Finset.antidiagonal n,
        PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun x ↦ 0 < x.2),
          PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_).symm
      have hx0 : x.2 = 0 := by
        simpa only [Finset.mem_filter, hx, true_and, not_lt, Nat.le_zero] using hnot
      rw [hx0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0, mul_zero]
    rw [hterm]; simp_rw [ih, Finset.sum_mul, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun s hs ↦
        { blocks := s.2.blocks ++ [s.1.2]
          blocks_pos := fun {i} hi ↦ by
            rcases List.mem_append.mp hi with h1 | h2
            · exact s.2.blocks_pos h1
            · rw [List.mem_singleton.mp h2]
              exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
          blocks_sum := by
            rw [List.sum_append, List.sum_singleton, s.2.blocks_sum]
            exact Finset.mem_antidiagonal.mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).1 })
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (s.2.blocks ++ [s.1.2]).length = d + 1
        rw [List.length_append, List.length_singleton]
        exact congrArg (· + 1) (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hb : s₁.2.blocks ++ [s₁.1.2] = s₂.2.blocks ++ [s₂.1.2] :=
          congrArg Composition.blocks heq
        have hb1 : s₁.2.blocks = s₂.2.blocks := List.append_inj_left' hb rfl
        have hs12 : s₁.1.2 = s₂.1.2 := List.singleton_inj.mp (List.append_inj_right' hb rfl)
        have hsum1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₁).1).1
        have hsum2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₂).1).1
        have hfst : s₁.1 = s₂.1 := Prod.ext (by omega) hs12
        cases s₁; cases s₂; dsimp only at hfst hb1; subst hfst
        exact congrArg _ (Composition.ext hb1)) ?_ ?_
    · intro c hc
      have hlen : c.length = d + 1 := (Finset.mem_filter.mp hc).2
      have hne : c.blocks ≠ [] := fun hnil ↦ by simp [Composition.length, hnil] at hlen
      let a := c.blocks.dropLast; let b := c.blocks.getLast hne
      have hblocks : c.blocks = a ++ [b] := (List.dropLast_append_getLast hne).symm
      have hasum : a.sum + b = n := by simpa [hblocks, List.sum_append] using c.blocks_sum
      refine ⟨⟨(a.sum, b),
          ⟨a, fun hi ↦ c.blocks_pos (hblocks ▸ List.mem_append_left _ hi), rfl⟩⟩, ?_,
        Composition.ext hblocks.symm⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hasum,
        c.blocks_pos (List.getLast_mem hne)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hl := congrArg List.length hblocks
      simp only [List.length_append, List.length_singleton] at hl
      change a.length = d; change c.blocks.length = d + 1 at hlen; omega
    · intro s _
      have h1 (m : List ℕ) : (∏ i : Fin m.length, PowerSeries.coeff (m.get i) q) =
          (m.map fun k ↦ PowerSeries.coeff k q).prod := by
        rw [← List.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have hprod : (∏ i : Fin (s.2.blocks ++ [s.1.2]).length,
            PowerSeries.coeff ((s.2.blocks ++ [s.1.2]).get i) q) =
          (∏ i : Fin s.2.blocks.length, PowerSeries.coeff (s.2.blocks.get i) q) *
            PowerSeries.coeff s.1.2 q := by
        rw [h1, h1, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      simpa [Composition.blocksFun, Composition.length] using hprod.symm

private theorem taylorSeries_comp_zero {g u : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hu : AnalyticAt ℝ u 0) (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (g ∘ u) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries u 0) := by
  let p := TauCeti.taylorSeries g 0; let q := TauCeti.taylorSeries u 0
  have hq := hasFPowerSeriesAt_taylorSeries hu
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hq.coeff_taylorSeries,
      FormalMultilinearSeries.coeff, hq.coeff_zero, hu0]
  have hp : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n p) (u 0) :=
    hu0.symm ▸ hasFPowerSeriesAt_taylorSeries hg
  have hcomp := hp.comp hq
  rw [FormalMultilinearSeries.ofScalars_comp_ofScalars] at hcomp
  ext n; rw [hcomp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  change ∑ c : Composition n, PowerSeries.coeff c.length p *
      ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q = PowerSeries.coeff n (p.subst q)
  rw [PowerSeries.coeff_subst_eq_sum_range p hq0 n,
    ← Finset.sum_fiberwise_of_maps_to (g := fun c : Composition n ↦ c.length)
      (t := Finset.range (n + 1))
      (fun c _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hcongr : ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
      PowerSeries.coeff c.length p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        PowerSeries.coeff d p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q :=
    Finset.sum_congr rfl fun c hc ↦ congrArg (fun k ↦ PowerSeries.coeff k p * _)
      (Finset.mem_filter.mp hc).2
  rw [hcongr, ← Finset.mul_sum, coeff_pow_eq_sum_composition hq0 d n, smul_eq_mul]

/-- **Real-analytic Hermite–Lagrange power-series expansion.** Suppose
$\phi, \psi : \mathbb{R} \to \mathbb{R}$ admit power series expansions at $0$ given by
$\phi_{\mathrm{ps}}, \psi_{\mathrm{ps}} \in \mathbb{R}\llbracket X \rrbracket$, and
$u : \mathbb{R} \to \mathbb{R}$ is real-analytic at $0$ with $u(0) = 0$, $\phi(0) \neq 0$, and
$u(w) = w \cdot \phi(u(w))$ near $0$. Then $w \mapsto \psi(u(w)) / (1 - w \cdot \phi'(u(w)))$
has power series at $0$ given by `PowerSeries.lagrangeHermiteSeries φ_ps ψ_ps`. -/
theorem hasFPowerSeriesAt_div_one_sub_mul_deriv_lagrangeHermite {φ ψ u : ℝ → ℝ}
    {φ_ps ψ_ps : ℝ⟦X⟧}
    (hφ : HasFPowerSeriesAt φ
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n φ_ps) 0)
    (hψ : HasFPowerSeriesAt ψ
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n ψ_ps) 0)
    (hu : AnalyticAt ℝ u 0) (hu0 : u 0 = 0) (hφ0 : φ 0 ≠ 0)
    (heq : ∀ᶠ w in 𝓝 0, u w = w * φ (u w)) :
    HasFPowerSeriesAt (fun w ↦ ψ (u w) / (1 - w * deriv φ (u w)))
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        PowerSeries.coeff n (PowerSeries.lagrangeHermiteSeries φ_ps ψ_ps)) 0 := by
  have hφ_an := hφ.analyticAt; have hψ_an := hψ.analyticAt
  have hφ_ts := taylorSeries_eq_of_hasFPowerSeriesAt_ofScalars hφ
  have hψ_ts := taylorSeries_eq_of_hasFPowerSeriesAt_ofScalars hψ
  have hφ_unit : IsUnit (PowerSeries.constantCoeff φ_ps) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hφ_ts, hφ.coeff_taylorSeries,
      FormalMultilinearSeries.coeff, hφ.coeff_zero]
    exact isUnit_iff_ne_zero.mpr hφ0
  have hX : TauCeti.taylorSeries (fun w : ℝ ↦ w) 0 = PowerSeries.X := by
    simpa only [sub_zero] using TauCeti.taylorSeries_sub_const (𝕜 := ℝ) (a := (0 : ℝ))
  let u_ps : ℝ⟦X⟧ := TauCeti.taylorSeries u 0
  have hu_ps0 : PowerSeries.constantCoeff u_ps = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hu.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, hu0]
  have hid : AnalyticAt ℝ (fun w : ℝ ↦ w) 0 := analyticAt_id
  have hu_eq_lag : u_ps = PowerSeries.lagrangeSeries φ_ps hφ_unit :=
    (PowerSeries.eq_lagrangeSeries_iff φ_ps hφ_unit).mpr ⟨hu_ps0, by
      calc u_ps = TauCeti.taylorSeries ((fun w : ℝ ↦ w) * (φ ∘ u)) 0 :=
            TauCeti.taylorSeries_congr heq
        _ = TauCeti.taylorSeries (fun w : ℝ ↦ w) 0 * TauCeti.taylorSeries (φ ∘ u) 0 :=
            TauCeti.taylorSeries_mul hid ((hu0.symm ▸ hφ_an).comp hu)
        _ = PowerSeries.X * φ_ps.subst u_ps := by
            rw [hX, taylorSeries_comp_zero hφ_an hu hu0, hφ_ts]⟩
  let num : ℝ → ℝ := fun w ↦ ψ (u w)
  let den : ℝ → ℝ := fun w ↦ 1 - w * deriv φ (u w)
  let f : ℝ → ℝ := fun w ↦ num w / den w
  have hnum_an : AnalyticAt ℝ num 0 := (hu0.symm ▸ hψ_an).comp hu
  have hdφu_an : AnalyticAt ℝ (deriv φ ∘ u) 0 := (hu0.symm ▸ hφ_an.deriv).comp hu
  have hden_an : AnalyticAt ℝ den 0 := analyticAt_const.sub (hid.mul hdφu_an)
  have hden0 : den 0 ≠ 0 := by simp [den]
  have hf_an : AnalyticAt ℝ f 0 := hnum_an.div hden_an hden0
  have hden_ts : TauCeti.taylorSeries den 0 =
      1 - PowerSeries.X * (PowerSeries.derivative φ_ps).subst u_ps := by
    let g1 : ℝ → ℝ := (fun w : ℝ ↦ w) * (deriv φ ∘ u)
    have hg1_an : AnalyticAt ℝ g1 0 := hid.mul hdφu_an
    rw [show den = (fun _ : ℝ ↦ (1 : ℝ)) + ((fun _ : ℝ ↦ (-1 : ℝ)) * g1) from
        funext fun w ↦ by simp [den, g1, sub_eq_add_neg],
      TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul hg1_an),
      TauCeti.taylorSeries_mul analyticAt_const hg1_an, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, map_one, map_neg, map_one, neg_one_mul,
      TauCeti.taylorSeries_mul hid hdφu_an, hX, taylorSeries_comp_zero hφ_an.deriv hu hu0,
      taylorSeries_deriv_zero hφ_an, hφ_ts, sub_eq_add_neg]
  have hden_mul_f : TauCeti.taylorSeries den 0 * TauCeti.taylorSeries f 0 = ψ_ps.subst u_ps := by
    rw [← TauCeti.taylorSeries_mul hden_an hf_an, TauCeti.taylorSeries_congr
      (by filter_upwards [hden_an.continuousAt.eventually_ne hden0] with w hw
          exact mul_div_cancel₀ (num w) hw : (den * f) =ᶠ[𝓝 0] num),
      show num = ψ ∘ u from rfl, taylorSeries_comp_zero hψ_an hu hu0, hψ_ts]
  have hden_unit : IsUnit (TauCeti.taylorSeries den 0) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hden_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact isUnit_iff_ne_zero.mpr hden0
  have hf_ts : TauCeti.taylorSeries f 0 = PowerSeries.lagrangeHermiteSeries φ_ps ψ_ps := by
    refine hden_unit.mul_left_cancel ?_
    rw [hden_mul_f, hden_ts, hu_eq_lag]
    exact (PowerSeries.one_sub_X_mul_deriv_subst_mul_lagrangeHermiteSeries
      φ_ps ψ_ps hφ_unit).symm
  have hseq : (fun n : ℕ ↦ iteratedDeriv n f 0 / (n.factorial : ℝ)) =
      fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.lagrangeHermiteSeries φ_ps ψ_ps) := by
    ext n; rw [← hf_ts, hf_an.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars]
  simpa only [hseq] using hf_an.hasFPowerSeriesAt

/-- **Real-analytic Hermite–Lagrange convergence.** Under the hypotheses of
`Real.hasFPowerSeriesAt_div_one_sub_mul_deriv_lagrangeHermite`, for all $w$ sufficiently close to
$0$ the Hermite–Lagrange series converges unconditionally:
$\sum_{n=0}^\infty \bigl([X^n](\psi_{\mathrm{ps}}\,\phi_{\mathrm{ps}}^n)\bigr) w^n =
\psi(u(w)) / (1 - w \cdot \phi'(u(w)))$. -/
theorem eventually_hasSum_lagrangeHermite {φ ψ u : ℝ → ℝ} {φ_ps ψ_ps : ℝ⟦X⟧}
    (hφ : HasFPowerSeriesAt φ
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n φ_ps) 0)
    (hψ : HasFPowerSeriesAt ψ
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n ψ_ps) 0)
    (hu : AnalyticAt ℝ u 0) (hu0 : u 0 = 0) (hφ0 : φ 0 ≠ 0)
    (heq : ∀ᶠ w in 𝓝 0, u w = w * φ (u w)) :
    ∀ᶠ w in 𝓝 0,
      HasSum (fun n : ℕ ↦
        PowerSeries.coeff n (PowerSeries.lagrangeHermiteSeries φ_ps ψ_ps) * w ^ n)
        (ψ (u w) / (1 - w * deriv φ (u w))) := by
  filter_upwards [(hasFPowerSeriesAt_div_one_sub_mul_deriv_lagrangeHermite
    hφ hψ hu hu0 hφ0 heq).eventually_hasSum] with w hw
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hw

end Real

/-! ### Special cases and examples -/

namespace PowerSeries

section Examples

/-- Special case of `PowerSeries.lagrangeHermiteSeries`: taking $\phi = 1 + X$ and $\psi = 1$
in $\mathbb{Z}\llbracket X \rrbracket$, the $n$-th coefficient is `1` for every $n$. -/
theorem coeff_lagrangeHermiteSeries_one_add_X_one_int (n : ℕ) :
    coeff n (lagrangeHermiteSeries (1 + X : ℤ⟦X⟧) 1) = 1 := by
  rw [coeff_lagrangeHermiteSeries, one_mul,
    ← show (((1 + Polynomial.X : Polynomial ℤ) ^ n : Polynomial ℤ) : ℤ⟦X⟧) =
        (1 + X : ℤ⟦X⟧) ^ n by simp,
    Polynomial.coeff_coe, add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow,
    Nat.choose_self, Nat.cast_one]

/-- Special case of `Real.eventually_hasSum_lagrangeHermite`: for $\phi(t) = 1 + t$,
$\psi(t) = 1$, and $u(w) = w / (1 - w)$, the Hermite–Lagrange series is the geometric series
$\sum_{n=0}^\infty w^n = (1 - w)^{-1}$ on a neighborhood of $0$. -/
theorem eventually_hasSum_lagrangeHermite_one_add_X_real :
    ∀ᶠ w : ℝ in 𝓝 0, HasSum (fun n : ℕ ↦ (1 : ℝ) * w ^ n) (1 / (1 - w)) := by
  let φ : ℝ → ℝ := fun t ↦ 1 + t; let u : ℝ → ℝ := fun w ↦ w / (1 - w)
  have h1 : HasFPowerSeriesAt (fun _ : ℝ ↦ (1 : ℝ))
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n (1 : ℝ⟦X⟧)) 0 := by
    have hc := hasFPowerSeriesAt_const (𝕜 := ℝ) (e := (0 : ℝ)) (c := (1 : ℝ))
    have hseq : constFormalMultilinearSeries ℝ ℝ (1 : ℝ) =
        FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n (1 : ℝ⟦X⟧) := by
      ext n; cases n <;> simp [FormalMultilinearSeries.ofScalars, coeff_one]
    rwa [hseq] at hc
  have hX : HasFPowerSeriesAt (fun t : ℝ ↦ t)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n (X : ℝ⟦X⟧)) 0 := by
    have hid := (ContinuousLinearMap.id ℝ ℝ).hasFPowerSeriesAt (x := (0 : ℝ))
    have hseq : (ContinuousLinearMap.id ℝ ℝ).fpowerSeries (0 : ℝ) =
        FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n (X : ℝ⟦X⟧) := by
      ext n; rcases n with _ | _ | n <;> simp [FormalMultilinearSeries.ofScalars, coeff_X]
    rwa [hseq] at hid
  have hφ : HasFPowerSeriesAt φ
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n (1 + X : ℝ⟦X⟧)) 0 := by
    have hadd := h1.add hX
    have hseq : (FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n (1 : ℝ⟦X⟧)) +
        (FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n (X : ℝ⟦X⟧)) =
        FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n (1 + X : ℝ⟦X⟧) := by
      rw [← FormalMultilinearSeries.ofScalars_add]
      exact congrArg (FormalMultilinearSeries.ofScalars ℝ)
        (funext fun n ↦ (map_add (coeff n) 1 X).symm)
    rwa [hseq] at hadd
  have hu : AnalyticAt ℝ u 0 :=
    analyticAt_id.div (analyticAt_const.sub analyticAt_id) (by norm_num)
  have heq : ∀ᶠ w : ℝ in 𝓝 0, u w = w * φ (u w) := by
    filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually_ne
      (by norm_num : (1 : ℝ) - 0 ≠ 0)] with w hw
    have hw' : 1 - w ≠ 0 := hw
    simp only [u, φ]; field_simp [hw']; ring
  filter_upwards [Real.eventually_hasSum_lagrangeHermite hφ h1 hu (by simp [u]) (by simp [φ])
    heq] with w hw
  have hcoeff (n : ℕ) : coeff n (lagrangeHermiteSeries (1 + X : ℝ⟦X⟧) 1) = 1 := by
    have hmap := congrArg (coeff n)
      (map_lagrangeHermiteSeries (Int.castRingHom ℝ) (1 + X : ℤ⟦X⟧) 1)
    simpa only [map_add, map_one, map_X, coeff_map,
      coeff_lagrangeHermiteSeries_one_add_X_one_int] using hmap.symm
  have hdφ : deriv φ (u w) = 1 := ((hasDerivAt_id (u w)).const_add (1 : ℝ)).deriv
  simpa only [hcoeff, hdφ, mul_one] using hw

/-- Non-unit constant-term example: when $\phi = X$ (so $\phi(0) = 0$ is not a unit and the
Lagrange parameter $X \phi(X)^{-1}$ does not exist), `lagrangeHermiteSeries X 1` still satisfies
`(1 - X) * lagrangeHermiteSeries X 1 = 1`. -/
theorem lagrangeHermiteSeries_X_one_and_not_isUnit_int :
    (1 - X : ℤ⟦X⟧) * lagrangeHermiteSeries (X : ℤ⟦X⟧) 1 = 1 ∧
      ¬ IsUnit (constantCoeff (X : ℤ⟦X⟧)) := by
  refine ⟨?_, by simp⟩
  ext n; cases n with
  | zero => simp
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_lagrangeHermiteSeries, one_mul, coeff_X_pow,
      ite_eq_left rfl, coeff_succ_X_mul, coeff_lagrangeHermiteSeries, one_mul, coeff_X_pow,
      ite_eq_left rfl, sub_self, coeff_one, ite_eq_right (Nat.succ_ne_zero n)]

end Examples

end PowerSeries
