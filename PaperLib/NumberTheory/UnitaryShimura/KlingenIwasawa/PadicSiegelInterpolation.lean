module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.PowerSeries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Basic

/-!
# Iwasawa-Adic Interpolation of Local Non-Archimedean Siegel Polynomials

For an auxiliary prime $\ell \neq p$, the classical non-archimedean local Siegel--Hermitian factor
$f_\ell(B, \ell^{-k}) \in \mathbb{Z}[\ell^{-k}]$ (in both split and inert cases) depends on the
classical arithmetic weight $k \in \mathbb{N}$ exclusively through powers of
$\ell^{-k} = \omega(\ell)^{-k} \langle \ell \rangle^{-k}$, where the principal-unit projection
satisfies $\langle \ell \rangle = (1 + p)^{e_\ell} \in 1 + p\mathbb{Z}_p$. Following Skinner and
Urban (2014, Sections 11.1--11.3), substituting the formal diamond monomial
$\mathcal{D}(\zeta, e, w) = C(\zeta^w)(1 + X)^e \in \mathbb{Z}_p[\![ X ]\!]$ into an integer Siegel
polynomial $P(T) \in \mathbb{Z}[T]$ produces an integral $\Lambda$-adic formal power series
$\mathcal{F}_{\zeta, e, w}(P) \in \mathbb{Z}_p[\![ X ]\!]$ whose topological evaluations at
$p$-divisible points $c \in p\mathbb{Z}_p$ interpolate all classical weight specializations.

## Main declarations

* `UnitaryShimura.PadicSiegelInterpolation.DiamondPrimeFactor`,
  `UnitaryShimura.PadicSiegelInterpolation.principalDiamondFactor`,
  `UnitaryShimura.PadicSiegelInterpolation.signedInertDiamondFactor`,
  `UnitaryShimura.PadicSiegelInterpolation.unitTameDiamondFactor`,
  `UnitaryShimura.PadicSiegelInterpolation.mulDiamondFactor`,
  `UnitaryShimura.PadicSiegelInterpolation.powDiamondFactor`: diamond prime factor pairs
  $(\zeta, e) \in \mathbb{Z}_p^\times \times \mathbb{N}$, concrete unconditional ground families,
  and multiplicative/power operations.
* `UnitaryShimura.PadicSiegelInterpolation.diamondMonomial`,
  `UnitaryShimura.PadicSiegelInterpolation.isUnit_diamondMonomial`,
  `UnitaryShimura.PadicSiegelInterpolation.coeff_diamondMonomial`,
  `UnitaryShimura.PadicSiegelInterpolation.diamondPoly`,
  `UnitaryShimura.PadicSiegelInterpolation.coe_diamondPoly`,
  `UnitaryShimura.PadicSiegelInterpolation.degree_diamondPoly_le`: the formal diamond monomial
  $C(\zeta^w)(1 + X)^e \in \mathbb{Z}_p[\![ X ]\!]$, its invertibility in the Iwasawa algebra, its
  binomial coefficient formula, and its polynomial lift of degree at most $e$.
* `UnitaryShimura.PadicSiegelInterpolation.interpolateSiegelPoly`,
  `UnitaryShimura.PadicSiegelInterpolation.interpolateSiegelPolyHom`,
  `UnitaryShimura.PadicSiegelInterpolation.interpolateSiegelPoly_one`,
  `UnitaryShimura.PadicSiegelInterpolation.interpolateSiegelPoly_mul`,
  `UnitaryShimura.PadicSiegelInterpolation.interpolateSiegelPoly_injective_of_logExp_ne_zero`,
  `UnitaryShimura.PadicSiegelInterpolation.coeff_one_interpolateSiegelPoly`,
  `UnitaryShimura.PadicSiegelInterpolation.X_sq_dvd_interpolateSiegelPoly_sub_linear`:
  $\Lambda$-adic interpolation $P \mapsto P(\mathcal{D}(\zeta, e, w))$, ring-homomorphism
  functoriality, ring injectivity for nonzero logarithmic slope, the Iwasawa linear-slope
  derivative formula, and first-order Taylor expansion modulo $X^2$.
* `UnitaryShimura.PadicSiegelInterpolation.evalPadic_interpolateSiegelPoly`,
  `UnitaryShimura.PadicSiegelInterpolation.evalPadic_interpolateSiegelPoly_weight`,
  `UnitaryShimura.PadicSiegelInterpolation.evalPadic_interpolateSiegelPoly_twisted_weight`,
  `UnitaryShimura.PadicSiegelInterpolation.kummer_congruence_interpolateSiegelPoly`,
  `UnitaryShimura.PadicSiegelInterpolation.eq_of_evalPadic_interpolateSiegelPoly_eq_on_seq`:
  exact topological specialization on $p\mathbb{Z}_p$, untwisted and pro-$p$ character-twisted
  weight-$k$ evaluations, higher $p^{m + 1}$ Kummer congruences, and Zariski uniqueness.
* `UnitaryShimura.PadicSiegelInterpolation.constantCoeff_interpolateSiegelPoly`,
  `UnitaryShimura.PadicSiegelInterpolation.isUnit_interpolateSiegelPoly_iff`,
  `UnitaryShimura.PadicSiegelInterpolation.isUnit_interpolateSiegelPoly_one`,
  `UnitaryShimura.PadicSiegelInterpolation.exists_nonUnit_tamagawa_siegelPoly`,
  `UnitaryShimura.PadicSiegelInterpolation.interpolateSiegelPoly_geom_signedInert_zero`:
  constant-term formula, the $\Lambda$-invertibility criterion in $\mathbb{Z}_p[\![ X ]\!]$,
  unimodular unit stability, the Tamagawa non-unit congruence obstruction for
  $P(T) = 1 + (p - 1)T$, and inert odd-degree central vanishing.

## References

* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Inventiones
  Mathematicae 195 (2014), 1--277, Sections 11.1--11.3.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, American Mathematical Society, 1997.
-/

@[expose] public section

noncomputable section

namespace UnitaryShimura.PadicSiegelInterpolation

/-! ### 1. Diamond prime factors, concrete ground families, and monoid operations -/

/-- A diamond prime factor at a prime `p` consists of a tame root or character value
`tameRoot : ℤ_[p]ˣ` together with a logarithmic diamond exponent `logExp : ℕ` modeling
`⟨ℓ⟩ = (1 + p) ^ logExp` in the principal unit group `1 + p ℤ_[p]`. -/
structure DiamondPrimeFactor (p : ℕ) [Fact p.Prime] where
  /-- Tame character or root-of-unity factor `ζ ∈ ℤ_[p]ˣ`. -/
  tameRoot : ℤ_[p]ˣ
  /-- Logarithmic `p`-adic diamond exponent `e ∈ ℕ`. -/
  logExp : ℕ

section Factors

variable {p : ℕ} [Fact p.Prime]

private lemma diamondPrimeFactor_ext_iff {D₁ D₂ : DiamondPrimeFactor p} :
    D₁ = D₂ ↔ D₁.tameRoot = D₂.tameRoot ∧ D₁.logExp = D₂.logExp := by
  cases D₁
  cases D₂
  simp

/-- Componentwise extensionality for `DiamondPrimeFactor`. -/
theorem DiamondPrimeFactor.ext {D₁ D₂ : DiamondPrimeFactor p}
    (htame : D₁.tameRoot = D₂.tameRoot) (hlog : D₁.logExp = D₂.logExp) :
    D₁ = D₂ := by
  exact diamondPrimeFactor_ext_iff.mpr ⟨htame, hlog⟩

end Factors

/-- Concrete ground producer: the trivial-character principal diamond factor `(1, e)` at prime `p`
with logarithmic exponent `e`. -/
def principalDiamondFactor (p : ℕ) [Fact p.Prime] (e : ℕ) : DiamondPrimeFactor p where
  tameRoot := 1
  logExp := e

section Factors

variable {p : ℕ} [Fact p.Prime]

/-- Tame root of `principalDiamondFactor p e`. -/
@[scoped simp]
theorem tameRoot_principalDiamondFactor (e : ℕ) :
    (principalDiamondFactor p e).tameRoot = 1 :=
  rfl

/-- Logarithmic exponent of `principalDiamondFactor p e`. -/
@[scoped simp]
theorem logExp_principalDiamondFactor (e : ℕ) :
    (principalDiamondFactor p e).logExp = e :=
  rfl

end Factors

/-- Concrete ground producer: the signed inert diamond factor `(-1, e)` at prime `p` carrying the
quadratic inert sign `-1 ∈ ℤ_[p]ˣ` and logarithmic exponent `e`. -/
def signedInertDiamondFactor (p : ℕ) [Fact p.Prime] (e : ℕ) : DiamondPrimeFactor p where
  tameRoot := -1
  logExp := e

section Factors

variable {p : ℕ} [Fact p.Prime]

/-- Tame root of `signedInertDiamondFactor p e`. -/
@[scoped simp]
theorem tameRoot_signedInertDiamondFactor (e : ℕ) :
    (signedInertDiamondFactor p e).tameRoot = -1 :=
  rfl

/-- Logarithmic exponent of `signedInertDiamondFactor p e`. -/
@[scoped simp]
theorem logExp_signedInertDiamondFactor (e : ℕ) :
    (signedInertDiamondFactor p e).logExp = e :=
  rfl

/-- For every prime `p` (including `p = 2`, since `ℤ_[2]` has characteristic zero) and every
exponent `e`, `signedInertDiamondFactor p e` is distinct from `principalDiamondFactor p e`. -/
theorem signedInertDiamondFactor_ne_principalDiamondFactor (e : ℕ) :
    signedInertDiamondFactor p e ≠ principalDiamondFactor p e := by
  intro h
  have htame : (signedInertDiamondFactor p e).tameRoot =
      (principalDiamondFactor p e).tameRoot :=
    congrArg DiamondPrimeFactor.tameRoot h
  rw [tameRoot_signedInertDiamondFactor, tameRoot_principalDiamondFactor] at htame
  exact absurd (congrArg Units.val htame) (by norm_num)

end Factors

/-- Concrete ground producer: the general tame-unit diamond factor `(u, 1)` with arbitrary unit
root `u ∈ ℤ_[p]ˣ` and unit logarithmic slope `1`. -/
def unitTameDiamondFactor (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) : DiamondPrimeFactor p where
  tameRoot := u
  logExp := 1

section Factors

variable {p : ℕ} [Fact p.Prime]

private lemma tameRoot_unitTameDiamondFactor (u : ℤ_[p]ˣ) :
    (unitTameDiamondFactor p u).tameRoot = u :=
  rfl

private lemma logExp_unitTameDiamondFactor (u : ℤ_[p]ˣ) :
    (unitTameDiamondFactor p u).logExp = 1 :=
  rfl

/-- Multiplicative composition of diamond prime factors, multiplying tame roots in `ℤ_[p]ˣ` and
adding logarithmic diamond exponents in `ℕ`. -/
def mulDiamondFactor (D₁ D₂ : DiamondPrimeFactor p) : DiamondPrimeFactor p where
  tameRoot := D₁.tameRoot * D₂.tameRoot
  logExp := D₁.logExp + D₂.logExp

private lemma tameRoot_mulDiamondFactor (D₁ D₂ : DiamondPrimeFactor p) :
    (mulDiamondFactor D₁ D₂).tameRoot = D₁.tameRoot * D₂.tameRoot :=
  rfl

private lemma logExp_mulDiamondFactor (D₁ D₂ : DiamondPrimeFactor p) :
    (mulDiamondFactor D₁ D₂).logExp = D₁.logExp + D₂.logExp :=
  rfl

private lemma mulDiamondFactor_comm (D₁ D₂ : DiamondPrimeFactor p) :
    mulDiamondFactor D₁ D₂ = mulDiamondFactor D₂ D₁ := by
  apply DiamondPrimeFactor.ext
  · exact mul_comm D₁.tameRoot D₂.tameRoot
  · exact add_comm D₁.logExp D₂.logExp

/-- Tensor/power operation on a diamond prime factor, raising `tameRoot` to the `m`-th power and
scaling `logExp` by `m`. -/
def powDiamondFactor (D : DiamondPrimeFactor p) (m : ℕ) : DiamondPrimeFactor p where
  tameRoot := D.tameRoot ^ m
  logExp := m * D.logExp

private lemma tameRoot_powDiamondFactor (D : DiamondPrimeFactor p) (m : ℕ) :
    (powDiamondFactor D m).tameRoot = D.tameRoot ^ m :=
  rfl

private lemma logExp_powDiamondFactor (D : DiamondPrimeFactor p) (m : ℕ) :
    (powDiamondFactor D m).logExp = m * D.logExp :=
  rfl

private lemma powDiamondFactor_zero (D : DiamondPrimeFactor p) :
    powDiamondFactor D 0 = principalDiamondFactor p 0 := by
  apply DiamondPrimeFactor.ext
  · simp [tameRoot_powDiamondFactor, tameRoot_principalDiamondFactor]
  · simp [logExp_powDiamondFactor, logExp_principalDiamondFactor]

private lemma powDiamondFactor_succ (D : DiamondPrimeFactor p) (m : ℕ) :
    powDiamondFactor D (m + 1) = mulDiamondFactor (powDiamondFactor D m) D := by
  apply DiamondPrimeFactor.ext
  · simp [tameRoot_powDiamondFactor, tameRoot_mulDiamondFactor, pow_succ]
  · simp [logExp_powDiamondFactor, logExp_mulDiamondFactor, Nat.succ_mul]

end Factors

/-! ### 2. Formal diamond monomials, binomial coefficients, and polynomial lifts -/

section Monomial

variable {p : ℕ} [Fact p.Prime]

/-- The formal Iwasawa diamond monomial
`𝒟(D, w) = C((D.tameRoot : ℤ_[p]) ^ w) * (1 + X) ^ D.logExp` in `PowerSeries ℤ_[p]`. -/
def diamondMonomial (D : DiamondPrimeFactor p) (w : ℕ) : PowerSeries ℤ_[p] :=
  PowerSeries.C (((D.tameRoot : ℤ_[p]) ^ w)) * (1 + PowerSeries.X) ^ D.logExp

private lemma diamondMonomial_def (D : DiamondPrimeFactor p) (w : ℕ) :
    diamondMonomial D w =
      PowerSeries.C (((D.tameRoot : ℤ_[p]) ^ w)) * (1 + PowerSeries.X) ^ D.logExp :=
  rfl

/-- On `principalDiamondFactor p e`, the formal diamond monomial simplifies to `(1 + X) ^ e` for
every tame branch `w`. -/
theorem diamondMonomial_principalDiamondFactor (e w : ℕ) :
    diamondMonomial (principalDiamondFactor p e) w =
      (1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ e := by
  rw [diamondMonomial_def, tameRoot_principalDiamondFactor, logExp_principalDiamondFactor]
  rw [Units.val_one, one_pow, map_one, one_mul]

private lemma diamondMonomial_signedInertDiamondFactor (e w : ℕ) :
    diamondMonomial (signedInertDiamondFactor p e) w =
      PowerSeries.C ((-1 : ℤ_[p]) ^ w) * (1 + PowerSeries.X) ^ e := by
  rw [diamondMonomial_def, tameRoot_signedInertDiamondFactor, logExp_signedInertDiamondFactor]
  rw [Units.val_neg, Units.val_one]

private lemma diamondMonomial_of_logExp_eq_zero {D : DiamondPrimeFactor p} (h : D.logExp = 0)
    (w : ℕ) :
    diamondMonomial D w = PowerSeries.C (((D.tameRoot : ℤ_[p]) ^ w)) := by
  rw [diamondMonomial_def, h, pow_zero, mul_one]

/-- Multiplicativity of `diamondMonomial` with respect to `mulDiamondFactor`. -/
theorem diamondMonomial_mulDiamondFactor (D₁ D₂ : DiamondPrimeFactor p) (w : ℕ) :
    diamondMonomial (mulDiamondFactor D₁ D₂) w =
      diamondMonomial D₁ w * diamondMonomial D₂ w := by
  rw [diamondMonomial_def, diamondMonomial_def, diamondMonomial_def]
  rw [tameRoot_mulDiamondFactor, logExp_mulDiamondFactor, Units.val_mul, mul_pow, map_mul, pow_add]
  ring

/-- Power compatibility of `diamondMonomial` with respect to `powDiamondFactor`. -/
theorem diamondMonomial_powDiamondFactor (D : DiamondPrimeFactor p) (m w : ℕ) :
    diamondMonomial (powDiamondFactor D m) w = diamondMonomial D w ^ m := by
  induction m with
  | zero =>
    rw [powDiamondFactor_zero, pow_zero, diamondMonomial_principalDiamondFactor, pow_zero]
  | succ m ih =>
    rw [powDiamondFactor_succ, diamondMonomial_mulDiamondFactor, ih, pow_succ]

/-- Constant coefficient of `diamondMonomial D w`, equal to `(D.tameRoot : ℤ_[p]) ^ w`. -/
@[scoped simp]
theorem constantCoeff_diamondMonomial (D : DiamondPrimeFactor p) (w : ℕ) :
    PowerSeries.constantCoeff (diamondMonomial D w) = (D.tameRoot : ℤ_[p]) ^ w := by
  rw [diamondMonomial_def, map_mul, PowerSeries.constantCoeff_C, map_pow, map_add]
  rw [PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, add_zero, one_pow, mul_one]

/-- Every formal diamond monomial `diamondMonomial D w` is an invertible unit in the Iwasawa
power-series algebra `PowerSeries ℤ_[p]`. -/
theorem isUnit_diamondMonomial (D : DiamondPrimeFactor p) (w : ℕ) :
    IsUnit (diamondMonomial D w) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_diamondMonomial]
  rw [← Units.val_pow_eq_pow_val]
  exact (D.tameRoot ^ w).isUnit

private lemma coeff_zero_mul_X (φ : PowerSeries ℤ_[p]) :
    PowerSeries.coeff 0 (φ * PowerSeries.X) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, mul_zero]

private lemma coeff_one_add_X_pow (e n : ℕ) :
    PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries ℤ_[p]) ^ e) =
      (e.choose n : ℤ_[p]) := by
  induction e generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    cases n with
    | zero =>
      simp
    | succ n =>
      simp
  | succ e ih =>
    rw [pow_succ, mul_add, mul_one]
    cases n with
    | zero =>
      rw [map_add, ih 0, coeff_zero_mul_X, add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ n =>
      rw [map_add, ih (n + 1), PowerSeries.coeff_succ_mul_X, ih n]
      rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- Explicit binomial coefficient formula for `diamondMonomial D w`: the degree-`n` coefficient
is `((D.tameRoot : ℤ_[p]) ^ w) * (D.logExp.choose n : ℤ_[p])`. -/
theorem coeff_diamondMonomial (D : DiamondPrimeFactor p) (w n : ℕ) :
    PowerSeries.coeff n (diamondMonomial D w) =
      ((D.tameRoot : ℤ_[p]) ^ w) * (D.logExp.choose n : ℤ_[p]) := by
  rw [diamondMonomial_def, PowerSeries.coeff_C_mul, coeff_one_add_X_pow]

private lemma coeff_diamondMonomial_eq_zero_of_lt (D : DiamondPrimeFactor p) (w : ℕ) {n : ℕ}
    (hn : D.logExp < n) :
    PowerSeries.coeff n (diamondMonomial D w) = 0 := by
  rw [coeff_diamondMonomial, Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, mul_zero]

/-- Canonical polynomial lift `C((D.tameRoot : ℤ_[p]) ^ w) * (1 + X) ^ D.logExp` in
`Polynomial ℤ_[p]` whose image in `PowerSeries ℤ_[p]` is `diamondMonomial D w`. -/
def diamondPoly (D : DiamondPrimeFactor p) (w : ℕ) : Polynomial ℤ_[p] :=
  Polynomial.C (((D.tameRoot : ℤ_[p]) ^ w)) * (1 + Polynomial.X) ^ D.logExp

private lemma diamondPoly_def (D : DiamondPrimeFactor p) (w : ℕ) :
    diamondPoly D w =
      Polynomial.C (((D.tameRoot : ℤ_[p]) ^ w)) * (1 + Polynomial.X) ^ D.logExp :=
  rfl

/-- Coercing `diamondPoly D w` from `Polynomial ℤ_[p]` into `PowerSeries ℤ_[p]` recovers
`diamondMonomial D w`, exhibiting `diamondMonomial D w` as a polynomial image. -/
theorem coe_diamondPoly (D : DiamondPrimeFactor p) (w : ℕ) :
    ((diamondPoly D w : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) = diamondMonomial D w := by
  rw [diamondPoly_def, diamondMonomial_def]
  rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add]
  rw [Polynomial.coe_one, Polynomial.coe_X]

private lemma degree_diamondPoly_eq (D : DiamondPrimeFactor p) (w : ℕ) :
    (diamondPoly D w).degree = (D.logExp : WithBot ℕ) := by
  have hu : ((D.tameRoot : ℤ_[p]) ^ w) ≠ 0 := by
    rw [← Units.val_pow_eq_pow_val]
    exact Units.ne_zero (D.tameRoot ^ w)
  rw [diamondPoly_def, Polynomial.degree_C_mul hu, add_comm (1 : Polynomial ℤ_[p]) Polynomial.X]
  rw [← Polynomial.C_1, Polynomial.degree_pow, Polynomial.degree_X_add_C, nsmul_one]

/-- Degree bound for the polynomial lift `diamondPoly D w`: its degree is at most `D.logExp`. -/
theorem degree_diamondPoly_le (D : DiamondPrimeFactor p) (w : ℕ) :
    (diamondPoly D w).degree ≤ (D.logExp : WithBot ℕ) := by
  exact le_of_eq (degree_diamondPoly_eq D w)

end Monomial

/-! ### 3. Lambda-adic interpolation of integer Siegel polynomials and ring functoriality -/

section Interpolation

variable {p : ℕ} [Fact p.Prime]

/-- The `Λ`-adic interpolation `ℱ_{D, w}(P) = P(𝒟(D, w)) ∈ ℤ_[p]⟦X⟧` of an integer local Siegel
polynomial `P ∈ ℤ[T]` at the diamond prime factor `D` and tame branch `w`. -/
def interpolateSiegelPoly (D : DiamondPrimeFactor p) (w : ℕ) (P : Polynomial ℤ) :
    PowerSeries ℤ_[p] :=
  Polynomial.aeval (diamondMonomial D w) P

private lemma interpolateSiegelPoly_def (D : DiamondPrimeFactor p) (w : ℕ) (P : Polynomial ℤ) :
    interpolateSiegelPoly D w P = Polynomial.aeval (diamondMonomial D w) P :=
  rfl

/-- Bundled ring homomorphism `ℤ[T] →+* ℤ_[p]⟦X⟧` sending `P ↦ interpolateSiegelPoly D w P`. -/
def interpolateSiegelPolyHom (D : DiamondPrimeFactor p) (w : ℕ) :
    Polynomial ℤ →+* PowerSeries ℤ_[p] :=
  (Polynomial.aeval (diamondMonomial D w)).toRingHom

private lemma interpolateSiegelPolyHom_apply (D : DiamondPrimeFactor p) (w : ℕ) (P : Polynomial ℤ) :
    interpolateSiegelPolyHom D w P = interpolateSiegelPoly D w P :=
  rfl

/-- `interpolateSiegelPoly D w` sends `0` to `0`. -/
@[scoped simp]
theorem interpolateSiegelPoly_zero (D : DiamondPrimeFactor p) (w : ℕ) :
    interpolateSiegelPoly D w 0 = 0 := by
  exact map_zero (Polynomial.aeval (diamondMonomial D w))

/-- `interpolateSiegelPoly D w` sends `1` to `1`. -/
@[scoped simp]
theorem interpolateSiegelPoly_one (D : DiamondPrimeFactor p) (w : ℕ) :
    interpolateSiegelPoly D w 1 = 1 := by
  exact map_one (Polynomial.aeval (diamondMonomial D w))

/-- `interpolateSiegelPoly D w` preserves addition. -/
theorem interpolateSiegelPoly_add (D : DiamondPrimeFactor p) (w : ℕ) (P Q : Polynomial ℤ) :
    interpolateSiegelPoly D w (P + Q) =
      interpolateSiegelPoly D w P + interpolateSiegelPoly D w Q := by
  exact map_add (Polynomial.aeval (diamondMonomial D w)) P Q

/-- `interpolateSiegelPoly D w` preserves subtraction. -/
theorem interpolateSiegelPoly_sub (D : DiamondPrimeFactor p) (w : ℕ) (P Q : Polynomial ℤ) :
    interpolateSiegelPoly D w (P - Q) =
      interpolateSiegelPoly D w P - interpolateSiegelPoly D w Q := by
  exact map_sub (Polynomial.aeval (diamondMonomial D w)) P Q

/-- `interpolateSiegelPoly D w` preserves multiplication. -/
theorem interpolateSiegelPoly_mul (D : DiamondPrimeFactor p) (w : ℕ) (P Q : Polynomial ℤ) :
    interpolateSiegelPoly D w (P * Q) =
      interpolateSiegelPoly D w P * interpolateSiegelPoly D w Q := by
  exact map_mul (Polynomial.aeval (diamondMonomial D w)) P Q

/-- `interpolateSiegelPoly D w` commutes with natural-number powers. -/
theorem interpolateSiegelPoly_pow (D : DiamondPrimeFactor p) (w : ℕ) (P : Polynomial ℤ) (n : ℕ) :
    interpolateSiegelPoly D w (P ^ n) = interpolateSiegelPoly D w P ^ n := by
  exact map_pow (Polynomial.aeval (diamondMonomial D w)) P n

/-- `interpolateSiegelPoly D w` commutes with finite products over any `Finset`. -/
theorem interpolateSiegelPoly_prod {ι : Type*} (D : DiamondPrimeFactor p) (w : ℕ)
    (s : Finset ι) (f : ι → Polynomial ℤ) :
    interpolateSiegelPoly D w (∏ i ∈ s, f i) =
      ∏ i ∈ s, interpolateSiegelPoly D w (f i) := by
  exact map_prod (Polynomial.aeval (diamondMonomial D w)) f s

/-- `interpolateSiegelPoly D w` maps the indeterminate `Polynomial.X` to `diamondMonomial D w`. -/
@[scoped simp]
theorem interpolateSiegelPoly_X (D : DiamondPrimeFactor p) (w : ℕ) :
    interpolateSiegelPoly D w Polynomial.X = diamondMonomial D w := by
  exact Polynomial.aeval_X (diamondMonomial D w)

private lemma algebraMap_int_apply {R : Type*} [Ring R] [Algebra ℤ R] (a : ℤ) :
    algebraMap ℤ R a = (a : R) := by
  simpa only [Int.cast_id] using map_intCast (algebraMap ℤ R) a

/-- `interpolateSiegelPoly D w` maps an integer constant polynomial `Polynomial.C a` to the
constant power series `PowerSeries.C (a : ℤ_[p])`. -/
@[scoped simp]
theorem interpolateSiegelPoly_C (D : DiamondPrimeFactor p) (w : ℕ) (a : ℤ) :
    interpolateSiegelPoly D w (Polynomial.C a) = PowerSeries.C (a : ℤ_[p]) := by
  rw [interpolateSiegelPoly_def, Polynomial.aeval_C, algebraMap_int_apply]
  exact (map_intCast (PowerSeries.C (R := ℤ_[p])) a).symm

private lemma map_ringHom_aeval_int {R S F : Type*} [Ring R] [Algebra ℤ R] [Ring S] [Algebra ℤ S]
    [FunLike F R S] [RingHomClass F R S] (φ : F) (r : R) (P : Polynomial ℤ) :
    φ (Polynomial.aeval r P) = Polynomial.aeval (φ r) P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, map_add, ihP, ihQ, map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C]
    rw [Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_C]
    rw [Polynomial.aeval_X, algebraMap_int_apply, algebraMap_int_apply, map_intCast]

private lemma coe_aeval_diamondPoly (D : DiamondPrimeFactor p) (w : ℕ) (P : Polynomial ℤ) :
    ((Polynomial.aeval (diamondPoly D w) P : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) =
      interpolateSiegelPoly D w P := by
  have hhom :=
    map_ringHom_aeval_int (Polynomial.coeToPowerSeries.ringHom (R := ℤ_[p])) (diamondPoly D w) P
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, coe_diamondPoly] at hhom
  exact hhom

private lemma interpolateSiegelPoly_comp (D : DiamondPrimeFactor p) (w : ℕ) (P Q : Polynomial ℤ) :
    interpolateSiegelPoly D w (P.comp Q) =
      Polynomial.aeval (interpolateSiegelPoly D w Q) P := by
  rw [interpolateSiegelPoly_def, interpolateSiegelPoly_def, Polynomial.aeval_comp]

private lemma interpolateSiegelPoly_of_logExp_eq_zero {D : DiamondPrimeFactor p} (h : D.logExp = 0)
    (w : ℕ) (P : Polynomial ℤ) :
    interpolateSiegelPoly D w P =
      PowerSeries.C (Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) P) := by
  rw [interpolateSiegelPoly_def, diamondMonomial_of_logExp_eq_zero h]
  exact (map_ringHom_aeval_int PowerSeries.C ((D.tameRoot : ℤ_[p]) ^ w) P).symm

private lemma degree_sum_C_mul_pow_eq {R : Polynomial ℤ_[p]} {e : ℕ} (he : 0 < e)
    (hR : R.degree = (e : WithBot ℕ)) :
    ∀ (d : ℕ) (a : ℕ → ℤ_[p]), a d ≠ 0 →
      (∑ m ∈ Finset.range (d + 1), Polynomial.C (a m) * R ^ m).degree =
        ((d * e : ℕ) : WithBot ℕ) := by
  intro d
  induction d with
  | zero =>
    intro a ha0
    rw [zero_add, Finset.sum_range_one, pow_zero, mul_one, Polynomial.degree_C ha0]
    rw [zero_mul, Nat.cast_zero]
  | succ d _ =>
    intro a ha_succ
    rw [Finset.sum_range_succ]
    have htop :
        (Polynomial.C (a (d + 1)) * R ^ (d + 1)).degree =
          (((d + 1) * e : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_C_mul ha_succ, Polynomial.degree_pow, hR, nsmul_eq_mul]
      norm_cast
    have hlow :
        (∑ m ∈ Finset.range (d + 1), Polynomial.C (a m) * R ^ m).degree <
          (((d + 1) * e : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe ((d + 1) * e))).mpr fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      by_cases ham : a m = 0
      · rw [ham, map_zero, zero_mul, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe ((d + 1) * e)
      · rw [Polynomial.degree_C_mul ham, Polynomial.degree_pow, hR, nsmul_eq_mul]
        have hmul : (m : WithBot ℕ) * (e : WithBot ℕ) = ((m * e : ℕ) : WithBot ℕ) := by
          norm_cast
        rw [hmul]
        exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_right hm he)
    rw [← htop] at hlow
    rw [Polynomial.degree_add_eq_right_of_degree_lt hlow, htop]

private lemma aeval_eq_sum_range_C_mul_pow (R : Polynomial ℤ_[p]) (P : Polynomial ℤ) :
    Polynomial.aeval R P =
      ∑ m ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff m : ℤ_[p]) * R ^ m := by
  conv_lhs =>
    rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_int_apply]
  rw [← map_intCast (Polynomial.C (R := ℤ_[p])) (P.coeff m)]

/-- **Injectivity of `Λ`-adic Siegel interpolation for nonzero logarithmic slope**: whenever
`D.logExp ≠ 0`, the ring homomorphism `P ↦ interpolateSiegelPoly D w P` from `Polynomial ℤ` into
`PowerSeries ℤ_[p]` is injective. -/
theorem interpolateSiegelPoly_injective_of_logExp_ne_zero {D : DiamondPrimeFactor p}
    (hlog : D.logExp ≠ 0) (w : ℕ) :
    Function.Injective (interpolateSiegelPoly D w) := by
  change Function.Injective (interpolateSiegelPolyHom D w)
  rw [injective_iff_map_eq_zero]
  intro P hP0
  by_contra hPne
  rw [interpolateSiegelPolyHom_apply, ← coe_aeval_diamondPoly, Polynomial.coe_eq_zero_iff] at hP0
  rw [aeval_eq_sum_range_C_mul_pow] at hP0
  have hlead_int : P.coeff P.natDegree ≠ 0 := by
    rw [← Polynomial.leadingCoeff, Polynomial.leadingCoeff_ne_zero]
    exact hPne
  have hlead_padic : ((P.coeff P.natDegree : ℤ) : ℤ_[p]) ≠ 0 :=
    Int.cast_ne_zero.mpr hlead_int
  have hdeg :=
    degree_sum_C_mul_pow_eq (Nat.pos_of_ne_zero hlog) (degree_diamondPoly_eq D w)
      P.natDegree (fun m ↦ (P.coeff m : ℤ_[p])) hlead_padic
  rw [hP0, Polynomial.degree_zero] at hdeg
  exact WithBot.bot_ne_coe hdeg

end Interpolation

/-! ### 4. Iwasawa linear-slope derivative formula and first-order Taylor expansion -/

section LinearSlope

variable {p : ℕ} [Fact p.Prime]

private lemma coeff_one_diamondMonomial (D : DiamondPrimeFactor p) (w : ℕ) :
    PowerSeries.coeff 1 (diamondMonomial D w) =
      ((D.tameRoot : ℤ_[p]) ^ w) * (D.logExp : ℤ_[p]) := by
  rw [coeff_diamondMonomial, Nat.choose_one_right]

/-- **Iwasawa linear-slope derivative formula**: the degree-`1` coefficient of
`interpolateSiegelPoly D w P` in `PowerSeries ℤ_[p]` equals
`Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) (Polynomial.derivative P) *
  (((D.tameRoot : ℤ_[p]) ^ w) * D.logExp)`. -/
theorem coeff_one_interpolateSiegelPoly (D : DiamondPrimeFactor p) (w : ℕ) (P : Polynomial ℤ) :
    PowerSeries.coeff 1 (interpolateSiegelPoly D w P) =
      Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) (Polynomial.derivative P) *
        (((D.tameRoot : ℤ_[p]) ^ w) * (D.logExp : ℤ_[p])) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [interpolateSiegelPoly_add, map_add, ihP, ihQ, Polynomial.derivative_add, map_add, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, interpolateSiegelPoly_mul, interpolateSiegelPoly_C]
    rw [interpolateSiegelPoly_pow, interpolateSiegelPoly_X, PowerSeries.coeff_C_mul]
    rw [PowerSeries.coeff_one_pow, coeff_one_diamondMonomial, constantCoeff_diamondMonomial]
    rw [Polynomial.derivative_C_mul_X_pow, map_mul, Polynomial.aeval_C, algebraMap_int_apply]
    rw [map_pow, Polynomial.aeval_X, Int.cast_mul, Int.cast_natCast]
    ring

private lemma X_sq_dvd_iff_coeff_zero_one {φ : PowerSeries ℤ_[p]} :
    (PowerSeries.X : PowerSeries ℤ_[p]) ^ 2 ∣ φ ↔
      PowerSeries.coeff 0 φ = 0 ∧ PowerSeries.coeff 1 φ = 0 := by
  rw [PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ d hd
    have hd_cases : d = 0 ∨ d = 1 := by
      omega
    rcases hd_cases with rfl | rfl
    · exact h0
    · exact h1

/-- **First-order Iwasawa Taylor congruence modulo `X ^ 2`**: subtracting the constant evaluation
and linear derivative term from `interpolateSiegelPoly D w P` yields a formal series divisible by
`X ^ 2` in `PowerSeries ℤ_[p]`. -/
theorem X_sq_dvd_interpolateSiegelPoly_sub_linear (D : DiamondPrimeFactor p) (w : ℕ)
    (P : Polynomial ℤ) :
    (PowerSeries.X : PowerSeries ℤ_[p]) ^ 2 ∣
      (interpolateSiegelPoly D w P -
        (PowerSeries.C (Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) P) +
          PowerSeries.C
            (Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) (Polynomial.derivative P) *
              (((D.tameRoot : ℤ_[p]) ^ w) * (D.logExp : ℤ_[p]))) *
            PowerSeries.X)) := by
  rw [X_sq_dvd_iff_coeff_zero_one]
  constructor
  · rw [map_sub, map_add, PowerSeries.coeff_zero_C, coeff_zero_mul_X, add_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, interpolateSiegelPoly_def]
    have hhom := map_ringHom_aeval_int PowerSeries.constantCoeff (diamondMonomial D w) P
    rw [hhom, constantCoeff_diamondMonomial, sub_self]
  · rw [map_sub, map_add, PowerSeries.coeff_C_of_ne_zero one_ne_zero, zero_add]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
    rw [coeff_one_interpolateSiegelPoly, sub_self]

end LinearSlope

/-! ### 5. Classical topological evaluation, Kummer congruences, and Zariski rigidity -/

section Evaluation

variable {p : ℕ} [Fact p.Prime]

private lemma evalPadic_diamondMonomial (D : DiamondPrimeFactor p) (w : ℕ)
    {c : ℤ_[p]} (hc : (p : ℤ_[p]) ∣ c) :
    PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc)
        (diamondMonomial D w) =
      ((D.tameRoot : ℤ_[p]) ^ w) * (1 + c) ^ D.logExp := by
  set ha : PowerSeries.HasEval c :=
    TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc
  rw [diamondMonomial_def, map_mul, PowerSeries.aeval_C ha, Algebra.algebraMap_self]
  rw [RingHom.id_apply, map_pow, map_add, map_one, PowerSeries.aeval_X ha]

/-- **Exact classical topological evaluation** (`evalPadic_interpolateSiegelPoly`): for every
`p`-divisible point `c ∈ ℤ_[p]` (`(p : ℤ_[p]) ∣ c`), evaluating `interpolateSiegelPoly D w P` via
`PowerSeries.aeval` recovers `Polynomial.aeval (((D.tameRoot : ℤ_[p]) ^ w) * (1 + c) ^ D.logExp) P`
in `ℤ_[p]`. -/
theorem evalPadic_interpolateSiegelPoly (D : DiamondPrimeFactor p) (w : ℕ) (P : Polynomial ℤ)
    {c : ℤ_[p]} (hc : (p : ℤ_[p]) ∣ c) :
    PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc)
        (interpolateSiegelPoly D w P) =
      Polynomial.aeval (((D.tameRoot : ℤ_[p]) ^ w) * (1 + c) ^ D.logExp) P := by
  set ha : PowerSeries.HasEval c :=
    TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc
  rw [interpolateSiegelPoly_def]
  have hhom := map_ringHom_aeval_int (PowerSeries.aeval ha) (diamondMonomial D w) P
  rw [hhom, evalPadic_diamondMonomial D w hc]

end Evaluation

/-- Classical weight-`k` specialization coordinate `c_k = (1 + p) ^ k - 1 ∈ ℤ_[p]` along the
untwisted cyclotomic Iwasawa tower. -/
def weightSpecializationCoord (p : ℕ) [Fact p.Prime] (k : ℕ) : ℤ_[p] :=
  (1 + (p : ℤ_[p])) ^ k - 1

section Evaluation

variable {p : ℕ} [Fact p.Prime]

private lemma weightSpecializationCoord_def (k : ℕ) :
    weightSpecializationCoord p k = (1 + (p : ℤ_[p])) ^ k - 1 :=
  rfl

private lemma dvd_one_add_p_pow_sub_one (k : ℕ) :
    (p : ℤ_[p]) ∣ ((1 + (p : ℤ_[p])) ^ k - 1) := by
  have hsub : ((1 + (p : ℤ_[p])) - 1) ∣ ((1 + (p : ℤ_[p])) ^ k - 1 ^ k) :=
    sub_dvd_pow_sub_pow (1 + (p : ℤ_[p])) 1 k
  rwa [add_sub_cancel_left, one_pow] at hsub

/-- Every classical weight coordinate `weightSpecializationCoord p k = (1 + p) ^ k - 1` is
divisible by `(p : ℤ_[p])`. -/
theorem dvd_weightSpecializationCoord (k : ℕ) :
    (p : ℤ_[p]) ∣ weightSpecializationCoord p k := by
  rw [weightSpecializationCoord_def]
  exact dvd_one_add_p_pow_sub_one k

/-- Classical weight-`k` specialization at `weightSpecializationCoord p k = (1 + p) ^ k - 1`:
evaluating `interpolateSiegelPoly D w P` recovers
`Polynomial.aeval (((D.tameRoot : ℤ_[p]) ^ w) * (1 + p) ^ (k * D.logExp)) P`. -/
theorem evalPadic_interpolateSiegelPoly_weight (D : DiamondPrimeFactor p) (w k : ℕ)
    (P : Polynomial ℤ) :
    PowerSeries.aeval
        (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr
          (dvd_weightSpecializationCoord (p := p) k))
        (interpolateSiegelPoly D w P) =
      Polynomial.aeval (((D.tameRoot : ℤ_[p]) ^ w) * (1 + (p : ℤ_[p])) ^ (k * D.logExp)) P := by
  rw [evalPadic_interpolateSiegelPoly D w P (dvd_weightSpecializationCoord (p := p) k)]
  rw [weightSpecializationCoord_def, add_sub_cancel, ← pow_mul]

private lemma evalPadic_interpolateSiegelPoly_one_add_p_pow (D : DiamondPrimeFactor p) (w k : ℕ)
    (P : Polynomial ℤ) (hc : (p : ℤ_[p]) ∣ ((1 + (p : ℤ_[p])) ^ k - 1)) :
    PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc)
        (interpolateSiegelPoly D w P) =
      Polynomial.aeval (((D.tameRoot : ℤ_[p]) ^ w) * (1 + (p : ℤ_[p])) ^ (k * D.logExp)) P := by
  rw [evalPadic_interpolateSiegelPoly D w P hc, add_sub_cancel, ← pow_mul]

private lemma dvd_twisted_weight_coord {ξ : ℤ_[p]} (hξ : (p : ℤ_[p]) ∣ (ξ - 1)) (k : ℕ) :
    (p : ℤ_[p]) ∣ (ξ * (1 + (p : ℤ_[p])) ^ k - 1) := by
  have hsplit :
      ξ * (1 + (p : ℤ_[p])) ^ k - 1 =
        (ξ - 1) * (1 + (p : ℤ_[p])) ^ k + ((1 + (p : ℤ_[p])) ^ k - 1) := by
    ring
  rw [hsplit]
  exact dvd_add (dvd_mul_of_dvd_left hξ ((1 + (p : ℤ_[p])) ^ k)) (dvd_one_add_p_pow_sub_one k)

/-- Pro-`p` character-twisted weight-`k` specialization: for any `ξ ∈ ℤ_[p]` with `p ∣ (ξ - 1)`,
the twisted coordinate `c = ξ * (1 + p) ^ k - 1` is divisible by `p` and evaluates
`interpolateSiegelPoly D w P` to
`Polynomial.aeval (((D.tameRoot : ℤ_[p]) ^ w) * ξ ^ D.logExp * (1 + p) ^ (k * D.logExp)) P`. -/
theorem evalPadic_interpolateSiegelPoly_twisted_weight (D : DiamondPrimeFactor p) (w k : ℕ)
    (P : Polynomial ℤ) {ξ : ℤ_[p]} (hξ : (p : ℤ_[p]) ∣ (ξ - 1)) :
    ∃ hc : (p : ℤ_[p]) ∣ (ξ * (1 + (p : ℤ_[p])) ^ k - 1),
      PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc)
          (interpolateSiegelPoly D w P) =
        Polynomial.aeval
          (((D.tameRoot : ℤ_[p]) ^ w) * ξ ^ D.logExp * (1 + (p : ℤ_[p])) ^ (k * D.logExp)) P := by
  refine ⟨dvd_twisted_weight_coord hξ k, ?_⟩
  rw [evalPadic_interpolateSiegelPoly D w P (dvd_twisted_weight_coord hξ k)]
  rw [add_sub_cancel, mul_pow, ← pow_mul, ← mul_assoc]

/-- Lipschitz congruence stability for interpolated local Siegel series: for any two `p`-divisible
specialization points `c₁, c₂ ∈ ℤ_[p]`, `c₁ - c₂` divides the difference of evaluations of
`interpolateSiegelPoly D w P` in `ℤ_[p]`. -/
theorem dvd_evalPadic_interpolateSiegelPoly_sub (D : DiamondPrimeFactor p) (w : ℕ)
    (P : Polynomial ℤ) {c₁ c₂ : ℤ_[p]} (hc₁ : (p : ℤ_[p]) ∣ c₁) (hc₂ : (p : ℤ_[p]) ∣ c₂) :
    (c₁ - c₂) ∣
      (PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc₁)
          (interpolateSiegelPoly D w P) -
        PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc₂)
          (interpolateSiegelPoly D w P)) := by
  set F := interpolateSiegelPoly D w P
  set ha₁ : PowerSeries.HasEval c₁ :=
    TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc₁
  set ha₂ : PowerSeries.HasEval c₂ :=
    TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hc₂
  have hdiv := PadicInt.X_sub_C_mul_divXSubC_add_C_aeval hc₂ F
  have happ := congrArg (PowerSeries.aeval ha₁) hdiv
  simp only [map_add, map_mul, map_sub, PowerSeries.aeval_X, PowerSeries.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply] at happ
  refine ⟨PowerSeries.aeval ha₁ (PowerSeries.divXSubC ha₂ F), ?_⟩
  exact (eq_sub_of_add_eq happ).symm

private lemma pow_p_succ_dvd_one_add_pow_sub_one (m d : ℕ) :
    (p : ℤ_[p]) ^ (m + 1) ∣ ((1 + (p : ℤ_[p])) ^ (p ^ m * d) - 1) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_one, one_mul]
    exact dvd_one_add_p_pow_sub_one d
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    have hbase : (1 + (p : ℤ_[p])) ^ (p ^ m * d) = 1 + (p : ℤ_[p]) ^ (m + 1) * y :=
      eq_add_of_sub_eq' hy
    have hexp : p ^ (m + 1) * d = (p ^ m * d) * p := by
      rw [pow_succ]
      ring
    rw [hexp, pow_mul, hbase]
    set z : ℤ_[p] := (p : ℤ_[p]) ^ (m + 1) * y
    have hbin :
        (1 + z) ^ p =
          ∑ j ∈ Finset.range (p + 1), z ^ j * (p.choose j : ℤ_[p]) := by
      rw [add_comm (1 : ℤ_[p]) z, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one]
    rw [hbin, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [add_sub_cancel_right]
    refine Finset.dvd_sum fun j _ ↦ ?_
    cases j with
    | zero =>
      rw [zero_add, pow_one, Nat.choose_one_right]
      refine ⟨y, ?_⟩
      dsimp only [z]
      rw [pow_succ]
      ring
    | succ j =>
      have hle : m + 2 ≤ (m + 1) * (j + 2) := by
        nlinarith
      have hzdvd : (p : ℤ_[p]) ^ (m + 2) ∣ z ^ (j + 2) := by
        dsimp only [z]
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) hle) (y ^ (j + 2))
      exact dvd_mul_of_dvd_left hzdvd (p.choose (j + 2) : ℤ_[p])

/-- **Higher Kummer weight-shift congruence**: for every congruence depth `m`, shift `d`, and base
weight `k`, `(p : ℤ_[p]) ^ (m + 1)` divides the difference between the classical weight
specializations of `interpolateSiegelPoly D w P` at `weightSpecializationCoord p (k + p ^ m * d)`
and `weightSpecializationCoord p k`. -/
theorem kummer_congruence_interpolateSiegelPoly (D : DiamondPrimeFactor p) (w m d k : ℕ)
    (P : Polynomial ℤ) :
    (p : ℤ_[p]) ^ (m + 1) ∣
      (PowerSeries.aeval
          (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr
            (dvd_weightSpecializationCoord (p := p) (k + p ^ m * d)))
          (interpolateSiegelPoly D w P) -
        PowerSeries.aeval
          (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr
            (dvd_weightSpecializationCoord (p := p) k))
          (interpolateSiegelPoly D w P)) := by
  have hcoord :
      weightSpecializationCoord p (k + p ^ m * d) - weightSpecializationCoord p k =
        (1 + (p : ℤ_[p])) ^ k * ((1 + (p : ℤ_[p])) ^ (p ^ m * d) - 1) := by
    rw [weightSpecializationCoord_def, weightSpecializationCoord_def, pow_add]
    ring
  have hdvd_coord :
      (p : ℤ_[p]) ^ (m + 1) ∣
        (weightSpecializationCoord p (k + p ^ m * d) - weightSpecializationCoord p k) := by
    rw [hcoord]
    exact dvd_mul_of_dvd_right (pow_p_succ_dvd_one_add_pow_sub_one m d) ((1 + (p : ℤ_[p])) ^ k)
  exact dvd_trans hdvd_coord
    (dvd_evalPadic_interpolateSiegelPoly_sub D w P
      (dvd_weightSpecializationCoord (p := p) (k + p ^ m * d))
      (dvd_weightSpecializationCoord (p := p) k))

private lemma X_sub_C_dvd_interpolateSiegelPoly_sub_eval (D : DiamondPrimeFactor p) (w : ℕ)
    (P : Polynomial ℤ) {c : ℤ_[p]} (hc : (p : ℤ_[p]) ∣ c) :
    (PowerSeries.X - PowerSeries.C c) ∣
      (interpolateSiegelPoly D w P -
        PowerSeries.C (Polynomial.aeval (((D.tameRoot : ℤ_[p]) ^ w) * (1 + c) ^ D.logExp) P)) := by
  rw [PadicInt.X_sub_C_dvd_iff_aeval_eq_zero hc, map_sub]
  rw [PowerSeries.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  rw [evalPadic_interpolateSiegelPoly D w P hc, sub_self]

private lemma X_sub_C_dvd_sub_eval (Q : Polynomial ℤ_[p]) (r : ℤ_[p]) :
    (Polynomial.X - Polynomial.C r) ∣ (Q - Polynomial.C (Q.eval r)) := by
  induction Q using Polynomial.induction_on' with
  | add P S ihP ihS =>
    rw [Polynomial.eval_add, map_add, add_sub_add_comm]
    exact dvd_add ihP ihS
  | monomial m b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, ← mul_sub]
    have hpow :
        (Polynomial.X - Polynomial.C r) ∣ (Polynomial.X ^ m - Polynomial.C r ^ m) :=
      sub_dvd_pow_sub_pow Polynomial.X (Polynomial.C r) m
    exact dvd_mul_of_dvd_right hpow (Polynomial.C b)

private lemma X_sub_C_dvd_of_eval_eq_zero {Q : Polynomial ℤ_[p]} {r : ℤ_[p]}
    (hr : Q.eval r = 0) :
    (Polynomial.X - Polynomial.C r) ∣ Q := by
  have hsub := X_sub_C_dvd_sub_eval Q r
  rwa [hr, map_zero, sub_zero] at hsub

private lemma le_degree_of_eval_zero_on_injective :
    ∀ (N : ℕ) (Q : Polynomial ℤ_[p]), Q ≠ 0 →
      ∀ (c : ℕ → ℤ_[p]), Function.Injective c → (∀ n : ℕ, Q.eval (c n) = 0) →
        (N : WithBot ℕ) ≤ Q.degree := by
  intro N
  induction N with
  | zero =>
    intro Q hQ _ _ _
    rw [Nat.cast_zero]
    exact Polynomial.zero_le_degree_iff.mpr hQ
  | succ N ih =>
    intro Q hQ c hc_inj hzero
    obtain ⟨Q₁, hQ₁⟩ := X_sub_C_dvd_of_eval_eq_zero (hzero 0)
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ₁
      exact hQ hQ₁
    have hshift_inj : Function.Injective (fun m : ℕ ↦ c (m + 1)) := by
      intro m₁ m₂ hm
      exact Nat.succ.inj (hc_inj hm)
    have hshift_zero : ∀ m : ℕ, Q₁.eval (c (m + 1)) = 0 := by
      intro m
      have hval := hzero (m + 1)
      rw [hQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X] at hval
      rw [Polynomial.eval_C] at hval
      have hdiff : c (m + 1) - c 0 ≠ 0 := by
        refine sub_ne_zero.mpr fun heq ↦ ?_
        exact Nat.succ_ne_zero m (hc_inj heq)
      exact (mul_eq_zero.mp hval).resolve_left hdiff
    have ih_deg : (N : WithBot ℕ) ≤ Q₁.degree :=
      ih Q₁ hQ₁_ne (fun m ↦ c (m + 1)) hshift_inj hshift_zero
    rw [hQ₁, Polynomial.degree_mul, Polynomial.degree_X_sub_C, Nat.add_comm N 1, Nat.cast_add]
    rw [Nat.cast_one]
    exact add_le_add_right ih_deg 1

/-- **Zariski uniqueness of `Λ`-adic Siegel series across `p`-divisible specializations**: if two
interpolated Siegel series `interpolateSiegelPoly D₁ w₁ P₁` and `interpolateSiegelPoly D₂ w₂ P₂`
agree at every point of an injective sequence `c : ℕ → ℤ_[p]` of `p`-divisible elements, then they
are identically equal in `PowerSeries ℤ_[p]`. -/
theorem eq_of_evalPadic_interpolateSiegelPoly_eq_on_seq
    (D₁ D₂ : DiamondPrimeFactor p) (w₁ w₂ : ℕ) (P₁ P₂ : Polynomial ℤ)
    {c : ℕ → ℤ_[p]} (hc_inj : Function.Injective c) (hc_dvd : ∀ n : ℕ, (p : ℤ_[p]) ∣ c n)
    (heq : ∀ n : ℕ,
      PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr (hc_dvd n))
          (interpolateSiegelPoly D₁ w₁ P₁) =
        PowerSeries.aeval (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr (hc_dvd n))
          (interpolateSiegelPoly D₂ w₂ P₂)) :
    interpolateSiegelPoly D₁ w₁ P₁ = interpolateSiegelPoly D₂ w₂ P₂ := by
  set Q : Polynomial ℤ_[p] :=
    Polynomial.aeval (diamondPoly D₁ w₁) P₁ - Polynomial.aeval (diamondPoly D₂ w₂) P₂
  have hcoe :
      ((Q : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) =
        interpolateSiegelPoly D₁ w₁ P₁ - interpolateSiegelPoly D₂ w₂ P₂ := by
    rw [Polynomial.coe_sub, coe_aeval_diamondPoly, coe_aeval_diamondPoly]
  have hQ_zero : ∀ n : ℕ, Q.eval (c n) = 0 := by
    intro n
    set ha := TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr (hc_dvd n)
    have haev := PowerSeries.aeval_coe ha Q
    rw [hcoe, map_sub, heq n, sub_self] at haev
    have hself : Polynomial.aeval (c n) Q = Q.eval (c n) := by
      rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    rw [hself] at haev
    exact haev.symm
  have hQ_eq : Q = 0 := by
    by_contra hQ_ne
    have hle :=
      le_degree_of_eval_zero_on_injective (Q.natDegree + 1) Q hQ_ne c hc_inj hQ_zero
    have hlt : Q.degree < ((Q.natDegree + 1 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      exact_mod_cast Nat.lt_succ_self Q.natDegree
    exact not_lt_of_ge hle hlt
  rw [hQ_eq, Polynomial.coe_zero] at hcoe
  exact sub_eq_zero.mp hcoe.symm

end Evaluation

/-! ### 6. Constant-term formula, Iwasawa unit criterion, and explicit inverses -/

section Invertibility

variable {p : ℕ} [Fact p.Prime]

/-- **Constant-term formula** (`constantCoeff_interpolateSiegelPoly`): the constant coefficient of
`interpolateSiegelPoly D w P` in `ℤ_[p]` equals `Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) P`. -/
@[scoped simp]
theorem constantCoeff_interpolateSiegelPoly (D : DiamondPrimeFactor p) (w : ℕ) (P : Polynomial ℤ) :
    PowerSeries.constantCoeff (interpolateSiegelPoly D w P) =
      Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) P := by
  rw [interpolateSiegelPoly_def]
  have hhom := map_ringHom_aeval_int PowerSeries.constantCoeff (diamondMonomial D w) P
  rw [hhom, constantCoeff_diamondMonomial]

private lemma evalPadic_zero_interpolateSiegelPoly (D : DiamondPrimeFactor p) (w : ℕ)
    (P : Polynomial ℤ) :
    PowerSeries.aeval
        (TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr (dvd_zero (p : ℤ_[p])))
        (interpolateSiegelPoly D w P) =
      PowerSeries.constantCoeff (interpolateSiegelPoly D w P) := by
  rw [evalPadic_interpolateSiegelPoly D w P (dvd_zero (p : ℤ_[p]))]
  rw [constantCoeff_interpolateSiegelPoly, add_zero, one_pow, mul_one]

/-- **`Λ`-invertibility criterion** (`isUnit_interpolateSiegelPoly_iff`): the formal Siegel power
series `interpolateSiegelPoly D w P` is a unit in `PowerSeries ℤ_[p]` if and only if the evaluated
constant term `Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) P` is a unit in `ℤ_[p]`. -/
theorem isUnit_interpolateSiegelPoly_iff (D : DiamondPrimeFactor p) (w : ℕ) (P : Polynomial ℤ) :
    IsUnit (interpolateSiegelPoly D w P) ↔
      IsUnit (Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) P) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_interpolateSiegelPoly]

private lemma isUnit_interpolateSiegelPoly_iff_not_dvd (D : DiamondPrimeFactor p) (w : ℕ)
    (P : Polynomial ℤ) :
    IsUnit (interpolateSiegelPoly D w P) ↔
      ¬ (p : ℤ_[p]) ∣ Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) P := by
  rw [isUnit_interpolateSiegelPoly_iff, ← not_iff_not, PadicInt.not_isUnit_iff_dvd, not_not]

private lemma aeval_intCast_padicInt (z : ℤ) (P : Polynomial ℤ) :
    Polynomial.aeval (z : ℤ_[p]) P = ((P.eval z : ℤ) : ℤ_[p]) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, ihP, ihQ, Polynomial.eval_add, Int.cast_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, algebraMap_int_apply]
    rw [map_pow, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    rw [Polynomial.eval_X, Int.cast_mul, Int.cast_pow]

/-- Arithmetic rational-integer invertibility criterion on `principalDiamondFactor p e`:
`interpolateSiegelPoly (principalDiamondFactor p e) w P` is a unit in `PowerSeries ℤ_[p]` if and
only if `(p : ℤ)` does not divide `P.eval 1` in `ℤ`. -/
theorem isUnit_interpolateSiegelPoly_principal_iff_not_dvd_eval_one (e w : ℕ) (P : Polynomial ℤ) :
    IsUnit (interpolateSiegelPoly (principalDiamondFactor p e) w P) ↔
      ¬ (p : ℤ) ∣ P.eval 1 := by
  rw [isUnit_interpolateSiegelPoly_iff, tameRoot_principalDiamondFactor, Units.val_one, one_pow]
  have h1 : Polynomial.aeval (1 : ℤ_[p]) P = ((P.eval 1 : ℤ) : ℤ_[p]) := by
    simpa using aeval_intCast_padicInt (p := p) 1 P
  rw [h1, PadicInt.isUnit_intCast_iff]

/-- **Unimodular unit stability** (`isUnit_interpolateSiegelPoly_one`): for `P = 1`,
`interpolateSiegelPoly D w 1` is always an invertible unit in `PowerSeries ℤ_[p]`. -/
theorem isUnit_interpolateSiegelPoly_one (D : DiamondPrimeFactor p) (w : ℕ) :
    IsUnit (interpolateSiegelPoly D w 1) := by
  rw [interpolateSiegelPoly_one]
  exact isUnit_one

private lemma mul_invOfUnit_interpolateSiegelPoly (D : DiamondPrimeFactor p) (w : ℕ)
    (P : Polynomial ℤ) (u : ℤ_[p]ˣ) (hu : Polynomial.aeval ((D.tameRoot : ℤ_[p]) ^ w) P = u) :
    interpolateSiegelPoly D w P * PowerSeries.invOfUnit (interpolateSiegelPoly D w P) u = 1 := by
  apply PowerSeries.mul_invOfUnit
  rw [constantCoeff_interpolateSiegelPoly, hu]

/-- Finite Euler-product invertibility criterion: a finite product of interpolated local Siegel
polynomials over `s : Finset ι` is a unit in `PowerSeries ℤ_[p]` if and only if each individual
factor has unit constant evaluation in `ℤ_[p]`. -/
theorem isUnit_prod_interpolateSiegelPoly_iff {ι : Type*} (s : Finset ι)
    (D : ι → DiamondPrimeFactor p) (w : ι → ℕ) (P : ι → Polynomial ℤ) :
    IsUnit (∏ i ∈ s, interpolateSiegelPoly (D i) (w i) (P i)) ↔
      ∀ i ∈ s, IsUnit (Polynomial.aeval (((D i).tameRoot : ℤ_[p]) ^ w i) (P i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, IsUnit.mul_iff, isUnit_interpolateSiegelPoly_iff, ih]
    rw [Finset.forall_mem_insert]

end Invertibility

/-! ### 7. Tamagawa non-unit sharpness and inert central vanishing obstructions -/

/-- Explicit linear local Siegel polynomial `P(T) = 1 + (p - 1) T ∈ ℤ[T]` modeling a local
Tamagawa congruence factor whose value at `T = 1` is `p`. -/
def tamagawaSiegelPoly (p : ℕ) : Polynomial ℤ :=
  1 + Polynomial.C ((p : ℤ) - 1) * Polynomial.X

private lemma tamagawaSiegelPoly_def (p : ℕ) :
    tamagawaSiegelPoly p = 1 + Polynomial.C ((p : ℤ) - 1) * Polynomial.X :=
  rfl

section Sharpness

variable {p : ℕ} [Fact p.Prime]

private lemma interpolateSiegelPoly_tamagawaSiegelPoly :
    interpolateSiegelPoly (principalDiamondFactor p 1) 0 (tamagawaSiegelPoly p) =
      PowerSeries.C (p : ℤ_[p]) + PowerSeries.C ((p : ℤ_[p]) - 1) * PowerSeries.X := by
  rw [tamagawaSiegelPoly_def, interpolateSiegelPoly_add, interpolateSiegelPoly_one]
  rw [interpolateSiegelPoly_mul, interpolateSiegelPoly_C, interpolateSiegelPoly_X]
  rw [diamondMonomial_principalDiamondFactor, pow_one, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [mul_add, mul_one, ← add_assoc]
  have hconst :
      (1 : PowerSeries ℤ_[p]) + PowerSeries.C ((p : ℤ_[p]) - 1) = PowerSeries.C (p : ℤ_[p]) := by
    rw [← map_one PowerSeries.C, ← map_add, add_sub_cancel]
  rw [hconst]

private lemma constantCoeff_tamagawa :
    PowerSeries.constantCoeff
        (interpolateSiegelPoly (principalDiamondFactor p 1) 0 (tamagawaSiegelPoly p)) =
      (p : ℤ_[p]) := by
  rw [interpolateSiegelPoly_tamagawaSiegelPoly, map_add, PowerSeries.constantCoeff_C]
  rw [map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero]

private lemma tamagawa_ne_zero :
    interpolateSiegelPoly (principalDiamondFactor p 1) 0 (tamagawaSiegelPoly p) ≠ 0 := by
  intro hzero
  have hc := congrArg PowerSeries.constantCoeff hzero
  rw [constantCoeff_tamagawa, map_zero] at hc
  exact (NeZero.ne (p : ℤ_[p])) hc

private lemma not_isUnit_tamagawa :
    ¬ IsUnit (interpolateSiegelPoly (principalDiamondFactor p 1) 0 (tamagawaSiegelPoly p)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_tamagawa]
  exact PadicInt.not_isUnit_iff_dvd.mpr (dvd_refl (p : ℤ_[p]))

end Sharpness

/-- **Tamagawa non-unit sharpness** (`exists_nonUnit_tamagawa_siegelPoly`): for
`P = 1 + C(p - 1) * X ∈ ℤ[X]` at `principalDiamondFactor p 1` and `w = 0`, the interpolated formal
series equals `C p + C (p - 1) * X`, has constant coefficient `(p : ℤ_[p])`, is nonzero, and fails
to be a unit in `PowerSeries ℤ_[p]`. -/
theorem exists_nonUnit_tamagawa_siegelPoly (p : ℕ) [Fact p.Prime] :
    ∃ P : Polynomial ℤ,
      P = 1 + Polynomial.C ((p : ℤ) - 1) * Polynomial.X ∧
      interpolateSiegelPoly (principalDiamondFactor p 1) 0 P =
        PowerSeries.C (p : ℤ_[p]) + PowerSeries.C ((p : ℤ_[p]) - 1) * PowerSeries.X ∧
      PowerSeries.constantCoeff
        (interpolateSiegelPoly (principalDiamondFactor p 1) 0 P) = (p : ℤ_[p]) ∧
      ¬ IsUnit (interpolateSiegelPoly (principalDiamondFactor p 1) 0 P) ∧
      interpolateSiegelPoly (principalDiamondFactor p 1) 0 P ≠ 0 := by
  refine ⟨tamagawaSiegelPoly p, rfl, ?_, ?_, ?_, ?_⟩
  · exact interpolateSiegelPoly_tamagawaSiegelPoly
  · exact constantCoeff_tamagawa
  · exact not_isUnit_tamagawa
  · exact tamagawa_ne_zero

section Sharpness

variable {p : ℕ} [Fact p.Prime]

private lemma geom_sum_neg_one_odd (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 2), (-1 : ℤ_[p]) ^ j = 0 := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ m ih =>
    have hstep : 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 := by
      omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
    have heven : (-1 : ℤ_[p]) ^ (2 * m + 2) = 1 := by
      have hmul : 2 * m + 2 = 2 * (m + 1) := by
        omega
      rw [hmul, pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : ℤ_[p]) ^ (2 * m + 2 + 1) = -1 := by
      rw [pow_succ, heven, one_mul]
    rw [heven, hodd, add_neg_cancel]

/-- Inert odd-degree central vanishing: at `signedInertDiamondFactor p 0` (trivial diamond slope
`e = 0` and quadratic sign `-1`) with odd tame branch `w = 1`, the geometric Siegel polynomial
`∑_{j = 0}^{2 m + 1} T^j` interpolates to `0` identically in `PowerSeries ℤ_[p]`. -/
theorem interpolateSiegelPoly_geom_signedInert_zero (m : ℕ) :
    interpolateSiegelPoly (signedInertDiamondFactor p 0) 1
        (∑ j ∈ Finset.range (2 * m + 2), Polynomial.X ^ j) = 0 := by
  rw [interpolateSiegelPoly_of_logExp_eq_zero (logExp_signedInertDiamondFactor 0)]
  rw [tameRoot_signedInertDiamondFactor, Units.val_neg, Units.val_one, pow_one]
  rw [map_sum]
  have hterm :
      ∀ j : ℕ, Polynomial.aeval (-1 : ℤ_[p]) (Polynomial.X ^ j : Polynomial ℤ) =
        (-1 : ℤ_[p]) ^ j := by
    intro j
    rw [map_pow, Polynomial.aeval_X]
  simp_rw [hterm]
  rw [geom_sum_neg_one_odd m, map_zero]

/-- Sharpness of `D.logExp ≠ 0` in `interpolateSiegelPoly_injective_of_logExp_ne_zero`: when
`D = signedInertDiamondFactor p 0` (`logExp = 0`) and `w = 1`, `interpolateSiegelPoly D 1` is not
injective on `Polynomial ℤ`. -/
theorem not_injective_interpolateSiegelPoly_signedInert_zero :
    ¬ Function.Injective (interpolateSiegelPoly (signedInertDiamondFactor p 0) 1) := by
  intro hinj
  have heval0 :
      interpolateSiegelPoly (signedInertDiamondFactor p 0) 1 (1 + Polynomial.X) =
        interpolateSiegelPoly (signedInertDiamondFactor p 0) 1 0 := by
    have hgeom := interpolateSiegelPoly_geom_signedInert_zero (p := p) 0
    rw [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_one] at hgeom
    rw [pow_zero, pow_one] at hgeom
    rw [interpolateSiegelPoly_zero]
    exact hgeom
  have hpoly_eq : (1 + Polynomial.X : Polynomial ℤ) = 0 :=
    hinj heval0
  have heval_zero := congrArg (fun Q : Polynomial ℤ ↦ Q.eval 0) hpoly_eq
  simp at heval_zero

end Sharpness

end UnitaryShimura.PadicSiegelInterpolation

end
