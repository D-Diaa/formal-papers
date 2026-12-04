module

public import PaperLib.NumberTheory.ShimuraVarieties.KodairaUnitaryKs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Schur-Functor Iterated Gauss-Manin Operators and Divided-Power Serre-Tate Action

Develops the algebraic differential calculus of logarithmic Serre-Tate derivations, integral
divided-power jet operators, unit-root Gauss-Manin projections, $2 \times 2$ Cayley-Capelli
identities, Eischen's matrix-polynomial formula for iterated Gauss-Manin operators across
unitary weights and PEL minors, and $p$-adic Kummer-Euler-Fermat jet congruences:
1. Univariate Serre-Tate derivations `serreTateDeriv` and divided powers `serreTateDivPow`.
2. Signature-$(a, b)$ derivations `thetaEntryDeriv`, `torusDiagSubalgebra`, and `matrixDivPowOp`.
3. Slope-zero projection, Cayley-Capelli identity, `eischenIteratedOp`, and `PelJetOperator`.
4. $p$-Depletion projectors, Kummer congruences, explicit evaluations, and optimality bounds.
-/

@[expose] public section
noncomputable section

namespace NumberTheory.ShimuraVarieties.GaussManinIterat

private theorem end_mul_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (f g : Module.End R M) (x : M) : (f * g) x = f (g x) := rfl

private theorem end_one_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (x : M) : (1 : Module.End R M) x = x := rfl

/-! ### 1. Formal Local Serre-Tate Logarithmic Derivation and Divided-Power Jet Calculus -/

/-- Logarithmic Serre-Tate derivation $\theta_{\mathrm{ST}}(f) = (1 + X) f'$ on `PowerSeries R`. -/
def serreTateDeriv (R : Type*) [CommRing R] : Derivation R (PowerSeries R) (PowerSeries R) :=
  ((1 : PowerSeries R) + PowerSeries.X) • PowerSeries.derivative

/-- Explicit formula for `serreTateDeriv` as multiplication of `derivative` by `1 + X`. -/
@[scoped simp]
theorem serreTateDeriv_apply (R : Type*) [CommRing R] (f : PowerSeries R) :
    serreTateDeriv R f = (1 + PowerSeries.X) * PowerSeries.derivative f := by
  rw [serreTateDeriv, smul_apply, smul_eq_mul]

/-- Leibniz product rule for `serreTateDeriv`. -/
theorem serreTateDeriv_leibniz (R : Type*) [CommRing R] (f g : PowerSeries R) :
    serreTateDeriv R (f * g) = serreTateDeriv R f * g + f * serreTateDeriv R g := by
  rw [(serreTateDeriv R).leibniz f g, smul_eq_mul, smul_eq_mul]
  ring

/-- Two-term Taylor coefficient recurrence for `serreTateDeriv`. -/
theorem coeff_serreTateDeriv (R : Type*) [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (serreTateDeriv R f) =
      (n + 1 : R) * PowerSeries.coeff (n + 1) f + (n : R) * PowerSeries.coeff n f := by
  rw [serreTateDeriv_apply, add_mul, one_mul, map_add, PowerSeries.coeff_derivative]
  cases n with
  | zero =>
    rw [PowerSeries.X_mul, PowerSeries.coeff_zero_mul_X, Nat.cast_zero, zero_mul, add_zero]
    ring
  | succ k =>
    rw [PowerSeries.X_mul, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Binomial character eigenfunction law $\theta_{\mathrm{ST}}((1 + X)^m) = m (1 + X)^m$. -/
theorem serreTateDeriv_one_add_X_pow (R : Type*) [CommRing R] (m : ℕ) :
    serreTateDeriv R ((1 + PowerSeries.X) ^ m) = (m : R) • ((1 + PowerSeries.X) ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, serreTateDeriv_leibniz, ih]
    have h1 : serreTateDeriv R (1 + PowerSeries.X) = 1 + PowerSeries.X := by
      rw [serreTateDeriv_apply, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X,
        zero_add, mul_one]
    rw [h1, Algebra.smul_def, Algebra.smul_def, Nat.cast_succ, map_add, map_one]
    ring

/-- Iterated action of `serreTateDeriv` on $(1 + X)^m$. -/
theorem iterate_serreTateDeriv_one_add_X_pow (R : Type*) [CommRing R] (d m : ℕ) :
    ((serreTateDeriv R).toLinearMap ^ d) ((1 + PowerSeries.X) ^ m) =
      ((m ^ d : ℕ) : R) • ((1 + PowerSeries.X) ^ m) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', end_mul_apply, ih, map_smul, Derivation.coeFn_coe,
      serreTateDeriv_one_add_X_pow, smul_smul, pow_succ, Nat.cast_mul]

/-- Univariate polynomial functional calculus on $(1 + X)^m$. -/
theorem aeval_serreTateDeriv_one_add_X_pow (R : Type*) [CommRing R] (P : Polynomial R) (m : ℕ) :
    (Polynomial.aeval (serreTateDeriv R).toLinearMap P) ((1 + PowerSeries.X) ^ m) =
      Polynomial.eval (m : R) P • ((1 + PowerSeries.X) ^ m) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial d c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, end_mul_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, end_one_apply,
      iterate_serreTateDeriv_one_add_X_pow, smul_smul, Nat.cast_pow]

/-- Formal $m$-th Hasse derivative on `PowerSeries R` over any commutative ring $R$. -/
def powerSeriesHasseDeriv (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun n ↦ ((n + m).choose m : R) * PowerSeries.coeff (n + m) f
  map_add' f g := PowerSeries.ext fun _ ↦ by simp [mul_add]
  map_smul' c f := PowerSeries.ext fun _ ↦ by
    simp only [PowerSeries.coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Coefficient formula for `powerSeriesHasseDeriv`. -/
@[scoped simp]
theorem coeff_powerSeriesHasseDeriv (R : Type*) [CommRing R] (m : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesHasseDeriv R m f) =
      ((n + m).choose m : R) * PowerSeries.coeff (n + m) f := by
  simp [powerSeriesHasseDeriv]

private theorem choose_add_mul_choose_eq (k m n : ℕ) :
    (k + m).choose m * (k + m + n).choose n = (m + n).choose m * (k + m + n).choose (m + n) := by
  have h := Nat.choose_mul (n := k + m + n) (Nat.le_add_left n m)
  rw [Nat.add_sub_cancel (k + m) n, Nat.add_sub_cancel m n, ← Nat.choose_symm_add] at h
  linear_combination -h

/-- Divided-power composition law for formal Hasse derivatives on `PowerSeries R`. -/
theorem powerSeriesHasseDeriv_comp (R : Type*) [CommRing R] (m n : ℕ) :
    (powerSeriesHasseDeriv R m).comp (powerSeriesHasseDeriv R n) =
      (m + n).choose m • powerSeriesHasseDeriv R (m + n) := by
  ext f k
  have hnat := congrArg (Nat.cast : ℕ → R) (choose_add_mul_choose_eq k m n)
  push_cast at hnat
  rw [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, coeff_powerSeriesHasseDeriv,
    coeff_powerSeriesHasseDeriv, coeff_powerSeriesHasseDeriv, nsmul_eq_mul, ← mul_assoc,
    ← mul_assoc, ← Nat.add_assoc, hnat]

private theorem coeff_powerSeriesHasseDeriv_eq_trunc (R : Type*) [CommRing R]
    (k n B : ℕ) (hB : n + k < B) (f : PowerSeries R) :
    PowerSeries.coeff n (powerSeriesHasseDeriv R k f) =
      (Polynomial.hasseDeriv k (PowerSeries.trunc B f)).coeff n := by
  rw [coeff_powerSeriesHasseDeriv, Polynomial.hasseDeriv_coeff,
    PowerSeries.coeff_trunc, ite_eq_left hB]

/-- Chu-Vandermonde Leibniz rule for `powerSeriesHasseDeriv` on formal power series products. -/
theorem powerSeriesHasseDeriv_mul (R : Type*) [CommRing R] (m : ℕ) (f g : PowerSeries R) :
    powerSeriesHasseDeriv R m (f * g) =
      ∑ ij ∈ Finset.antidiagonal m,
        powerSeriesHasseDeriv R ij.1 f * powerSeriesHasseDeriv R ij.2 g := by
  ext n
  set B := n + m + 1
  have hfg : PowerSeries.coeff (n + m) (f * g) =
      (PowerSeries.trunc B f * PowerSeries.trunc B g).coeff (n + m) := by
    rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have huv_sum : uv.1 + uv.2 = n + m := Finset.mem_antidiagonal.mp huv
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega : uv.1 < B),
      PowerSeries.coeff_trunc, ite_eq_left (by omega : uv.2 < B)]
  have lhs_eq : PowerSeries.coeff n (powerSeriesHasseDeriv R m (f * g)) =
      (Polynomial.hasseDeriv m (PowerSeries.trunc B f * PowerSeries.trunc B g)).coeff n := by
    rw [coeff_powerSeriesHasseDeriv, Polynomial.hasseDeriv_coeff, hfg]
  have hsum_poly : (∑ ij ∈ Finset.antidiagonal m,
      Polynomial.hasseDeriv ij.1 (PowerSeries.trunc B f) *
        Polynomial.hasseDeriv ij.2 (PowerSeries.trunc B g)).coeff n =
      ∑ ij ∈ Finset.antidiagonal m, (Polynomial.hasseDeriv ij.1 (PowerSeries.trunc B f) *
        Polynomial.hasseDeriv ij.2 (PowerSeries.trunc B g)).coeff n :=
    map_sum (Polynomial.lcoeff R n) _ _
  rw [lhs_eq, Polynomial.hasseDeriv_mul, hsum_poly, map_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_sum : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
  rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  have huv_sum : uv.1 + uv.2 = n := Finset.mem_antidiagonal.mp huv
  rw [← coeff_powerSeriesHasseDeriv_eq_trunc R ij.1 uv.1 B (by omega) f,
    ← coeff_powerSeriesHasseDeriv_eq_trunc R ij.2 uv.2 B (by omega) g]

/-- Integral $m$-th divided-power Serre-Tate operator on `PowerSeries R`. -/
def serreTateDivPow (R : Type*) [CommRing R] (m : ℕ) : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := (1 + PowerSeries.X) ^ m * powerSeriesHasseDeriv R m f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by rw [map_smul, RingHom.id_apply, mul_smul_comm]

/-- Explicit unfolding of `serreTateDivPow` in terms of `powerSeriesHasseDeriv`. -/
@[scoped simp]
theorem serreTateDivPow_apply (R : Type*) [CommRing R] (m : ℕ) (f : PowerSeries R) :
    serreTateDivPow R m f = (1 + PowerSeries.X) ^ m * powerSeriesHasseDeriv R m f := rfl

private theorem factorial_smul_powerSeriesHasseDeriv (R : Type*) [CommRing R]
    (m : ℕ) (f : PowerSeries R) :
    (m.factorial : R) • powerSeriesHasseDeriv R m f = (PowerSeries.derivative (R := R))^[m] f := by
  ext n
  have hasc := congrArg (Nat.cast : ℕ → R) (Nat.ascFactorial_eq_factorial_mul_choose n m).symm
  push_cast at hasc
  rw [map_smul, coeff_powerSeriesHasseDeriv, PowerSeries.coeff_iterate_derivative, smul_eq_mul,
    ← mul_assoc, hasc]

private theorem aeval_descPochhammer_serreTateDeriv (R : Type*) [CommRing R]
    (m : ℕ) (f : PowerSeries R) :
    (Polynomial.aeval (serreTateDeriv R).toLinearMap (descPochhammer R m)) f =
      (1 + PowerSeries.X) ^ m * ((PowerSeries.derivative (R := R))^[m] f) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hcomm : descPochhammer R (k + 1) =
        (Polynomial.X - (k : Polynomial R)) * descPochhammer R k := by
      rw [descPochhammer_succ_right, mul_comm]
    rw [hcomm, map_mul, end_mul_apply, ih, map_sub, Polynomial.aeval_X, map_natCast,
      LinearMap.sub_apply, Derivation.coeFn_coe, serreTateDeriv_leibniz,
      serreTateDeriv_one_add_X_pow]
    have hnat : ((k : Module.End R (PowerSeries R))
        ((1 + PowerSeries.X) ^ k * (PowerSeries.derivative (R := R))^[k] f)) =
        ((k : R) • (1 + PowerSeries.X) ^ k) * (PowerSeries.derivative (R := R))^[k] f := by
      change k • ((1 + PowerSeries.X) ^ k * (PowerSeries.derivative (R := R))^[k] f) = _
      rw [smul_mul_assoc, Nat.cast_smul_eq_nsmul]
    rw [hnat, serreTateDeriv_apply, Function.iterate_succ_apply', pow_succ]
    ring

/-- Division-free falling-factorial identity for `serreTateDivPow` over any `CommRing R`. -/
theorem factorial_smul_serreTateDivPow (R : Type*) [CommRing R] (m : ℕ) (f : PowerSeries R) :
    (m.factorial : R) • serreTateDivPow R m f =
      (Polynomial.aeval (serreTateDeriv R).toLinearMap (descPochhammer R m)) f := by
  rw [serreTateDivPow_apply, ← mul_smul_comm, factorial_smul_powerSeriesHasseDeriv,
    aeval_descPochhammer_serreTateDeriv]

/-- Rationalized falling-factorial formula over any characteristic-zero field $K$. -/
theorem serreTateDivPow_eq_inv_factorial (K : Type*) [Field K] [CharZero K]
    (m : ℕ) (f : PowerSeries K) :
    serreTateDivPow K m f = ((m.factorial : K)⁻¹) •
      (Polynomial.aeval (serreTateDeriv K).toLinearMap (descPochhammer K m)) f := by
  have hfac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← factorial_smul_serreTateDivPow, smul_smul, inv_mul_cancel₀ hfac, one_smul]

/-- Functoriality of `serreTateDivPow` under any ring homomorphism $\varphi : R \to+* S$. -/
theorem map_serreTateDivPow {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (m : ℕ) (f : PowerSeries R) :
    PowerSeries.map φ (serreTateDivPow R m f) = serreTateDivPow S m (PowerSeries.map φ f) := by
  rw [serreTateDivPow_apply, serreTateDivPow_apply, map_mul, map_pow, map_add, map_one,
    PowerSeries.map_X]
  exact congrArg _ (PowerSeries.ext fun _ ↦ by simp [PowerSeries.coeff_map])

/-- Binomial eigenvalue identity for `serreTateDivPow` on $(1 + X)^k$ over any `CommRing R`. -/
theorem serreTateDivPow_one_add_X_pow (R : Type*) [CommRing R] (m k : ℕ) :
    serreTateDivPow R m ((1 + PowerSeries.X) ^ k) =
      (k.choose m : R) • ((1 + PowerSeries.X) ^ k) := by
  have hint : serreTateDivPow ℤ m ((1 + PowerSeries.X) ^ k) =
      (k.choose m : ℤ) • ((1 + PowerSeries.X) ^ k) := by
    have hmul : (m.factorial : ℤ) • serreTateDivPow ℤ m ((1 + PowerSeries.X) ^ k) =
        (m.factorial : ℤ) • ((k.choose m : ℤ) • ((1 + PowerSeries.X) ^ k)) :=
      (factorial_smul_serreTateDivPow ℤ m ((1 + PowerSeries.X) ^ k)).trans (by
        rw [aeval_serreTateDeriv_one_add_X_pow, descPochhammer_eval_eq_descFactorial,
          smul_smul, Nat.descFactorial_eq_factorial_mul_choose k m, Nat.cast_mul]
        rfl)
    have hfac : (m.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    ext n
    have hn := congrArg (PowerSeries.coeff n) hmul
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hn
    exact mul_left_cancel₀ hfac hn
  have hpush := map_serreTateDivPow (Int.castRingHom R) m ((1 + PowerSeries.X) ^ k)
  rw [hint] at hpush
  simpa [PowerSeries.smul_eq_C_mul] using hpush.symm

/-- Chu-Vandermonde Leibniz rule for `serreTateDivPow` on formal power series products. -/
theorem serreTateDivPow_mul (R : Type*) [CommRing R] (m : ℕ) (f g : PowerSeries R) :
    serreTateDivPow R m (f * g) =
      ∑ ij ∈ Finset.antidiagonal m, serreTateDivPow R ij.1 f * serreTateDivPow R ij.2 g := by
  rw [serreTateDivPow_apply, powerSeriesHasseDeriv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [serreTateDivPow_apply, serreTateDivPow_apply, ← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

/-- Integral jet extraction at $X = 0$: `constantCoeff (serreTateDivPow R m f) = coeff m f`. -/
theorem constantCoeff_serreTateDivPow (R : Type*) [CommRing R] (m : ℕ) (f : PowerSeries R) :
    PowerSeries.constantCoeff (serreTateDivPow R m f) = PowerSeries.coeff m f := by
  rw [serreTateDivPow_apply, map_mul, map_pow, map_add, map_one, PowerSeries.constantCoeff_X,
    add_zero, one_pow, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_powerSeriesHasseDeriv, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

/-! ### 2. Signature-$(a, b)$ Matrix-Entry Derivations and Torus-Diagonal Algebra -/

/-- Conversion of an $a \times b$ exponent matrix $M$ into a multi-index on `Fin a × Fin b`. -/
def matrixExpFinsupp {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℕ) : (Fin a × Fin b) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p ↦ M p.1 p.2)

/-- Coordinate evaluation of `matrixExpFinsupp`. -/
@[scoped simp]
theorem matrixExpFinsupp_apply {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℕ) (i : Fin a) (j : Fin b) :
    matrixExpFinsupp M (i, j) = M i j := rfl

/-- Signature-$(a, b)$ Serre-Tate character monomial $T^M$ in `MvPolynomial (Fin a × Fin b) R`. -/
def serreTateMonomial (R : Type*) [CommRing R] {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℕ) :
    MvPolynomial (Fin a × Fin b) R :=
  MvPolynomial.monomial (matrixExpFinsupp M) 1

/-- Zero-exponent character monomial law $T^0 = 1$. -/
@[scoped simp]
theorem serreTateMonomial_zero (R : Type*) [CommRing R] (a b : ℕ) :
    serreTateMonomial R (0 : Matrix (Fin a) (Fin b) ℕ) = 1 := by
  have h0 : matrixExpFinsupp (0 : Matrix (Fin a) (Fin b) ℕ) = 0 := Finsupp.ext fun _ ↦ rfl
  rw [serreTateMonomial, h0, MvPolynomial.monomial_zero', map_one]

/-- Multiplicativity of Serre-Tate character monomials $T^{M + N} = T^M \cdot T^N$. -/
theorem serreTateMonomial_add (R : Type*) [CommRing R] {a b : ℕ} (M N : Matrix (Fin a) (Fin b) ℕ) :
    serreTateMonomial R (M + N) = serreTateMonomial R M * serreTateMonomial R N := by
  have h : matrixExpFinsupp (M + N) = matrixExpFinsupp M + matrixExpFinsupp N :=
    Finsupp.ext fun _ ↦ rfl
  rw [serreTateMonomial, serreTateMonomial, serreTateMonomial, h,
    MvPolynomial.monomial_mul_monomial, mul_one]

/-- Matrix-entry logarithmic Serre-Tate derivation $\theta_{i, j} = X_{i, j} \partial_{i, j}$. -/
def thetaEntryDeriv (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b) :
    Derivation R (MvPolynomial (Fin a × Fin b) R) (MvPolynomial (Fin a × Fin b) R) :=
  (MvPolynomial.X (i, j) : MvPolynomial (Fin a × Fin b) R) • MvPolynomial.pderiv (i, j)

/-- Explicit formula for `thetaEntryDeriv`. -/
@[scoped simp]
theorem thetaEntryDeriv_apply (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b)
    (f : MvPolynomial (Fin a × Fin b) R) :
    thetaEntryDeriv R a b i j f = MvPolynomial.X (i, j) * MvPolynomial.pderiv (i, j) f := by
  rw [thetaEntryDeriv, smul_apply, smul_eq_mul]

/-- Leibniz product rule for `thetaEntryDeriv`. -/
theorem thetaEntryDeriv_leibniz (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b)
    (f g : MvPolynomial (Fin a × Fin b) R) :
    thetaEntryDeriv R a b i j (f * g) =
      thetaEntryDeriv R a b i j f * g + f * thetaEntryDeriv R a b i j g := by
  rw [(thetaEntryDeriv R a b i j).leibniz f g, smul_eq_mul, smul_eq_mul]
  ring

private theorem thetaEntryDeriv_monomial (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b)
    (s : (Fin a × Fin b) →₀ ℕ) (c : R) :
    thetaEntryDeriv R a b i j (MvPolynomial.monomial s c) =
      (s (i, j) : R) • MvPolynomial.monomial s c := by
  rw [thetaEntryDeriv_apply, MvPolynomial.X_mul_pderiv_monomial, Nat.cast_smul_eq_nsmul]

/-- Monomial eigenfunction theorem $\theta_{i, j}(T^M) = M_{i, j} \cdot T^M$. -/
theorem thetaEntryDeriv_serreTateMonomial (R : Type*) [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) (M : Matrix (Fin a) (Fin b) ℕ) :
    thetaEntryDeriv R a b i j (serreTateMonomial R M) = (M i j : R) • serreTateMonomial R M := by
  rw [serreTateMonomial, thetaEntryDeriv_monomial, matrixExpFinsupp_apply]

/-- Pairwise commutativity of all matrix-entry Serre-Tate derivations $\theta_{i, j}$. -/
theorem commute_thetaEntryDeriv (R : Type*) [CommRing R] (a b : ℕ)
    (i : Fin a) (j : Fin b) (k : Fin a) (l : Fin b) :
    Commute (thetaEntryDeriv R a b i j).toLinearMap (thetaEntryDeriv R a b k l).toLinearMap := by
  rw [Commute, SemiconjBy]
  refine LinearMap.ext fun f ↦ ?_
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial s c =>
    rw [end_mul_apply, end_mul_apply, Derivation.coeFn_coe, Derivation.coeFn_coe,
      thetaEntryDeriv_monomial, thetaEntryDeriv_monomial, (thetaEntryDeriv R a b i j).map_smul,
      (thetaEntryDeriv R a b k l).map_smul, thetaEntryDeriv_monomial, thetaEntryDeriv_monomial,
      smul_smul, smul_smul, mul_comm]

/-- Subalgebra of torus-diagonal linear endomorphisms of `MvPolynomial (Fin a × Fin b) R`. -/
def torusDiagSubalgebra (R : Type*) [CommRing R] (a b : ℕ) :
    Subalgebra R (Module.End R (MvPolynomial (Fin a × Fin b) R)) where
  carrier := {L | ∀ s : (Fin a × Fin b) →₀ ℕ, L (MvPolynomial.monomial s 1) =
    ((L (MvPolynomial.monomial s 1)).coeff s) • MvPolynomial.monomial s 1}
  mul_mem' {L₁ L₂} h₁ h₂ s := by
    have h : (L₁ * L₂) (MvPolynomial.monomial s 1) = ((L₂ (MvPolynomial.monomial s 1)).coeff s *
        (L₁ (MvPolynomial.monomial s 1)).coeff s) • MvPolynomial.monomial s 1 := by
      change L₁ (L₂ (MvPolynomial.monomial s 1)) = _
      exact (congrArg L₁ (h₂ s)).trans ((map_smul L₁ _ _).trans
        ((congrArg (_ • ·) (h₁ s)).trans (smul_smul _ _ _)))
    rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      smul_eq_mul, mul_one]
  one_mem' s := by simp
  add_mem' {L₁ L₂} h₁ h₂ s := by
    have h : (L₁ + L₂) (MvPolynomial.monomial s 1) = ((L₁ (MvPolynomial.monomial s 1)).coeff s +
        (L₂ (MvPolynomial.monomial s 1)).coeff s) • MvPolynomial.monomial s 1 :=
      (congrArg₂ (· + ·) (h₁ s) (h₂ s)).trans (add_smul _ _ _).symm
    rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      smul_eq_mul, mul_one]
  zero_mem' s := by simp
  algebraMap_mem' r s := by
    have h : algebraMap R (Module.End R (MvPolynomial (Fin a × Fin b) R)) r
        (MvPolynomial.monomial s 1) = r • MvPolynomial.monomial s 1 := rfl
    rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      smul_eq_mul, mul_one]

/-- Commutative ring instance on `torusDiagSubalgebra R a b`. -/
scoped instance instCommRingTorusDiagSubalgebra (R : Type*) [CommRing R] (a b : ℕ) :
    CommRing (torusDiagSubalgebra R a b) :=
  { (inferInstance : Ring (torusDiagSubalgebra R a b)) with
    mul_comm := fun L₁ L₂ ↦ Subtype.ext <| LinearMap.ext fun f ↦ by
      induction f using MvPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | monomial s c =>
        have hm : ∀ (L : torusDiagSubalgebra R a b) (r : R), L.val (MvPolynomial.monomial s r) =
            ((L.val (MvPolynomial.monomial s 1)).coeff s) • MvPolynomial.monomial s r := by
          intro L r
          have hr : MvPolynomial.monomial s r = r • MvPolynomial.monomial s (1 : R) := by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          exact (congrArg L.val hr).trans ((map_smul L.val _ _).trans ((congrArg (r • ·)
            (L.2 s)).trans ((smul_comm _ _ _).trans (congrArg (_ • ·) hr.symm))))
        have h12 : (L₁ * L₂).val (MvPolynomial.monomial s c) =
            ((L₁.val (MvPolynomial.monomial s 1)).coeff s *
              (L₂.val (MvPolynomial.monomial s 1)).coeff s) • MvPolynomial.monomial s c :=
          (congrArg L₁.val (hm L₂ c)).trans ((map_smul L₁.val _ _).trans
            ((congrArg (_ • ·) (hm L₁ c)).trans ((smul_comm _ _ _).trans (smul_smul _ _ _))))
        have h21 : (L₂ * L₁).val (MvPolynomial.monomial s c) =
            ((L₂.val (MvPolynomial.monomial s 1)).coeff s *
              (L₁.val (MvPolynomial.monomial s 1)).coeff s) • MvPolynomial.monomial s c :=
          (congrArg L₂.val (hm L₁ c)).trans ((map_smul L₂.val _ _).trans
            ((congrArg (_ • ·) (hm L₂ c)).trans ((smul_comm _ _ _).trans (smul_smul _ _ _))))
        rw [h12, h21, mul_comm] }

/-- Spectral eigenvalue $R$-algebra homomorphism on `torusDiagSubalgebra R a b` at mode `s`. -/
def diagEigenAlgHom (R : Type*) [CommRing R] (a b : ℕ) (s : (Fin a × Fin b) →₀ ℕ) :
    torusDiagSubalgebra R a b →ₐ[R] R where
  toFun L := (L.val (MvPolynomial.monomial s 1)).coeff s
  map_one' := by simp
  map_mul' L₁ L₂ := by
    have h : (L₁ * L₂).val (MvPolynomial.monomial s 1) =
        ((L₂.val (MvPolynomial.monomial s 1)).coeff s *
          (L₁.val (MvPolynomial.monomial s 1)).coeff s) • MvPolynomial.monomial s 1 := by
      change L₁.val (L₂.val (MvPolynomial.monomial s 1)) = _
      exact (congrArg L₁.val (L₂.2 s)).trans ((map_smul L₁.val _ _).trans
        ((congrArg (_ • ·) (L₁.2 s)).trans (smul_smul _ _ _)))
    change ((L₁ * L₂).val (MvPolynomial.monomial s 1)).coeff s = _
    rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      smul_eq_mul, mul_one, mul_comm]
  map_zero' := by simp
  map_add' L₁ L₂ := map_add (MvPolynomial.lcoeff R s)
    (L₁.val (MvPolynomial.monomial s 1)) (L₂.val (MvPolynomial.monomial s 1))
  commutes' r := by
    change ((r • MvPolynomial.monomial s (1 : R)).coeff s) = r
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      smul_eq_mul, mul_one]

/-- Evaluation formula for `diagEigenAlgHom`. -/
@[scoped simp]
theorem diagEigenAlgHom_apply (R : Type*) [CommRing R] (a b : ℕ)
    (s : (Fin a × Fin b) →₀ ℕ) (L : torusDiagSubalgebra R a b) :
    diagEigenAlgHom R a b s L = (L.val (MvPolynomial.monomial s 1)).coeff s := rfl

private theorem torusDiag_apply_monomial {R : Type*} [CommRing R] {a b : ℕ}
    (L : torusDiagSubalgebra R a b) (s : (Fin a × Fin b) →₀ ℕ) (c : R) :
    L.val (MvPolynomial.monomial s c) = diagEigenAlgHom R a b s L • MvPolynomial.monomial s c := by
  have hc : MvPolynomial.monomial s c = c • MvPolynomial.monomial s (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  exact (congrArg L.val hc).trans ((map_smul L.val _ _).trans
    ((congrArg (c • ·) (L.2 s)).trans ((smul_comm _ _ _).trans (congrArg (_ • ·) hc.symm))))

private theorem torusDiag_apply_serreTateMonomial {R : Type*} [CommRing R] {a b : ℕ}
    (L : torusDiagSubalgebra R a b) (M : Matrix (Fin a) (Fin b) ℕ) :
    L.val (serreTateMonomial R M) =
      diagEigenAlgHom R a b (matrixExpFinsupp M) L • serreTateMonomial R M :=
  L.2 (matrixExpFinsupp M)

private theorem torusDiag_ext_of_eigen {R : Type*} [CommRing R] {a b : ℕ}
    {L₁ L₂ : torusDiagSubalgebra R a b}
    (h : ∀ s, diagEigenAlgHom R a b s L₁ = diagEigenAlgHom R a b s L₂) : L₁ = L₂ :=
  Subtype.ext <| LinearMap.ext fun f ↦ by
    induction f using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial s c => rw [torusDiag_apply_monomial, torusDiag_apply_monomial, h s]

/-- Bundled element $\theta_{i, j}$ inside `torusDiagSubalgebra R a b`. -/
def thetaDiagOp (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b) :
    torusDiagSubalgebra R a b :=
  ⟨(thetaEntryDeriv R a b i j).toLinearMap, fun s ↦ by
    have h : (thetaEntryDeriv R a b i j).toLinearMap (MvPolynomial.monomial s 1) =
        (s (i, j) : R) • MvPolynomial.monomial s 1 := by
      rw [Derivation.coeFn_coe, thetaEntryDeriv_apply, MvPolynomial.X_mul_pderiv_monomial,
        Nat.cast_smul_eq_nsmul]
    rw [h, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      smul_eq_mul, mul_one]⟩

/-- Coercion of `thetaDiagOp` to `Module.End` recovers `thetaEntryDeriv`. -/
theorem coe_thetaDiagOp (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b) :
    (thetaDiagOp R a b i j).val = (thetaEntryDeriv R a b i j).toLinearMap := rfl

private theorem diagEigenAlgHom_thetaDiagOp (R : Type*) [CommRing R] (a b : ℕ)
    (s : (Fin a × Fin b) →₀ ℕ) (i : Fin a) (j : Fin b) :
    diagEigenAlgHom R a b s (thetaDiagOp R a b i j) = (s (i, j) : R) := by
  rw [diagEigenAlgHom_apply, coe_thetaDiagOp, Derivation.coeFn_coe, thetaEntryDeriv_monomial,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]

/-- Multivariate polynomial functional calculus $P(\theta)(T^M) = P(M) \cdot T^M$. -/
theorem aeval_thetaDiagOp_serreTateMonomial (R : Type*) [CommRing R] {a b : ℕ}
    (P : MvPolynomial (Fin a × Fin b) R) (M : Matrix (Fin a) (Fin b) ℕ) :
    ((MvPolynomial.aeval (fun p : Fin a × Fin b ↦ thetaDiagOp R a b p.1 p.2) P).val)
        (serreTateMonomial R M) =
      (MvPolynomial.eval (fun p : Fin a × Fin b ↦ (M p.1 p.2 : R)) P) • serreTateMonomial R M := by
  rw [torusDiag_apply_serreTateMonomial]
  congr 1
  have hcomp : (diagEigenAlgHom R a b (matrixExpFinsupp M)).comp
      (MvPolynomial.aeval (fun p : Fin a × Fin b ↦ thetaDiagOp R a b p.1 p.2)) =
      MvPolynomial.aeval (fun p : Fin a × Fin b ↦ (M p.1 p.2 : R)) :=
    MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        diagEigenAlgHom_thetaDiagOp, matrixExpFinsupp_apply]
  exact AlgHom.congr_fun hcomp P

/-- Coefficient extraction for support sums scaling each monomial degree `s` by `μ s`. -/
theorem coeff_sum_monomial_scale (R : Type*) [CommRing R] (a b : ℕ)
    (μ : ((Fin a × Fin b) →₀ ℕ) → R) (p : MvPolynomial (Fin a × Fin b) R)
    (t : (Fin a × Fin b) →₀ ℕ) :
    (∑ s ∈ p.support, MvPolynomial.monomial s (μ s * p.coeff s)).coeff t = μ t * p.coeff t := by
  rw [MvPolynomial.coeff_sum]
  by_cases ht : t ∈ p.support
  · refine (Finset.sum_eq_single t (fun s _ hst ↦ ?_) (fun h ↦ absurd ht h)).trans ?_
    · rw [MvPolynomial.coeff_monomial, ite_eq_right hst]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun s hs ↦ ?_), MvPolynomial.notMem_support_iff.mp ht, mul_zero]
    rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h : s = t ↦ ht (h ▸ hs))]

/-- Spectral multiplier operator in `torusDiagSubalgebra R a b` for an eigenvalue table `μ`. -/
def diagCoeffScaleOp (R : Type*) [CommRing R] (a b : ℕ)
    (μ : ((Fin a × Fin b) →₀ ℕ) → R) : torusDiagSubalgebra R a b :=
  ⟨{ toFun := fun p ↦ ∑ s ∈ p.support, MvPolynomial.monomial s (μ s * p.coeff s)
     map_add' := fun p q ↦ by
       ext t
       have hpq : (p + q).coeff t = p.coeff t + q.coeff t := map_add (MvPolynomial.lcoeff R t) p q
       have hsum_add : (∑ s ∈ p.support, MvPolynomial.monomial s (μ s * p.coeff s) +
           ∑ s ∈ q.support, MvPolynomial.monomial s (μ s * q.coeff s)).coeff t =
           (∑ s ∈ p.support, MvPolynomial.monomial s (μ s * p.coeff s)).coeff t +
             (∑ s ∈ q.support, MvPolynomial.monomial s (μ s * q.coeff s)).coeff t :=
         map_add (MvPolynomial.lcoeff R t) _ _
       rw [coeff_sum_monomial_scale R a b μ (p + q) t, hpq, mul_add, hsum_add,
         coeff_sum_monomial_scale R a b μ p t, coeff_sum_monomial_scale R a b μ q t]
     map_smul' := fun c p ↦ by
       ext t
       rw [RingHom.id_apply, coeff_sum_monomial_scale R a b μ (c • p) t, MvPolynomial.coeff_smul,
         MvPolynomial.coeff_smul, coeff_sum_monomial_scale R a b μ p t, smul_eq_mul, smul_eq_mul,
         mul_left_comm] },
    fun s ↦ by
      ext t
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [coeff_sum_monomial_scale R a b μ _ t, MvPolynomial.coeff_smul,
        coeff_sum_monomial_scale R a b μ _ s, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one, smul_eq_mul]
      by_cases hst : s = t
      · subst hst
        rfl
      · rw [ite_eq_right hst, mul_zero, mul_zero]⟩

/-- Explicit coefficient formula for `diagCoeffScaleOp`. -/
@[scoped simp]
theorem coeff_diagCoeffScaleOp (R : Type*) [CommRing R] (a b : ℕ) (μ : ((Fin a × Fin b) →₀ ℕ) → R)
    (f : MvPolynomial (Fin a × Fin b) R) (t : (Fin a × Fin b) →₀ ℕ) :
    ((diagCoeffScaleOp R a b μ).val f).coeff t = μ t * f.coeff t :=
  coeff_sum_monomial_scale R a b μ f t

private theorem diagEigenAlgHom_diagCoeffScaleOp (R : Type*) [CommRing R] (a b : ℕ)
    (μ : ((Fin a × Fin b) →₀ ℕ) → R) (s : (Fin a × Fin b) →₀ ℕ) :
    diagEigenAlgHom R a b s (diagCoeffScaleOp R a b μ) = μ s := by
  rw [diagEigenAlgHom_apply, coeff_diagCoeffScaleOp, MvPolynomial.coeff_monomial, ite_eq_left rfl,
    mul_one]

/-- Exact integer binomial coefficient $\binom{z}{n} \in \mathbb{Z}$ for any $z \in \mathbb{Z}$,
extending `Nat.choose` to negative integers via upper negation $(-1)^n \binom{m + n}{n}$. -/
def intBinom (z : ℤ) (n : ℕ) : ℤ :=
  match z with
  | Int.ofNat k => (k.choose n : ℤ)
  | Int.negSucc m => (-1) ^ n * ((m + n).choose n : ℤ)

/-- Integral multi-index divided-power Serre-Tate operator $\mathcal{D}^{[m]}_{i, j}$. -/
def matrixDivPowOp (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b) (m : ℕ) :
    torusDiagSubalgebra R a b :=
  diagCoeffScaleOp R a b (fun s ↦ ((s (i, j)).choose m : R))

/-- Shifted multi-index divided-power Serre-Tate operator $\mathcal{D}^{[n]}_{i, j, -q}$ for any
integer shift $q \in \mathbb{Z}$, defined via the exact integer binomial `intBinom`. -/
def matrixShiftedDivPowOp (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b)
    (shift : ℤ) (n : ℕ) : torusDiagSubalgebra R a b :=
  diagCoeffScaleOp R a b (fun s ↦ (intBinom ((s (i, j) : ℤ) - shift) n : R))

/-- Action of `matrixDivPowOp` on the character monomial $T^M$. -/
theorem matrixDivPowOp_serreTateMonomial (R : Type*) [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) (m : ℕ) (M : Matrix (Fin a) (Fin b) ℕ) :
    (matrixDivPowOp R a b i j m).val (serreTateMonomial R M) =
      ((M i j).choose m : R) • serreTateMonomial R M := by
  rw [torusDiag_apply_serreTateMonomial, matrixDivPowOp, diagEigenAlgHom_diagCoeffScaleOp,
    matrixExpFinsupp_apply]

/-- Action of `matrixShiftedDivPowOp` on $T^M$ for any shift $q \in \mathbb{Z}$. -/
theorem matrixShiftedDivPowOp_serreTateMonomial (R : Type*) [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) (shift : ℤ) (n : ℕ) (M : Matrix (Fin a) (Fin b) ℕ) :
    (matrixShiftedDivPowOp R a b i j shift n).val (serreTateMonomial R M) =
      (intBinom ((M i j : ℤ) - shift) n : R) • serreTateMonomial R M := by
  rw [torusDiag_apply_serreTateMonomial, matrixShiftedDivPowOp, diagEigenAlgHom_diagCoeffScaleOp,
    matrixExpFinsupp_apply]

/-- Chu-Vandermonde Leibniz product identity for `matrixDivPowOp`. -/
theorem matrixDivPowOp_mul (R : Type*) [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) (m : ℕ) (f g : MvPolynomial (Fin a × Fin b) R) :
    (matrixDivPowOp R a b i j m).val (f * g) = ∑ uv ∈ Finset.antidiagonal m,
      (matrixDivPowOp R a b i j uv.1).val f * (matrixDivPowOp R a b i j uv.2).val g := by
  ext t
  rw [matrixDivPowOp, coeff_diagCoeffScaleOp, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum,
    Finset.mul_sum]
  have hterm : ∀ xy ∈ Finset.antidiagonal t,
      ((t (i, j)).choose m : R) * (f.coeff xy.1 * g.coeff xy.2) =
        ∑ uv ∈ Finset.antidiagonal m, (((xy.1 (i, j)).choose uv.1 : R) * f.coeff xy.1) *
          (((xy.2 (i, j)).choose uv.2 : R) * g.coeff xy.2) := by
    intro xy hxy
    have hij : t (i, j) = xy.1 (i, j) + xy.2 (i, j) :=
      congrArg (fun s : (Fin a × Fin b) →₀ ℕ ↦ s (i, j)) (Finset.mem_antidiagonal.mp hxy).symm
    rw [hij, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  rw [matrixDivPowOp, matrixDivPowOp, coeff_diagCoeffScaleOp, coeff_diagCoeffScaleOp]

private theorem choose_add_mul_choose_right (r m n : ℕ) :
    (r + m).choose m * r.choose n = (m + n).choose m * (r + m).choose (m + n) := by
  have h := Nat.choose_mul (n := r + m) (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, mul_comm] at h
  exact h.symm

/-- Binomial composition law for `matrixDivPowOp` and `matrixShiftedDivPowOp`. -/
theorem matrixDivPowOp_mul_shifted_eq_choose_smul (R : Type*) [CommRing R]
    (a b : ℕ) (i : Fin a) (j : Fin b) (m n : ℕ) :
    matrixDivPowOp R a b i j m * matrixShiftedDivPowOp R a b i j (m : ℤ) n =
      (m + n).choose m • matrixDivPowOp R a b i j (m + n) := by
  refine torusDiag_ext_of_eigen fun s ↦ ?_
  rw [map_mul, map_nsmul, nsmul_eq_mul, matrixDivPowOp, matrixShiftedDivPowOp, matrixDivPowOp,
    diagEigenAlgHom_diagCoeffScaleOp, diagEigenAlgHom_diagCoeffScaleOp,
    diagEigenAlgHom_diagCoeffScaleOp]
  rcases lt_or_ge (s (i, j)) m with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : s (i, j) < m + n),
      Nat.cast_zero, zero_mul, mul_zero]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
    have hbin : intBinom ((s (i, j) : ℤ) - (m : ℤ)) n = (r.choose n : ℤ) := by
      rw [(by omega : (s (i, j) : ℤ) - (m : ℤ) = (r : ℤ)), ← Int.ofNat_eq_natCast, intBinom]
    rw [hbin, Int.cast_natCast, hr, Nat.add_comm m r]
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) (choose_add_mul_choose_right r m n)

/-- Division-free falling-factorial identity for `matrixDivPowOp`. -/
theorem factorial_smul_matrixDivPowOp (R : Type*) [CommRing R]
    (a b : ℕ) (i : Fin a) (j : Fin b) (m : ℕ) :
    (m.factorial : R) • matrixDivPowOp R a b i j m =
      Polynomial.aeval (thetaDiagOp R a b i j) (descPochhammer R m) := by
  refine torusDiag_ext_of_eigen fun s ↦ ?_
  have hcomp : (diagEigenAlgHom R a b s).comp (Polynomial.aeval (thetaDiagOp R a b i j)) =
      Polynomial.aeval (s (i, j) : R) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X, diagEigenAlgHom_thetaDiagOp]
  have hrhs : diagEigenAlgHom R a b s
      (Polynomial.aeval (thetaDiagOp R a b i j) (descPochhammer R m)) =
      (descPochhammer R m).eval (s (i, j) : R) := AlgHom.congr_fun hcomp (descPochhammer R m)
  rw [map_smul, smul_eq_mul, matrixDivPowOp, diagEigenAlgHom_diagCoeffScaleOp, hrhs,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- Rationalized falling-factorial formula for `matrixDivPowOp` over `[Field K] [CharZero K]`. -/
theorem matrixDivPowOp_eq_inv_factorial (K : Type*) [Field K] [CharZero K]
    (a b : ℕ) (i : Fin a) (j : Fin b) (m : ℕ) :
    matrixDivPowOp K a b i j m =
      ((m.factorial : K)⁻¹) • Polynomial.aeval (thetaDiagOp K a b i j) (descPochhammer K m) := by
  have hfac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← factorial_smul_matrixDivPowOp, smul_smul, inv_mul_cancel₀ hfac, one_smul]

/-- Functoriality of `matrixDivPowOp` under any ring homomorphism $\varphi : R \to+* S$. -/
theorem map_matrixDivPowOp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {a b : ℕ}
    (i : Fin a) (j : Fin b) (m : ℕ) (f : MvPolynomial (Fin a × Fin b) R) :
    MvPolynomial.map φ ((matrixDivPowOp R a b i j m).val f) =
      (matrixDivPowOp S a b i j m).val (MvPolynomial.map φ f) := by
  ext t
  rw [MvPolynomial.coeff_map, matrixDivPowOp, matrixDivPowOp, coeff_diagCoeffScaleOp,
    coeff_diagCoeffScaleOp, MvPolynomial.coeff_map, map_mul, map_natCast]

/-! ### 3. Slope-Zero Projection, Cayley-Capelli Identity, Schur Weights, and Eischen's Formula -/

/-- Directional Gauss-Manin operator along $\theta_{i, j}$ on the split de Rham module. -/
def gaussManinDirOp (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b) :
    ((Fin a → MvPolynomial (Fin a × Fin b) R) × (Fin b → MvPolynomial (Fin a × Fin b) R)) →ₗ[R]
      ((Fin a → MvPolynomial (Fin a × Fin b) R) × (Fin b → MvPolynomial (Fin a × Fin b) R)) where
  toFun uv := (fun k ↦ thetaEntryDeriv R a b i j (uv.1 k),
    fun l ↦ thetaEntryDeriv R a b i j (uv.2 l) + if l = j then uv.1 i else 0)
  map_add' uv₁ uv₂ := by
    refine Prod.ext (funext fun k ↦ (thetaEntryDeriv R a b i j).map_add (uv₁.1 k) (uv₂.1 k))
      (funext fun l ↦ ?_)
    change thetaEntryDeriv R a b i j (uv₁.2 l + uv₂.2 l) +
        (if l = j then uv₁.1 i + uv₂.1 i else 0) =
      (thetaEntryDeriv R a b i j (uv₁.2 l) + if l = j then uv₁.1 i else 0) +
        (thetaEntryDeriv R a b i j (uv₂.2 l) + if l = j then uv₂.1 i else 0)
    rw [(thetaEntryDeriv R a b i j).map_add]
    split_ifs
    · ring
    · ring
  map_smul' c uv := by
    refine Prod.ext (funext fun k ↦ (thetaEntryDeriv R a b i j).map_smul c (uv.1 k))
      (funext fun l ↦ ?_)
    change thetaEntryDeriv R a b i j (c • uv.2 l) + (if l = j then c • uv.1 i else 0) =
      c • (thetaEntryDeriv R a b i j (uv.2 l) + if l = j then uv.1 i else 0)
    rw [(thetaEntryDeriv R a b i j).map_smul, smul_add]
    split_ifs
    · rfl
    · rw [smul_zero]

/-- Projection onto the Hodge piece $\omega_A$ along the horizontal unit-root complement. -/
def unitRootHodgeProj (R : Type*) [CommRing R] (a b : ℕ) :
    ((Fin a → MvPolynomial (Fin a × Fin b) R) × (Fin b → MvPolynomial (Fin a × Fin b) R)) →ₗ[R]
      (Fin a → MvPolynomial (Fin a × Fin b) R) :=
  LinearMap.fst R _ _

/-- Projecting `gaussManinDirOp` onto $\omega_A$ recovers `thetaEntryDeriv`. -/
theorem unitRootHodgeProj_gaussManinDirOp (R : Type*) [CommRing R] (a b : ℕ)
    (i : Fin a) (j : Fin b) (u : Fin a → MvPolynomial (Fin a × Fin b) R)
    (v : Fin b → MvPolynomial (Fin a × Fin b) R) (k : Fin a) :
    unitRootHodgeProj R a b (gaussManinDirOp R a b i j (u, v)) k =
      thetaEntryDeriv R a b i j (u k) := rfl

/-- Horizontality of the unit-root complement $(0, v)$ under `gaussManinDirOp`. -/
theorem gaussManinDirOp_unitRoot_horizontal (R : Type*) [CommRing R] (a b : ℕ)
    (i : Fin a) (j : Fin b) (v : Fin b → MvPolynomial (Fin a × Fin b) R) :
    gaussManinDirOp R a b i j (0, v) = (0, fun l ↦ thetaEntryDeriv R a b i j (v l)) :=
  Prod.ext (funext fun _ ↦ by simp [gaussManinDirOp]) (funext fun _ ↦ by simp [gaussManinDirOp])

/-- Kodaira-Spencer pairing extraction on pure Hodge sections $(u, 0)$. -/
theorem gaussManinDirOp_kodairaSpencer_pairing (R : Type*) [CommRing R] (a b : ℕ)
    (i : Fin a) (j : Fin b) (u : Fin a → MvPolynomial (Fin a × Fin b) R) :
    (gaussManinDirOp R a b i j (u, 0)).2 j = u i := by
  simp [gaussManinDirOp]

/-- Coordinate determinant polynomial $\Delta_2 = X_{0, 0} X_{1, 1} - X_{0, 1} X_{1, 0}$. -/
def coordDetTwo (R : Type*) [CommRing R] : MvPolynomial (Fin 2 × Fin 2) R :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- Cayley differential operator $\Omega_\partial = \partial_{0, 0} \partial_{1, 1} -
\partial_{0, 1} \partial_{1, 0}$. -/
def cayleyPderivDetOp (R : Type*) [CommRing R] : Module.End R (MvPolynomial (Fin 2 × Fin 2) R) :=
  (MvPolynomial.pderiv (0, 0)).toLinearMap * (MvPolynomial.pderiv (1, 1)).toLinearMap -
    (MvPolynomial.pderiv (0, 1)).toLinearMap * (MvPolynomial.pderiv (1, 0)).toLinearMap

private theorem pderiv_coordDetTwo (R : Type*) [CommRing R] :
    MvPolynomial.pderiv (0, 0) (coordDetTwo R) = MvPolynomial.X (1, 1) ∧
    MvPolynomial.pderiv (1, 1) (coordDetTwo R) = MvPolynomial.X (0, 0) ∧
    MvPolynomial.pderiv (0, 1) (coordDetTwo R) = -MvPolynomial.X (1, 0) ∧
    MvPolynomial.pderiv (1, 0) (coordDetTwo R) = -MvPolynomial.X (0, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [coordDetTwo,
      MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0)),
      MvPolynomial.pderiv_X_of_ne (by decide : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0)),
      MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0))]
  · simp [coordDetTwo,
      MvPolynomial.pderiv_X_of_ne (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1)),
      MvPolynomial.pderiv_X_of_ne (by decide : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 1)),
      MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (0 : Fin 2)) ≠ (1, 1))]
  · simp [coordDetTwo,
      MvPolynomial.pderiv_X_of_ne (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (0, 1)),
      MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 1)),
      MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 1))]
  · simp [coordDetTwo,
      MvPolynomial.pderiv_X_of_ne (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 0)),
      MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (1, 0)),
      MvPolynomial.pderiv_X_of_ne (by decide : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0))]

/-- Exact $2 \times 2$ Cayley polynomial identity $\Omega_\partial(\Delta_2^{n + 1}) =
(n + 1)(n + 2) \Delta_2^n$ over any commutative ring $R$. -/
theorem cayleyPderivDetOp_coordDetTwo_pow (R : Type*) [CommRing R] (n : ℕ) :
    cayleyPderivDetOp R (coordDetTwo R ^ (n + 1)) =
      (((n + 1) * (n + 2) : ℕ) : R) • (coordDetTwo R ^ n) := by
  obtain ⟨hp00, hp11, hp01, hp10⟩ := pderiv_coordDetTwo R
  cases n with
  | zero =>
    rw [zero_add, pow_one, pow_zero, cayleyPderivDetOp, LinearMap.sub_apply, end_mul_apply,
      end_mul_apply, Derivation.coeFn_coe, Derivation.coeFn_coe, Derivation.coeFn_coe,
      Derivation.coeFn_coe, hp11, hp10, map_neg, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_self, Algebra.smul_def, map_natCast]
    norm_num
  | succ m =>
    have ht1 : MvPolynomial.pderiv (0, 0) (MvPolynomial.pderiv (1, 1)
        (coordDetTwo R ^ (m + 1 + 1))) = (m + 1 + 1 : MvPolynomial (Fin 2 × Fin 2) R) *
          ((m + 1 : MvPolynomial (Fin 2 × Fin 2) R) * coordDetTwo R ^ m *
            MvPolynomial.X (1, 1)) * MvPolynomial.X (0, 0) +
          (m + 1 + 1 : MvPolynomial (Fin 2 × Fin 2) R) * coordDetTwo R ^ (m + 1) := by
      rw [MvPolynomial.pderiv_pow, hp11, Nat.add_sub_cancel, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.pderiv_mul, Derivation.map_natCast,
        zero_mul, zero_add, MvPolynomial.pderiv_pow, hp00, Nat.add_sub_cancel]
      push_cast
      ring
    have ht2 : MvPolynomial.pderiv (0, 1) (MvPolynomial.pderiv (1, 0)
        (coordDetTwo R ^ (m + 1 + 1))) = (m + 1 + 1 : MvPolynomial (Fin 2 × Fin 2) R) *
          ((m + 1 : MvPolynomial (Fin 2 × Fin 2) R) * coordDetTwo R ^ m *
            (-MvPolynomial.X (1, 0))) * (-MvPolynomial.X (0, 1)) -
          (m + 1 + 1 : MvPolynomial (Fin 2 × Fin 2) R) * coordDetTwo R ^ (m + 1) := by
      rw [MvPolynomial.pderiv_pow, hp10, Nat.add_sub_cancel, MvPolynomial.pderiv_mul, map_neg,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_mul, Derivation.map_natCast, zero_mul,
        zero_add, MvPolynomial.pderiv_pow, hp01, Nat.add_sub_cancel]
      push_cast
      ring
    rw [cayleyPderivDetOp, LinearMap.sub_apply, end_mul_apply, end_mul_apply,
      Derivation.coeFn_coe, Derivation.coeFn_coe, Derivation.coeFn_coe, Derivation.coeFn_coe,
      ht1, ht2, Algebra.smul_def, map_natCast]
    have hdet_def : MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) = coordDetTwo R := rfl
    push_cast
    linear_combination ((m + 1 + 1 : MvPolynomial (Fin 2 × Fin 2) R) *
      (m + 1 : MvPolynomial (Fin 2 × Fin 2) R) * coordDetTwo R ^ m) * hdet_def

/-- Row-polarization derivation $E_{i, k} = \sum_j X_{i, j} \partial_{k, j}$. -/
def rowPolarDeriv (R : Type*) [CommRing R] (a b : ℕ) (i k : Fin a) :
    Derivation R (MvPolynomial (Fin a × Fin b) R) (MvPolynomial (Fin a × Fin b) R) :=
  ∑ j : Fin b,
    (MvPolynomial.X (i, j) : MvPolynomial (Fin a × Fin b) R) • MvPolynomial.pderiv (k, j)

private theorem rowPolarDeriv_two_apply (R : Type*) [CommRing R] (i k : Fin 2)
    (f : MvPolynomial (Fin 2 × Fin 2) R) :
    rowPolarDeriv R 2 2 i k f = MvPolynomial.X (i, 0) * MvPolynomial.pderiv (k, 0) f +
      MvPolynomial.X (i, 1) * MvPolynomial.pderiv (k, 1) f := by
  unfold rowPolarDeriv
  rw [Fin.sum_univ_two, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- Action of `rowPolarDeriv` on $\Delta_2$. -/
theorem rowPolarDeriv_coordDetTwo (R : Type*) [CommRing R] :
    rowPolarDeriv R 2 2 0 0 (coordDetTwo R) = coordDetTwo R ∧
      rowPolarDeriv R 2 2 0 1 (coordDetTwo R) = 0 := by
  obtain ⟨hp00, hp11, hp01, hp10⟩ := pderiv_coordDetTwo R
  refine ⟨?_, ?_⟩
  · rw [rowPolarDeriv_two_apply, hp00, hp01, coordDetTwo]
    ring
  · rw [rowPolarDeriv_two_apply, hp10, hp11]
    ring

/-- Capelli determinant operator $C_2 = E_{0, 0} (E_{1, 1} + 1) - E_{0, 1} E_{1, 0}$. -/
def capelliDetOp (R : Type*) [CommRing R] : Module.End R (MvPolynomial (Fin 2 × Fin 2) R) :=
  (rowPolarDeriv R 2 2 0 0).toLinearMap * ((rowPolarDeriv R 2 2 1 1).toLinearMap + 1) -
    (rowPolarDeriv R 2 2 0 1).toLinearMap * (rowPolarDeriv R 2 2 1 0).toLinearMap

/-- Unshifted polarization determinant $E_{0, 0} E_{1, 1} - E_{0, 1} E_{1, 0}$. -/
def unshiftedPolarDetOp (R : Type*) [CommRing R] : Module.End R (MvPolynomial (Fin 2 × Fin 2) R) :=
  (rowPolarDeriv R 2 2 0 0).toLinearMap * (rowPolarDeriv R 2 2 1 1).toLinearMap -
    (rowPolarDeriv R 2 2 0 1).toLinearMap * (rowPolarDeriv R 2 2 1 0).toLinearMap

/-- Full $2 \times 2$ Capelli operator identity $C_2(f) = \Delta_2 \cdot \Omega_\partial(f)$. -/
theorem capelliDetOp_eq_coordDetTwo_mul_cayley (R : Type*) [CommRing R]
    (f : MvPolynomial (Fin 2 × Fin 2) R) :
    capelliDetOp R f = coordDetTwo R * cayleyPderivDetOp R f := by
  change rowPolarDeriv R 2 2 0 0 (rowPolarDeriv R 2 2 1 1 f + f) -
      rowPolarDeriv R 2 2 0 1 (rowPolarDeriv R 2 2 1 0 f) =
    coordDetTwo R * (MvPolynomial.pderiv (0, 0) (MvPolynomial.pderiv (1, 1) f) -
      MvPolynomial.pderiv (0, 1) (MvPolynomial.pderiv (1, 0) f))
  simp only [coordDetTwo, rowPolarDeriv_two_apply, map_add, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0)),
    MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0)),
    MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 1)),
    MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 1)),
    MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (1, 0)),
    MvPolynomial.pderiv_X_of_ne (by decide : ((1 : Fin 2), (0 : Fin 2)) ≠ (1, 1))]
  rw [MvPolynomial.pderiv_comm (1, 0) (0, 0) f, MvPolynomial.pderiv_comm (1, 0) (0, 1) f,
    MvPolynomial.pderiv_comm (1, 1) (0, 0) f, MvPolynomial.pderiv_comm (1, 1) (0, 1) f]
  ring

/-- Eigenvalue formula $C_2(\Delta_2^n) = n (n + 1) \Delta_2^n$ for Capelli's operator. -/
theorem capelliDetOp_coordDetTwo_pow (R : Type*) [CommRing R] (n : ℕ) :
    capelliDetOp R (coordDetTwo R ^ n) = ((n * (n + 1) : ℕ) : R) • (coordDetTwo R ^ n) := by
  rw [capelliDetOp_eq_coordDetTwo_mul_cayley]
  cases n with
  | zero => simp [cayleyPderivDetOp]
  | succ k => rw [cayleyPderivDetOp_coordDetTwo_pow, mul_smul_comm, pow_succ']

/-- Action of `unshiftedPolarDetOp` on $\Delta_2$, giving eigenvalue $1$ instead of $2$. -/
theorem unshiftedPolarDetOp_coordDetTwo (R : Type*) [CommRing R] :
    unshiftedPolarDetOp R (coordDetTwo R) = coordDetTwo R := by
  have hrel : capelliDetOp R (coordDetTwo R) =
      unshiftedPolarDetOp R (coordDetTwo R) + rowPolarDeriv R 2 2 0 0 (coordDetTwo R) := by
    simp only [capelliDetOp, unshiftedPolarDetOp, LinearMap.sub_apply, end_mul_apply,
      LinearMap.add_apply, end_one_apply, Derivation.coeFn_coe, map_add]
    ring
  have hcap := capelliDetOp_coordDetTwo_pow R 1
  rw [pow_one, hrel, (rowPolarDeriv_coordDetTwo R).1] at hcap
  have htwo : ((1 * (1 + 1) : ℕ) : R) • coordDetTwo R = coordDetTwo R + coordDetTwo R := by
    norm_num [two_smul]
  rw [htwo] at hcap
  exact add_right_cancel hcap

/-- Algebraic $\mathrm{GL}_a \times \mathrm{GL}_b$ unitary Schur and parallel weight. -/
structure UnitaryWeight (R : Type*) [CommRing R] (a b : ℕ) where
  /-- Dominant holomorphic row-shift weight vector on $\mathrm{GL}_a$. -/
  holoRowShift : Fin a → R
  /-- Conjugate antiholomorphic column-shift weight vector on $\mathrm{GL}_b$. -/
  antiColShift : Fin b → R
  /-- Central determinant parallel weight scalar. -/
  detWeight : R

/-- Extensionality for `UnitaryWeight`. -/
@[scoped ext]
theorem unitaryWeight_ext {R : Type*} [CommRing R] {a b : ℕ} {w₁ w₂ : UnitaryWeight R a b}
    (hrow : w₁.holoRowShift = w₂.holoRowShift) (hcol : w₁.antiColShift = w₂.antiColShift)
    (hdet : w₁.detWeight = w₂.detWeight) : w₁ = w₂ := by
  rcases w₁ with ⟨_, _, _⟩
  rcases w₂ with ⟨_, _, _⟩
  congr

/-- Parallel determinant shift of a `UnitaryWeight` by $d$ steps. -/
def shiftUnitaryWeight {R : Type*} [CommRing R] {a b : ℕ}
    (w : UnitaryWeight R a b) (d : ℕ) : UnitaryWeight R a b :=
  ⟨w.holoRowShift, w.antiColShift, w.detWeight + (d : R)⟩

/-- Total scalar trace weight aggregating `detWeight`, `holoRowShift`, and `antiColShift`. -/
def totalUnitaryWeight {R : Type*} [CommRing R] {a b : ℕ} (w : UnitaryWeight R a b) : R :=
  w.detWeight + (∑ i : Fin a, w.holoRowShift i) + (∑ j : Fin b, w.antiColShift j)

/-- Shifting a `UnitaryWeight` by $d$ increments `totalUnitaryWeight` by $d$. -/
theorem totalUnitaryWeight_shift {R : Type*} [CommRing R] {a b : ℕ}
    (w : UnitaryWeight R a b) (d : ℕ) :
    totalUnitaryWeight (shiftUnitaryWeight w d) = totalUnitaryWeight w + (d : R) := by
  unfold totalUnitaryWeight shiftUnitaryWeight
  ring

/-- Katz-Maass-Shimura scalar-shifted $d$-fold iterated operator. -/
def katzScalarIteratedOp {R : Type*} [CommRing R] {a b : ℕ}
    (L : Module.End R (MvPolynomial (Fin a × Fin b) R)) (κ : R) (d : ℕ) :
    Module.End R (MvPolynomial (Fin a × Fin b) R) :=
  Polynomial.aeval L ((ascPochhammer R d).comp (Polynomial.X + Polynomial.C κ))

/-- Cocycle semigroup law for `katzScalarIteratedOp`. -/
theorem katzScalarIteratedOp_add {R : Type*} [CommRing R] {a b : ℕ}
    (L : Module.End R (MvPolynomial (Fin a × Fin b) R)) (κ : R) (d₁ d₂ : ℕ) :
    katzScalarIteratedOp L (κ + (d₁ : R)) d₂ * katzScalarIteratedOp L κ d₁ =
      katzScalarIteratedOp L κ (d₁ + d₂) := by
  unfold katzScalarIteratedOp
  rw [← map_mul]
  congr 1
  have hcomp : ((ascPochhammer R d₂).comp (Polynomial.X + (d₁ : Polynomial R))).comp
      (Polynomial.X + Polynomial.C κ) =
      (ascPochhammer R d₂).comp (Polynomial.X + Polynomial.C (κ + (d₁ : R))) := by
    rw [Polynomial.comp_assoc]
    congr 1
    simp [map_add, add_assoc]
  rw [← hcomp, ← Polynomial.mul_comp, mul_comm, ascPochhammer_mul]

/-- Weight-shifted $n \times n$ Serre-Tate operator matrix $\Theta^{(w, r)}$. -/
def eischenShiftedThetaMatrix {R : Type*} [CommRing R] {n : ℕ}
    (w : UnitaryWeight R n n) (r : ℕ) : Matrix (Fin n) (Fin n) (torusDiagSubalgebra R n n) :=
  Matrix.of fun i j ↦ thetaDiagOp R n n i j + if i = j then
    algebraMap R (torusDiagSubalgebra R n n)
      (w.detWeight + w.holoRowShift i + w.antiColShift j + (r : R)) else 0

/-- Eischen's rank-$n$ iterated Gauss-Manin determinant operator $D_w^{(d)}$. -/
def eischenIteratedOp {R : Type*} [CommRing R] {n : ℕ}
    (w : UnitaryWeight R n n) (d : ℕ) : torusDiagSubalgebra R n n :=
  ∏ r ∈ Finset.range d, (eischenShiftedThetaMatrix w r).det

/-- Single-step specialization of `eischenIteratedOp` at $d = 1$. -/
theorem eischenIteratedOp_one {R : Type*} [CommRing R] {n : ℕ} (w : UnitaryWeight R n n) :
    eischenIteratedOp w 1 = (eischenShiftedThetaMatrix w 0).det := by
  simp [eischenIteratedOp]

/-- Eischen's multivariate polynomial symbol $P_{w, d}(X) \in R[X_{i, j}]$. -/
def eischenSymbolPoly {R : Type*} [CommRing R] {n : ℕ}
    (w : UnitaryWeight R n n) (d : ℕ) : MvPolynomial (Fin n × Fin n) R :=
  ∏ r ∈ Finset.range d, (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (i, j) +
    if i = j then MvPolynomial.C (w.detWeight + w.holoRowShift i + w.antiColShift j + (r : R))
    else 0).det

/-- Weight-shifted scalar exponent matrix $M + \mathrm{diag}(w + r)$ at step $r$. -/
def eischenShiftedModeMatrix {R : Type*} [CommRing R] {n : ℕ}
    (w : UnitaryWeight R n n) (M : Matrix (Fin n) (Fin n) ℕ) (r : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (M i j : R) +
    if i = j then w.detWeight + w.holoRowShift i + w.antiColShift j + (r : R) else 0

/-- Eischen's Theorem 8.3 (Operator Polynomial Identity). -/
theorem aeval_eischenSymbolPoly {R : Type*} [CommRing R] {n : ℕ}
    (w : UnitaryWeight R n n) (d : ℕ) :
    MvPolynomial.aeval (fun p : Fin n × Fin n ↦ thetaDiagOp R n n p.1 p.2)
        (eischenSymbolPoly w d) = eischenIteratedOp w d := by
  rw [eischenSymbolPoly, eischenIteratedOp, map_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  let φ : MvPolynomial (Fin n × Fin n) R →ₐ[R] torusDiagSubalgebra R n n :=
    MvPolynomial.aeval (fun p : Fin n × Fin n ↦ thetaDiagOp R n n p.1 p.2)
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j) +
      if i = j then MvPolynomial.C (w.detWeight + w.holoRowShift i + w.antiColShift j + (r : R))
      else 0
  change φ.toRingHom A.det = (eischenShiftedThetaMatrix w r).det
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [A, eischenShiftedThetaMatrix, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [map_add]
  congr 1
  · exact MvPolynomial.aeval_X (fun p : Fin n × Fin n ↦ thetaDiagOp R n n p.1 p.2) (i, j)
  · split_ifs
    · rw [← MvPolynomial.algebraMap_eq]
      exact φ.commutes _
    · exact map_zero _

/-- Eischen's Theorem 8.3 (Character Mode Formula) for `eischenIteratedOp w d` on $T^M$. -/
theorem eischenIteratedOp_serreTateMonomial {R : Type*} [CommRing R] {n : ℕ}
    (w : UnitaryWeight R n n) (d : ℕ) (M : Matrix (Fin n) (Fin n) ℕ) :
    (eischenIteratedOp w d).val (serreTateMonomial R M) =
      (∏ r ∈ Finset.range d, (eischenShiftedModeMatrix w M r).det) • serreTateMonomial R M := by
  rw [torusDiag_apply_serreTateMonomial]
  congr 1
  rw [eischenIteratedOp, map_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  let χ := diagEigenAlgHom R n n (matrixExpFinsupp M)
  change χ.toRingHom (eischenShiftedThetaMatrix w r).det = (eischenShiftedModeMatrix w M r).det
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [χ, eischenShiftedThetaMatrix, eischenShiftedModeMatrix, Matrix.of_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [map_add, diagEigenAlgHom_thetaDiagOp, matrixExpFinsupp_apply]
  congr 1
  split_ifs
  · exact AlgHom.commutes (diagEigenAlgHom R n n (matrixExpFinsupp M)) _
  · exact map_zero _

/-- Weight-shift cocycle composition law for `eischenIteratedOp`. -/
theorem eischenIteratedOp_add {R : Type*} [CommRing R] {n : ℕ}
    (w : UnitaryWeight R n n) (d₁ d₂ : ℕ) :
    eischenIteratedOp w (d₁ + d₂) =
      eischenIteratedOp (shiftUnitaryWeight w d₁) d₂ * eischenIteratedOp w d₁ := by
  rw [eischenIteratedOp, eischenIteratedOp, eischenIteratedOp, Finset.prod_range_add, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [eischenShiftedThetaMatrix, shiftUnitaryWeight, Matrix.of_apply]
  congr 1
  split_ifs
  · refine congrArg (algebraMap R (torusDiagSubalgebra R n n)) ?_
    push_cast
    ring
  · rfl

/-- Kodaira-Spencer period-twisted PEL iterated differential operator specification. -/
structure PelJetOperator (R : Type*) [CommRing R] (a b : ℕ) where
  /-- Underlying $\mathrm{GL}_a \times \mathrm{GL}_b$ unitary weight. -/
  weight : UnitaryWeight R a b
  /-- Kodaira-Spencer period/coupling matrix scaling each Serre-Tate entry $\theta_{i, j}$. -/
  ksPeriod : Matrix (Fin a) (Fin b) R
  /-- Number of iterated Gauss-Manin determinant steps. -/
  iterOrder : ℕ

/-- Extensionality for `PelJetOperator`. -/
@[scoped ext]
theorem pelJetOperator_ext {R : Type*} [CommRing R] {a b : ℕ} {P₁ P₂ : PelJetOperator R a b}
    (hw : P₁.weight = P₂.weight) (hks : P₁.ksPeriod = P₂.ksPeriod)
    (hord : P₁.iterOrder = P₂.iterOrder) : P₁ = P₂ := by
  rcases P₁ with ⟨_, _, _⟩
  rcases P₂ with ⟨_, _, _⟩
  congr

/-- Iterated $m \times m$ minor Serre-Tate differential operator attached to `PelJetOperator`. -/
def evalPelMinorJetOp {R : Type*} [CommRing R] {a b m : ℕ}
    (P : PelJetOperator R a b) (rowIdx : Fin m → Fin a) (colIdx : Fin m → Fin b) :
    torusDiagSubalgebra R a b :=
  ∏ r ∈ Finset.range P.iterOrder, (Matrix.of fun u v : Fin m ↦
    algebraMap R (torusDiagSubalgebra R a b) (P.ksPeriod (rowIdx u) (colIdx v)) *
      thetaDiagOp R a b (rowIdx u) (colIdx v) + if u = v then
        algebraMap R (torusDiagSubalgebra R a b) (P.weight.detWeight +
          P.weight.holoRowShift (rowIdx u) + P.weight.antiColShift (colIdx v) + (r : R))
      else 0).det

/-- Scalar $m \times m$ minor eigenvalue matrix at step $r$ for `evalPelMinorJetOp` on $T^M$. -/
def pelMinorModeMatrix {R : Type*} [CommRing R] {a b m : ℕ} (P : PelJetOperator R a b)
    (rowIdx : Fin m → Fin a) (colIdx : Fin m → Fin b) (M : Matrix (Fin a) (Fin b) ℕ) (r : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun u v : Fin m ↦ P.ksPeriod (rowIdx u) (colIdx v) * (M (rowIdx u) (colIdx v) : R) +
    if u = v then P.weight.detWeight + P.weight.holoRowShift (rowIdx u) +
      P.weight.antiColShift (colIdx v) + (r : R) else 0

/-- Diagonal character-mode formula for `evalPelMinorJetOp` in arbitrary signature $(a, b)$. -/
theorem evalPelMinorJetOp_serreTateMonomial {R : Type*} [CommRing R] {a b m : ℕ}
    (P : PelJetOperator R a b) (rowIdx : Fin m → Fin a) (colIdx : Fin m → Fin b)
    (M : Matrix (Fin a) (Fin b) ℕ) :
    (evalPelMinorJetOp P rowIdx colIdx).val (serreTateMonomial R M) =
      (∏ r ∈ Finset.range P.iterOrder,
        (pelMinorModeMatrix P rowIdx colIdx M r).det) • serreTateMonomial R M := by
  rw [torusDiag_apply_serreTateMonomial]
  congr 1
  rw [evalPelMinorJetOp, map_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  let χ := diagEigenAlgHom R a b (matrixExpFinsupp M)
  let B : Matrix (Fin m) (Fin m) (torusDiagSubalgebra R a b) := Matrix.of fun u v ↦
    algebraMap R (torusDiagSubalgebra R a b) (P.ksPeriod (rowIdx u) (colIdx v)) *
      thetaDiagOp R a b (rowIdx u) (colIdx v) + if u = v then
        algebraMap R (torusDiagSubalgebra R a b) (P.weight.detWeight +
          P.weight.holoRowShift (rowIdx u) + P.weight.antiColShift (colIdx v) + (r : R))
      else 0
  change χ.toRingHom B.det = (pelMinorModeMatrix P rowIdx colIdx M r).det
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun u v ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [χ, B, pelMinorModeMatrix, Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [map_add, map_mul, AlgHom.commutes, diagEigenAlgHom_thetaDiagOp, matrixExpFinsupp_apply]
  congr 1
  split_ifs
  · exact AlgHom.commutes (diagEigenAlgHom R a b (matrixExpFinsupp M)) _
  · exact map_zero _

/-- Kodaira-Spencer matrix-product determinant operator $\det(C \cdot \Theta)^d$. -/
def ksTwistedSquareDetOp {R : Type*} [CommRing R] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) R) (d : ℕ) : torusDiagSubalgebra R n n :=
  ((C.map (algebraMap R (torusDiagSubalgebra R n n)) *
    Matrix.of (fun i j : Fin n ↦ thetaDiagOp R n n i j)).det) ^ d

/-- Period-determinant factorization for `ksTwistedSquareDetOp` on $T^M$. -/
theorem ksTwistedSquareDetOp_serreTateMonomial {R : Type*} [CommRing R] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) R) (d : ℕ) (M : Matrix (Fin n) (Fin n) ℕ) :
    (ksTwistedSquareDetOp C d).val (serreTateMonomial R M) =
      ((C.det ^ d) * ((M.map (Nat.cast : ℕ → R)).det ^ d)) • serreTateMonomial R M := by
  rw [torusDiag_apply_serreTateMonomial]
  congr 1
  rw [ksTwistedSquareDetOp, map_pow, Matrix.det_mul, map_mul, mul_pow]
  let χ := diagEigenAlgHom R n n (matrixExpFinsupp M)
  congr 1
  · congr 1
    change χ.toRingHom (C.map (algebraMap R (torusDiagSubalgebra R n n))).det = C.det
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      exact χ.commutes (C i j))
  · congr 1
    change χ.toRingHom (Matrix.of fun i j : Fin n ↦ thetaDiagOp R n n i j).det =
      (M.map (Nat.cast : ℕ → R)).det
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      change χ (thetaDiagOp R n n i j) = (M i j : R)
      rw [diagEigenAlgHom_thetaDiagOp, matrixExpFinsupp_apply])

/-! ### 4. $p$-Adic Depletion Projectors and Kummer-Euler-Fermat Jet Congruences -/

/-- The $(i, j)$-th $p$-depletion projector $\Pi^{(p)}_{i, j} = \theta_{i, j}^{p - 1}$. -/
def pDepletionProjector (p a b : ℕ) (i : Fin a) (j : Fin b) : torusDiagSubalgebra (ZMod p) a b :=
  thetaDiagOp (ZMod p) a b i j ^ (p - 1)

/-- `pDepletionProjector` fixes every $p$-depleted mode (`Nat.Coprime (M i j) p`) modulo $p$. -/
theorem pDepletionProjector_of_coprime {p a b : ℕ} [Fact (Nat.Prime p)] (i : Fin a) (j : Fin b)
    {M : Matrix (Fin a) (Fin b) ℕ} (hcop : Nat.Coprime (M i j) p) :
    (pDepletionProjector p a b i j).val (serreTateMonomial (ZMod p) M) =
      serreTateMonomial (ZMod p) M := by
  rw [torusDiag_apply_serreTateMonomial, pDepletionProjector, map_pow,
    diagEigenAlgHom_thetaDiagOp, matrixExpFinsupp_apply]
  have hp : Nat.Prime p := Fact.out
  have hndvd : ¬ p ∣ M i j := hp.coprime_iff_not_dvd.mp hcop.symm
  have hne : (M i j : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [ZMod.pow_card_sub_one_eq_one hne, one_smul]

/-- `pDepletionProjector` annihilates every mode divisible by $p$ modulo $p$. -/
theorem pDepletionProjector_of_dvd {p a b : ℕ} [Fact (Nat.Prime p)] (i : Fin a) (j : Fin b)
    {M : Matrix (Fin a) (Fin b) ℕ} (hdvd : p ∣ M i j) :
    (pDepletionProjector p a b i j).val (serreTateMonomial (ZMod p) M) = 0 := by
  rw [torusDiag_apply_serreTateMonomial, pDepletionProjector, map_pow,
    diagEigenAlgHom_thetaDiagOp, matrixExpFinsupp_apply]
  have hp : Nat.Prime p := Fact.out
  rw [(ZMod.natCast_eq_zero_iff (M i j) p).mpr hdvd,
    zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_smul]

/-- Idempotence $\Pi^{(p)}_{i, j} \cdot \Pi^{(p)}_{i, j} = \Pi^{(p)}_{i, j}$. -/
theorem pDepletionProjector_idempotent (p a b : ℕ) [Fact (Nat.Prime p)] (i : Fin a) (j : Fin b) :
    pDepletionProjector p a b i j * pDepletionProjector p a b i j =
      pDepletionProjector p a b i j := by
  refine torusDiag_ext_of_eigen fun s ↦ ?_
  rw [map_mul, pDepletionProjector, map_pow, diagEigenAlgHom_thetaDiagOp]
  by_cases hne : (s (i, j) : ZMod p) = 0
  · have hp : Nat.Prime p := Fact.out
    rw [hne, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_mul]
  · rw [ZMod.pow_card_sub_one_eq_one hne, one_mul]

/-- $p$-Adic Kummer congruence on $p$-depleted modes for every $d \in \mathbb{N}$. -/
theorem kummer_congruence_depleted_mode_mod_prime {p a b : ℕ} [Fact (Nat.Prime p)]
    (i : Fin a) (j : Fin b) (d : ℕ) {M : Matrix (Fin a) (Fin b) ℕ} (hcop : Nat.Coprime (M i j) p) :
    ((thetaEntryDeriv (ZMod p) a b i j).toLinearMap ^ (d + (p - 1)))
        (serreTateMonomial (ZMod p) M) =
      ((thetaEntryDeriv (ZMod p) a b i j).toLinearMap ^ d) (serreTateMonomial (ZMod p) M) := by
  rw [pow_add, end_mul_apply]
  change ((thetaEntryDeriv (ZMod p) a b i j).toLinearMap ^ d)
      ((pDepletionProjector p a b i j).val (serreTateMonomial (ZMod p) M)) = _
  rw [pDepletionProjector_of_coprime i j hcop]

/-- Global mod-$p$ Kummer congruence for positive iteration order $d \ge 1$. -/
theorem kummer_congruence_all_poly_mod_prime {p a b : ℕ} [Fact (Nat.Prime p)]
    (i : Fin a) (j : Fin b) {d : ℕ} (hd : 1 ≤ d) (f : MvPolynomial (Fin a × Fin b) (ZMod p)) :
    ((thetaEntryDeriv (ZMod p) a b i j).toLinearMap ^ (d + (p - 1))) f =
      ((thetaEntryDeriv (ZMod p) a b i j).toLinearMap ^ d) f := by
  have hop : thetaDiagOp (ZMod p) a b i j ^ (d + (p - 1)) = thetaDiagOp (ZMod p) a b i j ^ d := by
    refine torusDiag_ext_of_eigen fun s ↦ ?_
    rw [map_pow, map_pow, diagEigenAlgHom_thetaDiagOp]
    by_cases hne : (s (i, j) : ZMod p) = 0
    · rw [hne, zero_pow (by omega : d + (p - 1) ≠ 0), zero_pow (by omega : d ≠ 0)]
    · rw [pow_add, ZMod.pow_card_sub_one_eq_one hne, mul_one]
  exact congrArg (fun L : torusDiagSubalgebra (ZMod p) a b ↦ L.val f) hop

/-- Prime-power Euler-Fermat congruence modulo $p^r$ on $p$-depleted modes. -/
theorem euler_fermat_depleted_mode_prime_pow {p r a b : ℕ} [Fact (Nat.Prime p)]
    (i : Fin a) (j : Fin b) (d : ℕ) {M : Matrix (Fin a) (Fin b) ℕ} (hcop : Nat.Coprime (M i j) p) :
    ((thetaEntryDeriv (ZMod (p ^ r)) a b i j).toLinearMap ^ (d + Nat.totient (p ^ r)))
        (serreTateMonomial (ZMod (p ^ r)) M) =
      ((thetaEntryDeriv (ZMod (p ^ r)) a b i j).toLinearMap ^ d)
        (serreTateMonomial (ZMod (p ^ r)) M) := by
  change ((thetaDiagOp (ZMod (p ^ r)) a b i j ^ (d + Nat.totient (p ^ r))).val)
      (serreTateMonomial (ZMod (p ^ r)) M) =
    ((thetaDiagOp (ZMod (p ^ r)) a b i j ^ d).val) (serreTateMonomial (ZMod (p ^ r)) M)
  rw [torusDiag_apply_serreTateMonomial, torusDiag_apply_serreTateMonomial, map_pow, map_pow,
    diagEigenAlgHom_thetaDiagOp, matrixExpFinsupp_apply]
  congr 1
  let u : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime (M i j) (hcop.pow_right r)
  have hu_pow : u ^ Nat.totient (p ^ r) = 1 :=
    ZMod.card_units_eq_totient (p ^ r) ▸ pow_card_eq_one
  have hval : ((M i j : ZMod (p ^ r)) ^ Nat.totient (p ^ r)) = 1 := by
    rw [← ZMod.coe_unitOfCoprime (M i j) (hcop.pow_right r), ← Units.val_pow_eq_pow_val,
      hu_pow, Units.val_one]
  rw [pow_add, hval, mul_one]

/-! ### 5. Closed Ground Realizations and Hypothesis-Sharpness Counterexamples -/

/-- Closed ground `UnitaryWeight` realization in split signature $(2, 2)$ over $\mathbb{Z}$. -/
def unitaryWeightSplitTwoInt : UnitaryWeight ℤ 2 2 := ⟨![2, 1], ![1, 0], 3⟩

/-- Closed ground `UnitaryWeight` realization in signature $(3, 2)$ over $\mathbb{Q}$. -/
def unitaryWeightRectThreeTwoRat : UnitaryWeight ℚ 3 2 := ⟨![3 / 2, 1 / 2, 0], ![1, 1 / 2], 2⟩

/-- Closed ground `UnitaryWeight` realization in signature $(2, 2)$ over `ZMod 25`. -/
def unitaryWeightModTwentyFive : UnitaryWeight (ZMod 25) 2 2 := ⟨![4, 2], ![3, 1], 5⟩

/-- Closed ground `PelJetOperator` realization in signature $(2, 2)$ over $\mathbb{Z}$. -/
def pelJetOpSplitTwoInt : PelJetOperator ℤ 2 2 :=
  ⟨unitaryWeightSplitTwoInt, Matrix.of ![![2, 1], ![1, 3]], 2⟩

/-- Closed ground `PelJetOperator` realization in signature $(3, 2)$ over $\mathbb{Q}$. -/
def pelJetOpRectThreeTwoRat : PelJetOperator ℚ 3 2 :=
  ⟨unitaryWeightRectThreeTwoRat, Matrix.of ![![1, 1 / 2], ![0, 2], ![1 / 3, 1]], 1⟩

/-- Closed ground `PelJetOperator` realization in signature $(2, 2)$ over `ZMod 25`. -/
def pelJetOpModTwentyFive : PelJetOperator (ZMod 25) 2 2 :=
  ⟨unitaryWeightModTwentyFive, Matrix.of ![![3, 1], ![2, 4]], 2⟩

/-- Closed ground evaluation of `pelJetOpSplitTwoInt` and `unitaryWeightSplitTwoInt`. -/
theorem eval_pelJetOpSplitTwoInt_diagonal_mode :
    intBinom (-2) 3 = -4 ∧ totalUnitaryWeight unitaryWeightSplitTwoInt = 7 ∧
      (evalPelMinorJetOp pelJetOpSplitTwoInt id id).val
        (serreTateMonomial ℤ (Matrix.of ![![2, 0], ![0, 3]])) =
        (20020 : ℤ) • serreTateMonomial ℤ (Matrix.of ![![2, 0], ![0, 3]]) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [totalUnitaryWeight, unitaryWeightSplitTwoInt, Fin.sum_univ_two]
  · rw [evalPelMinorJetOp_serreTateMonomial]
    congr 1

/-- Closed ground evaluation of `pelJetOpRectThreeTwoRat` and `unitaryWeightRectThreeTwoRat`. -/
theorem eval_pelJetOpRectThreeTwoRat_upper_minor :
    totalUnitaryWeight unitaryWeightRectThreeTwoRat = 11 / 2 ∧
      (evalPelMinorJetOp pelJetOpRectThreeTwoRat Fin.castSucc id).val
        (serreTateMonomial ℚ (Matrix.of ![![2, 1], ![1, 2], ![3, 0]])) =
        (91 / 2 : ℚ) • serreTateMonomial ℚ (Matrix.of ![![2, 1], ![1, 2], ![3, 0]]) := by
  refine ⟨?_, ?_⟩
  · simp [totalUnitaryWeight, unitaryWeightRectThreeTwoRat, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  · rw [evalPelMinorJetOp_serreTateMonomial]
    congr 1
    simp [pelJetOpRectThreeTwoRat, unitaryWeightRectThreeTwoRat, pelMinorModeMatrix,
      Matrix.det_fin_two]
    norm_num

/-- Closed ground evaluation of `pelJetOpModTwentyFive` and `unitaryWeightModTwentyFive`. -/
theorem eval_pelJetOpModTwentyFive_congruence :
    totalUnitaryWeight unitaryWeightModTwentyFive = (15 : ZMod 25) ∧
      (evalPelMinorJetOp pelJetOpModTwentyFive id id).val
        (serreTateMonomial (ZMod 25) (Matrix.of ![![1, 0], ![0, 2]])) =
        (5 : ZMod 25) • serreTateMonomial (ZMod 25) (Matrix.of ![![1, 0], ![0, 2]]) := by
  refine ⟨?_, ?_⟩
  · unfold totalUnitaryWeight unitaryWeightModTwentyFive
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  · rw [evalPelMinorJetOp_serreTateMonomial]
    congr 1

/-- Sharpness 1: over `ZMod 2`, $\theta_{\mathrm{ST}}^2((1 + X)^2) = 0$ whereas
$\mathcal{D}^{[2]}_{\mathrm{ST}}((1 + X)^2) = (1 + X)^2 \neq 0$. -/
theorem exists_char_two_divPow_ne_iterated_deriv :
    ∃ f : PowerSeries (ZMod 2), ((serreTateDeriv (ZMod 2)).toLinearMap ^ 2) f = 0 ∧
      serreTateDivPow (ZMod 2) 2 f = f ∧
      serreTateDivPow (ZMod 2) 2 f ≠ ((serreTateDeriv (ZMod 2)).toLinearMap ^ 2) f := by
  have h4 : ((2 ^ 2 : ℕ) : ZMod 2) = 0 := by decide
  refine ⟨(1 + PowerSeries.X) ^ 2, ?_, ?_, ?_⟩
  · rw [iterate_serreTateDeriv_one_add_X_pow, h4, zero_smul]
  · rw [serreTateDivPow_one_add_X_pow, Nat.choose_self, Nat.cast_one, one_smul]
  · rw [iterate_serreTateDeriv_one_add_X_pow, serreTateDivPow_one_add_X_pow, Nat.choose_self,
      Nat.cast_one, one_smul, h4, zero_smul]
    intro hzero
    have hconst := congrArg PowerSeries.constantCoeff hzero
    simp at hconst

/-- Sharpness 2: distinct parallel weights yield distinct `eischenIteratedOp` images at $d = 2$. -/
theorem exists_weight_shift_eischenIteratedOp_ne :
    ∃ (w₁ w₂ : UnitaryWeight ℤ 2 2) (M : Matrix (Fin 2) (Fin 2) ℕ), w₁.detWeight ≠ w₂.detWeight ∧
      (eischenIteratedOp w₁ 2).val (serreTateMonomial ℤ M) ≠
        (eischenIteratedOp w₂ 2).val (serreTateMonomial ℤ M) := by
  refine ⟨⟨0, 0, 0⟩, ⟨0, 0, 1⟩, Matrix.of ![![1, 0], ![0, 1]], by decide, ?_⟩
  rw [eischenIteratedOp_serreTateMonomial, eischenIteratedOp_serreTateMonomial]
  intro heq
  have heval := congrArg (MvPolynomial.eval (fun _ : Fin 2 × Fin 2 ↦ (1 : ℤ))) heq
  simp [serreTateMonomial, MvPolynomial.eval_monomial, Algebra.smul_def,
    eischenShiftedModeMatrix, Finset.prod_range_succ, Matrix.det_fin_two] at heval

/-- Sharpness 3: modulo $p = 5$, a mode with $5 \mid M_{0, 0}$ is annihilated rather than fixed. -/
theorem exists_non_depleted_annihilated_mod_five :
    ∃ M : Matrix (Fin 2) (Fin 2) ℕ, 5 ∣ M 0 0 ∧
      (pDepletionProjector 5 2 2 0 0).val (serreTateMonomial (ZMod 5) M) = 0 ∧
      (pDepletionProjector 5 2 2 0 0).val (serreTateMonomial (ZMod 5) M) ≠
        serreTateMonomial (ZMod 5) M := by
  let instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
  let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![5, 0], ![0, 1]]
  have hdvd : 5 ∣ M 0 0 := ⟨1, rfl⟩
  refine ⟨M, hdvd, pDepletionProjector_of_dvd 0 0 hdvd, ?_⟩
  rw [pDepletionProjector_of_dvd 0 0 hdvd]
  intro hzero
  have heval := congrArg (MvPolynomial.eval (fun _ : Fin 2 × Fin 2 ↦ (1 : ZMod 5))) hzero
  simp [serreTateMonomial, MvPolynomial.eval_monomial] at heval

/-- Sharpness 4: `capelliDetOp` and `unshiftedPolarDetOp` disagree on $\Delta_2$. -/
theorem exists_capelli_shift_ne_unshifted_polar_det :
    ∃ f : MvPolynomial (Fin 2 × Fin 2) ℤ, capelliDetOp ℤ f ≠ unshiftedPolarDetOp ℤ f := by
  refine ⟨coordDetTwo ℤ, ?_⟩
  have hcap := capelliDetOp_coordDetTwo_pow ℤ 1
  rw [pow_one] at hcap
  rw [hcap, unshiftedPolarDetOp_coordDetTwo]
  intro heq
  have heval := congrArg (MvPolynomial.eval fun p : Fin 2 × Fin 2 ↦
    if p.1 = p.2 then (1 : ℤ) else 0) heq
  simp [coordDetTwo] at heval

/-! ### 6. Unitary Kodaira-Spencer Coupling and Hodge Frame Automorphy -/

open scoped NumberTheory.ShimuraVarieties.KodairaUnitaryKs

/-- Canonical Kodaira-Spencer PEL jet operator attached to a PEL-compatible Gauss-Manin Higgs pair
`H : KodairaUnitaryKs.pelCompatibleSubmod P` via `KodairaUnitaryKs.pelTangentMatrixEquiv`. -/
def higgsPelJetOp {R : Type*} [CommRing R] {a b : ℕ}
    (P : KodairaUnitaryKs.PelPairing R a b) (H : KodairaUnitaryKs.pelCompatibleSubmod P)
    (w : UnitaryWeight R a b) (d : ℕ) : PelJetOperator R a b :=
  ⟨w, KodairaUnitaryKs.pelTangentMatrixEquiv P H, d⟩

/-- The Kodaira-Spencer period matrix of `higgsPelJetOp P H w d` equals
    `(H.1.higgsPos).transpose`. -/
@[scoped simp]
theorem higgsPelJetOp_ksPeriod {R : Type*} [CommRing R] {a b : ℕ}
    (P : KodairaUnitaryKs.PelPairing R a b) (H : KodairaUnitaryKs.pelCompatibleSubmod P)
    (w : UnitaryWeight R a b) (d : ℕ) :
    (higgsPelJetOp P H w d).ksPeriod = H.1.higgsPos.transpose :=
  KodairaUnitaryKs.pelTangentMatrixEquiv_apply P H

/-- Minor Serre-Tate eigenvalue formula for `higgsPelJetOp P H w d` in terms of `H.1.higgsPos`. -/
theorem evalPelMinorJetOp_higgsPelJetOp {R : Type*} [CommRing R] {a b m : ℕ}
    (P : KodairaUnitaryKs.PelPairing R a b) (H : KodairaUnitaryKs.pelCompatibleSubmod P)
    (w : UnitaryWeight R a b) (d : ℕ) (rowIdx : Fin m → Fin a) (colIdx : Fin m → Fin b)
    (M : Matrix (Fin a) (Fin b) ℕ) :
    (evalPelMinorJetOp (higgsPelJetOp P H w d) rowIdx colIdx).val (serreTateMonomial R M) =
      (∏ r ∈ Finset.range d, (Matrix.of fun u v : Fin m ↦
        H.1.higgsPos (colIdx v) (rowIdx u) * (M (rowIdx u) (colIdx v) : R) +
          if u = v then w.detWeight + w.holoRowShift (rowIdx u) +
            w.antiColShift (colIdx v) + (r : R) else 0).det) • serreTateMonomial R M := by
  rw [evalPelMinorJetOp_serreTateMonomial]
  congr 1

/-- **Hodge Frame Automorphy of Square Kodaira-Spencer Gauss-Manin Operators**: transforming `C`
by `KodairaUnitaryKs.congruenceEquiv g` scales `ksTwistedSquareDetOp` by
$(\det g^+ \cdot \det g^-)^d$. -/
theorem ksTwistedSquareDetOp_congruenceEquiv {R : Type*} [CommRing R] {n : ℕ}
    (g : KodairaUnitaryKs.HodgeFrameChange R n n) (C : Matrix (Fin n) (Fin n) R)
    (d : ℕ) (M : Matrix (Fin n) (Fin n) ℕ) :
    (ksTwistedSquareDetOp (KodairaUnitaryKs.congruenceEquiv g C) d).val
      (serreTateMonomial R M) =
      ((g.framePos.val.det * g.frameNeg.val.det) ^ d) •
        (ksTwistedSquareDetOp C d).val (serreTateMonomial R M) := by
  rw [ksTwistedSquareDetOp_serreTateMonomial, ksTwistedSquareDetOp_serreTateMonomial, smul_smul]
  congr 1
  rw [KodairaUnitaryKs.congruenceEquiv_apply, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

/-- **PEL Isogeny Pullback Scaling of Square Gauss-Manin Operators**: pulling back `C` along `φ`
via `KodairaUnitaryKs.isogenyKsPullback` scales `ksTwistedSquareDetOp` by
$(\det \varphi^+ \cdot \det \varphi^-)^d$. -/
theorem ksTwistedSquareDetOp_isogenyPullback {R : Type*} [CommRing R] {n : ℕ}
    (φ : KodairaUnitaryKs.PelIsogenyPullback R n n) (C : Matrix (Fin n) (Fin n) R)
    (d : ℕ) (M : Matrix (Fin n) (Fin n) ℕ) :
    (ksTwistedSquareDetOp (KodairaUnitaryKs.isogenyKsPullback φ C) d).val
      (serreTateMonomial R M) =
      ((φ.pullPos.det * φ.pullNeg.det) ^ d) •
        (ksTwistedSquareDetOp C d).val (serreTateMonomial R M) := by
  rw [ksTwistedSquareDetOp_serreTateMonomial, ksTwistedSquareDetOp_serreTateMonomial, smul_smul]
  congr 1
  rw [KodairaUnitaryKs.isogenyKsPullback_apply, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  ring

/-- Closed cross-leaf PEL jet operator in signature $(2, 2)$ over $\mathbb{Z}$ attached to
`KodairaUnitaryKs.compatHiggs22` under `KodairaUnitaryKs.unipotentPairing22`. -/
def unipotentHiggsJetOp22 : PelJetOperator ℤ 2 2 :=
  higgsPelJetOp KodairaUnitaryKs.unipotentPairing22
    ⟨KodairaUnitaryKs.compatHiggs22, KodairaUnitaryKs.compatHiggs22_mem_pelCompatible⟩
    unitaryWeightSplitTwoInt 2

/-- Closed cross-leaf evaluation of `unipotentHiggsJetOp22` and `KodairaUnitaryKs.shearFrame22`
invariance on the second-order square Gauss-Manin operator. -/
theorem eval_unipotentHiggsJetOp22_and_shear :
    PelJetOperator.ksPeriod unipotentHiggsJetOp22 1 0 = 1 ∧
      (ksTwistedSquareDetOp
        (KodairaUnitaryKs.congruenceEquiv KodairaUnitaryKs.shearFrame22
          (Matrix.of ![![2, 1], ![1, 3]])) 2).val
          (serreTateMonomial ℤ (Matrix.of ![![1, 0], ![0, 2]])) =
        (ksTwistedSquareDetOp (Matrix.of ![![2, 1], ![1, 3]]) 2).val
          (serreTateMonomial ℤ (Matrix.of ![![1, 0], ![0, 2]])) := by
  refine ⟨?_, ?_⟩
  · unfold unipotentHiggsJetOp22
    rw [higgsPelJetOp_ksPeriod, Matrix.transpose_apply]
    exact KodairaUnitaryKs.compatHiggs22_fields.1
  · have hsq : (KodairaUnitaryKs.shearFrame22.framePos.val.det *
        KodairaUnitaryKs.shearFrame22.frameNeg.val.det) ^ 2 = 1 := by
      have hdet := KodairaUnitaryKs.shearFrame22_det_congruence
      rw [KodairaUnitaryKs.det_congruenceEquiv_toLinearMap] at hdet
      linear_combination hdet
    rw [ksTwistedSquareDetOp_congruenceEquiv, hsq, one_smul]

end NumberTheory.ShimuraVarieties.GaussManinIterat

end
