module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coleman Logarithmic Derivatives and Coates–Wiles Bernoulli Homomorphisms

Coleman power series interpolate local cyclotomic and Siegel norm-compatible units inside
`(PowerSeries R)ˣ` under the Mahler coordinate `t = 1 + X`. Passing to additive differential
invariants via `colemanDlog : u ↦ u⁻¹ * d/dX(u)` and `mahlerDiffOp : f ↦ (1 + X) * d/dX(f)` defines
the Coates–Wiles `r`-th logarithmic derivative homomorphisms `Additive (PowerSeries R)ˣ →+ R`.

## Main declarations

* `constSeriesUnit`, `unitOfConstantCoeffUnit`, `unitOfConstantCoeffOne`: series unit builders.
* `colemanDlog`, `colemanDlogHom`, `colemanDlogMulHom`: formal Coleman logarithmic derivative.
* `mahlerDerivation`, `mahlerDiffOp`: invariant cyclotomic derivation `D = (1 + X) d/dX`.
* `colemanInvDlog`, `coatesWilesHom`, `coatesWilesDeriv`: Coates–Wiles logarithmic derivative.
* `circularColemanSeries`, `rawCircularColeman`, `normedCircularColeman`, `circularColemanUnit`,
  `circularColemanUnitZMod`: `c`-smoothed circular Coleman units and Bernoulli evaluations.
* `frobeniusSeriesHom`, `frobeniusUnitHom`, `eulerDepletedUnit`, `CycloThreeRat`,
  `cycloThreeTwistedUnitOne`, `cycloThreeTwistedUnitSq`: Frobenius `(1 - p^(r - 1))` scaling and
  degree-`2` cyclotomic-twisted Coleman unit factorizations over `AdjoinRoot (cyclotomic 3 ℚ)`.

## References

* J. Coates and A. Wiles (1977), *Invent. Math.* **39**, 223–251.
* R. F. Coleman (1979), *Invent. Math.* **53**, 91–116.
* K. Kato (2004), *Astérisque* **295**, 117–290, §§12, 16.
-/

@[expose] public section

namespace NumberTheory.Iwasawa.KatoSyntomic.ColemanLogDerivative

open scoped PowerSeries

/-! ### 1. Power series units and the formal Coleman logarithmic derivative -/

section ColemanLogDerivative

variable {R : Type*} [CommRing R]

/-- Embed a scalar unit `a : Rˣ` as a constant formal power series unit in `(PowerSeries R)ˣ`. -/
noncomputable def constSeriesUnit (a : Rˣ) : (PowerSeries R)ˣ :=
  Units.map PowerSeries.C.toMonoidHom a

@[scoped simp] theorem val_constSeriesUnit (a : Rˣ) :
    ((constSeriesUnit a : (PowerSeries R)ˣ) : PowerSeries R) = PowerSeries.C (a : R) := rfl

@[scoped simp] theorem val_inv_constSeriesUnit (a : Rˣ) :
    (((constSeriesUnit a)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = PowerSeries.C (↑a⁻¹ : R) := rfl

@[scoped simp] theorem constantCoeff_constSeriesUnit (a : Rˣ) :
    PowerSeries.constantCoeff ((constSeriesUnit a : (PowerSeries R)ˣ) : PowerSeries R) =
      (a : R) := by
  rw [val_constSeriesUnit, PowerSeries.constantCoeff_C]

/-- Construct an explicit unit in `(PowerSeries R)ˣ` from a power series `f` whose constant
coefficient equals a given unit `u : Rˣ`. -/
noncomputable def unitOfConstantCoeffUnit (f : PowerSeries R) (u : Rˣ)
    (hf : PowerSeries.constantCoeff f = (u : R)) : (PowerSeries R)ˣ where
  val := f
  inv := PowerSeries.invOfUnit f u
  val_inv := PowerSeries.mul_invOfUnit f u hf
  inv_val := PowerSeries.invOfUnit_mul f u hf

@[scoped simp] theorem val_unitOfConstantCoeffUnit (f : PowerSeries R) (u : Rˣ)
    (hf : PowerSeries.constantCoeff f = (u : R)) :
    ((unitOfConstantCoeffUnit f u hf : (PowerSeries R)ˣ) : PowerSeries R) = f := rfl

@[scoped simp] theorem val_inv_unitOfConstantCoeffUnit (f : PowerSeries R) (u : Rˣ)
    (hf : PowerSeries.constantCoeff f = (u : R)) :
    (((unitOfConstantCoeffUnit f u hf)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
      PowerSeries.invOfUnit f u := rfl

/-- Construct a principal unit in `(PowerSeries R)ˣ` from a series `f` with constant term `1`. -/
noncomputable def unitOfConstantCoeffOne (f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) : (PowerSeries R)ˣ :=
  unitOfConstantCoeffUnit f 1 (by simpa using hf)

@[scoped simp] theorem val_unitOfConstantCoeffOne (f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) :
    ((unitOfConstantCoeffOne f hf : (PowerSeries R)ˣ) : PowerSeries R) = f := rfl

theorem constantCoeff_unitOfConstantCoeffOne (f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.constantCoeff
      ((unitOfConstantCoeffOne f hf : (PowerSeries R)ˣ) : PowerSeries R) = 1 := hf

/-- The formal Coleman logarithmic derivative `u ↦ u⁻¹ * d/dX(u)` on `(PowerSeries R)ˣ`. -/
noncomputable def colemanDlog (u : (PowerSeries R)ˣ) : PowerSeries R :=
  ↑u⁻¹ * PowerSeries.derivative (u : PowerSeries R)

theorem colemanDlog_def (u : (PowerSeries R)ˣ) :
    colemanDlog u = ↑u⁻¹ * PowerSeries.derivative (u : PowerSeries R) := rfl

theorem mul_colemanDlog (u : (PowerSeries R)ˣ) :
    (u : PowerSeries R) * colemanDlog u = PowerSeries.derivative (u : PowerSeries R) := by
  rw [colemanDlog, ← mul_assoc, Units.mul_inv, one_mul]

theorem colemanDlog_mul_self (u : (PowerSeries R)ˣ) :
    colemanDlog u * (u : PowerSeries R) = PowerSeries.derivative (u : PowerSeries R) := by
  rw [mul_comm, mul_colemanDlog]

theorem colemanDlog_eq_iff (u : (PowerSeries R)ˣ) (g : PowerSeries R) :
    colemanDlog u = g ↔ (u : PowerSeries R) * g = PowerSeries.derivative (u : PowerSeries R) := by
  refine ⟨fun h ↦ by rw [← h, mul_colemanDlog], fun h ↦ ?_⟩
  calc
    colemanDlog u = ↑u⁻¹ * ((u : PowerSeries R) * g) := by rw [colemanDlog, h]
    _ = (↑u⁻¹ * (u : PowerSeries R)) * g := by rw [mul_assoc]
    _ = g := by rw [Units.inv_mul, one_mul]

@[scoped simp] theorem colemanDlog_one : colemanDlog (1 : (PowerSeries R)ˣ) = 0 := by
  rw [colemanDlog, inv_one, Units.val_one, PowerSeries.derivative_one, mul_zero]

@[scoped simp] theorem colemanDlog_constSeriesUnit (a : Rˣ) :
    colemanDlog (constSeriesUnit a) = 0 := by
  rw [colemanDlog, val_constSeriesUnit, PowerSeries.derivative_C, mul_zero]

theorem colemanDlog_mul (u v : (PowerSeries R)ˣ) :
    colemanDlog (u * v) = colemanDlog u + colemanDlog v := by
  rw [colemanDlog_eq_iff, Units.val_mul, mul_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (v : PowerSeries R) * mul_colemanDlog u +
    (u : PowerSeries R) * mul_colemanDlog v

end ColemanLogDerivative

section ColemanLogDerivativeBundled

/-- Bundled additive group homomorphism `Additive (PowerSeries R)ˣ →+ PowerSeries R` induced by
`colemanDlog`. -/
noncomputable def colemanDlogHom (R : Type*) [CommRing R] :
    Additive (PowerSeries R)ˣ →+ PowerSeries R where
  toFun x := colemanDlog (Additive.toMul x)
  map_zero' := colemanDlog_one
  map_add' x y := colemanDlog_mul (Additive.toMul x) (Additive.toMul y)

/-- Bundled multiplicative group homomorphism `(PowerSeries R)ˣ →* Multiplicative (PowerSeries R)`
induced by `colemanDlog`. -/
noncomputable def colemanDlogMulHom (R : Type*) [CommRing R] :
    (PowerSeries R)ˣ →* Multiplicative (PowerSeries R) where
  toFun u := Multiplicative.ofAdd (colemanDlog u)
  map_one' := by
    rw [colemanDlog_one]
    rfl
  map_mul' u v := by
    rw [colemanDlog_mul]
    rfl

variable {R : Type*} [CommRing R]

@[scoped simp]
theorem colemanDlogHom_apply (u : (PowerSeries R)ˣ) :
    colemanDlogHom R (Additive.ofMul u) = colemanDlog u := rfl

theorem colemanDlog_inv (u : (PowerSeries R)ˣ) : colemanDlog u⁻¹ = -colemanDlog u :=
  map_neg (colemanDlogHom R) (Additive.ofMul u)

theorem colemanDlog_div (u v : (PowerSeries R)ˣ) :
    colemanDlog (u / v) = colemanDlog u - colemanDlog v :=
  map_sub (colemanDlogHom R) (Additive.ofMul u) (Additive.ofMul v)

theorem colemanDlog_pow (u : (PowerSeries R)ˣ) (n : ℕ) :
    colemanDlog (u ^ n) = n • colemanDlog u :=
  map_nsmul (colemanDlogHom R) n (Additive.ofMul u)

theorem colemanDlog_zpow (u : (PowerSeries R)ˣ) (m : ℤ) :
    colemanDlog (u ^ m) = m • colemanDlog u :=
  map_zsmul (colemanDlogHom R) m (Additive.ofMul u)

theorem colemanDlog_prod {ι : Type*} (s : Finset ι) (f : ι → (PowerSeries R)ˣ) :
    colemanDlog (∏ i ∈ s, f i) = ∑ i ∈ s, colemanDlog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, colemanDlog_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, colemanDlog_mul, ih]

theorem colemanDlog_constSeriesUnit_mul (a : Rˣ) (u : (PowerSeries R)ˣ) :
    colemanDlog (constSeriesUnit a * u) = colemanDlog u := by
  rw [colemanDlog_mul, colemanDlog_constSeriesUnit, zero_add]

theorem constantCoeff_colemanDlog (u : (PowerSeries R)ˣ) :
    PowerSeries.constantCoeff (colemanDlog u) =
      PowerSeries.constantCoeff (↑u⁻¹ : PowerSeries R) *
        PowerSeries.coeff 1 (u : PowerSeries R) := by
  rw [colemanDlog, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.derivative _),
    PowerSeries.coeff_derivative]
  simp

theorem map_derivative_powerSeries {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.derivative f) =
      PowerSeries.derivative (PowerSeries.map φ f) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    PowerSeries.coeff_map, map_mul, map_add, map_natCast, map_one]

theorem map_colemanDlog {S : Type*} [CommRing S] (φ : R →+* S) (u : (PowerSeries R)ˣ) :
    PowerSeries.map φ (colemanDlog u) =
      colemanDlog (Units.map (PowerSeries.map φ).toMonoidHom u) := by
  rw [colemanDlog, map_mul, map_derivative_powerSeries]
  rfl

end ColemanLogDerivativeBundled

/-! ### 2. Invariant cyclotomic differential operator `mahlerDiffOp` (`D = (1 + X) d/dX`) -/

section MahlerDifferentialOperator

/-- The invariant cyclotomic Mahler derivation `D = (1 + X) d/dX` on `PowerSeries R`. -/
noncomputable def mahlerDerivation (R : Type*) [CommRing R] :
    Derivation R (PowerSeries R) (PowerSeries R) :=
  (1 + PowerSeries.X : PowerSeries R) • PowerSeries.derivative

/-- The `R`-linear invariant cyclotomic differential operator `f ↦ (1 + X) * d/dX(f)`. -/
noncomputable def mahlerDiffOp (R : Type*) [CommRing R] :
    PowerSeries R →ₗ[R] PowerSeries R :=
  (mahlerDerivation R).toLinearMap

variable {R : Type*} [CommRing R]

@[scoped simp] theorem mahlerDiffOp_apply (f : PowerSeries R) :
    mahlerDiffOp R f = (1 + PowerSeries.X) * PowerSeries.derivative f := rfl

@[scoped simp] theorem mahlerDiffOp_C (r : R) : mahlerDiffOp R (PowerSeries.C r) = 0 := by
  rw [mahlerDiffOp_apply, PowerSeries.derivative_C, mul_zero]

@[scoped simp] theorem mahlerDiffOp_one : mahlerDiffOp R (1 : PowerSeries R) = 0 := by
  rw [mahlerDiffOp_apply, PowerSeries.derivative_one, mul_zero]

@[scoped simp] theorem mahlerDiffOp_X :
    mahlerDiffOp R (PowerSeries.X : PowerSeries R) = 1 + PowerSeries.X := by
  rw [mahlerDiffOp_apply, PowerSeries.derivative_X, mul_one]

@[scoped simp] theorem mahlerDiffOp_one_add_X :
    mahlerDiffOp R (1 + PowerSeries.X : PowerSeries R) = 1 + PowerSeries.X := by
  rw [map_add, mahlerDiffOp_one, mahlerDiffOp_X, zero_add]

/-- Leibniz derivation law for the cyclotomic differential operator `mahlerDiffOp R`. -/
theorem mahlerDiffOp_mul (f g : PowerSeries R) :
    mahlerDiffOp R (f * g) = mahlerDiffOp R f * g + f * mahlerDiffOp R g := by
  change mahlerDerivation R (f * g) = mahlerDerivation R f * g + f * mahlerDerivation R g
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm g (mahlerDerivation R f)]

theorem mahlerDiffOp_pow (f : PowerSeries R) (n : ℕ) :
    mahlerDiffOp R (f ^ n) = n • (f ^ (n - 1) * mahlerDiffOp R f) := by
  rw [mahlerDiffOp_apply, PowerSeries.derivative_pow, mahlerDiffOp_apply, nsmul_eq_mul]
  ring

/-- Eigenvector law of `mahlerDiffOp R` on Mahler basis powers `(1 + X)^n`. -/
theorem mahlerDiffOp_one_add_X_pow (n : ℕ) :
    mahlerDiffOp R ((1 + PowerSeries.X : PowerSeries R) ^ n) =
      n • (1 + PowerSeries.X : PowerSeries R) ^ n := by
  induction n with
  | zero => rw [pow_zero, mahlerDiffOp_one, zero_smul]
  | succ n ih =>
    rw [pow_succ, mahlerDiffOp_mul, ih, mahlerDiffOp_one_add_X, smul_mul_assoc, ← pow_succ,
      add_smul, one_smul]

/-- Iterated action `D^k ((1 + X)^n) = (n ^ k) • (1 + X)^n` for `D = mahlerDiffOp R`. -/
theorem iterate_mahlerDiffOp_one_add_X_pow (k n : ℕ) :
    ((mahlerDiffOp R)^[k]) ((1 + PowerSeries.X : PowerSeries R) ^ n) =
      (n ^ k) • (1 + PowerSeries.X : PowerSeries R) ^ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, mahlerDiffOp_one_add_X_pow, smul_smul,
      pow_succ]

theorem iterate_mahlerDiffOp_add (k : ℕ) (f g : PowerSeries R) :
    ((mahlerDiffOp R)^[k]) (f + g) =
      ((mahlerDiffOp R)^[k]) f + ((mahlerDiffOp R)^[k]) g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add]

theorem iterate_mahlerDiffOp_zero (k : ℕ) : ((mahlerDiffOp R)^[k]) (0 : PowerSeries R) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem iterate_mahlerDiffOp_smul (k : ℕ) (a : R) (f : PowerSeries R) :
    ((mahlerDiffOp R)^[k]) (a • f) = a • ((mahlerDiffOp R)^[k]) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

theorem iterate_mahlerDiffOp_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → PowerSeries R) :
    ((mahlerDiffOp R)^[k]) (∑ i ∈ s, f i) = ∑ i ∈ s, ((mahlerDiffOp R)^[k]) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, iterate_mahlerDiffOp_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, iterate_mahlerDiffOp_add, ih]

theorem constantCoeff_one_add_X_pow (n : ℕ) :
    PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries R) ^ n) = 1 := by
  rw [map_pow, map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, add_zero,
    one_pow]

theorem constantCoeff_iterate_mahlerDiffOp_one_add_X_pow (k n : ℕ) :
    PowerSeries.constantCoeff
      (((mahlerDiffOp R)^[k]) ((1 + PowerSeries.X : PowerSeries R) ^ n)) = (n : R) ^ k := by
  rw [iterate_mahlerDiffOp_one_add_X_pow, ← Nat.cast_smul_eq_nsmul R (n ^ k), Algebra.smul_def,
    map_mul, PowerSeries.algebraMap_eq, PowerSeries.constantCoeff_C, constantCoeff_one_add_X_pow,
    mul_one, Nat.cast_pow]

theorem map_mahlerDiffOp {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (mahlerDiffOp R f) = mahlerDiffOp S (PowerSeries.map φ f) := by
  rw [mahlerDiffOp_apply, mahlerDiffOp_apply, map_mul, map_add, map_one, PowerSeries.map_X,
    map_derivative_powerSeries]

theorem map_iterate_mahlerDiffOp {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ)
    (f : PowerSeries R) :
    PowerSeries.map φ (((mahlerDiffOp R)^[k]) f) =
      ((mahlerDiffOp S)^[k]) (PowerSeries.map φ f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_mahlerDiffOp]

end MahlerDifferentialOperator

/-! ### 3. Coates–Wiles `r`-th logarithmic derivative homomorphism `coatesWilesHom` -/

section CoatesWilesHom

variable {R : Type*} [CommRing R]

/-- The invariant logarithmic derivative `(1 + X) * colemanDlog u = ↑u⁻¹ * mahlerDiffOp R u`. -/
noncomputable def colemanInvDlog (u : (PowerSeries R)ˣ) : PowerSeries R :=
  (1 + PowerSeries.X) * colemanDlog u

theorem colemanInvDlog_def (u : (PowerSeries R)ˣ) :
    colemanInvDlog u = (1 + PowerSeries.X) * colemanDlog u := rfl

theorem colemanInvDlog_eq_inv_mul_mahlerDiffOp (u : (PowerSeries R)ˣ) :
    colemanInvDlog u = ↑u⁻¹ * mahlerDiffOp R (u : PowerSeries R) := by
  rw [colemanInvDlog, colemanDlog, mahlerDiffOp_apply]
  ring

theorem mul_colemanInvDlog (u : (PowerSeries R)ˣ) :
    (u : PowerSeries R) * colemanInvDlog u = mahlerDiffOp R (u : PowerSeries R) := by
  rw [colemanInvDlog_eq_inv_mul_mahlerDiffOp, ← mul_assoc, Units.mul_inv, one_mul]

@[scoped simp] theorem colemanInvDlog_one : colemanInvDlog (1 : (PowerSeries R)ˣ) = 0 := by
  rw [colemanInvDlog, colemanDlog_one, mul_zero]

theorem colemanInvDlog_mul (u v : (PowerSeries R)ˣ) :
    colemanInvDlog (u * v) = colemanInvDlog u + colemanInvDlog v := by
  rw [colemanInvDlog, colemanDlog_mul, mul_add, ← colemanInvDlog, ← colemanInvDlog]

theorem colemanInvDlog_constSeriesUnit_mul (a : Rˣ) (u : (PowerSeries R)ˣ) :
    colemanInvDlog (constSeriesUnit a * u) = colemanInvDlog u := by
  rw [colemanInvDlog, colemanDlog_constSeriesUnit_mul, ← colemanInvDlog]

end CoatesWilesHom

section CoatesWilesHomBundled

/-- The Coates–Wiles `r`-th logarithmic derivative homomorphism `Additive (PowerSeries R)ˣ →+ R`
(`r ≥ 1`), sending `u` to `constantCoeff (((mahlerDiffOp R)^[r - 1]) ((1 + X) * colemanDlog u))`. -/
noncomputable def coatesWilesHom (R : Type*) [CommRing R] (r : ℕ) :
    Additive (PowerSeries R)ˣ →+ R where
  toFun x :=
    PowerSeries.constantCoeff (((mahlerDiffOp R)^[r - 1]) (colemanInvDlog (Additive.toMul x)))
  map_zero' := by
    change PowerSeries.constantCoeff (((mahlerDiffOp R)^[r - 1]) (colemanInvDlog 1)) = 0
    rw [colemanInvDlog_one, iterate_mahlerDiffOp_zero, map_zero]
  map_add' x y := by
    change PowerSeries.constantCoeff
        (((mahlerDiffOp R)^[r - 1]) (colemanInvDlog (Additive.toMul x * Additive.toMul y))) = _
    rw [colemanInvDlog_mul, iterate_mahlerDiffOp_add, map_add]

/-- Direct evaluation of the Coates–Wiles `r`-th logarithmic derivative on `(PowerSeries R)ˣ`. -/
noncomputable def coatesWilesDeriv (R : Type*) [CommRing R] (r : ℕ) (u : (PowerSeries R)ˣ) : R :=
  coatesWilesHom R r (Additive.ofMul u)

variable {R : Type*} [CommRing R]

theorem coatesWilesHom_apply (r : ℕ) (u : (PowerSeries R)ˣ) :
    coatesWilesHom R r (Additive.ofMul u) =
      PowerSeries.constantCoeff
        (((mahlerDiffOp R)^[r - 1]) ((1 + PowerSeries.X) * colemanDlog u)) := rfl

theorem coatesWilesDeriv_def (r : ℕ) (u : (PowerSeries R)ˣ) :
    coatesWilesDeriv R r u = coatesWilesHom R r (Additive.ofMul u) := rfl

theorem coatesWilesDeriv_eq_constantCoeff (r : ℕ) (u : (PowerSeries R)ˣ) :
    coatesWilesDeriv R r u =
      PowerSeries.constantCoeff (((mahlerDiffOp R)^[r - 1]) (colemanInvDlog u)) := rfl

@[scoped simp] theorem coatesWilesDeriv_one (r : ℕ) : coatesWilesDeriv R r 1 = 0 :=
  (coatesWilesHom R r).map_zero

theorem coatesWilesDeriv_mul (r : ℕ) (u v : (PowerSeries R)ˣ) :
    coatesWilesDeriv R r (u * v) = coatesWilesDeriv R r u + coatesWilesDeriv R r v :=
  (coatesWilesHom R r).map_add (Additive.ofMul u) (Additive.ofMul v)

theorem coatesWilesDeriv_inv (r : ℕ) (u : (PowerSeries R)ˣ) :
    coatesWilesDeriv R r u⁻¹ = -coatesWilesDeriv R r u :=
  map_neg (coatesWilesHom R r) (Additive.ofMul u)

theorem coatesWilesDeriv_div (r : ℕ) (u v : (PowerSeries R)ˣ) :
    coatesWilesDeriv R r (u / v) = coatesWilesDeriv R r u - coatesWilesDeriv R r v :=
  map_sub (coatesWilesHom R r) (Additive.ofMul u) (Additive.ofMul v)

theorem coatesWilesDeriv_pow (r : ℕ) (u : (PowerSeries R)ˣ) (n : ℕ) :
    coatesWilesDeriv R r (u ^ n) = n • coatesWilesDeriv R r u :=
  map_nsmul (coatesWilesHom R r) n (Additive.ofMul u)

theorem coatesWilesDeriv_zpow (r : ℕ) (u : (PowerSeries R)ˣ) (m : ℤ) :
    coatesWilesDeriv R r (u ^ m) = m • coatesWilesDeriv R r u :=
  map_zsmul (coatesWilesHom R r) m (Additive.ofMul u)

theorem coatesWilesDeriv_prod {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → (PowerSeries R)ˣ) :
    coatesWilesDeriv R r (∏ i ∈ s, f i) = ∑ i ∈ s, coatesWilesDeriv R r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, coatesWilesDeriv_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, coatesWilesDeriv_mul, ih]

@[scoped simp] theorem coatesWilesDeriv_constSeriesUnit (r : ℕ) (a : Rˣ) :
    coatesWilesDeriv R r (constSeriesUnit a) = 0 := by
  rw [coatesWilesDeriv_eq_constantCoeff, colemanInvDlog, colemanDlog_constSeriesUnit, mul_zero,
    iterate_mahlerDiffOp_zero, map_zero]

theorem coatesWilesDeriv_constSeriesUnit_mul (r : ℕ) (a : Rˣ) (u : (PowerSeries R)ˣ) :
    coatesWilesDeriv R r (constSeriesUnit a * u) = coatesWilesDeriv R r u := by
  rw [coatesWilesDeriv_mul, coatesWilesDeriv_constSeriesUnit, zero_add]

theorem map_coatesWilesDeriv {S : Type*} [CommRing S] (φ : R →+* S) (r : ℕ)
    (u : (PowerSeries R)ˣ) :
    φ (coatesWilesDeriv R r u) =
      coatesWilesDeriv S r (Units.map (PowerSeries.map φ).toMonoidHom u) := by
  rw [coatesWilesDeriv_eq_constantCoeff, coatesWilesDeriv_eq_constantCoeff,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map,
    map_iterate_mahlerDiffOp]
  congr 2
  rw [colemanInvDlog, colemanInvDlog, map_mul, map_add, map_one, PowerSeries.map_X,
    map_colemanDlog]

end CoatesWilesHomBundled

/-! ### 4. `c`-smoothed circular Coleman units and integral Coates–Wiles recurrences -/

section CircularColemanSeries

/-- The unnormalized circular Coleman geometric power series `∑_{j=0}^{c-1} (1 + X)^j`. -/
noncomputable def circularColemanSeries (R : Type*) [CommRing R] (c : ℕ) : PowerSeries R :=
  ∑ j ∈ Finset.range c, (1 + PowerSeries.X : PowerSeries R) ^ j

theorem circularColemanSeries_mul_one_add_X_sub_one (R : Type*) [CommRing R] (c : ℕ) :
    circularColemanSeries R c * ((1 + PowerSeries.X : PowerSeries R) - 1) =
      (1 + PowerSeries.X : PowerSeries R) ^ c - 1 :=
  geom_sum_mul (1 + PowerSeries.X : PowerSeries R) c

theorem circularColemanSeries_mul_X (R : Type*) [CommRing R] (c : ℕ) :
    circularColemanSeries R c * PowerSeries.X = (1 + PowerSeries.X : PowerSeries R) ^ c - 1 := by
  simpa only [add_sub_cancel_left] using circularColemanSeries_mul_one_add_X_sub_one R c

@[scoped simp] theorem constantCoeff_circularColemanSeries (R : Type*) [CommRing R] (c : ℕ) :
    PowerSeries.constantCoeff (circularColemanSeries R c) = (c : R) := by
  rw [circularColemanSeries, map_sum]
  simp [constantCoeff_one_add_X_pow]

theorem map_circularColemanSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : ℕ) :
    PowerSeries.map φ (circularColemanSeries R c) = circularColemanSeries S c := by
  rw [circularColemanSeries, circularColemanSeries, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, map_add, map_one, PowerSeries.map_X]

theorem constantCoeff_iterate_mahlerDiffOp_circularColemanSeries (R : Type*) [CommRing R]
    (k c : ℕ) :
    PowerSeries.constantCoeff (((mahlerDiffOp R)^[k]) (circularColemanSeries R c)) =
      ∑ j ∈ Finset.range c, (j : R) ^ k := by
  rw [circularColemanSeries, iterate_mahlerDiffOp_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ constantCoeff_iterate_mahlerDiffOp_one_add_X_pow k j

/-- The unnormalized `c`-smoothed circular Coleman unit in `(PowerSeries R)ˣ` when `uc = c`. -/
noncomputable def rawCircularColeman {R : Type*} [CommRing R] (c : ℕ) (uc : Rˣ)
    (huc : (uc : R) = (c : R)) : (PowerSeries R)ˣ :=
  unitOfConstantCoeffUnit (circularColemanSeries R c) uc
    (by rw [constantCoeff_circularColemanSeries, huc])

/-- The normalized `c`-smoothed circular Coleman principal unit
`↑uc⁻¹ • ∑_{j=0}^{c-1} (1 + X)^j ∈ (PowerSeries R)ˣ` (having constant coefficient `1`). -/
noncomputable def normedCircularColeman {R : Type*} [CommRing R] (c : ℕ) (uc : Rˣ)
    (huc : (uc : R) = (c : R)) : (PowerSeries R)ˣ :=
  unitOfConstantCoeffOne ((↑uc⁻¹ : R) • circularColemanSeries R c) (by
    rw [Algebra.smul_def, map_mul, PowerSeries.algebraMap_eq, PowerSeries.constantCoeff_C,
      constantCoeff_circularColemanSeries, ← huc, Units.inv_mul])

section CircularColemanProps

variable {R : Type*} [CommRing R]

@[scoped simp] theorem val_rawCircularColeman (c : ℕ) (uc : Rˣ) (huc : (uc : R) = (c : R)) :
    ((rawCircularColeman c uc huc : (PowerSeries R)ˣ) : PowerSeries R) =
      circularColemanSeries R c := rfl

@[scoped simp] theorem val_normedCircularColeman (c : ℕ) (uc : Rˣ) (huc : (uc : R) = (c : R)) :
    ((normedCircularColeman c uc huc : (PowerSeries R)ˣ) : PowerSeries R) =
      (↑uc⁻¹ : R) • circularColemanSeries R c := rfl

@[scoped simp] theorem constantCoeff_normedCircularColeman (c : ℕ) (uc : Rˣ)
    (huc : (uc : R) = (c : R)) :
    PowerSeries.constantCoeff
      ((normedCircularColeman c uc huc : (PowerSeries R)ˣ) : PowerSeries R) = 1 :=
  constantCoeff_unitOfConstantCoeffOne _ _

theorem normedCircularColeman_eq_constSeriesUnit_mul_raw (c : ℕ) (uc : Rˣ)
    (huc : (uc : R) = (c : R)) :
    normedCircularColeman c uc huc = constSeriesUnit uc⁻¹ * rawCircularColeman c uc huc := by
  ext
  rw [val_normedCircularColeman, Units.val_mul, val_constSeriesUnit, val_rawCircularColeman,
    Algebra.smul_def, PowerSeries.algebraMap_eq]

theorem colemanDlog_normedCircularColeman_eq_raw (c : ℕ) (uc : Rˣ) (huc : (uc : R) = (c : R)) :
    colemanDlog (normedCircularColeman c uc huc) = colemanDlog (rawCircularColeman c uc huc) := by
  rw [normedCircularColeman_eq_constSeriesUnit_mul_raw, colemanDlog_constSeriesUnit_mul]

theorem coatesWilesDeriv_normedCircularColeman_eq_raw (r c : ℕ) (uc : Rˣ)
    (huc : (uc : R) = (c : R)) :
    coatesWilesDeriv R r (normedCircularColeman c uc huc) =
      coatesWilesDeriv R r (rawCircularColeman c uc huc) := by
  rw [normedCircularColeman_eq_constSeriesUnit_mul_raw, coatesWilesDeriv_constSeriesUnit_mul]

end CircularColemanProps

/-- The `c`-smoothed circular Coleman principal unit in `(PowerSeries ℚ)ˣ` (`[NeZero c]`). -/
noncomputable def circularColemanUnit (c : ℕ) [NeZero c] : (PowerSeries ℚ)ˣ :=
  normedCircularColeman c (Units.mk0 (c : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne c)))
    (Units.val_mk0 _)

/-- The `c`-smoothed circular Coleman principal unit in `(PowerSeries (ZMod p))ˣ`. -/
noncomputable def circularColemanUnitZMod (c p : ℕ) [Fact (Nat.Coprime c p)] :
    (PowerSeries (ZMod p))ˣ :=
  normedCircularColeman c (ZMod.unitOfCoprime c Fact.out) (ZMod.coe_unitOfCoprime c Fact.out)

private theorem two_mul_sum_range_pow_one {R : Type*} [CommRing R] (c : ℕ) :
    2 * (∑ j ∈ Finset.range c, (j : R) ^ 1) = (c : R) * ((c : R) - 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem six_mul_sum_range_pow_two {R : Type*} [CommRing R] (c : ℕ) :
    6 * (∑ j ∈ Finset.range c, (j : R) ^ 2) = (c : R) * ((c : R) - 1) * (2 * (c : R) - 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem four_mul_sum_range_pow_three {R : Type*} [CommRing R] (c : ℕ) :
    4 * (∑ j ∈ Finset.range c, (j : R) ^ 3) = (c : R) ^ 2 * ((c : R) - 1) ^ 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem thirty_mul_sum_range_pow_four {R : Type*} [CommRing R] (c : ℕ) :
    30 * (∑ j ∈ Finset.range c, (j : R) ^ 4) =
      (c : R) * ((c : R) - 1) * (2 * (c : R) - 1) * (3 * (c : R) ^ 2 - 3 * (c : R) - 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem constantCoeff_mahlerDiffOp_circularColemanSeries {R : Type*} [CommRing R]
    (c : ℕ) :
    PowerSeries.constantCoeff (mahlerDiffOp R (circularColemanSeries R c)) =
      ∑ j ∈ Finset.range c, (j : R) ^ 1 :=
  constantCoeff_iterate_mahlerDiffOp_circularColemanSeries R 1 c

/-- Integral Coates–Wiles identity at `r = 1`: `2 * φ_{CW,1}(F_{u_c}) = c - 1`. -/
theorem two_mul_coatesWilesHom_one_normedCircularColeman {R : Type*} [CommRing R] (c : ℕ)
    (uc : Rˣ) (huc : (uc : R) = (c : R)) :
    2 * coatesWilesHom R 1 (Additive.ofMul (normedCircularColeman c uc huc)) = (c : R) - 1 := by
  rw [← coatesWilesDeriv_def, coatesWilesDeriv_normedCircularColeman_eq_raw]
  set u := rawCircularColeman c uc huc
  have hc0 := congrArg (PowerSeries.constantCoeff (R := R)) (mul_colemanInvDlog u)
  rw [map_mul, val_rawCircularColeman, constantCoeff_circularColemanSeries,
    constantCoeff_mahlerDiffOp_circularColemanSeries] at hc0
  change (c : R) * coatesWilesDeriv R 1 u = ∑ j ∈ Finset.range c, (j : R) ^ 1 at hc0
  apply uc.isUnit.mul_left_cancel
  rw [huc]
  calc
    (c : R) * (2 * coatesWilesDeriv R 1 u) = 2 * ((c : R) * coatesWilesDeriv R 1 u) := by ring
    _ = 2 * (∑ j ∈ Finset.range c, (j : R) ^ 1) := by rw [hc0]
    _ = (c : R) * ((c : R) - 1) := two_mul_sum_range_pow_one c

/-- Integral Coates–Wiles identity at `r = 2`: `12 * φ_{CW,2}(F_{u_c}) = c^2 - 1`. -/
theorem twelve_mul_coatesWilesHom_two_normedCircularColeman {R : Type*} [CommRing R] (c : ℕ)
    (uc : Rˣ) (huc : (uc : R) = (c : R)) :
    12 * coatesWilesHom R 2 (Additive.ofMul (normedCircularColeman c uc huc)) =
      (c : R) ^ 2 - 1 := by
  have h1 := two_mul_coatesWilesHom_one_normedCircularColeman c uc huc
  rw [← coatesWilesDeriv_def, coatesWilesDeriv_normedCircularColeman_eq_raw] at h1 ⊢
  set u := rawCircularColeman c uc huc
  have hD1 := congrArg (mahlerDiffOp R) (mul_colemanInvDlog u)
  rw [mahlerDiffOp_mul] at hD1
  have hc1 := congrArg (PowerSeries.constantCoeff (R := R)) hD1
  simp only [map_add, map_mul] at hc1
  let G := circularColemanSeries R c
  change PowerSeries.constantCoeff (mahlerDiffOp R G) * coatesWilesDeriv R 1 u +
    PowerSeries.constantCoeff G * coatesWilesDeriv R 2 u =
      PowerSeries.constantCoeff (((mahlerDiffOp R)^[2]) G) at hc1
  rw [constantCoeff_circularColemanSeries, constantCoeff_mahlerDiffOp_circularColemanSeries,
    constantCoeff_iterate_mahlerDiffOp_circularColemanSeries R 2 c] at hc1
  apply uc.isUnit.mul_left_cancel
  rw [huc]
  have hstep : (c : R) * (12 * coatesWilesDeriv R 2 u) =
      2 * (6 * ∑ j ∈ Finset.range c, (j : R) ^ 2) -
        3 * (2 * ∑ j ∈ Finset.range c, (j : R) ^ 1) * (2 * coatesWilesDeriv R 1 u) := by
    linear_combination 12 * hc1
  rw [hstep, six_mul_sum_range_pow_two, two_mul_sum_range_pow_one, h1]
  ring

/-- Integral Coates–Wiles identity at `r = 3`: `24 * φ_{CW,3}(F_{u_c}) = 0`. -/
theorem twentyFour_mul_coatesWilesHom_three_normedCircularColeman {R : Type*} [CommRing R]
    (c : ℕ) (uc : Rˣ) (huc : (uc : R) = (c : R)) :
    24 * coatesWilesHom R 3 (Additive.ofMul (normedCircularColeman c uc huc)) = 0 := by
  have h1 := two_mul_coatesWilesHom_one_normedCircularColeman c uc huc
  have h2 := twelve_mul_coatesWilesHom_two_normedCircularColeman c uc huc
  rw [← coatesWilesDeriv_def, coatesWilesDeriv_normedCircularColeman_eq_raw] at h1 h2 ⊢
  set u := rawCircularColeman c uc huc
  have hD2 := congrArg (fun f ↦ mahlerDiffOp R (mahlerDiffOp R f)) (mul_colemanInvDlog u)
  rw [mahlerDiffOp_mul, map_add, mahlerDiffOp_mul, mahlerDiffOp_mul] at hD2
  have hc2 := congrArg (PowerSeries.constantCoeff (R := R)) hD2
  simp only [map_add, map_mul] at hc2
  let G := circularColemanSeries R c
  change (PowerSeries.constantCoeff (((mahlerDiffOp R)^[2]) G) * coatesWilesDeriv R 1 u +
      PowerSeries.constantCoeff (mahlerDiffOp R G) * coatesWilesDeriv R 2 u) +
    (PowerSeries.constantCoeff (mahlerDiffOp R G) * coatesWilesDeriv R 2 u +
      PowerSeries.constantCoeff G * coatesWilesDeriv R 3 u) =
      PowerSeries.constantCoeff (((mahlerDiffOp R)^[3]) G) at hc2
  rw [constantCoeff_circularColemanSeries, constantCoeff_mahlerDiffOp_circularColemanSeries,
    constantCoeff_iterate_mahlerDiffOp_circularColemanSeries R 2 c,
    constantCoeff_iterate_mahlerDiffOp_circularColemanSeries R 3 c] at hc2
  apply uc.isUnit.mul_left_cancel
  rw [huc, mul_zero]
  have hstep : (c : R) * (24 * coatesWilesDeriv R 3 u) =
      6 * (4 * ∑ j ∈ Finset.range c, (j : R) ^ 3) -
        2 * (6 * ∑ j ∈ Finset.range c, (j : R) ^ 2) * (2 * coatesWilesDeriv R 1 u) -
        2 * (2 * ∑ j ∈ Finset.range c, (j : R) ^ 1) * (12 * coatesWilesDeriv R 2 u) := by
    linear_combination 24 * hc2
  rw [hstep, four_mul_sum_range_pow_three, six_mul_sum_range_pow_two,
    two_mul_sum_range_pow_one, h1, h2]
  ring

/-- Integral Coates–Wiles identity at `r = 4`: `120 * φ_{CW,4}(F_{u_c}) = -(c^4 - 1)`. -/
theorem oneHundredTwenty_mul_coatesWilesHom_four_normedCircularColeman {R : Type*} [CommRing R]
    (c : ℕ) (uc : Rˣ) (huc : (uc : R) = (c : R)) :
    120 * coatesWilesHom R 4 (Additive.ofMul (normedCircularColeman c uc huc)) =
      -((c : R) ^ 4 - 1) := by
  have h1 := two_mul_coatesWilesHom_one_normedCircularColeman c uc huc
  have h2 := twelve_mul_coatesWilesHom_two_normedCircularColeman c uc huc
  have h3 := twentyFour_mul_coatesWilesHom_three_normedCircularColeman c uc huc
  rw [← coatesWilesDeriv_def, coatesWilesDeriv_normedCircularColeman_eq_raw] at h1 h2 h3 ⊢
  set u := rawCircularColeman c uc huc
  have hD3 := congrArg (fun f ↦ mahlerDiffOp R (mahlerDiffOp R (mahlerDiffOp R f)))
    (mul_colemanInvDlog u)
  simp only [mahlerDiffOp_mul, map_add] at hD3
  have hc3 := congrArg (PowerSeries.constantCoeff (R := R)) hD3
  simp only [map_add, map_mul] at hc3
  let G := circularColemanSeries R c
  change ((PowerSeries.constantCoeff (((mahlerDiffOp R)^[3]) G) * coatesWilesDeriv R 1 u +
        PowerSeries.constantCoeff (((mahlerDiffOp R)^[2]) G) * coatesWilesDeriv R 2 u) +
      (PowerSeries.constantCoeff (((mahlerDiffOp R)^[2]) G) * coatesWilesDeriv R 2 u +
        PowerSeries.constantCoeff (mahlerDiffOp R G) * coatesWilesDeriv R 3 u)) +
    ((PowerSeries.constantCoeff (((mahlerDiffOp R)^[2]) G) * coatesWilesDeriv R 2 u +
        PowerSeries.constantCoeff (mahlerDiffOp R G) * coatesWilesDeriv R 3 u) +
      (PowerSeries.constantCoeff (mahlerDiffOp R G) * coatesWilesDeriv R 3 u +
        PowerSeries.constantCoeff G * coatesWilesDeriv R 4 u)) =
      PowerSeries.constantCoeff (((mahlerDiffOp R)^[4]) G) at hc3
  rw [constantCoeff_circularColemanSeries, constantCoeff_mahlerDiffOp_circularColemanSeries,
    constantCoeff_iterate_mahlerDiffOp_circularColemanSeries R 2 c,
    constantCoeff_iterate_mahlerDiffOp_circularColemanSeries R 3 c,
    constantCoeff_iterate_mahlerDiffOp_circularColemanSeries R 4 c] at hc3
  apply uc.isUnit.mul_left_cancel
  rw [huc]
  have hstep : (c : R) * (120 * coatesWilesDeriv R 4 u) =
      4 * (30 * ∑ j ∈ Finset.range c, (j : R) ^ 4) -
        15 * (4 * ∑ j ∈ Finset.range c, (j : R) ^ 3) * (2 * coatesWilesDeriv R 1 u) -
        5 * (6 * ∑ j ∈ Finset.range c, (j : R) ^ 2) * (12 * coatesWilesDeriv R 2 u) -
        15 * (∑ j ∈ Finset.range c, (j : R) ^ 1) * (24 * coatesWilesDeriv R 3 u) := by
    linear_combination 120 * hc3
  rw [hstep, thirty_mul_sum_range_pow_four, four_mul_sum_range_pow_three,
    six_mul_sum_range_pow_two, h1, h2, h3]
  ring

end CircularColemanSeries

/-! ### 5. General Coates–Wiles Bernoulli generating formula over `ℚ` -/

section CoatesWilesBernoulliFormula

/-- The exponential substitution series `e^X - 1 ∈ PowerSeries ℚ`. -/
noncomputable def expSubOne : PowerSeries ℚ :=
  PowerSeries.exp ℚ - 1

@[scoped simp] theorem constantCoeff_expSubOne : PowerSeries.constantCoeff expSubOne = 0 := by
  simp [expSubOne]

theorem hasSubst_expSubOne : PowerSeries.HasSubst expSubOne :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_expSubOne

theorem expSubOne_ne_zero : expSubOne ≠ 0 := by
  intro h
  have hc1 := congrArg (PowerSeries.coeff 1) h
  simp [expSubOne] at hc1

theorem subst_expSubOne_one_add_X :
    (1 + PowerSeries.X : PowerSeries ℚ).subst expSubOne = PowerSeries.exp ℚ := by
  rw [← PowerSeries.coe_substAlgHom (R := ℚ) hasSubst_expSubOne, map_add, map_one,
    PowerSeries.substAlgHom_X]
  simp [expSubOne]

/-- Substituting `exp ℚ - 1` intertwines `mahlerDiffOp ℚ` with `PowerSeries.derivative`. -/
theorem derivative_subst_expSubOne (f : PowerSeries ℚ) :
    PowerSeries.derivative (f.subst expSubOne) = (mahlerDiffOp ℚ f).subst expSubOne := by
  rw [PowerSeries.derivative_subst hasSubst_expSubOne, mahlerDiffOp_apply,
    PowerSeries.subst_mul hasSubst_expSubOne, subst_expSubOne_one_add_X]
  have hexp : PowerSeries.derivative expSubOne = PowerSeries.exp ℚ := by
    rw [expSubOne, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]
  rw [hexp, mul_comm]

theorem iterate_derivative_subst_expSubOne (k : ℕ) (f : PowerSeries ℚ) :
    (PowerSeries.derivative^[k]) (f.subst expSubOne) =
      (((mahlerDiffOp ℚ)^[k]) f).subst expSubOne := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      derivative_subst_expSubOne]

theorem constantCoeff_subst_expSubOne (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (f.subst expSubOne) = PowerSeries.constantCoeff f := by
  simpa [PowerSeries.constantCoeff_eq] using
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := ℚ) constantCoeff_expSubOne f

theorem constantCoeff_iterate_mahlerDiffOp_eq_factorial_mul_coeff (k : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (((mahlerDiffOp ℚ)^[k]) f) =
      (k.factorial : ℚ) * PowerSeries.coeff k (f.subst expSubOne) := by
  rw [← constantCoeff_subst_expSubOne, ← iterate_derivative_subst_expSubOne,
    PowerSeries.constantCoeff_iterate_derivative]

private theorem derivative_exp_pow_rat (c : ℕ) :
    PowerSeries.derivative ((PowerSeries.exp ℚ) ^ c) = (c : ℚ) • (PowerSeries.exp ℚ) ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Derivation.leibniz, ih, PowerSeries.derivative_exp]
    simp only [smul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_eq, Nat.cast_add,
      Nat.cast_one, map_add, map_one]
    ring

/-- Exponential generating-series identity for `colemanInvDlog (circularColemanUnit c)`. -/
theorem X_mul_subst_expSubOne_colemanInvDlog_circularColemanUnit (c : ℕ) [NeZero c] :
    PowerSeries.X * ((colemanInvDlog (circularColemanUnit c)).subst expSubOne) =
      PowerSeries.rescale (c : ℚ) (bernoulli'PowerSeries ℚ) - bernoulli'PowerSeries ℚ := by
  let uc : ℚˣ := Units.mk0 (c : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne c))
  let huc : (uc : ℚ) = (c : ℚ) := Units.val_mk0 _
  have hraw :
      colemanInvDlog (circularColemanUnit c) = colemanInvDlog (rawCircularColeman c uc huc) := by
    change colemanInvDlog (normedCircularColeman c uc huc) =
      colemanInvDlog (rawCircularColeman c uc huc)
    rw [normedCircularColeman_eq_constSeriesUnit_mul_raw, colemanInvDlog_constSeriesUnit_mul]
  rw [hraw]
  set G : PowerSeries ℚ := circularColemanSeries ℚ c
  set H : PowerSeries ℚ := colemanInvDlog (rawCircularColeman c uc huc)
  have hGH : G * H = mahlerDiffOp ℚ G := mul_colemanInvDlog (rawCircularColeman c uc huc)
  have hGH_sub :
      G.subst expSubOne * H.subst expSubOne = PowerSeries.derivative (G.subst expSubOne) := by
    rw [← PowerSeries.subst_mul hasSubst_expSubOne, hGH, ← derivative_subst_expSubOne]
  have hG_geom : G.subst expSubOne * expSubOne = (PowerSeries.exp ℚ) ^ c - 1 := by
    have hsub := congrArg (PowerSeries.substAlgHom (R := ℚ) hasSubst_expSubOne)
      (circularColemanSeries_mul_one_add_X_sub_one ℚ c)
    rw [map_mul, map_sub, map_sub, map_pow, map_one, PowerSeries.coe_substAlgHom,
      subst_expSubOne_one_add_X] at hsub
    exact hsub
  have hG_deriv : PowerSeries.derivative (G.subst expSubOne) * expSubOne +
      G.subst expSubOne * PowerSeries.exp ℚ = (c : ℚ) • (PowerSeries.exp ℚ) ^ c := by
    have hd := congrArg (PowerSeries.derivative (R := ℚ)) hG_geom
    rw [Derivation.leibniz, map_sub, derivative_exp_pow_rat, PowerSeries.derivative_one,
      sub_zero] at hd
    have hexp : PowerSeries.derivative expSubOne = PowerSeries.exp ℚ := by
      rw [expSubOne, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]
    rw [hexp, smul_eq_mul, smul_eq_mul] at hd
    linear_combination hd
  have hB1 : bernoulli'PowerSeries ℚ * expSubOne = PowerSeries.X * PowerSeries.exp ℚ :=
    bernoulli'PowerSeries_mul_exp_sub_one ℚ
  have hBc :
      PowerSeries.rescale (c : ℚ) (bernoulli'PowerSeries ℚ) * ((PowerSeries.exp ℚ) ^ c - 1) =
        (c : ℚ) • (PowerSeries.X * (PowerSeries.exp ℚ) ^ c) := by
    have hr := congrArg (PowerSeries.rescale (c : ℚ)) hB1
    rw [map_mul, expSubOne, map_sub, map_one, map_mul, PowerSeries.rescale_X,
      ← PowerSeries.exp_pow_eq_rescale_exp c] at hr
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq]
    linear_combination hr
  have hG_unit : IsUnit (G.subst expSubOne) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_subst_expSubOne,
      constantCoeff_circularColemanSeries, ← huc]
    exact uc.isUnit
  apply hG_unit.mul_left_cancel
  apply mul_right_cancel₀ expSubOne_ne_zero
  rw [Algebra.smul_def] at hG_deriv hBc
  linear_combination
    PowerSeries.X * expSubOne * hGH_sub + PowerSeries.X * hG_deriv -
      PowerSeries.rescale (c : ℚ) (bernoulli'PowerSeries ℚ) * hG_geom - hBc +
      G.subst expSubOne * hB1

/-- **Coates–Wiles Bernoulli Formula (all weights `r ≥ 1`)**: for every `c ≥ 1` and `r ≥ 1`,
`coatesWilesHom ℚ r (circularColemanUnit c) = ((c : ℚ)^r - 1) * bernoulli' r / r`. -/
theorem coatesWilesHom_circularColemanUnit_eq_bernoulli' (c : ℕ) [NeZero c] {r : ℕ}
    (hr : 1 ≤ r) :
    coatesWilesHom ℚ r (Additive.ofMul (circularColemanUnit c)) =
      ((c : ℚ) ^ r - 1) * bernoulli' r / (r : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 1 k, coatesWilesHom_apply, Nat.add_sub_cancel]
  change PowerSeries.constantCoeff
      (((mahlerDiffOp ℚ)^[k]) (colemanInvDlog (circularColemanUnit c))) =
    ((c : ℚ) ^ (k + 1) - 1) * bernoulli' (k + 1) / ((k + 1 : ℕ) : ℚ)
  rw [constantCoeff_iterate_mahlerDiffOp_eq_factorial_mul_coeff]
  have hgen := congrArg (PowerSeries.coeff (k + 1))
    (X_mul_subst_expSubOne_colemanInvDlog_circularColemanUnit c)
  rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_rescale] at hgen
  simp only [bernoulli'PowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply] at hgen
  rw [hgen]
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- **Coates–Wiles Bernoulli Polynomial Formula (`r ≥ 2`)**: for every `r ≥ 2` and `c ≥ 1`,
`coatesWilesHom ℚ r (circularColemanUnit c) = ((c : ℚ)^r - 1) * B_r(0) / r`. -/
theorem coatesWilesHom_circularColemanUnit_eq_bernoulli_eval_zero (c : ℕ) [NeZero c] {r : ℕ}
    (hr : 2 ≤ r) :
    coatesWilesHom ℚ r (Additive.ofMul (circularColemanUnit c)) =
      ((c : ℚ) ^ r - 1) * (Polynomial.bernoulli r).eval 0 / (r : ℚ) := by
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) hr
  have hr_ne : r ≠ 1 := by omega
  rw [coatesWilesHom_circularColemanUnit_eq_bernoulli' c hr1, Polynomial.bernoulli_eval_zero,
    bernoulli_eq_bernoulli'_of_ne_one hr_ne]

/-- Exact Coates–Wiles evaluation at `r = 1`: `(c - 1) / 2 = (1 - c) * B_1(0)`. -/
theorem coatesWilesHom_one_circularColemanUnit (c : ℕ) [NeZero c] :
    coatesWilesHom ℚ 1 (Additive.ofMul (circularColemanUnit c)) = ((c : ℚ) - 1) / 2 ∧
      coatesWilesHom ℚ 1 (Additive.ofMul (circularColemanUnit c)) =
        (1 - (c : ℚ)) * (Polynomial.bernoulli 1).eval 0 := by
  have h := coatesWilesHom_circularColemanUnit_eq_bernoulli' c (le_rfl : 1 ≤ 1)
  rw [pow_one, bernoulli'_one, Nat.cast_one, div_one] at h
  refine ⟨by linear_combination h, ?_⟩
  rw [Polynomial.bernoulli_eval_zero, bernoulli_one]
  linear_combination h

/-- Exact Coates–Wiles evaluation at `r = 2`: `(c^2 - 1) / 12 = (c^2 - 1) * B_2(0) / 2`. -/
theorem coatesWilesHom_two_circularColemanUnit (c : ℕ) [NeZero c] :
    coatesWilesHom ℚ 2 (Additive.ofMul (circularColemanUnit c)) = ((c : ℚ) ^ 2 - 1) / 12 ∧
      coatesWilesHom ℚ 2 (Additive.ofMul (circularColemanUnit c)) =
        ((c : ℚ) ^ 2 - 1) * (Polynomial.bernoulli 2).eval 0 / 2 := by
  have h := coatesWilesHom_circularColemanUnit_eq_bernoulli_eval_zero c (le_rfl : 2 ≤ 2)
  refine ⟨?_, by simpa using h⟩
  rw [h, Polynomial.bernoulli_eval_zero, bernoulli_two]
  ring

/-- Exact Coates–Wiles evaluation at `r = 3`: `0 = (c^3 - 1) * B_3(0) / 3`. -/
theorem coatesWilesHom_three_circularColemanUnit (c : ℕ) [NeZero c] :
    coatesWilesHom ℚ 3 (Additive.ofMul (circularColemanUnit c)) = 0 ∧
      coatesWilesHom ℚ 3 (Additive.ofMul (circularColemanUnit c)) =
        ((c : ℚ) ^ 3 - 1) * (Polynomial.bernoulli 3).eval 0 / 3 := by
  have h := coatesWilesHom_circularColemanUnit_eq_bernoulli_eval_zero c (by decide : 2 ≤ 3)
  refine ⟨?_, by simpa using h⟩
  rw [h, Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd (by decide) (by decide),
    mul_zero, zero_div]

/-- Exact Coates–Wiles evaluation at `r = 4`: `-(c^4 - 1) / 120 = (c^4 - 1) * B_4(0) / 4`. -/
theorem coatesWilesHom_four_circularColemanUnit (c : ℕ) [NeZero c] :
    coatesWilesHom ℚ 4 (Additive.ofMul (circularColemanUnit c)) = -((c : ℚ) ^ 4 - 1) / 120 ∧
      coatesWilesHom ℚ 4 (Additive.ofMul (circularColemanUnit c)) =
        ((c : ℚ) ^ 4 - 1) * (Polynomial.bernoulli 4).eval 0 / 4 := by
  have h := coatesWilesHom_circularColemanUnit_eq_bernoulli_eval_zero c (by decide : 2 ≤ 4)
  refine ⟨?_, by simpa using h⟩
  rw [h, Polynomial.bernoulli_eval_zero, bernoulli_eq_bernoulli'_of_ne_one (by decide),
    bernoulli'_four]
  ring

end CoatesWilesBernoulliFormula

/-! ### 6. Cyclotomic Frobenius scaling `(1 - p^(r - 1))` and degree-`2` twisted Coleman units -/

section FrobeniusAndCyclotomicTwists

/-- The cyclotomic Frobenius substitution series `(1 + X)^p - 1 ∈ PowerSeries R`. -/
noncomputable def frobeniusSubst (R : Type*) [CommRing R] (p : ℕ) : PowerSeries R :=
  (1 + PowerSeries.X : PowerSeries R) ^ p - 1

@[scoped simp] theorem constantCoeff_frobeniusSubst (R : Type*) [CommRing R] (p : ℕ) :
    PowerSeries.constantCoeff (frobeniusSubst R p) = 0 := by
  rw [frobeniusSubst, map_sub, constantCoeff_one_add_X_pow, map_one, sub_self]

theorem hasSubst_frobeniusSubst (R : Type*) [CommRing R] (p : ℕ) :
    PowerSeries.HasSubst (frobeniusSubst R p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_frobeniusSubst R p)

/-- Coleman's cyclotomic Frobenius ring endomorphism `φ_p : f(X) ↦ f((1 + X)^p - 1)`. -/
noncomputable def frobeniusSeriesHom (R : Type*) [CommRing R] (p : ℕ) :
    PowerSeries R →+* PowerSeries R :=
  (PowerSeries.substAlgHom (R := R) (hasSubst_frobeniusSubst R p)).toRingHom

theorem frobeniusSeriesHom_apply {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) :
    frobeniusSeriesHom R p f = f.subst (frobeniusSubst R p) :=
  PowerSeries.coe_substAlgHom (R := R) (hasSubst_frobeniusSubst R p) ▸ rfl

@[scoped simp]
theorem frobeniusSeriesHom_one_add_X (R : Type*) [CommRing R] (p : ℕ) :
    frobeniusSeriesHom R p (1 + PowerSeries.X) = (1 + PowerSeries.X) ^ p := by
  change (PowerSeries.substAlgHom (R := R) (hasSubst_frobeniusSubst R p)) (1 + PowerSeries.X) =
    (1 + PowerSeries.X) ^ p
  rw [map_add, map_one, PowerSeries.substAlgHom_X, frobeniusSubst]
  ring

theorem constantCoeff_frobeniusSeriesHom {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) :
    PowerSeries.constantCoeff (frobeniusSeriesHom R p f) = PowerSeries.constantCoeff f := by
  rw [frobeniusSeriesHom_apply]
  simpa [PowerSeries.constantCoeff_eq] using
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := R)
      (constantCoeff_frobeniusSubst R p) f

/-- Intertwining relation `D(φ_p(f)) = p • φ_p(D(f))` between `mahlerDiffOp` and `φ_p`. -/
theorem mahlerDiffOp_frobeniusSeriesHom {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) :
    mahlerDiffOp R (frobeniusSeriesHom R p f) = p • frobeniusSeriesHom R p (mahlerDiffOp R f) := by
  rw [frobeniusSeriesHom_apply, mahlerDiffOp_apply,
    PowerSeries.derivative_subst (hasSubst_frobeniusSubst R p)]
  have hdf : (1 + PowerSeries.X) * PowerSeries.derivative (frobeniusSubst R p) =
      p • (1 + PowerSeries.X : PowerSeries R) ^ p := by
    change mahlerDiffOp R (frobeniusSubst R p) = p • (1 + PowerSeries.X : PowerSeries R) ^ p
    rw [frobeniusSubst, map_sub, mahlerDiffOp_one_add_X_pow, mahlerDiffOp_one, sub_zero]
  have hmul : (1 + PowerSeries.X) *
        ((PowerSeries.derivative f).subst (frobeniusSubst R p) *
          PowerSeries.derivative (frobeniusSubst R p)) =
      ((1 + PowerSeries.X) * PowerSeries.derivative (frobeniusSubst R p)) *
        (PowerSeries.derivative f).subst (frobeniusSubst R p) := by ring
  rw [hmul, hdf, smul_mul_assoc]
  congr 1
  rw [mahlerDiffOp_apply, ← frobeniusSeriesHom_apply, map_mul, frobeniusSeriesHom_one_add_X,
    frobeniusSeriesHom_apply]

theorem iterate_mahlerDiffOp_frobeniusSeriesHom {R : Type*} [CommRing R] (p k : ℕ)
    (f : PowerSeries R) :
    ((mahlerDiffOp R)^[k]) (frobeniusSeriesHom R p f) =
      (p ^ k) • frobeniusSeriesHom R p (((mahlerDiffOp R)^[k]) f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_nsmul,
      mahlerDiffOp_frobeniusSeriesHom, smul_smul, pow_succ]

/-- Multiplicative cyclotomic Frobenius endomorphism on `(PowerSeries R)ˣ`. -/
noncomputable def frobeniusUnitHom (R : Type*) [CommRing R] (p : ℕ) :
    (PowerSeries R)ˣ →* (PowerSeries R)ˣ :=
  Units.map (frobeniusSeriesHom R p).toMonoidHom

section FrobeniusProps

variable {R : Type*} [CommRing R]

@[scoped simp]
theorem val_frobeniusUnitHom (p : ℕ) (u : (PowerSeries R)ˣ) :
    ((frobeniusUnitHom R p u : (PowerSeries R)ˣ) : PowerSeries R) =
      frobeniusSeriesHom R p (u : PowerSeries R) := rfl

theorem colemanInvDlog_frobeniusUnitHom (p : ℕ) (u : (PowerSeries R)ˣ) :
    colemanInvDlog (frobeniusUnitHom R p u) = p • frobeniusSeriesHom R p (colemanInvDlog u) := by
  rw [colemanInvDlog_eq_inv_mul_mahlerDiffOp, colemanInvDlog_eq_inv_mul_mahlerDiffOp,
    val_frobeniusUnitHom, mahlerDiffOp_frobeniusSeriesHom, map_mul]
  change (frobeniusSeriesHom R p ↑u⁻¹) * (p • frobeniusSeriesHom R p (mahlerDiffOp R ↑u)) =
    p • (frobeniusSeriesHom R p ↑u⁻¹ * frobeniusSeriesHom R p (mahlerDiffOp R ↑u))
  rw [mul_smul_comm]

theorem coatesWilesDeriv_frobeniusUnitHom (p : ℕ) {r : ℕ} (hr : 1 ≤ r) (u : (PowerSeries R)ˣ) :
    coatesWilesDeriv R r (frobeniusUnitHom R p u) = (p : R) ^ r * coatesWilesDeriv R r u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 1 k, coatesWilesDeriv_eq_constantCoeff, coatesWilesDeriv_eq_constantCoeff,
    Nat.add_sub_cancel, colemanInvDlog_frobeniusUnitHom, ← Nat.cast_smul_eq_nsmul R p,
    iterate_mahlerDiffOp_smul, iterate_mahlerDiffOp_frobeniusSeriesHom,
    ← Nat.cast_smul_eq_nsmul R (p ^ k), smul_smul, Algebra.smul_def, map_mul,
    PowerSeries.algebraMap_eq, PowerSeries.constantCoeff_C, constantCoeff_frobeniusSeriesHom,
    Nat.cast_pow, pow_succ']

/-- Coleman's Euler-depleted Frobenius unit `u^p * φ_p(u)⁻¹ ∈ (PowerSeries R)ˣ`. -/
noncomputable def eulerDepletedUnit (p : ℕ) (u : (PowerSeries R)ˣ) : (PowerSeries R)ˣ :=
  u ^ p * (frobeniusUnitHom R p u)⁻¹

/-- **Frobenius `(1 - p^(r - 1))` Scaling Law**: for every `r ≥ 1`,
`coatesWilesHom R r (eulerDepletedUnit p u) = p * (1 - p^(r - 1)) * coatesWilesHom R r u`. -/
theorem coatesWilesHom_eulerDepletedUnit (p : ℕ) {r : ℕ} (hr : 1 ≤ r) (u : (PowerSeries R)ˣ) :
    coatesWilesHom R r (Additive.ofMul (eulerDepletedUnit p u)) =
      (p : R) * (1 - (p : R) ^ (r - 1)) * coatesWilesHom R r (Additive.ofMul u) := by
  rw [← coatesWilesDeriv_def, ← coatesWilesDeriv_def, eulerDepletedUnit, coatesWilesDeriv_mul,
    coatesWilesDeriv_pow, coatesWilesDeriv_inv, coatesWilesDeriv_frobeniusUnitHom p hr,
    nsmul_eq_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 1 k, Nat.add_sub_cancel, pow_succ']
  ring

end FrobeniusProps

/-- Normalized rational `(1 - p^(r - 1))` Euler-factor scaling on `eulerDepletedUnit p u`. -/
theorem inv_natCast_mul_coatesWilesHom_eulerDepletedUnit_rat (p : ℕ) [NeZero p] {r : ℕ}
    (hr : 1 ≤ r) (u : (PowerSeries ℚ)ˣ) :
    (p : ℚ)⁻¹ * coatesWilesHom ℚ r (Additive.ofMul (eulerDepletedUnit p u)) =
      (1 - (p : ℚ) ^ (r - 1)) * coatesWilesHom ℚ r (Additive.ofMul u) := by
  rw [coatesWilesHom_eulerDepletedUnit p hr]
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp

/-- The degree-`2` cyclotomic extension `ℚ(ζ₃) = AdjoinRoot (Polynomial.cyclotomic 3 ℚ)`. -/
abbrev CycloThreeRat : Type := AdjoinRoot (Polynomial.cyclotomic 3 ℚ)

/-- The canonical primitive cube root of unity `ζ₃` in `CycloThreeRat`. -/
noncomputable def zetaThree : CycloThreeRat := AdjoinRoot.root (Polynomial.cyclotomic 3 ℚ)

theorem finrank_cycloThreeRat : Module.finrank ℚ CycloThreeRat = 2 := by
  have hmonic : (Polynomial.cyclotomic 3 ℚ).Monic := Polynomial.cyclotomic.monic 3 ℚ
  have hdeg : Module.finrank ℚ CycloThreeRat = (Polynomial.cyclotomic 3 ℚ).natDegree :=
    (AdjoinRoot.powerBasis' hmonic).finrank.trans (AdjoinRoot.powerBasis'_dim hmonic)
  rw [hdeg, Polynomial.cyclotomic_three]
  compute_degree!

theorem two_le_finrank_cycloThreeRat : 2 ≤ Module.finrank ℚ CycloThreeRat := by
  rw [finrank_cycloThreeRat]

theorem zetaThree_sq_add_zetaThree_add_one : zetaThree ^ 2 + zetaThree + 1 = 0 := by
  have h0 :
      Polynomial.eval₂ (algebraMap ℚ CycloThreeRat) zetaThree (Polynomial.cyclotomic 3 ℚ) = 0 :=
    AdjoinRoot.eval₂_root (Polynomial.cyclotomic 3 ℚ)
  have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ CycloThreeRat) zetaThree)
    (Polynomial.cyclotomic_three ℚ)
  rw [h0] at h1
  simpa using h1.symm

theorem zetaThree_pow_three : zetaThree ^ 3 = 1 := by
  linear_combination (zetaThree - 1) * zetaThree_sq_add_zetaThree_add_one

private theorem inv_three_mul_three_cycloThreeRat :
    algebraMap ℚ CycloThreeRat (1 / 3) * 3 = 1 := by
  rw [← map_ofNat (algebraMap ℚ CycloThreeRat) 3, ← map_mul]
  norm_num

/-- The scalar unit `1 - ζ₃ ∈ CycloThreeRatˣ` with inverse `(1 / 3) * (2 + ζ₃)`. -/
noncomputable def oneSubZetaThreeUnit : CycloThreeRatˣ where
  val := 1 - zetaThree
  inv := algebraMap ℚ CycloThreeRat (1 / 3) * (2 + zetaThree)
  val_inv := by
    linear_combination inv_three_mul_three_cycloThreeRat -
      algebraMap ℚ CycloThreeRat (1 / 3) * zetaThree_sq_add_zetaThree_add_one
  inv_val := by
    linear_combination inv_three_mul_three_cycloThreeRat -
      algebraMap ℚ CycloThreeRat (1 / 3) * zetaThree_sq_add_zetaThree_add_one

/-- The conjugate scalar unit `1 - ζ₃² ∈ CycloThreeRatˣ` with inverse `(1 / 3) * (2 + ζ₃²)`. -/
noncomputable def oneSubZetaThreeSqUnit : CycloThreeRatˣ where
  val := 1 - zetaThree ^ 2
  inv := algebraMap ℚ CycloThreeRat (1 / 3) * (2 + zetaThree ^ 2)
  val_inv := by
    linear_combination inv_three_mul_three_cycloThreeRat -
      algebraMap ℚ CycloThreeRat (1 / 3) * (zetaThree ^ 2 - zetaThree + 1) *
        zetaThree_sq_add_zetaThree_add_one
  inv_val := by
    linear_combination inv_three_mul_three_cycloThreeRat -
      algebraMap ℚ CycloThreeRat (1 / 3) * (zetaThree ^ 2 - zetaThree + 1) *
        zetaThree_sq_add_zetaThree_add_one

/-- First cyclotomic-twisted Coleman unit `1 - ζ₃ (1 + X) ∈ (PowerSeries CycloThreeRat)ˣ`. -/
noncomputable def cycloThreeTwistedUnitOne : (PowerSeries CycloThreeRat)ˣ :=
  unitOfConstantCoeffUnit (1 - PowerSeries.C zetaThree * (1 + PowerSeries.X)) oneSubZetaThreeUnit
    (by
      rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, map_add, map_one,
        PowerSeries.constantCoeff_X, add_zero, mul_one]
      rfl)

/-- Conjugate cyclotomic-twisted Coleman unit `1 - ζ₃² (1 + X) ∈ (PowerSeries CycloThreeRat)ˣ`. -/
noncomputable def cycloThreeTwistedUnitSq : (PowerSeries CycloThreeRat)ˣ :=
  unitOfConstantCoeffUnit (1 - PowerSeries.C (zetaThree ^ 2) * (1 + PowerSeries.X))
    oneSubZetaThreeSqUnit (by
      rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, map_add, map_one,
        PowerSeries.constantCoeff_X, add_zero, mul_one]
      rfl)

/-- **Cyclotomic Norm Factorization**: the product of `1 - ζ₃(1 + X)` and `1 - ζ₃²(1 + X)` in
`(PowerSeries CycloThreeRat)ˣ` equals `1 + (1 + X) + (1 + X)^2`. -/
theorem val_cycloThreeTwistedUnit_mul_eq_circularColemanSeries :
    ((cycloThreeTwistedUnitOne * cycloThreeTwistedUnitSq : (PowerSeries CycloThreeRat)ˣ) :
        PowerSeries CycloThreeRat) = circularColemanSeries CycloThreeRat 3 := by
  rw [Units.val_mul, cycloThreeTwistedUnitOne, cycloThreeTwistedUnitSq]
  simp only [val_unitOfConstantCoeffUnit, circularColemanSeries, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, pow_one, map_pow]
  set z : PowerSeries CycloThreeRat := PowerSeries.C zetaThree
  have hz : z ^ 2 + z + 1 = 0 := by
    change PowerSeries.C zetaThree ^ 2 + PowerSeries.C zetaThree + 1 = 0
    rw [← map_pow, ← map_add, ← map_one (PowerSeries.C (R := CycloThreeRat)), ← map_add,
      zetaThree_sq_add_zetaThree_add_one, map_zero]
  have hz3 : z ^ 3 = 1 := by
    change PowerSeries.C zetaThree ^ 3 = 1
    rw [← map_pow, zetaThree_pow_three, map_one]
  linear_combination -(1 + PowerSeries.X) * hz + (1 + PowerSeries.X) ^ 2 * hz3

/-- Exact `coatesWilesHom` additivity and Frobenius `(1 - 3^(r - 1))` trace scaling on the
degree-`2` cyclotomic-twisted Coleman unit product over `AdjoinRoot (Polynomial.cyclotomic 3 ℚ)`. -/
theorem coatesWilesHom_cycloThreeTwistedUnit_additivity_and_frobenius :
    coatesWilesHom CycloThreeRat 2
        (Additive.ofMul (cycloThreeTwistedUnitOne * cycloThreeTwistedUnitSq)) =
      coatesWilesHom CycloThreeRat 2 (Additive.ofMul cycloThreeTwistedUnitOne) +
        coatesWilesHom CycloThreeRat 2 (Additive.ofMul cycloThreeTwistedUnitSq) ∧
    coatesWilesHom CycloThreeRat 2
        (Additive.ofMul (cycloThreeTwistedUnitOne * cycloThreeTwistedUnitSq)) =
      algebraMap ℚ CycloThreeRat (2 / 3) ∧
    coatesWilesHom CycloThreeRat 2
        (Additive.ofMul
          (eulerDepletedUnit 3 (cycloThreeTwistedUnitOne * cycloThreeTwistedUnitSq))) =
      algebraMap ℚ CycloThreeRat ((3 : ℚ) * (1 - (3 : ℚ) ^ 1) * (2 / 3)) := by
  let u3 : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  let hu3 : (u3 : ℚ) = ((3 : ℕ) : ℚ) := by norm_num [u3]
  have hprod_eq : cycloThreeTwistedUnitOne * cycloThreeTwistedUnitSq =
      Units.map (PowerSeries.map (algebraMap ℚ CycloThreeRat)).toMonoidHom
        (rawCircularColeman 3 u3 hu3) := by
    apply Units.ext
    rw [val_cycloThreeTwistedUnit_mul_eq_circularColemanSeries]
    exact (map_circularColemanSeries (algebraMap ℚ CycloThreeRat) 3).symm
  have hval2 : coatesWilesHom CycloThreeRat 2
      (Additive.ofMul (cycloThreeTwistedUnitOne * cycloThreeTwistedUnitSq)) =
      algebraMap ℚ CycloThreeRat (2 / 3) := by
    rw [← coatesWilesDeriv_def, hprod_eq, ← map_coatesWilesDeriv]
    congr 1
    rw [← coatesWilesDeriv_normedCircularColeman_eq_raw 2 3 u3 hu3, coatesWilesDeriv_def]
    have hq := twelve_mul_coatesWilesHom_two_normedCircularColeman 3 u3 hu3
    norm_num at hq
    linarith
  refine ⟨?_, hval2, ?_⟩
  · exact (coatesWilesHom CycloThreeRat 2).map_add
      (Additive.ofMul cycloThreeTwistedUnitOne) (Additive.ofMul cycloThreeTwistedUnitSq)
  · rw [coatesWilesHom_eulerDepletedUnit 3 (by decide : 1 ≤ 2), hval2]
    have hcast : ((3 : ℕ) : CycloThreeRat) * (1 - ((3 : ℕ) : CycloThreeRat) ^ (2 - 1)) =
        algebraMap ℚ CycloThreeRat ((3 : ℚ) * (1 - (3 : ℚ) ^ 1)) := by
      have h21 : 2 - 1 = 1 := rfl
      rw [h21, pow_one, pow_one, map_mul, map_sub, map_one, map_ofNat, Nat.cast_ofNat]
    rw [hcast, ← map_mul]

end FrobeniusAndCyclotomicTwists

/-! ### 7. Concrete producers (`c = 5, 7` over `ℚ` and `ZMod 11`) and sharpness theorems -/

section ConcreteProducersAndSharpness

/-- Explicit `c = 5` circular Coleman unit in `(PowerSeries ℚ)ˣ`. -/
noncomputable def circularColemanUnitFiveRat : (PowerSeries ℚ)ˣ := circularColemanUnit 5

/-- Explicit `c = 7` circular Coleman unit in `(PowerSeries ℚ)ˣ`. -/
noncomputable def circularColemanUnitSevenRat : (PowerSeries ℚ)ˣ := circularColemanUnit 7

/-- Exact Coates–Wiles values for `c = 5` over `ℚ` at `r = 1, 2, 3, 4` (`2`, `2`, `0`, `-26/5`). -/
theorem coatesWilesHom_circularColemanUnitFiveRat :
    coatesWilesHom ℚ 1 (Additive.ofMul circularColemanUnitFiveRat) = 2 ∧
    coatesWilesHom ℚ 2 (Additive.ofMul circularColemanUnitFiveRat) = 2 ∧
    coatesWilesHom ℚ 3 (Additive.ofMul circularColemanUnitFiveRat) = 0 ∧
    coatesWilesHom ℚ 4 (Additive.ofMul circularColemanUnitFiveRat) = -26 / 5 := by
  refine ⟨?_, ?_, (coatesWilesHom_three_circularColemanUnit 5).1, ?_⟩
  · simpa [circularColemanUnitFiveRat] using
      (coatesWilesHom_one_circularColemanUnit 5).1.trans (by norm_num)
  · simpa [circularColemanUnitFiveRat] using
      (coatesWilesHom_two_circularColemanUnit 5).1.trans (by norm_num)
  · simpa [circularColemanUnitFiveRat] using
      (coatesWilesHom_four_circularColemanUnit 5).1.trans (by norm_num)

/-- Exact Coates–Wiles values for `c = 7` over `ℚ` at `r = 1, 2, 3, 4` (`3`, `4`, `0`, `-20`). -/
theorem coatesWilesHom_circularColemanUnitSevenRat :
    coatesWilesHom ℚ 1 (Additive.ofMul circularColemanUnitSevenRat) = 3 ∧
    coatesWilesHom ℚ 2 (Additive.ofMul circularColemanUnitSevenRat) = 4 ∧
    coatesWilesHom ℚ 3 (Additive.ofMul circularColemanUnitSevenRat) = 0 ∧
    coatesWilesHom ℚ 4 (Additive.ofMul circularColemanUnitSevenRat) = -20 := by
  refine ⟨?_, ?_, (coatesWilesHom_three_circularColemanUnit 7).1, ?_⟩
  · simpa [circularColemanUnitSevenRat] using
      (coatesWilesHom_one_circularColemanUnit 7).1.trans (by norm_num)
  · simpa [circularColemanUnitSevenRat] using
      (coatesWilesHom_two_circularColemanUnit 7).1.trans (by norm_num)
  · simpa [circularColemanUnitSevenRat] using
      (coatesWilesHom_four_circularColemanUnit 7).1.trans (by norm_num)

/-- Explicit `c = 5` circular Coleman unit in `(PowerSeries (ZMod 11))ˣ`. -/
noncomputable def circularColemanUnitFiveZMod11 : (PowerSeries (ZMod 11))ˣ :=
  @circularColemanUnitZMod 5 11 ⟨by decide⟩

/-- Explicit `c = 7` circular Coleman unit in `(PowerSeries (ZMod 11))ˣ`. -/
noncomputable def circularColemanUnitSevenZMod11 : (PowerSeries (ZMod 11))ˣ :=
  @circularColemanUnitZMod 7 11 ⟨by decide⟩

/-- Exact non-vanishing Coates–Wiles values for `c = 5` and `c = 7` over `ZMod 11` (`r = 1, 2, 4`),
matching `(25 - 1) / 12 = 2` at `c = 5, r = 2` and `(49 - 1) / 12 = 4` at `c = 7, r = 2`. -/
theorem coatesWilesHom_circularColemanUnit_five_and_seven_zmod11 :
    coatesWilesHom (ZMod 11) 1 (Additive.ofMul circularColemanUnitFiveZMod11) = 2 ∧
    coatesWilesHom (ZMod 11) 2 (Additive.ofMul circularColemanUnitFiveZMod11) = 2 ∧
    coatesWilesHom (ZMod 11) 4 (Additive.ofMul circularColemanUnitFiveZMod11) = 8 ∧
    coatesWilesHom (ZMod 11) 2 (Additive.ofMul circularColemanUnitSevenZMod11) = 4 ∧
    (2 : ZMod 11) ≠ 0 ∧ (4 : ZMod 11) ≠ 0 := by
  let u5 := ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 11)
  let u7 := ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 11)
  have h5_1 : 2 * coatesWilesHom (ZMod 11) 1 (Additive.ofMul circularColemanUnitFiveZMod11) =
      (5 : ZMod 11) - 1 :=
    two_mul_coatesWilesHom_one_normedCircularColeman 5 u5 (ZMod.coe_unitOfCoprime 5 _)
  have h5_2 : 12 * coatesWilesHom (ZMod 11) 2 (Additive.ofMul circularColemanUnitFiveZMod11) =
      (5 : ZMod 11) ^ 2 - 1 :=
    twelve_mul_coatesWilesHom_two_normedCircularColeman 5 u5 (ZMod.coe_unitOfCoprime 5 _)
  have h5_4 : 120 * coatesWilesHom (ZMod 11) 4 (Additive.ofMul circularColemanUnitFiveZMod11) =
      -((5 : ZMod 11) ^ 4 - 1) :=
    oneHundredTwenty_mul_coatesWilesHom_four_normedCircularColeman 5 u5
      (ZMod.coe_unitOfCoprime 5 _)
  have h7_2 : 12 * coatesWilesHom (ZMod 11) 2 (Additive.ofMul circularColemanUnitSevenZMod11) =
      (7 : ZMod 11) ^ 2 - 1 :=
    twelve_mul_coatesWilesHom_two_normedCircularColeman 7 u7 (ZMod.coe_unitOfCoprime 7 _)
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · have h6 : (6 : ZMod 11) * 2 = 1 := by decide
    calc
      coatesWilesHom (ZMod 11) 1 (Additive.ofMul circularColemanUnitFiveZMod11) =
          6 * (2 * coatesWilesHom (ZMod 11) 1 (Additive.ofMul circularColemanUnitFiveZMod11)) := by
          rw [← mul_assoc, h6, one_mul]
      _ = 6 * ((5 : ZMod 11) - 1) := by rw [h5_1]
      _ = 2 := by decide
  · rw [(by decide : (12 : ZMod 11) = 1), one_mul] at h5_2
    exact h5_2.trans (by decide)
  · rw [(by decide : (120 : ZMod 11) = -1), neg_one_mul, neg_inj] at h5_4
    exact h5_4.trans (by decide)
  · rw [(by decide : (12 : ZMod 11) = 1), one_mul] at h7_2
    exact h7_2.trans (by decide)

/-- **Sharpness #1a (Non-invertibility of raw `(1 + X) - 1 = X`)**: over any nontrivial commutative
ring `R`, `(1 + X) - 1 = X` has constant term `0` and is NOT a unit in `PowerSeries R`. -/
theorem not_isUnit_one_add_X_sub_one (R : Type*) [CommRing R] [Nontrivial R] :
    (1 + PowerSeries.X : PowerSeries R) - 1 = PowerSeries.X ∧
    PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries R) - 1) = 0 ∧
    ¬ IsUnit ((1 + PowerSeries.X : PowerSeries R) - 1) := by
  have hX : (1 + PowerSeries.X : PowerSeries R) - 1 = PowerSeries.X := by ring
  have hc : PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries R) - 1) = 0 := by
    rw [hX, PowerSeries.constantCoeff_X]
  refine ⟨hX, hc, ?_⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, hc]
  exact not_isUnit_zero

/-- **Sharpness #1b (Sharpness of coprimality `Nat.Coprime c p` in `c`-smoothing)**: when `p ∣ c`
(`c = 11` over `ZMod 11`), `circularColemanSeries (ZMod 11) 11` is NOT a unit. -/
theorem not_isUnit_circularColemanSeries_eleven_zmod11 :
    PowerSeries.constantCoeff (circularColemanSeries (ZMod 11) 11) = 0 ∧
    ¬ IsUnit (circularColemanSeries (ZMod 11) 11) := by
  have hc : PowerSeries.constantCoeff (circularColemanSeries (ZMod 11) 11) = 0 := by
    rw [constantCoeff_circularColemanSeries]
    exact ZMod.natCast_self 11
  refine ⟨hc, ?_⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, hc]
  intro hu
  obtain ⟨u, hu0⟩ := hu
  have h01 : (0 : ZMod 11) = 1 := by
    calc
      (0 : ZMod 11) = 0 * ↑u⁻¹ := (zero_mul _).symm
      _ = (u : ZMod 11) * ↑u⁻¹ := by rw [hu0]
      _ = 1 := Units.mul_inv u
  revert h01
  decide

/-- **Sharpness #2a (Universal odd-weight `r = 3` and general odd `r ≥ 3` parity vanishing)**:
for every `c ≥ 1` and every odd `r ≥ 3`, `coatesWilesHom ℚ r (circularColemanUnit c) = 0`. -/
theorem coatesWilesHom_odd_vanishing_sharpness (c : ℕ) [NeZero c] {r : ℕ} (hodd : Odd r)
    (hr : 3 ≤ r) :
    coatesWilesHom ℚ r (Additive.ofMul (circularColemanUnit c)) = 0 ∧
    coatesWilesHom ℚ 3 (Additive.ofMul (circularColemanUnit c)) = 0 := by
  refine ⟨?_, (coatesWilesHom_three_circularColemanUnit c).1⟩
  rw [coatesWilesHom_circularColemanUnit_eq_bernoulli_eval_zero c (by omega),
    Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd hodd (by omega), mul_zero, zero_div]

/-- **Sharpness #2b (Degeneracy at `c = 1` and Euler-factor vanishing at `r = 1`)**. -/
theorem coatesWilesHom_trivial_c_one_and_weight_one_euler_zero {R : Type*} [CommRing R]
    (p r : ℕ) (u : (PowerSeries R)ˣ) :
    coatesWilesHom ℚ r (Additive.ofMul (circularColemanUnit 1)) = 0 ∧
    coatesWilesHom R 1 (Additive.ofMul (eulerDepletedUnit p u)) = 0 := by
  constructor
  · have h1 : circularColemanUnit 1 = 1 := by
      ext
      simp [circularColemanUnit, circularColemanSeries]
    rw [h1]
    exact (coatesWilesHom ℚ r).map_zero
  · rw [coatesWilesHom_eulerDepletedUnit p (le_rfl : 1 ≤ 1)]
    simp

end ConcreteProducersAndSharpness

end NumberTheory.Iwasawa.KatoSyntomic.ColemanLogDerivative
