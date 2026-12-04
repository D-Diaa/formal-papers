module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hasse-Invariant Divisibility, Formal Quotients, and Weight-Shift $p$-Adic Congruences

On an integral model of a PEL-type Shimura variety at a prime $p$ of good reduction (Hida,
*p-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs in Mathematics, 2004,
§§6.4.2, 8.4–8.5, Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, LMS
Monographs 36, 2013, §7.3, Katz, *p-adic properties of modular schemes and modular forms*,
Lecture Notes in Mathematics 350, 1973, Theorem 1.7.1), formal completion along an ordinary CM
point identifies the local moduli ring with `MvPowerSeries σ R` in the Serre–Tate formal torus
coordinates:

1. **Ordinary Hasse power series and formal quotient operators**: `IsOrdinaryHasseSeries`,
   `hasseSeriesUnit`, `hasseFormalDiv`, `hasseFormalDivLinearEquiv`, cancellation and exponent
   laws, and mod-`I` congruence invariance (`coeff_sub_mem_ideal_iff_hasseFormalDiv`).
2. **Igusa-normalized Hasse expansions and Katz–Hida weight-shift congruences**:
   `IsIgusaNormalizedHasse`, prime binomial lifting `pow_prime_sub_one_mem_span_pow_succ`,
   `igusaHassePow_congruent_one`, and `katzHida_weightShift_congruence`.
3. **Katz–Lan Hasse exact sequences and iterative mod-$p^n$ factorization**:
   `IsModPFaithfulExpansion`, `IsSupersingularHasseExact`, `IsPadicSeparatedModule`,
   `HasseExpansionSequence`, `mulHasse_injective`, `exists_hasse_factorization_mod_pow`, and
   `katzHida_twoForm_weight_alignment`.
4. **Unconditional polynomial realizations and supersingular sharpness**:
   `bivariateIgusaHasseSeries`, `bivariatePolynomialHasseSequence`,
   `nontrivialSupersingularHasseSequence`, `supersingularHasseSeries`, and
   `not_isUnit_supersingular_hasse_series`.
-/

@[expose] public section

open scoped nonZeroDivisors

namespace UnitaryShimura.SerreTateCompletion.HasseDivisibility

/-! ### 1. Ordinary Hasse Power Series, Formal Quotient Operators, and Ideal Congruences -/

section OrdinaryFormalDivision

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- A multivariate formal power series `H_st : MvPowerSeries σ R` is an ordinary Hasse power series
if its constant term `MvPowerSeries.constantCoeff H_st` is a unit in `R`
(`\label{def:st-hasse-ordinary-unit}`). -/
def IsOrdinaryHasseSeries (H_st : MvPowerSeries σ R) : Prop :=
  IsUnit (MvPowerSeries.constantCoeff H_st)

/-- Definitional unfolding equality for `IsOrdinaryHasseSeries`. -/
theorem isOrdinaryHasseSeries_def (H_st : MvPowerSeries σ R) :
    IsOrdinaryHasseSeries H_st = IsUnit (MvPowerSeries.constantCoeff H_st) := rfl

/-- Scoped simplification equivalence for `IsOrdinaryHasseSeries`. -/
@[scoped simp] theorem isOrdinaryHasseSeries_iff (H_st : MvPowerSeries σ R) :
    IsOrdinaryHasseSeries H_st ↔ IsUnit (MvPowerSeries.constantCoeff H_st) := Iff.rfl

/-- Characterization of formal power-series units via `IsOrdinaryHasseSeries`
(`\label{prop:st-hasse-div-algebra}`). -/
theorem isUnit_iff_isOrdinaryHasseSeries (H_st : MvPowerSeries σ R) :
    IsUnit H_st ↔ IsOrdinaryHasseSeries H_st := MvPowerSeries.isUnit_iff_constantCoeff

/-- Every ordinary Hasse power series is invertible in `MvPowerSeries σ R`. -/
theorem IsOrdinaryHasseSeries.isUnit {H_st : MvPowerSeries σ R}
    (h_ord : IsOrdinaryHasseSeries H_st) : IsUnit H_st :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr h_ord

/-- Every unit in `MvPowerSeries σ R` is an ordinary Hasse power series. -/
theorem isOrdinaryHasseSeries_of_isUnit {H_st : MvPowerSeries σ R} (h : IsUnit H_st) :
    IsOrdinaryHasseSeries H_st := MvPowerSeries.isUnit_iff_constantCoeff.mp h

/-- The multiplicative identity `1 : MvPowerSeries σ R` is an ordinary Hasse power series. -/
theorem isOrdinaryHasseSeries_one : IsOrdinaryHasseSeries (1 : MvPowerSeries σ R) := by
  rw [isOrdinaryHasseSeries_iff, map_one]
  exact isUnit_one

/-- A constant power series `MvPowerSeries.C u` is ordinary if and only if `u` is a unit in `R`. -/
theorem isOrdinaryHasseSeries_C_iff (u : R) :
    IsOrdinaryHasseSeries (MvPowerSeries.C (σ := σ) u) ↔ IsUnit u := by
  rw [isOrdinaryHasseSeries_iff, MvPowerSeries.constantCoeff_C]

/-- Any power series whose constant coefficient equals `1` is an ordinary Hasse power series. -/
theorem isOrdinaryHasseSeries_of_constantCoeff_eq_one {H_st : MvPowerSeries σ R}
    (h1 : MvPowerSeries.constantCoeff H_st = 1) : IsOrdinaryHasseSeries H_st := by
  rw [isOrdinaryHasseSeries_iff, h1]
  exact isUnit_one

/-- Adding a series with zero constant term preserves `IsOrdinaryHasseSeries`. -/
theorem isOrdinaryHasseSeries_add_of_constantCoeff_eq_zero {H_st δ : MvPowerSeries σ R}
    (h_ord : IsOrdinaryHasseSeries H_st) (hδ : MvPowerSeries.constantCoeff δ = 0) :
    IsOrdinaryHasseSeries (H_st + δ) := by
  rw [isOrdinaryHasseSeries_iff, map_add, hδ, add_zero]
  exact h_ord

/-- Ordinary Hasse power series are closed under multiplication. -/
theorem IsOrdinaryHasseSeries.mul {H₁ H₂ : MvPowerSeries σ R}
    (h₁ : IsOrdinaryHasseSeries H₁) (h₂ : IsOrdinaryHasseSeries H₂) :
    IsOrdinaryHasseSeries (H₁ * H₂) := by
  rw [isOrdinaryHasseSeries_iff, map_mul]
  exact IsUnit.mul h₁ h₂

/-- Product characterization of `IsOrdinaryHasseSeries`. -/
theorem isOrdinaryHasseSeries_mul_iff {H₁ H₂ : MvPowerSeries σ R} :
    IsOrdinaryHasseSeries (H₁ * H₂) ↔
      IsOrdinaryHasseSeries H₁ ∧ IsOrdinaryHasseSeries H₂ := by
  rw [isOrdinaryHasseSeries_iff, isOrdinaryHasseSeries_iff, isOrdinaryHasseSeries_iff, map_mul,
    IsUnit.mul_iff]

/-- Ordinary Hasse power series are closed under natural-number powers. -/
theorem IsOrdinaryHasseSeries.pow {H_st : MvPowerSeries σ R}
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) : IsOrdinaryHasseSeries (H_st ^ m) := by
  rw [isOrdinaryHasseSeries_iff, map_pow]
  exact IsUnit.pow m h_ord

/-- Ordinary Hasse power series are preserved under coefficientwise ring homomorphisms `R →+* S`. -/
theorem IsOrdinaryHasseSeries.map (φ : R →+* S) {H_st : MvPowerSeries σ R}
    (h_ord : IsOrdinaryHasseSeries H_st) : IsOrdinaryHasseSeries (MvPowerSeries.map φ H_st) := by
  rw [isOrdinaryHasseSeries_iff, MvPowerSeries.constantCoeff_map]
  exact IsUnit.map φ h_ord

/-- Every ordinary Hasse power series is a non-zero-divisor in `MvPowerSeries σ R`. -/
theorem IsOrdinaryHasseSeries.mem_nonZeroDivisors {H_st : MvPowerSeries σ R}
    (h_ord : IsOrdinaryHasseSeries H_st) : H_st ∈ (MvPowerSeries σ R)⁰ :=
  MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff (IsUnit.mem_nonZeroDivisors h_ord)

/-- Left multiplication by an ordinary Hasse series is cancellative. -/
theorem mul_left_cancel_of_isOrdinaryHasseSeries {H_st F₁ F₂ : MvPowerSeries σ R}
    (h_ord : IsOrdinaryHasseSeries H_st) (h : H_st * F₁ = H_st * F₂) : F₁ = F₂ :=
  h_ord.isUnit.mul_left_cancel h

/-- Canonical formal power-series unit attached to an ordinary Hasse power series `H_st`
(`\label{def:st-hasse-ordinary-unit}`). -/
noncomputable def hasseSeriesUnit (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) : (MvPowerSeries σ R)ˣ :=
  h_ord.isUnit.unit

/-- The underlying power series of `hasseSeriesUnit H_st h_ord` is `H_st`. -/
theorem val_hasseSeriesUnit (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) :
    ((hasseSeriesUnit H_st h_ord : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) = H_st :=
  h_ord.isUnit.unit_spec

/-- Right-inverse identity `H_st * ↑((hasseSeriesUnit H_st h_ord)⁻¹) = 1`. -/
theorem mul_val_inv_hasseSeriesUnit (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) :
    H_st * ↑((hasseSeriesUnit H_st h_ord)⁻¹) = 1 := by
  have hu : ((hasseSeriesUnit H_st h_ord : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) *
      ↑((hasseSeriesUnit H_st h_ord)⁻¹) = 1 :=
    Units.mul_inv (hasseSeriesUnit H_st h_ord)
  rwa [val_hasseSeriesUnit] at hu

/-- Left-inverse identity `↑((hasseSeriesUnit H_st h_ord)⁻¹) * H_st = 1`. -/
theorem val_inv_hasseSeriesUnit_mul (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) :
    ↑((hasseSeriesUnit H_st h_ord)⁻¹) * H_st = 1 := by
  rw [mul_comm, mul_val_inv_hasseSeriesUnit]

/-- Identification of `(hasseSeriesUnit H_st h_ord)⁻¹` with `MvPowerSeries.invOfUnit`. -/
theorem val_inv_hasseSeriesUnit_eq_invOfUnit (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) :
    (((hasseSeriesUnit H_st h_ord)⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) =
      MvPowerSeries.invOfUnit H_st h_ord.unit := by
  have hmul : H_st * MvPowerSeries.invOfUnit H_st h_ord.unit = 1 :=
    MvPowerSeries.mul_invOfUnit H_st h_ord.unit h_ord.unit_spec.symm
  calc
    (((hasseSeriesUnit H_st h_ord)⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) =
        ↑((hasseSeriesUnit H_st h_ord)⁻¹) * (H_st * MvPowerSeries.invOfUnit H_st h_ord.unit) := by
      rw [hmul, mul_one]
    _ = (↑((hasseSeriesUnit H_st h_ord)⁻¹) * H_st) * MvPowerSeries.invOfUnit H_st h_ord.unit := by
      rw [mul_assoc]
    _ = MvPowerSeries.invOfUnit H_st h_ord.unit := by
      rw [val_inv_hasseSeriesUnit_mul, one_mul]

/-- The constant coefficient of `(hasseSeriesUnit H_st h_ord)⁻¹` is `(H_st(0))⁻¹`. -/
theorem constantCoeff_inv_hasseSeriesUnit (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) :
    MvPowerSeries.constantCoeff
        (((hasseSeriesUnit H_st h_ord)⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) =
      ↑(h_ord.unit)⁻¹ := by
  rw [val_inv_hasseSeriesUnit_eq_invOfUnit, MvPowerSeries.constantCoeff_invOfUnit]

/-- Right-inverse identity for `m`-th powers of `hasseSeriesUnit`. -/
theorem pow_mul_val_inv_pow_hasseSeriesUnit (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) :
    H_st ^ m * ↑((hasseSeriesUnit H_st h_ord)⁻¹ ^ m) = 1 := by
  have hu : (hasseSeriesUnit H_st h_ord ^ m * (hasseSeriesUnit H_st h_ord)⁻¹ ^ m :
      (MvPowerSeries σ R)ˣ) = 1 := by
    rw [inv_pow, mul_inv_cancel]
  have hval := congrArg (Units.val : (MvPowerSeries σ R)ˣ → MvPowerSeries σ R) hu
  rw [Units.val_mul, Units.val_pow_eq_pow_val, val_hasseSeriesUnit, Units.val_one] at hval
  exact hval

/-- Formal `m`-fold Hasse quotient operator `F ↦ F * (hasseSeriesUnit H_st h_ord)⁻ᵐ` on
`MvPowerSeries σ R` (`\label{def:st-hasse-ordinary-unit}`). -/
noncomputable def hasseFormalDiv (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  F * ↑((hasseSeriesUnit H_st h_ord)⁻¹ ^ m)

/-- Definitional unfolding of `hasseFormalDiv`. -/
theorem hasseFormalDiv_def (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) (F : MvPowerSeries σ R) :
    hasseFormalDiv H_st h_ord m F = F * ↑((hasseSeriesUnit H_st h_ord)⁻¹ ^ m) := rfl

/-- Zero-fold formal Hasse division is the identity (`\label{prop:st-hasse-div-algebra}`). -/
@[scoped simp] theorem hasseFormalDiv_zero (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (F : MvPowerSeries σ R) :
    hasseFormalDiv H_st h_ord 0 F = F := by
  rw [hasseFormalDiv_def, pow_zero, Units.val_one, mul_one]

/-- Formal Hasse division sends `0` to `0`. -/
@[scoped simp] theorem hasseFormalDiv_zero_right (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) : hasseFormalDiv H_st h_ord m 0 = 0 := by
  rw [hasseFormalDiv_def, zero_mul]

/-- Additivity of `hasseFormalDiv` (`\label{prop:st-hasse-div-algebra}`). -/
theorem hasseFormalDiv_add (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) (F₁ F₂ : MvPowerSeries σ R) :
    hasseFormalDiv H_st h_ord m (F₁ + F₂) =
      hasseFormalDiv H_st h_ord m F₁ + hasseFormalDiv H_st h_ord m F₂ :=
  add_mul F₁ F₂ _

/-- Subtraction compatibility of `hasseFormalDiv`. -/
theorem hasseFormalDiv_sub (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) (F₁ F₂ : MvPowerSeries σ R) :
    hasseFormalDiv H_st h_ord m (F₁ - F₂) =
      hasseFormalDiv H_st h_ord m F₁ - hasseFormalDiv H_st h_ord m F₂ :=
  sub_mul F₁ F₂ _

/-- Negation compatibility of `hasseFormalDiv`. -/
theorem hasseFormalDiv_neg (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) (F : MvPowerSeries σ R) :
    hasseFormalDiv H_st h_ord m (-F) = -hasseFormalDiv H_st h_ord m F :=
  neg_mul F _

/-- Scalar-multiplication homogeneity of `hasseFormalDiv` over `R`. -/
theorem hasseFormalDiv_smul (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) (r : R) (F : MvPowerSeries σ R) :
    hasseFormalDiv H_st h_ord m (r • F) = r • hasseFormalDiv H_st h_ord m F :=
  smul_mul_assoc r F _

/-- Left cancellation `H_st ^ m * hasseFormalDiv H_st h_ord m F = F`
(`\label{prop:st-hasse-div-algebra}`). -/
theorem mul_pow_hasseFormalDiv (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) (F : MvPowerSeries σ R) : H_st ^ m * hasseFormalDiv H_st h_ord m F = F := by
  rw [hasseFormalDiv_def, mul_left_comm, pow_mul_val_inv_pow_hasseSeriesUnit, mul_one]

/-- Right cancellation `hasseFormalDiv H_st h_ord m F * H_st ^ m = F`. -/
theorem hasseFormalDiv_mul_pow (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) (F : MvPowerSeries σ R) : hasseFormalDiv H_st h_ord m F * H_st ^ m = F := by
  rw [mul_comm, mul_pow_hasseFormalDiv]

/-- Dividing `F * H_st ^ m` by `H_st ^ m` recovers `F`. -/
@[scoped simp] theorem hasseFormalDiv_mul_pow_cancel (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) (F : MvPowerSeries σ R) :
    hasseFormalDiv H_st h_ord m (F * H_st ^ m) = F := by
  rw [hasseFormalDiv_def, mul_assoc, pow_mul_val_inv_pow_hasseSeriesUnit, mul_one]

/-- Dividing `H_st ^ m * F` by `H_st ^ m` recovers `F`. -/
@[scoped simp] theorem hasseFormalDiv_pow_mul_cancel (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) (F : MvPowerSeries σ R) :
    hasseFormalDiv H_st h_ord m (H_st ^ m * F) = F := by
  rw [mul_comm (H_st ^ m) F, hasseFormalDiv_mul_pow_cancel]

/-- Exponent additivity of formal Hasse division (`\label{prop:st-hasse-div-algebra}`). -/
theorem hasseFormalDiv_comp_add (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m₁ m₂ : ℕ) (F : MvPowerSeries σ R) :
    hasseFormalDiv H_st h_ord m₁ (hasseFormalDiv H_st h_ord m₂ F) =
      hasseFormalDiv H_st h_ord (m₁ + m₂) F := by
  rw [hasseFormalDiv_def, hasseFormalDiv_def, hasseFormalDiv_def, mul_assoc, ← Units.val_mul,
    ← pow_add, add_comm m₂ m₁]

/-- Equational characterization `G = hasseFormalDiv H_st h_ord m F ↔ H_st ^ m * G = F`. -/
theorem eq_hasseFormalDiv_iff (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) (F G : MvPowerSeries σ R) :
    G = hasseFormalDiv H_st h_ord m F ↔ H_st ^ m * G = F := by
  constructor
  · rintro rfl
    exact mul_pow_hasseFormalDiv H_st h_ord m F
  · rintro rfl
    exact (hasseFormalDiv_pow_mul_cancel H_st h_ord m G).symm

/-- Formal Hasse division is injective for every `m : ℕ`. -/
theorem hasseFormalDiv_injective (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) :
    Function.Injective (hasseFormalDiv H_st h_ord m) := by
  intro F₁ F₂ h
  calc
    F₁ = H_st ^ m * hasseFormalDiv H_st h_ord m F₁ := (mul_pow_hasseFormalDiv H_st h_ord m F₁).symm
    _ = H_st ^ m * hasseFormalDiv H_st h_ord m F₂ := by rw [h]
    _ = F₂ := mul_pow_hasseFormalDiv H_st h_ord m F₂

/-- Formal Hasse division is surjective for every `m : ℕ`. -/
theorem hasseFormalDiv_surjective (H_st : MvPowerSeries σ R) (h_ord : IsOrdinaryHasseSeries H_st)
    (m : ℕ) :
    Function.Surjective (hasseFormalDiv H_st h_ord m) :=
  fun G ↦ ⟨H_st ^ m * G, hasseFormalDiv_pow_mul_cancel H_st h_ord m G⟩

/-- The `R`-linear automorphism of `MvPowerSeries σ R` given by `m`-fold formal Hasse division
(`\label{def:st-hasse-ordinary-unit}`). -/
noncomputable def hasseFormalDivLinearEquiv (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) :
    MvPowerSeries σ R ≃ₗ[R] MvPowerSeries σ R where
  toFun := hasseFormalDiv H_st h_ord m
  map_add' := hasseFormalDiv_add H_st h_ord m
  map_smul' := hasseFormalDiv_smul H_st h_ord m
  invFun G := G * H_st ^ m
  left_inv := hasseFormalDiv_mul_pow H_st h_ord m
  right_inv := hasseFormalDiv_mul_pow_cancel H_st h_ord m

/-- Forward application of `hasseFormalDivLinearEquiv`. -/
theorem hasseFormalDivLinearEquiv_apply (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) (F : MvPowerSeries σ R) :
    hasseFormalDivLinearEquiv H_st h_ord m F = hasseFormalDiv H_st h_ord m F :=
  rfl

/-- Inverse application of `hasseFormalDivLinearEquiv` is multiplication by `H_st ^ m`. -/
theorem hasseFormalDivLinearEquiv_symm_apply (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) (G : MvPowerSeries σ R) :
    (hasseFormalDivLinearEquiv H_st h_ord m).symm G = G * H_st ^ m :=
  rfl

/-- Functoriality of `hasseFormalDiv` under any ring homomorphism `φ : R →+* S`. -/
theorem map_hasseFormalDiv (φ : R →+* S) (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (m : ℕ) (F : MvPowerSeries σ R) :
    MvPowerSeries.map φ (hasseFormalDiv H_st h_ord m F) =
      hasseFormalDiv (MvPowerSeries.map φ H_st) (h_ord.map φ) m (MvPowerSeries.map φ F) := by
  apply (eq_hasseFormalDiv_iff (MvPowerSeries.map φ H_st) (h_ord.map φ) m
    (MvPowerSeries.map φ F) _).mpr
  rw [← map_pow, ← map_mul, mul_pow_hasseFormalDiv]

/-- Cauchy-product closure on the left: if all coefficients of `A` lie in an ideal `I`, then so do
all coefficients of `A * B`. -/
theorem coeff_mul_mem_ideal_of_left (I : Ideal R) {A B : MvPowerSeries σ R}
    (hA : ∀ ν, MvPowerSeries.coeff ν A ∈ I) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (A * B) ∈ I := by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact I.sum_mem fun p _ ↦ I.mul_mem_right (MvPowerSeries.coeff p.2 B) (hA p.1)

/-- Cauchy-product closure on the right: if all coefficients of `B` lie in an ideal `I`, then so do
all coefficients of `A * B`. -/
theorem coeff_mul_mem_ideal_of_right (I : Ideal R) {A B : MvPowerSeries σ R}
    (hB : ∀ ν, MvPowerSeries.coeff ν B ∈ I) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (A * B) ∈ I := by
  rw [mul_comm]
  exact coeff_mul_mem_ideal_of_left I hB ν

/-- Exact mod-`I` congruence invariance under formal Hasse division
(`\label{thm:st-hasse-congruence-invariance}`). -/
theorem coeff_sub_mem_ideal_iff_hasseFormalDiv (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (I : Ideal R) (m : ℕ) (F₁ F₂ : MvPowerSeries σ R) :
    (∀ ν, MvPowerSeries.coeff ν (F₁ - F₂) ∈ I) ↔
      (∀ ν, MvPowerSeries.coeff ν
        (hasseFormalDiv H_st h_ord m F₁ - hasseFormalDiv H_st h_ord m F₂) ∈ I) := by
  refine ⟨fun h ν ↦ ?_, fun h ν ↦ ?_⟩
  · rw [← hasseFormalDiv_sub, hasseFormalDiv_def]
    exact coeff_mul_mem_ideal_of_left I h ν
  · have hrec : F₁ - F₂ =
        (hasseFormalDiv H_st h_ord m F₁ - hasseFormalDiv H_st h_ord m F₂) * H_st ^ m := by
      rw [← hasseFormalDiv_sub, hasseFormalDiv_mul_pow]
    rw [hrec]
    exact coeff_mul_mem_ideal_of_left I h ν

/-- Single-series ideal-coefficient invariance under `hasseFormalDiv`
(`\label{thm:st-hasse-congruence-invariance}`). -/
theorem coeff_mem_ideal_iff_hasseFormalDiv (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (I : Ideal R) (m : ℕ) (F : MvPowerSeries σ R) :
    (∀ ν, MvPowerSeries.coeff ν F ∈ I) ↔
      (∀ ν, MvPowerSeries.coeff ν (hasseFormalDiv H_st h_ord m F) ∈ I) := by
  simpa [sub_zero] using coeff_sub_mem_ideal_iff_hasseFormalDiv H_st h_ord I m F 0

/-- Exact mod-`I` congruence invariance under multiplication by `H_st ^ m`
(`\label{thm:st-hasse-congruence-invariance}`). -/
theorem coeff_sub_mem_ideal_iff_mul_pow (H_st : MvPowerSeries σ R)
    (h_ord : IsOrdinaryHasseSeries H_st) (I : Ideal R) (m : ℕ) (F₁ F₂ : MvPowerSeries σ R) :
    (∀ ν, MvPowerSeries.coeff ν (F₁ - F₂) ∈ I) ↔
      (∀ ν, MvPowerSeries.coeff ν (H_st ^ m * F₁ - H_st ^ m * F₂) ∈ I) := by
  refine ⟨fun h ν ↦ ?_, fun h ↦ ?_⟩
  · rw [← mul_sub]
    exact coeff_mul_mem_ideal_of_right I h ν
  · rw [coeff_sub_mem_ideal_iff_hasseFormalDiv H_st h_ord I m (H_st ^ m * F₁) (H_st ^ m * F₂)] at h
    simpa [hasseFormalDiv_pow_mul_cancel] using h

end OrdinaryFormalDivision

/-! ### 2. Igusa-Normalized Hasse Expansions and Katz–Hida Weight-Shift Congruences -/

section IgusaWeightShift

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- A formal power series `H_st : MvPowerSeries σ R` is Igusa-normalized modulo `p` if every
coefficient of `H_st - 1` lies in `Ideal.span {(p : R)}` (`\label{def:st-hasse-igusa-norm}`). -/
def IsIgusaNormalizedHasse (p : ℕ) (H_st : MvPowerSeries σ R) : Prop :=
  ∀ ν, MvPowerSeries.coeff ν (H_st - 1) ∈ Ideal.span {(p : R)}

/-- Definitional equality for `IsIgusaNormalizedHasse`. -/
theorem isIgusaNormalizedHasse_def (p : ℕ) (H_st : MvPowerSeries σ R) :
    IsIgusaNormalizedHasse p H_st =
      (∀ ν, MvPowerSeries.coeff ν (H_st - 1) ∈ Ideal.span {(p : R)}) := rfl

/-- Scoped simplification equivalence for `IsIgusaNormalizedHasse`. -/
@[scoped simp] theorem isIgusaNormalizedHasse_iff (p : ℕ) (H_st : MvPowerSeries σ R) :
    IsIgusaNormalizedHasse p H_st ↔
      ∀ ν, MvPowerSeries.coeff ν (H_st - 1) ∈ Ideal.span {(p : R)} := Iff.rfl

/-- The identity power series `1` is Igusa-normalized modulo every `p : ℕ`. -/
theorem isIgusaNormalizedHasse_one (p : ℕ) :
    IsIgusaNormalizedHasse p (1 : MvPowerSeries σ R) := fun ν ↦ by
  rw [sub_self, map_zero]
  exact Submodule.zero_mem _

/-- Any series of the form `1 + (p : R) • G` is Igusa-normalized modulo `p`. -/
theorem isIgusaNormalizedHasse_one_add_smul (p : ℕ) (G : MvPowerSeries σ R) :
    IsIgusaNormalizedHasse p (1 + (p : R) • G) := fun ν ↦ by
  rw [add_sub_cancel_left, map_smul, smul_eq_mul]
  exact Ideal.mem_span_singleton.mpr ⟨MvPowerSeries.coeff ν G, rfl⟩

/-- Igusa-normalized Hasse series are closed under multiplication. -/
theorem IsIgusaNormalizedHasse.mul {p : ℕ} {H₁ H₂ : MvPowerSeries σ R}
    (h₁ : IsIgusaNormalizedHasse p H₁) (h₂ : IsIgusaNormalizedHasse p H₂) :
    IsIgusaNormalizedHasse p (H₁ * H₂) := fun ν ↦ by
  have hdecomp : H₁ * H₂ - 1 = (H₁ - 1) * H₂ + (H₂ - 1) := by ring
  rw [hdecomp, map_add]
  exact Submodule.add_mem _ (coeff_mul_mem_ideal_of_left _ h₁ ν) (h₂ ν)

/-- Igusa-normalized Hasse series are closed under natural-number powers. -/
theorem IsIgusaNormalizedHasse.pow {p : ℕ} {H_st : MvPowerSeries σ R}
    (h : IsIgusaNormalizedHasse p H_st) (m : ℕ) : IsIgusaNormalizedHasse p (H_st ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using isIgusaNormalizedHasse_one p
  | succ m ih => simpa only [pow_succ] using ih.mul h

/-- Igusa-normalized Hasse series are preserved under coefficientwise ring homomorphisms. -/
theorem IsIgusaNormalizedHasse.map (φ : R →+* S) {p : ℕ} {H_st : MvPowerSeries σ R}
    (h : IsIgusaNormalizedHasse p H_st) :
    IsIgusaNormalizedHasse p (MvPowerSeries.map φ H_st) := fun ν ↦ by
  have hsub : MvPowerSeries.map φ H_st - 1 = MvPowerSeries.map φ (H_st - 1) := by
    rw [map_sub, map_one]
  rw [hsub, MvPowerSeries.coeff_map]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (h ν)
  rw [hc, map_mul, map_natCast]
  exact Ideal.mem_span_singleton.mpr ⟨φ c, rfl⟩

/-- When `(p : R) ∈ Ring.jacobson R`, every mod-`p` Igusa-normalized Hasse series is ordinary. -/
theorem IsIgusaNormalizedHasse.isOrdinaryHasseSeries_of_mem_jacobson {p : ℕ}
    {H_st : MvPowerSeries σ R} (h_ig : IsIgusaNormalizedHasse p H_st)
    (hjac : (p : R) ∈ Ring.jacobson R) : IsOrdinaryHasseSeries H_st := by
  rw [isOrdinaryHasseSeries_iff]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (h_ig 0)
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_one] at hc
  rw [eq_add_of_sub_eq hc]
  exact (Ring.mem_jacobson_iff.mp hjac) c

/-- The Katz–Hida formal weight shift `r * p ^ e * (p - 1) : ℤ` associated to `r` copies of the
`p ^ e`-th power of a weight-`(p - 1)` Hasse invariant (`\label{def:st-hasse-igusa-norm}`). -/
def hasseWeightShift (p e r : ℕ) : ℤ := (r : ℤ) * (p : ℤ) ^ e * ((p : ℤ) - 1)

/-- Definitional unfolding of `hasseWeightShift`. -/
theorem hasseWeightShift_def (p e r : ℕ) :
    hasseWeightShift p e r = (r : ℤ) * (p : ℤ) ^ e * ((p : ℤ) - 1) := rfl

/-- Zero multiplicity produces zero weight shift. -/
@[scoped simp] theorem hasseWeightShift_zero_right (p e : ℕ) : hasseWeightShift p e 0 = 0 := by
  simp [hasseWeightShift]

/-- Additivity of `hasseWeightShift` in the multiplicity parameter `r`. -/
theorem hasseWeightShift_add_right (p e r₁ r₂ : ℕ) :
    hasseWeightShift p e (r₁ + r₂) = hasseWeightShift p e r₁ + hasseWeightShift p e r₂ := by
  simp only [hasseWeightShift, Nat.cast_add]
  ring

/-- Nonnegativity of `hasseWeightShift` for `1 ≤ p`. -/
theorem hasseWeightShift_nonneg {p : ℕ} (hp : 1 ≤ p) (e r : ℕ) :
    0 ≤ hasseWeightShift p e r := by
  rw [hasseWeightShift_def]
  have hp0 : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
  positivity

/-- Principal-ideal coefficient characterization: every Taylor coefficient of `G` belongs to
`Ideal.span {a}` if and only if `G ∈ Ideal.span {MvPowerSeries.C a}`
(`\label{lem:st-hasse-binomial-step}`). -/
theorem forall_coeff_mem_span_singleton_iff (a : R) (G : MvPowerSeries σ R) :
    (∀ ν, MvPowerSeries.coeff ν G ∈ Ideal.span {a}) ↔
      G ∈ Ideal.span {MvPowerSeries.C (σ := σ) a} := by
  constructor
  · intro h
    have hex : ∀ ν : σ →₀ ℕ, ∃ c : R, MvPowerSeries.coeff ν G = a * c :=
      fun ν ↦ Ideal.mem_span_singleton.mp (h ν)
    choose c hc using hex
    let Q : MvPowerSeries σ R := fun ν ↦ c ν
    refine Ideal.mem_span_singleton.mpr ⟨Q, ?_⟩
    ext ν
    rw [MvPowerSeries.coeff_C_mul, hc ν]
    rfl
  · intro h ν
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [MvPowerSeries.coeff_C_mul]
    exact Ideal.mem_span_singleton.mpr ⟨MvPowerSeries.coeff ν Q, rfl⟩

/-- Ideal stability of congruences to `1` under arbitrary natural powers. -/
theorem pow_sub_one_mem_ideal_of_sub_one_mem {J : Ideal S} {z : S} (hz : z - 1 ∈ J) (r : ℕ) :
    z ^ r - 1 ∈ J := by
  induction r with
  | zero =>
    rw [pow_zero, sub_self]
    exact J.zero_mem
  | succ r ih =>
    have hstep : z ^ (r + 1) - 1 = z * (z ^ r - 1) + (z - 1) := by ring
    rw [hstep]
    exact J.add_mem (J.mul_mem_left z ih) hz

/-- Prime-exponent binomial lifting step in any commutative ring `S`: for prime `p` and `k ≥ 1`,
`x - 1 ∈ Ideal.span {(p : S) ^ k}` implies `x ^ p - 1 ∈ Ideal.span {(p : S) ^ (k + 1)}`
(`\label{lem:st-hasse-binomial-step}`). -/
theorem pow_prime_sub_one_mem_span_pow_succ (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {x : S} (hx : x - 1 ∈ Ideal.span {(p : S) ^ k}) :
    x ^ p - 1 ∈ Ideal.span {(p : S) ^ (k + 1)} := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  have hx_eq : x = (p : S) ^ k * y + 1 := eq_add_of_sub_eq hy
  have hexpand : x ^ p - 1 = ∑ i ∈ Finset.range p,
      ((p : S) ^ k * y) ^ (i + 1) * (1 : S) ^ (p - (i + 1)) * (p.choose (i + 1) : S) := by
    rw [hx_eq, add_pow, Finset.sum_range_succ']
    simp
  rw [hexpand]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [Ideal.mem_span_singleton]
  by_cases hi_top : i + 1 = p
  · rw [hi_top, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, mul_pow,
      ← pow_mul]
    have hle : k + 1 ≤ k * p := by nlinarith [hp.two_le]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : S) hle) (y ^ p)
  · have hi_lt : i + 1 < p := by
      have hi_mem : i < p := Finset.mem_range.mp hi
      omega
    obtain ⟨c, hc⟩ := hp.dvd_choose_self (Nat.succ_ne_zero i) hi_lt
    rw [hc, Nat.cast_mul, mul_pow, ← pow_mul]
    have hrew : (p : S) ^ (k * (i + 1)) * y ^ (i + 1) * (1 : S) ^ (p - (i + 1)) *
        ((p : S) * (c : S)) =
        (p : S) ^ (k * (i + 1) + 1) * (y ^ (i + 1) * (1 : S) ^ (p - (i + 1)) * (c : S)) := by
      rw [pow_succ]
      ring
    rw [hrew]
    have hle : k + 1 ≤ k * (i + 1) + 1 := by
      have hmul : k ≤ k * (i + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos i)
      omega
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : S) hle) _

/-- Inductive prime-power binomial lifting in any commutative ring `S`: for prime `p`,
`x - 1 ∈ Ideal.span {(p : S)}` implies `x ^ (p ^ m) - 1 ∈ Ideal.span {(p : S) ^ (m + 1)}`. -/
theorem pow_prime_pow_sub_one_mem_span_pow_succ (p : ℕ) [Fact p.Prime] {x : S}
    (hx : x - 1 ∈ Ideal.span {(p : S)}) (m : ℕ) :
    x ^ (p ^ m) - 1 ∈ Ideal.span {(p : S) ^ (m + 1)} := by
  induction m with
  | zero =>
    simpa using hx
  | succ m ih =>
    rw [pow_succ p m, pow_mul]
    exact pow_prime_sub_one_mem_span_pow_succ p (Nat.succ_pos m) ih

/-- `m`-indexed congruence for Igusa-normalized Hasse powers. -/
theorem igusaHassePow_succ_congruent_one (p : ℕ) [Fact p.Prime] {H_st : MvPowerSeries σ R}
    (h_ig : IsIgusaNormalizedHasse p H_st) (m : ℕ) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (H_st ^ (p ^ m) - 1) ∈ Ideal.span {(p : R) ^ (m + 1)} := by
  have hC0 : H_st - 1 ∈ Ideal.span {(p : MvPowerSeries σ R)} := by
    have h1 := (forall_coeff_mem_span_singleton_iff (p : R) (H_st - 1)).mp h_ig
    simpa [map_natCast] using h1
  have hCm : H_st ^ (p ^ m) - 1 ∈ Ideal.span {(p : MvPowerSeries σ R) ^ (m + 1)} :=
    pow_prime_pow_sub_one_mem_span_pow_succ p hC0 m
  have hC_cast : (MvPowerSeries.C (σ := σ) ((p : R) ^ (m + 1))) =
      (p : MvPowerSeries σ R) ^ (m + 1) := by
    rw [map_pow, map_natCast]
  rw [← hC_cast] at hCm
  exact (forall_coeff_mem_span_singleton_iff ((p : R) ^ (m + 1)) _).mpr hCm ν

/-- Weight-normalization congruence for Igusa-normalized Hasse expansions: for prime `p` and every
`n ≥ 1`, every Taylor coefficient of `H_st ^ (p ^ (n - 1)) - 1` lies in
`Ideal.span {(p : R) ^ n}` (`\label{thm:st-hasse-igusa-pow-congruence}`). -/
theorem igusaHassePow_congruent_one (p : ℕ) [Fact p.Prime] {H_st : MvPowerSeries σ R}
    (h_ig : IsIgusaNormalizedHasse p H_st) {n : ℕ} (hn : 1 ≤ n) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (H_st ^ (p ^ (n - 1)) - 1) ∈ Ideal.span {(p : R) ^ n} := by
  have h := igusaHassePow_succ_congruent_one p h_ig (n - 1) ν
  rwa [Nat.sub_add_cancel hn] at h

/-- Multiplicity generalization of `igusaHassePow_congruent_one`: for `n ≥ 1` and any `r : ℕ`,
every Taylor coefficient of `H_st ^ (p ^ (n - 1) * r) - 1` lies in `Ideal.span {(p : R) ^ n}`
(`\label{thm:st-hasse-igusa-pow-congruence}`). -/
theorem igusaHassePow_mul_congruent_one (p : ℕ) [Fact p.Prime] {H_st : MvPowerSeries σ R}
    (h_ig : IsIgusaNormalizedHasse p H_st) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (H_st ^ (p ^ (n - 1) * r) - 1) ∈ Ideal.span {(p : R) ^ n} := by
  have hbase : H_st ^ (p ^ (n - 1)) - 1 ∈ Ideal.span {MvPowerSeries.C (σ := σ) ((p : R) ^ n)} :=
    (forall_coeff_mem_span_singleton_iff ((p : R) ^ n) _).mp
      (igusaHassePow_congruent_one p h_ig hn)
  have hpow : (H_st ^ (p ^ (n - 1))) ^ r - 1 ∈
      Ideal.span {MvPowerSeries.C (σ := σ) ((p : R) ^ n)} :=
    pow_sub_one_mem_ideal_of_sub_one_mem hbase r
  rw [pow_mul]
  exact (forall_coeff_mem_span_singleton_iff ((p : R) ^ n) _).mpr hpow ν

/-- Katz–Hida multiplicative weight-shift congruence (`\label{cor:st-hasse-weight-shift}`). -/
theorem coeff_mul_igusaHassePow_sub_mem_span_pow (p : ℕ) [Fact p.Prime]
    {H_st : MvPowerSeries σ R} (h_ig : IsIgusaNormalizedHasse p H_st) {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) (F : MvPowerSeries σ R) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (F * H_st ^ (p ^ (n - 1) * r) - F) ∈ Ideal.span {(p : R) ^ n} := by
  have hrew : F * H_st ^ (p ^ (n - 1) * r) - F = F * (H_st ^ (p ^ (n - 1) * r) - 1) := by ring
  rw [hrew]
  exact coeff_mul_mem_ideal_of_right (Ideal.span {(p : R) ^ n})
    (igusaHassePow_mul_congruent_one p h_ig hn r) ν

/-- Katz–Hida formal-quotient weight-shift congruence (`\label{cor:st-hasse-weight-shift}`). -/
theorem coeff_hasseFormalDiv_igusaPow_sub_mem_span_pow (p : ℕ) [Fact p.Prime]
    {H_st : MvPowerSeries σ R} (h_ord : IsOrdinaryHasseSeries H_st)
    (h_ig : IsIgusaNormalizedHasse p H_st) {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (F : MvPowerSeries σ R) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν (hasseFormalDiv H_st h_ord (p ^ (n - 1) * r) F - F) ∈
      Ideal.span {(p : R) ^ n} := by
  have hmul : ∀ μ, MvPowerSeries.coeff μ (F - F * H_st ^ (p ^ (n - 1) * r)) ∈
      Ideal.span {(p : R) ^ n} := fun μ ↦ by
    have hneg : F - F * H_st ^ (p ^ (n - 1) * r) = -(F * H_st ^ (p ^ (n - 1) * r) - F) := by ring
    rw [hneg, map_neg]
    exact Submodule.neg_mem _ (coeff_mul_igusaHassePow_sub_mem_span_pow p h_ig hn r F μ)
  have hdiv := (coeff_sub_mem_ideal_iff_hasseFormalDiv H_st h_ord (Ideal.span {(p : R) ^ n})
    (p ^ (n - 1) * r) F (F * H_st ^ (p ^ (n - 1) * r))).mp hmul ν
  simpa [hasseFormalDiv_mul_pow_cancel] using hdiv

/-- Combined Katz–Hida weight-shift and Taylor-congruence theorem
(`\label{cor:st-hasse-weight-shift}`). -/
theorem katzHida_weightShift_congruence (p : ℕ) [Fact p.Prime] {H_st : MvPowerSeries σ R}
    (h_ord : IsOrdinaryHasseSeries H_st) (h_ig : IsIgusaNormalizedHasse p H_st)
    {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (k : ℤ) (F : MvPowerSeries σ R) :
    k + hasseWeightShift p (n - 1) r = k + (r : ℤ) * (p : ℤ) ^ (n - 1) * ((p : ℤ) - 1) ∧
      (∀ ν, MvPowerSeries.coeff ν (F * H_st ^ (p ^ (n - 1) * r) - F) ∈ Ideal.span {(p : R) ^ n}) ∧
      (∀ ν, MvPowerSeries.coeff ν (hasseFormalDiv H_st h_ord (p ^ (n - 1) * r) F - F) ∈
        Ideal.span {(p : R) ^ n}) :=
  ⟨rfl, coeff_mul_igusaHassePow_sub_mem_span_pow p h_ig hn r F,
    coeff_hasseFormalDiv_igusaPow_sub_mem_span_pow p h_ord h_ig hn r F⟩

end IgusaWeightShift

/-! ### 3. Katz–Lan Hasse Exact Sequences and Iterative Mod-$p^n$ Factorization -/

section KatzLanExactSequence

/-- Left cancellation in a commutative ring along a non-zero-divisor `a ∈ R⁰`. -/
private lemma mul_left_cancel_mem_nonZeroDivisors {R : Type*} [CommRing R] {a x y : R}
    (ha : a ∈ R⁰) (h : a * x = a * y) : x = y := by
  have hsub : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp (ha.1 (x - y) hsub)

/-- Mod-`p` Serre–Tate expansion faithfulness on an `R`-module `M`
(`\label{def:st-hasse-graded-module}`). -/
def IsModPFaithfulExpansion {R σ M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p : ℕ) (stExp : M →ₗ[R] MvPowerSeries σ R) : Prop :=
  ∀ f : M, (∀ ν, (p : R) ∣ MvPowerSeries.coeff ν (stExp f)) → ∃ f₀ : M, f = (p : R) • f₀

/-- Definitional unfolding of `IsModPFaithfulExpansion`. -/
theorem isModPFaithfulExpansion_def {R σ M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p : ℕ) (stExp : M →ₗ[R] MvPowerSeries σ R) :
    IsModPFaithfulExpansion p stExp =
      (∀ f : M, (∀ ν, (p : R) ∣ MvPowerSeries.coeff ν (stExp f)) → ∃ f₀ : M, f = (p : R) • f₀) :=
  rfl

/-- Scoped simplification equivalence for `IsModPFaithfulExpansion`. -/
@[scoped simp] theorem isModPFaithfulExpansion_iff {R σ M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (p : ℕ) (stExp : M →ₗ[R] MvPowerSeries σ R) :
    IsModPFaithfulExpansion p stExp ↔
      ∀ f : M, (∀ ν, (p : R) ∣ MvPowerSeries.coeff ν (stExp f)) → ∃ f₀ : M, f = (p : R) • f₀ :=
  Iff.rfl

/-- Katz–Lan mod-`p` supersingular-locus exactness between weight modules `M₁` and `M₂` along
`mulHasse : M₁ →ₗ[R] M₂` and supersingular restriction `resSS : M₂ →ₗ[R] Q`
(`\label{def:st-hasse-graded-module}`). -/
def IsSupersingularHasseExact {R M₁ M₂ Q : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup Q] [Module R Q]
    (p : ℕ) (mulHasse : M₁ →ₗ[R] M₂) (resSS : M₂ →ₗ[R] Q) : Prop :=
  ∀ f ∈ LinearMap.ker resSS, ∃ g : M₁, ∃ r : M₂, f = mulHasse g + (p : R) • r

/-- Definitional unfolding of `IsSupersingularHasseExact`. -/
theorem isSupersingularHasseExact_def {R M₁ M₂ Q : Type*} [CommRing R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup Q] [Module R Q]
    (p : ℕ) (mulHasse : M₁ →ₗ[R] M₂) (resSS : M₂ →ₗ[R] Q) :
    IsSupersingularHasseExact p mulHasse resSS =
      (∀ f ∈ LinearMap.ker resSS, ∃ g : M₁, ∃ r : M₂, f = mulHasse g + (p : R) • r) := rfl

/-- Scoped simplification equivalence for `IsSupersingularHasseExact`. -/
@[scoped simp] theorem isSupersingularHasseExact_iff {R M₁ M₂ Q : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup Q] [Module R Q]
    (p : ℕ) (mulHasse : M₁ →ₗ[R] M₂) (resSS : M₂ →ₗ[R] Q) :
    IsSupersingularHasseExact p mulHasse resSS ↔
      ∀ f ∈ LinearMap.ker resSS, ∃ g : M₁, ∃ r : M₂, f = mulHasse g + (p : R) • r := Iff.rfl

/-- An `R`-module `M` is `p`-adically separated if `⋂_{n ≥ 0} p ^ n • M = {0}`
(`\label{def:st-hasse-graded-module}`). -/
def IsPadicSeparatedModule (p : ℕ) (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Prop := ∀ f : M, (∀ n : ℕ, ∃ f_n : M, f = ((p : R) ^ n) • f_n) → f = 0

/-- Definitional unfolding of `IsPadicSeparatedModule`. -/
theorem isPadicSeparatedModule_def (p : ℕ) (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] : IsPadicSeparatedModule p R M =
      (∀ f : M, (∀ n : ℕ, ∃ f_n : M, f = ((p : R) ^ n) • f_n) → f = 0) := rfl

/-- Scoped simplification equivalence for `IsPadicSeparatedModule`. -/
@[scoped simp] theorem isPadicSeparatedModule_iff (p : ℕ) (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] : IsPadicSeparatedModule p R M ↔
      ∀ f : M, (∀ n : ℕ, ∃ f_n : M, f = ((p : R) ^ n) • f_n) → f = 0 := Iff.rfl

/-- Standalone non-zero-divisor descent of `p ^ n`-divisibility from Serre–Tate coefficients to
the module `M`. -/
theorem exists_smul_pow_of_isModPFaithfulExpansion {R σ M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {p : ℕ} (hp_nzd : (p : R) ∈ R⁰) {stExp : M →ₗ[R] MvPowerSeries σ R}
    (hfaith : IsModPFaithfulExpansion p stExp) (n : ℕ) {d : M}
    (hd : ∀ ν, ((p : R) ^ n) ∣ MvPowerSeries.coeff ν (stExp d)) :
    ∃ r_n : M, d = ((p : R) ^ n) • r_n := by
  induction n generalizing d with
  | zero =>
    exact ⟨d, by simp⟩
  | succ n ih =>
    have hd1 : ∀ ν, (p : R) ∣ MvPowerSeries.coeff ν (stExp d) := by
      intro ν
      obtain ⟨c, hc⟩ := hd ν
      refine ⟨(p : R) ^ n * c, ?_⟩
      rw [hc, pow_succ']
      ring
    obtain ⟨d₁, rfl⟩ := hfaith d hd1
    have hd₁_pow : ∀ ν, ((p : R) ^ n) ∣ MvPowerSeries.coeff ν (stExp d₁) := by
      intro ν
      obtain ⟨c, hc⟩ := hd ν
      rw [map_smul, map_smul, smul_eq_mul, pow_succ', mul_assoc] at hc
      exact ⟨c, mul_left_cancel_mem_nonZeroDivisors hp_nzd hc⟩
    obtain ⟨r_n, rfl⟩ := ih hd₁_pow
    refine ⟨r_n, ?_⟩
    rw [smul_smul, pow_succ']

/-- Graded Hasse–Serre–Tate expansion sequence over a `ℤ`-indexed family of `R`-modules `M k` and
supersingular target `R`-modules `Q_ss k` (`\label{def:st-hasse-graded-module}`). -/
structure HasseExpansionSequence (R : Type*) [CommRing R] (σ : Type*)
    (M : ℤ → Type*) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (Q_ss : ℤ → Type*) [∀ k, AddCommGroup (Q_ss k)] [∀ k, Module R (Q_ss k)] where
  /-- Formal weight `w : ℤ` of the Hasse invariant. -/
  w : ℤ
  /-- Residue characteristic / prime modulus parameter `p : ℕ`. -/
  p : ℕ
  /-- Formal Serre–Tate power series of the Hasse invariant. -/
  hasseSeries : MvPowerSeries σ R
  /-- Weight-`k` `R`-linear Serre–Tate expansion map `M k →ₗ[R] MvPowerSeries σ R`. -/
  stExp : ∀ k : ℤ, M k →ₗ[R] MvPowerSeries σ R
  /-- Weight-shifting `R`-linear Hasse multiplication map `M k →ₗ[R] M (k + w)`. -/
  mulHasse : ∀ k : ℤ, M k →ₗ[R] M (k + w)
  /-- Supersingular-locus restriction map `M (k + w) →ₗ[R] Q_ss k`. -/
  resSupersingular : ∀ k : ℤ, M (k + w) →ₗ[R] Q_ss k
  /-- Compatibility `stExp (k + w) (mulHasse k g) = hasseSeries * stExp k g`. -/
  stExp_mulHasse : ∀ (k : ℤ) (g : M k), stExp (k + w) (mulHasse k g) = hasseSeries * stExp k g
  /-- Mod-`p` Serre–Tate `q`-expansion faithfulness in every weight `k`. -/
  modPFaithful : ∀ k : ℤ, IsModPFaithfulExpansion p (stExp k)
  /-- Katz–Lan mod-`p` supersingular exactness in every weight `k + w`. -/
  supersingularExact : ∀ k : ℤ,
    IsSupersingularHasseExact p (mulHasse k) (resSupersingular k)

section SequenceAPI

variable {R σ : Type*} [CommRing R]
variable {M : ℤ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
variable {Q_ss : ℤ → Type*} [∀ k, AddCommGroup (Q_ss k)] [∀ k, Module R (Q_ss k)]

/-- Iterated formal weight `k + w + ⋯ + w` (`m` summands). -/
def iterWeight (k w : ℤ) : ℕ → ℤ
  | 0 => k
  | m + 1 => iterWeight k w m + w

/-- Closed-form arithmetic evaluation `iterWeight k w m = k + (m : ℤ) * w`. -/
theorem iterWeight_eq (k w : ℤ) (m : ℕ) : iterWeight k w m = k + (m : ℤ) * w := by
  induction m with
  | zero => simp [iterWeight]
  | succ m ih =>
    simp only [iterWeight, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Iterated `m`-fold Hasse multiplication `M k →ₗ[R] M (iterWeight k S.w m)`. -/
def HasseExpansionSequence.iterMulHasse (S : HasseExpansionSequence R σ M Q_ss) (k : ℤ) :
    (m : ℕ) → M k →ₗ[R] M (iterWeight k S.w m)
  | 0 => LinearMap.id
  | m + 1 => (S.mulHasse (iterWeight k S.w m)).comp (S.iterMulHasse k m)

/-- Serre–Tate expansion of `m`-fold Hasse multiplication multiplies by `S.hasseSeries ^ m`. -/
theorem stExp_iterMulHasse (S : HasseExpansionSequence R σ M Q_ss) (k : ℤ) (m : ℕ) (g : M k) :
    S.stExp (iterWeight k S.w m) (S.iterMulHasse k m g) = S.hasseSeries ^ m * S.stExp k g := by
  induction m with
  | zero =>
    change S.stExp k g = S.hasseSeries ^ 0 * S.stExp k g
    rw [pow_zero, one_mul]
  | succ m ih =>
    change S.stExp (iterWeight k S.w m + S.w)
      (S.mulHasse (iterWeight k S.w m) (S.iterMulHasse k m g)) =
      S.hasseSeries ^ (m + 1) * S.stExp k g
    rw [S.stExp_mulHasse, ih, pow_succ']
    ring

/-- One-step Katz–Lan factorization for any element in `LinearMap.ker (S.resSupersingular k)`. -/
theorem exists_hasse_add_smul_of_mem_ker (S : HasseExpansionSequence R σ M Q_ss) (k : ℤ)
    {f : M (k + S.w)} (hf : f ∈ LinearMap.ker (S.resSupersingular k)) :
    ∃ g : M k, ∃ r : M (k + S.w), f = S.mulHasse k g + (S.p : R) • r :=
  S.supersingularExact k f hf

/-- Non-zero-divisor descent of `p ^ n`-divisibility along `S.stExp k`
(`\label{prop:st-hasse-injective}`). -/
theorem exists_smul_pow_of_dvd_coeff_stExp (S : HasseExpansionSequence R σ M Q_ss)
    (hp_nzd : (S.p : R) ∈ R⁰) (k : ℤ) (n : ℕ) {d : M k}
    (hd : ∀ ν, ((S.p : R) ^ n) ∣ MvPowerSeries.coeff ν (S.stExp k d)) :
    ∃ r_n : M k, d = ((S.p : R) ^ n) • r_n :=
  exists_smul_pow_of_isModPFaithfulExpansion hp_nzd (S.modPFaithful k) n hd

/-- Ideal-membership form of `exists_smul_pow_of_dvd_coeff_stExp`. -/
theorem exists_smul_pow_of_coeff_stExp_mem_span (S : HasseExpansionSequence R σ M Q_ss)
    (hp_nzd : (S.p : R) ∈ R⁰) (k : ℤ) (n : ℕ) {d : M k}
    (hd : ∀ ν, MvPowerSeries.coeff ν (S.stExp k d) ∈ Ideal.span {(S.p : R) ^ n}) :
    ∃ r_n : M k, d = ((S.p : R) ^ n) • r_n :=
  exists_smul_pow_of_dvd_coeff_stExp S hp_nzd k n fun ν ↦ Ideal.mem_span_singleton.mp (hd ν)

/-- Injectivity of `S.stExp k` when `(S.p : R) ∈ R⁰` and `M k` is `p`-adically separated
(`\label{prop:st-hasse-injective}`). -/
theorem stExp_injective_of_isPadicSeparated (S : HasseExpansionSequence R σ M Q_ss)
    (hp_nzd : (S.p : R) ∈ R⁰) {k : ℤ} (hsep : IsPadicSeparatedModule S.p R (M k)) :
    Function.Injective (S.stExp k) := fun g₁ g₂ h ↦ by
  have hg : S.stExp k (g₁ - g₂) = 0 := by rw [map_sub, h, sub_self]
  refine sub_eq_zero.mp (hsep (g₁ - g₂) fun n ↦ ?_)
  refine exists_smul_pow_of_dvd_coeff_stExp S hp_nzd k n fun ν ↦ ?_
  rw [hg, map_zero]
  exact dvd_zero _

/-- Injectivity of `S.mulHasse k` from injectivity of `S.stExp k` and `hasseSeries(0) ∈ R⁰`
(`\label{prop:st-hasse-injective}`). -/
theorem mulHasse_injective_of_stExp_injective (S : HasseExpansionSequence R σ M Q_ss) {k : ℤ}
    (hst_inj : Function.Injective (S.stExp k))
    (hH_nzd : MvPowerSeries.constantCoeff S.hasseSeries ∈ R⁰) :
    Function.Injective (S.mulHasse k) := fun g₁ g₂ h ↦ by
  have hg : S.mulHasse k (g₁ - g₂) = 0 := by rw [map_sub, h, sub_self]
  have hprod : S.hasseSeries * S.stExp k (g₁ - g₂) = 0 := by
    rw [← S.stExp_mulHasse k (g₁ - g₂), hg, map_zero]
  have hH_ps_nzd : S.hasseSeries ∈ (MvPowerSeries σ R)⁰ :=
    MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff hH_nzd
  exact sub_eq_zero.mp (hst_inj ((hH_ps_nzd.1 _ hprod).trans (map_zero (S.stExp k)).symm))

/-- Injectivity of `S.mulHasse k` for an ordinary Hasse series when `(S.p : R) ∈ R⁰` and `M k` is
`p`-adically separated (`\label{prop:st-hasse-injective}`). -/
theorem mulHasse_injective (S : HasseExpansionSequence R σ M Q_ss)
    (hp_nzd : (S.p : R) ∈ R⁰) (h_ord : IsOrdinaryHasseSeries S.hasseSeries) {k : ℤ}
    (hsep : IsPadicSeparatedModule S.p R (M k)) : Function.Injective (S.mulHasse k) :=
  mulHasse_injective_of_stExp_injective S
    (stExp_injective_of_isPadicSeparated S hp_nzd hsep) (IsUnit.mem_nonZeroDivisors h_ord)

/-- Injectivity of iterated Hasse multiplication `S.iterMulHasse k m` whenever `S.stExp k` is
injective and `S.hasseSeries` is ordinary. -/
theorem iterMulHasse_injective_of_stExp_injective (S : HasseExpansionSequence R σ M Q_ss)
    (h_ord : IsOrdinaryHasseSeries S.hasseSeries) {k : ℤ} (hst_inj : Function.Injective (S.stExp k))
    (m : ℕ) : Function.Injective (S.iterMulHasse k m) := fun g₁ g₂ h ↦ by
  have hg : S.iterMulHasse k m (g₁ - g₂) = 0 := by rw [map_sub, h, sub_self]
  have hprod : S.hasseSeries ^ m * S.stExp k (g₁ - g₂) = 0 := by
    rw [← stExp_iterMulHasse S k m (g₁ - g₂), hg, map_zero]
  have hpow_nzd : S.hasseSeries ^ m ∈ (MvPowerSeries σ R)⁰ := (h_ord.pow m).mem_nonZeroDivisors
  exact sub_eq_zero.mp (hst_inj ((hpow_nzd.1 _ hprod).trans (map_zero (S.stExp k)).symm))

/-- Iterative mod-`p ^ n` Hasse factorization from Serre–Tate Hasse-image congruence
(`\label{thm:st-hasse-iterative-factorization}`). -/
theorem exists_hasse_factorization_mod_pow (S : HasseExpansionSequence R σ M Q_ss)
    (hp_nzd : (S.p : R) ∈ R⁰) (k : ℤ) (n : ℕ) (f : M (k + S.w)) (g_n : M k)
    (hcong : ∀ ν, MvPowerSeries.coeff ν (S.stExp (k + S.w) f - S.hasseSeries * S.stExp k g_n) ∈
      Ideal.span {(S.p : R) ^ n}) :
    ∃ r_n : M (k + S.w), f = S.mulHasse k g_n + ((S.p : R) ^ n) • r_n := by
  have hd : ∀ ν, MvPowerSeries.coeff ν (S.stExp (k + S.w) (f - S.mulHasse k g_n)) ∈
      Ideal.span {(S.p : R) ^ n} := by
    intro ν
    rw [map_sub, S.stExp_mulHasse]
    exact hcong ν
  obtain ⟨r_n, hr_n⟩ := exists_smul_pow_of_coeff_stExp_mem_span S hp_nzd (k + S.w) n hd
  exact ⟨r_n, eq_add_of_sub_eq' hr_n⟩

/-- Formal-quotient criterion for mod-`p ^ n` Hasse factorization at an ordinary expansion center
(`\label{thm:st-hasse-iterative-factorization}`). -/
theorem exists_hasse_factorization_mod_pow_of_formalDiv (S : HasseExpansionSequence R σ M Q_ss)
    (hp_nzd : (S.p : R) ∈ R⁰) (h_ord : IsOrdinaryHasseSeries S.hasseSeries) (k : ℤ) (n : ℕ)
    (f : M (k + S.w)) (g_n : M k)
    (hdiv_cong : ∀ ν, MvPowerSeries.coeff ν
      (hasseFormalDiv S.hasseSeries h_ord 1 (S.stExp (k + S.w) f) - S.stExp k g_n) ∈
        Ideal.span {(S.p : R) ^ n}) :
    ∃ r_n : M (k + S.w), f = S.mulHasse k g_n + ((S.p : R) ^ n) • r_n := by
  apply exists_hasse_factorization_mod_pow S hp_nzd k n f g_n
  rw [coeff_sub_mem_ideal_iff_hasseFormalDiv S.hasseSeries h_ord (Ideal.span {(S.p : R) ^ n}) 1
    (S.stExp (k + S.w) f) (S.hasseSeries * S.stExp k g_n)]
  have hcancel :
      hasseFormalDiv S.hasseSeries h_ord 1 (S.hasseSeries * S.stExp k g_n) = S.stExp k g_n := by
    simpa only [pow_one] using hasseFormalDiv_pow_mul_cancel S.hasseSeries h_ord 1 (S.stExp k g_n)
  rw [hcancel]
  exact hdiv_cong

/-- Higher-order `m`-fold formal-quotient factorization modulo `p ^ n`. -/
theorem exists_iterMulHasse_factorization_mod_pow (S : HasseExpansionSequence R σ M Q_ss)
    (hp_nzd : (S.p : R) ∈ R⁰) (h_ord : IsOrdinaryHasseSeries S.hasseSeries) (k : ℤ) (m n : ℕ)
    (f : M (iterWeight k S.w m)) (g_n : M k)
    (hdiv_cong : ∀ ν, MvPowerSeries.coeff ν
      (hasseFormalDiv S.hasseSeries h_ord m (S.stExp (iterWeight k S.w m) f) - S.stExp k g_n) ∈
        Ideal.span {(S.p : R) ^ n}) :
    ∃ r_n : M (iterWeight k S.w m), f = S.iterMulHasse k m g_n + ((S.p : R) ^ n) • r_n := by
  have hmul_cong : ∀ ν, MvPowerSeries.coeff ν
      (S.stExp (iterWeight k S.w m) f - S.hasseSeries ^ m * S.stExp k g_n) ∈
        Ideal.span {(S.p : R) ^ n} := by
    rw [coeff_sub_mem_ideal_iff_hasseFormalDiv S.hasseSeries h_ord (Ideal.span {(S.p : R) ^ n}) m
      (S.stExp (iterWeight k S.w m) f) (S.hasseSeries ^ m * S.stExp k g_n)]
    intro ν
    simpa only [hasseFormalDiv_pow_mul_cancel] using hdiv_cong ν
  have hd : ∀ ν, MvPowerSeries.coeff ν
      (S.stExp (iterWeight k S.w m) (f - S.iterMulHasse k m g_n)) ∈
        Ideal.span {(S.p : R) ^ n} := by
    intro ν
    rw [map_sub, stExp_iterMulHasse]
    exact hmul_cong ν
  obtain ⟨r_n, hr_n⟩ := exists_smul_pow_of_coeff_stExp_mem_span S hp_nzd (iterWeight k S.w m) n hd
  exact ⟨r_n, eq_add_of_sub_eq' hr_n⟩

/-- Uniqueness of the Hasse quotient `g_n` modulo `p ^ n` when `S.hasseSeries` is ordinary and
`(S.p : R) ∈ R⁰`. -/
theorem unique_quotient_mod_pow_of_hasse_factorization (S : HasseExpansionSequence R σ M Q_ss)
    (hp_nzd : (S.p : R) ∈ R⁰) (h_ord : IsOrdinaryHasseSeries S.hasseSeries) (k : ℤ) (n : ℕ)
    {g₁ g₂ : M k} {r₁ r₂ : M (k + S.w)}
    (heq : S.mulHasse k g₁ + ((S.p : R) ^ n) • r₁ = S.mulHasse k g₂ + ((S.p : R) ^ n) • r₂) :
    ∃ δ : M k, g₁ - g₂ = ((S.p : R) ^ n) • δ := by
  have hmul_eq : S.mulHasse k (g₁ - g₂) = ((S.p : R) ^ n) • (r₂ - r₁) := by
    rw [map_sub, smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm _ _))
  have hmul0 : ∀ ν, MvPowerSeries.coeff ν
      (S.hasseSeries ^ 1 * S.stExp k (g₁ - g₂) - S.hasseSeries ^ 1 * 0) ∈
        Ideal.span {(S.p : R) ^ n} := fun ν ↦ by
    rw [mul_zero, sub_zero, pow_one, ← S.stExp_mulHasse, hmul_eq, map_smul, map_smul, smul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨MvPowerSeries.coeff ν (S.stExp (k + S.w) (r₂ - r₁)), rfl⟩
  have hst_diff := (coeff_sub_mem_ideal_iff_mul_pow S.hasseSeries h_ord
    (Ideal.span {(S.p : R) ^ n}) 1 (S.stExp k (g₁ - g₂)) 0).mpr hmul0
  exact exists_smul_pow_of_coeff_stExp_mem_span S hp_nzd k n fun ν ↦ by simpa using hst_diff ν

/-- Iterative mod-`p ^ n` Katz–Lan factorization along any `R`-submodule
`U ≤ LinearMap.ker (S.resSupersingular k)` closed under mod-`p` Hasse remainder extraction
(`\label{thm:st-hasse-iterative-factorization}`). -/
theorem exists_hasse_factorization_of_invariant_submodule (S : HasseExpansionSequence R σ M Q_ss)
    (k : ℤ) (U : Submodule R (M (k + S.w))) (_hU_ker : U ≤ LinearMap.ker (S.resSupersingular k))
    (hU_step : ∀ h ∈ U, ∃ g : M k, ∃ r ∈ U, h = S.mulHasse k g + (S.p : R) • r)
    {f : M (k + S.w)} (hf : f ∈ U) (n : ℕ) :
    ∃ g_n : M k, ∃ r_n ∈ U, f = S.mulHasse k g_n + ((S.p : R) ^ n) • r_n := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨g_n, r_n, hr_mem, hf_eq⟩ := ih
    obtain ⟨δ, r_next, hr_next_mem, hr_eq⟩ := hU_step r_n hr_mem
    refine ⟨g_n + ((S.p : R) ^ n) • δ, r_next, hr_next_mem, ?_⟩
    rw [map_add, map_smul, hf_eq, hr_eq, smul_add, smul_smul, pow_succ, add_assoc]

/-- Specialization of `exists_hasse_factorization_of_invariant_submodule` when
`S.resSupersingular k = 0`. -/
theorem exists_hasse_factorization_of_resSupersingular_eq_zero
    (S : HasseExpansionSequence R σ M Q_ss) (k : ℤ) (hzero : S.resSupersingular k = 0)
    (f : M (k + S.w)) (n : ℕ) :
    ∃ g_n : M k, ∃ r_n : M (k + S.w), f = S.mulHasse k g_n + ((S.p : R) ^ n) • r_n := by
  have hker_top : LinearMap.ker (S.resSupersingular k) = ⊤ := by rw [hzero, LinearMap.ker_zero]
  have hstep : ∀ h ∈ (⊤ : Submodule R (M (k + S.w))),
      ∃ g : M k, ∃ r ∈ (⊤ : Submodule R (M (k + S.w))), h = S.mulHasse k g + (S.p : R) • r :=
    fun h _ ↦ let ⟨g, r, hr⟩ := S.supersingularExact k h (hker_top ▸ Submodule.mem_top)
      ⟨g, r, Submodule.mem_top, hr⟩
  obtain ⟨g_n, r_n, _, hf_eq⟩ := exists_hasse_factorization_of_invariant_submodule S k ⊤
    (by rw [hker_top]) hstep Submodule.mem_top n
  exact ⟨g_n, r_n, hf_eq⟩

/-- Katz–Hida two-form weight alignment across Igusa-normalized Hasse powers
(`\label{rem:st-hasse-pel-context}`). -/
theorem katzHida_twoForm_weight_alignment (S : HasseExpansionSequence R σ M Q_ss) [Fact S.p.Prime]
    (hp_nzd : (S.p : R) ∈ R⁰) (h_ig : IsIgusaNormalizedHasse S.p S.hasseSeries)
    (k : ℤ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (f₁ : M k)
    (f₂ : M (iterWeight k S.w (S.p ^ (n - 1) * r))) :
    (∀ ν, MvPowerSeries.coeff ν
      (S.stExp (iterWeight k S.w (S.p ^ (n - 1) * r)) f₂ - S.stExp k f₁) ∈
        Ideal.span {(S.p : R) ^ n}) ↔
      ∃ r_n : M (iterWeight k S.w (S.p ^ (n - 1) * r)),
        f₂ = S.iterMulHasse k (S.p ^ (n - 1) * r) f₁ + ((S.p : R) ^ n) • r_n := by
  let m := S.p ^ (n - 1) * r
  have hshift := coeff_mul_igusaHassePow_sub_mem_span_pow S.p h_ig hn r (S.stExp k f₁)
  constructor
  · intro hcong
    have hdiff : ∀ ν, MvPowerSeries.coeff ν
        (S.stExp (iterWeight k S.w m) (f₂ - S.iterMulHasse k m f₁)) ∈
          Ideal.span {(S.p : R) ^ n} := fun ν ↦ by
      rw [map_sub, stExp_iterMulHasse]
      have hsplit : S.stExp (iterWeight k S.w m) f₂ - S.hasseSeries ^ m * S.stExp k f₁ =
          (S.stExp (iterWeight k S.w m) f₂ - S.stExp k f₁) -
            (S.stExp k f₁ * S.hasseSeries ^ m - S.stExp k f₁) := by ring
      rw [hsplit, map_sub]
      exact Submodule.sub_mem _ (hcong ν) (hshift ν)
    obtain ⟨r_n, hr_n⟩ :=
      exists_smul_pow_of_coeff_stExp_mem_span S hp_nzd (iterWeight k S.w m) n hdiff
    exact ⟨r_n, eq_add_of_sub_eq' hr_n⟩
  · rintro ⟨r_n, rfl⟩ ν
    rw [map_add, map_smul, stExp_iterMulHasse]
    have hsplit : (S.hasseSeries ^ m * S.stExp k f₁ + (S.p : R) ^ n •
          S.stExp (iterWeight k S.w m) r_n) - S.stExp k f₁ =
        (S.stExp k f₁ * S.hasseSeries ^ m - S.stExp k f₁) +
          (S.p : R) ^ n • S.stExp (iterWeight k S.w m) r_n := by
      rw [mul_comm (S.hasseSeries ^ m) (S.stExp k f₁)]
      abel
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    exact Submodule.add_mem _ (hshift ν) (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)

end SequenceAPI

end KatzLanExactSequence

/-! ### 4. Unconditional Polynomial Realizations and Supersingular Non-Invertibility -/

section ConcreteRealizationsAndSharpness

/-- Canonical `R`-linear Serre–Tate formal power-series inclusion
`MvPolynomial σ R →ₗ[R] MvPowerSeries σ R`. -/
def mvPolynomialStExp (σ R : Type*) [CommRing R] :
    MvPolynomial σ R →ₗ[R] MvPowerSeries σ R where
  toFun := MvPolynomial.toMvPowerSeries
  map_add' φ ψ := by simp
  map_smul' r φ := by simp

/-- Evaluation of `mvPolynomialStExp` coincides with polynomial-to-power-series coercion. -/
theorem mvPolynomialStExp_apply {σ R : Type*} [CommRing R] (φ : MvPolynomial σ R) :
    mvPolynomialStExp σ R φ = (φ : MvPowerSeries σ R) :=
  rfl

/-- Unconditional mod-`p` Serre–Tate expansion faithfulness for `MvPolynomial σ R`. -/
theorem isModPFaithfulExpansion_mvPolynomial (σ R : Type*) [CommRing R] (p : ℕ) :
    IsModPFaithfulExpansion p (mvPolynomialStExp σ R) := by
  intro f hf
  choose c hc using hf
  refine ⟨∑ ν ∈ f.support, MvPolynomial.monomial ν (c ν), ?_⟩
  rw [Finset.smul_sum]
  conv_lhs => rw [MvPolynomial.as_sum f]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [MvPolynomial.smul_monomial, smul_eq_mul]
  exact congrArg (MvPolynomial.monomial ν) (hc ν)

/-- Unconditional mod-`p` faithfulness of the identity expansion on `MvPowerSeries σ R`
(`\label{prop:st-hasse-poly-witness}`). -/
theorem isModPFaithfulExpansion_id (σ R : Type*) [CommRing R] (p : ℕ) :
    IsModPFaithfulExpansion p (LinearMap.id : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R) := by
  intro f hf
  choose c hc using hf
  let g : MvPowerSeries σ R := fun ν ↦ c ν
  refine ⟨g, ?_⟩
  ext ν
  rw [MvPowerSeries.coeff_smul]
  exact hc ν

/-- Concrete ground witness of `IsModPFaithfulExpansion` at `p = 5` on `ℤ[X₀, X₁]`
(`\label{prop:st-hasse-poly-witness}`). -/
theorem isModPFaithfulExpansion_bivariate_five :
    IsModPFaithfulExpansion 5 (mvPolynomialStExp (Fin 2) ℤ) :=
  isModPFaithfulExpansion_mvPolynomial (Fin 2) ℤ 5

/-- Unconditional `p`-adic separatedness of `MvPolynomial σ ℤ` for every `p ≥ 2`. -/
theorem isPadicSeparatedModule_mvPolynomial_int (σ : Type*) {p : ℕ} (hp : 2 ≤ p) :
    IsPadicSeparatedModule p ℤ (MvPolynomial σ ℤ) := by
  intro f hf
  ext ν
  have hzero : (0 : MvPolynomial σ ℤ).coeff ν = 0 := by simp
  rw [hzero]
  by_contra hne
  have hpos : 0 < (f.coeff ν).natAbs := Int.natAbs_pos.mpr hne
  obtain ⟨g, hg⟩ := hf (f.coeff ν).natAbs
  have hcoeff : f.coeff ν = (p : ℤ) ^ (f.coeff ν).natAbs * g.coeff ν := by
    have h1 := congrArg (fun q : MvPolynomial σ ℤ ↦ q.coeff ν) hg
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at h1
    exact h1
  have hdvd_nat : p ^ (f.coeff ν).natAbs ∣ (f.coeff ν).natAbs := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr ⟨g.coeff ν, hcoeff⟩
  have hle : p ^ (f.coeff ν).natAbs ≤ (f.coeff ν).natAbs := Nat.le_of_dvd hpos hdvd_nat
  have hlt : (f.coeff ν).natAbs < p ^ (f.coeff ν).natAbs := Nat.lt_pow_self (by omega : 1 < p)
  omega

/-- Concrete ground witness of `IsPadicSeparatedModule` at `p = 5` on `ℤ[X₀, X₁]`
(`\label{prop:st-hasse-poly-witness}`). -/
theorem isPadicSeparatedModule_bivariate_five :
    IsPadicSeparatedModule 5 ℤ (MvPolynomial (Fin 2) ℤ) :=
  isPadicSeparatedModule_mvPolynomial_int (Fin 2) (by decide : 2 ≤ 5)

/-- Concrete ground witness of `IsPadicSeparatedModule` at `p = 3` on `ℤ[X₀, X₁]`
(`\label{prop:st-hasse-poly-witness}`). -/
theorem isPadicSeparatedModule_bivariate_three :
    IsPadicSeparatedModule 3 ℤ (MvPolynomial (Fin 2) ℤ) :=
  isPadicSeparatedModule_mvPolynomial_int (Fin 2) (by decide : 2 ≤ 3)

/-- Concrete bivariate Igusa-normalized Hasse polynomial `1 + 5 X₀ ∈ ℤ[X₀, X₁]`. -/
noncomputable def bivariateIgusaHassePoly : MvPolynomial (Fin 2) ℤ := 1 + 5 * MvPolynomial.X 0

/-- Concrete bivariate Igusa-normalized Hasse power series `1 + 5 T₀ ∈ ℤ⟦T₀, T₁⟧`
(`\label{prop:st-hasse-poly-witness}`). -/
noncomputable def bivariateIgusaHasseSeries : MvPowerSeries (Fin 2) ℤ := 1 + 5 * MvPowerSeries.X 0

/-- Coercion of `bivariateIgusaHassePoly` equals `bivariateIgusaHasseSeries`. -/
theorem coe_bivariateIgusaHassePoly :
    (bivariateIgusaHassePoly : MvPowerSeries (Fin 2) ℤ) = bivariateIgusaHasseSeries := by
  have h5 : (5 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C (5 : ℤ) := by simp
  rw [bivariateIgusaHassePoly, h5, MvPolynomial.coe_add, MvPolynomial.coe_one,
    MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, map_ofNat]
  rfl

/-- Ordinary witness `1 + 5 T₀` (`\label{prop:st-hasse-poly-witness}`). -/
theorem isOrdinaryHasseSeries_bivariateIgusa : IsOrdinaryHasseSeries bivariateIgusaHasseSeries :=
  isOrdinaryHasseSeries_of_constantCoeff_eq_one (by simp [bivariateIgusaHasseSeries])

/-- Igusa-normalized witness `1 + 5 T₀` (`\label{prop:st-hasse-poly-witness}`). -/
theorem isIgusaNormalizedHasse_bivariateIgusa :
    IsIgusaNormalizedHasse 5 bivariateIgusaHasseSeries := fun ν ↦ by
  have hsub : bivariateIgusaHasseSeries - 1 = MvPowerSeries.C (5 : ℤ) * MvPowerSeries.X 0 := by
    rw [bivariateIgusaHasseSeries, map_ofNat]
    ring
  rw [hsub, MvPowerSeries.coeff_C_mul]
  exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩

private lemma prime_five : Nat.Prime 5 := by decide

/-- `(1 + 5 T₀) ^ 5 ≡ 1 (mod 25)` on all coefficients (`\label{prop:st-hasse-poly-witness}`). -/
theorem coeff_bivariateIgusa_pow_five_mod_twentyFive (ν : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff ν (bivariateIgusaHasseSeries ^ 5 - 1) ∈ Ideal.span {(25 : ℤ)} := by
  let _ : Fact (Nat.Prime 5) := ⟨prime_five⟩
  simpa using igusaHassePow_congruent_one 5 isIgusaNormalizedHasse_bivariateIgusa
    (by decide : 1 ≤ 2) ν

/-- Exact evaluation of the linear `T₀`-coefficient of `(1 + 5 T₀) ^ 5 - 1` as `25`. -/
theorem coeff_linear_bivariateIgusa_pow_five :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) (bivariateIgusaHasseSeries ^ 5 - 1) =
      25 := by
  have hT₀_sq : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ 2 =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 2) 1 := by
    rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_pow, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coe_monomial]
  have h25T₀ : (25 : MvPowerSeries (Fin 2) ℤ) * MvPowerSeries.X (0 : Fin 2) =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) 25 := by
    have hpoly : ((MvPolynomial.C (25 : ℤ) * MvPolynomial.X (0 : Fin 2) :
        MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) =
        MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) 25 := by
      rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coe_monomial]
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X] at hpoly
    simpa [map_ofNat] using hpoly
  have hexp : bivariateIgusaHasseSeries ^ 5 - 1 =
      (25 : MvPowerSeries (Fin 2) ℤ) * MvPowerSeries.X 0 +
        (MvPowerSeries.X (0 : Fin 2)) ^ 2 *
          (250 + 1250 * MvPowerSeries.X 0 + 3125 * (MvPowerSeries.X 0) ^ 2 +
            3125 * (MvPowerSeries.X 0) ^ 3) := by
    change (1 + 5 * MvPowerSeries.X 0) ^ 5 - 1 = _
    ring
  rw [hexp, h25T₀, hT₀_sq, map_add, MvPowerSeries.coeff_monomial_same,
    MvPowerSeries.coeff_monomial_mul]
  have hnot_le : ¬ (Finsupp.single (0 : Fin 2) 2 ≤ Finsupp.single (0 : Fin 2) 1) := by
    intro hle
    have h0 := hle 0
    simp at h0
  rw [ite_eq_right hnot_le, add_zero]

/-- Congruence-modulus sharpness at `p = 5`, `n = 2`: `125 = 5 ^ 3` does not divide the linear
`T₀`-coefficient of `(1 + 5 T₀) ^ 5 - 1` (`\label{prop:st-hasse-poly-witness}`). -/
theorem not_dvd_one_hundred_twenty_five_coeff_bivariateIgusa_pow_five :
    ¬ ((125 : ℤ) ∣
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) (bivariateIgusaHasseSeries ^ 5 - 1)) := by
  rw [coeff_linear_bivariateIgusa_pow_five]
  omega

/-- Unconditional Katz–Lan supersingular exactness witness for `1 + 5 X₀` with trivial
supersingular locus (`\label{prop:st-hasse-poly-witness}`). -/
theorem isSupersingularHasseExact_bivariateIgusa :
    IsSupersingularHasseExact 5 (LinearMap.mulLeft ℤ bivariateIgusaHassePoly)
      (0 : MvPolynomial (Fin 2) ℤ →ₗ[ℤ] Unit) := by
  intro f _
  refine ⟨f, -MvPolynomial.X 0 * f, ?_⟩
  simp only [LinearMap.mulLeft_apply, bivariateIgusaHassePoly, zsmul_eq_mul]
  ring

/-- Unconditional bivariate polynomial Hasse–Serre–Tate expansion sequence over `ℤ` at `p = 5`
with `M k := MvPolynomial (Fin 2) ℤ` and `H_st = 1 + 5 T₀`
(`\label{prop:st-hasse-poly-witness}`). -/
noncomputable def bivariatePolynomialHasseSequence :
    HasseExpansionSequence ℤ (Fin 2) (fun _ : ℤ ↦ MvPolynomial (Fin 2) ℤ)
      (fun _ : ℤ ↦ Unit) where
  w := 4
  p := 5
  hasseSeries := bivariateIgusaHasseSeries
  stExp _ := mvPolynomialStExp (Fin 2) ℤ
  mulHasse _ := LinearMap.mulLeft ℤ bivariateIgusaHassePoly
  resSupersingular _ := 0
  stExp_mulHasse _ g := by
    simp [mvPolynomialStExp_apply, coe_bivariateIgusaHassePoly]
  modPFaithful _ := isModPFaithfulExpansion_bivariate_five
  supersingularExact _ := isSupersingularHasseExact_bivariateIgusa

/-- Unconditional iterative `5 ^ n`-factorization on `bivariatePolynomialHasseSequence`. -/
theorem exists_factorization_bivariatePolynomialHasseSequence (k : ℤ)
    (f : MvPolynomial (Fin 2) ℤ) (n : ℕ) :
    ∃ g_n r_n : MvPolynomial (Fin 2) ℤ,
      f = bivariatePolynomialHasseSequence.mulHasse k g_n + ((5 : ℤ) ^ n) • r_n :=
  exists_hasse_factorization_of_resSupersingular_eq_zero
    bivariatePolynomialHasseSequence k rfl f n

/-- Companion bivariate Hasse polynomial `1 + X₁ + 5 X₀ ∈ ℤ[X₀, X₁]`. -/
noncomputable def nontrivialSupersingularHassePoly : MvPolynomial (Fin 2) ℤ :=
  1 + MvPolynomial.X 1 + 5 * MvPolynomial.X 0

/-- Evaluation endomorphism of `ℤ[X₀, X₁]` specializing `X₁ ↦ -1` while fixing `X₀`. -/
noncomputable def evalHyperplaneMinusOne : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 2 ↦ if i = 0 then MvPolynomial.X 0 else -1)

/-- Remainder division along `X₁ = -1`: `f - evalHyperplaneMinusOne f` is divisible by `1 + X₁`. -/
theorem exists_mul_one_add_X_one_eq_sub_evalHyperplane (f : MvPolynomial (Fin 2) ℤ) :
    ∃ q : MvPolynomial (Fin 2) ℤ, f - evalHyperplaneMinusOne f = (1 + MvPolynomial.X 1) * q := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [evalHyperplaneMinusOne]⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    have hsplit : (p₁ + p₂) - evalHyperplaneMinusOne (p₁ + p₂) =
        (p₁ - evalHyperplaneMinusOne p₁) + (p₂ - evalHyperplaneMinusOne p₂) := by
      rw [map_add]
      ring
    rw [hsplit, hq₁, hq₂]
    ring
  | mul_X p i ih =>
    obtain ⟨q, hq⟩ := ih
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · refine ⟨q * MvPolynomial.X 0, ?_⟩
      have hev : evalHyperplaneMinusOne (p * MvPolynomial.X 0) =
          evalHyperplaneMinusOne p * MvPolynomial.X 0 := by simp [evalHyperplaneMinusOne]
      rw [hev]
      calc
        p * MvPolynomial.X 0 - evalHyperplaneMinusOne p * MvPolynomial.X 0 =
            (p - evalHyperplaneMinusOne p) * MvPolynomial.X 0 := by ring
        _ = ((1 + MvPolynomial.X 1) * q) * MvPolynomial.X 0 := by rw [hq]
        _ = (1 + MvPolynomial.X 1) * (q * MvPolynomial.X 0) := by ring
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change ∃ q', p * MvPolynomial.X 1 - evalHyperplaneMinusOne (p * MvPolynomial.X 1) =
        (1 + MvPolynomial.X 1) * q'
      refine ⟨q * MvPolynomial.X 1 + evalHyperplaneMinusOne p, ?_⟩
      have hev : evalHyperplaneMinusOne (p * MvPolynomial.X 1) =
          evalHyperplaneMinusOne p * (-1) := by simp [evalHyperplaneMinusOne]
      rw [hev]
      calc
        p * MvPolynomial.X 1 - evalHyperplaneMinusOne p * (-1) =
            (p - evalHyperplaneMinusOne p) * MvPolynomial.X 1 +
              evalHyperplaneMinusOne p * (1 + MvPolynomial.X 1) := by ring
        _ = ((1 + MvPolynomial.X 1) * q) * MvPolynomial.X 1 +
              evalHyperplaneMinusOne p * (1 + MvPolynomial.X 1) := by rw [hq]
        _ = (1 + MvPolynomial.X 1) * (q * MvPolynomial.X 1 + evalHyperplaneMinusOne p) := by ring

/-- Non-trivial `ℤ`-linear mod-`5` supersingular restriction map
`ℤ[X₀, X₁] →ₗ[ℤ] (ZMod 5)[X₀, X₁]` evaluating `X₁ ↦ -1` modulo `5`. -/
noncomputable def supersingularHyperplaneRes :
    MvPolynomial (Fin 2) ℤ →ₗ[ℤ] MvPolynomial (Fin 2) (ZMod 5) where
  toFun := (MvPolynomial.map (Int.castRingHom (ZMod 5))).comp evalHyperplaneMinusOne
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [zsmul_eq_mul]

/-- The supersingular restriction of `1` equals `1 ≠ 0` (`\label{prop:st-hasse-poly-witness}`). -/
theorem supersingularHyperplaneRes_one_ne_zero : supersingularHyperplaneRes 1 ≠ 0 := by
  have h1 : supersingularHyperplaneRes 1 = 1 := by
    simp [supersingularHyperplaneRes, evalHyperplaneMinusOne]
  rw [h1]
  have _ : Fact (Nat.Prime 5) := ⟨prime_five⟩
  exact one_ne_zero

/-- The supersingular restriction vanishes identically on `nontrivialSupersingularHassePoly`. -/
theorem supersingularHyperplaneRes_hassePoly :
    supersingularHyperplaneRes nontrivialSupersingularHassePoly = 0 := by
  have hev : evalHyperplaneMinusOne nontrivialSupersingularHassePoly =
      MvPolynomial.C (5 : ℤ) * MvPolynomial.X 0 := by
    simp [nontrivialSupersingularHassePoly, evalHyperplaneMinusOne]
  change MvPolynomial.map (Int.castRingHom (ZMod 5))
    (evalHyperplaneMinusOne nontrivialSupersingularHassePoly) = 0
  rw [hev, map_mul, MvPolynomial.map_C]
  have h50 : (Int.castRingHom (ZMod 5)) (5 : ℤ) = 0 := by decide
  rw [h50, map_zero, zero_mul]

/-- Unconditional non-trivial Katz–Lan supersingular exactness witness along `1 + X₁ ≡ 0 (mod 5)`
(`\label{prop:st-hasse-poly-witness}`). -/
theorem isSupersingularHasseExact_nontrivial :
    IsSupersingularHasseExact 5 (LinearMap.mulLeft ℤ nontrivialSupersingularHassePoly)
      supersingularHyperplaneRes := by
  intro f hf
  rw [LinearMap.mem_ker] at hf
  obtain ⟨q, hq⟩ := exists_mul_one_add_X_one_eq_sub_evalHyperplane f
  have hdvd : ∀ ν : Fin 2 →₀ ℕ,
      (5 : ℤ) ∣ MvPowerSeries.coeff ν
        (mvPolynomialStExp (Fin 2) ℤ (evalHyperplaneMinusOne f)) := by
    intro ν
    rw [mvPolynomialStExp_apply, MvPolynomial.coeff_coe]
    have hmap0 : (MvPolynomial.map (Int.castRingHom (ZMod 5))
        (evalHyperplaneMinusOne f)).coeff ν = 0 := by
      have hcongr := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 5) ↦ p.coeff ν) hf
      simpa [supersingularHyperplaneRes] using hcongr
    rw [MvPolynomial.coeff_map] at hmap0
    simp only [Int.coe_castRingHom] at hmap0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hmap0
  obtain ⟨h, hh⟩ := isModPFaithfulExpansion_mvPolynomial (Fin 2) ℤ 5
    (evalHyperplaneMinusOne f) hdvd
  norm_num at hh
  refine ⟨q, h - MvPolynomial.X 0 * q, ?_⟩
  have hf_eq : f = (1 + MvPolynomial.X 1) * q + (5 : ℤ) • h := by
    rw [zsmul_eq_mul]
    have hh' : evalHyperplaneMinusOne f = (5 : ℤ) * h := hh
    rw [← hh']
    exact eq_add_of_sub_eq hq
  rw [hf_eq]
  simp only [LinearMap.mulLeft_apply, nontrivialSupersingularHassePoly, zsmul_eq_mul]
  ring

/-- Unconditional Hasse–Serre–Tate expansion sequence with strictly proper supersingular kernel
`ker supersingularHyperplaneRes ⊊ ℤ[X₀, X₁]` (`\label{prop:st-hasse-poly-witness}`). -/
noncomputable def nontrivialSupersingularHasseSequence :
    HasseExpansionSequence ℤ (Fin 2) (fun _ : ℤ ↦ MvPolynomial (Fin 2) ℤ)
      (fun _ : ℤ ↦ MvPolynomial (Fin 2) (ZMod 5)) where
  w := 4
  p := 5
  hasseSeries := (nontrivialSupersingularHassePoly : MvPowerSeries (Fin 2) ℤ)
  stExp _ := mvPolynomialStExp (Fin 2) ℤ
  mulHasse _ := LinearMap.mulLeft ℤ nontrivialSupersingularHassePoly
  resSupersingular _ := supersingularHyperplaneRes
  stExp_mulHasse _ g := by
    simp [mvPolynomialStExp_apply]
  modPFaithful _ := isModPFaithfulExpansion_mvPolynomial (Fin 2) ℤ 5
  supersingularExact _ := isSupersingularHasseExact_nontrivial

/-- Sharpness of the supersingular vanishing condition: `1 ∈ ℤ[X₀, X₁]` cannot be written as
`nontrivialSupersingularHassePoly * g + 5 • r`. -/
theorem not_exists_hasse_mod_five_for_one :
    ¬ ∃ g r : MvPolynomial (Fin 2) ℤ,
      (1 : MvPolynomial (Fin 2) ℤ) = nontrivialSupersingularHassePoly * g + (5 : ℤ) • r := by
  rintro ⟨g, r, h1⟩
  have hmap := congrArg supersingularHyperplaneRes h1
  rw [map_add] at hmap
  have hmul0 : supersingularHyperplaneRes (nontrivialSupersingularHassePoly * g) = 0 := by
    change MvPolynomial.map (Int.castRingHom (ZMod 5))
      (evalHyperplaneMinusOne (nontrivialSupersingularHassePoly * g)) = 0
    rw [map_mul, map_mul]
    change supersingularHyperplaneRes nontrivialSupersingularHassePoly * _ = 0
    rw [supersingularHyperplaneRes_hassePoly, zero_mul]
  have hsmul0 : supersingularHyperplaneRes ((5 : ℤ) • r) = 0 := by
    rw [MvPolynomial.smul_eq_C_mul]
    change MvPolynomial.map (Int.castRingHom (ZMod 5))
      (evalHyperplaneMinusOne (MvPolynomial.C (5 : ℤ) * r)) = 0
    rw [map_mul, map_mul, evalHyperplaneMinusOne, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
    have h50 : (Int.castRingHom (ZMod 5)) (5 : ℤ) = 0 := by decide
    rw [h50, map_zero, zero_mul]
  rw [hmul0, hsmul0, add_zero] at hmap
  exact supersingularHyperplaneRes_one_ne_zero hmap

/-- Formal power series `H_ss = p + T₀ ∈ ℤ⟦T₀⟧` modeling a Hasse expansion centered at a
supersingular point (`\label{prop:st-hasse-supersingular-counterexample}`). -/
noncomputable def supersingularHasseSeries (p : ℕ) : MvPowerSeries (Fin 1) ℤ :=
  MvPowerSeries.C (p : ℤ) + MvPowerSeries.X (0 : Fin 1)

/-- Constant coefficient of `supersingularHasseSeries p` equals `(p : ℤ)`
(`\label{prop:st-hasse-supersingular-counterexample}`). -/
theorem constantCoeff_supersingularHasseSeries (p : ℕ) :
    MvPowerSeries.constantCoeff (supersingularHasseSeries p) = (p : ℤ) := by
  simp [supersingularHasseSeries]

/-- For every prime `p`, `supersingularHasseSeries p` is not an ordinary Hasse power series
(`\label{prop:st-hasse-supersingular-counterexample}`). -/
theorem not_isOrdinaryHasseSeries_supersingular (p : ℕ) [Fact p.Prime] :
    ¬ IsOrdinaryHasseSeries (supersingularHasseSeries p) := by
  have hp : p.Prime := Fact.out
  rw [isOrdinaryHasseSeries_iff, constantCoeff_supersingularHasseSeries, Int.isUnit_iff]
  have h2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  omega

/-- Supersingular non-invertibility sharpness: for every prime `p`,
`supersingularHasseSeries p = p + T₀` is not a unit in `MvPowerSeries (Fin 1) ℤ`
(`\label{prop:st-hasse-supersingular-counterexample}`). -/
theorem not_isUnit_supersingular_hasse_series (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (supersingularHasseSeries p) := by
  rw [isUnit_iff_isOrdinaryHasseSeries]
  exact not_isOrdinaryHasseSeries_supersingular p

/-- Equational form of supersingular non-invertibility: no `G : MvPowerSeries (Fin 1) ℤ` satisfies
`supersingularHasseSeries p * G = 1`. -/
theorem not_exists_mul_eq_one_supersingular_hasse_series (p : ℕ) [Fact p.Prime] :
    ¬ ∃ G : MvPowerSeries (Fin 1) ℤ, supersingularHasseSeries p * G = 1 := by
  rintro ⟨G, hG⟩
  exact not_isUnit_supersingular_hasse_series p (IsUnit.of_mul_eq_one G hG)

end ConcreteRealizationsAndSharpness

end UnitaryShimura.SerreTateCompletion.HasseDivisibility
