module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive

import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Algebraic Theory of Brauer–Hecke Complex-Power Model Functions

This module constructs the Brauer–Hecke complex-power model arithmetic function
`NumberTheory.rayClassModelArith` attached to a finite list `L : List RayClassPowerFactor` of
weighted primitive ray class characters `(K_j, χ_j, c_j)`, and establishes its algebraic,
majorization, prime-evaluation, and half-plane Dirichlet-series identities:

* **Single-factor binomial powers (`NumberTheory.idealBinomPow`)**: for any number field `K`,
  completely multiplicative ideal weight `w : TauCeti.MultiplicativeIdealWeight K`, and complex
  exponent `c : ℂ`, `idealBinomPow w c` assigns `multichoose c e * (w P) ^ e` at prime powers
  `P ^ e`, satisfying multiplicativity, Chu–Vandermonde convolution additivity
  (`idealBinomPow_add_exp`), and convolution invertibility (`idealBinomPow_convolution_neg`).
* **Rational norm pushdown (`NumberTheory.idealBinomPowPushdown`)**: regrouping `idealBinomPow w c`
  by absolute norm via `TauCeti.normCoeff` yields a multiplicative arithmetic function bounded in
  modulus by `ArithmeticFunction.divisorPow (⌈‖c‖⌉₊ * [K : ℚ])`, giving absolute `LSeries`
  convergence on `1 < Re(s)`, an exact prime-value match to
  `TauCeti.LFunctions.rayClassLogDerivCoeff`, and the exponential-logarithm identity
  `L(s, idealBinomPowPushdown w c) = exp (c * idealWeightEulerLog w s)` for `1 < Re(s)`.
* **Finite-list model (`NumberTheory.rayClassModelArith`)**: the Dirichlet convolution product over
  `L : List RayClassPowerFactor` inherits multiplicativity, Dirichlet-unit invertibility, an
  explicit integer-order divisor-power majorant, prime evaluation matching weighted ray-class
  logarithmic-derivative coefficients, and the half-plane exponential Euler-logarithm identity.

## Main declarations

- `NumberTheory.RayClassPowerFactor`, `NumberTheory.RayClassPowerFactor.negExp`
- `NumberTheory.idealBinomPow`, `NumberTheory.isMultiplicative_idealBinomPow`,
  `NumberTheory.idealBinomPow_add_exp`, `NumberTheory.idealBinomPow_convolution_neg`,
  `NumberTheory.norm_idealBinomPow_le`
- `NumberTheory.idealBinomPowPushdown`, `NumberTheory.isMultiplicative_idealBinomPowPushdown`,
  `NumberTheory.idealBinomPowPushdown_mul`, `NumberTheory.idealBinomPowPushdown_mul_neg`,
  `NumberTheory.norm_normCoeff_one_le_divisorPow`,
  `NumberTheory.norm_idealBinomPowPushdown_le_divisorPow`,
  `NumberTheory.LSeriesSummable_idealBinomPowPushdown`,
  `NumberTheory.idealBinomPowPushdown_apply_prime`,
  `NumberTheory.idealBinomPowPushdown_prime_mul_log`,
  `NumberTheory.idealWeightEulerLog`, `NumberTheory.differentiableOn_idealWeightEulerLog`,
  `NumberTheory.LSeries_idealBinomPowPushdown_eq_exp`
- `NumberTheory.rayClassFactorArith`, `NumberTheory.factorEulerLog`,
  `NumberTheory.rayClassModelArith`, `NumberTheory.isMultiplicative_rayClassModelArith`,
  `NumberTheory.rayClassModelArith_mul_neg`, `NumberTheory.isUnit_rayClassModelArith`,
  `NumberTheory.exists_norm_rayClassModelArith_le_divisorPow`,
  `NumberTheory.LSeriesSummable_rayClassModelArith`,
  `NumberTheory.rayClassModelArith_apply_prime`, `NumberTheory.rayClassModelArith_prime_mul_log`,
  `NumberTheory.LSeries_rayClassModelArith_eq_exp`, `NumberTheory.differentiableOn_factorEulerLog`,
  `NumberTheory.rayClassModelArith_rational_trivial_apply_prime`
-/

@[expose] public noncomputable section

open Complex IsDedekindDomain
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators ComplexOrder NumberField nonZeroDivisors

namespace NumberTheory

/-! ### Weighted Ray-Class Factor Bundle -/

/-- A single factor `(K, χ, c)` in a Brauer–Hecke complex-power model arithmetic function,
consisting of a number field `K : Type`, a primitive ray class character
`χ : TauCeti.LFunctions.PrimitiveRayClassCharacter K`, and a complex exponent `c : ℂ`. -/
structure RayClassPowerFactor where
  /-- The base number field `K` of the factor. -/
  FieldType : Type
  /-- The field structure on `FieldType`. -/
  [instField : Field FieldType]
  /-- The number-field structure on `FieldType`. -/
  [instNumberField : NumberField FieldType]
  /-- The primitive ray class character of `FieldType`. -/
  char : PrimitiveRayClassCharacter FieldType
  /-- The complex exponent attached to the factor. -/
  exponent : ℂ

attribute [instance] RayClassPowerFactor.instField RayClassPowerFactor.instNumberField

namespace RayClassPowerFactor

/-- Negate the complex exponent of a `RayClassPowerFactor`, keeping the field and character. -/
def negExp (F : RayClassPowerFactor) : RayClassPowerFactor where
  FieldType := F.FieldType
  instField := F.instField
  instNumberField := F.instNumberField
  char := F.char
  exponent := -F.exponent

/-- Negating the exponent preserves the underlying number field type. -/
@[simp]
theorem negExp_fieldType (F : RayClassPowerFactor) : F.negExp.FieldType = F.FieldType := rfl

/-- Negating the exponent preserves the underlying primitive ray class character. -/
@[simp]
theorem negExp_char (F : RayClassPowerFactor) : F.negExp.char = F.char := rfl

/-- Negating the exponent negates `exponent`. -/
@[simp]
theorem negExp_exponent (F : RayClassPowerFactor) : F.negExp.exponent = -F.exponent := rfl

/-- Negating the exponent twice returns the original factor. -/
@[simp]
theorem negExp_negExp (F : RayClassPowerFactor) : F.negExp.negExp = F := by
  cases F
  simp only [negExp, neg_neg]
  rfl

end RayClassPowerFactor

/-! ### Ideal Binomial Powers for Multiplicative Ideal Weights -/

section IdealBinomPow

variable {K : Type*} [Field K] [NumberField K]

private abbrev idealValCount (P : HeightOneSpectrum (𝓞 K)) (I : (Ideal (𝓞 K))⁰) : ℕ :=
  (Associates.mk P.asIdeal).count (Associates.mk (I : Ideal (𝓞 K))).factors

private lemma hasFiniteMulSupport_idealBinomPow (w : MultiplicativeIdealWeight K) (c : ℂ)
    (I : (Ideal (𝓞 K))⁰) :
    Function.HasFiniteMulSupport fun P : HeightOneSpectrum (𝓞 K) ↦
      Ring.multichoose c (idealValCount P I) * w P.asIdeal ^ idealValCount P I := by
  refine (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).subset fun P hP ↦ ?_
  rw [Function.mem_mulSupport] at hP
  by_contra hnot
  have hcount : idealValCount P I = 0 := by
    by_contra hne
    exact hnot ((Associates.count_ne_zero_iff_dvd (nonZeroDivisors.coe_ne_zero I)
      P.irreducible).mp hne)
  exact hP (by simp [hcount])

private lemma idealValCount_primeIdealPow_self (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    idealValCount P (P.primeIdealPow e) = e := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → ℕ := fun R ↦ if R = P then e else 0
  have hf : Function.HasFiniteMulSupport fun R : HeightOneSpectrum (𝓞 K) ↦ R.asIdeal ^ f R := by
    refine (Set.finite_singleton P).subset fun R hR ↦ ?_
    rw [Function.mem_mulSupport] at hR
    by_contra hRP
    rw [Set.mem_singleton_iff] at hRP
    exact hR (by simp [f, hRP, Ideal.one_eq_top])
  have hprod : ∏ᶠ R : HeightOneSpectrum (𝓞 K), R.asIdeal ^ f R = P.asIdeal ^ e := by
    rw [finprod_eq_single _ P (fun R hR ↦ by simp [f, hR])]
    simp [f]
  rw [idealValCount, HeightOneSpectrum.coe_primeIdealPow, ← hprod]
  simpa [f] using Ideal.count_finprod_asIdeal_pow hf P

private lemma idealValCount_primeIdealPow_of_ne {P Q : HeightOneSpectrum (𝓞 K)} (hQP : Q ≠ P)
    (e : ℕ) :
    idealValCount Q (P.primeIdealPow e) = 0 := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → ℕ := fun R ↦ if R = P then e else 0
  have hf : Function.HasFiniteMulSupport fun R : HeightOneSpectrum (𝓞 K) ↦ R.asIdeal ^ f R := by
    refine (Set.finite_singleton P).subset fun R hR ↦ ?_
    rw [Function.mem_mulSupport] at hR
    by_contra hRP
    rw [Set.mem_singleton_iff] at hRP
    exact hR (by simp [f, hRP, Ideal.one_eq_top])
  have hprod : ∏ᶠ R : HeightOneSpectrum (𝓞 K), R.asIdeal ^ f R = P.asIdeal ^ e := by
    rw [finprod_eq_single _ P (fun R hR ↦ by simp [f, hR])]
    simp [f]
  rw [idealValCount, HeightOneSpectrum.coe_primeIdealPow, ← hprod]
  simpa [f, hQP] using Ideal.count_finprod_asIdeal_pow hf Q

private lemma idealValCount_mul (P : HeightOneSpectrum (𝓞 K)) (I J : (Ideal (𝓞 K))⁰) :
    idealValCount P (I * J) = idealValCount P I + idealValCount P J := by
  have hI : Associates.mk (I : Ideal (𝓞 K)) ≠ 0 :=
    Associates.mk_ne_zero.mpr (nonZeroDivisors.coe_ne_zero I)
  have hJ : Associates.mk (J : Ideal (𝓞 K)) ≠ 0 :=
    Associates.mk_ne_zero.mpr (nonZeroDivisors.coe_ne_zero J)
  obtain ⟨sa, hsa⟩ := Associates.factors_eq_some_iff_ne_zero.mpr hI
  obtain ⟨sb, hsb⟩ := Associates.factors_eq_some_iff_ne_zero.mpr hJ
  rw [idealValCount, idealValCount, idealValCount, Submonoid.coe_mul, ← Associates.mk_mul_mk,
    Associates.factors_mul, hsa, hsb, ← WithTop.coe_add,
    Associates.count_some P.associates_irreducible,
    Associates.count_some P.associates_irreducible,
    Associates.count_some P.associates_irreducible, Multiset.count_add]

private lemma idealValCount_eq_zero_or_of_isRelPrime (P : HeightOneSpectrum (𝓞 K))
    {I J : (Ideal (𝓞 K))⁰} (hIJ : IsRelPrime (I : Ideal (𝓞 K)) (J : Ideal (𝓞 K))) :
    idealValCount P I = 0 ∨ idealValCount P J = 0 := by
  by_contra hnot
  push Not at hnot
  have hdvdI : P.asIdeal ∣ (I : Ideal (𝓞 K)) :=
    (Associates.count_ne_zero_iff_dvd (nonZeroDivisors.coe_ne_zero I)
      P.irreducible).mp hnot.1
  have hdvdJ : P.asIdeal ∣ (J : Ideal (𝓞 K)) :=
    (Associates.count_ne_zero_iff_dvd (nonZeroDivisors.coe_ne_zero J)
      P.irreducible).mp hnot.2
  exact P.prime.not_isUnit (hIJ hdvdI hdvdJ)

/-- The **ideal binomial power** attached to a completely multiplicative ideal weight `w` and
complex exponent `c`, assigning to a nonzero ideal `I = ∏ P ^ e_P` the finite product
`∏ P, multichoose c e_P * (w P) ^ e_P`. -/
def idealBinomPow (w : MultiplicativeIdealWeight K) (c : ℂ) : IdealArithmeticFunction K :=
  fun I ↦ ∏ᶠ P : HeightOneSpectrum (𝓞 K),
    Ring.multichoose c
        ((Associates.mk P.asIdeal).count (Associates.mk (I : Ideal (𝓞 K))).factors) *
      w P.asIdeal ^
        ((Associates.mk P.asIdeal).count (Associates.mk (I : Ideal (𝓞 K))).factors)

/-- Definitional formula for `NumberTheory.idealBinomPow`. -/
theorem idealBinomPow_def (w : MultiplicativeIdealWeight K) (c : ℂ) (I : (Ideal (𝓞 K))⁰) :
    idealBinomPow w c I = ∏ᶠ P : HeightOneSpectrum (𝓞 K),
      Ring.multichoose c ((Associates.mk P.asIdeal).count
        (Associates.mk (I : Ideal (𝓞 K))).factors) *
        w P.asIdeal ^ ((Associates.mk P.asIdeal).count
          (Associates.mk (I : Ideal (𝓞 K))).factors) :=
  rfl

/-- At the unit ideal, `idealBinomPow w c 1 = 1`. -/
@[simp]
theorem idealBinomPow_one (w : MultiplicativeIdealWeight K) (c : ℂ) :
    idealBinomPow w c 1 = 1 := by
  have hcount : ∀ P : HeightOneSpectrum (𝓞 K), idealValCount P (1 : (Ideal (𝓞 K))⁰) = 0 := by
    intro P
    rw [idealValCount, Submonoid.coe_one, Associates.mk_one, Associates.factors_one,
      Associates.count_zero P.associates_irreducible]
  change ∏ᶠ P : HeightOneSpectrum (𝓞 K),
      Ring.multichoose c (idealValCount P (1 : (Ideal (𝓞 K))⁰)) *
        w P.asIdeal ^ idealValCount P (1 : (Ideal (𝓞 K))⁰) = 1
  simp [hcount]

/-- On any prime power `P ^ e`, `idealBinomPow w c` evaluates to
`multichoose c e * (w P) ^ e`. -/
@[simp]
theorem idealBinomPow_primeIdealPow (w : MultiplicativeIdealWeight K) (c : ℂ)
    (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    idealBinomPow w c (P.primeIdealPow e) = Ring.multichoose c e * w P.asIdeal ^ e := by
  change ∏ᶠ Q : HeightOneSpectrum (𝓞 K),
      Ring.multichoose c (idealValCount Q (P.primeIdealPow e)) *
        w Q.asIdeal ^ idealValCount Q (P.primeIdealPow e) = _
  rw [finprod_eq_single _ P]
  · rw [idealValCount_primeIdealPow_self]
  · intro Q hQP
    simp [idealValCount_primeIdealPow_of_ne hQP]

/-- For every weight `w` and exponent `c`, `idealBinomPow w c` is multiplicative on coprime
nonzero ideals. -/
theorem isMultiplicative_idealBinomPow (w : MultiplicativeIdealWeight K) (c : ℂ) :
    (idealBinomPow w c).IsMultiplicative := by
  refine ⟨idealBinomPow_one w c, fun {I J} hIJ ↦ ?_⟩
  change (∏ᶠ P : HeightOneSpectrum (𝓞 K),
      Ring.multichoose c (idealValCount P (I * J)) *
        w P.asIdeal ^ idealValCount P (I * J)) =
    (∏ᶠ P : HeightOneSpectrum (𝓞 K),
      Ring.multichoose c (idealValCount P I) *
        w P.asIdeal ^ idealValCount P I) *
    (∏ᶠ P : HeightOneSpectrum (𝓞 K),
      Ring.multichoose c (idealValCount P J) *
        w P.asIdeal ^ idealValCount P J)
  rw [← finprod_mul_distrib (hasFiniteMulSupport_idealBinomPow w c I)
    (hasFiniteMulSupport_idealBinomPow w c J)]
  refine finprod_congr fun P ↦ ?_
  rw [idealValCount_mul]
  rcases idealValCount_eq_zero_or_of_isRelPrime P hIJ with h0 | h0 <;> simp [h0]

private lemma eq_of_isMultiplicative_of_primeIdealPow {f g : IdealArithmeticFunction K}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hprime : ∀ (P : HeightOneSpectrum (𝓞 K)) (e : ℕ),
      f (P.primeIdealPow e) = g (P.primeIdealPow e)) :
    f = g := by
  funext I
  obtain ⟨S, e, hI⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
  rw [hf.map_prod_pow S e I hI, hg.map_prod_pow S e I hI]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have hpe : (⟨P.asIdeal ^ e P, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ P.ne_bot)⟩ :
      (Ideal (𝓞 K))⁰) = P.primeIdealPow (e P) :=
    Subtype.ext (HeightOneSpectrum.coe_primeIdealPow P (e P)).symm
  rw [hpe, hprime P (e P)]

/-- At exponent `0`, `idealBinomPow w 0` equals the ideal convolution identity `delta`. -/
@[simp]
theorem idealBinomPow_zero_exp (w : MultiplicativeIdealWeight K) :
    idealBinomPow w 0 = IdealArithmeticFunction.delta := by
  refine eq_of_isMultiplicative_of_primeIdealPow (isMultiplicative_idealBinomPow w 0)
    IdealArithmeticFunction.isMultiplicative_delta fun P e ↦ ?_
  rw [idealBinomPow_primeIdealPow]
  cases e with
  | zero => simp
  | succ k =>
    have hne : P.primeIdealPow (k + 1) ≠ 1 := by
      intro h1
      have htop := congrArg (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) h1
      rw [HeightOneSpectrum.coe_primeIdealPow, Submonoid.coe_one, Ideal.one_eq_top,
        Ideal.pow_eq_top_iff] at htop
      rcases htop with htop | hk
      · exact P.isPrime.ne_top htop
      · omega
    simp [IdealArithmeticFunction.delta_of_ne_one hne]

/-- At exponent `1`, `idealBinomPow w 1` equals `w.toIdealArithmeticFunction`. -/
@[simp]
theorem idealBinomPow_one_exp (w : MultiplicativeIdealWeight K) :
    idealBinomPow w 1 = w.toIdealArithmeticFunction := by
  refine eq_of_isMultiplicative_of_primeIdealPow (isMultiplicative_idealBinomPow w 1)
    w.isMultiplicative_toIdealArithmeticFunction fun P e ↦ ?_
  rw [idealBinomPow_primeIdealPow, Ring.multichoose_one, one_mul,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    HeightOneSpectrum.coe_primeIdealPow, map_pow]

/-- **Chu–Vandermonde convolution identity**: adding exponents in `idealBinomPow` corresponds to
ideal Dirichlet convolution. -/
theorem idealBinomPow_add_exp (w : MultiplicativeIdealWeight K) (c₁ c₂ : ℂ) :
    idealBinomPow w (c₁ + c₂) =
      IdealArithmeticFunction.convolution (idealBinomPow w c₁) (idealBinomPow w c₂) := by
  refine eq_of_isMultiplicative_of_primeIdealPow (isMultiplicative_idealBinomPow w (c₁ + c₂))
    ((isMultiplicative_idealBinomPow w c₁).convolution (isMultiplicative_idealBinomPow w c₂))
    fun P e ↦ ?_
  rw [idealBinomPow_primeIdealPow, IdealArithmeticFunction.convolution_primeIdealPow,
    Ring.add_multichoose_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [idealBinomPow_primeIdealPow, idealBinomPow_primeIdealPow]
  have heq : ij.1 + ij.2 = e := Finset.mem_antidiagonal.mp hij
  calc
    Ring.multichoose c₁ ij.1 * Ring.multichoose c₂ ij.2 * w P.asIdeal ^ e
      = Ring.multichoose c₁ ij.1 * Ring.multichoose c₂ ij.2 *
          (w P.asIdeal ^ ij.1 * w P.asIdeal ^ ij.2) := by rw [← pow_add, heq]
    _ = Ring.multichoose c₁ ij.1 * w P.asIdeal ^ ij.1 *
          (Ring.multichoose c₂ ij.2 * w P.asIdeal ^ ij.2) := by ring

/-- Negating the exponent gives the ideal Dirichlet-convolution inverse. -/
theorem idealBinomPow_convolution_neg (w : MultiplicativeIdealWeight K) (c : ℂ) :
    IdealArithmeticFunction.convolution (idealBinomPow w c) (idealBinomPow w (-c)) =
      IdealArithmeticFunction.delta := by
  rw [← idealBinomPow_add_exp, add_neg_cancel, idealBinomPow_zero_exp]

/-- For the trivial ideal weight `1` and natural-number exponent `m : ℕ`, `idealBinomPow 1 m`
equals the `m`-fold ideal convolution power of `1`. -/
theorem idealBinomPow_natCast_trivial (m : ℕ) :
    idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ) =
      IdealArithmeticFunction.convolutionPow 1 m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, idealBinomPow_add_exp, ih, idealBinomPow_one_exp,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
      IdealArithmeticFunction.convolutionPow_succ]

private lemma norm_multichoose_le_natCast {c : ℂ} {m : ℕ} (hm : ‖c‖ ≤ m) (k : ℕ) :
    ‖Ring.multichoose c k‖ ≤ Ring.multichoose (m : ℝ) k := by
  have h1 := ArithmeticFunction.norm_divisorPow_le c (2 ^ k)
  have h2 := ArithmeticFunction.divisorPow_mono_left (norm_nonneg c) hm (2 ^ k)
  simpa only [ArithmeticFunction.divisorPow_prime_pow _ Nat.prime_two k] using h1.trans h2

private lemma multichoose_natCast_nonneg (m k : ℕ) : 0 ≤ Ring.multichoose (m : ℝ) k := by
  have h := ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg m) (2 ^ k)
  simpa only [ArithmeticFunction.divisorPow_prime_pow _ Nat.prime_two k] using h

private lemma idealBinomPow_trivial_eq_real (m : ℕ) (I : (Ideal (𝓞 K))⁰) :
    ∃ r : ℝ, 0 ≤ r ∧ idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ) I = (r : ℂ) := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 K)) :=
    (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).toFinset
  have hsupp : Function.mulSupport (fun P : HeightOneSpectrum (𝓞 K) ↦
      Ring.multichoose (m : ℂ) (idealValCount P I) *
        (1 : MultiplicativeIdealWeight K) P.asIdeal ^ idealValCount P I) ⊆ S := by
    intro P hP
    rw [Function.mem_mulSupport] at hP
    by_contra hnot
    have hcount : idealValCount P I = 0 := by
      by_contra hne
      exact hnot ((Set.Finite.mem_toFinset _).mpr ((Associates.count_ne_zero_iff_dvd
        (nonZeroDivisors.coe_ne_zero I) P.irreducible).mp hne))
    exact hP (by simp [hcount])
  refine ⟨∏ P ∈ S, Ring.multichoose (m : ℝ) (idealValCount P I),
    Finset.prod_nonneg fun P _ ↦ multichoose_natCast_nonneg m (idealValCount P I), ?_⟩
  rw [idealBinomPow, finprod_eq_finsetProd_of_mulSupport_subset _ hsupp, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [MultiplicativeIdealWeight.one_apply, ite_eq_right (fun h ↦ absurd h P.ne_bot), one_pow,
    mul_one, ← Complex.ofReal_natCast m]
  exact (Ring.map_multichoose Complex.ofRealHom (m : ℝ) _).symm

/-- **Majorization of `idealBinomPow`**: whenever `‖w P‖ ≤ 1` for all height-one primes `P` and
`‖c‖ ≤ m`, the modulus `‖idealBinomPow w c I‖` is bounded by `idealBinomPow 1 m I`. -/
theorem norm_idealBinomPow_le (w : MultiplicativeIdealWeight K)
    (hw : ∀ P : HeightOneSpectrum (𝓞 K), ‖w P.asIdeal‖ ≤ 1) {c : ℂ} {m : ℕ}
    (hm : ‖c‖ ≤ m) (I : (Ideal (𝓞 K))⁰) :
    ‖idealBinomPow w c I‖ ≤ (idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ) I).re := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 K)) :=
    (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).toFinset
  have hsupp1 : Function.mulSupport (fun P : HeightOneSpectrum (𝓞 K) ↦
      Ring.multichoose c (idealValCount P I) * w P.asIdeal ^ idealValCount P I) ⊆ S := by
    intro P hP
    rw [Function.mem_mulSupport] at hP
    by_contra hnot
    have hcount : idealValCount P I = 0 := by
      by_contra hne
      exact hnot ((Set.Finite.mem_toFinset _).mpr ((Associates.count_ne_zero_iff_dvd
        (nonZeroDivisors.coe_ne_zero I) P.irreducible).mp hne))
    exact hP (by simp [hcount])
  have hsupp2 : Function.mulSupport (fun P : HeightOneSpectrum (𝓞 K) ↦
      Ring.multichoose (m : ℂ) (idealValCount P I) *
        (1 : MultiplicativeIdealWeight K) P.asIdeal ^ idealValCount P I) ⊆ S := by
    intro P hP
    rw [Function.mem_mulSupport] at hP
    by_contra hnot
    have hcount : idealValCount P I = 0 := by
      by_contra hne
      exact hnot ((Set.Finite.mem_toFinset _).mpr ((Associates.count_ne_zero_iff_dvd
        (nonZeroDivisors.coe_ne_zero I) P.irreducible).mp hne))
    exact hP (by simp [hcount])
  have hreal : (idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ) I).re =
      ∏ P ∈ S, Ring.multichoose (m : ℝ) (idealValCount P I) := by
    rw [idealBinomPow, finprod_eq_finsetProd_of_mulSupport_subset _ hsupp2]
    have hcast : (∏ P ∈ S, Ring.multichoose (m : ℂ) (idealValCount P I) *
          (1 : MultiplicativeIdealWeight K) P.asIdeal ^ idealValCount P I) =
        ((∏ P ∈ S, Ring.multichoose (m : ℝ) (idealValCount P I) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun P _ ↦ ?_
      rw [MultiplicativeIdealWeight.one_apply, ite_eq_right (fun h ↦ absurd h P.ne_bot), one_pow,
        mul_one, ← Complex.ofReal_natCast m]
      exact (Ring.map_multichoose Complex.ofRealHom (m : ℝ) _).symm
    rw [hcast, Complex.ofReal_re]
  rw [idealBinomPow, finprod_eq_finsetProd_of_mulSupport_subset _ hsupp1, norm_prod, hreal]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun P _ ↦ ?_
  rw [norm_mul, norm_pow]
  calc
    ‖Ring.multichoose c (idealValCount P I)‖ * ‖w P.asIdeal‖ ^ idealValCount P I
      ≤ Ring.multichoose (m : ℝ) (idealValCount P I) * 1 ^ idealValCount P I :=
        mul_le_mul (norm_multichoose_le_natCast hm _)
          (pow_le_pow_left₀ (norm_nonneg _) (hw P) _) (pow_nonneg (norm_nonneg _) _)
          (multichoose_natCast_nonneg m _)
    _ = Ring.multichoose (m : ℝ) (idealValCount P I) := by simp

end IdealBinomPow

/-! ### Rational Pushdown, Divisor-Power Majorant, Prime Values, and Euler Logarithm -/

section Pushdown

variable {K : Type*} [Field K] [NumberField K]

/-- The rational-integer pushdown of `idealBinomPow w c` obtained by summing over ideals of each
fixed absolute norm via `TauCeti.normCoeff`. -/
def idealBinomPowPushdown (w : MultiplicativeIdealWeight K) (c : ℂ) : ArithmeticFunction ℂ :=
  TauCeti.normCoeff K (idealBinomPow w c)

/-- Definitional formula for `NumberTheory.idealBinomPowPushdown`. -/
theorem idealBinomPowPushdown_def (w : MultiplicativeIdealWeight K) (c : ℂ) :
    idealBinomPowPushdown w c = TauCeti.normCoeff K (idealBinomPow w c) :=
  rfl

/-- At `1`, `idealBinomPowPushdown w c 1 = 1`. -/
@[simp]
theorem idealBinomPowPushdown_one (w : MultiplicativeIdealWeight K) (c : ℂ) :
    idealBinomPowPushdown w c 1 = 1 := by
  simp [idealBinomPowPushdown]

/-- At exponent `0`, `idealBinomPowPushdown w 0 = 1` in `ArithmeticFunction ℂ`. -/
@[simp]
theorem idealBinomPowPushdown_zero_exp (w : MultiplicativeIdealWeight K) :
    idealBinomPowPushdown w 0 = 1 := by
  simp [idealBinomPowPushdown]

/-- At exponent `1`, `idealBinomPowPushdown w 1` equals the norm coefficient of `w`. -/
@[simp]
theorem idealBinomPowPushdown_one_exp (w : MultiplicativeIdealWeight K) :
    idealBinomPowPushdown w 1 = TauCeti.normCoeff K w.toIdealArithmeticFunction := by
  simp [idealBinomPowPushdown]

/-- Adding exponents multiplies the pushdown arithmetic functions under Dirichlet convolution. -/
theorem idealBinomPowPushdown_mul (w : MultiplicativeIdealWeight K) (c₁ c₂ : ℂ) :
    idealBinomPowPushdown w (c₁ + c₂) =
      idealBinomPowPushdown w c₁ * idealBinomPowPushdown w c₂ := by
  rw [idealBinomPowPushdown, idealBinomPow_add_exp, TauCeti.normCoeff_convolution]
  rfl

/-- `idealBinomPowPushdown w (-c)` is the Dirichlet convolution inverse of
`idealBinomPowPushdown w c`. -/
theorem idealBinomPowPushdown_mul_neg (w : MultiplicativeIdealWeight K) (c : ℂ) :
    idealBinomPowPushdown w c * idealBinomPowPushdown w (-c) = 1 := by
  rw [← idealBinomPowPushdown_mul, add_neg_cancel, idealBinomPowPushdown_zero_exp]

/-- For every weight `w` and complex exponent `c`, `idealBinomPowPushdown w c` is multiplicative. -/
theorem isMultiplicative_idealBinomPowPushdown (w : MultiplicativeIdealWeight K) (c : ℂ) :
    (idealBinomPowPushdown w c).IsMultiplicative :=
  (isMultiplicative_idealBinomPow w c).normCoeff

private def realLocalFactor (P : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℝ where
  toFun m := ((1 : IdealArithmeticFunction K).localArithmeticFactor P m).re
  map_zero' := by simp

private lemma realLocalFactor_apply (P : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    realLocalFactor P m = ((1 : IdealArithmeticFunction K).localArithmeticFactor P m).re := rfl

private lemma realLocalFactor_le_zeta (P : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    0 ≤ realLocalFactor P m ∧
      realLocalFactor P m ≤ (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m := by
  classical
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [realLocalFactor_apply]
    by_cases h : ∃ e : ℕ, Ideal.absNorm P.asIdeal ^ e = m
    · obtain ⟨e, rfl⟩ := h
      rw [TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_pow]
      simp [P.ne_bot]
    · rw [TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq
        _ P h]
      simp [hm]

private lemma realLocalFactor_prod_cast (T : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    ((∏ P ∈ T, realLocalFactor P) n : ℂ) =
      (∏ P ∈ T, (1 : IdealArithmeticFunction K).localArithmeticFactor P) n := by
  classical
  induction T using Finset.induction_on generalizing n with
  | empty =>
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · simp [hn]
  | insert P T hPT ih =>
    rw [Finset.prod_insert hPT, Finset.prod_insert hPT, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    rw [Complex.ofReal_mul, ih xy.2]
    congr 1
    by_cases h : ∃ e : ℕ, Ideal.absNorm P.asIdeal ^ e = xy.1
    · obtain ⟨e, he⟩ := h
      rw [← he, realLocalFactor_apply,
        TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_pow]
      simp
    · rw [realLocalFactor_apply,
        TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq
          _ P h]
      simp

private lemma realLocalFactor_prod_le_zeta_pow (T : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    0 ≤ (∏ P ∈ T, realLocalFactor P) n ∧
      (∏ P ∈ T, realLocalFactor P) n ≤
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ T.card) n := by
  classical
  induction T using Finset.induction_on generalizing n with
  | empty =>
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · simp [hn]
  | insert P T hPT ih =>
    rw [Finset.prod_insert hPT, Finset.card_insert_of_notMem hPT, pow_succ',
      ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine ⟨Finset.sum_nonneg fun xy _ ↦
        mul_nonneg (realLocalFactor_le_zeta P xy.1).1 (ih xy.2).1,
      Finset.sum_le_sum fun xy _ ↦ ?_⟩
    have hzeta_nn : 0 ≤ (ArithmeticFunction.zeta : ArithmeticFunction ℝ) xy.1 := by
      rcases eq_or_ne xy.1 0 with h0 | h0 <;> simp [h0]
    exact mul_le_mul (realLocalFactor_le_zeta P xy.1).2 (ih xy.2).2 (ih xy.2).1 hzeta_nn

/-- **Divisor-power bound for the Dedekind zeta coefficients**: for every number field `K` and
`n : ℕ`, `‖TauCeti.normCoeff K 1 n‖ ≤ ArithmeticFunction.divisorPow [K : ℚ] n`. -/
theorem norm_normCoeff_one_le_divisorPow (n : ℕ) :
    ‖TauCeti.normCoeff K (1 : IdealArithmeticFunction K) n‖ ≤
      ArithmeticFunction.divisorPow (Module.finrank ℚ K : ℝ) n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp _ =>
    set S : Finset (HeightOneSpectrum (𝓞 K)) :=
      TauCeti.primesDividing K (p : ℤ) (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hS : ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal → P ∈ S := by
      intro P hP
      rw [TauCeti.mem_primesDividing]
      exact (P.intCast_mem_asIdeal_iff (p : ℤ)).mp (by simpa using hP)
    have hcard : S.card ≤ Module.finrank ℚ K := by
      have hfilt : S.filter (fun P ↦ TauCeti.rationalPrimeBelow P = p) = S := by
        ext P
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hPS
        have hdvd : TauCeti.rationalPrimeBelow P ∣ p :=
          Int.natCast_dvd_natCast.mp ((TauCeti.mem_primesDividing _ P).mp hPS)
        exact ((hp.eq_one_or_self_of_dvd _ hdvd).resolve_left
          (TauCeti.prime_rationalPrimeBelow P).ne_one)
      simpa [hfilt] using TauCeti.card_filter_rationalPrimeBelow_le_finrank S p
    rw [TauCeti.IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
      TauCeti.IdealArithmeticFunction.isMultiplicative_one hp S hS k,
      ← realLocalFactor_prod_cast S (p ^ k), Complex.norm_real,
      Real.norm_of_nonneg (realLocalFactor_prod_le_zeta_pow S (p ^ k)).1]
    calc
      (∏ P ∈ S, realLocalFactor P) (p ^ k)
        ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ S.card) (p ^ k) :=
          (realLocalFactor_prod_le_zeta_pow S (p ^ k)).2
      _ = ArithmeticFunction.divisorPow (S.card : ℝ) (p ^ k) := by
          rw [← ArithmeticFunction.divisorPow_natCast]
      _ ≤ ArithmeticFunction.divisorPow (Module.finrank ℚ K : ℝ) (p ^ k) :=
          ArithmeticFunction.divisorPow_mono_left (Nat.cast_nonneg _)
            (Nat.cast_le.mpr hcard) (p ^ k)
  | coprime a b ha hb hab iha ihb =>
    have hm1 := TauCeti.IdealArithmeticFunction.isMultiplicative_one (K := K).normCoeff
    have hm2 := ArithmeticFunction.isMultiplicative_divisorPow (Module.finrank ℚ K : ℝ)
    rw [hm1.map_mul_of_coprime hab, hm2.map_mul_of_coprime hab, norm_mul]
    exact mul_le_mul iha ihb (norm_nonneg _)
      (ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg _) a)

private lemma real_of_normCoeff_one_pow (m n : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ (TauCeti.normCoeff K (1 : IdealArithmeticFunction K) ^ m) n = (r : ℂ) ∧
      r ≤ ArithmeticFunction.divisorPow ((m * Module.finrank ℚ K : ℕ) : ℝ) n := by
  induction m generalizing n with
  | zero =>
    rcases eq_or_ne n 1 with rfl | hn
    · exact ⟨1, zero_le_one, by simp, by simp⟩
    · exact ⟨0, le_rfl, by simp [hn], by
        rw [Nat.zero_mul, Nat.cast_zero, ArithmeticFunction.divisorPow_zero_left]
        simp [hn]⟩
  | succ m ih =>
    rw [pow_succ', ArithmeticFunction.mul_apply]
    choose r hr_nn hr_eq hr_le using ih
    let s : ℝ := ∑ xy ∈ n.divisorsAntidiagonal,
      ‖TauCeti.normCoeff K (1 : IdealArithmeticFunction K) xy.1‖ * r xy.2
    refine ⟨s, Finset.sum_nonneg fun xy _ ↦ mul_nonneg (norm_nonneg _) (hr_nn xy.2), ?_, ?_⟩
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [Complex.ofReal_mul, hr_eq xy.2]
      congr 1
      have hcard : TauCeti.normCoeff K (1 : IdealArithmeticFunction K) xy.1 =
          ((TauCeti.normFiber K xy.1).card : ℂ) := by
        rw [TauCeti.normCoeff_eq_sum_normFiber]
        simp
      rw [hcard, Complex.norm_natCast, Complex.ofReal_natCast]
    · calc
        s ≤ ∑ xy ∈ n.divisorsAntidiagonal,
            ArithmeticFunction.divisorPow (Module.finrank ℚ K : ℝ) xy.1 *
              ArithmeticFunction.divisorPow ((m * Module.finrank ℚ K : ℕ) : ℝ) xy.2 :=
          Finset.sum_le_sum fun xy _ ↦ mul_le_mul (norm_normCoeff_one_le_divisorPow xy.1)
            (hr_le xy.2) (hr_nn xy.2)
            (ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg _) xy.1)
        _ = (ArithmeticFunction.divisorPow (Module.finrank ℚ K : ℝ) *
              ArithmeticFunction.divisorPow ((m * Module.finrank ℚ K : ℕ) : ℝ)) n := by
          rw [ArithmeticFunction.mul_apply]
        _ = ArithmeticFunction.divisorPow (((m + 1) * Module.finrank ℚ K : ℕ) : ℝ) n := by
          rw [ArithmeticFunction.divisorPow_mul]
          exact congrArg (fun z : ℝ ↦ ArithmeticFunction.divisorPow z n) (by push_cast; ring)

/-- **Divisor-power bound for the rational pushdown**: whenever `‖w P‖ ≤ 1` for all height-one
primes `P` and `‖c‖ ≤ m`,
`‖idealBinomPowPushdown w c n‖ ≤ ArithmeticFunction.divisorPow (m * [K : ℚ]) n`. -/
theorem norm_idealBinomPowPushdown_le_divisorPow (w : MultiplicativeIdealWeight K)
    (hw : ∀ P : HeightOneSpectrum (𝓞 K), ‖w P.asIdeal‖ ≤ 1) {c : ℂ} {m : ℕ}
    (hm : ‖c‖ ≤ m) (n : ℕ) :
    ‖idealBinomPowPushdown w c n‖ ≤
      ArithmeticFunction.divisorPow ((m * Module.finrank ℚ K : ℕ) : ℝ) n := by
  rw [idealBinomPowPushdown, TauCeti.normCoeff_eq_sum_normFiber]
  obtain ⟨r, -, hr_eq, hr_le⟩ := real_of_normCoeff_one_pow (K := K) m n
  have hre : (TauCeti.normCoeff K (idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ)) n).re =
      r := by
    rw [idealBinomPow_natCast_trivial, TauCeti.normCoeff_convolutionPow, hr_eq, Complex.ofReal_re]
  calc
    ‖∑ I ∈ TauCeti.normFiber K n, idealBinomPow w c I‖
      ≤ ∑ I ∈ TauCeti.normFiber K n, ‖idealBinomPow w c I‖ := norm_sum_le _ _
    _ ≤ ∑ I ∈ TauCeti.normFiber K n,
          (idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ) I).re :=
        Finset.sum_le_sum fun I _ ↦ norm_idealBinomPow_le w hw hm I
    _ = (TauCeti.normCoeff K (idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ)) n).re := by
        rw [TauCeti.normCoeff_eq_sum_normFiber, Complex.re_sum]
    _ = r := hre
    _ ≤ ArithmeticFunction.divisorPow ((m * Module.finrank ℚ K : ℕ) : ℝ) n := hr_le

/-- Whenever `‖w P‖ ≤ 1` for all height-one primes `P`, the pushdown Dirichlet series
`LSeries (idealBinomPowPushdown w c)` converges absolutely on `1 < Re(s)`. -/
theorem LSeriesSummable_idealBinomPowPushdown (w : MultiplicativeIdealWeight K)
    (hw : ∀ P : HeightOneSpectrum (𝓞 K), ‖w P.asIdeal‖ ≤ 1) (c : ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (idealBinomPowPushdown w c ·) s := by
  have hdiv := ArithmeticFunction.LSeriesSummable_divisorPow
    (((⌈‖c‖⌉₊ * Module.finrank ℚ K : ℕ) : ℝ) : ℂ) hs
  rw [LSeriesSummable, ← summable_norm_iff] at hdiv ⊢
  refine hdiv.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · gcongr
    have hbd := norm_idealBinomPowPushdown_le_divisorPow w hw (Nat.le_ceil ‖c‖) n
    have hnonneg : 0 ≤ ArithmeticFunction.divisorPow
        ((⌈‖c‖⌉₊ * Module.finrank ℚ K : ℕ) : ℝ) n :=
      ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg _) n
    calc
      ‖idealBinomPowPushdown w c n‖
        ≤ ArithmeticFunction.divisorPow ((⌈‖c‖⌉₊ * Module.finrank ℚ K : ℕ) : ℝ) n := hbd
      _ = ‖(ArithmeticFunction.divisorPow
            ((⌈‖c‖⌉₊ * Module.finrank ℚ K : ℕ) : ℝ) n : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ = ‖ArithmeticFunction.divisorPow
            (((⌈‖c‖⌉₊ * Module.finrank ℚ K : ℕ) : ℝ) : ℂ) n‖ := by
          rw [ArithmeticFunction.ofReal_divisorPow]

private lemma absNorm_eq_prime_and_eq_primeIdealPow_one {p : ℕ} (hp : p.Prime)
    {A : (Ideal (𝓞 K))⁰} (hA : Ideal.absNorm (A : Ideal (𝓞 K)) = p) :
    ∃ P : HeightOneSpectrum (𝓞 K), A = P.primeIdealPow 1 ∧ Ideal.absNorm P.asIdeal = p := by
  classical
  obtain ⟨S, e, hprod⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero A)
  have hp_prod : ∏ P ∈ S, Ideal.absNorm P.asIdeal ^ e P = p := by
    have hnorm := congrArg Ideal.absNorm hprod
    rw [hA, map_prod] at hnorm
    simpa only [map_pow] using hnorm.symm
  have hex : ∃ P ∈ S, e P ≠ 0 := by
    by_contra! hall
    have h1 : ∏ P ∈ S, Ideal.absNorm P.asIdeal ^ e P = 1 :=
      Finset.prod_eq_one fun P hP ↦ by rw [hall P hP, pow_zero]
    rw [h1] at hp_prod
    exact hp.ne_one hp_prod.symm
  obtain ⟨P, hPS, heP⟩ := hex
  have hPgt : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
  have hdvd : Ideal.absNorm P.asIdeal ^ e P ∣ p := by
    rw [← hp_prod]
    exact Finset.dvd_prod_of_mem _ hPS
  have hPpow_gt : 1 < Ideal.absNorm P.asIdeal ^ e P := one_lt_pow₀ hPgt heP
  have hPpow_eq : Ideal.absNorm P.asIdeal ^ e P = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hPpow_gt.ne'
  have hPdvd : Ideal.absNorm P.asIdeal ∣ p :=
    (dvd_pow_self _ heP).trans (hPpow_eq ▸ dvd_rfl)
  have hPnorm : Ideal.absNorm P.asIdeal = p :=
    (hp.eq_one_or_self_of_dvd _ hPdvd).resolve_left hPgt.ne'
  have he1 : e P = 1 := by
    have hpow : p ^ e P = p ^ 1 := by simpa [hPnorm] using hPpow_eq
    exact Nat.pow_right_injective hp.one_lt hpow
  have hother : ∀ Q ∈ S, Q ≠ P → e Q = 0 := by
    intro Q hQS hQP
    by_contra hne
    have hQgt : 1 < Ideal.absNorm Q.asIdeal ^ e Q :=
      one_lt_pow₀ (NumberField.HeightOneSpectrum.one_lt_absNorm Q) hne
    have hmul_dvd : Ideal.absNorm P.asIdeal ^ e P * Ideal.absNorm Q.asIdeal ^ e Q ∣ p := by
      rw [← hp_prod, ← Finset.mul_prod_erase S _ hPS]
      exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hQP, hQS⟩))
    rw [hPpow_eq] at hmul_dvd
    have hle := Nat.le_of_dvd hp.pos hmul_dvd
    nlinarith [hp.pos]
  refine ⟨P, Subtype.ext ?_, hPnorm⟩
  rw [HeightOneSpectrum.coe_primeIdealPow, pow_one, hprod,
    ← Finset.mul_prod_erase S (fun Q ↦ Q.asIdeal ^ e Q) hPS, he1, pow_one]
  have hrest : ∏ Q ∈ S.erase P, Q.asIdeal ^ e Q = 1 :=
    Finset.prod_eq_one fun Q hQ ↦ by
      rw [hother Q (Finset.mem_erase.mp hQ).2 (Finset.mem_erase.mp hQ).1, pow_zero]
  rw [hrest, mul_one]

/-- **Prime evaluation of `idealBinomPowPushdown`**: at any rational prime `p`,
`idealBinomPowPushdown w c p = c * TauCeti.normCoeff K w.toIdealArithmeticFunction p`. -/
theorem idealBinomPowPushdown_apply_prime (w : MultiplicativeIdealWeight K) (c : ℂ) {p : ℕ}
    (hp : p.Prime) :
    idealBinomPowPushdown w c p = c * TauCeti.normCoeff K w.toIdealArithmeticFunction p := by
  rw [idealBinomPowPushdown, TauCeti.normCoeff_eq_sum_normFiber, TauCeti.normCoeff_eq_sum_normFiber,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  obtain ⟨P, rfl, -⟩ :=
    absNorm_eq_prime_and_eq_primeIdealPow_one hp ((TauCeti.mem_normFiber K).mp hA)
  rw [idealBinomPow_primeIdealPow, Ring.multichoose_one_right, pow_one,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    HeightOneSpectrum.coe_primeIdealPow, pow_one]

end Pushdown

section PushdownRayClass

/-- **Ray-class prime-log identity**: for any primitive ray class character `χ` over `K : Type`,
exponent `c : ℂ`, and prime `p`,
`idealBinomPowPushdown χ.character.toMultiplicativeIdealWeight c p * log p`
equals `c * rayClassLogDerivCoeff χ.character p`. -/
theorem idealBinomPowPushdown_prime_mul_log {K : Type} [Field K] [NumberField K]
    (χ : PrimitiveRayClassCharacter K) (c : ℂ) {p : ℕ} (hp : p.Prime) :
    idealBinomPowPushdown χ.character.toMultiplicativeIdealWeight c p * (Real.log p : ℂ) =
      c * rayClassLogDerivCoeff χ.character p := by
  rw [idealBinomPowPushdown_apply_prime _ c hp, rayClassLogDerivCoeff_def,
    PrimitiveRayClassCharacter.of_character,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    RayClassCharacter.val_toUnitaryIdealWeight, TauCeti.normCoeff_eq_sum_normFiber,
    TauCeti.normCoeff_eq_sum_normFiber, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAn : Ideal.absNorm (A : Ideal (𝓞 K)) = p := (TauCeti.mem_normFiber K).mp hA
  obtain ⟨P, rfl, hP⟩ := absNorm_eq_prime_and_eq_primeIdealPow_one hp hAn
  rw [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
    TauCeti.IdealArithmeticFunction.vonMangoldt_apply_prime
      (by simpa [HeightOneSpectrum.coe_primeIdealPow] using P.prime)]
  simp only [HeightOneSpectrum.coe_primeIdealPow, pow_one, hP]

end PushdownRayClass

/-! ### Euler-Product Logarithm and Half-Plane `LSeries` Identity -/

section EulerLog

variable {K : Type*} [Field K] [NumberField K]

/-- The canonical Euler-product logarithm attached to a multiplicative ideal weight `w` on
`Re(s) > 1`: `∑' P, -log (1 - w P / N(P) ^ s)`. -/
def idealWeightEulerLog (w : MultiplicativeIdealWeight K) (s : ℂ) : ℂ :=
  ∑' P : HeightOneSpectrum (𝓞 K),
    -Complex.log (1 - w P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)

/-- Definitional formula for `NumberTheory.idealWeightEulerLog`. -/
theorem idealWeightEulerLog_def (w : MultiplicativeIdealWeight K) (s : ℂ) :
    idealWeightEulerLog w s =
      ∑' P : HeightOneSpectrum (𝓞 K),
        -Complex.log (1 - w P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s) :=
  rfl

private lemma summable_idealTerm_weight_of_norm_le_one (w : MultiplicativeIdealWeight K)
    (hw : ∀ P : HeightOneSpectrum (𝓞 K), ‖w P.asIdeal‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (TauCeti.idealTerm K w.toIdealArithmeticFunction s) := by
  refine TauCeti.summable_idealTerm_of_bounded_of_one_lt_re (C := 1) (fun I ↦ ?_) hs
  rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
  obtain ⟨S, e, hI⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
  have hwI : w (I : Ideal (𝓞 K)) = ∏ P ∈ S, w P.asIdeal ^ e P := by
    rw [hI, map_prod]
    exact Finset.prod_congr rfl fun P _ ↦ map_pow _ _ _
  rw [hwI, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun P _ ↦ by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hw P)

/-- Whenever `‖w P‖ ≤ 1` for all height-one primes `P`, `idealWeightEulerLog w` is holomorphic on
the half-plane `{s : ℂ | 1 < s.re}`. -/
theorem differentiableOn_idealWeightEulerLog (w : MultiplicativeIdealWeight K)
    (hw : ∀ P : HeightOneSpectrum (𝓞 K), ‖w P.asIdeal‖ ≤ 1) :
    DifferentiableOn ℂ (idealWeightEulerLog w) {s : ℂ | 1 < s.re} := by
  set g : ℂ → ℂ := fun z ↦ ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
    (w pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ z) ^ (pe.2 + 1) / ((pe.2 : ℂ) + 1)
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | 1 < s.re} := by
    intro s hs
    obtain ⟨y, hy1, hys⟩ := exists_between hs
    have hy_sum := summable_idealTerm_weight_of_norm_le_one w hw (s := (y : ℂ)) (by simpa using hy1)
    have habs : TauCeti.idealAbscissaOfAbsConv K w.toIdealArithmeticFunction < s.re :=
      lt_of_le_of_lt (TauCeti.idealAbscissaOfAbsConv_le K hy_sum) (by simpa using hys)
    exact (w.hasDerivAt_tsum_prime_pow habs).differentiableAt.differentiableWithinAt
  refine hg_diff.congr fun s hs ↦ ?_
  exact (w.tsum_prime_pow_eq_tsum_neg_log_one_sub
    (summable_idealTerm_weight_of_norm_le_one w hw hs)).symm

/-- **Half-plane `LSeries` exponential-logarithm identity**: whenever `‖w P‖ ≤ 1` for all
height-one primes `P` and `1 < Re(s)`,
`LSeries (idealBinomPowPushdown w c) s = Complex.exp (c * idealWeightEulerLog w s)`. -/
theorem LSeries_idealBinomPowPushdown_eq_exp (w : MultiplicativeIdealWeight K)
    (hw : ∀ P : HeightOneSpectrum (𝓞 K), ‖w P.asIdeal‖ ≤ 1) (c : ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (idealBinomPowPushdown w c ·) s = Complex.exp (c * idealWeightEulerLog w s) := by
  set m : ℕ := ⌈‖c‖⌉₊
  have hm : ‖c‖ ≤ m := Nat.le_ceil ‖c‖
  have htriv_nonneg : ∀ I : (Ideal (𝓞 K))⁰,
      0 ≤ idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ) I := fun I ↦ by
    obtain ⟨r, hr_nn, hr_eq⟩ := idealBinomPow_trivial_eq_real m I
    rw [hr_eq]
    exact Complex.zero_le_real.mpr hr_nn
  have htriv_L : LSeriesSummable
      (TauCeti.normCoeff K (idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ))) s :=
    LSeriesSummable_idealBinomPowPushdown 1 (fun P ↦ by simp [P.ne_bot]) (m : ℂ) hs
  have htriv_ideal : Summable
      (TauCeti.idealTerm K (idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ)) s) :=
    TauCeti.summable_idealTerm_of_nonneg K _ htriv_nonneg htriv_L
  have hideal_sum : Summable (TauCeti.idealTerm K (idealBinomPow w c) s) := by
    refine htriv_ideal.norm.of_norm_bounded fun I ↦ ?_
    rw [TauCeti.norm_idealTerm, TauCeti.norm_idealTerm]
    gcongr
    obtain ⟨r, hr_nn, hr_eq⟩ := idealBinomPow_trivial_eq_real m I
    have hre : (idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ) I).re = r := by
      rw [hr_eq, Complex.ofReal_re]
    have hnorm_triv : ‖idealBinomPow (1 : MultiplicativeIdealWeight K) (m : ℂ) I‖ = r := by
      rw [hr_eq, Complex.norm_real, Real.norm_of_nonneg hr_nn]
    rw [hnorm_triv, ← hre]
    exact norm_idealBinomPow_le w hw hm I
  let D : TauCeti.EulerProductData K :=
    { toIdealArithmeticFunction := idealBinomPow w c
      isMultiplicative := isMultiplicative_idealBinomPow w c }
  have hprod : HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ D.eulerFactor P s)
      (LSeries (idealBinomPowPushdown w c ·) s) :=
    D.hasProd_eulerFactor hideal_sum
  have hw_sum : Summable (TauCeti.idealTerm K w.toIdealArithmeticFunction s) :=
    summable_idealTerm_weight_of_norm_le_one w hw hs
  have hlog_sum := ((w.summable_neg_log_one_sub hw_sum).hasSum.mul_left c).cexp
  have hfactor : ∀ P : HeightOneSpectrum (𝓞 K),
      Complex.exp (c * -Complex.log (1 - w P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)) =
        D.eulerFactor P s := by
    intro P
    set z : ℂ := w P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s
    have hz_norm : ‖z‖ < 1 := w.norm_div_lt_one_of_summable_idealTerm hw_sum P
    have hne : 1 - z ≠ 0 := w.one_sub_div_ne_zero_of_summable_idealTerm hw_sum P
    have hser : D.eulerFactor P s = ∑' e : ℕ, Ring.multichoose c e * z ^ e := by
      rw [D.eulerFactor_eq_tsum]
      refine tsum_congr fun e ↦ ?_
      rw [TauCeti.IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg]
      change idealBinomPow w c (P.primeIdealPow e) *
          ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) ^ e =
        Ring.multichoose c e * z ^ e
      rw [idealBinomPow_primeIdealPow]
      have hcpow : (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) =
          ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹ := by
        rw [Complex.cpow_neg]
      dsimp only [z]
      rw [hcpow, div_eq_mul_inv, mul_pow]
      ring
    have hbin := (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
      (r := c) hz_norm).tsum_eq
    rw [← hser] at hbin
    rw [hbin, one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hne]
    exact congrArg Complex.exp (by ring)
  have hlog_prod : HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ D.eulerFactor P s)
      (Complex.exp (c * idealWeightEulerLog w s)) := by
    rw [idealWeightEulerLog]
    convert hlog_sum using 1
    ext P
    exact (hfactor P).symm
  exact hprod.unique hlog_prod

end EulerLog

/-! ### Finite-List Brauer–Hecke Complex-Power Model Arithmetic Function -/

section ListModel

/-- The arithmetic function pushed down from a single `RayClassPowerFactor`. -/
def rayClassFactorArith (F : RayClassPowerFactor) : ArithmeticFunction ℂ :=
  idealBinomPowPushdown F.char.character.toMultiplicativeIdealWeight F.exponent

/-- Definitional formula for `NumberTheory.rayClassFactorArith`. -/
theorem rayClassFactorArith_def (F : RayClassPowerFactor) :
    rayClassFactorArith F =
      idealBinomPowPushdown F.char.character.toMultiplicativeIdealWeight F.exponent :=
  rfl

/-- The Euler-product logarithm attached to a single `RayClassPowerFactor`. -/
def factorEulerLog (F : RayClassPowerFactor) (s : ℂ) : ℂ :=
  idealWeightEulerLog F.char.character.toMultiplicativeIdealWeight s

/-- Definitional formula for `NumberTheory.factorEulerLog`. -/
theorem factorEulerLog_def (F : RayClassPowerFactor) (s : ℂ) :
    factorEulerLog F s =
      idealWeightEulerLog F.char.character.toMultiplicativeIdealWeight s :=
  rfl

private lemma rayClassFactorArith_norm_weight_le_one (F : RayClassPowerFactor)
    (P : HeightOneSpectrum (𝓞 F.FieldType)) :
    ‖F.char.character.toMultiplicativeIdealWeight P.asIdeal‖ ≤ 1 := by
  have h := F.char.character.toUnitaryIdealWeight.norm_le_one P.asIdeal
  rwa [RayClassCharacter.val_toUnitaryIdealWeight] at h

/-- The **Brauer–Hecke complex-power model arithmetic function** attached to a finite list
`L : List RayClassPowerFactor`, defined as the Dirichlet convolution product of its single-factor
pushdown functions. -/
def rayClassModelArith (L : List RayClassPowerFactor) : ArithmeticFunction ℂ :=
  (L.map rayClassFactorArith).prod

/-- On the empty list, `rayClassModelArith [] = 1` in `ArithmeticFunction ℂ`. -/
@[simp]
theorem rayClassModelArith_nil : rayClassModelArith [] = 1 := rfl

/-- On a cons list, `rayClassModelArith (F :: L) = rayClassFactorArith F * rayClassModelArith L`. -/
@[simp]
theorem rayClassModelArith_cons (F : RayClassPowerFactor) (L : List RayClassPowerFactor) :
    rayClassModelArith (F :: L) = rayClassFactorArith F * rayClassModelArith L := rfl

/-- On a concatenated list, `rayClassModelArith (L₁ ++ L₂)` equals
`rayClassModelArith L₁ * rayClassModelArith L₂`. -/
@[simp]
theorem rayClassModelArith_append (L₁ L₂ : List RayClassPowerFactor) :
    rayClassModelArith (L₁ ++ L₂) = rayClassModelArith L₁ * rayClassModelArith L₂ := by
  simp [rayClassModelArith]

/-- For every list `L : List RayClassPowerFactor`, `rayClassModelArith L 1 = 1`. -/
@[simp]
theorem rayClassModelArith_one (L : List RayClassPowerFactor) : rayClassModelArith L 1 = 1 := by
  induction L with
  | nil => simp
  | cons F L ih =>
    rw [rayClassModelArith_cons, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
      Finset.sum_singleton]
    simp [rayClassFactorArith, ih]

/-- For every list `L : List RayClassPowerFactor`, `rayClassModelArith L` is multiplicative. -/
theorem isMultiplicative_rayClassModelArith (L : List RayClassPowerFactor) :
    (rayClassModelArith L).IsMultiplicative := by
  induction L with
  | nil => exact ArithmeticFunction.isMultiplicative_one
  | cons F L ih =>
    rw [rayClassModelArith_cons]
    exact (isMultiplicative_idealBinomPowPushdown _ _).mul ih

/-- Negating all exponents in `L` produces the Dirichlet convolution inverse of
`rayClassModelArith L`. -/
theorem rayClassModelArith_mul_neg (L : List RayClassPowerFactor) :
    rayClassModelArith L * rayClassModelArith (L.map RayClassPowerFactor.negExp) = 1 := by
  induction L with
  | nil => simp
  | cons F L ih =>
    rw [List.map_cons, rayClassModelArith_cons, rayClassModelArith_cons]
    have hinv : rayClassFactorArith F * rayClassFactorArith F.negExp = 1 := by
      rw [rayClassFactorArith_def, rayClassFactorArith_def, RayClassPowerFactor.negExp_char,
        RayClassPowerFactor.negExp_exponent]
      exact idealBinomPowPushdown_mul_neg _ _
    calc
      rayClassFactorArith F * rayClassModelArith L *
          (rayClassFactorArith F.negExp * rayClassModelArith (L.map RayClassPowerFactor.negExp))
        = (rayClassFactorArith F * rayClassFactorArith F.negExp) *
            (rayClassModelArith L * rayClassModelArith (L.map RayClassPowerFactor.negExp)) := by
          ring
      _ = 1 * 1 := by rw [hinv, ih]
      _ = 1 := one_mul 1

/-- Every Brauer–Hecke model arithmetic function `rayClassModelArith L` is a unit in the
Dirichlet convolution ring `ArithmeticFunction ℂ`. -/
theorem isUnit_rayClassModelArith (L : List RayClassPowerFactor) :
    IsUnit (rayClassModelArith L) :=
  ⟨⟨rayClassModelArith L, rayClassModelArith (L.map RayClassPowerFactor.negExp),
    rayClassModelArith_mul_neg L,
    (mul_comm _ _).trans (rayClassModelArith_mul_neg L)⟩, rfl⟩

private def factorBoundOrder (F : RayClassPowerFactor) : ℕ :=
  ⌈‖F.exponent‖⌉₊ * Module.finrank ℚ F.FieldType

private lemma norm_rayClassModelArith_le_sum (L : List RayClassPowerFactor) (n : ℕ) :
    ‖rayClassModelArith L n‖ ≤
      ArithmeticFunction.divisorPow ((L.map factorBoundOrder).sum : ℝ) n := by
  induction L generalizing n with
  | nil =>
    simp only [rayClassModelArith_nil, List.map_nil, List.sum_nil, Nat.cast_zero,
      ArithmeticFunction.divisorPow_zero_left]
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · simp [hn]
  | cons F L ih =>
    rw [rayClassModelArith_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      ← ArithmeticFunction.divisorPow_mul, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun xy _ ↦ ?_)
    rw [norm_mul]
    have hF : ‖rayClassFactorArith F xy.1‖ ≤
        ArithmeticFunction.divisorPow (factorBoundOrder F : ℝ) xy.1 :=
      norm_idealBinomPowPushdown_le_divisorPow _ (rayClassFactorArith_norm_weight_le_one F)
        (Nat.le_ceil ‖F.exponent‖) xy.1
    exact mul_le_mul hF (ih xy.2) (norm_nonneg _)
      (ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg _) xy.1)

/-- **Uniform divisor-power majorant**: for every finite list `L : List RayClassPowerFactor`,
there exists `M ≥ 1` such that `‖rayClassModelArith L n‖ ≤ ArithmeticFunction.divisorPow M n` for
all `n : ℕ`. -/
theorem exists_norm_rayClassModelArith_le_divisorPow (L : List RayClassPowerFactor) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ,
      ‖rayClassModelArith L n‖ ≤ ArithmeticFunction.divisorPow (M : ℝ) n := by
  refine ⟨max 1 (L.map factorBoundOrder).sum, le_max_left _ _, fun n ↦ ?_⟩
  exact (norm_rayClassModelArith_le_sum L n).trans
    (ArithmeticFunction.divisorPow_mono_left (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (le_max_right _ _)) n)

/-- For every list `L : List RayClassPowerFactor`, `LSeries (rayClassModelArith L)` converges
absolutely on `1 < Re(s)`. -/
theorem LSeriesSummable_rayClassModelArith (L : List RayClassPowerFactor) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable (rayClassModelArith L ·) s := by
  induction L with
  | nil =>
    rw [rayClassModelArith_nil]
    refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [LSeries.term, hn]
  | cons F L ih =>
    rw [rayClassModelArith_cons]
    exact ArithmeticFunction.LSeriesSummable_mul
      (LSeriesSummable_idealBinomPowPushdown _ (rayClassFactorArith_norm_weight_le_one F)
        F.exponent hs) ih

private lemma mul_apply_prime_of_apply_one {f g : ArithmeticFunction ℂ}
    (hf : f 1 = 1) (hg : g 1 = 1) {p : ℕ} (hp : p.Prime) :
    (f * g) p = f p + g p := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' fun x y ↦ f x * g y,
    hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.div_self hp.pos, Nat.div_one, hf, hg]
  ring

/-- **Prime evaluation of `rayClassModelArith`**: at every rational prime `p`,
`rayClassModelArith L p` equals the sum of the single-factor prime coefficients. -/
theorem rayClassModelArith_apply_prime (L : List RayClassPowerFactor) {p : ℕ} (hp : p.Prime) :
    rayClassModelArith L p = (L.map fun F ↦ rayClassFactorArith F p).sum := by
  induction L with
  | nil => simp [hp.ne_one]
  | cons F L ih =>
    have hF1 : rayClassFactorArith F 1 = 1 := by simp [rayClassFactorArith]
    rw [rayClassModelArith_cons, mul_apply_prime_of_apply_one hF1 (rayClassModelArith_one L) hp,
      List.map_cons, List.sum_cons, ih]

/-- **Prime-log evaluation matching `rayClassLogDerivCoeff`**: at every rational prime `p`,
`rayClassModelArith L p * log p` equals the weighted sum
`∑ F ← L, F.exponent * rayClassLogDerivCoeff F.char.character p`. -/
theorem rayClassModelArith_prime_mul_log (L : List RayClassPowerFactor) {p : ℕ} (hp : p.Prime) :
    rayClassModelArith L p * (Real.log p : ℂ) =
      (L.map fun F ↦ F.exponent * rayClassLogDerivCoeff F.char.character p).sum := by
  rw [rayClassModelArith_apply_prime L hp]
  induction L with
  | nil => simp
  | cons F L ih =>
    rw [List.map_cons, List.sum_cons, add_mul, List.map_cons, List.sum_cons, ih,
      rayClassFactorArith_def, idealBinomPowPushdown_prime_mul_log F.char F.exponent hp]

/-- **Half-plane `LSeries` exponential-logarithm identity for `rayClassModelArith`**: for
`1 < Re(s)`, `LSeries (rayClassModelArith L) s = exp (∑ F ← L, F.exponent * factorEulerLog F s)`. -/
theorem LSeries_rayClassModelArith_eq_exp (L : List RayClassPowerFactor) {s : ℂ} (hs : 1 < s.re) :
    LSeries (rayClassModelArith L ·) s =
      Complex.exp (L.map fun F ↦ F.exponent * factorEulerLog F s).sum := by
  induction L with
  | nil =>
    simp only [rayClassModelArith_nil, List.map_nil, List.sum_nil, Complex.exp_zero]
    rw [show (fun n ↦ (1 : ArithmeticFunction ℂ) n) = LSeries.delta from
        funext fun n ↦ by simp [ArithmeticFunction.one_apply, LSeries.delta],
      LSeries_delta, Pi.one_apply]
  | cons F L ih =>
    have hFsum : LSeriesSummable (rayClassFactorArith F ·) s :=
      LSeriesSummable_idealBinomPowPushdown _ (rayClassFactorArith_norm_weight_le_one F)
        F.exponent hs
    have hLsum : LSeriesSummable (rayClassModelArith L ·) s :=
      LSeriesSummable_rayClassModelArith L hs
    rw [rayClassModelArith_cons, ArithmeticFunction.LSeries_mul' hFsum hLsum,
      List.map_cons, List.sum_cons, Complex.exp_add, ih,
      rayClassFactorArith_def, factorEulerLog_def,
      LSeries_idealBinomPowPushdown_eq_exp _ (rayClassFactorArith_norm_weight_le_one F)
        F.exponent hs]

/-- Each single-factor Euler logarithm `factorEulerLog F` is holomorphic on `{s : ℂ | 1 < s.re}`. -/
theorem differentiableOn_factorEulerLog (F : RayClassPowerFactor) :
    DifferentiableOn ℂ (factorEulerLog F) {s : ℂ | 1 < s.re} :=
  differentiableOn_idealWeightEulerLog _ (rayClassFactorArith_norm_weight_le_one F)

/-- **Non-vacuity witness over `ℚ`**: for the trivial ray class character `1` on `ℚ` with
arbitrary complex exponent `c`, `rayClassModelArith [⟨ℚ, 1, c⟩] p = c` at every rational prime
`p`. -/
theorem rayClassModelArith_rational_trivial_apply_prime (c : ℂ) {p : ℕ} (hp : p.Prime) :
    rayClassModelArith [⟨ℚ, (1 : PrimitiveRayClassCharacter ℚ), c⟩] p = c := by
  rw [rayClassModelArith_apply_prime _ hp, List.map_singleton, List.sum_singleton,
    rayClassFactorArith_def]
  dsimp only
  rw [PrimitiveRayClassCharacter.character_one, RayClassCharacter.toMultiplicativeIdealWeight_one,
    PrimitiveRayClassCharacter.conductor_one, Modulus.support_one,
    idealBinomPowPushdown_apply_prime _ c hp]
  have hw1 : MultiplicativeIdealWeight.ofBadPrimes
      ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ)))
      (Finset.finite_toSet ∅) = (1 : MultiplicativeIdealWeight ℚ) := by
    ext I
    simp [MultiplicativeIdealWeight.one_apply]
  rw [hw1, MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
    TauCeti.normCoeff_one_rat_apply hp.pos, mul_one]

end ListModel

end NumberTheory

end
