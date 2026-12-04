/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Rademacher Sign Encodings, Product Measures, Sub-Gaussianity, and Walsh Characters

This module develops a unified interface for symmetric Rademacher random variables and their finite
products across the Boolean hypercube `Bool` / `Fin n → Bool`, the integer unit group `ℤˣ`, and the
real Rademacher law `TauCeti.Probability.rademacherMeasure`, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Probability.boolToSignInt`, `PaperLib.Probability.boolToSign`,
  `PaperLib.Probability.boolEquivUnitsInt`, `PaperLib.Probability.boolXorEquivUnitsInt`: sign
  encodings of `Bool` into `ℤ`, `ℝ`, and `ℤˣ`, with XNOR/XOR multiplicative laws.
* `PaperLib.Probability.fairBoolPMF`, `PaperLib.Probability.fairBoolMeasure`,
  `PaperLib.Probability.stdRademacherMeasure`, `PaperLib.Probability.rademacherProductMeasure`:
  fair Boolean probability mass function and uniform measure, standard Rademacher measure on `ℝ`,
  and the `n`-fold Rademacher product measure on `Fin n → Bool`.
* `PaperLib.Probability.walshFunction`: Walsh–Rademacher character `χ_S(ε) = ∏_{i ∈ S} ε_i`.

## Main results

* `PaperLib.Probability.fairBoolMeasure_map_boolToSign`,
  `PaperLib.Probability.hasSubgaussianMGF_boolToSign_fairBoolMeasure`,
  `PaperLib.Probability.hasSubgaussianMGF_id_stdRademacherMeasure`,
  `PaperLib.Probability.mgf_linear_rademacherProductMeasure`,
  `PaperLib.Probability.hasSubgaussianMGF_linear_rademacherProductMeasure`: exact hyperbolic-cosine
  moment generating function `∏ i, cosh (t * a i)` and sub-Gaussian MGF bounds for linear
  Rademacher sums.
* `PaperLib.Probability.walshFunction_orthonormal`,
  `PaperLib.Probability.integral_sq_rademacherSum`,
  `PaperLib.Probability.integral_pow_four_rademacherSum`,
  `PaperLib.Probability.integral_pow_four_rademacherSum_le`: `L²`-orthonormality of Walsh
  characters, Parseval's identity, and the exact fourth-moment formula
  `3 (∑ a_i^2)^2 - 2 ∑ a_i^4`.

## References

* J. L. Walsh, *A closed set of normal orthogonal functions* (1923), Amer. J. Math. 45(1), 5–24,
  doi:10.2307/2387224.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables* (1963), J. Amer.
  Statist. Assoc. 58(301), 13–30, doi:10.1080/01621459.1963.10500830.
* U. Haagerup, *The best constants in the Khintchine inequality* (1981), Studia Math. 70(3),
  231–283, doi:10.4064/sm-70-3-231-283.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces* (1991), Springer,
  doi:10.1007/978-3-642-20212-4.
* R. O'Donnell, *Analysis of Boolean Functions* (2014), Cambridge University Press,
  doi:10.1017/cbo9781139814782.
* R. Vershynin, *High-Dimensional Probability* (2018), Cambridge University Press,
  doi:10.1017/9781108231596.

## Tags

Rademacher distribution, sub-Gaussian MGF, Walsh characters, fourth moment, Boolean hypercube
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace PaperLib.Probability

/-! ### Canonical Boolean Sign Encodings -/

/-- Canonical integer sign encoding `true ↦ 1`, `false ↦ -1`. -/
def boolToSignInt (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Definitional expansion of `boolToSignInt`. -/
lemma boolToSignInt_def (b : Bool) : boolToSignInt b = if b then 1 else -1 := by rfl

@[simp]
lemma boolToSignInt_true : boolToSignInt true = 1 := by rfl

@[simp]
lemma boolToSignInt_false : boolToSignInt false = -1 := by rfl

@[simp]
lemma boolToSignInt_not (b : Bool) : boolToSignInt (!b) = -boolToSignInt b := by
  cases b <;> rfl

@[simp]
lemma abs_boolToSignInt (b : Bool) : |boolToSignInt b| = 1 := by
  cases b <;> decide

@[simp]
lemma boolToSignInt_sq (b : Bool) : boolToSignInt b ^ 2 = 1 := by
  cases b <;> decide

@[simp]
lemma boolToSignInt_mul_self (b : Bool) : boolToSignInt b * boolToSignInt b = 1 := by
  cases b <;> decide

/-- Every integer sign `boolToSignInt b` equals `1` or `-1`. -/
lemma boolToSignInt_eq_one_or_neg_one (b : Bool) :
    boolToSignInt b = 1 ∨ boolToSignInt b = -1 := by
  cases b <;> simp

/-- `boolToSignInt` maps Boolean equivalence (XNOR) to integer multiplication. -/
lemma boolToSignInt_beq (a b : Bool) :
    boolToSignInt (a == b) = boolToSignInt a * boolToSignInt b := by
  cases a <;> cases b <;> decide

/-- `boolToSignInt` maps Boolean exclusive-or (XOR) to the negated product. -/
lemma boolToSignInt_xor (a b : Bool) :
    boolToSignInt (xor a b) = -(boolToSignInt a * boolToSignInt b) := by
  cases a <;> cases b <;> decide

/-- Negated `boolToSignInt` (`false ↦ 1`, `true ↦ -1`) is a homomorphism from XOR to `*`. -/
lemma neg_boolToSignInt_xor (a b : Bool) :
    -boolToSignInt (xor a b) = (-boolToSignInt a) * (-boolToSignInt b) := by
  cases a <;> cases b <;> decide

/-- `boolToSignInt` is injective. -/
lemma boolToSignInt_injective : Function.Injective boolToSignInt := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Canonical real sign encoding `true ↦ 1`, `false ↦ -1`. -/
def boolToSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional expansion of `boolToSign`. -/
lemma boolToSign_def (b : Bool) : boolToSign b = if b then 1 else -1 := by rfl

@[simp]
lemma boolToSign_true : boolToSign true = 1 := by rfl

@[simp]
lemma boolToSign_false : boolToSign false = -1 := by rfl

/-- `boolToSign` is the real cast of `boolToSignInt`. -/
lemma boolToSign_eq_cast_int (b : Bool) : boolToSign b = (boolToSignInt b : ℝ) := by
  cases b <;> simp [boolToSign_def, boolToSignInt_def]

@[simp]
lemma boolToSign_not (b : Bool) : boolToSign (!b) = -boolToSign b := by
  cases b <;> simp [boolToSign_def]

@[simp]
lemma abs_boolToSign (b : Bool) : |boolToSign b| = 1 := by
  cases b <;> norm_num [boolToSign_def]

@[simp]
lemma boolToSign_sq (b : Bool) : boolToSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolToSign_def]

@[simp]
lemma boolToSign_mul_self (b : Bool) : boolToSign b * boolToSign b = 1 := by
  cases b <;> norm_num [boolToSign_def]

/-- Every real sign `boolToSign b` equals `1` or `-1`. -/
lemma boolToSign_eq_one_or_neg_one (b : Bool) :
    boolToSign b = 1 ∨ boolToSign b = -1 := by
  cases b <;> simp

/-- `boolToSign` maps Boolean equivalence (XNOR) to real multiplication. -/
lemma boolToSign_beq (a b : Bool) :
    boolToSign (a == b) = boolToSign a * boolToSign b := by
  cases a <;> cases b <;> norm_num [boolToSign_def]

/-- `boolToSign` maps Boolean exclusive-or (XOR) to the negated product. -/
lemma boolToSign_xor (a b : Bool) :
    boolToSign (xor a b) = -(boolToSign a * boolToSign b) := by
  cases a <;> cases b <;> norm_num [boolToSign_def]

/-- Negated `boolToSign` (`false ↦ 1`, `true ↦ -1`) is a homomorphism from XOR to `*`. -/
lemma neg_boolToSign_xor (a b : Bool) :
    -boolToSign (xor a b) = (-boolToSign a) * (-boolToSign b) := by
  cases a <;> cases b <;> norm_num [boolToSign_def]

/-- `boolToSign` is injective. -/
lemma boolToSign_injective : Function.Injective boolToSign := by
  intro a b h
  cases a <;> cases b <;> simp [boolToSign_def] at h ⊢ <;> norm_num at h

/-- `boolToSign` is measurable with respect to the discrete σ-algebra on `Bool`. -/
lemma measurable_boolToSign : Measurable boolToSign :=
  measurable_of_countable boolToSign

/-- Canonical equivalence `Bool ≃ ℤˣ` sending `true ↦ 1` and `false ↦ -1`. -/
def boolEquivUnitsInt : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun u := decide (u = 1)
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

@[simp]
lemma boolEquivUnitsInt_true : boolEquivUnitsInt true = 1 := by rfl

@[simp]
lemma boolEquivUnitsInt_false : boolEquivUnitsInt false = -1 := by rfl

@[simp]
lemma boolEquivUnitsInt_symm_one : boolEquivUnitsInt.symm 1 = true := by decide

@[simp]
lemma boolEquivUnitsInt_symm_neg_one : boolEquivUnitsInt.symm (-1) = false := by decide

@[simp]
lemma coe_boolEquivUnitsInt_int (b : Bool) :
    (boolEquivUnitsInt b : ℤ) = boolToSignInt b := by
  cases b <;> rfl

/-- The real cast of `boolEquivUnitsInt b` equals `boolToSign b`. -/
lemma coe_boolEquivUnitsInt_real (b : Bool) :
    ((boolEquivUnitsInt b : ℤ) : ℝ) = boolToSign b := by
  cases b <;> simp [boolToSign_def]

/-- `boolEquivUnitsInt` maps Boolean equivalence (XNOR) to multiplication in `ℤˣ`. -/
lemma boolEquivUnitsInt_beq (a b : Bool) :
    boolEquivUnitsInt (a == b) = boolEquivUnitsInt a * boolEquivUnitsInt b := by
  cases a <;> cases b <;> decide

/-- `boolEquivUnitsInt` maps Boolean XOR to negated multiplication in `ℤˣ`. -/
lemma boolEquivUnitsInt_xor (a b : Bool) :
    boolEquivUnitsInt (xor a b) = -(boolEquivUnitsInt a * boolEquivUnitsInt b) := by
  cases a <;> cases b <;> decide

/-- Canonical equivalence `Bool ≃ ℤˣ` sending `false ↦ 1` and `true ↦ -1`, converting XOR into
group multiplication in `ℤˣ`. -/
def boolXorEquivUnitsInt : Bool ≃ ℤˣ where
  toFun b := if b then -1 else 1
  invFun u := decide (u = -1)
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

@[simp]
lemma boolXorEquivUnitsInt_false : boolXorEquivUnitsInt false = 1 := by rfl

@[simp]
lemma boolXorEquivUnitsInt_true : boolXorEquivUnitsInt true = -1 := by rfl

/-- `boolXorEquivUnitsInt` is a group isomorphism from `(Bool, xor)` onto `(ℤˣ, *)`. -/
lemma boolXorEquivUnitsInt_xor (a b : Bool) :
    boolXorEquivUnitsInt (xor a b) = boolXorEquivUnitsInt a * boolXorEquivUnitsInt b := by
  cases a <;> cases b <;> decide

/-! ### Fair Bernoulli PMF and Uniform Measure on `Bool` -/

/-- The fair Bernoulli probability mass function on `Bool`, assigning mass `1 / 2` to each bit. -/
def fairBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ← one_div, ENNReal.add_halves])

/-- Definitional expansion of `fairBoolPMF`. -/
lemma fairBoolPMF_def :
    fairBoolPMF =
      PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
        (by rw [Fintype.sum_bool, ← one_div, ENNReal.add_halves]) := by rfl

@[simp]
lemma fairBoolPMF_apply (b : Bool) : fairBoolPMF b = (2⁻¹ : ℝ≥0∞) := by
  rw [fairBoolPMF_def, PMF.ofFintype_apply]

/-- Uniform probability measure on `Bool` induced by `fairBoolPMF`. -/
def fairBoolMeasure : Measure Bool :=
  fairBoolPMF.toMeasure

/-- Definitional expansion of `fairBoolMeasure`. -/
lemma fairBoolMeasure_def : fairBoolMeasure = fairBoolPMF.toMeasure := by rfl

/-- `fairBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  rw [fairBoolMeasure_def]
  infer_instance

@[simp]
lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [fairBoolMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    fairBoolPMF_apply]

/-- `fairBoolMeasure` is the equally weighted sum of the Dirac masses at `false` and `true`. -/
lemma fairBoolMeasure_eq_dirac :
    fairBoolMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := by
  ext s hs
  rw [fairBoolMeasure_def, fairBoolPMF.toMeasure_apply hs, tsum_fintype, Fintype.sum_bool]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [ht, hf, add_comm]

/-- Every function on `Bool` is integrable with respect to `fairBoolMeasure`. -/
lemma integrable_fairBoolMeasure {E : Type*} [NormedAddCommGroup E] (f : Bool → E) :
    Integrable f fairBoolMeasure :=
  Integrable.of_finite

/-- Integration against `fairBoolMeasure` averages evaluation at `false` and `true`. -/
lemma integral_fairBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂fairBoolMeasure = (1 / 2 : ℝ) • f false + (1 / 2 : ℝ) • f true := by
  rw [integral_fintype (integrable_fairBoolMeasure f), Fintype.sum_bool]
  simp only [Measure.real, fairBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    one_div, add_comm]

@[simp]
lemma integral_boolToSign_fairBoolMeasure : ∫ b, boolToSign b ∂fairBoolMeasure = 0 := by
  rw [integral_fairBoolMeasure]
  norm_num

@[simp]
lemma variance_boolToSign_fairBoolMeasure : variance boolToSign fairBoolMeasure = 1 := by
  rw [variance_eq_integral (by fun_prop)]
  simp only [integral_boolToSign_fairBoolMeasure, sub_zero]
  rw [integral_fairBoolMeasure]
  norm_num

@[simp]
lemma mgf_boolToSign_fairBoolMeasure (t : ℝ) :
    mgf boolToSign fairBoolMeasure t = Real.cosh t := by
  rw [mgf, integral_fairBoolMeasure, Real.cosh_eq]
  simp only [boolToSign_false, boolToSign_true, smul_eq_mul]
  ring_nf

/-- `boolToSign` under `fairBoolMeasure` is sub-Gaussian with variance proxy `1`. -/
theorem hasSubgaussianMGF_boolToSign_fairBoolMeasure :
    HasSubgaussianMGF boolToSign 1 fairBoolMeasure where
  integrable_exp_mul _ := integrable_fairBoolMeasure _
  mgf_le t := by
    rw [mgf_boolToSign_fairBoolMeasure]
    simpa using Real.cosh_le_exp_half_sq t

/-! ### Standard Rademacher Measure on `ℝ` (Bridged to `TauCeti`) -/

/-- The standard Rademacher probability measure on `ℝ`, assigning mass `1 / 2` to each of `-1`
and `1`. Defined directly as `TauCeti.Probability.rademacherMeasure`. -/
def stdRademacherMeasure : Measure ℝ :=
  TauCeti.Probability.rademacherMeasure

/-- Definitional bridge from `stdRademacherMeasure` to `TauCeti.Probability.rademacherMeasure`. -/
lemma stdRademacherMeasure_def :
    stdRademacherMeasure = TauCeti.Probability.rademacherMeasure := by rfl

/-- `stdRademacherMeasure` is the equally weighted sum of Dirac masses at `-1` and `1`. -/
lemma stdRademacherMeasure_eq_dirac :
    stdRademacherMeasure =
      (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac 1 :=
  TauCeti.Probability.rademacherMeasure_eq

/-- `stdRademacherMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureStdRademacherMeasure :
    IsProbabilityMeasure stdRademacherMeasure := by
  rw [stdRademacherMeasure_def]
  infer_instance

/-- Pushing `fairBoolMeasure` forward along `boolToSign` yields `stdRademacherMeasure`. -/
theorem fairBoolMeasure_map_boolToSign :
    fairBoolMeasure.map boolToSign = stdRademacherMeasure := by
  rw [fairBoolMeasure_eq_dirac, stdRademacherMeasure_eq_dirac,
    Measure.map_add _ _ measurable_boolToSign,
    Measure.map_smul _ measurable_boolToSign.aemeasurable,
    Measure.map_smul _ measurable_boolToSign.aemeasurable,
    Measure.map_dirac' measurable_boolToSign,
    Measure.map_dirac' measurable_boolToSign]
  simp only [boolToSign_false, boolToSign_true]
  congr 1
  · ext s _
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, one_div, ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat]
  · ext s _
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, one_div, ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat]

/-- Integration against `stdRademacherMeasure` averages evaluation at `-1` and `1`. -/
theorem integral_stdRademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂stdRademacherMeasure = (1 / 2 : ℝ) • f (-1) + (1 / 2 : ℝ) • f 1 :=
  TauCeti.Probability.integral_rademacherMeasure f

@[simp]
theorem integral_id_stdRademacherMeasure : ∫ x, x ∂stdRademacherMeasure = 0 :=
  TauCeti.Probability.integral_id_rademacherMeasure

@[simp]
theorem variance_id_stdRademacherMeasure : variance id stdRademacherMeasure = 1 :=
  TauCeti.Probability.variance_id_rademacherMeasure

@[simp]
theorem mgf_id_stdRademacherMeasure (t : ℝ) :
    mgf id stdRademacherMeasure t = Real.cosh t :=
  TauCeti.Probability.mgf_id_rademacherMeasure t

/-- The identity random variable under `stdRademacherMeasure` is sub-Gaussian with parameter `1`. -/
theorem hasSubgaussianMGF_id_stdRademacherMeasure :
    HasSubgaussianMGF id 1 stdRademacherMeasure where
  integrable_exp_mul := TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure
  mgf_le t := by
    rw [mgf_id_stdRademacherMeasure]
    simpa using Real.cosh_le_exp_half_sq t

/-- Explicit MGF upper bound `cosh t ≤ exp (t ^ 2 / 2)` for `stdRademacherMeasure`. -/
theorem mgf_id_stdRademacherMeasure_le (t : ℝ) :
    mgf id stdRademacherMeasure t ≤ Real.exp (t ^ 2 / 2) := by
  simpa using hasSubgaussianMGF_id_stdRademacherMeasure.mgf_le t

/-! ### `n`-Fold Product Rademacher Measure on `Fin n → Bool` -/

/-- The `n`-fold independent product Rademacher probability measure on `Fin n → Bool`. -/
def rademacherProductMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ fairBoolMeasure

/-- Definitional expansion of `rademacherProductMeasure`. -/
lemma rademacherProductMeasure_def (n : ℕ) :
    rademacherProductMeasure n = Measure.pi fun _ : Fin n ↦ fairBoolMeasure := by rfl

/-- `rademacherProductMeasure n` is a probability measure on `Fin n → Bool`. -/
instance instIsProbabilityMeasureRademacherProductMeasure (n : ℕ) :
    IsProbabilityMeasure (rademacherProductMeasure n) := by
  rw [rademacherProductMeasure_def]
  infer_instance

@[simp]
theorem rademacherProductMeasure_singleton (n : ℕ) (ε : Fin n → Bool) :
    rademacherProductMeasure n {ε} = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [rademacherProductMeasure_def, Measure.pi_singleton]
  simp

/-- Every function on `Fin n → Bool` is integrable against `rademacherProductMeasure n`. -/
theorem integrable_rademacherProductMeasure {E : Type*} [NormedAddCommGroup E] (n : ℕ)
    (f : (Fin n → Bool) → E) : Integrable f (rademacherProductMeasure n) :=
  Integrable.of_finite

/-- Integration against `rademacherProductMeasure n` is the uniform average over `Fin n → Bool`. -/
theorem integral_rademacherProductMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (f : (Fin n → Bool) → E) :
    ∫ ε, f ε ∂(rademacherProductMeasure n) =
      ((2 : ℝ)⁻¹ ^ n) • ∑ ε : Fin n → Bool, f ε := by
  rw [integral_fintype (integrable_rademacherProductMeasure n f), Finset.smul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  simp [Measure.real, rademacherProductMeasure_singleton]

/-- Scalar integration against `rademacherProductMeasure n` coincides with the uniform finite
expectation `𝔼 ε : Fin n → Bool, f ε`. -/
theorem integral_rademacherProductMeasure_eq_expect (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ∫ ε, f ε ∂(rademacherProductMeasure n) = 𝔼 ε : Fin n → Bool, f ε := by
  rw [integral_rademacherProductMeasure, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul, inv_pow, div_eq_inv_mul]

/-- Bridge between `rademacherProductMeasure n` on `Fin n → Bool` and uniform expectation over
sign vectors `Fin n → ℤˣ`. -/
theorem integral_rademacherProductMeasure_eq_expect_units (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    ∫ ε, f (fun i ↦ boolToSign (ε i)) ∂(rademacherProductMeasure n) =
      𝔼 u : Fin n → ℤˣ, f (fun i ↦ ((u i : ℤ) : ℝ)) := by
  rw [integral_rademacherProductMeasure_eq_expect]
  let e : (Fin n → Bool) ≃ (Fin n → ℤˣ) := Equiv.piCongrRight fun _ ↦ boolEquivUnitsInt
  exact Fintype.expect_equiv e
    (fun ε ↦ f (fun i ↦ boolToSign (ε i)))
    (fun u ↦ f (fun i ↦ ((u i : ℤ) : ℝ)))
    fun ε ↦ by
      congr 1
      ext i
      simp [e, boolToSign_eq_cast_int]

/-- Pushing `rademacherProductMeasure n` forward along the `i`-th signed coordinate recovers
`stdRademacherMeasure`. -/
theorem rademacherProductMeasure_map_coord (n : ℕ) (i : Fin n) :
    (rademacherProductMeasure n).map (fun ε ↦ boolToSign (ε i)) = stdRademacherMeasure := by
  have hcoord : (rademacherProductMeasure n).map (fun ε : Fin n → Bool ↦ ε i) =
      fairBoolMeasure := by
    rw [rademacherProductMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin n ↦ fairBoolMeasure) i).map_eq
  calc (rademacherProductMeasure n).map (fun ε ↦ boolToSign (ε i))
      = ((rademacherProductMeasure n).map (fun ε : Fin n → Bool ↦ ε i)).map boolToSign := by
          rw [Measure.map_map measurable_boolToSign (measurable_pi_apply i)]
          rfl
    _ = fairBoolMeasure.map boolToSign := by rw [hcoord]
    _ = stdRademacherMeasure := fairBoolMeasure_map_boolToSign

/-- The `n` signed coordinates `ε ↦ boolToSign (ε i)` are mutually independent under
`rademacherProductMeasure n`. -/
theorem iIndepFun_boolToSign_rademacherProductMeasure (n : ℕ) :
    iIndepFun (fun i (ε : Fin n → Bool) ↦ boolToSign (ε i)) (rademacherProductMeasure n) := by
  rw [rademacherProductMeasure_def]
  exact iIndepFun_pi fun _ ↦ measurable_boolToSign.aemeasurable

@[simp]
theorem integral_coord_rademacherProductMeasure (n : ℕ) (i : Fin n) :
    ∫ ε, boolToSign (ε i) ∂(rademacherProductMeasure n) = 0 := by
  have hmap := rademacherProductMeasure_map_coord n i
  have hmeas : AEMeasurable (fun ε : Fin n → Bool ↦ boolToSign (ε i))
      (rademacherProductMeasure n) :=
    (measurable_boolToSign.comp (measurable_pi_apply i)).aemeasurable
  have h1 : ∫ x, x ∂((rademacherProductMeasure n).map (fun ε ↦ boolToSign (ε i))) =
      ∫ ε, boolToSign (ε i) ∂(rademacherProductMeasure n) :=
    integral_map hmeas measurable_id.aestronglyMeasurable
  rw [hmap, integral_id_stdRademacherMeasure] at h1
  exact h1.symm

@[simp]
theorem variance_coord_rademacherProductMeasure (n : ℕ) (i : Fin n) :
    variance (fun ε ↦ boolToSign (ε i)) (rademacherProductMeasure n) = 1 := by
  have hmap := rademacherProductMeasure_map_coord n i
  have hmeas : AEMeasurable (fun ε : Fin n → Bool ↦ boolToSign (ε i))
      (rademacherProductMeasure n) :=
    (measurable_boolToSign.comp (measurable_pi_apply i)).aemeasurable
  have hv : variance id ((rademacherProductMeasure n).map (fun ε ↦ boolToSign (ε i))) =
      variance (fun ε ↦ boolToSign (ε i)) (rademacherProductMeasure n) := by
    rw [variance_map measurable_id.aemeasurable hmeas]
    rfl
  rw [← hv, hmap, variance_id_stdRademacherMeasure]

/-- Each signed coordinate under `rademacherProductMeasure n` is sub-Gaussian with parameter `1`. -/
theorem hasSubgaussianMGF_coord_rademacherProductMeasure (n : ℕ) (i : Fin n) :
    HasSubgaussianMGF (fun ε ↦ boolToSign (ε i)) 1 (rademacherProductMeasure n) := by
  have hmeas : AEMeasurable (fun ε : Fin n → Bool ↦ boolToSign (ε i))
      (rademacherProductMeasure n) :=
    (measurable_boolToSign.comp (measurable_pi_apply i)).aemeasurable
  rw [← HasSubgaussianMGF.id_map_iff hmeas, rademacherProductMeasure_map_coord]
  exact hasSubgaussianMGF_id_stdRademacherMeasure

/-- Exact MGF of a linear Rademacher combination `∑ i, a i * boolToSign (ε i)`. -/
theorem mgf_linear_rademacherProductMeasure {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    mgf (fun ε ↦ ∑ i, a i * boolToSign (ε i)) (rademacherProductMeasure n) t =
      ∏ i : Fin n, Real.cosh (t * a i) := by
  rw [mgf, rademacherProductMeasure_def]
  have hexp : (fun ε : Fin n → Bool ↦ Real.exp (t * ∑ i : Fin n, a i * boolToSign (ε i))) =
      fun ε ↦ ∏ i : Fin n, Real.exp ((t * a i) * boolToSign (ε i)) := by
    ext ε
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hexp]
  have hprod := MeasureTheory.integral_fintype_prod_eq_prod
    (E := fun _ : Fin n ↦ Bool)
    (f := fun (i : Fin n) (b : Bool) ↦ Real.exp ((t * a i) * boolToSign b))
    (μ := fun _ : Fin n ↦ fairBoolMeasure)
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact mgf_boolToSign_fairBoolMeasure (t * a i)

/-- A linear combination `∑ i, a i * boolToSign (ε i)` is sub-Gaussian with variance proxy
`∑ i, a i ^ 2`. -/
theorem hasSubgaussianMGF_linear_rademacherProductMeasure {n : ℕ} (a : Fin n → ℝ) :
    HasSubgaussianMGF (fun ε ↦ ∑ i, a i * boolToSign (ε i))
      (Real.toNNReal (∑ i : Fin n, a i ^ 2)) (rademacherProductMeasure n) where
  integrable_exp_mul _ := integrable_rademacherProductMeasure n _
  mgf_le t := by
    rw [mgf_linear_rademacherProductMeasure]
    calc ∏ i : Fin n, Real.cosh (t * a i)
        ≤ ∏ i : Fin n, Real.exp ((t * a i) ^ 2 / 2) := by
            gcongr with i _
            exact Real.cosh_le_exp_half_sq (t * a i)
      _ = Real.exp (∑ i : Fin n, (t * a i) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp ((Real.toNNReal (∑ i : Fin n, a i ^ 2) : ℝ) * t ^ 2 / 2) := by
            congr 1
            rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)),
              Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit sub-Gaussian MGF inequality for linear Rademacher sums. -/
theorem mgf_linear_rademacherProductMeasure_le {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    mgf (fun ε ↦ ∑ i, a i * boolToSign (ε i)) (rademacherProductMeasure n) t ≤
      Real.exp ((∑ i : Fin n, a i ^ 2) * t ^ 2 / 2) := by
  have h := (hasSubgaussianMGF_linear_rademacherProductMeasure a).mgf_le t
  rwa [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))] at h

/-! ### Walsh–Rademacher Characters, Orthonormality, and Low Moments -/

/-- The Walsh–Rademacher character `w_S(ε) = ∏_{i ∈ S} boolToSign (ε i)` indexed by a subset
`S ⊆ Fin n`. -/
def walshFunction {n : ℕ} (S : Finset (Fin n)) (ε : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, boolToSign (ε i)

/-- Definitional expansion of `walshFunction`. -/
lemma walshFunction_def {n : ℕ} (S : Finset (Fin n)) (ε : Fin n → Bool) :
    walshFunction S ε = ∏ i ∈ S, boolToSign (ε i) := by rfl

@[simp]
lemma walshFunction_empty {n : ℕ} (ε : Fin n → Bool) :
    walshFunction (∅ : Finset (Fin n)) ε = 1 := by
  simp [walshFunction_def]

@[simp]
lemma walshFunction_singleton {n : ℕ} (i : Fin n) (ε : Fin n → Bool) :
    walshFunction {i} ε = boolToSign (ε i) := by
  simp [walshFunction_def]

/-- Product of two Walsh–Rademacher characters equals the character of their symmetric
difference. -/
theorem walshFunction_mul {n : ℕ} (S T : Finset (Fin n)) (ε : Fin n → Bool) :
    walshFunction S ε * walshFunction T ε = walshFunction (symmDiff S T) ε := by
  rw [walshFunction_def, walshFunction_def, walshFunction_def]
  have hS : ∏ i ∈ S, boolToSign (ε i) =
      (∏ i ∈ S \ T, boolToSign (ε i)) * (∏ i ∈ S ∩ T, boolToSign (ε i)) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hT : ∏ i ∈ T, boolToSign (ε i) =
      (∏ i ∈ T \ S, boolToSign (ε i)) * (∏ i ∈ S ∩ T, boolToSign (ε i)) := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have hinter : (∏ i ∈ S ∩ T, boolToSign (ε i)) * (∏ i ∈ S ∩ T, boolToSign (ε i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ boolToSign_mul_self (ε i)
  have hsymm : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.2 fun i hi1 hi2 ↦
      (Finset.mem_sdiff.1 hi1).2 (Finset.mem_sdiff.1 hi2).1
  rw [hsymm, Finset.prod_union hdisj, hS, hT]
  calc ((∏ i ∈ S \ T, boolToSign (ε i)) * ∏ i ∈ S ∩ T, boolToSign (ε i)) *
        ((∏ i ∈ T \ S, boolToSign (ε i)) * ∏ i ∈ S ∩ T, boolToSign (ε i))
      = ((∏ i ∈ S \ T, boolToSign (ε i)) * (∏ i ∈ T \ S, boolToSign (ε i))) *
        ((∏ i ∈ S ∩ T, boolToSign (ε i)) * (∏ i ∈ S ∩ T, boolToSign (ε i))) := by ring
    _ = (∏ i ∈ S \ T, boolToSign (ε i)) * (∏ i ∈ T \ S, boolToSign (ε i)) := by
        rw [hinter, mul_one]

/-- Expectation of a Walsh–Rademacher character is `1` for `S = ∅` and `0` otherwise. -/
theorem integral_walshFunction {n : ℕ} (S : Finset (Fin n)) :
    ∫ ε, walshFunction S ε ∂(rademacherProductMeasure n) = if S = ∅ then 1 else 0 := by
  have hprod : (fun ε : Fin n → Bool ↦ walshFunction S ε) =
      fun ε ↦ ∏ i : Fin n, if i ∈ S then boolToSign (ε i) else 1 := by
    ext ε
    rw [walshFunction_def, ← Finset.prod_filter]
    congr 1
    ext i
    simp
  rw [hprod, rademacherProductMeasure_def]
  have hpi := MeasureTheory.integral_fintype_prod_eq_prod
    (E := fun _ : Fin n ↦ Bool)
    (f := fun (i : Fin n) (b : Bool) ↦ if i ∈ S then boolToSign b else 1)
    (μ := fun _ : Fin n ↦ fairBoolMeasure)
  rw [hpi]
  split_ifs with hS
  · subst hS
    simp only [Finset.notMem_empty, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul,
      mul_one, prod_const_one]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hS
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

/-- **Walsh–Rademacher orthonormality**: the characters `{w_S : S ⊆ Fin n}` form an orthonormal
system in `L²(rademacherProductMeasure n)`. -/
theorem walshFunction_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    ∫ ε, walshFunction S ε * walshFunction T ε ∂(rademacherProductMeasure n) =
      if S = T then 1 else 0 := by
  simp_rw [walshFunction_mul]
  rw [integral_walshFunction]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  simp only [hiff]

/-- Rademacher coordinate functions are orthonormal in `L²(rademacherProductMeasure n)`. -/
theorem coord_orthonormal {n : ℕ} (i j : Fin n) :
    ∫ ε, boolToSign (ε i) * boolToSign (ε j) ∂(rademacherProductMeasure n) =
      if i = j then 1 else 0 := by
  have h := walshFunction_orthonormal ({i} : Finset (Fin n)) {j}
  simpa only [walshFunction_singleton, Finset.singleton_inj] using h

/-- **Parseval identity for Rademacher sums**:
`𝔼[(∑ i, a i * ε_i)^2] = ∑ i, a i ^ 2`. -/
theorem integral_sq_rademacherSum {n : ℕ} (a : Fin n → ℝ) :
    ∫ ε, (∑ i : Fin n, a i * boolToSign (ε i)) ^ 2 ∂(rademacherProductMeasure n) =
      ∑ i : Fin n, a i ^ 2 := by
  have hsq : (fun ε : Fin n → Bool ↦ (∑ i : Fin n, a i * boolToSign (ε i)) ^ 2) =
      fun ε ↦ ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (boolToSign (ε i) * boolToSign (ε j)) := by
    ext ε
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, integral_finsetSum _ fun i _ ↦ integrable_rademacherProductMeasure n _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_rademacherProductMeasure n _]
  simp_rw [integral_const_mul, coord_orthonormal]
  simp [sq]

/-- Exact fourth-moment identity for linear Rademacher sums:
`𝔼[(∑ i, a i * ε_i)^4] = 3 (∑ i, a i ^ 2)^2 - 2 ∑ i, a i ^ 4`. -/
theorem integral_pow_four_rademacherSum {n : ℕ} (a : Fin n → ℝ) :
    ∫ ε, (∑ i : Fin n, a i * boolToSign (ε i)) ^ 4 ∂(rademacherProductMeasure n) =
      3 * (∑ i : Fin n, a i ^ 2) ^ 2 - 2 * ∑ i : Fin n, a i ^ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let μ := rademacherProductMeasure (n + 1)
    have hsplit : ∫ ε : Fin (n + 1) → Bool,
        (∑ i : Fin (n + 1), a i * boolToSign (ε i)) ^ 4 ∂μ =
        ∫ ε : Fin n → Bool,
          ((a 0 + ∑ i : Fin n, a i.succ * boolToSign (ε i)) ^ 4 +
           (-a 0 + ∑ i : Fin n, a i.succ * boolToSign (ε i)) ^ 4) / 2
        ∂(rademacherProductMeasure n) := by
      simp only [μ, integral_rademacherProductMeasure_eq_expect]
      let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv fun _ ↦ Bool
      rw [← Fintype.expect_equiv e
        (fun p ↦ (∑ i : Fin (n + 1), a i * boolToSign (e p i)) ^ 4)
        (fun ε ↦ (∑ i : Fin (n + 1), a i * boolToSign (ε i)) ^ 4)
        (fun _ ↦ rfl)]
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        ← Finset.univ_product_univ, Finset.sum_product_right]
      have hcard : (Fintype.card (Bool × (Fin n → Bool)) : ℝ) =
          2 * (Fintype.card (Fin n → Bool) : ℝ) := by
        simp [Fintype.card_prod]
      rw [hcard, ← div_div, Finset.sum_div]
      refine congrArg (· / (Fintype.card (Fin n → Bool) : ℝ)) ?_
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [Fin.sum_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
        boolToSign_true, boolToSign_false, mul_one, mul_neg_one]
    have halg : ∀ ε : Fin n → Bool,
        ((a 0 + ∑ i : Fin n, a i.succ * boolToSign (ε i)) ^ 4 +
         (-a 0 + ∑ i : Fin n, a i.succ * boolToSign (ε i)) ^ 4) / 2 =
        a 0 ^ 4 + 6 * a 0 ^ 2 * (∑ i : Fin n, a i.succ * boolToSign (ε i)) ^ 2 +
          (∑ i : Fin n, a i.succ * boolToSign (ε i)) ^ 4 := fun ε ↦ by ring
    rw [hsplit]
    simp_rw [halg]
    have h1 : Integrable (fun _ : Fin n → Bool ↦ a 0 ^ 4) (rademacherProductMeasure n) :=
      integrable_rademacherProductMeasure n _
    have h2 : Integrable
        (fun ε : Fin n → Bool ↦ 6 * a 0 ^ 2 * (∑ i : Fin n, a i.succ * boolToSign (ε i)) ^ 2)
        (rademacherProductMeasure n) :=
      integrable_rademacherProductMeasure n _
    have h12 : Integrable
        (fun ε : Fin n → Bool ↦
          a 0 ^ 4 + 6 * a 0 ^ 2 * (∑ i : Fin n, a i.succ * boolToSign (ε i)) ^ 2)
        (rademacherProductMeasure n) :=
      integrable_rademacherProductMeasure n _
    have h3 : Integrable
        (fun ε : Fin n → Bool ↦ (∑ i : Fin n, a i.succ * boolToSign (ε i)) ^ 4)
        (rademacherProductMeasure n) :=
      integrable_rademacherProductMeasure n _
    rw [integral_add h12 h3, integral_add h1 h2, integral_const, integral_const_mul,
      integral_sq_rademacherSum (fun i ↦ a i.succ), ih (fun i ↦ a i.succ)]
    simp only [probReal_univ, one_smul, Fin.sum_univ_succ]
    ring

/-- Fourth-moment Khintchine upper bound: `𝔼[(∑ i, a i * ε_i)^4] ≤ 3 (∑ i, a i ^ 2)^2`. -/
theorem integral_pow_four_rademacherSum_le {n : ℕ} (a : Fin n → ℝ) :
    ∫ ε, (∑ i : Fin n, a i * boolToSign (ε i)) ^ 4 ∂(rademacherProductMeasure n) ≤
      3 * (∑ i : Fin n, a i ^ 2) ^ 2 := by
  rw [integral_pow_four_rademacherSum]
  have hnonneg : 0 ≤ ∑ i : Fin n, a i ^ 4 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  linarith

/-! ### Non-Vacuity Witness on `Fin 2 → Bool` -/

/-- Non-degenerate `n = 2` witness certifying Walsh orthogonality, Parseval variance `2`, and
exact MGF `cosh(t)^2` under `rademacherProductMeasure 2`. -/
private theorem rademacherProductMeasure_two_witness (t : ℝ) :
    (∫ ε, walshFunction ({0} : Finset (Fin 2)) ε * walshFunction ({1} : Finset (Fin 2)) ε
        ∂(rademacherProductMeasure 2) = 0) ∧
    (∫ ε, (∑ i : Fin 2, (1 : ℝ) * boolToSign (ε i)) ^ 2 ∂(rademacherProductMeasure 2) = 2) ∧
    (mgf (fun ε ↦ ∑ i : Fin 2, (1 : ℝ) * boolToSign (ε i)) (rademacherProductMeasure 2) t =
      Real.cosh t ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [walshFunction_orthonormal]
    have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    simp [hne]
  · rw [integral_sq_rademacherSum]
    norm_num
  · rw [mgf_linear_rademacherProductMeasure]
    simp [sq]

end PaperLib.Probability
