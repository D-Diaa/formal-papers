/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import PaperLib.NumberTheory.EulerSystems.KatoPerfectIwasw

import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Height-One Prime Localization Criteria, Uniformizer Isogenies, and Specialization Descent

This module develops the height-one prime localization criterion for Iwasawa characteristic-ideal
divisibility over rationalized polynomial algebras `K[X]`, uniformizer-power absorption for
residual-reducibility lattice inclusions over `R[X] → (FractionRing R)[X]`, Euler-system assembly
away from a finite exceptional set of height-one primes, and augmentation specialization descent at
`X = 0` following K. Kato (2004), *p-adic Hodge theory and values of zeta functions of modular
forms*, Astérisque **295**, Theorem 13.4 and Section 16.4, and J. Neukirch, A. Schmidt, and
K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed., Grundlehren der mathematischen
Wissenschaften **323**, Springer, Chapter V, Section 3, Proposition 5.3.19.
-/

@[expose] public section

open Polynomial

namespace PaperLib.NumberTheory.EulerSystems.HeightOneDivisib

/-! ### 1. Height-One Valuation Exponents, Exact Triples, and Twist Operators -/

section HeightOneValuation
/-- **Height-One Valuation Exponent**: the `P`-adic valuation exponent `v_P(f) ∈ ℕ` of `f : R[X]`
at `P : R[X]`, recording the `(P)`-localized elementary-divisor length on nonzero `f`. -/
noncomputable def heightOneLength {R : Type*} [CommRing R] (P f : R[X]) : ℕ :=
  multiplicity P f
/-- **Height-One Valuation of Units**: at `1 : R[X]`, `heightOneLength P 1 = 0`. -/
@[scoped simp]
theorem heightOneLength_one {R : Type*} [CommRing R] (P : R[X]) : heightOneLength P 1 = 0 :=
  multiplicity_one_right
/-- **Height-One Valuation of Units**: if `u : R[X]` is invertible, `heightOneLength P u = 0`. -/
theorem heightOneLength_of_isUnit_right {R : Type*} [CommRing R] (P : R[X]) {u : R[X]}
    (hu : IsUnit u) : heightOneLength P u = 0 :=
  multiplicity_of_isUnit_right hu
/-- **Height-One Valuation Self-Evaluation**: for irreducible `P : R[X]`, `v_P(P) = 1`. -/
theorem heightOneLength_self {R : Type*} [CommRing R] {P : R[X]}
    (hP : Irreducible P) : heightOneLength P P = 1 :=
  hP.multiplicity_self
/-- **Height-One Valuation Associate Invariance**: associated right arguments have equal length. -/
theorem heightOneLength_eq_of_associated_right {R : Type*} [CommRing R] (P : R[X]) {f g : R[X]}
    (hfg : Associated f g) : heightOneLength P f = heightOneLength P g :=
  multiplicity_eq_of_associated_right hfg
/-- **Height-One Valuation Associate Invariance**: associated prime generators have equal length. -/
theorem heightOneLength_eq_of_associated_left {R : Type*} [CommRing R] {P Q : R[X]}
    (hPQ : Associated P Q) (f : R[X]) : heightOneLength P f = heightOneLength Q f :=
  (multiplicity_eq_of_associated_left hPQ).symm
/-- **Height-One Valuation Nonzero Scalar Invariance**: scaling by nonzero `C c` preserves `v_P`. -/
theorem heightOneLength_C_mul {K : Type*} [Field K] (P f : K[X]) {c : K} (hc : c ≠ 0) :
    heightOneLength P (C c * f) = heightOneLength P f := by
  have hu : IsUnit (C c : K[X]) := isUnit_C.mpr (IsUnit.mk0 c hc)
  have hassoc : Associated (C c * f) f := mul_comm (C c) f ▸ (associated_mul_unit_right f _ hu).symm
  exact heightOneLength_eq_of_associated_right P hassoc
/-- **Height-One Normalized Factor Count Formula**: for irreducible `P` and `f ≠ 0` over a field,
`heightOneLength P f` counts `normalize P` in `normalizedFactors f`. -/
theorem heightOneLength_eq_count_normalizedFactors {K : Type*} [Field K] [DecidableEq K]
    {P f : K[X]} (hP : Irreducible P) (_hf : f ≠ 0) :
    heightOneLength P f = (UniqueFactorizationMonoid.normalizedFactors f).count (normalize P) :=
  UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP
private theorem finiteMultiplicity_of_irreducible_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [WfDvdMonoid R] {P f : R[X]} (hP : Irreducible P) (hf : f ≠ 0) : FiniteMultiplicity P f :=
  FiniteMultiplicity.of_not_isUnit hP.not_isUnit hf
/-- **Height-One Prime Power Divisibility Threshold**: `P ^ k ∣ f ↔ k ≤ heightOneLength P f`. -/
theorem pow_dvd_iff_le_heightOneLength {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    {P f : R[X]} (hP : Irreducible P) (hf : f ≠ 0) (k : ℕ) :
    P ^ k ∣ f ↔ k ≤ heightOneLength P f :=
  (finiteMultiplicity_of_irreducible_ne_zero hP hf).pow_dvd_iff_le_multiplicity
/-- **Height-One Exact Valuation Characterization**: `v_P(f) = n ↔ P^n ∣ f ∧ ¬ P^(n + 1) ∣ f`. -/
theorem heightOneLength_eq_iff {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    {P f : R[X]} (hP : Irreducible P) (hf : f ≠ 0) (n : ℕ) :
    heightOneLength P f = n ↔ P ^ n ∣ f ∧ ¬P ^ (n + 1) ∣ f :=
  (finiteMultiplicity_of_irreducible_ne_zero hP hf).multiplicity_eq_iff
/-- **Height-One Valuation Vanishing Criterion**: `heightOneLength P f = 0 ↔ ¬ P ∣ f`. -/
theorem heightOneLength_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    {P f : R[X]} (hP : Irreducible P) (hf : f ≠ 0) : heightOneLength P f = 0 ↔ ¬P ∣ f :=
  multiplicity_eq_zero (finiteMultiplicity_of_irreducible_ne_zero hP hf)
/-- **Height-One Valuation Monotonicity Under Divisibility**: `f ∣ g` implies `v_P(f) ≤ v_P(g)`. -/
theorem heightOneLength_mono_of_dvd {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    {P f g : R[X]} (hP : Irreducible P) (hg : g ≠ 0) (hfg : f ∣ g) :
    heightOneLength P f ≤ heightOneLength P g := by
  rw [← pow_dvd_iff_le_heightOneLength hP hg]
  exact (pow_multiplicity_dvd P f).trans hfg
/-- **Height-One Valuation Additivity on Products**: over a UFD `R`, for irreducible `P : R[X]` and
nonzero `f, g : R[X]`, `heightOneLength P (f * g) = heightOneLength P f + heightOneLength P g`. -/
theorem heightOneLength_mul {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P f g : R[X]} (hP : Irreducible P) (hf : f ≠ 0) (hg : g ≠ 0) :
    heightOneLength P (f * g) = heightOneLength P f + heightOneLength P g := by
  have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
  exact multiplicity_mul hP_prime (FiniteMultiplicity.of_prime_left hP_prime (mul_ne_zero hf hg))
/-- **Height-One Valuation Power Formula**: over a UFD `R`, for irreducible `P : R[X]`, nonzero
`f : R[X]`, and `n : ℕ`, `heightOneLength P (f ^ n) = n * heightOneLength P f`. -/
theorem heightOneLength_pow {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P f : R[X]} (hP : Irreducible P) (hf : f ≠ 0) (n : ℕ) :
    heightOneLength P (f ^ n) = n * heightOneLength P f := by
  induction n with
  | zero => simp [heightOneLength_one]
  | succ m ih =>
    rw [pow_succ', heightOneLength_mul hP hf (pow_ne_zero m hf), ih, Nat.succ_mul, add_comm]
/-- **Height-One Valuation of Irreducible Powers**: over a UFD `R`, for irreducible `P : R[X]` and
`n : ℕ`, `heightOneLength P (P ^ n) = n`. -/
@[scoped simp]
theorem heightOneLength_pow_self {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {P : R[X]} (hP : Irreducible P) (n : ℕ) :
    heightOneLength P (P ^ n) = n := by
  rw [heightOneLength_pow hP hP.ne_zero n, heightOneLength_self hP, mul_one]
/-- **Height-One Valuation of Distinct Monic Irreducibles**: over a field `K`, distinct monic
irreducible polynomials `P ≠ Q` satisfy `heightOneLength P Q = 0`. -/
theorem heightOneLength_of_monic_irreducible_ne {K : Type*} [Field K] {P Q : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hne : P ≠ Q) :
    heightOneLength P Q = 0 := by
  rw [heightOneLength_eq_zero_iff hPi hQi.ne_zero]
  exact fun hdvd ↦ hne (eq_of_monic_of_associated hPm hQm
    ((hPi.dvd_irreducible_iff_associated hQi).mp hdvd))
/-- **Principal Characteristic Ideal**: the principal ideal `Ideal.span {f}` of `R[X]`. -/
noncomputable def charPolyIdeal {R : Type*} [CommRing R] (f : R[X]) : Ideal R[X] :=
  Ideal.span {f}
/-- **Principal Characteristic Ideal Properties**: `g ∈ charPolyIdeal f` iff `f ∣ g`. -/
@[scoped simp]
theorem mem_charPolyIdeal_iff {R : Type*} [CommRing R] (f g : R[X]) :
    g ∈ charPolyIdeal f ↔ f ∣ g :=
  Ideal.mem_span_singleton
/-- **Principal Characteristic Ideal Inclusion Dictionary**: `f ∣ g` iff
`charPolyIdeal g ≤ charPolyIdeal f` (`char(M) ⊇ char(N)` corresponds to `F ∣ G`). -/
theorem charPolyIdeal_dvd_iff_superset {R : Type*} [CommRing R] (f g : R[X]) :
    f ∣ g ↔ charPolyIdeal g ≤ charPolyIdeal f :=
  Ideal.span_singleton_le_span_singleton.symm
/-- **Principal Characteristic Ideal Properties**: `charPolyIdeal (f * g)` equals
`charPolyIdeal f * charPolyIdeal g`. -/
theorem charPolyIdeal_mul {R : Type*} [CommRing R] (f g : R[X]) :
    charPolyIdeal (f * g) = charPolyIdeal f * charPolyIdeal g :=
  (Ideal.span_singleton_mul_span_singleton f g).symm
/-- **Principal Characteristic Ideal Properties**: associated polynomials generate the same
`charPolyIdeal`. -/
theorem charPolyIdeal_eq_of_associated {R : Type*} [CommRing R] {f g : R[X]}
    (hfg : Associated f g) : charPolyIdeal f = charPolyIdeal g := by
  rcases hfg with ⟨u, rfl⟩
  refine le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ⟨↑u⁻¹, ?_⟩)
    (Ideal.span_singleton_le_span_singleton.mpr ⟨↑u, rfl⟩)
  rw [mul_assoc, Units.mul_inv, mul_one]

/-- **Short Exact Characteristic Triple**: pure polynomial data `(subPoly, midPoly, quotPoly)`
modeling characteristic polynomials in a short exact sequence `0 → M' → M → M'' → 0`. -/
structure ExactCharTriple (R : Type*) [CommRing R] where
  /-- Characteristic polynomial of the submodule `M'`. -/
  subPoly : R[X]
  /-- Characteristic polynomial of the middle module `M`. -/
  midPoly : R[X]
  /-- Characteristic polynomial of the quotient module `M''`. -/
  quotPoly : R[X]

/-- **Multiplicative Characteristic Triple Predicate**: `E : ExactCharTriple R` has nonzero outer
characteristic polynomials whose product is associated to `E.midPoly` (NSW Proposition 5.3.19). -/
def IsMultiplicativeCharTriple {R : Type*} [CommRing R] (E : ExactCharTriple R) : Prop :=
  E.subPoly ≠ 0 ∧ E.quotPoly ≠ 0 ∧ Associated E.midPoly (E.subPoly * E.quotPoly)

/-- **Exact-Triple Height-One Length Additivity**: if `IsMultiplicativeCharTriple E` holds over a
UFD `R`, `heightOneLength P E.midPoly = heightOneLength P E.subPoly + heightOneLength P E.quotPoly`
at every irreducible `P : R[X]`. -/
theorem heightOneLength_mid_eq_add {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {E : ExactCharTriple R} (hE : IsMultiplicativeCharTriple E)
    {P : R[X]} (hP : Irreducible P) :
    heightOneLength P E.midPoly =
      heightOneLength P E.subPoly + heightOneLength P E.quotPoly := by
  rcases hE with ⟨hsub, hquot, hassoc⟩
  rw [heightOneLength_eq_of_associated_right P hassoc, heightOneLength_mul hP hsub hquot]

/-- **Exact-Triple Characteristic Ideal Factorization**: if `IsMultiplicativeCharTriple E` holds,
`charPolyIdeal E.midPoly = charPolyIdeal E.subPoly * charPolyIdeal E.quotPoly`. -/
theorem charPolyIdeal_mid_eq_mul {R : Type*} [CommRing R] {E : ExactCharTriple R}
    (hE : IsMultiplicativeCharTriple E) :
    charPolyIdeal E.midPoly = charPolyIdeal E.subPoly * charPolyIdeal E.quotPoly := by
  rw [charPolyIdeal_eq_of_associated hE.2.2, charPolyIdeal_mul]

/-- **Quotient Multiplication Submodule Stability**: multiplication by `g` maps `(f)` into
`(f * g)`. -/
theorem mem_comap_lsmul_span_mul {R : Type*} [CommRing R] (f g : R[X]) :
    Ideal.span {f} ≤ Submodule.comap (LinearMap.lsmul R[X] R[X] g) (Ideal.span {f * g}) := by
  intro x hx
  rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul]
  rw [Ideal.mem_span_singleton] at hx ⊢
  rcases hx with ⟨q, rfl⟩
  exact ⟨q, by ring⟩
/-- **Quotient Multiplication Inclusion**: the canonical `R[X]`-linear map
`R[X] ⧸ (f) →ₗ[R[X]] R[X] ⧸ (f * g)` sending `[x]` to `[g * x]`. -/
noncomputable def quotMulSubMap {R : Type*} [CommRing R] (f g : R[X]) :
    (R[X] ⧸ Ideal.span {f}) →ₗ[R[X]] (R[X] ⧸ Ideal.span {f * g}) :=
  Submodule.mapQ (Ideal.span {f}) (Ideal.span {f * g}) (LinearMap.lsmul R[X] R[X] g)
    (mem_comap_lsmul_span_mul f g)
/-- **Quotient Multiplication Projection**: the canonical `R[X]`-linear projection
`R[X] ⧸ (f * g) →ₗ[R[X]] R[X] ⧸ (g)`. -/
noncomputable def quotMulProjMap {R : Type*} [CommRing R] (f g : R[X]) :
    (R[X] ⧸ Ideal.span {f * g}) →ₗ[R[X]] (R[X] ⧸ Ideal.span {g}) :=
  Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left g f))
/-- **Quotient Multiplication Map Evaluations**: evaluating `quotMulSubMap` on `mk x`. -/
@[scoped simp]
theorem quotMulSubMap_mkQ {R : Type*} [CommRing R] (f g x : R[X]) :
    quotMulSubMap f g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g * x) :=
  rfl
/-- **Quotient Multiplication Map Evaluations**: evaluating `quotMulProjMap` on `mk x`. -/
@[scoped simp]
theorem quotMulProjMap_mkQ {R : Type*} [CommRing R] (f g x : R[X]) :
    quotMulProjMap f g (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  rfl

/-- **Exactness of Cyclic Torsion Quotients**: over an integral domain `R`, if `g ≠ 0`, then
`quotMulSubMap f g` is injective. -/
theorem quotMulSubMap_injective {R : Type*} [CommRing R] [IsDomain R] (f : R[X]) {g : R[X]}
    (hg : g ≠ 0) : Function.Injective (quotMulSubMap f g) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.mem_ker, quotMulSubMap_mkQ, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton] at hz
  rcases hz with ⟨q, hq⟩
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  exact ⟨q, mul_left_cancel₀ hg (by linear_combination hq)⟩

/-- **Exactness of Cyclic Torsion Quotients**: `quotMulProjMap f g` is surjective. -/
theorem quotMulProjMap_surjective {R : Type*} [CommRing R] (f g : R[X]) :
    Function.Surjective (quotMulProjMap f g) := by
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- **Exactness of Cyclic Torsion Quotients**: `R[X] ⧸ (f) → R[X] ⧸ (f * g) → R[X] ⧸ (g)` via
`quotMulSubMap f g` and `quotMulProjMap f g` is exact. -/
theorem quotMul_exact {R : Type*} [CommRing R] (f g : R[X]) :
    Function.Exact (quotMulSubMap f g) (quotMulProjMap f g) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [quotMulProjMap_mkQ, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨Submodule.Quotient.mk q, hq ▸ rfl⟩, ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [quotMulSubMap_mkQ, Submodule.Quotient.eq, Ideal.mem_span_singleton] at hz
  rcases hz with ⟨r, hr⟩
  exact ⟨q - f * r, by linear_combination -hr⟩

/-- **Height-One Local-to-Global UFD Divisibility Criterion**: over a UFD `R`, for nonzero
`F, G : R[X]`, `F ∣ G` iff `heightOneLength P F ≤ heightOneLength P G` for every irreducible `P`. -/
theorem dvd_iff_forall_irreducible_length_le {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {F G : R[X]} (hF : F ≠ 0) (hG : G ≠ 0) :
    F ∣ G ↔ ∀ P : R[X], Irreducible P → heightOneLength P F ≤ heightOneLength P G := by
  rw [UniqueFactorizationMonoid.dvd_iff_multiplicity_le hF hG]
  exact ⟨fun h P hP ↦ h P (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP),
    fun h P hP ↦ h P hP.irreducible⟩

/-- **Height-One Local-to-Global Monic Criterion**: over a field `K`, for nonzero `F, G : K[X]`,
`F ∣ G` iff `heightOneLength P F ≤ heightOneLength P G` for every monic irreducible `P : K[X]`. -/
theorem dvd_iff_forall_monic_length_le {K : Type*} [Field K] {F G : K[X]}
    (hF : F ≠ 0) (hG : G ≠ 0) :
    F ∣ G ↔ ∀ P : K[X], P.Monic → Irreducible P → heightOneLength P F ≤ heightOneLength P G := by
  rw [dvd_iff_forall_irreducible_length_le hF hG]
  refine ⟨fun h P _ hPi ↦ h P hPi, fun h Q hQi ↦ ?_⟩
  set P : K[X] := Q * C Q.leadingCoeff⁻¹
  have hPm : P.Monic := monic_mul_leadingCoeff_inv hQi.ne_zero
  have hlc : Q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hQi.ne_zero)
  have hu : IsUnit (C Q.leadingCoeff⁻¹ : K[X]) := isUnit_C.mpr (IsUnit.mk0 Q.leadingCoeff⁻¹ hlc)
  have hassoc : Associated Q P := associated_mul_unit_right Q (C Q.leadingCoeff⁻¹) hu
  rw [heightOneLength_eq_of_associated_left hassoc F,
    heightOneLength_eq_of_associated_left hassoc G]
  exact h P hPm (hassoc.irreducible hQi)

/-- **Height-One Characteristic-Ideal Inclusion Criterion**: over a field `K`, for nonzero
`F, G : K[X]`, `charPolyIdeal G ≤ charPolyIdeal F` iff `heightOneLength P F ≤ heightOneLength P G`
at every monic irreducible `P : K[X]`. -/
theorem charPolyIdeal_le_iff_monic_length_le {K : Type*} [Field K] {F G : K[X]}
    (hF : F ≠ 0) (hG : G ≠ 0) :
    charPolyIdeal G ≤ charPolyIdeal F ↔
      ∀ P : K[X], P.Monic → Irreducible P → heightOneLength P F ≤ heightOneLength P G := by
  rw [← charPolyIdeal_dvd_iff_superset]
  exact dvd_iff_forall_monic_length_le hF hG

/-- **Four-Term Exact Sequence Divisibility Transfer**: over a UFD `R`, if nonzero characteristic
polynomials satisfy `Associated (F₁ * F₃) (F₂ * F₄)`, then `F₄ ∣ F₃ ↔ F₁ ∣ F₂`. -/
theorem dvd_transfer_of_associated_mul_four {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {F₁ F₂ F₃ F₄ : R[X]}
    (hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0) (hF₃ : F₃ ≠ 0) (hF₄ : F₄ ≠ 0)
    (hassoc : Associated (F₁ * F₃) (F₂ * F₄)) :
    F₄ ∣ F₃ ↔ F₁ ∣ F₂ := by
  rw [dvd_iff_forall_irreducible_length_le hF₄ hF₃,
    dvd_iff_forall_irreducible_length_le hF₁ hF₂]
  have hsum (P : R[X]) (hP : Irreducible P) :
      heightOneLength P F₁ + heightOneLength P F₃ =
        heightOneLength P F₂ + heightOneLength P F₄ := by
    rw [← heightOneLength_mul hP hF₁ hF₃, ← heightOneLength_mul hP hF₂ hF₄]
    exact heightOneLength_eq_of_associated_right P hassoc
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩
  · have hs := hsum P hP
    have hle := h P hP
    omega
  · have hs := hsum P hP
    have hle := h P hP
    omega

/-- **Iwasawa Topological-Generator Twist Operator**: the `R`-linear endomorphism of `R[X]`
multiplying by `X + C a` (modeling the group-like generator `γ = 1 + T` when `a = 1`). -/
noncomputable def twistPolyEndo (R : Type*) [CommRing R] (a : R) : R[X] →ₗ[R] R[X] :=
  (LinearMap.lsmul R[X] R[X] (X + C a)).restrictScalars R
/-- **Iwasawa Twist Operator Properties**: `twistPolyEndo R a f = (X + C a) * f`. -/
@[scoped simp]
theorem twistPolyEndo_apply {R : Type*} [CommRing R] (a : R) (f : R[X]) :
    twistPolyEndo R a f = (X + C a) * f :=
  rfl
/-- **Iwasawa Twist Operator Properties**: over a domain `R`, `twistPolyEndo R a` is injective. -/
theorem twistPolyEndo_injective {R : Type*} [CommRing R] [IsDomain R] (a : R) :
    Function.Injective (twistPolyEndo R a) := by
  intro f g hfg
  rw [twistPolyEndo_apply, twistPolyEndo_apply] at hfg
  have hne : (X + C a : R[X]) ≠ 0 := by
    intro hzero
    have h1 : (X + C a : R[X]).coeff 1 = 0 := by rw [hzero, coeff_zero]
    rw [coeff_add, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, add_zero] at h1
    exact one_ne_zero h1
  exact mul_left_cancel₀ hne hfg
/-- **Iwasawa Twist Operator Properties**: `twistPolyEndo R 1 f - f = X * f`. -/
theorem twistPolyEndo_one_sub_id_apply {R : Type*} [CommRing R] (f : R[X]) :
    twistPolyEndo R 1 f - f = X * f := by
  rw [twistPolyEndo_apply, map_one]
  ring
/-- **Non-Scalarity of the Iwasawa Twist Operator**: over any nontrivial commutative ring `R`,
`twistPolyEndo R a` acts non-scalarly relative to every scalar `c : R`. -/
theorem exists_twistPolyEndo_ne_smul {R : Type*} [CommRing R] [Nontrivial R] (a c : R) :
    ∃ f : R[X], twistPolyEndo R a f ≠ c • f := by
  refine ⟨1, fun h1 ↦ ?_⟩
  rw [twistPolyEndo_apply, mul_one, smul_eq_C_mul, mul_one] at h1
  have hcoeff := congr_arg (fun p : R[X] ↦ p.coeff 1) h1
  rw [coeff_add, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, add_zero,
    coeff_C_of_ne_zero one_ne_zero] at hcoeff
  exact one_ne_zero hcoeff
/-- **Weierstrass Shift Ideal Stability**: multiplication by `X + C a` preserves `(f)`. -/
theorem mem_comap_lsmul_X_add_C {K : Type*} [Field K] (f : K[X]) (a : K) :
    Ideal.span {f} ≤ Submodule.comap (LinearMap.lsmul K[X] K[X] (X + C a)) (Ideal.span {f}) := by
  intro p hp
  rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul]
  rw [Ideal.mem_span_singleton] at hp ⊢
  rcases hp with ⟨q, rfl⟩
  exact ⟨(X + C a) * q, by ring⟩
/-- **Weierstrass Quotient Shift Operator**: the `K`-linear endomorphism induced by multiplication
by `X + C a` on the finite-dimensional Weierstrass quotient `K[X] ⧸ Ideal.span {f}`. -/
noncomputable def weierstrassShiftMap {K : Type*} [Field K] (f : K[X]) (a : K) :
    (K[X] ⧸ Ideal.span {f}) →ₗ[K] (K[X] ⧸ Ideal.span {f}) :=
  (Submodule.mapQ (Ideal.span {f}) (Ideal.span {f}) (LinearMap.lsmul K[X] K[X] (X + C a))
    (mem_comap_lsmul_X_add_C f a)).restrictScalars K
/-- **Weierstrass Quotient Shift Action**: action of `weierstrassShiftMap f a` on `mk x`. -/
@[scoped simp]
theorem weierstrassShiftMap_mk {K : Type*} [Field K] (f : K[X]) (a : K) (x : K[X]) :
    weierstrassShiftMap f a (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((X + C a) * x) := by
  rw [weierstrassShiftMap, LinearMap.restrictScalars_apply, Submodule.mapQ_apply,
    LinearMap.lsmul_apply, smul_eq_mul]
/-- **Weierstrass Quotient Shift Action**: `weierstrassShiftMap f 1 [x] - [x] = [X * x]`. -/
theorem weierstrassShiftMap_one_sub_id_mk {K : Type*} [Field K] (f x : K[X]) :
    weierstrassShiftMap f 1 (Submodule.Quotient.mk x) - Submodule.Quotient.mk x =
      Submodule.Quotient.mk (X * x) := by
  rw [weierstrassShiftMap_mk, ← Submodule.Quotient.mk_sub, map_one]
  congr 1
  ring
/-- **Non-Scalarity of the Weierstrass Quotient Shift Operator**: if `(1 : WithBot ℕ) < f.degree`,
then `weierstrassShiftMap f a` acts non-scalarly on `K[X] ⧸ Ideal.span {f}` for every `c : K`. -/
theorem exists_weierstrassShiftMap_ne_smul {K : Type*} [Field K] {f : K[X]}
    (hdeg : (1 : WithBot ℕ) < f.degree) (a c : K) :
    ∃ z : K[X] ⧸ Ideal.span {f}, weierstrassShiftMap f a z ≠ c • z := by
  refine ⟨Submodule.Quotient.mk 1, fun h1 ↦ ?_⟩
  rw [weierstrassShiftMap_mk, mul_one, ← Submodule.Quotient.mk_smul, smul_eq_C_mul, mul_one,
    Submodule.Quotient.eq, Ideal.mem_span_singleton] at h1
  have hsub_eq : X + C a - C c = X + C (a - c) := by
    rw [map_sub]
    ring
  rw [hsub_eq] at h1
  have hne : (X + C (a - c) : K[X]) ≠ 0 := by
    intro hzero
    have hc1 : (X + C (a - c) : K[X]).coeff 1 = 0 := by rw [hzero, coeff_zero]
    rw [coeff_add, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, add_zero] at hc1
    exact one_ne_zero hc1
  have hle : f.degree ≤ (X + C (a - c)).degree := degree_le_of_dvd h1 hne
  rw [degree_X_add_C] at hle
  exact not_lt_of_ge hle hdeg

end HeightOneValuation

/-! ### 2. Uniformizer Inversion and Absorption of Mu-Invariants / Lattice Isogenies -/

section UniformizerInversion

/-- **Uniformizer Inversion Polynomial Map**: the coefficientwise ring homomorphism
`R[X] →+* (FractionRing R)[X]` induced by `algebraMap R (FractionRing R)`. -/
noncomputable def invertPrimeMap (R : Type*) [CommRing R] :
    R[X] →+* (FractionRing R)[X] :=
  Polynomial.mapRingHom (algebraMap R (FractionRing R))

/-- **Uniformizer Inversion Basic Properties**: `invertPrimeMap R` on `C r`. -/
@[scoped simp]
theorem invertPrimeMap_C {R : Type*} [CommRing R] (r : R) :
    invertPrimeMap R (C r) = C (algebraMap R (FractionRing R) r) := by
  simp [invertPrimeMap]

/-- **Uniformizer Inversion Basic Properties**: `invertPrimeMap R X = X`. -/
@[scoped simp]
theorem invertPrimeMap_X {R : Type*} [CommRing R] : invertPrimeMap R X = X := by
  simp [invertPrimeMap]

/-- **Uniformizer Inversion Basic Properties**: `invertPrimeMap R` is injective. -/
theorem invertPrimeMap_injective (R : Type*) [CommRing R] :
    Function.Injective (invertPrimeMap R) :=
  Polynomial.map_injective (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))

/-- **Uniformizer Inversion Basic Properties**: `invertPrimeMap R f ≠ 0 ↔ f ≠ 0`. -/
theorem invertPrimeMap_ne_zero_iff {R : Type*} [CommRing R] {f : R[X]} :
    invertPrimeMap R f ≠ 0 ↔ f ≠ 0 :=
  ⟨fun h hf ↦ h (by rw [hf, map_zero]),
    fun hf hmap ↦ hf (invertPrimeMap_injective R (by rw [hmap, map_zero]))⟩

/-- **Mu-Invariant Invertibility Absorption**: for any nonzero `ϖ : R` and `μ : ℕ`,
`invertPrimeMap R (C ϖ ^ μ)` is invertible in `(FractionRing R)[X]`. -/
theorem isUnit_invertPrimeMap_C_pow {R : Type*} [CommRing R] [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0)
    (μ : ℕ) : IsUnit (invertPrimeMap R (C ϖ ^ μ)) := by
  rw [map_pow, invertPrimeMap_C]
  exact IsUnit.pow μ (isUnit_C.mpr (IsUnit.mk0 (algebraMap R (FractionRing R) ϖ)
    (fun h0 ↦ hϖ ((injective_iff_map_eq_zero _).mp
      (IsFractionRing.injective R (FractionRing R)) ϖ h0))))

/-- **Mu-Factor Associate and Valuation Invariance**: multiplying `f : R[X]` by `C ϖ ^ μ`
(`ϖ ≠ 0`) produces an associated polynomial in `(FractionRing R)[X]` under `invertPrimeMap R`. -/
theorem associated_invertPrimeMap_C_pow_mul {R : Type*} [CommRing R] [IsDomain R] {ϖ : R}
    (hϖ : ϖ ≠ 0) (μ : ℕ) (f : R[X]) :
    Associated (invertPrimeMap R (C ϖ ^ μ * f)) (invertPrimeMap R f) := by
  rw [map_mul, mul_comm]
  exact associated_mul_unit_left (invertPrimeMap R f) (invertPrimeMap R (C ϖ ^ μ))
    (isUnit_invertPrimeMap_C_pow hϖ μ)

/-- **Mu-Factor Associate and Valuation Invariance**: for `ϖ ≠ 0`, `μ : ℕ`, and `f : R[X]`,
multiplying `f` by `C ϖ ^ μ` leaves `heightOneLength P (invertPrimeMap R _)` unchanged. -/
theorem heightOneLength_invertPrimeMap_C_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    (P : (FractionRing R)[X]) {ϖ : R} (hϖ : ϖ ≠ 0) (μ : ℕ) (f : R[X]) :
    heightOneLength P (invertPrimeMap R (C ϖ ^ μ * f)) =
      heightOneLength P (invertPrimeMap R f) :=
  heightOneLength_eq_of_associated_right P (associated_invertPrimeMap_C_pow_mul hϖ μ f)

/-- **Horizontal Prime Persistence Under Gauss's Lemma**: over an integrally closed domain `R`, a
monic `P : R[X]` is irreducible in `R[X]` iff `invertPrimeMap R P` is irreducible. -/
theorem irreducible_invertPrimeMap_iff_of_monic {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] {P : R[X]} (hPm : P.Monic) :
    Irreducible (invertPrimeMap R P) ↔ Irreducible P :=
  (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := FractionRing R) hPm).symm

/-- **Horizontal Valuation Equality for Monic Polynomials**: over an integrally closed UFD `R`,
monic irreducible `P` and monic `f` satisfy `v_{map P}(map f) = v_P(f)`. -/
theorem heightOneLength_invertPrimeMap_eq_of_monic {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsIntegrallyClosed R] {P f : R[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (hfm : f.Monic) :
    heightOneLength (invertPrimeMap R P) (invertPrimeMap R f) = heightOneLength P f := by
  have hPiK : Irreducible (invertPrimeMap R P) :=
    (irreducible_invertPrimeMap_iff_of_monic hPm).mpr hPi
  have hfK0 : invertPrimeMap R f ≠ 0 := invertPrimeMap_ne_zero_iff.mpr hfm.ne_zero
  rw [heightOneLength_eq_iff hPiK hfK0]
  have hdvd_iff (k : ℕ) : (invertPrimeMap R P) ^ k ∣ invertPrimeMap R f ↔ P ^ k ∣ f := by
    rw [← map_pow]
    exact Polynomial.Monic.dvd_iff_fraction_map_dvd_fraction_map (K := FractionRing R) hfm
      (hPm.pow k)
  rw [hdvd_iff, hdvd_iff]
  exact (heightOneLength_eq_iff hPi hfm.ne_zero (heightOneLength P f)).mp rfl

/-- **Prime-Power Isogeny Record**: algebraic data `(uniformizer, sourceExp, targetExp,
sourceCharPoly, targetCharPoly)` representing an `R[X]`-lattice comparison (`T'_f ↪ T_f` in Kato
Section 16.4) with kernel and cokernel controlled by powers of a nonzero uniformizer `ϖ`. -/
structure PrimePowerIsogeny (R : Type*) [CommRing R] where
  /-- Nonzero uniformizer or prime element `ϖ ∈ R` being inverted. -/
  uniformizer : R
  /-- Exponent of `C ϖ` balancing the target characteristic polynomial. -/
  sourceExp : ℕ
  /-- Exponent of `C ϖ` balancing the source characteristic polynomial. -/
  targetExp : ℕ
  /-- Integral characteristic polynomial on the source lattice `T'_f`. -/
  sourceCharPoly : R[X]
  /-- Integral characteristic polynomial on the target lattice `T_f`. -/
  targetCharPoly : R[X]

/-- **Prime-Power Isogenic Predicate**: `Φ : PrimePowerIsogeny R` has `Φ.uniformizer ≠ 0`, nonzero
characteristic polynomials, and `C ϖ ^ targetExp * sourceCharPoly` associated to
`C ϖ ^ sourceExp * targetCharPoly` in `R[X]`. -/
def IsPrimePowerIsogenic {R : Type*} [CommRing R] (Φ : PrimePowerIsogeny R) : Prop :=
  Φ.uniformizer ≠ 0 ∧ Φ.sourceCharPoly ≠ 0 ∧ Φ.targetCharPoly ≠ 0 ∧
    Associated (C Φ.uniformizer ^ Φ.targetExp * Φ.sourceCharPoly)
      (C Φ.uniformizer ^ Φ.sourceExp * Φ.targetCharPoly)

/-- **Prime-Power Isogeny Characteristic-Ideal Invariance**: if `IsPrimePowerIsogenic Φ` holds over
a domain `R`, `sourceCharPoly` and `targetCharPoly` become associated under `invertPrimeMap R`. -/
theorem associated_invertPrimeMap_of_isogenic {R : Type*} [CommRing R] [IsDomain R]
    {Φ : PrimePowerIsogeny R} (hΦ : IsPrimePowerIsogenic Φ) :
    Associated (invertPrimeMap R Φ.sourceCharPoly) (invertPrimeMap R Φ.targetCharPoly) := by
  rcases hΦ with ⟨hϖ, _, _, hassoc⟩
  exact (associated_invertPrimeMap_C_pow_mul hϖ Φ.targetExp Φ.sourceCharPoly).symm.trans
    ((hassoc.map (invertPrimeMap R).toMonoidHom).trans
      (associated_invertPrimeMap_C_pow_mul hϖ Φ.sourceExp Φ.targetCharPoly))

/-- **Prime-Power Isogeny Characteristic-Ideal Invariance**: if `IsPrimePowerIsogenic Φ` holds,
`sourceCharPoly` and `targetCharPoly` generate equal `charPolyIdeal` in `(FractionRing R)[X]`. -/
theorem charPolyIdeal_invertPrimeMap_of_isogenic {R : Type*} [CommRing R] [IsDomain R]
    {Φ : PrimePowerIsogeny R} (hΦ : IsPrimePowerIsogenic Φ) :
    charPolyIdeal (invertPrimeMap R Φ.sourceCharPoly) =
      charPolyIdeal (invertPrimeMap R Φ.targetCharPoly) :=
  charPolyIdeal_eq_of_associated (associated_invertPrimeMap_of_isogenic hΦ)

/-- **Prime-Power Isogeny Height-One Length Invariance**: if `IsPrimePowerIsogenic Φ` holds over an
integral domain `R`, `heightOneLength` at every `P : (FractionRing R)[X]` is invariant across the
`ϖ`-isogeny (`Kato Theorem 13.4 / Section 16.4`). -/
theorem heightOneLength_invariant_of_primePowerIsogeny {R : Type*} [CommRing R] [IsDomain R]
    {Φ : PrimePowerIsogeny R} (hΦ : IsPrimePowerIsogenic Φ) (P : (FractionRing R)[X]) :
    heightOneLength P (invertPrimeMap R Φ.sourceCharPoly) =
      heightOneLength P (invertPrimeMap R Φ.targetCharPoly) :=
  heightOneLength_eq_of_associated_right P (associated_invertPrimeMap_of_isogenic hΦ)

/-- **Horizontal Height-One Length Invariance Before Inverting Uniformizer**: over a UFD `R`, if
`IsPrimePowerIsogenic Φ` holds and `P : R[X]` is irreducible with `¬ P ∣ C Φ.uniformizer`, then
`heightOneLength P Φ.sourceCharPoly = heightOneLength P Φ.targetCharPoly` already in `R[X]`. -/
theorem heightOneLength_horizontal_of_isogenic {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {Φ : PrimePowerIsogeny R} (hΦ : IsPrimePowerIsogenic Φ)
    {P : R[X]} (hP : Irreducible P) (hnot : ¬P ∣ C Φ.uniformizer) :
    heightOneLength P Φ.sourceCharPoly = heightOneLength P Φ.targetCharPoly := by
  rcases hΦ with ⟨hϖ, hsrc, htgt, hassoc⟩
  have hC0 : (C Φ.uniformizer : R[X]) ≠ 0 := C_ne_zero.mpr hϖ
  have hClen : heightOneLength P (C Φ.uniformizer) = 0 :=
    (heightOneLength_eq_zero_iff hP hC0).mpr hnot
  have hpow (k : ℕ) : heightOneLength P (C Φ.uniformizer ^ k) = 0 := by
    rw [heightOneLength_pow hP hC0 k, hClen, mul_zero]
  have heq := heightOneLength_eq_of_associated_right P hassoc
  rw [heightOneLength_mul hP (pow_ne_zero Φ.targetExp hC0) hsrc,
    heightOneLength_mul hP (pow_ne_zero Φ.sourceExp hC0) htgt,
    hpow Φ.targetExp, hpow Φ.sourceExp, zero_add, zero_add] at heq
  exact heq

/-- **Divisibility Transfer Across Lattice Isogenies**: if `Φ₂` and `Φ₁` satisfy
`IsPrimePowerIsogenic`, divisibility in `(FractionRing R)[X]` holds on source iff on target. -/
theorem dvd_invertPrimeMap_iff_of_primePowerIsogeny {R : Type*} [CommRing R] [IsDomain R]
    {Φ₂ Φ₁ : PrimePowerIsogeny R} (hΦ₂ : IsPrimePowerIsogenic Φ₂)
    (hΦ₁ : IsPrimePowerIsogenic Φ₁) :
    invertPrimeMap R Φ₂.sourceCharPoly ∣ invertPrimeMap R Φ₁.sourceCharPoly ↔
      invertPrimeMap R Φ₂.targetCharPoly ∣ invertPrimeMap R Φ₁.targetCharPoly :=
  ((associated_invertPrimeMap_of_isogenic hΦ₂).dvd_iff_dvd_left).trans
    (associated_invertPrimeMap_of_isogenic hΦ₁).dvd_iff_dvd_right

/-- **Module-Level Prime-Power Isogeny Bijectivity**: localizing `φ` away from `C ϖ` is bijective
when `(C ϖ) ^ k` annihilates the kernel and cokernel of `φ`. -/
theorem localizedModule_map_bijective_of_pow_kill {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R[X] M] [AddCommGroup N] [Module R[X] N]
    (ϖ : R) (k : ℕ) (φ : M →ₗ[R[X]] N)
    (hker : ∀ x : M, φ x = 0 → (C ϖ : R[X]) ^ k • x = 0)
    (hcoker : ∀ y : N, ∃ x : M, (C ϖ : R[X]) ^ k • y = φ x) :
    Function.Bijective (LocalizedModule.map (Submonoid.powers (C ϖ : R[X])) φ) :=
  ⟨by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    induction z using LocalizedModule.induction_on with
    | h m s =>
      rw [LinearMap.mem_ker, LocalizedModule.map_mk, ← LocalizedModule.zero_mk 1,
        LocalizedModule.mk_eq] at hz
      rcases hz with ⟨u, hu⟩
      simp only [one_smul, smul_zero] at hu
      have hkill : (C ϖ : R[X]) ^ k • ((u : R[X]) • m) = 0 :=
        hker ((u : R[X]) • m) (by rw [map_smul, ← Submonoid.smul_def, hu])
      let w : Submonoid.powers (C ϖ : R[X]) := ⟨(C ϖ) ^ k, k, rfl⟩
      rw [Submodule.mem_bot, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      refine ⟨w * u, ?_⟩
      simp only [one_smul, smul_zero]
      rw [mul_smul, Submonoid.smul_def, Submonoid.smul_def]
      exact hkill,
  by
    intro z
    induction z using LocalizedModule.induction_on with
    | h y s =>
      obtain ⟨x, hx⟩ := hcoker y
      let w : Submonoid.powers (C ϖ : R[X]) := ⟨(C ϖ) ^ k, k, rfl⟩
      refine ⟨LocalizedModule.mk x (w * s), ?_⟩
      rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, ← hx]
      rw [mul_comm (w : R[X]) (s : R[X]), mul_smul]⟩
/-- **Module-Level Prime-Power Isogeny Localization Equivalence**: if `φ : M →ₗ[R[X]] N` has kernel
and cokernel annihilated by `(C ϖ : R[X]) ^ k`, localizing away from `C ϖ` induces a linear
equivalence `LocalizedModule (Submonoid.powers (C ϖ)) M ≃ₗ[...] LocalizedModule ... N`. -/
noncomputable def localizedIsogenyEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R[X] M] [AddCommGroup N] [Module R[X] N]
    (ϖ : R) (k : ℕ) (φ : M →ₗ[R[X]] N)
    (hker : ∀ x : M, φ x = 0 → (C ϖ : R[X]) ^ k • x = 0)
    (hcoker : ∀ y : N, ∃ x : M, (C ϖ : R[X]) ^ k • y = φ x) :
    LocalizedModule (Submonoid.powers (C ϖ : R[X])) M ≃ₗ[
      Localization (Submonoid.powers (C ϖ : R[X]))]
      LocalizedModule (Submonoid.powers (C ϖ : R[X])) N :=
  LinearEquiv.ofBijective (LocalizedModule.map (Submonoid.powers (C ϖ : R[X])) φ)
    (localizedModule_map_bijective_of_pow_kill ϖ k φ hker hcoker)
/-- **Module-Level Prime-Power Isogeny Properties**: action of `localizedIsogenyEquiv` on `mk`. -/
@[scoped simp]
theorem localizedIsogenyEquiv_mk {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]
    [AddCommGroup N] [Module R[X] N] (ϖ : R) (k : ℕ) (φ : M →ₗ[R[X]] N)
    (hker : ∀ x : M, φ x = 0 → (C ϖ : R[X]) ^ k • x = 0)
    (hcoker : ∀ y : N, ∃ x : M, (C ϖ : R[X]) ^ k • y = φ x)
    (m : M) (s : Submonoid.powers (C ϖ : R[X])) :
    localizedIsogenyEquiv ϖ k φ hker hcoker (LocalizedModule.mk m s) =
      LocalizedModule.mk (φ m) s := by
  change LocalizedModule.map (Submonoid.powers (C ϖ : R[X])) φ (LocalizedModule.mk m s) =
    LocalizedModule.mk (φ m) s
  exact LocalizedModule.map_mk (Submonoid.powers (C ϖ : R[X])) φ m s
/-- **Module-Level Prime-Power Isogeny Properties**: `localizedIsogenyEquiv` is bijective. -/
theorem localizedIsogenyEquiv_bijective {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R[X] M] [AddCommGroup N] [Module R[X] N] (ϖ : R) (k : ℕ) (φ : M →ₗ[R[X]] N)
    (hker : ∀ x : M, φ x = 0 → (C ϖ : R[X]) ^ k • x = 0)
    (hcoker : ∀ y : N, ∃ x : M, (C ϖ : R[X]) ^ k • y = φ x) :
    Function.Bijective (localizedIsogenyEquiv ϖ k φ hker hcoker) :=
  (localizedIsogenyEquiv ϖ k φ hker hcoker).bijective

end UniformizerInversion

/-! ### 3. Euler-System Divisibility Assembly and Specialization Descent at Zero -/

section EulerSystemAssembly

/-- **Bad-Prime Defect Product**: for a finite exceptional set `S_bad : Finset K[X]` and `F : K[X]`,
the product `∏ P ∈ S_bad, P ^ heightOneLength P F` clearing excess valuations on `S_bad`. -/
noncomputable def badPrimeDefectProd {K : Type*} [Field K] (S_bad : Finset K[X]) (F : K[X]) :
    K[X] :=
  ∏ P ∈ S_bad, P ^ heightOneLength P F

/-- **Bad-Prime Defect Product Properties**: when `S_bad = ∅`, `badPrimeDefectProd ∅ F = 1`. -/
@[scoped simp]
theorem badPrimeDefectProd_empty {K : Type*} [Field K] (F : K[X]) : badPrimeDefectProd ∅ F = 1 := by
  simp [badPrimeDefectProd]

/-- **Bad-Prime Defect Product Properties**: if `0 ∉ S_bad`, `badPrimeDefectProd S_bad F ≠ 0`. -/
theorem badPrimeDefectProd_ne_zero {K : Type*} [Field K] {S_bad : Finset K[X]}
    (hS0 : ∀ P ∈ S_bad, P ≠ 0) (F : K[X]) : badPrimeDefectProd S_bad F ≠ 0 := by
  rw [badPrimeDefectProd, Finset.prod_ne_zero_iff]
  exact fun P hP ↦ pow_ne_zero (heightOneLength P F) (hS0 P hP)

/-- **Euler-System Divisibility With Finite Bad-Prime Defect**: if `heightOneLength P F ≤
heightOneLength P G` holds at all monic irreducible primes `P ∉ S_bad` (with `0 ∉ S_bad`), then
`F ∣ badPrimeDefectProd S_bad F * G` in `K[X]`. -/
theorem dvd_badPrimeDefectProd_mul_of_compl_le {K : Type*} [Field K] {S_bad : Finset K[X]}
    {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0) (hS0 : ∀ P ∈ S_bad, P ≠ 0)
    (hcompl : ∀ P : K[X], P.Monic → Irreducible P → P ∉ S_bad →
      heightOneLength P F ≤ heightOneLength P G) :
    F ∣ badPrimeDefectProd S_bad F * G := by
  classical
  have hprod0 : badPrimeDefectProd S_bad F * G ≠ 0 :=
    mul_ne_zero (badPrimeDefectProd_ne_zero hS0 F) hG
  rw [dvd_iff_forall_monic_length_le hF hprod0]
  intro P hPm hPi
  by_cases hmem : P ∈ S_bad
  · rw [← pow_dvd_iff_le_heightOneLength hPi hprod0]
    exact dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem (fun Q ↦ Q ^ heightOneLength Q F) hmem) G
  · exact (hcompl P hPm hPi hmem).trans
      (heightOneLength_mono_of_dvd hPi hprod0 (dvd_mul_left G _))

/-- **Euler-System Divisibility After Localizing Away From Bad Primes**: under the hypotheses of
`dvd_badPrimeDefectProd_mul_of_compl_le`, the image of `F` divides the image of `G` in
`Localization.Away (∏ P ∈ S_bad, P)`. -/
theorem algebraMap_dvd_localization_away_badPrimes {K : Type*} [Field K] {S_bad : Finset K[X]}
    {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0) (hS0 : ∀ P ∈ S_bad, P ≠ 0)
    (hcompl : ∀ P : K[X], P.Monic → Irreducible P → P ∉ S_bad →
      heightOneLength P F ≤ heightOneLength P G) :
    algebraMap K[X] (Localization.Away (∏ P ∈ S_bad, P)) F ∣
      algebraMap K[X] (Localization.Away (∏ P ∈ S_bad, P)) G := by
  have hdvd : F ∣ badPrimeDefectProd S_bad F * G :=
    dvd_badPrimeDefectProd_mul_of_compl_le hF hG hS0 hcompl
  let N : ℕ := S_bad.sup (fun Q ↦ heightOneLength Q F)
  have hdefect_dvd : badPrimeDefectProd S_bad F ∣ (∏ P ∈ S_bad, P) ^ N := by
    rw [badPrimeDefectProd, ← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _
      (fun P hP ↦ pow_dvd_pow P (Finset.le_sup (f := fun Q ↦ heightOneLength Q F) hP))
  have hunit : IsUnit (algebraMap K[X] (Localization.Away (∏ P ∈ S_bad, P))
      (badPrimeDefectProd S_bad F)) :=
    (IsLocalization.Away.algebraMap_isUnit_iff (∏ P ∈ S_bad, P)).mpr ⟨N, hdefect_dvd⟩
  exact (hunit.dvd_mul_left).mp (by
    rw [← map_mul]
    exact map_dvd _ hdvd)

/-- **Euler-System Global Divisibility From Patched Bad Primes**: if `heightOneLength P F ≤
heightOneLength P G` holds both outside `S_bad` and on every monic irreducible `P ∈ S_bad`, then
`F ∣ G` holds globally in `K[X]`. -/
theorem dvd_of_heightOneLength_le_compl_and_bad {K : Type*} [Field K] (S_bad : Finset K[X])
    {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0)
    (hcompl : ∀ P : K[X], P.Monic → Irreducible P → P ∉ S_bad →
      heightOneLength P F ≤ heightOneLength P G)
    (hbad : ∀ P ∈ S_bad, P.Monic → Irreducible P →
      heightOneLength P F ≤ heightOneLength P G) :
    F ∣ G := by
  classical
  rw [dvd_iff_forall_monic_length_le hF hG]
  intro P hPm hPi
  by_cases hmem : P ∈ S_bad
  · exact hbad P hmem hPm hPi
  · exact hcompl P hPm hPi hmem

/-- **Euler-System Characteristic Bound Configuration**: polynomial data `(selmerCharPoly,
zetaIndexPoly, badPrimes)` over `K[X]` representing rationalized characteristic polynomials of
`H^2_Iw` and `H^1_Iw / Λ z_γ` together with the finite exceptional set `S_bad`. -/
structure EulerCharBound (K : Type*) [Field K] where
  /-- Rationalized characteristic polynomial of the dual Selmer / `H^2_Iw` module. -/
  selmerCharPoly : K[X]
  /-- Rationalized characteristic polynomial of the Euler-system quotient `H^1_Iw / Λ z_γ`. -/
  zetaIndexPoly : K[X]
  /-- Finite set of exceptional height-one polynomials excluded by Kolyvagin's local step. -/
  badPrimes : Finset K[X]

/-- **Local Euler-System Control Outside Bad Primes**: `B : EulerCharBound K` has nonzero
characteristic polynomials with `heightOneLength P B.selmerCharPoly ≤
heightOneLength P B.zetaIndexPoly` for every monic irreducible `P ∉ B.badPrimes`. -/
def IsLocallyControlledOutsideBad {K : Type*} [Field K] (B : EulerCharBound K) : Prop :=
  B.selmerCharPoly ≠ 0 ∧ B.zetaIndexPoly ≠ 0 ∧
    ∀ P : K[X], P.Monic → Irreducible P → P ∉ B.badPrimes →
      heightOneLength P B.selmerCharPoly ≤ heightOneLength P B.zetaIndexPoly

/-- **Global Euler-System One-Sided Control**: `B : EulerCharBound K` has nonzero characteristic
polynomials satisfying `B.selmerCharPoly ∣ B.zetaIndexPoly` in `K[X]`. -/
def IsGloballyControlled {K : Type*} [Field K] (B : EulerCharBound K) : Prop :=
  B.selmerCharPoly ≠ 0 ∧ B.zetaIndexPoly ≠ 0 ∧ B.selmerCharPoly ∣ B.zetaIndexPoly

/-- **Assembly of Global Control From Local Control**: every globally controlled `EulerCharBound`
satisfies `IsLocallyControlledOutsideBad`. -/
theorem isLocallyControlled_of_globallyControlled {K : Type*} [Field K]
    {B : EulerCharBound K} (hB : IsGloballyControlled B) :
    IsLocallyControlledOutsideBad B :=
  ⟨hB.1, hB.2.1, fun _ _ hPi _ ↦ heightOneLength_mono_of_dvd hPi hB.2.1 hB.2.2⟩

/-- **Assembly of Global Control From Local Control**: `IsLocallyControlledOutsideBad B` plus
height-one bounds on `B.badPrimes` implies `IsGloballyControlled B`. -/
theorem isGloballyControlled_of_outsideBad_and_bad {K : Type*} [Field K] {B : EulerCharBound K}
    (hloc : IsLocallyControlledOutsideBad B)
    (hbad : ∀ P ∈ B.badPrimes, P.Monic → Irreducible P →
      heightOneLength P B.selmerCharPoly ≤ heightOneLength P B.zetaIndexPoly) :
    IsGloballyControlled B :=
  ⟨hloc.1, hloc.2.1,
    dvd_of_heightOneLength_le_compl_and_bad B.badPrimes hloc.1 hloc.2.1 hloc.2.2 hbad⟩

/-- **Global Control Characteristic-Ideal Containment**: `IsGloballyControlled B` implies
`charPolyIdeal B.zetaIndexPoly ≤ charPolyIdeal B.selmerCharPoly`. -/
theorem charPolyIdeal_le_of_isGloballyControlled {K : Type*} [Field K] {B : EulerCharBound K}
    (hB : IsGloballyControlled B) :
    charPolyIdeal B.zetaIndexPoly ≤ charPolyIdeal B.selmerCharPoly :=
  (charPolyIdeal_dvd_iff_superset B.selmerCharPoly B.zetaIndexPoly).mp hB.2.2

/-- **Augmentation Evaluation Homomorphism**: the ring homomorphism `R[X] →+* R` evaluating at the
augmentation point `X = 0` (`γ ↦ 1`). -/
noncomputable def augmentationEval {R : Type*} [CommRing R] : R[X] →+* R :=
  Polynomial.evalRingHom 0

/-- **Augmentation Evaluation Kernel and Vanishing**: `augmentationEval f = f.eval 0`. -/
@[scoped simp]
theorem augmentationEval_apply {R : Type*} [CommRing R] (f : R[X]) :
    augmentationEval f = f.eval 0 :=
  rfl

/-- **Augmentation Evaluation Kernel and Vanishing**: `augmentationEval f = 0` iff `X ∣ f`. -/
theorem augmentationEval_eq_zero_iff_X_dvd {R : Type*} [CommRing R] (f : R[X]) :
    augmentationEval f = 0 ↔ X ∣ f := by
  rw [augmentationEval_apply, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.X_dvd_iff]

/-- **Augmentation Evaluation Kernel and Vanishing**: `RingHom.ker augmentationEval` equals
`Ideal.span {X}`. -/
theorem ker_augmentationEval_eq_span_X (R : Type*) [CommRing R] :
    RingHom.ker (augmentationEval (R := R)) = Ideal.span {X} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, augmentationEval_eq_zero_iff_X_dvd]

/-- **Augmentation Evaluation Compatibility With Uniformizer Inversion**: `augmentationEval`
commutes with `invertPrimeMap R` via `algebraMap R (FractionRing R)`. -/
theorem augmentationEval_invertPrimeMap {R : Type*} [CommRing R] (f : R[X]) :
    augmentationEval (invertPrimeMap R f) =
      algebraMap R (FractionRing R) (augmentationEval f) := by
  rw [augmentationEval_apply, augmentationEval_apply, ← Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.coeff_map (algebraMap R (FractionRing R)) 0

private theorem irreducible_X_field (K : Type*) [Field K] : Irreducible (X : K[X]) :=
  irreducible_of_degree_eq_one Polynomial.degree_X

/-- **Augmentation Valuation Vanishing Criterion**: over a field `K`, for nonzero `f : K[X]`,
`heightOneLength X f = 0` iff `augmentationEval f ≠ 0`. -/
theorem heightOneLength_X_eq_zero_iff_eval_ne_zero {K : Type*} [Field K] {f : K[X]}
    (hf : f ≠ 0) : heightOneLength X f = 0 ↔ augmentationEval f ≠ 0 := by
  rw [heightOneLength_eq_zero_iff (irreducible_X_field K) hf, not_iff_not,
    augmentationEval_eq_zero_iff_X_dvd]

/-- **Augmentation Specialization Non-Vanishing Descent**: if `F ∣ G` in `K[X]` and
`augmentationEval G ≠ 0` (`L_p(0) ≠ 0`), then `augmentationEval F ≠ 0`, `¬ X ∣ F`, and
`heightOneLength X F = 0` (`Kato Theorem 14.2 / Theorem 13.4`). -/
theorem augmentation_nonvanishing_descent {K : Type*} [Field K] {F G : K[X]}
    (hdvd : F ∣ G) (hG0 : augmentationEval G ≠ 0) :
    augmentationEval F ≠ 0 ∧ ¬X ∣ F ∧ heightOneLength X F = 0 := by
  have hF0 : augmentationEval F ≠ 0 := fun hzero ↦
    hG0 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hzero)
  have hnotX : ¬X ∣ F := fun hXdvd ↦ hF0 ((augmentationEval_eq_zero_iff_X_dvd F).mpr hXdvd)
  have hF_ne : F ≠ 0 := fun hFz ↦ hF0 (by rw [hFz, map_zero])
  exact ⟨hF0, hnotX, (heightOneLength_eq_zero_iff (irreducible_X_field K) hF_ne).mpr hnotX⟩

private theorem isCoprime_X_of_augmentationEval_ne_zero {K : Type*} [Field K] {F : K[X]}
    (hF0 : augmentationEval F ≠ 0) : IsCoprime (X : K[X]) F :=
  (EuclideanDomain.dvd_or_coprime X F (irreducible_X_field K)).resolve_left
    (fun hXdvd ↦ hF0 ((augmentationEval_eq_zero_iff_X_dvd F).mpr hXdvd))

/-- **Invertibility and Acyclicity Under Non-Zero Specialization**: if `augmentationEval F ≠ 0`,
the coset of `X` in `K[X] ⧸ Ideal.span {F}` is invertible. -/
theorem isUnit_quotient_X_of_eval_ne_zero {K : Type*} [Field K] {F : K[X]}
    (hF0 : augmentationEval F ≠ 0) : IsUnit (Ideal.Quotient.mk (Ideal.span {F}) X) := by
  rcases isCoprime_X_of_augmentationEval_ne_zero hF0 with ⟨a, b, hab⟩
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (Ideal.span {F}) a) ?_
  rw [← map_mul, mul_comm X a]
  have hmkF : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)
  have hmap := congr_arg (Ideal.Quotient.mk (Ideal.span {F})) hab
  rwa [map_add, map_mul (Ideal.Quotient.mk (Ideal.span {F})) b F, hmkF, mul_zero, add_zero,
    map_one] at hmap

/-- **Invertibility and Acyclicity of `X` Under Non-Zero Specialization**: if
`augmentationEval F ≠ 0`, multiplication by `X` on `K[X] ⧸ Ideal.span {F}` has trivial kernel. -/
theorem ker_X_smul_quotient_eq_bot {K : Type*} [Field K] {F : K[X]}
    (hF0 : augmentationEval F ≠ 0) :
    LinearMap.ker (LinearMap.lsmul K[X] (K[X] ⧸ Ideal.span {F}) X) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hz
  change Ideal.Quotient.mk (Ideal.span {F}) X * Ideal.Quotient.mk (Ideal.span {F}) p = 0 at hz
  exact ((isUnit_quotient_X_of_eval_ne_zero hF0).mul_right_eq_zero).mp hz

/-- **Invertibility and Acyclicity of `X` Under Non-Zero Specialization**: if
`augmentationEval F ≠ 0`, multiplication by `X` on `K[X] ⧸ Ideal.span {F}` is surjective. -/
theorem range_X_smul_quotient_eq_top {K : Type*} [Field K] {F : K[X]}
    (hF0 : augmentationEval F ≠ 0) :
    LinearMap.range (LinearMap.lsmul K[X] (K[X] ⧸ Ideal.span {F}) X) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨u, hu⟩ := isUnit_quotient_X_of_eval_ne_zero hF0
  refine ⟨↑u⁻¹ * z, ?_⟩
  rw [LinearMap.lsmul_apply]
  change Ideal.Quotient.mk (Ideal.span {F}) X * (↑u⁻¹ * z) = z
  rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- **Augmentation Prime Ideal**: the height-one augmentation ideal `Ideal.span {X}` of `K[X]`. -/
noncomputable def augmentationPrime (K : Type*) [Field K] : Ideal K[X] :=
  Ideal.span {X}

/-- **Primality of the Augmentation Ideal**: `augmentationPrime K` is a prime ideal of `K[X]`. -/
scoped instance instIsPrimeAugmentationPrime (K : Type*) [Field K] :
    (augmentationPrime K).IsPrime := by
  rw [augmentationPrime, Ideal.span_singleton_prime X_ne_zero]
  exact prime_of_degree_eq_one Polynomial.degree_X

/-- **Triviality of Augmentation-Localized Torsion Module**: if `augmentationEval F ≠ 0`, the
localization of `K[X] ⧸ Ideal.span {F}` at `augmentationPrime K` is a `Subsingleton`. -/
theorem subsingleton_localizedAtAugmentation {K : Type*} [Field K] {F : K[X]}
    (hF0 : augmentationEval F ≠ 0) :
    Subsingleton (LocalizedModule (augmentationPrime K).primeCompl
      (K[X] ⧸ Ideal.span {F})) := by
  have hF_not_mem : F ∉ augmentationPrime K := by
    rw [augmentationPrime, Ideal.mem_span_singleton, ← augmentationEval_eq_zero_iff_X_dvd]
    exact hF0
  let u : (augmentationPrime K).primeCompl := ⟨F, hF_not_mem⟩
  have hkill (z : K[X] ⧸ Ideal.span {F}) : u • z = 0 := by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨p, rfl⟩
  refine ⟨fun a b ↦ ?_⟩
  induction a, b using LocalizedModule.induction_on₂ with
  | h q₁ q₂ s₁ s₂ =>
    rw [LocalizedModule.mk_eq]
    refine ⟨u, ?_⟩
    rw [hkill, hkill]

/-- **Euler-System Specialization Vanishing Theorem**: if `IsGloballyControlled B` and
`augmentationEval B.zetaIndexPoly ≠ 0` (`L_p(0) ≠ 0`), the localization of
`K[X] ⧸ Ideal.span {B.selmerCharPoly}` at `augmentationPrime K` vanishes. -/
theorem subsingleton_atAugmentation_of_eulerBound {K : Type*} [Field K]
    {B : EulerCharBound K} (hB : IsGloballyControlled B)
    (hzeta : augmentationEval B.zetaIndexPoly ≠ 0) :
    Subsingleton (LocalizedModule (augmentationPrime K).primeCompl
      (K[X] ⧸ Ideal.span {B.selmerCharPoly})) :=
  subsingleton_localizedAtAugmentation (augmentation_nonvanishing_descent hB.2.2 hzeta).1

/-- **End-to-End Kato Isogeny Divisibility and Augmentation Descent**: over an integral domain `R`,
if `Φ₂, Φ₁ : PrimePowerIsogeny R` satisfy `IsPrimePowerIsogenic`, height-one inequalities hold on
source lattices in `(FractionRing R)[X]`, and `augmentationEval Φ₁.targetCharPoly ≠ 0` in `R`, then
on target lattices `invertPrimeMap R Φ₂.targetCharPoly` divides the target index polynomial,
evaluates non-vanishingly at `X = 0`, and has zero `X`-adic height-one valuation. -/
theorem kato_isogeny_divisibility_and_augmentation {R : Type*} [CommRing R] [IsDomain R]
    {Φ₂ Φ₁ : PrimePowerIsogeny R} (hΦ₂ : IsPrimePowerIsogenic Φ₂)
    (hΦ₁ : IsPrimePowerIsogenic Φ₁)
    (hloc : ∀ P : (FractionRing R)[X], P.Monic → Irreducible P →
      heightOneLength P (invertPrimeMap R Φ₂.sourceCharPoly) ≤
        heightOneLength P (invertPrimeMap R Φ₁.sourceCharPoly))
    (hL0 : augmentationEval Φ₁.targetCharPoly ≠ 0) :
    invertPrimeMap R Φ₂.targetCharPoly ∣ invertPrimeMap R Φ₁.targetCharPoly ∧
      augmentationEval (invertPrimeMap R Φ₂.targetCharPoly) ≠ 0 ∧
      heightOneLength X (invertPrimeMap R Φ₂.targetCharPoly) = 0 := by
  have hdvd_src : invertPrimeMap R Φ₂.sourceCharPoly ∣ invertPrimeMap R Φ₁.sourceCharPoly :=
    (dvd_iff_forall_monic_length_le (invertPrimeMap_ne_zero_iff.mpr hΦ₂.2.1)
      (invertPrimeMap_ne_zero_iff.mpr hΦ₁.2.1)).mpr hloc
  have hdvd_tgt : invertPrimeMap R Φ₂.targetCharPoly ∣ invertPrimeMap R Φ₁.targetCharPoly :=
    (dvd_invertPrimeMap_iff_of_primePowerIsogeny hΦ₂ hΦ₁).mp hdvd_src
  have hL0_frac : augmentationEval (invertPrimeMap R Φ₁.targetCharPoly) ≠ 0 := by
    rw [augmentationEval_invertPrimeMap]
    exact fun h0 ↦ hL0 ((injective_iff_map_eq_zero _).mp
      (IsFractionRing.injective R (FractionRing R)) _ h0)
  have hdesc := augmentation_nonvanishing_descent hdvd_tgt hL0_frac
  exact ⟨hdvd_tgt, hdesc.1, hdesc.2.2⟩

/-- **End-to-End Kato Isogeny Selmer Vanishing Corollary**: under the hypotheses of
`kato_isogeny_divisibility_and_augmentation`, the augmentation localization of
`(FractionRing R)[X] ⧸ Ideal.span {invertPrimeMap R Φ₂.targetCharPoly}` is a `Subsingleton`. -/
theorem kato_isogeny_selmer_vanishing_at_zero {R : Type*} [CommRing R] [IsDomain R]
    {Φ₂ Φ₁ : PrimePowerIsogeny R} (hΦ₂ : IsPrimePowerIsogenic Φ₂)
    (hΦ₁ : IsPrimePowerIsogenic Φ₁)
    (hloc : ∀ P : (FractionRing R)[X], P.Monic → Irreducible P →
      heightOneLength P (invertPrimeMap R Φ₂.sourceCharPoly) ≤
        heightOneLength P (invertPrimeMap R Φ₁.sourceCharPoly))
    (hL0 : augmentationEval Φ₁.targetCharPoly ≠ 0) :
    Subsingleton (LocalizedModule (augmentationPrime (FractionRing R)).primeCompl
      ((FractionRing R)[X] ⧸ Ideal.span {invertPrimeMap R Φ₂.targetCharPoly})) :=
  subsingleton_localizedAtAugmentation
    (kato_isogeny_divisibility_and_augmentation hΦ₂ hΦ₁ hloc hL0).2.1

end EulerSystemAssembly

/-! ### 6. Divided-Cramer Fitting Ideals and Augmentation Descent Synthesis -/

section PerfectComplexDescentSynthesis
/-- **Divided-Cramer Fitting Identification and Specialization Descent**: for an `(r + 1) × r`
perfect Iwasawa complex `C` over `K[X]` admitting a divided Cramer factorization `(F, u)` with
`Ideal.span (Set.range u) = ⊤`, height-one valuation bounds `v_P(F) ≤ v_P(G)` against `G ≠ 0`
with `augmentationEval G ≠ 0` imply `Fitt₀(H²(C•)) = charPolyIdeal F`, `rk_{K[X]} H¹(C•) = 1`,
`charPolyIdeal G ≤ Fitt₀(H²(C•))`, and vanishing of `(K[X] ⧸ Fitt₀(H²(C•)))_{(X)}`. -/
theorem kato_dividedCramer_fitting_and_descent {K : Type*} [Field K] {r : ℕ}
    (C : KatoPerfectIwasw.PerfectIwasawaComplex K[X] (r + 1) r) {F G : K[X]}
    {u : Fin (r + 1) → K[X]} (hf : KatoPerfectIwasw.IsDividedCramerFactorization C F u)
    (hutop : Ideal.span (Set.range u) = ⊤) (hG : G ≠ 0) (hG0 : augmentationEval G ≠ 0)
    (hloc : ∀ P : K[X], P.Monic → Irreducible P → heightOneLength P F ≤ heightOneLength P G) :
    KatoPerfectIwasw.cokerFittingIdeal C = charPolyIdeal F ∧
      Module.rank K[X] (KatoPerfectIwasw.firstCohomology C) = 1 ∧
      charPolyIdeal G ≤ KatoPerfectIwasw.cokerFittingIdeal C ∧
      Subsingleton (LocalizedModule (augmentationPrime K).primeCompl
        (K[X] ⧸ KatoPerfectIwasw.cokerFittingIdeal C)) := by
  have hF : F ≠ 0 := KatoPerfectIwasw.ne_zero_of_dividedCramer C hf
  have hfit_span : KatoPerfectIwasw.cokerFittingIdeal C = Ideal.span {F} :=
    (KatoPerfectIwasw.fittingIdeal_eq_span_gcd_of_unitDefect C hf hutop).1
  have hfit : KatoPerfectIwasw.cokerFittingIdeal C = charPolyIdeal F := hfit_span
  have hfit_ne : KatoPerfectIwasw.cokerFittingIdeal C ≠ ⊥ := by
    rw [hfit_span, Ne, Ideal.span_singleton_eq_bot]
    exact hF
  have hrk : Module.rank K[X] (KatoPerfectIwasw.firstCohomology C) = 1 :=
    (KatoPerfectIwasw.kato_prop_12_4_fittingIdeal_iff_rank_one C).mp hfit_ne
  have hdvd : F ∣ G := (dvd_iff_forall_monic_length_le hF hG).mpr hloc
  have hle : charPolyIdeal G ≤ KatoPerfectIwasw.cokerFittingIdeal C := by
    rw [hfit]
    exact (charPolyIdeal_dvd_iff_superset F G).mp hdvd
  have hsub : Subsingleton (LocalizedModule (augmentationPrime K).primeCompl
      (K[X] ⧸ KatoPerfectIwasw.cokerFittingIdeal C)) := by
    rw [hfit_span]
    exact subsingleton_localizedAtAugmentation (augmentation_nonvanishing_descent hdvd hG0).1
  exact ⟨hfit, hrk, hle, hsub⟩
end PerfectComplexDescentSynthesis

end PaperLib.NumberTheory.EulerSystems.HeightOneDivisib
