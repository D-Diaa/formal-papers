module

public import PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.FrobeniusDepletion
public import PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.SerreTateCoordinates
public import PaperLib.NumberTheory.ModularForms.SerreTateDworkExpansion.TorusThetaIdentity
public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import TauCeti.NumberTheory.Padics.Measure.MahlerDuality
public import TauCeti.NumberTheory.Padics.Measure.Moments
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.NumberTheory.Padics.Measure.Units.Basic
public import TauCeti.NumberTheory.Padics.PadicIntegers

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.NumberTheory.Padics.MahlerBasis.Basic
import TauCeti.NumberTheory.Padics.Measure.Multiples
import TauCeti.NumberTheory.Padics.Measure.Norm
import TauCeti.NumberTheory.Padics.Measure.Units.Moments
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.UnitLocus

/-!
# Mahler–Amice Measures in Serre–Tate Coordinates, `ℤ_pˣ`-Support, and Kummer Congruences

Building on `SerreTateCoordinates`, `TorusThetaIdentity`, and `FrobeniusDepletion`, this module
develops the `p`-adic measure-theoretic realization of formal Serre–Tate power series `W⟦t⟧`
(`q = 1 + t`), their torus-differential moments, `ℤ_pˣ`-support under `p`-depletion, and Kummer
congruences:

1. **Integral Mahler–Amice correspondence (`PaperLib.SerreTate.serreTateMeasureEquiv`,
   `PaperLib.SerreTate.serreTateMeasure`, `PaperLib.SerreTate.serreTateUnitMeasure`,
   `PaperLib.SerreTate.kerSerreTateUpEquivUnitsMeasure`)**:
   identifies `ℤ_[p]⟦X⟧` with `D(ℤ_[p], ℤ_[p])`, equates moments `∫ x^k dμ_F` with
   `constantCoeff ((torusTheta ℤ_[p])^[k] F)` and Stirling sums, translates `V_p`, `U_p`, and
   `pDeplete` to `phiMeasure`, `psiMeasure`, and `unitRestriction`, and establishes the exact
   equivalence `ker U_p ≃ₗ[ℤ_[p]] D(ℤ_[p]ˣ, ℤ_[p])`.
2. **Normed and Tate `W`-valued Mahler–Amice isomorphisms
(`PaperLib.SerreTate.amiceEquivOfNormLeOne`,
   `PaperLib.SerreTate.serreTateBoundedMeasureEquiv`)**:
   extends `D(ℤ_[p], W) ≃ₗ[W] W⟦X⟧` to any complete ultrametric contractive `ℤ_[p]`-algebra `W`
   with unit-bounded norm (`‖w‖ ≤ 1`), and characterizes bounded-coefficient power series over
   any Tate normed `ℤ_[p]`-algebra `W` (`D(ℤ_[p], W) ≃ₗ[W] boundedPowerSeriesSubmodule W`).
3. **`I`-adic `W`-valued Mahler integration (`PaperLib.SerreTate.adicMahlerEval`,
   `PaperLib.SerreTate.adicMahlerEvalWitt`)**:
   constructs injective `W`-linear integration `W⟦X⟧ →ₗ[W] (C(ℤ_[p], ℤ_[p]) →ₗ[ℤ_[p]] W)` for
   any `I`-adically complete `ℤ_[p]`-algebra `(W, I)` with `(p : W) ∈ I` (including
   `WittVector p k`), recovering `serreTateMeasure` over `ℤ_[p]` and satisfying exact `torusTheta`
   moment and `pDeplete` unit-support laws.
4. **Kummer congruences (`PaperLib.SerreTate.kummer_congruence_pDeplete_padicInt`,
   `PaperLib.SerreTate.kummer_congruence_pDeplete`, `PaperLib.SerreTate.kummer_congruence_of_le`,
   `PaperLib.SerreTate.kummer_congruence_pDepleteWitt`)** and **instantiated binomial/rational
   witnesses**:
   proves Kummer congruences modulo `I ^ m` (and `p ^ m`) across weights
   `k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]`, together with explicit binomial, polynomial, rational
   geometric series, and negative sharpness witnesses.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SerreTate.serreTateMeasureEquiv`, `PaperLib.SerreTate.serreTateMeasure`,
  `PaperLib.SerreTate.serreTateUnitMeasure`, `PaperLib.SerreTate.kerSerreTateUpEquivUnitsMeasure`:
  integral Mahler–Amice correspondence `ℤ_[p]⟦X⟧ ≃ₗ[ℤ_[p]] D(ℤ_[p], ℤ_[p])` and `ℤ_[p]ˣ` support.
* `PaperLib.SerreTate.boundedPowerSeriesSubmodule`,
  `PaperLib.SerreTate.serreTateBoundedMeasureEquiv`, `PaperLib.SerreTate.amiceEquivOfNormLeOne`:
  Tate and unit-normed `W`-valued Mahler–Amice isomorphisms.
* `PaperLib.SerreTate.adicMahlerEval`, `PaperLib.SerreTate.adicMahlerEvalWitt`: `I`-adic Mahler
  integration over `(W, I)` with `p ∈ I`.

## Main results

* `PaperLib.SerreTate.serreTateMeasure_moment_eq_constantCoeff`,
  `PaperLib.SerreTate.adicMahlerEval_pow_eq_constantCoeff_iterate_torusTheta`: moment identities.
* `PaperLib.SerreTate.serreTateMeasure_pDeplete_eq_zero_of_vanish_units`: `ℤ_[p]ˣ`-support.
* `PaperLib.SerreTate.kummer_congruence_pDeplete`, `PaperLib.SerreTate.kummer_congruence_of_le`:
  Kummer congruences modulo `I^m`.

## References

* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. 868, Springer, 1981, pp. 138–202.
* N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297, Ch. III–V.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer, 2004, Ch. 8.2–8.3.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, Lecture Notes in Math. 1304, Springer, 1988.
-/

public section

noncomputable section

namespace PaperLib.SerreTate

open AbstractMeasure PowerSeries

private theorem padicInt_p_mem_maxIdeal (p : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
  (PadicInt.maximalIdeal_eq_span_p (p := p)) ▸ Ideal.mem_span_singleton_self _

private theorem padicInt_maxIdeal_le_comap {p : ℕ} [Fact p.Prime] {W : Type*} [CommRing W]
    [Algebra ℤ_[p] W] {I : Ideal W} (hpI : (p : W) ∈ I) :
    IsLocalRing.maximalIdeal ℤ_[p] ≤ I.comap (algebraMap ℤ_[p] W) := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_le]
  rintro _ rfl
  exact Ideal.mem_comap.mpr (by simpa using hpI)

section IntegralAmice

variable (p : ℕ) [hp : Fact p.Prime]

/-- The integral Mahler–Amice isomorphism `ℤ_[p]⟦X⟧ ≃ₗ[ℤ_[p]] D(ℤ_[p], ℤ_[p])` associating
a formal Serre–Tate series `F` to its paired `ℤ_[p]`-valued measure on `ℤ_[p]`. -/
def serreTateMeasureEquiv : ℤ_[p]⟦X⟧ ≃ₗ[ℤ_[p]] D(ℤ_[p], ℤ_[p]) :=
  AbstractMeasure.amiceTransformEquiv.symm

variable {p}

/-- The `ℤ_[p]`-valued measure attached to a Serre–Tate series `F : ℤ_[p]⟦X⟧`. -/
def serreTateMeasure (F : ℤ_[p]⟦X⟧) : D(ℤ_[p], ℤ_[p]) :=
  serreTateMeasureEquiv p F

/-- Defining formula for `PaperLib.SerreTate.serreTateMeasure`. -/
theorem serreTateMeasure_def (F : ℤ_[p]⟦X⟧) :
    serreTateMeasure F = AbstractMeasure.amiceTransformEquiv.symm F := by
  rfl

/-- Explicit application formula for `PaperLib.SerreTate.serreTateMeasureEquiv`. -/
@[simp, grind =]
theorem serreTateMeasureEquiv_apply (F : ℤ_[p]⟦X⟧) :
    serreTateMeasureEquiv p F = serreTateMeasure F := by
  rfl

/-- Inverse application formula for `PaperLib.SerreTate.serreTateMeasureEquiv`. -/
@[simp, grind =]
theorem serreTateMeasureEquiv_symm_apply (μ : D(ℤ_[p], ℤ_[p])) :
    (serreTateMeasureEquiv p).symm μ = μ.amiceTransform := by
  rw [serreTateMeasureEquiv, LinearEquiv.symm_symm, amiceTransformEquiv_apply]

/-- Taking the Amice transform of `PaperLib.SerreTate.serreTateMeasure F` recovers `F`. -/
@[simp, grind =]
theorem amiceTransform_serreTateMeasure (F : ℤ_[p]⟦X⟧) :
    (serreTateMeasure F).amiceTransform = F := by
  rw [serreTateMeasure_def, ← amiceTransformEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Applying `PaperLib.SerreTate.serreTateMeasure` to `μ.amiceTransform` recovers `μ`. -/
@[simp, grind =]
theorem serreTateMeasure_amiceTransform (μ : D(ℤ_[p], ℤ_[p])) :
    serreTateMeasure μ.amiceTransform = μ := by
  rw [serreTateMeasure_def, ← amiceTransformEquiv_apply, LinearEquiv.symm_apply_apply]

/-- Integrating the `n`-th Mahler polynomial `mahler n` against `serreTateMeasure F` extracts the
`n`-th Serre–Tate Taylor coefficient `F.coeff n`. -/
@[simp, grind =]
theorem serreTateMeasure_mahler (F : ℤ_[p]⟦X⟧) (n : ℕ) :
    serreTateMeasure F (mahler n) = F.coeff n := by
  rw [← coeff_amiceTransformEquiv, amiceTransformEquiv_apply, amiceTransform_serreTateMeasure]

/-- Integrating `1` against `PaperLib.SerreTate.serreTateMeasure F` yields `constantCoeff F`. -/
@[simp, grind =]
theorem serreTateMeasure_one_apply (F : ℤ_[p]⟦X⟧) :
    serreTateMeasure F 1 = PowerSeries.constantCoeff F := by
  rw [← constantCoeff_amiceTransform, amiceTransform_serreTateMeasure]

/-- The binomial character series `(1 + t) ^ a` corresponds to the Dirac measure `δ_a`. -/
@[simp, grind =]
theorem serreTateMeasure_binomialSeries (a : ℤ_[p]) :
    serreTateMeasure (PowerSeries.binomialSeries ℤ_[p] a) = AbstractMeasure.dirac ℤ_[p] a := by
  rw [← amiceTransform_dirac (p := p) (R := ℤ_[p]) a, serreTateMeasure_amiceTransform]

/-- The Serre–Tate coordinate power `q ^ m = (1 + t) ^ m` corresponds to `δ_m`. -/
@[simp, grind =]
theorem serreTateMeasure_serreTateQ_pow (m : ℕ) :
    serreTateMeasure (serreTateQ ℤ_[p] ^ m) = AbstractMeasure.dirac ℤ_[p] (m : ℤ_[p]) := by
  rw [serreTateQ_def, ← PowerSeries.binomialSeries_nat (R := ℤ_[p]) (A := ℤ_[p]) m,
    serreTateMeasure_binomialSeries]

/-- Applying `PaperLib.SerreTate.torusTheta` on `ℤ_[p]⟦X⟧` corresponds to weighting
`serreTateMeasure F`
by the coordinate function `x ↦ x`. -/
theorem serreTateMeasure_torusTheta (F : ℤ_[p]⟦X⟧) :
    serreTateMeasure (torusTheta ℤ_[p] F) =
      AbstractMeasure.weight (ContinuousMap.id ℤ_[p]) (serreTateMeasure F) := by
  refine injective_amiceTransform ?_
  rw [amiceTransform_serreTateMeasure, amiceTransform_weight_id, amiceTransform_serreTateMeasure,
    torusTheta_def]

/-- Iterated torus derivatives correspond to iterated weighting by `x`. -/
theorem serreTateMeasure_iterate_torusTheta (k : ℕ) (F : ℤ_[p]⟦X⟧) :
    serreTateMeasure ((torusTheta ℤ_[p])^[k] F) =
      (AbstractMeasure.weight (ContinuousMap.id ℤ_[p]))^[k] (serreTateMeasure F) := by
  refine injective_amiceTransform ?_
  rw [amiceTransform_serreTateMeasure, amiceTransform_iterate_weight_id,
    amiceTransform_serreTateMeasure, torusTheta_def]

/-- **Moment–derivative correspondence**: the `k`-th moment `∫_{ℤ_p} x^k dμ_F` equals the
constant term `(ϑ^[k] F)(0)` of the `k`-th iterated torus derivative. -/
@[simp, grind =]
theorem serreTateMeasure_moment_eq_constantCoeff (k : ℕ) (F : ℤ_[p]⟦X⟧) :
    serreTateMeasure F (ContinuousMap.id ℤ_[p] ^ k) =
      PowerSeries.constantCoeff ((torusTheta ℤ_[p])^[k] F) := by
  rw [ordinaryMoment_eq_constantCoeff, amiceTransform_serreTateMeasure, torusTheta_def]

/-- **Stirling-moment evaluation**: `∫_{ℤ_p} x^k dμ_F = ∑ j ≤ k, S(k, j) j! F.coeff j`. -/
theorem serreTateMeasure_moment_eq_sum_stirlingSecond (k : ℕ) (F : ℤ_[p]⟦X⟧) :
    serreTateMeasure F (ContinuousMap.id ℤ_[p] ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k j * j.factorial : ℤ_[p]) * F.coeff j := by
  rw [serreTateMeasure_moment_eq_constantCoeff, constantCoeff_iterate_torusTheta]

/-- Frobenius `V_p` on `ℤ_[p]⟦X⟧` corresponds to `phiMeasure` on `D(ℤ_[p], ℤ_[p])`. -/
theorem serreTateMeasure_serreTateVp (F : ℤ_[p]⟦X⟧) :
    serreTateMeasure (serreTateVp ℤ_[p] p F) =
      AbstractMeasure.phiMeasure (serreTateMeasure F) := by
  refine injective_amiceTransform ?_
  rw [amiceTransform_serreTateMeasure, serreTateVp_apply]
  conv_lhs => rw [← amiceTransform_serreTateMeasure F]
  rw [← amiceTransform_phiMeasure]

/-- `U_p` on `ℤ_[p]⟦X⟧` corresponds to `psiMeasure` on `D(ℤ_[p], ℤ_[p])`. -/
theorem serreTateMeasure_serreTateUp
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (F : ℤ_[p]⟦X⟧) :
    serreTateMeasure (serreTateUp p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F) =
      AbstractMeasure.psiMeasure (serreTateMeasure F) := by
  refine injective_amiceTransform ?_
  rw [amiceTransform_serreTateMeasure, serreTateUp_padicInt]
  conv_lhs => rw [← amiceTransform_serreTateMeasure F, TauCeti.psiSeries_amiceTransform]

/-- `p`-depletion `(1 - V_p U_p)` on `ℤ_[p]⟦X⟧` corresponds to restriction `unitRestriction`
onto `ℤ_[p]ˣ`. -/
theorem serreTateMeasure_pDeplete
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (F : ℤ_[p]⟦X⟧) :
    serreTateMeasure (pDeplete p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F) =
      AbstractMeasure.unitRestriction (serreTateMeasure F) := by
  refine injective_amiceTransform ?_
  rw [amiceTransform_serreTateMeasure, pDeplete_apply, serreTateVp_apply, serreTateUp_padicInt]
  conv_lhs => rw [← amiceTransform_serreTateMeasure F]
  rw [amiceTransform_unitRestriction]

/-- The measure associated to a `p`-depleted series vanishes on `pℤ_p`. -/
theorem restrictMultiples_serreTateMeasure_pDeplete
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (F : ℤ_[p]⟦X⟧) :
    AbstractMeasure.restrictMultiples
      (serreTateMeasure (pDeplete p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F)) = 0 := by
  rw [serreTateMeasure_pDeplete hp_mem F, restrictMultiples_unitRestriction]

/-- Every continuous function vanishing on `ℤ_[p]ˣ` has zero integral against the measure of a
`p`-depleted series `pDeplete F`. -/
theorem serreTateMeasure_pDeplete_eq_zero_of_vanish_units
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (F : ℤ_[p]⟦X⟧)
    {f : C(ℤ_[p], ℤ_[p])} (hf : ∀ u : ℤ_[p]ˣ, f (u : ℤ_[p]) = 0) :
    serreTateMeasure (pDeplete p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F) f = 0 := by
  rw [serreTateMeasure_pDeplete hp_mem F, unitRestriction_apply]
  have hf_eq : (1 - pMultiplesIndicator p ℤ_[p]) * f = 0 := by
    ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      ContinuousMap.zero_apply]
    by_cases hx : IsUnit x
    · rcases hx with ⟨u, rfl⟩
      rw [hf u, mul_zero]
    · have hdvd : (p : ℤ_[p]) ∣ x := PadicInt.not_isUnit_iff_dvd.mp hx
      rw [pMultiplesIndicator_eq_one hdvd, sub_self, zero_mul]
  rw [hf_eq, map_zero]

/-- The intrinsic `ℤ_pˣ`-supported measure attached to `F : ℤ_[p]⟦X⟧`. -/
def serreTateUnitMeasure (F : ℤ_[p]⟦X⟧) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  AbstractMeasure.restrictUnits (serreTateMeasure F)

/-- Defining formula for `PaperLib.SerreTate.serreTateUnitMeasure`. -/
theorem serreTateUnitMeasure_def (F : ℤ_[p]⟦X⟧) :
    serreTateUnitMeasure F = AbstractMeasure.restrictUnits (serreTateMeasure F) := by
  rfl

/-- Pushing forward `PaperLib.SerreTate.serreTateUnitMeasure F` along `Units.val` produces the
measure of
the `p`-depletion `pDeplete F`. -/
@[simp, grind =]
theorem map_unitsVal_serreTateUnitMeasure
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (F : ℤ_[p]⟦X⟧) :
    AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ (serreTateUnitMeasure F) =
      serreTateMeasure (pDeplete p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F) := by
  rw [serreTateUnitMeasure_def, map_unitsVal_restrictUnits, serreTateMeasure_pDeplete hp_mem F]

/-- For a unit `a : ℤ_[p]ˣ`, `(1 + t) ^ a` corresponds to the Dirac measure `δ_a` on `ℤ_[p]ˣ`. -/
@[simp, grind =]
theorem serreTateUnitMeasure_binomialSeries (a : ℤ_[p]ˣ) :
    serreTateUnitMeasure (PowerSeries.binomialSeries ℤ_[p] (a : ℤ_[p])) =
      AbstractMeasure.dirac ℤ_[p] a := by
  rw [serreTateUnitMeasure_def, serreTateMeasure_binomialSeries, restrictUnits_dirac]

/-- For a non-unit exponent `a ∈ pℤ_p`, `serreTateUnitMeasure ((1 + t)^a) = 0`. -/
theorem serreTateUnitMeasure_binomialSeries_of_dvd {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    serreTateUnitMeasure (PowerSeries.binomialSeries ℤ_[p] a) = 0 := by
  rw [serreTateUnitMeasure_def, serreTateMeasure_binomialSeries,
    restrictUnits_dirac_of_not_isUnit (PadicInt.not_isUnit_iff_dvd.mpr ha)]

/-- Moments of `PaperLib.SerreTate.serreTateUnitMeasure F` on `ℤ_pˣ` equal `(ϑ^[k] F^[p])(0)`. -/
@[simp, grind =]
theorem serreTateUnitMeasure_moment_eq_constantCoeff
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (F : ℤ_[p]⟦X⟧) (k : ℕ) :
    serreTateUnitMeasure F (PadicInt.unitsPowCharacter p k) =
      PowerSeries.constantCoeff
        ((torusTheta ℤ_[p])^[k] (pDeplete p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F)) := by
  rw [← serreTateMeasure_moment_eq_constantCoeff k, ← map_unitsVal_serreTateUnitMeasure hp_mem F,
    map_apply]
  congr 1
  ext u
  simp [PadicInt.unitsPowCharacter_apply]

variable (p) in
/-- Linear isomorphism identifying `ker U_p ⊆ ℤ_[p]⟦X⟧` with the space `D(ℤ_[p]ˣ, ℤ_[p])`
of `ℤ_[p]`-valued measures on the unit group `ℤ_pˣ`. -/
def kerSerreTateUpEquivUnitsMeasure
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) :
    LinearMap.ker (serreTateUp p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem) ≃ₗ[ℤ_[p]]
      D(ℤ_[p]ˣ, ℤ_[p]) :=
  (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (serreTateUp_padicInt (p := p)))).trans
    AbstractMeasure.unitsMeasureAmiceEquiv.symm

/-- Explicit formula for `PaperLib.SerreTate.kerSerreTateUpEquivUnitsMeasure`. -/
@[simp, grind =]
theorem kerSerreTateUpEquivUnitsMeasure_apply
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (F : LinearMap.ker (serreTateUp p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem)) :
    kerSerreTateUpEquivUnitsMeasure p hp_mem F = serreTateUnitMeasure (F : ℤ_[p]⟦X⟧) := by
  simp [kerSerreTateUpEquivUnitsMeasure, serreTateUnitMeasure_def, serreTateMeasure_def,
    AbstractMeasure.unitsMeasureAmiceEquiv_symm_apply]

/-- Inverse application formula for `PaperLib.SerreTate.kerSerreTateUpEquivUnitsMeasure`. -/
@[simp, grind =]
theorem kerSerreTateUpEquivUnitsMeasure_symm_apply
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    ((kerSerreTateUpEquivUnitsMeasure p hp_mem).symm ν : ℤ_[p]⟦X⟧) =
      (AbstractMeasure.map ⟨Units.val, Units.continuous_val⟩ ν).amiceTransform := by
  simp [kerSerreTateUpEquivUnitsMeasure, AbstractMeasure.unitsMeasureAmiceEquiv_apply]

end IntegralAmice

section NormedAmice

/-- The `W`-submodule of `W⟦X⟧` consisting of formal power series with uniformly bounded
coefficients, matching the range of the Amice transform over Tate rings. -/
def boundedPowerSeriesSubmodule (W : Type*) [NormedCommRing W] : Submodule W W⟦X⟧ where
  carrier := {F : W⟦X⟧ | BddAbove (Set.range fun n ↦ ‖F.coeff n‖)}
  zero_mem' := ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩
  add_mem' {F G} hF hG := by
    rcases hF with ⟨CF, hCF⟩
    rcases hG with ⟨CG, hCG⟩
    refine ⟨CF + CG, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hCF ⟨n, rfl⟩) (hCG ⟨n, rfl⟩))
  smul_mem' w {F} hF := by
    rcases hF with ⟨CF, hCF⟩
    refine ⟨‖w‖ * CF, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [coeff_smul, smul_eq_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hCF ⟨n, rfl⟩) (norm_nonneg _))

/-- Membership in `PaperLib.SerreTate.boundedPowerSeriesSubmodule W`. -/
@[simp, grind =]
theorem mem_boundedPowerSeriesSubmodule_iff {W : Type*} [NormedCommRing W] (F : W⟦X⟧) :
    F ∈ boundedPowerSeriesSubmodule W ↔ BddAbove (Set.range fun n ↦ ‖F.coeff n‖) := by
  rfl

section TateEquiv

variable (p : ℕ) [hp : Fact p.Prime]

/-- Over any Tate ultrametric complete contractive `ℤ_[p]`-algebra `W`, the Amice transform
establishes a `W`-linear equivalence `D(ℤ_[p], W) ≃ₗ[W] boundedPowerSeriesSubmodule W`. -/
def serreTateBoundedMeasureEquiv (W : Type*) [NormedCommRing W]
    [TauCeti.NormedRing.IsTate W] [Algebra ℤ_[p] W] [IsBoundedSMul ℤ_[p] W]
    [IsUltrametricDist W] [CompleteSpace W] :
    D(ℤ_[p], W) ≃ₗ[W] boundedPowerSeriesSubmodule W where
  toFun μ := ⟨μ.amiceTransform, (mem_range_amiceTransform_iff μ.amiceTransform).mp ⟨μ, rfl⟩⟩
  invFun F :=
    (AbstractMeasure.mahlerMomentsEquiv p W).symm ⟨fun n ↦ F.1.coeff n, memℓp_infty F.2⟩
  map_add' μ ν := by
    ext n
    simp
  map_smul' w μ := by
    ext n
    simp
  left_inv μ := by
    refine injective_amiceTransform ?_
    ext n
    simp
  right_inv F := by
    ext n
    simp

variable {p}

/-- Explicit formula for `PaperLib.SerreTate.serreTateBoundedMeasureEquiv`. -/
@[simp, grind =]
theorem serreTateBoundedMeasureEquiv_apply {W : Type*} [NormedCommRing W]
    [TauCeti.NormedRing.IsTate W] [Algebra ℤ_[p] W] [IsBoundedSMul ℤ_[p] W]
    [IsUltrametricDist W] [CompleteSpace W] (μ : D(ℤ_[p], W)) :
    (serreTateBoundedMeasureEquiv p W μ : W⟦X⟧) = μ.amiceTransform := by
  rfl

/-- Moment evaluation for `PaperLib.SerreTate.serreTateBoundedMeasureEquiv.symm`. -/
@[simp, grind =]
theorem serreTateBoundedMeasureEquiv_symm_moment {W : Type*} [NormedCommRing W]
    [TauCeti.NormedRing.IsTate W] [Algebra ℤ_[p] W] [IsBoundedSMul ℤ_[p] W]
    [IsUltrametricDist W] [CompleteSpace W] (F : boundedPowerSeriesSubmodule W) (k : ℕ) :
    ((serreTateBoundedMeasureEquiv p W).symm F)
        ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], W)) ^ k) =
      PowerSeries.constantCoeff ((torusTheta W)^[k] (F : W⟦X⟧)) := by
  rw [ordinaryMoment_smul_one_eq_constantCoeff,
    ← serreTateBoundedMeasureEquiv_apply ((serreTateBoundedMeasureEquiv p W).symm F),
    LinearEquiv.apply_symm_apply, torusTheta_def]

end TateEquiv

section UnitBoundedNorm

variable {p : ℕ} [hp : Fact p.Prime] {W : Type*} [NormedCommRing W] [Algebra ℤ_[p] W]
  [IsBoundedSMul ℤ_[p] W] [IsUltrametricDist W] [CompleteSpace W]

private theorem invTransformW_summable (hW : ∀ w : W, ‖w‖ ≤ 1) (F : W⟦X⟧) (f : C(ℤ_[p], W)) :
    Summable fun i ↦ PadicInt.mahlerEquiv W f i * F.coeff i := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero, ← Filter.cocompact_eq_cofinite]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun i ↦
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hW _))) ?_
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  exact ZeroAtInftyContinuousMap.zero_at_infty' _

private def invTransformWₗ (hW : ∀ w : W, ‖w‖ ≤ 1) (F : W⟦X⟧) : C(ℤ_[p], W) →ₗ[W] W where
  toFun f := ∑' i, PadicInt.mahlerEquiv W f i * F.coeff i
  map_add' f g := by
    simp only [map_add, FunLike.coe_add, Pi.add_apply, add_mul]
    rw [Summable.tsum_add] <;> exact invTransformW_summable hW F _
  map_smul' w f := by
    have hsm : PadicInt.mahlerEquiv (p := p) W (w • f) =
        w • PadicInt.mahlerEquiv (p := p) W f :=
      PadicInt.mahlerEquiv_smul w f
    simp only [hsm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply]
    simp_rw [← smul_eq_mul]
    exact Summable.tsum_const_smul _ (invTransformW_summable hW F f)

private theorem invTransformWₗ_norm_le (hW : ∀ w : W, ‖w‖ ≤ 1) (F : W⟦X⟧) (f : C(ℤ_[p], W)) :
    ‖invTransformWₗ hW F f‖ ≤ 1 * ‖f‖ := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro i
  have h1 : ‖PadicInt.mahlerEquiv (p := p) W f i * F.coeff i‖ ≤
      ‖PadicInt.mahlerEquiv (p := p) W f i‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hW _))
  have h2 : ‖PadicInt.mahlerEquiv (p := p) W f i‖ ≤ ‖PadicInt.mahlerEquiv (p := p) W f‖ :=
    BoundedContinuousFunction.norm_coe_le_norm (PadicInt.mahlerEquiv (p := p) W f).toBCF i
  have h3 : ‖PadicInt.mahlerEquiv (p := p) W f‖ = ‖f‖ :=
    (PadicInt.mahlerEquiv (p := p) W).norm_map f
  linarith

variable (p) in
/-- Inverse Amice transform `W⟦X⟧ →ₗ[W] D(ℤ_[p], W)` over any complete ultrametric contractive
`ℤ_[p]`-algebra `W` satisfying `∀ w : W, ‖w‖ ≤ 1`. -/
def invAmiceOfNormLeOne (hW : ∀ w : W, ‖w‖ ≤ 1) : W⟦X⟧ →ₗ[W] D(ℤ_[p], W) where
  toFun F := AbstractMeasure.toCLMEquiv.symm <|
    (invTransformWₗ hW F).mkContinuous 1 (invTransformWₗ_norm_le hW F)
  map_add' F G := by
    ext f
    rw [← map_add AbstractMeasure.toCLMEquiv.symm, AbstractMeasure.coe_symm_toCLMEquiv,
      AbstractMeasure.coe_symm_toCLMEquiv, add_apply]
    simp only [LinearMap.mkContinuous_apply]
    change (∑' i, PadicInt.mahlerEquiv W f i * (F + G).coeff i) =
      (∑' i, PadicInt.mahlerEquiv W f i * F.coeff i) +
        ∑' i, PadicInt.mahlerEquiv W f i * G.coeff i
    simp_rw [map_add, mul_add]
    exact Summable.tsum_add (invTransformW_summable hW F f) (invTransformW_summable hW G f)
  map_smul' w F := by
    ext f
    rw [RingHom.id_apply, ← map_smul AbstractMeasure.toCLMEquiv.symm,
      AbstractMeasure.coe_symm_toCLMEquiv, AbstractMeasure.coe_symm_toCLMEquiv,
      FunLike.coe_smul, Pi.smul_apply]
    simp only [LinearMap.mkContinuous_apply]
    change (∑' i, PadicInt.mahlerEquiv W f i * (w • F).coeff i) =
      w • ∑' i, PadicInt.mahlerEquiv W f i * F.coeff i
    simp_rw [coeff_smul, smul_eq_mul, mul_left_comm _ w _, ← smul_eq_mul w]
    exact Summable.tsum_const_smul _ (invTransformW_summable hW F f)

/-- Evaluation formula for `PaperLib.SerreTate.invAmiceOfNormLeOne`. -/
theorem invAmiceOfNormLeOne_apply (hW : ∀ w : W, ‖w‖ ≤ 1) (F : W⟦X⟧) (f : C(ℤ_[p], W)) :
    invAmiceOfNormLeOne p hW F f = ∑' i, PadicInt.mahlerEquiv W f i * F.coeff i := by
  simp [invAmiceOfNormLeOne, invTransformWₗ, AbstractMeasure.coe_symm_toCLMEquiv]

/-- Applying `amiceTransform` to `PaperLib.SerreTate.invAmiceOfNormLeOne p hW F` recovers `F`. -/
@[simp, grind =]
theorem amiceTransform_invAmiceOfNormLeOne (hW : ∀ w : W, ‖w‖ ≤ 1) (F : W⟦X⟧) :
    (invAmiceOfNormLeOne p hW F).amiceTransform = F := by
  ext n
  rw [coeff_amiceTransform, invAmiceOfNormLeOne_apply]
  have hterm : ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], W))) =
      PadicInt.mahlerTerm (1 : W) n := by
    rw [PadicInt.mahlerTerm_eq_smul (1 : W) n, one_smul]
  rw [hterm, PadicInt.mahlerEquiv_mahlerTerm]
  rw [tsum_eq_single n fun k hk ↦ by
    simp [ZeroAtInftyContinuousMap.single_apply, hk]]
  simp

variable (p) in
/-- **Full `W`-valued Mahler–Amice isomorphism** `D(ℤ_[p], W) ≃ₗ[W] W⟦X⟧` over any complete
ultrametric contractive `ℤ_[p]`-algebra `W` with unit-bounded norm (`∀ w : W, ‖w‖ ≤ 1`). -/
def amiceEquivOfNormLeOne (hW : ∀ w : W, ‖w‖ ≤ 1) : D(ℤ_[p], W) ≃ₗ[W] W⟦X⟧ where
  __ := (AbstractMeasure.amiceTransform : D(ℤ_[p], W) →ₗ[W] W⟦X⟧)
  invFun := invAmiceOfNormLeOne p hW
  right_inv := amiceTransform_invAmiceOfNormLeOne hW
  left_inv μ := by
    refine injective_amiceTransform ?_
    exact amiceTransform_invAmiceOfNormLeOne hW μ.amiceTransform

/-- Explicit forward formula for `PaperLib.SerreTate.amiceEquivOfNormLeOne`. -/
@[simp, grind =]
theorem amiceEquivOfNormLeOne_apply (hW : ∀ w : W, ‖w‖ ≤ 1) (μ : D(ℤ_[p], W)) :
    amiceEquivOfNormLeOne p hW μ = μ.amiceTransform := by
  rfl

/-- Explicit inverse formula for `PaperLib.SerreTate.amiceEquivOfNormLeOne`. -/
@[simp, grind =]
theorem amiceEquivOfNormLeOne_symm_apply (hW : ∀ w : W, ‖w‖ ≤ 1) (F : W⟦X⟧) :
    (amiceEquivOfNormLeOne p hW).symm F = invAmiceOfNormLeOne p hW F := by
  rfl

/-- Moment formula for `PaperLib.SerreTate.invAmiceOfNormLeOne`: `∫_{ℤ_p} x^k dμ_F = (ϑ^[k]
F)(0)`. -/
@[simp, grind =]
theorem invAmiceOfNormLeOne_moment_eq_constantCoeff (hW : ∀ w : W, ‖w‖ ≤ 1) (F : W⟦X⟧)
    (k : ℕ) :
    invAmiceOfNormLeOne p hW F ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], W)) ^ k) =
      PowerSeries.constantCoeff ((torusTheta W)^[k] F) := by
  rw [ordinaryMoment_smul_one_eq_constantCoeff, amiceTransform_invAmiceOfNormLeOne, torusTheta_def]

/-- `PaperLib.SerreTate.invAmiceOfNormLeOne` sends `(1 + t) ^ a` (`a : ℤ_[p]`) to `dirac W a`. -/
@[simp, grind =]
theorem invAmiceOfNormLeOne_binomialSeries (hW : ∀ w : W, ‖w‖ ≤ 1) (a : ℤ_[p]) :
    invAmiceOfNormLeOne p hW (PowerSeries.binomialSeries W a) = AbstractMeasure.dirac W a := by
  refine injective_amiceTransform ?_
  rw [amiceTransform_invAmiceOfNormLeOne, amiceTransform_dirac]

end UnitBoundedNorm

end NormedAmice

section AdicMahler

section Helpers

variable (p : ℕ) [hp : Fact p.Prime]

private theorem exists_cutoff_dvd_mahlerEquiv (f : C(ℤ_[p], ℤ_[p])) (e : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (p : ℤ_[p]) ^ e ∣ PadicInt.mahlerEquiv ℤ_[p] f n := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ PadicInt.mahlerEquiv (p := p) ℤ_[p] f n)
      Filter.atTop (nhds 0) := by
    simpa [PadicInt.mahlerEquiv_apply] using PadicInt.fwdDiff_tendsto_zero (p := p) f
  have hmem : {z : ℤ_[p] | (p : ℤ_[p]) ^ e ∣ z} ∈ nhds (0 : ℤ_[p]) := by
    refine Metric.mem_nhds_iff.mpr ⟨(p : ℝ) ^ (-e : ℤ), zpow_pos (Nat.cast_pos.mpr hp.out.pos) _,
      fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow z e).mp hz.le)
  exact Filter.eventually_atTop.mp (ht.eventually hmem)

private def rawMahlerCutoff (f : C(ℤ_[p], ℤ_[p])) (e : ℕ) : ℕ :=
  Classical.choose (exists_cutoff_dvd_mahlerEquiv p f e)

private theorem dvd_mahlerEquiv_of_ge_raw {f : C(ℤ_[p], ℤ_[p])} {e n : ℕ}
    (hn : rawMahlerCutoff p f e ≤ n) :
    (p : ℤ_[p]) ^ e ∣ PadicInt.mahlerEquiv ℤ_[p] f n :=
  Classical.choose_spec (exists_cutoff_dvd_mahlerEquiv p f e) n hn

private def mahlerCutoff (f : C(ℤ_[p], ℤ_[p])) : ℕ → ℕ
  | 0 => rawMahlerCutoff p f 0
  | e + 1 => max (mahlerCutoff f e) (rawMahlerCutoff p f (e + 1))

private theorem rawMahlerCutoff_le (f : C(ℤ_[p], ℤ_[p])) (e : ℕ) :
    rawMahlerCutoff p f e ≤ mahlerCutoff p f e := by
  cases e with
  | zero => exact le_rfl
  | succ e => exact le_max_right _ _

private theorem mahlerCutoff_mono (f : C(ℤ_[p], ℤ_[p])) : Monotone (mahlerCutoff p f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private theorem dvd_mahlerEquiv_of_ge {f : C(ℤ_[p], ℤ_[p])} {e n : ℕ}
    (hn : mahlerCutoff p f e ≤ n) :
    (p : ℤ_[p]) ^ e ∣ PadicInt.mahlerEquiv ℤ_[p] f n :=
  dvd_mahlerEquiv_of_ge_raw p (le_trans (rawMahlerCutoff_le p f e) hn)

private def adicMahlerApproxLin (W : Type*) [CommRing W] [Algebra ℤ_[p] W]
    (f : C(ℤ_[p], ℤ_[p])) (N : ℕ) : W⟦X⟧ →ₗ[W] W where
  toFun F := ∑ n ∈ Finset.range N,
    algebraMap ℤ_[p] W (PadicInt.mahlerEquiv ℤ_[p] f n) * F.coeff n
  map_add' F G := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' w F := by
    simp only [coeff_smul, smul_eq_mul, mul_left_comm _ w _, ← Finset.mul_sum, RingHom.id_apply]

private theorem adicMahlerApproxLin_sub_mem_pow {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} (hpI : (p : W) ∈ I) (f : C(ℤ_[p], ℤ_[p])) (e N M : ℕ)
    (hN : mahlerCutoff p f e ≤ N) (hNM : N ≤ M) (F : W⟦X⟧) :
    adicMahlerApproxLin p W f M F - adicMahlerApproxLin p W f N F ∈ I ^ e := by
  have hdiff :
      adicMahlerApproxLin p W f M F - adicMahlerApproxLin p W f N F =
        ∑ n ∈ Finset.Ico N M,
          algebraMap ℤ_[p] W (PadicInt.mahlerEquiv ℤ_[p] f n) * F.coeff n := by
    simp only [adicMahlerApproxLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
  rw [hdiff]
  refine Ideal.sum_mem (I ^ e) fun n hn ↦ ?_
  have hnN : mahlerCutoff p f e ≤ n := le_trans hN (Finset.mem_Ico.mp hn).1
  obtain ⟨z, hz⟩ := dvd_mahlerEquiv_of_ge p hnN
  rw [hz, map_mul, map_pow, map_natCast, mul_assoc]
  exact Ideal.mul_mem_right _ (I ^ e) (Ideal.pow_mem_pow hpI e)

private theorem adicMahlerApproxLin_compat {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} (hpI : (p : W) ∈ I) (f : C(ℤ_[p], ℤ_[p])) {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) :
    Submodule.factorPow I W hle ∘ₗ
        ((I ^ e₂ • (⊤ : Submodule W W)).mkQ ∘ₗ
          adicMahlerApproxLin p W f (mahlerCutoff p f e₂)) =
      (I ^ e₁ • (⊤ : Submodule W W)).mkQ ∘ₗ
        adicMahlerApproxLin p W f (mahlerCutoff p f e₁) := by
  ext F
  change Submodule.Quotient.mk (adicMahlerApproxLin p W f (mahlerCutoff p f e₂) F) =
    (Submodule.Quotient.mk (adicMahlerApproxLin p W f (mahlerCutoff p f e₁) F) :
      W ⧸ (I ^ e₁ • (⊤ : Submodule W W)))
  rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top]
  exact adicMahlerApproxLin_sub_mem_pow p hpI f e₁ (mahlerCutoff p f e₁)
    (mahlerCutoff p f e₂) le_rfl (mahlerCutoff_mono p f hle) F

private def adicMahlerEvalAtFun {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I) (f : C(ℤ_[p], ℤ_[p])) :
    W⟦X⟧ →ₗ[W] W :=
  IsAdicComplete.lift I
    (fun e ↦ (I ^ e • (⊤ : Submodule W W)).mkQ ∘ₗ
      adicMahlerApproxLin p W f (mahlerCutoff p f e))
    fun {_ _} hle ↦ adicMahlerApproxLin_compat p hpI f hle

private theorem eq_of_sub_mem_pow {W : Type*} [CommRing W] (I : Ideal W) [IsHausdorff I W]
    {x y : W} (h : ∀ e : ℕ, x - y ∈ I ^ e) : x = y := by
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun e ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact h e

private theorem adicMahlerEvalAtFun_sub_approx_mem_pow {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧)
    (f : C(ℤ_[p], ℤ_[p])) (e N : ℕ) (hN : mahlerCutoff p f e ≤ N) :
    adicMahlerEvalAtFun p I hpI f F - adicMahlerApproxLin p W f N F ∈ I ^ e := by
  have hmk :
      (Submodule.Quotient.mk (adicMahlerEvalAtFun p I hpI f F) :
          W ⧸ (I ^ e • (⊤ : Submodule W W))) =
        Submodule.Quotient.mk (adicMahlerApproxLin p W f (mahlerCutoff p f e) F) :=
    IsAdicComplete.mk_lift (I := I)
      (fun {_ _} hle ↦ adicMahlerApproxLin_compat p hpI f hle) e F
  rw [Submodule.Quotient.eq (p := (I ^ e • (⊤ : Submodule W W))), smul_eq_mul, Ideal.mul_top] at hmk
  have hmem2 := adicMahlerApproxLin_sub_mem_pow p hpI f e (mahlerCutoff p f e) N le_rfl hN F
  simpa [sub_sub_sub_cancel_right] using (I ^ e).sub_mem hmk hmem2

end Helpers

/-- **`I`-adic `W`-valued Mahler integration** `W⟦X⟧ →ₗ[W] (C(ℤ_[p], ℤ_[p]) →ₗ[ℤ_[p]] W)` for
any `I`-adically complete `ℤ_[p]`-algebra `(W, I)` satisfying `(p : W) ∈ I` (including
`WittVector p k`). -/
def adicMahlerEval (p : ℕ) [hp : Fact p.Prime] {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    (I : Ideal W) [IsAdicComplete I W] (hpI : (p : W) ∈ I) :
    W⟦X⟧ →ₗ[W] (C(ℤ_[p], ℤ_[p]) →ₗ[ℤ_[p]] W) where
  toFun F :=
    { toFun := fun f ↦ adicMahlerEvalAtFun p I hpI f F
      map_add' := fun f g ↦ by
        refine eq_of_sub_mem_pow I fun e ↦ ?_
        let N := max (mahlerCutoff p (f + g) e) (max (mahlerCutoff p f e) (mahlerCutoff p g e))
        have h1 := adicMahlerEvalAtFun_sub_approx_mem_pow p hpI F (f + g) e N (le_max_left _ _)
        have h2 := adicMahlerEvalAtFun_sub_approx_mem_pow p hpI F f e N
          (le_trans (le_max_left _ _) (le_max_right _ _))
        have h3 := adicMahlerEvalAtFun_sub_approx_mem_pow p hpI F g e N
          (le_trans (le_max_right _ _) (le_max_right _ _))
        have hlin : adicMahlerApproxLin p W (f + g) N F =
            adicMahlerApproxLin p W f N F + adicMahlerApproxLin p W g N F := by
          simp only [adicMahlerApproxLin, LinearMap.coe_mk, AddHom.coe_mk, map_add,
            FunLike.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have hcomb := (I ^ e).sub_mem h1 ((I ^ e).add_mem h2 h3)
        have heq :
            (adicMahlerEvalAtFun p I hpI (f + g) F - adicMahlerApproxLin p W (f + g) N F) -
              ((adicMahlerEvalAtFun p I hpI f F - adicMahlerApproxLin p W f N F) +
                (adicMahlerEvalAtFun p I hpI g F - adicMahlerApproxLin p W g N F)) =
              adicMahlerEvalAtFun p I hpI (f + g) F -
                (adicMahlerEvalAtFun p I hpI f F + adicMahlerEvalAtFun p I hpI g F) := by
          rw [hlin]
          ring
        rwa [← heq]
      map_smul' := fun c f ↦ by
        refine eq_of_sub_mem_pow I fun e ↦ ?_
        let N := max (mahlerCutoff p (c • f) e) (mahlerCutoff p f e)
        have h1 := adicMahlerEvalAtFun_sub_approx_mem_pow p hpI F (c • f) e N (le_max_left _ _)
        have h2 := adicMahlerEvalAtFun_sub_approx_mem_pow p hpI F f e N (le_max_right _ _)
        have hlin : adicMahlerApproxLin p W (c • f) N F =
            algebraMap ℤ_[p] W c * adicMahlerApproxLin p W f N F := by
          simp only [adicMahlerApproxLin, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
        have hcomb := (I ^ e).sub_mem h1 (Ideal.mul_mem_left (I ^ e) (algebraMap ℤ_[p] W c) h2)
        have heq :
            (adicMahlerEvalAtFun p I hpI (c • f) F - adicMahlerApproxLin p W (c • f) N F) -
              algebraMap ℤ_[p] W c *
                (adicMahlerEvalAtFun p I hpI f F - adicMahlerApproxLin p W f N F) =
              adicMahlerEvalAtFun p I hpI (c • f) F - c • adicMahlerEvalAtFun p I hpI f F := by
          rw [hlin, Algebra.smul_def c (adicMahlerEvalAtFun p I hpI f F)]
          ring
        simpa only [RingHom.id_apply, heq] using hcomb }
  map_add' F G := by
    ext f
    exact map_add (adicMahlerEvalAtFun p I hpI f) F G
  map_smul' w F := by
    ext f
    exact map_smul (adicMahlerEvalAtFun p I hpI f) w F

variable {p : ℕ} [hp : Fact p.Prime]

/-- `I ^ e`-adic congruence between `PaperLib.SerreTate.adicMahlerEval` and finite Mahler partial
sums. -/
theorem adicMahlerEval_smodEq {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧)
    (f : C(ℤ_[p], ℤ_[p])) (e : ℕ) :
    ∃ N : ℕ, ∀ M ≥ N,
      adicMahlerEval p I hpI F f ≡
        ∑ n ∈ Finset.range M,
          algebraMap ℤ_[p] W (PadicInt.mahlerEquiv ℤ_[p] f n) * F.coeff n
        [SMOD (I ^ e • (⊤ : Submodule W W))] := by
  refine ⟨mahlerCutoff p f e, fun M hM ↦ ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact adicMahlerEvalAtFun_sub_approx_mem_pow p hpI F f e M hM

/-- Evaluating `PaperLib.SerreTate.adicMahlerEval` on `mahler n` extracts `F.coeff n`. -/
@[simp, grind =]
theorem adicMahlerEval_mahler {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧) (n : ℕ) :
    adicMahlerEval p I hpI F (mahler n) = F.coeff n := by
  refine eq_of_sub_mem_pow I fun e ↦ ?_
  let M := max (n + 1) (mahlerCutoff p (mahler n) e)
  have hM : mahlerCutoff p (mahler n) e ≤ M := le_max_right _ _
  have hnM : n ∈ Finset.range M := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n)
    (le_max_left _ _))
  have hsum : adicMahlerApproxLin p W (mahler n) M F = F.coeff n := by
    simp only [adicMahlerApproxLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hmah : (mahler n : C(ℤ_[p], ℤ_[p])) = PadicInt.mahlerTerm (1 : ℤ_[p]) n := by
      rw [PadicInt.mahlerTerm_one]
    rw [hmah, PadicInt.mahlerEquiv_mahlerTerm]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      simp [ZeroAtInftyContinuousMap.single_apply, hkn]
    · intro hnot
      exact absurd hnM hnot
  have hmem := adicMahlerEvalAtFun_sub_approx_mem_pow p hpI F (mahler n) e M hM
  simpa [adicMahlerEval, hsum] using hmem

/-- `PaperLib.SerreTate.adicMahlerEval` is injective on `W⟦X⟧`. -/
theorem adicMahlerEval_injective {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) :
    Function.Injective (adicMahlerEval p I hpI) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  ext n
  have h := congrArg (fun L : C(ℤ_[p], ℤ_[p]) →ₗ[ℤ_[p]] W ↦ L (mahler n)) hF
  simpa only [adicMahlerEval_mahler, LinearMap.zero_apply, map_zero] using h

private theorem ideal_pow_mem_of_le_comap' {W₁ W₂ : Type*} [CommRing W₁] [CommRing W₂]
    {I₁ : Ideal W₁} {I₂ : Ideal W₂} {g : W₁ →+* W₂} (hg : I₁ ≤ I₂.comap g) :
    ∀ (e : ℕ) {x : W₁}, x ∈ I₁ ^ e → g x ∈ I₂ ^ e
  | 0, _, _ => by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | e + 1, x, hx => by
    rw [pow_succ'] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_comap.mp (hg ha)) (ideal_pow_mem_of_le_comap' hg e hb)
    · intro u v hu hv
      rw [map_add]
      exact Ideal.add_mem _ hu hv

/-- Functoriality of `PaperLib.SerreTate.adicMahlerEval` under continuous ring homomorphisms
`(W₁, I₁) → (W₂, I₂)`. -/
theorem map_adicMahlerEval {W₁ W₂ : Type*} [CommRing W₁] [Algebra ℤ_[p] W₁]
    [CommRing W₂] [Algebra ℤ_[p] W₂] {I₁ : Ideal W₁} {I₂ : Ideal W₂}
    [IsAdicComplete I₁ W₁] [IsAdicComplete I₂ W₂] (hpI₁ : (p : W₁) ∈ I₁)
    (hpI₂ : (p : W₂) ∈ I₂) (g : W₁ →+* W₂) (hg : I₁ ≤ I₂.comap g)
    (F : W₁⟦X⟧) (f : C(ℤ_[p], ℤ_[p])) :
    g (adicMahlerEval p I₁ hpI₁ F f) =
      adicMahlerEval p I₂ hpI₂ (PowerSeries.map g F) f := by
  have hgZp : g.comp (algebraMap ℤ_[p] W₁) = algebraMap ℤ_[p] W₂ :=
    eq_of_ringHom_padicInt p hpI₂ (g.comp (algebraMap ℤ_[p] W₁)) (algebraMap ℤ_[p] W₂)
  refine eq_of_sub_mem_pow I₂ fun e ↦ ?_
  let M := mahlerCutoff p f e
  have h1 : g (adicMahlerEvalAtFun p I₁ hpI₁ f F - adicMahlerApproxLin p W₁ f M F) ∈ I₂ ^ e :=
    ideal_pow_mem_of_le_comap' hg e
      (adicMahlerEvalAtFun_sub_approx_mem_pow p hpI₁ F f e M le_rfl)
  have h2 := adicMahlerEvalAtFun_sub_approx_mem_pow p hpI₂ (PowerSeries.map g F) f e M le_rfl
  have hsum : g (adicMahlerApproxLin p W₁ f M F) =
      adicMahlerApproxLin p W₂ f M (PowerSeries.map g F) := by
    simp only [adicMahlerApproxLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, coeff_map,
      ← RingHom.comp_apply, hgZp]
  rw [map_sub, hsum] at h1
  simpa [adicMahlerEval, sub_sub_sub_cancel_left] using (I₂ ^ e).sub_mem h1 h2

/-- Over `ℤ_[p]` with its maximal ideal, `PaperLib.SerreTate.adicMahlerEval` coincides identically
with
`PaperLib.SerreTate.serreTateMeasure`. -/
@[simp, grind =]
theorem adicMahlerEval_padicInt_eq
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (F : ℤ_[p]⟦X⟧)
    (f : C(ℤ_[p], ℤ_[p])) :
    adicMahlerEval p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F f = serreTateMeasure F f := by
  refine eq_of_sub_mem_pow (IsLocalRing.maximalIdeal ℤ_[p]) fun e ↦ ?_
  have hsum : HasSum (fun n ↦ PadicInt.mahlerEquiv ℤ_[p] f n * F.coeff n)
      (serreTateMeasure F f) := by
    have hs := AbstractMeasure.hasSum_mahlerEquiv_mul_coeff_amiceTransform (serreTateMeasure F) f
    rwa [amiceTransform_serreTateMeasure] at hs
  have ht : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, PadicInt.mahlerEquiv ℤ_[p] f n * F.coeff n)
      Filter.atTop (nhds (serreTateMeasure F f)) :=
    hsum.tendsto_sum_nat
  have hball : {z : ℤ_[p] | (p : ℤ_[p]) ^ e ∣ z} ∈ nhds (0 : ℤ_[p]) := by
    refine Metric.mem_nhds_iff.mpr ⟨(p : ℝ) ^ (-e : ℤ), zpow_pos (Nat.cast_pos.mpr hp.out.pos) _,
      fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow z e).mp hz.le)
  have ht0 : Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range N, PadicInt.mahlerEquiv ℤ_[p] f n * F.coeff n) -
        serreTateMeasure F f)
      Filter.atTop (nhds 0) := by
    simpa [sub_self] using ht.sub_const (serreTateMeasure F f)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht0.eventually hball)
  let M := max N₀ (mahlerCutoff p f e)
  have hA : adicMahlerEval p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F f -
      adicMahlerApproxLin p ℤ_[p] f M F ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ e :=
    adicMahlerEvalAtFun_sub_approx_mem_pow p hp_mem F f e M (le_max_right _ _)
  have hB : adicMahlerApproxLin p ℤ_[p] f M F - serreTateMeasure F f ∈
      IsLocalRing.maximalIdeal ℤ_[p] ^ e := by
    have hdiv := hN₀ M (le_max_left _ _)
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
    have hlin : adicMahlerApproxLin p ℤ_[p] f M F =
        ∑ n ∈ Finset.range M, PadicInt.mahlerEquiv ℤ_[p] f n * F.coeff n := rfl
    rw [hlin]
    exact Ideal.mem_span_singleton.mpr hdiv
  simpa [sub_add_sub_cancel] using (IsLocalRing.maximalIdeal ℤ_[p] ^ e).add_mem hA hB

/-- `PaperLib.SerreTate.adicMahlerEval` sends `(1 + t) ^ a` (`a : ℤ_[p]`) to `algebraMap ℤ_[p] W (f
a)`. -/
@[simp, grind =]
theorem adicMahlerEval_binomialSeries {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (a : ℤ_[p])
    (f : C(ℤ_[p], ℤ_[p])) :
    adicMahlerEval p I hpI (PowerSeries.binomialSeries W a) f = algebraMap ℤ_[p] W (f a) := by
  have hp_mem := padicInt_p_mem_maxIdeal p
  have hle := padicInt_maxIdeal_le_comap hpI
  have hmap : PowerSeries.map (algebraMap ℤ_[p] W) (PowerSeries.binomialSeries ℤ_[p] a) =
      PowerSeries.binomialSeries W a := by
    ext n
    simp [PowerSeries.binomialSeries_coeff, Algebra.smul_def]
  rw [← hmap, ← map_adicMahlerEval hp_mem hpI (algebraMap ℤ_[p] W) hle,
    adicMahlerEval_padicInt_eq hp_mem, serreTateMeasure_binomialSeries, dirac_apply]

private theorem trunc_toPowerSeries_eq_sum' (K : ℕ) {S : Type*} [CommRing S] (G : S⟦X⟧) :
    (PowerSeries.trunc K G : S⟦X⟧) =
      ∑ m ∈ Finset.range K, C (G.coeff m) * (X : S⟦X⟧) ^ m := by
  ext n
  rw [map_sum, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  simp only [coeff_C_mul_X_pow]
  simp [Finset.sum_ite_eq]

private theorem iterate_torusTheta_sum {R : Type*} [CommSemiring R] (k : ℕ) (S : Finset ℕ)
    (g : ℕ → R⟦X⟧) :
    (torusTheta R)^[k] (∑ r ∈ S, g r) = ∑ r ∈ S, (torusTheta R)^[k] (g r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Function.iterate_succ_apply']

private theorem iterate_torusTheta_smul {R : Type*} [CommSemiring R] (k : ℕ) (w : R) (G : R⟦X⟧) :
    (torusTheta R)^[k] (w • G) = w • (torusTheta R)^[k] G := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, Function.iterate_succ_apply']

private theorem iterate_torusTheta_add {R : Type*} [CommSemiring R] (k : ℕ) (A B : R⟦X⟧) :
    (torusTheta R)^[k] (A + B) = (torusTheta R)^[k] A + (torusTheta R)^[k] B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- **Moment evaluation over `(W, I)`**: integrating `x ^ k` via `PaperLib.SerreTate.adicMahlerEval`
equals `(ϑ^[k] F)(0)`. -/
@[simp, grind =]
theorem adicMahlerEval_pow_eq_constantCoeff_iterate_torusTheta {W : Type*} [CommRing W]
    [Algebra ℤ_[p] W] {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧)
    (k : ℕ) :
    adicMahlerEval p I hpI F (ContinuousMap.id ℤ_[p] ^ k) =
      PowerSeries.constantCoeff ((torusTheta W)^[k] F) := by
  have hp_mem := padicInt_p_mem_maxIdeal p
  have hle := padicInt_maxIdeal_le_comap hpI
  refine eq_of_sub_mem_pow I fun e ↦ ?_
  let K : ℕ := max (k + 1) (mahlerCutoff p (ContinuousMap.id ℤ_[p] ^ k) e)
  have htrunc :
      adicMahlerEval p I hpI (PowerSeries.trunc K F : W⟦X⟧) (ContinuousMap.id ℤ_[p] ^ k) =
        PowerSeries.constantCoeff ((torusTheta W)^[k] (PowerSeries.trunc K F : W⟦X⟧)) := by
    rw [trunc_toPowerSeries_eq_sum']
    simp only [map_sum, LinearMap.sum_apply, ← PowerSeries.smul_eq_C_mul, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    rw [iterate_torusTheta_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [iterate_torusTheta_smul, Algebra.smul_def, algebraMap_eq, map_mul, constantCoeff_C]
    congr 1
    have hXm : PowerSeries.map (algebraMap ℤ_[p] W) (X ^ m : ℤ_[p]⟦X⟧) = (X : W⟦X⟧) ^ m := by
      rw [map_pow, PowerSeries.map_X]
    rw [← hXm, ← map_adicMahlerEval hp_mem hpI (algebraMap ℤ_[p] W) hle,
      adicMahlerEval_padicInt_eq hp_mem, serreTateMeasure_moment_eq_constantCoeff,
      ← map_iterate_torusTheta,
      ← coeff_zero_eq_constantCoeff_apply (PowerSeries.map (algebraMap ℤ_[p] W) _),
      coeff_map, coeff_zero_eq_constantCoeff_apply]
  have htail_coeff : ∀ m < K, coeff m (F - (PowerSeries.trunc K F : W⟦X⟧)) = 0 := by
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hm]
  have htail_lhs : adicMahlerEval p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))
      (ContinuousMap.id ℤ_[p] ^ k) ∈ I ^ e := by
    have hK : mahlerCutoff p (ContinuousMap.id ℤ_[p] ^ k) e ≤ K := le_max_right _ _
    have hmem := adicMahlerEvalAtFun_sub_approx_mem_pow p hpI
      (F - (PowerSeries.trunc K F : W⟦X⟧)) (ContinuousMap.id ℤ_[p] ^ k) e K hK
    have hzero : adicMahlerApproxLin p W (ContinuousMap.id ℤ_[p] ^ k) K
        (F - (PowerSeries.trunc K F : W⟦X⟧)) = 0 := by
      simp only [adicMahlerApproxLin, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [htail_coeff m (Finset.mem_range.mp hm), mul_zero]
    rwa [hzero, sub_zero] at hmem
  have htail_rhs : PowerSeries.constantCoeff
      ((torusTheta W)^[k] (F - (PowerSeries.trunc K F : W⟦X⟧))) = 0 := by
    rw [constantCoeff_iterate_torusTheta]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjK : j < K := lt_of_lt_of_le (Finset.mem_range.mp hj) (le_max_left _ _)
    rw [htail_coeff j hjK, mul_zero]
  have hsplit : F = (F - (PowerSeries.trunc K F : W⟦X⟧)) + (PowerSeries.trunc K F : W⟦X⟧) := by
    ring
  have hdiff :
      adicMahlerEval p I hpI F (ContinuousMap.id ℤ_[p] ^ k) -
          PowerSeries.constantCoeff ((torusTheta W)^[k] F) =
        adicMahlerEval p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))
          (ContinuousMap.id ℤ_[p] ^ k) := by
    conv_lhs =>
      rw [hsplit, map_add, LinearMap.add_apply, htrunc, iterate_torusTheta_add, map_add,
        htail_rhs, zero_add]
    ring
  rwa [hdiff]

omit hp in
private theorem coeff_serreTateVp_mem_pow {W : Type*} [CommRing W] {I : Ideal W}
    {G : W⟦X⟧} {n e : ℕ} (hG : ∀ d ≤ n, G.coeff d ∈ I ^ e) :
    coeff n (serreTateVp W p G) ∈ I ^ e := by
  have hsplit : G = (G - (PowerSeries.trunc (n + 1) G : W⟦X⟧)) +
      (PowerSeries.trunc (n + 1) G : W⟦X⟧) := by ring
  have htail : coeff n (serreTateVp W p (G - (PowerSeries.trunc (n + 1) G : W⟦X⟧))) = 0 := by
    refine coeff_lt_serreTateVp_eq_zero p (fun d hd ↦ ?_) (Nat.lt_succ_self n)
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hd]
  rw [hsplit, map_add, map_add, htail, zero_add, trunc_toPowerSeries_eq_sum']
  simp only [map_sum, ← PowerSeries.smul_eq_C_mul, map_smul, smul_eq_mul]
  refine Ideal.sum_mem (I ^ e) fun d hd ↦ ?_
  exact Ideal.mul_mem_right _ (I ^ e) (hG d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)))

private theorem coeff_serreTateUp_mem_pow_of_lt {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) {H : W⟦X⟧} {d e K N : ℕ}
    (hNK : N ≤ K)
    (hN : ∀ M, N ≤ M →
      coeff d (serreTateUp p I hpI H) ≡
        ∑ m ∈ Finset.range M,
          H.coeff m * algebraMap ℤ_[p] W (coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)))
        [SMOD (I ^ e • (⊤ : Submodule W W))])
    (hH : ∀ m < K, H.coeff m = 0) :
    coeff d (serreTateUp p I hpI H) ∈ I ^ e := by
  have hs := hN K hNK
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hs
  have hsum : (∑ m ∈ Finset.range K,
      H.coeff m * algebraMap ℤ_[p] W (coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)))) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [hH m (Finset.mem_range.mp hm), zero_mul]
  rwa [hsum, sub_zero] at hs

/-- Over any `(W, I)`, `PaperLib.SerreTate.adicMahlerEval` of a `p`-depleted series vanishes on
every
continuous function vanishing on `ℤ_[p]ˣ`. -/
theorem adicMahlerEval_pDeplete_eq_zero_of_vanish_units {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧)
    {f : C(ℤ_[p], ℤ_[p])} (hf : ∀ u : ℤ_[p]ˣ, f (u : ℤ_[p]) = 0) :
    adicMahlerEval p I hpI (pDeplete p I hpI F) f = 0 := by
  have hp_mem := padicInt_p_mem_maxIdeal p
  have hle := padicInt_maxIdeal_le_comap hpI
  refine eq_of_sub_mem_pow I fun e ↦ ?_
  rw [sub_zero]
  have hup_exists : ∀ d, ∃ N : ℕ, ∀ (G : W⟦X⟧) (M : ℕ), N ≤ M →
      coeff d (serreTateUp p I hpI G) ≡
        ∑ m ∈ Finset.range M,
          G.coeff m * algebraMap ℤ_[p] W (coeff d (TauCeti.psiSeries p (X ^ m : ℤ_[p]⟦X⟧)))
        [SMOD (I ^ e • (⊤ : Submodule W W))] := fun d ↦
    let ⟨N, hN⟩ := serreTateUp_smodEq_eventually (p := p) d e
    ⟨N, fun G M hM ↦ hN hpI G M hM⟩
  choose upN hupN using hup_exists
  let M : ℕ := mahlerCutoff p f e
  let K : ℕ := M + ∑ d ∈ Finset.range M, upN d
  have hMK : M ≤ K := Nat.le_add_right _ _
  have hupK : ∀ d < M, upN d ≤ K := fun d hd ↦
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hd))
      (Nat.le_add_left _ M)
  have htrunc :
      adicMahlerEval p I hpI (pDeplete p I hpI (PowerSeries.trunc K F : W⟦X⟧)) f = 0 := by
    rw [trunc_toPowerSeries_eq_sum']
    simp only [map_sum, LinearMap.sum_apply, ← PowerSeries.smul_eq_C_mul, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hXm : PowerSeries.map (algebraMap ℤ_[p] W) (X ^ m : ℤ_[p]⟦X⟧) = (X : W⟦X⟧) ^ m := by
      rw [map_pow, PowerSeries.map_X]
    rw [← hXm, ← map_pDeplete hp_mem hpI (algebraMap ℤ_[p] W) hle,
      ← map_adicMahlerEval hp_mem hpI (algebraMap ℤ_[p] W) hle,
      adicMahlerEval_padicInt_eq hp_mem,
      serreTateMeasure_pDeplete_eq_zero_of_vanish_units hp_mem _ hf, map_zero, mul_zero]
  have htail_coeff : ∀ m < K, coeff m (F - (PowerSeries.trunc K F : W⟦X⟧)) = 0 := by
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hm]
  have htail_dep : ∀ n < M,
      coeff n (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))) ∈ I ^ e := by
    intro n hn
    rw [pDeplete_apply, map_sub, htail_coeff n (lt_of_lt_of_le hn hMK), zero_sub, neg_mem_iff]
    refine coeff_serreTateVp_mem_pow (I := I) fun d hd ↦ ?_
    exact coeff_serreTateUp_mem_pow_of_lt hpI (hupK d (lt_of_le_of_lt hd hn)) (hupN d _)
      htail_coeff
  have happrox : adicMahlerApproxLin p W f M
      (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))) ∈ I ^ e := by
    simp only [adicMahlerApproxLin, LinearMap.coe_mk, AddHom.coe_mk]
    refine Ideal.sum_mem (I ^ e) fun n hn ↦ ?_
    exact Ideal.mul_mem_left (I ^ e) _ (htail_dep n (Finset.mem_range.mp hn))
  have htail_eval : adicMahlerEval p I hpI
      (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))) f ∈ I ^ e := by
    have hsub := adicMahlerEvalAtFun_sub_approx_mem_pow p hpI
      (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))) f e M le_rfl
    simpa [adicMahlerEval, sub_add_cancel] using (I ^ e).add_mem hsub happrox
  have hsplit : F = (F - (PowerSeries.trunc K F : W⟦X⟧)) + (PowerSeries.trunc K F : W⟦X⟧) := by
    ring
  have heq :
      adicMahlerEval p I hpI (pDeplete p I hpI F) f =
        adicMahlerEval p I hpI (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))) f := by
    conv_lhs => rw [hsplit, map_add, map_add, LinearMap.add_apply, htrunc, add_zero]
  rwa [heq]

end AdicMahler

section WittAdicMahler

/-- Specialization of `PaperLib.SerreTate.adicMahlerEval` to Witt vectors `WittVector p k` over any
perfect ring `k` of characteristic `p`. -/
def adicMahlerEvalWitt (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [PerfectRing k p] :
    (WittVector p k)⟦X⟧ →ₗ[WittVector p k] (C(ℤ_[p], ℤ_[p]) →ₗ[ℤ_[p]] WittVector p k) :=
  adicMahlerEval p (Ideal.span {(p : WittVector p k)}) (Ideal.subset_span rfl)

/-- Moment evaluation for `PaperLib.SerreTate.adicMahlerEvalWitt`. -/
@[simp, grind =]
theorem adicMahlerEvalWitt_pow_eq_constantCoeff_iterate_torusTheta (p : ℕ) [Fact p.Prime]
    (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p] (F : (WittVector p k)⟦X⟧)
    (n : ℕ) :
    adicMahlerEvalWitt p k F (ContinuousMap.id ℤ_[p] ^ n) =
      PowerSeries.constantCoeff ((torusTheta (WittVector p k))^[n] F) :=
  adicMahlerEval_pow_eq_constantCoeff_iterate_torusTheta (Ideal.subset_span rfl) F n

end WittAdicMahler

section KummerCongruences

variable {p : ℕ} [hp : Fact p.Prime]

/-- For any `p`-adic unit `u : ℤ_[p]ˣ` and weights `k₁ ≡ k₂ [MOD φ(p^m)]`,
`(p : ℤ_[p]) ^ m ∣ u ^ k₁ - u ^ k₂`. -/
theorem pow_sub_pow_dvd_of_modEq_totient {m k₁ k₂ : ℕ}
    (hmod : k₁ ≡ k₂ [MOD (p ^ m).totient]) (u : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ^ m ∣ (u : ℤ_[p]) ^ k₁ - (u : ℤ_[p]) ^ k₂ := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · rw [← neg_sub]
    exact dvd_neg.mpr (this hmod.symm (Nat.le_of_not_ge hle))
  obtain ⟨q, rfl⟩ : ∃ q, k₂ = k₁ + (p ^ m).totient * q :=
    ⟨(k₂ - k₁) / (p ^ m).totient, (Nat.add_sub_of_le hle).symm.trans
      (by rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hle).mp hmod)])⟩
  have hmem : u ^ ((p ^ m).totient * q) ∈ TauCeti.unitsPrincipal p m := by
    rw [TauCeti.mem_unitsPrincipal_iff_toZModPow, Units.val_pow_eq_pow_val, map_pow]
    let v : (ZMod (p ^ m))ˣ := u.map (PadicInt.toZModPow m).toMonoidHom
    have hv : (v : ZMod (p ^ m)) = PadicInt.toZModPow m (u : ℤ_[p]) := rfl
    rw [← hv, pow_mul, ← Units.val_pow_eq_pow_val, ← ZMod.card_units_eq_totient,
      pow_card_eq_one, Units.val_one, one_pow]
  rw [TauCeti.mem_unitsPrincipal_iff] at hmem
  have hsub : (u : ℤ_[p]) ^ k₁ - (u : ℤ_[p]) ^ (k₁ + (p ^ m).totient * q) =
      -(u : ℤ_[p]) ^ k₁ * (((u ^ ((p ^ m).totient * q) : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
    rw [Units.val_pow_eq_pow_val, pow_add]
    ring
  rw [hsub]
  exact dvd_mul_of_dvd_right hmem _

/-- For `1 ≤ m` and `k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]`, `(p : ℤ_[p]) ^ m ∣ u ^ k₁ - u ^ k₂`
for every `p`-adic unit `u : ℤ_[p]ˣ`. -/
theorem pow_sub_pow_dvd_of_modEq {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hmod : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) (u : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ^ m ∣ (u : ℤ_[p]) ^ k₁ - (u : ℤ_[p]) ^ k₂ := by
  have htot : (p ^ m).totient = (p - 1) * p ^ (m - 1) := by
    rw [Nat.totient_prime_pow hp.out hm, mul_comm]
  exact pow_sub_pow_dvd_of_modEq_totient (htot ▸ hmod) u

/-- For any `x : ℤ_[p]` (unit or non-unit), if `1 ≤ m`, `m ≤ k₁`, `m ≤ k₂`, and
`k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]`, then `(p : ℤ_[p]) ^ m ∣ x ^ k₁ - x ^ k₂`. -/
theorem padicInt_pow_sub_pow_dvd_of_le_of_modEq {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hk₁ : m ≤ k₁) (hk₂ : m ≤ k₂) (hmod : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)])
    (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ m ∣ x ^ k₁ - x ^ k₂ := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    exact pow_sub_pow_dvd_of_modEq hm hmod u
  · have hdvd : (p : ℤ_[p]) ∣ x := PadicInt.not_isUnit_iff_dvd.mp hx
    exact dvd_sub
      (dvd_trans (pow_dvd_pow (p : ℤ_[p]) hk₁) (pow_dvd_pow_of_dvd hdvd k₁))
      (dvd_trans (pow_dvd_pow (p : ℤ_[p]) hk₂) (pow_dvd_pow_of_dvd hdvd k₂))

/-- **Kummer congruence for `p`-depleted series over `ℤ_[p]`**: for every `F : ℤ_[p]⟦X⟧`,
`1 ≤ m`, and `k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]`,
`(p : ℤ_[p]) ^ m ∣ (ϑ^[k₁] F^[p])(0) - (ϑ^[k₂] F^[p])(0)`. -/
theorem kummer_congruence_pDeplete_padicInt
    (hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (F : ℤ_[p]⟦X⟧)
    {m k₁ k₂ : ℕ} (hm : 1 ≤ m) (hmod : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) :
    (p : ℤ_[p]) ^ m ∣
      PowerSeries.constantCoeff
          ((torusTheta ℤ_[p])^[k₁] (pDeplete p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F)) -
        PowerSeries.constantCoeff
          ((torusTheta ℤ_[p])^[k₂] (pDeplete p (IsLocalRing.maximalIdeal ℤ_[p]) hp_mem F)) := by
  rw [← serreTateUnitMeasure_moment_eq_constantCoeff hp_mem F k₁,
    ← serreTateUnitMeasure_moment_eq_constantCoeff hp_mem F k₂, ← map_sub]
  refine Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mp ?_)
  refine AbstractMeasure.norm_apply_le_of_forall_norm_le (serreTateUnitMeasure F) fun u ↦ ?_
  change ‖(PadicInt.unitsPowCharacter p k₁ : C(ℤ_[p]ˣ, ℤ_[p])) u -
      (PadicInt.unitsPowCharacter p k₂ : C(ℤ_[p]ˣ, ℤ_[p])) u‖ ≤ (p : ℝ) ^ (-m : ℤ)
  simp [PadicInt.unitsPowCharacter_apply]
  simpa using (PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr
    (Ideal.mem_span_singleton.mpr (pow_sub_pow_dvd_of_modEq hm hmod u))

/-- **Unconditional Kummer congruence over `ℤ_[p]`** (without `p`-depletion, assuming
`m ≤ k₁, k₂`): for `1 ≤ m` and `k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]`,
`(p : ℤ_[p]) ^ m ∣ (ϑ^[k₁] F)(0) - (ϑ^[k₂] F)(0)`. -/
theorem kummer_congruence_padicInt_of_le (F : ℤ_[p]⟦X⟧) {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hk₁ : m ≤ k₁) (hk₂ : m ≤ k₂) (hmod : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) :
    (p : ℤ_[p]) ^ m ∣
      PowerSeries.constantCoeff ((torusTheta ℤ_[p])^[k₁] F) -
        PowerSeries.constantCoeff ((torusTheta ℤ_[p])^[k₂] F) := by
  rw [← serreTateMeasure_moment_eq_constantCoeff k₁ F,
    ← serreTateMeasure_moment_eq_constantCoeff k₂ F, ← map_sub]
  refine Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mp ?_)
  refine AbstractMeasure.norm_apply_le_of_forall_norm_le (serreTateMeasure F) fun x ↦ ?_
  simp only [ContinuousMap.sub_apply, ContinuousMap.pow_apply, ContinuousMap.id_apply]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr
    (Ideal.mem_span_singleton.mpr (padicInt_pow_sub_pow_dvd_of_le_of_modEq hm hk₁ hk₂ hmod x))

private theorem constantCoeff_iterate_torusTheta_mem_pow {W : Type*} [CommRing W] {I : Ideal W}
    (k m : ℕ) {G : W⟦X⟧} (hG : ∀ j ≤ k, G.coeff j ∈ I ^ m) :
    PowerSeries.constantCoeff ((torusTheta W)^[k] G) ∈ I ^ m := by
  rw [constantCoeff_iterate_torusTheta]
  refine Ideal.sum_mem (I ^ m) fun j hj ↦ ?_
  exact Ideal.mul_mem_left (I ^ m) _ (hG j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- **Kummer congruence for `p`-depleted series over any `(W, I)`**:
if `(W, I)` is an `I`-adically complete `ℤ_[p]`-algebra with `(p : W) ∈ I`, then for every
`F : W⟦X⟧`, `1 ≤ m`, and `k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]`,
`(ϑ^[k₁] F^[p])(0) - (ϑ^[k₂] F^[p])(0) ∈ I ^ m`. -/
theorem kummer_congruence_pDeplete {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} [IsAdicComplete I W] (hpI : (p : W) ∈ I) (F : W⟦X⟧)
    {m k₁ k₂ : ℕ} (hm : 1 ≤ m) (hmod : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) :
    PowerSeries.constantCoeff ((torusTheta W)^[k₁] (pDeplete p I hpI F)) -
        PowerSeries.constantCoeff ((torusTheta W)^[k₂] (pDeplete p I hpI F)) ∈ I ^ m := by
  have hp_mem := padicInt_p_mem_maxIdeal p
  have hle := padicInt_maxIdeal_le_comap hpI
  have hup_exists : ∀ d, ∃ N : ℕ, ∀ (G : W⟦X⟧) (M : ℕ), N ≤ M →
      coeff d (serreTateUp p I hpI G) ≡
        ∑ r ∈ Finset.range M,
          G.coeff r * algebraMap ℤ_[p] W (coeff d (TauCeti.psiSeries p (X ^ r : ℤ_[p]⟦X⟧)))
        [SMOD (I ^ m • (⊤ : Submodule W W))] := fun d ↦
    let ⟨N, hN⟩ := serreTateUp_smodEq_eventually (p := p) d m
    ⟨N, fun G M hM ↦ hN hpI G M hM⟩
  choose upN hupN using hup_exists
  let N0 : ℕ := max k₁ k₂ + 1
  let K : ℕ := N0 + ∑ d ∈ Finset.range N0, upN d
  have hNK : N0 ≤ K := Nat.le_add_right _ _
  have hupK : ∀ d < N0, upN d ≤ K := fun d hd ↦
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hd))
      (Nat.le_add_left _ N0)
  have htail_coeff : ∀ j < K, coeff j (F - (PowerSeries.trunc K F : W⟦X⟧)) = 0 := by
    intro j hj
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hj]
  have htail_dep : ∀ n ≤ max k₁ k₂,
      coeff n (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))) ∈ I ^ m := by
    intro n hn
    have hnK : n < K := lt_of_lt_of_le (Nat.lt_succ_iff.mpr hn) hNK
    rw [pDeplete_apply, map_sub, htail_coeff n hnK, zero_sub, neg_mem_iff]
    refine coeff_serreTateVp_mem_pow (I := I) fun d hd ↦ ?_
    exact coeff_serreTateUp_mem_pow_of_lt hpI
      (hupK d (Nat.lt_succ_iff.mpr (le_trans hd hn))) (hupN d _) htail_coeff
  have htail1 : PowerSeries.constantCoeff
      ((torusTheta W)^[k₁] (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧)))) ∈ I ^ m :=
    constantCoeff_iterate_torusTheta_mem_pow k₁ m fun j hj ↦
      htail_dep j (le_trans hj (le_max_left _ _))
  have htail2 : PowerSeries.constantCoeff
      ((torusTheta W)^[k₂] (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧)))) ∈ I ^ m :=
    constantCoeff_iterate_torusTheta_mem_pow k₂ m fun j hj ↦
      htail_dep j (le_trans hj (le_max_right _ _))
  have htrunc :
      PowerSeries.constantCoeff
          ((torusTheta W)^[k₁] (pDeplete p I hpI (PowerSeries.trunc K F : W⟦X⟧))) -
        PowerSeries.constantCoeff
          ((torusTheta W)^[k₂] (pDeplete p I hpI (PowerSeries.trunc K F : W⟦X⟧))) ∈ I ^ m := by
    rw [trunc_toPowerSeries_eq_sum']
    simp only [map_sum, ← PowerSeries.smul_eq_C_mul, map_smul]
    rw [iterate_torusTheta_sum, iterate_torusTheta_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem (I ^ m) fun r _ ↦ ?_
    rw [iterate_torusTheta_smul, iterate_torusTheta_smul, Algebra.smul_def, Algebra.smul_def,
      algebraMap_eq, map_mul, map_mul, constantCoeff_C, ← mul_sub]
    refine Ideal.mul_mem_left (I ^ m) _ ?_
    have hXr : PowerSeries.map (algebraMap ℤ_[p] W) (X ^ r : ℤ_[p]⟦X⟧) = (X : W⟦X⟧) ^ r := by
      rw [map_pow, PowerSeries.map_X]
    rw [← hXr, ← map_pDeplete hp_mem hpI (algebraMap ℤ_[p] W) hle,
      ← map_iterate_torusTheta, ← map_iterate_torusTheta,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_map, coeff_map, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      ← map_sub]
    obtain ⟨z, hz⟩ := kummer_congruence_pDeplete_padicInt hp_mem (X ^ r : ℤ_[p]⟦X⟧) hm hmod
    rw [hz, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ (I ^ m) (Ideal.pow_mem_pow hpI m)
  have hsplit : F = (F - (PowerSeries.trunc K F : W⟦X⟧)) + (PowerSeries.trunc K F : W⟦X⟧) := by
    ring
  have hdecomp :
      PowerSeries.constantCoeff ((torusTheta W)^[k₁] (pDeplete p I hpI F)) -
          PowerSeries.constantCoeff ((torusTheta W)^[k₂] (pDeplete p I hpI F)) =
        (PowerSeries.constantCoeff
            ((torusTheta W)^[k₁] (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧)))) -
          PowerSeries.constantCoeff
            ((torusTheta W)^[k₂] (pDeplete p I hpI (F - (PowerSeries.trunc K F : W⟦X⟧))))) +
        (PowerSeries.constantCoeff
            ((torusTheta W)^[k₁] (pDeplete p I hpI (PowerSeries.trunc K F : W⟦X⟧))) -
          PowerSeries.constantCoeff
            ((torusTheta W)^[k₂] (pDeplete p I hpI (PowerSeries.trunc K F : W⟦X⟧)))) := by
    conv_lhs =>
      rw [hsplit, map_add, iterate_torusTheta_add, iterate_torusTheta_add, map_add, map_add]
    ring
  rw [hdecomp]
  exact (I ^ m).add_mem ((I ^ m).sub_mem htail1 htail2) htrunc

/-- **Unconditional Kummer congruence over `(W, I)`** (without `p`-depletion, assuming
`m ≤ k₁, k₂`): `(ϑ^[k₁] F)(0) - (ϑ^[k₂] F)(0) ∈ I ^ m`. -/
theorem kummer_congruence_of_le {W : Type*} [CommRing W] [Algebra ℤ_[p] W]
    {I : Ideal W} (hpI : (p : W) ∈ I) (F : W⟦X⟧)
    {m k₁ k₂ : ℕ} (hm : 1 ≤ m) (hk₁ : m ≤ k₁) (hk₂ : m ≤ k₂)
    (hmod : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) :
    PowerSeries.constantCoeff ((torusTheta W)^[k₁] F) -
        PowerSeries.constantCoeff ((torusTheta W)^[k₂] F) ∈ I ^ m := by
  have hp_mem := padicInt_p_mem_maxIdeal p
  have hle := padicInt_maxIdeal_le_comap hpI
  let K : ℕ := max k₁ k₂ + 1
  have htail_coeff : ∀ j < K, coeff j (F - (PowerSeries.trunc K F : W⟦X⟧)) = 0 := by
    intro j hj
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hj]
  have htail1 : PowerSeries.constantCoeff
      ((torusTheta W)^[k₁] (F - (PowerSeries.trunc K F : W⟦X⟧))) = 0 := by
    rw [constantCoeff_iterate_torusTheta]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [htail_coeff j
      (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ (le_max_left _ _))), mul_zero]
  have htail2 : PowerSeries.constantCoeff
      ((torusTheta W)^[k₂] (F - (PowerSeries.trunc K F : W⟦X⟧))) = 0 := by
    rw [constantCoeff_iterate_torusTheta]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [htail_coeff j
      (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ (le_max_right _ _))), mul_zero]
  have htrunc :
      PowerSeries.constantCoeff ((torusTheta W)^[k₁] (PowerSeries.trunc K F : W⟦X⟧)) -
        PowerSeries.constantCoeff ((torusTheta W)^[k₂] (PowerSeries.trunc K F : W⟦X⟧)) ∈
        I ^ m := by
    rw [trunc_toPowerSeries_eq_sum']
    simp only [← PowerSeries.smul_eq_C_mul]
    rw [iterate_torusTheta_sum, iterate_torusTheta_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem (I ^ m) fun r _ ↦ ?_
    rw [iterate_torusTheta_smul, iterate_torusTheta_smul, Algebra.smul_def, Algebra.smul_def,
      algebraMap_eq, map_mul, map_mul, constantCoeff_C, ← mul_sub]
    refine Ideal.mul_mem_left (I ^ m) _ ?_
    have hXr : PowerSeries.map (algebraMap ℤ_[p] W) (X ^ r : ℤ_[p]⟦X⟧) = (X : W⟦X⟧) ^ r := by
      rw [map_pow, PowerSeries.map_X]
    rw [← hXr, ← map_iterate_torusTheta, ← map_iterate_torusTheta,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_map, coeff_map, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      ← map_sub]
    obtain ⟨z, hz⟩ := kummer_congruence_padicInt_of_le (X ^ r : ℤ_[p]⟦X⟧) hm hk₁ hk₂ hmod
    rw [hz, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ (I ^ m) (Ideal.pow_mem_pow hpI m)
  have hsplit : F = (F - (PowerSeries.trunc K F : W⟦X⟧)) + (PowerSeries.trunc K F : W⟦X⟧) := by
    ring
  have hdecomp :
      PowerSeries.constantCoeff ((torusTheta W)^[k₁] F) -
          PowerSeries.constantCoeff ((torusTheta W)^[k₂] F) =
        PowerSeries.constantCoeff ((torusTheta W)^[k₁] (PowerSeries.trunc K F : W⟦X⟧)) -
          PowerSeries.constantCoeff ((torusTheta W)^[k₂] (PowerSeries.trunc K F : W⟦X⟧)) := by
    conv_lhs =>
      rw [hsplit, iterate_torusTheta_add, iterate_torusTheta_add, map_add, map_add,
        htail1, htail2, zero_add, zero_add]
  rwa [hdecomp]

end KummerCongruences

section WittKummer

/-- **Kummer congruence over Witt vectors `WittVector p k`**: for every perfect
`𝔽_p`-algebra `k`, `F : (WittVector p k)⟦X⟧`, `1 ≤ m`, and
`k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]`,
`(p : WittVector p k) ^ m ∣ (ϑ^[k₁] (pDepleteWitt p k F))(0) - (ϑ^[k₂] (pDepleteWitt p k F))(0)`. -/
theorem kummer_congruence_pDepleteWitt (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] [PerfectRing k p] (F : (WittVector p k)⟦X⟧) {m k₁ k₂ : ℕ} (hm : 1 ≤ m)
    (hmod : k₁ ≡ k₂ [MOD (p - 1) * p ^ (m - 1)]) :
    (p : WittVector p k) ^ m ∣
      PowerSeries.constantCoeff ((torusTheta (WittVector p k))^[k₁] (pDepleteWitt p k F)) -
        PowerSeries.constantCoeff ((torusTheta (WittVector p k))^[k₂] (pDepleteWitt p k F)) := by
  have hmem := kummer_congruence_pDeplete (p := p) (W := WittVector p k)
    (I := Ideal.span {(p : WittVector p k)}) (Ideal.subset_span rfl) F hm hmod
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  rwa [pDepleteWitt_def]

end WittKummer

section Witnesses

/-- **Mandatory non-vacuity witness 1**: over `ℤ_[5]`, for the unit `a = 2 ∈ ℤ_[5]ˣ`, the
binomial character series `(1 + t)^a` has `U_5((1 + t)^a) = 0`, is fixed by `pDeplete`, maps
to `dirac ℤ_[5] a` under both `serreTateMeasure` and `serreTateUnitMeasure`, and realizes
moments `a ^ k`. -/
private theorem binomial_unit_dirac_witness :
    let _inst : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hp5 : (5 : ℤ_[5]) ∈ IsLocalRing.maximalIdeal ℤ_[5] :=
      (PadicInt.maximalIdeal_eq_span_p (p := 5)) ▸ Ideal.mem_span_singleton_self _
    let a : ℤ_[5]ˣ := (PadicInt.isUnit_natCast_iff.mpr (by decide) : IsUnit (2 : ℤ_[5])).unit
    let F : ℤ_[5]⟦X⟧ := PowerSeries.binomialSeries ℤ_[5] (a : ℤ_[5])
    serreTateUp 5 (IsLocalRing.maximalIdeal ℤ_[5]) hp5 F = 0 ∧
      pDeplete 5 (IsLocalRing.maximalIdeal ℤ_[5]) hp5 F = F ∧
      serreTateUnitMeasure F = AbstractMeasure.dirac ℤ_[5] a ∧
      (∀ k : ℕ, serreTateUnitMeasure F (PadicInt.unitsPowCharacter 5 k) = (a : ℤ_[5]) ^ k) := by
  intro _inst hp5 a F
  have hndvd : ¬ (5 : ℤ_[5]) ∣ (a : ℤ_[5]) :=
    mt PadicInt.not_isUnit_iff_dvd.mpr (not_not.mpr a.isUnit)
  have hUp : serreTateUp 5 (IsLocalRing.maximalIdeal ℤ_[5]) hp5 F = 0 :=
    serreTateUp_binomialSeries_of_not_dvd hp5 hndvd
  have hDep : pDeplete 5 (IsLocalRing.maximalIdeal ℤ_[5]) hp5 F = F :=
    pDeplete_binomialSeries_of_not_dvd hp5 hndvd
  refine ⟨hUp, hDep, serreTateUnitMeasure_binomialSeries a, fun k ↦ ?_⟩
  rw [serreTateUnitMeasure_binomialSeries, dirac_apply]
  simp [PadicInt.unitsPowCharacter_apply]

/-- **Mandatory non-vacuity witness 2**: explicit polynomial `F_poly = q^2 + q^3` and rational
geometric series `F_rat = ∑ (3t)^n = (1 - 3t)⁻¹` over `ℤ_[3]`, verifying `U_3 ∘ V_3 = id`,
`ℤ_3ˣ`-support (`restrictMultiples = 0`) of `p`-depletion, Kummer congruences mod `3^2 = 9`
across `1 ≡ 7 [MOD (3 - 1) * 3^1]`, and a negative non-congruence witness showing `q^2` fails
congruence mod `3` across `0 ≢ 1 [MOD 2]`. -/
private theorem poly_rational_kummer_witness :
    let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
    let hp3 : (3 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] :=
      (PadicInt.maximalIdeal_eq_span_p (p := 3)) ▸ Ideal.mem_span_singleton_self _
    let F_poly : ℤ_[3]⟦X⟧ := serreTateQ ℤ_[3] ^ 2 + serreTateQ ℤ_[3] ^ 3
    let F_rat : ℤ_[3]⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ (3 : ℤ_[3]) ^ n
    (1 - PowerSeries.C (3 : ℤ_[3]) * PowerSeries.X) * F_rat = 1 ∧
      serreTateUp 3 (IsLocalRing.maximalIdeal ℤ_[3]) hp3 (serreTateVp ℤ_[3] 3 F_rat) = F_rat ∧
      AbstractMeasure.restrictMultiples
        (serreTateMeasure (pDeplete 3 (IsLocalRing.maximalIdeal ℤ_[3]) hp3 F_poly)) = 0 ∧
      (3 : ℤ_[3]) ^ 2 ∣
        PowerSeries.constantCoeff
            ((torusTheta ℤ_[3])^[1] (pDeplete 3 (IsLocalRing.maximalIdeal ℤ_[3]) hp3 F_rat)) -
          PowerSeries.constantCoeff
            ((torusTheta ℤ_[3])^[7] (pDeplete 3 (IsLocalRing.maximalIdeal ℤ_[3]) hp3 F_rat)) ∧
      ¬ (3 : ℤ_[3]) ∣
        PowerSeries.constantCoeff ((torusTheta ℤ_[3])^[0] (serreTateQ ℤ_[3] ^ 2)) -
          PowerSeries.constantCoeff ((torusTheta ℤ_[3])^[1] (serreTateQ ℤ_[3] ^ 2)) := by
  intro _inst hp3 F_poly F_rat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext n
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp [F_rat]
    · rw [PowerSeries.coeff_succ_X_mul]
      simp [F_rat, pow_succ']
  · exact serreTateUp_serreTateVp hp3 F_rat
  · exact restrictMultiples_serreTateMeasure_pDeplete hp3 F_poly
  · exact kummer_congruence_pDeplete_padicInt hp3 F_rat (m := 2) (k₁ := 1) (k₂ := 7)
      (by decide) (by decide)
  · have h0 : PowerSeries.constantCoeff ((torusTheta ℤ_[3])^[0] (serreTateQ ℤ_[3] ^ 2)) = 1 := by
      simp
    have h1 : PowerSeries.constantCoeff ((torusTheta ℤ_[3])^[1] (serreTateQ ℤ_[3] ^ 2)) = 2 := by
      rw [iterate_torusTheta_serreTateQ_pow, PowerSeries.constantCoeff_smul, map_pow,
        constantCoeff_serreTateQ, one_pow, smul_eq_mul, mul_one]
      norm_num
    rw [h0, h1, show (1 : ℤ_[3]) - (2 : ℤ_[3]) = -(1 : ℤ_[3]) by ring, dvd_neg]
    intro hdvd
    exact PadicInt.p_nonunit (isUnit_of_dvd_one hdvd)

end Witnesses

end PaperLib.SerreTate
