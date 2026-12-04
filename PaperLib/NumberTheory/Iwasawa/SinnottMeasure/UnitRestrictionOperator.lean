module

public import TauCeti.NumberTheory.Padics.Measure.AmiceOperators
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.NumberTheory.Padics.Measure.ReductionModP
public import TauCeti.NumberTheory.Padics.Measure.RootAveraging.Rational
public import TauCeti.NumberTheory.Padics.Measure.Units.Basic

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Measure.Topology.Amice
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Frobenius Substitution, Unit-Restriction Projectors, and Cyclotomic Root Averaging

For a prime $p$, the Cartier decomposition on $D(\mathbb{Z}_p, \mathbb{Z}_p)$ splits every measure
$\mu$ into $\mu|_{p\mathbb{Z}_p} = \varphi(\psi(\mu))$ and $\mu|_{\mathbb{Z}_p^\times} =
(1 - \varphi \circ \psi)(\mu)$. Under the Amice isomorphism $\mathcal{A}$ onto
$\mathbb{Z}_p\llbracket X \rrbracket$, pushforward $\varphi$ along multiplication by $p$ becomes the
$R$-algebra endomorphism `frobSubst p R` sending $F(X) \mapsto F((1 + X)^p - 1)$, transport $\psi$
along division by $p$ on $p\mathbb{Z}_p$ becomes `TauCeti.psiSeries p`, and restriction to
$\mathbb{Z}_p^\times$ becomes the idempotent $\mathbb{Z}_p$-linear projector `unitSeriesProj p`
sending $F \mapsto F - \varphi_p(\psi_p(F))$ (denoted $F^*$ in Sinnott and Lang).

## Main declarations

* `Iwasawa.UnitRestriction.frobSubst`, `Iwasawa.UnitRestriction.hasSubst_one_add_X_pow_sub_one`,
  `Iwasawa.UnitRestriction.frobSubst_X`, `Iwasawa.UnitRestriction.frobSubst_one_add_X`,
  `Iwasawa.UnitRestriction.frobSubst_binomialSeries`,
  `Iwasawa.UnitRestriction.amiceTransform_phiMeasure_eq_frobSubst`,
  `Iwasawa.UnitRestriction.psiSeries_frobSubst`,
  `Iwasawa.UnitRestriction.frobSubst_eq_subst_X_pow`.
* `Iwasawa.UnitRestriction.unitSeriesProj`,
  `Iwasawa.UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj`,
  `Iwasawa.UnitRestriction.coe_unitsMeasureAmiceEquiv_restrictUnits`,
  `Iwasawa.UnitRestriction.unitSeriesProj_idem`,
  `Iwasawa.UnitRestriction.unitSeriesProj_comp_self`,
  `Iwasawa.UnitRestriction.psiSeries_unitSeriesProj`,
  `Iwasawa.UnitRestriction.unitSeriesProj_eq_self_iff`,
  `Iwasawa.UnitRestriction.ker_unitSeriesProj`,
  `Iwasawa.UnitRestriction.range_unitSeriesProj`,
  `Iwasawa.UnitRestriction.isCompl_ker_psiSeries_range_frobSubst`,
  `Iwasawa.UnitRestriction.eq_unitSeriesProj_add_frobSubst_psiSeries`.
* `Iwasawa.UnitRestriction.psiSeries_frobSubst_mul`,
  `Iwasawa.UnitRestriction.unitSeriesProj_frobSubst_mul`,
  `Iwasawa.UnitRestriction.unitSeriesProj_binomialSeries_of_isUnit`,
  `Iwasawa.UnitRestriction.unitSeriesProj_binomialSeries_of_dvd`,
  `Iwasawa.UnitRestriction.unitSeriesProj_one_add_X_pow`.
* `Iwasawa.UnitRestriction.map_toZMod_unitSeriesProj`,
  `Iwasawa.UnitRestriction.map_toZMod_unitSeriesProj_eq_sub_pow`,
  `Iwasawa.UnitRestriction.mul_map_unitSeriesProj_eq_sub_sum_rootTranslation`,
  `Iwasawa.UnitRestriction.mul_map_unitSeriesProj_eq_sub_sum_div`,
  `Iwasawa.UnitRestriction.map_unitSeriesProj_eq_sub_inv_mul_sum_div`.
* `Iwasawa.UnitRestriction.unitSeriesProj_ringInverse_one_sub_C_mul_one_add_X`,
  `Iwasawa.UnitRestriction.unitSeriesProj_inv_one_sub_two_mul_one_add_X_two`,
  `Iwasawa.UnitRestriction.unitSeriesProj_inv_one_sub_two_mul_one_add_X_three`,
  `Iwasawa.UnitRestriction.dyadic_rational_root_averaging_witness`,
  `Iwasawa.UnitRestriction.unitSeriesProj_one_ne_one`,
  `Iwasawa.UnitRestriction.unitSeriesProj_mul_one_add_X_pow_pred`,
  `Iwasawa.UnitRestriction.not_map_mul_unitSeriesProj`,
  `Iwasawa.UnitRestriction.ternary_ker_psiSeries_mul_witness`.

*
  (`\label{sec:iw-unit-restriction}`), S. Lang (1990), *Cyclotomic Fields I and II*, GTM 121,
  Ch. 4 §2–§3, and W. Sinnott (1984), *Invent. Math.* 75, 273–282, §1 & §3:
  * `\label{def:iw-frob-subst}` — `frobSubst`.
  * `\label{lem:iw-frob-subst-basic}` — `hasSubst_one_add_X_pow_sub_one`, `frobSubst_apply`,
    `frobSubst_X`, `frobSubst_C`, `constantCoeff_frobSubst`, `frobSubst_one_add_X`,
    `frobSubst_one_add_X_pow`, `map_frobSubst`, `continuous_frobSubst`.
  * `\label{prop:iw-frob-subst-properties}` — `amiceTransform_phiMeasure_eq_frobSubst`,
    `frobSubst_binomialSeries`, `psiSeries_frobSubst`, `frobSubst_injective`,
    `frobSubst_eq_subst_X_pow`.
  * `\label{def:iw-unit-series-proj}` — `unitSeriesProj`.
  * `\label{prop:iw-unit-proj-amice}` — `unitSeriesProj_apply`,
    `frobSubst_psiSeries_amiceTransform`, `amiceTransform_unitRestriction_eq_unitSeriesProj`,
    `coe_unitsMeasureAmiceEquiv_restrictUnits`, `unitSeriesProj_coe_unitsMeasureAmiceEquiv`,
    `unitsMeasureAmiceEquiv_symm_unitSeriesProj`, `continuous_unitSeriesProj`.
  * `\label{thm:iw-unit-proj-decomposition}` — `eq_unitSeriesProj_add_frobSubst_psiSeries`,
    `psiSeries_unitSeriesProj`, `unitSeriesProj_frobSubst`, `unitSeriesProj_idem`,
    `unitSeriesProj_comp_self`, `unitSeriesProj_eq_self_iff`, `ker_unitSeriesProj`,
    `range_unitSeriesProj`, `isCompl_ker_psiSeries_range_frobSubst`.
  * `\label{prop:iw-unit-proj-generators}` — `psiSeries_frobSubst_mul`,
    `unitSeriesProj_frobSubst_mul`, `unitSeriesProj_binomialSeries_of_isUnit`,
    `unitSeriesProj_binomialSeries_of_not_dvd`, `unitSeriesProj_binomialSeries_of_dvd`,
    `unitSeriesProj_binomialSeries_mul`, `unitSeriesProj_C`, `unitSeriesProj_one`,
    `unitSeriesProj_one_add_X`, `unitSeriesProj_one_add_X_pow`,
    `mahlerDerivation_inverseMahler_eq_unitSeriesProj`,
    `inverseMahler_mahlerDerivation_eq_unitSeriesProj`.
  * `\label{thm:iw-unit-proj-mod-p}` — `map_toZMod_unitSeriesProj`,
    `map_toZMod_unitSeriesProj_eq_sub_pow`.
  * `\label{prop:iw-unit-proj-integral-averaging}` — `mul_map_unitSeriesProj_coe_eq_sub_sum`,
    `mul_map_unitSeriesProj_eq_sub_sum_rootTranslation`,
    `mul_map_unitSeriesProj_eq_sum_sub_rootTranslation`.
  * `\label{thm:iw-unit-proj-rational-averaging}` — `algebraMap_eval₂_rootTranslation_ne_zero`,
    `mul_map_unitSeriesProj_eq_sub_sum_div`, `map_unitSeriesProj_eq_sub_inv_mul_sum_div`.
  * `\label{prop:iw-twisted-geom-witnesses}` — `isUnit_one_sub_pow_prime`,
    `psiSeries_ringInverse_one_sub_C_mul_one_add_X`,
    `unitSeriesProj_ringInverse_one_sub_C_mul_one_add_X`,
    `unitSeriesProj_inv_one_sub_two_mul_one_add_X_two`,
    `unitSeriesProj_inv_one_sub_two_mul_one_add_X_three`,
    `dyadic_rational_root_averaging_witness`.
  * `\label{thm:iw-unit-proj-non-multiplicative}` — `unitSeriesProj_one_ne_one`,
    `unitSeriesProj_mul_one_add_X_pow_pred`, `not_map_mul_unitSeriesProj`,
    `ternary_ker_psiSeries_mul_witness`.
-/

@[expose] public section

open PowerSeries
open scoped AbstractMeasure PowerSeries.WithPiTopology

namespace Iwasawa.UnitRestriction

/-! ### 1. The Frobenius Substitution Operator on Formal Power Series -/

section FrobSubst

private lemma constantCoeff_one_add_X_pow_sub_one_eq_zero (p : ℕ) (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff ((1 + X : R⟦X⟧) ^ p - 1) = 0 := by
  rw [map_sub, map_pow, map_add, map_one, constantCoeff_X, add_zero, one_pow, sub_self]

/-- `(1 + X)^p - 1` has zero constant coefficient and is admissible for formal substitution. -/
theorem hasSubst_one_add_X_pow_sub_one (p : ℕ) [NeZero p] (R : Type*) [CommRing R] :
    PowerSeries.HasSubst ((1 + X : R⟦X⟧) ^ p - 1) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  calc
    PowerSeries.constantCoeff ((1 + X : R⟦X⟧) ^ p - 1)
        = (1 + (0 : R) ^ p) ^ p - 1 := by
          rw [zero_pow (NeZero.ne p), map_sub, map_pow, map_add, map_one, constantCoeff_X]
    _ = 0 := by rw [zero_pow (NeZero.ne p), add_zero, one_pow, sub_self]

/-- The Frobenius substitution $R$-algebra endomorphism $F(X) \mapsto F((1 + X)^p - 1)$. -/
noncomputable def frobSubst (p : ℕ) [NeZero p] (R : Type*) [CommRing R] :
    R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  PowerSeries.substAlgHom (hasSubst_one_add_X_pow_sub_one p R)

/-- Evaluating `frobSubst p R` at `F` substitutes `(1 + X)^p - 1` for `X`. -/
theorem frobSubst_apply (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (F : R⟦X⟧) :
    frobSubst p R F = F.subst ((1 + X : R⟦X⟧) ^ p - 1) := by
  rw [frobSubst, PowerSeries.coe_substAlgHom]

/-- `frobSubst` sends `X` to `(1 + X)^p - 1`. -/
@[simp]
theorem frobSubst_X (p : ℕ) [NeZero p] (R : Type*) [CommRing R] :
    frobSubst p R X = (1 + X : R⟦X⟧) ^ p - 1 := by
  rw [frobSubst, PowerSeries.substAlgHom_X]

/-- `frobSubst` fixes constant power series `C a`. -/
@[simp]
theorem frobSubst_C (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (a : R) :
    frobSubst p R (C a) = C a :=
  (frobSubst p R).commutes a

/-- `frobSubst` preserves the constant coefficient of every formal power series. -/
@[simp]
theorem constantCoeff_frobSubst (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (F : R⟦X⟧) :
    PowerSeries.constantCoeff (frobSubst p R F) = PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, frobSubst_apply,
    PowerSeries.coeff_subst_eq_sum_range F (constantCoeff_one_add_X_pow_sub_one_eq_zero p R) 0,
    Finset.sum_range_one, pow_zero]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, smul_eq_mul, mul_one]

/-- `frobSubst` raises `1 + X` to its `p`-th power. -/
theorem frobSubst_one_add_X (p : ℕ) [NeZero p] (R : Type*) [CommRing R] :
    frobSubst p R (1 + X) = (1 + X : R⟦X⟧) ^ p := by
  rw [map_add, map_one, frobSubst_X, add_sub_cancel]

/-- `frobSubst` multiplies natural exponents on `1 + X` by `p`. -/
theorem frobSubst_one_add_X_pow (p : ℕ) [NeZero p] (R : Type*) [CommRing R] (n : ℕ) :
    frobSubst p R ((1 + X) ^ n) = (1 + X : R⟦X⟧) ^ (p * n) := by
  rw [map_pow, frobSubst_one_add_X, ← pow_mul]

/-- `frobSubst` commutes with coefficientwise application of any ring homomorphism `φ : R →+* S`. -/
theorem map_frobSubst (p : ℕ) [NeZero p] {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (F : R⟦X⟧) :
    PowerSeries.map φ (frobSubst p R F) = frobSubst p S (PowerSeries.map φ F) := by
  ext n
  have hR := constantCoeff_one_add_X_pow_sub_one_eq_zero p R
  have hS := constantCoeff_one_add_X_pow_sub_one_eq_zero p S
  rw [PowerSeries.coeff_map, frobSubst_apply, frobSubst_apply,
    PowerSeries.coeff_subst_eq_sum_range F hR n,
    PowerSeries.coeff_subst_eq_sum_range (PowerSeries.map φ F) hS n, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : PowerSeries.map φ (((1 + X : R⟦X⟧) ^ p - 1) ^ k) =
      ((1 + X : S⟦X⟧) ^ p - 1) ^ k := by
    simp only [map_pow, map_sub, map_add, map_one, PowerSeries.map_X]
  rw [smul_eq_mul, smul_eq_mul, map_mul, PowerSeries.coeff_map, ← hpow, PowerSeries.coeff_map]

/-- Over any topological commutative ring `R`, `frobSubst p R` is continuous in the product
topology on `R⟦X⟧`. -/
theorem continuous_frobSubst (p : ℕ) [NeZero p] (R : Type*) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (frobSubst p R) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  have hG := constantCoeff_one_add_X_pow_sub_one_eq_zero p R
  have hcoeff : ∀ H : R⟦X⟧, (frobSubst p R H).coeff n =
      ∑ k ∈ Finset.range (n + 1), H.coeff k * (((1 + X : R⟦X⟧) ^ p - 1) ^ k).coeff n := by
    intro H
    rw [frobSubst_apply, PowerSeries.coeff_subst_eq_sum_range H hG n]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
  simp_rw [hcoeff]
  exact tendsto_finsetSum _ fun k _ ↦
    (PowerSeries.WithPiTopology.continuous_coeff R k).continuousAt.mul tendsto_const_nhds

/-- On Amice transforms of $R$-valued measures on $\mathbb{Z}_p$, `AbstractMeasure.phiMeasure`
acts via `frobSubst p R`. -/
theorem amiceTransform_phiMeasure_eq_frobSubst {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] (μ : D(ℤ_[p], R)) :
    (AbstractMeasure.phiMeasure μ).amiceTransform = frobSubst p R μ.amiceTransform := by
  rw [AbstractMeasure.amiceTransform_phiMeasure, frobSubst_apply]

private lemma map_algebraMap_binomialSeries {p : ℕ} [Fact p.Prime]
    (R : Type*) [CommRing R] [Algebra ℤ_[p] R] (x : ℤ_[p]) :
    PowerSeries.map (algebraMap ℤ_[p] R) (PowerSeries.binomialSeries ℤ_[p] x) =
      PowerSeries.binomialSeries R x := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff,
    Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]

/-- Over any commutative $\mathbb{Z}_p$-algebra $R$, `frobSubst p R` multiplies the exponent of
$(1 + X)^x$ by $p$. -/
@[simp]
theorem frobSubst_binomialSeries {p : ℕ} [Fact p.Prime]
    (R : Type*) [CommRing R] [Algebra ℤ_[p] R] (x : ℤ_[p]) :
    frobSubst p R (PowerSeries.binomialSeries R x) =
      PowerSeries.binomialSeries R ((p : ℤ_[p]) * x) := by
  have hint : frobSubst p ℤ_[p] (PowerSeries.binomialSeries ℤ_[p] x) =
      PowerSeries.binomialSeries ℤ_[p] ((p : ℤ_[p]) * x) := by
    rw [← AbstractMeasure.amiceTransform_dirac, ← amiceTransform_phiMeasure_eq_frobSubst,
      AbstractMeasure.phiMeasure_dirac, AbstractMeasure.amiceTransform_dirac]
  rw [← map_algebraMap_binomialSeries R x, ← map_frobSubst, hint, map_algebraMap_binomialSeries]

/-- `TauCeti.psiSeries p` is a left inverse to `frobSubst p ℤ_[p]`. -/
@[simp]
theorem psiSeries_frobSubst {p : ℕ} [Fact p.Prime] (F : ℤ_[p]⟦X⟧) :
    TauCeti.psiSeries p (frobSubst p ℤ_[p] F) = F := by
  rw [frobSubst_apply, TauCeti.psiSeries_phi]

/-- The Frobenius substitution endomorphism `frobSubst p ℤ_[p]` is injective. -/
theorem frobSubst_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (frobSubst p ℤ_[p]) :=
  Function.LeftInverse.injective psiSeries_frobSubst

/-- In characteristic $p$, `frobSubst p k F` collapses to `F.subst (X ^ p)`. -/
theorem frobSubst_eq_subst_X_pow {p : ℕ} [Fact p.Prime]
    (k : Type*) [CommRing k] [CharP k p] (F : k⟦X⟧) :
    frobSubst p k F = F.subst (X ^ p) := by
  have hpoly : ((1 + Polynomial.X : Polynomial k) ^ p - 1 : Polynomial k) = Polynomial.X ^ p := by
    rw [add_pow_char, one_pow, add_sub_cancel_left]
  have hps : ((1 + X : k⟦X⟧) ^ p - 1) = (X : k⟦X⟧) ^ p := by
    have hcoe := congrArg (Polynomial.toPowerSeries (R := k)) hpoly
    simpa only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_one, Polynomial.coe_X] using hcoe
  rw [frobSubst_apply, hps]

end FrobSubst

/-! ### 2. Unit-Restriction Power-Series Projector and Cartier Decomposition -/

section UnitSeriesProj

/-- The unit-restriction $\mathbb{Z}_p$-linear projector $F \mapsto F - \varphi_p(\psi_p(F))$ on
$\mathbb{Z}_p\llbracket X \rrbracket$. -/
noncomputable def unitSeriesProj (p : ℕ) [Fact p.Prime] :
    ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  LinearMap.id - (frobSubst p ℤ_[p]).toLinearMap ∘ₗ TauCeti.psiSeries p

variable {p : ℕ} [Fact p.Prime]

/-- Explicit formula for `unitSeriesProj p F`. -/
theorem unitSeriesProj_apply (F : ℤ_[p]⟦X⟧) :
    unitSeriesProj p F = F - frobSubst p ℤ_[p] (TauCeti.psiSeries p F) :=
  rfl

/-- Applying `frobSubst p ℤ_[p]` after `TauCeti.psiSeries p` to $\mathcal{A}_\mu$ gives
$\mathcal{A}_{\mu|_{p\mathbb{Z}_p}}$. -/
theorem frobSubst_psiSeries_amiceTransform (μ : D(ℤ_[p], ℤ_[p])) :
    frobSubst p ℤ_[p] (TauCeti.psiSeries p μ.amiceTransform) =
      (AbstractMeasure.restrictMultiples μ).amiceTransform := by
  rw [frobSubst_apply, TauCeti.subst_psiSeries_amiceTransform]

/-- The Amice transform intertwines `AbstractMeasure.unitRestriction` with `unitSeriesProj p`. -/
theorem amiceTransform_unitRestriction_eq_unitSeriesProj (μ : D(ℤ_[p], ℤ_[p])) :
    (AbstractMeasure.unitRestriction μ).amiceTransform = unitSeriesProj p μ.amiceTransform := by
  rw [AbstractMeasure.amiceTransform_unitRestriction, unitSeriesProj_apply, frobSubst_apply]

/-- Restricting $\mu$ to $\mathbb{Z}_p^\times$ via `AbstractMeasure.unitsMeasureAmiceEquiv`
corresponds to `unitSeriesProj p μ.amiceTransform`. -/
theorem coe_unitsMeasureAmiceEquiv_restrictUnits (μ : D(ℤ_[p], ℤ_[p])) :
    (AbstractMeasure.unitsMeasureAmiceEquiv (AbstractMeasure.restrictUnits μ) : ℤ_[p]⟦X⟧) =
      unitSeriesProj p μ.amiceTransform := by
  rw [AbstractMeasure.unitsMeasureAmiceEquiv_apply, AbstractMeasure.map_unitsVal_restrictUnits,
    amiceTransform_unitRestriction_eq_unitSeriesProj]

/-- Every series arising from `AbstractMeasure.unitsMeasureAmiceEquiv` is fixed by
`unitSeriesProj p`. -/
theorem unitSeriesProj_coe_unitsMeasureAmiceEquiv (ν : D(ℤ_[p]ˣ, ℤ_[p])) :
    unitSeriesProj p (AbstractMeasure.unitsMeasureAmiceEquiv ν : ℤ_[p]⟦X⟧) =
      (AbstractMeasure.unitsMeasureAmiceEquiv ν : ℤ_[p]⟦X⟧) := by
  rw [unitSeriesProj_apply, (AbstractMeasure.unitsMeasureAmiceEquiv ν).property, map_zero,
    sub_zero]

/-- `unitSeriesProj p` is continuous for the coefficientwise $p$-adic topology. -/
theorem continuous_unitSeriesProj : Continuous (unitSeriesProj p) := by
  have h : (unitSeriesProj p : ℤ_[p]⟦X⟧ → ℤ_[p]⟦X⟧) =
      fun F ↦ F - (TauCeti.psiSeries p F).subst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1) := by
    funext F
    rw [unitSeriesProj_apply, frobSubst_apply]
  rw [h]
  exact continuous_id.sub TauCeti.continuous_subst_psiSeries

/-- Cartier decomposition $F = \mathcal{U}_p(F) + \varphi_p(\psi_p(F))$. -/
theorem eq_unitSeriesProj_add_frobSubst_psiSeries (F : ℤ_[p]⟦X⟧) :
    F = unitSeriesProj p F + frobSubst p ℤ_[p] (TauCeti.psiSeries p F) := by
  rw [unitSeriesProj_apply, sub_add_cancel]

/-- `TauCeti.psiSeries p` annihilates every image of `unitSeriesProj p`. -/
@[simp]
theorem psiSeries_unitSeriesProj (F : ℤ_[p]⟦X⟧) :
    TauCeti.psiSeries p (unitSeriesProj p F) = 0 := by
  rw [unitSeriesProj_apply, map_sub, psiSeries_frobSubst, sub_self]

/-- Inverse `unitsMeasureAmiceEquiv` on `unitSeriesProj p F` recovers intrinsic unit restriction. -/
theorem unitsMeasureAmiceEquiv_symm_unitSeriesProj (F : ℤ_[p]⟦X⟧) :
    AbstractMeasure.unitsMeasureAmiceEquiv.symm ⟨unitSeriesProj p F, psiSeries_unitSeriesProj F⟩ =
      AbstractMeasure.restrictUnits (AbstractMeasure.amiceTransformEquiv.symm F) := by
  apply AbstractMeasure.unitsMeasureAmiceEquiv.injective
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, coe_unitsMeasureAmiceEquiv_restrictUnits]
  simp only [← AbstractMeasure.amiceTransformEquiv_apply, LinearEquiv.apply_symm_apply]

/-- `unitSeriesProj p` annihilates the image of `frobSubst p ℤ_[p]`. -/
@[simp]
theorem unitSeriesProj_frobSubst (G : ℤ_[p]⟦X⟧) :
    unitSeriesProj p (frobSubst p ℤ_[p] G) = 0 := by
  rw [unitSeriesProj_apply, psiSeries_frobSubst, sub_self]

/-- `unitSeriesProj p` is idempotent on every integral power series. -/
@[simp]
theorem unitSeriesProj_idem (F : ℤ_[p]⟦X⟧) :
    unitSeriesProj p (unitSeriesProj p F) = unitSeriesProj p F := by
  rw [unitSeriesProj_apply, psiSeries_unitSeriesProj, map_zero, sub_zero]

/-- Operator idempotence `unitSeriesProj p ∘ₗ unitSeriesProj p = unitSeriesProj p`. -/
theorem unitSeriesProj_comp_self :
    unitSeriesProj p ∘ₗ unitSeriesProj p = unitSeriesProj p :=
  LinearMap.ext unitSeriesProj_idem

/-- Fixed-point criterion: `unitSeriesProj p F = F` iff `TauCeti.psiSeries p F = 0`. -/
theorem unitSeriesProj_eq_self_iff (F : ℤ_[p]⟦X⟧) :
    unitSeriesProj p F = F ↔ TauCeti.psiSeries p F = 0 := by
  constructor
  · intro h
    rw [← h, psiSeries_unitSeriesProj]
  · intro h
    rw [unitSeriesProj_apply, h, map_zero, sub_zero]

/-- The kernel of `unitSeriesProj p` equals the image of `frobSubst p ℤ_[p]`. -/
theorem ker_unitSeriesProj :
    LinearMap.ker (unitSeriesProj p) = LinearMap.range (frobSubst p ℤ_[p]).toLinearMap := by
  ext F
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    rw [unitSeriesProj_apply, sub_eq_zero] at h
    exact ⟨TauCeti.psiSeries p F, h.symm⟩
  · rintro ⟨G, rfl⟩
    exact unitSeriesProj_frobSubst G

/-- The image of `unitSeriesProj p` equals the kernel of `TauCeti.psiSeries p`. -/
theorem range_unitSeriesProj :
    LinearMap.range (unitSeriesProj p) = LinearMap.ker (TauCeti.psiSeries p) := by
  ext F
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨G, rfl⟩
    exact psiSeries_unitSeriesProj G
  · intro h
    exact ⟨F, (unitSeriesProj_eq_self_iff F).mpr h⟩

/-- Internal direct-sum decomposition
$\mathbb{Z}_p\llbracket X \rrbracket = \ker \psi_p \oplus \mathrm{im}\,\varphi_p$. -/
theorem isCompl_ker_psiSeries_range_frobSubst :
    IsCompl (LinearMap.ker (TauCeti.psiSeries p))
      (LinearMap.range (frobSubst p ℤ_[p]).toLinearMap) := by
  rw [← range_unitSeriesProj, ← ker_unitSeriesProj]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext F
    simp only [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨⟨G, rfl⟩, hker⟩
      rwa [unitSeriesProj_idem] at hker
    · rw [h]
      exact ⟨⟨0, map_zero _⟩, map_zero _⟩
  · ext F
    simp only [Submodule.mem_top, iff_true]
    rw [Submodule.mem_sup]
    have hmem : frobSubst p ℤ_[p] (TauCeti.psiSeries p F) ∈ LinearMap.ker (unitSeriesProj p) :=
      unitSeriesProj_frobSubst (TauCeti.psiSeries p F)
    exact ⟨unitSeriesProj p F, LinearMap.mem_range_self _ F,
      frobSubst p ℤ_[p] (TauCeti.psiSeries p F), hmem,
      (eq_unitSeriesProj_add_frobSubst_psiSeries F).symm⟩

private lemma psiSeries_frobSubst_one_add_X_pow_mul_one_add_X_pow (m n : ℕ) :
    TauCeti.psiSeries p (frobSubst p ℤ_[p] ((1 + X) ^ m) * (1 + X) ^ n) =
      (1 + X) ^ m * TauCeti.psiSeries p ((1 + X) ^ n) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [frobSubst_one_add_X_pow, ← pow_add, TauCeti.psiSeries_one_add_X_pow,
    TauCeti.psiSeries_one_add_X_pow]
  have hdvd : p ∣ p * m + n ↔ p ∣ n := Nat.dvd_add_right (Nat.dvd_mul_right p m)
  by_cases hn : p ∣ n
  · have hpmn : p ∣ p * m + n := hdvd.mpr hn
    rw [ite_eq_left hpmn, ite_eq_left hn]
    have hdiv : (p * m + n) / p = m + n / p := by
      rw [Nat.add_div_of_dvd_right (Nat.dvd_mul_right p m), Nat.mul_div_cancel_left m hp_pos]
    rw [hdiv, pow_add]
  · have hpmn : ¬ p ∣ p * m + n := fun h ↦ hn (hdvd.mp h)
    rw [ite_eq_right hpmn, ite_eq_right hn, mul_zero]

private lemma coe_taylor_one_monomial (m : ℕ) (a : ℤ_[p]) :
    ((Polynomial.taylor 1 (Polynomial.monomial m a) : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) =
      a • (1 + X) ^ m := by
  rw [Polynomial.taylor_monomial, PowerSeries.smul_eq_C_mul]
  simp only [map_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one]
  rw [add_comm X (1 : ℤ_[p]⟦X⟧)]

private lemma psiSeries_frobSubst_poly_mul_poly (P Q : Polynomial ℤ_[p]) :
    TauCeti.psiSeries p (frobSubst p ℤ_[p] (P : ℤ_[p]⟦X⟧) * (Q : ℤ_[p]⟦X⟧)) =
      (P : ℤ_[p]⟦X⟧) * TauCeti.psiSeries p (Q : ℤ_[p]⟦X⟧) := by
  obtain ⟨P₀, rfl⟩ : ∃ P₀ : Polynomial ℤ_[p], Polynomial.taylor 1 P₀ = P :=
    ⟨Polynomial.taylor (-1) P, by
      simp only [Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero]⟩
  obtain ⟨Q₀, rfl⟩ : ∃ Q₀ : Polynomial ℤ_[p], Polynomial.taylor 1 Q₀ = Q :=
    ⟨Polynomial.taylor (-1) Q, by
      simp only [Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero]⟩
  induction P₀ using Polynomial.induction_on' with
  | add R₁ R₂ h₁ h₂ =>
      simp only [map_add, Polynomial.coe_add, add_mul]
      rw [h₁, h₂]
  | monomial m a =>
      induction Q₀ using Polynomial.induction_on' with
      | add S₁ S₂ k₁ k₂ =>
          simp only [map_add, Polynomial.coe_add, mul_add]
          rw [k₁, k₂]
      | monomial n b =>
          rw [coe_taylor_one_monomial, coe_taylor_one_monomial, map_smul, smul_mul_smul_comm,
            map_smul, psiSeries_frobSubst_one_add_X_pow_mul_one_add_X_pow, map_smul,
            smul_mul_smul_comm]

/-- **Frobenius projection formula**: $\psi_p(\varphi_p(G) \cdot H) = G \cdot \psi_p(H)$. -/
theorem psiSeries_frobSubst_mul (G H : ℤ_[p]⟦X⟧) :
    TauCeti.psiSeries p (frobSubst p ℤ_[p] G * H) = G * TauCeti.psiSeries p H := by
  have hpoly_G : ∀ P : Polynomial ℤ_[p],
      TauCeti.psiSeries p (frobSubst p ℤ_[p] (P : ℤ_[p]⟦X⟧) * H) =
        (P : ℤ_[p]⟦X⟧) * TauCeti.psiSeries p H := by
    intro P
    have hL : Continuous fun S : ℤ_[p]⟦X⟧ ↦
        TauCeti.psiSeries p (frobSubst p ℤ_[p] (P : ℤ_[p]⟦X⟧) * S) :=
      TauCeti.continuous_psiSeries.comp (continuous_const.mul continuous_id)
    have hR : Continuous fun S : ℤ_[p]⟦X⟧ ↦ (P : ℤ_[p]⟦X⟧) * TauCeti.psiSeries p S :=
      continuous_const.mul TauCeti.continuous_psiSeries
    refine congrFun ((PowerSeries.WithPiTopology.denseRange_toPowerSeries ℤ_[p]).equalizer
      hL hR ?_) H
    funext Q
    exact psiSeries_frobSubst_poly_mul_poly P Q
  have hL2 : Continuous fun S : ℤ_[p]⟦X⟧ ↦ TauCeti.psiSeries p (frobSubst p ℤ_[p] S * H) :=
    TauCeti.continuous_psiSeries.comp ((continuous_frobSubst p ℤ_[p]).mul continuous_const)
  have hR2 : Continuous fun S : ℤ_[p]⟦X⟧ ↦ S * TauCeti.psiSeries p H :=
    continuous_id.mul continuous_const
  refine congrFun ((PowerSeries.WithPiTopology.denseRange_toPowerSeries ℤ_[p]).equalizer
    hL2 hR2 ?_) G
  funext P
  exact hpoly_G P

/-- **Frobenius-module linearity**: $\mathcal{U}_p(\varphi_p(G) \cdot H) = \varphi_p(G) \cdot
\mathcal{U}_p(H)$. -/
theorem unitSeriesProj_frobSubst_mul (G H : ℤ_[p]⟦X⟧) :
    unitSeriesProj p (frobSubst p ℤ_[p] G * H) = frobSubst p ℤ_[p] G * unitSeriesProj p H := by
  rw [unitSeriesProj_apply, psiSeries_frobSubst_mul, map_mul, ← mul_sub, ← unitSeriesProj_apply]

/-- `unitSeriesProj p` fixes `binomialSeries ℤ_[p] x` whenever $p \nmid x$. -/
@[simp]
theorem unitSeriesProj_binomialSeries_of_not_dvd {x : ℤ_[p]} (hx : ¬ (p : ℤ_[p]) ∣ x) :
    unitSeriesProj p (PowerSeries.binomialSeries ℤ_[p] x) =
      PowerSeries.binomialSeries ℤ_[p] x := by
  rw [unitSeriesProj_eq_self_iff, TauCeti.psiSeries_binomialSeries_of_not_dvd hx]

/-- `unitSeriesProj p` fixes `binomialSeries ℤ_[p] x` whenever $x \in \mathbb{Z}_p^\times$. -/
theorem unitSeriesProj_binomialSeries_of_isUnit {x : ℤ_[p]} (hx : IsUnit x) :
    unitSeriesProj p (PowerSeries.binomialSeries ℤ_[p] x) =
      PowerSeries.binomialSeries ℤ_[p] x := by
  have hndvd : ¬ (p : ℤ_[p]) ∣ x := by
    rwa [← PadicInt.not_isUnit_iff_dvd, not_not]
  exact unitSeriesProj_binomialSeries_of_not_dvd hndvd

/-- `unitSeriesProj p` kills `binomialSeries ℤ_[p] (p * y)`. -/
@[simp]
theorem unitSeriesProj_binomialSeries_mul (y : ℤ_[p]) :
    unitSeriesProj p (PowerSeries.binomialSeries ℤ_[p] ((p : ℤ_[p]) * y)) = 0 := by
  rw [← frobSubst_binomialSeries, unitSeriesProj_frobSubst]

/-- `unitSeriesProj p` kills `binomialSeries ℤ_[p] x` whenever $p \mid x$ in $\mathbb{Z}_p$. -/
theorem unitSeriesProj_binomialSeries_of_dvd {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) :
    unitSeriesProj p (PowerSeries.binomialSeries ℤ_[p] x) = 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact unitSeriesProj_binomialSeries_mul y

/-- `unitSeriesProj p` annihilates every constant series `C a`. -/
@[simp]
theorem unitSeriesProj_C (a : ℤ_[p]) :
    unitSeriesProj p (C a) = 0 := by
  rw [← frobSubst_C p a, unitSeriesProj_frobSubst]

/-- `unitSeriesProj p` annihilates `1 : ℤ_[p]⟦X⟧`. -/
@[simp]
theorem unitSeriesProj_one : unitSeriesProj p 1 = 0 := by
  rw [← map_one (frobSubst p ℤ_[p]), unitSeriesProj_frobSubst]

/-- `unitSeriesProj p` fixes `1 + X`, the Amice transform of $\delta_1$. -/
theorem unitSeriesProj_one_add_X : unitSeriesProj p (1 + X) = 1 + X := by
  rw [unitSeriesProj_eq_self_iff, TauCeti.psiSeries_one_add_X]

/-- `unitSeriesProj p` kills `(1 + X)^n` when $p \mid n$ and fixes it when $p \nmid n$. -/
theorem unitSeriesProj_one_add_X_pow (n : ℕ) :
    unitSeriesProj p ((1 + X) ^ n) = if p ∣ n then 0 else (1 + X) ^ n := by
  rw [unitSeriesProj_apply, TauCeti.psiSeries_one_add_X_pow]
  split_ifs with h
  · rw [frobSubst_one_add_X_pow, Nat.mul_div_cancel' h, sub_self]
  · rw [map_zero, sub_zero]

/-- Applying `mahlerDerivation` after `TauCeti.inverseMahler` recovers `unitSeriesProj p`. -/
theorem mahlerDerivation_inverseMahler_eq_unitSeriesProj (F : ℤ_[p]⟦X⟧) :
    PowerSeries.mahlerDerivation ℤ_[p] (TauCeti.inverseMahler p F) = unitSeriesProj p F := by
  rw [TauCeti.mahlerDerivation_inverseMahler, unitSeriesProj_apply, frobSubst_apply]

/-- Applying `TauCeti.inverseMahler` after `mahlerDerivation` recovers `unitSeriesProj p`. -/
theorem inverseMahler_mahlerDerivation_eq_unitSeriesProj (F : ℤ_[p]⟦X⟧) :
    TauCeti.inverseMahler p (PowerSeries.mahlerDerivation ℤ_[p] F) = unitSeriesProj p F := by
  rw [TauCeti.inverseMahler_mahlerDerivation, unitSeriesProj_apply, frobSubst_apply]

end UnitSeriesProj

/-! ### 3. Modulo-`p` Reduction and Cyclotomic `p`-th Root Averaging -/

section ReductionAndAveraging

variable {p : ℕ} [Fact p.Prime]

/-- **Modulo-$p$ intertwining**: reducing coefficients modulo $p$ turns `unitSeriesProj p` into
$G \mapsto G - \psi_0(G)(X^p)$. -/
theorem map_toZMod_unitSeriesProj (F : ℤ_[p]⟦X⟧) :
    PowerSeries.map PadicInt.toZMod (unitSeriesProj p F) =
      PowerSeries.map PadicInt.toZMod F -
        (TauCeti.IwasawaResidue.residuePsi p
          (PowerSeries.map PadicInt.toZMod F)).subst (X ^ p) := by
  rw [unitSeriesProj_apply, map_sub, map_frobSubst, TauCeti.map_toZMod_psiSeries,
    frobSubst_eq_subst_X_pow]

/-- Over $\mathbb{F}_p\llbracket X \rrbracket$, substitution of $X^p$ equals the $p$-th power:
$\overline{F^*} = \overline{F} - \psi_0(\overline{F})^p$. -/
theorem map_toZMod_unitSeriesProj_eq_sub_pow (F : ℤ_[p]⟦X⟧) :
    PowerSeries.map PadicInt.toZMod (unitSeriesProj p F) =
      PowerSeries.map PadicInt.toZMod F -
        (TauCeti.IwasawaResidue.residuePsi p (PowerSeries.map PadicInt.toZMod F)) ^ p := by
  let G : (ZMod p)⟦X⟧ := TauCeti.IwasawaResidue.residuePsi p (PowerSeries.map PadicInt.toZMod F)
  have hcard := FiniteField.PowerSeries.expand_card G
  simp only [ZMod.card, PowerSeries.expand_apply] at hcard
  rw [map_toZMod_unitSeriesProj, ← hcard]

/-- **Polynomial cyclotomic $p$-th root averaging** for `unitSeriesProj p` over any domain $R$. -/
theorem mul_map_unitSeriesProj_coe_eq_sub_sum {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ p) (j : ℤ_[p] →+* R) (P : Polynomial ℤ_[p]) :
    (p : R⟦X⟧) * PowerSeries.map j (unitSeriesProj p (P : ℤ_[p]⟦X⟧)) =
      (p : R⟦X⟧) * PowerSeries.map j (P : ℤ_[p]⟦X⟧) -
        ∑ i : Fin p, P.eval₂ (C.comp j) (C (ζ ^ (i : ℕ)) * (1 + X) - 1) := by
  rw [unitSeriesProj_apply, map_sub, mul_sub, frobSubst_apply,
    ← hζ.sum_eval₂_mul_one_add_X_sub_one j P]

/-- **Integral cyclotomic $p$-th root averaging** over
$\mathcal{O}_{\mathbb{C}_p}\llbracket X \rrbracket$ via topological root translation. -/
theorem mul_map_unitSeriesProj_eq_sub_sum_rootTranslation
    {ζ : 𝓞_ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (F : ℤ_[p]⟦X⟧) :
    (p : PowerSeries 𝓞_ℂ_[p]) *
        PowerSeries.map (PadicComplex.integralCoefficientMap p) (unitSeriesProj p F) =
      (p : PowerSeries 𝓞_ℂ_[p]) *
        PowerSeries.map (PadicComplex.integralCoefficientMap p) F -
        ∑ i : Fin p, TauCeti.IwasawaAveraging.rootTranslation p ζ hζ.pow_eq_one (i : ℕ) F := by
  rw [unitSeriesProj_apply, map_sub, mul_sub, frobSubst_apply, ← hζ.sum_rootTranslation F]

/-- Difference-sum form of integral cyclotomic root averaging in
$\mathcal{O}_{\mathbb{C}_p}\llbracket X \rrbracket$. -/
theorem mul_map_unitSeriesProj_eq_sum_sub_rootTranslation
    {ζ : 𝓞_ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (F : ℤ_[p]⟦X⟧) :
    (p : PowerSeries 𝓞_ℂ_[p]) *
        PowerSeries.map (PadicComplex.integralCoefficientMap p) (unitSeriesProj p F) =
      ∑ i : Fin p,
        (PowerSeries.map (PadicComplex.integralCoefficientMap p) F -
          TauCeti.IwasawaAveraging.rootTranslation p ζ hζ.pow_eq_one (i : ℕ) F) := by
  rw [mul_map_unitSeriesProj_eq_sub_sum_rootTranslation hζ F, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Every cyclotomic root-translated denominator $Q(\zeta^i(1 + X) - 1)$ with $Q(0) \in
\mathbb{Z}_p^\times$ embeds as a nonzero element of
$\mathrm{Frac}(\mathbb{C}_p\llbracket X \rrbracket)$. -/
theorem algebraMap_eval₂_rootTranslation_ne_zero
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (i : ℕ)
    (Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0)) :
    algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
      (Q.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
        (C (ζ ^ i) * (1 + X) - 1)) ≠ 0 := by
  have hnorm : ‖ζ‖ = 1 := (hζ.isOfFinOrder (Fact.out : p.Prime).ne_zero).norm_eq_one
  have hmem : ζ ∈ 𝓞_ℂ_[p] := by
    apply (Valuation.mem_valuationSubring_iff _ _).2
    rw [← NNReal.coe_le_coe, PadicComplex.valuation_coe, hnorm]
    exact le_rfl
  let ζ₀ : 𝓞_ℂ_[p] := ⟨ζ, hmem⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ p :=
    hζ.of_map_of_injective (f := (𝓞_ℂ_[p]).subtype) Subtype.val_injective
  exact ((TauCeti.IwasawaAveraging.isUnit_eval₂_rootTranslation p ζ₀ hζ₀.pow_eq_one i Q hQ).map
    (algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧))).ne_zero

/-- **Cyclotomic $p$-th root averaging formula** (scaled form) on an integral rational series
$Q \cdot F = P$ with $Q(0) \in \mathbb{Z}_p^\times$. -/
theorem mul_map_unitSeriesProj_eq_sub_sum_div
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (P Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0))
    (F : ℤ_[p]⟦X⟧) (hF : (Q : ℤ_[p]⟦X⟧) * F = P) :
    (p : FractionRing ℂ_[p]⟦X⟧) *
        algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
          (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
            (unitSeriesProj p F)) =
      (p : FractionRing ℂ_[p]⟦X⟧) *
        algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
          (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom) F) -
        ∑ i : Fin p,
          algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
            (P.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
              (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
          algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
            (Q.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
              (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) := by
  rw [unitSeriesProj_apply, map_sub, map_sub, mul_sub, frobSubst_apply,
    hζ.mul_map_subst_psiSeries_eq_sum_div P Q hQ F hF]

/-- **Sinnott's cyclotomic $p$-th root averaging formula** $F^*(X) = F(X) - p^{-1}
\sum_{\zeta^p = 1} P(\zeta(1 + X) - 1) / Q(\zeta(1 + X) - 1)$ in
$\mathrm{Frac}(\mathbb{C}_p\llbracket X \rrbracket)$. -/
theorem map_unitSeriesProj_eq_sub_inv_mul_sum_div
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (P Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0))
    (F : ℤ_[p]⟦X⟧) (hF : (Q : ℤ_[p]⟦X⟧) * F = P) :
    algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
        (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
          (unitSeriesProj p F)) =
      algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
        (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom) F) -
        (p : FractionRing ℂ_[p]⟦X⟧)⁻¹ *
          ∑ i : Fin p,
            algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
              (P.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
                (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
            algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
              (Q.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
                (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) := by
  have hp_ne : (p : FractionRing ℂ_[p]⟦X⟧) ≠ 0 := by
    have hp_ps : (p : ℂ_[p]⟦X⟧) ≠ 0 := by
      intro h
      have h0 : (p : ℂ_[p]) = 0 := by
        simpa only [map_natCast, map_zero] using congrArg PowerSeries.constantCoeff h
      exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h0
    rw [← map_natCast (algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)) p]
    exact (map_ne_zero_iff (algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧))
      (IsFractionRing.injective ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧))).mpr hp_ps
  apply mul_left_cancel₀ hp_ne
  rw [mul_map_unitSeriesProj_eq_sub_sum_div hζ P Q hQ F hF, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ hp_ne, one_mul]

end ReductionAndAveraging

/-! ### 4. Twisted Geometric Rational Witnesses and Sharpness of Linearity -/

section WitnessesAndSharpness

/-- By Fermat's Little Theorem modulo $p$, $1 - c \in \mathbb{Z}_p^\times$ implies
$1 - c^p \in \mathbb{Z}_p^\times$. -/
theorem isUnit_one_sub_pow_prime {p : ℕ} [Fact p.Prime] {c : ℤ_[p]} (hc : IsUnit (1 - c)) :
    IsUnit (1 - c ^ p) := by
  rw [← not_not (a := IsUnit (1 - c ^ p)), PadicInt.not_isUnit_iff_dvd,
    ← PadicInt.toZMod_eq_zero_iff_dvd]
  have hc_zmod : PadicInt.toZMod (1 - c) ≠ 0 := by
    intro h
    rw [PadicInt.toZMod_eq_zero_iff_dvd, ← PadicInt.not_isUnit_iff_dvd] at h
    exact h hc
  have hflt : PadicInt.toZMod (1 - c ^ p) = PadicInt.toZMod (1 - c) := by
    simp only [map_sub, map_one, map_pow, ZMod.pow_card]
  rw [hflt]
  exact hc_zmod

private lemma isUnit_one_sub_C_mul_one_add_X {R : Type*} [CommRing R] {c : R}
    (hc : IsUnit (1 - c)) :
    IsUnit (1 - C c * (1 + X) : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simpa only [map_sub, map_one, map_mul, constantCoeff_C, map_add, constantCoeff_X,
    add_zero, mul_one] using hc

private lemma map_ringInverse_of_isUnit {F A B : Type*} [CommRing A] [CommRing B]
    [FunLike F A B] [RingHomClass F A B] (f : F) {a : A} (ha : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  have hmul : f a * f (Ring.inverse a) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel a ha, map_one]
  have hfa : IsUnit (f a) := IsUnit.of_mul_eq_one (f (Ring.inverse a)) hmul
  calc
    f (Ring.inverse a) = (Ring.inverse (f a) * f a) * f (Ring.inverse a) := by
      rw [Ring.inverse_mul_cancel (f a) hfa, one_mul]
    _ = Ring.inverse (f a) := by rw [mul_assoc, hmul, mul_one]

/-- On Sinnott's twisted Euler-geometric rational series $(1 - c(1 + X))^{-1}$ with
$1 - c \in \mathbb{Z}_p^\times$, $\psi_p((1 - c(1 + X))^{-1}) = (1 - c^p(1 + X))^{-1}$. -/
theorem psiSeries_ringInverse_one_sub_C_mul_one_add_X {p : ℕ} [Fact p.Prime]
    {c : ℤ_[p]} (hc : IsUnit (1 - c)) :
    TauCeti.psiSeries p (Ring.inverse (1 - C c * (1 + X) : ℤ_[p]⟦X⟧)) =
      Ring.inverse (1 - C (c ^ p) * (1 + X) : ℤ_[p]⟦X⟧) := by
  have hcp : IsUnit (1 - c ^ p) := isUnit_one_sub_pow_prime hc
  have hu1 : IsUnit (1 - C c * (1 + X) : ℤ_[p]⟦X⟧) := isUnit_one_sub_C_mul_one_add_X hc
  have hup : IsUnit (1 - C (c ^ p) * (1 + X) : ℤ_[p]⟦X⟧) := isUnit_one_sub_C_mul_one_add_X hcp
  set S : ℤ_[p]⟦X⟧ := ∑ j ∈ Finset.range p, (C c * (1 + X)) ^ j
  have hgeom : (1 - C c * (1 + X)) * S = 1 - (C c * (1 + X)) ^ p := by
    rw [mul_comm]
    exact geom_sum_mul_neg (C c * (1 + X) : ℤ_[p]⟦X⟧) p
  have hfrob_denom : frobSubst p ℤ_[p] (1 - C (c ^ p) * (1 + X)) = 1 - (C c * (1 + X)) ^ p := by
    rw [map_sub, map_one, map_mul, frobSubst_C, frobSubst_one_add_X, mul_pow, map_pow]
  have hfac : Ring.inverse (1 - C c * (1 + X) : ℤ_[p]⟦X⟧) =
      frobSubst p ℤ_[p] (Ring.inverse (1 - C (c ^ p) * (1 + X))) * S := by
    have hfrob_inv : frobSubst p ℤ_[p] (Ring.inverse (1 - C (c ^ p) * (1 + X))) =
        Ring.inverse (1 - (C c * (1 + X)) ^ p) := by
      rw [map_ringInverse_of_isUnit (frobSubst p ℤ_[p]) hup, hfrob_denom]
    have hup_pow : IsUnit (1 - (C c * (1 + X) : ℤ_[p]⟦X⟧) ^ p) := by
      rw [← hfrob_denom]
      exact hup.map (frobSubst p ℤ_[p]).toRingHom
    apply hu1.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu1, mul_comm (frobSubst p ℤ_[p] _) S, ← mul_assoc, hgeom,
      hfrob_inv, Ring.mul_inverse_cancel _ hup_pow]
  have hpsi_S : TauCeti.psiSeries p S = 1 := by
    have hterm : ∀ j ∈ Finset.range p,
        TauCeti.psiSeries p ((C c * (1 + X : ℤ_[p]⟦X⟧)) ^ j) = if j = 0 then 1 else 0 := by
      intro j hj
      have hj_lt : j < p := Finset.mem_range.mp hj
      have hpow_smul : (C c * (1 + X : ℤ_[p]⟦X⟧)) ^ j = (c ^ j) • (1 + X) ^ j := by
        rw [mul_pow, ← map_pow, ← PowerSeries.smul_eq_C_mul]
      rw [hpow_smul, map_smul, TauCeti.psiSeries_one_add_X_pow]
      by_cases hj0 : j = 0
      · subst hj0
        simp
      · have hndvd : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hj_lt
        rw [ite_eq_right hndvd, ite_eq_right hj0, smul_zero]
    rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range p) 0,
      ite_eq_left (Finset.mem_range.mpr (Fact.out : p.Prime).pos)]
  rw [hfac, psiSeries_frobSubst_mul, hpsi_S, mul_one]

/-- **Unit restriction of Sinnott's twisted Euler-geometric rational series**: for every
$c \in \mathbb{Z}_p$ with $1 - c \in \mathbb{Z}_p^\times$,
`unitSeriesProj p ((1 - c(1 + X))⁻¹) = (1 - c(1 + X))⁻¹ - (1 - c^p(1 + X)^p)⁻¹`. -/
theorem unitSeriesProj_ringInverse_one_sub_C_mul_one_add_X {p : ℕ} [Fact p.Prime]
    {c : ℤ_[p]} (hc : IsUnit (1 - c)) :
    unitSeriesProj p (Ring.inverse (1 - C c * (1 + X) : ℤ_[p]⟦X⟧)) =
      Ring.inverse (1 - C c * (1 + X) : ℤ_[p]⟦X⟧) -
        Ring.inverse (1 - C (c ^ p) * (1 + X) ^ p : ℤ_[p]⟦X⟧) := by
  have hcp : IsUnit (1 - c ^ p) := isUnit_one_sub_pow_prime hc
  have hup : IsUnit (1 - C (c ^ p) * (1 + X) : ℤ_[p]⟦X⟧) := isUnit_one_sub_C_mul_one_add_X hcp
  rw [unitSeriesProj_apply, psiSeries_ringInverse_one_sub_C_mul_one_add_X hc,
    map_ringInverse_of_isUnit (frobSubst p ℤ_[p]) hup]
  have hfrob : frobSubst p ℤ_[p] (1 - C (c ^ p) * (1 + X)) = 1 - C (c ^ p) * (1 + X) ^ p := by
    rw [map_sub, map_one, map_mul, frobSubst_C, frobSubst_one_add_X]
  rw [hfrob]

private lemma unitSeriesProj_inv_one_sub_two_general (p : ℕ) [Fact p.Prime] :
    unitSeriesProj p (Ring.inverse (1 - 2 * (1 + X) : ℤ_[p]⟦X⟧)) =
      Ring.inverse (1 - 2 * (1 + X) : ℤ_[p]⟦X⟧) -
        Ring.inverse (1 - (2 : ℤ_[p]⟦X⟧) ^ p * (1 + X) ^ p) ∧
    unitSeriesProj p (Ring.inverse (1 - 2 * (1 + X) : ℤ_[p]⟦X⟧)) ≠ 0 := by
  have hc : IsUnit (1 - (2 : ℤ_[p])) := by
    have h1 : (1 - (2 : ℤ_[p])) = -1 := by norm_num
    rw [h1]
    exact isUnit_one.neg
  have hform := unitSeriesProj_ringInverse_one_sub_C_mul_one_add_X (p := p) hc
  have hC2 : (C (2 : ℤ_[p]) : ℤ_[p]⟦X⟧) = 2 := map_ofNat C 2
  have hCp : (C ((2 : ℤ_[p]) ^ p) : ℤ_[p]⟦X⟧) = (2 : ℤ_[p]⟦X⟧) ^ p := by rw [map_pow, hC2]
  rw [hC2, hCp] at hform
  refine ⟨hform, ?_⟩
  rw [hform]
  intro hzero
  have hu1 : IsUnit (1 - 2 * (1 + X) : ℤ_[p]⟦X⟧) := by
    rw [← hC2]
    exact isUnit_one_sub_C_mul_one_add_X hc
  have hu2 : IsUnit (1 - (2 : ℤ_[p]⟦X⟧) ^ p * (1 + X) ^ p) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa only [map_sub, map_one, map_mul, map_pow, map_ofNat, map_add, constantCoeff_X,
      add_zero, one_pow, mul_one] using isUnit_one_sub_pow_prime hc
  have heq_inv := sub_eq_zero.mp hzero
  have h1p : (1 - (2 : ℤ_[p]⟦X⟧) ^ p * (1 + X) ^ p) = 1 - 2 * (1 + X) := by
    calc
      (1 - (2 : ℤ_[p]⟦X⟧) ^ p * (1 + X) ^ p)
          = (1 - (2 : ℤ_[p]⟦X⟧) ^ p * (1 + X) ^ p) *
              (Ring.inverse (1 - 2 * (1 + X)) * (1 - 2 * (1 + X))) := by
            rw [Ring.inverse_mul_cancel _ hu1, mul_one]
      _ = ((1 - (2 : ℤ_[p]⟦X⟧) ^ p * (1 + X) ^ p) *
            Ring.inverse (1 - (2 : ℤ_[p]⟦X⟧) ^ p * (1 + X) ^ p)) * (1 - 2 * (1 + X)) := by
            rw [heq_inv, mul_assoc]
      _ = 1 - 2 * (1 + X) := by rw [Ring.mul_inverse_cancel _ hu2, one_mul]
  have hcc := congrArg PowerSeries.constantCoeff h1p
  simp only [map_sub, map_one, map_mul, map_pow, map_ofNat, map_add, constantCoeff_X,
    add_zero, one_pow, mul_one, sub_right_inj] at hcc
  have hnat : 2 ^ p = 2 := by
    apply Nat.cast_injective (R := ℤ_[p])
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcc
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hpow_gt : 2 ^ 1 < 2 ^ p := Nat.pow_lt_pow_right (by decide : 1 < 2) hp_gt
  omega

/-- **Unconditional dyadic rational witness ($p = 2, c = 2$)**: `unitSeriesProj 2` sends
$(1 - 2(1 + X))^{-1}$ to $(1 - 2(1 + X))^{-1} - (1 - 4(1 + X)^2)^{-1} \neq 0$. -/
theorem unitSeriesProj_inv_one_sub_two_mul_one_add_X_two :
    unitSeriesProj 2 (Ring.inverse (1 - 2 * (1 + X) : ℤ_[2]⟦X⟧)) =
      Ring.inverse (1 - 2 * (1 + X) : ℤ_[2]⟦X⟧) -
        Ring.inverse (1 - 4 * (1 + X) ^ 2 : ℤ_[2]⟦X⟧) ∧
    unitSeriesProj 2 (Ring.inverse (1 - 2 * (1 + X) : ℤ_[2]⟦X⟧)) ≠ 0 := by
  have h := unitSeriesProj_inv_one_sub_two_general 2
  have h4 : (2 : ℤ_[2]⟦X⟧) ^ 2 = 4 := by norm_num
  rwa [h4] at h

/-- **Unconditional ternary rational witness ($p = 3, c = 2$)**: `unitSeriesProj 3` sends
$(1 - 2(1 + X))^{-1}$ to $(1 - 2(1 + X))^{-1} - (1 - 8(1 + X)^3)^{-1} \neq 0$. -/
theorem unitSeriesProj_inv_one_sub_two_mul_one_add_X_three :
    unitSeriesProj 3 (Ring.inverse (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧)) =
      Ring.inverse (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧) -
        Ring.inverse (1 - 8 * (1 + X) ^ 3 : ℤ_[3]⟦X⟧) ∧
    unitSeriesProj 3 (Ring.inverse (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧)) ≠ 0 := by
  have h := unitSeriesProj_inv_one_sub_two_general 3
  have h8 : (2 : ℤ_[3]⟦X⟧) ^ 3 = 8 := by norm_num
  rwa [h8] at h

/-- **Unconditional dyadic cyclotomic root-averaging witness** ($p = 2, \zeta = -1 \in
\mathbb{C}_2$, $F = (1 - 2(1 + X))^{-1}$) instantiating `mul_map_unitSeriesProj_eq_sub_sum_div`. -/
theorem dyadic_rational_root_averaging_witness :
    let F : ℤ_[2]⟦X⟧ := Ring.inverse (1 - 2 * (1 + X))
    let j : ℤ_[2] →+* ℂ_[2] := (algebraMap ℚ_[2] ℂ_[2]).comp PadicInt.Coe.ringHom
    let ι := algebraMap ℂ_[2]⟦X⟧ (FractionRing ℂ_[2]⟦X⟧)
    (2 : FractionRing ℂ_[2]⟦X⟧) * ι (PowerSeries.map j (unitSeriesProj 2 F)) =
      (2 : FractionRing ℂ_[2]⟦X⟧) * ι (PowerSeries.map j F) -
        ((1 : FractionRing ℂ_[2]⟦X⟧) / ι (1 - 2 * (1 + X)) +
          (1 : FractionRing ℂ_[2]⟦X⟧) / ι (1 + 2 * (1 + X))) := by
  intro F j ι
  have hζ : IsPrimitiveRoot (-1 : ℂ_[2]) 2 :=
    IsPrimitiveRoot.neg_one_of_two_ne_zero (by norm_num)
  let Q : Polynomial ℤ_[2] := 1 - 2 * (1 + Polynomial.X)
  have hQ0 : IsUnit (Q.coeff 0) := by
    have h0 : Q.coeff 0 = -1 := by
      simp only [Q, Polynomial.coeff_sub,
        AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_add, Polynomial.coeff_X_zero]
      norm_num
    rw [h0]
    exact isUnit_one.neg
  have hQ_coe : (Q : ℤ_[2]⟦X⟧) = 1 - 2 * (1 + X) := by
    have h2 : ((2 : Polynomial ℤ_[2]) : ℤ_[2]⟦X⟧) = 2 := by
      rw [show (2 : Polynomial ℤ_[2]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
        Polynomial.coe_C, map_ofNat]
    simp only [Q, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_add, Polynomial.coe_X, h2]
  have hQF : (Q : ℤ_[2]⟦X⟧) * F = (1 : Polynomial ℤ_[2]) := by
    rw [hQ_coe, Polynomial.coe_one]
    apply Ring.mul_inverse_cancel
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff (1 - 2 * (1 + X) : ℤ_[2]⟦X⟧) = -1 := by
      simp only [map_sub, map_one, map_mul, map_ofNat, map_add, constantCoeff_X]
      norm_num
    rw [hcc]
    exact isUnit_one.neg
  have hmain := mul_map_unitSeriesProj_eq_sub_sum_div hζ 1 Q hQ0 F hQF
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    Polynomial.eval₂_one, map_one] at hmain
  have hQ_eval0 : Q.eval₂ (C.comp j) ((1 : ℂ_[2]⟦X⟧) * (1 + X) - 1) = 1 - 2 * (1 + X) := by
    simp only [Q, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_ofNat, Polynomial.eval₂_add, Polynomial.eval₂_X, one_mul,
      add_sub_cancel_left]
  have hQ_eval1 : Q.eval₂ (C.comp j) (C (-1 : ℂ_[2]) * (1 + X) - 1) = 1 + 2 * (1 + X) := by
    simp only [Q, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_ofNat, Polynomial.eval₂_add, Polynomial.eval₂_X, map_neg, map_one]
    ring
  rw [show ((algebraMap ℚ_[2] ℂ_[2]).comp PadicInt.Coe.ringHom) = j from rfl] at hmain
  rw [hQ_eval0, hQ_eval1] at hmain
  exact hmain

/-- `unitSeriesProj p` does not preserve the multiplicative identity: it maps `1` to `0 ≠ 1`. -/
theorem unitSeriesProj_one_ne_one (p : ℕ) [Fact p.Prime] :
    unitSeriesProj p 1 = 0 ∧ (0 : ℤ_[p]⟦X⟧) ≠ 1 :=
  ⟨unitSeriesProj_one, zero_ne_one⟩

/-- **Sharpness of linearity (failure of multiplicativity on $\ker \psi_p$ for every prime $p$)**:
both $F = 1 + X$ and $G = (1 + X)^{p - 1}$ lie in $\ker \psi_p$, yet their product
$F \cdot G = (1 + X)^p$ is killed by `unitSeriesProj p`. -/
theorem unitSeriesProj_mul_one_add_X_pow_pred (p : ℕ) [Fact p.Prime] :
    unitSeriesProj p (1 + X) = 1 + X ∧
    unitSeriesProj p ((1 + X) ^ (p - 1)) = (1 + X) ^ (p - 1) ∧
    unitSeriesProj p ((1 + X) * (1 + X) ^ (p - 1)) = 0 ∧
    unitSeriesProj p ((1 + X) * (1 + X) ^ (p - 1)) ≠
      unitSeriesProj p (1 + X) * unitSeriesProj p ((1 + X) ^ (p - 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pred_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hp_pred_lt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
  have hndvd : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt hp_pred_pos hp_pred_lt
  have hF : unitSeriesProj p (1 + X) = 1 + X := unitSeriesProj_one_add_X
  have hG : unitSeriesProj p ((1 + X) ^ (p - 1)) = (1 + X) ^ (p - 1) := by
    rw [unitSeriesProj_one_add_X_pow, ite_eq_right hndvd]
  have hmul_eq : (1 + X : ℤ_[p]⟦X⟧) * (1 + X) ^ (p - 1) = (1 + X) ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  have hFG : unitSeriesProj p ((1 + X) * (1 + X) ^ (p - 1)) = 0 := by
    rw [hmul_eq, unitSeriesProj_one_add_X_pow, ite_eq_left (dvd_refl p)]
  refine ⟨hF, hG, hFG, ?_⟩
  rw [hFG, hF, hG, hmul_eq]
  intro h0
  have hcc : (0 : ℤ_[p]) = 1 := by
    simpa only [map_zero, map_pow, map_add, map_one, constantCoeff_X, add_zero, one_pow] using
      congrArg PowerSeries.constantCoeff h0
  exact zero_ne_one hcc

/-- Existential formulation of the failure of multiplicativity of `unitSeriesProj p` even when
both factors lie in $\ker \psi_p$. -/
theorem not_map_mul_unitSeriesProj (p : ℕ) [Fact p.Prime] :
    ∃ F G : ℤ_[p]⟦X⟧,
      TauCeti.psiSeries p F = 0 ∧
      TauCeti.psiSeries p G = 0 ∧
      unitSeriesProj p (F * G) = 0 ∧
      F * G ≠ 0 ∧
      unitSeriesProj p (F * G) ≠ unitSeriesProj p F * unitSeriesProj p G := by
  obtain ⟨hF, hG, hFG0, hne⟩ := unitSeriesProj_mul_one_add_X_pow_pred p
  refine ⟨1 + X, (1 + X) ^ (p - 1), (unitSeriesProj_eq_self_iff _).mp hF,
    (unitSeriesProj_eq_self_iff _).mp hG, hFG0, ?_, hne⟩
  intro hprod0
  rw [hF, hG, hFG0, hprod0] at hne
  exact hne rfl

/-- Explicit ternary specialization ($p = 3$): $F = 1 + X$ and $G = (1 + X)^2$ in
$\mathbb{Z}_3\llbracket X \rrbracket$ both lie in $\ker \psi_3$, yet their product $(1 + X)^3$ has
`unitSeriesProj 3 ((1 + X) * (1 + X)^2) = 0 ≠ (1 + X)^3`. -/
theorem ternary_ker_psiSeries_mul_witness :
    TauCeti.psiSeries 3 (1 + X : ℤ_[3]⟦X⟧) = 0 ∧
    TauCeti.psiSeries 3 ((1 + X : ℤ_[3]⟦X⟧) ^ 2) = 0 ∧
    unitSeriesProj 3 ((1 + X : ℤ_[3]⟦X⟧) * (1 + X) ^ 2) = 0 ∧
    ((1 + X : ℤ_[3]⟦X⟧) * (1 + X) ^ 2) ≠ 0 := by
  obtain ⟨hF, hG, hFG0, hne⟩ := unitSeriesProj_mul_one_add_X_pow_pred 3
  have h2 : 3 - 1 = 2 := rfl
  rw [h2] at hG hFG0 hne
  refine ⟨(unitSeriesProj_eq_self_iff _).mp hF, (unitSeriesProj_eq_self_iff _).mp hG, hFG0, ?_⟩
  intro hprod0
  rw [hF, hG, hFG0, hprod0] at hne
  exact hne rfl

end WitnessesAndSharpness

end Iwasawa.UnitRestriction
