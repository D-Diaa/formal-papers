module

public import PaperLib.NumberTheory.Iwasawa.SinnottMeasure.CoordinateMuInvariance
public import PaperLib.NumberTheory.Iwasawa.SinnottMeasure.IntegralAmiceAlgebra
public import PaperLib.NumberTheory.Iwasawa.SinnottMeasure.UnitRestrictionOperator

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Measure.Dilation

/-!
# The Mahler–Amice Measure Transform, Dilation Invariance, and Unit-Restricted Measures

For a prime $p$ and a complete ultrametric normed commutative $\mathbb{Z}_p$-algebra $O$ with
contractive scalar action in the unit ball ($\forall a \in O,\, \|a\| \le 1$), the Amice transform
$\mu \mapsto \sum_{n \ge 0} \mu(\binom{\cdot}{n} \cdot 1_O) X^n$ defines an $O$-linear isomorphism
$D(\mathbb{Z}_p, O) \simeq_O O\llbracket X \rrbracket$ intertwining additive measure convolution
with formal power-series multiplication and Mahler-derivation constant terms with ordinary moments.
Following S. Lang (1990), *Cyclotomic Fields I and II*, GTM 121, Ch. 4 & Ch. 5, and W. Sinnott
(1984), *Invent. Math.* 75, 273–282, §1 & §3, this headline module synthesizes unified Mahler–Amice
duality, measure-level Iwasawa $(\mu, \lambda)$-invariants and $\mathbb{Z}_p^\times$-dilation
invariance, Cartier and cyclotomic $1 - p^{-1}\sum_{\zeta^p = 1}$ unit restriction for rational
measures, concrete dyadic/ternary witnesses, and sharpness counterexamples.

## Main declarations

* `Iwasawa.padicIntMahlerEquiv_apply`, `Iwasawa.padicIntMahlerEquiv_symm_apply`,
  `Iwasawa.amiceTransform_padicIntMahlerEquiv_symm`, `Iwasawa.cpadicIntMahlerEquiv_apply`,
  `Iwasawa.cpadicIntMahlerEquiv_symm_apply`, `Iwasawa.amiceTransform_cpadicIntMahlerEquiv_symm`,
  `Iwasawa.mahler_amice_linear_duality`, `Iwasawa.mahler_amice_convolution_algebra`,
  `Iwasawa.mahler_amice_padic_and_cpadic_isomorphisms`,
  `Iwasawa.amiceTransform_dirac_eq_one_add_binomCoord`,
  `Iwasawa.amiceTransform_dirac_sub_dirac_zero`,
  `Iwasawa.amiceTransform_dirac_one_sub_dirac_zero`,
  `Iwasawa.mahlerMeasureEquiv_symm_binomCoord`, `Iwasawa.mahlerDerivation_binomCoord`,
  `Iwasawa.measureConv_apply_one`, `Iwasawa.amiceTransform_moments_and_dirac_coord`.
* `Iwasawa.measureSeriesMu`, `Iwasawa.measureSeriesLambda`, `Iwasawa.measureSeriesMu_def`,
  `Iwasawa.measureSeriesLambda_def`, `Iwasawa.measureSeriesMu_zero`,
  `Iwasawa.measureSeriesLambda_zero`, `Iwasawa.measureSeriesMu_dirac`,
  `Iwasawa.measureSeriesLambda_dirac`, `Iwasawa.measureSeriesInvariants_dirac_zero_padic`,
  `Iwasawa.measureSeriesInvariants_smul_prime_dirac_one_padic`,
  `Iwasawa.measureSeriesInvariants_dirac_one_sub_dirac_zero_padic`,
  `Iwasawa.measureSeriesInvariants_smul_prime_dirac_sub_padic`,
  `Iwasawa.amiceTransform_eq_zero_iff`, `Iwasawa.amiceTransform_ne_zero_iff`,
  `Iwasawa.measureConv_ne_zero`, `Iwasawa.measureSeriesMu_measureConv`,
  `Iwasawa.measureSeriesLambda_measureConv`.
* `Iwasawa.mulLeftUnitMeasureEquiv`, `Iwasawa.mulLeftUnitMeasureEquiv_apply`,
  `Iwasawa.mulLeftUnitMeasureEquiv_symm`, `Iwasawa.mulLeftUnitMeasureEquiv_one`,
  `Iwasawa.mulLeftUnitMeasureEquiv_mul`, `Iwasawa.amiceTransform_map_mulLeft_eq_subst_binomCoord`,
  `Iwasawa.amiceTransform_map_mulLeft_unit_eq_binomCoordAlgEquiv`,
  `Iwasawa.amiceTransform_mulLeftUnitMeasureEquiv`, `Iwasawa.map_mulLeft_measureConv`,
  `Iwasawa.seriesMu_subst_binomCoord_unit`, `Iwasawa.seriesLambda_subst_binomCoord_unit`,
  `Iwasawa.measureSeriesMu_map_mulLeft_unit`, `Iwasawa.measureSeriesLambda_map_mulLeft_unit`,
  `Iwasawa.measureSeriesMu_phiMeasure_of_charP`, `Iwasawa.measureSeriesLambda_phiMeasure_of_charP`,
  `Iwasawa.measureSeriesMu_phiMeasure`, `Iwasawa.measureSeriesLambda_phiMeasure`.
* `Iwasawa.amiceTransform_unitRestriction_eq_unitSeriesProj`,
  `Iwasawa.amiceTransform_unitRestriction_eq_sub_subst_binomCoord`,
  `Iwasawa.unitRestriction_cartier_amice`, `Iwasawa.unitRestriction_map_mulLeft_unit_eq`,
  `Iwasawa.unitSeriesProj_subst_binomCoord_unit`, `Iwasawa.psiSeries_subst_binomCoord_unit`,
  `Iwasawa.measureSeriesMu_unitRestriction_map_mulLeft_unit`,
  `Iwasawa.measureSeriesLambda_unitRestriction_map_mulLeft_unit`,
  `Iwasawa.seriesMu_unitSeriesProj_subst_binomCoord_unit`,
  `Iwasawa.seriesLambda_unitSeriesProj_subst_binomCoord_unit`,
  `Iwasawa.rationalMeasure`, `Iwasawa.amiceTransform_rationalMeasure`,
  `Iwasawa.mul_amiceTransform_rationalMeasure`,
  `Iwasawa.cpadic_amiceTransform_unitRestriction_rootTranslation`,
  `Iwasawa.mul_amiceTransform_unitRestriction_eq_sub_sum_div`,
  `Iwasawa.amiceTransform_unitRestriction_eq_sub_inv_mul_sum_div`,
  `Iwasawa.amiceTransform_unitRestriction_rationalMeasure_eq_sub_inv_mul_sum_div`.
* `Iwasawa.dyadic_measure_conv_dilation_witness`,
  `Iwasawa.dyadic_rational_measure_averaging_witness`,
  `Iwasawa.ternary_measure_conv_dilation_witness`,
  `Iwasawa.ternary_rational_measure_mu_zero_witness`,
  `Iwasawa.measureSeriesMu_map_mulLeft_zero_ne`, `Iwasawa.unitRestriction_measureConv_dirac_ne`,
  `Iwasawa.amiceTransform_padic_not_surjective`.
-/

@[expose] public section

open IsDiscreteValuationRing IsLocalRing PowerSeries
open scoped AbstractMeasure Polynomial PowerSeries

namespace Iwasawa

open IntegralAmice

attribute [local instance] instAlgebraPadicIntPadicComplexInt
  instIsBoundedSMulPadicIntPadicComplexInt

/-! ### 1. Unified Mahler–Amice Duality, Convolution Algebra, and Binomial Moments -/

section UnifiedMahlerAmice
variable {p : ℕ} [Fact p.Prime]

/-- Forward evaluation of `padicIntMahlerEquiv` agrees with `AbstractMeasure.amiceTransform`. -/
@[simp] theorem padicIntMahlerEquiv_apply (μ : D(ℤ_[p], ℤ_[p])) :
    padicIntMahlerEquiv μ = μ.amiceTransform := by
  rw [padicIntMahlerEquiv_eq_amiceTransformEquiv, AbstractMeasure.amiceTransformEquiv_apply]

/-- Inverse Mahler expansion formula for `(padicIntMahlerEquiv).symm` on `C(ℤ_[p], ℤ_[p])`. -/
theorem padicIntMahlerEquiv_symm_apply (F : ℤ_[p]⟦X⟧) (f : C(ℤ_[p], ℤ_[p])) :
    (padicIntMahlerEquiv (p := p)).symm F f = ∑' n, PadicInt.mahlerEquiv ℤ_[p] f n * F.coeff n :=
  mahlerMeasureEquiv_symm_apply (p := p) (norm_le_one_padicInt (p := p)) F f

/-- Taking `amiceTransform` after `(padicIntMahlerEquiv).symm` recovers `F`. -/
@[simp] theorem amiceTransform_padicIntMahlerEquiv_symm (F : ℤ_[p]⟦X⟧) :
    ((padicIntMahlerEquiv (p := p)).symm F).amiceTransform = F := by
  rw [← padicIntMahlerEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Forward evaluation of `cpadicIntMahlerEquiv` agrees with `AbstractMeasure.amiceTransform`. -/
@[simp] theorem cpadicIntMahlerEquiv_apply (μ : D(ℤ_[p], 𝓞_ℂ_[p])) :
    cpadicIntMahlerEquiv μ = μ.amiceTransform := (rfl)

/-- Inverse Mahler expansion formula for `(cpadicIntMahlerEquiv).symm` on `C(ℤ_[p], 𝓞_ℂ_[p])`. -/
theorem cpadicIntMahlerEquiv_symm_apply (F : 𝓞_ℂ_[p]⟦X⟧) (f : C(ℤ_[p], 𝓞_ℂ_[p])) :
    (cpadicIntMahlerEquiv (p := p)).symm F f =
      ∑' n, PadicInt.mahlerEquiv 𝓞_ℂ_[p] f n * F.coeff n :=
  mahlerMeasureEquiv_symm_apply (p := p) (norm_le_one_ringOfIntegers_padicComplex (p := p)) F f

/-- Taking `amiceTransform` after `(cpadicIntMahlerEquiv).symm` recovers `F`. -/
@[simp] theorem amiceTransform_cpadicIntMahlerEquiv_symm (F : 𝓞_ℂ_[p]⟦X⟧) :
    ((cpadicIntMahlerEquiv (p := p)).symm F).amiceTransform = F := by
  rw [← cpadicIntMahlerEquiv_apply, LinearEquiv.apply_symm_apply]

section UnitBoundedAlgebra
variable {O : Type*} [NormedCommRing O] [Algebra ℤ_[p] O] [IsUltrametricDist O] [CompleteSpace O]
  [IsBoundedSMul ℤ_[p] O]

/-- **Unified Mahler–Amice Linear Duality** over any unit-bounded complete ultrametric `O`. -/
theorem mahler_amice_linear_duality (hO : ∀ a : O, ‖a‖ ≤ 1) (μ : D(ℤ_[p], O)) (F : O⟦X⟧)
    (f : C(ℤ_[p], O)) (n : ℕ) :
    (mahlerMeasureEquiv hO μ).coeff n = μ ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], O))) ∧
      (mahlerMeasureEquiv (p := p) hO).symm F f = ∑' k, PadicInt.mahlerEquiv O f k * F.coeff k ∧
      ‖μ f‖ ≤ ‖f‖ ∧
      (mahlerMeasureEquiv (p := p) hO).symm μ.amiceTransform = μ ∧
      ((mahlerMeasureEquiv (p := p) hO).symm F).amiceTransform = F := by
  refine ⟨coeff_mahlerMeasureEquiv hO μ n, mahlerMeasureEquiv_symm_apply hO F f,
    norm_measure_apply_le hO μ f, ?_, ?_⟩
  · rw [mahlerMeasureEquiv_symm_eq, mahlerSeriesMeasure_amiceTransform]
  · rw [mahlerMeasureEquiv_symm_eq, amiceTransform_mahlerSeriesMeasure]

/-- **Unified Mahler–Amice Convolution Algebra Theorem** over unit-bounded `O`. -/
theorem mahler_amice_convolution_algebra (hO : ∀ a : O, ‖a‖ ≤ 1) (μ ν : D(ℤ_[p], O))
    (F G : O⟦X⟧) :
    (measureConv μ ν).amiceTransform = μ.amiceTransform * ν.amiceTransform ∧
      (mahlerMeasureEquiv (p := p) hO).symm (F * G) =
        measureConv ((mahlerMeasureEquiv (p := p) hO).symm F)
          ((mahlerMeasureEquiv (p := p) hO).symm G) ∧
      (mahlerMeasureEquiv (p := p) hO).symm 1 = AbstractMeasure.dirac O 0 ∧
      ∀ ρ : D(Multiplicative ℤ_[p], O),
        mahlerMeasureAlgEquiv hO ρ = (ofAddMeasureEquiv ρ).amiceTransform := by
  refine ⟨amiceTransform_measureConv μ ν, mahlerMeasureEquiv_symm_mul hO F G,
    mahlerMeasureEquiv_symm_one hO, fun ρ ↦ ?_⟩
  rw [mahlerMeasureAlgEquiv_apply, amiceTransform_ofAddMeasureEquiv]

/-- Inverse Mahler transform of `CoordInvariance.binomCoord O a` is `dirac O a - dirac O 0`. -/
theorem mahlerMeasureEquiv_symm_binomCoord (hO : ∀ a : O, ‖a‖ ≤ 1) (a : ℤ_[p]) :
    (mahlerMeasureEquiv (p := p) hO).symm (CoordInvariance.binomCoord O a) =
      AbstractMeasure.dirac O a - AbstractMeasure.dirac O 0 := by
  rw [CoordInvariance.binomCoord_def, map_sub, mahlerMeasureEquiv_symm_binomialSeries,
    mahlerMeasureEquiv_symm_one]

end UnitBoundedAlgebra

/-- **Headline Specializations to `ℤ_[p]` and `𝓞_ℂ_[p]`** of Mahler–Amice isomorphisms. -/
theorem mahler_amice_padic_and_cpadic_isomorphisms (μ : D(ℤ_[p], ℤ_[p])) (ν : D(ℤ_[p], 𝓞_ℂ_[p])) :
    padicIntMahlerEquiv μ = μ.amiceTransform ∧
      (padicIntMahlerAlgEquiv (p := p)).toAlgHom = AbstractMeasure.amiceTransformₐ ∧
      cpadicIntMahlerEquiv ν = ν.amiceTransform ∧
      ∀ ρ : D(Multiplicative ℤ_[p], 𝓞_ℂ_[p]),
        cpadicIntMahlerAlgEquiv ρ = AbstractMeasure.amiceTransformₐ ρ :=
  ⟨padicIntMahlerEquiv_apply μ, padicIntMahlerAlgEquiv_toAlgHom, cpadicIntMahlerEquiv_apply ν,
    fun ρ ↦ mahlerMeasureAlgEquiv_apply (norm_le_one_ringOfIntegers_padicComplex (p := p)) ρ⟩

section MomentsAndBinomCoord
variable {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]

/-- **Dirac–Binomial Coordinate Identity**: `(dirac O a).amiceTransform = 1 + binomCoord O a`. -/
theorem amiceTransform_dirac_eq_one_add_binomCoord (a : ℤ_[p]) :
    (AbstractMeasure.dirac O a).amiceTransform = 1 + CoordInvariance.binomCoord O a := by
  rw [amiceTransform_dirac_eq_binomialSeries, CoordInvariance.one_add_binomCoord]

/-- Augmented Dirac difference `dirac O a - dirac O 0` has Amice transform `binomCoord O a`. -/
theorem amiceTransform_dirac_sub_dirac_zero (a : ℤ_[p]) :
    (AbstractMeasure.dirac O a - AbstractMeasure.dirac O 0).amiceTransform =
      CoordInvariance.binomCoord O a := by
  rw [map_sub, amiceTransform_dirac_eq_one_add_binomCoord, amiceTransform_dirac_zero,
    add_sub_cancel_left]

/-- At `a = 1`, `(dirac O 1 - dirac O 0).amiceTransform = X`. -/
theorem amiceTransform_dirac_one_sub_dirac_zero :
    (AbstractMeasure.dirac O (1 : ℤ_[p]) - AbstractMeasure.dirac O 0).amiceTransform =
      PowerSeries.X := by
  rw [amiceTransform_dirac_sub_dirac_zero, CoordInvariance.binomCoord_one]

/-- Action of `mahlerDerivation O` on `CoordInvariance.binomCoord O a`. -/
theorem mahlerDerivation_binomCoord (a : ℤ_[p]) :
    PowerSeries.mahlerDerivation O (CoordInvariance.binomCoord O a) =
      a • (1 + CoordInvariance.binomCoord O a) := by
  have h1 : PowerSeries.mahlerDerivation O 1 = 0 := by
    simpa only [PowerSeries.binomialSeries_zero, zero_smul] using
      mahlerDerivation_binomialSeries (O := O) (p := p) 0
  rw [CoordInvariance.binomCoord_def, map_sub, mahlerDerivation_binomialSeries, h1, sub_zero,
    add_sub_cancel]

/-- Total mass is multiplicative under additive convolution `measureConv`. -/
theorem measureConv_apply_one (μ ν : D(ℤ_[p], O)) : measureConv μ ν 1 = μ 1 * ν 1 := by
  rw [← constantCoeff_amiceTransform_eq_apply_one, amiceTransform_measureConv, map_mul,
    constantCoeff_amiceTransform_eq_apply_one, constantCoeff_amiceTransform_eq_apply_one]

/-- **Unified Dirac-Coordinate, Total-Mass, and Iterated Mahler-Derivation Moment Theorem**. -/
theorem amiceTransform_moments_and_dirac_coord (μ : D(ℤ_[p], O)) (a : ℤ_[p]) (k : ℕ) :
    (AbstractMeasure.dirac O a).amiceTransform = 1 + CoordInvariance.binomCoord O a ∧
      (μ.amiceTransform).constantCoeff = μ 1 ∧
      (μ.amiceTransform).coeff 1 = μ (ContinuousMap.id ℤ_[p] • (1 : C(ℤ_[p], O))) ∧
      ((PowerSeries.mahlerDerivation O)^[k] μ.amiceTransform).constantCoeff =
        μ ((ContinuousMap.id ℤ_[p] • (1 : C(ℤ_[p], O))) ^ k) ∧
      ∀ ν : D(ℤ_[p], O), measureConv μ ν 1 = μ 1 * ν 1 :=
  ⟨amiceTransform_dirac_eq_one_add_binomCoord a, constantCoeff_amiceTransform_eq_apply_one μ,
    coeff_one_amiceTransform μ, constantCoeff_iterate_mahlerDerivation_amiceTransform μ k,
    measureConv_apply_one μ⟩

end MomentsAndBinomCoord
end UnifiedMahlerAmice

/-! ### 2. Measure-Level Iwasawa $(\mu, \lambda)$-Invariants, Convolution, & Dilation Invariance -/

section MeasureInvariantsAndDilation
variable {p : ℕ} [Fact p.Prime]

/-- **Measure-level Iwasawa $\mu$-invariant** `TauCeti.Iwasawa.seriesMu O μ.amiceTransform`. -/
noncomputable def measureSeriesMu (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    (μ : D(ℤ_[p], O)) : ℕ :=
  TauCeti.Iwasawa.seriesMu O μ.amiceTransform

/-- **Measure-level Iwasawa $\lambda$-invariant** `seriesLambda O μ.amiceTransform`. -/
noncomputable def measureSeriesLambda (O : Type*) [CommRing O] [IsLocalRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    (μ : D(ℤ_[p], O)) : ℕ :=
  TauCeti.Iwasawa.seriesLambda O μ.amiceTransform

section BasicMeasureInvariants

/-- Definitional expansion of `measureSeriesMu`. -/
theorem measureSeriesMu_def (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    (μ : D(ℤ_[p], O)) :
    measureSeriesMu O μ = TauCeti.Iwasawa.seriesMu O μ.amiceTransform := (rfl)

/-- Definitional expansion of `measureSeriesLambda`. -/
theorem measureSeriesLambda_def (O : Type*) [CommRing O] [IsLocalRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    (μ : D(ℤ_[p], O)) :
    measureSeriesLambda O μ = TauCeti.Iwasawa.seriesLambda O μ.amiceTransform := (rfl)

/-- The zero measure has `measureSeriesMu` equal to `0`. -/
@[simp] theorem measureSeriesMu_zero (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O]
    [ContinuousSMul ℤ_[p] O] : measureSeriesMu O (0 : D(ℤ_[p], O)) = 0 := by
  rw [measureSeriesMu_def, map_zero, TauCeti.Iwasawa.seriesMu_zero]

/-- Over a local integral domain `O`, the zero measure has `measureSeriesLambda` equal to `0`. -/
@[simp] theorem measureSeriesLambda_zero (O : Type*) [CommRing O] [IsDomain O] [IsLocalRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] :
    measureSeriesLambda O (0 : D(ℤ_[p], O)) = 0 := by
  rw [measureSeriesLambda_def, map_zero, TauCeti.Iwasawa.seriesLambda_zero]

private lemma isUnit_amiceTransform_dirac {O : Type*} [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] (a : ℤ_[p]) :
    IsUnit (AbstractMeasure.dirac O a).amiceTransform := by
  rw [amiceTransform_dirac_eq_one_add_binomCoord, PowerSeries.isUnit_iff_constantCoeff, map_add,
    map_one, CoordInvariance.constantCoeff_binomCoord, add_zero]
  exact isUnit_one

/-- Every Dirac measure `AbstractMeasure.dirac O a` has `measureSeriesMu = 0`. -/
@[simp] theorem measureSeriesMu_dirac (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O]
    [ContinuousSMul ℤ_[p] O] (a : ℤ_[p]) :
    measureSeriesMu O (AbstractMeasure.dirac O a) = 0 :=
  TauCeti.Iwasawa.seriesMu_of_isUnit (isUnit_amiceTransform_dirac a)

/-- Every Dirac measure `AbstractMeasure.dirac O a` has `measureSeriesLambda = 0`. -/
@[simp] theorem measureSeriesLambda_dirac (O : Type*) [CommRing O] [IsLocalRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    (a : ℤ_[p]) : measureSeriesLambda O (AbstractMeasure.dirac O a) = 0 :=
  TauCeti.Iwasawa.seriesLambda_of_isUnit (isUnit_amiceTransform_dirac a)

/-- Concrete unconditional evaluation #1: `dirac ℤ_[p] 0` has `(μ, λ) = (0, 0)`. -/
theorem measureSeriesInvariants_dirac_zero_padic :
    measureSeriesMu ℤ_[p] (AbstractMeasure.dirac ℤ_[p] (0 : ℤ_[p])) = 0 ∧
      measureSeriesLambda ℤ_[p] (AbstractMeasure.dirac ℤ_[p] (0 : ℤ_[p])) = 0 :=
  ⟨measureSeriesMu_dirac ℤ_[p] 0, measureSeriesLambda_dirac ℤ_[p] 0⟩

/-- Concrete unconditional evaluation #2: `(p : ℤ_[p]) • dirac ℤ_[p] 1` has `(μ, λ) = (1, 0)`. -/
theorem measureSeriesInvariants_smul_prime_dirac_one_padic :
    measureSeriesMu ℤ_[p] ((p : ℤ_[p]) • AbstractMeasure.dirac ℤ_[p] (1 : ℤ_[p])) = 1 ∧
      measureSeriesLambda ℤ_[p] ((p : ℤ_[p]) • AbstractMeasure.dirac ℤ_[p] (1 : ℤ_[p])) = 0 := by
  have hu : IsUnit (AbstractMeasure.dirac ℤ_[p] (1 : ℤ_[p])).amiceTransform :=
    isUnit_amiceTransform_dirac 1
  have hassoc : Associated ((p : ℤ_[p]) • AbstractMeasure.dirac ℤ_[p] (1 : ℤ_[p])).amiceTransform
      ((C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1) := by
    refine Associated.symm ⟨hu.unit, ?_⟩
    rw [pow_one, map_smul, PowerSeries.smul_eq_C_mul]
    rfl
  refine ⟨?_, ?_⟩
  · rw [measureSeriesMu_def, TauCeti.Iwasawa.seriesMu_associated hassoc,
      TauCeti.Iwasawa.seriesMu_C_pow PadicInt.irreducible_p 1]
  · rw [measureSeriesLambda_def, TauCeti.Iwasawa.seriesLambda_associated hassoc,
      TauCeti.Iwasawa.seriesLambda_C_pow PadicInt.irreducible_p 1]

/-- Concrete unconditional evaluation #3: `dirac ℤ_[p] 1 - dirac ℤ_[p] 0` has `(μ, λ) = (0, 1)`. -/
theorem measureSeriesInvariants_dirac_one_sub_dirac_zero_padic :
    measureSeriesMu ℤ_[p]
        (AbstractMeasure.dirac ℤ_[p] (1 : ℤ_[p]) - AbstractMeasure.dirac ℤ_[p] 0) = 0 ∧
      measureSeriesLambda ℤ_[p]
        (AbstractMeasure.dirac ℤ_[p] (1 : ℤ_[p]) - AbstractMeasure.dirac ℤ_[p] 0) = 1 := by
  have hCp : (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 := fun h0 ↦ by
    have hc := congrArg PowerSeries.constantCoeff h0
    simp only [constantCoeff_C, map_zero] at hc
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hc
  obtain ⟨-, hmu_mul, hlam_mul, -⟩ := TauCeti.Iwasawa.seriesMu_and_seriesLambda_padic_witness p
  rw [TauCeti.Iwasawa.seriesMu_mul hCp PowerSeries.X_ne_zero, ← pow_one (C (p : ℤ_[p])),
    TauCeti.Iwasawa.seriesMu_C_pow PadicInt.irreducible_p 1] at hmu_mul
  rw [TauCeti.Iwasawa.seriesLambda_mul hCp PowerSeries.X_ne_zero, ← pow_one (C (p : ℤ_[p])),
    TauCeti.Iwasawa.seriesLambda_C_pow PadicInt.irreducible_p 1, zero_add] at hlam_mul
  rw [measureSeriesMu_def, measureSeriesLambda_def, amiceTransform_dirac_one_sub_dirac_zero]
  exact ⟨Nat.add_left_cancel (hmu_mul.trans (Nat.add_zero 1).symm), hlam_mul⟩

/-- Concrete unconditional evaluation #4: `p • (dirac ℤ_[p] 1 - dirac ℤ_[p] 0)` has `(1, 1)`. -/
theorem measureSeriesInvariants_smul_prime_dirac_sub_padic :
    measureSeriesMu ℤ_[p]
        ((p : ℤ_[p]) •
          (AbstractMeasure.dirac ℤ_[p] (1 : ℤ_[p]) - AbstractMeasure.dirac ℤ_[p] 0)) = 1 ∧
      measureSeriesLambda ℤ_[p]
        ((p : ℤ_[p]) •
          (AbstractMeasure.dirac ℤ_[p] (1 : ℤ_[p]) - AbstractMeasure.dirac ℤ_[p] 0)) = 1 := by
  obtain ⟨-, hmu, hlam, -⟩ := TauCeti.Iwasawa.seriesMu_and_seriesLambda_padic_witness p
  rw [measureSeriesMu_def, measureSeriesLambda_def, map_smul,
    amiceTransform_dirac_one_sub_dirac_zero, PowerSeries.smul_eq_C_mul]
  exact ⟨hmu, hlam⟩

end BasicMeasureInvariants

section ConvolutionAdditivity
variable {O : Type*} [NormedCommRing O] [Algebra ℤ_[p] O]
  [IsUltrametricDist O] [CompleteSpace O] [IsBoundedSMul ℤ_[p] O]

/-- Over a complete ultrametric contractive `ℤ_[p]`-algebra `O`, `μ.amiceTransform = 0 ↔ μ = 0`. -/
theorem amiceTransform_eq_zero_iff (μ : D(ℤ_[p], O)) : μ.amiceTransform = 0 ↔ μ = 0 :=
  map_eq_zero_iff AbstractMeasure.amiceTransform AbstractMeasure.injective_amiceTransform

/-- Over a complete ultrametric contractive `ℤ_[p]`-algebra `O`, `μ.amiceTransform ≠ 0 ↔ μ ≠ 0`. -/
theorem amiceTransform_ne_zero_iff (μ : D(ℤ_[p], O)) : μ.amiceTransform ≠ 0 ↔ μ ≠ 0 :=
  map_ne_zero_iff AbstractMeasure.amiceTransform AbstractMeasure.injective_amiceTransform

/-- **Domain Integrity of Additive Measure Convolution**: `μ ≠ 0` and `ν ≠ 0` imply
`measureConv μ ν ≠ 0` over any complete ultrametric domain `O`. -/
theorem measureConv_ne_zero [IsDomain O] {μ ν : D(ℤ_[p], O)} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    measureConv μ ν ≠ 0 := by
  rw [← amiceTransform_ne_zero_iff, amiceTransform_measureConv]
  exact mul_ne_zero ((amiceTransform_ne_zero_iff μ).mpr hμ) ((amiceTransform_ne_zero_iff ν).mpr hν)

/-- **Convolution Additivity of `measureSeriesMu`** on nonzero measures. -/
theorem measureSeriesMu_measureConv [IsDomain O] [IsDiscreteValuationRing O] {μ ν : D(ℤ_[p], O)}
    (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    measureSeriesMu O (measureConv μ ν) = measureSeriesMu O μ + measureSeriesMu O ν := by
  rw [measureSeriesMu_def, measureSeriesMu_def, measureSeriesMu_def, amiceTransform_measureConv,
    TauCeti.Iwasawa.seriesMu_mul ((amiceTransform_ne_zero_iff μ).mpr hμ)
      ((amiceTransform_ne_zero_iff ν).mpr hν)]

/-- **Convolution Additivity of `measureSeriesLambda`** on nonzero measures. -/
theorem measureSeriesLambda_measureConv [IsDomain O] [IsDiscreteValuationRing O]
    {μ ν : D(ℤ_[p], O)} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    measureSeriesLambda O (measureConv μ ν) =
      measureSeriesLambda O μ + measureSeriesLambda O ν := by
  rw [measureSeriesLambda_def, measureSeriesLambda_def, measureSeriesLambda_def,
    amiceTransform_measureConv,
    TauCeti.Iwasawa.seriesLambda_mul ((amiceTransform_ne_zero_iff μ).mpr hμ)
      ((amiceTransform_ne_zero_iff ν).mpr hν)]

end ConvolutionAdditivity

section MeasureDilation

/-- **Unit Dilation Linear Automorphism on Measures** along `ContinuousMap.mulLeft (c : ℤ_[p])`. -/
noncomputable def mulLeftUnitMeasureEquiv (O : Type*) [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] (c : ℤ_[p]ˣ) : D(ℤ_[p], O) ≃ₗ[O] D(ℤ_[p], O) :=
  LinearEquiv.ofLinearMap
    (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])))
    (AbstractMeasure.map (ContinuousMap.mulLeft ((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p])))
    (LinearMap.ext fun μ ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, AbstractMeasure.map_map]
      have hcomp : (ContinuousMap.mulLeft (c : ℤ_[p])).comp
          (ContinuousMap.mulLeft ((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) = ContinuousMap.id ℤ_[p] := by
        ext x
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mulLeft, ← mul_assoc,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, ContinuousMap.id_apply]
      rw [hcomp, AbstractMeasure.map_id])
    (LinearMap.ext fun μ ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, AbstractMeasure.map_map]
      have hcomp : (ContinuousMap.mulLeft ((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p])).comp
          (ContinuousMap.mulLeft (c : ℤ_[p])) = ContinuousMap.id ℤ_[p] := by
        ext x
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mulLeft, ← mul_assoc,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, ContinuousMap.id_apply]
      rw [hcomp, AbstractMeasure.map_id])

/-- Applying `mulLeftUnitMeasureEquiv O c` pushes a measure forward along `x ↦ c * x`. -/
@[simp] theorem mulLeftUnitMeasureEquiv_apply (O : Type*) [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] (c : ℤ_[p]ˣ) (μ : D(ℤ_[p], O)) :
    mulLeftUnitMeasureEquiv O c μ = AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ :=
  (rfl)

/-- The inverse of `mulLeftUnitMeasureEquiv O c` is `mulLeftUnitMeasureEquiv O c⁻¹`. -/
@[simp] theorem mulLeftUnitMeasureEquiv_symm (O : Type*) [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] (c : ℤ_[p]ˣ) :
    (mulLeftUnitMeasureEquiv O c).symm = mulLeftUnitMeasureEquiv O c⁻¹ :=
  LinearEquiv.ext fun _ ↦ rfl

/-- At `c = 1`, `mulLeftUnitMeasureEquiv O 1` is the identity equivalence. -/
@[simp] theorem mulLeftUnitMeasureEquiv_one (O : Type*) [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] :
    mulLeftUnitMeasureEquiv O (1 : ℤ_[p]ˣ) = LinearEquiv.refl O D(ℤ_[p], O) := by
  ext μ f
  rw [mulLeftUnitMeasureEquiv_apply, Units.val_one, AbstractMeasure.map_apply,
    LinearEquiv.refl_apply]
  congr 1
  ext x
  simp

/-- Multiplicative group action law for `mulLeftUnitMeasureEquiv`. -/
theorem mulLeftUnitMeasureEquiv_mul (O : Type*) [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] (c₁ c₂ : ℤ_[p]ˣ) :
    mulLeftUnitMeasureEquiv O (c₁ * c₂) =
      (mulLeftUnitMeasureEquiv O c₂).trans (mulLeftUnitMeasureEquiv O c₁) := by
  ext μ f
  rw [mulLeftUnitMeasureEquiv_apply, LinearEquiv.trans_apply, mulLeftUnitMeasureEquiv_apply,
    mulLeftUnitMeasureEquiv_apply, AbstractMeasure.map_map, AbstractMeasure.map_apply,
    AbstractMeasure.map_apply]
  congr 1
  ext x
  simp [mul_assoc]

/-- **Measure Dilation Coordinate Law**: pushforward along `x ↦ a * x` substitutes `binomCoord`. -/
theorem amiceTransform_map_mulLeft_eq_subst_binomCoord {O : Type*} [CommRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [T2Space O] [Algebra ℤ_[p] O]
    [ContinuousSMul ℤ_[p] O] (μ : D(ℤ_[p], O)) (a : ℤ_[p]) :
    (AbstractMeasure.map (ContinuousMap.mulLeft a) μ).amiceTransform =
      μ.amiceTransform.subst (CoordInvariance.binomCoord O a) := by
  rw [AbstractMeasure.amiceTransform_map_mulLeft, CoordInvariance.binomCoord_def]

/-- **Unit Measure Dilation Automorphism Law** via `CoordInvariance.binomCoordAlgEquiv`. -/
theorem amiceTransform_map_mulLeft_unit_eq_binomCoordAlgEquiv {O : Type*} [CommRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [T2Space O] [Algebra ℤ_[p] O]
    [ContinuousSMul ℤ_[p] O] (μ : D(ℤ_[p], O)) (c : ℤ_[p]ˣ) :
    (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ).amiceTransform =
      CoordInvariance.binomCoordAlgEquiv O c μ.amiceTransform := by
  rw [amiceTransform_map_mulLeft_eq_subst_binomCoord, CoordInvariance.binomCoordAlgEquiv_apply]

/-- Intertwining of `mulLeftUnitMeasureEquiv O c` and `CoordInvariance.binomCoordAlgEquiv O c`. -/
theorem amiceTransform_mulLeftUnitMeasureEquiv {O : Type*} [CommRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [T2Space O] [Algebra ℤ_[p] O]
    [ContinuousSMul ℤ_[p] O] (c : ℤ_[p]ˣ) (μ : D(ℤ_[p], O)) :
    (mulLeftUnitMeasureEquiv O c μ).amiceTransform =
      CoordInvariance.binomCoordAlgEquiv O c μ.amiceTransform :=
  amiceTransform_map_mulLeft_unit_eq_binomCoordAlgEquiv μ c

/-- Measure dilation by `a : ℤ_[p]` distributes over `measureConv`. -/
theorem map_mulLeft_measureConv {O : Type*} [NormedCommRing O] [Algebra ℤ_[p] O]
    [IsUltrametricDist O] [CompleteSpace O] [IsBoundedSMul ℤ_[p] O]
    (a : ℤ_[p]) (μ ν : D(ℤ_[p], O)) :
    AbstractMeasure.map (ContinuousMap.mulLeft a) (measureConv μ ν) =
      measureConv (AbstractMeasure.map (ContinuousMap.mulLeft a) μ)
        (AbstractMeasure.map (ContinuousMap.mulLeft a) ν) := by
  apply AbstractMeasure.injective_amiceTransform
  rw [amiceTransform_map_mulLeft_eq_subst_binomCoord, amiceTransform_measureConv,
    amiceTransform_measureConv, amiceTransform_map_mulLeft_eq_subst_binomCoord,
    amiceTransform_map_mulLeft_eq_subst_binomCoord,
    PowerSeries.subst_mul (CoordInvariance.hasSubst_binomCoord O a)]

end MeasureDilation

section DilationAndFrobeniusInvariance

/-- Power-series $\mathbb{Z}_p^\times$-coordinate invariance of `TauCeti.Iwasawa.seriesMu`. -/
theorem seriesMu_subst_binomCoord_unit {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] (c : ℤ_[p]ˣ) (F : O⟦X⟧) :
    TauCeti.Iwasawa.seriesMu O (F.subst (CoordInvariance.binomCoord O (c : ℤ_[p]))) =
      TauCeti.Iwasawa.seriesMu O F :=
  CoordInvariance.seriesMu_subst_binomCoord_unit c F

/-- Power-series $\mathbb{Z}_p^\times$-coordinate invariance of `TauCeti.Iwasawa.seriesLambda`. -/
theorem seriesLambda_subst_binomCoord_unit {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[p] O]
    (c : ℤ_[p]ˣ) (F : O⟦X⟧) :
    TauCeti.Iwasawa.seriesLambda O (F.subst (CoordInvariance.binomCoord O (c : ℤ_[p]))) =
      TauCeti.Iwasawa.seriesLambda O F :=
  CoordInvariance.seriesLambda_subst_binomCoord_unit c F

/-- **Headline $\mathbb{Z}_p^\times$-Dilation Invariance of `measureSeriesMu`**. -/
@[simp] theorem measureSeriesMu_map_mulLeft_unit {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] (c : ℤ_[p]ˣ) (μ : D(ℤ_[p], O)) :
    measureSeriesMu O (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ) =
      measureSeriesMu O μ := by
  rw [measureSeriesMu_def, measureSeriesMu_def, amiceTransform_map_mulLeft_eq_subst_binomCoord,
    CoordInvariance.seriesMu_subst_binomCoord_unit]

/-- **Headline $\mathbb{Z}_p^\times$-Dilation Invariance of `measureSeriesLambda`**. -/
@[simp] theorem measureSeriesLambda_map_mulLeft_unit {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
    [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] (c : ℤ_[p]ˣ) (μ : D(ℤ_[p], O)) :
    measureSeriesLambda O (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ) =
      measureSeriesLambda O μ := by
  rw [measureSeriesLambda_def, measureSeriesLambda_def,
    amiceTransform_map_mulLeft_eq_subst_binomCoord,
    CoordInvariance.seriesLambda_subst_binomCoord_unit]

/-- Over a topological DVR `O` of residue characteristic `p`, `phiMeasure` preserves $\mu$. -/
theorem measureSeriesMu_phiMeasure_of_charP {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) p]
    [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    (μ : D(ℤ_[p], O)) :
    measureSeriesMu O (AbstractMeasure.phiMeasure μ) = measureSeriesMu O μ := by
  rw [measureSeriesMu_def, measureSeriesMu_def, AbstractMeasure.amiceTransform_phiMeasure,
    CoordInvariance.seriesMu_subst_one_add_X_pow_sub_one (p := p)]

/-- Over a complete topological DVR `O` of residue characteristic `p`, `phiMeasure` scales $\lambda$
by `p`. -/
theorem measureSeriesLambda_phiMeasure_of_charP {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]
    [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    (μ : D(ℤ_[p], O)) :
    measureSeriesLambda O (AbstractMeasure.phiMeasure μ) = p * measureSeriesLambda O μ := by
  rw [measureSeriesLambda_def, measureSeriesLambda_def, AbstractMeasure.amiceTransform_phiMeasure,
    CoordInvariance.seriesLambda_subst_one_add_X_pow_sub_one (p := p)]

/-- **Frobenius Pushforward $\mu$-Invariance Law** on `D(ℤ_[p], ℤ_[p])`. -/
@[simp] theorem measureSeriesMu_phiMeasure (μ : D(ℤ_[p], ℤ_[p])) :
    measureSeriesMu ℤ_[p] (AbstractMeasure.phiMeasure μ) = measureSeriesMu ℤ_[p] μ := by
  rw [measureSeriesMu_def, measureSeriesMu_def, AbstractMeasure.amiceTransform_phiMeasure,
    CoordInvariance.seriesMu_subst_one_add_X_pow_sub_one_padic]

/-- **Frobenius Pushforward $\lambda$-Scaling Law** on `D(ℤ_[p], ℤ_[p])`. -/
@[simp] theorem measureSeriesLambda_phiMeasure (μ : D(ℤ_[p], ℤ_[p])) :
    measureSeriesLambda ℤ_[p] (AbstractMeasure.phiMeasure μ) =
      p * measureSeriesLambda ℤ_[p] μ := by
  rw [measureSeriesLambda_def, measureSeriesLambda_def, AbstractMeasure.amiceTransform_phiMeasure,
    ← CoordInvariance.binomCoord_natCast (p := p) ℤ_[p] p,
    CoordInvariance.seriesLambda_subst_binomCoord_prime_padic]

end DilationAndFrobeniusInvariance
end MeasureInvariantsAndDilation

/-! ### 3. Unit Restriction via $1 - \varphi \circ \psi$ and Cyclotomic $p$-th Root Averaging -/

section UnitRestrictionAndAveraging
variable {p : ℕ} [Fact p.Prime]

/-- Amice intertwining of `AbstractMeasure.unitRestriction` and `UnitRestriction.unitSeriesProj`. -/
theorem amiceTransform_unitRestriction_eq_unitSeriesProj (μ : D(ℤ_[p], ℤ_[p])) :
    (AbstractMeasure.unitRestriction μ).amiceTransform =
      UnitRestriction.unitSeriesProj p μ.amiceTransform :=
  UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj μ

/-- **Cartier–Binomial Unit-Restriction Formula** via `CoordInvariance.binomCoord ℤ_[p] p`. -/
theorem amiceTransform_unitRestriction_eq_sub_subst_binomCoord (μ : D(ℤ_[p], ℤ_[p])) :
    (AbstractMeasure.unitRestriction μ).amiceTransform =
      μ.amiceTransform -
        (TauCeti.psiSeries p μ.amiceTransform).subst
          (CoordInvariance.binomCoord ℤ_[p] (p : ℤ_[p])) := by
  rw [UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj,
    UnitRestriction.unitSeriesProj_apply, UnitRestriction.frobSubst_apply,
    CoordInvariance.binomCoord_natCast]

/-- **Unified Measure–Series Cartier Decomposition** on `D(ℤ_[p], ℤ_[p])`. -/
theorem unitRestriction_cartier_amice (μ : D(ℤ_[p], ℤ_[p])) :
    AbstractMeasure.unitRestriction μ +
        AbstractMeasure.phiMeasure (AbstractMeasure.psiMeasure μ) = μ ∧
      (AbstractMeasure.unitRestriction μ).amiceTransform =
        UnitRestriction.unitSeriesProj p μ.amiceTransform ∧
      UnitRestriction.unitSeriesProj p μ.amiceTransform =
        μ.amiceTransform -
          (TauCeti.psiSeries p μ.amiceTransform).subst
            (CoordInvariance.binomCoord ℤ_[p] (p : ℤ_[p])) ∧
      TauCeti.psiSeries p (AbstractMeasure.unitRestriction μ).amiceTransform = 0 := by
  refine ⟨?_, UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj μ, ?_, ?_⟩
  · rw [AbstractMeasure.phiMeasure_psiMeasure, add_comm,
      AbstractMeasure.restrictMultiples_add_unitRestriction]
  · rw [← UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj,
      amiceTransform_unitRestriction_eq_sub_subst_binomCoord]
  · rw [UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj,
      UnitRestriction.psiSeries_unitSeriesProj]

/-- **Unit-Dilation Equivariance of `AbstractMeasure.unitRestriction`**. -/
theorem unitRestriction_map_mulLeft_unit_eq {O : Type*} [NormedCommRing O] (c : ℤ_[p]ˣ)
    (μ : D(ℤ_[p], O)) :
    AbstractMeasure.unitRestriction (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ) =
      AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p]))
        (AbstractMeasure.unitRestriction μ) :=
  AbstractMeasure.unitRestriction_map_mulLeft_unit μ c

/-- **Unit-Coordinate Equivariance of `UnitRestriction.unitSeriesProj`** on `ℤ_[p]⟦X⟧`. -/
theorem unitSeriesProj_subst_binomCoord_unit (c : ℤ_[p]ˣ) (F : ℤ_[p]⟦X⟧) :
    UnitRestriction.unitSeriesProj p (F.subst (CoordInvariance.binomCoord ℤ_[p] (c : ℤ_[p]))) =
      (UnitRestriction.unitSeriesProj p F).subst
        (CoordInvariance.binomCoord ℤ_[p] (c : ℤ_[p])) := by
  let μ : D(ℤ_[p], ℤ_[p]) := (padicIntMahlerEquiv (p := p)).symm F
  have hF : μ.amiceTransform = F := amiceTransform_padicIntMahlerEquiv_symm F
  rw [← hF, ← amiceTransform_map_mulLeft_eq_subst_binomCoord,
    ← UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj,
    AbstractMeasure.unitRestriction_map_mulLeft_unit,
    amiceTransform_map_mulLeft_eq_subst_binomCoord,
    UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj]

/-- **Unit-Coordinate Equivariance of `TauCeti.psiSeries`** on `ℤ_[p]⟦X⟧`. -/
theorem psiSeries_subst_binomCoord_unit (c : ℤ_[p]ˣ) (F : ℤ_[p]⟦X⟧) :
    TauCeti.psiSeries p (F.subst (CoordInvariance.binomCoord ℤ_[p] (c : ℤ_[p]))) =
      (TauCeti.psiSeries p F).subst (CoordInvariance.binomCoord ℤ_[p] (c : ℤ_[p])) := by
  apply UnitRestriction.frobSubst_injective p
  have hcomm : ∀ G : ℤ_[p]⟦X⟧,
      UnitRestriction.frobSubst p ℤ_[p] (G.subst (CoordInvariance.binomCoord ℤ_[p] (c : ℤ_[p]))) =
        (UnitRestriction.frobSubst p ℤ_[p] G).subst
          (CoordInvariance.binomCoord ℤ_[p] (c : ℤ_[p])) := fun G ↦ by
    rw [UnitRestriction.frobSubst_apply, UnitRestriction.frobSubst_apply,
      ← CoordInvariance.binomCoord_natCast (p := p) ℤ_[p] p,
      CoordInvariance.subst_subst_binomCoord, CoordInvariance.subst_subst_binomCoord, mul_comm]
  have hproj := unitSeriesProj_subst_binomCoord_unit (p := p) c F
  rw [UnitRestriction.unitSeriesProj_apply, UnitRestriction.unitSeriesProj_apply,
    PowerSeries.subst_sub (CoordInvariance.hasSubst_binomCoord ℤ_[p] (c : ℤ_[p])), ← hcomm] at hproj
  linear_combination -hproj

/-- **$\mathbb{Z}_p^\times$-Dilation Invariance of `measureSeriesMu` on Unit Restriction**. -/
theorem measureSeriesMu_unitRestriction_map_mulLeft_unit {O : Type*} [NormedCommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [IsBoundedSMul ℤ_[p] O]
    (c : ℤ_[p]ˣ) (μ : D(ℤ_[p], O)) :
    measureSeriesMu O
        (AbstractMeasure.unitRestriction
          (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ)) =
      measureSeriesMu O (AbstractMeasure.unitRestriction μ) := by
  rw [AbstractMeasure.unitRestriction_map_mulLeft_unit, measureSeriesMu_map_mulLeft_unit]

/-- **$\mathbb{Z}_p^\times$-Dilation Invariance of `measureSeriesLambda` on Unit Restriction**. -/
theorem measureSeriesLambda_unitRestriction_map_mulLeft_unit {O : Type*} [NormedCommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Algebra ℤ_[p] O] [IsBoundedSMul ℤ_[p] O] (c : ℤ_[p]ˣ) (μ : D(ℤ_[p], O)) :
    measureSeriesLambda O
        (AbstractMeasure.unitRestriction
          (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ)) =
      measureSeriesLambda O (AbstractMeasure.unitRestriction μ) := by
  rw [AbstractMeasure.unitRestriction_map_mulLeft_unit, measureSeriesLambda_map_mulLeft_unit]

/-- Power-series $\mathbb{Z}_p^\times$-invariance of `seriesMu` after `unitSeriesProj p`. -/
theorem seriesMu_unitSeriesProj_subst_binomCoord_unit (c : ℤ_[p]ˣ) (F : ℤ_[p]⟦X⟧) :
    TauCeti.Iwasawa.seriesMu ℤ_[p]
        (UnitRestriction.unitSeriesProj p
          (F.subst (CoordInvariance.binomCoord ℤ_[p] (c : ℤ_[p])))) =
      TauCeti.Iwasawa.seriesMu ℤ_[p] (UnitRestriction.unitSeriesProj p F) := by
  rw [unitSeriesProj_subst_binomCoord_unit, CoordInvariance.seriesMu_subst_binomCoord_unit]

/-- Power-series $\mathbb{Z}_p^\times$-invariance of `seriesLambda` after `unitSeriesProj p`. -/
theorem seriesLambda_unitSeriesProj_subst_binomCoord_unit (c : ℤ_[p]ˣ) (F : ℤ_[p]⟦X⟧) :
    TauCeti.Iwasawa.seriesLambda ℤ_[p]
        (UnitRestriction.unitSeriesProj p
          (F.subst (CoordInvariance.binomCoord ℤ_[p] (c : ℤ_[p])))) =
      TauCeti.Iwasawa.seriesLambda ℤ_[p] (UnitRestriction.unitSeriesProj p F) := by
  rw [unitSeriesProj_subst_binomCoord_unit, CoordInvariance.seriesLambda_subst_binomCoord_unit]

/-- **Canonical Rational Measure** `A⁻¹(P * Q⁻¹)` on `ℤ_[p]` for `P, Q : Polynomial ℤ_[p]`. -/
noncomputable def rationalMeasure (P Q : Polynomial ℤ_[p]) : D(ℤ_[p], ℤ_[p]) :=
  (padicIntMahlerEquiv (p := p)).symm ((P : ℤ_[p]⟦X⟧) * Ring.inverse (Q : ℤ_[p]⟦X⟧))

/-- The Amice transform of `rationalMeasure P Q` is `P * Ring.inverse Q` in `ℤ_[p]⟦X⟧`. -/
@[simp] theorem amiceTransform_rationalMeasure (P Q : Polynomial ℤ_[p]) :
    (rationalMeasure (p := p) P Q).amiceTransform =
      (P : ℤ_[p]⟦X⟧) * Ring.inverse (Q : ℤ_[p]⟦X⟧) :=
  amiceTransform_padicIntMahlerEquiv_symm _

/-- Whenever `IsUnit (Q.coeff 0)`, `rationalMeasure P Q` satisfies `(Q : ℤ_[p]⟦X⟧) * A_μ = P`. -/
theorem mul_amiceTransform_rationalMeasure (P Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0)) :
    (Q : ℤ_[p]⟦X⟧) * (rationalMeasure (p := p) P Q).amiceTransform = P := by
  have hQu : IsUnit (Q : ℤ_[p]⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]
    exact hQ
  rw [amiceTransform_rationalMeasure, mul_comm (P : ℤ_[p]⟦X⟧), ← mul_assoc,
    Ring.mul_inverse_cancel _ hQu, one_mul]

/-- **Integral `𝓞_ℂ_[p]` Cyclotomic $p$-th Root Averaging for Unit-Restricted Measures**. -/
theorem cpadic_amiceTransform_unitRestriction_rootTranslation {ζ : 𝓞_ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (μ : D(ℤ_[p], ℤ_[p])) :
    (p : PowerSeries 𝓞_ℂ_[p]) *
        PowerSeries.map (PadicComplex.integralCoefficientMap p)
          (AbstractMeasure.unitRestriction μ).amiceTransform =
      (p : PowerSeries 𝓞_ℂ_[p]) *
        PowerSeries.map (PadicComplex.integralCoefficientMap p) μ.amiceTransform -
        ∑ i : Fin p,
          TauCeti.IwasawaAveraging.rootTranslation p ζ hζ.pow_eq_one (i : ℕ) μ.amiceTransform := by
  rw [UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj,
    UnitRestriction.mul_map_unitSeriesProj_eq_sub_sum_rootTranslation hζ]

/-- **Scaled Cyclotomic $p$-th Root Averaging Formula for Rational Measures** over `ℂ_[p]`. -/
theorem mul_amiceTransform_unitRestriction_eq_sub_sum_div {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (P Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0))
    (μ : D(ℤ_[p], ℤ_[p])) (hμ : (Q : ℤ_[p]⟦X⟧) * μ.amiceTransform = P) :
    (p : FractionRing ℂ_[p]⟦X⟧) *
        algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
          (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
            (AbstractMeasure.unitRestriction μ).amiceTransform) =
      (p : FractionRing ℂ_[p]⟦X⟧) *
        algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
          (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
            μ.amiceTransform) -
        ∑ i : Fin p,
          algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
            (P.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
              (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
          algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
            (Q.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
              (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) := by
  rw [UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj]
  exact UnitRestriction.mul_map_unitSeriesProj_eq_sub_sum_div hζ P Q hQ μ.amiceTransform hμ

/-- **Headline Cyclotomic $p$-th Root Averaging Formula (`1 - p⁻¹ ∑_{ζ^p = 1}`)** over `ℂ_[p]` for
any rational measure `μ : D(ℤ_[p], ℤ_[p])` with `(Q : ℤ_[p]⟦X⟧) * μ.amiceTransform = P`. -/
theorem amiceTransform_unitRestriction_eq_sub_inv_mul_sum_div {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (P Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0))
    (μ : D(ℤ_[p], ℤ_[p])) (hμ : (Q : ℤ_[p]⟦X⟧) * μ.amiceTransform = P) :
    algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
        (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
          (AbstractMeasure.unitRestriction μ).amiceTransform) =
      algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
        (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
          μ.amiceTransform) -
        (p : FractionRing ℂ_[p]⟦X⟧)⁻¹ *
          ∑ i : Fin p,
            algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
              (P.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
                (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
            algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
              (Q.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
                (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) := by
  rw [UnitRestriction.amiceTransform_unitRestriction_eq_unitSeriesProj]
  exact UnitRestriction.map_unitSeriesProj_eq_sub_inv_mul_sum_div hζ P Q hQ μ.amiceTransform hμ

/-- Specialization of Sinnott's `1 - p⁻¹ ∑_{ζ^p = 1}` formula to `rationalMeasure P Q`. -/
theorem amiceTransform_unitRestriction_rationalMeasure_eq_sub_inv_mul_sum_div {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (P Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0)) :
    algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
        (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
          (AbstractMeasure.unitRestriction (rationalMeasure (p := p) P Q)).amiceTransform) =
      algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
        (PowerSeries.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)
          (rationalMeasure (p := p) P Q).amiceTransform) -
        (p : FractionRing ℂ_[p]⟦X⟧)⁻¹ *
          ∑ i : Fin p,
            algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
              (P.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
                (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
            algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)
              (Q.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
                (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) :=
  amiceTransform_unitRestriction_eq_sub_inv_mul_sum_div hζ P Q hQ (rationalMeasure P Q)
    (mul_amiceTransform_rationalMeasure P Q hQ)

end UnitRestrictionAndAveraging

/-! ### 4. Concrete Non-Vacuity Witnesses and Measure-Level Sharpness Counterexamples -/

section WitnessesAndSharpness

private lemma prime_smul_dirac_one_ne_zero (p : ℕ) [Fact p.Prime] :
    ((p : ℤ_[p]) • AbstractMeasure.dirac ℤ_[p] (1 : ℤ_[p])) ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun ν : D(ℤ_[p], ℤ_[p]) ↦ ν.amiceTransform.constantCoeff) h0
  have h1 := amiceTransform_dirac_natCast (O := ℤ_[p]) (p := p) 1
  simp only [Nat.cast_one, pow_one] at h1
  rw [map_smul, h1, PowerSeries.smul_eq_C_mul, map_mul, constantCoeff_C, map_add, map_one,
    constantCoeff_X, add_zero, mul_one, map_zero, map_zero] at hc
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hc

private lemma eisenstein_quad_conv_dilation_witness (p : ℕ) [Fact p.Prime] :
    let μ₁ : D(ℤ_[p], ℤ_[p]) := (p : ℤ_[p]) • AbstractMeasure.dirac ℤ_[p] 1
    let μ₂ : D(ℤ_[p], ℤ_[p]) := (padicIntMahlerEquiv (p := p)).symm (C (p : ℤ_[p]) + X ^ 2)
    let μ : D(ℤ_[p], ℤ_[p]) := measureConv μ₁ μ₂
    let c : ℤ_[p]ˣ := -1
    μ ≠ 0 ∧
      AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ₂ ≠ μ₂ ∧
      measureSeriesMu ℤ_[p] μ = 1 ∧
      measureSeriesLambda ℤ_[p] μ = 2 ∧
      measureSeriesMu ℤ_[p] (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ) = 1 ∧
      measureSeriesLambda ℤ_[p] (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ) = 2 ∧
      measureSeriesLambda ℤ_[p] (AbstractMeasure.phiMeasure μ) = 2 * p := by
  intro μ₁ μ₂ μ c
  obtain ⟨hF0, hF_ne, hF_mu, -, hF_lam, -⟩ := CoordInvariance.binomCoord_neg_one_witness p
  have hμ₁_ne : μ₁ ≠ 0 := prime_smul_dirac_one_ne_zero p
  have hμ₂_amice : μ₂.amiceTransform = C (p : ℤ_[p]) + X ^ 2 :=
    amiceTransform_padicIntMahlerEquiv_symm _
  have hμ₂_ne : μ₂ ≠ 0 := (amiceTransform_ne_zero_iff μ₂).mp (hμ₂_amice ▸ hF0)
  have hμ_ne : μ ≠ 0 := measureConv_ne_zero hμ₁_ne hμ₂_ne
  have hmap_ne : AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[p])) μ₂ ≠ μ₂ := fun heq ↦ by
    have ham := congrArg AbstractMeasure.amiceTransform heq
    rw [amiceTransform_map_mulLeft_eq_subst_binomCoord, hμ₂_amice] at ham
    exact hF_ne ham
  obtain ⟨hμ₁_mu, hμ₁_lam⟩ := measureSeriesInvariants_smul_prime_dirac_one_padic (p := p)
  have hμ_mu : measureSeriesMu ℤ_[p] μ = 1 := by
    rw [measureSeriesMu_measureConv hμ₁_ne hμ₂_ne, hμ₁_mu, measureSeriesMu_def, hμ₂_amice, hF_mu]
  have hμ_lam : measureSeriesLambda ℤ_[p] μ = 2 := by
    rw [measureSeriesLambda_measureConv hμ₁_ne hμ₂_ne, hμ₁_lam, measureSeriesLambda_def, hμ₂_amice,
      hF_lam, zero_add]
  refine ⟨hμ_ne, hmap_ne, hμ_mu, hμ_lam, ?_, ?_, ?_⟩
  · rw [measureSeriesMu_map_mulLeft_unit, hμ_mu]
  · rw [measureSeriesLambda_map_mulLeft_unit, hμ_lam]
  · rw [measureSeriesLambda_phiMeasure, hμ_lam, mul_comm]

/-- **Explicit Dyadic ($p = 2$) Measure Convolution, $c = -1$ Dilation, and Frobenius Witness**. -/
theorem dyadic_measure_conv_dilation_witness :
    let μ₁ : D(ℤ_[2], ℤ_[2]) := (2 : ℤ_[2]) • AbstractMeasure.dirac ℤ_[2] 1
    let μ₂ : D(ℤ_[2], ℤ_[2]) := (padicIntMahlerEquiv (p := 2)).symm (C (2 : ℤ_[2]) + X ^ 2)
    let μ : D(ℤ_[2], ℤ_[2]) := measureConv μ₁ μ₂
    let c : ℤ_[2]ˣ := -1
    μ ≠ 0 ∧
      AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[2])) μ₂ ≠ μ₂ ∧
      measureSeriesMu ℤ_[2] μ = 1 ∧
      measureSeriesLambda ℤ_[2] μ = 2 ∧
      measureSeriesMu ℤ_[2] (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[2])) μ) = 1 ∧
      measureSeriesLambda ℤ_[2] (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[2])) μ) = 2 ∧
      measureSeriesLambda ℤ_[2] (AbstractMeasure.phiMeasure μ) = 4 := by
  simpa using eisenstein_quad_conv_dilation_witness 2

/-- **Explicit Dyadic ($p = 2$) Rational Measure Cyclotomic Root-Averaging & Dilation Witness**. -/
theorem dyadic_rational_measure_averaging_witness :
    let ν₂ : D(ℤ_[2], ℤ_[2]) := rationalMeasure (p := 2) 1 (1 - 2 * (1 + Polynomial.X))
    let j : ℤ_[2] →+* ℂ_[2] := (algebraMap ℚ_[2] ℂ_[2]).comp PadicInt.Coe.ringHom
    let ι := algebraMap ℂ_[2]⟦X⟧ (FractionRing ℂ_[2]⟦X⟧)
    AbstractMeasure.unitRestriction ν₂ ≠ 0 ∧
      measureSeriesMu ℤ_[2]
          (AbstractMeasure.unitRestriction
            (AbstractMeasure.map (ContinuousMap.mulLeft ((-1 : ℤ_[2]ˣ) : ℤ_[2])) ν₂)) =
        measureSeriesMu ℤ_[2] (AbstractMeasure.unitRestriction ν₂) ∧
      ι (PowerSeries.map j (AbstractMeasure.unitRestriction ν₂).amiceTransform) =
        ι (PowerSeries.map j ν₂.amiceTransform) -
          (2 : FractionRing ℂ_[2]⟦X⟧)⁻¹ *
            ((1 : FractionRing ℂ_[2]⟦X⟧) / ι (1 - 2 * (1 + X)) +
              (1 : FractionRing ℂ_[2]⟦X⟧) / ι (1 + 2 * (1 + X))) := by
  intro ν₂ j ι
  let Q : Polynomial ℤ_[2] := 1 - 2 * (1 + Polynomial.X)
  have hQ0 : IsUnit (Q.coeff 0) := by
    have h0 : Q.coeff 0 = -1 := by
      simp only [Q, Polynomial.coeff_sub,
        AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_add, Polynomial.coeff_X_zero]
      norm_num
    rw [h0]
    exact isUnit_one.neg
  have hν_amice : ν₂.amiceTransform = Ring.inverse (1 - 2 * (1 + X) : ℤ_[2]⟦X⟧) := by
    have h2 : ((2 : Polynomial ℤ_[2]) : ℤ_[2]⟦X⟧) = 2 := by
      rw [show (2 : Polynomial ℤ_[2]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
        Polynomial.coe_C, map_ofNat]
    simp only [ν₂, amiceTransform_rationalMeasure, Polynomial.coe_one, one_mul, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, h2]
  have hne : AbstractMeasure.unitRestriction ν₂ ≠ 0 := by
    rw [← amiceTransform_ne_zero_iff, amiceTransform_unitRestriction_eq_unitSeriesProj, hν_amice]
    exact UnitRestriction.unitSeriesProj_inv_one_sub_two_mul_one_add_X_two.2
  have hζ : IsPrimitiveRoot (-1 : ℂ_[2]) 2 :=
    IsPrimitiveRoot.neg_one_of_two_ne_zero (by norm_num)
  have hmain :=
    amiceTransform_unitRestriction_rationalMeasure_eq_sub_inv_mul_sum_div (p := 2) hζ 1 Q hQ0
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
  rw [show ((algebraMap ℚ_[2] ℂ_[2]).comp PadicInt.Coe.ringHom) = j from rfl,
    hQ_eval0, hQ_eval1] at hmain
  exact ⟨hne, measureSeriesMu_unitRestriction_map_mulLeft_unit (-1 : ℤ_[2]ˣ) ν₂, hmain⟩

/-- **Explicit Ternary ($p = 3$) Measure Convolution, $c = -1$ Dilation, and Frobenius Witness**. -/
theorem ternary_measure_conv_dilation_witness :
    let μ₁ : D(ℤ_[3], ℤ_[3]) := (3 : ℤ_[3]) • AbstractMeasure.dirac ℤ_[3] 1
    let μ₂ : D(ℤ_[3], ℤ_[3]) := (padicIntMahlerEquiv (p := 3)).symm (C (3 : ℤ_[3]) + X ^ 2)
    let μ : D(ℤ_[3], ℤ_[3]) := measureConv μ₁ μ₂
    let c : ℤ_[3]ˣ := -1
    μ ≠ 0 ∧
      AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[3])) μ₂ ≠ μ₂ ∧
      measureSeriesMu ℤ_[3] μ = 1 ∧
      measureSeriesLambda ℤ_[3] μ = 2 ∧
      measureSeriesMu ℤ_[3] (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[3])) μ) = 1 ∧
      measureSeriesLambda ℤ_[3] (AbstractMeasure.map (ContinuousMap.mulLeft (c : ℤ_[3])) μ) = 2 ∧
      measureSeriesLambda ℤ_[3] (AbstractMeasure.phiMeasure μ) = 6 := by
  simpa using eisenstein_quad_conv_dilation_witness 3

/-- **Explicit Ternary ($p = 3$) Rational Measure $\mu = 0$ Witness on $\mathbb{Z}_3^\times$**. -/
theorem ternary_rational_measure_mu_zero_witness :
    let ν₃ : D(ℤ_[3], ℤ_[3]) := rationalMeasure (p := 3) 1 (1 - 2 * (1 + Polynomial.X))
    AbstractMeasure.unitRestriction ν₃ ≠ 0 ∧
      (AbstractMeasure.unitRestriction ν₃).amiceTransform =
        Ring.inverse (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧) -
          Ring.inverse (1 - 8 * (1 + X) ^ 3 : ℤ_[3]⟦X⟧) ∧
      measureSeriesMu ℤ_[3] (AbstractMeasure.unitRestriction ν₃) = 0 ∧
      measureSeriesMu ℤ_[3]
          (AbstractMeasure.unitRestriction
            (AbstractMeasure.map (ContinuousMap.mulLeft ((-1 : ℤ_[3]ˣ) : ℤ_[3])) ν₃)) = 0 := by
  intro ν₃
  have hν_amice : ν₃.amiceTransform = Ring.inverse (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧) := by
    have h2 : ((2 : Polynomial ℤ_[3]) : ℤ_[3]⟦X⟧) = 2 := by
      rw [show (2 : Polynomial ℤ_[3]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
        Polynomial.coe_C, map_ofNat]
    simp only [ν₃, amiceTransform_rationalMeasure, Polynomial.coe_one, one_mul, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, h2]
  obtain ⟨hform, hne_ps⟩ := UnitRestriction.unitSeriesProj_inv_one_sub_two_mul_one_add_X_three
  have hamice_ur : (AbstractMeasure.unitRestriction ν₃).amiceTransform =
      Ring.inverse (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧) -
        Ring.inverse (1 - 8 * (1 + X) ^ 3 : ℤ_[3]⟦X⟧) := by
    rw [amiceTransform_unitRestriction_eq_unitSeriesProj, hν_amice, hform]
  have hne : AbstractMeasure.unitRestriction ν₃ ≠ 0 := by
    rw [← amiceTransform_ne_zero_iff, amiceTransform_unitRestriction_eq_unitSeriesProj, hν_amice]
    exact hne_ps
  set F : ℤ_[3]⟦X⟧ := Ring.inverse (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧)
  set G : ℤ_[3]⟦X⟧ := Ring.inverse (1 - 8 * (1 + X) ^ 3 : ℤ_[3]⟦X⟧)
  have hu1 : IsUnit (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧) = -1 := by
      simp only [map_sub, map_one, map_mul, map_ofNat, map_add, constantCoeff_X]
      norm_num
    rw [hcc]
    exact isUnit_one.neg
  have hu2 : IsUnit (1 - 8 * (1 + X) ^ 3 : ℤ_[3]⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcc : PowerSeries.constantCoeff (1 - 8 * (1 + X) ^ 3 : ℤ_[3]⟦X⟧) = -7 := by
      simp only [map_sub, map_one, map_mul, map_ofNat, map_pow, map_add, constantCoeff_X]
      norm_num
    rw [hcc]
    have h7 : IsUnit (7 : ℤ_[3]) := by
      rw [← not_not (a := IsUnit (7 : ℤ_[3])), PadicInt.not_isUnit_iff_dvd,
        ← PadicInt.toZMod_eq_zero_iff_dvd, map_ofNat]
      decide
    exact h7.neg
  have hF_mul : (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧) * F = 1 := Ring.mul_inverse_cancel _ hu1
  have hG_mul : (1 - 8 * (1 + X) ^ 3 : ℤ_[3]⟦X⟧) * G = 1 := Ring.mul_inverse_cancel _ hu2
  have hF0 : F.coeff 0 = -1 := by
    have h0 := congrArg PowerSeries.constantCoeff hF_mul
    simp only [map_mul, map_sub, map_one, map_ofNat, map_add,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    rw [PowerSeries.coeff_zero_X] at h0
    linear_combination -h0
  have hF1 : F.coeff 1 = 2 := by
    have h1 := congrArg (PowerSeries.coeff 1) hF_mul
    have hexp : (1 - 2 * (1 + X) : ℤ_[3]⟦X⟧) * F = -F - C 2 * (X * F) := by
      rw [map_ofNat]
      ring
    rw [hexp, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hF0,
      PowerSeries.coeff_one, ite_eq_right one_ne_zero] at h1
    linear_combination -h1
  have hG1 : (PadicInt.toZMod (G.coeff 1) : ZMod 3) = 0 := by
    have h1_int : -7 * G.coeff 1 - 24 * G.coeff 0 = 0 := by
      have h1 := congrArg (PowerSeries.coeff 1) hG_mul
      have hexp : (1 - 8 * (1 + X) ^ 3 : ℤ_[3]⟦X⟧) * G =
          -C 7 * G - C 24 * (X * G) - C 24 * (X ^ 2 * G) - C 8 * (X ^ 3 * G) := by
        simp only [map_ofNat]
        ring
      have hX2 : (X ^ 2 * G).coeff 1 = 0 := by
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
          map_mul, constantCoeff_X, zero_mul]
      have hX3 : (X ^ 3 * G).coeff 1 = 0 := by
        rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, sq, mul_assoc,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      rw [hexp, map_sub, map_sub, map_sub, neg_mul, map_neg, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, hX2, hX3, mul_zero, mul_zero, sub_zero, sub_zero,
        PowerSeries.coeff_one, ite_eq_right one_ne_zero] at h1
      linear_combination h1
    have h1_mod := congrArg PadicInt.toZMod h1_int
    simp only [map_sub, map_neg, map_mul, map_ofNat, map_zero] at h1_mod
    have h24 : (24 : ZMod 3) = 0 := by decide
    have h7 : -(7 : ZMod 3) = 2 := by decide
    rw [h24, zero_mul, sub_zero, h7] at h1_mod
    exact mul_left_cancel₀ (by decide : (2 : ZMod 3) ≠ 0) (h1_mod.trans (mul_zero 2).symm)
  have hmu0 : measureSeriesMu ℤ_[3] (AbstractMeasure.unitRestriction ν₃) = 0 := by
    rw [measureSeriesMu_def]
    by_contra hpos
    have hdvd : (C (3 : ℤ_[3]) : ℤ_[3]⟦X⟧) ^ 1 ∣
        (AbstractMeasure.unitRestriction ν₃).amiceTransform :=
      (TauCeti.Iwasawa.C_pow_dvd_iff_le_seriesMu PadicInt.irreducible_p
        ((amiceTransform_ne_zero_iff _).mpr hne)).mpr (Nat.pos_of_ne_zero hpos)
    rw [pow_one, hamice_ur] at hdvd
    obtain ⟨H, hH⟩ := hdvd
    have hc1 := congrArg (fun S : ℤ_[3]⟦X⟧ ↦ PadicInt.toZMod (S.coeff 1)) hH
    have hz3 : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
      rw [map_ofNat]
      decide
    rw [map_sub, PowerSeries.coeff_C_mul, hF1, map_sub, hG1, sub_zero, map_mul,
      hz3, zero_mul, map_ofNat] at hc1
    exact (by decide : (2 : ZMod 3) ≠ 0) hc1
  refine ⟨hne, hamice_ur, hmu0, ?_⟩
  rw [measureSeriesMu_unitRestriction_map_mulLeft_unit, hmu0]

/-- **Sharpness Counterexample (a) — Failure of `measureSeriesMu` Invariance at `a = 0`**. -/
theorem measureSeriesMu_map_mulLeft_zero_ne (p : ℕ) [Fact p.Prime] :
    let μ : D(ℤ_[p], ℤ_[p]) :=
      AbstractMeasure.dirac ℤ_[p] 1 + ((p : ℤ_[p]) - 1) • AbstractMeasure.dirac ℤ_[p] 0
    ¬ IsUnit (0 : ℤ_[p]) ∧
      measureSeriesMu ℤ_[p] μ = 0 ∧
      AbstractMeasure.map (ContinuousMap.mulLeft (0 : ℤ_[p])) μ =
        (p : ℤ_[p]) • AbstractMeasure.dirac ℤ_[p] 0 ∧
      measureSeriesMu ℤ_[p] (AbstractMeasure.map (ContinuousMap.mulLeft (0 : ℤ_[p])) μ) = 1 ∧
      measureSeriesMu ℤ_[p] (AbstractMeasure.map (ContinuousMap.mulLeft (0 : ℤ_[p])) μ) ≠
        measureSeriesMu ℤ_[p] μ := by
  intro μ
  have hamice : μ.amiceTransform = C (p : ℤ_[p]) + X := by
    have h1 := amiceTransform_dirac_natCast (O := ℤ_[p]) (p := p) 1
    simp only [Nat.cast_one, pow_one] at h1
    dsimp only [μ]
    rw [map_add, map_smul, h1, amiceTransform_dirac_zero, PowerSeries.smul_eq_C_mul, map_sub,
      map_one, mul_one]
    ring
  obtain ⟨h0u, hF_mu, -, hsub_mu, hne⟩ := CoordInvariance.seriesMu_subst_binomCoord_zero_ne p
  have hmap_eq : AbstractMeasure.map (ContinuousMap.mulLeft (0 : ℤ_[p])) μ =
      (p : ℤ_[p]) • AbstractMeasure.dirac ℤ_[p] 0 := by
    dsimp only [μ]
    rw [map_add, map_smul, AbstractMeasure.map_dirac, AbstractMeasure.map_dirac]
    simp only [ContinuousMap.coe_mulLeft, zero_mul]
    rw [sub_smul, one_smul, add_sub_cancel]
  have hmu_μ : measureSeriesMu ℤ_[p] μ = 0 := by
    rw [measureSeriesMu_def, hamice]
    exact hF_mu
  have hmu_map :
      measureSeriesMu ℤ_[p] (AbstractMeasure.map (ContinuousMap.mulLeft (0 : ℤ_[p])) μ) = 1 := by
    rw [measureSeriesMu_def, amiceTransform_map_mulLeft_eq_subst_binomCoord, hamice]
    exact hsub_mu
  exact ⟨h0u, hmu_μ, hmap_eq, hmu_map, by rwa [measureSeriesMu_def, measureSeriesMu_def,
    amiceTransform_map_mulLeft_eq_subst_binomCoord, hamice]⟩

/-- **Sharpness Counterexample (b) — Non-Multiplicativity of `unitRestriction` under
`measureConv`**. -/
theorem unitRestriction_measureConv_dirac_ne (p : ℕ) [Fact p.Prime] :
    let μ₁ : D(ℤ_[p], ℤ_[p]) := AbstractMeasure.dirac ℤ_[p] 1
    let μ₂ : D(ℤ_[p], ℤ_[p]) := AbstractMeasure.dirac ℤ_[p] ((p : ℤ_[p]) - 1)
    AbstractMeasure.unitRestriction μ₁ = μ₁ ∧
      AbstractMeasure.unitRestriction μ₂ = μ₂ ∧
      measureConv μ₁ μ₂ = AbstractMeasure.dirac ℤ_[p] (p : ℤ_[p]) ∧
      AbstractMeasure.unitRestriction (measureConv μ₁ μ₂) = 0 ∧
      AbstractMeasure.unitRestriction (measureConv μ₁ μ₂) ≠
        measureConv (AbstractMeasure.unitRestriction μ₁) (AbstractMeasure.unitRestriction μ₂) := by
  intro μ₁ μ₂
  have hndvd1 : ¬ (p : ℤ_[p]) ∣ 1 := fun h ↦
    PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one h)
  have hndvd_pred : ¬ (p : ℤ_[p]) ∣ ((p : ℤ_[p]) - 1) := fun h ↦ by
    have hsub : (p : ℤ_[p]) ∣ (p : ℤ_[p]) - ((p : ℤ_[p]) - 1) := dvd_sub dvd_rfl h
    rw [sub_sub_cancel] at hsub
    exact hndvd1 hsub
  have hur1 : AbstractMeasure.unitRestriction μ₁ = μ₁ :=
    AbstractMeasure.unitRestriction_dirac_of_not_dvd hndvd1
  have hur2 : AbstractMeasure.unitRestriction μ₂ = μ₂ :=
    AbstractMeasure.unitRestriction_dirac_of_not_dvd hndvd_pred
  have hconv : measureConv μ₁ μ₂ = AbstractMeasure.dirac ℤ_[p] (p : ℤ_[p]) := by
    dsimp only [μ₁, μ₂]
    rw [measureConv_dirac, add_sub_cancel]
  have hur_conv : AbstractMeasure.unitRestriction (measureConv μ₁ μ₂) = 0 := by
    rw [hconv, AbstractMeasure.unitRestriction_dirac_of_dvd dvd_rfl]
  refine ⟨hur1, hur2, hconv, hur_conv, ?_⟩
  rw [hur_conv, hur1, hur2, hconv]
  intro h0
  have hc := congrArg (fun ν : D(ℤ_[p], ℤ_[p]) ↦ ν.amiceTransform.constantCoeff) h0
  rw [map_zero, map_zero, constantCoeff_amiceTransform_eq_apply_one,
    AbstractMeasure.dirac_apply, ContinuousMap.one_apply] at hc
  exact zero_ne_one hc

/-- **Sharpness Counterexample (c) — Non-Surjectivity of `amiceTransform` over `ℚ_[p]`**. -/
theorem amiceTransform_padic_not_surjective (p : ℕ) [Fact p.Prime] :
    ¬ (∀ a : ℚ_[p], ‖a‖ ≤ 1) ∧
      (PowerSeries.mk fun n ↦ ((p : ℚ_[p]) ^ n)⁻¹) ∉
        LinearMap.range (AbstractMeasure.amiceTransform (p := p) (R := ℚ_[p])) ∧
      ¬ Function.Surjective (AbstractMeasure.amiceTransform (p := p) (R := ℚ_[p])) :=
  ⟨not_forall_norm_le_one_padic, invPowPrimeSeries_notMem_range_amiceTransform,
    not_surjective_amiceTransform_padic⟩

end WitnessesAndSharpness

end Iwasawa
