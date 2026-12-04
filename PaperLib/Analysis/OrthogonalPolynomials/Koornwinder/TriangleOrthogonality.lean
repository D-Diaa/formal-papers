module

public import PaperLib.Analysis.OrthogonalPolynomials.Koornwinder.Triangle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Proriol–Koornwinder Weighted `L²` Orthogonality, Hilbert Basis, and Witnesses

Develops the three-parameter simplex Jacobi weight `MvPolynomial.koornwinderWeight`, the Borel
measure `MvPolynomial.koornwinderMeasure` on `MvPolynomial.rightTriangle`, the orthonormal
Proriol–Koornwinder polynomials `MvPolynomial.koornwinderPoly`, full bivariate weighted `L²`
orthonormality and lower-degree orthogonality, the complete `L²` Hilbert basis
`MvPolynomial.koornwinderHilbertBasis` indexed by `MvPolynomial.TriIndex`, and concrete
Legendre-triangle (`α = β = γ = 0`) evaluations together with boundary `α = -1` non-integrability
sharpness.

## Main declarations

* `MvPolynomial.koornwinderWeight`, `MvPolynomial.koornwinderWeight_def`,
  `MvPolynomial.koornwinderWeight_of_mem_openRightTriangle`,
  `MvPolynomial.koornwinderWeight_nonneg`,
  `MvPolynomial.koornwinderWeight_pos_of_mem_openRightTriangle`,
  `MvPolynomial.measurable_koornwinderWeight`,
  `MvPolynomial.koornwinderWeight_eq_on_rightTriangle`,
  `MvPolynomial.koornwinderWeight_eq_zero_of_mem_frontier`,
  `MvPolynomial.continuousOn_koornwinderWeight`.
* `MvPolynomial.koornwinderMeasure`, `MvPolynomial.koornwinderMeasure_def`,
  `MvPolynomial.one_sub_mul_koornwinderWeight_duffy`,
  `MvPolynomial.integrableOn_koornwinderWeight`,
  `MvPolynomial.integral_koornwinderWeight_eq_gamma`,
  `MvPolynomial.isFiniteMeasure_koornwinderMeasure`,
  `MvPolynomial.koornwinderMeasure_rightTriangle_real`,
  `MvPolynomial.ae_koornwinderMeasure_iff_ae_openRightTriangle`,
  `MvPolynomial.integral_koornwinderMeasure_eq_integral_rightTriangle`.
* `MvPolynomial.koornwinderNormConst`, `MvPolynomial.koornwinderNormConst_def`,
  `MvPolynomial.koornwinderNormConst_pos`, `MvPolynomial.koornwinderPoly`,
  `MvPolynomial.koornwinderPoly_def`, `MvPolynomial.totalDegree_koornwinderPoly`,
  `MvPolynomial.aeval_koornwinderPoly_duffy`, `MvPolynomial.aeval_koornwinderPoly_of_ne_one`.
* `MvPolynomial.integrableOn_aeval_mul_aeval_koornwinderWeight`,
  `MvPolynomial.integral_koornwinderBasisPoly_mul_koornwinderBasisPoly`,
  `MvPolynomial.integral_koornwinderPoly_mul_koornwinderPoly`,
  `MvPolynomial.integral_koornwinderMeasure_koornwinderPoly_mul`,
  `MvPolynomial.integral_mvPoly_mul_koornwinderPoly_eq_zero_of_totalDegree_lt`.
* `MvPolynomial.TriIndex`, `MvPolynomial.TriIndexLE`, `MvPolynomial.instFintypeTriIndexLE`,
  `MvPolynomial.card_triIndexLE`,
  `MvPolynomial.ae_eq_zero_of_forall_integral_koornwinderPoly_mul_eq_zero`,
  `MvPolynomial.koornwinderPolyLp`, `MvPolynomial.coeFn_koornwinderPolyLp`,
  `MvPolynomial.koornwinderHilbertBasis`, `MvPolynomial.coeFn_koornwinderHilbertBasis`,
  `MvPolynomial.coeFn_koornwinderHilbertBasis_apply`.
* `MvPolynomial.koornwinderBasisPoly_one_zero`, `MvPolynomial.koornwinderBasisPoly_one_one`,
  `MvPolynomial.shiftedJacobiNormH_legendre_first`,
  `MvPolynomial.shiftedJacobiNormH_legendre_second`,
  `MvPolynomial.koornwinderNormConst_zero_zero_zero`,
  `MvPolynomial.koornwinderPoly_legendre_zero_zero`,
  `MvPolynomial.koornwinderPoly_legendre_one_zero`,
  `MvPolynomial.koornwinderPoly_legendre_one_one`,
  `MvPolynomial.not_integrableOn_koornwinderWeight_neg_one`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Matrix Nat Polynomial RealInnerProductSpace

namespace MvPolynomial

/-! ### Simplex Jacobi weight and measure -/

section WeightAndMeasure

/-- Three-parameter simplex Jacobi weight `x ^ α * y ^ β * (1 - x - y) ^ γ` supported on
`openRightTriangle` and `0` outside. -/
@[expose] def koornwinderWeight (α β γ : ℝ) : ℝ × ℝ → ℝ :=
  openRightTriangle.indicator fun p ↦ p.1 ^ α * p.2 ^ β * (1 - p.1 - p.2) ^ γ

/-- Definitional unfolding of `MvPolynomial.koornwinderWeight`. -/
theorem koornwinderWeight_def (α β γ : ℝ) (p : ℝ × ℝ) :
    koornwinderWeight α β γ p =
      openRightTriangle.indicator (fun q ↦ q.1 ^ α * q.2 ^ β * (1 - q.1 - q.2) ^ γ) p := rfl

/-- On `openRightTriangle`, `koornwinderWeight α β γ p = p.1 ^ α * p.2 ^ β * (1 - p.1 - p.2) ^ γ`.
-/
theorem koornwinderWeight_of_mem_openRightTriangle (α β γ : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ openRightTriangle) :
    koornwinderWeight α β γ p = p.1 ^ α * p.2 ^ β * (1 - p.1 - p.2) ^ γ :=
  Set.indicator_of_mem hp _

/-- Nonnegativity of `koornwinderWeight α β γ p` for all `p : ℝ × ℝ`. -/
theorem koornwinderWeight_nonneg (α β γ : ℝ) (p : ℝ × ℝ) :
    0 ≤ koornwinderWeight α β γ p := by
  refine Set.indicator_nonneg (fun q hq ↦ ?_) p
  rw [mem_openRightTriangle_iff] at hq
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hq.1.le α) (Real.rpow_nonneg hq.2.1.le β))
    (Real.rpow_nonneg (by linarith [hq.2.2]) γ)

/-- Strict positivity of `koornwinderWeight α β γ p` for `p ∈ openRightTriangle`. -/
theorem koornwinderWeight_pos_of_mem_openRightTriangle (α β γ : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ openRightTriangle) :
    0 < koornwinderWeight α β γ p := by
  rw [koornwinderWeight_of_mem_openRightTriangle α β γ hp]
  rw [mem_openRightTriangle_iff] at hp
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hp.1 α) (Real.rpow_pos_of_pos hp.2.1 β))
    (Real.rpow_pos_of_pos (by linarith [hp.2.2]) γ)

/-- Borel measurability of `koornwinderWeight α β γ`. -/
theorem measurable_koornwinderWeight (α β γ : ℝ) :
    Measurable (koornwinderWeight α β γ) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 ^ α * p.2 ^ β * (1 - p.1 - p.2) ^ γ) :=
    ((measurable_fst.pow_const α).mul (measurable_snd.pow_const β)).mul
      (((measurable_const.sub measurable_fst).sub measurable_snd).pow_const γ)
  exact hm.indicator measurableSet_openRightTriangle

/-- For `0 < α`, `0 < β`, `0 < γ`, `koornwinderWeight α β γ p` coincides with
`p.1 ^ α * p.2 ^ β * (1 - p.1 - p.2) ^ γ` throughout the closed `rightTriangle`. -/
theorem koornwinderWeight_eq_on_rightTriangle {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {p : ℝ × ℝ} (hp : p ∈ rightTriangle) :
    koornwinderWeight α β γ p = p.1 ^ α * p.2 ^ β * (1 - p.1 - p.2) ^ γ := by
  by_cases ho : p ∈ openRightTriangle
  · exact Set.indicator_of_mem ho _
  · rw [koornwinderWeight_def, Set.indicator_of_notMem ho]
    have hfr : p ∈ frontier rightTriangle := by
      rw [frontier, isClosed_rightTriangle.closure_eq, interior_rightTriangle]
      exact ⟨hp, ho⟩
    rw [frontier_rightTriangle] at hfr
    rcases hfr.2 with hp1 | hp2 | hsum
    · rw [hp1, Real.zero_rpow hα.ne', zero_mul, zero_mul]
    · rw [hp2, Real.zero_rpow hβ.ne', mul_zero, zero_mul]
    · rw [show 1 - p.1 - p.2 = 0 by linarith, Real.zero_rpow hγ.ne', mul_zero]

/-- On `frontier rightTriangle`, `koornwinderWeight α β γ` vanishes identically. -/
theorem koornwinderWeight_eq_zero_of_mem_frontier (α β γ : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ frontier rightTriangle) :
    koornwinderWeight α β γ p = 0 := by
  rw [frontier, isClosed_rightTriangle.closure_eq, interior_rightTriangle] at hp
  exact Set.indicator_of_notMem hp.2 _

/-- Continuity of `koornwinderWeight α β γ` on the closed `rightTriangle` when `0 < α`, `0 < β`,
`0 < γ`. -/
theorem continuousOn_koornwinderWeight {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ContinuousOn (koornwinderWeight α β γ) rightTriangle := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ α * p.2 ^ β * (1 - p.1 - p.2) ^ γ) :=
    ((continuous_fst.rpow_const fun _ ↦ Or.inr hα.le).mul
      (continuous_snd.rpow_const fun _ ↦ Or.inr hβ.le)).mul
      (((continuous_const.sub continuous_fst).sub continuous_snd).rpow_const fun _ ↦ Or.inr hγ.le)
  exact hcont.continuousOn.congr fun _ hp ↦ koornwinderWeight_eq_on_rightTriangle hα hβ hγ hp

/-- The Borel measure on `ℝ × ℝ` supported on `rightTriangle` with Lebesgue density
`koornwinderWeight α β γ`. -/
@[expose] def koornwinderMeasure (α β γ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict rightTriangle).withDensity (fun p ↦ ENNReal.ofReal (koornwinderWeight α β γ p))

/-- Definitional unfolding of `MvPolynomial.koornwinderMeasure`. -/
theorem koornwinderMeasure_def (α β γ : ℝ) :
    koornwinderMeasure α β γ =
      (volume.restrict rightTriangle).withDensity
        (fun p ↦ ENNReal.ofReal (koornwinderWeight α β γ p)) := rfl

/-- **Duffy weight separation** on `(0, 1)²`:
`(1 - x) * koornwinderWeight α β γ (duffyMap (x, t))` splits as
`(1 - x) ^ (β + γ + 1) * x ^ α * ((1 - t) ^ γ * t ^ β)`. -/
theorem one_sub_mul_koornwinderWeight_duffy (α β γ : ℝ) {x t : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - x) * koornwinderWeight α β γ (duffyMap (x, t)) =
      (1 - x) ^ (β + γ + 1) * x ^ α * ((1 - t) ^ γ * t ^ β) := by
  have hmem : duffyMap (x, t) ∈ openRightTriangle := duffyMap_bijOn_Ioo.mapsTo ⟨hx, ht⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [koornwinderWeight_of_mem_openRightTriangle α β γ hmem, duffyMap_fst, duffyMap_snd,
    show 1 - x - (1 - x) * t = (1 - x) * (1 - t) by ring,
    Real.mul_rpow h1x.le ht.1.le, Real.mul_rpow h1x.le h1t.le]
  have hrp : (1 - x) * ((1 - x) ^ β * (1 - x) ^ γ) = (1 - x) ^ (β + γ + 1) := by
    rw [← Real.rpow_add h1x, mul_comm (1 - x), ← Real.rpow_add_one h1x.ne']
  calc (1 - x) * (x ^ α * ((1 - x) ^ β * t ^ β) * ((1 - x) ^ γ * (1 - t) ^ γ))
      = ((1 - x) * ((1 - x) ^ β * (1 - x) ^ γ)) * x ^ α * ((1 - t) ^ γ * t ^ β) := by ring
    _ = (1 - x) ^ (β + γ + 1) * x ^ α * ((1 - t) ^ γ * t ^ β) := by rw [hrp]

/-- Integrability of `koornwinderWeight α β γ` on `rightTriangle` for `-1 < α, β, γ`. -/
theorem integrableOn_koornwinderWeight {α β γ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) :
    IntegrableOn (koornwinderWeight α β γ) rightTriangle volume := by
  rw [integrableOn_rightTriangle_iff_duffy
    (measurable_koornwinderWeight α β γ).aestronglyMeasurable]
  have hfx : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (β + γ + 1) * x ^ α) (Set.Ioo 0 1) volume := by
    have hi : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (β + γ + 1) * x ^ α * (1 : ℝ[X]).eval x)
        (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (Polynomial.intervalIntegrable_shiftedJacobiWeight_mul_eval (by linarith) hα 1)
    have hi' : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (β + γ + 1) * x ^ α) (Set.Ioc 0 1) volume :=
      hi.congr_fun (fun x _ ↦ by simp only [Polynomial.eval_one, mul_one]) measurableSet_Ioc
    exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mpr hi'
  have hft : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ γ * t ^ β) (Set.Ioo 0 1) volume := by
    have hi : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ γ * t ^ β * (1 : ℝ[X]).eval t)
        (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (Polynomial.intervalIntegrable_shiftedJacobiWeight_mul_eval hγ hβ 1)
    have hi' : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ γ * t ^ β) (Set.Ioc 0 1) volume :=
      hi.congr_fun (fun t _ ↦ by simp only [Polynomial.eval_one, mul_one]) measurableSet_Ioc
    exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mpr hi'
  have hprod : IntegrableOn (fun q : ℝ × ℝ ↦
      ((1 - q.1) ^ (β + γ + 1) * q.1 ^ α) * ((1 - q.2) ^ γ * q.2 ^ β))
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) volume := by
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]
    exact hfx.integrable.mul_prod hft.integrable
  refine hprod.congr_fun (fun q hq ↦ ?_) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  exact (one_sub_mul_koornwinderWeight_duffy α β γ hq.1 hq.2).symm

private lemma shiftedJacobiNormH_zero_eq_gamma {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    Polynomial.shiftedJacobiNormH a b 0 =
      Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2) := by
  rw [Polynomial.shiftedJacobiNormH_eq_jacobiNormSq ha hb 0, Polynomial.jacobiNormSq_zero_eq ha hb,
    ProbabilityTheory.beta, ← mul_assoc, ← Real.rpow_add two_pos,
    show -(1 + a + b) + (a + b + 1) = 0 by ring, Real.rpow_zero, one_mul,
    show a + 1 + (b + 1) = a + b + 2 by ring]

/-- Closed-form Dirichlet Gamma evaluation of `∫ p in rightTriangle, koornwinderWeight α β γ p`
for `-1 < α, β, γ`. -/
theorem integral_koornwinderWeight_eq_gamma {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) :
    ∫ p in rightTriangle, koornwinderWeight α β γ p =
      Real.Gamma (α + 1) * Real.Gamma (β + 1) * Real.Gamma (γ + 1) /
        Real.Gamma (α + β + γ + 3) := by
  rw [integral_rightTriangle_eq_duffy (integrableOn_koornwinderWeight hα hβ hγ),
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..1, (1 - x) * koornwinderWeight α β γ (x, (1 - x) * t)) =
        ((1 - x) ^ (β + γ + 1) * x ^ α *
            ((Polynomial.jacobiPoly ℝ (β + γ + 1) α 0).eval (2 * x - 1)) ^ 2) *
          Polynomial.shiftedJacobiNormH γ β 0 := by
    intro x hx
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      Polynomial.shiftedJacobiNormH_def, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsep := one_sub_mul_koornwinderWeight_duffy α β γ hx ht
    simp only [duffyMap_def] at hsep
    rw [hsep]; simp [Polynomial.jacobiPoly_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
    ← Polynomial.shiftedJacobiNormH_def,
    shiftedJacobiNormH_zero_eq_gamma (by linarith) hα, shiftedJacobiNormH_zero_eq_gamma hγ hβ]
  have hg1 : Real.Gamma (β + γ + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Real.Gamma (α + β + γ + 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show β + γ + 1 + 1 = β + γ + 2 by ring, show γ + β + 2 = β + γ + 2 by ring,
    show β + γ + 1 + α + 2 = α + β + γ + 3 by ring]
  field_simp [hg1, hg2]

/-- For `-1 < α, β, γ`, `koornwinderMeasure α β γ` is a finite Borel measure on `ℝ × ℝ`. -/
theorem isFiniteMeasure_koornwinderMeasure {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) :
    IsFiniteMeasure (koornwinderMeasure α β γ) :=
  isFiniteMeasure_withDensity_ofReal (integrableOn_koornwinderWeight hα hβ hγ).hasFiniteIntegral

/-- Real total mass `(koornwinderMeasure α β γ).real rightTriangle` equals
`Γ(α + 1) Γ(β + 1) Γ(γ + 1) / Γ(α + β + γ + 3)` for `-1 < α, β, γ`. -/
theorem koornwinderMeasure_rightTriangle_real {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) :
    (koornwinderMeasure α β γ).real rightTriangle =
      Real.Gamma (α + 1) * Real.Gamma (β + 1) * Real.Gamma (γ + 1) /
        Real.Gamma (α + β + γ + 3) := by
  have hint := integrableOn_koornwinderWeight hα hβ hγ
  rw [measureReal_def, koornwinderMeasure_def, withDensity_apply _ measurableSet_rightTriangle,
    Measure.restrict_restrict_of_subset Set.Subset.rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun p ↦ koornwinderWeight_nonneg α β γ p),
    ENNReal.toReal_ofReal (integral_nonneg fun p ↦ koornwinderWeight_nonneg α β γ p),
    integral_koornwinderWeight_eq_gamma hα hβ hγ]

/-- Almost-everywhere equivalence between `koornwinderMeasure α β γ` and planar Lebesgue measure
restricted to `openRightTriangle`. -/
theorem ae_koornwinderMeasure_iff_ae_openRightTriangle (α β γ : ℝ) {P : ℝ × ℝ → Prop} :
    (∀ᵐ p ∂(koornwinderMeasure α β γ), P p) ↔
      ∀ᵐ p ∂(volume.restrict openRightTriangle), P p := by
  rw [koornwinderMeasure_def,
    ae_withDensity_iff (measurable_koornwinderWeight α β γ).ennreal_ofReal,
    ← Measure.restrict_congr_set openRightTriangle_ae_eq_rightTriangle]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, ae_restrict_mem measurableSet_openRightTriangle] with p hp hpo
    exact hp (ENNReal.ofReal_pos.mpr (koornwinderWeight_pos_of_mem_openRightTriangle α β γ hpo)).ne'
  · filter_upwards [h] with p hp _ using hp

/-- Bochner integration against `koornwinderMeasure α β γ` equals weighted integration over
`rightTriangle`. -/
theorem integral_koornwinderMeasure_eq_integral_rightTriangle (α β γ : ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂(koornwinderMeasure α β γ) =
      ∫ p in rightTriangle, f p * koornwinderWeight α β γ p := by
  rw [koornwinderMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_koornwinderWeight α β γ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_rightTriangle fun p _ ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (koornwinderWeight_nonneg α β γ p), mul_comm]

end WeightAndMeasure

/-! ### Normalization constant and orthonormal Proriol–Koornwinder polynomials -/

section OrthonormalPoly

/-- Normalization constant
`(shiftedJacobiNormH (β + γ + 2k + 1) α (n - k) * shiftedJacobiNormH γ β k) ^ (-1/2)` for the
`(n, k)` orthonormal Proriol–Koornwinder polynomial. -/
@[expose] def koornwinderNormConst (α β γ : ℝ) (n k : ℕ) : ℝ :=
  1 / Real.sqrt
    (Polynomial.shiftedJacobiNormH (β + γ + 2 * (k : ℝ) + 1) α (n - k) *
      Polynomial.shiftedJacobiNormH γ β k)

/-- Definitional unfolding of `MvPolynomial.koornwinderNormConst`. -/
theorem koornwinderNormConst_def (α β γ : ℝ) (n k : ℕ) :
    koornwinderNormConst α β γ n k =
      1 / Real.sqrt
        (Polynomial.shiftedJacobiNormH (β + γ + 2 * (k : ℝ) + 1) α (n - k) *
          Polynomial.shiftedJacobiNormH γ β k) := rfl

/-- Strict positivity of `koornwinderNormConst α β γ n k` for `-1 < α, β, γ`. -/
theorem koornwinderNormConst_pos {α β γ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ)
    (n k : ℕ) :
    0 < koornwinderNormConst α β γ n k := by
  rw [koornwinderNormConst_def, one_div]
  exact inv_pos.mpr <| Real.sqrt_pos.mpr <| mul_pos
    (Polynomial.shiftedJacobiNormH_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) hα (n - k))
    (Polynomial.shiftedJacobiNormH_pos hγ hβ k)

/-- The `(n, k)` orthonormal Proriol–Koornwinder polynomial
`C (koornwinderNormConst α β γ n k) * koornwinderBasisPoly ℝ α β γ n k` in
`MvPolynomial (Fin 2) ℝ`. -/
@[expose] def koornwinderPoly (α β γ : ℝ) (n k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  C (koornwinderNormConst α β γ n k) * koornwinderBasisPoly ℝ α β γ n k

/-- Definitional unfolding of `MvPolynomial.koornwinderPoly`. -/
theorem koornwinderPoly_def (α β γ : ℝ) (n k : ℕ) :
    koornwinderPoly α β γ n k =
      C (koornwinderNormConst α β γ n k) * koornwinderBasisPoly ℝ α β γ n k := rfl

/-- Exact total degree `(koornwinderPoly α β γ n k).totalDegree = n` for `-1 < α, β, γ` and
`k ≤ n`. -/
theorem totalDegree_koornwinderPoly {α β γ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ)
    {n k : ℕ} (hkn : k ≤ n) :
    (koornwinderPoly α β γ n k).totalDegree = n := by
  have hc : koornwinderNormConst α β γ n k ≠ 0 := (koornwinderNormConst_pos hα hβ hγ n k).ne'
  refine le_antisymm ?_ ?_
  · rw [koornwinderPoly_def, ← smul_eq_C_mul]
    exact (totalDegree_smul_le _ _).trans (totalDegree_koornwinderBasisPoly_le α β γ hkn)
  · have hinv : koornwinderBasisPoly ℝ α β γ n k =
        (koornwinderNormConst α β γ n k)⁻¹ • koornwinderPoly α β γ n k := by
      rw [koornwinderPoly_def, ← smul_eq_C_mul, inv_smul_smul₀ hc]
    have hle := totalDegree_smul_le (koornwinderNormConst α β γ n k)⁻¹ (koornwinderPoly α β γ n k)
    rwa [← hinv, totalDegree_koornwinderBasisPoly hα hβ hγ hkn] at hle

/-- Evaluation of `koornwinderPoly α β γ n k` along the Duffy map `(x, (1 - x) * t)`. -/
theorem aeval_koornwinderPoly_duffy (α β γ : ℝ) (n k : ℕ) (x t : ℝ) :
    aeval ![x, (1 - x) * t] (koornwinderPoly α β γ n k) =
      koornwinderNormConst α β γ n k *
        ((1 - x) ^ k *
          (Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval (2 * x - 1) *
          (Polynomial.jacobiPoly ℝ γ β k).eval (2 * t - 1)) := by
  rw [koornwinderPoly_def, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    aeval_koornwinderBasisPoly_duffy]

/-- Evaluation of `koornwinderPoly α β γ n k` away from the apex `x = 1`. -/
theorem aeval_koornwinderPoly_of_ne_one (α β γ : ℝ) (n k : ℕ) {x : ℝ} (hx : x ≠ 1) (y : ℝ) :
    aeval ![x, y] (koornwinderPoly α β γ n k) =
      koornwinderNormConst α β γ n k *
        ((1 - x) ^ k *
          (Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval (2 * x - 1) *
          (Polynomial.jacobiPoly ℝ γ β k).eval (2 * y / (1 - x) - 1)) := by
  rw [koornwinderPoly_def, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    aeval_koornwinderBasisPoly_of_ne_one α β γ n k hx y]

end OrthonormalPoly

/-! ### Weighted `L²` orthonormality and lower-degree orthogonality -/

section Orthogonality

private lemma continuous_aeval_pair (q : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ aeval ![p.1, p.2] q) := by
  have hpair : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  exact (MvPolynomial.continuous_eval (p := q)).comp hpair

/-- Every product of bivariate polynomial evaluations is integrable against
`koornwinderWeight α β γ` on `rightTriangle` for `-1 < α, β, γ`. -/
theorem integrableOn_aeval_mul_aeval_koornwinderWeight {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) (q₁ q₂ : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        aeval ![p.1, p.2] q₁ * aeval ![p.1, p.2] q₂ * koornwinderWeight α β γ p)
      rightTriangle volume := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ aeval ![p.1, p.2] q₁ * aeval ![p.1, p.2] q₂) :=
    (continuous_aeval_pair q₁).mul (continuous_aeval_pair q₂)
  obtain ⟨C, hC⟩ := isCompact_rightTriangle.exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.mono' ((integrableOn_koornwinderWeight hα hβ hγ).const_mul C)
    (hcont.measurable.mul (measurable_koornwinderWeight α β γ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_rightTriangle] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (koornwinderWeight_nonneg α β γ p)]
  exact mul_le_mul_of_nonneg_right (hC p hp) (koornwinderWeight_nonneg α β γ p)

/-- **Weighted `L²` orthogonality of unnormalized Proriol–Koornwinder polynomials** on
`rightTriangle` for `-1 < α, β, γ`, `ℓ ≤ m`, and `k ≤ n`. -/
theorem integral_koornwinderBasisPoly_mul_koornwinderBasisPoly {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) {m ℓ n k : ℕ} (hℓm : ℓ ≤ m) (hkn : k ≤ n) :
    ∫ p in rightTriangle,
      aeval ![p.1, p.2] (koornwinderBasisPoly ℝ α β γ m ℓ) *
        aeval ![p.1, p.2] (koornwinderBasisPoly ℝ α β γ n k) *
        koornwinderWeight α β γ p =
      if m = n ∧ ℓ = k then
        Polynomial.shiftedJacobiNormH (β + γ + 2 * (k : ℝ) + 1) α (n - k) *
          Polynomial.shiftedJacobiNormH γ β k
      else 0 := by
  rw [integral_rightTriangle_eq_duffy
      (integrableOn_aeval_mul_aeval_koornwinderWeight hα hβ hγ _ _),
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..1,
        (1 - x) *
          (aeval ![x, (1 - x) * t] (koornwinderBasisPoly ℝ α β γ m ℓ) *
            aeval ![x, (1 - x) * t] (koornwinderBasisPoly ℝ α β γ n k) *
            koornwinderWeight α β γ (x, (1 - x) * t))) =
        ((1 - x) ^ (β + γ + (ℓ : ℝ) + (k : ℝ) + 1) * x ^ α *
          (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)).eval (2 * x - 1) *
          (Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval (2 * x - 1)) *
          (if ℓ = k then Polynomial.shiftedJacobiNormH γ β k else 0) := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    rw [← Polynomial.integral_shiftedJacobiWeight_mul_eval_mul_eval hγ hβ ℓ k,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsep := one_sub_mul_koornwinderWeight_duffy α β γ hx ht
    simp only [duffyMap_def] at hsep
    have h1 : (1 - x) *
        (aeval ![x, (1 - x) * t] (koornwinderBasisPoly ℝ α β γ m ℓ) *
          aeval ![x, (1 - x) * t] (koornwinderBasisPoly ℝ α β γ n k) *
          koornwinderWeight α β γ (x, (1 - x) * t)) =
        aeval ![x, (1 - x) * t] (koornwinderBasisPoly ℝ α β γ m ℓ) *
          aeval ![x, (1 - x) * t] (koornwinderBasisPoly ℝ α β γ n k) *
          ((1 - x) * koornwinderWeight α β γ (x, (1 - x) * t)) := by ring
    rw [h1, hsep, aeval_koornwinderBasisPoly_duffy, aeval_koornwinderBasisPoly_duffy]
    have hrp : (1 - x) ^ (β + γ + 1) * ((1 - x) ^ ℓ * (1 - x) ^ k) =
        (1 - x) ^ (β + γ + (ℓ : ℝ) + (k : ℝ) + 1) := by
      rw [← pow_add, ← Real.rpow_natCast (1 - x) (ℓ + k), ← Real.rpow_add h1x]
      congr 1; push_cast; ring
    linear_combination
      (x ^ α * ((1 - t) ^ γ * t ^ β) *
        (Polynomial.jacobiPoly ℝ (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ)).eval (2 * x - 1) *
        (Polynomial.jacobiPoly ℝ (β + γ + 2 * (k : ℝ) + 1) α (n - k)).eval (2 * x - 1) *
        (Polynomial.jacobiPoly ℝ γ β ℓ).eval (2 * t - 1) *
        (Polynomial.jacobiPoly ℝ γ β k).eval (2 * t - 1)) * hrp
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hℓk : ℓ = k
  · subst hℓk
    simp only [↓reduceIte, and_true, intervalIntegral.integral_mul_const]
    have hexp : ∀ x : ℝ, (1 - x) ^ (β + γ + (ℓ : ℝ) + (ℓ : ℝ) + 1) =
        (1 - x) ^ (β + γ + 2 * (ℓ : ℝ) + 1) := fun _ ↦ by congr 1; ring
    simp_rw [hexp]
    rw [Polynomial.integral_shiftedJacobiWeight_mul_eval_mul_eval
      (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) hα (m - ℓ) (n - ℓ)]
    have heq_iff : (m - ℓ = n - ℓ) ↔ (m = n) := ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    simp only [heq_iff]
    split_ifs <;> ring
  · simp [hℓk]

/-- **Weighted `L²` orthonormality of `koornwinderPoly`** on `rightTriangle` for `-1 < α, β, γ`,
`ℓ ≤ m`, and `k ≤ n`. -/
theorem integral_koornwinderPoly_mul_koornwinderPoly {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) {m ℓ n k : ℕ} (hℓm : ℓ ≤ m) (hkn : k ≤ n) :
    ∫ p in rightTriangle,
      aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
        aeval ![p.1, p.2] (koornwinderPoly α β γ n k) *
        koornwinderWeight α β γ p =
      if m = n ∧ ℓ = k then 1 else 0 := by
  have hcongr : ∀ p : ℝ × ℝ,
      aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
        aeval ![p.1, p.2] (koornwinderPoly α β γ n k) *
        koornwinderWeight α β γ p =
      (koornwinderNormConst α β γ m ℓ * koornwinderNormConst α β γ n k) *
        (aeval ![p.1, p.2] (koornwinderBasisPoly ℝ α β γ m ℓ) *
          aeval ![p.1, p.2] (koornwinderBasisPoly ℝ α β γ n k) *
          koornwinderWeight α β γ p) := fun p ↦ by
    simp only [koornwinderPoly_def, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  simp_rw [hcongr]
  rw [integral_const_mul, integral_koornwinderBasisPoly_mul_koornwinderBasisPoly hα hβ hγ hℓm hkn]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hpos : 0 <
        Polynomial.shiftedJacobiNormH (β + γ + 2 * (ℓ : ℝ) + 1) α (m - ℓ) *
          Polynomial.shiftedJacobiNormH γ β ℓ :=
      mul_pos
        (Polynomial.shiftedJacobiNormH_pos (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) hα (m - ℓ))
        (Polynomial.shiftedJacobiNormH_pos hγ hβ ℓ)
    rw [koornwinderNormConst_def, one_div, ← mul_inv, Real.mul_self_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  · rw [mul_zero]

/-- **Bochner-integral orthonormality** of `koornwinderPoly` with respect to
`koornwinderMeasure α β γ` for `-1 < α, β, γ`, `ℓ ≤ m`, and `k ≤ n`. -/
theorem integral_koornwinderMeasure_koornwinderPoly_mul {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) {m ℓ n k : ℕ} (hℓm : ℓ ≤ m) (hkn : k ≤ n) :
    ∫ p,
      aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
        aeval ![p.1, p.2] (koornwinderPoly α β γ n k) ∂(koornwinderMeasure α β γ) =
      if m = n ∧ ℓ = k then 1 else 0 := by
  rw [integral_koornwinderMeasure_eq_integral_rightTriangle,
    integral_koornwinderPoly_mul_koornwinderPoly hα hβ hγ hℓm hkn]

/-- **Orthogonality to lower-degree bivariate polynomials**: for `-1 < α, β, γ`, `ℓ ≤ m`, and any
`q : MvPolynomial (Fin 2) ℝ` with `q.totalDegree < m`, `q` is orthogonal to
`koornwinderPoly α β γ m ℓ` on `rightTriangle`. -/
theorem integral_mvPoly_mul_koornwinderPoly_eq_zero_of_totalDegree_lt {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    {q : MvPolynomial (Fin 2) ℝ} (hq : q.totalDegree < m) :
    ∫ p in rightTriangle,
      aeval ![p.1, p.2] q * aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
        koornwinderWeight α β γ p = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact absurd hq (Nat.not_lt_zero _)
  · have hdeg_le : q.totalDegree ≤ m - 1 := by omega
    have hmem := mem_span_koornwinderBasisPoly_of_totalDegree_le hα hβ hγ hdeg_le
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun r ↦ ∫ p in rightTriangle,
          aeval ![p.1, p.2] r * aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
            koornwinderWeight α β γ p
        map_add' := fun r₁ r₂ ↦ by
          have hsplit : (fun p : ℝ × ℝ ↦
                aeval ![p.1, p.2] (r₁ + r₂) * aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
                  koornwinderWeight α β γ p) =
              (fun p : ℝ × ℝ ↦
                aeval ![p.1, p.2] r₁ * aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
                  koornwinderWeight α β γ p +
                aeval ![p.1, p.2] r₂ * aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
                  koornwinderWeight α β γ p) := by
            ext p; simp only [map_add]; ring
          rw [hsplit, integral_add
            (integrableOn_aeval_mul_aeval_koornwinderWeight hα hβ hγ r₁ _)
            (integrableOn_aeval_mul_aeval_koornwinderWeight hα hβ hγ r₂ _)]
        map_smul' := fun c r ↦ by
          dsimp only [RingHom.id_apply, smul_eq_mul]
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_rightTriangle fun p _ ↦ ?_
          simp only [map_smul, smul_eq_mul]; ring }
    change L q = 0
    refine Submodule.span_induction (p := fun r _ ↦ L r = 0) ?_ (by simp [L])
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hmem
    rintro _ ⟨n, _, k, hkn, rfl⟩
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    have hnc : koornwinderNormConst α β γ n k ≠ 0 := (koornwinderNormConst_pos hα hβ hγ n k).ne'
    have hrew : (fun p : ℝ × ℝ ↦
          aeval ![p.1, p.2] (koornwinderBasisPoly ℝ α β γ n k) *
            aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
            koornwinderWeight α β γ p) =
        fun p : ℝ × ℝ ↦ (koornwinderNormConst α β γ n k)⁻¹ *
          (aeval ![p.1, p.2] (koornwinderPoly α β γ n k) *
            aeval ![p.1, p.2] (koornwinderPoly α β γ m ℓ) *
            koornwinderWeight α β γ p) := by
      ext p
      simp only [koornwinderPoly_def, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      field_simp [hnc]
    rw [hrew, integral_const_mul, integral_koornwinderPoly_mul_koornwinderPoly hα hβ hγ hkn hℓm,
      ite_eq_right_iff.mpr (fun _ ↦ by omega), mul_zero]

end Orthogonality

/-! ### Complete `L²` Hilbert basis -/

section HilbertBasis

/-- Triangular index type `{(n, k) ∈ ℕ × ℕ | k ≤ n}` for the bivariate Proriol–Koornwinder
system. -/
abbrev TriIndex : Type := {nk : ℕ × ℕ // nk.2 ≤ nk.1}

/-- Finite triangular index type `{(n, k) ∈ ℕ × ℕ | n ≤ M ∧ k ≤ n}` of polynomials of total degree
at most `M`. -/
abbrev TriIndexLE (M : ℕ) : Type := {nk : ℕ × ℕ // nk.1 ≤ M ∧ nk.2 ≤ nk.1}

/-- Fintype instance on `MvPolynomial.TriIndexLE M`. -/
instance instFintypeTriIndexLE (M : ℕ) : Fintype (TriIndexLE M) :=
  Fintype.ofEquiv (Σ n : Fin (M + 1), Fin (n.val + 1))
    { toFun := fun ⟨n, k⟩ ↦ ⟨(n.val, k.val), Nat.lt_succ_iff.mp n.isLt, Nat.lt_succ_iff.mp k.isLt⟩
      invFun := fun ⟨⟨n, k⟩, hn, hk⟩ ↦ ⟨⟨n, Nat.lt_succ_of_le hn⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }

/-- Cardinality `Fintype.card (TriIndexLE M) = (M + 1) * (M + 2) / 2` matching
`dim ℝ[X, Y]_{≤ M}`. -/
theorem card_triIndexLE (M : ℕ) :
    Fintype.card (TriIndexLE M) = (M + 1) * (M + 2) / 2 := by
  let e : TriIndexLE M ≃ Σ n : Fin (M + 1), Fin (n.val + 1) :=
    { toFun := fun ⟨⟨n, k⟩, hn, hk⟩ ↦ ⟨⟨n, Nat.lt_succ_of_le hn⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩
      invFun := fun ⟨n, k⟩ ↦ ⟨(n.val, k.val), Nat.lt_succ_iff.mp n.isLt, Nat.lt_succ_iff.mp k.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i ↦ i + 1)]
  have h2 : (∑ i ∈ range (M + 1), (i + 1)) * 2 = (M + 1) * (M + 2) := by
    induction M with
    | zero => simp
    | succ m ih => rw [sum_range_succ, add_mul, ih]; ring
  rw [← h2, Nat.mul_div_cancel _ Nat.zero_lt_two]

private lemma memLp_two_of_continuousOn {α β γ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g rightTriangle)
    (hgm : AEStronglyMeasurable g (koornwinderMeasure α β γ)) :
    MemLp g 2 (koornwinderMeasure α β γ) := by
  have _ : IsFiniteMeasure (koornwinderMeasure α β γ) :=
    isFiniteMeasure_koornwinderMeasure hα hβ hγ
  obtain ⟨C, hC⟩ := isCompact_rightTriangle.exists_bound_of_continuousOn hg
  refine MemLp.of_bound hgm C ?_
  have hae : ∀ᵐ p ∂(koornwinderMeasure α β γ), p ∈ rightTriangle := by
    rw [ae_koornwinderMeasure_iff_ae_openRightTriangle]
    filter_upwards [ae_restrict_mem measurableSet_openRightTriangle] with p hp
    exact openRightTriangle_subset_rightTriangle hp
  filter_upwards [hae] with p hp using hC p hp

/-- The `nk`-th orthonormal Proriol–Koornwinder polynomial as an element of
`Lp ℝ 2 (koornwinderMeasure α β γ)`. -/
def koornwinderPolyLp {α β γ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ)
    (nk : TriIndex) : Lp ℝ 2 (koornwinderMeasure α β γ) :=
  (memLp_two_of_continuousOn hα hβ hγ
    (continuous_aeval_pair (koornwinderPoly α β γ nk.1.1 nk.1.2)).continuousOn
    (continuous_aeval_pair (koornwinderPoly α β γ nk.1.1 nk.1.2)).aestronglyMeasurable).toLp _

/-- Almost-everywhere evaluation formula for `koornwinderPolyLp`. -/
theorem coeFn_koornwinderPolyLp {α β γ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ)
    (nk : TriIndex) :
    (koornwinderPolyLp hα hβ hγ nk : ℝ × ℝ → ℝ) =ᵐ[koornwinderMeasure α β γ]
      fun p : ℝ × ℝ ↦ aeval ![p.1, p.2] (koornwinderPoly α β γ nk.1.1 nk.1.2) :=
  MemLp.coeFn_toLp _

private def restrictToRightTriangleHom :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] C(rightTriangle, ℝ) where
  toFun q := ⟨fun p : rightTriangle ↦ aeval ![p.1.1, p.1.2] q,
    (continuous_aeval_pair q).comp continuous_subtype_val⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp

private lemma mvPolySubalgebra_separatesPoints :
    (AlgHom.range restrictToRightTriangleHom).SeparatesPoints := by
  intro x y hxy
  have hval : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
  rcases not_and_or.mp (Prod.ext_iff.not.mp hval) with h1 | h2
  · exact ⟨⇑(restrictToRightTriangleHom (X 0)),
      ⟨restrictToRightTriangleHom (X 0),
        AlgHom.mem_range_self restrictToRightTriangleHom (X 0), rfl⟩,
      by simpa [restrictToRightTriangleHom] using h1⟩
  · exact ⟨⇑(restrictToRightTriangleHom (X 1)),
      ⟨restrictToRightTriangleHom (X 1),
        AlgHom.mem_range_self restrictToRightTriangleHom (X 1), rfl⟩,
      by simpa [restrictToRightTriangleHom] using h2⟩

private lemma integral_mvPoly_mul_eq_zero_of_forall_koornwinderPoly {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (koornwinderMeasure α β γ))
    (hzero : ∀ nk : TriIndex,
      ∫ p, f p * aeval ![p.1, p.2] (koornwinderPoly α β γ nk.1.1 nk.1.2)
        ∂(koornwinderMeasure α β γ) = 0)
    (q : MvPolynomial (Fin 2) ℝ) :
    ∫ p, f p * aeval ![p.1, p.2] q ∂(koornwinderMeasure α β γ) = 0 := by
  have _ : IsFiniteMeasure (koornwinderMeasure α β γ) :=
    isFiniteMeasure_koornwinderMeasure hα hβ hγ
  have hint : ∀ r : MvPolynomial (Fin 2) ℝ,
      Integrable (fun p : ℝ × ℝ ↦ f p * aeval ![p.1, p.2] r) (koornwinderMeasure α β γ) :=
    fun r ↦ hf.integrable_mul <| memLp_two_of_continuousOn hα hβ hγ
      (continuous_aeval_pair r).continuousOn (continuous_aeval_pair r).aestronglyMeasurable
  let Φ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun r ↦ ∫ p, f p * aeval ![p.1, p.2] r ∂(koornwinderMeasure α β γ)
      map_add' := fun r₁ r₂ ↦ by
        have hsp : (fun p : ℝ × ℝ ↦ f p * aeval ![p.1, p.2] (r₁ + r₂)) =
            fun p : ℝ × ℝ ↦ f p * aeval ![p.1, p.2] r₁ + f p * aeval ![p.1, p.2] r₂ := by
          ext p; simp only [map_add]; ring
        rw [hsp, integral_add (hint r₁) (hint r₂)]
      map_smul' := fun c r ↦ by
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        simp only [map_smul, smul_eq_mul]; ring }
  change Φ q = 0
  have hmem := mem_span_koornwinderBasisPoly_of_totalDegree_le hα hβ hγ (le_rfl : q.totalDegree ≤ _)
  refine Submodule.span_induction (p := fun r _ ↦ Φ r = 0) ?_ (by simp [Φ])
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hmem
  rintro _ ⟨n, _, k, hkn, rfl⟩
  dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hnc : koornwinderNormConst α β γ n k ≠ 0 := (koornwinderNormConst_pos hα hβ hγ n k).ne'
  have hrew : (fun p : ℝ × ℝ ↦ f p * aeval ![p.1, p.2] (koornwinderBasisPoly ℝ α β γ n k)) =
      fun p : ℝ × ℝ ↦ (koornwinderNormConst α β γ n k)⁻¹ *
        (f p * aeval ![p.1, p.2] (koornwinderPoly α β γ n k)) := by
    ext p
    simp only [koornwinderPoly_def, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp [hnc]
  rw [hrew, integral_const_mul, hzero ⟨(n, k), hkn⟩, mul_zero]

/-- **Proriol–Koornwinder `L²` completeness**: if `f ∈ L²(koornwinderMeasure α β γ)` has vanishing
inner product with `koornwinderPoly α β γ nk.1.1 nk.1.2` for all `nk : TriIndex`, then `f = 0`
almost everywhere under `koornwinderMeasure α β γ`. -/
theorem ae_eq_zero_of_forall_integral_koornwinderPoly_mul_eq_zero {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (koornwinderMeasure α β γ))
    (hzero : ∀ nk : TriIndex,
      ∫ p, f p * aeval ![p.1, p.2] (koornwinderPoly α β γ nk.1.1 nk.1.2)
        ∂(koornwinderMeasure α β γ) = 0) :
    f =ᵐ[koornwinderMeasure α β γ] 0 := by
  let μ := koornwinderMeasure α β γ
  have _ : IsFiniteMeasure μ := isFiniteMeasure_koornwinderMeasure hα hβ hγ
  have _ : IsCompact rightTriangle := isCompact_rightTriangle
  have _ : CompactSpace rightTriangle := isCompact_iff_compactSpace.mp isCompact_rightTriangle
  have hcont_orth : ∀ g : (ℝ × ℝ) →ᵇ ℝ, ∫ p, f p * g p ∂μ = 0 := by
    intro g
    let gT : C(rightTriangle, ℝ) := g.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
    by_contra hne
    have hpos : 0 < |∫ p, f p * g p ∂μ| := abs_pos.mpr hne
    have hf_int : Integrable f μ := hf.integrable one_le_two
    let M : ℝ := ∫ p, |f p| ∂μ + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) one_pos
    let ε : ℝ := |∫ p, f p * g p ∂μ| / (2 * M)
    have hε : 0 < ε := div_pos hpos (mul_pos two_pos hM_pos)
    obtain ⟨⟨_, q, rfl⟩, hdist⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (AlgHom.range restrictToRightTriangleHom) mvPolySubalgebra_separatesPoints gT ε hε
    rw [ContinuousMap.norm_lt_iff _ hε] at hdist
    have hPq_zero : ∫ p, f p * aeval ![p.1, p.2] q ∂μ = 0 :=
      integral_mvPoly_mul_eq_zero_of_forall_koornwinderPoly hα hβ hγ hf hzero q
    have hg_int : Integrable (fun p ↦ f p * g p) μ :=
      hf.integrable_mul <| memLp_two_of_continuousOn hα hβ hγ
        g.continuous.continuousOn g.continuous.aestronglyMeasurable
    have hq_int : Integrable (fun p ↦ f p * aeval ![p.1, p.2] q) μ :=
      hf.integrable_mul <| memLp_two_of_continuousOn hα hβ hγ
        (continuous_aeval_pair q).continuousOn (continuous_aeval_pair q).aestronglyMeasurable
    have hdiff_int : Integrable (fun p ↦ f p * (g p - aeval ![p.1, p.2] q)) μ :=
      (hg_int.sub hq_int).congr (Filter.Eventually.of_forall fun p ↦ by dsimp; ring)
    have heq_diff : ∫ p, f p * g p ∂μ = ∫ p, f p * (g p - aeval ![p.1, p.2] q) ∂μ := by
      have hsub : (fun p ↦ f p * (g p - aeval ![p.1, p.2] q)) =
          fun p ↦ f p * g p - f p * aeval ![p.1, p.2] q := by ext p; ring
      rw [hsub, integral_sub hg_int hq_int, hPq_zero, sub_zero]
    have hae_T : ∀ᵐ p ∂μ, p ∈ rightTriangle := by
      rw [ae_koornwinderMeasure_iff_ae_openRightTriangle]
      filter_upwards [ae_restrict_mem measurableSet_openRightTriangle] with p hp
      exact openRightTriangle_subset_rightTriangle hp
    have hbound : |∫ p, f p * (g p - aeval ![p.1, p.2] q) ∂μ| ≤ ε * ∫ p, |f p| ∂μ := by
      calc |∫ p, f p * (g p - aeval ![p.1, p.2] q) ∂μ|
          ≤ ∫ p, ‖f p * (g p - aeval ![p.1, p.2] q)‖ ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun p ↦ f p * (g p - aeval ![p.1, p.2] q))
        _ ≤ ∫ p, |f p| * ε ∂μ := by
          refine integral_mono_ae hdiff_int.norm (hf_int.norm.mul_const ε) ?_
          filter_upwards [hae_T] with p hp
          rw [Real.norm_eq_abs, abs_mul]
          have hd : |(restrictToRightTriangleHom q) ⟨p, hp⟩ - g p| ≤ ε := (hdist ⟨p, hp⟩).le
          rw [abs_sub_comm] at hd
          exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        _ = ε * ∫ p, |f p| ∂μ := by rw [integral_mul_const, mul_comm]
    rw [← heq_diff] at hbound
    have hlt : ε * ∫ p, |f p| ∂μ < |∫ p, f p * g p ∂μ| := by
      calc ε * ∫ p, |f p| ∂μ
          < ε * M := mul_lt_mul_of_pos_left (lt_add_one _) hε
        _ = |∫ p, f p * g p ∂μ| / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
        _ < |∫ p, f p * g p ∂μ| := half_lt_self hpos
    exact (not_le_of_gt hlt) hbound
  let F : Lp ℝ 2 μ := hf.toLp f
  have hF_orth : ∀ G : (ℝ × ℝ) →ᵇ ℝ, ⟪F, BoundedContinuousFunction.toLp 2 μ ℝ G⟫ = 0 := by
    intro G
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∫ p, inner ℝ (F p) ((BoundedContinuousFunction.toLp 2 μ ℝ G) p) ∂μ =
        ∫ p, f p * G p ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, BoundedContinuousFunction.coeFn_toLp 2 μ ℝ G] with p hFp hGp
      rw [hFp, hGp, RCLike.inner_apply, RCLike.conj_to_real]
      ring
    rw [hcongr, hcont_orth G]
  have hd : DenseRange (BoundedContinuousFunction.toLp 2 μ ℝ : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] Lp ℝ 2 μ) :=
    BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ ENNReal.ofNat_ne_top
  have hF_self : ⟪F, F⟫ = 0 := by
    have hclosed : IsClosed {w : Lp ℝ 2 μ | ⟪F, w⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub : Set.range (BoundedContinuousFunction.toLp 2 μ ℝ : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] Lp ℝ 2 μ) ⊆
        {w : Lp ℝ 2 μ | ⟪F, w⟫ = 0} := by
      rintro _ ⟨G, rfl⟩; exact hF_orth G
    have hcl := closure_minimal hsub hclosed
    rw [hd.closure_eq] at hcl
    exact hcl (mem_univ F)
  exact hf.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp (inner_self_eq_zero.mp hF_self))

private lemma orthonormal_koornwinderPolyLp {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) :
    Orthonormal ℝ (koornwinderPolyLp hα hβ hγ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [MeasureTheory.L2.inner_def]
  have hcongr : ∫ p, inner ℝ (koornwinderPolyLp hα hβ hγ i p)
        (koornwinderPolyLp hα hβ hγ j p) ∂(koornwinderMeasure α β γ) =
      ∫ p, aeval ![p.1, p.2] (koornwinderPoly α β γ i.1.1 i.1.2) *
        aeval ![p.1, p.2] (koornwinderPoly α β γ j.1.1 j.1.2) ∂(koornwinderMeasure α β γ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_koornwinderPolyLp hα hβ hγ i,
      coeFn_koornwinderPolyLp hα hβ hγ j] with p hi hj
    rw [hi, hj, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  rw [hcongr, integral_koornwinderMeasure_koornwinderPoly_mul hα hβ hγ i.2 j.2]
  have heq : (i.1.1 = j.1.1 ∧ i.1.2 = j.1.2) ↔ i = j := by
    constructor
    · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1 h2)
    · rintro rfl; exact ⟨rfl, rfl⟩
  simp only [heq]

private lemma orthogonal_span_koornwinderPolyLp_eq_bot {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) :
    (Submodule.span ℝ (Set.range (koornwinderPolyLp hα hβ hγ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro G hG
  rw [Submodule.mem_orthogonal'] at hG
  have hzero : ∀ nk : TriIndex,
      ∫ p, (G : ℝ × ℝ → ℝ) p * aeval ![p.1, p.2] (koornwinderPoly α β γ nk.1.1 nk.1.2)
        ∂(koornwinderMeasure α β γ) = 0 := by
    intro nk
    have h0 := hG (koornwinderPolyLp hα hβ hγ nk) (Submodule.subset_span ⟨nk, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_koornwinderPolyLp hα hβ hγ nk] with p hnk
    rw [hnk, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  exact Lp.eq_zero_iff_ae_eq_zero.mpr
    (ae_eq_zero_of_forall_integral_koornwinderPoly_mul_eq_zero hα hβ hγ (Lp.memLp G) hzero)

/-- **Complete `L²` Hilbert basis of orthonormal Proriol–Koornwinder polynomials** on
`Lp ℝ 2 (koornwinderMeasure α β γ)` for `-1 < α, β, γ`. -/
def koornwinderHilbertBasis {α β γ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) :
    HilbertBasis TriIndex ℝ (Lp ℝ 2 (koornwinderMeasure α β γ)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_koornwinderPolyLp hα hβ hγ)
    (orthogonal_span_koornwinderPolyLp_eq_bot hα hβ hγ)

/-- Function-coercion characterization of `koornwinderHilbertBasis`. -/
@[simp]
theorem coeFn_koornwinderHilbertBasis {α β γ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) :
    ⇑(koornwinderHilbertBasis hα hβ hγ) = koornwinderPolyLp hα hβ hγ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Pointwise almost-everywhere evaluation of `koornwinderHilbertBasis hα hβ hγ nk`. -/
theorem coeFn_koornwinderHilbertBasis_apply {α β γ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) (nk : TriIndex) :
    ((koornwinderHilbertBasis hα hβ hγ nk : Lp ℝ 2 (koornwinderMeasure α β γ)) : ℝ × ℝ → ℝ) =ᵐ[
      koornwinderMeasure α β γ]
      fun p : ℝ × ℝ ↦ aeval ![p.1, p.2] (koornwinderPoly α β γ nk.1.1 nk.1.2) := by
  rw [coeFn_koornwinderHilbertBasis]
  exact coeFn_koornwinderPolyLp hα hβ hγ nk

end HilbertBasis

/-! ### Legendre-triangle witnesses and `α = -1` boundary sharpness -/

section Witnesses

/-- Explicit degree-`(1, 0)` unnormalized Proriol–Koornwinder polynomial over a characteristic-zero
field `K`: `K_{1, 0}^{(α, β, γ)}(X₀, X₁) = C (α + β + γ + 3) * X 0 - C (α + 1)`. -/
theorem koornwinderBasisPoly_one_zero (K : Type*) [Field K] [CharZero K] (α β γ : K) :
    koornwinderBasisPoly K α β γ 1 0 = C (α + β + γ + 3) * X 0 - C (α + 1) := by
  rw [koornwinderBasisPoly_def, Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero,
    koornwinderYFactor_zero, mul_one, Polynomial.jacobiPoly_one]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    map_add, map_mul, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one]
  have h1 : (β + γ + 1 + α + 2) / (2 : K) * (2 : K) = α + β + γ + 3 := by
    field_simp [two_ne_zero]; ring
  have h2 : (β + γ + 1 + α + 2) / (2 : K) - (β + γ + 1 - α) / (2 : K) = α + 1 := by
    field_simp [two_ne_zero]; ring
  calc (C ((β + γ + 1 + α + 2) / (2 : K)) : MvPolynomial (Fin 2) K) * (C 2 * X 0 - 1) +
        C ((β + γ + 1 - α) / (2 : K))
      = (C (((β + γ + 1 + α + 2) / (2 : K)) * (2 : K)) : MvPolynomial (Fin 2) K) * X 0 -
          C ((β + γ + 1 + α + 2) / (2 : K) - (β + γ + 1 - α) / (2 : K)) := by
        rw [map_sub, map_mul]; ring
    _ = C (α + β + γ + 3) * X 0 - C (α + 1) := by rw [h1, h2]
    _ = (C α + C β + C γ + C 3) * X 0 - (C α + 1) := by simp only [map_add, map_one]

/-- Explicit degree-`(1, 1)` unnormalized Proriol–Koornwinder polynomial over a characteristic-zero
field `K`:
`K_{1, 1}^{(α, β, γ)}(X₀, X₁) = C (β + 1) * X 0 + C (β + γ + 2) * X 1 - C (β + 1)`. -/
theorem koornwinderBasisPoly_one_one (K : Type*) [Field K] [CharZero K] (α β γ : K) :
    koornwinderBasisPoly K α β γ 1 1 =
      C (β + 1) * X 0 + C (β + γ + 2) * X 1 - C (β + 1) := by
  rw [koornwinderBasisPoly_def, Nat.sub_self, Polynomial.jacobiPoly_zero, Polynomial.one_comp,
    map_one, one_mul, koornwinderYFactor_def, sum_range_succ, Finset.range_one, sum_singleton]
  simp only [Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, mul_one,
    Ring.choose_zero_right, Ring.choose_one_right, one_mul, mul_one, map_add, map_one, map_ofNat]
  ring

/-- Legendre-triangle first univariate norm
`shiftedJacobiNormH (2 * k + 1) 0 (n - k) = 1 / (2 * (n + 1))` for `k ≤ n`. -/
theorem shiftedJacobiNormH_legendre_first {n k : ℕ} (hkn : k ≤ n) :
    Polynomial.shiftedJacobiNormH (2 * (k : ℝ) + 1) 0 (n - k) = 1 / (2 * ((n : ℝ) + 1)) := by
  have h1 := Polynomial.shiftedJacobiNormH_eq_gamma
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < 2 * (k : ℝ) + 1) neg_one_lt_zero (n - k)
    (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (n - k)])
  rw [h1]
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hg1 : 1 + (2 * (k : ℝ) + 1) + ((n - k : ℕ) : ℝ) = ((n + k + 2 : ℕ) : ℝ) := by
    rw [hcast]; push_cast; ring
  have hg2 : 1 + (0 : ℝ) + ((n - k : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by ring
  have hg3 : 1 + (2 * (k : ℝ) + 1) + 0 + 2 * ((n - k : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) := by
    rw [hcast]; ring
  have hg4 : 1 + (2 * (k : ℝ) + 1) + 0 + ((n - k : ℕ) : ℝ) = ((n + k + 2 : ℕ) : ℝ) := by
    rw [hcast]; push_cast; ring
  rw [hg1, hg2, hg3, hg4, Real.Gamma_nat_eq_factorial (n - k)]
  have hf1 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : Real.Gamma ((n + k + 2 : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hf3 : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hf1, hf2, hf3]

/-- Legendre-triangle second univariate norm `shiftedJacobiNormH 0 0 k = 1 / (2 * k + 1)`. -/
theorem shiftedJacobiNormH_legendre_second (k : ℕ) :
    Polynomial.shiftedJacobiNormH 0 0 k = 1 / (2 * (k : ℝ) + 1) := by
  rw [Polynomial.shiftedJacobiNormH_eq_gamma neg_one_lt_zero neg_one_lt_zero k
    (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  rw [show 1 + (0 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring,
    show 1 + (0 : ℝ) + 0 + 2 * (k : ℝ) = 2 * (k : ℝ) + 1 by ring,
    show 1 + (0 : ℝ) + 0 + (k : ℝ) = (k : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial k]
  have hf1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hf2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hf1, hf2]

/-- Legendre-triangle normalization constant
`koornwinderNormConst 0 0 0 n k = √(2 * (n + 1) * (2 * k + 1))` for `k ≤ n`. -/
theorem koornwinderNormConst_zero_zero_zero {n k : ℕ} (hkn : k ≤ n) :
    koornwinderNormConst 0 0 0 n k = Real.sqrt (2 * ((n : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
  rw [koornwinderNormConst_def, show (0 : ℝ) + 0 + 2 * (k : ℝ) + 1 = 2 * (k : ℝ) + 1 by ring,
    shiftedJacobiNormH_legendre_first hkn, shiftedJacobiNormH_legendre_second k]
  rw [show (1 / (2 * ((n : ℝ) + 1))) * (1 / (2 * (k : ℝ) + 1)) =
      (2 * ((n : ℝ) + 1) * (2 * (k : ℝ) + 1))⁻¹ by field_simp,
    Real.sqrt_inv, one_div, inv_inv]

/-- Explicit Legendre-triangle orthonormal polynomial at `(0, 0)`: `p_{0, 0}^{(0, 0, 0)} = C √2`. -/
theorem koornwinderPoly_legendre_zero_zero :
    koornwinderPoly 0 0 0 0 0 = C (Real.sqrt 2) := by
  rw [koornwinderPoly_def, koornwinderNormConst_zero_zero_zero le_rfl,
    koornwinderBasisPoly_zero_zero, mul_one]
  congr 1; norm_num

/-- Explicit Legendre-triangle orthonormal polynomial at `(1, 0)`:
`p_{1, 0}^{(0, 0, 0)} = C 6 * X 0 - C 2`. -/
theorem koornwinderPoly_legendre_one_zero :
    koornwinderPoly 0 0 0 1 0 = C 6 * X 0 - C 2 := by
  rw [koornwinderPoly_def, koornwinderNormConst_zero_zero_zero (Nat.zero_le 1),
    koornwinderBasisPoly_one_zero]
  have hs : Real.sqrt (2 * (((1 : ℕ) : ℝ) + 1) * (2 * ((0 : ℕ) : ℝ) + 1)) = 2 := by
    rw [show (2 : ℝ) * (((1 : ℕ) : ℝ) + 1) * (2 * ((0 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs, mul_sub, ← mul_assoc, ← map_mul C, ← map_mul C]
  norm_num

/-- Explicit Legendre-triangle orthonormal polynomial at `(1, 1)`:
`p_{1, 1}^{(0, 0, 0)} = C (2 * √3) * (X 0 + C 2 * X 1 - 1)`. -/
theorem koornwinderPoly_legendre_one_one :
    koornwinderPoly 0 0 0 1 1 = C (2 * Real.sqrt 3) * (X 0 + C 2 * X 1 - 1) := by
  rw [koornwinderPoly_def, koornwinderNormConst_zero_zero_zero le_rfl,
    koornwinderBasisPoly_one_one]
  have hs : Real.sqrt (2 * (((1 : ℕ) : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1)) = 2 * Real.sqrt 3 := by
    rw [show (2 : ℝ) * (((1 : ℕ) : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hs]
  congr 1
  simp

/-- **Boundary `α = -1` sharpness witness**: `koornwinderWeight (-1) 0 0` fails to be integrable
on `rightTriangle`, showing that the threshold `-1 < α` is sharp. -/
theorem not_integrableOn_koornwinderWeight_neg_one :
    ¬ IntegrableOn (koornwinderWeight (-1) 0 0) rightTriangle volume := by
  intro hint
  have hduffy := (integrableOn_rightTriangle_iff_duffy
    (measurable_koornwinderWeight (-1) 0 0).aestronglyMeasurable).mp hint
  have hbox : IntegrableOn (fun q : ℝ × ℝ ↦ (1 - q.1) * koornwinderWeight (-1) 0 0 (duffyMap q))
      (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) volume :=
    hduffy.mono_set (prod_mono (Ioo_subset_Ioo_right (by norm_num)) Set.Subset.rfl)
  have hcongr : IntegrableOn (fun q : ℝ × ℝ ↦ (1 - q.1) * q.1 ^ (-1 : ℝ))
      (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) volume := by
    refine hbox.congr_fun (fun q hq ↦ ?_) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    have hq1 : q.1 ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.1, by linarith [hq.1.2]⟩
    have hsep := one_sub_mul_koornwinderWeight_duffy (-1) 0 0 hq1 hq.2
    simp only [zero_add, Real.rpow_one, Real.rpow_zero, mul_one] at hsep
    exact hsep
  rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hcongr
  have hnu : volume.restrict (Ioo (0 : ℝ) 1) ≠ 0 := by
    intro h0
    have hm := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
    simp [Real.volume_Ioo] at hm
  have hfst : Integrable (fun x : ℝ ↦ (1 - x) * x ^ (-1 : ℝ))
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) := hcongr.of_comp_fst hnu
  have hmono : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (-1 : ℝ)) (Ioo 0 (1 / 2)) volume := by
    refine Integrable.mono' hfst
      ((measurable_id.pow_const (-1 : ℝ)).const_mul (1 / 2 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_pos : 0 < x ^ (-1 : ℝ) := Real.rpow_pos_of_pos hx.1 (-1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos hx_pos]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) hx_pos.le
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 (1 / 2)) volume :=
    (hmono.const_mul (2 : ℝ)).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hrpow
  linarith

end Witnesses

end MvPolynomial
