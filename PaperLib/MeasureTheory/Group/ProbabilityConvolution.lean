module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba

import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Convolution of Probability Measures, Two-Point Laws, and Non-Invertibility

This module develops the multiplicative convolution `MeasureTheory.ProbabilityMeasure.mconv` and
additive convolution `MeasureTheory.ProbabilityMeasure.addConv` on
`MeasureTheory.ProbabilityMeasure` without introducing orphan global `Mul`/`Add`/`Monoid`
instances on `ProbabilityMeasure`. It also introduces symmetric two-point probability measures
`MeasureTheory.ProbabilityMeasure.twoPointProba`, establishes the extreme-point property of Dirac
probability measures, and proves general non-invertibility theorems for convolution without any
compactness assumption (cf. H. Heyer, *Probability Measures on Locally Compact Groups*,
Springer, 1977).

## Main declarations

- **Convolution on probability measures**:
  `MeasureTheory.ProbabilityMeasure.mconv`, `MeasureTheory.ProbabilityMeasure.addConv`,
  `MeasureTheory.ProbabilityMeasure.mconv_def`, `MeasureTheory.ProbabilityMeasure.addConv_def`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_mconv`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_addConv`,
  `MeasureTheory.ProbabilityMeasure.lintegral_mconv`,
  `MeasureTheory.ProbabilityMeasure.lintegral_addConv`,
  `MeasureTheory.ProbabilityMeasure.integral_mconv`,
  `MeasureTheory.ProbabilityMeasure.integral_addConv`,
  `MeasureTheory.ProbabilityMeasure.diracProba_mconv`,
  `MeasureTheory.ProbabilityMeasure.diracProba_addConv`,
  `MeasureTheory.ProbabilityMeasure.mconv_diracProba`,
  `MeasureTheory.ProbabilityMeasure.addConv_diracProba`,
  `MeasureTheory.ProbabilityMeasure.diracProba_mconv_diracProba`,
  `MeasureTheory.ProbabilityMeasure.diracProba_addConv_diracProba`,
  `MeasureTheory.ProbabilityMeasure.diracProba_one_mconv`,
  `MeasureTheory.ProbabilityMeasure.diracProba_zero_addConv`,
  `MeasureTheory.ProbabilityMeasure.mconv_diracProba_one`,
  `MeasureTheory.ProbabilityMeasure.addConv_diracProba_zero`,
  `MeasureTheory.ProbabilityMeasure.mconv_assoc`,
  `MeasureTheory.ProbabilityMeasure.addConv_assoc`,
  `MeasureTheory.ProbabilityMeasure.mconv_comm`,
  `MeasureTheory.ProbabilityMeasure.addConv_comm`.
- **Symmetric two-point laws**:
  `MeasureTheory.ProbabilityMeasure.twoPointProba`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_def`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_twoPointProba`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_self`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_comm`,
  `MeasureTheory.ProbabilityMeasure.integral_twoPointProba`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_mconv_twoPointProba`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_addConv_twoPointProba`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_inv_mconv_twoPointProba`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_neg_addConv_twoPointProba`.
- **Extreme-point characterization and non-invertibility**:
  `MeasureTheory.ProbabilityMeasure.eq_diracProba_of_smul_le_dirac`,
  `MeasureTheory.ProbabilityMeasure.eq_diracProba_of_dirac_eq_smul_add_smul`,
  `MeasureTheory.ProbabilityMeasure.eq_diracProba_of_dirac_eq_convex`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_ne_diracProba`,
  `MeasureTheory.ProbabilityMeasure.eq_diracProba_of_mconv_eq_diracProba`,
  `MeasureTheory.ProbabilityMeasure.eq_diracProba_of_addConv_eq_diracProba`,
  `MeasureTheory.ProbabilityMeasure.eq_diracProba_of_mconv_eq_diracProba_one`,
  `MeasureTheory.ProbabilityMeasure.eq_diracProba_of_addConv_eq_diracProba_zero`,
  `MeasureTheory.ProbabilityMeasure.mconv_eq_diracProba_one_iff`,
  `MeasureTheory.ProbabilityMeasure.addConv_eq_diracProba_zero_iff`,
  `MeasureTheory.ProbabilityMeasure.not_exists_mconv_eq_diracProba_one_of_ne_diracProba`,
  `MeasureTheory.ProbabilityMeasure.not_exists_addConv_eq_diracProba_zero_of_ne_diracProba`,
  `MeasureTheory.ProbabilityMeasure.not_exists_left_mconv_eq_diracProba_one_of_ne_diracProba`,
  `MeasureTheory.ProbabilityMeasure.not_exists_left_addConv_eq_diracProba_zero_of_ne_diracProba`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_not_invertible`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_addConv_not_invertible`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_inv_mconv_ne_one`,
  `MeasureTheory.ProbabilityMeasure.twoPointProba_neg_addConv_ne_zero`.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal MeasureTheory

namespace MeasureTheory

namespace ProbabilityMeasure

section Convolution

/-- Multiplicative convolution of two probability measures, defined as the pushforward of the
product measure along multiplication. -/
@[to_additive addConv
/-- Additive convolution of two probability measures, defined as the pushforward of the product
measure along addition. -/]
def mconv {G : Type*} [Mul G] [MeasurableSpace G]
    (μ ν : ProbabilityMeasure G) : ProbabilityMeasure G :=
  (Measure.map (fun x : G × G ↦ x.1 * x.2)
    ((μ : Measure G).prod (ν : Measure G))).toProbabilityMeasure

/-- Definitional unfolding of `ProbabilityMeasure.mconv`. -/
@[to_additive addConv_def /-- Definitional unfolding of `ProbabilityMeasure.addConv`. -/]
theorem mconv_def {G : Type*} [Mul G] [MeasurableSpace G] (μ ν : ProbabilityMeasure G) :
    μ.mconv ν =
      (Measure.map (fun x : G × G ↦ x.1 * x.2)
        ((μ : Measure G).prod (ν : Measure G))).toProbabilityMeasure := by
  rfl

/-- Unfolding `ProbabilityMeasure.mconv` in terms of `Measure.mconv` on a monoid. -/
@[to_additive addConv_eq_toProbabilityMeasure_conv
/-- Unfolding `ProbabilityMeasure.addConv` in terms of `Measure.conv` on an additive monoid. -/]
theorem mconv_eq_toProbabilityMeasure_mconv {G : Type*} [Monoid G] [MeasurableSpace G]
    (μ ν : ProbabilityMeasure G) :
    μ.mconv ν = ((μ : Measure G) ∗ₘ (ν : Measure G)).toProbabilityMeasure := by
  rfl

/-- Underlying measure of `ProbabilityMeasure.mconv` as a product-measure pushforward. -/
@[to_additive toMeasure_addConv_eq_map
/-- Underlying measure of `ProbabilityMeasure.addConv` as a product-measure pushforward. -/]
theorem toMeasure_mconv_eq_map {G : Type*} [Mul G] [MeasurableSpace G]
    (μ ν : ProbabilityMeasure G) :
    (μ.mconv ν : Measure G) =
      Measure.map (fun x : G × G ↦ x.1 * x.2) ((μ : Measure G).prod (ν : Measure G)) := by
  rfl

/-- Underlying measure of `ProbabilityMeasure.mconv` on a monoid is `Measure.mconv`. -/
@[to_additive (attr := simp) toMeasure_addConv
/-- Underlying measure of `ProbabilityMeasure.addConv` on an additive monoid is `Measure.conv`. -/]
theorem toMeasure_mconv {G : Type*} [Monoid G] [MeasurableSpace G]
    (μ ν : ProbabilityMeasure G) :
    (μ.mconv ν : Measure G) = (μ : Measure G) ∗ₘ (ν : Measure G) := by
  rfl

/-- Lebesgue integral of a measurable nonnegative extended-real function against `μ.mconv ν`. -/
@[to_additive lintegral_addConv
/-- Lebesgue integral of a measurable nonnegative extended-real function against `μ.addConv ν`. -/]
theorem lintegral_mconv {G : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ ν : ProbabilityMeasure G) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(μ.mconv ν : Measure G) =
      ∫⁻ x, ∫⁻ y, f (x * y) ∂(ν : Measure G) ∂(μ : Measure G) := by
  rw [toMeasure_mconv_eq_map, lintegral_map hf measurable_mul, lintegral_prod _ (by fun_prop)]

/-- Evaluation of `μ.mconv ν` on a measurable set as an iterated Lebesgue integral. -/
@[to_additive addConv_apply'
/-- Evaluation of `μ.addConv ν` on a measurable set as an iterated Lebesgue integral. -/]
theorem mconv_apply' {G : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ ν : ProbabilityMeasure G) {s : Set G} (hs : MeasurableSet s) :
    (μ.mconv ν : Measure G) s =
      ∫⁻ x, (ν : Measure G) ((x * ·) ⁻¹' s) ∂(μ : Measure G) := by
  rw [← lintegral_indicator_one hs, lintegral_mconv μ ν (measurable_one.indicator hs)]
  refine lintegral_congr fun x ↦ ?_
  have hcomp : (fun y ↦ s.indicator (1 : G → ℝ≥0∞) (x * y)) = ((x * ·) ⁻¹' s).indicator 1 := rfl
  rw [hcomp, lintegral_indicator_one (hs.preimage (measurable_const_mul x))]

/-- Integrability criterion with respect to `μ.mconv ν`. -/
@[to_additive integrable_addConv_iff
/-- Integrability criterion with respect to `μ.addConv ν`. -/]
theorem integrable_mconv_iff {G E : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    [NormedAddCommGroup E] (μ ν : ProbabilityMeasure G) {f : G → E}
    (hf : AEStronglyMeasurable f (μ.mconv ν : Measure G)) :
    Integrable f (μ.mconv ν : Measure G) ↔
      (∀ᵐ x ∂(μ : Measure G), Integrable (fun y ↦ f (x * y)) (ν : Measure G)) ∧
        Integrable (fun x ↦ ∫ y, ‖f (x * y)‖ ∂(ν : Measure G)) (μ : Measure G) := by
  rw [toMeasure_mconv_eq_map] at hf ⊢
  simp [integrable_map_measure hf (by fun_prop),
    integrable_prod_iff (hf.comp_measurable (by fun_prop))]

/-- Bochner integral of an integrable function against `μ.mconv ν`. -/
@[to_additive integral_addConv
/-- Bochner integral of an integrable function against `μ.addConv ν`. -/]
theorem integral_mconv {G E : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ ν : ProbabilityMeasure G) {f : G → E}
    (hf : Integrable f (μ.mconv ν : Measure G)) :
    ∫ z, f z ∂(μ.mconv ν : Measure G) =
      ∫ x, ∫ y, f (x * y) ∂(ν : Measure G) ∂(μ : Measure G) := by
  rw [toMeasure_mconv_eq_map] at hf ⊢
  rw [integral_map (by fun_prop) hf.1, integral_prod]
  exact (integrable_map_measure hf.1 (by fun_prop)).mp hf

/-- Left convolution with a Dirac probability measure pushes forward by left multiplication. -/
@[to_additive diracProba_addConv
/-- Left convolution with a Dirac probability measure pushes forward by left addition. -/]
theorem diracProba_mconv {G : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    (x : G) (μ : ProbabilityMeasure G) :
    (diracProba x).mconv μ = μ.map (fun y ↦ x * y) := by
  apply toMeasure_injective
  rw [toMeasure_mconv_eq_map, toMeasure_map]
  change Measure.map (fun p : G × G ↦ p.1 * p.2) ((Measure.dirac x).prod (μ : Measure G)) =
    (μ : Measure G).map (fun y ↦ x * y)
  rw [Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Right convolution with a Dirac probability measure pushes forward by right multiplication. -/
@[to_additive addConv_diracProba
/-- Right convolution with a Dirac probability measure pushes forward by right addition. -/]
theorem mconv_diracProba {G : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : ProbabilityMeasure G) (x : G) :
    μ.mconv (diracProba x) = μ.map (fun y ↦ y * x) := by
  apply toMeasure_injective
  rw [toMeasure_mconv_eq_map, toMeasure_map]
  change Measure.map (fun p : G × G ↦ p.1 * p.2) ((μ : Measure G).prod (Measure.dirac x)) =
    (μ : Measure G).map (fun y ↦ y * x)
  rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Multiplicative convolution of two Dirac probability measures is the Dirac measure at `x * y`. -/
@[to_additive (attr := simp) diracProba_addConv_diracProba
/-- Additive convolution of two Dirac probability measures is the Dirac measure at `x + y`. -/]
theorem diracProba_mconv_diracProba {G : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    (x y : G) :
    (diracProba x).mconv (diracProba y) = diracProba (x * y) := by
  apply toMeasure_injective
  rw [mconv_diracProba, toMeasure_map]
  change (Measure.dirac x).map (fun z ↦ z * y) = Measure.dirac (x * y)
  exact Measure.map_dirac' (measurable_mul_const y) x

/-- Dirac probability measure at `1` is a left identity for `ProbabilityMeasure.mconv`. -/
@[to_additive (attr := simp) diracProba_zero_addConv
/-- Dirac probability measure at `0` is a left identity for `ProbabilityMeasure.addConv`. -/]
theorem diracProba_one_mconv {G : Type*} [MulOneClass G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : ProbabilityMeasure G) :
    (diracProba (1 : G)).mconv μ = μ := by
  apply toMeasure_injective
  rw [diracProba_mconv, toMeasure_map]
  simp

/-- Dirac probability measure at `1` is a right identity for `ProbabilityMeasure.mconv`. -/
@[to_additive (attr := simp) addConv_diracProba_zero
/-- Dirac probability measure at `0` is a right identity for `ProbabilityMeasure.addConv`. -/]
theorem mconv_diracProba_one {G : Type*} [MulOneClass G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : ProbabilityMeasure G) :
    μ.mconv (diracProba (1 : G)) = μ := by
  apply toMeasure_injective
  rw [mconv_diracProba, toMeasure_map]
  simp

/-- Associativity of multiplicative convolution of probability measures on a semigroup. -/
@[to_additive addConv_assoc
/-- Associativity of additive convolution of probability measures on an additive semigroup. -/]
theorem mconv_assoc {G : Type*} [Semigroup G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ ν ρ : ProbabilityMeasure G) :
    (μ.mconv ν).mconv ρ = μ.mconv (ν.mconv ρ) := by
  apply toMeasure_injective
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_mconv _ _ hf, lintegral_mconv _ _ hf]
  have h1 :
      ∫⁻ x, ∫⁻ y, f (x * y) ∂(ρ : Measure G) ∂(μ.mconv ν : Measure G) =
        ∫⁻ a, ∫⁻ b, ∫⁻ y, f (a * b * y) ∂(ρ : Measure G) ∂(ν : Measure G) ∂(μ : Measure G) := by
    refine lintegral_mconv μ ν ?_
    exact (Measurable.lintegral_prod_right' (f := fun p : G × G ↦ f (p.1 * p.2))
      (hf.comp measurable_mul))
  have h2 :
      ∫⁻ x, ∫⁻ y, f (x * y) ∂(ν.mconv ρ : Measure G) ∂(μ : Measure G) =
        ∫⁻ a, ∫⁻ b, ∫⁻ y, f (a * (b * y)) ∂(ρ : Measure G) ∂(ν : Measure G) ∂(μ : Measure G) := by
    refine lintegral_congr fun a ↦ ?_
    exact lintegral_mconv ν ρ (hf.comp (measurable_const_mul a))
  rw [h1, h2]
  simp_rw [mul_assoc]

/-- Commutativity of multiplicative convolution of probability measures on a commutative magma. -/
@[to_additive addConv_comm
/-- Commutativity of additive convolution of probability measures on an additive commutative
magma. -/]
theorem mconv_comm {G : Type*} [CommMagma G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ ν : ProbabilityMeasure G) :
    μ.mconv ν = ν.mconv μ := by
  apply toMeasure_injective
  rw [toMeasure_mconv_eq_map, toMeasure_mconv_eq_map, ← Measure.prod_swap,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext p
  exact mul_comm p.2 p.1

/-- Pushforward along a measurable homomorphism commutes with convolution. -/
@[to_additive map_addConv_addHom
/-- Pushforward along a measurable additive homomorphism commutes with additive convolution. -/]
theorem map_mconv_mulHom {G H : Type*} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G]
    [Mul H] [MeasurableSpace H] [MeasurableMul₂ H]
    (μ ν : ProbabilityMeasure G) (L : G →ₙ* H) (hL : Measurable L) :
    (μ.mconv ν).map L = (μ.map L).mconv (ν.map L) := by
  apply toMeasure_injective
  rw [toMeasure_map, toMeasure_mconv_eq_map, toMeasure_mconv_eq_map, toMeasure_map, toMeasure_map,
    Measure.map_map hL measurable_mul]
  have hcomp :
      ((L : G → H) ∘ fun p : G × G ↦ p.1 * p.2) =
        (fun p : H × H ↦ p.1 * p.2) ∘ Prod.map L L := by
    ext p
    simp
  rw [hcomp, ← Measure.map_map measurable_mul (hL.prodMap hL),
    Measure.map_prod_map _ _ hL hL]

end Convolution

section TwoPoint

private lemma isProbabilityMeasure_twoPointMeasure {α : Type*} [MeasurableSpace α] (a₁ a₂ : α) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac a₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac a₂) where
  measure_univ := by simp [ENNReal.inv_two_add_inv_two]

/-- Symmetric two-point probability measure `(1 / 2) • δ_{a₁} + (1 / 2) • δ_{a₂}`. -/
def twoPointProba {α : Type*} [MeasurableSpace α] (a₁ a₂ : α) : ProbabilityMeasure α :=
  ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac a₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac a₂,
    isProbabilityMeasure_twoPointMeasure a₁ a₂⟩

/-- Definitional unfolding of `ProbabilityMeasure.twoPointProba`. -/
theorem twoPointProba_def {α : Type*} [MeasurableSpace α] (a₁ a₂ : α) :
    twoPointProba a₁ a₂ =
      ⟨(2⁻¹ : ℝ≥0∞) • Measure.dirac a₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac a₂,
        ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩ := by
  rfl

/-- Underlying measure of `ProbabilityMeasure.twoPointProba a₁ a₂`. -/
@[simp]
theorem toMeasure_twoPointProba {α : Type*} [MeasurableSpace α] (a₁ a₂ : α) :
    (twoPointProba a₁ a₂ : Measure α) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac a₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac a₂ := by
  rfl

/-- A symmetric two-point measure at coinciding points reduces to the Dirac mass. -/
@[simp]
theorem twoPointProba_self {α : Type*} [MeasurableSpace α] (a : α) :
    twoPointProba a a = diracProba a := by
  apply toMeasure_injective
  rw [toMeasure_twoPointProba, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  rfl

/-- Symmetry of `ProbabilityMeasure.twoPointProba` in its two points. -/
theorem twoPointProba_comm {α : Type*} [MeasurableSpace α] (a₁ a₂ : α) :
    twoPointProba a₁ a₂ = twoPointProba a₂ a₁ := by
  apply toMeasure_injective
  simp [add_comm]

/-- A symmetric two-point measure assigns zero mass to any set disjoint from both points. -/
theorem twoPointProba_apply_of_notMem {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a₁ a₂ : α} {s : Set α} (h₁ : a₁ ∉ s) (h₂ : a₂ ∉ s) :
    twoPointProba a₁ a₂ s = 0 := by
  rw [null_iff_toMeasure_null, toMeasure_twoPointProba]
  simp [Measure.dirac_apply, h₁, h₂]

/-- Lebesgue integral of a measurable extended-real function against `twoPointProba a₁ a₂`. -/
theorem lintegral_twoPointProba' {α : Type*} [MeasurableSpace α] (a₁ a₂ : α)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(twoPointProba a₁ a₂ : Measure α) = 2⁻¹ * f a₁ + 2⁻¹ * f a₂ := by
  rw [toMeasure_twoPointProba, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ hf, lintegral_dirac' _ hf]
  rfl

/-- Lebesgue integral of any extended-real function against `twoPointProba a₁ a₂` when singletons
are measurable. -/
theorem lintegral_twoPointProba {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a₁ a₂ : α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(twoPointProba a₁ a₂ : Measure α) = 2⁻¹ * f a₁ + 2⁻¹ * f a₂ := by
  rw [toMeasure_twoPointProba, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  rfl

/-- Every strongly measurable function is integrable against `twoPointProba a₁ a₂`. -/
theorem integrable_twoPointProba' {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (a₁ a₂ : α) {f : α → E} (hf : StronglyMeasurable f) :
    Integrable f (twoPointProba a₁ a₂ : Measure α) := by
  rw [toMeasure_twoPointProba]
  refine ((integrable_dirac' hf eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac' hf eNorm_lt_top).smul_measure (by simp))

/-- When singletons are measurable, every function into a normed group is integrable against
`twoPointProba a₁ a₂`. -/
theorem integrable_twoPointProba {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] (a₁ a₂ : α) (f : α → E) :
    Integrable f (twoPointProba a₁ a₂ : Measure α) := by
  rw [toMeasure_twoPointProba]
  refine ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp))

/-- Bochner integral of a strongly measurable function against `twoPointProba a₁ a₂`. -/
theorem integral_twoPointProba' {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a₁ a₂ : α) {f : α → E} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂(twoPointProba a₁ a₂ : Measure α) = (1 / 2 : ℝ) • f a₁ + (1 / 2 : ℝ) • f a₂ := by
  rw [toMeasure_twoPointProba,
    integral_add_measure ((integrable_dirac' hf eNorm_lt_top).smul_measure (by simp))
      ((integrable_dirac' hf eNorm_lt_top).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hf, integral_dirac' _ _ hf]
  simp [one_div]

/-- Bochner integral of any function against `twoPointProba a₁ a₂` when singletons are
measurable. -/
theorem integral_twoPointProba {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a₁ a₂ : α) (f : α → E) :
    ∫ x, f x ∂(twoPointProba a₁ a₂ : Measure α) = (1 / 2 : ℝ) • f a₁ + (1 / 2 : ℝ) • f a₂ := by
  rw [toMeasure_twoPointProba,
    integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [one_div]

/-- Pushforward of `twoPointProba a₁ a₂` along a measurable map is `twoPointProba (f a₁) (f a₂)`. -/
theorem map_twoPointProba {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a₁ a₂ : α) {f : α → β} (hf : Measurable f) :
    (twoPointProba a₁ a₂).map f = twoPointProba (f a₁) (f a₂) := by
  apply toMeasure_injective
  rw [toMeasure_map, toMeasure_twoPointProba, toMeasure_twoPointProba,
    Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, Measure.map_dirac' hf]

private lemma inv_two_mul_inv_two_ennreal : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma inv_four_add_inv_four_ennreal : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, show (2 : ℝ≥0∞) * 4⁻¹ = (2 : ℝ≥0∞) * (2 * 2)⁻¹ by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Explicit four-atom expansion for the multiplicative convolution of two symmetric two-point
probability measures. -/
theorem twoPointProba_mconv_twoPointProba {G : Type*} [Mul G] [MeasurableSpace G]
    [MeasurableMul₂ G] (a₁ a₂ b₁ b₂ : G) :
    ((twoPointProba a₁ a₂).mconv (twoPointProba b₁ b₂) : Measure G) =
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ * b₁) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ * b₂) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ * b₁) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ * b₂) := by
  rw [toMeasure_mconv_eq_map, toMeasure_twoPointProba, toMeasure_twoPointProba,
    Measure.add_prod, Measure.prod_add, Measure.prod_add]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac]
  rw [Measure.map_add _ _ measurable_mul, Measure.map_add _ _ measurable_mul,
    Measure.map_add _ _ measurable_mul]
  simp only [Measure.map_smul _ measurable_mul.aemeasurable, Measure.map_dirac' measurable_mul,
    smul_smul, inv_two_mul_inv_two_ennreal, add_assoc]

/-- Explicit four-atom expansion for the additive convolution of two symmetric two-point
probability measures. -/
theorem twoPointProba_addConv_twoPointProba {G : Type*} [Add G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (a₁ a₂ b₁ b₂ : G) :
    ((twoPointProba a₁ a₂).addConv (twoPointProba b₁ b₂) : Measure G) =
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ + b₁) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ + b₂) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ + b₁) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ + b₂) := by
  rw [toMeasure_addConv_eq_map, toMeasure_twoPointProba, toMeasure_twoPointProba,
    Measure.add_prod, Measure.prod_add, Measure.prod_add]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac]
  rw [Measure.map_add _ _ measurable_add, Measure.map_add _ _ measurable_add,
    Measure.map_add _ _ measurable_add]
  simp only [Measure.map_smul _ measurable_add.aemeasurable, Measure.map_dirac' measurable_add,
    smul_smul, inv_two_mul_inv_two_ennreal, add_assoc]

/-- Explicit expansion of `(twoPointProba a₁⁻¹ a₂⁻¹).mconv (twoPointProba a₁ a₂)` in a group,
exhibiting mass `1 / 2` at `1` and `1 / 4` each at `a₁⁻¹ * a₂` and `a₂⁻¹ * a₁`. -/
theorem twoPointProba_inv_mconv_twoPointProba {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] (a₁ a₂ : G) :
    ((twoPointProba a₁⁻¹ a₂⁻¹).mconv (twoPointProba a₁ a₂) : Measure G) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁⁻¹ * a₂) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂⁻¹ * a₁) := by
  rw [twoPointProba_mconv_twoPointProba, inv_mul_cancel, inv_mul_cancel]
  calc
    (4⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁⁻¹ * a₂) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂⁻¹ * a₁) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac 1
      = ((4⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (4⁻¹ : ℝ≥0∞) • Measure.dirac 1) +
          ((4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁⁻¹ * a₂) +
            (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂⁻¹ * a₁)) := by ac_rfl
    _ = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
          (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁⁻¹ * a₂) +
          (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂⁻¹ * a₁) := by
        rw [← add_smul, inv_four_add_inv_four_ennreal, add_assoc]

/-- Explicit expansion of `(twoPointProba (-a₁) (-a₂)).addConv (twoPointProba a₁ a₂)` in an
additive group, exhibiting mass `1 / 2` at `0` and `1 / 4` each at `-a₁ + a₂` and `-a₂ + a₁`. -/
theorem twoPointProba_neg_addConv_twoPointProba {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (a₁ a₂ : G) :
    ((twoPointProba (-a₁) (-a₂)).addConv (twoPointProba a₁ a₂) : Measure G) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (-a₁ + a₂) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (-a₂ + a₁) := by
  rw [twoPointProba_addConv_twoPointProba, neg_add_cancel, neg_add_cancel]
  calc
    (4⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (-a₁ + a₂) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (-a₂ + a₁) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac 0
      = ((4⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (4⁻¹ : ℝ≥0∞) • Measure.dirac 0) +
          ((4⁻¹ : ℝ≥0∞) • Measure.dirac (-a₁ + a₂) +
            (4⁻¹ : ℝ≥0∞) • Measure.dirac (-a₂ + a₁)) := by ac_rfl
    _ = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
          (4⁻¹ : ℝ≥0∞) • Measure.dirac (-a₁ + a₂) +
          (4⁻¹ : ℝ≥0∞) • Measure.dirac (-a₂ + a₁) := by
        rw [← add_smul, inv_four_add_inv_four_ennreal, add_assoc]

/-- Explicit expansion of `(twoPointProba a₁ a₂).mconv (twoPointProba a₁⁻¹ a₂⁻¹)` in a group,
exhibiting mass `1 / 2` at `1` and `1 / 4` each at `a₁ * a₂⁻¹` and `a₂ * a₁⁻¹`. -/
theorem twoPointProba_mconv_twoPointProba_inv {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] (a₁ a₂ : G) :
    ((twoPointProba a₁ a₂).mconv (twoPointProba a₁⁻¹ a₂⁻¹) : Measure G) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ * a₂⁻¹) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ * a₁⁻¹) := by
  rw [twoPointProba_mconv_twoPointProba, mul_inv_cancel, mul_inv_cancel]
  calc
    (4⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ * a₂⁻¹) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ * a₁⁻¹) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac 1
      = ((4⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (4⁻¹ : ℝ≥0∞) • Measure.dirac 1) +
          ((4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ * a₂⁻¹) +
            (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ * a₁⁻¹)) := by ac_rfl
    _ = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
          (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ * a₂⁻¹) +
          (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ * a₁⁻¹) := by
        rw [← add_smul, inv_four_add_inv_four_ennreal, add_assoc]

/-- Explicit expansion of `(twoPointProba a₁ a₂).addConv (twoPointProba (-a₁) (-a₂))` in an
additive group, exhibiting mass `1 / 2` at `0` and `1 / 4` each at `a₁ - a₂` and `a₂ - a₁`. -/
theorem twoPointProba_addConv_twoPointProba_neg {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (a₁ a₂ : G) :
    ((twoPointProba a₁ a₂).addConv (twoPointProba (-a₁) (-a₂)) : Measure G) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ + -a₂) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ + -a₁) := by
  rw [twoPointProba_addConv_twoPointProba, add_neg_cancel, add_neg_cancel]
  calc
    (4⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ + -a₂) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ + -a₁) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac 0
      = ((4⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (4⁻¹ : ℝ≥0∞) • Measure.dirac 0) +
          ((4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ + -a₂) +
            (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ + -a₁)) := by ac_rfl
    _ = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
          (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₁ + -a₂) +
          (4⁻¹ : ℝ≥0∞) • Measure.dirac (a₂ + -a₁) := by
        rw [← add_smul, inv_four_add_inv_four_ennreal, add_assoc]

end TwoPoint

section ExtremePoints

/-- Any probability measure bounded above (up to a nonzero extended-real scalar) by
`Measure.dirac a` must equal `diracProba a`. -/
theorem eq_diracProba_of_smul_le_dirac {α : Type*} [MeasurableSpace α] {c : ℝ≥0∞} (hc : c ≠ 0)
    {μ : ProbabilityMeasure α} {a : α} (h : c • (μ : Measure α) ≤ Measure.dirac a) :
    μ = diracProba a := by
  have hnull : ∀ s : Set α, MeasurableSet s → a ∉ s → (μ : Measure α) s = 0 := by
    intro s hs has
    have hle := h s
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' a hs,
      Set.indicator_of_notMem has, le_zero_iff, mul_eq_zero] at hle
    exact hle.resolve_left hc
  ext s hs
  change (μ : Measure α) s = Measure.dirac a s
  by_cases has : a ∈ s
  · rw [Measure.dirac_apply_of_mem has]
    exact (prob_compl_eq_zero_iff hs).mp (hnull sᶜ hs.compl (fun h' ↦ h' has))
  · rw [Measure.dirac_apply' a hs, Set.indicator_of_notMem has]
    exact hnull s hs has

/-- Extreme-point property of Dirac probability measures: if `diracProba a` decomposes as a
nontrivial nonnegative linear combination `c₁ • μ₁ + c₂ • μ₂` with `c₁ ≠ 0` and `c₂ ≠ 0`, then both
`μ₁` and `μ₂` equal `diracProba a`. -/
theorem eq_diracProba_of_dirac_eq_smul_add_smul {α : Type*} [MeasurableSpace α]
    {c₁ c₂ : ℝ≥0∞} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {μ₁ μ₂ : ProbabilityMeasure α} {a : α}
    (h : (diracProba a : Measure α) = c₁ • (μ₁ : Measure α) + c₂ • (μ₂ : Measure α)) :
    μ₁ = diracProba a ∧ μ₂ = diracProba a := by
  have hdir : Measure.dirac a = c₁ • (μ₁ : Measure α) + c₂ • (μ₂ : Measure α) := h
  refine ⟨eq_diracProba_of_smul_le_dirac hc₁ ?_, eq_diracProba_of_smul_le_dirac hc₂ ?_⟩
  · intro s
    rw [hdir]
    exact le_self_add
  · intro s
    rw [hdir]
    exact le_add_self

/-- Convex extreme-point property of Dirac probability measures: if `diracProba a` equals
`t • μ₁ + (1 - t) • μ₂` with `0 < t < 1`, then `μ₁ = diracProba a` and `μ₂ = diracProba a`. -/
theorem eq_diracProba_of_dirac_eq_convex {α : Type*} [MeasurableSpace α]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {μ₁ μ₂ : ProbabilityMeasure α} {a : α}
    (h : (diracProba a : Measure α) =
      ENNReal.ofReal t • (μ₁ : Measure α) + ENNReal.ofReal (1 - t) • (μ₂ : Measure α)) :
    μ₁ = diracProba a ∧ μ₂ = diracProba a :=
  eq_diracProba_of_dirac_eq_smul_add_smul
    (ENNReal.ofReal_pos.mpr ht0).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne' h

/-- When measurable sets separate points, `twoPointProba a₁ a₂ = diracProba b` holds if and only
if `a₁ = b` and `a₂ = b`. -/
theorem twoPointProba_eq_diracProba_iff {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.SeparatesPoints α] {a₁ a₂ b : α} :
    twoPointProba a₁ a₂ = diracProba b ↔ a₁ = b ∧ a₂ = b := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by subst h₁; subst h₂; simp⟩
  have hmeas :
      (diracProba b : Measure α) =
        (2⁻¹ : ℝ≥0∞) • (diracProba a₁ : Measure α) +
          (2⁻¹ : ℝ≥0∞) • (diracProba a₂ : Measure α) := by
    have hcoe := congrArg ProbabilityMeasure.toMeasure h.symm
    rw [toMeasure_twoPointProba] at hcoe
    exact hcoe
  have hdir := eq_diracProba_of_dirac_eq_smul_add_smul (by norm_num) (by norm_num) hmeas
  exact ⟨injective_diracProba hdir.1, injective_diracProba hdir.2⟩

/-- A non-degenerate symmetric two-point measure (`a₁ ≠ a₂`) is never a Dirac probability
measure. -/
theorem twoPointProba_ne_diracProba {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.SeparatesPoints α] {a₁ a₂ : α} (h : a₁ ≠ a₂) (b : α) :
    twoPointProba a₁ a₂ ≠ diracProba b := by
  intro hEq
  exact h ((twoPointProba_eq_diracProba_iff.mp hEq).1.trans
    (twoPointProba_eq_diracProba_iff.mp hEq).2.symm)

/-- Uniqueness of the unordered pair of points supporting `twoPointProba a₁ a₂` when singletons
are measurable. -/
theorem twoPointProba_eq_twoPointProba_iff {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {a₁ a₂ b₁ b₂ : α} :
    twoPointProba a₁ a₂ = twoPointProba b₁ b₂ ↔
      (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  constructor
  · intro h
    by_cases ha : a₁ = a₂
    · subst ha
      rw [twoPointProba_self] at h
      obtain ⟨hb₁, hb₂⟩ := twoPointProba_eq_diracProba_iff.mp h.symm
      exact Or.inl ⟨hb₁.symm, hb₂.symm⟩
    · have hpos : ∀ x₁ x₂ : α, twoPointProba x₁ x₂ {x₁} ≠ 0 := by
        intro x₁ x₂ hzero
        rw [null_iff_toMeasure_null, toMeasure_twoPointProba, add_apply, smul_apply,
          smul_eq_mul, Measure.dirac_apply_of_mem rfl, mul_one, add_eq_zero] at hzero
        exact ENNReal.inv_ne_zero.mpr (by norm_num) hzero.1
      have hmem : ∀ x : α, twoPointProba a₁ a₂ {x} ≠ 0 → x = b₁ ∨ x = b₂ := by
        intro x hx
        rw [h] at hx
        by_contra hnot
        push Not at hnot
        exact hx (twoPointProba_apply_of_notMem (Ne.symm hnot.1) (Ne.symm hnot.2))
      have hmem₁ : a₁ = b₁ ∨ a₁ = b₂ := hmem a₁ (hpos a₁ a₂)
      have hmem₂ : a₂ = b₁ ∨ a₂ = b₂ := by
        refine hmem a₂ ?_
        rw [twoPointProba_comm]
        exact hpos a₂ a₁
      rcases hmem₁ with rfl | rfl
      · rcases hmem₂ with h21 | rfl
        · exact absurd h21.symm ha
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases hmem₂ with rfl | h22
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd h22.symm ha
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact twoPointProba_comm a₁ a₂

end ExtremePoints

section NonInvertibility

/-- If the multiplicative convolution `μ.mconv ν` is a Dirac measure `diracProba z` in a measurable
group with measurable singletons, then both `μ` and `ν` must be Dirac measures at `g` and
`g⁻¹ * z` for some `g : G`. -/
@[to_additive eq_diracProba_of_addConv_eq_diracProba
/-- If the additive convolution `μ.addConv ν` is a Dirac measure `diracProba z` in an additive
measurable group with measurable singletons, then both `μ` and `ν` must be Dirac measures at `g`
and `-g + z` for some `g : G`. -/]
theorem eq_diracProba_of_mconv_eq_diracProba {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G] {μ ν : ProbabilityMeasure G} {z : G}
    (h : μ.mconv ν = diracProba z) :
    ∃ g : G, μ = diracProba g ∧ ν = diracProba (g⁻¹ * z) := by
  have hcompl : (μ.mconv ν : Measure G) {z}ᶜ = 0 := by
    rw [h]
    change Measure.dirac z {z}ᶜ = 0
    simp
  rw [mconv_apply' μ ν (measurableSet_singleton z).compl] at hcompl
  have hpre : ∀ x : G, ((x * ·) ⁻¹' {z}ᶜ) = {x⁻¹ * z}ᶜ := by
    intro x
    ext y
    simp [eq_inv_mul_iff_mul_eq]
  simp_rw [hpre] at hcompl
  have hmeas_fn : Measurable (fun x : G ↦ (ν : Measure G) {x⁻¹ * z}ᶜ) := by
    have hA : MeasurableSet ((fun p : G × G ↦ p.1 * p.2) ⁻¹' {z}ᶜ) :=
      (measurableSet_singleton z).compl.preimage measurable_mul
    have hfun :
        (fun x : G ↦ (ν : Measure G) {x⁻¹ * z}ᶜ) =
          fun x : G ↦ (ν : Measure G) (Prod.mk x ⁻¹' ((fun p : G × G ↦ p.1 * p.2) ⁻¹' {z}ᶜ)) := by
      ext x
      congr 1
      exact (hpre x).symm
    rw [hfun]
    exact measurable_measure_prodMk_left hA
  have hae : ∀ᵐ x ∂(μ : Measure G), (ν : Measure G) {x⁻¹ * z}ᶜ = 0 :=
    (lintegral_eq_zero_iff hmeas_fn).mp hcompl
  obtain ⟨g, hg⟩ := hae.exists
  have hν : ν = diracProba (g⁻¹ * z) := by
    refine eq_of_forall_toMeasure_apply_eq _ _ fun s hs ↦ ?_
    change (ν : Measure G) s = Measure.dirac (g⁻¹ * z) s
    by_cases hmem : g⁻¹ * z ∈ s
    · rw [Measure.dirac_apply_of_mem hmem]
      exact (prob_compl_eq_zero_iff hs).mp
        (measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hmem)) hg)
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hmem) hg
  have hae_eq : ∀ᵐ x ∂(μ : Measure G), x = g := by
    filter_upwards [hae] with x hx
    rw [hν] at hx
    change Measure.dirac (g⁻¹ * z) {x⁻¹ * z}ᶜ = 0 at hx
    rw [Measure.dirac_apply' _ (measurableSet_singleton (x⁻¹ * z)).compl] at hx
    by_contra hne
    have hnot : g⁻¹ * z ∈ ({x⁻¹ * z}ᶜ : Set G) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, mul_left_inj, inv_inj]
      exact Ne.symm hne
    rw [Set.indicator_of_mem hnot] at hx
    exact one_ne_zero hx
  have hμ_null : (μ : Measure G) {g}ᶜ = 0 := by
    rwa [ae_iff] at hae_eq
  have hμ : μ = diracProba g := by
    refine eq_of_forall_toMeasure_apply_eq _ _ fun s hs ↦ ?_
    change (μ : Measure G) s = Measure.dirac g s
    by_cases hmem : g ∈ s
    · rw [Measure.dirac_apply_of_mem hmem]
      exact (prob_compl_eq_zero_iff hs).mp
        (measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hmem))
          hμ_null)
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hmem) hμ_null
  exact ⟨g, hμ, hν⟩

/-- If `μ.mconv ν = diracProba 1` in a measurable group with measurable singletons, then
`μ = diracProba g` and `ν = diracProba g⁻¹` for some `g : G`. -/
@[to_additive eq_diracProba_of_addConv_eq_diracProba_zero
/-- If `μ.addConv ν = diracProba 0` in an additive measurable group with measurable singletons,
then `μ = diracProba g` and `ν = diracProba (-g)` for some `g : G`. -/]
theorem eq_diracProba_of_mconv_eq_diracProba_one {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G] {μ ν : ProbabilityMeasure G}
    (h : μ.mconv ν = diracProba 1) :
    ∃ g : G, μ = diracProba g ∧ ν = diracProba g⁻¹ := by
  simpa using eq_diracProba_of_mconv_eq_diracProba h

/-- Characterization of convolution invertibility: `μ.mconv ν = diracProba 1` iff `μ = diracProba g`
and `ν = diracProba g⁻¹` for some `g : G`. -/
@[to_additive addConv_eq_diracProba_zero_iff
/-- Characterization of additive convolution invertibility: `μ.addConv ν = diracProba 0` iff
`μ = diracProba g` and `ν = diracProba (-g)` for some `g : G`. -/]
theorem mconv_eq_diracProba_one_iff {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G] {μ ν : ProbabilityMeasure G} :
    μ.mconv ν = diracProba 1 ↔ ∃ g : G, μ = diracProba g ∧ ν = diracProba g⁻¹ :=
  ⟨eq_diracProba_of_mconv_eq_diracProba_one, fun ⟨g, hg1, hg2⟩ ↦ by
    rw [hg1, hg2, diracProba_mconv_diracProba, mul_inv_cancel]⟩

/-- A non-Dirac probability measure has no right convolution inverse in `ProbabilityMeasure G`
(without any compactness assumption). -/
@[to_additive not_exists_addConv_eq_diracProba_zero_of_ne_diracProba
/-- A non-Dirac probability measure has no right additive convolution inverse in
`ProbabilityMeasure G` (without any compactness assumption). -/]
theorem not_exists_mconv_eq_diracProba_one_of_ne_diracProba {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]
    {μ : ProbabilityMeasure G} (hμ : ∀ g : G, μ ≠ diracProba g) :
    ∀ ν : ProbabilityMeasure G, μ.mconv ν ≠ diracProba 1 := by
  intro ν hEq
  obtain ⟨g, hg, -⟩ := eq_diracProba_of_mconv_eq_diracProba_one hEq
  exact hμ g hg

/-- A non-Dirac probability measure has no left convolution inverse in `ProbabilityMeasure G`
(without any compactness assumption). -/
@[to_additive not_exists_left_addConv_eq_diracProba_zero_of_ne_diracProba
/-- A non-Dirac probability measure has no left additive convolution inverse in
`ProbabilityMeasure G` (without any compactness assumption). -/]
theorem not_exists_left_mconv_eq_diracProba_one_of_ne_diracProba {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]
    {μ : ProbabilityMeasure G} (hμ : ∀ g : G, μ ≠ diracProba g) :
    ∀ ν : ProbabilityMeasure G, ν.mconv μ ≠ diracProba 1 := by
  intro ν hEq
  obtain ⟨g, -, hg⟩ := eq_diracProba_of_mconv_eq_diracProba_one hEq
  exact hμ g⁻¹ hg

/-- A non-degenerate symmetric two-point measure (`a₁ ≠ a₂`) has neither a right nor a left
convolution inverse in `ProbabilityMeasure G`. -/
@[to_additive twoPointProba_addConv_not_invertible
/-- A non-degenerate symmetric two-point measure (`a₁ ≠ a₂`) has neither a right nor a left
additive convolution inverse in `ProbabilityMeasure G`. -/]
theorem twoPointProba_not_invertible {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G] {a₁ a₂ : G} (h : a₁ ≠ a₂)
    (ν : ProbabilityMeasure G) :
    (twoPointProba a₁ a₂).mconv ν ≠ diracProba 1 ∧
      ν.mconv (twoPointProba a₁ a₂) ≠ diracProba 1 :=
  ⟨not_exists_mconv_eq_diracProba_one_of_ne_diracProba (twoPointProba_ne_diracProba h) ν,
    not_exists_left_mconv_eq_diracProba_one_of_ne_diracProba (twoPointProba_ne_diracProba h) ν⟩

/-- Failure of the group-inversion candidate inverse on non-degenerate symmetric two-point laws:
`(twoPointProba a₁⁻¹ a₂⁻¹).mconv (twoPointProba a₁ a₂) ≠ diracProba 1` whenever `a₁ ≠ a₂`. -/
@[to_additive twoPointProba_neg_addConv_ne_zero
/-- Failure of the antipodal candidate inverse on non-degenerate symmetric two-point laws:
`(twoPointProba (-a₁) (-a₂)).addConv (twoPointProba a₁ a₂) ≠ diracProba 0` whenever `a₁ ≠ a₂`. -/]
theorem twoPointProba_inv_mconv_ne_one {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSingletonClass G] {a₁ a₂ : G} (h : a₁ ≠ a₂) :
    (twoPointProba a₁⁻¹ a₂⁻¹).mconv (twoPointProba a₁ a₂) ≠ diracProba 1 :=
  (twoPointProba_not_invertible h (twoPointProba a₁⁻¹ a₂⁻¹)).2

end NonInvertibility

end ProbabilityMeasure

end MeasureTheory
