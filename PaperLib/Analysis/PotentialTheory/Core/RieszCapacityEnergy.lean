module

public import PaperLib.MeasureTheory.Geometric.RieszEnergy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Riesz, Newtonian, and Logarithmic Energies, Capacities, Equilibrium Measures, and Frostman Theory

This module develops the core energy-and-capacity framework of classical potential theory on
pseudo-extended-metric, metric, and normed spaces under standard Lean axioms.

## Main Definitions

* `PotentialTheory.rieszMutualEnergy`: the Riesz `α`-mutual energy
  `I_α(μ, ν) = ∫⁻ x, ∫⁻ y, edist x y ^ (-α) ∂ν ∂μ` of two measures `μ, ν`.
* `PotentialTheory.rieszEnergy`: the Riesz `α`-energy `I_α(μ) = I_α(μ, μ)` (agreeing with
  `MeasureTheory.rieszEnergy`).
* `PotentialTheory.newtonianEnergy`: the Newtonian energy `I_{d - 2}(μ)` on
  `EuclideanSpace ℝ (Fin d)`.
* `PotentialTheory.logarithmicMutualEnergy`, `PotentialTheory.logarithmicEnergy`: the signed
  extended-real logarithmic mutual energy and self-energy defined via `ENNReal.log (edist x y)`,
  avoiding the `Real.log 0 = 0` junk value on the diagonal.
* `PotentialTheory.rieszCapacity`, `PotentialTheory.newtonianCapacity`,
  `PotentialTheory.logarithmicCapacity`: the Riesz `α`-capacity, Newtonian capacity, and
  logarithmic capacity of a subset `E`.

## Main Results

* Linearity, symmetry, monotonicity, isometry invariance, and scaling of Riesz, Newtonian, and
  logarithmic energies and capacities (`rieszCapacity_image_isometryEquiv`, `rieszCapacity_vadd`,
  `rieszCapacity_image_linearIsometryEquiv`, `rieszCapacity_smul`, `logarithmicCapacity_smul`).
* `PotentialTheory.rieszCapacity_iUnion_le`: countable subadditivity of Riesz `α`-capacity on
  measurable sequences of sets.
* `PotentialTheory.lowerSemicontinuous_rieszEnergy`: weak lower semicontinuity of Riesz energy
  on `ProbabilityMeasure X` for separable metric spaces `X`.
* `PotentialTheory.exists_equilibriumMeasure_of_isCompact`: existence of an energy-minimizing
  equilibrium probability measure supported on any compact subset `K` of positive capacity in a
  metric Borel space.
* `PotentialTheory.hausdorffMeasure_ne_zero_of_rieszCapacity_pos`,
  `PotentialTheory.ofReal_le_dimH_of_rieszCapacity_pos`,
  `PotentialTheory.rieszCapacity_pos_of_analyticSet_of_hausdorffMeasure_pos`,
  `PotentialTheory.dimH_eq_iSup_rieszCapacity_of_analyticSet`, and the combined headline theorem
  `PotentialTheory.rieszCapacity_frostman_subadditivity`.
* Non-vacuity witnesses on `[0, 1] ⊆ ℝ` (`rieszCapacity_Icc_pos_iff`,
  `rieszCapacity_Icc_half_pos`, `rieszCapacity_Icc_one`, `exists_equilibriumMeasure_Icc_half`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace PotentialTheory

/-! ### Riesz mutual energy and self-energy -/

section RieszEnergy

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- The Riesz `α`-mutual energy of two measures `μ` and `ν` on a pseudo-extended-metric space:
`I_α(μ, ν) = ∫⁻ x, ∫⁻ y, edist x y ^ (-α) ∂ν ∂μ`. -/
noncomputable def rieszMutualEnergy (α : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, edist x y ^ (-α) ∂ν ∂μ

/-- Definitional unfolding of `rieszMutualEnergy`. -/
theorem rieszMutualEnergy_def (α : ℝ) (μ ν : Measure X) :
    rieszMutualEnergy α μ ν = ∫⁻ x, ∫⁻ y, edist x y ^ (-α) ∂ν ∂μ := by rw [rieszMutualEnergy]

/-- The Riesz mutual energy vanishes when the left measure is zero. -/
@[simp]
theorem rieszMutualEnergy_zero_left (α : ℝ) (ν : Measure X) :
    rieszMutualEnergy α (0 : Measure X) ν = 0 := by simp [rieszMutualEnergy]

/-- The Riesz mutual energy vanishes when the right measure is zero. -/
@[simp]
theorem rieszMutualEnergy_zero_right (α : ℝ) (μ : Measure X) :
    rieszMutualEnergy α μ (0 : Measure X) = 0 := by simp [rieszMutualEnergy]

/-- At exponent `0`, the Riesz mutual energy equals the product of total masses. -/
theorem rieszMutualEnergy_zero_exp (μ ν : Measure X) :
    rieszMutualEnergy 0 μ ν = μ univ * ν univ := by simp [rieszMutualEnergy, mul_comm]

/-- Monotonicity of Riesz mutual energy in both measure arguments. -/
theorem rieszMutualEnergy_mono {α : ℝ} {μ₁ μ₂ ν₁ ν₂ : Measure X}
    (hμ : μ₁ ≤ μ₂) (hν : ν₁ ≤ ν₂) :
    rieszMutualEnergy α μ₁ ν₁ ≤ rieszMutualEnergy α μ₂ ν₂ := by
  rw [rieszMutualEnergy_def, rieszMutualEnergy_def]
  exact (lintegral_mono fun x ↦ lintegral_mono' hν le_rfl).trans (lintegral_mono' hμ le_rfl)

/-- Additivity of Riesz mutual energy in the left measure. -/
theorem rieszMutualEnergy_add_left (α : ℝ) (μ₁ μ₂ ν : Measure X) :
    rieszMutualEnergy α (μ₁ + μ₂) ν =
      rieszMutualEnergy α μ₁ ν + rieszMutualEnergy α μ₂ ν := by
  simp [rieszMutualEnergy, lintegral_add_measure]

private lemma measurable_rieszPotential_lintegral [OpensMeasurableSpace X]
    [SecondCountableTopology X] (α : ℝ) (ν : Measure X) [SFinite ν] :
    Measurable fun x : X ↦ ∫⁻ y, edist x y ^ (-α) ∂ν := by
  have heq : (fun x : X ↦ ∫⁻ y, edist x y ^ (-α) ∂ν) = MeasureTheory.rieszPotentialMeasure α ν :=
    funext fun x ↦ (MeasureTheory.rieszPotentialMeasure_def α ν x).symm
  rw [heq]; exact MeasureTheory.measurable_rieszPotentialMeasure α ν

/-- Additivity of Riesz mutual energy in the right measure. -/
theorem rieszMutualEnergy_add_right [OpensMeasurableSpace X] [SecondCountableTopology X]
    (α : ℝ) (μ ν₁ ν₂ : Measure X) [SFinite ν₁] :
    rieszMutualEnergy α μ (ν₁ + ν₂) =
      rieszMutualEnergy α μ ν₁ + rieszMutualEnergy α μ ν₂ := by
  simp only [rieszMutualEnergy, lintegral_add_measure]
  exact lintegral_add_left (measurable_rieszPotential_lintegral α ν₁) _

/-- Scalar homogeneity of Riesz mutual energy in the left measure. -/
theorem rieszMutualEnergy_smul_left (α : ℝ) (c : ℝ≥0∞) (μ ν : Measure X) :
    rieszMutualEnergy α (c • μ) ν = c * rieszMutualEnergy α μ ν := by
  simp [rieszMutualEnergy, lintegral_smul_measure]

/-- Scalar homogeneity of Riesz mutual energy in the right measure for finite scalars. -/
theorem rieszMutualEnergy_smul_right_of_ne_top (α : ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (μ ν : Measure X) :
    rieszMutualEnergy α μ (c • ν) = c * rieszMutualEnergy α μ ν := by
  simp only [rieszMutualEnergy, lintegral_smul_measure]; exact lintegral_const_mul' c _ hc

/-- Scalar homogeneity of Riesz mutual energy in the right measure. -/
theorem rieszMutualEnergy_smul_right [OpensMeasurableSpace X] [SecondCountableTopology X]
    (α : ℝ) (c : ℝ≥0∞) (μ ν : Measure X) [SFinite ν] :
    rieszMutualEnergy α μ (c • ν) = c * rieszMutualEnergy α μ ν := by
  simp only [rieszMutualEnergy, lintegral_smul_measure]
  exact lintegral_const_mul c (measurable_rieszPotential_lintegral α ν)

/-- Product-measure formula for the Riesz mutual energy when the right measure is `s`-finite. -/
theorem rieszMutualEnergy_eq_lintegral_prod [OpensMeasurableSpace X] [SecondCountableTopology X]
    (α : ℝ) (μ ν : Measure X) [SFinite ν] :
    rieszMutualEnergy α μ ν = ∫⁻ p : X × X, edist p.1 p.2 ^ (-α) ∂(μ.prod ν) := by
  have hker : Measurable fun p : X × X ↦ edist p.1 p.2 ^ (-α) :=
    ENNReal.continuous_rpow_const.measurable.comp measurable_edist
  rw [rieszMutualEnergy_def, lintegral_prod _ hker.aemeasurable]

/-- Symmetry of the Riesz mutual energy for `s`-finite measures. -/
theorem rieszMutualEnergy_comm [OpensMeasurableSpace X] [SecondCountableTopology X]
    (α : ℝ) (μ ν : Measure X) [SFinite μ] [SFinite ν] :
    rieszMutualEnergy α μ ν = rieszMutualEnergy α ν μ := by
  have hker : Measurable fun p : X × X ↦ edist p.1 p.2 ^ (-α) :=
    ENNReal.continuous_rpow_const.measurable.comp measurable_edist
  rw [rieszMutualEnergy_def, rieszMutualEnergy_def, lintegral_lintegral_swap hker.aemeasurable]
  simp_rw [edist_comm]

/-- The Riesz `α`-energy of a measure `μ` on a pseudo-extended-metric space. -/
noncomputable def rieszEnergy (α : ℝ) (μ : Measure X) : ℝ≥0∞ := rieszMutualEnergy α μ μ

/-- Definitional unfolding of `rieszEnergy`. -/
theorem rieszEnergy_def (α : ℝ) (μ : Measure X) :
    rieszEnergy α μ = rieszMutualEnergy α μ μ := by rw [rieszEnergy]

/-- `PotentialTheory.rieszEnergy` coincides identically with `MeasureTheory.rieszEnergy`. -/
theorem rieszEnergy_eq_measureTheory_rieszEnergy (α : ℝ) (μ : Measure X) :
    rieszEnergy α μ = MeasureTheory.rieszEnergy α μ := by
  rw [rieszEnergy_def, rieszMutualEnergy_def, MeasureTheory.rieszEnergy_eq_lintegral_lintegral]

/-- The Riesz energy of the zero measure is zero. -/
@[simp]
theorem rieszEnergy_zero (α : ℝ) : rieszEnergy α (0 : Measure X) = 0 := by simp [rieszEnergy]

/-- At exponent `0`, the Riesz energy is the square of total mass. -/
theorem rieszEnergy_zero_exp (μ : Measure X) : rieszEnergy 0 μ = μ univ ^ 2 := by
  rw [rieszEnergy_eq_measureTheory_rieszEnergy, MeasureTheory.rieszEnergy_zero_exp]

/-- Monotonicity of Riesz energy with respect to the measure order. -/
theorem rieszEnergy_mono {α : ℝ} {μ ν : Measure X} (h : μ ≤ ν) :
    rieszEnergy α μ ≤ rieszEnergy α ν := rieszMutualEnergy_mono h h

/-- Quadratic scaling of Riesz energy for finite nonnegative extended-real scalars. -/
theorem rieszEnergy_smul_of_ne_top (α : ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (μ : Measure X) :
    rieszEnergy α (c • μ) = c ^ 2 * rieszEnergy α μ := by
  simp_rw [rieszEnergy_eq_measureTheory_rieszEnergy]
  exact MeasureTheory.rieszEnergy_smul_of_ne_top α hc μ

/-- Quadratic scaling of Riesz energy for arbitrary scalars and `s`-finite measures. -/
theorem rieszEnergy_smul [OpensMeasurableSpace X] [SecondCountableTopology X]
    (α : ℝ) (c : ℝ≥0∞) (μ : Measure X) [SFinite μ] :
    rieszEnergy α (c • μ) = c ^ 2 * rieszEnergy α μ := by
  simp_rw [rieszEnergy_eq_measureTheory_rieszEnergy]; exact MeasureTheory.rieszEnergy_smul α c μ

/-- For positive exponent `α > 0`, every Dirac point mass has infinite Riesz `α`-energy. -/
theorem rieszEnergy_dirac_of_pos [OpensMeasurableSpace X] {α : ℝ} (hα : 0 < α) (x : X) :
    rieszEnergy α (Measure.dirac x) = ⊤ := by
  rw [rieszEnergy_eq_measureTheory_rieszEnergy]; exact MeasureTheory.rieszEnergy_dirac_of_pos hα x

/-- Quadratic expansion of the Riesz energy of a sum of two `s`-finite measures. -/
theorem rieszEnergy_add [OpensMeasurableSpace X] [SecondCountableTopology X]
    (α : ℝ) (μ ν : Measure X) [SFinite μ] [SFinite ν] :
    rieszEnergy α (μ + ν) =
      rieszEnergy α μ + 2 * rieszMutualEnergy α μ ν + rieszEnergy α ν := by
  rw [rieszEnergy_def, rieszMutualEnergy_add_left, rieszMutualEnergy_add_right,
    rieszMutualEnergy_add_right, rieszMutualEnergy_comm α ν μ, ← rieszEnergy_def,
    ← rieszEnergy_def, two_mul]
  ring

/-- Pushing forward an `s`-finite measure along a measurable isometry preserves Riesz energy. -/
theorem rieszEnergy_map_isometry {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    (α : ℝ) {f : X → Y} (hf_meas : Measurable f) (hf_iso : Isometry f)
    (μ : Measure X) [SFinite μ] :
    rieszEnergy α (μ.map f) = rieszEnergy α μ := by
  simp_rw [rieszEnergy_eq_measureTheory_rieszEnergy]
  exact MeasureTheory.rieszEnergy_map_isometry α hf_meas hf_iso μ

/-- Pushing forward any measure along a surjective isometry preserves Riesz energy. -/
theorem rieszEnergy_map_isometryEquiv {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (α : ℝ) (e : X ≃ᵢ Y) (μ : Measure X) :
    rieszEnergy α (μ.map e) = rieszEnergy α μ := by
  let g : X ≃ᵐ Y := e.toHomeomorph.toMeasurableEquiv
  have hg : (⇑g : X → Y) = ⇑e := rfl
  rw [rieszEnergy_def, rieszMutualEnergy_def, rieszEnergy_def, rieszMutualEnergy_def, ← hg,
    lintegral_map_equiv _ g]
  congr 1; ext x; rw [lintegral_map_equiv _ g]; simp_rw [hg, e.edist_eq]

private lemma mul_rpow_of_ne_zero_ne_top {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (b : ℝ≥0∞) (r : ℝ) : (a * b) ^ r = a ^ r * b ^ r := by
  by_cases hr : 0 ≤ r
  · exact ENNReal.mul_rpow_of_nonneg a b hr
  · have hneg : r < 0 := not_le.mp hr
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [mul_zero, ENNReal.zero_rpow_of_neg hneg, ENNReal.mul_top]
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hat).ne'
    · rcases eq_or_ne b ⊤ with rfl | hbt
      · rw [ENNReal.mul_top ha0, ENNReal.top_rpow_of_neg hneg, mul_zero]
      · exact ENNReal.mul_rpow_of_ne_zero ha0 hb0 r

private lemma rpow_ne_top_of_ne_zero_ne_top {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (r : ℝ) :
    a ^ r ≠ ⊤ := by
  by_cases hr : 0 ≤ r
  · exact ENNReal.rpow_ne_top_of_nonneg hr hat
  · have hpos : 0 < -r := neg_pos.mpr (not_le.mp hr)
    rw [show r = -(-r) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hat).ne'

private lemma edist_smul_eq_ofReal_abs_mul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (x y : E) :
    edist (c • x) (c • y) = ENNReal.ofReal |c| * edist x y := by
  rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs]

/-- Scaling homogeneity of Riesz `α`-energy under nonzero scalar dilation on a normed space. -/
theorem rieszEnergy_map_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) {c : ℝ} (hc : c ≠ 0) (μ : Measure E) :
    rieszEnergy α (μ.map (c • ·)) = ENNReal.ofReal |c| ^ (-α) * rieszEnergy α μ := by
  let g : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc).toMeasurableEquiv
  have hg : (⇑g : E → E) = (c • ·) := rfl
  have hc0 : ENNReal.ofReal |c| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hc
  have hct : ENNReal.ofReal |c| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hkt : ENNReal.ofReal |c| ^ (-α) ≠ ⊤ := rpow_ne_top_of_ne_zero_ne_top hc0 hct (-α)
  rw [rieszEnergy_def, rieszMutualEnergy_def, rieszEnergy_def, rieszMutualEnergy_def, ← hg,
    lintegral_map_equiv _ g]
  have hinner : ∀ x : E,
      ∫⁻ y, edist (g x) y ^ (-α) ∂(μ.map g) =
        ENNReal.ofReal |c| ^ (-α) * ∫⁻ y, edist x y ^ (-α) ∂μ := fun x ↦ by
    rw [lintegral_map_equiv _ g]
    simp_rw [hg, edist_smul_eq_ofReal_abs_mul,
      mul_rpow_of_ne_zero_ne_top hc0 hct, lintegral_const_mul' _ _ hkt]
  simp_rw [hinner, lintegral_const_mul' _ _ hkt]

end RieszEnergy

/-! ### Newtonian energy -/

section NewtonianEnergy

/-- The Newtonian energy on `ℝ^d`, defined as the Riesz `(d - 2)`-energy. -/
noncomputable def newtonianEnergy (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  rieszEnergy ((d : ℝ) - 2) μ

/-- Definitional unfolding of `newtonianEnergy`. -/
theorem newtonianEnergy_def (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    newtonianEnergy d μ = rieszEnergy ((d : ℝ) - 2) μ := by
  rw [newtonianEnergy]

/-- The Newtonian energy of the zero measure is zero. -/
@[simp]
theorem newtonianEnergy_zero (d : ℕ) :
    newtonianEnergy d (0 : Measure (EuclideanSpace ℝ (Fin d))) = 0 :=
  rieszEnergy_zero _

/-- Monotonicity of Newtonian energy in the measure argument. -/
theorem newtonianEnergy_mono {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))} (h : μ ≤ ν) :
    newtonianEnergy d μ ≤ newtonianEnergy d ν :=
  rieszEnergy_mono h

/-- Quadratic scaling of Newtonian energy under scalar multiplication of measures. -/
theorem newtonianEnergy_smul (d : ℕ) (c : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite μ] :
    newtonianEnergy d (c • μ) = c ^ 2 * newtonianEnergy d μ :=
  rieszEnergy_smul _ c μ

/-- Invariance of Newtonian energy under measurable isometries. -/
theorem newtonianEnergy_map_isometry (d : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable f) (hf_iso : Isometry f)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] :
    newtonianEnergy d (μ.map f) = newtonianEnergy d μ :=
  rieszEnergy_map_isometry _ hf_meas hf_iso μ

/-- Scaling homogeneity of Newtonian energy under nonzero spatial dilation. -/
theorem newtonianEnergy_map_smul (d : ℕ) {c : ℝ} (hc : c ≠ 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    newtonianEnergy d (μ.map (c • ·)) =
      ENNReal.ofReal |c| ^ (2 - (d : ℝ)) * newtonianEnergy d μ := by
  rw [newtonianEnergy_def, newtonianEnergy_def, rieszEnergy_map_smul _ hc μ]
  congr 2
  ring

end NewtonianEnergy

/-! ### Logarithmic mutual energy and self-energy -/

section LogarithmicEnergy

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- The logarithmic mutual energy of two measures `μ` and `ν`, defined via the extended logarithm
`ENNReal.log (edist x y)` so that the diagonal `edist x y = 0` contributes `+∞` rather than the
junk value `Real.log 0 = 0`. -/
noncomputable def logarithmicMutualEnergy (μ ν : Measure X) : EReal :=
  ((∫⁻ x, ∫⁻ y, (-ENNReal.log (edist x y)).toENNReal ∂ν ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x, ∫⁻ y, (ENNReal.log (edist x y)).toENNReal ∂ν ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `logarithmicMutualEnergy`. -/
theorem logarithmicMutualEnergy_def (μ ν : Measure X) :
    logarithmicMutualEnergy μ ν =
      ((∫⁻ x, ∫⁻ y, (-ENNReal.log (edist x y)).toENNReal ∂ν ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, ∫⁻ y, (ENNReal.log (edist x y)).toENNReal ∂ν ∂μ : ℝ≥0∞) : EReal) := by
  rw [logarithmicMutualEnergy]

/-- The logarithmic self-energy of a measure `μ`. -/
noncomputable def logarithmicEnergy (μ : Measure X) : EReal :=
  logarithmicMutualEnergy μ μ

/-- Definitional unfolding of `logarithmicEnergy`. -/
theorem logarithmicEnergy_def (μ : Measure X) :
    logarithmicEnergy μ = logarithmicMutualEnergy μ μ := by
  rw [logarithmicEnergy]

private lemma measurable_neg_log_edist_snd [OpensMeasurableSpace X] (z : X) :
    Measurable fun y : X ↦ (-ENNReal.log (edist z y)).toENNReal :=
  EReal.continuous_toENNReal.measurable.comp (measurable_neg.comp (ENNReal.measurable_log.comp
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable))

private lemma measurable_log_edist_snd [OpensMeasurableSpace X] (z : X) :
    Measurable fun y : X ↦ (ENNReal.log (edist z y)).toENNReal :=
  EReal.continuous_toENNReal.measurable.comp (ENNReal.measurable_log.comp
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable)

private lemma measurable_log_edist_prod [OpensMeasurableSpace X] [SecondCountableTopology X] :
    Measurable fun p : X × X ↦ (ENNReal.log (edist p.1 p.2)).toENNReal :=
  EReal.continuous_toENNReal.measurable.comp (ENNReal.measurable_log.comp measurable_edist)

private lemma measurable_neg_log_edist_prod [OpensMeasurableSpace X] [SecondCountableTopology X] :
    Measurable fun p : X × X ↦ (-ENNReal.log (edist p.1 p.2)).toENNReal :=
  EReal.continuous_toENNReal.measurable.comp (measurable_neg.comp
    (ENNReal.measurable_log.comp measurable_edist))

/-- Every Dirac point mass has logarithmic energy `+∞`. -/
theorem logarithmicEnergy_dirac [OpensMeasurableSpace X] (x : X) :
    logarithmicEnergy (Measure.dirac x) = ⊤ := by
  have h1 : ∀ z, ∫⁻ y, (-ENNReal.log (edist z y)).toENNReal ∂Measure.dirac x =
      (-ENNReal.log (edist z x)).toENNReal := fun z ↦
    lintegral_dirac' _ (measurable_neg_log_edist_snd z)
  have h2 : ∀ z, ∫⁻ y, (ENNReal.log (edist z y)).toENNReal ∂Measure.dirac x =
      (ENNReal.log (edist z x)).toENNReal := fun z ↦
    lintegral_dirac' _ (measurable_log_edist_snd z)
  have hm1 : Measurable fun z : X ↦ (-ENNReal.log (edist z x)).toENNReal := by
    simpa only [edist_comm] using measurable_neg_log_edist_snd x
  have hm2 : Measurable fun z : X ↦ (ENNReal.log (edist z x)).toENNReal := by
    simpa only [edist_comm] using measurable_log_edist_snd x
  rw [logarithmicEnergy_def, logarithmicMutualEnergy_def]
  simp_rw [h1, h2]
  rw [lintegral_dirac' _ hm1, lintegral_dirac' _ hm2]; simp

/-- Pushing forward an `s`-finite measure along a measurable isometry preserves logarithmic
energy. -/
theorem logarithmicEnergy_map_isometry {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {f : X → Y} (hf_meas : Measurable f) (hf_iso : Isometry f)
    (μ : Measure X) [SFinite μ] :
    logarithmicEnergy (μ.map f) = logarithmicEnergy μ := by
  have hpos : ∀ z : Y, ∫⁻ y, (-ENNReal.log (edist z y)).toENNReal ∂(μ.map f) =
      ∫⁻ y, (-ENNReal.log (edist z (f y))).toENNReal ∂μ := fun z ↦
    lintegral_map (measurable_neg_log_edist_snd z) hf_meas
  have hneg : ∀ z : Y, ∫⁻ y, (ENNReal.log (edist z y)).toENNReal ∂(μ.map f) =
      ∫⁻ y, (ENNReal.log (edist z (f y))).toENNReal ∂μ := fun z ↦
    lintegral_map (measurable_log_edist_snd z) hf_meas
  have hpair : Measurable fun p : Y × X ↦ (p.1, f p.2) :=
    measurable_fst.prodMk (hf_meas.comp measurable_snd)
  have hpos_m : Measurable fun z : Y ↦ ∫⁻ y, (-ENNReal.log (edist z y)).toENNReal ∂(μ.map f) := by
    rw [funext hpos]; exact (measurable_neg_log_edist_prod.comp hpair).lintegral_prod_right'
  have hneg_m : Measurable fun z : Y ↦ ∫⁻ y, (ENNReal.log (edist z y)).toENNReal ∂(μ.map f) := by
    rw [funext hneg]; exact (measurable_log_edist_prod.comp hpair).lintegral_prod_right'
  rw [logarithmicEnergy_def, logarithmicMutualEnergy_def, logarithmicEnergy_def,
    logarithmicMutualEnergy_def, lintegral_map hpos_m hf_meas, lintegral_map hneg_m hf_meas]
  simp_rw [hpos, hneg, hf_iso.edist_eq]

/-- Pushing forward any measure along a surjective isometry preserves logarithmic energy. -/
theorem logarithmicEnergy_map_isometryEquiv {Y : Type*} [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] (e : X ≃ᵢ Y) (μ : Measure X) :
    logarithmicEnergy (μ.map e) = logarithmicEnergy μ := by
  let g : X ≃ᵐ Y := e.toHomeomorph.toMeasurableEquiv
  have hg : (⇑g : X → Y) = ⇑e := rfl
  rw [logarithmicEnergy_def, logarithmicMutualEnergy_def, logarithmicEnergy_def,
    logarithmicMutualEnergy_def, ← hg, lintegral_map_equiv _ g, lintegral_map_equiv _ g]
  congr 2 <;> (congr 1; ext x; rw [lintegral_map_equiv _ g]; simp_rw [hg, e.edist_eq])

private lemma ofReal_eq_ofReal_max_zero (r : ℝ) :
    ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_eq_zero.mpr h, ENNReal.ofReal_zero]

private lemma toENNReal_sub_add_identity (u : EReal) (a : ℝ) :
    (u - (a : EReal)).toENNReal + (-u).toENNReal + ((a : EReal)).toENNReal =
      u.toENNReal + ((a : EReal) - u).toENNReal + ((-a : ℝ) : EReal).toENNReal := by
  induction u with
  | bot => simp [sub_eq_add_neg]
  | top => simp [sub_eq_add_neg]
  | coe t =>
    simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    rw [ofReal_eq_ofReal_max_zero (t - a), ofReal_eq_ofReal_max_zero (-t),
      ofReal_eq_ofReal_max_zero a, ofReal_eq_ofReal_max_zero t,
      ofReal_eq_ofReal_max_zero (a - t), ofReal_eq_ofReal_max_zero (-a),
      ← ENNReal.ofReal_add (le_max_right _ 0) (le_max_right _ 0),
      ← ENNReal.ofReal_add (add_nonneg (le_max_right _ 0) (le_max_right _ 0)) (le_max_right _ 0),
      ← ENNReal.ofReal_add (le_max_right _ 0) (le_max_right _ 0),
      ← ENNReal.ofReal_add (add_nonneg (le_max_right _ 0) (le_max_right _ 0)) (le_max_right _ 0)]
    congr 1; grind

private lemma lintegral_log_pos_lt_top_of_isBounded {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {B : Set E} (hB : Bornology.IsBounded B) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμB : μ Bᶜ = 0) :
    ∫⁻ x, ∫⁻ y, (ENNReal.log (edist x y)).toENNReal ∂μ ∂μ < ⊤ := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : E)
  set M : ℝ≥0∞ := ENNReal.ofReal (max 1 (2 * max R 0))
  have hlogM_ne_top : (ENNReal.log M).toENNReal ≠ ⊤ := by
    rw [ne_eq, EReal.toENNReal_eq_top_iff, ENNReal.log_eq_top_iff]; exact ENNReal.ofReal_ne_top
  rw [← lintegral_prod _ measurable_log_edist_prod.aemeasurable]
  have hprod_compl : (μ.prod μ) (B ×ˢ B)ᶜ = 0 := by
    have hsub : (B ×ˢ B)ᶜ ⊆ (Bᶜ ×ˢ univ) ∪ (univ ×ˢ Bᶜ) := fun p hp ↦ by
      simp only [mem_compl_iff, mem_prod, not_and_or] at hp
      exact hp.imp (fun h ↦ ⟨h, trivial⟩) (fun h ↦ ⟨trivial, h⟩)
    exact measure_mono_null hsub (measure_union_null (by rw [Measure.prod_prod, hμB, zero_mul])
      (by rw [Measure.prod_prod, hμB, mul_zero]))
  have hae : ∀ᵐ p ∂(μ.prod μ),
      (ENNReal.log (edist p.1 p.2)).toENNReal ≤ (ENNReal.log M).toENNReal := by
    filter_upwards [ae_iff.mpr hprod_compl] with p hp
    have hx : dist p.1 0 ≤ R := Metric.mem_closedBall.mp (hR hp.1)
    have hy : dist p.2 0 ≤ R := Metric.mem_closedBall.mp (hR hp.2)
    have hdist : dist p.1 p.2 ≤ 2 * max R 0 := by
      have htri := dist_triangle p.1 0 p.2; rw [dist_comm 0 p.2] at htri
      linarith [le_max_left R 0]
    exact EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdist.trans (le_max_right 1 _))))
  calc ∫⁻ p, (ENNReal.log (edist p.1 p.2)).toENNReal ∂(μ.prod μ)
      ≤ ∫⁻ _, (ENNReal.log M).toENNReal ∂(μ.prod μ) := lintegral_mono_ae hae
    _ = (ENNReal.log M).toENNReal := by simp
    _ < ⊤ := lt_top_iff_ne_top.mpr hlogM_ne_top

private lemma isBounded_smul_set {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {B : Set E} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (c • B) := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := |c| * max R 0)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
  have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  exact mul_le_mul_of_nonneg_left (hx'.trans (le_max_left R 0)) (abs_nonneg c)

private lemma map_smul_compl_eq_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : c ≠ 0) {S : Set E} {μ : Measure E}
    (hμS : μ Sᶜ = 0) : (μ.map (c • ·)) (c • S)ᶜ = 0 := by
  let g : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc).toMeasurableEquiv
  change (μ.map g) (c • S)ᶜ = 0
  rw [g.map_apply (c • S)ᶜ]
  have hpre : (⇑g : E → E) ⁻¹' (c • S)ᶜ = Sᶜ := by
    ext x; simp [g, smul_mem_smul_set_iff₀ hc]
  rw [hpre, hμS]

/-- Under nonzero spatial dilation `x ↦ c • x`, the logarithmic energy of a probability measure
supported on a bounded subset of a normed space shifts by `-Real.log |c|`. -/
theorem logarithmicEnergy_map_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {c : ℝ} (hc : c ≠ 0) {B : Set E} (hB : Bornology.IsBounded B)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμB : μ Bᶜ = 0) :
    logarithmicEnergy (μ.map (c • ·)) = logarithmicEnergy μ - (Real.log |c| : EReal) := by
  let g : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc).toMeasurableEquiv
  have hprob_map : IsProbabilityMeasure (μ.map (c • ·)) :=
    (Measure.isProbabilityMeasure_map_iff g.measurable.aemeasurable).mpr inferInstance
  set P₀ : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, (-ENNReal.log (edist x y)).toENNReal ∂μ ∂μ
  set N₀ : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, (ENNReal.log (edist x y)).toENNReal ∂μ ∂μ
  set P₁ : ℝ≥0∞ :=
    ∫⁻ x, ∫⁻ y, (-ENNReal.log (edist x y)).toENNReal ∂(μ.map (c • ·)) ∂(μ.map (c • ·))
  set N₁ : ℝ≥0∞ :=
    ∫⁻ x, ∫⁻ y, (ENNReal.log (edist x y)).toENNReal ∂(μ.map (c • ·)) ∂(μ.map (c • ·))
  have hN₀ : N₀ ≠ ⊤ := (lintegral_log_pos_lt_top_of_isBounded hB hμB).ne
  have hN₁ : N₁ ≠ ⊤ := (lintegral_log_pos_lt_top_of_isBounded (isBounded_smul_set c hB)
    (map_smul_compl_eq_zero hc hμB)).ne
  have hP₁_eq : P₁ = ∫⁻ x, ∫⁻ y, (-ENNReal.log (edist (c • x) (c • y))).toENNReal ∂μ ∂μ := by
    change ∫⁻ x, ∫⁻ y, (-ENNReal.log (edist x y)).toENNReal ∂(μ.map g) ∂(μ.map g) = _
    rw [lintegral_map_equiv _ g]; congr 1; ext x; rw [lintegral_map_equiv _ g]; rfl
  have hN₁_eq : N₁ = ∫⁻ x, ∫⁻ y, (ENNReal.log (edist (c • x) (c • y))).toENNReal ∂μ ∂μ := by
    change ∫⁻ x, ∫⁻ y, (ENNReal.log (edist x y)).toENNReal ∂(μ.map g) ∂(μ.map g) = _
    rw [lintegral_map_equiv _ g]; congr 1; ext x; rw [lintegral_map_equiv _ g]; rfl
  have hlog_c : ENNReal.log (ENNReal.ofReal |c|) = (Real.log |c| : EReal) := by
    rw [ENNReal.log_ofReal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (abs_pos.mpr hc))]
  have hlog_ed : ∀ x y : E,
      ENNReal.log (edist (c • x) (c • y)) =
        ENNReal.log (edist x y) - ((-Real.log |c| : ℝ) : EReal) := fun x y ↦ by
    rw [edist_smul_eq_ofReal_abs_mul, ENNReal.log_mul_add, hlog_c,
      sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm]
  have hneg_log_ed : ∀ x y : E,
      -ENNReal.log (edist (c • x) (c • y)) =
        ((-Real.log |c| : ℝ) : EReal) - ENNReal.log (edist x y) := fun x y ↦ by
    rw [hlog_ed x y]; generalize ENNReal.log (edist x y) = u
    induction u with
    | bot => simp [sub_eq_add_neg]
    | top => simp [sub_eq_add_neg]
    | coe t => simp only [← EReal.coe_sub, ← EReal.coe_neg]; congr 1; ring
  set Lpos : ℝ≥0∞ := ((Real.log |c| : EReal)).toENNReal
  set Lneg : ℝ≥0∞ := (((-Real.log |c| : ℝ) : EReal)).toENNReal
  have hLpos : Lpos ≠ ⊤ := by simp [Lpos]
  have hLneg : Lneg ≠ ⊤ := by simp [Lneg]
  have hpt : ∀ p : E × E,
      (ENNReal.log (edist (c • p.1) (c • p.2))).toENNReal +
          (-ENNReal.log (edist p.1 p.2)).toENNReal + Lneg =
        (ENNReal.log (edist p.1 p.2)).toENNReal +
          (-ENNReal.log (edist (c • p.1) (c • p.2))).toENNReal + Lpos := fun p ↦ by
    simpa only [← hlog_ed p.1 p.2, ← hneg_log_ed p.1 p.2, neg_neg] using
      toENNReal_sub_add_identity (ENNReal.log (edist p.1 p.2)) (-Real.log |c|)
  have hgpair : Measurable fun p : E × E ↦ (c • p.1, c • p.2) :=
    (g.measurable.comp measurable_fst).prodMk (g.measurable.comp measurable_snd)
  have hm_n1 : Measurable fun p : E × E ↦ (ENNReal.log (edist (c • p.1) (c • p.2))).toENNReal :=
    measurable_log_edist_prod.comp hgpair
  have hm_p1 : Measurable fun p : E × E ↦ (-ENNReal.log (edist (c • p.1) (c • p.2))).toENNReal :=
    measurable_neg_log_edist_prod.comp hgpair
  have hsum_eq : N₁ + P₀ + Lneg = N₀ + P₁ + Lpos := by
    have hlint := lintegral_congr (μ := μ.prod μ) hpt
    rw [lintegral_add_right _ measurable_const, lintegral_add_left hm_n1,
      lintegral_add_right _ measurable_const, lintegral_add_left measurable_log_edist_prod,
      lintegral_const, lintegral_const, measure_univ, mul_one, mul_one] at hlint
    have hP₀_p : P₀ = ∫⁻ p, (-ENNReal.log (edist p.1 p.2)).toENNReal ∂(μ.prod μ) :=
      (lintegral_prod _ measurable_neg_log_edist_prod.aemeasurable).symm
    have hN₀_p : N₀ = ∫⁻ p, (ENNReal.log (edist p.1 p.2)).toENNReal ∂(μ.prod μ) :=
      (lintegral_prod _ measurable_log_edist_prod.aemeasurable).symm
    rw [hN₁_eq, hP₁_eq, hP₀_p, hN₀_p, ← lintegral_prod _ hm_n1.aemeasurable,
      ← lintegral_prod _ hm_p1.aemeasurable]
    exact hlint
  rw [logarithmicEnergy_def, logarithmicMutualEnergy_def, logarithmicEnergy_def,
    logarithmicMutualEnergy_def]
  change (P₁ : EReal) - (N₁ : EReal) = ((P₀ : EReal) - (N₀ : EReal)) - (Real.log |c| : EReal)
  rcases eq_or_ne P₀ ⊤ with hP₀ | hP₀
  · have hP₁ : P₁ = ⊤ := by
      have htop : N₀ + P₁ + Lpos = ⊤ := by rw [← hsum_eq, hP₀]; simp
      by_contra hne
      exact htop.not_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨hN₀.lt_top, lt_top_iff_ne_top.mpr hne⟩, hLpos.lt_top⟩)
    have hneg : ∀ {x : ℝ≥0∞}, x ≠ ⊤ → -(x : EReal) ≠ ⊥ := fun hx h ↦
      hx (by simpa using congr_arg Neg.neg h)
    rw [hP₀, hP₁, show ((⊤ : ℝ≥0∞) : EReal) = ⊤ from rfl, sub_eq_add_neg, sub_eq_add_neg,
      sub_eq_add_neg, EReal.top_add_of_ne_bot (hneg hN₁), EReal.top_add_of_ne_bot (hneg hN₀),
      EReal.top_add_of_ne_bot (by rw [← EReal.coe_neg]; exact EReal.coe_ne_bot _)]
  · have hP₁ : P₁ ≠ ⊤ := fun htop ↦
      ((ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hN₁.lt_top, hP₀.lt_top⟩, hLneg.lt_top⟩).ne)
        (by rw [hsum_eq, htop]; simp)
    have hreal : N₁.toReal + P₀.toReal + Lneg.toReal = N₀.toReal + P₁.toReal + Lpos.toReal := by
      have h := congr_arg ENNReal.toReal hsum_eq
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hN₁, hP₀⟩) hLneg,
        ENNReal.toReal_add hN₁ hP₀, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hN₀, hP₁⟩) hLpos,
        ENNReal.toReal_add hN₀ hP₁] at h
    have hLdiff : Lpos.toReal - Lneg.toReal = Real.log |c| := by
      simp only [Lpos, Lneg, EReal.real_coe_toENNReal]
      rcases le_total 0 (Real.log |c|) with h | h
      · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (by linarith),
          ENNReal.toReal_zero, sub_zero]
      · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (by linarith), zero_sub, neg_neg]
    have hcast : ∀ x : ℝ≥0∞, x ≠ ⊤ → (x : EReal) = (x.toReal : EReal) := fun x hx ↦ by
      rw [← ENNReal.ofReal_toReal hx]; simp [ENNReal.toReal_nonneg]
    rw [hcast P₁ hP₁, hcast N₁ hN₁, hcast P₀ hP₀, hcast N₀ hN₀]
    simp only [← EReal.coe_sub]; congr 1; linarith

end LogarithmicEnergy

/-! ### Riesz, Newtonian, and logarithmic capacities -/

section Capacities

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- The Riesz `α`-capacity of a subset `E`, defined as the reciprocal of the infimum Riesz
`α`-energy over all probability measures concentrated on `E`. -/
noncomputable def rieszCapacity (α : ℝ) (E : Set X) : ℝ≥0∞ :=
  (⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0), rieszEnergy α μ)⁻¹

/-- Definitional unfolding of `rieszCapacity`. -/
theorem rieszCapacity_def (α : ℝ) (E : Set X) :
    rieszCapacity α E =
      (⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0), rieszEnergy α μ)⁻¹ := by
  rw [rieszCapacity]

/-- Equivalent supremum formulation of Riesz `α`-capacity. -/
theorem rieszCapacity_eq_iSup (α : ℝ) (E : Set X) :
    rieszCapacity α E =
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0), (rieszEnergy α μ)⁻¹ := by
  rw [rieszCapacity_def, ENNReal.inv_iInf]
  congr 1; ext μ; rw [ENNReal.inv_iInf]; congr 1; ext hprob; rw [ENNReal.inv_iInf]

/-- The Riesz `α`-capacity of the empty set is zero. -/
@[simp]
theorem rieszCapacity_empty (α : ℝ) : rieszCapacity α (∅ : Set X) = 0 := by
  rw [rieszCapacity_eq_iSup]
  refine iSup_eq_bot.mpr fun μ ↦ iSup_eq_bot.mpr fun hprob ↦ iSup_eq_bot.mpr fun hμ ↦ ?_
  exfalso; have h1 : μ univ = 1 := hprob.measure_univ; simp [h1] at hμ

/-- Every singleton has zero Riesz `α`-capacity for positive exponent `α > 0`. -/
theorem rieszCapacity_singleton_of_pos {α : ℝ} (hα : 0 < α) (x : X) :
    rieszCapacity α ({x} : Set X) = 0 := by
  rw [rieszCapacity_eq_iSup]
  refine iSup_eq_bot.mpr fun μ ↦ iSup_eq_bot.mpr fun hprob ↦ iSup_eq_bot.mpr fun hμ ↦ ?_
  have hae : ∀ᵐ y ∂μ, y = x := ae_iff.mpr hμ
  have hinner : ∀ᵐ z ∂μ, ∫⁻ y, edist z y ^ (-α) ∂μ = ⊤ := by
    filter_upwards [hae] with z hz
    have hcongr : ∫⁻ y, edist z y ^ (-α) ∂μ = ∫⁻ _y, (⊤ : ℝ≥0∞) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hz, hy, edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hα)]
    rw [hcongr, lintegral_const, hprob.measure_univ, mul_one]
  have hE : rieszEnergy α μ = ⊤ := by
    rw [rieszEnergy_def, rieszMutualEnergy_def, lintegral_congr_ae hinner,
      lintegral_const, hprob.measure_univ, mul_one]
  simp [hE]

/-- Monotonicity of Riesz `α`-capacity with respect to set inclusion. -/
theorem rieszCapacity_mono {α : ℝ} {E F : Set X} (hEF : E ⊆ F) :
    rieszCapacity α E ≤ rieszCapacity α F := by
  rw [rieszCapacity_eq_iSup, rieszCapacity_eq_iSup]
  refine iSup_le fun μ ↦ iSup_le fun hprob ↦ iSup_le fun hμE ↦ ?_
  exact le_iSup_of_le μ (le_iSup_of_le hprob
    (le_iSup_of_le (measure_mono_null (compl_subset_compl.mpr hEF) hμE) le_rfl))

/-- A set has positive Riesz `α`-capacity if and only if it supports a probability measure of
finite Riesz `α`-energy. -/
theorem rieszCapacity_pos_iff {α : ℝ} {E : Set X} :
    0 < rieszCapacity α E ↔
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ rieszEnergy α μ < ⊤ := by
  rw [rieszCapacity_eq_iSup]
  constructor
  · intro hpos
    by_contra h; push Not at h
    refine hpos.not_ge (iSup_le fun μ ↦ iSup_le fun hprob ↦ iSup_le fun hμE ↦ ?_)
    simp [top_le_iff.mp (h μ hprob hμE)]
  · rintro ⟨μ, hprob, hμE, hfin⟩
    exact (ENNReal.inv_pos.mpr hfin.ne).trans_le
      (le_iSup_of_le μ (le_iSup_of_le hprob (le_iSup_of_le hμE le_rfl)))

/-- A set has positive Riesz `α`-capacity if and only if it supports a nonzero finite measure of
finite Riesz `α`-energy. -/
theorem rieszCapacity_pos_iff_exists_finiteMeasure {α : ℝ} {E : Set X} :
    0 < rieszCapacity α E ↔
      ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ μ univ ≠ 0 ∧ rieszEnergy α μ < ⊤ := by
  rw [rieszCapacity_pos_iff]
  constructor
  · rintro ⟨μ, hprob, hμE, hfin⟩; exact ⟨μ, inferInstance, hμE, by simp, hfin⟩
  · rintro ⟨μ, hfinM, hμE, hμ0, hEfin⟩
    have hinv_top : (μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ0
    refine ⟨(μ univ)⁻¹ • μ, ⟨by simp [ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ univ)]⟩,
      by simp [hμE], ?_⟩
    rw [rieszEnergy_smul_of_ne_top α hinv_top μ]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hinv_top.lt_top) hEfin

/-- The Newtonian capacity of a subset `E ⊆ ℝ^d`, defined as its Riesz `(d - 2)`-capacity. -/
noncomputable def newtonianCapacity (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  rieszCapacity ((d : ℝ) - 2) E

/-- Definitional unfolding of `newtonianCapacity`. -/
theorem newtonianCapacity_def (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    newtonianCapacity d E = rieszCapacity ((d : ℝ) - 2) E := by
  rw [newtonianCapacity]

/-- The Newtonian capacity of the empty set is zero. -/
@[simp]
theorem newtonianCapacity_empty (d : ℕ) :
    newtonianCapacity d (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  rieszCapacity_empty _

/-- Monotonicity of Newtonian capacity with respect to set inclusion. -/
theorem newtonianCapacity_mono {d : ℕ} {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    newtonianCapacity d E ≤ newtonianCapacity d F :=
  rieszCapacity_mono hEF

/-- The logarithmic capacity of a subset `E`, defined as `exp (-inf I(μ))` over probability
measures concentrated on `E`. -/
noncomputable def logarithmicCapacity (E : Set X) : ℝ≥0∞ :=
  EReal.exp (-(⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0),
    logarithmicEnergy μ))

/-- Definitional unfolding of `logarithmicCapacity`. -/
theorem logarithmicCapacity_def (E : Set X) :
    logarithmicCapacity E =
      EReal.exp (-(⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Eᶜ = 0),
        logarithmicEnergy μ)) := by
  rw [logarithmicCapacity]

/-- The logarithmic capacity of the empty set is zero. -/
@[simp]
theorem logarithmicCapacity_empty : logarithmicCapacity (∅ : Set X) = 0 := by
  rw [logarithmicCapacity_def]
  have htop :
      (⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ (∅ : Set X)ᶜ = 0),
        logarithmicEnergy μ) = ⊤ := by
    refine le_antisymm le_top (le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun hμ ↦ ?_)
    exfalso; have h1 : μ univ = 1 := hprob.measure_univ; simp [h1] at hμ
  rw [htop]; simp

/-- Every singleton has zero logarithmic capacity. -/
@[simp]
theorem logarithmicCapacity_singleton (x : X) : logarithmicCapacity ({x} : Set X) = 0 := by
  rw [logarithmicCapacity_def]
  have htop :
      (⨅ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ ({x} : Set X)ᶜ = 0),
        logarithmicEnergy μ) = ⊤ := by
    refine le_antisymm le_top (le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun hμ ↦ ?_)
    have hae : ∀ᵐ y ∂μ, y = x := ae_iff.mpr hμ
    have hpos : ∫⁻ z, ∫⁻ y, (-ENNReal.log (edist z y)).toENNReal ∂μ ∂μ = ⊤ := by
      have hinner : ∀ᵐ z ∂μ, ∫⁻ y, (-ENNReal.log (edist z y)).toENNReal ∂μ = ⊤ := by
        filter_upwards [hae] with z hz
        have hcongr :
            ∫⁻ y, (-ENNReal.log (edist z y)).toENNReal ∂μ = ∫⁻ _y, (⊤ : ℝ≥0∞) ∂μ := by
          refine lintegral_congr_ae ?_; filter_upwards [hae] with y hy; simp [hz, hy]
        rw [hcongr, lintegral_const, hprob.measure_univ, mul_one]
      rw [lintegral_congr_ae hinner, lintegral_const, hprob.measure_univ, mul_one]
    have hneg : ∫⁻ z, ∫⁻ y, (ENNReal.log (edist z y)).toENNReal ∂μ ∂μ = 0 := by
      have hinner : ∀ᵐ z ∂μ, ∫⁻ y, (ENNReal.log (edist z y)).toENNReal ∂μ = 0 := by
        filter_upwards [hae] with z hz
        have hcongr :
            ∫⁻ y, (ENNReal.log (edist z y)).toENNReal ∂μ = ∫⁻ _y, (0 : ℝ≥0∞) ∂μ := by
          refine lintegral_congr_ae ?_; filter_upwards [hae] with y hy; simp [hz, hy]
        rw [hcongr, lintegral_zero]
      rw [lintegral_congr_ae hinner, lintegral_zero]
    rw [logarithmicEnergy_def, logarithmicMutualEnergy_def, hpos, hneg]; simp
  rw [htop]; simp

/-- Monotonicity of logarithmic capacity with respect to set inclusion. -/
theorem logarithmicCapacity_mono {E F : Set X} (hEF : E ⊆ F) :
    logarithmicCapacity E ≤ logarithmicCapacity F := by
  rw [logarithmicCapacity_def, logarithmicCapacity_def]
  refine EReal.exp_monotone (EReal.neg_le_neg_iff.mpr ?_)
  refine le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun hμE ↦ ?_
  exact iInf_le_of_le μ (iInf_le_of_le hprob
    (iInf_le_of_le (measure_mono_null (compl_subset_compl.mpr hEF) hμE) le_rfl))

end Capacities

/-! ### Isometry invariance and scaling of capacities -/

section InvarianceScaling

private lemma rieszCapacity_image_isometryEquiv_le {X Y : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (α : ℝ) (e : X ≃ᵢ Y) (E : Set X) :
    rieszCapacity α E ≤ rieszCapacity α (e '' E) := by
  let g : X ≃ᵐ Y := e.toHomeomorph.toMeasurableEquiv
  have hg : (⇑g : X → Y) = ⇑e := rfl
  rw [rieszCapacity_eq_iSup, rieszCapacity_eq_iSup]
  refine iSup_le fun μ ↦ iSup_le fun hprob ↦ iSup_le fun hμE ↦ ?_
  have hprob' : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff (hg ▸ g.measurable).aemeasurable).mpr hprob
  have hμ' : (μ.map e) (e '' E)ᶜ = 0 := by
    change (μ.map g) (e '' E)ᶜ = 0
    rw [g.map_apply (e '' E)ᶜ]
    have hpre : (⇑g : X → Y) ⁻¹' (e '' E)ᶜ = Eᶜ := by
      ext x; simp [hg, e.injective.mem_set_image]
    rw [hpre, hμE]
  rw [← rieszEnergy_map_isometryEquiv α e μ]
  exact le_iSup_of_le (μ.map e) (le_iSup_of_le hprob' (le_iSup_of_le hμ' le_rfl))

/-- Riesz `α`-capacity is invariant under surjective isometries. -/
theorem rieszCapacity_image_isometryEquiv {X Y : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (α : ℝ) (e : X ≃ᵢ Y) (E : Set X) :
    rieszCapacity α (e '' E) = rieszCapacity α E := by
  refine le_antisymm ?_ (rieszCapacity_image_isometryEquiv_le α e E)
  have h := rieszCapacity_image_isometryEquiv_le α e.symm (e '' E)
  rwa [Set.image_image, show (fun x ↦ e.symm (e x)) = id from funext e.symm_apply_apply,
    Set.image_id] at h

/-- Translation invariance of Riesz `α`-capacity under isometric additive actions. -/
theorem rieszCapacity_vadd {G X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [AddGroup G] [AddAction G X] [IsIsometricVAdd G X]
    (α : ℝ) (v : G) (E : Set X) :
    rieszCapacity α (v +ᵥ E) = rieszCapacity α E := by
  have heq : v +ᵥ E = (IsometryEquiv.constVAdd v) '' E := rfl
  rw [heq, rieszCapacity_image_isometryEquiv]

/-- Orthogonal invariance of Riesz `α`-capacity under linear isometry equivalences. -/
theorem rieszCapacity_image_linearIsometryEquiv {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (α : ℝ) (e : E ≃ₗᵢ[ℝ] F) (S : Set E) :
    rieszCapacity α (e '' S) = rieszCapacity α S :=
  rieszCapacity_image_isometryEquiv α e.toIsometryEquiv S

private lemma rieszCapacity_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (α : ℝ) {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    ENNReal.ofReal |c| ^ α * rieszCapacity α S ≤ rieszCapacity α (c • S) := by
  let g : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc).toMeasurableEquiv
  have hc0 : ENNReal.ofReal |c| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr hc
  rw [rieszCapacity_eq_iSup, rieszCapacity_eq_iSup, ENNReal.mul_iSup]
  refine iSup_le fun μ ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_le fun hprob ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_le fun hμS ↦ ?_
  have hprob' : IsProbabilityMeasure (μ.map (c • ·)) :=
    (Measure.isProbabilityMeasure_map_iff g.measurable.aemeasurable).mpr hprob
  have hinv_eq :
      (rieszEnergy α (μ.map (c • ·)))⁻¹ = ENNReal.ofReal |c| ^ α * (rieszEnergy α μ)⁻¹ := by
    have hpos := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) ENNReal.ofReal_ne_top (p := -α)
    rw [rieszEnergy_map_smul α hc μ,
      ENNReal.mul_inv (Or.inl hpos.ne')
        (Or.inl (rpow_ne_top_of_ne_zero_ne_top hc0 ENNReal.ofReal_ne_top (-α))),
      ENNReal.rpow_neg, inv_inv]
  rw [← hinv_eq]
  exact le_iSup_of_le (μ.map (c • ·))
    (le_iSup_of_le hprob' (le_iSup_of_le (map_smul_compl_eq_zero hc hμS) le_rfl))

/-- Scaling homogeneity of Riesz `α`-capacity under nonzero dilation on a normed space:
`Cap_α(c • S) = |c|^α * Cap_α(S)`. -/
theorem rieszCapacity_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (α : ℝ) {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    rieszCapacity α (c • S) = ENNReal.ofReal |c| ^ α * rieszCapacity α S := by
  refine le_antisymm ?_ (rieszCapacity_smul_le α hc S)
  have hc0 : ENNReal.ofReal |c| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr hc
  have hinv_le := rieszCapacity_smul_le α (inv_ne_zero hc) (c • S)
  rw [inv_smul_smul₀ hc] at hinv_le
  have hmul : ENNReal.ofReal |c| ^ α * ENNReal.ofReal |c⁻¹| ^ α = 1 := by
    rw [abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hc), ENNReal.inv_rpow,
      ENNReal.mul_inv_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) ENNReal.ofReal_ne_top).ne'
        (rpow_ne_top_of_ne_zero_ne_top hc0 ENNReal.ofReal_ne_top α)]
  calc rieszCapacity α (c • S)
      = ENNReal.ofReal |c| ^ α * (ENNReal.ofReal |c⁻¹| ^ α * rieszCapacity α (c • S)) := by
        rw [← mul_assoc, hmul, one_mul]
    _ ≤ ENNReal.ofReal |c| ^ α * rieszCapacity α S := mul_le_mul_right hinv_le _

/-- Scaling homogeneity of Newtonian capacity under nonzero dilation on `ℝ^d`. -/
theorem newtonianCapacity_smul (d : ℕ) {c : ℝ} (hc : c ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    newtonianCapacity d (c • S) =
      ENNReal.ofReal |c| ^ ((d : ℝ) - 2) * newtonianCapacity d S :=
  rieszCapacity_smul ((d : ℝ) - 2) hc S

private lemma ereal_add_coe_le_iff {x y : EReal} {a : ℝ} :
    x + (a : EReal) ≤ y ↔ x ≤ y - (a : EReal) := by
  induction x <;> induction y <;> simp [sub_eq_add_neg, ← EReal.coe_add, ← EReal.coe_neg]

private lemma logarithmicCapacity_smul_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {c : ℝ} (hc : c ≠ 0) {S : Set E} (hS : Bornology.IsBounded S) :
    ENNReal.ofReal |c| * logarithmicCapacity S ≤ logarithmicCapacity (c • S) := by
  let g : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc).toMeasurableEquiv
  have hexp_c : EReal.exp (Real.log |c| : EReal) = ENNReal.ofReal |c| := by
    rw [EReal.exp_coe, Real.exp_log (abs_pos.mpr hc)]
  rw [logarithmicCapacity_def, logarithmicCapacity_def, ← hexp_c, ← EReal.exp_add]
  refine EReal.exp_monotone ?_
  have hneg_add : ∀ x : EReal, (Real.log |c| : EReal) + (-x) = -(x - (Real.log |c| : EReal)) := by
    intro x; induction x with
    | bot => simp [sub_eq_add_neg]
    | top => simp [sub_eq_add_neg]
    | coe t => simp only [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring
  rw [hneg_add]
  refine EReal.neg_le_neg_iff.mpr (ereal_add_coe_le_iff.mp ?_)
  refine le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun hμS ↦ ereal_add_coe_le_iff.mpr ?_
  have hprob' : IsProbabilityMeasure (μ.map (c • ·)) :=
    (Measure.isProbabilityMeasure_map_iff g.measurable.aemeasurable).mpr hprob
  rw [← logarithmicEnergy_map_smul hc hS hμS]
  exact iInf_le_of_le (μ.map (c • ·))
    (iInf_le_of_le hprob' (iInf_le_of_le (map_smul_compl_eq_zero hc hμS) le_rfl))

/-- Scaling homogeneity of logarithmic capacity on bounded subsets of a separable normed space:
`Cap_log(c • S) = |c| * Cap_log(S)`. -/
theorem logarithmicCapacity_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {c : ℝ} (hc : c ≠ 0) {S : Set E} (hS : Bornology.IsBounded S) :
    logarithmicCapacity (c • S) = ENNReal.ofReal |c| * logarithmicCapacity S := by
  refine le_antisymm ?_ (logarithmicCapacity_smul_le hc hS)
  have hc0 : ENNReal.ofReal |c| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr hc
  have hinv_le := logarithmicCapacity_smul_le (inv_ne_zero hc) (isBounded_smul_set c hS)
  rw [inv_smul_smul₀ hc] at hinv_le
  have hmul : ENNReal.ofReal |c| * ENNReal.ofReal |c⁻¹| = 1 := by
    rw [abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hc),
      ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top]
  calc logarithmicCapacity (c • S)
      = ENNReal.ofReal |c| * (ENNReal.ofReal |c⁻¹| * logarithmicCapacity (c • S)) := by
        rw [← mul_assoc, hmul, one_mul]
    _ ≤ ENNReal.ofReal |c| * logarithmicCapacity S := mul_le_mul_right hinv_le _

end InvarianceScaling

/-! ### Countable subadditivity of Riesz capacity -/

section Subadditivity

private lemma ennreal_sq_tsum_le_tsum_div_mul_tsum {a b : ℕ → ℝ≥0∞}
    (ha : ∀ n, a n ≠ ⊤) (hb : ∀ n, b n ≠ ⊤) (hzero : ∀ n, b n = 0 → a n = 0) :
    (∑' n, a n) ^ 2 ≤ (∑' n, a n ^ 2 / b n) * ∑' n, b n := by
  have hfin : ∀ s : Finset ℕ,
      (∑ n ∈ s, a n) ^ 2 ≤ (∑ n ∈ s, a n ^ 2 / b n) * ∑ n ∈ s, b n := fun s ↦ by
    have hreal : (∑ n ∈ s, (a n).toReal) ^ 2 ≤
        (∑ n ∈ s, (a n).toReal ^ 2 / (b n).toReal) * ∑ n ∈ s, (b n).toReal := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun n ↦ (a n).toReal / Real.sqrt (b n).toReal) (fun n ↦ Real.sqrt (b n).toReal)
      have hlhs : ∑ n ∈ s, (a n).toReal / Real.sqrt (b n).toReal * Real.sqrt (b n).toReal =
          ∑ n ∈ s, (a n).toReal := Finset.sum_congr rfl fun n _ ↦ by
        by_cases hbn : b n = 0
        · simp [hzero n hbn, hbn]
        · exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (ENNReal.toReal_pos hbn (hb n)))
      have hrhs1 : ∑ n ∈ s, ((a n).toReal / Real.sqrt (b n).toReal) ^ 2 =
          ∑ n ∈ s, (a n).toReal ^ 2 / (b n).toReal := Finset.sum_congr rfl fun n _ ↦ by
        rw [div_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      have hrhs2 : ∑ n ∈ s, Real.sqrt (b n).toReal ^ 2 = ∑ n ∈ s, (b n).toReal :=
        Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
      rwa [hlhs, hrhs1, hrhs2] at hcs
    have hsum_of : ∀ {f : ℕ → ℝ≥0∞}, (∀ n, f n ≠ ⊤) →
        ∑ n ∈ s, f n = ENNReal.ofReal (∑ n ∈ s, (f n).toReal) := fun hf ↦ by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun n _ ↦ (ENNReal.ofReal_toReal (hf n)).symm
    have hsum_div :
        ∑ n ∈ s, a n ^ 2 / b n = ENNReal.ofReal (∑ n ∈ s, (a n).toReal ^ 2 / (b n).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hbn : b n = 0
      · simp [hzero n hbn, hbn]
      · rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hbn (hb n)),
          ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ha n), ENNReal.ofReal_toReal (hb n)]
    rw [hsum_of ha, hsum_of hb, hsum_div,
      ← ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦
        div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [tsum_eq_iSup_sum]
  have hsq_iSup : (⨆ s : Finset ℕ, ∑ n ∈ s, a n) ^ 2 = ⨆ s : Finset ℕ, (∑ n ∈ s, a n) ^ 2 := by
    refine le_antisymm ?_
      (iSup_le fun s ↦ pow_le_pow_left' (le_iSup (fun s : Finset ℕ ↦ ∑ n ∈ s, a n) s) 2)
    rw [sq, ENNReal.iSup_mul]
    refine iSup_le fun s ↦ ?_; rw [ENNReal.mul_iSup]
    refine iSup_le fun t ↦ (mul_le_mul'
      (Finset.sum_le_sum_of_subset (Finset.subset_union_left (s₂ := t)))
      (Finset.sum_le_sum_of_subset (Finset.subset_union_right (s₁ := s)))).trans ?_
    rw [← sq]; exact le_iSup (fun u : Finset ℕ ↦ (∑ n ∈ u, a n) ^ 2) (s ∪ t)
  rw [hsq_iSup]
  exact iSup_le fun s ↦ (hfin s).trans (mul_le_mul' (sum_le_tsum s) (sum_le_tsum s))

/-- Countable subadditivity of Riesz `α`-capacity on measurable sequences of sets:
`Cap_α(⋃ n, E n) ≤ ∑' n, Cap_α(E n)`. -/
theorem rieszCapacity_iUnion_le {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (α : ℝ) {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) :
    rieszCapacity α (⋃ n, E n) ≤ ∑' n, rieszCapacity α (E n) := by
  let D : ℕ → Set X := disjointed E
  have hD_meas : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hE
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed E
  set S : ℝ≥0∞ := ∑' n, rieszCapacity α (E n)
  rcases eq_or_ne S ⊤ with hS | hS
  · exact hS ▸ le_top
  rw [rieszCapacity_eq_iSup]
  refine iSup_le fun μ ↦ iSup_le fun hprob ↦ iSup_le fun hμU ↦ ?_
  rcases eq_or_ne (rieszEnergy α μ) ⊤ with hEtop | hEfin
  · simp [hEtop]
  set a : ℕ → ℝ≥0∞ := fun n ↦ μ (D n)
  set b : ℕ → ℝ≥0∞ := fun n ↦ rieszCapacity α (E n)
  have ha_ne_top : ∀ n, a n ≠ ⊤ := fun n ↦ measure_ne_top μ (D n)
  have hb_ne_top : ∀ n, b n ≠ ⊤ := fun n ↦ ((le_tsum b n).trans_lt (lt_top_iff_ne_top.mpr hS)).ne
  have hsum_a : ∑' n, a n = 1 := by
    rw [← measure_iUnion hD_disj hD_meas, iUnion_disjointed]
    have h1 := measure_add_measure_compl (μ := μ) (MeasurableSet.iUnion hE)
    rwa [hμU, add_zero, hprob.measure_univ] at h1
  have hterm : ∀ n, a n ^ 2 / b n ≤ rieszEnergy α (μ.restrict (D n)) := fun n ↦ by
    rcases eq_or_ne (a n) 0 with ha0 | ha0
    · simp [ha0]
    · have ha_inv_top : (a n)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
      let ν : Measure X := (a n)⁻¹ • μ.restrict (D n)
      have hν_prob : IsProbabilityMeasure ν :=
        ⟨by simp [ν, a, ENNReal.inv_mul_cancel ha0 (ha_ne_top n)]⟩
      have hν_compl : ν (E n)ᶜ = 0 := by
        simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply' (hD_meas n)]
        have hempty : (E n)ᶜ ∩ D n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          hx.1 (disjointed_subset E n hx.2)
        simp [hempty]
      have hcap_le : (rieszEnergy α ν)⁻¹ ≤ b n := by
        rw [show b n = rieszCapacity α (E n) from rfl, rieszCapacity_eq_iSup]
        exact le_iSup_of_le ν (le_iSup_of_le hν_prob (le_iSup_of_le hν_compl le_rfl))
      have hinv_le : (b n)⁻¹ ≤ (a n)⁻¹ ^ 2 * rieszEnergy α (μ.restrict (D n)) := by
        rw [← rieszEnergy_smul_of_ne_top α ha_inv_top (μ.restrict (D n))]
        exact ENNReal.inv_le_iff_inv_le.mp hcap_le
      rw [div_eq_mul_inv]
      refine (mul_le_mul_right hinv_le (a n ^ 2)).trans ?_
      rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel ha0 (ha_ne_top n), one_pow, one_mul]
  have hsum_energy : ∑' n, rieszEnergy α (μ.restrict (D n)) ≤ rieszEnergy α μ := by
    have hrest : μ.restrict (⋃ n, D n) = μ :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by rwa [iUnion_disjointed]))
    have hlhs : rieszEnergy α μ = ∑' n, ∫⁻ x in D n, (∫⁻ y, edist x y ^ (-α) ∂μ) ∂μ := by
      rw [← lintegral_iUnion hD_meas hD_disj, hrest, rieszEnergy_def, rieszMutualEnergy_def]
    rw [hlhs]; refine tsum_le_tsum fun n ↦ ?_
    rw [rieszEnergy_def, rieszMutualEnergy_def]
    exact lintegral_mono fun x ↦ lintegral_mono' Measure.restrict_le_self le_rfl
  have hzero : ∀ n, b n = 0 → a n = 0 := fun n hbn ↦ by
    by_contra ha0
    refine hEfin (top_le_iff.mp ?_)
    calc (⊤ : ℝ≥0∞) = a n ^ 2 / b n := by rw [hbn, ENNReal.div_zero (pow_ne_zero 2 ha0)]
      _ ≤ rieszEnergy α (μ.restrict (D n)) := hterm n
      _ ≤ ∑' k, rieszEnergy α (μ.restrict (D k)) :=
          le_tsum (fun k ↦ rieszEnergy α (μ.restrict (D k))) n
      _ ≤ rieszEnergy α μ := hsum_energy
  have hcs := ennreal_sq_tsum_le_tsum_div_mul_tsum ha_ne_top hb_ne_top hzero
  rw [hsum_a, one_pow] at hcs
  have h1_le : 1 ≤ rieszEnergy α μ * S :=
    hcs.trans ((mul_le_mul_left (tsum_le_tsum hterm) S).trans (mul_le_mul_left hsum_energy S))
  have hE0 : rieszEnergy α μ ≠ 0 := fun h0 ↦
    one_ne_zero (le_zero_iff.mp (by rwa [h0, zero_mul] at h1_le))
  have hmul_inv := mul_le_mul_right h1_le (rieszEnergy α μ)⁻¹
  rwa [mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hE0 hEfin, one_mul] at hmul_inv

end Subadditivity

/-! ### Weak lower semicontinuity and equilibrium measures -/

section EquilibriumMeasure

private lemma iSup_min_natCast_eq (a : ℝ≥0∞) : (⨆ n : ℕ, min a (n : ℝ≥0∞)) = a := by
  refine le_antisymm (iSup_le fun n ↦ min_le_left _ _) ?_
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp_rw [min_eq_right le_top]
    refine le_of_forall_lt fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt b.toReal
    refine lt_of_lt_of_le ?_ (le_iSup (fun n : ℕ ↦ (n : ℝ≥0∞)) n)
    rw [← ENNReal.ofReal_toReal hb.ne]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := b)])).mpr hn
      ).trans_eq (by simp)
  · obtain ⟨n, hn⟩ := exists_nat_gt a.toReal
    have hle : a ≤ (n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal ha]; exact (ENNReal.ofReal_le_ofReal hn.le).trans_eq (by simp)
    exact (le_min le_rfl hle).trans (le_iSup (fun k : ℕ ↦ min a (k : ℝ≥0∞)) n)

/-- Weak lower semicontinuity of Riesz `α`-energy on the space of probability measures over a
second-countable pseudometric space. -/
theorem lowerSemicontinuous_rieszEnergy {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] (α : ℝ) :
    LowerSemicontinuous fun μ : ProbabilityMeasure X ↦ rieszEnergy α (μ : Measure X) := by
  let g : ℕ → X × X → ℝ≥0∞ := fun n p ↦ min (edist p.1 p.2 ^ (-α)) (n : ℝ≥0∞)
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦
    (ENNReal.continuous_rpow_const.comp continuous_edist).min continuous_const
  have hg_ne_top : ∀ n p, g n p ≠ ⊤ := fun n p ↦
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  let φ : ℕ → BoundedContinuousFunction (X × X) ℝ≥0 := fun n ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun p ↦ (g n p).toNNReal,
        ENNReal.continuousOn_toNNReal.comp_continuous (hg_cont n) (hg_ne_top n)⟩
      (n : ℝ) fun p q ↦ by
        have hle : ∀ r : X × X, ((g n r).toNNReal : ℝ) ≤ n := fun r ↦ by
          exact_mod_cast (ENNReal.toNNReal_mono (ENNReal.natCast_ne_top n) (min_le_right _ _))
            |>.trans_eq (ENNReal.toNNReal_natCast n)
        dsimp only [ContinuousMap.coe_mk]
        rw [NNReal.dist_eq, abs_sub_le_iff]
        exact ⟨by linarith [hle p, NNReal.coe_nonneg (g n q).toNNReal],
          by linarith [hle q, NNReal.coe_nonneg (g n p).toNNReal]⟩
  have hφ_coe : ∀ n p, ((φ n p : ℝ≥0) : ℝ≥0∞) = g n p := fun n p ↦
    ENNReal.coe_toNNReal (hg_ne_top n p)
  have hEq :
      (fun μ : ProbabilityMeasure X ↦ rieszEnergy α (μ : Measure X)) =
        fun μ ↦ ⨆ n : ℕ, ∫⁻ p, ((φ n p : ℝ≥0) : ℝ≥0∞) ∂((μ.prod μ : ProbabilityMeasure (X × X)) :
          Measure (X × X)) := by
    ext μ
    rw [rieszEnergy_def, rieszMutualEnergy_eq_lintegral_prod, ← ProbabilityMeasure.toMeasure_prod]
    have hsup : (fun p : X × X ↦ edist p.1 p.2 ^ (-α)) =
        fun p ↦ ⨆ n : ℕ, ((φ n p : ℝ≥0) : ℝ≥0∞) := by
      ext p; simp_rw [hφ_coe]; exact (iSup_min_natCast_eq _).symm
    rw [hsup]
    exact lintegral_iSup
      (fun n ↦ (ENNReal.continuous_coe.comp (φ n).continuous).measurable)
      (fun m n hmn p ↦ by simp_rw [hφ_coe]; exact min_le_min le_rfl (Nat.cast_le.mpr hmn))
  rw [hEq]
  refine lowerSemicontinuous_iSup fun n ↦ Continuous.lowerSemicontinuous ?_
  exact (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (φ n)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))

/-- Existence of an energy-minimizing equilibrium probability measure supported on any compact
subset `K` of positive Riesz `α`-capacity in a metric Borel space. -/
theorem exists_equilibriumMeasure_of_isCompact {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {α : ℝ} {K : Set X} (hK : IsCompact K)
    (hcap : 0 < rieszCapacity α K) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      rieszEnergy α μ = (rieszCapacity α K)⁻¹ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hK_ne : K.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, rieszCapacity_empty] at hcap
    exact lt_irrefl 0 hcap
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have huniv_ne : (univ : Set (ProbabilityMeasure K)).Nonempty :=
    ⟨⟨Measure.dirac ⟨x₀, hx₀⟩, inferInstance⟩, trivial⟩
  obtain ⟨ν₀, -, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn huniv_ne isCompact_univ
    ((lowerSemicontinuous_rieszEnergy (X := K) α).lowerSemicontinuousOn univ)
  have hmap_energy : ∀ (ν : Measure K) [IsProbabilityMeasure ν],
      rieszEnergy α (ν.map Subtype.val) = rieszEnergy α ν := fun ν _ ↦ by
    have hinner : ∀ x : X,
        ∫⁻ y, edist x y ^ (-α) ∂(ν.map Subtype.val) = ∫⁻ y : K, edist x (y : X) ^ (-α) ∂ν :=
      fun x ↦ lintegral_map (ENNReal.continuous_rpow_const.measurable.comp
        (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable)
        continuous_subtype_val.measurable
    have houter_meas : Measurable fun x : X ↦ ∫⁻ y, edist x y ^ (-α) ∂(ν.map Subtype.val) := by
      rw [funext hinner]
      exact (ENNReal.continuous_rpow_const.comp (continuous_edist.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
        ).measurable.lintegral_prod_right'
    rw [rieszEnergy_def, rieszMutualEnergy_def, rieszEnergy_def, rieszMutualEnergy_def,
      lintegral_map houter_meas continuous_subtype_val.measurable]
    simp_rw [hinner]; rfl
  let μ₀ : Measure X := (ν₀ : Measure K).map Subtype.val
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mpr
      ν₀.prop
  have hμ₀K : μ₀ Kᶜ = 0 := by
    rw [Measure.map_apply continuous_subtype_val.measurable hK.isClosed.measurableSet.compl]
    have hpre : (Subtype.val : K → X) ⁻¹' Kᶜ = ∅ := by ext ⟨x, hx⟩; simp
    simp [hpre]
  refine ⟨μ₀, hprob₀, hμ₀K, ?_⟩
  rw [rieszCapacity_def, inv_inv]
  refine le_antisymm (le_iInf fun μ ↦ le_iInf fun hprob ↦ le_iInf fun hμK ↦ ?_)
    (iInf_le_of_le μ₀ (iInf_le_of_le hprob₀ (iInf_le_of_le hμ₀K le_rfl)))
  let ν : Measure K := μ.comap Subtype.val
  have hmap_eq : ν.map Subtype.val = μ := by
    rw [(MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet).map_comap μ, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμK)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mp
      (hmap_eq.symm ▸ hprob)
  calc rieszEnergy α μ₀
      = rieszEnergy α (ν₀ : Measure K) := hmap_energy (ν₀ : Measure K)
    _ ≤ rieszEnergy α ν := hmin (a := ⟨ν, hν_prob⟩) trivial
    _ = rieszEnergy α (ν.map Subtype.val) := (hmap_energy ν).symm
    _ = rieszEnergy α μ := by rw [hmap_eq]

end EquilibriumMeasure

/-! ### Frostman comparison theorems -/

section Frostman

/-- Positivity of Riesz `α`-capacity implies positive `α`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_ne_zero_of_rieszCapacity_pos {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {α : ℝ} (hα : 0 ≤ α) {E : Set X}
    (hcap : 0 < rieszCapacity α E) :
    μH[α] E ≠ 0 := by
  obtain ⟨μ, hprob, hμE, hfin⟩ := rieszCapacity_pos_iff.mp hcap
  exact MeasureTheory.hausdorffMeasure_ne_zero_of_rieszEnergy_lt_top hα (by simp) hμE
    (by rwa [← rieszEnergy_eq_measureTheory_rieszEnergy])

/-- Positivity of Riesz `α`-capacity gives the lower bound `α ≤ dimH E` on Hausdorff dimension. -/
theorem ofReal_le_dimH_of_rieszCapacity_pos {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {α : ℝ} (hα : 0 ≤ α) {E : Set X}
    (hcap : 0 < rieszCapacity α E) :
    ENNReal.ofReal α ≤ dimH E := by
  obtain ⟨μ, hprob, hμE, hfin⟩ := rieszCapacity_pos_iff.mp hcap
  exact MeasureTheory.ofReal_le_dimH_of_rieszEnergy_lt_top hα (by simp) hμE
    (by rwa [← rieszEnergy_eq_measureTheory_rieszEnergy])

/-- Frostman's lemma in capacity form: every analytic subset of `ℝ^n` with positive
`α`-dimensional Hausdorff measure has positive Riesz `s`-capacity for all `0 ≤ s < α`. -/
theorem rieszCapacity_pos_of_analyticSet_of_hausdorffMeasure_pos {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {s α : ℝ} (hs : 0 ≤ s) (hsα : s < α)
    (hE : AnalyticSet E) (hpos : 0 < μH[α] E) :
    0 < rieszCapacity s E := by
  obtain ⟨μ, hfinM, hμE, hμpos, hEfin⟩ :=
    MeasureTheory.exists_measure_rieszEnergy_lt_top_of_analyticSet_of_hausdorffMeasure_pos
      hs hsα hE hpos
  rw [rieszCapacity_pos_iff_exists_finiteMeasure]
  exact ⟨μ, hfinM, hμE, ne_of_gt (hμpos.trans_le (measure_mono (subset_univ E))),
    by rwa [rieszEnergy_eq_measureTheory_rieszEnergy]⟩

/-- Capacitary characterization of Hausdorff dimension for analytic sets in Euclidean space:
`dimH E = sup { s ≥ 0 : Cap_s(E) > 0 }`. -/
theorem dimH_eq_iSup_rieszCapacity_of_analyticSet {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : AnalyticSet E) :
    dimH E = ⨆ (s : ℝ≥0) (_ : 0 < rieszCapacity (s : ℝ) E), (s : ℝ≥0∞) := by
  rw [MeasureTheory.dimH_eq_iSup_rieszEnergy_of_analyticSet hE]
  congr 1; ext s
  have hiff :
      (∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
          IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ μ univ ≠ 0 ∧ MeasureTheory.rieszEnergy (s : ℝ) μ < ⊤) ↔
        0 < rieszCapacity (s : ℝ) E := by
    rw [rieszCapacity_pos_iff_exists_finiteMeasure]
    simp_rw [rieszEnergy_eq_measureTheory_rieszEnergy]
  simp only [hiff]

/-- Combined headline theorem: for any measurable sequence `E : ℕ → Set (EuclideanSpace ℝ (Fin n))`
and `s ≥ 0`, Riesz `s`-capacity is countably subadditive, positive capacity of `⋃ k, E k` implies
`μH[s] (⋃ k, E k) ≠ 0` and `ENNReal.ofReal s ≤ dimH (⋃ k, E k)`, and `dimH (⋃ k, E k)` equals
the supremum of exponents with positive Riesz capacity. -/
theorem rieszCapacity_frostman_subadditivity {n : ℕ}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hE : ∀ k, MeasurableSet (E k))
    {s : ℝ} (hs : 0 ≤ s) :
    rieszCapacity s (⋃ k, E k) ≤ ∑' k, rieszCapacity s (E k) ∧
      (0 < rieszCapacity s (⋃ k, E k) →
        μH[s] (⋃ k, E k) ≠ 0 ∧ ENNReal.ofReal s ≤ dimH (⋃ k, E k)) ∧
      dimH (⋃ k, E k) =
        ⨆ (t : ℝ≥0) (_ : 0 < rieszCapacity (t : ℝ) (⋃ k, E k)), (t : ℝ≥0∞) :=
  ⟨rieszCapacity_iUnion_le s hE,
    fun hcap ↦ ⟨hausdorffMeasure_ne_zero_of_rieszCapacity_pos hs hcap,
      ofReal_le_dimH_of_rieszCapacity_pos hs hcap⟩,
    dimH_eq_iSup_rieszCapacity_of_analyticSet (MeasurableSet.iUnion hE).analyticSet⟩

end Frostman

/-! ### Non-vacuity witnesses on `[0, 1] ⊆ ℝ` -/

section UnitIntervalWitness

private lemma lintegral_finset_sum_measurable {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) {f : ι → X → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- At critical exponent `α = 1`, the unit interval `[0, 1] ⊆ ℝ` has zero Riesz `1`-capacity. -/
theorem rieszCapacity_Icc_one : rieszCapacity 1 (Icc (0 : ℝ) 1) = 0 := by
  rw [rieszCapacity_eq_iSup]
  refine iSup_eq_bot.mpr fun μ ↦ iSup_eq_bot.mpr fun hprob ↦ iSup_eq_bot.mpr fun hμ ↦ ?_
  suffices htop : rieszEnergy 1 μ = ⊤ by simp [htop]
  let N : ℕ → ℕ := fun k ↦ 2 ^ (k + 1)
  let δ : ℕ → ℝ := fun k ↦ ((N k : ℝ))⁻¹
  have hN_pos : ∀ k, (0 : ℝ) < N k := fun k ↦ by positivity
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ inv_pos.mpr (hN_pos k)
  let J : ℕ → ℕ → Set ℝ := fun k j ↦
    if j + 1 = N k then Icc ((j : ℝ) * δ k) 1 else Ico ((j : ℝ) * δ k) (((j + 1 : ℕ) : ℝ) * δ k)
  have hJ_meas : ∀ k j, MeasurableSet (J k j) := fun k j ↦ by
    dsimp [J]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  have hJ_disj : ∀ k i j, i ∈ Finset.range (N k) → j ∈ Finset.range (N k) → i ≠ j →
      Disjoint (J k i) (J k j) := fun k i j hi hj hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hi_ne : i + 1 ≠ N k := by have := Finset.mem_range.mp hj; omega
    dsimp [J] at hxi hxj; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne] at hxi
    have hle : ((i + 1 : ℕ) : ℝ) * δ k ≤ (j : ℝ) * δ k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (hδ_pos k).le
    split_ifs at hxj <;> linarith [hxi.2, hxj.1]
  have hJ_ball : ∀ k j x, x ∈ J k j → J k j ⊆ Metric.closedEBall x (ENNReal.ofReal (δ k)) := by
    intro k j x hx y hy; rw [Metric.mem_closedEBall, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_; rw [Real.dist_eq, abs_sub_le_iff]; dsimp [J] at hx hy
    split_ifs at hx hy with hlast
    · have h1 : (1 : ℝ) = ((j : ℝ) + 1) * δ k := by
        rw [← (show (N k : ℝ) = (j : ℝ) + 1 by exact_mod_cast hlast.symm),
          mul_inv_cancel₀ (hN_pos k).ne']
      exact ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
    · push_cast at hx hy
      exact ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
  have hJ_cover : ∀ k, Icc (0 : ℝ) 1 ⊆ ⋃ j ∈ Finset.range (N k), J k j := by
    intro k x hx; rw [mem_iUnion₂]
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · have h1le : 1 ≤ N k := Nat.one_le_two_pow
      refine ⟨N k - 1, Finset.mem_range.mpr (Nat.sub_lt h1le zero_lt_one), ?_⟩
      dsimp [J]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_add_cancel h1le) h]
      refine ⟨?_, le_rfl⟩; rw [← mul_inv_cancel₀ (hN_pos k).ne']
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (N k) 1) (hδ_pos k).le
    · let j : ℕ := ⌊x * N k⌋₊
      have hj_lt : j < N k := by
        rw [Nat.floor_lt (mul_nonneg hx.1 (hN_pos k).le)]; nlinarith [hN_pos k]
      refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      have hlo : (j : ℝ) * δ k ≤ x :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hx.1 (hN_pos k).le))
          (hδ_pos k).le).trans_eq (mul_inv_cancel_right₀ (hN_pos k).ne' x)
      have hhi : x < ((j + 1 : ℕ) : ℝ) * δ k := by
        rw [← mul_inv_cancel_right₀ (hN_pos k).ne' x]; push_cast
        exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x * N k)) (hδ_pos k)
      dsimp [J]; split_ifs <;> [exact ⟨hlo, hx.2⟩; exact ⟨hlo, hhi⟩]
  let A : ℕ → Set ℝ := fun k ↦ Ioc (δ k) (2 * δ k)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun r hri hrj ↦ ?_
    have hpow : (2 : ℝ) * (N i : ℝ) ≤ (N j : ℝ) := by
      exact_mod_cast (show 2 * 2 ^ (i + 1) ≤ 2 ^ (j + 1) by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have hle : 2 * δ j ≤ δ i := by
      dsimp [δ]; rw [← div_eq_mul_inv, div_le_iff₀ (hN_pos j)]
      calc (2 : ℝ) = (N i : ℝ)⁻¹ * (2 * (N i : ℝ)) := by field_simp [(hN_pos i).ne']
        _ ≤ (N i : ℝ)⁻¹ * (N j : ℝ) := mul_le_mul_of_nonneg_left hpow (hδ_pos i).le
    linarith [hri.1, hrj.2]
  let g : ℕ → ℝ → ℝ≥0∞ := fun k x ↦
    (∑ j ∈ Finset.range (N k), (J k j).indicator (fun _ ↦ μ (J k j)) x) *
      ENNReal.ofReal ((N k : ℝ) / 4)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hJ_meas k j)).mul_const _
  have hg_le : ∀ x, ∑' k, g k x ≤ MeasureTheory.rieszPotentialMeasure 1 μ x := fun x ↦ by
    rw [MeasureTheory.rieszPotentialMeasure_eq_lintegral_closedEBall zero_lt_one μ x,
      ENNReal.ofReal_one, one_mul]
    refine le_trans ?_ (lintegral_mono_set
      (iUnion_subset fun k r hr ↦ (hδ_pos k).trans hr.1 : (⋃ k, A k) ⊆ Ioi 0))
    rw [lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hA_disj]
    refine tsum_le_tsum fun k ↦ ?_
    have hsum_le_ball :
        ∑ j ∈ Finset.range (N k), (J k j).indicator (fun _ ↦ μ (J k j)) x ≤
          μ (Metric.closedEBall x (ENNReal.ofReal (δ k))) := by
      by_cases hex : ∃ j ∈ Finset.range (N k), x ∈ J k j
      · obtain ⟨j₀, hj₀, hxj₀⟩ := hex
        rw [Finset.sum_eq_single j₀
          (fun j hj hne ↦ Set.indicator_of_notMem
            (fun hxj ↦ Set.disjoint_left.mp (hJ_disj k j j₀ hj hj₀ hne) hxj hxj₀) _)
          (fun h ↦ absurd hj₀ h), Set.indicator_of_mem hxj₀]
        exact measure_mono (hJ_ball k j₀ x hxj₀)
      · push Not at hex
        simp [Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _]
    have hvol : volume (A k) = ENNReal.ofReal (δ k) := by rw [Real.volume_Ioc]; congr 1; ring
    have hconst_le : ∀ r ∈ A k,
        μ (Metric.closedEBall x (ENNReal.ofReal (δ k))) * ENNReal.ofReal ((N k : ℝ) ^ 2 / 4) ≤
          μ (Metric.closedEBall x (ENNReal.ofReal r)) * ENNReal.ofReal (r ^ ((-1 : ℝ) - 1)) := by
      intro r hr
      refine mul_le_mul' (measure_mono (Metric.closedEBall_subset_closedEBall
        (ENNReal.ofReal_le_ofReal hr.1.le))) (ENNReal.ofReal_le_ofReal ?_)
      have hr_pos : 0 < r := (hδ_pos k).trans hr.1
      rw [show (-1 : ℝ) - 1 = (-2 : ℝ) by ring, Real.rpow_neg hr_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (N k : ℝ) ^ 2 / 4 = ((2 * δ k) ^ 2)⁻¹ := by
              dsimp [δ]; field_simp [(hN_pos k).ne']; norm_num
        _ ≤ (r ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hr_pos) (by nlinarith [hr.2, hr_pos])
    calc g k x
        ≤ μ (Metric.closedEBall x (ENNReal.ofReal (δ k))) * ENNReal.ofReal ((N k : ℝ) / 4) :=
            mul_le_mul_left hsum_le_ball _
      _ = (μ (Metric.closedEBall x (ENNReal.ofReal (δ k))) *
            ENNReal.ofReal ((N k : ℝ) ^ 2 / 4)) * volume (A k) := by
            rw [hvol, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; dsimp [δ]; field_simp [(hN_pos k).ne']
      _ = ∫⁻ _ in A k, μ (Metric.closedEBall x (ENNReal.ofReal (δ k))) *
            ENNReal.ofReal ((N k : ℝ) ^ 2 / 4) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ r in A k, μ (Metric.closedEBall x (ENNReal.ofReal r)) *
            ENNReal.ofReal (r ^ ((-1 : ℝ) - 1)) ∂volume :=
            setLIntegral_mono' measurableSet_Ioc hconst_le
  have hterm_ge : ∀ k, (1 / 4 : ℝ≥0∞) ≤ ∫⁻ x, g k x ∂μ := fun k ↦ by
    have hsum_ge_one : (1 : ℝ≥0∞) ≤ ∑ j ∈ Finset.range (N k), μ (J k j) := by
      have h1 : μ (Icc (0 : ℝ) 1) = 1 := by
        have h := measure_add_measure_compl (μ := μ) (s := Icc (0 : ℝ) 1) measurableSet_Icc
        rwa [hμ, add_zero, hprob.measure_univ] at h
      exact h1.symm.trans_le ((measure_mono (hJ_cover k)).trans (measure_biUnion_finset_le _ _))
    have hreal_ge : (1 : ℝ) ≤ ∑ j ∈ Finset.range (N k), (μ (J k j)).toReal := by
      have hsum_eq : (∑ j ∈ Finset.range (N k), μ (J k j)) =
          ENNReal.ofReal (∑ j ∈ Finset.range (N k), (μ (J k j)).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
        exact Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      rw [hsum_eq] at hsum_ge_one
      exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).mp
        (by simpa using hsum_ge_one)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N k))
      (fun j ↦ (μ (J k j)).toReal) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
    have hsq_real : (1 : ℝ) / 4 ≤
        (∑ j ∈ Finset.range (N k), (μ (J k j)).toReal ^ 2) * ((N k : ℝ) / 4) := by
      nlinarith [hreal_ge, hcs, hN_pos k]
    have hlint_g : ∫⁻ x, g k x ∂μ =
        (∑ j ∈ Finset.range (N k), μ (J k j) ^ 2) * ENNReal.ofReal ((N k : ℝ) / 4) := by
      rw [lintegral_mul_const _ (Finset.measurable_sum _ fun j _ ↦
        measurable_const.indicator (hJ_meas k j)),
        lintegral_finset_sum_measurable μ _ fun j _ ↦ measurable_const.indicator (hJ_meas k j)]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [lintegral_indicator (hJ_meas k j), setLIntegral_const, sq]
    have hsum_sq : (∑ j ∈ Finset.range (N k), μ (J k j) ^ 2) =
        ENNReal.ofReal (∑ j ∈ Finset.range (N k), (μ (J k j)).toReal ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have hquarter : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
    rw [hlint_g, hsum_sq, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hquarter]
    exact ENNReal.ofReal_le_ofReal hsq_real
  have hsum_top : (∑' _ : ℕ, (1 / 4 : ℝ≥0∞)) = ⊤ := by
    rw [ENNReal.tsum_const, ENat.card_eq_top_of_infinite]; exact ENNReal.top_mul (by norm_num)
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 / 4 : ℝ≥0∞) := hsum_top.symm
    _ ≤ ∑' k, ∫⁻ x, g k x ∂μ := tsum_le_tsum hterm_ge
    _ = ∫⁻ x, ∑' k, g k x ∂μ := (lintegral_tsum fun k ↦ (hg_meas k).aemeasurable).symm
    _ ≤ ∫⁻ x, MeasureTheory.rieszPotentialMeasure 1 μ x ∂μ := lintegral_mono hg_le
    _ = rieszEnergy 1 μ := by
        rw [rieszEnergy_eq_measureTheory_rieszEnergy, MeasureTheory.rieszEnergy_def]

/-- Non-vacuity characterization on `[0, 1] ⊆ ℝ`: for `α ≥ 0`, the unit interval has positive
Riesz `α`-capacity if and only if `α < 1`. -/
theorem rieszCapacity_Icc_pos_iff {α : ℝ} (hα : 0 ≤ α) :
    0 < rieszCapacity α (Icc (0 : ℝ) 1) ↔ α < 1 := by
  constructor
  · intro hcap
    by_contra hge; push Not at hge
    obtain ⟨μ, hprob, hμ, hfin⟩ := rieszCapacity_pos_iff.mp hcap
    have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := ae_iff.mpr hμ
    have hle_energy : rieszEnergy 1 μ ≤ rieszEnergy α μ := by
      rw [rieszEnergy_def, rieszMutualEnergy_def, rieszEnergy_def, rieszMutualEnergy_def]
      refine lintegral_mono_ae ?_; filter_upwards [hae] with x hx
      refine lintegral_mono_ae ?_; filter_upwards [hae] with y hy
      have hed : edist x y ≤ 1 := by
        rw [edist_dist, Real.dist_eq]
        exact (ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith [hx.1, hx.2, hy.1, hy.2],
          by linarith [hx.1, hx.2, hy.1, hy.2]⟩)).trans_eq ENNReal.ofReal_one
      exact ENNReal.rpow_le_rpow_of_exponent_ge hed (by linarith)
    have hpos1 : 0 < rieszCapacity 1 (Icc (0 : ℝ) 1) :=
      rieszCapacity_pos_iff.mpr ⟨μ, hprob, hμ, hle_energy.trans_lt hfin⟩
    rw [rieszCapacity_Icc_one] at hpos1; exact lt_irrefl 0 hpos1
  · intro hα1
    rw [rieszCapacity_pos_iff]
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    refine ⟨μ, ⟨by simp [μ, Real.volume_Icc]⟩,
      by simp [μ, Measure.restrict_apply' measurableSet_Icc], ?_⟩
    rw [rieszEnergy_eq_measureTheory_rieszEnergy]
    exact MeasureTheory.rieszEnergy_volume_restrict_Icc_lt_top hα hα1

/-- Explicit non-vacuity witness: `[0, 1] ⊆ ℝ` has strictly positive Riesz `(1/2)`-capacity. -/
theorem rieszCapacity_Icc_half_pos : 0 < rieszCapacity (1 / 2 : ℝ) (Icc (0 : ℝ) 1) :=
  (rieszCapacity_Icc_pos_iff (by norm_num)).mpr (by norm_num)

/-- Explicit non-vacuity witness for equilibrium measure existence on `[0, 1] ⊆ ℝ` at `α = 1/2`. -/
theorem exists_equilibriumMeasure_Icc_half :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      rieszEnergy (1 / 2 : ℝ) μ = (rieszCapacity (1 / 2 : ℝ) (Icc (0 : ℝ) 1))⁻¹ ∧
      rieszEnergy (1 / 2 : ℝ) μ < ⊤ := by
  obtain ⟨μ, hprob, hμ, heq⟩ :=
    exists_equilibriumMeasure_of_isCompact isCompact_Icc rieszCapacity_Icc_half_pos
  exact ⟨μ, hprob, hμ, heq, by rw [heq]; exact ENNReal.inv_lt_top.mpr rieszCapacity_Icc_half_pos⟩

end UnitIntervalWitness

end PotentialTheory
