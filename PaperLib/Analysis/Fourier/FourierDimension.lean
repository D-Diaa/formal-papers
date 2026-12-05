module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Analysis.Fourier.SphereFourier.Basic
import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import PaperLib.Analysis.TwoEndsFurstenberg.FurstenbergSet
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fourier Decay Exponents, Plancherel–Riesz Energy, and Fourier Dimension

This module develops Fourier decay exponents of finite Borel measures, Riesz-energy dimension
bounds, and Fourier dimension on `EuclideanSpace ℝ (Fin d)`:

* **Fourier decay**: `MeasureTheory.HasFourierDecay`, `MeasureTheory.fourierDecayExp`,
  high-frequency (`1 ≤ ‖ξ‖`) and inhomogeneous (`1 + ‖ξ‖`) equivalences, symmetries, and Dirac
  obstruction (`fourierDecayExp_dirac = 0`).
* **Energy to dimension**: `MeasureTheory.min_le_dimH_of_hasFourierDecay` (proved via internal
  Plancherel–Riesz energy subordination for `0 < s < d`).
* **Fourier dimension**: `MeasureTheory.fourierDimEuclidean`, invariances, and
  `MeasureTheory.fourierDimEuclidean_le_dimH`.
* **Witnesses**: full-dimensional sets with nonempty interior via Schwartz bump measures; unit
  spheres `S^{d-1}` (`d ≥ 2`) as intermediate Salem sets; and non-Salem witnesses (hyperplanes
  and `MeasureTheory.cantorSetEuclidean` with `fourierDimEuclidean = 0 < log 2 / log 3 ≤ dimH`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace FourierTransform
  SchwartzMap ComplexConjugate

namespace MeasureTheory

/-! ### Section 1: Fourier Decay Exponents of Finite Borel Measures -/

section FourierDecay

variable {d : ℕ}

/-- A Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` has Fourier decay of order `β : ℝ` if
`0 ≤ β` and `∃ C, ∀ ξ ≠ 0, ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)`. -/
def HasFourierDecay (μ : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ) : Prop :=
  0 ≤ β ∧ ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
    ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)

/-- Definitional unfolding of `MeasureTheory.HasFourierDecay`. -/
lemma hasFourierDecay_def (μ : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ) :
    HasFourierDecay μ β = (0 ≤ β ∧ ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)) := rfl

/-- Logical characterization of `MeasureTheory.HasFourierDecay`. -/
@[simp, grind =]
lemma hasFourierDecay_iff {μ : Measure (EuclideanSpace ℝ (Fin d))} {β : ℝ} :
    HasFourierDecay μ β ↔ 0 ≤ β ∧ ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2) := Iff.rfl

/-- Any valid Fourier decay exponent is nonnegative. -/
lemma HasFourierDecay.nonneg {μ : Measure (EuclideanSpace ℝ (Fin d))} {β : ℝ}
    (h : HasFourierDecay μ β) : 0 ≤ β := h.1

/-- Every Borel measure has Fourier decay of order `0`. -/
theorem hasFourierDecay_zero (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    HasFourierDecay μ 0 :=
  ⟨le_rfl, μ.real Set.univ, fun ξ _ ↦ by simpa using norm_fourierMeasure_le μ ξ⟩

/-- Constructor for `HasFourierDecay` from a bound on the high-frequency region `1 ≤ ‖ξ‖`. -/
theorem hasFourierDecay_of_norm_ge_one {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {β : ℝ} (hβ : 0 ≤ β) {C : ℝ}
    (hC : ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ → ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2)) :
    HasFourierDecay μ β := by
  refine ⟨hβ, max C (μ.real Set.univ), fun ξ hξ ↦ ?_⟩
  by_cases h1 : 1 ≤ ‖ξ‖
  · exact (hC ξ h1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg ξ) _))
  · push Not at h1
    have hpow : 1 ≤ ‖ξ‖ ^ (-β / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hξ) h1.le (by linarith)
    calc ‖fourierMeasure μ ξ‖ ≤ μ.real Set.univ := norm_fourierMeasure_le μ ξ
      _ ≤ μ.real Set.univ * ‖ξ‖ ^ (-β / 2) :=
          le_mul_of_one_le_right MeasureTheory.measureReal_nonneg hpow
      _ ≤ max C (μ.real Set.univ) * ‖ξ‖ ^ (-β / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg ξ) _)

/-- Monotonicity of `HasFourierDecay`: if `0 ≤ β₁ ≤ β₂`, decay of order `β₂` implies decay of
order `β₁`. -/
theorem HasFourierDecay.mono {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (h : HasFourierDecay μ β₂) :
    HasFourierDecay μ β₁ := by
  rcases h with ⟨_, C, hC⟩
  refine hasFourierDecay_of_norm_ge_one hβ₁ (C := max C 0) fun ξ h1 ↦ ?_
  have hnorm : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one h1
  have hle := (hC ξ (norm_pos_iff.mp hnorm)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hnorm.le _))
  exact hle.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (le_max_right C 0))

/-- Characterization of `HasFourierDecay` in terms of high-frequency decay on `1 ≤ ‖ξ‖`. -/
theorem hasFourierDecay_iff_norm_ge_one {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {β : ℝ} :
    HasFourierDecay μ β ↔
      0 ≤ β ∧ ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
        ‖fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-β / 2) :=
  ⟨fun ⟨hβ, C, hC⟩ ↦ ⟨hβ, C, fun ξ h1 ↦ hC ξ (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1))⟩,
    fun ⟨hβ, _, hC⟩ ↦ hasFourierDecay_of_norm_ge_one hβ hC⟩

/-- Characterization of `HasFourierDecay` using the inhomogeneous weight `(1 + ‖ξ‖) ^ (-β / 2)`. -/
theorem hasFourierDecay_iff_one_add_norm {μ : Measure (EuclideanSpace ℝ (Fin d))} {β : ℝ} :
    HasFourierDecay μ β ↔
      0 ≤ β ∧ ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖fourierMeasure μ ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-β / 2) := by
  constructor
  · rintro ⟨hβ, C, hC⟩; let C' := max C 0
    refine ⟨hβ, max C' (μ.real Set.univ) * (2 : ℝ) ^ (β / 2), fun ξ ↦ ?_⟩
    have h1norm : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
    by_cases h1 : 1 ≤ ‖ξ‖
    · have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one h1
      have hpow_le : (1 + ‖ξ‖) ^ (β / 2) ≤ (2 * ‖ξ‖) ^ (β / 2) :=
        Real.rpow_le_rpow h1norm.le (by linarith) (by linarith)
      have hcmp : ‖ξ‖ ^ (-β / 2) ≤ (2 : ℝ) ^ (β / 2) * (1 + ‖ξ‖) ^ (-β / 2) := by
        rw [Real.mul_rpow zero_le_two (norm_nonneg ξ)] at hpow_le
        rw [show -β / 2 = -(β / 2) by ring, Real.rpow_neg hξ_pos.le, Real.rpow_neg h1norm.le,
          inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hξ_pos _) (Real.rpow_pos_of_pos h1norm _)]
        simpa [mul_comm] using hpow_le
      calc ‖fourierMeasure μ ξ‖ ≤ C' * ‖ξ‖ ^ (-β / 2) := (hC ξ (norm_pos_iff.mp hξ_pos)).trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (norm_nonneg ξ) _))
        _ ≤ C' * ((2 : ℝ) ^ (β / 2) * (1 + ‖ξ‖) ^ (-β / 2)) :=
            mul_le_mul_of_nonneg_left hcmp (le_max_right C 0)
        _ ≤ (max C' (μ.real Set.univ) * (2 : ℝ) ^ (β / 2)) * (1 + ‖ξ‖) ^ (-β / 2) := by
            rw [← mul_assoc]; gcongr; exact le_max_left _ _
    · push Not at h1
      have hpow : (2 : ℝ) ^ (-(β / 2)) ≤ (1 + ‖ξ‖) ^ (-(β / 2)) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_neg h1norm.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h1norm _)
          (Real.rpow_le_rpow h1norm.le (by linarith) (by linarith))
      have h1_le : 1 ≤ (2 : ℝ) ^ (β / 2) * (1 + ‖ξ‖) ^ (-β / 2) := by
        rw [show -β / 2 = -(β / 2) by ring]
        calc (1 : ℝ) = (2 : ℝ) ^ (β / 2) * (2 : ℝ) ^ (-(β / 2)) := by
              rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ (β / 2) * (1 + ‖ξ‖) ^ (-(β / 2)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      calc ‖fourierMeasure μ ξ‖ ≤ μ.real Set.univ := norm_fourierMeasure_le μ ξ
        _ ≤ μ.real Set.univ * ((2 : ℝ) ^ (β / 2) * (1 + ‖ξ‖) ^ (-β / 2)) :=
            le_mul_of_one_le_right MeasureTheory.measureReal_nonneg h1_le
        _ ≤ (max C' (μ.real Set.univ) * (2 : ℝ) ^ (β / 2)) * (1 + ‖ξ‖) ^ (-β / 2) := by
            rw [← mul_assoc]; gcongr; exact le_max_right _ _
  · rintro ⟨hβ, C, hC⟩; refine ⟨hβ, max C 0, fun ξ hξ ↦ ?_⟩
    have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hC_nn : 0 ≤ C := by simpa using (norm_nonneg (fourierMeasure μ 0)).trans (hC 0)
    have hpow : (1 + ‖ξ‖) ^ (-β / 2) ≤ ‖ξ‖ ^ (-β / 2) := by
      rw [show -β / 2 = -(β / 2) by ring, Real.rpow_neg (by linarith : 0 ≤ 1 + ‖ξ‖),
        Real.rpow_neg hnorm.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnorm _)
        (Real.rpow_le_rpow hnorm.le (by linarith) (by linarith))
    calc ‖fourierMeasure μ ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-β / 2) := hC ξ
      _ ≤ C * ‖ξ‖ ^ (-β / 2) := mul_le_mul_of_nonneg_left hpow hC_nn
      _ ≤ max C 0 * ‖ξ‖ ^ (-β / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg ξ) _)

/-- Scaling by a nonnegative constant preserves `HasFourierDecay`. -/
theorem HasFourierDecay.smul {μ : Measure (EuclideanSpace ℝ (Fin d))} {β : ℝ}
    (h : HasFourierDecay μ β) (c : ℝ≥0∞) : HasFourierDecay (c • μ) β := by
  rcases h with ⟨hβ, C, hC⟩; refine ⟨hβ, c.toReal * max C 0, fun ξ hξ ↦ ?_⟩
  rw [fourierMeasure_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hC ξ hξ).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg ξ) _))) ENNReal.toReal_nonneg

/-- Adding two finite measures preserves `HasFourierDecay`. -/
theorem HasFourierDecay.add {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {β : ℝ} (hμ : HasFourierDecay μ β) (hν : HasFourierDecay ν β) :
    HasFourierDecay (μ + ν) β := by
  rcases hμ with ⟨hβ, C₁, hC₁⟩; rcases hν with ⟨_, C₂, hC₂⟩
  refine ⟨hβ, C₁ + C₂, fun ξ hξ ↦ ?_⟩; rw [fourierMeasure_add]
  calc ‖fourierMeasure μ ξ + fourierMeasure ν ξ‖
      ≤ ‖fourierMeasure μ ξ‖ + ‖fourierMeasure ν ξ‖ := norm_add_le _ _
    _ ≤ C₁ * ‖ξ‖ ^ (-β / 2) + C₂ * ‖ξ‖ ^ (-β / 2) := add_le_add (hC₁ ξ hξ) (hC₂ ξ hξ)
    _ = (C₁ + C₂) * ‖ξ‖ ^ (-β / 2) := by ring

/-- Translation invariance of `HasFourierDecay`. -/
theorem hasFourierDecay_map_add_const_iff (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    HasFourierDecay (μ.map (· + a)) β ↔ HasFourierDecay μ β := by
  have hnorm (ξ : EuclideanSpace ℝ (Fin d)) :
      ‖fourierMeasure (μ.map (· + a)) ξ‖ = ‖fourierMeasure μ ξ‖ := by
    rw [fourierMeasure_map_add_const, norm_mul, norm_expChar, one_mul]
  simp only [hasFourierDecay_iff, hnorm]

private lemma fourierMeasure_map_linearIsometryEquiv (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) : fourierMeasure (μ.map L) ξ = fourierMeasure μ (L.symm ξ) := by
  rw [fourierMeasure_def, fourierMeasure_def,
    integral_map L.continuous.aemeasurable (measurable_expChar ξ).aestronglyMeasurable]
  congr 1 with x; rw [expChar_def, expChar_def]; congr 2
  exact congrArg Complex.ofReal
    (by rw [← L.apply_symm_apply ξ, L.inner_map_map, L.apply_symm_apply])

/-- Orthogonal/isometric invariance of `HasFourierDecay`. -/
theorem hasFourierDecay_map_linearIsometryEquiv_iff (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    HasFourierDecay (μ.map L) β ↔ HasFourierDecay μ β := by
  constructor <;> rintro ⟨hβ, C, hC⟩ <;> refine ⟨hβ, C, fun ξ hξ ↦ ?_⟩
  · have h := hC (L ξ) (fun h0 ↦ hξ (L.injective (by simpa using h0)))
    rwa [fourierMeasure_map_linearIsometryEquiv, L.symm_apply_apply, L.norm_map] at h
  · rw [fourierMeasure_map_linearIsometryEquiv, ← L.symm.norm_map]
    exact hC (L.symm ξ) (fun h0 ↦ hξ (L.symm.injective (by simpa using h0)))

/-- The Fourier decay exponent of a Borel measure `μ` on `EuclideanSpace ℝ (Fin d)`. -/
def fourierDecayExp (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (β : ℝ≥0) (_ : HasFourierDecay μ β), (β : ℝ≥0∞)

/-- Definitional unfolding of `MeasureTheory.fourierDecayExp`. -/
lemma fourierDecayExp_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    fourierDecayExp μ = ⨆ (β : ℝ≥0) (_ : HasFourierDecay μ β), (β : ℝ≥0∞) := rfl

/-- Any `HasFourierDecay μ β` gives `ENNReal.ofReal β ≤ fourierDecayExp μ`. -/
lemma le_fourierDecayExp_of_hasFourierDecay {μ : Measure (EuclideanSpace ℝ (Fin d))} {β : ℝ}
    (h : HasFourierDecay μ β) : ENNReal.ofReal β ≤ fourierDecayExp μ := by
  lift β to ℝ≥0 using h.nonneg; rw [ENNReal.ofReal_coe_nnreal, fourierDecayExp_def]
  exact le_iSup₂ (f := fun (γ : ℝ≥0) (_ : HasFourierDecay μ γ) ↦ (γ : ℝ≥0∞)) β h

/-- Any exponent strictly below `fourierDecayExp μ` satisfies `HasFourierDecay μ β`. -/
theorem hasFourierDecay_of_lt_fourierDecayExp {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ENNReal.ofReal β < fourierDecayExp μ) :
    HasFourierDecay μ β := by
  rw [fourierDecayExp_def] at hβ
  rcases lt_iSup_iff.mp hβ with ⟨γ, hγ⟩; rcases lt_iSup_iff.mp hγ with ⟨hdec, hlt⟩
  lift β to ℝ≥0 using hβ0; rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_lt_coe] at hlt
  exact hdec.mono β.coe_nonneg (NNReal.coe_le_coe.mpr hlt.le)

/-- Translation invariance of `MeasureTheory.fourierDecayExp`. -/
@[simp] theorem fourierDecayExp_map_add_const (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) : fourierDecayExp (μ.map (· + a)) = fourierDecayExp μ := by
  simp only [fourierDecayExp_def, hasFourierDecay_map_add_const_iff]

/-- Linear isometric invariance of `MeasureTheory.fourierDecayExp`. -/
@[simp] theorem fourierDecayExp_map_linearIsometryEquiv (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    fourierDecayExp (μ.map L) = fourierDecayExp μ := by
  simp only [fourierDecayExp_def, hasFourierDecay_map_linearIsometryEquiv_iff]

/-- Negative witness: in positive dimension `d ≥ 1`, a Dirac measure has no positive Fourier
decay exponent. -/
theorem not_hasFourierDecay_dirac [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {β : ℝ}
    (hβ : 0 < β) : ¬ HasFourierDecay (Measure.dirac x) β := by
  rintro ⟨_, C, hC⟩; let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 1)
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk.le
  let t : ℝ := (k : ℝ) ^ (2 / β); have ht_pos : 0 < t := Real.rpow_pos_of_pos hk_pos _
  have hnorm : ‖t • e₀‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀, mul_one]
  have hbd := hC (t • e₀) (smul_ne_zero ht_pos.ne' he₀_ne)
  rw [fourierMeasure_dirac, norm_expChar, hnorm, show t ^ (-β / 2) = (k : ℝ)⁻¹ by
    dsimp [t]; rw [← Real.rpow_mul hk_pos.le, show (2 / β) * (-β / 2) = -1 by field_simp [hβ.ne'],
      Real.rpow_neg_one]] at hbd
  have hle : (k : ℝ) ≤ C := by
    simpa [mul_assoc, inv_mul_cancel₀ hk_pos.ne'] using mul_le_mul_of_nonneg_right hbd hk_pos.le
  linarith [le_max_left C 1]

/-- In positive dimension `d ≥ 1`, every Dirac measure has Fourier decay exponent `0`. -/
@[simp] theorem fourierDecayExp_dirac [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    fourierDecayExp (Measure.dirac x) = 0 := by
  rw [fourierDecayExp_def, ENNReal.iSup_eq_zero]; intro β; rw [ENNReal.iSup_eq_zero]
  intro hβ; by_contra hne
  exact not_hasFourierDecay_dirac x
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (by simpa using hne))) hβ

end FourierDecay

/-! ### Section 2: Riesz `s`-Energy and the Plancherel–Riesz Identity -/

section RieszEnergy

private def rieszEnergy {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ

private lemma rieszEnergy_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) : rieszEnergy μ s = ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ := rfl

private lemma rieszEnergy_zero {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : rieszEnergy μ 0 = μ Set.univ * μ Set.univ := by
  simp [rieszEnergy_def, lintegral_const]

private def rieszFourierConst (d : ℕ) (s : ℝ) : ℝ :=
  Real.pi ^ (s - (d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2) / Real.Gamma (s / 2)

private lemma rieszFourierConst_def (d : ℕ) (s : ℝ) : rieszFourierConst d s =
    Real.pi ^ (s - (d : ℝ) / 2) * Real.Gamma (((d : ℝ) - s) / 2) / Real.Gamma (s / 2) := rfl

private lemma lintegral_Ioi_rpow_neg_eq_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(a + 1))) = ⊤ := by
  rw [eq_top_iff]; refine le_of_forall_lt_imp_le_of_dense fun M hM ↦ ?_
  lift M to ℝ≥0 using hM.ne; let m : ℝ := max (M : ℝ) 1
  let ε : ℝ := min 1 ((2 * m) ^ (-1 / a))
  have hm_pos : 0 < m := lt_max_of_lt_right zero_lt_one
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hpow_ge : 2 * m ≤ ε ^ (-a) := by
    have hinv := Real.rpow_le_rpow_of_nonpos hε_pos (min_le_right 1 ((2 * m) ^ (-1 / a)))
      (neg_nonpos.mpr ha.le)
    rw [← Real.rpow_mul (by positivity), show (-1 / a) * (-a) = 1 by field_simp [ha.ne'],
      Real.rpow_one] at hinv; exact hinv
  have hconst : ∫⁻ _ in Ioo (ε / 2) ε, ENNReal.ofReal (ε ^ (-(a + 1))) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(a + 1))) :=
    (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (lt_trans (by positivity) ht.1) ht.2.le (by linarith))).trans
      (lintegral_mono_set fun t ht ↦ lt_trans (by positivity) ht.1)
  have hval : ∫⁻ _ in Ioo (ε / 2) ε, ENNReal.ofReal (ε ^ (-(a + 1))) =
      ENNReal.ofReal (ε ^ (-(a + 1)) * (ε / 2)) := by
    rw [setLIntegral_const, Real.volume_Ioo, show ε - ε / 2 = ε / 2 by ring,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _)]
  have hcalc : (M : ℝ) ≤ ε ^ (-(a + 1)) * (ε / 2) := by
    rw [show ε ^ (-(a + 1)) * (ε / 2) = 2⁻¹ * ε ^ (-a) by
      calc ε ^ (-(a + 1)) * (ε / 2) = 2⁻¹ * (ε ^ (-(a + 1)) * ε ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 2⁻¹ * ε ^ (-a) := by rw [← Real.rpow_add hε_pos]; congr 2; ring]
    calc (M : ℝ) ≤ m := le_max_left _ _
      _ = 2⁻¹ * (2 * m) := by ring
      _ ≤ 2⁻¹ * ε ^ (-a) := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  exact ((ENNReal.ofReal_coe_nnreal (p := M)).symm ▸ ENNReal.ofReal_le_ofReal hcalc).trans
    (hval.symm.trans_le hconst)

private lemma edist_rpow_neg_eq_gaussian_lintegral {d : ℕ} {s : ℝ} (hs : 0 < s)
    (x y : EuclideanSpace ℝ (Fin d)) : edist x y ^ (-s) =
      ENNReal.ofReal (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-(s / 2 + 1)) * Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t)) := by
  have ha : 0 < s / 2 := by positivity
  have hc_pos : 0 < Real.pi ^ (s / 2) / Real.Gamma (s / 2) := by
    have := Real.Gamma_pos_of_pos ha; positivity
  by_cases hxy : x = y
  · subst hxy; simp only [edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs), sub_self,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, mul_one]
    rw [lintegral_Ioi_rpow_neg_eq_top ha, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc_pos)]
  · have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let r : ℝ := Real.pi * ‖x - y‖ ^ 2; have hr : 0 < r := by positivity
    simp_rw [show ∀ t : ℝ, t ^ (-(s / 2 + 1)) * Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) =
      t ^ (-(s / 2 + 1)) * Real.exp (-(r / t)) from fun t ↦ by simp [r, neg_div, neg_mul]]
    have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ t ^ (-(s / 2 + 1)) * Real.exp (-(r / t)) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr)
        hnn, TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr, ← ENNReal.ofReal_mul hc_pos.le]
    have hG : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hrpow : (1 / r) ^ (s / 2) = Real.pi ^ (-(s / 2)) * ‖x - y‖ ^ (-s) := by
      rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, Real.mul_rpow Real.pi_pos.le
        (sq_nonneg _), ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 2; norm_num; ring
    have hsimpl : Real.pi ^ (s / 2) / Real.Gamma (s / 2) *
        ((1 / r) ^ (s / 2) * Real.Gamma (s / 2)) = ‖x - y‖ ^ (-s) := by
      rw [hrpow]; calc Real.pi ^ (s / 2) / Real.Gamma (s / 2) *
            (Real.pi ^ (-(s / 2)) * ‖x - y‖ ^ (-s) * Real.Gamma (s / 2))
          = (Real.Gamma (s / 2) / Real.Gamma (s / 2)) *
              (Real.pi ^ (s / 2) * Real.pi ^ (-(s / 2))) * ‖x - y‖ ^ (-s) := by ring
        _ = ‖x - y‖ ^ (-s) := by rw [div_self hG, ← Real.rpow_add Real.pi_pos, add_neg_cancel,
            Real.rpow_zero, one_mul, one_mul]
    rw [hsimpl, edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hnorm]

private lemma lintegral_gaussian_pair_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t)) ∂μ ∂μ =
      ENNReal.ofReal (t ^ ((d : ℝ) / 2)) *
        ∫⁻ ξ, ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hb : 0 < ((Real.pi * t : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hint_gauss : Integrable (fun ξ : E ↦ Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ‖ξ‖ ^ 2)) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hb 0 0
  have hgauss_real_int : Integrable (fun ξ : E ↦ Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) :=
    hint_gauss.norm.congr (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [Complex.norm_exp, show -((Real.pi * t : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 =
        ((-Real.pi * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re])
  let F : (E × E) → E → ℂ := fun p ξ ↦
    expChar ξ p.1 * conj (expChar ξ p.2) * (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℂ)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) ((μ.prod μ).prod volume) := by
    refine Continuous.aestronglyMeasurable (Continuous.mul (Continuous.mul ?_ ?_) (by fun_prop))
    · change Continuous fun q : (E × E) × E ↦ expChar q.2 q.1.1; simp_rw [expChar_def]; fun_prop
    · change Continuous fun q : (E × E) × E ↦ conj (expChar q.2 q.1.2)
      simp_rw [expChar_def]; fun_prop
  have hF_int : Integrable (Function.uncurry F) ((μ.prod μ).prod volume) := by
    have : IsFiniteMeasure (μ.prod μ) := inferInstance
    refine (hgauss_real_int.comp_snd (μ.prod μ)).mono hF_meas (ae_of_all _ fun ⟨⟨x, y⟩, ξ⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, F, norm_mul, norm_expChar, Complex.norm_conj,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_rfl]
  have hexp_le1 (z : ℝ) (hz : 0 ≤ z) : Real.exp (-Real.pi * z / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hz) ht.le)
  have hLHS : ∫ p : E × E, (∫ ξ : E, F p ξ) ∂(μ.prod μ) = ((t ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
      ∫ x : E, ∫ y : E, (Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) : ℂ) ∂μ ∂μ := by
    have hinner (p : E × E) : ∫ ξ : E, F p ξ =
        ((t ^ (-((d : ℝ) / 2)) * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t) : ℝ) : ℂ) := by
      have hfour := fourier_gaussian_innerProductSpace (V := E) hb (p.1 - p.2)
      rw [Real.fourier_eq'] at hfour
      have hleft : ∫ v : E, Complex.exp (((-2 * Real.pi * ⟪v, p.1 - p.2⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ‖v‖ ^ 2) = ∫ ξ : E, F p ξ := by
        congr 1 with ξ
        have hsub : Complex.exp (((-2 * Real.pi * ⟪ξ, p.1 - p.2⟫_ℝ : ℝ) : ℂ) * Complex.I) =
            expChar ξ p.1 * conj (expChar ξ p.2) := by
          have h1 : expChar ξ p.1 * conj (expChar ξ p.2) = expChar ξ (p.1 - p.2) := by
            rw [expChar_def, expChar_def, expChar_def, ← Complex.exp_conj]
            simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
            rw [← Complex.exp_add]; congr 1; simp [inner_sub_right]; ring
          rw [h1, expChar_def]; congr 1; push_cast; ring
        have hg_eq : Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ‖ξ‖ ^ 2) =
            (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [smul_eq_mul, hsub, hg_eq]
      rw [← hleft, hfour, finrank_euclideanSpace_fin]
      have hpow1 : ((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ (d / 2 : ℂ) =
          ((t ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) := by
        have hdiv : (Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
          push_cast; field_simp [Real.pi_ne_zero, ht.ne']
        rw [hdiv, show (d / 2 : ℂ) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (by positivity), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
      have hexp1 : Complex.exp (-Real.pi ^ 2 * ‖p.1 - p.2‖ ^ 2 / ((Real.pi * t : ℝ) : ℂ)) =
          (Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [Real.pi_ne_zero, ht.ne']
      rw [hpow1, hexp1, Complex.ofReal_mul]
    simp_rw [hinner, Complex.ofReal_mul]; rw [integral_const_mul]; congr 1
    exact integral_prod _ (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hexp_le1 _ (sq_nonneg _)))
  have hRHS : ∫ ξ : E, (∫ p : E × E, F p ξ ∂(μ.prod μ)) =
      ∫ ξ : E, ((‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    congr 1 with ξ
    have hint_p : Integrable (fun p : E × E ↦ expChar ξ p.1 * conj (expChar ξ p.2)) (μ.prod μ) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by simp_rw [expChar_def]; fun_prop)) 1
        (ae_of_all _ fun p ↦ by
          simp only [norm_mul, norm_expChar, Complex.norm_conj, mul_one, le_refl])
    have hinner_y (x : E) : (∫ y : E, expChar ξ x * conj (expChar ξ y) ∂μ) =
        expChar ξ x * conj (fourierMeasure μ ξ) := by
      rw [integral_const_mul, fourierMeasure_def, ← integral_conj]
    have hprod_eq : (∫ x : E, ∫ y : E, expChar ξ x * conj (expChar ξ y) ∂μ ∂μ) =
        fourierMeasure μ ξ * conj (fourierMeasure μ ξ) := by
      simp only [hinner_y]; rw [integral_mul_const, ← fourierMeasure_def]
    calc ∫ p : E × E, F p ξ ∂(μ.prod μ)
        = (∫ p : E × E, expChar ξ p.1 * conj (expChar ξ p.2) ∂(μ.prod μ)) *
            (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℂ) := integral_mul_const _ _
      _ = (∫ x : E, ∫ y : E, expChar ξ x * conj (expChar ξ y) ∂μ ∂μ) *
            (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℂ) := by rw [integral_prod _ hint_p]
      _ = (fourierMeasure μ ξ * conj (fourierMeasure μ ξ)) *
            (Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℂ) := by rw [hprod_eq]
      _ = ((‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hint_x (x : E) : Integrable (fun y : E ↦ Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp_le1 _ (sq_nonneg _))
  have hint_outer : Integrable (fun x : E ↦ ∫ y : E, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂μ) μ :=
    Integrable.of_bound ((Continuous.aestronglyMeasurable (by fun_prop : Continuous fun p : E × E ↦
      Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t))).integral_prod_right') (μ.real Set.univ)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
        calc ∫ y : E, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂μ ≤ ∫ _y : E, (1 : ℝ) ∂μ :=
              integral_mono (hint_x x) (integrable_const 1) fun y ↦ hexp_le1 _ (sq_nonneg _)
          _ = μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_one])
  have hint_xi :
      Integrable (fun ξ : E ↦ ‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) :=
    (hgauss_real_int.const_mul ((μ.real Set.univ) ^ 2)).mono'
      (((continuous_fourierMeasure μ).norm.pow 2 |>.mul (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMeasure_le μ ξ) 2) (Real.exp_nonneg _))
  have heq_real : t ^ (-((d : ℝ) / 2)) *
        ∫ x : E, ∫ y : E, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂μ ∂μ =
      ∫ ξ : E, ‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) := by
    have hC := hLHS.symm.trans ((integral_integral_swap hF_int).trans hRHS)
    have hL_y (x : E) : (∫ y : E, (Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) : ℂ) ∂μ) =
        ((∫ y : E, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂μ : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm (hint_x x)
    have ho : (∫ x : E, ((∫ y : E, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂μ : ℝ) : ℂ) ∂μ) =
        ((∫ x : E, ∫ y : E, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂μ ∂μ : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_outer
    have hR_c : ∫ ξ : E, ((‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
        ((∫ ξ : E, ‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_xi
    simp_rw [hL_y] at hC; rw [ho, ← Complex.ofReal_mul, hR_c] at hC
    exact Complex.ofReal_inj.mp hC
  have hmul : ∫ x : E, ∫ y : E, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂μ ∂μ = t ^ ((d : ℝ) / 2) *
      ∫ ξ : E, ‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2) := by
    have h1 := congrArg (t ^ ((d : ℝ) / 2) * ·) heq_real
    rwa [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul] at h1
  have hLHS_l : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t)) ∂μ ∂μ =
      ENNReal.ofReal (∫ x : E, ∫ y : E, Real.exp (-Real.pi * ‖x - y‖ ^ 2 / t) ∂μ ∂μ) :=
    (lintegral_congr_ae (ae_of_all _ fun x ↦ (ofReal_integral_eq_lintegral_ofReal (hint_x x)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm)).trans
      (ofReal_integral_eq_lintegral_ofReal hint_outer
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)).symm
  have hRHS_l :
      ∫⁻ ξ, ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) =
        ENNReal.ofReal (∫ ξ : E, ‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_xi
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))).symm
  rw [hLHS_l, hRHS_l, hmul, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]

private lemma rieszEnergy_eq_rieszFourierConst_mul_lintegral {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {s : ℝ}
    (hs0 : 0 < s) (hsd : s < d) :
    rieszEnergy μ s = ENNReal.ofReal (rieszFourierConst d s) *
        ∫⁻ ξ, ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : 0 < d := by exact_mod_cast (lt_trans hs0 hsd : (0 : ℝ) < d)
  have : NeZero d := ⟨hd_pos.ne'⟩; have : Nontrivial E := inferInstance
  let c₁ : ℝ := Real.pi ^ (s / 2) / Real.Gamma (s / 2)
  have hc₁_pos : 0 < c₁ := by have := Real.Gamma_pos_of_pos (by positivity : 0 < s / 2); positivity
  let K : (E × E) → ℝ → ℝ≥0∞ := fun p t ↦
    ENNReal.ofReal (t ^ (-(s / 2 + 1)) * Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t))
  have hK_meas : Measurable (Function.uncurry K) := by
    change Measurable fun q : (E × E) × ℝ ↦
      ENNReal.ofReal (q.2 ^ (-(s / 2 + 1)) * Real.exp (-Real.pi * ‖q.1.1 - q.1.2‖ ^ 2 / q.2))
    fun_prop
  let g : E × E → ℝ≥0∞ := fun p ↦ ∫⁻ t in Ioi (0 : ℝ), K p t
  have hg_meas : Measurable g := hK_meas.lintegral_prod_right'
  have hstep1 : rieszEnergy μ s =
      ENNReal.ofReal c₁ * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p : E × E, K p t ∂(μ.prod μ) := by
    rw [rieszEnergy_def]
    have hpt (x y : E) : edist x y ^ (-s) = ENNReal.ofReal c₁ * g (x, y) :=
      edist_rpow_neg_eq_gaussian_lintegral hs0 x y
    have hpull_y : (fun x : E ↦ ∫⁻ y : E, ENNReal.ofReal c₁ * g (x, y) ∂μ) =
        fun x : E ↦ ENNReal.ofReal c₁ * ∫⁻ y : E, g (x, y) ∂μ := funext fun x ↦
      lintegral_const_mul _ (hg_meas.comp measurable_prodMk_left)
    simp_rw [hpt]; rw [hpull_y, lintegral_const_mul _ hg_meas.lintegral_prod_right',
      ← lintegral_prod g hg_meas.aemeasurable, lintegral_lintegral_swap hK_meas.aemeasurable]
  have hstep2 : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ p : E × E, K p t ∂(μ.prod μ)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (((d : ℝ) - s) / 2 - 1)) *
        ∫⁻ ξ : E, ENNReal.ofReal
          (‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hKt (p : E × E) : K p t = ENNReal.ofReal (t ^ (-(s / 2 + 1))) *
        ENNReal.ofReal (Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t)) := by
      dsimp [K]; rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    simp_rw [hKt]
    have hG_meas : Measurable fun p : E × E ↦
        ENNReal.ofReal (Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t)) := by fun_prop
    rw [lintegral_const_mul _ hG_meas,
      lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (Real.exp (-Real.pi * ‖p.1 - p.2‖ ^ 2 / t)))
        hG_meas.aemeasurable, lintegral_gaussian_pair_eq μ ht, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
    congr 3; ring
  let M : ℝ → E → ℝ≥0∞ := fun t ξ ↦ ENNReal.ofReal
    (t ^ (((d : ℝ) - s) / 2 - 1) * (‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)))
  have hM_meas : Measurable (Function.uncurry M) := by
    change Measurable fun q : ℝ × E ↦ ENNReal.ofReal (q.1 ^ (((d : ℝ) - s) / 2 - 1) *
      (‖fourierMeasure μ q.2‖ ^ 2 * Real.exp (-Real.pi * q.1 * ‖q.2‖ ^ 2)))
    have hcont : Continuous (fourierMeasure μ) := continuous_fourierMeasure μ; fun_prop
  have hstep3 : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (((d : ℝ) - s) / 2 - 1)) *
        ∫⁻ ξ : E, ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2))) =
      ∫⁻ ξ : E, ∫⁻ t in Ioi (0 : ℝ), M t ξ := by
    have hcongr : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (((d : ℝ) - s) / 2 - 1)) *
          ∫⁻ ξ : E, ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2))) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ : E, M t ξ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hmeas_xi : Measurable fun ξ : E ↦
          ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * Real.exp (-Real.pi * t * ‖ξ‖ ^ 2)) := by
        have hcont : Continuous (fourierMeasure μ) := continuous_fourierMeasure μ; fun_prop
      rw [← lintegral_const_mul _ hmeas_xi]
      congr 1 with ξ; dsimp [M]; rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    rw [hcongr, lintegral_lintegral_swap hM_meas.aemeasurable]
  let c₂ : ℝ := Real.Gamma (((d : ℝ) - s) / 2) * Real.pi ^ (-(((d : ℝ) - s) / 2))
  have hc₂_pos : 0 < c₂ := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2); positivity
  have hstep4 : (∫⁻ ξ : E, ∫⁻ t in Ioi (0 : ℝ), M t ξ) = ENNReal.ofReal c₂ *
      ∫⁻ ξ : E, ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ))) := by
    have hmeas_int : Measurable fun ξ : E ↦
        ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ))) := by
      have hcont : Continuous (fourierMeasure μ) := continuous_fourierMeasure μ; fun_prop
    rw [← lintegral_const_mul _ hmeas_int]; refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure E) 0] with ξ hξ
    have ha : 0 < ((d : ℝ) - s) / 2 := by linarith
    have hr : 0 < Real.pi * ‖ξ‖ ^ 2 := by positivity [norm_pos_iff.mpr hξ]
    have hinner_eq : (∫⁻ t in Ioi (0 : ℝ), M t ξ) = ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
          (t ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t))) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [M]; rw [← ENNReal.ofReal_mul (sq_nonneg _),
        show -(Real.pi * ‖ξ‖ ^ 2 * t) = -Real.pi * t * ‖ξ‖ ^ 2 by ring]; congr 1; ring
    have hpos_t : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
        0 ≤ t ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * t)) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : 0 < t) ↦
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
    rw [hinner_eq, ← ofReal_integral_eq_lintegral_ofReal
        (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr) hpos_t,
      Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hc₂_pos.le]
    have hpow_eval : (1 / (Real.pi * ‖ξ‖ ^ 2)) ^ (((d : ℝ) - s) / 2) =
        Real.pi ^ (-(((d : ℝ) - s) / 2)) * ‖ξ‖ ^ (s - (d : ℝ)) := by
      rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
        Real.mul_rpow Real.pi_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖ξ‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]; congr 2; norm_num; ring
    congr 1; rw [hpow_eval]; dsimp [c₂]; ring
  rw [hstep1, hstep2, hstep3, hstep4, ← mul_assoc, ← ENNReal.ofReal_mul hc₁_pos.le]
  congr 2; dsimp [c₁, c₂]; rw [rieszFourierConst_def]
  have hpi : Real.pi ^ (s / 2) * Real.pi ^ (-(((d : ℝ) - s) / 2)) =
      Real.pi ^ (s - (d : ℝ) / 2) := by rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  calc (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
        (Real.Gamma (((d : ℝ) - s) / 2) * Real.pi ^ (-(((d : ℝ) - s) / 2)))
      = (Real.pi ^ (s / 2) * Real.pi ^ (-(((d : ℝ) - s) / 2))) *
          Real.Gamma (((d : ℝ) - s) / 2) / Real.Gamma (s / 2) := by ring
    _ = _ := by rw [hpi]

end RieszEnergy

/-! ### Section 3: Finite Riesz Energy and Hausdorff Dimension from Fourier Decay -/

section EnergyToDimension

private lemma rieszEnergy_lt_top_of_hasFourierDecay {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {β s : ℝ}
    (hμ : HasFourierDecay μ β) (hs0 : 0 ≤ s) (hsd : s < d) (hsβ : s < β) :
    rieszEnergy μ s < ⊤ := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp only [rieszEnergy_zero]
    exact ENNReal.mul_lt_top (measure_lt_top μ univ) (measure_lt_top μ univ)
  rw [rieszEnergy_eq_rieszFourierConst_mul_lintegral μ hs_pos hsd]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : 0 < d := by exact_mod_cast (lt_trans hs_pos hsd : (0 : ℝ) < d)
  have : NeZero d := ⟨hd_pos.ne'⟩; have : Nontrivial E := inferInstance
  have hfin_dim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  rw [← lintegral_add_compl _ (isClosed_closedBall (x := (0 : E)) (ε := 1)).measurableSet]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hle : (∫⁻ ξ in closedBall (0 : E) 1,
          ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ)))) ≤
        ENNReal.ofReal ((μ.real Set.univ) ^ 2) *
          ∫⁻ ξ in closedBall (0 : E) 1, ‖(0 : E) - ξ‖ₑ ^ (s - (d : ℝ)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]; refine setLIntegral_mono_ae (by fun_prop) ?_
      filter_upwards [Measure.ae_ne (volume : Measure E) 0] with ξ hξ _
      have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMeasure_le μ ξ) 2)
        (Real.rpow_nonneg hnorm.le _))).trans_eq ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), zero_sub, eNorm_neg, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_pos hnorm]
    have hball_val : ∫⁻ ξ in closedBall (0 : E) 1, ‖(0 : E) - ξ‖ₑ ^ (s - (d : ℝ)) < ⊤ := by
      rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by rw [hfin_dim]; linarith) zero_le_one 0]
      exact ENNReal.ofReal_lt_top
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_val)
  · rcases hμ with ⟨_, C, hC⟩
    have htail_int : IntegrableOn (fun ξ : E ↦ C ^ 2 * ‖ξ‖ ^ (s - (d : ℝ) - β))
        (closedBall (0 : E) 1)ᶜ volume := ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := E) (mu := volume) (s := s - (d : ℝ) - β) (R := 1) zero_lt_one).mpr
      (by rw [hfin_dim]; linarith)).const_mul (C ^ 2)
    have htail_lt : ∫⁻ ξ in (closedBall (0 : E) 1)ᶜ,
        ENNReal.ofReal (C ^ 2 * ‖ξ‖ ^ (s - (d : ℝ) - β)) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal htail_int (ae_of_all _ fun ξ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
      exact ENNReal.ofReal_lt_top
    refine (setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun ξ hξ ↦ ?_)).trans_lt htail_lt
    have hgt : 1 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
    have hξ_pos : 0 < ‖ξ‖ := lt_trans zero_lt_one hgt
    have hsq : ‖fourierMeasure μ ξ‖ ^ 2 ≤ C ^ 2 * ‖ξ‖ ^ (-β) := by
      calc ‖fourierMeasure μ ξ‖ ^ 2 ≤ (C * ‖ξ‖ ^ (-β / 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hC ξ (norm_pos_iff.mp hξ_pos)) 2
        _ = C ^ 2 * ‖ξ‖ ^ (-β) := by
            rw [mul_pow]; congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hξ_pos.le]
            congr 1; norm_num
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - (d : ℝ))
        ≤ (C ^ 2 * ‖ξ‖ ^ (-β)) * ‖ξ‖ ^ (s - (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hξ_pos.le _)
      _ = C ^ 2 * ‖ξ‖ ^ (s - (d : ℝ) - β) := by
          rw [mul_assoc, ← Real.rpow_add hξ_pos]; congr 2; ring

private lemma ofReal_le_dimH_of_rieszEnergy_lt_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {E : Set X}
    (hE_supp : μ Eᶜ = 0) {s : ℝ} (hs : 0 ≤ s) (hI : rieszEnergy μ s < ⊤) :
    ENNReal.ofReal s ≤ dimH E := by
  let N : Set X := toMeasurable μ Eᶜ; let F : Set X := Nᶜ
  have hF_meas : MeasurableSet F := (measurableSet_toMeasurable μ Eᶜ).compl
  have hF_sub : F ⊆ E := fun x hx ↦ by by_contra hxn; exact hx (subset_toMeasurable μ Eᶜ hxn)
  have hN_zero : μ N = 0 := by dsimp [N]; rwa [measure_toMeasurable]
  have hF_pos : μ F ≠ 0 := by
    have hsum := measure_add_measure_compl hF_meas (μ := μ)
    rw [compl_compl, hN_zero, add_zero, measure_univ] at hsum; exact hsum ▸ one_ne_zero
  have hI_F : ∫⁻ x in F, ∫⁻ y in F, edist x y ^ (-s) ∂μ ∂μ < ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans
      (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _)).trans_lt hI
  exact (ofReal_le_dimH_of_lintegral_edist_rpow_lt_top hs hF_meas hF_pos
    (measure_ne_top μ F) hI_F).trans (dimH_mono hF_sub)

/-- If a Borel probability measure `μ` concentrated on `E ⊆ ℝ^d` satisfies `HasFourierDecay μ β`,
then `min d (ENNReal.ofReal β) ≤ dimH E`. -/
theorem min_le_dimH_of_hasFourierDecay {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {E : Set (EuclideanSpace ℝ (Fin d))} (hE : μ Eᶜ = 0)
    {β : ℝ} (hμ : HasFourierDecay μ β) : min (d : ℝ≥0∞) (ENNReal.ofReal β) ≤ dimH E := by
  refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  lift t to ℝ≥0 using
    (ht.trans_le ((min_le_left _ _).trans (ENNReal.natCast_ne_top d).lt_top.le)).ne
  have htd : (t : ℝ) < d := by exact_mod_cast lt_of_lt_of_le ht (min_le_left _ _)
  have htβ : (t : ℝ) < β := by
    have h1 : (t : ℝ≥0∞) < ENNReal.ofReal β := lt_of_lt_of_le ht (min_le_right _ _)
    have hβ_pos : 0 < β := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le h1)
    rw [← ENNReal.ofReal_coe_nnreal] at h1; exact (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mp h1
  simpa using ofReal_le_dimH_of_rieszEnergy_lt_top hE t.coe_nonneg
    (rieszEnergy_lt_top_of_hasFourierDecay μ hμ t.coe_nonneg htd htβ)

end EnergyToDimension

/-! ### Section 4: Fourier Dimension and Comparison with Hausdorff Dimension -/

section FourierDimension

variable {d : ℕ}

/-- The Euclidean Fourier dimension of `E ⊆ EuclideanSpace ℝ (Fin d)`, defined as the supremum
of all `β ∈ [0, d]` admitted by a probability measure concentrated on `E` with
`HasFourierDecay μ β`. -/
def fourierDimEuclidean (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (β : ℝ≥0) (_ : (β : ℝ) ≤ d) (_ : ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ HasFourierDecay μ β), (β : ℝ≥0∞)

/-- Definitional unfolding of `MeasureTheory.fourierDimEuclidean`. -/
lemma fourierDimEuclidean_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    fourierDimEuclidean E = ⨆ (β : ℝ≥0) (_ : (β : ℝ) ≤ d)
      (_ : ∃ μ : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ HasFourierDecay μ β), (β : ℝ≥0∞) := rfl

/-- The Euclidean Fourier dimension of any subset of `EuclideanSpace ℝ (Fin d)` is at most
`d`. -/
theorem fourierDimEuclidean_le_finrank (E : Set (EuclideanSpace ℝ (Fin d))) :
    fourierDimEuclidean E ≤ d := by
  rw [fourierDimEuclidean_def]
  exact iSup₂_le fun β hβ ↦ iSup_le fun _ ↦ by exact_mod_cast hβ

/-- The Euclidean Fourier dimension of any subset of `EuclideanSpace ℝ (Fin d)` is finite. -/
lemma fourierDimEuclidean_ne_top (E : Set (EuclideanSpace ℝ (Fin d))) :
    fourierDimEuclidean E ≠ ⊤ :=
  ((fourierDimEuclidean_le_finrank E).trans_lt (ENNReal.natCast_lt_top d)).ne

/-- Monotonicity of Euclidean Fourier dimension under set inclusion. -/
theorem fourierDimEuclidean_mono {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    fourierDimEuclidean E ≤ fourierDimEuclidean F := by
  rw [fourierDimEuclidean_def, fourierDimEuclidean_def]
  refine iSup₂_le fun β hβ ↦ iSup_le fun ⟨μ, hprob, hsupp, hdec⟩ ↦ ?_
  have hsupp' : μ Fᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hEF) hsupp
  exact (le_iSup₂ (f := fun (γ : ℝ≥0) (_ : (γ : ℝ) ≤ d) ↦
    ⨆ (_ : ∃ ν : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure ν ∧ ν Fᶜ = 0 ∧ HasFourierDecay ν γ), (γ : ℝ≥0∞)) β hβ).trans'
    (le_iSup (fun _ ↦ (β : ℝ≥0∞)) ⟨μ, hprob, hsupp', hdec⟩)

/-- The empty set has Euclidean Fourier dimension `0`. -/
@[simp] theorem fourierDimEuclidean_empty :
    fourierDimEuclidean (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [fourierDimEuclidean_def, ENNReal.iSup_eq_zero]
  intro β; rw [ENNReal.iSup_eq_zero]; intro _
  rw [ENNReal.iSup_eq_zero]; rintro ⟨μ, _, hsupp, _⟩
  rw [Set.compl_empty, measure_univ] at hsupp; exact absurd hsupp one_ne_zero

/-- In dimension `0`, every subset has Euclidean Fourier dimension `0`. -/
@[simp] theorem fourierDimEuclidean_zero_dim (E : Set (EuclideanSpace ℝ (Fin 0))) :
    fourierDimEuclidean E = 0 := by
  simpa using fourierDimEuclidean_le_finrank E

/-- Lower bound on `fourierDimEuclidean E` from a concentrated probability measure with Fourier
decay `β`. -/
theorem min_le_fourierDimEuclidean {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {E : Set (EuclideanSpace ℝ (Fin d))} (hE : μ Eᶜ = 0)
    {β : ℝ} (hμ : HasFourierDecay μ β) :
    min (d : ℝ≥0∞) (ENNReal.ofReal β) ≤ fourierDimEuclidean E := by
  let γ : ℝ≥0 := ⟨min β d, le_min hμ.nonneg (Nat.cast_nonneg d)⟩
  have hle : (γ : ℝ≥0∞) ≤ fourierDimEuclidean E := by
    rw [fourierDimEuclidean_def]
    exact (le_iSup₂ (f := fun (α : ℝ≥0) (_ : (α : ℝ) ≤ d) ↦
      ⨆ (_ : ∃ ν : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure ν ∧ ν Eᶜ = 0 ∧ HasFourierDecay ν α), (α : ℝ≥0∞))
      γ (min_le_right _ _)).trans'
      (le_iSup (fun _ ↦ (γ : ℝ≥0∞))
        ⟨μ, inferInstance, hE, hμ.mono γ.coe_nonneg (min_le_left _ _)⟩)
  have hmin : min (d : ℝ≥0∞) (ENNReal.ofReal β) = (γ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, min_comm, ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_min]
    rfl
  exact hmin.symm ▸ hle

/-- Characterization of Euclidean Fourier dimension via `fourierDecayExp` of concentrated
probability measures. -/
theorem fourierDimEuclidean_eq_iSup_fourierDecayExp (E : Set (EuclideanSpace ℝ (Fin d))) :
    fourierDimEuclidean E =
      min (d : ℝ≥0∞) (⨆ (μ : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : IsProbabilityMeasure μ ∧ μ Eᶜ = 0), fourierDecayExp μ) := by
  refine le_antisymm (le_min (fourierDimEuclidean_le_finrank E) ?_) ?_
  · rw [fourierDimEuclidean_def]
    refine iSup₂_le fun β _ ↦ iSup_le fun ⟨μ, hprob, hsupp, hdec⟩ ↦ ?_
    calc (β : ℝ≥0∞) = ENNReal.ofReal β := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ fourierDecayExp μ := le_fourierDecayExp_of_hasFourierDecay hdec
      _ ≤ _ := le_iSup₂ (f := fun (ν : Measure (EuclideanSpace ℝ (Fin d)))
          (_ : IsProbabilityMeasure ν ∧ ν Eᶜ = 0) ↦ fourierDecayExp ν) μ ⟨hprob, hsupp⟩
  · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    have htd : t < d := lt_of_lt_of_le ht (min_le_left _ _)
    have hts : t < ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : IsProbabilityMeasure μ ∧ μ Eᶜ = 0), fourierDecayExp μ :=
      lt_of_lt_of_le ht (min_le_right _ _)
    rcases lt_iSup_iff.mp hts with ⟨μ, hμ⟩; rcases lt_iSup_iff.mp hμ with ⟨⟨hprob, hsupp⟩, hlt⟩
    lift t to ℝ≥0 using (htd.le.trans_lt (ENNReal.natCast_lt_top d)).ne
    rw [← ENNReal.ofReal_coe_nnreal] at hlt
    have hle := min_le_fourierDimEuclidean hsupp
      (hasFourierDecay_of_lt_fourierDecayExp t.coe_nonneg hlt)
    rwa [ENNReal.ofReal_coe_nnreal, min_eq_right htd.le] at hle

private lemma map_compl_image_eq_zero_of_homeomorph (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    {F : Set (EuclideanSpace ℝ (Fin d))} (hsupp : μ Fᶜ = 0) : (μ.map e) (e '' F)ᶜ = 0 := by
  let N := toMeasurable μ Fᶜ
  have hN_zero : μ N = 0 := by dsimp [N]; rwa [measure_toMeasurable]
  have hsub : (e '' F)ᶜ ⊆ e '' N := fun y hy ↦ ⟨e.symm y,
    subset_toMeasurable μ Fᶜ fun h ↦ hy ⟨e.symm y, h, e.apply_symm_apply y⟩, e.apply_symm_apply y⟩
  have heN_meas : MeasurableSet (e '' N) :=
    e.measurableEmbedding.measurableSet_image.mpr (measurableSet_toMeasurable μ Fᶜ)
  refine measure_mono_null hsub ?_
  rw [Measure.map_apply e.continuous.measurable heN_meas, e.preimage_image N]; exact hN_zero

private lemma fourierDimEuclidean_le_image_of_homeomorph
    (e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d))
    (hdec : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ),
      HasFourierDecay μ β → HasFourierDecay (μ.map e) β)
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    fourierDimEuclidean F ≤ fourierDimEuclidean (e '' F) := by
  rw [fourierDimEuclidean_def, fourierDimEuclidean_def]
  refine iSup₂_le fun β hβ ↦ iSup_le fun ⟨μ, hprob, hsupp, hμ⟩ ↦ ?_
  have hprob' : IsProbabilityMeasure (μ.map e) :=
    ⟨by rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  exact (le_iSup₂ (f := fun (γ : ℝ≥0) (_ : (γ : ℝ) ≤ d) ↦
    ⨆ (_ : ∃ ν : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure ν ∧ ν (e '' F)ᶜ = 0 ∧ HasFourierDecay ν γ), (γ : ℝ≥0∞))
    β hβ).trans' (le_iSup (fun _ ↦ (β : ℝ≥0∞))
      ⟨μ.map e, hprob', map_compl_image_eq_zero_of_homeomorph μ e hsupp, hdec μ β hμ⟩)

/-- Translation invariance of Euclidean Fourier dimension. -/
theorem fourierDimEuclidean_image_add_const (E : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    fourierDimEuclidean ((· + a) '' E) = fourierDimEuclidean E := by
  have hle (F : Set (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d)) :
      fourierDimEuclidean F ≤ fourierDimEuclidean ((· + b) '' F) :=
    fourierDimEuclidean_le_image_of_homeomorph (Homeomorph.addRight b)
      (fun μ β h ↦ (hasFourierDecay_map_add_const_iff μ b β).mpr h) F
  refine le_antisymm ?_ (hle E a)
  have himg : E = (· + (-a)) '' ((· + a) '' E) := by ext x; simp
  conv_rhs => rw [himg]
  exact hle _ (-a)

/-- Orthogonal/linear isometric invariance of Euclidean Fourier dimension. -/
@[simp] theorem fourierDimEuclidean_image_linearIsometryEquiv
    (E : Set (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    fourierDimEuclidean (L '' E) = fourierDimEuclidean E := by
  have hle (F : Set (EuclideanSpace ℝ (Fin d)))
      (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
      fourierDimEuclidean F ≤ fourierDimEuclidean (T '' F) :=
    fourierDimEuclidean_le_image_of_homeomorph T.toHomeomorph
      (fun μ β h ↦ (hasFourierDecay_map_linearIsometryEquiv_iff μ T β).mpr h) F
  refine le_antisymm ?_ (hle E L)
  have himg : E = L.symm '' (L '' E) := by ext x; simp
  conv_rhs => rw [himg]
  exact hle _ L.symm

/-- **Fundamental inequality**: the Euclidean Fourier dimension of any subset of
`EuclideanSpace ℝ (Fin d)` is bounded above by its Hausdorff dimension. -/
theorem fourierDimEuclidean_le_dimH (E : Set (EuclideanSpace ℝ (Fin d))) :
    fourierDimEuclidean E ≤ dimH E := by
  rw [fourierDimEuclidean_def]
  refine iSup₂_le fun β hβ ↦ iSup_le fun ⟨μ, _, hsupp, hdec⟩ ↦ ?_
  have hmin := min_le_dimH_of_hasFourierDecay hsupp hdec
  have hle : (β : ℝ≥0∞) ≤ d := by exact_mod_cast hβ
  rwa [ENNReal.ofReal_coe_nnreal, min_eq_right hle] at hmin

/-- Any set of Hausdorff dimension `0` has Euclidean Fourier dimension `0`. -/
theorem fourierDimEuclidean_eq_zero_of_dimH_eq_zero {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : dimH E = 0) : fourierDimEuclidean E = 0 :=
  le_antisymm ((fourierDimEuclidean_le_dimH E).trans_eq hE) zero_le

/-- Every singleton has Euclidean Fourier dimension `0`. -/
@[simp] theorem fourierDimEuclidean_singleton (x : EuclideanSpace ℝ (Fin d)) :
    fourierDimEuclidean ({x} : Set _) = 0 :=
  fourierDimEuclidean_eq_zero_of_dimH_eq_zero (dimH_singleton x)

/-- Every countable set has Euclidean Fourier dimension `0`. -/
theorem fourierDimEuclidean_of_countable {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Countable) : fourierDimEuclidean E = 0 :=
  fourierDimEuclidean_eq_zero_of_dimH_eq_zero hE.dimH_zero

end FourierDimension
/-! ### Section 5: Positive, Full-Dimensional, Salem, and Non-Salem Witnesses -/
section Witnesses

/-- **Smooth bump measure witness**: every nonempty open ball `Metric.ball x₀ r` (`0 < r`)
carries a Borel probability measure with Schwartz (superpolynomial) Fourier decay. -/
theorem exists_probMeasure_ball_forall_hasFourierDecay {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
      μ (Metric.ball x₀ r)ᶜ = 0 ∧ ∀ β : ℝ, 0 ≤ β → HasFourierDecay μ β := by
  let E := EuclideanSpace ℝ (Fin d)
  let b : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩
  have hb_int : Integrable (b : E → ℝ) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hZ_pos : 0 < ∫ x : E, b x := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ b.nonneg) hb_int, b.support_eq]
    exact Metric.measure_ball_pos volume x₀ hr
  let Z : ℝ := ∫ x : E, b x; let φ : E → ℝ := fun x ↦ Z⁻¹ * b x
  have hφ_nn (x : E) : 0 ≤ φ x := mul_nonneg (inv_nonneg.mpr hZ_pos.le) b.nonneg
  let μ : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (φ x))
  have hμ_meas : Measurable (fun x : E ↦ ENNReal.ofReal (φ x)) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_const.mul b.continuous).measurable
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp [μ]; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hb_int.const_mul Z⁻¹) (ae_of_all _ hφ_nn)]
    have h1 : ∫ x : E, φ x = 1 := by
      dsimp [φ]; rw [integral_const_mul]; exact inv_mul_cancel₀ hZ_pos.ne'
    rw [h1, ENNReal.ofReal_one]⟩
  have hsupp : μ (Metric.ball x₀ r)ᶜ = 0 := by
    dsimp [μ]
    rw [withDensity_apply _ isOpen_ball.measurableSet.compl,
      setLIntegral_congr_fun isOpen_ball.measurableSet.compl fun x hx ↦ by
        have hnot : x ∉ Function.support (b : E → ℝ) := by rwa [b.support_eq]
        exact (by simp [φ, Function.notMem_support.mp hnot] : ENNReal.ofReal (φ x) = 0)]
    simp
  have hcs : HasCompactSupport (fun x : E ↦ (φ x : ℂ)) :=
    (b.hasCompactSupport.mul_left).comp_left Complex.ofReal_zero
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul b.contDiff)
  let Φ : 𝓢(E, ℂ) := hcs.toSchwartzMap hcd
  have hfour_eq (ξ : E) : fourierMeasure μ ξ = (𝓕 Φ) ξ := by
    rw [fourierMeasure_def]; dsimp [μ]
    rw [integral_withDensity_eq_integral_toReal_smul hμ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), SchwartzMap.fourier_coe, Real.fourier_eq']
    congr 1 with x
    rw [ENNReal.toReal_ofReal (hφ_nn x), HasCompactSupport.toSchwartzMap_toFun,
      expChar_def, real_inner_comm]
    simp only [Complex.real_smul, smul_eq_mul]; rw [mul_comm (φ x : ℂ)]; congr 2; push_cast; ring
  refine ⟨μ, hprob, hsupp, fun β hβ ↦ ?_⟩
  let k : ℕ := Nat.ceil (β / 2); obtain ⟨C, _, hC⟩ := (𝓕 Φ).decay k 0
  refine hasFourierDecay_of_norm_ge_one hβ (C := C) fun ξ hξ ↦ ?_
  have hnorm_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ
  have hdecay := hC ξ; rw [norm_iteratedFDeriv_zero, ← hfour_eq ξ] at hdecay
  have hpow_le : ‖ξ‖ ^ (β / 2) ≤ ‖ξ‖ ^ k := by
    rw [← Real.rpow_natCast ‖ξ‖ k]
    exact Real.rpow_le_rpow_of_exponent_le hξ (Nat.le_ceil (β / 2))
  calc ‖fourierMeasure μ ξ‖
      ≤ C * (‖ξ‖ ^ k)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hnorm_pos k), mul_comm]; exact hdecay
    _ ≤ C * (‖ξ‖ ^ (β / 2))⁻¹ := by gcongr
    _ = C * ‖ξ‖ ^ (-β / 2) := by rw [show -β / 2 = -(β / 2) by ring, Real.rpow_neg hnorm_pos.le]

/-- Every subset of `EuclideanSpace ℝ (Fin d)` with nonempty interior has Euclidean Fourier
dimension `d`. -/
theorem fourierDimEuclidean_of_nonempty_interior {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : (interior E).Nonempty) :
    fourierDimEuclidean E = d := by
  obtain ⟨x₀, hx₀⟩ := hE; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨μ, _, hsupp, hdec⟩ := exists_probMeasure_ball_forall_hasFourierDecay x₀ hr
  have hsuppE : μ Eᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (hball.trans interior_subset)) hsupp
  have hle := min_le_fourierDimEuclidean hsuppE (hdec d (Nat.cast_nonneg d))
  rw [ENNReal.ofReal_natCast, min_self] at hle
  exact le_antisymm (fourierDimEuclidean_le_finrank E) hle

/-- Every open ball of positive radius has Euclidean Fourier dimension `d`. -/
theorem fourierDimEuclidean_ball {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : fourierDimEuclidean (Metric.ball x₀ r) = d :=
  fourierDimEuclidean_of_nonempty_interior
    (by rw [isOpen_ball.interior_eq]; exact ⟨x₀, mem_ball_self hr⟩)

/-- Every closed ball of positive radius has Euclidean Fourier dimension `d`. -/
theorem fourierDimEuclidean_closedBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : fourierDimEuclidean (Metric.closedBall x₀ r) = d :=
  fourierDimEuclidean_of_nonempty_interior ⟨x₀, interior_mono ball_subset_closedBall
    (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)⟩

/-- The closed unit cube `[0, 1]^d` has Euclidean Fourier dimension `d`. -/
theorem fourierDimEuclidean_unitCube (d : ℕ) :
    fourierDimEuclidean {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1} = d := by
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hsub : Metric.ball x₀ (1 / 2) ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1} := by
    intro x hx i
    have h1 := abs_lt.mp (lt_of_le_of_lt
      (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - x₀) i) (mem_ball.mp hx))
    have hx₀i : x₀ i = 1 / 2 := rfl; rw [hx₀i] at h1; exact ⟨by linarith, by linarith⟩
  exact fourierDimEuclidean_of_nonempty_interior
    ⟨x₀, interior_mono hsub (by rw [isOpen_ball.interior_eq]; exact mem_ball_self (by norm_num))⟩

/-- The whole space `EuclideanSpace ℝ (Fin d)` has Euclidean Fourier dimension `d`. -/
@[simp] theorem fourierDimEuclidean_univ (d : ℕ) :
    fourierDimEuclidean (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = d :=
  fourierDimEuclidean_of_nonempty_interior (by simp)

/-- **Intermediate Salem witness**: for every `d ≥ 2`, the unit sphere `S^{d - 1}` has
Euclidean Fourier dimension `d - 1`. -/
theorem fourierDimEuclidean_sphere {d : ℕ} (hd : 2 ≤ d) :
    fourierDimEuclidean (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = (d - 1 : ℕ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let σ : Measure E := (TauCeti.Probability.uniformSphereMeasure E).map Subtype.val
  have hprob : IsProbabilityMeasure σ := ⟨by
    dsimp [σ]; rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hsupp : σ (Metric.sphere (0 : E) 1)ᶜ = 0 := by
    dsimp [σ]; rw [Measure.map_apply measurable_subtype_coe isClosed_sphere.measurableSet.compl]
    have hpre : (Subtype.val ⁻¹' (Metric.sphere (0 : E) 1)ᶜ :
        Set (Metric.sphere (0 : E) 1)) = ∅ := by ext y; simp
    rw [hpre, measure_empty]
  have hfour (ξ : E) : fourierMeasure σ ξ = sphereMeasureFourier d ξ := by
    rw [fourierMeasure_def]; dsimp [σ]
    rw [integral_map measurable_subtype_coe.aemeasurable
      (measurable_expChar ξ).aestronglyMeasurable, sphereMeasureFourier_def]
    congr 1 with y; rw [expChar_def]; congr 1; ring
  obtain ⟨C, _, hC⟩ := exists_norm_sphereMeasureFourier_le hd
  have hdec : HasFourierDecay σ ((d : ℝ) - 1) := by
    rw [hasFourierDecay_iff_one_add_norm]
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    exact ⟨by linarith, C, fun ξ ↦ by rw [hfour ξ]; exact hC ξ⟩
  have hlow : ((d - 1 : ℕ) : ℝ≥0∞) ≤ fourierDimEuclidean (Metric.sphere (0 : E) 1) := by
    have hmin := min_le_fourierDimEuclidean hsupp hdec
    have hnat : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rwa [← hnat, ENNReal.ofReal_natCast, min_eq_right (Nat.cast_le.mpr (by omega))] at hmin
  have hupp : fourierDimEuclidean (Metric.sphere (0 : E) 1) ≤ (d - 1 : ℕ) :=
    (fourierDimEuclidean_le_dimH _).trans
      (dimH_unitSphere_le.trans_eq (by rw [finrank_euclideanSpace_fin]))
  exact le_antisymm hupp hlow

/-- For every `d ≥ 2`, the unit sphere `S^{d - 1}` is a Salem set of dimension `d - 1`, with
`0 < fourierDimEuclidean (sphere 0 1) = dimH (sphere 0 1) < d`. -/
theorem fourierDimEuclidean_sphere_eq_dimH {d : ℕ} (hd : 2 ≤ d) :
    fourierDimEuclidean (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =
        dimH (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      0 < fourierDimEuclidean (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      fourierDimEuclidean (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) < d := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hF : fourierDimEuclidean (Metric.sphere (0 : E) 1) = (d - 1 : ℕ) :=
    fourierDimEuclidean_sphere hd
  have hH : dimH (Metric.sphere (0 : E) 1) = (d - 1 : ℕ) := by
    rw [dimH_sphere_eq (0 : E) zero_lt_one, finrank_euclideanSpace_fin]
  exact ⟨hF.trans hH.symm, by rw [hF]; exact Nat.cast_pos.mpr (by omega),
    by rw [hF]; exact Nat.cast_lt.mpr (by omega)⟩

/-- **Non-Salem hyperplane witness**: every affine hyperplane `{x | ⟪x, v⟫ = c}` with `v ≠ 0`
has Euclidean Fourier dimension `0`. -/
theorem fourierDimEuclidean_hyperplane {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (c : ℝ) :
    fourierDimEuclidean {x : EuclideanSpace ℝ (Fin d) | ⟪x, v⟫_ℝ = c} = 0 := by
  rw [fourierDimEuclidean_def, ENNReal.iSup_eq_zero]
  intro β; rw [ENNReal.iSup_eq_zero]; intro _
  rw [ENNReal.iSup_eq_zero]; rintro ⟨μ, _, hsupp, hdec⟩; by_contra hβ0
  have hβ_pos : 0 < (β : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (by simpa using hβ0))
  rcases hdec with ⟨_, C, hC⟩; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 1)
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk.le
  let t : ℝ := (k : ℝ) ^ (2 / (β : ℝ)) / ‖v‖
  have ht_pos : 0 < t := div_pos (Real.rpow_pos_of_pos hk_pos _) hv_pos
  have hnorm_ξ : ‖t • v‖ = (k : ℝ) ^ (2 / (β : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]; exact div_mul_cancel₀ _ hv_pos.ne'
  have hae : ∀ᵐ x ∂μ, ⟪x, v⟫_ℝ = c := ae_iff.mpr hsupp
  have hfour_eq : fourierMeasure μ (t • v) =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c : ℝ) : ℂ)) := by
    rw [fourierMeasure_def]
    calc ∫ x, expChar (t • v) x ∂μ
        = ∫ _x, Complex.exp (-(2 * Real.pi * Complex.I) * ((t * c : ℝ) : ℂ)) ∂μ :=
          integral_congr_ae (hae.mono fun x hx ↦ by
            rw [expChar_def, real_inner_smul_left, real_inner_comm, hx])
      _ = _ := by simp
  have hnorm_four : ‖fourierMeasure μ (t • v)‖ = 1 := by
    rw [hfour_eq, show -(2 * (Real.pi : ℂ) * Complex.I) * ((t * c : ℝ) : ℂ) =
      ((-(2 * Real.pi * (t * c)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hbd := hC (t • v) (smul_ne_zero ht_pos.ne' hv)
  rw [hnorm_four, hnorm_ξ, ← Real.rpow_mul hk_pos.le,
    show (2 / (β : ℝ)) * (-(β : ℝ) / 2) = -1 by field_simp [hβ_pos.ne'],
    Real.rpow_neg_one] at hbd
  have hle : (k : ℝ) ≤ C := by
    simpa [mul_assoc, inv_mul_cancel₀ hk_pos.ne'] using mul_le_mul_of_nonneg_right hbd hk_pos.le
  linarith [le_max_left C 1]

/-- For every `d ≥ 2`, the coordinate hyperplane `{x | x 0 = 0}` satisfies
`fourierDimEuclidean {x | x 0 = 0} = 0 < (d - 1 : ℕ) = dimH {x | x 0 = 0}`. -/
theorem fourierDimEuclidean_coordHyperplane_lt_dimH {d : ℕ} (hd : 2 ≤ d) :
    let H : Set (EuclideanSpace ℝ (Fin d)) := {x | x ⟨0, by omega⟩ = 0}
    fourierDimEuclidean H = 0 ∧ dimH H = (d - 1 : ℕ) ∧
      fourierDimEuclidean H < dimH H := by
  intro H; let i0 : Fin d := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i0
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  have hH_eq : H = {x : EuclideanSpace ℝ (Fin d) | ⟪x, e₀⟫_ℝ = 0} := by
    ext x; simp only [H, mem_ofPred_eq, e₀, EuclideanSpace.inner_single_right, one_mul,
      RCLike.conj_to_real]; rfl
  have hF : fourierDimEuclidean H = 0 :=
    hH_eq ▸ fourierDimEuclidean_hyperplane he₀_ne 0
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ e₀)ᗮ
  have hH_sub : H = (Subtype.val '' (Set.univ : Set S)) := by
    ext x; simp only [hH_eq, mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Subtype.exists,
      Submodule.mem_orthogonal_singleton_iff_inner_left, S]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
  have hdim_sub : Module.finrank ℝ S = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₀)
    rw [finrank_span_singleton he₀_ne, finrank_euclideanSpace_fin] at hsum; dsimp [S]; omega
  have hdimH : dimH H = (d - 1 : ℕ) := by
    rw [hH_sub, isometry_subtype_coe.dimH_image, Real.dimH_univ_eq_finrank, hdim_sub]
  refine ⟨hF, hdimH, ?_⟩; rw [hF, hdimH]; exact Nat.cast_pos.mpr (by omega)

/-- The ternary Cantor set embedded along the first coordinate axis of `EuclideanSpace ℝ (Fin d)`
(`d ≥ 1`). -/
def cantorSetEuclidean (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun t : ℝ ↦ t • EuclideanSpace.single 0 1) '' cantorSet

/-- Definitional unfolding of `MeasureTheory.cantorSetEuclidean`. -/
lemma cantorSetEuclidean_def (d : ℕ) [NeZero d] :
    cantorSetEuclidean d = (fun t : ℝ ↦ t • EuclideanSpace.single 0 1) '' cantorSet := rfl

private lemma trig_cantor_poly_identity (θ : ℝ) : (2 * Real.cos θ + 1) * (1 - Real.cos θ) ^ 2 =
    -(1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.cos θ - (3 / 2 : ℝ) * Real.cos (2 * θ) +
      (1 / 2 : ℝ) * Real.cos (3 * θ) := by rw [Real.cos_two_mul θ, Real.cos_three_mul θ]; ring

private lemma neg_half_le_cos_two_pi_mul_mem_cantorSet {u : ℝ} (hu : u ∈ cantorSet) :
    -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * u) := by
  have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [cantorSet_eq_union_halves] at hu; rcases hu with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have hy01 := cantorSet_subset_unitInterval hy
    exact hval ▸ Real.strictAntiOn_cos.antitoneOn
      ⟨by have := hy01.1; positivity, by nlinarith [Real.pi_pos, hy01.2]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos, hy01.2])
  · have hy01 := cantorSet_subset_unitInterval hy
    rw [← Real.cos_two_pi_sub, show 2 * Real.pi - 2 * Real.pi * ((2 + y) / 3) =
      2 * Real.pi * ((1 - y) / 3) by ring]
    exact hval ▸ Real.strictAntiOn_cos.antitoneOn
      ⟨by nlinarith [Real.pi_pos, hy01.2], by nlinarith [Real.pi_pos, hy01.1]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos, hy01.1])

private lemma neg_half_le_cos_two_pi_pow_three_mul {t : ℝ} (ht : t ∈ cantorSet) (k : ℕ) :
    -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (3 ^ k * t)) := by
  have hseq := cantorSequence_eq_self_sub_sum_cantorToTernary t k
  let K : ℤ := ∑ i ∈ Finset.range k, ((cantorToTernary t).get i : ℤ) * 3 ^ (k - 1 - i)
  have hsum_int :
      (∑ i ∈ Finset.range k, Real.ofDigitsTerm (cantorToTernary t).get i) * (3 : ℝ) ^ k = K := by
    rw [Finset.sum_mul]; push_cast [K]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hpow : (3 : ℝ) ^ k = (3 : ℝ) ^ (i + 1) * (3 : ℝ) ^ (k - 1 - i) := by
      rw [← pow_add, show (i + 1) + (k - 1 - i) = k by omega]
    rw [Real.ofDigitsTerm]; push_cast at hpow ⊢; rw [hpow]; field_simp
  have hdecomp : 3 ^ k * t = (cantorSequence t).get k + K := by rw [hseq, sub_mul, hsum_int]; ring
  rw [hdecomp, mul_add, show 2 * Real.pi * (K : ℝ) = (K : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]
  exact neg_half_le_cos_two_pi_mul_mem_cantorSet (cantorSequence_mem_cantorSet ht k)

/-- **1D (and general `d ≥ 1`) non-Salem Cantor witness**: the embedded ternary Cantor set has
Euclidean Fourier dimension `0`. -/
theorem fourierDimEuclidean_cantorSetEuclidean (d : ℕ) [NeZero d] :
    fourierDimEuclidean (cantorSetEuclidean d) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  rw [fourierDimEuclidean_def, ENNReal.iSup_eq_zero]
  intro β; rw [ENNReal.iSup_eq_zero]; intro _
  rw [ENNReal.iSup_eq_zero]; rintro ⟨μ, hprob, hsupp, hdec⟩; by_contra hβ0
  have hβ_pos : 0 < (β : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (by simpa using hβ0))
  rcases hdec with ⟨_, C, hC⟩; have hae : ∀ᵐ x ∂μ, x ∈ cantorSetEuclidean d := ae_iff.mpr hsupp
  have h_lower (k : ℕ) : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * ‖fourierMeasure μ (-((3 : ℝ) ^ k) • e₀)‖ +
      (3 / 2 : ℝ) * ‖fourierMeasure μ (-(2 * (3 : ℝ) ^ k) • e₀)‖ +
      (1 / 2 : ℝ) * ‖fourierMeasure μ (-(3 * (3 : ℝ) ^ k) • e₀)‖ := by
    let c (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.cos (2 * Real.pi * (m * x 0))
    have hc_int (m : ℝ) : Integrable (c m) μ :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    let g (x : EuclideanSpace ℝ (Fin d)) : ℝ := (3 / 2 : ℝ) * c ((3 : ℝ) ^ k) x -
      (3 / 2 : ℝ) * c (2 * (3 : ℝ) ^ k) x + (1 / 2 : ℝ) * c (3 * (3 : ℝ) ^ k) x
    have hg_int : Integrable g μ :=
      (((hc_int _).const_mul _).sub ((hc_int _).const_mul _)).add ((hc_int _).const_mul _)
    have hg_ae : ∀ᵐ x ∂μ, (1 / 2 : ℝ) ≤ g x := hae.mono fun x hx ↦ by
      rcases hx with ⟨t, ht, rfl⟩; have hx0 : (t • e₀) 0 = t := by simp [e₀]
      have hnonneg : 0 ≤ (2 * Real.cos (2 * Real.pi * (3 ^ k * t)) + 1) *
          (1 - Real.cos (2 * Real.pi * (3 ^ k * t))) ^ 2 :=
        mul_nonneg (by linarith [neg_half_le_cos_two_pi_pow_three_mul ht k]) (sq_nonneg _)
      rw [trig_cantor_poly_identity] at hnonneg
      change (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * Real.cos (2 * Real.pi * (3 ^ k * (t • e₀) 0)) -
        (3 / 2 : ℝ) * Real.cos (2 * Real.pi * (2 * 3 ^ k * (t • e₀) 0)) +
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (3 * 3 ^ k * (t • e₀) 0))
      rw [hx0, show 2 * Real.pi * (2 * 3 ^ k * t) = 2 * (2 * Real.pi * (3 ^ k * t)) by ring,
        show 2 * Real.pi * (3 * 3 ^ k * t) = 3 * (2 * Real.pi * (3 ^ k * t)) by ring]; linarith
    have hint_ge : (1 / 2 : ℝ) ≤ ∫ x : EuclideanSpace ℝ (Fin d), g x ∂μ := by
      calc (1 / 2 : ℝ) = ∫ _x : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) ∂μ := by
            rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
        _ ≤ ∫ x : EuclideanSpace ℝ (Fin d), g x ∂μ :=
            integral_mono_ae (integrable_const _) hg_int hg_ae
    have hcos_re (m : ℝ) :
        ∫ x : EuclideanSpace ℝ (Fin d), c m x ∂μ = (fourierMeasure μ (-m • e₀)).re := by
      have hcomm := Complex.reCLM.integral_comp_comm (integrable_expChar (-m • e₀) (μ := μ))
      simp only [Complex.reCLM_apply] at hcomm; rw [fourierMeasure_def, ← hcomm]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change Real.cos (2 * Real.pi * (m * x 0)) = (expChar (-m • e₀) x).re
      rw [expChar_def, real_inner_smul_left, EuclideanSpace.inner_single_left 0 1 x,
        map_one, one_mul, show -(2 * (Real.pi : ℂ) * Complex.I) * ((-m * x 0 : ℝ) : ℂ) =
          ((2 * Real.pi * (m * x 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (3 / 2 : ℝ) * c ((3 : ℝ) ^ k) x - (3 / 2 : ℝ) * c (2 * (3 : ℝ) ^ k) x) μ :=
      ((hc_int _).const_mul _).sub ((hc_int _).const_mul _)
    have h_int_eq : ∫ x : EuclideanSpace ℝ (Fin d), g x ∂μ =
        (3 / 2 : ℝ) * (fourierMeasure μ (-((3 : ℝ) ^ k) • e₀)).re -
          (3 / 2 : ℝ) * (fourierMeasure μ (-(2 * (3 : ℝ) ^ k) • e₀)).re +
          (1 / 2 : ℝ) * (fourierMeasure μ (-(3 * (3 : ℝ) ^ k) • e₀)).re := by
      change ∫ x, ((3 / 2 : ℝ) * c ((3 : ℝ) ^ k) x - (3 / 2 : ℝ) * c (2 * (3 : ℝ) ^ k) x) +
          (1 / 2 : ℝ) * c (3 * (3 : ℝ) ^ k) x ∂μ = _
      rw [integral_add h12 ((hc_int _).const_mul _),
        integral_sub ((hc_int _).const_mul _) ((hc_int _).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hcos_re, hcos_re, hcos_re]
    calc (1 / 2 : ℝ) ≤ ∫ x : EuclideanSpace ℝ (Fin d), g x ∂μ := hint_ge
      _ = _ := h_int_eq
      _ ≤ _ := by
          have h1 := (le_abs_self _).trans
            (Complex.abs_re_le_norm (fourierMeasure μ (-((3 : ℝ) ^ k) • e₀)))
          have h2 := (neg_le_abs _).trans
            (Complex.abs_re_le_norm (fourierMeasure μ (-(2 * (3 : ℝ) ^ k) • e₀)))
          have h3 := (le_abs_self _).trans
            (Complex.abs_re_le_norm (fourierMeasure μ (-(3 * (3 : ℝ) ^ k) • e₀)))
          linarith
  have hterm_tendsto (m : ℝ) (hm : 0 < m) :
      Tendsto (fun k : ℕ ↦ ‖fourierMeasure μ (-(m * (3 : ℝ) ^ k) • e₀)‖) atTop (𝓝 0) := by
    have hbd (k : ℕ) :
        ‖fourierMeasure μ (-(m * (3 : ℝ) ^ k) • e₀)‖ ≤ C * (m * (3 : ℝ) ^ k) ^ (-(β : ℝ) / 2) := by
      have hm_pos : 0 < m * (3 : ℝ) ^ k := mul_pos hm (pow_pos (by norm_num) k)
      have hnorm : ‖-(m * (3 : ℝ) ^ k) • e₀‖ = m * (3 : ℝ) ^ k := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hm_pos, he₀_norm, mul_one]
      exact (hC _ (smul_ne_zero (neg_ne_zero.mpr hm_pos.ne') he₀_ne)).trans_eq (by rw [hnorm])
    have h_zero : Tendsto (fun k : ℕ ↦ C * (m * (3 : ℝ) ^ k) ^ (-(β : ℝ) / 2)) atTop (𝓝 0) := by
      have heq (k : ℕ) : C * (m * (3 : ℝ) ^ k) ^ (-(β : ℝ) / 2) =
          (C * m ^ (-(β : ℝ) / 2)) * ((3 : ℝ) ^ (-(β : ℝ) / 2)) ^ k := by
        rw [Real.mul_rpow hm.le (by positivity), ← Real.rpow_natCast (3 : ℝ) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.rpow_natCast ((3 : ℝ) ^ (-(β : ℝ) / 2)) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (k : ℝ), mul_assoc]
      simp_rw [heq]
      have hlt1 : (3 : ℝ) ^ (-(β : ℝ) / 2) < 1 := by
        rw [show -(β : ℝ) / 2 = -((β : ℝ) / 2) by ring, Real.rpow_neg (by norm_num)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).const_mul
        (C * m ^ (-(β : ℝ) / 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
      (fun _ ↦ norm_nonneg _) hbd
  have hsum_zero : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) * ‖fourierMeasure μ (-((3 : ℝ) ^ k) • e₀)‖ +
      (3 / 2 : ℝ) * ‖fourierMeasure μ (-(2 * (3 : ℝ) ^ k) • e₀)‖ +
      (1 / 2 : ℝ) * ‖fourierMeasure μ (-(3 * (3 : ℝ) ^ k) • e₀)‖) atTop (𝓝 0) := by
    simpa using (((hterm_tendsto 1 one_pos).const_mul (3 / 2 : ℝ)).add
      ((hterm_tendsto 2 two_pos).const_mul (3 / 2 : ℝ))).add
      ((hterm_tendsto 3 (by norm_num)).const_mul (1 / 2 : ℝ))
  linarith [ge_of_tendsto hsum_zero (Eventually.of_forall h_lower)]

private lemma cantor_binary_separation {x y : ℕ → Bool} {n : ℕ} (hxy : ∃ i < n, x i ≠ y i) :
    ((3 : ℝ) ^ n)⁻¹ ≤ |Real.ofDigits (fun i ↦ cond (x i) (2 : Fin 3) 0) -
        Real.ofDigits (fun i ↦ cond (y i) (2 : Fin 3) 0)| := by
  classical
  let s : Finset ℕ := (Finset.range n).filter (fun i ↦ x i ≠ y i)
  have hs_ne : s.Nonempty := by
    rcases hxy with ⟨i, hi, hne⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne⟩⟩
  let k := s.min' hs_ne; have hk_mem : k ∈ s := Finset.min'_mem s hs_ne
  have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_ne : x k ≠ y k := (Finset.mem_filter.mp hk_mem).2
  have hk_agree : ∀ i < k, x i = y i := fun i hi ↦ by
    by_contra hneq; exact absurd (Finset.min'_le s i (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_trans hi hk_lt), hneq⟩)) (not_le.mpr hi)
  let f (z : ℕ → Bool) : ℝ := Real.ofDigits (fun i ↦ cond (z i) (2 : Fin 3) 0)
  have hsep_ordered {a b : ℕ → Bool} (h_ag : ∀ i < k, a i = b i) (ha : a k = false)
      (hb : b k = true) : ((3 : ℝ) ^ n)⁻¹ ≤ f b - f a := by
    let da : ℕ → Fin 3 := fun i ↦ cond (a i) 2 0; let db : ℕ → Fin 3 := fun i ↦ cond (b i) 2 0
    have hsum_eq : ∑ i ∈ Finset.range k, Real.ofDigitsTerm da i =
        ∑ i ∈ Finset.range k, Real.ofDigitsTerm db i := Finset.sum_congr rfl fun i hi ↦ by
      simp only [da, db, Real.ofDigitsTerm, h_ag i (Finset.mem_range.mp hi)]
    have hda0 : Real.ofDigitsTerm (fun i ↦ da (i + k)) 0 = 0 := by simp [Real.ofDigitsTerm, da, ha]
    have hdb0 : Real.ofDigitsTerm (fun i ↦ db (i + k)) 0 = 2 / 3 := by
      simp [Real.ofDigitsTerm, db, hb]; norm_num
    have ha_t : Real.ofDigits (fun i ↦ da (i + k)) ≤ 1 / 3 := by
      rw [Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ da (i + k)) 1, Finset.range_one,
        Finset.sum_singleton, hda0]
      have hle1 := Real.ofDigits_le_one (fun i ↦ da (i + 1 + k)); norm_num at *; linarith
    have hb_t : 2 / 3 ≤ Real.ofDigits (fun i ↦ db (i + k)) := by
      rw [Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ db (i + k)) 1, Finset.range_one,
        Finset.sum_singleton, hdb0]
      have hge0 := Real.ofDigits_nonneg (fun i ↦ db (i + 1 + k)); norm_num at *; linarith
    have hpow_le : ((3 : ℝ) ^ n)⁻¹ ≤ ((3 : ℝ) ^ k)⁻¹ * (1 / 3) := by
      rw [one_div, ← mul_inv, ← pow_succ]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hk_lt))
    have hdiff : f b - f a = ((3 : ℝ) ^ k)⁻¹ *
        (Real.ofDigits (fun i ↦ db (i + k)) - Real.ofDigits (fun i ↦ da (i + k))) := by
      dsimp [f]; rw [Real.ofDigits_eq_sum_add_ofDigits da k, Real.ofDigits_eq_sum_add_ofDigits db k,
        hsum_eq]; ring
    rw [hdiff]; exact hpow_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  cases hx : x k <;> cases hy : y k
  · exact absurd (hx.trans hy.symm) hk_ne
  · rw [abs_sub_comm]; exact (hsep_ordered hk_agree hx hy).trans (by dsimp [f]; exact le_abs_self _)
  · exact (hsep_ordered (fun i hi ↦ (hk_agree i hi).symm) hy hx).trans
      (by dsimp [f]; exact le_abs_self _)
  · exact absurd (hx.trans hy.symm) hk_ne

private lemma cantor_scale_bounds {r : ℝ} (hr_pos : 0 < r) : let s := Real.log 2 / Real.log 3
    let n : ℕ := if 1 / 3 ≤ 2 * r then 0 else Nat.ceil (-(Real.log (2 * r)) / Real.log 3) - 1
    (1 / 2 : ℝ) ^ n ≤ (2 * 2 ^ s) * r ^ s ∧ (2 * r < 1 / 3 → 2 * r < ((3 : ℝ) ^ n)⁻¹) := by
  intro s n; have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h3s : (3 : ℝ) ^ s = 2 := by
    dsimp [s]; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_div_cancel₀ _ hlog3.ne',
      Real.exp_log (by norm_num)]
  by_cases h13 : 1 / 3 ≤ 2 * r
  · have hn0 : n = 0 := by dsimp [n]; split_ifs; rfl
    refine ⟨?_, fun hlt ↦ absurd h13 (not_le.mpr hlt)⟩; rw [hn0, pow_zero]
    have hs_one_third : (1 / 3 : ℝ) ^ s = 1 / 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), h3s, one_div]
    have h16 : (1 / 6 : ℝ) ≤ r := by linarith
    calc (1 : ℝ) = 2 * (2 ^ s * (1 / 6 : ℝ) ^ s) := by
          have h6 : (1 / 6 : ℝ) ^ s = (2 : ℝ) ^ (-s) * (1 / 3 : ℝ) ^ s := by
            rw [show (1 / 6 : ℝ) = 2⁻¹ * (1 / 3) by norm_num, Real.mul_rpow (by positivity)
              (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          rw [h6, ← mul_assoc (2 ^ s), ← Real.rpow_add two_pos, add_neg_cancel,
            Real.rpow_zero, one_mul, hs_one_third]; norm_num
      _ ≤ (2 * 2 ^ s) * r ^ s := by rw [mul_assoc]; gcongr
  · push Not at h13; have h2r_pos : 0 < 2 * r := by positivity
    have hlt1 : 1 < -(Real.log (2 * r)) / Real.log 3 := by
      rw [one_lt_div hlog3, lt_neg]
      have hlog_lt := Real.log_lt_log h2r_pos h13; rw [one_div, Real.log_inv] at hlog_lt; linarith
    have hceil_ge2 : 2 ≤ Nat.ceil (-(Real.log (2 * r)) / Real.log 3) :=
      Nat.one_lt_cast.mp (lt_of_lt_of_le hlt1 (Nat.le_ceil _))
    have hn_eq : n = Nat.ceil (-(Real.log (2 * r)) / Real.log 3) - 1 := by
      dsimp [n]; split_ifs <;> [linarith; rfl]
    have hn_succ : n + 1 = Nat.ceil (-(Real.log (2 * r)) / Real.log 3) := by omega
    have hx_le : -(Real.log (2 * r)) / Real.log 3 ≤ (n : ℝ) + 1 := by
      rw [← Nat.cast_add_one, hn_succ]; exact Nat.le_ceil _
    have h3_ge : ((3 : ℝ) ^ (n + 1))⁻¹ ≤ 2 * r := by
      have h1 : -(Real.log (2 * r)) ≤ ((n + 1 : ℕ) : ℝ) * Real.log 3 := by
        rw [← Nat.cast_add_one] at hx_le; exact (div_le_iff₀ hlog3).mp hx_le
      have h2 : Real.log (((3 : ℝ) ^ (n + 1))⁻¹) ≤ Real.log (2 * r) := by
        rw [Real.log_inv, Real.log_pow]; linarith
      exact (Real.log_le_log_iff (by positivity) h2r_pos).mp h2
    have hpow_two : (1 / 2 : ℝ) ^ (n + 1) = (((3 : ℝ) ^ (n + 1))⁻¹) ^ s := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (3 : ℝ) (n + 1),
        ← Real.rpow_mul (by norm_num), mul_comm ((n + 1 : ℕ) : ℝ) s,
        Real.rpow_mul (by norm_num), h3s, Real.rpow_natCast, one_div, inv_pow]
    refine ⟨?_, fun _ ↦ ?_⟩
    · calc (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
        _ = 2 * (((3 : ℝ) ^ (n + 1))⁻¹) ^ s := by rw [hpow_two]
        _ ≤ 2 * (2 * r) ^ s := by gcongr
        _ = (2 * 2 ^ s) * r ^ s := by rw [Real.mul_rpow zero_le_two hr_pos.le]; ring
    · have hceil_lt : (n : ℝ) < -(Real.log (2 * r)) / Real.log 3 := by
        have hcl := Nat.ceil_lt_add_one (by linarith : 0 ≤ -(Real.log (2 * r)) / Real.log 3)
        rw [← hn_succ, Nat.cast_add_one] at hcl; linarith
      have h1 : (n : ℝ) * Real.log 3 < -(Real.log (2 * r)) := (lt_div_iff₀ hlog3).mp hceil_lt
      have h2 : Real.log (2 * r) < Real.log (((3 : ℝ) ^ n)⁻¹) := by
        rw [Real.log_inv, Real.log_pow]; linarith
      exact (Real.log_lt_log_iff h2r_pos (by positivity)).mp h2

/-- The Hausdorff dimension of `cantorSetEuclidean d` (`d ≥ 1`) is at least `log 2 / log 3`. -/
theorem ofReal_log_two_div_log_three_le_dimH_cantorSetEuclidean (d : ℕ) [NeZero d] :
    ENNReal.ofReal (Real.log 2 / Real.log 3) ≤ dimH (cantorSetEuclidean d) := by
  let μB : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hμB_prob : IsProbabilityMeasure μB := ⟨by
    simp only [μB, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hμB_sing (b : Bool) : μB {b} = (1 / 2 : ℝ≥0∞) := by cases b <;> simp [μB]
  let ν : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ μB)
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let fC : (ℕ → Bool) → ℝ := fun y ↦ Real.ofDigits (fun i ↦ cond (y i) (2 : Fin 3) 0)
  have hfC_meas : Measurable fC := (Real.continuous_ofDigits.comp (by fun_prop)).measurable
  let μC : Measure ℝ := ν.map fC
  have hμC_prob : IsProbabilityMeasure μC :=
    ⟨by rw [Measure.map_apply hfC_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμC_supp : μC cantorSetᶜ = 0 := by
    dsimp [μC]; rw [Measure.map_apply hfC_meas isClosed_cantorSet.measurableSet.compl]
    have hpre : fC ⁻¹' cantorSetᶜ = ∅ := by
      ext y; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact ofDigits_zero_two_sequence_mem_cantorSet fun i ↦ by cases y i <;> decide
    rw [hpre, measure_empty]
  have hμC_pos : μC cantorSet ≠ 0 := by
    have hsum := measure_add_measure_compl isClosed_cantorSet.measurableSet (μ := μC)
    rw [hμC_supp, add_zero, measure_univ] at hsum; exact hsum ▸ one_ne_zero
  let s : ℝ := Real.log 2 / Real.log 3
  have hs_pos : 0 < s := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  let C : ℝ≥0∞ := ENNReal.ofReal (2 * 2 ^ s)
  have hFrost : IsFrostmanMeasure μC s C (1 / 2 : ℝ≥0) := by
    refine isFrostmanMeasure_of_closedBall_le (by norm_num) ENNReal.ofReal_ne_top fun z r _ ↦ ?_
    rcases eq_or_lt_of_le (NNReal.coe_nonneg r) with hr0 | hr_pos
    · have hr_zero : r = 0 := NNReal.eq hr0.symm
      subst hr_zero; rw [NNReal.coe_zero, Metric.closedBall_zero]
      dsimp [μC]; rw [Measure.map_apply hfC_meas (measurableSet_singleton z)]
      have hsub : (fC ⁻¹' {z}).Subsingleton := fun x hx y hy ↦ by
        have hdig := ofDigits_zero_two_sequence_unique (fun i ↦ by cases x i <;> decide)
          (fun i ↦ by cases y i <;> decide) (hx.symm ▸ hy.symm ▸ rfl : fC x = fC y)
        ext i; have hi := congrFun hdig i
        cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at hi ⊢
      have hν_sing : ν (fC ⁻¹' {z}) = 0 := by
        rcases hsub.eq_empty_or_singleton with hempty | ⟨y₀, hy₀⟩
        · rw [hempty, measure_empty]
        · rw [hy₀]; refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
          obtain ⟨n, hn⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (1 / 2 : ℝ≥0∞) < 1)).eventually (eventually_lt_nhds hε)).exists
          have hcyl : ν ((Finset.range n : Set ℕ).pi (fun i ↦ ({y₀ i} : Set Bool))) =
              (1 / 2 : ℝ≥0∞) ^ n := by
            dsimp [ν]; rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
            simp [hμB_sing]
          calc ν {y₀} ≤ ν ((Finset.range n : Set ℕ).pi (fun i ↦ {y₀ i})) :=
                measure_mono fun y hy i _ ↦ by rw [mem_singleton_iff.mp hy]; rfl
            _ = (1 / 2 : ℝ≥0∞) ^ n := hcyl
            _ ≤ 0 + ε := by rw [zero_add]; exact hn.le
      rw [hν_sing]; exact zero_le
    · let n : ℕ :=
        if 1 / 3 ≤ 2 * (r : ℝ) then 0 else Nat.ceil (-(Real.log (2 * (r : ℝ))) / Real.log 3) - 1
      obtain ⟨hbound_pow, h2r_lt⟩ := cantor_scale_bounds hr_pos
      have hball_le : μC (Metric.closedBall z r) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        by_cases h13 : 1 / 3 ≤ 2 * (r : ℝ)
        · have hn0 : n = 0 := by dsimp [n]; split_ifs; rfl
          rw [hn0, pow_zero, ENNReal.ofReal_one]; exact prob_le_one
        · push Not at h13; have h2r_lt' := h2r_lt h13
          dsimp [μC]; rw [Measure.map_apply hfC_meas isClosed_closedBall.measurableSet]
          by_cases hne : (fC ⁻¹' Metric.closedBall z r).Nonempty
          · obtain ⟨y₀, hy₀⟩ := hne
            have hsub_cyl : fC ⁻¹' Metric.closedBall z r ⊆
                (Finset.range n : Set ℕ).pi (fun i ↦ ({y₀ i} : Set Bool)) := by
              intro y hy i hi; rw [Finset.mem_coe, Finset.mem_range] at hi; rw [mem_singleton_iff]
              by_contra hneq
              have hsep := cantor_binary_separation (x := y) (y := y₀) ⟨i, hi, hneq⟩
              have hd1 : |fC y - z| ≤ r := by simpa [Real.dist_eq] using mem_closedBall.mp hy
              have hd2 : |fC y₀ - z| ≤ r := by simpa [Real.dist_eq] using mem_closedBall.mp hy₀
              have htri : |fC y - fC y₀| ≤ 2 * (r : ℝ) := by
                have h := abs_sub_le (fC y) z (fC y₀); rw [abs_sub_comm z (fC y₀)] at h; linarith
              exact absurd (hsep.trans_lt (htri.trans_lt h2r_lt')) (lt_irrefl _)
            have hcyl : ν ((Finset.range n : Set ℕ).pi (fun i ↦ ({y₀ i} : Set Bool))) =
                ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
              dsimp [ν]; rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
              rw [ENNReal.ofReal_pow (by positivity), one_div,
                ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]; simp [hμB_sing]
            exact (measure_mono hsub_cyl).trans_eq hcyl
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
      calc μC (Metric.closedBall z r) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := hball_le
        _ ≤ ENNReal.ofReal ((2 * 2 ^ s) * (r : ℝ) ^ s) := ENNReal.ofReal_le_ofReal hbound_pow
        _ = C * (r : ℝ≥0∞) ^ s := by rw [ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg r) hs_pos.le,
            ENNReal.ofReal_coe_nnreal]
  have hcantor_dim : ENNReal.ofReal s ≤ dimH cantorSet := hFrost.ofReal_le_dimH hμC_pos
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  let emb : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ t • e₀
  have hemb : Isometry emb := Isometry.of_dist_eq fun x y ↦ by
    simp only [emb, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  rw [cantorSetEuclidean_def]; change ENNReal.ofReal s ≤ dimH (emb '' cantorSet)
  rw [hemb.dimH_image]; exact hcantor_dim

/-- Strict inequality witness for the embedded ternary Cantor set (`d ≥ 1`):
`fourierDimEuclidean (cantorSetEuclidean d) = 0 < ENNReal.ofReal (log 2 / log 3) ≤
dimH (cantorSetEuclidean d)`. -/
theorem fourierDimEuclidean_cantorSetEuclidean_lt_dimH (d : ℕ) [NeZero d] :
    fourierDimEuclidean (cantorSetEuclidean d) < dimH (cantorSetEuclidean d) :=
  calc fourierDimEuclidean (cantorSetEuclidean d) = 0 :=
        fourierDimEuclidean_cantorSetEuclidean d
    _ < ENNReal.ofReal (Real.log 2 / Real.log 3) :=
        ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))
    _ ≤ dimH (cantorSetEuclidean d) := ofReal_log_two_div_log_three_le_dimH_cantorSetEuclidean d

end Witnesses
end MeasureTheory
