/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.IntegralProbabilityMetric.Basic
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import TauCeti.Analysis.Bochner.BochnerTheorem

import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import PaperLib.Statistics.KernelMethod.MaximumMeanDiscrepancy.BoundedDifferencesMMD
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Maximum Mean Discrepancy, RKHS Duality, and Characteristic Kernels

This module develops population kernel Maximum Mean Discrepancy (MMD), RKHS unit-ball Integral
Probability Metric (IPM) duality, and characteristic scalar kernels under standard Lean axioms
(`0` `sorry`, `0` custom axioms), pairing 1-to-1:

1. **Population MMD and symmetry/Dirac API**:
   Defines `PaperLib.ProbabilityTheory.populationMMDSq` and `PaperLib.ProbabilityTheory.mmd`
   together with unapplied/pointwise unfolding, self-vanishing, nonnegativity, symmetry
   (`populationMMDSq_symm_of_posSemidef`, `mmd_comm`, `mmd_comm_of_posSemidef`), and Dirac
   point-mass formulas.
2. **Pseudometric triangle inequality, Kolmogorov identity, and RKHS unit-ball IPM duality**:
   Proves nonnegativity of `populationMMDSq` for bounded measurable positive-semidefinite kernels
   (`populationMMDSq_nonneg_of_posSemidef`), the general pseudometric triangle inequality
   (`mmd_pseudometric_triangle`), the Kolmogorov norm identity
   (`mmd_eq_norm_sub_kernelMeanEmbedding`), and dual RKHS unit-ball IPM duality
   (`mmd_eq_sSup_rkhsUnitBall`).
3. **Characteristic kernels, Bochner full-support theorem, and Gaussian RBF**:
   Defines `PaperLib.ProbabilityTheory.signedKernelQuadForm` and
   `PaperLib.ProbabilityTheory.IsCharacteristicScalarKernel` on zero-mass finite signed measures,
   proves metric definiteness `mmd k P Q = 0 ↔ P = Q` (`mmd_eq_zero_iff_of_characteristic`), the
   Bochner spectral quadratic-form identity (`signedKernelQuadForm_translationInvariant_eq`), the
   Bochner full-support criterion (`isCharacteristicScalarKernel_of_support_eq_univ`,
   `isCharacteristicScalarKernel_of_fourierInv_pos`), and characteristicity of Gaussian RBF
   kernels on nontrivial finite-dimensional real inner-product spaces
   (`isCharacteristicScalarKernel_gaussianRBF`).
4. **Non-vacuity and sharpness witnesses**:
   Provides internal Dirac separation and constant-kernel counterexample witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace FourierTransform ComplexOrder

namespace PaperLib.ProbabilityTheory

/-! ### 1. Population MMD and Basic Identities -/

section CoreDefinitions

variable {X : Type*} [MeasurableSpace X]

/-- Population squared Maximum Mean Discrepancy between measures `P` and `Q` on `X` with
respect to a scalar kernel `k : X → X → ℝ`:
`\iint k(x, x')\,dP(x')\,dP(x) + \iint k(y, y')\,dQ(y')\,dQ(y) - 2 \iint k(x, y)\,dQ(y)\,dP(x)`.
-/
@[expose] def populationMMDSq (k : X → X → ℝ) (P Q : Measure X) : ℝ :=
  (∫ x, ∫ x', k x x' ∂P ∂P) + (∫ y, ∫ y', k y y' ∂Q ∂Q) - 2 * (∫ x, ∫ y, k x y ∂Q ∂P)

/-- Unapplied definitional unfolding of `PaperLib.ProbabilityTheory.populationMMDSq`. -/
theorem populationMMDSq_def (k : X → X → ℝ) :
    populationMMDSq k = fun P Q ↦
      (∫ x, ∫ x', k x x' ∂P ∂P) + (∫ y, ∫ y', k y y' ∂Q ∂Q) - 2 * (∫ x, ∫ y, k x y ∂Q ∂P) := rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.populationMMDSq`. -/
@[grind =] theorem populationMMDSq_apply (k : X → X → ℝ) (P Q : Measure X) :
    populationMMDSq k P Q =
      (∫ x, ∫ x', k x x' ∂P ∂P) + (∫ y, ∫ y', k y y' ∂Q ∂Q) - 2 * (∫ x, ∫ y, k x y ∂Q ∂P) := rfl

/-- Population squared MMD between any measure and itself vanishes identically. -/
@[simp, grind =] theorem populationMMDSq_self (k : X → X → ℝ) (P : Measure X) :
    populationMMDSq k P P = 0 := by
  rw [populationMMDSq_apply]; ring

private lemma integrable_uncurry_of_bounded {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Integrable (Function.uncurry k) (P.prod Q) :=
  Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun p ↦ hbdd p.1 p.2)

private lemma integral_swap_of_symm {k : X → X → ℝ} (P Q : Measure X) [SFinite P] [SFinite Q]
    (hsymm : ∀ x y, k x y = k y x) (hint : Integrable (Function.uncurry k) (P.prod Q)) :
    (∫ x, ∫ y, k x y ∂Q ∂P) = ∫ y, ∫ x, k y x ∂P ∂Q := by
  rw [integral_integral_swap hint]
  exact integral_congr_ae (ae_of_all Q fun y ↦ integral_congr_ae (ae_of_all P fun x ↦ hsymm x y))

/-- Symmetry of `populationMMDSq` in its measure arguments for symmetric `(P.prod Q)`-integrable
kernels. -/
theorem populationMMDSq_symm {k : X → X → ℝ} {P Q : Measure X} [SFinite P] [SFinite Q]
    (hsymm : ∀ x y, k x y = k y x) (hint : Integrable (Function.uncurry k) (P.prod Q)) :
    populationMMDSq k P Q = populationMMDSq k Q P := by
  rw [populationMMDSq_apply, populationMMDSq_apply, integral_swap_of_symm P Q hsymm hint]; ring

/-- Closed-form population squared MMD between two Dirac point masses. -/
theorem populationMMDSq_dirac_dirac [MeasurableSingletonClass X] (k : X → X → ℝ) (x y : X) :
    populationMMDSq k (Measure.dirac x) (Measure.dirac y) = k x x + k y y - 2 * k x y := by
  rw [populationMMDSq_apply]; simp

/-- Symmetry of `PaperLib.ProbabilityTheory.populationMMDSq` for bounded measurable
positive-semidefinite kernels on finite measures. -/
theorem populationMMDSq_symm_of_posSemidef {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    populationMMDSq k P Q = populationMMDSq k Q P :=
  populationMMDSq_symm (fun x y ↦ hk.isHermitian.apply y x)
    (integrable_uncurry_of_bounded hmeas hbdd P Q)

/-- Unsquared Maximum Mean Discrepancy `mmd k P Q = Real.sqrt (populationMMDSq k P Q)`. -/
@[expose] def mmd (k : X → X → ℝ) (P Q : Measure X) : ℝ :=
  Real.sqrt (populationMMDSq k P Q)

/-- Unapplied definitional unfolding of `PaperLib.ProbabilityTheory.mmd`. -/
theorem mmd_def (k : X → X → ℝ) :
    mmd k = fun P Q ↦ Real.sqrt (populationMMDSq k P Q) := rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.mmd k P Q`. -/
@[grind =] theorem mmd_apply (k : X → X → ℝ) (P Q : Measure X) :
    mmd k P Q = Real.sqrt (populationMMDSq k P Q) := rfl

/-- Maximum Mean Discrepancy between any measure and itself vanishes identically. -/
@[simp, grind =] theorem mmd_self (k : X → X → ℝ) (P : Measure X) : mmd k P P = 0 := by
  rw [mmd_apply, populationMMDSq_self, Real.sqrt_zero]

/-- Nonnegativity of `mmd k P Q` for all kernels and measures. -/
theorem mmd_nonneg (k : X → X → ℝ) (P Q : Measure X) : 0 ≤ mmd k P Q := Real.sqrt_nonneg _

/-- Symmetry of `mmd` in its measure arguments for symmetric `P.prod Q`-integrable kernels. -/
theorem mmd_comm {k : X → X → ℝ} {P Q : Measure X} [SFinite P] [SFinite Q]
    (hsymm : ∀ x y, k x y = k y x) (hint : Integrable (Function.uncurry k) (P.prod Q)) :
    mmd k P Q = mmd k Q P := by
  rw [mmd_apply, mmd_apply, populationMMDSq_symm hsymm hint]

/-- Symmetry of `mmd` for bounded measurable positive-semidefinite kernels on finite measures. -/
theorem mmd_comm_of_posSemidef {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] : mmd k P Q = mmd k Q P := by
  rw [mmd_apply, mmd_apply, populationMMDSq_symm_of_posSemidef hk hmeas hbdd P Q]

/-- Exact formula for `mmd` between two Dirac point masses. -/
theorem mmd_dirac_dirac [MeasurableSingletonClass X] (k : X → X → ℝ) (x y : X) :
    mmd k (Measure.dirac x) (Measure.dirac y) = Real.sqrt (k x x + k y y - 2 * k x y) := by
  rw [mmd_apply, populationMMDSq_dirac_dirac]

end CoreDefinitions

/-! ### 2. Nonnegativity, Pseudometric Triangle Inequality, and RKHS IPM Duality -/

section PopulationPseudometric

variable {X : Type*} [MeasurableSpace X]

private def normProbMeasure (P : Measure X) (x₀ : X) : Measure X :=
  @ite (Measure X) (P = 0) (Classical.propDecidable _) (Measure.dirac x₀) ((P Set.univ)⁻¹ • P)

private lemma isProbabilityMeasure_normProbMeasure (P : Measure X) [IsFiniteMeasure P] (x₀ : X) :
    IsProbabilityMeasure (normProbMeasure P x₀) := by
  rcases Classical.em (P = 0) with hP | hP
  · simp only [normProbMeasure, hP, ↓reduceIte]; exact Measure.dirac.isProbabilityMeasure
  · rw [normProbMeasure, ite_eq_right hP]
    exact ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
      (mt Measure.measure_univ_eq_zero.mp hP) (measure_ne_top P Set.univ)]⟩

private lemma integral_eq_measureReal_mul_normProbMeasure (P : Measure X) [IsFiniteMeasure P]
    (x₀ : X) (f : X → ℝ) :
    (∫ x, f x ∂P) = P.real Set.univ * ∫ x, f x ∂(normProbMeasure P x₀) := by
  rcases Classical.em (P = 0) with hP | hP
  · subst hP; simp
  · rw [normProbMeasure, ite_eq_right hP, integral_smul_measure,
      ENNReal.toReal_inv, measureReal_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀
      (ENNReal.toReal_ne_zero.mpr ⟨mt Measure.measure_univ_eq_zero.mp hP, measure_ne_top P _⟩),
      one_mul]

private def scaledEmpiricalMMDGen {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (a b : ℝ) {m n : ℕ} (ξ : Fin m → X) (η : Fin n → X) : ℝ :=
  ‖a • sampleFeatureMean hk ξ - b • sampleFeatureMean hk η‖

omit [MeasurableSpace X] in
private lemma norm_kolmogorovFeature_sub_le_two_sqrt {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C) (u v : X) :
    ‖hk.kolmogorovFeature u - hk.kolmogorovFeature v‖ ≤ 2 * Real.sqrt C :=
  (norm_sub_le _ _).trans ((add_le_add
    (norm_kolmogorovFeature_le_sqrt hk (le_trans (le_abs_self _) (hbdd u u)))
    (norm_kolmogorovFeature_le_sqrt hk (le_trans (le_abs_self _) (hbdd v v)))).trans_eq
    (by ring))

private lemma double_integral_normProbMeasure (f : X → X → ℝ) (P Q P₁ Q₁ : Measure X)
    (hP : ∀ g : X → ℝ, (∫ x, g x ∂P) = P.real Set.univ * ∫ x, g x ∂P₁)
    (hQ : ∀ g : X → ℝ, (∫ y, g y ∂Q) = Q.real Set.univ * ∫ y, g y ∂Q₁) :
    (∫ x, ∫ y, f x y ∂Q ∂P) = (P.real Set.univ * Q.real Set.univ) * ∫ x, ∫ y, f x y ∂Q₁ ∂P₁ := by
  have hi : ∀ x : X, (∫ y, f x y ∂Q) = Q.real Set.univ * ∫ y, f x y ∂Q₁ := fun x ↦ hQ (f x)
  simp_rw [hi, integral_const_mul]; rw [hP (fun x ↦ ∫ y, f x y ∂Q₁)]; ring

private lemma integral_scaledEmpiricalMMDGen_sq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (a b : ℝ) (P₁ Q₁ : Measure X) [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁] (n : ℕ) :
    (∫ p : (Fin (n + 1) → X) × (Fin (n + 1) → X), (scaledEmpiricalMMDGen hk a b p.1 p.2) ^ 2
        ∂((Measure.pi fun _ : Fin (n + 1) ↦ P₁).prod (Measure.pi fun _ : Fin (n + 1) ↦ Q₁))) =
      (a ^ 2 * (∫ x, ∫ x', k x x' ∂P₁ ∂P₁) + b ^ 2 * (∫ y, ∫ y', k y y' ∂Q₁ ∂Q₁) -
        2 * a * b * (∫ x, ∫ y, k x y ∂Q₁ ∂P₁)) +
      (1 / ((n : ℝ) + 1)) * (a ^ 2 * ((∫ x, k x x ∂P₁) - (∫ x, ∫ x', k x x' ∂P₁ ∂P₁)) +
        b ^ 2 * ((∫ y, k y y ∂Q₁) - (∫ y, ∫ y', k y y' ∂Q₁ ∂Q₁))) := by
  set π := (Measure.pi fun _ : Fin (n + 1) ↦ P₁).prod (Measure.pi fun _ : Fin (n + 1) ↦ Q₁)
  let S₁ : (Fin (n + 1) → X) × (Fin (n + 1) → X) → ℝ := fun p ↦ ∑ i, ∑ j, k (p.1 i) (p.1 j)
  let S₂ : (Fin (n + 1) → X) × (Fin (n + 1) → X) → ℝ := fun p ↦ ∑ i, ∑ j, k (p.2 i) (p.2 j)
  let S₃ : (Fin (n + 1) → X) × (Fin (n + 1) → X) → ℝ := fun p ↦ ∑ i, ∑ j, k (p.1 i) (p.2 j)
  have hi1 : Integrable S₁ π := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_prod_pi_fst hmeas hbdd P₁ Q₁ _ _ i j
  have hi2 : Integrable S₂ π := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_prod_pi_snd hmeas hbdd P₁ Q₁ _ _ i j
  have hi3 : Integrable S₃ π := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_prod_pi_cross hmeas hbdd P₁ Q₁ _ _ i j
  set c₁ := a ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹
  set c₂ := b ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹
  set c₃ := 2 * a * b * (((n : ℝ) + 1) * ((n : ℝ) + 1))⁻¹
  have hexp : (fun p ↦ (scaledEmpiricalMMDGen hk a b p.1 p.2) ^ 2) =
      fun p ↦ c₁ * S₁ p + c₂ * S₂ p - c₃ * S₃ p := by
    ext p; dsimp only [scaledEmpiricalMMDGen, S₁, S₂, S₃, c₁, c₂, c₃]
    rw [norm_smul_sampleFeatureMean_sub_sq hk a b p.1 p.2, Nat.cast_add, Nat.cast_one]
  have hn1 : 1 ≤ n + 1 := Nat.add_pos_right n zero_lt_one
  have hv1 := integral_prod_pi_fst_sum hmeas hbdd P₁ Q₁ (m := n + 1) (n := n + 1) hn1
  have hv2 := integral_prod_pi_snd_sum hmeas hbdd P₁ Q₁ (m := n + 1) (n := n + 1) hn1
  have hv3 := integral_prod_pi_cross_sum hmeas hbdd P₁ Q₁ hn1 hn1
  simp only [Nat.cast_add, Nat.cast_one] at hv1 hv2 hv3
  have hadd_s : Integrable (fun p ↦ c₁ * S₁ p + c₂ * S₂ p) π :=
    (hi1.const_mul c₁).add (hi2.const_mul c₂)
  rw [hexp, integral_sub hadd_s (hi3.const_mul c₃),
    integral_add (hi1.const_mul c₁) (hi2.const_mul c₂), integral_const_mul,
    integral_const_mul, integral_const_mul]
  dsimp only [c₁, c₂, c₃, S₁, S₂, S₃]
  rw [mul_assoc (a ^ 2), hv1, mul_assoc (b ^ 2), hv2, mul_assoc (2 * a * b), hv3, one_div]; ring

private lemma tendsto_integral_scaledEmpiricalMMDGen {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hC0 : 0 ≤ C) (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q P₁ Q₁ : Measure X) [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    (hP : ∀ f : X → ℝ, (∫ x, f x ∂P) = P.real Set.univ * ∫ x, f x ∂P₁)
    (hQ : ∀ f : X → ℝ, (∫ y, f y ∂Q) = Q.real Set.univ * ∫ y, f y ∂Q₁) :
    Tendsto (fun n : ℕ ↦ ∫ p : (Fin (n + 1) → X) × (Fin (n + 1) → X),
      (scaledEmpiricalMMDGen hk (P.real Set.univ) (Q.real Set.univ) p.1 p.2) ^ 2
        ∂((Measure.pi fun _ : Fin (n + 1) ↦ P₁).prod (Measure.pi fun _ : Fin (n + 1) ↦ Q₁)))
      atTop (𝓝 (populationMMDSq k P Q)) ∧
    Tendsto (fun n : ℕ ↦ ∫ p : (Fin (n + 1) → X) × (Fin (n + 1) → X),
      scaledEmpiricalMMDGen hk (P.real Set.univ) (Q.real Set.univ) p.1 p.2
        ∂((Measure.pi fun _ : Fin (n + 1) ↦ P₁).prod (Measure.pi fun _ : Fin (n + 1) ↦ Q₁)))
      atTop (𝓝 (mmd k P Q)) := by
  set a : ℝ := P.real Set.univ
  set b : ℝ := Q.real Set.univ
  let g : ∀ n : ℕ, (Fin (n + 1) → X) × (Fin (n + 1) → X) → ℝ :=
    fun n p ↦ scaledEmpiricalMMDGen hk a b p.1 p.2
  let π : ∀ n : ℕ, Measure ((Fin (n + 1) → X) × (Fin (n + 1) → X)) :=
    fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ P₁).prod (Measure.pi fun _ : Fin (n + 1) ↦ Q₁)
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    measurable_norm_smul_sampleFeatureMean_sub hk hmeas a b (n + 1) (n + 1)
  have hg_sq_tend : Tendsto (fun n : ℕ ↦ ∫ p, (g n p) ^ 2 ∂(π n)) atTop
      (𝓝 (populationMMDSq k P Q)) := by
    have hI11 := double_integral_normProbMeasure k P P P₁ P₁ hP hP
    have hI22 := double_integral_normProbMeasure k Q Q Q₁ Q₁ hQ hQ
    have hI12 := double_integral_normProbMeasure k P Q P₁ Q₁ hP hQ
    set B₁ : ℝ := (∫ x, k x x ∂P₁) - (∫ x, ∫ x', k x x' ∂P₁ ∂P₁)
    set B₂ : ℝ := (∫ y, k y y ∂Q₁) - (∫ y, ∫ y', k y y' ∂Q₁ ∂Q₁)
    have hsq_eq : ∀ n : ℕ, (∫ p, (g n p) ^ 2 ∂(π n)) =
        populationMMDSq k P Q + (1 / ((n : ℝ) + 1)) * (a ^ 2 * B₁ + b ^ 2 * B₂) := fun n ↦ by
      rw [integral_scaledEmpiricalMMDGen_sq hk hmeas hbdd a b P₁ Q₁ n,
        populationMMDSq_apply, hI11, hI22, hI12]; ring
    have h1 := (tendsto_const_nhds (x := populationMMDSq k P Q)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (a ^ 2 * B₁ + b ^ 2 * B₂))
    rw [zero_mul, add_zero] at h1
    exact h1.congr fun n ↦ (hsq_eq n).symm
  refine ⟨hg_sq_tend, ?_⟩
  have hbd : ∀ n : ℕ, HasBoundedDifferencesMMD
      (fun z : Fin (n + 1) ⊕ Fin (n + 1) → X ↦
        scaledEmpiricalMMDGen hk a b (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j)))
      (Sum.elim (fun _ ↦ a * (2 * Real.sqrt C) / ((n + 1 : ℕ) : ℝ))
        (fun _ ↦ b * (2 * Real.sqrt C) / ((n + 1 : ℕ) : ℝ))) := fun n ↦
    hasBoundedDifferencesMMD_norm_smul_sampleFeatureMean_sub hk
      (norm_kolmogorovFeature_sub_le_two_sqrt hk hbdd)
      (@measureReal_nonneg _ _ P Set.univ) (@measureReal_nonneg _ _ Q Set.univ)
      (Nat.add_pos_right n zero_lt_one) (Nat.add_pos_right n zero_lt_one)
  have hvar_tend : Tendsto (fun n : ℕ ↦ Var[g n; π n]) atTop (𝓝 0) := by
    have hvar_le : ∀ n : ℕ, Var[g n; π n] ≤ (a ^ 2 + b ^ 2) * C / ((n : ℝ) + 1) := fun n ↦ by
      refine (variance_prod_pi_le_of_boundedDifferencesMMD P₁ Q₁
        (fun ξ η ↦ scaledEmpiricalMMDGen hk a b ξ η) (hg_meas n) (hbd n)).trans_eq ?_
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      simp only [div_pow, mul_pow, Real.sq_sqrt hC0]
      field_simp [hn0]; ring
    have hbt : Tendsto (fun n : ℕ ↦ (a ^ 2 + b ^ 2) * C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_const_nhds (x := (a ^ 2 + b ^ 2) * C)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbt
      (fun n ↦ variance_nonneg _ _) hvar_le
  have hmean_sq_tend :
      Tendsto (fun n : ℕ ↦ (∫ p, g n p ∂(π n)) ^ 2) atTop (𝓝 (populationMMDSq k P Q)) := by
    have hsub : ∀ n : ℕ, (∫ p, g n p ∂(π n)) ^ 2 = (∫ p, (g n p) ^ 2 ∂(π n)) - Var[g n; π n] := by
      intro n
      have hlp := memLp_prod_pi_of_boundedDifferencesMMD P₁ Q₁
        (fun ξ η ↦ scaledEmpiricalMMDGen hk a b ξ η) (hg_meas n) (hbd n)
      rw [variance_eq_sub hlp]; simp only [Pi.pow_apply]; ring
    simpa using (hg_sq_tend.sub hvar_tend).congr fun n ↦ (hsub n).symm
  rw [mmd_apply]
  exact (hmean_sq_tend.sqrt).congr fun n ↦ Real.sqrt_sq (integral_nonneg fun p ↦ norm_nonneg _)

/-- **Nonnegativity of `PaperLib.ProbabilityTheory.populationMMDSq` for bounded measurable
positive-semidefinite kernels**. -/
theorem populationMMDSq_nonneg_of_posSemidef {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    0 ≤ populationMMDSq k P Q := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · simp [Subsingleton.elim P 0, Subsingleton.elim Q 0]
  · have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hbdd x₀ x₀)
    have : IsProbabilityMeasure (normProbMeasure P x₀) := isProbabilityMeasure_normProbMeasure P x₀
    have : IsProbabilityMeasure (normProbMeasure Q x₀) := isProbabilityMeasure_normProbMeasure Q x₀
    have htend := (tendsto_integral_scaledEmpiricalMMDGen hk hmeas hC0 hbdd P Q
      (normProbMeasure P x₀) (normProbMeasure Q x₀)
      (integral_eq_measureReal_mul_normProbMeasure P x₀)
      (integral_eq_measureReal_mul_normProbMeasure Q x₀)).1
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ integral_nonneg fun p ↦ sq_nonneg _)

/-- Squaring `mmd k P Q` recovers `PaperLib.ProbabilityTheory.populationMMDSq k P Q` for bounded
measurable positive-semidefinite kernels. -/
theorem mmd_sq_of_posSemidef {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    mmd k P Q ^ 2 = populationMMDSq k P Q := by
  rw [mmd_apply, Real.sq_sqrt (populationMMDSq_nonneg_of_posSemidef hk hmeas hbdd P Q)]

private lemma integral_prod3_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {f₁ : α → γ → ℝ} {f₂ : α → β → ℝ} {f₃ : β → γ → ℝ}
    (hm₁ : Measurable (Function.uncurry f₁)) (hm₂ : Measurable (Function.uncurry f₂))
    (hm₃ : Measurable (Function.uncurry f₃)) {B : ℝ}
    (hb₁ : ∀ x z, |f₁ x z| ≤ B) (hb₂ : ∀ x y, |f₂ x y| ≤ B) (hb₃ : ∀ y z, |f₃ y z| ≤ B)
    (hpt : ∀ x y z, f₁ x z ≤ f₂ x y + f₃ y z) :
    (∫ p : α × γ, f₁ p.1 p.2 ∂(μ.prod ρ)) ≤
      (∫ p : α × β, f₂ p.1 p.2 ∂(μ.prod ν)) + (∫ p : β × γ, f₃ p.1 p.2 ∂(ν.prod ρ)) := by
  set π := μ.prod (ν.prod ρ)
  have hg₁ : Integrable (fun q : α × (β × γ) ↦ f₁ q.1 q.2.2) π :=
    Integrable.of_bound (hm₁.comp ((measurable_fst (α := α)).prodMk
      ((measurable_snd (β := γ)).comp (measurable_snd (β := β × γ))))).aestronglyMeasurable
      B (ae_of_all _ fun q ↦ hb₁ _ _)
  have hg₂ : Integrable (fun q : α × (β × γ) ↦ f₂ q.1 q.2.1) π :=
    Integrable.of_bound (hm₂.comp ((measurable_fst (α := α)).prodMk
      ((measurable_fst (α := β)).comp (measurable_snd (β := β × γ))))).aestronglyMeasurable
      B (ae_of_all _ fun q ↦ hb₂ _ _)
  have hg₃ : Integrable (fun q : α × (β × γ) ↦ f₃ q.2.1 q.2.2) π :=
    Integrable.of_bound (hm₃.comp (((measurable_fst (α := β)).comp
      (measurable_snd (β := β × γ))).prodMk ((measurable_snd (β := γ)).comp
      (measurable_snd (β := β × γ))))).aestronglyMeasurable B (ae_of_all _ fun q ↦ hb₃ _ _)
  have hmono := (integral_mono hg₁ (hg₂.add hg₃) fun q ↦ hpt q.1 q.2.1 q.2.2).trans_eq
    (integral_add hg₂ hg₃)
  have e₁ : (∫ q, f₁ q.1 q.2.2 ∂π) = ∫ p : α × γ, f₁ p.1 p.2 ∂(μ.prod ρ) := by
    rw [integral_prod _ hg₁]
    have hi : ∀ x, (∫ yz : β × γ, f₁ x yz.2 ∂(ν.prod ρ)) = ∫ z, f₁ x z ∂ρ := fun x ↦ by
      have hi' : Integrable (fun yz : β × γ ↦ f₁ x yz.2) (ν.prod ρ) :=
        Integrable.of_bound (hm₁.comp (measurable_const.prodMk
          (measurable_snd (β := γ)))).aestronglyMeasurable B (ae_of_all _ fun yz ↦ hb₁ x yz.2)
      rw [integral_prod_symm _ hi']
      simp_rw [integral_const, probReal_univ, one_smul]
    simp_rw [hi]
    exact (integral_prod _ (Integrable.of_bound hm₁.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ hb₁ p.1 p.2))).symm
  have e₂ : (∫ q, f₂ q.1 q.2.1 ∂π) = ∫ p : α × β, f₂ p.1 p.2 ∂(μ.prod ν) := by
    rw [integral_prod _ hg₂]
    have hi : ∀ x, (∫ yz : β × γ, f₂ x yz.1 ∂(ν.prod ρ)) = ∫ y, f₂ x y ∂ν := fun x ↦ by
      have hi' : Integrable (fun yz : β × γ ↦ f₂ x yz.1) (ν.prod ρ) :=
        Integrable.of_bound (hm₂.comp (measurable_const.prodMk
          (measurable_fst (α := β)))).aestronglyMeasurable B (ae_of_all _ fun yz ↦ hb₂ x yz.1)
      rw [integral_prod _ hi']
      simp_rw [integral_const, probReal_univ, one_smul]
    simp_rw [hi]
    exact (integral_prod _ (Integrable.of_bound hm₂.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ hb₂ p.1 p.2))).symm
  have e₃ : (∫ q, f₃ q.2.1 q.2.2 ∂π) = ∫ p : β × γ, f₃ p.1 p.2 ∂(ν.prod ρ) := by
    rw [integral_prod_symm _ hg₃]
    simp_rw [integral_const, probReal_univ, one_smul]
  linarith [hmono, e₁, e₂, e₃]

omit [MeasurableSpace X] in
private lemma abs_scaledEmpiricalMMDGen_le {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C) {a b B : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haB : (a + b) * Real.sqrt C ≤ B) {n : ℕ} (ξ η : Fin n → X) :
    |scaledEmpiricalMMDGen hk a b ξ η| ≤ B := by
  dsimp only [scaledEmpiricalMMDGen]; rw [abs_of_nonneg (norm_nonneg _)]
  have h1 := norm_sampleFeatureMean_le hk (fun x ↦ le_trans (le_abs_self _) (hbdd x x)) ξ
  have h2 := norm_sampleFeatureMean_le hk (fun x ↦ le_trans (le_abs_self _) (hbdd x x)) η
  calc ‖a • sampleFeatureMean hk ξ - b • sampleFeatureMean hk η‖
      ≤ ‖a • sampleFeatureMean hk ξ‖ + ‖b • sampleFeatureMean hk η‖ := norm_sub_le _ _
    _ = a * ‖sampleFeatureMean hk ξ‖ + b * ‖sampleFeatureMean hk η‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0]
    _ ≤ a * Real.sqrt C + b * Real.sqrt C :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha0) (mul_le_mul_of_nonneg_left h2 hb0)
    _ = (a + b) * Real.sqrt C := by ring
    _ ≤ B := haB

/-- **Pseudometric triangle inequality for MMD on general measurable spaces**. -/
theorem mmd_pseudometric_triangle {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q R : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] :
    mmd k P R ≤ mmd k P Q + mmd k Q R := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · simp [Subsingleton.elim P 0, Subsingleton.elim Q 0, Subsingleton.elim R 0]
  · have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hbdd x₀ x₀)
    let P₁ := normProbMeasure P x₀
    let Q₁ := normProbMeasure Q x₀
    let R₁ := normProbMeasure R x₀
    have : IsProbabilityMeasure P₁ := isProbabilityMeasure_normProbMeasure P x₀
    have : IsProbabilityMeasure Q₁ := isProbabilityMeasure_normProbMeasure Q x₀
    have : IsProbabilityMeasure R₁ := isProbabilityMeasure_normProbMeasure R x₀
    have hPR := (tendsto_integral_scaledEmpiricalMMDGen hk hmeas hC0 hbdd P R P₁ R₁
      (integral_eq_measureReal_mul_normProbMeasure P x₀)
      (integral_eq_measureReal_mul_normProbMeasure R x₀)).2
    have hPQ := (tendsto_integral_scaledEmpiricalMMDGen hk hmeas hC0 hbdd P Q P₁ Q₁
      (integral_eq_measureReal_mul_normProbMeasure P x₀)
      (integral_eq_measureReal_mul_normProbMeasure Q x₀)).2
    have hQR := (tendsto_integral_scaledEmpiricalMMDGen hk hmeas hC0 hbdd Q R Q₁ R₁
      (integral_eq_measureReal_mul_normProbMeasure Q x₀)
      (integral_eq_measureReal_mul_normProbMeasure R x₀)).2
    have hle : ∀ n : ℕ,
        (∫ p : (Fin (n + 1) → X) × (Fin (n + 1) → X),
          scaledEmpiricalMMDGen hk (P.real Set.univ) (R.real Set.univ) p.1 p.2
            ∂((Measure.pi fun _ : Fin (n + 1) ↦ P₁).prod (Measure.pi fun _ : Fin (n + 1) ↦ R₁))) ≤
        (∫ p : (Fin (n + 1) → X) × (Fin (n + 1) → X),
          scaledEmpiricalMMDGen hk (P.real Set.univ) (Q.real Set.univ) p.1 p.2
            ∂((Measure.pi fun _ : Fin (n + 1) ↦ P₁).prod (Measure.pi fun _ : Fin (n + 1) ↦ Q₁))) +
        (∫ p : (Fin (n + 1) → X) × (Fin (n + 1) → X),
          scaledEmpiricalMMDGen hk (Q.real Set.univ) (R.real Set.univ) p.1 p.2
            ∂((Measure.pi fun _ : Fin (n + 1) ↦ Q₁).prod (Measure.pi fun _ : Fin (n + 1) ↦
              R₁))) := fun n ↦ by
      set B : ℝ := (P.real Set.univ + Q.real Set.univ + R.real Set.univ) * Real.sqrt C
      have hPR_B : (P.real Set.univ + R.real Set.univ) * Real.sqrt C ≤ B :=
        mul_le_mul_of_nonneg_right (by
          change P.real Set.univ + R.real Set.univ ≤
            P.real Set.univ + Q.real Set.univ + R.real Set.univ
          linarith [measureReal_nonneg (μ := Q) (s := Set.univ)]) (Real.sqrt_nonneg C)
      have hPQ_B : (P.real Set.univ + Q.real Set.univ) * Real.sqrt C ≤ B :=
        mul_le_mul_of_nonneg_right (by
          change P.real Set.univ + Q.real Set.univ ≤
            P.real Set.univ + Q.real Set.univ + R.real Set.univ
          linarith [measureReal_nonneg (μ := R) (s := Set.univ)]) (Real.sqrt_nonneg C)
      have hQR_B : (Q.real Set.univ + R.real Set.univ) * Real.sqrt C ≤ B :=
        mul_le_mul_of_nonneg_right (by
          change Q.real Set.univ + R.real Set.univ ≤
            P.real Set.univ + Q.real Set.univ + R.real Set.univ
          linarith [measureReal_nonneg (μ := P) (s := Set.univ)]) (Real.sqrt_nonneg C)
      refine integral_prod3_le (Measure.pi fun _ ↦ P₁) (Measure.pi fun _ ↦ Q₁)
        (Measure.pi fun _ ↦ R₁)
        (measurable_norm_smul_sampleFeatureMean_sub hk hmeas _ _ (n + 1) (n + 1))
        (measurable_norm_smul_sampleFeatureMean_sub hk hmeas _ _ (n + 1) (n + 1))
        (measurable_norm_smul_sampleFeatureMean_sub hk hmeas _ _ (n + 1) (n + 1))
        (abs_scaledEmpiricalMMDGen_le hk hbdd
          (measureReal_nonneg (μ := P) (s := Set.univ))
          (measureReal_nonneg (μ := R) (s := Set.univ)) hPR_B)
        (abs_scaledEmpiricalMMDGen_le hk hbdd
          (measureReal_nonneg (μ := P) (s := Set.univ))
          (measureReal_nonneg (μ := Q) (s := Set.univ)) hPQ_B)
        (abs_scaledEmpiricalMMDGen_le hk hbdd
          (measureReal_nonneg (μ := Q) (s := Set.univ))
          (measureReal_nonneg (μ := R) (s := Set.univ)) hQR_B)
        (fun ξ η ζ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _)
    exact le_of_tendsto_of_tendsto hPR (hPQ.add hQR) (Eventually.of_forall hle)

private lemma measurable_uncurry_of_stronglyMeasurable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : X → E} (hsm : StronglyMeasurable φ) {k : X → X → ℝ}
    (hk : ∀ x y, ⟪φ x, φ y⟫_ℝ = k x y) : Measurable (Function.uncurry k) := by
  rcases hsm with ⟨s, hs⟩
  have hm : ∀ n : ℕ, Measurable (fun p : X × X ↦ ⟪s n p.1, s n p.2⟫_ℝ) := fun n ↦ by
    have heq : (fun p : X × X ↦ ⟪s n p.1, s n p.2⟫_ℝ) =
        fun p ↦ ∑ u ∈ (s n).range, ∑ v ∈ (s n).range,
          (Set.indicator (s n ⁻¹' {u}) (fun _ ↦ (1 : ℝ)) p.1 *
           Set.indicator (s n ⁻¹' {v}) (fun _ ↦ (1 : ℝ)) p.2) * ⟪u, v⟫_ℝ := by
      ext p
      have hrep (x : X) : s n x = ∑ u ∈ (s n).range, Set.indicator (s n ⁻¹' {u}) (fun _ ↦ u) x := by
        rw [Finset.sum_eq_single (s n x)]
        · simp
        · intro u _ hu; rw [Set.indicator_of_notMem (fun (h : s n x = u) ↦ hu h.symm)]
        · intro h; exact absurd (SimpleFunc.mem_range_self (s n) x) h
      conv_lhs => rw [hrep p.1, hrep p.2, sum_inner]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hu : s n p.1 = u <;> by_cases hv : s n p.2 = v <;> simp [hu, hv]
    rw [heq]
    exact Finset.measurable_sum _ fun u _ ↦ Finset.measurable_sum _ fun v _ ↦
      (((measurable_const.indicator ((s n).measurableSet_preimage {u})).comp
        (measurable_fst (α := X))).mul ((measurable_const.indicator
        ((s n).measurableSet_preimage {v})).comp (measurable_snd (β := X)))).mul_const _
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hp : Tendsto (fun n ↦ (s n p.1, s n p.2)) atTop (𝓝 (φ p.1, φ p.2)) := by
    rw [nhds_prod_eq]; exact (hs p.1).prodMk (hs p.2)
  have hcomp : Tendsto (fun n ↦ ⟪s n p.1, s n p.2⟫_ℝ) atTop (𝓝 ⟪φ p.1, φ p.2⟫_ℝ) :=
    (continuous_inner (𝕜 := ℝ) (E := E)).continuousAt.tendsto.comp hp
  simpa only [Function.uncurry, hk p.1 p.2] using hcomp

private lemma double_integral_symm_eq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (∫ y, ∫ x, k x y ∂P ∂Q) = ∫ x, ∫ y, k x y ∂Q ∂P := by
  rw [integral_swap_of_symm P Q (fun x y ↦ by simpa using hk.isHermitian.apply y x)
    (integrable_uncurry_of_bounded hmeas hbdd P Q)]
  exact integral_congr_ae (ae_of_all Q fun y ↦ integral_congr_ae (ae_of_all P fun x ↦ by
    simpa using hk.isHermitian.apply y x))

/-- **Kolmogorov Hilbert-space norm identity for MMD**. -/
theorem mmd_eq_norm_sub_kernelMeanEmbedding {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hsm : StronglyMeasurable hk.kolmogorovFeature) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    mmd k P Q = ‖hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q‖ := by
  have hmeas := measurable_uncurry_of_stronglyMeasurable_inner hsm hk.inner_kolmogorovFeature
  have hdiag : ∀ x, k x x ≤ C := fun x ↦ le_trans (le_abs_self _) (hbdd x x)
  have hP := integrable_kolmogorovFeature_of_stronglyMeasurable_of_le hk hsm hdiag P
  have hQ := integrable_kolmogorovFeature_of_stronglyMeasurable_of_le hk hsm hdiag Q
  have hsq : ‖hk.kernelMeanEmbedding P - hk.kernelMeanEmbedding Q‖ ^ 2 =
      populationMMDSq k P Q := by
    rw [hk.norm_kernelMeanEmbedding_sub_sq hP hQ, populationMMDSq_apply,
      double_integral_symm_eq hk hmeas hbdd P P, double_integral_symm_eq hk hmeas hbdd P Q,
      double_integral_symm_eq hk hmeas hbdd Q Q]
    ring
  rw [mmd_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

omit [MeasurableSpace X] in
private lemma posSemidef_of_scalar_rkhs_kernel_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y, RKHS.kernel H x y 1 = k x y) : Matrix.PosSemidef k := by
  have hinner : ∀ x y : X, ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = k x y := fun x y ↦ by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, RKHS.kerFun_apply, hker]
  refine ⟨Matrix.IsHermitian.ext fun x y ↦ ?_, fun v ↦ ?_⟩
  · simp only [star_trivial, ← hinner]; exact real_inner_comm _ _
  · have hsum : (v.sum fun x vx ↦ v.sum fun y vy ↦ star vx * k x y * vy) =
        ‖v.sum fun x vx ↦ vx • RKHS.kerFun H x 1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Finsupp.sum_inner]
      refine Finsupp.sum_congr fun x _ ↦ ?_
      rw [Finsupp.inner_sum]
      refine Finsupp.sum_congr fun y _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, hinner]
      simp only [star_trivial]; ring
    rw [hsum]; exact sq_nonneg _

/-- **Dual unit-ball IPM representation in any scalar RKHS**. -/
theorem mmd_eq_sSup_rkhsUnitBall_of_rkhs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y, RKHS.kernel H x y 1 = k x y)
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    mmd k P Q =
      sSup {r : ℝ | ∃ g ∈ MeasureTheory.rkhsUnitBall (X := X) (H := H),
        r = |∫ x, g x ∂P - ∫ y, g y ∂Q|} := by
  have hk : Matrix.PosSemidef k := posSemidef_of_scalar_rkhs_kernel_eq hker
  have hint_feat : ∀ μ : Measure X, [IsFiniteMeasure μ] → Integrable (RKHS.featureMap H) μ := by
    intro μ _
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · rw [Subsingleton.elim μ 0]; exact integrable_zero_measure
    · refine Integrable.of_bound hsm.aestronglyMeasurable (Real.sqrt C) (ae_of_all _ fun x ↦ ?_)
      have hsq : ‖RKHS.featureMap H x‖ ^ 2 ≤ C := by
        rw [RKHS.norm_featureMap_sq, hker]; exact le_trans (le_abs_self _) (hbdd x x)
      exact Real.le_sqrt_of_sq_le hsq
  have hP := hint_feat P
  have hQ := hint_feat Q
  have hset : {r : ℝ | ∃ g ∈ MeasureTheory.rkhsUnitBall (X := X) (H := H),
        r = |∫ x, g x ∂P - ∫ y, g y ∂Q|} =
      (fun f : H ↦ |∫ x, f x ∂P - ∫ y, f y ∂Q|) '' Metric.closedBall 0 1 := by
    ext r
    simp only [Set.mem_ofPred_eq, MeasureTheory.mem_rkhsUnitBall_iff, Set.mem_image,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨⇑f, ⟨f, hf, rfl⟩, rfl⟩
  rw [hset, ← RKHS.mmd_eq_sSup_unitBall hP hQ]
  have hmeas := measurable_uncurry_of_stronglyMeasurable_inner hsm (k := k) (fun x y ↦ by
    rw [← RKHS.kernel_inner H y x (1 : ℝ) 1, hker y x]
    simpa using hk.isHermitian.apply x y)
  have hsq : RKHS.mmd H P Q ^ 2 = populationMMDSq k P Q := by
    rw [RKHS.mmd_sq_eq_double_integral hP hQ, populationMMDSq_apply]
    simp_rw [hker]
    rw [double_integral_symm_eq hk hmeas hbdd P P, double_integral_symm_eq hk hmeas hbdd P Q,
      double_integral_symm_eq hk hmeas hbdd Q Q]
    ring
  rw [mmd_apply, ← hsq, Real.sqrt_sq (RKHS.mmd_nonneg P Q)]

/-- **Dual unit-ball IPM representation in the canonical Kolmogorov RKHS**. -/
theorem mmd_eq_sSup_rkhsUnitBall {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hsm : StronglyMeasurable hk.kolmogorovFeature) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    let : RKHS ℝ hk.KolmogorovSpace X ℝ := hk.rkhs
    mmd k P Q =
      sSup {r : ℝ | ∃ g ∈ MeasureTheory.rkhsUnitBall (X := X) (H := hk.KolmogorovSpace),
        r = |∫ x, g x ∂P - ∫ y, g y ∂Q|} := by
  let : RKHS ℝ hk.KolmogorovSpace X ℝ := hk.rkhs
  exact mmd_eq_sSup_rkhsUnitBall_of_rkhs (H := hk.KolmogorovSpace)
    (fun x y ↦ hk.rkhs_kernel_one x y)
    (by simpa only [hk.rkhs_kerFun_one] using hsm) hbdd P Q

end PopulationPseudometric

/-! ### 3. Characteristic Kernels, Bochner Full-Support Theorem, and Gaussian RBF -/

section CharacteristicKernels

section SignedMeasureDefs

variable {X : Type*} [MeasurableSpace X]

/-- Kernel quadratic form `\iint k(x, x')\,ds(x)\,ds(x')` of a finite signed measure `s`,
computed via the Jordan decomposition `s = s^+ - s^-`. -/
@[expose] def signedKernelQuadForm (k : X → X → ℝ) (s : SignedMeasure X) : ℝ :=
  let j := s.toJordanDecomposition
  (∫ x, ∫ x', k x x' ∂j.posPart ∂j.posPart) -
    (∫ x, ∫ x', k x x' ∂j.negPart ∂j.posPart) -
    (∫ x, ∫ x', k x x' ∂j.posPart ∂j.negPart) +
    (∫ x, ∫ x', k x x' ∂j.negPart ∂j.negPart)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.signedKernelQuadForm`. -/
theorem signedKernelQuadForm_def (k : X → X → ℝ) (s : SignedMeasure X) :
    signedKernelQuadForm k s =
      let j := s.toJordanDecomposition
      (∫ x, ∫ x', k x x' ∂j.posPart ∂j.posPart) -
        (∫ x, ∫ x', k x x' ∂j.negPart ∂j.posPart) -
        (∫ x, ∫ x', k x x' ∂j.posPart ∂j.negPart) +
        (∫ x, ∫ x', k x x' ∂j.negPart ∂j.negPart) := rfl

/-- `signedKernelQuadForm` vanishes on the zero signed measure. -/
@[simp, grind =] theorem signedKernelQuadForm_zero (k : X → X → ℝ) :
    signedKernelQuadForm k (0 : SignedMeasure X) = 0 := by
  simp [signedKernelQuadForm, SignedMeasure.toJordanDecomposition_zero,
    JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart]

/-- Negating a signed measure leaves `signedKernelQuadForm` invariant. -/
@[simp] theorem signedKernelQuadForm_neg (k : X → X → ℝ) (s : SignedMeasure X) :
    signedKernelQuadForm k (-s) = signedKernelQuadForm k s := by
  simp only [signedKernelQuadForm, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]; ring

private lemma integrable_kernel_right {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (ν : Measure X) [IsFiniteMeasure ν] (x : X) : Integrable (fun y ↦ k x y) ν :=
  Integrable.of_bound (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    C (ae_of_all _ fun y ↦ hbdd x y)

private lemma toSignedMeasure_eq_iff {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.toSignedMeasure = ν.toSignedMeasure ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext E hE
  have hE' : μ.toSignedMeasure E = ν.toSignedMeasure E := by rw [h]
  simp only [Measure.toSignedMeasure_apply, hE, ↓reduceIte, measureReal_def] at hE'
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ E) (measure_ne_top ν E)).mp hE'

/-- Decomposition of `signedKernelQuadForm k (μ.toSignedMeasure - ν.toSignedMeasure)` into four
double integrals over `μ` and `ν`. -/
theorem signedKernelQuadForm_toSignedMeasure_sub {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    signedKernelQuadForm k (μ.toSignedMeasure - ν.toSignedMeasure) =
      (∫ x, ∫ x', k x x' ∂μ ∂μ) - (∫ x, ∫ x', k x x' ∂ν ∂μ) -
      (∫ x, ∫ x', k x x' ∂μ ∂ν) + (∫ x, ∫ x', k x x' ∂ν ∂ν) := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  set j := s.toJordanDecomposition
  have hs_eq : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
      μ.toSignedMeasure - ν.toSignedMeasure := s.toSignedMeasure_toJordanDecomposition
  have hmeasure_eq : j.posPart + ν = j.negPart + μ := by
    refine toSignedMeasure_eq_iff.mp ?_
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      add_comm j.negPart.toSignedMeasure]
    exact sub_eq_sub_iff_add_eq_add.mp hs_eq
  have hint_right (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      Integrable (fun x ↦ ∫ x', k x x' ∂β) α :=
    (integrable_uncurry_of_bounded hmeas hbdd α β).integral_prod_left
  have hinner (x : X) :
      (∫ x', k x x' ∂j.posPart) - (∫ x', k x x' ∂j.negPart) =
      (∫ x', k x x' ∂μ) - (∫ x', k x x' ∂ν) := by
    have hsum : (∫ x', k x x' ∂(j.posPart + ν)) = (∫ x', k x x' ∂(j.negPart + μ)) := by
      rw [hmeasure_eq]
    rw [integral_add_measure (integrable_kernel_right hmeas hbdd _ x)
          (integrable_kernel_right hmeas hbdd _ x),
        integral_add_measure (integrable_kernel_right hmeas hbdd _ x)
          (integrable_kernel_right hmeas hbdd _ x)] at hsum
    linarith
  have houter (γ : Measure X) [IsFiniteMeasure γ] :
      (∫ x, ∫ x', k x x' ∂j.posPart ∂γ) - (∫ x, ∫ x', k x x' ∂j.negPart ∂γ) =
      (∫ x, ∫ x', k x x' ∂μ ∂γ) - (∫ x, ∫ x', k x x' ∂ν ∂γ) := by
    rw [← integral_sub (hint_right γ j.posPart) (hint_right γ j.negPart),
      ← integral_sub (hint_right γ μ) (hint_right γ ν)]
    exact integral_congr_ae (ae_of_all _ hinner)
  have houter2 (γ : Measure X) [IsFiniteMeasure γ] :
      (∫ x, ∫ x', k x x' ∂γ ∂j.posPart) - (∫ x, ∫ x', k x x' ∂γ ∂j.negPart) =
      (∫ x, ∫ x', k x x' ∂γ ∂μ) - (∫ x, ∫ x', k x x' ∂γ ∂ν) := by
    have hsum : (∫ x, ∫ x', k x x' ∂γ ∂(j.posPart + ν)) =
        (∫ x, ∫ x', k x x' ∂γ ∂(j.negPart + μ)) := by rw [hmeasure_eq]
    rw [integral_add_measure (hint_right _ _) (hint_right _ _),
      integral_add_measure (hint_right _ _) (hint_right _ _)] at hsum
    linarith
  have hj_pos := houter j.posPart
  have hj_neg := houter j.negPart
  have hμ_out := houter2 μ
  have hν_out := houter2 ν
  change (∫ x, ∫ x', k x x' ∂j.posPart ∂j.posPart) -
    (∫ x, ∫ x', k x x' ∂j.negPart ∂j.posPart) -
    (∫ x, ∫ x', k x x' ∂j.posPart ∂j.negPart) +
    (∫ x, ∫ x', k x x' ∂j.negPart ∂j.negPart) = _
  linarith

/-- A scalar kernel `k : X → X → ℝ` is **characteristic** if its quadratic form
`signedKernelQuadForm k s` is strictly positive on every nonzero zero-mass finite signed measure
`s` (`s Set.univ = 0`, `s ≠ 0`). -/
def IsCharacteristicScalarKernel (k : X → X → ℝ) : Prop :=
  ∀ s : SignedMeasure X, s Set.univ = 0 → s ≠ 0 → 0 < signedKernelQuadForm k s

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsCharacteristicScalarKernel`. -/
theorem isCharacteristicScalarKernel_def (k : X → X → ℝ) :
    IsCharacteristicScalarKernel k ↔
      ∀ s : SignedMeasure X, s Set.univ = 0 → s ≠ 0 → 0 < signedKernelQuadForm k s := Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsCharacteristicScalarKernel`. -/
@[grind =] theorem isCharacteristicScalarKernel_iff (k : X → X → ℝ) :
    IsCharacteristicScalarKernel k ↔
      ∀ s : SignedMeasure X, s Set.univ = 0 → s ≠ 0 → 0 < signedKernelQuadForm k s := Iff.rfl

/-- **Characteristic kernel metric definiteness**: for a bounded measurable
positive-semidefinite characteristic kernel `k`, `mmd k P Q = 0 ↔ P = Q` on probability measures.
-/
theorem mmd_eq_zero_iff_of_characteristic {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (hchar : IsCharacteristicScalarKernel k)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    mmd k P Q = 0 ↔ P = Q := by
  constructor
  · intro hmmd
    have hsq : populationMMDSq k P Q = 0 := by
      rw [← mmd_sq_of_posSemidef hk hmeas hbdd P Q, hmmd, sq, zero_mul]
    set s : SignedMeasure X := P.toSignedMeasure - Q.toSignedMeasure
    have hzm : s Set.univ = 0 := by simp [s, Measure.toSignedMeasure_apply]
    have hsymm : (∫ x, ∫ x', k x x' ∂P ∂Q) = ∫ x, ∫ x', k x x' ∂Q ∂P := by
      have h1 := double_integral_symm_eq hk hmeas hbdd P Q
      have hkx : ∀ x y, k x y = k y x := fun x y ↦ by simpa using hk.isHermitian.apply y x
      simpa only [hkx] using h1
    have hquad : signedKernelQuadForm k s = 0 := by
      rw [signedKernelQuadForm_toSignedMeasure_sub hmeas hbdd P Q, hsymm]
      rw [populationMMDSq_apply] at hsq; linarith
    by_contra hne
    have hsne : s ≠ 0 := by
      intro hs0; apply hne
      exact toSignedMeasure_eq_iff.mp (sub_eq_zero.mp hs0)
    rw [isCharacteristicScalarKernel_def] at hchar
    exact (hchar s hzm hsne).ne' hquad
  · rintro rfl; exact mmd_self k P

end SignedMeasureDefs

section BochnerSpectral

private lemma posSemidef_ofReal_complex {X : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    Matrix.PosSemidef fun x y : X ↦ ((k x y : ℝ) : ℂ) := by
  refine ⟨Matrix.IsHermitian.ext fun x y ↦ ?_, fun z ↦ ?_⟩
  · simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inj]
    exact hk.isHermitian.apply x y
  · let xr : X →₀ ℝ := z.mapRange Complex.re rfl
    let xi : X →₀ ℝ := z.mapRange Complex.im rfl
    let s : Finset X := z.support
    let A : X → X → ℝ := fun x y ↦ xr x * k x y * xr y + xi x * k x y * xi y
    let B : X → X → ℝ := fun x y ↦ xr x * k x y * xi y - xi x * k x y * xr y
    have hterm : ∀ x y, star (z x) * ((k x y : ℝ) : ℂ) * z y =
        ((A x y : ℝ) : ℂ) + ((B x y : ℝ) : ℂ) * Complex.I := fun x y ↦ by
      dsimp only [A, B, xr, xi]
      rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
        Finsupp.mapRange_apply]
      apply Complex.ext <;> simp; ring
    have hB_skew : ∀ x y, B y x = -B x y := fun x y ↦ by
      have hsym : k y x = k x y := hk.isHermitian.apply x y
      dsimp only [B]; rw [hsym]; ring
    have hB_zero : (∑ x ∈ s, ∑ y ∈ s, B x y) = 0 := by
      have hswap : (∑ x ∈ s, ∑ y ∈ s, B x y) = -∑ x ∈ s, ∑ y ∈ s, B x y := by
        calc (∑ x ∈ s, ∑ y ∈ s, B x y)
            = ∑ y ∈ s, ∑ x ∈ s, B x y := Finset.sum_comm
          _ = ∑ y ∈ s, ∑ x ∈ s, -B y x :=
              Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ hB_skew y x
          _ = -∑ y ∈ s, ∑ x ∈ s, B y x := by simp_rw [Finset.sum_neg_distrib]
      linarith
    have hsum_eq : (z.sum fun x zx ↦ z.sum fun y zy ↦ star zx * ((k x y : ℝ) : ℂ) * zy) =
        (((∑ x ∈ s, ∑ y ∈ s, A x y : ℝ) : ℂ)) := by
      rw [Finsupp.sum]
      have h1 : (∑ x ∈ s, z.sum fun y zy ↦ star (z x) * ((k x y : ℝ) : ℂ) * zy) =
          ∑ x ∈ s, ∑ y ∈ s, (((A x y : ℝ) : ℂ) + ((B x y : ℝ) : ℂ) * Complex.I) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Finsupp.sum]; exact Finset.sum_congr rfl fun y _ ↦ hterm x y
      rw [h1]
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
      rw [hB_zero, Complex.ofReal_zero, zero_mul, add_zero]
    have hq_nonneg : ∀ (u : X →₀ ℝ), u.support ⊆ s →
        0 ≤ ∑ x ∈ s, ∑ y ∈ s, u x * k x y * u y := fun u hu ↦ by
      have h1 : (∑ x ∈ s, ∑ y ∈ s, u x * k x y * u y) =
          u.sum fun x ux ↦ u.sum fun y uy ↦ star ux * k x y * uy := by
        rw [Finsupp.sum]; symm
        refine Finset.sum_subset hu (fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx])
          |>.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
        rw [Finsupp.sum]
        exact Finset.sum_subset hu (fun y _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy])
      rw [h1]; exact hk.2 u
    have hA_nonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, A x y := by
      simp_rw [A, Finset.sum_add_distrib]
      exact add_nonneg (hq_nonneg xr Finsupp.support_mapRange)
        (hq_nonneg xi Finsupp.support_mapRange)
    rw [hsum_eq]; exact Complex.zero_le_real.mpr hA_nonneg

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Fourier–Stieltjes transform `\int_V e^{-2\pi i \langle q, x \rangle}\,ds(x)` of a finite
signed measure `s` on `V`. -/
@[expose] def signedMeasureFourierTransform (s : SignedMeasure V) (q : V) : ℂ :=
  let j := s.toJordanDecomposition
  (∫ x, TauCeti.fourierAtom q x ∂j.posPart) - (∫ x, TauCeti.fourierAtom q x ∂j.negPart)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Definitional unfolding of `PaperLib.ProbabilityTheory.signedMeasureFourierTransform`. -/
theorem signedMeasureFourierTransform_def (s : SignedMeasure V) (q : V) :
    signedMeasureFourierTransform s q =
      let j := s.toJordanDecomposition
      (∫ x, TauCeti.fourierAtom q x ∂j.posPart) - (∫ x, TauCeti.fourierAtom q x ∂j.negPart) := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma continuous_fourierAtom_prod :
    Continuous fun p : V × V ↦ TauCeti.fourierAtom p.1 p.2 :=
  (TauCeti.contDiff_uncurry_fourierAtom (n := 0)).continuous

omit [FiniteDimensional ℝ V] in
private lemma continuous_signedMeasureFourierTransform (s : SignedMeasure V) :
    Continuous (signedMeasureFourierTransform s) := by
  unfold signedMeasureFourierTransform
  refine Continuous.sub ?_ ?_
  · refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · exact fun q ↦ (TauCeti.continuous_fourierAtom q).aestronglyMeasurable
    · exact fun q ↦ ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom]
    · exact ae_of_all _ fun x ↦
        continuous_fourierAtom_prod.comp (continuous_id.prodMk continuous_const)
  · refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · exact fun q ↦ (TauCeti.continuous_fourierAtom q).aestronglyMeasurable
    · exact fun q ↦ ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom]
    · exact ae_of_all _ fun x ↦
        continuous_fourierAtom_prod.comp (continuous_id.prodMk continuous_const)

private lemma integral_fourierAtom_double_complex (μ ν Λ : Measure V)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure Λ] :
    (∫ x, ∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν ∂μ) =
      ∫ q, (∫ x, TauCeti.fourierAtom q x ∂μ) * star (∫ y, TauCeti.fourierAtom q y ∂ν) ∂Λ := by
  have hint_yq (x : V) : Integrable (Function.uncurry fun y q : V ↦ TauCeti.fourierAtom (x - y) q)
      (ν.prod Λ) := by
    refine Integrable.of_bound ?_ 1
      (ae_of_all _ fun p ↦ by dsimp only [Function.uncurry]; rw [TauCeti.norm_fourierAtom])
    have heq : (Function.uncurry fun y q : V ↦ TauCeti.fourierAtom (x - y) q) =
        (fun p : V × V ↦ TauCeti.fourierAtom p.1 p.2) ∘ fun p : V × V ↦ (x - p.1, p.2) := rfl
    rw [heq]
    exact (continuous_fourierAtom_prod.comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)).aestronglyMeasurable
  have hint_outer_y : Integrable
      (Function.uncurry fun x q : V ↦ ∫ y, TauCeti.fourierAtom (x - y) q ∂ν) (μ.prod Λ) := by
    refine Integrable.of_bound ?_ (ν.real Set.univ) (ae_of_all _ fun p ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
      · intro p
        exact (continuous_fourierAtom_prod.comp
          ((continuous_const.sub continuous_id).prodMk continuous_const)).aestronglyMeasurable
      · intro p; exact ae_of_all _ fun y ↦ by rw [TauCeti.norm_fourierAtom]
      · exact ae_of_all _ fun y ↦ continuous_fourierAtom_prod.comp
          ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    · calc ‖∫ y, TauCeti.fourierAtom (p.1 - y) p.2 ∂ν‖
          ≤ ∫ y, ‖TauCeti.fourierAtom (p.1 - y) p.2‖ ∂ν := norm_integral_le_integral_norm _
        _ = ∫ _ : V, (1 : ℝ) ∂ν := by simp_rw [TauCeti.norm_fourierAtom]
        _ = ν.real Set.univ := by simp
  calc (∫ x, ∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν ∂μ)
      = ∫ x, ∫ q, ∫ y, TauCeti.fourierAtom (x - y) q ∂ν ∂Λ ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ integral_integral_swap (hint_yq x))
    _ = ∫ q, ∫ x, ∫ y, TauCeti.fourierAtom (x - y) q ∂ν ∂μ ∂Λ :=
        integral_integral_swap hint_outer_y
    _ = ∫ q, (∫ x, TauCeti.fourierAtom q x ∂μ) * star (∫ y, TauCeti.fourierAtom q y ∂ν) ∂Λ := by
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        have hatom_symm (a b : V) : TauCeti.fourierAtom a b = TauCeti.fourierAtom b a := by
          simp only [TauCeti.fourierAtom_apply, real_inner_comm]
        have hsplit (x y : V) : TauCeti.fourierAtom (x - y) q =
            TauCeti.fourierAtom q x * star (TauCeti.fourierAtom q y) := by
          rw [hatom_symm (x - y) q]
          simp only [TauCeti.fourierAtom_apply, RCLike.star_def, ← Complex.exp_conj,
            map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
          congr 1; rw [inner_sub_left, Complex.ofReal_sub]; ring
        simp_rw [hsplit, integral_const_mul, integral_mul_const, RCLike.star_def]
        rw [integral_conj]

/-- **Spectral quadratic-form identity**: for a continuous translation-invariant PSD kernel
`k(x, y) = ψ(x - y)` on `V`, `signedKernelQuadForm k s = ∫ q, ‖ŝ(q)‖ ^ 2 ∂Λ` where `Λ` is the
Bochner spectral measure of `ψ`. -/
theorem signedKernelQuadForm_translationInvariant_eq {ψ : V → ℝ}
    (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (s : SignedMeasure V) :
    let Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
    signedKernelQuadForm (fun x y ↦ ψ (x - y)) s =
      ∫ q, ‖signedMeasureFourierTransform s q‖ ^ 2 ∂Λ := by
  intro Λ
  have hcontC : Continuous fun z : V ↦ (ψ z : ℂ) := Complex.continuous_ofReal.comp hcont
  have hpdSub : TauCeti.IsPositiveDefiniteSub fun z : V ↦ (ψ z : ℂ) :=
    TauCeti.isPositiveDefiniteSub_iff_posSemidef.mpr (posSemidef_ofReal_complex hpd)
  have hboch : ∀ z : V, (ψ z : ℂ) = ∫ q, TauCeti.fourierAtom z q ∂Λ := fun z ↦
    (TauCeti.integral_fourierAtom_bochnerMeasure hcontC hpdSub z).symm
  have hre (x y : V) : ψ (x - y) = (∫ q, TauCeti.fourierAtom (x - y) q ∂Λ).re := by
    simpa using congrArg Complex.re (hboch (x - y))
  set j := s.toJordanDecomposition
  have hterm (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (∫ x, ∫ y, ψ (x - y) ∂ν ∂μ) =
        ((∫ x, ∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν ∂μ).re) := by
    simp_rw [hre]
    have hint_y (x : V) : Integrable (fun y : V ↦ ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ) ν := by
      refine Integrable.of_bound ?_ (Λ.real Set.univ) (ae_of_all _ fun y ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
        · exact fun y' ↦ (TauCeti.continuous_fourierAtom (x - y')).aestronglyMeasurable
        · exact fun y' ↦ ae_of_all _ fun q ↦ by rw [TauCeti.norm_fourierAtom]
        · exact ae_of_all _ fun q ↦ continuous_fourierAtom_prod.comp
            ((continuous_const.sub continuous_id).prodMk continuous_const)
      · calc ‖∫ q, TauCeti.fourierAtom (x - y) q ∂Λ‖
            ≤ ∫ q, ‖TauCeti.fourierAtom (x - y) q‖ ∂Λ := norm_integral_le_integral_norm _
          _ = Λ.real Set.univ := by simp_rw [TauCeti.norm_fourierAtom]; simp
    have hint_x : Integrable (fun x : V ↦ ∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν) μ := by
      refine Integrable.of_bound ?_ (ν.real Set.univ * Λ.real Set.univ) (ae_of_all _ fun x ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine continuous_of_dominated (bound := fun _ ↦ Λ.real Set.univ) ?_ ?_
          (integrable_const _) ?_
        · exact fun x' ↦ (hint_y x').aestronglyMeasurable
        · exact fun x' ↦ ae_of_all _ fun y ↦ by
            calc ‖∫ q, TauCeti.fourierAtom (x' - y) q ∂Λ‖
                ≤ ∫ q, ‖TauCeti.fourierAtom (x' - y) q‖ ∂Λ := norm_integral_le_integral_norm _
              _ = Λ.real Set.univ := by simp_rw [TauCeti.norm_fourierAtom]; simp
        · exact ae_of_all _ fun y ↦
            continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
              (fun x' ↦ (TauCeti.continuous_fourierAtom (x' - y)).aestronglyMeasurable)
              (fun x' ↦ ae_of_all _ fun q ↦ by rw [TauCeti.norm_fourierAtom])
              (integrable_const _)
              (ae_of_all _ fun q ↦ continuous_fourierAtom_prod.comp
                ((continuous_id.sub continuous_const).prodMk continuous_const))
      · calc ‖∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν‖
            ≤ ∫ y, ‖∫ q, TauCeti.fourierAtom (x - y) q ∂Λ‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : V, Λ.real Set.univ ∂ν :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun y ↦ by
                calc ‖∫ q, TauCeti.fourierAtom (x - y) q ∂Λ‖
                    ≤ ∫ q, ‖TauCeti.fourierAtom (x - y) q‖ ∂Λ := norm_integral_le_integral_norm _
                  _ = Λ.real Set.univ := by simp_rw [TauCeti.norm_fourierAtom]; simp)
          _ = ν.real Set.univ * Λ.real Set.univ := by simp
    have hswap_re1 (x : V) : (∫ y, (∫ q, TauCeti.fourierAtom (x - y) q ∂Λ).re ∂ν) =
        (∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν).re := by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm (hint_y x)
    simp_rw [hswap_re1]
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_x
  have hint_q (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      Integrable (fun q : V ↦ (∫ x, TauCeti.fourierAtom q x ∂μ) *
        star (∫ y, TauCeti.fourierAtom q y ∂ν)) Λ := by
    refine Integrable.of_bound ?_ (μ.real Set.univ * ν.real Set.univ) (ae_of_all _ fun q ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hc (α : Measure V) [IsFiniteMeasure α] :
          Continuous fun q : V ↦ ∫ x, TauCeti.fourierAtom q x ∂α :=
        continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
          (fun q' ↦ (TauCeti.continuous_fourierAtom q').aestronglyMeasurable)
          (fun q' ↦ ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom]) (integrable_const _)
          (ae_of_all _ fun x ↦
            continuous_fourierAtom_prod.comp (continuous_id.prodMk continuous_const))
      exact (hc μ).mul (continuous_star.comp (hc ν))
    · rw [norm_mul, norm_star]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) ENNReal.toReal_nonneg
      · calc ‖∫ x, TauCeti.fourierAtom q x ∂μ‖
            ≤ ∫ x, ‖TauCeti.fourierAtom q x‖ ∂μ := norm_integral_le_integral_norm _
          _ = μ.real Set.univ := by simp_rw [TauCeti.norm_fourierAtom]; simp
      · calc ‖∫ y, TauCeti.fourierAtom q y ∂ν‖
            ≤ ∫ y, ‖TauCeti.fourierAtom q y‖ ∂ν := norm_integral_le_integral_norm _
          _ = ν.real Set.univ := by simp_rw [TauCeti.norm_fourierAtom]; simp
  have hint_q_re (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      Integrable (fun q : V ↦ ((∫ x, TauCeti.fourierAtom q x ∂μ) *
        star (∫ y, TauCeti.fourierAtom q y ∂ν)).re) Λ :=
    Complex.reCLM.integrable_comp (hint_q μ ν)
  have hre_int (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (∫ q, (∫ x, TauCeti.fourierAtom q x ∂μ) *
        star (∫ y, TauCeti.fourierAtom q y ∂ν) ∂Λ).re =
      ∫ q, ((∫ x, TauCeti.fourierAtom q x ∂μ) *
        star (∫ y, TauCeti.fourierAtom q y ∂ν)).re ∂Λ := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm (hint_q μ ν)).symm
  rw [signedKernelQuadForm_def]; dsimp only
  rw [hterm j.posPart j.posPart, hterm j.negPart j.posPart,
    hterm j.posPart j.negPart, hterm j.negPart j.negPart,
    integral_fourierAtom_double_complex, integral_fourierAtom_double_complex,
    integral_fourierAtom_double_complex, integral_fourierAtom_double_complex,
    hre_int j.posPart j.posPart, hre_int j.posPart j.negPart,
    hre_int j.negPart j.posPart, hre_int j.negPart j.negPart]
  have hcomb :
      (∫ q, ((∫ x, TauCeti.fourierAtom q x ∂j.posPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.posPart)).re ∂Λ) -
      (∫ q, ((∫ x, TauCeti.fourierAtom q x ∂j.posPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.negPart)).re ∂Λ) -
      (∫ q, ((∫ x, TauCeti.fourierAtom q x ∂j.negPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.posPart)).re ∂Λ) +
      (∫ q, ((∫ x, TauCeti.fourierAtom q x ∂j.negPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.negPart)).re ∂Λ) =
      ∫ q, (((∫ x, TauCeti.fourierAtom q x ∂j.posPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.posPart)).re -
        ((∫ x, TauCeti.fourierAtom q x ∂j.posPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.negPart)).re -
        ((∫ x, TauCeti.fourierAtom q x ∂j.negPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.posPart)).re +
        ((∫ x, TauCeti.fourierAtom q x ∂j.negPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.negPart)).re) ∂Λ := by
    have h1 := integral_sub (hint_q_re j.posPart j.posPart) (hint_q_re j.posPart j.negPart)
    have h2 := integral_sub ((hint_q_re j.posPart j.posPart).sub (hint_q_re j.posPart j.negPart))
      (hint_q_re j.negPart j.posPart)
    have h3 := integral_add (((hint_q_re j.posPart j.posPart).sub
      (hint_q_re j.posPart j.negPart)).sub (hint_q_re j.negPart j.posPart))
      (hint_q_re j.negPart j.negPart)
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2 h3; rw [← h1, ← h2, ← h3]
  rw [hcomb]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only [signedMeasureFourierTransform]
  set a := ∫ x, TauCeti.fourierAtom q x ∂j.posPart
  set b := ∫ x, TauCeti.fourierAtom q x ∂j.negPart
  have hnorm : ((‖a - b‖ ^ 2 : ℝ) : ℂ) = (a - b) * star (a - b) := by
    rw [Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj']
  have hre_norm := congrArg Complex.re hnorm
  simp only [Complex.ofReal_re] at hre_norm
  rw [hre_norm, show (a - b) * star (a - b) = a * star a - a * star b - b * star a + b * star b
    from by rw [star_sub]; ring]
  simp [Complex.add_re, Complex.sub_re]

private lemma ext_of_signedMeasureFourierTransform_eq_zero {s : SignedMeasure V}
    (hft : ∀ q : V, signedMeasureFourierTransform s q = 0) : s = 0 := by
  set j := s.toJordanDecomposition
  have hchar : MeasureTheory.charFun j.posPart = MeasureTheory.charFun j.negPart := by
    ext t
    have hq := hft ((-2 * Real.pi)⁻¹ • t)
    dsimp only [signedMeasureFourierTransform] at hq
    rw [sub_eq_zero] at hq
    have hconv (μ : Measure V) : MeasureTheory.charFun μ t =
        ∫ x, TauCeti.fourierAtom ((-2 * Real.pi)⁻¹ • t) x ∂μ := by
      rw [MeasureTheory.charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [TauCeti.fourierAtom_apply]; congr 1
      rw [inner_smul_right]
      have hpi : (-2 * Real.pi : ℂ) * (-2 * Real.pi : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ (by norm_num [Real.pi_ne_zero])
      calc (⟪x, t⟫_ℝ : ℂ) * Complex.I
          = (-2 * Real.pi : ℂ) * (-2 * Real.pi : ℂ)⁻¹ * (⟪x, t⟫_ℝ : ℂ) * Complex.I := by
            rw [hpi, one_mul]
        _ = -2 * Real.pi * Complex.I * (((-2 * Real.pi)⁻¹ * ⟪x, t⟫_ℝ : ℝ) : ℂ) := by
            push_cast; ring
    rw [hconv j.posPart, hconv j.negPart, hq]
  have hpos_neg : j.posPart = j.negPart := MeasureTheory.Measure.ext_of_charFun hchar
  have hmem : j.posPart.toSignedMeasure = j.negPart.toSignedMeasure :=
    toSignedMeasure_eq_iff.mpr hpos_neg
  calc s = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
        s.toSignedMeasure_toJordanDecomposition.symm
    _ = 0 := by rw [hmem, sub_self]

omit [FiniteDimensional ℝ V] in
private lemma integrable_norm_signedMeasureFourierTransform_sq (s : SignedMeasure V)
    (Λ : Measure V) [IsFiniteMeasure Λ] :
    Integrable (fun q : V ↦ ‖signedMeasureFourierTransform s q‖ ^ 2) Λ := by
  set j := s.toJordanDecomposition
  let B : ℝ := j.posPart.real Set.univ + j.negPart.real Set.univ
  refine Integrable.of_bound
    ((continuous_norm.comp (continuous_signedMeasureFourierTransform s)).pow 2).aestronglyMeasurable
    (B ^ 2) (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  dsimp only [signedMeasureFourierTransform]
  calc ‖(∫ x, TauCeti.fourierAtom q x ∂j.posPart) - (∫ x, TauCeti.fourierAtom q x ∂j.negPart)‖
      ≤ ‖∫ x, TauCeti.fourierAtom q x ∂j.posPart‖ +
        ‖∫ x, TauCeti.fourierAtom q x ∂j.negPart‖ := norm_sub_le _ _
    _ ≤ (∫ x, ‖TauCeti.fourierAtom q x‖ ∂j.posPart) +
        (∫ x, ‖TauCeti.fourierAtom q x‖ ∂j.negPart) :=
        add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
    _ = B := by simp_rw [TauCeti.norm_fourierAtom]; simp [B]

/-- **Bochner full-support sufficient condition for characteristic kernels**: if the Bochner
spectral measure of `ψ` has full support `Set.univ`, then `(x, y) ↦ ψ (x - y)` is
characteristic. -/
theorem isCharacteristicScalarKernel_of_support_eq_univ {ψ : V → ℝ}
    (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hsupp : MeasureTheory.Measure.support (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) =
      Set.univ) :
    IsCharacteristicScalarKernel (fun x y : V ↦ ψ (x - y)) := by
  set Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
  intro s _ hsne
  have hnonneg : 0 ≤ signedKernelQuadForm (fun x y ↦ ψ (x - y)) s := by
    rw [signedKernelQuadForm_translationInvariant_eq hcont hpd s]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  have hquad0 : ∫ q, ‖signedMeasureFourierTransform s q‖ ^ 2 ∂Λ = 0 := by
    rw [← signedKernelQuadForm_translationInvariant_eq hcont hpd s, ← heq]
  have hae : (fun q ↦ ‖signedMeasureFourierTransform s q‖ ^ 2) =ᵐ[Λ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_norm_signedMeasureFourierTransform_sq s Λ)).mp hquad0
  have hall_zero : ∀ q : V, signedMeasureFourierTransform s q = 0 := by
    intro q; by_contra hne
    let u : Set V := {q' : V | signedMeasureFourierTransform s q' ≠ 0}
    have hu_open : IsOpen u :=
      isOpen_ne_fun (continuous_signedMeasureFourierTransform s) continuous_const
    have hu_pos : 0 < Λ u := by
      have hmem : q ∈ MeasureTheory.Measure.support Λ := by rw [hsupp]; exact Set.mem_univ q
      rw [MeasureTheory.Measure.support_eq_forall_isOpen] at hmem
      exact hmem u hne hu_open
    have hu_sub : u ⊆ {q' : V | ¬ ‖signedMeasureFourierTransform s q'‖ ^ 2 = 0} := fun q' hq' ↦ by
      simp only [Set.mem_ofPred_eq, sq_eq_zero_iff, norm_eq_zero]; exact hq'
    exact hu_pos.ne' (measure_mono_null hu_sub (ae_iff.mp hae))
  exact hsne (ext_of_signedMeasureFourierTransform_eq_zero hall_zero)

/-- **Bochner full-support criterion via positive inverse Fourier transform**. -/
theorem isCharacteristicScalarKernel_of_fourierInv_pos {ψ : V → ℝ}
    (hcont : Continuous ψ) (hint : Integrable ψ volume)
    (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (hpos : ∀ w : V, 0 < (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) w).re) :
    IsCharacteristicScalarKernel (fun x y : V ↦ ψ (x - y)) := by
  refine isCharacteristicScalarKernel_of_support_eq_univ hcont hpd ?_
  let F : V → ℂ := fun z ↦ (ψ z : ℂ)
  have hcontF : Continuous F := Complex.continuous_ofReal.comp hcont
  have hintF : Integrable F volume := Complex.ofRealCLM.integrable_comp hint
  have hpdF : Matrix.PosSemidef fun a b : V ↦ F (a - b) := posSemidef_ofReal_complex hpd
  have hfinv_int : Integrable (𝓕⁻ F) volume :=
    TauCeti.integrable_fourierInv_of_posSemidef F hpdF hintF hcontF
  have hre_int : Integrable (fun ξ : V ↦ (𝓕⁻ F ξ).re) volume :=
    Complex.reCLM.integrable_comp hfinv_int
  obtain ⟨g, hg_sm, hgae⟩ := hre_int.1
  let μ : Measure V := volume.withDensity fun ξ : V ↦ ENNReal.ofReal (𝓕⁻ F ξ).re
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hre_int.hasFiniteIntegral
  have hrep : ∀ v : V, F v = ∫ q : V, TauCeti.fourierAtom v q ∂μ := fun v ↦
    (TauCeti.integral_fourierAtom_withDensity_re_fourierInv F hpdF hintF hcontF v).symm
  have hwd : μ = volume.withDensity fun ξ : V ↦ ENNReal.ofReal (g ξ) :=
    withDensity_congr_ae (hgae.mono fun ξ hξ ↦ congrArg ENNReal.ofReal hξ)
  rw [(TauCeti.eq_bochnerMeasure μ hrep).symm, hwd, Measure.support_eq_forall_isOpen]
  ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro U hwU hUopen
  rw [withDensity_apply _ hUopen.measurableSet,
    setLIntegral_pos_iff (f := fun ξ : V ↦ ENNReal.ofReal (g ξ))
      (ENNReal.measurable_ofReal.comp hg_sm.measurable)]
  have hpos_ae : ∀ᵐ ξ ∂volume, 0 < ENNReal.ofReal (g ξ) :=
    hgae.mono fun ξ hξ ↦ by rw [← hξ]; exact ENNReal.ofReal_pos.mpr (hpos ξ)
  have hnull : volume (U \ Function.support (fun ξ : V ↦ ENNReal.ofReal (g ξ))) = 0 := by
    refine measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.mp hpos_ae)
    simp only [Set.mem_sdiff, Function.mem_support, ne_eq, not_not, Set.mem_ofPred_eq] at hξ ⊢
    exact fun hp ↦ by rw [hξ.2] at hp; exact lt_irrefl 0 hp
  have hinter : volume U ≤ volume (Function.support (fun ξ : V ↦ ENNReal.ofReal (g ξ)) ∩ U) := by
    calc volume U ≤ volume ((Function.support (fun ξ : V ↦ ENNReal.ofReal (g ξ)) ∩ U) ∪
          (U \ Function.support (fun ξ : V ↦ ENNReal.ofReal (g ξ)))) :=
          measure_mono fun ξ hξU ↦ by
            by_cases hs : ξ ∈ Function.support (fun ξ : V ↦ ENNReal.ofReal (g ξ))
            · exact Or.inl ⟨hs, hξU⟩
            · exact Or.inr ⟨hξU, hs⟩
      _ ≤ volume (Function.support (fun ξ : V ↦ ENNReal.ofReal (g ξ)) ∩ U) +
          volume (U \ Function.support (fun ξ : V ↦ ENNReal.ofReal (g ξ))) :=
          measure_union_le _ _
      _ = volume (Function.support (fun ξ : V ↦ ENNReal.ofReal (g ξ)) ∩ U) := by
          rw [hnull, add_zero]
  exact (hUopen.measure_pos volume ⟨w, hwU⟩).trans_le hinter

/-- **Gaussian RBF kernels are characteristic** on any finite-dimensional real inner-product space
`V`. -/
theorem isCharacteristicScalarKernel_gaussianRBF {c : ℝ} (hc : 0 < c) :
    IsCharacteristicScalarKernel (fun x y : V ↦ Real.exp (-(c * ‖x - y‖ ^ 2))) := by
  let ψ : V → ℝ := fun z ↦ Real.exp (-(c * ‖z‖ ^ 2))
  have hcont : Continuous ψ := by fun_prop
  have hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y) :=
    Matrix.posSemidef_rexp_neg_mul_sq_norm hc.le
  have hintC : Integrable (fun z : V ↦ Complex.exp (-((c * ‖z‖ ^ 2 : ℝ) : ℂ))) volume :=
    TauCeti.integrable_cexp_neg_mul_sq_norm hc
  have hF_eq : (fun z : V ↦ (ψ z : ℂ)) = fun z : V ↦ Complex.exp (-(c : ℂ) * (‖z‖ : ℂ) ^ 2) := by
    ext z; dsimp only [ψ]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hint : Integrable ψ volume := by
    have hre : ψ = fun z : V ↦ (Complex.exp (-((c * ‖z‖ ^ 2 : ℝ) : ℂ))).re := by
      ext z; dsimp only [ψ]; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hre]; exact Complex.reCLM.integrable_comp hintC
  have hpos : ∀ w : V, 0 < (𝓕⁻ (fun z : V ↦ (ψ z : ℂ)) w).re := fun w ↦ by
    rw [hF_eq, Real.fourierInv_eq_fourier_neg,
      fourier_gaussian_innerProductSpace (b := (c : ℂ)) (by simpa using hc) (-w)]
    have hpow : ((Real.pi : ℂ) / (c : ℂ)) ^ ((Module.finrank ℝ V : ℂ) / 2) =
        (((Real.pi / c) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show ((Module.finrank ℝ V : ℂ) / 2) =
        (((Module.finrank ℝ V : ℝ) / 2 : ℝ) : ℂ) from by push_cast; rfl,
        ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hc.le)]
    have harg : (-↑Real.pi ^ 2 * ↑‖-w‖ ^ 2 / (c : ℂ)) =
        (((-Real.pi ^ 2 * ‖-w‖ ^ 2 / c : ℝ) : ℂ)) := by push_cast; ring
    have hexp : Complex.exp (-↑Real.pi ^ 2 * ↑‖-w‖ ^ 2 / (c : ℂ)) =
        ((Real.exp (-Real.pi ^ 2 * ‖-w‖ ^ 2 / c) : ℝ) : ℂ) := by
      rw [harg, ← Complex.ofReal_exp]
    rw [hpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (Real.rpow_pos_of_pos (div_pos Real.pi_pos hc) _) (Real.exp_pos _)
  exact isCharacteristicScalarKernel_of_fourierInv_pos hcont hint hpd hpos

/-- **Gaussian RBF kernels are characteristic on `EuclideanSpace ℝ (Fin d)`** (`c > 0`). -/
theorem isCharacteristicScalarKernel_gaussianRBF_euclidean {d : ℕ} {c : ℝ} (hc : 0 < c) :
    IsCharacteristicScalarKernel
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(c * ‖x - y‖ ^ 2))) :=
  isCharacteristicScalarKernel_gaussianRBF hc

/-- **Gaussian RBF kernels are characteristic on `ℝ`** (`c > 0`). -/
theorem isCharacteristicScalarKernel_gaussianRBF_real {c : ℝ} (hc : 0 < c) :
    IsCharacteristicScalarKernel (fun x y : ℝ ↦ Real.exp (-(c * (x - y) ^ 2))) := by
  simpa only [Real.norm_eq_abs, sq_abs] using isCharacteristicScalarKernel_gaussianRBF (V := ℝ) hc

/-- **Gaussian RBF MMD metric definiteness**: `mmd k_c P Q = 0 ↔ P = Q` on probability measures. -/
theorem gaussianRBF_mmd_eq_zero_iff {c : ℝ} (hc : 0 < c)
    (P Q : Measure V) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    mmd (fun x y : V ↦ Real.exp (-(c * ‖x - y‖ ^ 2))) P Q = 0 ↔ P = Q := by
  refine mmd_eq_zero_iff_of_characteristic (Matrix.posSemidef_rexp_neg_mul_sq_norm hc.le)
    (by fun_prop) (C := 1) (fun x y ↦ ?_) (isCharacteristicScalarKernel_gaussianRBF hc) P Q
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (sq_nonneg _)))

end BochnerSpectral

end CharacteristicKernels

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: the unit-bandwidth Gaussian RBF kernel on `ℝ` is positive
semidefinite and characteristic, satisfies the closed-form Dirac squared MMD formula, and
strictly separates `Measure.dirac 0` and `Measure.dirac 1`. -/
private theorem gaussianRBF_dirac_separation_witness :
    let k : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-((x - y) ^ 2))
    Matrix.PosSemidef k ∧
      IsCharacteristicScalarKernel k ∧
      (∀ x y : ℝ, populationMMDSq k (Measure.dirac x) (Measure.dirac y) =
        2 * (1 - Real.exp (-((x - y) ^ 2)))) ∧
      0 < mmd k (Measure.dirac (0 : ℝ)) (Measure.dirac 1) := by
  intro k
  refine ⟨by simpa using Matrix.posSemidef_rexp_neg_mul_sq_norm (V := ℝ) zero_le_one,
    by simpa using isCharacteristicScalarKernel_gaussianRBF_real zero_lt_one, fun x y ↦ ?_, ?_⟩
  · rw [populationMMDSq_dirac_dirac]; simp only [k, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, Real.exp_zero]; ring
  · rw [mmd_dirac_dirac]; simp only [k, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, Real.exp_zero, zero_sub, even_two, Even.neg_pow,
      one_pow]
    refine Real.sqrt_pos.mpr ?_
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

/-- **Sharpness witness: constant kernels are positive semidefinite and bounded, yet NOT
characteristic**. -/
private theorem constKernel_not_characteristic_witness :
    let k : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    Matrix.PosSemidef k ∧
      (∀ x y : ℝ, |k x y| ≤ 1) ∧
      mmd k (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = 0 ∧
      Measure.dirac (0 : ℝ) ≠ Measure.dirac 1 ∧
      ¬ IsCharacteristicScalarKernel k := by
  intro k
  have hk : Matrix.PosSemidef k := by
    simpa using Matrix.posSemidef_rexp_neg_mul_sq_norm (V := ℝ) (c := 0) le_rfl
  have hmeas : Measurable (Function.uncurry k) := measurable_const
  have hbdd : ∀ x y : ℝ, |k x y| ≤ 1 := fun _ _ ↦ by simp [k]
  have hmmd0 : mmd k (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = 0 := by
    rw [mmd_dirac_dirac]; simp only [k]; norm_num
  have hne : Measure.dirac (0 : ℝ) ≠ Measure.dirac 1 := fun h ↦ by
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) h
    simp at h0
  refine ⟨hk, hbdd, hmmd0, hne, fun hchar ↦ ?_⟩
  exact hne ((mmd_eq_zero_iff_of_characteristic hk hmeas hbdd hchar
    (Measure.dirac 0) (Measure.dirac 1)).mp hmmd0)

end Witnesses

end PaperLib.ProbabilityTheory
