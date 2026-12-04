module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.HormanderVectorField

import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Energy Estimates and Kohn's Fundamental Lemma for Sum-of-Squares Operators

This module defines the sum-of-squares operator `P = X₀ + ∑ j, X_j² + c` on Schwartz space,
tempered distributions, and Bessel potential spaces, and proves:

1. **Sum-of-squares operators**: `sumOfSquaresSchwartz`, `sumOfSquaresTD`, `sumOfSquaresCLM`,
   `sumOfSquaresH2`.
2. **Basic energy estimates**: `basic_energy_schwartz`, `basic_energy_H2`,
   `exists_hNorm_vf_le`, `exists_hNorm_vfAdjoint_le`, and `H²` integration by parts
   `inner_vfOpCLM_H2`.
3. **Schwartz commutator algebra**: `commOp` and Sobolev commutator bounds against `Λ^s W`.
4. **Kohn's fundamental lemma & base bracket steps**: `kohn_fundamental_lemma`,
   `kohn_fundamental_shifted`, `kohn_drift_base`, `kohn_bracket_vf`.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution Set
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace LineDeriv ContDiff

namespace Hormander

variable {n : ℕ} {κ : Type*} [Fintype κ]

/-! ### Section 1: Elementary Algebraic Helpers -/

theorem le_sqrt_mul_of_sq_le {a K M : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h : a ^ 2 ≤ K * M ^ 2) : a ≤ Real.sqrt K * M := by
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ Real.sqrt (K * M ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt K * Real.sqrt (M ^ 2) := Real.sqrt_mul hK _
    _ = Real.sqrt K * M := by rw [Real.sqrt_sq hM]

theorem two_mul_le_young {θ a b : ℝ} (hθ : 0 < θ) :
    2 * a * b ≤ θ * b ^ 2 + a ^ 2 / θ := by
  have hsq : 0 ≤ (θ * b - a) ^ 2 := sq_nonneg _
  have hmul : θ * (2 * a * b) ≤ θ * (θ * b ^ 2 + a ^ 2 / θ) := by
    rw [mul_add, mul_div_cancel₀ _ hθ.ne']
    nlinarith
  exact le_of_mul_le_mul_left hmul hθ

theorem mul_le_young {α a b : ℝ} (hα : 0 < α) :
    a * b ≤ α * a ^ 2 + b ^ 2 / (4 * α) := by
  have hsq : 0 ≤ (2 * α * a - b) ^ 2 := sq_nonneg _
  have h4 : 0 < 4 * α := by positivity
  have hmul : (4 * α) * (a * b) ≤ (4 * α) * (α * a ^ 2 + b ^ 2 / (4 * α)) := by
    rw [mul_add, mul_div_cancel₀ _ h4.ne']
    nlinarith
  exact le_of_mul_le_mul_left hmul h4

theorem prod_le_mul_sum_sq {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (a * x) * (b * y) ≤ a * b * (x + y) ^ 2 := by
  calc (a * x) * (b * y) = a * b * (x * y) := by ring
    _ ≤ a * b * ((x + y) * (x + y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith) (by linarith) hy (by linarith)) (mul_nonneg ha hb)
    _ = a * b * (x + y) ^ 2 := by ring

theorem prod_self_le_mul_sum_sq {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (a * y) * (b * y) ≤ a * b * (x + y) ^ 2 := by
  calc (a * y) * (b * y) = a * b * (y * y) := by ring
    _ ≤ a * b * ((x + y) * (x + y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith) (by linarith) hy (by linarith)) (mul_nonneg ha hb)
    _ = a * b * (x + y) ^ 2 := by ring

theorem hInner_two_smul_left (u v : 𝓢(Rn n, ℂ)) :
    hInner ((2 : ℂ) • u) v = (2 : ℂ) * hInner u v := by
  have h2 : (2 : ℂ) • u = u + u := by ext x; simp [two_mul]
  rw [h2, hInner_add_left, two_mul]

theorem hInner_two_smul_right (u v : 𝓢(Rn n, ℂ)) :
    hInner u ((2 : ℂ) • v) = (2 : ℂ) * hInner u v := by
  have h2 : (2 : ℂ) • v = v + v := by ext x; simp [two_mul]
  rw [h2, hInner_add_right, two_mul]

theorem hNorm_sq_from_hInner (s : ℝ) (u : 𝓢(Rn n, ℂ)) :
    hNorm s u ^ 2 = ‖hInner u (besselOpSchwartz (2 * s) u)‖ := by
  rw [← hInner_besselOpSchwartz_left, hInner_besselOpSchwartz_self, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

/-! ### Section 2: Sum-of-Squares Operators on `𝓢`, `𝓢'`, and `H^s` -/

/-- Sum-of-squares operator `P = X₀ + ∑ j, X_j² + c` on Schwartz space `𝓢(ℝⁿ, ℂ)`. -/
def sumOfSquaresSchwartz (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ) :=
  X₀.vfOpSchwartz + ∑ j : κ, (X j).vfOpSchwartz.comp (X j).vfOpSchwartz +
    SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)

theorem sumOfSquaresSchwartz_apply (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c u : 𝓢(Rn n, ℂ)) :
    sumOfSquaresSchwartz X₀ X c u =
      X₀.vfOpSchwartz u + ∑ j : κ, (X j).vfOpSchwartz ((X j).vfOpSchwartz u) +
        SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) u := by
  simp [sumOfSquaresSchwartz]

/-- Sum-of-squares operator `P = X₀ + ∑ j, X_j² + c` on tempered distributions `𝓢'(ℝⁿ, ℂ)`. -/
def sumOfSquaresTD (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ) :=
  X₀.vfOpTD + ∑ j : κ, (X j).vfOpTD.comp (X j).vfOpTD +
    TemperedDistribution.smulLeftCLM ℂ (c : Rn n → ℂ)

theorem sumOfSquaresTD_apply (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (u : 𝓢'(Rn n, ℂ)) :
    sumOfSquaresTD X₀ X c u =
      X₀.vfOpTD u + ∑ j : κ, (X j).vfOpTD ((X j).vfOpTD u) +
        TemperedDistribution.smulLeftCLM ℂ (c : Rn n → ℂ) u := by
  simp [sumOfSquaresTD]

theorem sumOfSquaresTD_toTemperedDistributionCLM (X₀ : SmoothCompactVF n)
    (X : κ → SmoothCompactVF n) (c u : 𝓢(Rn n, ℂ)) :
    sumOfSquaresTD X₀ X c (u : 𝓢'(Rn n, ℂ)) =
      (sumOfSquaresSchwartz X₀ X c u : 𝓢'(Rn n, ℂ)) := by
  rw [sumOfSquaresTD_apply, sumOfSquaresSchwartz_apply, map_add, map_add, map_sum,
    X₀.vfOpTD_toTemperedDistributionCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(X j).vfOpTD_toTemperedDistributionCLM, (X j).vfOpTD_toTemperedDistributionCLM]

/-- Bounded Sobolev action `P : H^s(ℝⁿ, ℂ) →L[ℂ] H^{s - 2}(ℝⁿ, ℂ)`. -/
def sumOfSquaresCLM (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (s : ℝ) : H^{s}(Rn n, ℂ) →L[ℂ] H^{s - 2}(Rn n, ℂ) :=
  (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s - 1)).comp (X₀.vfOpCLM s) +
    ∑ j : κ,
      (BesselPotentialSpace.inclusion (le_of_eq (by ring : s - 2 = s - 1 - 1))).comp
        (((X j).vfOpCLM (s - 1)).comp ((X j).vfOpCLM s)) +
    (BesselPotentialSpace.inclusion (by linarith : s - 2 ≤ s)).comp
      (BesselPotentialSpace.smulLeftCLM s c)

@[simp]
theorem toDistr_sumOfSquaresCLM (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (s : ℝ) (u : H^{s}(Rn n, ℂ)) :
    (sumOfSquaresCLM X₀ X c s u).toDistr = sumOfSquaresTD X₀ X c u.toDistr := by
  simp only [sumOfSquaresCLM, sumOfSquaresTD_apply, add_apply, sum_apply,
    BesselPotentialSpace.toDistr_add, toDistr_sum, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.toDistr_inclusion, SmoothCompactVF.toDistr_vfOpCLM,
    BesselPotentialSpace.toDistr_smulLeftCLM]

@[simp]
theorem sumOfSquaresCLM_toBesselPotentialSpaceCLM (X₀ : SmoothCompactVF n)
    (X : κ → SmoothCompactVF n) (c : 𝓢(Rn n, ℂ)) (s : ℝ) (u : 𝓢(Rn n, ℂ)) :
    sumOfSquaresCLM X₀ X c s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 2) 2 (sumOfSquaresSchwartz X₀ X c u) := by
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_sumOfSquaresCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, sumOfSquaresTD_toTemperedDistributionCLM]

/-- Sum-of-squares operator `P : H²(ℝⁿ, ℂ) →L[ℂ] H⁰(ℝⁿ, ℂ)`. -/
def sumOfSquaresH2 (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) : H^{2}(Rn n, ℂ) →L[ℂ] H^{0}(Rn n, ℂ) :=
  (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2 - 2)).comp
    (sumOfSquaresCLM X₀ X c 2)

@[simp]
theorem toDistr_sumOfSquaresH2 (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (u : H^{2}(Rn n, ℂ)) :
    (sumOfSquaresH2 X₀ X c u).toDistr = sumOfSquaresTD X₀ X c u.toDistr := by
  simp [sumOfSquaresH2]

@[simp]
theorem sumOfSquaresH2_toBesselPotentialSpaceCLM (X₀ : SmoothCompactVF n)
    (X : κ → SmoothCompactVF n) (c u : 𝓢(Rn n, ℂ)) :
    sumOfSquaresH2 X₀ X c (SchwartzMap.toBesselPotentialSpaceCLM 2 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 (sumOfSquaresSchwartz X₀ X c u) := by
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_sumOfSquaresH2, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, sumOfSquaresTD_toTemperedDistributionCLM]

/-! ### Section 3: Basic Energy Estimates and `H²` Integration by Parts -/

/-- **Basic energy inequality on `𝓢(ℝⁿ, ℂ)`**:
`∑ j, ‖X_j v‖_0² ≤ C * (|⟨P v, v⟩| + ‖v‖_0²)`. -/
theorem basic_energy_schwartz (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : 𝓢(Rn n, ℂ),
        ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz v) ^ 2 ≤
          C * (‖hInner (sumOfSquaresSchwartz X₀ X c v) v‖ + hNorm 0 v ^ 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := X₀.exists_abs_re_hInner_vfOpSchwartz_self_le
  obtain ⟨Cc, hCc0, hCc⟩ := exists_hNorm_smulLeftCLM_le 0 c
  have hdiv_each : ∀ j : κ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm 0 (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v) ≤ D * hNorm 0 v :=
    fun j ↦ exists_hNorm_smulLeftCLM_le 0 (X j).div
  choose D hD0 hD using hdiv_each
  let C := max 2 (2 * (C₀ + Cc) + ∑ j : κ, D j ^ 2)
  refine ⟨C, le_trans zero_le_two (le_max_left _ _), fun v ↦ ?_⟩
  have hP_re :
      (hInner (sumOfSquaresSchwartz X₀ X c v) v).re =
        (hInner (X₀.vfOpSchwartz v) v).re +
          ∑ j : κ, (hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) v).re +
          (hInner (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v) v).re := by
    rw [sumOfSquaresSchwartz_apply, hInner_add_left, hInner_add_left, hInner_sum_left]
    simp only [Complex.add_re, Complex.re_sum]
  have hXj_re (j : κ) :
      (hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) v).re =
        -hNorm 0 ((X j).vfOpSchwartz v) ^ 2 -
          (hInner ((X j).vfOpSchwartz v)
            (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v)).re := by
    rw [(X j).hInner_vfOpSchwartz_left, (X j).vfAdjointSchwartz_apply, hInner_sub_right,
      hInner_neg_right, Complex.sub_re, Complex.neg_re, hInner_self_re]
  have hXj_div (j : κ) :
      -(hInner ((X j).vfOpSchwartz v)
          (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v)).re ≤
        (1 / 2 : ℝ) * hNorm 0 ((X j).vfOpSchwartz v) ^ 2 +
          (1 / 2 : ℝ) * D j ^ 2 * hNorm 0 v ^ 2 := by
    have h1 : |(hInner ((X j).vfOpSchwartz v)
          (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v)).re| ≤
        hNorm 0 ((X j).vfOpSchwartz v) * (D j * hNorm 0 v) :=
      (Complex.abs_re_le_norm _).trans <|
        (norm_hInner_le _ _).trans <|
          mul_le_mul_of_nonneg_left (hD j v) (hNorm_nonneg 0 _)
    have h2 : -(hInner ((X j).vfOpSchwartz v)
          (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v)).re ≤
        hNorm 0 ((X j).vfOpSchwartz v) * (D j * hNorm 0 v) :=
      (neg_le_abs _).trans h1
    nlinarith [sq_nonneg (hNorm 0 ((X j).vfOpSchwartz v) - D j * hNorm 0 v)]
  have hsum_id :
      ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz v) ^ 2 =
        -(hInner (sumOfSquaresSchwartz X₀ X c v) v).re +
          (hInner (X₀.vfOpSchwartz v) v).re +
          (hInner (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v) v).re -
          ∑ j : κ, (hInner ((X j).vfOpSchwartz v)
            (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v)).re := by
    have hs :
        ∑ j : κ, (hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) v).re =
          -∑ j : κ, hNorm 0 ((X j).vfOpSchwartz v) ^ 2 -
            ∑ j : κ, (hInner ((X j).vfOpSchwartz v)
              (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v)).re := by
      simp_rw [hXj_re, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    linarith
  have hP_bd : -(hInner (sumOfSquaresSchwartz X₀ X c v) v).re ≤
      ‖hInner (sumOfSquaresSchwartz X₀ X c v) v‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hX0_bd : (hInner (X₀.vfOpSchwartz v) v).re ≤ C₀ * hNorm 0 v ^ 2 :=
    (le_abs_self _).trans (hC₀ v)
  have hc_bd : (hInner (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v) v).re ≤
      Cc * hNorm 0 v ^ 2 :=
    (le_abs_self _).trans <| (Complex.abs_re_le_norm _).trans <|
      (norm_hInner_le _ _).trans <| by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCc v) (hNorm_nonneg 0 v)
  have hdiv_sum :
      -∑ j : κ, (hInner ((X j).vfOpSchwartz v)
          (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v)).re ≤
        (1 / 2 : ℝ) * ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz v) ^ 2 +
          (1 / 2 : ℝ) * (∑ j : κ, D j ^ 2) * hNorm 0 v ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    calc _ ≤ ∑ j : κ, ((1 / 2 : ℝ) * hNorm 0 ((X j).vfOpSchwartz v) ^ 2 +
              (1 / 2 : ℝ) * D j ^ 2 * hNorm 0 v ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hXj_div j
      _ = (1 / 2 : ℝ) * ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz v) ^ 2 +
            (1 / 2 : ℝ) * (∑ j : κ, D j ^ 2) * hNorm 0 v ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have hmain : ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz v) ^ 2 ≤
      2 * ‖hInner (sumOfSquaresSchwartz X₀ X c v) v‖ +
        (2 * (C₀ + Cc) + ∑ j : κ, D j ^ 2) * hNorm 0 v ^ 2 := by
    linarith
  have hC1 : (2 : ℝ) ≤ C := le_max_left _ _
  have hC2 : 2 * (C₀ + Cc) + ∑ j : κ, D j ^ 2 ≤ C := le_max_right _ _
  nlinarith [norm_nonneg (hInner (sumOfSquaresSchwartz X₀ X c v) v), sq_nonneg (hNorm 0 v)]

/-- **Basic energy inequality on `H²(ℝⁿ, ℂ)`** by density of Schwartz space in `H²`. -/
theorem basic_energy_H2 (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : H^{2}(Rn n, ℂ),
        ∑ j : κ, ‖BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2 - 1)
            ((X j).vfOpCLM 2 v)‖ ^ 2 ≤
          C * (‖inner ℂ (sumOfSquaresH2 X₀ X c v)
              (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) v)‖ +
            ‖BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) v‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := basic_energy_schwartz X₀ X c
  refine ⟨C, hC0, fun v ↦ ?_⟩
  let inc0 : H^{2}(Rn n, ℂ) →L[ℂ] H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2)
  let inc1 : H^{2 - 1}(Rn n, ℂ) →L[ℂ] H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2 - 1)
  have hcontL : Continuous fun w : H^{2}(Rn n, ℂ) ↦
      ∑ j : κ, ‖inc1 ((X j).vfOpCLM 2 w)‖ ^ 2 :=
    continuous_finsetSum _ fun j _ ↦
      ((inc1.comp ((X j).vfOpCLM 2)).continuous.norm).pow 2
  have hcontR : Continuous fun w : H^{2}(Rn n, ℂ) ↦
      C * (‖inner ℂ (sumOfSquaresH2 X₀ X c w) (inc0 w)‖ + ‖inc0 w‖ ^ 2) :=
    continuous_const.mul
      ((((sumOfSquaresH2 X₀ X c).continuous.inner inc0.continuous).norm).add
        ((inc0.continuous.norm).pow 2))
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := Rn n) (F := ℂ) (p := 2) 2
      ENNReal.ofNat_ne_top).induction_on v (isClosed_le hcontL hcontR) fun u ↦ ?_
  have hL :
      ∑ j : κ, ‖inc1 ((X j).vfOpCLM 2 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 u))‖ ^ 2 =
        ∑ j : κ, hNorm 0 ((X j).vfOpSchwartz u) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inc1, SmoothCompactVF.vfOpCLM_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, hNorm_def]
  have hR : ‖inner ℂ (sumOfSquaresH2 X₀ X c (SchwartzMap.toBesselPotentialSpaceCLM 2 2 u))
        (inc0 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 u))‖ +
      ‖inc0 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 u)‖ ^ 2 =
      ‖hInner (sumOfSquaresSchwartz X₀ X c u) u‖ + hNorm 0 u ^ 2 := by
    simp only [inc0, sumOfSquaresH2_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, hInner_def, hNorm_def]
  rw [hL, hR]
  exact hC u

/-- Integration by parts for `X : SmoothCompactVF n` on `H²(ℝⁿ, ℂ)`:
`⟨X u, v⟩_{L²} = ⟨u, -X v - (div X) v⟩_{L²}`. -/
theorem inner_vfOpCLM_H2 (X : SmoothCompactVF n) (u v : H^{2}(Rn n, ℂ)) :
    inner ℂ
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (X.vfOpCLM 2 u))
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) v) =
      inner ℂ
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) u)
        (-(BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (X.vfOpCLM 2 v)) -
          BesselPotentialSpace.smulLeftCLM 0 X.div
            (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) v)) := by
  let inc0 : H^{2}(Rn n, ℂ) →L[ℂ] H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2)
  let inc1 : H^{2 - 1}(Rn n, ℂ) →L[ℂ] H^{0}(Rn n, ℂ) :=
    BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2 - 1)
  have h_u (φ : 𝓢(Rn n, ℂ)) :
      inner ℂ (inc1 (X.vfOpCLM 2 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ))) (inc0 v) =
        inner ℂ (inc0 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ))
          (-inc1 (X.vfOpCLM 2 v) - BesselPotentialSpace.smulLeftCLM 0 X.div (inc0 v)) := by
    have hcontL : Continuous fun w : H^{2}(Rn n, ℂ) ↦
        inner ℂ (inc1 (X.vfOpCLM 2 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ))) (inc0 w) :=
      continuous_const.inner inc0.continuous
    have hcontR : Continuous fun w : H^{2}(Rn n, ℂ) ↦
        inner ℂ (inc0 (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ))
          (-inc1 (X.vfOpCLM 2 w) - BesselPotentialSpace.smulLeftCLM 0 X.div (inc0 w)) :=
      continuous_const.inner
        (((inc1.comp (X.vfOpCLM 2)).continuous.neg).sub
          ((BesselPotentialSpace.smulLeftCLM 0 X.div).comp inc0).continuous)
    refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := Rn n) (F := ℂ) (p := 2) 2
        ENNReal.ofNat_ne_top).induction_on v (isClosed_eq hcontL hcontR) fun ψ ↦ ?_
    have hsm : BesselPotentialSpace.smulLeftCLM 0 X.div
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) ψ) := by
      refine BesselPotentialSpace.ext ?_
      rw [BesselPotentialSpace.toDistr_smulLeftCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    simp only [inc0, inc1, SmoothCompactVF.vfOpCLM_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, hsm]
    rw [← map_neg, ← map_sub, ← X.vfAdjointSchwartz_apply]
    exact X.hInner_vfOpSchwartz_left φ ψ
  have hcontL : Continuous fun w : H^{2}(Rn n, ℂ) ↦ inner ℂ (inc1 (X.vfOpCLM 2 w)) (inc0 v) :=
    (inc1.comp (X.vfOpCLM 2)).continuous.inner continuous_const
  have hcontR : Continuous fun w : H^{2}(Rn n, ℂ) ↦
      inner ℂ (inc0 w)
        (-inc1 (X.vfOpCLM 2 v) - BesselPotentialSpace.smulLeftCLM 0 X.div (inc0 v)) :=
    inc0.continuous.inner continuous_const
  exact (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := Rn n) (F := ℂ) (p := 2) 2
    ENNReal.ofNat_ne_top).induction_on u (isClosed_eq hcontL hcontR) h_u

/-- `L²` control of each `X_j v` by `‖P v‖_0 + ‖v‖_0`. -/
theorem exists_hNorm_vf_le (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : κ) (v : 𝓢(Rn n, ℂ)),
        hNorm 0 ((X j).vfOpSchwartz v) ≤
          C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := basic_energy_schwartz X₀ X c
  refine ⟨Real.sqrt C₀, Real.sqrt_nonneg _, fun j v ↦ ?_⟩
  have hsq : hNorm 0 ((X j).vfOpSchwartz v) ^ 2 ≤
      C₀ * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ^ 2 := by
    have hmem : hNorm 0 ((X j).vfOpSchwartz v) ^ 2 ≤
        ∑ i : κ, hNorm 0 ((X i).vfOpSchwartz v) ^ 2 :=
      Finset.single_le_sum (f := fun i : κ ↦ hNorm 0 ((X i).vfOpSchwartz v) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have h1 := hmem.trans (hC₀ v)
    have h2 : ‖hInner (sumOfSquaresSchwartz X₀ X c v) v‖ + hNorm 0 v ^ 2 ≤
        (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ^ 2 := by
      have hi := norm_hInner_le (sumOfSquaresSchwartz X₀ X c v) v
      nlinarith [hNorm_nonneg 0 (sumOfSquaresSchwartz X₀ X c v), hNorm_nonneg 0 v]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₀0)
  exact le_sqrt_mul_of_sq_le (hNorm_nonneg 0 _) hC₀0
    (add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)) hsq

/-- `L²` control of each formal adjoint `X_j^* v` by `‖P v‖_0 + ‖v‖_0`. -/
theorem exists_hNorm_vfAdjoint_le (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : κ) (v : 𝓢(Rn n, ℂ)),
        hNorm 0 ((X j).vfAdjointSchwartz v) ≤
          C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_hNorm_vf_le X₀ X c
  have hdiv : ∀ j : κ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm 0 (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v) ≤ D * hNorm 0 v :=
    fun j ↦ exists_hNorm_smulLeftCLM_le 0 (X j).div
  choose D hD0 hD using hdiv
  refine ⟨C₁ + ∑ j : κ, D j,
    add_nonneg hC₁0 (Finset.sum_nonneg fun j _ ↦ hD0 j), fun j v ↦ ?_⟩
  rw [(X j).vfAdjointSchwartz_apply]
  have hDj : D j ≤ ∑ i : κ, D i := Finset.single_le_sum (fun i _ ↦ hD0 i) (Finset.mem_univ j)
  calc hNorm 0 (-(X j).vfOpSchwartz v - SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v)
      ≤ hNorm 0 (-(X j).vfOpSchwartz v) +
          hNorm 0 (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v) := hNorm_sub_le _ _ _
    _ ≤ C₁ * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) + D j * hNorm 0 v := by
        rw [hNorm_neg]; exact add_le_add (hC₁ j v) (hD j v)
    _ ≤ (C₁ + ∑ i : κ, D i) * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
        nlinarith [hNorm_nonneg 0 (sumOfSquaresSchwartz X₀ X c v), hNorm_nonneg 0 v,
          Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hD0 i]

/-! ### Section 4: Operator Commutator Algebra on Schwartz Space -/

/-- Operator commutator `[A, B] = A ∘ B - B ∘ A` on `𝓢(ℝⁿ, ℂ)`. -/
def commOp (A B : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ)) :
    𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ) :=
  A.comp B - B.comp A

theorem commOp_apply (A B : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ)) (v : 𝓢(Rn n, ℂ)) :
    commOp A B v = A (B v) - B (A v) := by
  simp [commOp]

theorem commOp_vfOpSchwartz (X Y : SmoothCompactVF n) :
    commOp X.vfOpSchwartz Y.vfOpSchwartz = (X.lieBracket Y).vfOpSchwartz := by
  ext v x
  rw [commOp_apply, X.vfOpSchwartz_lieBracket Y v]

theorem commOp_smulLeftCLM_vfOpSchwartz (g : 𝓢(Rn n, ℂ)) (X : SmoothCompactVF n) :
    commOp (SchwartzMap.smulLeftCLM ℂ (g : Rn n → ℂ)) X.vfOpSchwartz =
      -SchwartzMap.smulLeftCLM ℂ (X.vfOpSchwartz g : Rn n → ℂ) := by
  ext v x
  rw [commOp_apply, X.vfOpSchwartz_smulLeftCLM g v]
  simp only [sub_apply, add_apply, neg_apply]
  abel

theorem commOp_sq (A T : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ)) (v : 𝓢(Rn n, ℂ)) :
    A (A (T v)) - T (A (A v)) =
      (2 : ℂ) • A (commOp A T v) - commOp A (commOp A T) v := by
  have h2 : (2 : ℂ) • A (commOp A T v) = A (commOp A T v) + A (commOp A T v) := by
    ext x; simp [two_mul]
  rw [h2]
  simp only [commOp_apply, map_sub]
  abel

theorem commOp_comp_right (A B C : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ)) (v : 𝓢(Rn n, ℂ)) :
    commOp A (B.comp C) v = commOp A B (C v) + B (commOp A C v) := by
  simp only [commOp_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

theorem doubleCommOp_comp_right (A B C : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ)) (v : 𝓢(Rn n, ℂ)) :
    commOp A (commOp A (B.comp C)) v =
      commOp A (commOp A B) (C v) + (2 : ℂ) • commOp A B (commOp A C v) +
        B (commOp A (commOp A C) v) := by
  have h2 : (2 : ℂ) • commOp A B (commOp A C v) =
      commOp A B (commOp A C v) + commOp A B (commOp A C v) := by
    ext x; simp [two_mul]
  rw [h2]
  simp only [commOp_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

theorem sumOfSquaresSchwartz_comm_expand (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (T : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ)) (v : 𝓢(Rn n, ℂ)) :
    sumOfSquaresSchwartz X₀ X c (T v) =
      T (sumOfSquaresSchwartz X₀ X c v) + commOp X₀.vfOpSchwartz T v +
        ∑ i : κ, ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v) -
          commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) +
        commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v := by
  have hcomm_sum :
      ∑ i : κ, ((X i).vfOpSchwartz ((X i).vfOpSchwartz (T v)) -
          T ((X i).vfOpSchwartz ((X i).vfOpSchwartz v))) =
        ∑ i : κ, ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v) -
          commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) :=
    Finset.sum_congr rfl fun i _ ↦ commOp_sq (X i).vfOpSchwartz T v
  rw [← hcomm_sum, Finset.sum_sub_distrib]
  simp only [sumOfSquaresSchwartz_apply, commOp_apply, map_add, map_sum]
  abel

theorem exists_hNorm_commOp_vf_bessel (X : SmoothCompactVF n) (r t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (t - r) (commOp X.vfOpSchwartz (besselOpSchwartz r) u) ≤ B * hNorm t u := by
  obtain ⟨B, hB0, hB⟩ := exists_hNorm_comm_besselOpSchwartz_vfOpSchwartz X r t
  refine ⟨B, hB0, fun u ↦ ?_⟩
  have hneg : commOp X.vfOpSchwartz (besselOpSchwartz r) u =
      -(besselOpSchwartz r (X.vfOpSchwartz u) - X.vfOpSchwartz (besselOpSchwartz r u)) := by
    rw [commOp_apply]; abel
  rw [hneg, hNorm_neg]
  exact hB u

theorem exists_hNorm_doubleCommOp_vf_bessel (X Y : SmoothCompactVF n) (r t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (t - r)
          (commOp X.vfOpSchwartz (commOp Y.vfOpSchwartz (besselOpSchwartz r)) u) ≤
          B * hNorm t u := by
  obtain ⟨B, hB0, hB⟩ := exists_hNorm_doubleComm_besselOpSchwartz_vfOpSchwartz X Y r t
  refine ⟨B, hB0, fun u ↦ ?_⟩
  have heq : commOp X.vfOpSchwartz (commOp Y.vfOpSchwartz (besselOpSchwartz r)) u =
      X.vfOpSchwartz
        (Y.vfOpSchwartz (besselOpSchwartz r u) - besselOpSchwartz r (Y.vfOpSchwartz u)) -
      (Y.vfOpSchwartz (besselOpSchwartz r (X.vfOpSchwartz u)) -
        besselOpSchwartz r (Y.vfOpSchwartz (X.vfOpSchwartz u))) := by
    simp only [commOp_apply]
  rw [heq]
  exact hB u

theorem exists_hNorm_commOp_smul_bessel (g : 𝓢(Rn n, ℂ)) (r t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (t - r + 1)
          (commOp (SchwartzMap.smulLeftCLM ℂ (g : Rn n → ℂ)) (besselOpSchwartz r) u) ≤
          B * hNorm t u := by
  obtain ⟨B, hB0, hB⟩ := exists_hNorm_comm_besselOpSchwartz_smulLeftCLM g r t
  refine ⟨B, hB0, fun u ↦ ?_⟩
  have hneg : commOp (SchwartzMap.smulLeftCLM ℂ (g : Rn n → ℂ)) (besselOpSchwartz r) u =
      -(besselOpSchwartz r (SchwartzMap.smulLeftCLM ℂ (g : Rn n → ℂ) u) -
        SchwartzMap.smulLeftCLM ℂ (g : Rn n → ℂ) (besselOpSchwartz r u)) := by
    rw [commOp_apply]; abel
  rw [hneg, hNorm_neg]
  exact hB u

/-- First commutator bound `[X, Λ^s W] : H^{r + s + 1} → H^r`. -/
theorem exists_hNorm_comm_vf_besselVF (X W : SmoothCompactVF n) (r s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm r (commOp X.vfOpSchwartz ((besselOpSchwartz s).comp W.vfOpSchwartz) v) ≤
          B * hNorm (r + s + 1) v := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_hNorm_commOp_vf_bessel X s (r + s)
  obtain ⟨CW, hCW0, hCW⟩ := W.exists_hNorm_vfOpSchwartz_le (r + s + 1)
  obtain ⟨Cbr, hCbr0, hCbr⟩ := (X.lieBracket W).exists_hNorm_vfOpSchwartz_le (r + s + 1)
  refine ⟨B₁ * CW + Cbr, add_nonneg (mul_nonneg hB₁0 hCW0) hCbr0, fun v ↦ ?_⟩
  rw [commOp_comp_right, commOp_vfOpSchwartz]
  have h1 : hNorm r (commOp X.vfOpSchwartz (besselOpSchwartz s) (W.vfOpSchwartz v)) ≤
      B₁ * CW * hNorm (r + s + 1) v := by
    have ha := hB₁ (W.vfOpSchwartz v)
    rw [add_sub_cancel_right] at ha
    have hb := hCW v
    rw [add_sub_cancel_right] at hb
    calc _ ≤ B₁ * hNorm (r + s) (W.vfOpSchwartz v) := ha
      _ ≤ B₁ * (CW * hNorm (r + s + 1) v) := mul_le_mul_of_nonneg_left hb hB₁0
      _ = B₁ * CW * hNorm (r + s + 1) v := by ring
  have h2 : hNorm r (besselOpSchwartz s ((X.lieBracket W).vfOpSchwartz v)) ≤
      Cbr * hNorm (r + s + 1) v := by
    rw [hNorm_besselOpSchwartz_eq]
    have hb := hCbr v
    rwa [add_sub_cancel_right] at hb
  calc _ ≤ hNorm r (commOp X.vfOpSchwartz (besselOpSchwartz s) (W.vfOpSchwartz v)) +
          hNorm r (besselOpSchwartz s ((X.lieBracket W).vfOpSchwartz v)) := hNorm_add_le _ _ _
    _ ≤ B₁ * CW * hNorm (r + s + 1) v + Cbr * hNorm (r + s + 1) v := add_le_add h1 h2
    _ = (B₁ * CW + Cbr) * hNorm (r + s + 1) v := by ring

/-- Second commutator bound `[X, [X, Λ^s W]] : H^{r + s + 1} → H^r`. -/
theorem exists_hNorm_doubleComm_vf_besselVF (X W : SmoothCompactVF n) (r s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm r (commOp X.vfOpSchwartz
            (commOp X.vfOpSchwartz ((besselOpSchwartz s).comp W.vfOpSchwartz)) v) ≤
          B * hNorm (r + s + 1) v := by
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_hNorm_doubleCommOp_vf_bessel X X s (r + s)
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_hNorm_commOp_vf_bessel X s (r + s)
  obtain ⟨CW, hCW0, hCW⟩ := W.exists_hNorm_vfOpSchwartz_le (r + s + 1)
  obtain ⟨C₁, hC₁0, hC₁⟩ := (X.lieBracket W).exists_hNorm_vfOpSchwartz_le (r + s + 1)
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    (X.lieBracket (X.lieBracket W)).exists_hNorm_vfOpSchwartz_le (r + s + 1)
  refine ⟨B₂ * CW + 2 * B₁ * C₁ + C₂,
    add_nonneg (add_nonneg (mul_nonneg hB₂0 hCW0)
      (mul_nonneg (mul_nonneg zero_le_two hB₁0) hC₁0)) hC₂0, fun v ↦ ?_⟩
  rw [doubleCommOp_comp_right, commOp_vfOpSchwartz, commOp_vfOpSchwartz]
  have h1 : hNorm r (commOp X.vfOpSchwartz
        (commOp X.vfOpSchwartz (besselOpSchwartz s)) (W.vfOpSchwartz v)) ≤
      B₂ * CW * hNorm (r + s + 1) v := by
    have ha := hB₂ (W.vfOpSchwartz v)
    rw [add_sub_cancel_right] at ha
    have hb := hCW v
    rw [add_sub_cancel_right] at hb
    calc _ ≤ B₂ * hNorm (r + s) (W.vfOpSchwartz v) := ha
      _ ≤ B₂ * (CW * hNorm (r + s + 1) v) := mul_le_mul_of_nonneg_left hb hB₂0
      _ = B₂ * CW * hNorm (r + s + 1) v := by ring
  have h2 : hNorm r ((2 : ℂ) • commOp X.vfOpSchwartz (besselOpSchwartz s)
        ((X.lieBracket W).vfOpSchwartz v)) ≤
      2 * B₁ * C₁ * hNorm (r + s + 1) v := by
    rw [hNorm_smul, Complex.norm_ofNat]
    have ha := hB₁ ((X.lieBracket W).vfOpSchwartz v)
    rw [add_sub_cancel_right] at ha
    have hb := hC₁ v
    rw [add_sub_cancel_right] at hb
    calc _ ≤ 2 * (B₁ * (C₁ * hNorm (r + s + 1) v)) :=
          mul_le_mul_of_nonneg_left
            (ha.trans (mul_le_mul_of_nonneg_left hb hB₁0)) zero_le_two
      _ = 2 * B₁ * C₁ * hNorm (r + s + 1) v := by ring
  have h3 : hNorm r (besselOpSchwartz s ((X.lieBracket (X.lieBracket W)).vfOpSchwartz v)) ≤
      C₂ * hNorm (r + s + 1) v := by
    rw [hNorm_besselOpSchwartz_eq]
    have hb := hC₂ v
    rwa [add_sub_cancel_right] at hb
  calc _ ≤ (hNorm r _ + hNorm r _) + hNorm r _ :=
        (hNorm_add_le _ _ _).trans (add_le_add (hNorm_add_le _ _ _) le_rfl)
    _ ≤ (B₂ * CW * hNorm (r + s + 1) v + 2 * B₁ * C₁ * hNorm (r + s + 1) v) +
          C₂ * hNorm (r + s + 1) v := add_le_add (add_le_add h1 h2) h3
    _ = (B₂ * CW + 2 * B₁ * C₁ + C₂) * hNorm (r + s + 1) v := by ring

/-- First commutator bound `[M_g, Λ^s W] : H^{r + s} → H^r`. -/
theorem exists_hNorm_comm_smul_besselVF (g : 𝓢(Rn n, ℂ)) (W : SmoothCompactVF n) (r s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm r (commOp (SchwartzMap.smulLeftCLM ℂ (g : Rn n → ℂ))
            ((besselOpSchwartz s).comp W.vfOpSchwartz) v) ≤
          B * hNorm (r + s) v := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_hNorm_commOp_smul_bessel g s (r + s - 1)
  obtain ⟨CW, hCW0, hCW⟩ := W.exists_hNorm_vfOpSchwartz_le (r + s)
  obtain ⟨Cwg, hCwg0, hCwg⟩ := exists_hNorm_smulLeftCLM_le (r + s) (W.vfOpSchwartz g)
  refine ⟨B₁ * CW + Cwg, add_nonneg (mul_nonneg hB₁0 hCW0) hCwg0, fun v ↦ ?_⟩
  rw [commOp_comp_right, commOp_smulLeftCLM_vfOpSchwartz]
  have h1 : hNorm r (commOp (SchwartzMap.smulLeftCLM ℂ (g : Rn n → ℂ))
        (besselOpSchwartz s) (W.vfOpSchwartz v)) ≤
      B₁ * CW * hNorm (r + s) v := by
    have ha := hB₁ (W.vfOpSchwartz v)
    have heq : r + s - 1 - s + 1 = r := by ring
    rw [heq] at ha
    calc _ ≤ B₁ * hNorm (r + s - 1) (W.vfOpSchwartz v) := ha
      _ ≤ B₁ * (CW * hNorm (r + s) v) := mul_le_mul_of_nonneg_left (hCW v) hB₁0
      _ = B₁ * CW * hNorm (r + s) v := by ring
  have h2 : hNorm r (besselOpSchwartz s
        ((-SchwartzMap.smulLeftCLM ℂ (W.vfOpSchwartz g : Rn n → ℂ)) v)) ≤
      Cwg * hNorm (r + s) v := by
    rw [neg_apply, map_neg, hNorm_neg, hNorm_besselOpSchwartz_eq]
    exact hCwg v
  calc _ ≤ hNorm r _ + hNorm r _ := hNorm_add_le _ _ _
    _ ≤ B₁ * CW * hNorm (r + s) v + Cwg * hNorm (r + s) v := add_le_add h1 h2
    _ = (B₁ * CW + Cwg) * hNorm (r + s) v := by ring

/-! ### Section 5: Kohn's Fundamental Lemma and Base Bracket Steps -/

/-- **Kohn's fundamental lemma**: for any smooth compactly supported vector field `W` and any
`s ≤ -1`, `‖X_j (Λ^s W v)‖_0 ≤ C (‖P v‖_0 + ‖v‖_0)`. -/
theorem kohn_fundamental_lemma (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (W : SmoothCompactVF n) {s : ℝ} (hs : s ≤ -1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : κ) (v : 𝓢(Rn n, ℂ)),
        hNorm 0 ((X j).vfOpSchwartz (besselOpSchwartz s (W.vfOpSchwartz v))) ≤
          C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := basic_energy_schwartz X₀ X c
  obtain ⟨CW, hCW0, hCW⟩ := W.exists_hNorm_vfOpSchwartz_le (s + 1)
  obtain ⟨CX0, hCX00, hCX0⟩ := exists_hNorm_comm_vf_besselVF X₀ W 0 s
  obtain ⟨Cc, hCc0, hCc⟩ := exists_hNorm_comm_smul_besselVF c W 0 s
  have hC1_each : ∀ j : κ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm 0 (commOp (X j).vfOpSchwartz ((besselOpSchwartz s).comp W.vfOpSchwartz) v) ≤
          B * hNorm (0 + s + 1) v := fun j ↦ exists_hNorm_comm_vf_besselVF (X j) W 0 s
  have hC2_each : ∀ j : κ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm 0 (commOp (X j).vfOpSchwartz
            (commOp (X j).vfOpSchwartz ((besselOpSchwartz s).comp W.vfOpSchwartz)) v) ≤
          B * hNorm (0 + s + 1) v := fun j ↦ exists_hNorm_doubleComm_vf_besselVF (X j) W 0 s
  have hdiv_each : ∀ j : κ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm 0 (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) v) ≤ D * hNorm 0 v :=
    fun j ↦ exists_hNorm_smulLeftCLM_le 0 (X j).div
  choose B₁ hB₁0 hB₁ using hC1_each
  choose B₂ hB₂0 hB₂ using hC2_each
  choose D hD0 hD using hdiv_each
  let T : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ) := (besselOpSchwartz s).comp W.vfOpSchwartz
  let η : ℝ := 1 / (2 * max C₀ 1)
  have hηpos : 0 < η := by positivity
  have hC0η : C₀ * η ≤ 1 / 2 := by
    dsimp only [η]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [le_max_left C₀ 1]
  let K : ℝ :=
    CW ^ 2 + CX0 * CW + Cc * CW + CW ^ 2 +
      ∑ j : κ, (B₁ j ^ 2 / η + 2 * B₁ j * D j * CW + B₂ j * CW)
  have hK0 : 0 ≤ K := by
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg hCX00 hCW0)) (mul_nonneg hCc0 hCW0)) (sq_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hB₁0 j)) (hD0 j)) hCW0))
        (mul_nonneg (hB₂0 j) hCW0))
  refine ⟨Real.sqrt (2 * C₀ * K), Real.sqrt_nonneg _, fun j v ↦ ?_⟩
  let P := sumOfSquaresSchwartz X₀ X c
  let M : ℝ := hNorm 0 (P v) + hNorm 0 v
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hT_le (u : 𝓢(Rn n, ℂ)) : hNorm 0 (T u) ≤ CW * hNorm 0 u := by
    change hNorm 0 (besselOpSchwartz s (W.vfOpSchwartz u)) ≤ CW * hNorm 0 u
    rw [hNorm_besselOpSchwartz_eq, zero_add]
    have h1 := hCW u
    rw [add_sub_cancel_right] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hNorm_mono (by linarith) u) hCW0)
  have hTv : hNorm 0 (T v) ≤ CW * M := (hT_le v).trans (by nlinarith [hNorm_nonneg 0 (P v)])
  have hPT_eq := sumOfSquaresSchwartz_comm_expand X₀ X c T v
  have hinner_TP : ‖hInner (T (P v)) (T v)‖ ≤ CW ^ 2 * M ^ 2 := by
    calc _ ≤ hNorm 0 (T (P v)) * hNorm 0 (T v) := norm_hInner_le _ _
      _ ≤ (CW * hNorm 0 (P v)) * (CW * hNorm 0 v) :=
          mul_le_mul (hT_le (P v)) (hT_le v) (hNorm_nonneg 0 _)
            (mul_nonneg hCW0 (hNorm_nonneg 0 _))
      _ ≤ CW * CW * M ^ 2 :=
          prod_le_mul_sum_sq hCW0 hCW0 (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
      _ = CW ^ 2 * M ^ 2 := by ring
  have hinner_X0 : ‖hInner (commOp X₀.vfOpSchwartz T v) (T v)‖ ≤ CX0 * CW * M ^ 2 := by
    have h1 : hNorm 0 (commOp X₀.vfOpSchwartz T v) ≤ CX0 * hNorm 0 v :=
      (hCX0 v).trans (mul_le_mul_of_nonneg_left (hNorm_mono (by linarith) v) hCX00)
    calc _ ≤ hNorm 0 (commOp X₀.vfOpSchwartz T v) * hNorm 0 (T v) := norm_hInner_le _ _
      _ ≤ (CX0 * hNorm 0 v) * (CW * hNorm 0 v) :=
          mul_le_mul h1 (hT_le v) (hNorm_nonneg 0 _) (mul_nonneg hCX00 (hNorm_nonneg 0 _))
      _ ≤ CX0 * CW * M ^ 2 :=
          prod_self_le_mul_sum_sq hCX00 hCW0 (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hinner_c :
      ‖hInner (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) (T v)‖ ≤
        Cc * CW * M ^ 2 := by
    have h1 : hNorm 0 (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) ≤
        Cc * hNorm 0 v :=
      (hCc v).trans (mul_le_mul_of_nonneg_left (hNorm_mono (by linarith) v) hCc0)
    calc _ ≤ _ := norm_hInner_le _ _
      _ ≤ (Cc * hNorm 0 v) * (CW * hNorm 0 v) :=
          mul_le_mul h1 (hT_le v) (hNorm_nonneg 0 _) (mul_nonneg hCc0 (hNorm_nonneg 0 _))
      _ ≤ Cc * CW * M ^ 2 :=
          prod_self_le_mul_sum_sq hCc0 hCW0 (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hinner_Xi (i : κ) :
      ‖hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v) -
          commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) (T v)‖ ≤
        η * hNorm 0 ((X i).vfOpSchwartz (T v)) ^ 2 +
          (B₁ i ^ 2 / η + 2 * B₁ i * D i * CW + B₂ i * CW) * M ^ 2 := by
    rw [hInner_sub_left]
    have hsub1 :
        ‖hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v)) (T v)‖ ≤
          η * hNorm 0 ((X i).vfOpSchwartz (T v)) ^ 2 +
            (B₁ i ^ 2 / η + 2 * B₁ i * D i * CW) * M ^ 2 := by
      have hsm : hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v)) (T v) =
          (2 : ℂ) * hInner (commOp (X i).vfOpSchwartz T v) ((X i).vfAdjointSchwartz (T v)) := by
        rw [hInner_two_smul_left, (X i).hInner_vfOpSchwartz_left]
      rw [hsm, norm_mul, Complex.norm_ofNat]
      have hc1 : hNorm 0 (commOp (X i).vfOpSchwartz T v) ≤ B₁ i * hNorm 0 v :=
        (hB₁ i v).trans (mul_le_mul_of_nonneg_left (hNorm_mono (by linarith) v) (hB₁0 i))
      have hc1M : hNorm 0 (commOp (X i).vfOpSchwartz T v) ≤ B₁ i * M :=
        hc1.trans (by nlinarith [hB₁0 i, hNorm_nonneg 0 (P v)])
      have hadj : hNorm 0 ((X i).vfAdjointSchwartz (T v)) ≤
          hNorm 0 ((X i).vfOpSchwartz (T v)) + D i * CW * M := by
        rw [(X i).vfAdjointSchwartz_apply]
        calc _ ≤ hNorm 0 (-(X i).vfOpSchwartz (T v)) +
                hNorm 0 (SchwartzMap.smulLeftCLM ℂ ((X i).div : Rn n → ℂ) (T v)) :=
              hNorm_sub_le _ _ _
          _ ≤ hNorm 0 ((X i).vfOpSchwartz (T v)) + D i * (CW * M) := by
              rw [hNorm_neg]
              exact add_le_add le_rfl ((hD i (T v)).trans (mul_le_mul_of_nonneg_left hTv (hD0 i)))
          _ = hNorm 0 ((X i).vfOpSchwartz (T v)) + D i * CW * M := by ring
      have hprod : 2 * ‖hInner (commOp (X i).vfOpSchwartz T v)
            ((X i).vfAdjointSchwartz (T v))‖ ≤
          2 * (B₁ i * M) * (hNorm 0 ((X i).vfOpSchwartz (T v)) + D i * CW * M) := by
        have h := (norm_hInner_le _ _).trans
          (mul_le_mul hc1M hadj (hNorm_nonneg 0 _) (mul_nonneg (hB₁0 i) hM0))
        linarith
      have hyoung := two_mul_le_young (a := B₁ i * M) (b := hNorm 0 ((X i).vfOpSchwartz (T v)))
        hηpos
      have hdiv_eq : (B₁ i * M) ^ 2 / η = B₁ i ^ 2 / η * M ^ 2 := by ring
      rw [hdiv_eq] at hyoung
      linarith
    have hsub2 :
        ‖hInner (commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) (T v)‖ ≤
          B₂ i * CW * M ^ 2 := by
      have hc2 : hNorm 0 (commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) ≤
          B₂ i * hNorm 0 v :=
        (hB₂ i v).trans (mul_le_mul_of_nonneg_left (hNorm_mono (by linarith) v) (hB₂0 i))
      calc _ ≤ _ := norm_hInner_le _ _
        _ ≤ (B₂ i * hNorm 0 v) * (CW * hNorm 0 v) :=
            mul_le_mul hc2 (hT_le v) (hNorm_nonneg 0 _)
              (mul_nonneg (hB₂0 i) (hNorm_nonneg 0 _))
        _ ≤ B₂ i * CW * M ^ 2 :=
            prod_self_le_mul_sum_sq (hB₂0 i) hCW0 (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
    calc _ ≤ ‖hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v)) (T v)‖ +
            ‖hInner (commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) (T v)‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith
  have hinner_P : ‖hInner (P (T v)) (T v)‖ + hNorm 0 (T v) ^ 2 ≤
      η * ∑ i : κ, hNorm 0 ((X i).vfOpSchwartz (T v)) ^ 2 + K * M ^ 2 := by
    rw [show P (T v) = _ from hPT_eq, hInner_add_left, hInner_add_left, hInner_add_left,
      hInner_sum_left]
    have htri : ‖hInner (T (P v)) (T v) + hInner (commOp X₀.vfOpSchwartz T v) (T v) +
          (∑ i : κ, hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v) -
              commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) (T v)) +
          hInner (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) (T v)‖ ≤
        ‖hInner (T (P v)) (T v)‖ + ‖hInner (commOp X₀.vfOpSchwartz T v) (T v)‖ +
          (∑ i : κ, ‖hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v) -
              commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) (T v)‖) +
          ‖hInner (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) (T v)‖ := by
      have t1 := norm_add_le
        (hInner (T (P v)) (T v) + hInner (commOp X₀.vfOpSchwartz T v) (T v) +
          ∑ i : κ, hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v) -
            commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) (T v))
        (hInner (commOp (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ)) T v) (T v))
      have t2 := norm_add_le
        (hInner (T (P v)) (T v) + hInner (commOp X₀.vfOpSchwartz T v) (T v))
        (∑ i : κ, hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v) -
          commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) (T v))
      have t3 := norm_add_le (hInner (T (P v)) (T v)) (hInner (commOp X₀.vfOpSchwartz T v) (T v))
      have t4 := norm_sum_le Finset.univ fun i : κ ↦
        hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v) -
          commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) (T v)
      linarith
    have hsum_i :
        ∑ i : κ, ‖hInner ((2 : ℂ) • (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T v) -
            commOp (X i).vfOpSchwartz (commOp (X i).vfOpSchwartz T) v) (T v)‖ ≤
          η * ∑ i : κ, hNorm 0 ((X i).vfOpSchwartz (T v)) ^ 2 +
            (∑ i : κ, (B₁ i ^ 2 / η + 2 * B₁ i * D i * CW + B₂ i * CW)) * M ^ 2 := by
      calc _ ≤ ∑ i : κ, (η * hNorm 0 ((X i).vfOpSchwartz (T v)) ^ 2 +
                (B₁ i ^ 2 / η + 2 * B₁ i * D i * CW + B₂ i * CW) * M ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hinner_Xi i
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hTv_sq : hNorm 0 (T v) ^ 2 ≤ CW ^ 2 * M ^ 2 := by
      nlinarith [hNorm_nonneg 0 (T v), hTv, mul_nonneg hCW0 hM0]
    dsimp only [K]
    linarith
  have henergy := (hC₀ (T v)).trans (mul_le_mul_of_nonneg_left hinner_P hC₀0)
  have hsum_le : ∑ i : κ, hNorm 0 ((X i).vfOpSchwartz (T v)) ^ 2 ≤ 2 * C₀ * K * M ^ 2 := by
    have hS0 : 0 ≤ ∑ i : κ, hNorm 0 ((X i).vfOpSchwartz (T v)) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  have hsingle : hNorm 0 ((X j).vfOpSchwartz (T v)) ^ 2 ≤ 2 * C₀ * K * M ^ 2 :=
    (Finset.single_le_sum (f := fun i : κ ↦ hNorm 0 ((X i).vfOpSchwartz (T v)) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hsum_le
  exact le_sqrt_mul_of_sq_le (hNorm_nonneg 0 _) (by positivity) hM0 hsingle

/-- **Shifted Kohn fundamental lemma**: for any `W : SmoothCompactVF n` and any `r : ℝ`,
both `X_j (Λ^{r - 2} W v)` and `X_j^* (Λ^{r - 2} W v)` have `H^{1 - r}` norm controlled by
`C (‖P v‖_0 + ‖v‖_0)`. -/
theorem kohn_fundamental_shifted (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (W : SmoothCompactVF n) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : κ) (v : 𝓢(Rn n, ℂ)),
        hNorm (1 - r) ((X j).vfOpSchwartz (besselOpSchwartz (r - 2) (W.vfOpSchwartz v))) ≤
            C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) ∧
        hNorm (1 - r) ((X j).vfAdjointSchwartz (besselOpSchwartz (r - 2) (W.vfOpSchwartz v))) ≤
            C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := kohn_fundamental_lemma X₀ X c W (s := -1) le_rfl
  obtain ⟨CW, hCW0, hCW⟩ := W.exists_hNorm_vfOpSchwartz_le 0
  have hcomm_each : ∀ j : κ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (1 - r - (1 - r))
          (besselOpSchwartz (1 - r) ((X j).vfOpSchwartz u) -
            (X j).vfOpSchwartz (besselOpSchwartz (1 - r) u)) ≤ B * hNorm (1 - r) u :=
    fun j ↦ exists_hNorm_comm_besselOpSchwartz_vfOpSchwartz (X j) (1 - r) (1 - r)
  have hdiv_each : ∀ j : κ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (1 - r) (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) u) ≤
          D * hNorm (1 - r) u :=
    fun j ↦ exists_hNorm_smulLeftCLM_le (1 - r) (X j).div
  choose B hB0 hB using hcomm_each
  choose D hD0 hD using hdiv_each
  let C_main := C₁ + (∑ j : κ, B j) * CW
  let C := C_main + (∑ j : κ, D j) * CW
  have hCmain0 : 0 ≤ C_main :=
    add_nonneg hC₁0 (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hB0 j) hCW0)
  have hC0 : 0 ≤ C :=
    add_nonneg hCmain0 (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hD0 j) hCW0)
  refine ⟨C, hC0, fun j v ↦ ?_⟩
  let u := besselOpSchwartz (r - 2) (W.vfOpSchwartz v)
  let M := hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v
  have hM_ge : hNorm 0 v ≤ M := le_add_of_nonneg_left (hNorm_nonneg 0 _)
  have hu_norm : hNorm (1 - r) u ≤ CW * hNorm 0 v := by
    dsimp only [u]
    rw [hNorm_besselOpSchwartz_eq]
    have heq : 1 - r + (r - 2) = 0 - 1 := by ring
    rw [heq]
    exact hCW v
  have hX_bd : hNorm (1 - r) ((X j).vfOpSchwartz u) ≤ C_main * M := by
    have hnorm0 : hNorm (1 - r) ((X j).vfOpSchwartz u) =
        hNorm 0 (besselOpSchwartz (1 - r) ((X j).vfOpSchwartz u)) := by
      rw [hNorm_besselOpSchwartz_eq, zero_add]
    rw [hnorm0]
    have hsplit : besselOpSchwartz (1 - r) ((X j).vfOpSchwartz u) =
        (X j).vfOpSchwartz (besselOpSchwartz (-1) (W.vfOpSchwartz v)) +
          (besselOpSchwartz (1 - r) ((X j).vfOpSchwartz u) -
            (X j).vfOpSchwartz (besselOpSchwartz (1 - r) u)) := by
      have hcomp : besselOpSchwartz (1 - r) u = besselOpSchwartz (-1) (W.vfOpSchwartz v) := by
        dsimp only [u]
        rw [besselOpSchwartz_comp]
        have h12 : (1 - r) + (r - 2) = -1 := by ring
        rw [h12]
      rw [hcomp]
      abel
    rw [hsplit]
    have hc := hB j u
    rw [sub_self] at hc
    have hBj : B j ≤ ∑ i : κ, B i := Finset.single_le_sum (fun i _ ↦ hB0 i) (Finset.mem_univ j)
    have hterm2 : B j * (CW * hNorm 0 v) ≤ ((∑ i : κ, B i) * CW) * M := by
      calc B j * (CW * hNorm 0 v) = (B j * CW) * hNorm 0 v := by ring
        _ ≤ ((∑ i : κ, B i) * CW) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right hBj hCW0) hM_ge (hNorm_nonneg 0 v)
              (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hB0 i) hCW0)
    calc _ ≤ hNorm 0 ((X j).vfOpSchwartz (besselOpSchwartz (-1) (W.vfOpSchwartz v))) +
            hNorm 0 (besselOpSchwartz (1 - r) ((X j).vfOpSchwartz u) -
              (X j).vfOpSchwartz (besselOpSchwartz (1 - r) u)) := hNorm_add_le _ _ _
      _ ≤ C₁ * M + B j * (CW * hNorm 0 v) :=
          add_le_add (hC₁ j v) (hc.trans (mul_le_mul_of_nonneg_left hu_norm (hB0 j)))
      _ ≤ C₁ * M + ((∑ i : κ, B i) * CW) * M := add_le_add le_rfl hterm2
      _ = C_main * M := by dsimp only [C_main]; ring
  refine ⟨hX_bd.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hD0 i) hCW0))
    (add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _))), ?_⟩
  rw [(X j).vfAdjointSchwartz_apply]
  have hDj : D j ≤ ∑ i : κ, D i := Finset.single_le_sum (fun i _ ↦ hD0 i) (Finset.mem_univ j)
  have htermD : D j * (CW * hNorm 0 v) ≤ ((∑ i : κ, D i) * CW) * M := by
    calc D j * (CW * hNorm 0 v) = (D j * CW) * hNorm 0 v := by ring
      _ ≤ ((∑ i : κ, D i) * CW) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_right hDj hCW0) hM_ge (hNorm_nonneg 0 v)
            (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hD0 i) hCW0)
  calc hNorm (1 - r) (-(X j).vfOpSchwartz u -
        SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) u)
      ≤ hNorm (1 - r) (-(X j).vfOpSchwartz u) +
          hNorm (1 - r) (SchwartzMap.smulLeftCLM ℂ ((X j).div : Rn n → ℂ) u) :=
        hNorm_sub_le _ _ _
    _ ≤ C_main * M + D j * (CW * hNorm 0 v) := by
        rw [hNorm_neg]
        exact add_le_add hX_bd ((hD j u).trans (mul_le_mul_of_nonneg_left hu_norm (hD0 j)))
    _ ≤ C_main * M + ((∑ i : κ, D i) * CW) * M := add_le_add le_rfl htermD
    _ = C * M := by dsimp only [C]; ring

/-- **Drift base case**: `‖X₀ v‖_{-1/2} ≤ C (‖P v‖_0 + ‖v‖_0)`. -/
theorem kohn_drift_base (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (-1 / 2) (X₀.vfOpSchwartz v) ≤
          C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_hNorm_vf_le X₀ X c
  obtain ⟨CF, hCF0, hCF⟩ := kohn_fundamental_shifted X₀ X c X₀ 1
  obtain ⟨CX0, hCX00, hCX0⟩ := X₀.exists_hNorm_vfOpSchwartz_le 0
  obtain ⟨Cc, hCc0, hCc⟩ := exists_hNorm_smulLeftCLM_le 0 c
  let K : ℝ := CX0 + Cc * CX0 + (Fintype.card κ : ℝ) * (C₁ * CF)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun v ↦ ?_⟩
  let P := sumOfSquaresSchwartz X₀ X c
  let M : ℝ := hNorm 0 (P v) + hNorm 0 v
  let A : 𝓢(Rn n, ℂ) := besselOpSchwartz (-1) (X₀.vfOpSchwartz v)
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hA0 : hNorm 0 A ≤ CX0 * hNorm 0 v := by
    dsimp only [A]
    rw [hNorm_besselOpSchwartz_eq, zero_add]
    have h := hCX0 v
    rwa [zero_sub] at h
  have hsq_eq : hNorm (-1 / 2) (X₀.vfOpSchwartz v) ^ 2 =
      ‖hInner (X₀.vfOpSchwartz v) A‖ := by
    rw [hNorm_sq_from_hInner]
    have h2 : (2 : ℝ) * (-1 / 2) = -1 := by ring
    rw [h2]
  have hX0_eq : X₀.vfOpSchwartz v =
      P v - ∑ j : κ, (X j).vfOpSchwartz ((X j).vfOpSchwartz v) -
        SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v := by
    rw [sumOfSquaresSchwartz_apply]; abel
  have hsq_le : hNorm (-1 / 2) (X₀.vfOpSchwartz v) ^ 2 ≤ K * M ^ 2 := by
    rw [hsq_eq, hX0_eq, hInner_sub_left, hInner_sub_left, hInner_sum_left]
    have htri : ‖hInner (P v) A -
          (∑ j : κ, hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) A) -
          hInner (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v) A‖ ≤
        ‖hInner (P v) A‖ +
          (∑ j : κ, ‖hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) A‖) +
          ‖hInner (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v) A‖ := by
      have t1 := norm_sub_le
        (hInner (P v) A - ∑ j : κ, hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) A)
        (hInner (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v) A)
      have t2 := norm_sub_le (hInner (P v) A)
        (∑ j : κ, hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) A)
      have t3 := norm_sum_le Finset.univ fun j : κ ↦
        hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) A
      linarith
    have hP_bd : ‖hInner (P v) A‖ ≤ CX0 * M ^ 2 := by
      calc _ ≤ hNorm 0 (P v) * hNorm 0 A := norm_hInner_le _ _
        _ ≤ (1 * hNorm 0 (P v)) * (CX0 * hNorm 0 v) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hA0 (hNorm_nonneg 0 _)
        _ ≤ 1 * CX0 * M ^ 2 :=
            prod_le_mul_sum_sq zero_le_one hCX00 (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
        _ = CX0 * M ^ 2 := by ring
    have hc_bd :
        ‖hInner (SchwartzMap.smulLeftCLM ℂ (c : Rn n → ℂ) v) A‖ ≤ Cc * CX0 * M ^ 2 := by
      calc _ ≤ _ := norm_hInner_le _ _
        _ ≤ (Cc * hNorm 0 v) * (CX0 * hNorm 0 v) :=
            mul_le_mul (hCc v) hA0 (hNorm_nonneg 0 _) (mul_nonneg hCc0 (hNorm_nonneg 0 _))
        _ ≤ Cc * CX0 * M ^ 2 :=
            prod_self_le_mul_sum_sq hCc0 hCX00 (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
    have hXj_bd (j : κ) : ‖hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) A‖ ≤
        C₁ * CF * M ^ 2 := by
      rw [(X j).hInner_vfOpSchwartz_left]
      have hF := (hCF j v).2
      have h10 : (1 : ℝ) - 1 = 0 := by ring
      have h12 : (1 : ℝ) - 2 = -1 := by ring
      rw [h10, h12] at hF
      calc _ ≤ hNorm 0 ((X j).vfOpSchwartz v) * hNorm 0 ((X j).vfAdjointSchwartz A) :=
            norm_hInner_le _ _
        _ ≤ (C₁ * M) * (CF * M) :=
            mul_le_mul (hC₁ j v) hF (hNorm_nonneg 0 _) (mul_nonneg hC₁0 hM0)
        _ = C₁ * CF * M ^ 2 := by ring
    have hsum_bd : ∑ j : κ, ‖hInner ((X j).vfOpSchwartz ((X j).vfOpSchwartz v)) A‖ ≤
        (Fintype.card κ : ℝ) * (C₁ * CF) * M ^ 2 := by
      calc _ ≤ ∑ _j : κ, C₁ * CF * M ^ 2 := Finset.sum_le_sum fun j _ ↦ hXj_bd j
        _ = (Fintype.card κ : ℝ) * (C₁ * CF) * M ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    dsimp only [K]
    linarith
  exact le_sqrt_mul_of_sq_le (hNorm_nonneg _ _) hK0 hM0 hsq_le

/-- **Inductive bracket step with `X_j`**: if `‖Z v‖_{ε - 1} ≤ C_Z (‖P v‖_0 + ‖v‖_0)` with
`0 < ε ≤ 1/2`, then `‖[X_j, Z] v‖_{ε/2 - 1} ≤ C (‖P v‖_0 + ‖v‖_0)`. -/
theorem kohn_bracket_vf (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (j : κ) (Z : SmoothCompactVF n) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hZ : ∃ C_Z : ℝ, 0 ≤ C_Z ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε - 1) (Z.vfOpSchwartz v) ≤
          C_Z * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : 𝓢(Rn n, ℂ),
        hNorm (ε / 2 - 1) (((X j).lieBracket Z).vfOpSchwartz v) ≤
          C * (hNorm 0 (sumOfSquaresSchwartz X₀ X c v) + hNorm 0 v) := by
  let W := (X j).lieBracket Z
  obtain ⟨CZ, hCZ0, hCZ⟩ := hZ
  obtain ⟨CF, hCF0, hCF⟩ := kohn_fundamental_shifted X₀ X c W ε
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_hNorm_vf_le X₀ X c
  obtain ⟨CW, hCW0, hCW⟩ := W.exists_hNorm_vfOpSchwartz_le (ε - 1)
  obtain ⟨Ccm, hCcm0, hCcm⟩ := exists_hNorm_comm_vf_besselVF Z W 0 (ε - 2)
  obtain ⟨Cdz, hCdz0, hCdz⟩ := exists_hNorm_smulLeftCLM_le 0 Z.div
  let K : ℝ := CZ * CF + C₁ * (CW * CZ + Ccm + Cdz * CW)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun v ↦ ?_⟩
  let P := sumOfSquaresSchwartz X₀ X c
  let M : ℝ := hNorm 0 (P v) + hNorm 0 v
  let A : 𝓢(Rn n, ℂ) := besselOpSchwartz (ε - 2) (W.vfOpSchwartz v)
  have hM0 : 0 ≤ M := add_nonneg (hNorm_nonneg 0 _) (hNorm_nonneg 0 _)
  have hsq_eq : hNorm (ε / 2 - 1) (W.vfOpSchwartz v) ^ 2 =
      ‖hInner (W.vfOpSchwartz v) A‖ := by
    rw [hNorm_sq_from_hInner]
    have h2 : 2 * (ε / 2 - 1) = ε - 2 := by ring
    rw [h2]
  have hsplit : hInner (W.vfOpSchwartz v) A =
      hInner (Z.vfOpSchwartz v) ((X j).vfAdjointSchwartz A) -
        hInner ((X j).vfOpSchwartz v) (Z.vfAdjointSchwartz A) := by
    rw [show W.vfOpSchwartz v = (X j).vfOpSchwartz (Z.vfOpSchwartz v) -
        Z.vfOpSchwartz ((X j).vfOpSchwartz v) from (X j).vfOpSchwartz_lieBracket Z v,
      hInner_sub_left]
    congr 1
    · exact (X j).hInner_vfOpSchwartz_left (Z.vfOpSchwartz v) A
    · exact Z.hInner_vfOpSchwartz_left ((X j).vfOpSchwartz v) A
  have hT1 : ‖hInner (Z.vfOpSchwartz v) ((X j).vfAdjointSchwartz A)‖ ≤ CZ * CF * M ^ 2 := by
    have hdu := norm_hInner_le_hNorm (ε - 1) (Z.vfOpSchwartz v) ((X j).vfAdjointSchwartz A)
    have hneg : -(ε - 1) = 1 - ε := by ring
    rw [hneg] at hdu
    calc _ ≤ hNorm (ε - 1) (Z.vfOpSchwartz v) * hNorm (1 - ε) ((X j).vfAdjointSchwartz A) := hdu
      _ ≤ (CZ * M) * (CF * M) :=
          mul_le_mul (hCZ v) (hCF j v).2 (hNorm_nonneg _ _) (mul_nonneg hCZ0 hM0)
      _ = CZ * CF * M ^ 2 := by ring
  have hZadj_A : hNorm 0 (Z.vfAdjointSchwartz A) ≤ (CW * CZ + Ccm + Cdz * CW) * M := by
    rw [Z.vfAdjointSchwartz_apply]
    have hZA : Z.vfOpSchwartz A =
        besselOpSchwartz (ε - 2) (W.vfOpSchwartz (Z.vfOpSchwartz v)) +
          commOp Z.vfOpSchwartz ((besselOpSchwartz (ε - 2)).comp W.vfOpSchwartz) v := by
      simp only [A, commOp_apply, ContinuousLinearMap.comp_apply]; abel
    have h1 : hNorm 0 (besselOpSchwartz (ε - 2) (W.vfOpSchwartz (Z.vfOpSchwartz v))) ≤
        CW * CZ * M := by
      rw [hNorm_besselOpSchwartz_eq, zero_add]
      have hW := hCW (Z.vfOpSchwartz v)
      have heq : ε - 1 - 1 = ε - 2 := by ring
      rw [heq] at hW
      calc _ ≤ CW * hNorm (ε - 1) (Z.vfOpSchwartz v) := hW
        _ ≤ CW * (CZ * M) := mul_le_mul_of_nonneg_left (hCZ v) hCW0
        _ = CW * CZ * M := by ring
    have h2 :
        hNorm 0 (commOp Z.vfOpSchwartz ((besselOpSchwartz (ε - 2)).comp W.vfOpSchwartz) v) ≤
          Ccm * M := by
      have hc := hCcm v
      have hle : 0 + (ε - 2) + 1 ≤ 0 := by linarith
      calc _ ≤ Ccm * hNorm 0 v :=
            hc.trans (mul_le_mul_of_nonneg_left (hNorm_mono hle v) hCcm0)
        _ ≤ Ccm * M := by nlinarith [hCcm0, hNorm_nonneg 0 (P v)]
    have h3 : hNorm 0 (SchwartzMap.smulLeftCLM ℂ (Z.div : Rn n → ℂ) A) ≤ Cdz * CW * M := by
      have hA_bd : hNorm 0 A ≤ CW * M := by
        dsimp only [A]
        rw [hNorm_besselOpSchwartz_eq, zero_add]
        have hW := hCW v
        have heq : ε - 1 - 1 = ε - 2 := by ring
        rw [heq] at hW
        calc _ ≤ CW * hNorm 0 v :=
              hW.trans (mul_le_mul_of_nonneg_left (hNorm_mono (by linarith) v) hCW0)
          _ ≤ CW * M := by nlinarith [hCW0, hNorm_nonneg 0 (P v)]
      calc _ ≤ Cdz * hNorm 0 A := hCdz A
        _ ≤ Cdz * (CW * M) := mul_le_mul_of_nonneg_left hA_bd hCdz0
        _ = Cdz * CW * M := by ring
    calc _ ≤ hNorm 0 (-Z.vfOpSchwartz A) +
            hNorm 0 (SchwartzMap.smulLeftCLM ℂ (Z.div : Rn n → ℂ) A) := hNorm_sub_le _ _ _
      _ ≤ (hNorm 0 (besselOpSchwartz (ε - 2) (W.vfOpSchwartz (Z.vfOpSchwartz v))) +
            hNorm 0 (commOp Z.vfOpSchwartz ((besselOpSchwartz (ε - 2)).comp W.vfOpSchwartz) v)) +
            hNorm 0 (SchwartzMap.smulLeftCLM ℂ (Z.div : Rn n → ℂ) A) := by
          rw [hNorm_neg, hZA]; exact add_le_add (hNorm_add_le _ _ _) le_rfl
      _ ≤ (CW * CZ * M + Ccm * M) + Cdz * CW * M := add_le_add (add_le_add h1 h2) h3
      _ = (CW * CZ + Ccm + Cdz * CW) * M := by ring
  have hT2 : ‖hInner ((X j).vfOpSchwartz v) (Z.vfAdjointSchwartz A)‖ ≤
      C₁ * (CW * CZ + Ccm + Cdz * CW) * M ^ 2 := by
    calc _ ≤ hNorm 0 ((X j).vfOpSchwartz v) * hNorm 0 (Z.vfAdjointSchwartz A) :=
          norm_hInner_le _ _
      _ ≤ (C₁ * M) * ((CW * CZ + Ccm + Cdz * CW) * M) :=
          mul_le_mul (hC₁ j v) hZadj_A (hNorm_nonneg 0 _) (mul_nonneg hC₁0 hM0)
      _ = C₁ * (CW * CZ + Ccm + Cdz * CW) * M ^ 2 := by ring
  have hsq_le : hNorm (ε / 2 - 1) (W.vfOpSchwartz v) ^ 2 ≤ K * M ^ 2 := by
    rw [hsq_eq, hsplit]
    calc _ ≤ ‖hInner (Z.vfOpSchwartz v) ((X j).vfAdjointSchwartz A)‖ +
            ‖hInner ((X j).vfOpSchwartz v) (Z.vfAdjointSchwartz A)‖ := norm_sub_le _ _
      _ ≤ K * M ^ 2 := by dsimp only [K]; linarith
  exact le_sqrt_mul_of_sq_le (hNorm_nonneg _ _) hK0 hM0 hsq_le

end Hormander
