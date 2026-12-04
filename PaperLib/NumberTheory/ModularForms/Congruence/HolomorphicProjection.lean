module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.MockModular
public import PaperLib.NumberTheory.ModularForms.QuasiModular
public import TauCeti.NumberTheory.ModularForms.DiamondOperators

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# Weight-Two Holomorphic Projection and Incomplete-Gamma Laplace Integrals

Scalar-valued holomorphic projection operator of Sturm (1980), Gross–Zagier (1986), and
Imamoğlu–Raum–Richter (2014) in weight `2` on the upper half-plane `ℍ`:
1. definitions and linearity APIs for horizontal Fourier coefficients
   `PaperLib.ModularForm.fourierCoeffAtHeight`, Mellin-regularized coefficients
   `PaperLib.ModularForm.holProjCoeff`, constant terms `PaperLib.ModularForm.holProjConstTerm`,
   `PaperLib.ModularForm.holomorphicProjection`, and the moderate-growth predicate
   `PaperLib.ModularForm.HasModerateWeightTwoGrowth`.
2. base cases (holomorphic idempotence and `E2Star` projecting to `EisensteinSeries.E2`),
   sharpness counterexamples (`holomorphicProjection 2 1 E2Star ∉ quasiModularSubmodule ⊤ 2 0` and
   failure of raw `S`-slash equivariance), and closed-form incomplete-Gamma Laplace integrals with
   their `s → 0⁺` Mellin limits.
3. Canonical weight-`2` holomorphic projection megatheorem
   `PaperLib.ModularForm.holomorphicProjection_weightTwo_mem_quasiModular` and
   `@[megatheorem_corollary]` consequences (quasimodularity, `q`-expansion matching, slash
   equivariance on modular projections, and compatibility with `TauCeti.diamondOp`).

## Main declarations

- definitions & APIs: `PaperLib.ModularForm.fourierCoeffAtHeight`,
  `PaperLib.ModularForm.holProjCoeff`, `PaperLib.ModularForm.holProjConstTerm`,
  `PaperLib.ModularForm.holomorphicProjection`,
  `PaperLib.ModularForm.HasModerateWeightTwoGrowth`.
- base cases, sharpness witnesses & Laplace integrals:
  `PaperLib.ModularForm.fourierCoeffAtHeight_of_holomorphic_periodic`,
  `PaperLib.ModularForm.holProjConstTerm_of_holomorphic_periodic`,
  `PaperLib.ModularForm.holProjCoeff_two_of_holomorphic_periodic`,
  `PaperLib.ModularForm.holomorphicProjection_two_of_holomorphic_periodic`,
  `PaperLib.ModularForm.holomorphicProjection_eq_self_of_modularForm`,
  `PaperLib.ModularForm.HasModerateWeightTwoGrowth.of_modularForm`,
  `PaperLib.ModularForm.hasModerateWeightTwoGrowth_E2Star`,
  `PaperLib.ModularForm.not_hasModerateWeightTwoGrowth_top_coe`,
  `PaperLib.ModularForm.holomorphicProjection_E2Star`,
  `PaperLib.ModularForm.holomorphicProjection_E2Star_mem_quasiModular`,
  `PaperLib.ModularForm.not_mem_modularForm_holomorphicProjection_E2Star`,
  `PaperLib.ModularForm.holomorphicProjection_E2Star_slash_S_ne`,
  `PaperLib.ModularForm.integral_Ioi_rpow_neg_half_mul_exp`,
  `PaperLib.ModularForm.tendsto_integral_Ioi_rpow_neg_half_mul_exp`,
  `PaperLib.ModularForm.integral_Ioi_upperIncompleteGamma_neg_half_mul_exp`,
  `PaperLib.ModularForm.tendsto_integral_Ioi_upperIncompleteGamma_neg_half_mul_exp`.
- Canonical megatheorem & `@[megatheorem_corollary]` consequences:
  `PaperLib.ModularForm.holomorphicProjection_weightTwo_mem_quasiModular`,
  `PaperLib.ModularForm.holomorphicProjection_mem_quasiModular`,
  `PaperLib.ModularForm.qExpansion_holomorphicProjection_coeff_zero`,
  `PaperLib.ModularForm.qExpansion_holomorphicProjection_coeff_pos`,
  `PaperLib.ModularForm.holomorphicProjection_slash_eq_of_mem_modularForm`,
  `PaperLib.ModularForm.holomorphicProjection_diamondOp_eq`.
-/

public section

open Asymptotics Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup MeasureTheory
open Real Set
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Topology

open ModularForm

namespace PaperLib.ModularForm

/-! ### 1. Canonical Fourier Coefficients and Holomorphic Projection Operator -/

section Definitions

/-- The `n`-th Fourier coefficient `c(f; n / N; y)` of `f : ℍ → ℂ` at height `y > 0` and period
`N > 0`: `N⁻¹ ∫_{0}^{N} f(x + i y) exp(-2 π i n (x + i y) / N) dx`, and `0` otherwise. -/
noncomputable def fourierCoeffAtHeight (N : ℕ) (f : ℍ → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  if 0 < y ∧ N ≠ 0 then
    ((N : ℂ))⁻¹ * ∫ x in (0 : ℝ)..(N : ℝ),
      f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
        cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))
  else 0

theorem fourierCoeffAtHeight_def (N : ℕ) (f : ℍ → ℂ) (n : ℤ) (y : ℝ) :
    fourierCoeffAtHeight N f n y =
      if 0 < y ∧ N ≠ 0 then
        ((N : ℂ))⁻¹ * ∫ x in (0 : ℝ)..(N : ℝ),
          f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
            cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))
      else 0 := by rfl

/-- The `n`-th Mellin-regularized Fourier coefficient `c(π_k^hol(f); n / N)` for weight `k ≥ 2`,
period `N ≥ 1`, and index `n ≥ 1`, extended by `0` outside that range. -/
noncomputable def holProjCoeff (k N : ℕ) (f : ℍ → ℂ) (n : ℕ) : ℂ :=
  if N = 0 ∨ n = 0 ∨ k < 2 then 0
  else
    (((4 * π * (n : ℝ) / (N : ℝ)) ^ (k - 1) / Real.Gamma ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
          fourierCoeffAtHeight N f (n : ℤ) y *
            cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) * ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ))

theorem holProjCoeff_def (k N : ℕ) (f : ℍ → ℂ) (n : ℕ) :
    holProjCoeff k N f n =
      if N = 0 ∨ n = 0 ∨ k < 2 then 0
      else
        (((4 * π * (n : ℝ) / (N : ℝ)) ^ (k - 1) / Real.Gamma ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
            (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
              fourierCoeffAtHeight N f (n : ℤ) y *
                cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) *
                ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ)) := by rfl

/-- The constant term `c̃(f; 0) = lim_{y → ∞} c(f; 0; y)` of the holomorphic projection. -/
noncomputable def holProjConstTerm (N : ℕ) (f : ℍ → ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun y : ℝ ↦ fourierCoeffAtHeight N f 0 y)

theorem holProjConstTerm_def (N : ℕ) (f : ℍ → ℂ) :
    holProjConstTerm N f =
      Filter.limUnder Filter.atTop (fun y : ℝ ↦ fourierCoeffAtHeight N f 0 y) := by rfl

/-- The scalar-valued weight-`k`, period-`N` holomorphic projection operator
`π_k^hol(f)(τ) = c̃(f; 0) + ∑_{n ≥ 1} c(π_k^hol(f); n / N) exp(2 π i n τ / N)`. -/
noncomputable def holomorphicProjection (k N : ℕ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  holProjConstTerm N f +
    ∑' n : ℕ, if n = 0 then 0 else
      holProjCoeff k N f n * cexp (2 * π * I * (n : ℂ) * (τ : ℂ) / (N : ℂ))

theorem holomorphicProjection_def (k N : ℕ) (f : ℍ → ℂ) (τ : ℍ) :
    holomorphicProjection k N f τ =
      holProjConstTerm N f +
        ∑' n : ℕ, if n = 0 then 0 else
          holProjCoeff k N f n * cexp (2 * π * I * (n : ℂ) * (τ : ℂ) / (N : ℂ)) := by rfl

@[simp] theorem fourierCoeffAtHeight_of_nonpos {N : ℕ} {f : ℍ → ℂ} {n : ℤ} {y : ℝ}
    (hy : y ≤ 0) : fourierCoeffAtHeight N f n y = 0 := by
  rw [fourierCoeffAtHeight_def, ite_eq_right (fun h ↦ not_lt_of_ge hy h.1)]

@[simp] theorem fourierCoeffAtHeight_zero_level (f : ℍ → ℂ) (n : ℤ) (y : ℝ) :
    fourierCoeffAtHeight 0 f n y = 0 := by simp [fourierCoeffAtHeight_def]

@[simp] theorem fourierCoeffAtHeight_zero (N : ℕ) (n : ℤ) (y : ℝ) :
    fourierCoeffAtHeight N 0 n y = 0 := by simp [fourierCoeffAtHeight_def]

/-- Scalar linearity of `fourierCoeffAtHeight`. -/
theorem fourierCoeffAtHeight_smul (N : ℕ) (c : ℂ) (f : ℍ → ℂ) (n : ℤ) (y : ℝ) :
    fourierCoeffAtHeight N (c • f) n y = c * fourierCoeffAtHeight N f n y := by
  rw [fourierCoeffAtHeight_def, fourierCoeffAtHeight_def]
  split_ifs with h
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul]; ring
  · ring

/-- Additivity of `fourierCoeffAtHeight` for interval-integrable horizontal slices. -/
theorem fourierCoeffAtHeight_add {N : ℕ} {f g : ℍ → ℂ} {n : ℤ} {y : ℝ}
    (hf : IntervalIntegrable
      (fun x : ℝ ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
        cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))) volume 0 N)
    (hg : IntervalIntegrable
      (fun x : ℝ ↦ g (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
        cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))) volume 0 N) :
    fourierCoeffAtHeight N (f + g) n y =
      fourierCoeffAtHeight N f n y + fourierCoeffAtHeight N g n y := by
  rw [fourierCoeffAtHeight_def, fourierCoeffAtHeight_def, fourierCoeffAtHeight_def]
  split_ifs with h
  · have hadd :
        (fun x : ℝ ↦ (f + g) (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
          cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))) =
        fun x : ℝ ↦
          f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
            cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ)) +
          g (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
            cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ)) := by
      ext x; exact add_mul _ _ _
    rw [hadd, intervalIntegral.integral_add hf hg, mul_add]
  · simp

private lemma continuous_horiz_ofComplex {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) := by
  have h1 : (fun x : ℝ ↦ UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) =
      fun x : ℝ ↦ (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ) := by
    ext x
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy))
  rw [h1]
  exact continuous_induced_rng.mpr (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I)

private lemma intervalIntegrable_fourierSlice_of_continuous {N : ℕ} {f : ℍ → ℂ}
    (hf : Continuous f) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    IntervalIntegrable
      (fun x : ℝ ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
        cexp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))) volume 0 N :=
  ((hf.comp (continuous_horiz_ofComplex hy)).mul (by fun_prop)).intervalIntegrable 0 N

/-- Additivity of `fourierCoeffAtHeight` for continuous functions on `ℍ`. -/
theorem fourierCoeffAtHeight_add_of_continuous {N : ℕ} {f g : ℍ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (n : ℤ) (y : ℝ) :
    fourierCoeffAtHeight N (f + g) n y =
      fourierCoeffAtHeight N f n y + fourierCoeffAtHeight N g n y :=
  (le_or_gt y 0).elim (fun hy ↦ by simp [fourierCoeffAtHeight_of_nonpos hy]) fun hy ↦
    fourierCoeffAtHeight_add (intervalIntegrable_fourierSlice_of_continuous hf n hy)
      (intervalIntegrable_fourierSlice_of_continuous hg n hy)

@[simp] theorem holProjCoeff_zero_level (k : ℕ) (f : ℍ → ℂ) (n : ℕ) :
    holProjCoeff k 0 f n = 0 := by simp [holProjCoeff_def]

@[simp] theorem holProjCoeff_zero_index (k N : ℕ) (f : ℍ → ℂ) :
    holProjCoeff k N f 0 = 0 := by simp [holProjCoeff_def]

@[simp] theorem holProjCoeff_of_lt_two {k : ℕ} (hk : k < 2) (N : ℕ) (f : ℍ → ℂ) (n : ℕ) :
    holProjCoeff k N f n = 0 := by simp [holProjCoeff_def, hk]

@[simp] theorem holProjCoeff_zero (k N n : ℕ) : holProjCoeff k N 0 n = 0 := by
  rw [holProjCoeff_def]; split_ifs
  · rfl
  · simp [tendsto_const_nhds.limUnder_eq]

/-- Evaluation of `holProjCoeff` from a verified `s → 0⁺` limit of its Mellin integral. -/
theorem holProjCoeff_eq_of_tendsto {k N n : ℕ} {f : ℍ → ℂ} {l : ℂ}
    (hN : N ≠ 0) (hn : n ≠ 0) (hk : 2 ≤ k)
    (hl : Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        fourierCoeffAtHeight N f (n : ℤ) y *
          cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) * ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l)) :
    holProjCoeff k N f n =
      (((4 * π * (n : ℝ) / (N : ℝ)) ^ (k - 1) / Real.Gamma ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) * l := by
  rw [holProjCoeff_def, ite_eq_right (by omega), hl.limUnder_eq]

@[simp] theorem holProjConstTerm_zero_level (f : ℍ → ℂ) : holProjConstTerm 0 f = 0 := by
  simp [holProjConstTerm_def, tendsto_const_nhds.limUnder_eq]

@[simp] theorem holProjConstTerm_zero (N : ℕ) : holProjConstTerm N 0 = 0 := by
  simp [holProjConstTerm_def, tendsto_const_nhds.limUnder_eq]

/-- Evaluation of `holProjConstTerm` from a verified `y → ∞` limit of the `0`-th Fourier slice. -/
theorem holProjConstTerm_eq_of_tendsto {N : ℕ} {f : ℍ → ℂ} {l : ℂ}
    (hl : Tendsto (fun y : ℝ ↦ fourierCoeffAtHeight N f 0 y) atTop (𝓝 l)) :
    holProjConstTerm N f = l := by rw [holProjConstTerm_def, hl.limUnder_eq]

/-- Scalar linearity of `holProjConstTerm` when the `y → ∞` limit exists. -/
theorem holProjConstTerm_smul {N : ℕ} (c : ℂ) {f : ℍ → ℂ}
    (hf : ∃ l : ℂ, Tendsto (fun y : ℝ ↦ fourierCoeffAtHeight N f 0 y) atTop (𝓝 l)) :
    holProjConstTerm N (c • f) = c * holProjConstTerm N f := by
  obtain ⟨l, hl⟩ := hf
  have hsmul : Tendsto (fun y : ℝ ↦ fourierCoeffAtHeight N (c • f) 0 y) atTop (𝓝 (c * l)) := by
    simpa [fourierCoeffAtHeight_smul] using hl.const_mul c
  rw [holProjConstTerm_eq_of_tendsto hsmul, holProjConstTerm_eq_of_tendsto hl]

/-- Additivity of `holProjConstTerm` under slice integrability and limit existence. -/
theorem holProjConstTerm_add {N : ℕ} {f g : ℍ → ℂ}
    (hf_int : ∀ y : ℝ, 0 < y → IntervalIntegrable
      (fun x : ℝ ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) volume 0 N)
    (hg_int : ∀ y : ℝ, 0 < y → IntervalIntegrable
      (fun x : ℝ ↦ g (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) volume 0 N)
    (hf : ∃ l₁ : ℂ, Tendsto (fun y : ℝ ↦ fourierCoeffAtHeight N f 0 y) atTop (𝓝 l₁))
    (hg : ∃ l₂ : ℂ, Tendsto (fun y : ℝ ↦ fourierCoeffAtHeight N g 0 y) atTop (𝓝 l₂)) :
    holProjConstTerm N (f + g) = holProjConstTerm N f + holProjConstTerm N g := by
  obtain ⟨l₁, hl₁⟩ := hf; obtain ⟨l₂, hl₂⟩ := hg
  have hadd : Tendsto (fun y : ℝ ↦ fourierCoeffAtHeight N (f + g) 0 y) atTop (𝓝 (l₁ + l₂)) := by
    refine (hl₁.add hl₂).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (fourierCoeffAtHeight_add (by simpa using hf_int y hy)
      (by simpa using hg_int y hy)).symm
  rw [holProjConstTerm_eq_of_tendsto hadd, holProjConstTerm_eq_of_tendsto hl₁,
    holProjConstTerm_eq_of_tendsto hl₂]

/-- Scalar linearity of `holProjCoeff` when the `s → 0⁺` Mellin limit exists. -/
theorem holProjCoeff_smul {k N n : ℕ} (c : ℂ) {f : ℍ → ℂ}
    (hf : ∃ l : ℂ, Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        fourierCoeffAtHeight N f (n : ℤ) y *
          cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) * ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l)) :
    holProjCoeff k N (c • f) n = c * holProjCoeff k N f n := by
  by_cases hcond : N = 0 ∨ n = 0 ∨ k < 2
  · rw [holProjCoeff_def, holProjCoeff_def, ite_eq_left hcond, ite_eq_left hcond, mul_zero]
  · push Not at hcond; obtain ⟨hN, hn, hk⟩ := hcond; obtain ⟨l, hl⟩ := hf
    have hsmul : Tendsto
        (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
          fourierCoeffAtHeight N (c • f) (n : ℤ) y *
            cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) * ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (c * l)) := by
      refine (hl.const_mul c).congr fun s ↦ ?_
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        rw [fourierCoeffAtHeight_smul]; ring
    rw [holProjCoeff_eq_of_tendsto hN hn hk hsmul, holProjCoeff_eq_of_tendsto hN hn hk hl]; ring

/-- Additivity of `holProjCoeff` under slice integrability, Mellin integrability, and limit
existence. -/
theorem holProjCoeff_add {k N n : ℕ} {f g : ℍ → ℂ}
    (hf_slice : ∀ y : ℝ, 0 < y → IntervalIntegrable
      (fun x : ℝ ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
        cexp (-2 * π * I * ((n : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))) volume 0 N)
    (hg_slice : ∀ y : ℝ, 0 < y → IntervalIntegrable
      (fun x : ℝ ↦ g (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
        cexp (-2 * π * I * ((n : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))) volume 0 N)
    (hf_int : ∀ᶠ s : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IntegrableOn
      (fun y : ℝ ↦ fourierCoeffAtHeight N f (n : ℤ) y *
        cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) *
        ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ)) (Set.Ioi 0))
    (hg_int : ∀ᶠ s : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IntegrableOn
      (fun y : ℝ ↦ fourierCoeffAtHeight N g (n : ℤ) y *
        cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) *
        ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ)) (Set.Ioi 0))
    (hf : ∃ l₁ : ℂ, Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        fourierCoeffAtHeight N f (n : ℤ) y *
          cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) * ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l₁))
    (hg : ∃ l₂ : ℂ, Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        fourierCoeffAtHeight N g (n : ℤ) y *
          cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) * ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l₂)) :
    holProjCoeff k N (f + g) n = holProjCoeff k N f n + holProjCoeff k N g n := by
  by_cases hcond : N = 0 ∨ n = 0 ∨ k < 2
  · rw [holProjCoeff_def, holProjCoeff_def, holProjCoeff_def, ite_eq_left hcond,
      ite_eq_left hcond, ite_eq_left hcond, add_zero]
  · push Not at hcond; obtain ⟨hN, hn, hk⟩ := hcond
    obtain ⟨l₁, hl₁⟩ := hf; obtain ⟨l₂, hl₂⟩ := hg
    have hadd : Tendsto
        (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
          fourierCoeffAtHeight N (f + g) (n : ℤ) y *
            cexp (-(4 * π * (n : ℝ) / (N : ℝ) * y : ℝ)) * ((y ^ (s + (k : ℝ) - 2) : ℝ) : ℂ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (l₁ + l₂)) := by
      refine (hl₁.add hl₂).congr' ?_
      filter_upwards [hf_int, hg_int] with s hs₁ hs₂
      rw [← integral_add hs₁ hs₂]
      exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [fourierCoeffAtHeight_add (hf_slice y hy) (hg_slice y hy)]; ring
    rw [holProjCoeff_eq_of_tendsto hN hn hk hadd, holProjCoeff_eq_of_tendsto hN hn hk hl₁,
      holProjCoeff_eq_of_tendsto hN hn hk hl₂, mul_add]

@[simp] theorem holomorphicProjection_zero (k N : ℕ) (τ : ℍ) :
    holomorphicProjection k N 0 τ = 0 := by simp [holomorphicProjection_def]

end Definitions

/-! ### 2. Moderate Growth Predicate for Weight-`2` Holomorphic Projection -/

section ModerateGrowth

/-- Moderate growth condition for weight-`2` holomorphic projection of a continuous `Γ`-invariant
function `f : ℍ → ℂ` of period `N` (`T^N ∈ Γ`): uniform `O((Im τ)^(-α))` approach to constants
at all cusps and `O(y^(ε - 1))` bounds on positive Fourier coefficients as `y → 0⁺`. -/
def HasModerateWeightTwoGrowth (Γ : Subgroup SL(2, ℤ)) (N : ℕ) (f : ℍ → ℂ) : Prop :=
  0 < N ∧ (ModularGroup.T ^ N ∈ Γ) ∧ Continuous f ∧ (∀ γ ∈ Γ, f ∣[(2 : ℤ)] γ = f) ∧
    (∃ α : ℝ, 0 < α ∧ ∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
      (fun τ : ℍ ↦ (f ∣[(2 : ℤ)] γ) τ - c₀) =O[UpperHalfPlane.atImInfty]
        (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-α))) ∧
    (∀ n : ℕ, 0 < n → ∃ ε : ℝ, 0 < ε ∧
      (fun y : ℝ ↦ fourierCoeffAtHeight N f (n : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun y : ℝ ↦ y ^ (ε - 1)))

theorem hasModerateWeightTwoGrowth_def (Γ : Subgroup SL(2, ℤ)) (N : ℕ) (f : ℍ → ℂ) :
    HasModerateWeightTwoGrowth Γ N f =
      (0 < N ∧ (ModularGroup.T ^ N ∈ Γ) ∧ Continuous f ∧ (∀ γ ∈ Γ, f ∣[(2 : ℤ)] γ = f) ∧
        (∃ α : ℝ, 0 < α ∧ ∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
          (fun τ : ℍ ↦ (f ∣[(2 : ℤ)] γ) τ - c₀) =O[UpperHalfPlane.atImInfty]
            (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-α))) ∧
        (∀ n : ℕ, 0 < n → ∃ ε : ℝ, 0 < ε ∧
          (fun y : ℝ ↦ fourierCoeffAtHeight N f (n : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
            (fun y : ℝ ↦ y ^ (ε - 1)))) := by rfl

theorem hasModerateWeightTwoGrowth_iff (Γ : Subgroup SL(2, ℤ)) (N : ℕ) (f : ℍ → ℂ) :
    HasModerateWeightTwoGrowth Γ N f ↔
      0 < N ∧ (ModularGroup.T ^ N ∈ Γ) ∧ Continuous f ∧ (∀ γ ∈ Γ, f ∣[(2 : ℤ)] γ = f) ∧
        (∃ α : ℝ, 0 < α ∧ ∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
          (fun τ : ℍ ↦ (f ∣[(2 : ℤ)] γ) τ - c₀) =O[UpperHalfPlane.atImInfty]
            (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-α))) ∧
        (∀ n : ℕ, 0 < n → ∃ ε : ℝ, 0 < ε ∧
          (fun y : ℝ ↦ fourierCoeffAtHeight N f (n : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
            (fun y : ℝ ↦ y ^ (ε - 1))) := by rfl

private lemma isBigO_im_rpow_neg_of_le {α β : ℝ} (h : α ≤ β) :
    (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-β)) =O[UpperHalfPlane.atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-α)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Filter.preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ (hτ : 1 ≤ τ.im)
  rw [one_mul, Real.norm_of_nonneg (rpow_nonneg τ.im_pos.le _),
    Real.norm_of_nonneg (rpow_nonneg τ.im_pos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le hτ (neg_le_neg h)

private lemma isBigO_rpow_sub_one_of_le {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    (fun y : ℝ ↦ y ^ (ε₂ - 1)) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun y : ℝ ↦ y ^ (ε₁ - 1)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
  rw [one_mul, Real.norm_of_nonneg (rpow_nonneg hy.1.le _),
    Real.norm_of_nonneg (rpow_nonneg hy.1.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (sub_le_sub_right h 1)

/-- Closure of `HasModerateWeightTwoGrowth` under pointwise addition. -/
theorem HasModerateWeightTwoGrowth.add {Γ : Subgroup SL(2, ℤ)} {N : ℕ} {f g : ℍ → ℂ}
    (hf : HasModerateWeightTwoGrowth Γ N f) (hg : HasModerateWeightTwoGrowth Γ N g) :
    HasModerateWeightTwoGrowth Γ N (f + g) := by
  obtain ⟨hN, hT, hfcont, hfslash, ⟨α₁, hα₁, hf_cusp⟩, hf_zero⟩ := hf
  obtain ⟨-, -, hgcont, hgslash, ⟨α₂, hα₂, hg_cusp⟩, hg_zero⟩ := hg
  refine ⟨hN, hT, hfcont.add hgcont, fun γ hγ ↦ by
    rw [SlashAction.add_slash, hfslash γ hγ, hgslash γ hγ],
    ⟨min α₁ α₂, lt_min hα₁ hα₂, fun γ ↦ ?_⟩, fun n hn ↦ ?_⟩
  · obtain ⟨c₁, hc₁⟩ := hf_cusp γ; obtain ⟨c₂, hc₂⟩ := hg_cusp γ
    refine ⟨c₁ + c₂, ?_⟩
    have heq : (fun τ : ℍ ↦ ((f + g) ∣[(2 : ℤ)] γ) τ - (c₁ + c₂)) =
        fun τ : ℍ ↦ ((f ∣[(2 : ℤ)] γ) τ - c₁) + ((g ∣[(2 : ℤ)] γ) τ - c₂) := by
      ext τ; rw [SlashAction.add_slash, Pi.add_apply]; ring
    rw [heq]
    exact (hc₁.trans (isBigO_im_rpow_neg_of_le (min_le_left _ _))).add
      (hc₂.trans (isBigO_im_rpow_neg_of_le (min_le_right _ _)))
  · obtain ⟨ε₁, hε₁, hfε⟩ := hf_zero n hn; obtain ⟨ε₂, hε₂, hgε⟩ := hg_zero n hn
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
    rw [show (fun y : ℝ ↦ fourierCoeffAtHeight N (f + g) (n : ℤ) y) =
      fun y ↦ fourierCoeffAtHeight N f (n : ℤ) y + fourierCoeffAtHeight N g (n : ℤ) y from
        funext (fourierCoeffAtHeight_add_of_continuous hfcont hgcont (n : ℤ))]
    exact (hfε.trans (isBigO_rpow_sub_one_of_le (min_le_left _ _))).add
      (hgε.trans (isBigO_rpow_sub_one_of_le (min_le_right _ _)))

/-- Closure of `HasModerateWeightTwoGrowth` under `ℂ`-scalar multiplication. -/
theorem HasModerateWeightTwoGrowth.smul {Γ : Subgroup SL(2, ℤ)} {N : ℕ} (c : ℂ) {f : ℍ → ℂ}
    (hf : HasModerateWeightTwoGrowth Γ N f) :
    HasModerateWeightTwoGrowth Γ N (c • f) := by
  obtain ⟨hN, hT, hfcont, hfslash, ⟨α, hα, hf_cusp⟩, hf_zero⟩ := hf
  refine ⟨hN, hT, continuous_const.smul hfcont, fun γ hγ ↦ by rw [SL_smul_slash, hfslash γ hγ],
    ⟨α, hα, fun γ ↦ ?_⟩, fun n hn ↦ ?_⟩
  · obtain ⟨c₀, hc₀⟩ := hf_cusp γ
    refine ⟨c * c₀, ?_⟩
    rw [show (fun τ : ℍ ↦ ((c • f) ∣[(2 : ℤ)] γ) τ - c * c₀) =
      fun τ ↦ c * ((f ∣[(2 : ℤ)] γ) τ - c₀) by ext τ; rw [SL_smul_slash]; simp; ring]
    exact hc₀.const_mul_left c
  · obtain ⟨ε, hε, hfε⟩ := hf_zero n hn
    exact ⟨ε, hε, (funext (fourierCoeffAtHeight_smul N c f (n : ℤ))) ▸ hfε.const_mul_left c⟩

/-- Negative witness: `τ ↦ (τ : ℂ)` fails `HasModerateWeightTwoGrowth ⊤ 1`. -/
theorem not_hasModerateWeightTwoGrowth_top_coe :
    ¬ HasModerateWeightTwoGrowth ⊤ 1 (fun τ : ℍ ↦ (τ : ℂ)) := by
  intro h
  have hT := congrFun (h.2.2.2.1 ModularGroup.T (Subgroup.mem_top _)) UpperHalfPlane.I
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul] at hT
  have hden : UpperHalfPlane.denom (mapGL ℝ ModularGroup.T) UpperHalfPlane.I = 1 := by
    simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, ModularGroup.coe_T]
  change (((1 : ℝ) +ᵥ UpperHalfPlane.I : ℍ) : ℂ) *
    (UpperHalfPlane.denom (mapGL ℝ ModularGroup.T) UpperHalfPlane.I) ^ (-(2 : ℤ)) =
      (UpperHalfPlane.I : ℂ) at hT
  have h1z : (1 : ℂ) ^ (-(2 : ℤ)) = 1 := by norm_num
  rw [hden, h1z, mul_one, UpperHalfPlane.coe_vadd] at hT
  push_cast at hT
  exact one_ne_zero (by linear_combination hT)

end ModerateGrowth

/-! ### 3. Base Cases, Sharpness Counterexamples, and Incomplete-Gamma Integrals -/

section BaseCasesAndSharpness

private lemma cexp_neg_ofReal (r : ℝ) : cexp (-((r : ℝ) : ℂ)) = ((Real.exp (-r) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]

/-- For a holomorphic `N`-periodic function bounded at `i∞`, the horizontal Fourier coefficient at
height `y > 0` equals the `q`-expansion coefficient for `n ≥ 0` and vanishes for `n < 0`. -/
theorem fourierCoeffAtHeight_of_holomorphic_periodic {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hfhol : MDiff f) (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (N : ℝ))
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoeffAtHeight N f n y =
      if 0 ≤ n then (UpperHalfPlane.qExpansion (N : ℝ) f).coeff n.toNat else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [fourierCoeffAtHeight_def, ite_eq_left ⟨hy, hN.ne'⟩]
  have hpt : ∀ x : ℝ, UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I) =
      (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ) := fun x ↦
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy)
  cases n with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    rw [UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral hN_pos hfper hfhol hfbdd m hy, one_div]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hpt x, mul_comm, one_div, Function.Periodic.qParam, ← Complex.exp_nat_mul,
      ← Complex.exp_neg]
    congr 2; push_cast; ring
  | negSucc m =>
    rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ Int.negSucc m)]
    have hzero := UpperHalfPlane.fourierCoeffOn_neg_eq_zero hN_pos hfper hfhol hfbdd hy m
    rw [fourierCoeffOn_eq_integral, sub_zero] at hzero
    have hfactor : ∀ x : ℝ,
        f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
          cexp (-2 * π * I * ((Int.negSucc m : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ)) =
        cexp (-2 * π * ((m + 1 : ℕ) : ℂ) * (y : ℂ) / (N : ℂ)) *
          (fourier (-(-(m + 1 : ℕ) : ℤ)) (x : AddCircle (N : ℝ)) •
            f ⟨(x : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩) := fun x ↦ by
      rw [hpt x, fourier_coe_apply, smul_eq_mul]
      have hexp :
          cexp (-2 * π * I * ((Int.negSucc m : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ)) =
          cexp (-2 * π * ((m + 1 : ℕ) : ℂ) * (y : ℂ) / (N : ℂ)) *
            cexp (2 * π * I * ((-(-(m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (x : ℂ) / (N : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        rw [Int.negSucc_eq]; push_cast
        linear_combination (2 * (π : ℂ) * (((m : ℂ) + 1) * (y : ℂ)) / (N : ℂ)) * I_sq
      have htau : (⟨(x : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩ : ℍ) =
          ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ := rfl
      rw [htau, hexp]; push_cast; ring
    calc ((N : ℂ))⁻¹ * ∫ x in (0 : ℝ)..(N : ℝ),
            f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
              cexp (-2 * π * I * ((Int.negSucc m : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (N : ℂ))
        = cexp (-2 * π * ((m + 1 : ℕ) : ℂ) * (y : ℂ) / (N : ℂ)) *
            ((1 / (N : ℝ)) • ∫ x in (0 : ℝ)..(N : ℝ),
              fourier (-(-(m + 1 : ℕ) : ℤ)) (x : AddCircle (N : ℝ)) •
                f ⟨(x : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩) := by
          rw [intervalIntegral.integral_congr fun x _ ↦ hfactor x,
            intervalIntegral.integral_const_mul, Complex.real_smul]; push_cast; ring
      _ = 0 := by rw [hzero, mul_zero]

/-- For a holomorphic `N`-periodic function bounded at `i∞`, `holProjConstTerm N f` equals
`(qExpansion N f).coeff 0`. -/
theorem holProjConstTerm_of_holomorphic_periodic {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hfhol : MDiff f) (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (N : ℝ))
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    holProjConstTerm N f = (UpperHalfPlane.qExpansion (N : ℝ) f).coeff 0 := by
  refine holProjConstTerm_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simpa using (fourierCoeffAtHeight_of_holomorphic_periodic hN hfhol hfper hfbdd 0 hy).symm

private lemma tendsto_rpow_neg_add_mul_Gamma {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ B ^ (-(s + a)) * Real.Gamma (s + a))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (B ^ (-a) * Real.Gamma a)) := by
  have h1 : Tendsto (fun s : ℝ ↦ B ^ (-(s + a))) (𝓝 (0 : ℝ)) (𝓝 (B ^ (-(0 + a)))) :=
    (Real.continuousAt_const_rpow (b := -(0 + a)) hB.ne').tendsto.comp
      (((continuousAt_id (x := (0 : ℝ))).add (continuousAt_const (y := a))).neg.tendsto)
  have h2 : Tendsto (fun s : ℝ ↦ Real.Gamma (s + a)) (𝓝 (0 : ℝ)) (𝓝 (Real.Gamma (0 + a))) :=
    (Real.differentiableAt_Gamma
      (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.tendsto.comp
        ((continuousAt_id (x := (0 : ℝ))).add (continuousAt_const (y := a))).tendsto
  simpa [zero_add] using (h1.mul h2).mono_left nhdsWithin_le_nhds

/-- For a holomorphic `N`-periodic function bounded at `i∞` and `n > 0`, `holProjCoeff 2 N f n`
equals `(qExpansion N f).coeff n`. -/
theorem holProjCoeff_two_of_holomorphic_periodic {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hfhol : MDiff f) (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (N : ℝ))
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) {n : ℕ} (hn : 0 < n) :
    holProjCoeff 2 N f n = (UpperHalfPlane.qExpansion (N : ℝ) f).coeff n := by
  set B : ℝ := 4 * π * (n : ℝ) / (N : ℝ)
  have hB : 0 < B := by positivity
  set c : ℂ := (UpperHalfPlane.qExpansion (N : ℝ) f).coeff n
  have heval : ∀ s : ℝ, 0 < s →
      (∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight N f (n : ℤ) y *
          cexp (-(B * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ)) =
      c * ((B ^ (-(s + 1)) * Real.Gamma (s + 1) : ℝ) : ℂ) := fun s hs ↦ by
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight N f (n : ℤ) y *
            cexp (-(B * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ)) =
        ∫ y in Set.Ioi (0 : ℝ), c * ((y ^ ((s + 1) - 1) * Real.exp (-(B * y)) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [fourierCoeffAtHeight_of_holomorphic_periodic hN hfhol hfper hfbdd (n : ℤ) hy,
        cexp_neg_ofReal]
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, add_sub_cancel_right]
      push_cast; ring
    rw [hcongr, integral_const_mul, integral_complex_ofReal,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by linarith : 0 < s + 1) hB]
  have htend_real : Tendsto (fun s : ℝ ↦ B ^ (-(s + 1)) * Real.Gamma (s + 1))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 B⁻¹) := by
    simpa [Real.rpow_neg_one, Real.Gamma_one] using tendsto_rpow_neg_add_mul_Gamma hB one_pos
  have htend : Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight N f (n : ℤ) y *
          cexp (-(B * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (c * ((B⁻¹ : ℝ) : ℂ))) := by
    refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp htend_real).const_mul c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (heval s hs).symm
  rw [holProjCoeff_eq_of_tendsto hN.ne' hn.ne' le_rfl htend]
  simp only [Nat.reduceSub, Nat.cast_one, pow_one, Real.Gamma_one, div_one]
  change (B : ℂ) * (c * ((B⁻¹ : ℝ) : ℂ)) = c
  rw [Complex.ofReal_inv]
  have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  field_simp [hBc]

/-- **Holomorphic idempotence (Base Case 1)**: every holomorphic `N`-periodic function
`f : ℍ → ℂ` bounded at `i∞` satisfies `holomorphicProjection 2 N f = f`. -/
theorem holomorphicProjection_two_of_holomorphic_periodic {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hfhol : MDiff f) (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (N : ℝ))
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    holomorphicProjection 2 N f = f := by
  ext τ
  rw [holomorphicProjection_def, holProjConstTerm_of_holomorphic_periodic hN hfhol hfper hfbdd]
  have hsum := UpperHalfPlane.hasSum_qExpansion (Nat.cast_pos.mpr hN) hfper hfhol hfbdd τ
  have hterm : ∀ n : ℕ,
      (UpperHalfPlane.qExpansion (N : ℝ) f).coeff n *
        cexp (2 * π * I * (n : ℂ) * (τ : ℂ) / (N : ℂ)) =
      (UpperHalfPlane.qExpansion (N : ℝ) f).coeff n •
        Function.Periodic.qParam (N : ℝ) (τ : ℂ) ^ n := fun n ↦ by
    rw [smul_eq_mul, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hsum' : HasSum
      (fun n : ℕ ↦ (UpperHalfPlane.qExpansion (N : ℝ) f).coeff n *
        cexp (2 * π * I * (n : ℂ) * (τ : ℂ) / (N : ℂ))) (f τ) := hsum.congr_fun hterm
  have hcongr : (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else
        holProjCoeff 2 N f n * cexp (2 * π * I * (n : ℂ) * (τ : ℂ) / (N : ℂ))) =
      fun n : ℕ ↦ if n = 0 then (0 : ℂ) else
        (UpperHalfPlane.qExpansion (N : ℝ) f).coeff n *
          cexp (2 * π * I * (n : ℂ) * (τ : ℂ) / (N : ℂ)) := by
    ext n; split_ifs with hn
    · rfl
    · rw [holProjCoeff_two_of_holomorphic_periodic hN hfhol hfper hfbdd (Nat.pos_of_ne_zero hn)]
  have hsumm : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else
      (UpperHalfPlane.qExpansion (N : ℝ) f).coeff n *
        cexp (2 * π * I * (n : ℂ) * (τ : ℂ) / (N : ℂ))) :=
    (summable_nat_add_iff 1).mp (by simpa using (summable_nat_add_iff 1).mpr hsum'.summable)
  rw [hcongr, hsumm.tsum_eq_zero_add, ← hsum'.tsum_eq, hsum'.summable.tsum_eq_zero_add]
  simp

private lemma mapGL_coe_entry (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (γ i j : ℝ) := by
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma mapGL_T_pow_matrix (N : ℕ) :
    ((mapGL ℝ (ModularGroup.T ^ N) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1, (N : ℝ)], ![0, 1]] := by
  ext i j
  rw [mapGL_coe_entry,
    show ModularGroup.T ^ N = ModularGroup.T ^ (N : ℤ) from (zpow_natCast _ _).symm,
    ModularGroup.coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp

private lemma periodic_comp_ofComplex_of_slash_T_pow {N : ℕ} {f : ℍ → ℂ} {k : ℤ}
    (hf : f ∣[k] (ModularGroup.T ^ N) = f) :
    Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (N : ℝ) := by
  intro z; simp only [Function.comp_apply]
  rcases le_or_gt z.im 0 with hz | hz
  · rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos hz,
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (by simpa using hz)]
  · let τ : ℍ := ⟨z, hz⟩
    have h2 : UpperHalfPlane.ofComplex (z + (N : ℝ)) = (ModularGroup.T ^ N) • τ := by
      apply UpperHalfPlane.ext
      rw [congrArg UpperHalfPlane.coe
          (UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hz)),
        show (ModularGroup.T ^ N) • τ = (ModularGroup.T ^ (N : ℤ)) • τ by rw [zpow_natCast],
        UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
      simp [τ, add_comm]
    have hden : UpperHalfPlane.denom (mapGL ℝ (ModularGroup.T ^ N)) τ = 1 := by
      rw [UpperHalfPlane.denom, mapGL_T_pow_matrix]; simp
    have hslash := congrFun hf τ
    rw [SL_slash_apply] at hslash
    change f ((ModularGroup.T ^ N) • τ) *
      (UpperHalfPlane.denom (mapGL ℝ (ModularGroup.T ^ N)) τ) ^ (-k) = f τ at hslash
    have h1z : (1 : ℂ) ^ (-k) = 1 := by simp
    rw [hden, h1z, mul_one] at hslash
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, h2, hslash]

private lemma isCusp_infty_of_T_pow_mem {Γ : Subgroup SL(2, ℤ)} {N : ℕ} (hN : 0 < N)
    (hT : ModularGroup.T ^ N ∈ Γ) : IsCusp OnePoint.infty (Γ.map (mapGL ℝ)) := by
  refine ⟨mapGL ℝ (ModularGroup.T ^ N), ⟨ModularGroup.T ^ N, hT, rfl⟩, ?_, ?_⟩
  · refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
    · have h01 := congrFun (congrFun ha 0) 1
      rw [mapGL_T_pow_matrix] at h01
      simp at h01
      exact (Nat.cast_ne_zero.mpr hN.ne') h01.symm
    · change Matrix.discr ((mapGL ℝ (ModularGroup.T ^ N) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = 0
      rw [mapGL_T_pow_matrix]
      simp [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      norm_num
  · rw [OnePoint.smul_infty_eq_self_iff, mapGL_T_pow_matrix]; simp

/-- Every weight-`2` holomorphic `ModularForm` for `Γ` with `T^N ∈ Γ` (`N > 0`) is fixed by
`holomorphicProjection 2 N`. -/
theorem holomorphicProjection_eq_self_of_modularForm {Γ : Subgroup SL(2, ℤ)} {N : ℕ} (hN : 0 < N)
    (hT : ModularGroup.T ^ N ∈ Γ) (f : ModularForm (Γ.map (mapGL ℝ)) 2) :
    holomorphicProjection 2 N f = f := by
  have hper := periodic_comp_ofComplex_of_slash_T_pow
    (f.slash_action_eq' (mapGL ℝ (ModularGroup.T ^ N)) ⟨ModularGroup.T ^ N, hT, rfl⟩)
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty (f : ℍ → ℂ) := by
    simpa [SlashAction.slash_one] using
      f.bdd_at_cusps' (isCusp_infty_of_T_pow_mem hN hT) 1 (by simp)
  exact holomorphicProjection_two_of_holomorphic_periodic hN f.holo' hper hbdd

private lemma isBigO_sub_const_rpow_neg_one_of_holomorphic_periodic {M : ℝ} (hM : 0 < M)
    {f : ℍ → ℂ} (hfhol : MDiff f) (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) M)
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    ∃ c₀ : ℂ, (fun τ : ℍ ↦ f τ - c₀) =O[UpperHalfPlane.atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 : ℝ))) := by
  have hdiff := (UpperHalfPlane.analyticAt_cuspFunction_zero hM hfper hfhol hfbdd).differentiableAt
  have hO1 : (fun q : ℂ ↦ UpperHalfPlane.cuspFunction M f q - UpperHalfPlane.cuspFunction M f 0)
      =O[𝓝 (0 : ℂ)] (fun q : ℂ ↦ q) := by simpa using hdiff.isBigO_sub
  have hO2 : (fun τ : ℍ ↦ f τ - UpperHalfPlane.cuspFunction M f 0)
      =O[UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ Function.Periodic.qParam M (τ : ℂ)) :=
    (hO1.comp_tendsto (UpperHalfPlane.qParam_tendsto_atImInfty hM)).congr'
      (Eventually.of_forall fun τ ↦ by
        simp only [Function.comp_apply, UpperHalfPlane.eq_cuspFunction τ hM.ne' hfper])
      (Eventually.of_forall fun _ ↦ rfl)
  have hO3 : (fun τ : ℍ ↦ Function.Periodic.qParam M (τ : ℂ))
      =O[UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 : ℝ))) := by
    refine IsBigO.of_bound (2 * π / M)⁻¹ (Eventually.of_forall fun τ ↦ ?_)
    have hnorm : ‖Function.Periodic.qParam M (τ : ℂ)‖ = Real.exp (-(2 * π / M * τ.im)) := by
      rw [Function.Periodic.norm_qParam]; congr 1; simp [UpperHalfPlane.coe_im]; ring
    rw [hnorm, Real.norm_of_nonneg (rpow_nonneg τ.im_pos.le _), Real.rpow_neg_one, Real.exp_neg]
    calc (Real.exp (2 * π / M * τ.im))⁻¹
        ≤ (2 * π / M * τ.im)⁻¹ := inv_anti₀ (mul_pos (by positivity) τ.im_pos)
          (by linarith [Real.add_one_le_exp (2 * π / M * τ.im)])
      _ = (2 * π / M)⁻¹ * τ.im⁻¹ := mul_inv _ _
  exact ⟨UpperHalfPlane.cuspFunction M f 0, hO2.trans hO3⟩

private lemma isBigO_fourierCoeff_of_holomorphic_periodic {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hfhol : MDiff f) (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (N : ℝ))
    (hfbdd : UpperHalfPlane.IsBoundedAtImInfty f) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      (fun y : ℝ ↦ fourierCoeffAtHeight N f (n : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun y : ℝ ↦ y ^ (ε - 1)) := by
  refine ⟨1, one_pos, IsBigO.of_bound ‖(UpperHalfPlane.qExpansion (N : ℝ) f).coeff n‖ ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [fourierCoeffAtHeight_of_holomorphic_periodic hN hfhol hfper hfbdd (n : ℤ) hy]; simp

/-- Every weight-`2` holomorphic `ModularForm` on a finite-index subgroup `Γ ≤ SL(2, ℤ)` with
`T^N ∈ Γ` (`N > 0`) satisfies `HasModerateWeightTwoGrowth Γ N`. -/
theorem HasModerateWeightTwoGrowth.of_modularForm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {N : ℕ} (hN : 0 < N) (hT : ModularGroup.T ^ N ∈ Γ)
    (f : ModularForm (Γ.map (mapGL ℝ)) 2) :
    HasModerateWeightTwoGrowth Γ N f := by
  have hslash_f : ∀ γ ∈ Γ, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := fun γ hγ ↦
    SlashInvariantFormClass.slash_action_eq f (mapGL ℝ γ) (Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩)
  have hper_f := periodic_comp_ofComplex_of_slash_T_pow (hslash_f _ hT)
  have hbdd_f : UpperHalfPlane.IsBoundedAtImInfty (f : ℍ → ℂ) := by
    simpa [SlashAction.slash_one] using
      f.bdd_at_cusps' (isCusp_infty_of_T_pow_mem hN hT) 1 (by simp)
  refine ⟨hN, hT, f.holo'.continuous, hslash_f, ⟨1, one_pos, fun γ ↦ ?_⟩, fun n _ ↦
    isBigO_fourierCoeff_of_holomorphic_periodic hN f.holo' hper_f hbdd_f n⟩
  obtain ⟨M, hM_pos, -, hM_mem⟩ :=
    Γ.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (γ * ModularGroup.T * γ⁻¹)
  have hconj : γ * ModularGroup.T ^ M * γ⁻¹ ∈ Γ := by rwa [conj_pow] at hM_mem
  have hslash_M : ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) ∣[(2 : ℤ)] (ModularGroup.T ^ M) =
      (f : ℍ → ℂ) ∣[(2 : ℤ)] γ := by
    change (((f : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ γ) ∣[(2 : ℤ)] mapGL ℝ (ModularGroup.T ^ M)) = _
    rw [← SlashAction.slash_mul, ← map_mul,
      show γ * ModularGroup.T ^ M = (γ * ModularGroup.T ^ M * γ⁻¹) * γ by group,
      map_mul, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map.mpr ⟨_, hconj, rfl⟩)]
    rfl
  have hcusp : IsCusp (mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ)) (Γ.map (mapGL ℝ)) :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (𝒢 := Γ.map (mapGL ℝ))).mpr
      (isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩)
  exact isBigO_sub_const_rpow_neg_one_of_holomorphic_periodic (Nat.cast_pos.mpr hM_pos)
    (f.holo'.slash 2 γ) (periodic_comp_ofComplex_of_slash_T_pow hslash_M)
    (f.bdd_at_cusps' hcusp (mapGL ℝ γ) rfl)

private lemma intervalIntegral_cexp_neg_two_pi_I_mul_nat (n : ℕ) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..(1 : ℝ), cexp (-2 * π * I * (n : ℂ) * (x : ℂ)) = 0 := by
  have hc : (-2 * π * I * (n : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Nat.cast_ne_zero.mpr hn)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (-2 * π * I * (n : ℂ))⁻¹ * cexp (-2 * π * I * (n : ℂ) * (t : ℂ)))
        (cexp (-2 * π * I * (n : ℂ) * (x : ℂ))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-2 * π * I * (n : ℂ)) * (t : ℂ))
        (-2 * π * I * (n : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-2 * π * I * (n : ℂ))
    convert h1.cexp.const_mul (-2 * π * I * (n : ℂ))⁻¹ using 1
    field_simp [hc]
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ cexp (-2 * π * I * (n : ℂ) * (x : ℂ))) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ cexp (-2 * π * I * (n : ℂ) * (x : ℂ))).intervalIntegrable
      0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp1 : cexp (-2 * π * I * (n : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_one, mul_one,
      show -2 * (π : ℂ) * I * (n : ℂ) = (-(n : ℤ) : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp1]; simp

private lemma continuous_neg_three_div_pi_inv_im :
    Continuous (fun z : ℍ ↦ -(3 / (π : ℂ)) * ((z.im : ℂ))⁻¹) :=
  continuous_const.mul ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).inv₀
    fun z ↦ Complex.ofReal_ne_zero.mpr z.im_pos.ne')

private lemma E2Star_eq_E2_add_neg_inv_im :
    E2Star = EisensteinSeries.E2 + (fun z : ℍ ↦ -(3 / (π : ℂ)) * ((z.im : ℂ))⁻¹) := by
  ext z; simp [E2Star_apply, sub_eq_add_neg]

private lemma fourierCoeffAtHeight_E2Star_eq_E2 {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    fourierCoeffAtHeight 1 E2Star (n : ℤ) y =
      fourierCoeffAtHeight 1 EisensteinSeries.E2 (n : ℤ) y := by
  rw [E2Star_eq_E2_add_neg_inv_im,
    fourierCoeffAtHeight_add_of_continuous E2_mdifferentiable.continuous
      continuous_neg_three_div_pi_inv_im (n : ℤ) y]
  suffices hzero :
      fourierCoeffAtHeight 1 (fun z : ℍ ↦ -(3 / (π : ℂ)) * ((z.im : ℂ))⁻¹) (n : ℤ) y = 0 by
    rw [hzero, add_zero]
  rw [fourierCoeffAtHeight_def, ite_eq_left ⟨hy, one_ne_zero⟩]
  have hcongr : ∀ x : ℝ,
      (-(3 / (π : ℂ)) * ((UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)).im : ℂ)⁻¹) *
        cexp (-2 * π * I * ((n : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / ((1 : ℕ) : ℂ)) =
      (-(3 / (π : ℂ)) * ((y : ℂ))⁻¹ * cexp (2 * π * (n : ℂ) * (y : ℂ))) *
        cexp (-2 * π * I * (n : ℂ) * (x : ℂ)) := fun x ↦ by
    have him : (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < ((x : ℂ) + (y : ℂ) * I).im by
        simpa using hy)]
    have hexp :
        cexp (-2 * π * I * ((n : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / ((1 : ℕ) : ℂ)) =
        cexp (2 * π * (n : ℂ) * (y : ℂ)) * cexp (-2 * π * I * (n : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast
      linear_combination -(2 * (π : ℂ) * (n : ℂ) * (y : ℂ)) * I_sq
    rw [him, hexp]; ring
  calc ((1 : ℕ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..((1 : ℕ) : ℝ),
          (-(3 / (π : ℂ)) * ((UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)).im : ℂ)⁻¹) *
            cexp (-2 * π * I * ((n : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / ((1 : ℕ) : ℂ))
      = ((1 : ℕ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(1 : ℝ),
          (-(3 / (π : ℂ)) * ((y : ℂ))⁻¹ * cexp (2 * π * (n : ℂ) * (y : ℂ))) *
            cexp (-2 * π * I * (n : ℂ) * (x : ℂ)) := by
        congr 1; simpa using intervalIntegral.integral_congr fun x _ ↦ hcongr x
    _ = 0 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral_cexp_neg_two_pi_I_mul_nat n hn.ne', mul_zero, mul_zero]

private lemma fourierCoeffAtHeight_E2Star_zero {y : ℝ} (hy : 0 < y) :
    fourierCoeffAtHeight 1 E2Star 0 y =
      fourierCoeffAtHeight 1 EisensteinSeries.E2 0 y - (3 / (π : ℂ)) * ((y : ℂ))⁻¹ := by
  rw [E2Star_eq_E2_add_neg_inv_im,
    fourierCoeffAtHeight_add_of_continuous E2_mdifferentiable.continuous
      continuous_neg_three_div_pi_inv_im 0 y]
  suffices h0 :
      fourierCoeffAtHeight 1 (fun z : ℍ ↦ -(3 / (π : ℂ)) * ((z.im : ℂ))⁻¹) 0 y =
        -(3 / (π : ℂ)) * ((y : ℂ))⁻¹ by rw [h0]; ring
  rw [fourierCoeffAtHeight_def, ite_eq_left ⟨hy, one_ne_zero⟩]
  simp only [Nat.cast_one, inv_one, one_mul]
  have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (-(3 / (π : ℂ)) * ((UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)).im : ℂ)⁻¹) *
        cexp (-2 * π * I * ((0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (1 : ℂ)) =
      -(3 / (π : ℂ)) * ((y : ℂ))⁻¹ := fun x _ ↦ by
    have him : (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < ((x : ℂ) + (y : ℂ) * I).im by
        simpa using hy)]
    simp [him]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; simp

/-- **Base case 2 (growth)**: `E2Star` satisfies `HasModerateWeightTwoGrowth ⊤ 1`. -/
theorem hasModerateWeightTwoGrowth_E2Star : HasModerateWeightTwoGrowth ⊤ 1 E2Star := by
  have hE2Star_cont : Continuous E2Star :=
    E2Star_eq_E2_add_neg_inv_im ▸
      E2_mdifferentiable.continuous.add continuous_neg_three_div_pi_inv_im
  obtain ⟨c₀, hc₀⟩ := isBigO_sub_const_rpow_neg_one_of_holomorphic_periodic one_pos
    E2_mdifferentiable EisensteinSeries.E2_periodic EisensteinSeries.isBoundedAtImInfty_E2
  have hinv_O : (fun τ : ℍ ↦ (3 / (π : ℂ)) * ((τ.im : ℂ))⁻¹)
      =O[UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 : ℝ))) :=
    IsBigO.of_bound ‖(3 / (π : ℂ))‖ (Eventually.of_forall fun τ ↦ by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg τ.im_pos.le,
        Real.norm_of_nonneg (rpow_nonneg τ.im_pos.le _), Real.rpow_neg_one])
  refine ⟨one_pos, Subgroup.mem_top _, hE2Star_cont, fun γ _ ↦ E2Star_slash_SL γ,
    ⟨1, one_pos, fun γ ↦ ⟨c₀, ?_⟩⟩, fun n hn ↦ ?_⟩
  · rw [show (fun τ : ℍ ↦ (E2Star ∣[(2 : ℤ)] γ) τ - c₀) =
      fun τ ↦ (EisensteinSeries.E2 τ - c₀) - (3 / (π : ℂ)) * ((τ.im : ℂ))⁻¹ by
        ext τ; rw [E2Star_slash_SL γ, E2Star_apply]; ring]
    exact hc₀.sub hinv_O
  · obtain ⟨ε, hε, hO⟩ := isBigO_fourierCoeff_of_holomorphic_periodic one_pos
      E2_mdifferentiable (by simpa using EisensteinSeries.E2_periodic)
      EisensteinSeries.isBoundedAtImInfty_E2 n
    refine ⟨ε, hε, hO.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)⟩
    filter_upwards [self_mem_nhdsWithin] with y hy using
      (fourierCoeffAtHeight_E2Star_eq_E2 hn hy).symm

/-- **Base case 2 (projection)**: the weight-`2` holomorphic projection of `E2Star`
equals Ramanujan's quasimodular Eisenstein series `EisensteinSeries.E2`. -/
theorem holomorphicProjection_E2Star :
    holomorphicProjection 2 1 E2Star = EisensteinSeries.E2 := by
  have hE2_per : Function.Periodic (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) ((1 : ℕ) : ℝ) :=
    by simpa using EisensteinSeries.E2_periodic
  have hE2_bdd := EisensteinSeries.isBoundedAtImInfty_E2
  have hconst : holProjConstTerm 1 E2Star = holProjConstTerm 1 EisensteinSeries.E2 := by
    rw [holProjConstTerm_of_holomorphic_periodic one_pos E2_mdifferentiable hE2_per hE2_bdd]
    refine holProjConstTerm_eq_of_tendsto ?_
    have hinv : Tendsto (fun y : ℝ ↦ (3 / (π : ℂ)) * ((y : ℂ))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ ((y⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
          tendsto_inv_atTop_zero
      rw [Complex.ofReal_zero] at h1
      simpa [Complex.ofReal_inv] using h1.const_mul (3 / (π : ℂ))
    refine (by simpa using tendsto_const_nhds.sub hinv :
      Tendsto (fun y : ℝ ↦ (UpperHalfPlane.qExpansion ((1 : ℕ) : ℝ) EisensteinSeries.E2).coeff 0 -
        (3 / (π : ℂ)) * ((y : ℂ))⁻¹) atTop _).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [fourierCoeffAtHeight_E2Star_zero hy,
      fourierCoeffAtHeight_of_holomorphic_periodic one_pos E2_mdifferentiable hE2_per hE2_bdd 0 hy]
    simp
  have hcoeff : ∀ n : ℕ, 0 < n →
      holProjCoeff 2 1 E2Star n = holProjCoeff 2 1 EisensteinSeries.E2 n := fun n hn ↦ by
    have hcond : ¬ (1 = 0 ∨ n = 0 ∨ 2 < 2) := by omega
    rw [holProjCoeff_def, holProjCoeff_def, ite_eq_right hcond, ite_eq_right hcond]
    congr 2; ext s
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      rw [fourierCoeffAtHeight_E2Star_eq_E2 hn hy]
  calc holomorphicProjection 2 1 E2Star
      = holomorphicProjection 2 1 EisensteinSeries.E2 := by
        ext τ; rw [holomorphicProjection_def, holomorphicProjection_def, hconst]; congr 1
        refine tsum_congr fun n ↦ ?_; split_ifs with hn
        · rfl
        · rw [hcoeff n (Nat.pos_of_ne_zero hn)]
    _ = EisensteinSeries.E2 :=
        holomorphicProjection_two_of_holomorphic_periodic one_pos E2_mdifferentiable hE2_per hE2_bdd

/-- `holomorphicProjection 2 1 E2Star` lies in `quasiModularSubmodule ⊤ 2 1`. -/
theorem holomorphicProjection_E2Star_mem_quasiModular :
    holomorphicProjection 2 1 E2Star ∈ quasiModularSubmodule ⊤ 2 1 := by
  rw [holomorphicProjection_E2Star]; exact E2_mem_quasiModularSubmodule ⊤

/-- **Sharpness counterexample 1**: `holomorphicProjection 2 1 E2Star` is not a genuine
modular form (`∉ quasiModularSubmodule ⊤ 2 0`), showing the `E₂`-component is unavoidable. -/
theorem not_mem_modularForm_holomorphicProjection_E2Star :
    holomorphicProjection 2 1 E2Star ∉ quasiModularSubmodule ⊤ 2 0 := by
  rw [holomorphicProjection_E2Star]; exact E2_notMem_quasiModularSubmodule_zero ⊤

/-- **Sharpness counterexample 2**: raw weight-`2` holomorphic projection fails slash
equivariance under `ModularGroup.S` when the `E₂`-component is nonzero. -/
theorem holomorphicProjection_E2Star_slash_S_ne :
    holomorphicProjection 2 1 (E2Star ∣[(2 : ℤ)] ModularGroup.S) ≠
      (holomorphicProjection 2 1 E2Star) ∣[(2 : ℤ)] ModularGroup.S := by
  rw [E2Star_slash_SL ModularGroup.S, holomorphicProjection_E2Star,
    E2_slash_eq_add_twelve_smul_slAutomorphicDefect]
  intro h
  have hI := congrFun h UpperHalfPlane.I
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, slAutomorphicDefect_apply] at hI
  have hS10 : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by simp [ModularGroup.coe_S]
  have hdef : (2 * (π : ℂ) * I)⁻¹ *
      (((ModularGroup.S 1 0 : ℤ) : ℂ) /
        UpperHalfPlane.denom ModularGroup.S UpperHalfPlane.I) ≠ 0 := by
    rw [hS10]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero))
      (div_ne_zero one_ne_zero (UpperHalfPlane.denom_ne_zero _ _))
  exact (mul_ne_zero (by norm_num : (12 : ℂ) ≠ 0) hdef) (by linear_combination -hI)

end BaseCasesAndSharpness

/-! ### 4. Incomplete-Gamma Laplace Integrals -/

section IncompleteGammaLaplace

private lemma integrableOn_rpow_neg_half_mul_exp {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * t))) (Set.Ioi 0) :=
  (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (1 / 2 : ℝ)) (by norm_num) hc
    le_rfl).congr_fun
    (fun _ _ ↦ by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]) measurableSet_Ioi

/-- Half-integer Laplace integral: for `0 < B`,
`∫ y in Set.Ioi 0, y ^ (-1/2) * exp (-(B * y)) = √(π / B)`. -/
theorem integral_Ioi_rpow_neg_half_mul_exp {B : ℝ} (hB : 0 < B) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (-(1 / 2 : ℝ)) * Real.exp (-(B * y)) = Real.sqrt (π / B) := by
  have h := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (s := (1 / 2 : ℝ)) (by norm_num) hB
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.Gamma_one_half_eq] at h
  rw [h, Real.rpow_neg hB.le, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_nonneg, div_eq_inv_mul]

/-- Mellin limit as `s → 0⁺` for the half-integer Laplace integral: for `0 < B`,
`∫ y in Set.Ioi 0, y^(-1/2) * exp(-B y) * y^s → √(π / B)`. -/
theorem tendsto_integral_Ioi_rpow_neg_half_mul_exp {B : ℝ} (hB : 0 < B) :
    Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * cexp (-(B * y : ℝ)) * ((y ^ s : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 ((Real.sqrt (π / B) : ℝ) : ℂ)) := by
  have heval : ∀ s : ℝ, 0 < s →
      (∫ y in Set.Ioi (0 : ℝ),
        ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * cexp (-(B * y : ℝ)) * ((y ^ s : ℝ) : ℂ)) =
      ((B ^ (-(s + 1 / 2)) * Real.Gamma (s + 1 / 2) : ℝ) : ℂ) := fun s hs ↦ by
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ),
          ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * cexp (-(B * y : ℝ)) * ((y ^ s : ℝ) : ℂ)) =
        ∫ y in Set.Ioi (0 : ℝ), ((y ^ ((s + 1 / 2) - 1) * Real.exp (-(B * y)) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [cexp_neg_ofReal, show y ^ ((s + 1 / 2) - 1) = y ^ (-(1 / 2 : ℝ)) * y ^ s by
        rw [← Real.rpow_add hy]; congr 1; ring]
      push_cast; ring
    rw [hcongr, integral_complex_ofReal,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by linarith : 0 < s + 1 / 2) hB]
  have hreal : Tendsto (fun s : ℝ ↦ B ^ (-(s + 1 / 2)) * Real.Gamma (s + 1 / 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (Real.sqrt (π / B))) := by
    have hlim : B ^ (-(1 / 2 : ℝ)) * Real.Gamma (1 / 2 : ℝ) = Real.sqrt (π / B) := by
      rw [Real.Gamma_one_half_eq, Real.rpow_neg hB.le, ← Real.sqrt_eq_rpow,
        Real.sqrt_div Real.pi_nonneg, div_eq_inv_mul]
    rw [← hlim]
    exact tendsto_rpow_neg_add_mul_Gamma hB (by norm_num : (0 : ℝ) < 1 / 2)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (heval s hs).symm

private lemma integral_Ioi_upperIncompleteGamma_half_mul_exp {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ y in Set.Ioi (0 : ℝ),
      Real.upperIncompleteGamma (1 / 2 : ℝ) (A * y) * Real.exp (-(B * y)) =
    B⁻¹ * (Real.sqrt π - Real.sqrt (π / (1 + B / A))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun p ↦
    if A * p.1 < p.2 then p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-p.2) * Real.exp (-(B * p.1)) else 0
  have hint_y : Integrable (fun y : ℝ ↦ Real.exp (-(B * y))) μ :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) one_pos hB le_rfl).congr_fun
      (fun _ _ ↦ by simp [Real.rpow_zero]) measurableSet_Ioi
  have hint_t : Integrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) μ :=
    (integrableOn_rpow_neg_half_mul_exp one_pos).congr_fun
      (fun _ _ ↦ by simp only [one_mul]) measurableSet_Ioi
  have hF_meas : Measurable F :=
    Measurable.ite (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd).measurableSet
      (((measurable_snd.pow_const _).mul measurable_snd.neg.exp).mul
        (measurable_const.mul measurable_fst).neg.exp) measurable_const
  have hF_int : Integrable F (μ.prod μ) := by
    refine (hint_y.mul_prod hint_t).mono' hF_meas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
      dsimp only [μ]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hmem] with p ⟨_, ht⟩
    dsimp only [F]; split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) (Real.exp_nonneg _))
        (Real.exp_nonneg _))]; linarith
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (rpow_nonneg ht.le _) (Real.exp_nonneg _))
  have hleft :
      ∫ y in Set.Ioi (0 : ℝ), Real.upperIncompleteGamma (1 / 2 : ℝ) (A * y) * Real.exp (-(B * y)) =
      ∫ y, (∫ t, F (y, t) ∂μ) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [Real.upperIncompleteGamma_eq_integral (mul_nonneg hA.le hy.le), ← integral_mul_const]
    have hind : (fun t : ℝ ↦ F (y, t)) =
        Set.indicator (Set.Ioi (A * y))
          (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) * Real.exp (-(B * y))) := by
      ext t; simp [F, Set.indicator, Set.mem_Ioi]
    rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (mul_pos hA hy).le)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  have hinner : ∀ t : ℝ, 0 < t →
      ∫ y, F (y, t) ∂μ = B⁻¹ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) -
        t ^ (-(1 / 2 : ℝ)) * Real.exp (-((1 + B / A) * t))) := fun t ht ↦ by
    have hset_eq : {y : ℝ | A * y < t} ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (t / A) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioo,
        lt_div_iff₀' hA]; exact and_comm
    have hind : (fun y : ℝ ↦ F (y, t)) =
        Set.indicator {y : ℝ | A * y < t}
          (fun y : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) * Real.exp (-(B * y))) := by
      ext y; simp [F, Set.indicator]
    have hmeas_lt : MeasurableSet {y : ℝ | A * y < t} :=
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const).measurableSet
    rw [hind, integral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt, hset_eq,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (div_pos ht hA).le,
      intervalIntegral.integral_const_mul]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (t / A),
        HasDerivAt (fun u : ℝ ↦ -(B⁻¹ * Real.exp (-(B * u)))) (Real.exp (-(B * y))) y :=
      fun y _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ -(B * u)) (-B) y := by
          have h := ((hasDerivAt_id y).const_mul (-B))
          simpa [neg_mul] using h
        have h2 : HasDerivAt (fun u : ℝ ↦ -(B⁻¹ * Real.exp (-(B * u))))
            (-(B⁻¹ * (Real.exp (-(B * y)) * (-B)))) y := by
          have h := (h1.exp.const_mul (-B⁻¹))
          simpa [neg_mul] using h
        have hval : -(B⁻¹ * (Real.exp (-(B * y)) * (-B))) = Real.exp (-(B * y)) := by
          field_simp [hB.ne']
        rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(B * y))).intervalIntegrable 0 (t / A))]
    have hexp : Real.exp (-t) * Real.exp (-(B * (t / A))) = Real.exp (-((1 + B / A) * t)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hA.ne']; ring
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
    calc t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) * (-(B⁻¹ * Real.exp (-(B * (t / A)))) + B⁻¹)
        = B⁻¹ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) -
            t ^ (-(1 / 2 : ℝ)) * (Real.exp (-t) * Real.exp (-(B * (t / A))))) := by ring
      _ = B⁻¹ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) -
            t ^ (-(1 / 2 : ℝ)) * Real.exp (-((1 + B / A) * t))) := by rw [hexp]
  rw [hleft, integral_integral_swap (f := fun y t ↦ F (y, t)) hF_int,
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hinner t ht,
    integral_const_mul, integral_sub hint_t (integrableOn_rpow_neg_half_mul_exp (by positivity)),
    show ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) = Real.sqrt π by
      simpa [one_mul, div_one] using integral_Ioi_rpow_neg_half_mul_exp one_pos,
    integral_Ioi_rpow_neg_half_mul_exp (by positivity : 0 < 1 + B / A)]

/-- **Incomplete-Gamma Laplace integral**: for `0 < A` and `0 < B`,
`∫ y in Set.Ioi 0, upperIncompleteGamma (-1/2) (A * y) * exp (-(B * y)) =`
`2 * √π / (√A * (√(A + B) + √A))`. -/
theorem integral_Ioi_upperIncompleteGamma_neg_half_mul_exp {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ y in Set.Ioi (0 : ℝ),
      Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (A * y) * Real.exp (-(B * y)) =
    2 * Real.sqrt π / (Real.sqrt A * (Real.sqrt (A + B) + Real.sqrt A)) := by
  have hrec : ∀ y : ℝ, 0 < y →
      Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (A * y) * Real.exp (-(B * y)) =
      (2 * A ^ (-(1 / 2 : ℝ))) * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-((A + B) * y))) -
      2 * (Real.upperIncompleteGamma (1 / 2 : ℝ) (A * y) * Real.exp (-(B * y))) := fun y hy ↦ by
    have h := Real.upperIncompleteGamma_add_one_of_pos_right (-(1 / 2 : ℝ)) (mul_pos hA hy)
    rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.mul_rpow hA.le hy.le] at h
    have hexp : Real.exp (-(A * y)) * Real.exp (-(B * y)) = Real.exp (-((A + B) * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hΓ : Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (A * y) =
        2 * (A ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ))) * Real.exp (-(A * y)) -
          2 * Real.upperIncompleteGamma (1 / 2 : ℝ) (A * y) := by linarith
    rw [hΓ]
    calc (2 * (A ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ))) * Real.exp (-(A * y)) -
            2 * Real.upperIncompleteGamma (1 / 2 : ℝ) (A * y)) * Real.exp (-(B * y))
        = (2 * A ^ (-(1 / 2 : ℝ))) *
            (y ^ (-(1 / 2 : ℝ)) * (Real.exp (-(A * y)) * Real.exp (-(B * y)))) -
          2 * (Real.upperIncompleteGamma (1 / 2 : ℝ) (A * y) * Real.exp (-(B * y))) := by ring
      _ = _ := by rw [hexp]
  have hint2 : IntegrableOn
      (fun y : ℝ ↦ 2 * (Real.upperIncompleteGamma (1 / 2 : ℝ) (A * y) * Real.exp (-(B * y))))
      (Set.Ioi 0) := by
    have hexp_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(B * y))) (Set.Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) one_pos hB le_rfl).congr_fun
        (fun _ _ ↦ by simp [Real.rpow_zero]) measurableSet_Ioi
    have hcont : Continuous
        (fun y : ℝ ↦ Real.upperIncompleteGamma (1 / 2 : ℝ) (A * y) * Real.exp (-(B * y))) :=
      ((Real.continuous_upperIncompleteGamma (by norm_num)).comp
        (continuous_const.mul continuous_id)).mul (by fun_prop)
    have hdom : IntegrableOn (fun y : ℝ ↦ Real.Gamma (1 / 2 : ℝ) * Real.exp (-(B * y)))
        (Set.Ioi 0) := hexp_int.const_mul _
    refine (hdom.mono' hcont.aestronglyMeasurable ?_).const_mul 2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.upperIncompleteGamma_nonneg _ _) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right (Real.upperIncompleteGamma_le_gamma (by norm_num) _)
      (Real.exp_nonneg _)
  rw [setIntegral_congr_fun measurableSet_Ioi hrec,
    integral_sub ((integrableOn_rpow_neg_half_mul_exp (add_pos hA hB)).const_mul _) hint2,
    integral_const_mul, integral_const_mul, integral_Ioi_rpow_neg_half_mul_exp (add_pos hA hB),
    integral_Ioi_upperIncompleteGamma_half_mul_exp hA hB]
  set a := Real.sqrt A; set c := Real.sqrt (A + B)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hA
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (add_pos hA hB)
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA.le
  have hc2 : c ^ 2 = A + B := Real.sq_sqrt (add_pos hA hB).le
  have hArpow : A ^ (-(1 / 2 : ℝ)) = a⁻¹ := by rw [Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow]
  have hsqrt1 : Real.sqrt (π / (A + B)) = Real.sqrt π / c := Real.sqrt_div Real.pi_nonneg _
  have hsqrt2 : Real.sqrt (π / (1 + B / A)) = Real.sqrt π * (a / c) := by
    rw [show π / (1 + B / A) = π * (A / (A + B)) by field_simp [hA.ne', (add_pos hA hB).ne'],
      Real.sqrt_mul Real.pi_nonneg, Real.sqrt_div hA.le]
  rw [hArpow, hsqrt1, hsqrt2, show B = (c - a) * (c + a) by nlinarith]
  have hsub_ne : c - a ≠ 0 := fun h0 ↦ by have := sub_eq_zero.mp h0; nlinarith
  field_simp [ha_pos.ne', hc_pos.ne', (add_pos hc_pos ha_pos).ne', hsub_ne]; ring

/-- **Mellin limit as `s → 0⁺` for the incomplete-Gamma Laplace integral**: for `0 < A`
and `0 < B`,
`∫ y in Set.Ioi 0, Γ(-1/2, A * y) * exp(-B * y) * y^s → 2 * √π / (√A * (√(A + B) + √A))`. -/
theorem tendsto_integral_Ioi_upperIncompleteGamma_neg_half_mul_exp {A B : ℝ} (hA : 0 < A)
    (hB : 0 < B) :
    Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (A * y) : ℂ) *
          cexp (-(B * y : ℝ)) * ((y ^ s : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 ((2 * Real.sqrt π / (Real.sqrt A * (Real.sqrt (A + B) + Real.sqrt A)) : ℝ) : ℂ)) := by
  let bound : ℝ → ℝ := fun y ↦
    2 * A ^ (-(1 / 2 : ℝ)) * (y ^ (-(1 / 2 : ℝ)) * Real.exp (-((A + B) * y)) +
      y ^ (1 / 2 : ℝ) * Real.exp (-((A + B) * y)))
  have hbound_int : IntegrableOn bound (Set.Ioi 0) :=
    ((integrableOn_rpow_neg_half_mul_exp (add_pos hA hB)).add
      ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (3 / 2 : ℝ)) (by norm_num)
        (add_pos hA hB) le_rfl).congr_fun
        (fun _ _ ↦ by rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num])
        measurableSet_Ioi)).const_mul _
  have htarget :
      ∫ y in Set.Ioi (0 : ℝ),
        (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (A * y) : ℂ) * cexp (-(B * y : ℝ)) =
      ((2 * Real.sqrt π / (Real.sqrt A * (Real.sqrt (A + B) + Real.sqrt A)) : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ by
          rw [cexp_neg_ofReal, ← Complex.ofReal_mul]),
      integral_complex_ofReal, integral_Ioi_upperIncompleteGamma_neg_half_mul_exp hA hB]
  rw [← htarget]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun s ↦ ?_
    have hΓ : ContinuousOn (fun y : ℝ ↦ Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (A * y))
        (Set.Ioi 0) :=
      (Real.continuousOn_upperIncompleteGamma_Ioi _).comp
        (continuous_const.mul continuous_id).continuousOn (fun _ hy ↦ mul_pos hA hy)
    have hrp : ContinuousOn (fun y : ℝ ↦ y ^ s) (Set.Ioi 0) :=
      fun y hy ↦ (Real.continuousAt_rpow_const y s (Or.inl hy.ne')).continuousWithinAt
    exact (((Complex.continuous_ofReal.comp_continuousOn hΓ).mul
      (by fun_prop : Continuous fun y : ℝ ↦ cexp (-(B * y : ℝ))).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn hrp)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hΓ_le : Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (A * y) ≤
        2 * A ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)) * Real.exp (-(A * y)) := by
      have h := Real.upperIncompleteGamma_add_one_of_pos_right (-(1 / 2 : ℝ)) (mul_pos hA hy)
      rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.mul_rpow hA.le hy.le] at h
      linarith [Real.upperIncompleteGamma_nonneg (1 / 2 : ℝ) (A * y)]
    have hys_le : y ^ s ≤ 1 + y := by
      rcases le_or_gt y 1 with hy1 | hy1
      · linarith [Real.rpow_le_one hy.le hy1 hs.1.le]
      · linarith [Real.rpow_one y ▸ Real.rpow_le_rpow_of_exponent_le hy1.le hs.2.le]
    rw [cexp_neg_ofReal, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.upperIncompleteGamma_nonneg _ _),
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    have hexp : Real.exp (-(A * y)) * Real.exp (-(B * y)) = Real.exp (-((A + B) * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hy1 : y ^ (-(1 / 2 : ℝ)) * y = y ^ (1 / 2 : ℝ) := by
      calc y ^ (-(1 / 2 : ℝ)) * y = y ^ (-(1 / 2 : ℝ)) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
    calc Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (A * y) * Real.exp (-(B * y)) * y ^ s
        ≤ (2 * A ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)) * Real.exp (-(A * y))) *
            Real.exp (-(B * y)) * (1 + y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hΓ_le (Real.exp_nonneg _)) hys_le
            (Real.rpow_nonneg hy.le _) (by positivity)
      _ = 2 * A ^ (-(1 / 2 : ℝ)) * (y ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-(A * y)) * Real.exp (-(B * y))) +
            (y ^ (-(1 / 2 : ℝ)) * y) * (Real.exp (-(A * y)) * Real.exp (-(B * y)))) := by ring
      _ = bound y := by rw [hexp, hy1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have h1 : Tendsto (fun s : ℝ ↦ y ^ s) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa [Real.rpow_zero] using (Real.continuousAt_const_rpow (b := (0 : ℝ)) hy.ne').tendsto
    have hrp : Tendsto (fun s : ℝ ↦ ((y ^ s : ℝ) : ℂ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (1 : ℂ)) := by
      have hc : Tendsto (fun s : ℝ ↦ ((y ^ s : ℝ) : ℂ))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp
          (h1.mono_left nhdsWithin_le_nhds)
      rwa [Complex.ofReal_one] at hc
    simpa using tendsto_const_nhds.mul hrp

end IncompleteGammaLaplace

/-! ### 5. Canonical Weight-`2` Holomorphic Projection Megatheorem and Corollaries -/

section MegatheoremAndCorollaries

/-- **Weight-`2` holomorphic projection theorem** (Sturm 1980; Gross–Zagier 1986;
Imamoğlu–Raum–Richter 2014): if `Γ ≤ SL(2, ℤ)` has finite index and `f : ℍ → ℂ` satisfies
`HasModerateWeightTwoGrowth Γ N f`, then `holomorphicProjection 2 N f` decomposes as
`g + c • EisensteinSeries.E2` for `g : ModularForm (Γ.map (mapGL ℝ)) 2` and `c : ℂ`, its
`q`-expansion coefficients match `holProjConstTerm N f` and `holProjCoeff 2 N f n`, and the
completion `g + c • E2Star` intertwines holomorphic projection with every `SL(2, ℤ)` slash. -/
public megatheorem holomorphicProjection_weightTwo_mem_quasiModular
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {N : ℕ} {f : ℍ → ℂ}
    (hf : HasModerateWeightTwoGrowth Γ N f) :
    ∃ (g : ModularForm (Γ.map (mapGL ℝ)) 2) (c : ℂ),
      holomorphicProjection 2 N f = (g : ℍ → ℂ) + c • EisensteinSeries.E2 ∧
      (UpperHalfPlane.qExpansion (N : ℝ) (holomorphicProjection 2 N f)).coeff 0 =
        holProjConstTerm N f ∧
      (∀ n : ℕ, 0 < n →
        (UpperHalfPlane.qExpansion (N : ℝ) (holomorphicProjection 2 N f)).coeff n =
          holProjCoeff 2 N f n) ∧
      (∀ (γ : SL(2, ℤ)) {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex] {N' : ℕ},
        HasModerateWeightTwoGrowth Γ' N' (f ∣[(2 : ℤ)] γ) →
        ∃ (g' : ModularForm (Γ'.map (mapGL ℝ)) 2) (c' : ℂ),
          holomorphicProjection 2 N' (f ∣[(2 : ℤ)] γ) = (g' : ℍ → ℂ) + c' • EisensteinSeries.E2 ∧
          (((g : ℍ → ℂ) + c • E2Star) ∣[(2 : ℤ)] γ) = (g' : ℍ → ℂ) + c' • E2Star)

/-- Every function satisfying `HasModerateWeightTwoGrowth Γ N` projects into
`quasiModularSubmodule Γ 2 1`. -/
@[megatheorem_corollary]
theorem holomorphicProjection_mem_quasiModular
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {N : ℕ} {f : ℍ → ℂ}
    (hf : HasModerateWeightTwoGrowth Γ N f) :
    holomorphicProjection 2 N f ∈ quasiModularSubmodule Γ 2 1 := by
  obtain ⟨g, c, hproj, -, -, -⟩ := holomorphicProjection_weightTwo_mem_quasiModular hf
  rw [hproj]
  exact Submodule.add_mem _ (mono_depth_quasiModularSubmodule (Nat.zero_le 1)
    (mem_quasiModularSubmodule_zero_iff.mpr ⟨g, rfl⟩))
    (Submodule.smul_mem _ c (E2_mem_quasiModularSubmodule Γ))

/-- The constant `q`-expansion coefficient of `holomorphicProjection 2 N f` equals
`holProjConstTerm N f`. -/
@[megatheorem_corollary]
theorem qExpansion_holomorphicProjection_coeff_zero
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {N : ℕ} {f : ℍ → ℂ}
    (hf : HasModerateWeightTwoGrowth Γ N f) :
    (UpperHalfPlane.qExpansion (N : ℝ) (holomorphicProjection 2 N f)).coeff 0 =
      holProjConstTerm N f :=
  (holomorphicProjection_weightTwo_mem_quasiModular hf).choose_spec.choose_spec.2.1

/-- For `n > 0`, the `n`-th `q`-expansion coefficient of `holomorphicProjection 2 N f` equals
`holProjCoeff 2 N f n`. -/
@[megatheorem_corollary]
theorem qExpansion_holomorphicProjection_coeff_pos
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {N : ℕ} {f : ℍ → ℂ}
    (hf : HasModerateWeightTwoGrowth Γ N f) {n : ℕ} (hn : 0 < n) :
    (UpperHalfPlane.qExpansion (N : ℝ) (holomorphicProjection 2 N f)).coeff n =
      holProjCoeff 2 N f n :=
  (holomorphicProjection_weightTwo_mem_quasiModular hf).choose_spec.choose_spec.2.2.1 n hn

private lemma dbarUpperHalfPlane_E2Star_I : dbarUpperHalfPlane E2Star UpperHalfPlane.I ≠ 0 := by
  have hinv_c1 : IsC1OnUpperHalfPlane (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) := by
    have hc2 : IsC2OnUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - (2 : ℤ))) :=
      ((isHarmonicWeakMaassForm_iff _ _ _).mp (isHarmonicWeakMaassForm_zpowers_T_im_zpow 2).1).1
    have hfun : (fun z : ℍ ↦ (z.im : ℂ) ^ (1 - (2 : ℤ))) = fun z : ℍ ↦ ((z.im : ℂ))⁻¹ := by
      ext z; simp
    exact (hfun ▸ hc2).isC1
  have hE2_hol : IsHolomorphicOnUpperHalfPlane EisensteinSeries.E2 :=
    (isHolomorphicOnUpperHalfPlane_iff _).mpr E2_mdifferentiable
  have hE2Star_eq : E2Star = EisensteinSeries.E2 -
      (3 / (π : ℂ)) • (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) := by ext z; simp [E2Star_apply]
  have hsmul_c1 : IsC1OnUpperHalfPlane ((3 / (π : ℂ)) • (fun z : ℍ ↦ ((z.im : ℂ))⁻¹)) :=
    (isC1OnUpperHalfPlane_iff _).mpr <|
      contDiffOn_const.smul ((isC1OnUpperHalfPlane_iff _).mp hinv_c1)
  have hdbar_inv : dbarUpperHalfPlane (fun z : ℍ ↦ ((z.im : ℂ))⁻¹) UpperHalfPlane.I =
      -(2 : ℂ)⁻¹ * I := by
    have h := dbarUpperHalfPlane_im_zpow (-1) UpperHalfPlane.I
    rw [show (fun z : ℍ ↦ (z.im : ℂ) ^ (-1 : ℤ)) = fun z : ℍ ↦ ((z.im : ℂ))⁻¹ by ext z; simp] at h
    simpa [UpperHalfPlane.I_im] using h
  rw [hE2Star_eq, dbarUpperHalfPlane_sub hE2_hol.isC1 hsmul_c1 UpperHalfPlane.I,
    dbarUpperHalfPlane_eq_zero_of_holomorphic hE2_hol UpperHalfPlane.I,
    dbarUpperHalfPlane_smul (3 / (π : ℂ)) hinv_c1 UpperHalfPlane.I, hdbar_inv]
  simp only [zero_sub, neg_mul, mul_neg, neg_neg, ← mul_assoc]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num : (3 : ℂ) ≠ 0)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (inv_ne_zero two_ne_zero)) I_ne_zero

/-- **Slash equivariance on genuinely modular projections**: when `holomorphicProjection 2 N f`
equals `g : ModularForm (Γ.map (mapGL ℝ)) 2`, the `E₂`-component vanishes and holomorphic
projection commutes with `∣[2] γ` for every `γ ∈ SL(2, ℤ)` preserving moderate growth. -/
@[megatheorem_corollary]
theorem holomorphicProjection_slash_eq_of_mem_modularForm
    {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ'.FiniteIndex] {N N' : ℕ} {f : ℍ → ℂ}
    (hf : HasModerateWeightTwoGrowth Γ N f)
    (g : ModularForm (Γ.map (mapGL ℝ)) 2) (hg : holomorphicProjection 2 N f = (g : ℍ → ℂ))
    (γ : SL(2, ℤ)) (hfγ : HasModerateWeightTwoGrowth Γ' N' (f ∣[(2 : ℤ)] γ)) :
    holomorphicProjection 2 N' (f ∣[(2 : ℤ)] γ) = (g : ℍ → ℂ) ∣[(2 : ℤ)] γ := by
  obtain ⟨g₀, c, hproj, -, -, hslash⟩ := holomorphicProjection_weightTwo_mem_quasiModular hf
  have hc : c = 0 := by
    by_contra hc0
    have hmem_cE2 : c • EisensteinSeries.E2 ∈ quasiModularSubmodule Γ 2 0 := by
      have heq : c • EisensteinSeries.E2 =
          ((g - g₀ : ModularForm (Γ.map (mapGL ℝ)) 2) : ℍ → ℂ) := by
        ext τ; have hτ := congrFun (hproj.symm.trans hg) τ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, FunLike.coe_sub, Pi.sub_apply] at hτ ⊢
        linear_combination hτ
      exact heq ▸ mem_quasiModularSubmodule_zero_iff.mpr ⟨g - g₀, rfl⟩
    exact E2_notMem_quasiModularSubmodule_zero Γ
      (by simpa [smul_smul, inv_mul_cancel₀ hc0] using Submodule.smul_mem _ c⁻¹ hmem_cE2)
  have hg₀ : (g₀ : ℍ → ℂ) = (g : ℍ → ℂ) := by
    rw [hc, zero_smul, add_zero] at hproj; exact hproj.symm.trans hg
  obtain ⟨g', c', hproj', hstar⟩ := hslash γ hfγ
  rw [hc, zero_smul, add_zero, hg₀] at hstar
  have hc' : c' = 0 := by
    have hholL : IsHolomorphicOnUpperHalfPlane ((g : ℍ → ℂ) ∣[(2 : ℤ)] γ) :=
      (isHolomorphicOnUpperHalfPlane_iff _).mpr (g.holo'.slash 2 γ)
    have hholg' : IsHolomorphicOnUpperHalfPlane (g' : ℍ → ℂ) :=
      (isHolomorphicOnUpperHalfPlane_iff _).mpr g'.holo'
    have hE2Star_c1 : IsC1OnUpperHalfPlane E2Star :=
      ((isHarmonicWeakMaassForm_iff _ _ _).mp isHarmonicWeakMaassForm_E2Star).1.isC1
    have hsmul_c1 : IsC1OnUpperHalfPlane (c' • E2Star) :=
      (isC1OnUpperHalfPlane_iff _).mpr <|
        contDiffOn_const.smul ((isC1OnUpperHalfPlane_iff _).mp hE2Star_c1)
    have hdbar := congrArg (fun F : ℍ → ℂ ↦ dbarUpperHalfPlane F UpperHalfPlane.I) hstar
    rw [dbarUpperHalfPlane_eq_zero_of_holomorphic hholL UpperHalfPlane.I,
      dbarUpperHalfPlane_add hholg'.isC1 hsmul_c1 UpperHalfPlane.I,
      dbarUpperHalfPlane_eq_zero_of_holomorphic hholg' UpperHalfPlane.I, zero_add,
      dbarUpperHalfPlane_smul c' hE2Star_c1 UpperHalfPlane.I] at hdbar
    exact (mul_eq_zero.mp hdbar.symm).resolve_right dbarUpperHalfPlane_E2Star_I
  rw [hc', zero_smul, add_zero] at hproj' hstar
  rw [hproj', hstar]

/-- **Diamond-operator equivariance on genuinely modular projections**: for `Γ₁(M)` (`M ≠ 0`),
`γ ∈ Γ₀(M)` representing `d : (ZMod M)ˣ`, if `holomorphicProjection 2 1 f = g` for
`g : ModularForm ((Gamma1 M).map (mapGL ℝ)) 2` and `f ∣[2] γ` has moderate growth, then
`holomorphicProjection 2 1 (f ∣[2] γ) = TauCeti.diamondOp 2 d g`. -/
@[megatheorem_corollary]
theorem holomorphicProjection_diamondOp_eq
    {M : ℕ} [NeZero M] {f : ℍ → ℂ}
    (hf : HasModerateWeightTwoGrowth (Gamma1 M) 1 f)
    (g : ModularForm ((Gamma1 M).map (mapGL ℝ)) 2)
    (hg : holomorphicProjection 2 1 f = (g : ℍ → ℂ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) {d : (ZMod M)ˣ}
    (hd : (Gamma0Map M).toHomUnits ⟨γ, hγ⟩ = d)
    (hfγ : HasModerateWeightTwoGrowth (Gamma1 M) 1 (f ∣[(2 : ℤ)] γ)) :
    holomorphicProjection 2 1 (f ∣[(2 : ℤ)] γ) = (TauCeti.diamondOp 2 d g : ℍ → ℂ) := by
  rw [holomorphicProjection_slash_eq_of_mem_modularForm hf g hg γ hfγ,
    TauCeti.coe_diamondOp 2 d ⟨γ, hγ⟩ hd g]
  rfl

end MegatheoremAndCorollaries

end PaperLib.ModularForm
