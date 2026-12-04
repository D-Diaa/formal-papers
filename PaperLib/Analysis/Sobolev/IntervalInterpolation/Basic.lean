module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Grid Energies and Analytic Interpolation Helpers on Closed Intervals

Foundational definitions and analytic estimates for uniform-grid discrete-to-continuous
interpolation inequalities on bounded closed intervals `Set.Icc a b` (`a < b`) in real Banach
spaces (`[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`).

## Main declarations

* `Sobolev.uniformGridNode`: the `j`-th uniform grid node `a + (b - a) * equidistantUnitNodes M j`.
* `Sobolev.gridAvgNormSq`: the discrete grid-average squared norm
  `((M + 1)⁻¹) * ∑ j, ‖u (uniformGridNode a b M j)‖ ^ 2`.
* `Sobolev.sobolevDerivEnergySq`, `Sobolev.sobolevDerivEnergy`: the `H^m` derivative energy
  `∑ k ∈ Finset.Icc 1 m, ∫ t in a..b, ‖iteratedDerivWithin k u (Set.Icc a b) t‖ ^ 2` and its
  square root on `Set.Icc a b`.
* `Sobolev.sub_eq_integral_derivWithin`, `Sobolev.norm_sub_sq_le_abs_sub_mul_integral`,
  `Sobolev.norm_sub_sq_le_abs_sub_mul_energy`: Banach-valued `C¹` fundamental theorem of calculus
  and `H¹` oscillation bounds on `Set.Icc a b`.
* `Sobolev.norm_sub_nodalReconstruct_taylor_sq_le`,
  `Sobolev.norm_derivWithin_sub_deriv_nodalReconstruct_sq_le`: Taylor integral remainder bounds for
  Lagrange nodal reconstruction and its first derivative in Banach spaces.
* `Sobolev.rpow_scale_identities`, `Sobolev.intervalIntegral_sum_uniformGridNode`: scaling
  identities and telescoping grid interval-integral identities.
-/

@[expose] public section

noncomputable section

namespace Sobolev

open Filter MeasureTheory Set
open scoped Interval Polynomial

/-! ### 1. Uniform Grid Nodes, Grid-Average Energy, and Sobolev Derivative Energy -/

section Definitions

/-- The `j`-th uniform grid node `a + (b - a) * equidistantUnitNodes M j` on `[a, b]` with
`M + 1` grid points (`M` subintervals when `1 ≤ M`). -/
def uniformGridNode (a b : ℝ) (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  a + (b - a) * Quadrature.equidistantUnitNodes M j

/-- Definitional expansion of `Sobolev.uniformGridNode`. -/
theorem uniformGridNode_def (a b : ℝ) (M : ℕ) (j : Fin (M + 1)) :
    uniformGridNode a b M j = a + (b - a) * Quadrature.equidistantUnitNodes M j := rfl

/-- Expanded evaluation of `Sobolev.uniformGridNode` at index `j`. -/
@[simp, grind =]
theorem uniformGridNode_apply (a b : ℝ) (M : ℕ) (j : Fin (M + 1)) :
    uniformGridNode a b M j = a + (b - a) * (if M = 0 then 0 else (j : ℝ) / M) := by
  rw [uniformGridNode_def, Quadrature.equidistantUnitNodes_apply]

/-- The initial uniform grid node `j = 0` equals `a`. -/
theorem uniformGridNode_zero (a b : ℝ) (M : ℕ) : uniformGridNode a b M 0 = a := by
  rw [uniformGridNode_def, Quadrature.equidistantUnitNodes_zero, mul_zero, add_zero]

/-- For `1 ≤ M`, the terminal uniform grid node `Fin.last M` equals `b`. -/
theorem uniformGridNode_last {a b : ℝ} {M : ℕ} (hM : 1 ≤ M) :
    uniformGridNode a b M (Fin.last M) = b := by
  rw [uniformGridNode_def, Quadrature.equidistantUnitNodes_last hM, mul_one, add_sub_cancel]

/-- Every uniform grid node lies in `Set.Icc a b` when `a ≤ b`. -/
theorem uniformGridNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (M : ℕ) (j : Fin (M + 1)) :
    uniformGridNode a b M j ∈ Set.Icc a b := by
  have hunit := Quadrature.equidistantUnitNodes_mem_Icc M j
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [uniformGridNode_def]
  exact ⟨by nlinarith [hunit.1], by nlinarith [hunit.2]⟩

/-- For `1 ≤ M`, `uniformGridNode a b M j` equals `a + j * ((b - a) / M)`. -/
theorem uniformGridNode_eq_add_mul_step {a b : ℝ} {M : ℕ} (hM : 1 ≤ M) (j : Fin (M + 1)) :
    uniformGridNode a b M j = a + (j : ℝ) * ((b - a) / M) := by
  have hM0 : M ≠ 0 := Nat.one_le_iff_ne_zero.mp hM
  simp [uniformGridNode_apply, hM0]; ring

/-- Consecutive uniform grid nodes have spacing `(b - a) / M` when `1 ≤ M`. -/
theorem uniformGridNode_succ_sub {a b : ℝ} {M : ℕ} (hM : 1 ≤ M) (j : Fin M) :
    uniformGridNode a b M j.succ - uniformGridNode a b M j.castSucc = (b - a) / M := by
  rw [uniformGridNode_eq_add_mul_step hM, uniformGridNode_eq_add_mul_step hM]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- For `a < b` and `1 ≤ M`, `uniformGridNode a b M` is strictly increasing. -/
theorem strictMono_uniformGridNode {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 1 ≤ M) :
    StrictMono (uniformGridNode a b M) := fun _ _ hij ↦ by
  rw [uniformGridNode_def, uniformGridNode_def]
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hlt := Quadrature.strictMono_equidistantUnitNodes hM hij
  gcongr

/-- For `a < b` and `1 ≤ M`, `uniformGridNode a b M` is injective. -/
theorem injective_uniformGridNode {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 1 ≤ M) :
    Function.Injective (uniformGridNode a b M) :=
  (strictMono_uniformGridNode hab hM).injective

/-- Discrete grid-average squared norm
`((M : ℝ) + 1)⁻¹ * ∑ j : Fin (M + 1), ‖u (uniformGridNode a b M j)‖ ^ 2`. -/
def gridAvgNormSq {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (a b : ℝ) (M : ℕ) : ℝ :=
  ((M : ℝ) + 1)⁻¹ * ∑ j : Fin (M + 1), ‖u (uniformGridNode a b M j)‖ ^ 2

/-- Definitional expansion of `Sobolev.gridAvgNormSq`. -/
theorem gridAvgNormSq_def {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (a b : ℝ) (M : ℕ) :
    gridAvgNormSq u a b M =
      ((M : ℝ) + 1)⁻¹ * ∑ j : Fin (M + 1), ‖u (uniformGridNode a b M j)‖ ^ 2 := rfl

/-- Explicit expansion of `Sobolev.gridAvgNormSq` in terms of `Quadrature.equidistantUnitNodes`. -/
theorem gridAvgNormSq_eq_equidistantUnitNodes {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (a b : ℝ) (M : ℕ) :
    gridAvgNormSq u a b M =
      ((M : ℝ) + 1)⁻¹ *
        ∑ j : Fin (M + 1), ‖u (a + (b - a) * Quadrature.equidistantUnitNodes M j)‖ ^ 2 := rfl

/-- Nonnegativity of `Sobolev.gridAvgNormSq`. -/
theorem gridAvgNormSq_nonneg {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (a b : ℝ) (M : ℕ) :
    0 ≤ gridAvgNormSq u a b M :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At `M = 0`, `Sobolev.gridAvgNormSq` reduces to `‖u a‖ ^ 2`. -/
@[simp, grind =]
theorem gridAvgNormSq_zero_steps {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (a b : ℝ) :
    gridAvgNormSq u a b 0 = ‖u a‖ ^ 2 := by
  simp [gridAvgNormSq_def]

/-- The grid-average squared norm of the zero function is zero. -/
@[simp, grind =]
theorem gridAvgNormSq_zero {E : Type*} [NormedAddCommGroup E] (a b : ℝ) (M : ℕ) :
    gridAvgNormSq (0 : ℝ → E) a b M = 0 := by
  simp [gridAvgNormSq_def]

/-- The grid-average squared norm of `fun _ ↦ 0` is zero. -/
@[simp, grind =]
theorem gridAvgNormSq_fun_zero {E : Type*} [NormedAddCommGroup E] (a b : ℝ) (M : ℕ) :
    gridAvgNormSq (fun _ ↦ (0 : E)) a b M = 0 := by
  simp [gridAvgNormSq_def]

/-- The grid-average squared norm of a constant function `fun _ ↦ v` equals `‖v‖ ^ 2`. -/
@[simp]
theorem gridAvgNormSq_const {E : Type*} [NormedAddCommGroup E] (v : E) (a b : ℝ) (M : ℕ) :
    gridAvgNormSq (fun _ ↦ v) a b M = ‖v‖ ^ 2 := by
  rw [gridAvgNormSq_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, inv_mul_cancel_left₀ (by positivity)]

/-- Negation invariance of `Sobolev.gridAvgNormSq`. -/
@[simp, grind =]
theorem gridAvgNormSq_neg {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (a b : ℝ) (M : ℕ) :
    gridAvgNormSq (-u) a b M = gridAvgNormSq u a b M := by
  simp [gridAvgNormSq_def]

/-- Scaling of `Sobolev.gridAvgNormSq` under scalar multiplication. -/
@[simp, grind =]
theorem gridAvgNormSq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (u : ℝ → E) (a b : ℝ) (M : ℕ) :
    gridAvgNormSq (c • u) a b M = c ^ 2 * gridAvgNormSq u a b M := by
  simp only [gridAvgNormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  ring

/-- Every grid node squared norm is bounded by `(M + 1) * gridAvgNormSq u a b M`. -/
theorem norm_sq_uniformGridNode_le_mul_gridAvgNormSq {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (a b : ℝ) (M : ℕ) (j : Fin (M + 1)) :
    ‖u (uniformGridNode a b M j)‖ ^ 2 ≤ ((M : ℝ) + 1) * gridAvgNormSq u a b M := by
  rw [gridAvgNormSq_def, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact Finset.single_le_sum (f := fun i ↦ ‖u (uniformGridNode a b M i)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Squared `H^m` derivative energy
`∑ k ∈ Finset.Icc 1 m, ∫ t in a..b, ‖iteratedDerivWithin k u (Set.Icc a b) t‖ ^ 2`
on `Set.Icc a b`. -/
def sobolevDerivEnergySq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u : ℝ → E) (a b : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, ∫ t in a..b, ‖iteratedDerivWithin k u (Set.Icc a b) t‖ ^ 2

/-- `H^m` derivative energy `Real.sqrt (sobolevDerivEnergySq m u a b)` on `Set.Icc a b`. -/
def sobolevDerivEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u : ℝ → E) (a b : ℝ) : ℝ :=
  Real.sqrt (sobolevDerivEnergySq m u a b)

/-- Definitional expansion of `Sobolev.sobolevDerivEnergySq`. -/
theorem sobolevDerivEnergySq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u : ℝ → E) (a b : ℝ) :
    sobolevDerivEnergySq m u a b =
      ∑ k ∈ Finset.Icc 1 m, ∫ t in a..b, ‖iteratedDerivWithin k u (Set.Icc a b) t‖ ^ 2 := rfl

/-- Definitional expansion of `Sobolev.sobolevDerivEnergy`. -/
theorem sobolevDerivEnergy_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u : ℝ → E) (a b : ℝ) :
    sobolevDerivEnergy m u a b = Real.sqrt (sobolevDerivEnergySq m u a b) := rfl

/-- Nonnegativity of `Sobolev.sobolevDerivEnergySq` when `a ≤ b`. -/
theorem sobolevDerivEnergySq_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u : ℝ → E) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ sobolevDerivEnergySq m u a b :=
  Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `Sobolev.sobolevDerivEnergy`. -/
theorem sobolevDerivEnergy_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u : ℝ → E) (a b : ℝ) :
    0 ≤ sobolevDerivEnergy m u a b :=
  Real.sqrt_nonneg _

/-- Squaring `Sobolev.sobolevDerivEnergy` recovers `Sobolev.sobolevDerivEnergySq` when `a ≤ b`. -/
theorem sq_sobolevDerivEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u : ℝ → E) {a b : ℝ} (hab : a ≤ b) :
    sobolevDerivEnergy m u a b ^ 2 = sobolevDerivEnergySq m u a b :=
  Real.sq_sqrt (sobolevDerivEnergySq_nonneg m u hab)

/-- At derivative order `m = 0`, `Sobolev.sobolevDerivEnergySq` vanishes. -/
@[simp, grind =]
theorem sobolevDerivEnergySq_zero_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (a b : ℝ) : sobolevDerivEnergySq 0 u a b = 0 := by
  simp [sobolevDerivEnergySq_def]

/-- At derivative order `m = 0`, `Sobolev.sobolevDerivEnergy` vanishes. -/
@[simp, grind =]
theorem sobolevDerivEnergy_zero_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (a b : ℝ) : sobolevDerivEnergy 0 u a b = 0 := by
  simp [sobolevDerivEnergy_def]

/-- The squared `H^m` derivative energy of the zero function is zero. -/
@[simp, grind =]
theorem sobolevDerivEnergySq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (a b : ℝ) : sobolevDerivEnergySq m (0 : ℝ → E) a b = 0 := by
  simp [sobolevDerivEnergySq_def]

/-- The `H^m` derivative energy of the zero function is zero. -/
@[simp, grind =]
theorem sobolevDerivEnergy_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (a b : ℝ) : sobolevDerivEnergy m (0 : ℝ → E) a b = 0 := by
  simp [sobolevDerivEnergy_def]

/-- The squared `H^m` derivative energy of a constant function vanishes. -/
@[simp]
theorem sobolevDerivEnergySq_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (v : E) (a b : ℝ) : sobolevDerivEnergySq m (fun _ ↦ v) a b = 0 := by
  rw [sobolevDerivEnergySq_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  simp [iteratedDerivWithin_const, Nat.ne_of_gt (Finset.mem_Icc.mp hk).1]

/-- The `H^m` derivative energy of a constant function vanishes. -/
@[simp]
theorem sobolevDerivEnergy_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (v : E) (a b : ℝ) : sobolevDerivEnergy m (fun _ ↦ v) a b = 0 := by
  rw [sobolevDerivEnergy_def, sobolevDerivEnergySq_const, Real.sqrt_zero]

/-- Negation invariance of `Sobolev.sobolevDerivEnergySq`. -/
@[simp, grind =]
theorem sobolevDerivEnergySq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u : ℝ → E) (a b : ℝ) :
    sobolevDerivEnergySq m (-u) a b = sobolevDerivEnergySq m u a b := by
  simp [sobolevDerivEnergySq_def, iteratedDerivWithin_neg]

/-- Negation invariance of `Sobolev.sobolevDerivEnergy`. -/
@[simp, grind =]
theorem sobolevDerivEnergy_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (u : ℝ → E) (a b : ℝ) :
    sobolevDerivEnergy m (-u) a b = sobolevDerivEnergy m u a b := by
  rw [sobolevDerivEnergy_def, sobolevDerivEnergySq_neg, sobolevDerivEnergy_def]

/-- Scalar homogeneity of `Sobolev.sobolevDerivEnergySq`. -/
@[simp, grind =]
theorem sobolevDerivEnergySq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (c : ℝ) (u : ℝ → E) (a b : ℝ) :
    sobolevDerivEnergySq m (c • u) a b = c ^ 2 * sobolevDerivEnergySq m u a b := by
  simp only [sobolevDerivEnergySq_def, iteratedDerivWithin_const_smul_field, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, intervalIntegral.integral_const_mul, ← Finset.mul_sum]

/-- Positive homogeneity of `Sobolev.sobolevDerivEnergy`. -/
@[simp, grind =]
theorem sobolevDerivEnergy_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (c : ℝ) (u : ℝ → E) (a b : ℝ) :
    sobolevDerivEnergy m (c • u) a b = |c| * sobolevDerivEnergy m u a b := by
  rw [sobolevDerivEnergy_def, sobolevDerivEnergySq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← sobolevDerivEnergy_def]

/-- Monotonicity of `Sobolev.sobolevDerivEnergySq` in the Sobolev order `m` when `a ≤ b`. -/
theorem sobolevDerivEnergySq_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) {a b : ℝ} (hab : a ≤ b) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    sobolevDerivEnergySq m₁ u a b ≤ sobolevDerivEnergySq m₂ u a b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
    fun _ _ _ ↦ intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- Monotonicity of `Sobolev.sobolevDerivEnergy` in the Sobolev order `m` when `a ≤ b`. -/
theorem sobolevDerivEnergy_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) {a b : ℝ} (hab : a ≤ b) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    sobolevDerivEnergy m₁ u a b ≤ sobolevDerivEnergy m₂ u a b :=
  Real.sqrt_le_sqrt (sobolevDerivEnergySq_mono u hab hm)

/-- Each individual derivative-order energy `1 ≤ k ≤ m` is bounded by `sobolevDerivEnergySq`. -/
theorem integral_iteratedDerivWithin_norm_sq_le_sobolevDerivEnergySq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    {k m : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∫ t in a..b, ‖iteratedDerivWithin k u (Set.Icc a b) t‖ ^ 2 ≤
      sobolevDerivEnergySq m u a b := by
  rw [sobolevDerivEnergySq_def]
  exact Finset.single_le_sum
    (f := fun j ↦ ∫ t in a..b, ‖iteratedDerivWithin j u (Set.Icc a b) t‖ ^ 2)
    (fun _ _ ↦ intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
    (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)

end Definitions

/-! ### 2. Analytic Helpers: Interval Cauchy--Schwarz, Oscillation, and Taylor--Lagrange -/

section Helpers

/-- Interval Cauchy--Schwarz inequality `(∫ f * g)^2 ≤ (∫ f^2) * (∫ g^2)` on `[a, b]`. -/
theorem sq_intervalIntegral_mul_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun t ↦ f t * g t) volume a b) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * ∫ t in a..b, g t ^ 2 := by
  set A : ℝ := ∫ t in a..b, f t ^ 2
  set B : ℝ := ∫ t in a..b, f t * g t
  set C : ℝ := ∫ t in a..b, g t ^ 2
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * B + C := fun s ↦ by
    have hnn : 0 ≤ ∫ t in a..b, (s * f t + g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (s * f t + g t) ^ 2) =
        fun t ↦ s ^ 2 * f t ^ 2 + (2 * s) * (f t * g t) + g t ^ 2 := by ext t; ring
    rw [hexp, intervalIntegral.integral_add ((hf2.const_mul _).add (hfg.const_mul _)) hg2,
      intervalIntegral.integral_add (hf2.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [← hA0, show 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) by field_simp [hB] ] at h1
      linarith
    rw [hB0, ← hA0]; simp
  · have h1 := hquad (-B / A)
    have h2 : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> linarith

/-- Continuity on `Set.Icc a b` of the `k`-th within-interval derivative for `k ≤ m`. -/
theorem continuousOn_iteratedDerivWithin_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} (hkm : k ≤ m) {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : ContDiffOn ℝ m u (Set.Icc a b)) :
    ContinuousOn (iteratedDerivWithin k u (Set.Icc a b)) (Set.Icc a b) :=
  hu.continuousOn_iteratedDerivWithin (by exact_mod_cast hkm) (uniqueDiffOn_Icc hab)

/-- Interval integrability of `‖iteratedDerivWithin k u (Set.Icc a b) t‖ ^ 2` on `c..d`. -/
theorem intervalIntegrable_norm_iteratedDerivWithin_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} (hkm : k ≤ m) {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : ContDiffOn ℝ m u (Set.Icc a b)) {c d : ℝ}
    (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) :
    IntervalIntegrable (fun t ↦ ‖iteratedDerivWithin k u (Set.Icc a b) t‖ ^ 2) volume c d :=
  (((continuousOn_iteratedDerivWithin_Icc hkm hab hu).norm.pow 2).mono
    (uIcc_subset_Icc hc hd)).intervalIntegrable

/-- Fundamental theorem of calculus on `Set.Icc a b` expressed via `iteratedDerivWithin 1`. -/
theorem sub_eq_integral_derivWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} {u : ℝ → E} (hu : ContDiffOn ℝ 1 u (Set.Icc a b))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    u t - u s = ∫ τ in s..t, iteratedDerivWithin 1 u (Set.Icc a b) τ := by
  have hsub : uIcc s t ⊆ Set.Icc a b := uIcc_subset_Icc hs ht
  have hu_sub : ContDiffOn ℝ 1 u (uIcc s t) := hu.mono hsub
  rw [← intervalIntegral.integral_derivWithin_uIcc_of_contDiffOn_uIcc hu_sub]
  rcases eq_or_ne s t with rfl | hst
  · simp
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (min s t), volume.ae_ne (max s t)] with τ _ hτ2 hmem
    change τ ∈ Set.Ioc (min s t) (max s t) at hmem
    have hτ_uIcc : τ ∈ uIcc s t := uIoo_subset_uIcc_self ⟨hmem.1, lt_of_le_of_ne hmem.2 hτ2⟩
    have hderiv_eq : derivWithin u (uIcc s t) τ = derivWithin u (Set.Icc a b) τ := by
      change fderivWithin ℝ u (uIcc s t) τ 1 = fderivWithin ℝ u (Set.Icc a b) τ 1
      rw [← fderivWithin_subset hsub ((uniqueDiffOn_uIcc hst) τ hτ_uIcc)
        ((hu τ (hsub hτ_uIcc)).differentiableWithinAt one_ne_zero)]
    rw [iteratedDerivWithin_one, hderiv_eq]

/-- Monotonicity of interval integrals of nonnegative functions under subinterval inclusion. -/
theorem intervalIntegral_mono_sub {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hac : a ≤ c) (hdb : d ≤ b) (hf_nn : ∀ t, 0 ≤ f t)
    (hf_int : IntervalIntegrable f volume a b) :
    ∫ t in c..d, f t ≤ ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf_int)
    (Eventually.of_forall hf_nn)
    (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc hac hdb h)

/-- Local `H¹` oscillation bound on `Set.Icc a b` restricted to `min s t..max s t`. -/
theorem norm_sub_sq_le_abs_sub_mul_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Set.Icc a b)) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) :
    ‖u t - u s‖ ^ 2 ≤
      |t - s| * ∫ τ in min s t..max s t, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2 := by
  have hcont : ContinuousOn (fun τ ↦ ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖)
      (Set.Icc (min s t) (max s t)) :=
    (continuousOn_iteratedDerivWithin_Icc le_rfl hab hu).norm.mono (uIcc_subset_Icc hs ht)
  have hmin_le : min s t ≤ max s t := min_le_max
  have hnorm_le : ‖u t - u s‖ ≤
      ∫ τ in min s t..max s t, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ := by
    rw [sub_eq_integral_derivWithin hu hs ht]
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, max_eq_right hst]
      exact intervalIntegral.norm_integral_le_integral_norm hst
    · rw [min_eq_right hts, max_eq_left hts, intervalIntegral.integral_symm, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm hts
  have hcs := sq_intervalIntegral_mul_le hmin_le
    (((continuousOn_const (c := (1 : ℝ))).pow 2).intervalIntegrable_of_Icc hmin_le)
    ((hcont.pow 2).intervalIntegrable_of_Icc hmin_le)
    (((continuousOn_const (c := (1 : ℝ))).mul hcont).intervalIntegrable_of_Icc hmin_le)
  simp only [one_pow, one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
  rw [show max s t - min s t = |t - s| by rw [max_sub_min_eq_abs, abs_sub_comm] ] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- Global `H¹` oscillation bound on `Set.Icc a b`. -/
theorem norm_sub_sq_le_abs_sub_mul_energy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : ContDiffOn ℝ 1 u (Set.Icc a b)) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) :
    ‖u t - u s‖ ^ 2 ≤
      |t - s| * ∫ τ in a..b, ‖iteratedDerivWithin 1 u (Set.Icc a b) τ‖ ^ 2 :=
  (norm_sub_sq_le_abs_sub_mul_integral hab hu hs ht).trans
    (mul_le_mul_of_nonneg_left
      (intervalIntegral_mono_sub hab.le min_le_max (le_min hs.1 ht.1) (max_le hs.2 ht.2)
        (fun _ ↦ sq_nonneg _)
        (intervalIntegrable_norm_iteratedDerivWithin_sq le_rfl hab hu
          (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)))
      (abs_nonneg _))

private lemma intervalIntegral_abs_sub_pow_two_mul {x₀ x : ℝ} (n : ℕ) :
    ∫ t in min x₀ x..max x₀ x, |x - t| ^ (2 * n) = |x - x₀| ^ (2 * n + 1) / (2 * n + 1) := by
  have hdeg : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rcases le_total x₀ x with hle | hge
  · rw [min_eq_left hle, max_eq_right hle,
      intervalIntegral.integral_congr (fun t ht ↦ by
        dsimp only
        rw [uIcc_of_le hle] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] :
        Set.EqOn (fun t ↦ |x - t| ^ (2 * n)) (fun t ↦ (x - t) ^ (2 * n)) (Set.uIcc x₀ x))]
    have hderiv : ∀ t ∈ Set.uIcc x₀ x,
        HasDerivAt (fun s ↦ -(x - s) ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) ((x - t) ^ (2 * n)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub x
        have h2 := ((h1.pow (2 * n + 1)).neg).div_const (2 * (n : ℝ) + 1)
        refine h2.congr_deriv ?_
        push_cast; field_simp [hdeg]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    simp [sub_self]; ring
  · rw [min_eq_right hge, max_eq_left hge,
      intervalIntegral.integral_congr (fun t ht ↦ by
        dsimp only
        rw [uIcc_of_le hge] at ht
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)] :
        Set.EqOn (fun t ↦ |x - t| ^ (2 * n)) (fun t ↦ (t - x) ^ (2 * n)) (Set.uIcc x x₀))]
    have hderiv : ∀ t ∈ Set.uIcc x x₀,
        HasDerivAt (fun s ↦ (s - x) ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) ((t - x) ^ (2 * n)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - x) 1 t := by
          simpa using (hasDerivAt_id' t).sub_const x
        have h2 := (h1.pow (2 * n + 1)).div_const (2 * (n : ℝ) + 1)
        refine h2.congr_deriv ?_
        push_cast; field_simp [hdeg]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
    simp [sub_self]

private lemma iteratedDerivWithin_uIcc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {k m : ℕ} (hkm : k ≤ m) {u : ℝ → E}
    (hu : ContDiffOn ℝ m u (Set.Icc a b)) {x₀ x t : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) (hne : x₀ ≠ x) (ht : t ∈ Set.uIcc x₀ x) :
    iteratedDerivWithin k u (Set.uIcc x₀ x) t = iteratedDerivWithin k u (Set.Icc a b) t := by
  change (iteratedFDerivWithin ℝ k u (Set.uIcc x₀ x) t) (fun _ ↦ 1) =
    (iteratedFDerivWithin ℝ k u (Set.Icc a b) t) (fun _ ↦ 1)
  rw [iteratedFDerivWithin_subset (uIcc_subset_Icc hx₀ hx) (uniqueDiffOn_uIcc hne)
    (uniqueDiffOn_Icc hab) (hu.of_le (by exact_mod_cast hkm)) ht]

private lemma norm_sub_taylorWithinEval_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : ContDiffOn ℝ (n + 1 : ℕ) u (Set.Icc a b)) {c d : ℝ}
    (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) (hcd : c ≤ d)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc c d) (hx : x ∈ Set.Icc c d) :
    ‖u x - taylorWithinEval u n (Set.Icc a b) x₀ x‖ ^ 2 ≤
      ((d - c) ^ (2 * n + 1) / ((n.factorial : ℝ) ^ 2 * (2 * n + 1))) *
        ∫ t in c..d, ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ^ 2 := by
  have hcd_sub : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc hc.1 hd.2
  rcases eq_or_ne x₀ x with rfl | hne
  · rw [taylorWithinEval_self, sub_self, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hcd) _) (by positivity))
      (intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _)
  · have hsub_ab : Set.uIcc x₀ x ⊆ Set.Icc a b := (uIcc_subset_Icc hx₀ hx).trans hcd_sub
    have htaylor_eq : taylorWithinEval u n (Set.Icc a b) x₀ x =
        taylorWithinEval u n (Set.uIcc x₀ x) x₀ x := by
      rw [taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [iteratedDerivWithin_uIcc_eq hab
        (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        hu (hcd_sub hx₀) (hcd_sub hx) hne left_mem_uIcc]
    rw [htaylor_eq, taylor_integral_remainder (hu.mono hsub_ab),
      intervalIntegral.integral_congr (fun t ht ↦ by
        dsimp only
        rw [iteratedDerivWithin_uIcc_eq hab le_rfl hu (hcd_sub hx₀) (hcd_sub hx) hne ht] :
        Set.EqOn (fun t ↦ ((x - t) ^ n / n.factorial) •
            iteratedDerivWithin (n + 1) u (Set.uIcc x₀ x) t)
          (fun t ↦ ((x - t) ^ n / n.factorial) •
            iteratedDerivWithin (n + 1) u (Set.Icc a b) t) (Set.uIcc x₀ x))]
    have hmin_le : min x₀ x ≤ max x₀ x := min_le_max
    have hrewrite : ∀ t : ℝ,
        ‖((x - t) ^ n / n.factorial) • iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ =
          (n.factorial : ℝ)⁻¹ * (|x - t| ^ n * ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖) :=
      fun t ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, div_eq_inv_mul]; ring
    have hnorm_le : ‖∫ t in x₀..x,
          ((x - t) ^ n / n.factorial) • iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ≤
        (n.factorial : ℝ)⁻¹ * ∫ t in min x₀ x..max x₀ x,
          |x - t| ^ n * ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ := by
      rcases le_total x₀ x with hle | hge
      · rw [min_eq_left hle, max_eq_right hle]
        calc ‖∫ t in x₀..x, _‖
            ≤ ∫ t in x₀..x, ‖((x - t) ^ n / n.factorial) •
                iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ :=
              intervalIntegral.norm_integral_le_integral_norm hle
          _ = _ := by simp_rw [hrewrite, intervalIntegral.integral_const_mul]
      · rw [min_eq_right hge, max_eq_left hge, intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ t in x..x₀, _‖
            ≤ ∫ t in x..x₀, ‖((x - t) ^ n / n.factorial) •
                iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ :=
              intervalIntegral.norm_integral_le_integral_norm hge
          _ = _ := by simp_rw [hrewrite, intervalIntegral.integral_const_mul]
    have hcont_g : ContinuousOn (fun t ↦ ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖)
        (Set.Icc (min x₀ x) (max x₀ x)) :=
      (continuousOn_iteratedDerivWithin_Icc le_rfl hab hu).norm.mono hsub_ab
    have hcont_f : ContinuousOn (fun t ↦ |x - t| ^ n) (Set.Icc (min x₀ x) (max x₀ x)) :=
      ((continuous_const.sub continuous_id).abs.pow n).continuousOn
    have hcs := sq_intervalIntegral_mul_le hmin_le
      ((hcont_f.pow 2).intervalIntegrable_of_Icc hmin_le)
      ((hcont_g.pow 2).intervalIntegrable_of_Icc hmin_le)
      ((hcont_f.mul hcont_g).intervalIntegrable_of_Icc hmin_le)
    rw [show (fun t ↦ (|x - t| ^ n) ^ 2) = fun t ↦ |x - t| ^ (2 * n) by
        ext t; rw [← pow_mul, mul_comm n 2],
      intervalIntegral_abs_sub_pow_two_mul n] at hcs
    have hmono_int := intervalIntegral_mono_sub hcd hmin_le (le_min hx₀.1 hx.1) (max_le hx₀.2 hx.2)
      (fun _ ↦ sq_nonneg _) (intervalIntegrable_norm_iteratedDerivWithin_sq le_rfl hab hu hc hd)
    have hdist : |x - x₀| ≤ d - c := by
      rw [abs_le]; constructor <;> linarith [hx₀.1, hx₀.2, hx.1, hx.2]
    have hpow_le : |x - x₀| ^ (2 * n + 1) / (2 * n + 1) ≤ (d - c) ^ (2 * n + 1) / (2 * n + 1) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdist _) (by positivity)
    have hcs' : (∫ t in min x₀ x..max x₀ x,
          |x - t| ^ n * ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖) ^ 2 ≤
        ((d - c) ^ (2 * n + 1) / (2 * n + 1)) *
          ∫ t in c..d, ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ^ 2 :=
      hcs.trans (mul_le_mul hpow_le hmono_int
        (intervalIntegral.integral_nonneg hmin_le fun _ _ ↦ sq_nonneg _) (by positivity))
    calc ‖∫ t in x₀..x, ((x - t) ^ n / n.factorial) •
            iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ^ 2
        ≤ ((n.factorial : ℝ)⁻¹ * ∫ t in min x₀ x..max x₀ x,
            |x - t| ^ n * ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ (n.factorial : ℝ)⁻¹ ^ 2 * (((d - c) ^ (2 * n + 1) / (2 * n + 1)) *
            ∫ t in c..d, ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ^ 2) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)
      _ = ((d - c) ^ (2 * n + 1) / ((n.factorial : ℝ) ^ 2 * (2 * n + 1))) *
            ∫ t in c..d, ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ^ 2 := by
          rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private lemma nodalReconstruct_taylorWithinEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ξ : Fin (n + 1) → ℝ} (hξ : Function.Injective ξ) (u : ℝ → E) (s : Set ℝ) (x₀ : ℝ) :
    ∀ t : ℝ, Lagrange.nodalReconstruct ξ (fun i ↦ taylorWithinEval u n s x₀ (ξ i)) t =
      taylorWithinEval u n s x₀ t := fun t ↦ by
  rw [Lagrange.nodalReconstruct_apply]
  simp_rw [taylor_within_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_smul]
  let p : Polynomial ℝ :=
    Polynomial.C ((k.factorial : ℝ)⁻¹) * (Polynomial.X - Polynomial.C x₀) ^ k
  have hp_deg : p.natDegree ≤ n := by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc p.natDegree
        ≤ (Polynomial.C ((k.factorial : ℝ)⁻¹)).natDegree +
            ((Polynomial.X - Polynomial.C x₀) ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + k * (Polynomial.X - Polynomial.C x₀).natDegree := by
          gcongr
          · simp
          · exact Polynomial.natDegree_pow_le
      _ ≤ k * 1 := by simp
      _ ≤ n := by omega
  have hrec := Lagrange.nodalReconstruct_eval_poly hξ hp_deg t
  rw [Lagrange.nodalReconstruct_apply] at hrec
  simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, smul_eq_mul] at hrec
  rw [hrec]

private lemma norm_sum_smul_taylor_sub_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : ContDiffOn ℝ (n + 1 : ℕ) u (Set.Icc a b)) {c d : ℝ}
    (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) (hcd : c ≤ d)
    {ξ : Fin (n + 1) → ℝ} (hξ_mem : ∀ i, ξ i ∈ Set.Icc c d)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc c d) (w : Fin (n + 1) → ℝ) :
    ‖∑ i : Fin (n + 1), w i • (taylorWithinEval u n (Set.Icc a b) x₀ (ξ i) - u (ξ i))‖ ^ 2 ≤
      (∑ i : Fin (n + 1), |w i|) ^ 2 *
        ((d - c) ^ (2 * n + 1) / ((n.factorial : ℝ) ^ 2 * (2 * n + 1))) *
        ∫ t in c..d, ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ^ 2 := by
  let R : ℝ := ((d - c) ^ (2 * n + 1) / ((n.factorial : ℝ) ^ 2 * (2 * n + 1))) *
    ∫ t in c..d, ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ^ 2
  have hR_nn : 0 ≤ R := mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hcd) _) (by positivity))
    (intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _)
  have hle : ‖∑ i : Fin (n + 1), w i • (taylorWithinEval u n (Set.Icc a b) x₀ (ξ i) - u (ξ i))‖ ≤
      (∑ i : Fin (n + 1), |w i|) * Real.sqrt R := by
    rw [Finset.sum_mul]
    calc ‖∑ i : Fin (n + 1), w i • (taylorWithinEval u n (Set.Icc a b) x₀ (ξ i) - u (ξ i))‖
        ≤ ∑ i : Fin (n + 1),
            ‖w i • (taylorWithinEval u n (Set.Icc a b) x₀ (ξ i) - u (ξ i))‖ := norm_sum_le _ _
      _ = ∑ i : Fin (n + 1), |w i| * ‖u (ξ i) - taylorWithinEval u n (Set.Icc a b) x₀ (ξ i)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      _ ≤ ∑ i : Fin (n + 1), |w i| * Real.sqrt R := by
          gcongr with i
          exact Real.le_sqrt_of_sq_le
            (norm_sub_taylorWithinEval_sq_le hab hu hc hd hcd hx₀ (hξ_mem i))
  calc ‖∑ i : Fin (n + 1), w i • (taylorWithinEval u n (Set.Icc a b) x₀ (ξ i) - u (ξ i))‖ ^ 2
      ≤ ((∑ i : Fin (n + 1), |w i|) * Real.sqrt R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (∑ i : Fin (n + 1), |w i|) ^ 2 * R := by rw [mul_pow, Real.sq_sqrt hR_nn]
    _ = _ := by ring

/-- Taylor integral remainder estimate for Banach-valued Lagrange nodal reconstruction. -/
theorem norm_sub_nodalReconstruct_taylor_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {n : ℕ} {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : ContDiffOn ℝ (n + 1 : ℕ) u (Set.Icc a b)) {c d : ℝ}
    (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) (hcd : c ≤ d)
    {ξ : Fin (n + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ i, ξ i ∈ Set.Icc c d)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc c d) :
    ‖u x₀ - Lagrange.nodalReconstruct ξ (fun i ↦ u (ξ i)) x₀‖ ^ 2 ≤
      Lagrange.lebesgueSum ξ x₀ ^ 2 *
        ((d - c) ^ (2 * n + 1) / ((n.factorial : ℝ) ^ 2 * (2 * n + 1))) *
        ∫ t in c..d, ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ^ 2 := by
  have hrec := nodalReconstruct_taylorWithinEval hξ u (Set.Icc a b) x₀ x₀
  rw [taylorWithinEval_self] at hrec
  have hdiff : u x₀ - Lagrange.nodalReconstruct ξ (fun i ↦ u (ξ i)) x₀ =
      ∑ i : Fin (n + 1), (Lagrange.basis Finset.univ ξ i).eval x₀ •
        (taylorWithinEval u n (Set.Icc a b) x₀ (ξ i) - u (ξ i)) := by
    rw [← hrec, Lagrange.nodalReconstruct_apply, Lagrange.nodalReconstruct_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  rw [hdiff, Lagrange.lebesgueSum_apply]
  exact norm_sum_smul_taylor_sub_sq_le hab hu hc hd hcd hξ_mem hx₀ _

/-- Taylor integral remainder estimate for the first derivative of Lagrange nodal reconstruction. -/
theorem norm_derivWithin_sub_deriv_nodalReconstruct_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {u : ℝ → E} (hu : ContDiffOn ℝ (n + 1 : ℕ) u (Set.Icc a b)) {c d : ℝ}
    (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) (hcd : c ≤ d)
    {ξ : Fin (n + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ i, ξ i ∈ Set.Icc c d)
    {τ : ℝ} (hτ : τ ∈ Set.Icc c d) :
    ‖iteratedDerivWithin 1 u (Set.Icc a b) τ -
        deriv (Lagrange.nodalReconstruct ξ (fun i ↦ u (ξ i))) τ‖ ^ 2 ≤
      (∑ i : Fin (n + 1), |(Lagrange.basis Finset.univ ξ i).derivative.eval τ|) ^ 2 *
        ((d - c) ^ (2 * n + 1) / ((n.factorial : ℝ) ^ 2 * (2 * n + 1))) *
        ∫ t in c..d, ‖iteratedDerivWithin (n + 1) u (Set.Icc a b) t‖ ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hrec : Lagrange.nodalReconstruct ξ (fun i ↦ taylorWithinEval u (1 + k)
      (Set.Icc a b) τ (ξ i)) = taylorWithinEval u (1 + k) (Set.Icc a b) τ :=
    funext (nodalReconstruct_taylorWithinEval hξ u (Set.Icc a b) τ)
  have hderiv_rhs : deriv (taylorWithinEval u (1 + k) (Set.Icc a b) τ) τ =
      iteratedDerivWithin 1 u (Set.Icc a b) τ := by
    rw [show 1 + k = k + 1 from Nat.add_comm 1 k]
    have ht := (hasDerivAt_taylorWithinEval_succ u k (x₀ := τ) (x := τ) (s := Set.Icc a b)).deriv
    rw [taylorWithinEval_self] at ht
    rwa [iteratedDerivWithin_one]
  have hrec' := congrArg (fun f ↦ deriv f τ) hrec
  have hdiff : iteratedDerivWithin 1 u (Set.Icc a b) τ -
      deriv (Lagrange.nodalReconstruct ξ (fun i ↦ u (ξ i))) τ =
      ∑ i : Fin (1 + k + 1), (Lagrange.basis Finset.univ ξ i).derivative.eval τ •
        (taylorWithinEval u (1 + k) (Set.Icc a b) τ (ξ i) - u (ξ i)) := by
    rw [← hderiv_rhs, ← hrec', (Lagrange.hasDerivAt_nodalReconstruct ξ _ τ).deriv,
      (Lagrange.hasDerivAt_nodalReconstruct ξ _ τ).deriv, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  rw [hdiff]
  exact norm_sum_smul_taylor_sub_sq_le hab hu hc hd hcd hξ_mem hτ _

/-- Elementary sum-of-squares bound `∑ f_i^2 ≤ (∑ f_i)^2` for nonnegative terms. -/
theorem sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  calc ∑ i ∈ s, f i ^ 2
      = ∑ i ∈ s, f i * f i := Finset.sum_congr rfl fun i _ ↦ sq (f i)
    _ ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)
    _ = (∑ i ∈ s, f i) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- Norm-square splitting inequality `‖x‖^2 ≤ 2‖y‖^2 + 2‖x - y‖^2`. -/
theorem norm_sq_le_two_mul_add {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
  have h1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
  have h2 : ‖x‖ ^ 2 ≤ (‖y‖ + ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖y‖ - ‖x - y‖)]

/-- Scaling identities for the balancing length scale `δ = (A / D^2)^{1/(2m)}`. -/
theorem rpow_scale_identities {m : ℕ} (hm : 1 ≤ m) {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    let δ : ℝ := (A / D ^ 2) ^ (1 / (2 * (m : ℝ)))
    0 < δ ∧ δ ^ (2 * m) = A / D ^ 2 ∧
      A / δ = A ^ (1 - 1 / (2 * (m : ℝ))) * D ^ (1 / (m : ℝ)) ∧
      A / δ ^ 2 = A ^ (1 - 1 / (m : ℝ)) * D ^ (2 / (m : ℝ)) := by
  intro δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  have hAD : 0 < A / D ^ 2 := div_pos hA (sq_pos_of_pos hD)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hAD _
  have hδ_pow : δ ^ (2 * m) = A / D ^ 2 := by
    calc δ ^ (2 * m) = δ ^ ((2 * m : ℕ) : ℝ) := (Real.rpow_natCast δ (2 * m)).symm
      _ = ((A / D ^ 2) ^ (1 / (2 * (m : ℝ)))) ^ (2 * (m : ℝ)) := by push_cast; rfl
      _ = (A / D ^ 2) ^ (1 / (2 * (m : ℝ)) * (2 * (m : ℝ))) := (Real.rpow_mul hAD.le _ _).symm
      _ = A / D ^ 2 := by rw [one_div_mul_cancel h2m_ne, Real.rpow_one]
  have hδ_split : δ = A ^ (1 / (2 * (m : ℝ))) / D ^ (1 / (m : ℝ)) := by
    rw [show δ = (A / D ^ 2) ^ (1 / (2 * (m : ℝ))) from rfl,
      Real.div_rpow hA.le (sq_nonneg D)]
    congr 1
    rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hD.le]
    congr 1; push_cast; ring
  have h1 : A / δ = A ^ (1 - 1 / (2 * (m : ℝ))) * D ^ (1 / (m : ℝ)) := by
    have hsub := Real.rpow_sub hA 1 (1 / (2 * (m : ℝ)))
    rw [Real.rpow_one] at hsub
    rw [hsub, hδ_split]
    field_simp [(Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hD _).ne']
  have h2 : A / δ ^ 2 = A ^ (1 - 1 / (m : ℝ)) * D ^ (2 / (m : ℝ)) := by
    have hδ_sq : δ ^ 2 = A ^ (1 / (m : ℝ)) / D ^ (2 / (m : ℝ)) := by
      rw [hδ_split, div_pow, ← Real.rpow_natCast (A ^ _), ← Real.rpow_natCast (D ^ _),
        ← Real.rpow_mul hA.le, ← Real.rpow_mul hD.le]
      push_cast
      rw [show (1 / (2 * (m : ℝ))) * 2 = 1 / (m : ℝ) by ring,
        show (1 / (m : ℝ)) * 2 = 2 / (m : ℝ) by ring]
    have hsub := Real.rpow_sub hA 1 (1 / (m : ℝ))
    rw [Real.rpow_one] at hsub
    rw [hsub, hδ_sq]
    field_simp [(Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hD _).ne']
  exact ⟨hδ_pos, hδ_pow, h1, h2⟩

/-- Telescoping interval-integral sum over `k` consecutive grid subintervals starting at `j₀`
with stride `B`. -/
theorem intervalIntegral_sum_uniformGridNode {a b : ℝ} (hab : a ≤ b) {M : ℕ}
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {B j₀ k : ℕ} (hjk : j₀ + k * B ≤ M) :
    ∑ r : Fin k,
        ∫ τ in uniformGridNode a b M ⟨j₀ + (r : ℕ) * B, by have := r.isLt; nlinarith⟩..
          uniformGridNode a b M ⟨j₀ + ((r : ℕ) + 1) * B, by have := r.isLt; nlinarith⟩, f τ =
      ∫ τ in uniformGridNode a b M ⟨j₀, by nlinarith⟩..
        uniformGridNode a b M ⟨j₀ + k * B, by nlinarith⟩, f τ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hjk' : j₀ + k * B ≤ M := by nlinarith
      rw [ih hjk']
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hf.mono (uIcc_subset_Icc (uniformGridNode_mem_Icc hab M _)
          (uniformGridNode_mem_Icc hab M _))).intervalIntegrable)
        ((hf.mono (uIcc_subset_Icc (uniformGridNode_mem_Icc hab M _)
          (uniformGridNode_mem_Icc hab M _))).intervalIntegrable)

end Helpers

end Sobolev

end
