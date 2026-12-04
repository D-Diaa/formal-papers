module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicDuality

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Analysis.Matrix.NormInterop.EuclideanWithLpNormBridge
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace
import TauCeti.Analysis.PDE.Parabolic.Holder.Operator

/-!
# Nonnegativity, Backward Bernstein Gradient Bound, and Volterra Kernel Estimates

This module establishes the `ε`-independent and `L_y`-independent building blocks for two-curve
`L¹₁` stability of regularized parabolic flows: pointwise nonnegativity preservation for forward
solutions, explicit Bernstein and `L¹₁`-stability constants, the backward Bernstein gradient bound,
and elementary 1D singular Volterra kernel estimates.

## Main declarations

* `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.nonneg_u`: pointwise
  nonnegativity preservation `g ≥ 0 → u ≥ 0` on `[t₀, t₁] × ℝ^d`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.bernsteinGamma`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.bernsteinConst`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.l1GradExponent`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.l1GradConst`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.l1StabilityConst`: explicit `ε`-independent and
  `L_y`-independent constants with unfolding, nonnegativity, and horizon-monotonicity lemmas.
* `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.abs_partialDeriv_psi_le`:
  `ε`-independent and `L_y`-independent backward Bernstein gradient bound
  `|∂_k ψ(s, x)| ≤ (C_B / √(t₁ - s)) M_F ⟨x⟩`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.intervalIntegrable_inv_sqrt_sub_left`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.intervalIntegrable_inv_sqrt_sub_right`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.integral_inv_sqrt_sub_left`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.integral_inv_sqrt_sub_right`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.intervalIntegrable_exp_div_sqrt_mul_sqrt`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.integral_exp_div_sqrt_mul_sqrt_le`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.intervalIntegrable_inv_sqrt_mul_sqrt`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.integral_inv_sqrt_mul_sqrt_le`: 1D singular
  Volterra kernel integrability and Beta-type bounds.
-/

open scoped Topology NNReal
open MeasureTheory Filter Set TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
  TauCeti.ParabolicC2HolderSpace
open PaperLib.Analysis.SpecialFunctions PaperLib.PDE

namespace PaperLib.Analysis.ParabolicCauchyRegularity

public section

/-! ### 0. Pointwise nonnegativity preservation -/

section Nonnegativity

/-- Pointwise nonnegativity preservation for classical decaying forward solutions: if `g ≥ 0`
everywhere, then `sol.u t x ≥ 0` on `[t₀, t₁] × ℝ^d`. -/
theorem DecayingForwardSolution.nonneg_u {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (sol : DecayingForwardSolution A y hε ht g)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sol.u t x :=
  sol.u_nonneg hB hyK hg_nn htmem x

end Nonnegativity

/-! ### 1. Explicit `ε`-independent Bernstein and `L¹₁`-stability constants -/

section ConstantsAndCoeffBounds

/-- Explicit Gronwall exponent for the backward Bernstein gradient bound. -/
noncomputable def bernsteinGamma (d : ℕ) (lam Lam C_A T : ℝ) : ℝ :=
  let C₀ : ℝ := (d : ℝ) ^ 2 * (3 * Lam + C_A)
  let B₂ : ℝ := (d : ℝ) * (3 * C_A + 4 * Lam)
  let C₁ : ℝ := (d : ℝ) ^ 2 * (6 * C_A + 18 * Lam)
  (2 * C₀ + (d : ℝ) ^ 2 * ((d : ℝ) + 1) * C_A ^ 2 / lam + 2 * (d : ℝ) * B₂ + C₁) +
    (2 * C₀ + 2 * lam * T * (d : ℝ) * C₁)

/-- Explicit `ε`-independent and `L_y`-independent backward Bernstein gradient constant. -/
noncomputable def bernsteinConst (d : ℕ) (lam Lam C_A T : ℝ) : ℝ :=
  (Real.sqrt T + 1 / Real.sqrt (2 * lam)) *
    Real.exp (bernsteinGamma d lam Lam C_A T * T / 2)

/-- Explicit Volterra exponent for the forward `L¹₁`-gradient estimate. -/
noncomputable def l1GradExponent (d : ℕ) (lam Lam C_A T : ℝ) : ℝ :=
  (16 * (d : ℝ) ^ 2 * C_A * bernsteinConst d lam Lam C_A T + 1) ^ 2

/-- Explicit `ε`-independent and `L_y`-independent forward `L¹₁`-gradient constant. -/
noncomputable def l1GradConst (d : ℕ) (lam Lam C_A T : ℝ) : ℝ :=
  2 * (d : ℝ) * bernsteinConst d lam Lam C_A T *
    Real.exp (l1GradExponent d lam Lam C_A T * T)

/-- Explicit `ε`-independent and `L_y`-independent two-curve `L¹₁` stability constant. -/
noncomputable def l1StabilityConst (d : ℕ) (lam Lam C_A T : ℝ) : ℝ :=
  4 * (d : ℝ) * bernsteinConst d lam Lam C_A T * l1GradConst d lam Lam C_A T

/-- Unfolding identity for `l1GradExponent`. -/
theorem l1GradExponent_apply (d : ℕ) (lam Lam C_A T : ℝ) : l1GradExponent d lam Lam C_A T =
    (16 * (d : ℝ) ^ 2 * C_A * bernsteinConst d lam Lam C_A T + 1) ^ 2 := by rfl

/-- Unfolding identity for `l1GradConst`. -/
theorem l1GradConst_apply (d : ℕ) (lam Lam C_A T : ℝ) : l1GradConst d lam Lam C_A T =
    2 * (d : ℝ) * bernsteinConst d lam Lam C_A T *
      Real.exp (l1GradExponent d lam Lam C_A T * T) := by rfl

/-- Unfolding identity for `l1StabilityConst`. -/
theorem l1StabilityConst_apply (d : ℕ) (lam Lam C_A T : ℝ) : l1StabilityConst d lam Lam C_A T =
    4 * (d : ℝ) * bernsteinConst d lam Lam C_A T * l1GradConst d lam Lam C_A T := by rfl

/-- Nonnegativity of `bernsteinGamma` for `lam > 0` and `Lam, C_A, T ≥ 0`. -/
@[simp]
theorem bernsteinGamma_nonneg (d : ℕ) {lam Lam C_A T : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hT : 0 ≤ T) :
    0 ≤ bernsteinGamma d lam Lam C_A T := by dsimp only [bernsteinGamma]; positivity

/-- Unconditional nonnegativity of `bernsteinConst`. -/
@[simp]
theorem bernsteinConst_nonneg (d : ℕ) (lam Lam C_A T : ℝ) :
    0 ≤ bernsteinConst d lam Lam C_A T := by dsimp only [bernsteinConst]; positivity

/-- Monotonicity of `bernsteinGamma` in the horizon `T` for `lam > 0` and `Lam, C_A ≥ 0`. -/
theorem bernsteinGamma_mono {d : ℕ} {lam Lam C_A T₁ T₂ : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hT : T₁ ≤ T₂) :
    bernsteinGamma d lam Lam C_A T₁ ≤ bernsteinGamma d lam Lam C_A T₂ := by
  dsimp only [bernsteinGamma]
  have hC1 : 0 ≤ (d : ℝ) ^ 2 * (6 * C_A + 18 * Lam) := by positivity
  have hcoef : 0 ≤ 2 * lam * (d : ℝ) * ((d : ℝ) ^ 2 * (6 * C_A + 18 * Lam)) := by positivity
  nlinarith

/-- Monotonicity of `bernsteinConst` in `T ≥ 0` for `lam > 0` and `Lam, C_A ≥ 0`. -/
theorem bernsteinConst_mono {d : ℕ} {lam Lam C_A T₁ T₂ : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) :
    bernsteinConst d lam Lam C_A T₁ ≤ bernsteinConst d lam Lam C_A T₂ := by
  dsimp only [bernsteinConst]
  have h1 := add_le_add (Real.sqrt_le_sqrt hT) (le_refl (1 / Real.sqrt (2 * lam)))
  have h2 : bernsteinGamma d lam Lam C_A T₁ * T₁ / 2 ≤
      bernsteinGamma d lam Lam C_A T₂ * T₂ / 2 := by
    have hg := bernsteinGamma_mono (d := d) hlam hLam hCA hT
    have hmul := mul_le_mul hg hT hT₁ ((bernsteinGamma_nonneg d hlam hLam hCA hT₁).trans hg)
    linarith
  exact mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)

/-- Unconditional nonnegativity of `l1GradConst`. -/
@[simp]
theorem l1GradConst_nonneg (d : ℕ) (lam Lam C_A T : ℝ) :
    0 ≤ l1GradConst d lam Lam C_A T := by
  have hB := bernsteinConst_nonneg d lam Lam C_A T; rw [l1GradConst_apply]; positivity

/-- Unconditional nonnegativity of `l1StabilityConst`. -/
@[simp]
theorem l1StabilityConst_nonneg (d : ℕ) (lam Lam C_A T : ℝ) :
    0 ≤ l1StabilityConst d lam Lam C_A T := by
  have hB := bernsteinConst_nonneg d lam Lam C_A T
  have hG := l1GradConst_nonneg d lam Lam C_A T; rw [l1StabilityConst_apply]; positivity

private lemma bracket_coeffs_pointwise_bounds {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (bsol : BracketBackwardSolution A y hε ht F)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    (∀ i j, |bsol.coeffs.a i j p| ≤ Lam) ∧
    (∀ k i j, |bsol.coeffs.da k i j p| ≤ C_A) ∧
    (∀ i, |euclideanWeightedFirstOrderCoeff bsol.coeffs.a bsol.coeffs.b
        (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1) i p| ≤
      (d : ℝ) * (C_A + 2 * Lam)) ∧
    (|euclideanWeightedZerothOrderCoeff bsol.coeffs.a bsol.coeffs.b 0
        (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
        (d2LogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1) p| ≤
      (d : ℝ) ^ 2 * (3 * Lam + C_A)) ∧
    (∀ k i, |weightedFirstOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1
        bsol.coeffs.a bsol.coeffs.da bsol.coeffs.db k i p| ≤
      (d : ℝ) * (3 * C_A + 4 * Lam)) ∧
    (∀ k, |weightedZerothOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1
        bsol.coeffs.a bsol.coeffs.b bsol.coeffs.da bsol.coeffs.db k p| ≤
      (d : ℝ) ^ 2 * (6 * C_A + 18 * Lam)) := by
  let x := p.1.space
  let t := slabTime p
  have hp_eq : p = slabMk x t := (slabMk_space_slabTime p).symm
  have hyt : y t ∈ K := hyK t t.2
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
  have ha_bd : ∀ i j, |bsol.coeffs.a i j p| ≤ Lam := fun i j ↦ by
    rw [hp_eq, bsol.coeffs.a_eq]
    exact hB.mollifyDiffusionEntry_abs_le (mollifierBump d hε) hyt i j x
  have hda_bd : ∀ k i j, |bsol.coeffs.da k i j p| ≤ C_A := fun k i j ↦ by
    rw [hp_eq, bsol.coeffs.da_eq]
    simpa using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) hyt i j x
      (EuclideanSpace.single k 1)
  have hb_bd : ∀ j, |bsol.coeffs.b j p| ≤ (d : ℝ) * C_A := fun j ↦ by
    rw [hp_eq, bsol.coeffs.b_eq]
    calc |∑ i : Fin d,
            fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x
              (EuclideanSpace.single i 1)|
        ≤ ∑ i : Fin d,
            |fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x
              (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, C_A := Finset.sum_le_sum fun i _ ↦ by
            simpa using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) hyt i j x
              (EuclideanSpace.single i 1)
      _ = (d : ℝ) * C_A := by simp [Finset.sum_const]
  have hdb_bd : ∀ k j, |bsol.coeffs.db k j p| ≤ (d : ℝ) * C_A := fun k j ↦ by
    rw [hp_eq, bsol.coeffs.db_eq]
    calc |∑ i : Fin d, fderiv ℝ (fun w ↦
            fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) w
              (EuclideanSpace.single i 1)) x (EuclideanSpace.single k 1)|
        ≤ ∑ i : Fin d, |fderiv ℝ (fun w ↦
            fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) w
              (EuclideanSpace.single i 1)) x (EuclideanSpace.single k 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, C_A := Finset.sum_le_sum fun i _ ↦ by
            simpa using hB.mollifyDiffusionEntry_abs_fderiv_fderiv_le (mollifierBump d hε)
              hyt i j x (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      _ = (d : ℝ) * C_A := by simp [Finset.sum_const]
  have hd1 : ∀ i, |dLogJapaneseBracket 1 i x| ≤ 1 := fun i ↦ by
    simpa using PaperLib.Analysis.SpecialFunctions.abs_dLogJapaneseBracket_le 1 i x
  have hd2 : ∀ i j, |d2LogJapaneseBracket 1 i j x| ≤ 2 := fun i j ↦ by
    simpa using PaperLib.Analysis.SpecialFunctions.abs_d2LogJapaneseBracket_le 1 i j x
  have hd3 : ∀ k i j, |d3LogJapaneseBracket 1 k i j x| ≤ 14 := fun k i j ↦ by
    simpa using abs_d3LogJapaneseBracket_le 1 k i j x
  have hbw_bd : ∀ i, |euclideanWeightedFirstOrderCoeff bsol.coeffs.a bsol.coeffs.b
      (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1) i p| ≤
      (d : ℝ) * (C_A + 2 * Lam) := fun i ↦ by
    rw [euclideanWeightedFirstOrderCoeff_apply]
    simp only [dLogJapaneseBracketHolder_apply]
    have hs : |∑ j : Fin d, (bsol.coeffs.a i j p + bsol.coeffs.a j i p) *
        dLogJapaneseBracket 1 j x| ≤ (d : ℝ) * (2 * Lam) := by
      calc _ ≤ ∑ j : Fin d, |(bsol.coeffs.a i j p + bsol.coeffs.a j i p) *
                dLogJapaneseBracket 1 j x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, 2 * Lam := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              have h1 : |bsol.coeffs.a i j p + bsol.coeffs.a j i p| ≤ 2 * Lam :=
                (abs_add_le _ _).trans (by linarith [ha_bd i j, ha_bd j i])
              simpa using mul_le_mul h1 (hd1 j) (abs_nonneg _) (by positivity)
        _ = (d : ℝ) * (2 * Lam) := by simp [Finset.sum_const]
    exact (abs_add_le _ _).trans (by linarith [hb_bd i, hs])
  have hcw_bd : |euclideanWeightedZerothOrderCoeff bsol.coeffs.a bsol.coeffs.b 0
      (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
      (d2LogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1) p| ≤
      (d : ℝ) ^ 2 * (3 * Lam + C_A) := by
    rw [euclideanWeightedZerothOrderCoeff_apply, HolderSpace.zero_apply, zero_add]
    simp only [dLogJapaneseBracketHolder_apply, d2LogJapaneseBracketHolder_apply]
    have hs1 : |∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j p *
        (d2LogJapaneseBracket 1 i j x +
          dLogJapaneseBracket 1 i x * dLogJapaneseBracket 1 j x)| ≤ (d : ℝ) ^ 2 * (3 * Lam) := by
      calc _ ≤ ∑ i : Fin d, ∑ j : Fin d, |bsol.coeffs.a i j p *
                (d2LogJapaneseBracket 1 i j x +
                  dLogJapaneseBracket 1 i x * dLogJapaneseBracket 1 j x)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, 3 * Lam :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]
                have hprod : |dLogJapaneseBracket 1 i x * dLogJapaneseBracket 1 j x| ≤ 1 := by
                  rw [abs_mul]; simpa using mul_le_mul (hd1 i) (hd1 j) (abs_nonneg _) zero_le_one
                have hsum : |d2LogJapaneseBracket 1 i j x +
                    dLogJapaneseBracket 1 i x * dLogJapaneseBracket 1 j x| ≤ 3 :=
                  (abs_add_le _ _).trans (by linarith [hd2 i j])
                have hm := mul_le_mul (ha_bd i j) hsum (abs_nonneg _) hLam0
                linarith
        _ = (d : ℝ) ^ 2 * (3 * Lam) := by simp [Finset.sum_const]; ring
    have hs2 : |∑ i : Fin d, bsol.coeffs.b i p * dLogJapaneseBracket 1 i x| ≤
        (d : ℝ) ^ 2 * C_A := by
      calc _ ≤ ∑ i : Fin d, |bsol.coeffs.b i p * dLogJapaneseBracket 1 i x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (d : ℝ) * C_A := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              simpa using mul_le_mul (hb_bd i) (hd1 i) (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg d) hB.C_A_nonneg)
        _ = (d : ℝ) ^ 2 * C_A := by simp [Finset.sum_const]; ring
    exact (abs_add_le _ _).trans (by linarith)
  have hdbw_bd : ∀ k i, |weightedFirstOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1
      bsol.coeffs.a bsol.coeffs.da bsol.coeffs.db k i p| ≤
      (d : ℝ) * (3 * C_A + 4 * Lam) := fun k i ↦ by
    rw [weightedFirstOrderDeriv_apply]
    have hs : |∑ j : Fin d, ((bsol.coeffs.da k i j p + bsol.coeffs.da k j i p) *
          dLogJapaneseBracket 1 j x +
        (bsol.coeffs.a i j p + bsol.coeffs.a j i p) *
          d2LogJapaneseBracket 1 k j x)| ≤ (d : ℝ) * (2 * C_A + 4 * Lam) := by
      calc _ ≤ ∑ j : Fin d, |(bsol.coeffs.da k i j p + bsol.coeffs.da k j i p) *
                dLogJapaneseBracket 1 j x +
              (bsol.coeffs.a i j p + bsol.coeffs.a j i p) *
                d2LogJapaneseBracket 1 k j x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (2 * C_A + 4 * Lam) := Finset.sum_le_sum fun j _ ↦ by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul]
              have ha1 : |bsol.coeffs.da k i j p + bsol.coeffs.da k j i p| ≤ 2 * C_A :=
                (abs_add_le _ _).trans (by linarith [hda_bd k i j, hda_bd k j i])
              have ha2 : |bsol.coeffs.a i j p + bsol.coeffs.a j i p| ≤ 2 * Lam :=
                (abs_add_le _ _).trans (by linarith [ha_bd i j, ha_bd j i])
              have h1 := mul_le_mul ha1 (hd1 j) (abs_nonneg _) (by linarith [hB.C_A_nonneg])
              have h2 := mul_le_mul ha2 (hd2 k j) (abs_nonneg _) (by positivity)
              linarith
        _ = (d : ℝ) * (2 * C_A + 4 * Lam) := by simp [Finset.sum_const]; ring
    exact (abs_add_le _ _).trans (by linarith [hdb_bd k i, hs])
  have hdcw_bd : ∀ k, |weightedZerothOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1
      bsol.coeffs.a bsol.coeffs.b bsol.coeffs.da bsol.coeffs.db k p| ≤
      (d : ℝ) ^ 2 * (6 * C_A + 18 * Lam) := fun k ↦ by
    rw [weightedZerothOrderDeriv_apply]
    have hs1 : |∑ i : Fin d, ∑ j : Fin d,
        (bsol.coeffs.da k i j p * (d2LogJapaneseBracket 1 i j x +
            dLogJapaneseBracket 1 i x * dLogJapaneseBracket 1 j x) +
          bsol.coeffs.a i j p * (d3LogJapaneseBracket 1 k i j x +
            d2LogJapaneseBracket 1 k i x * dLogJapaneseBracket 1 j x +
            dLogJapaneseBracket 1 i x * d2LogJapaneseBracket 1 k j x))| ≤
        (d : ℝ) ^ 2 * (3 * C_A + 18 * Lam) := by
      calc _ ≤ ∑ i : Fin d, ∑ j : Fin d,
              |bsol.coeffs.da k i j p * (d2LogJapaneseBracket 1 i j x +
                  dLogJapaneseBracket 1 i x * dLogJapaneseBracket 1 j x) +
                bsol.coeffs.a i j p * (d3LogJapaneseBracket 1 k i j x +
                  d2LogJapaneseBracket 1 k i x * dLogJapaneseBracket 1 j x +
                  dLogJapaneseBracket 1 i x * d2LogJapaneseBracket 1 k j x)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (3 * C_A + 18 * Lam) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul]
              have hp1 : |dLogJapaneseBracket 1 i x * dLogJapaneseBracket 1 j x| ≤ 1 := by
                rw [abs_mul]; simpa using mul_le_mul (hd1 i) (hd1 j) (abs_nonneg _) zero_le_one
              have ht1 : |d2LogJapaneseBracket 1 i j x +
                  dLogJapaneseBracket 1 i x * dLogJapaneseBracket 1 j x| ≤ 3 :=
                (abs_add_le _ _).trans (by linarith [hd2 i j])
              have hp2 : |d2LogJapaneseBracket 1 k i x * dLogJapaneseBracket 1 j x| ≤ 2 := by
                rw [abs_mul]
                simpa using mul_le_mul (hd2 k i) (hd1 j) (abs_nonneg _) (by positivity)
              have hp3 : |dLogJapaneseBracket 1 i x * d2LogJapaneseBracket 1 k j x| ≤ 2 := by
                rw [abs_mul]; simpa using mul_le_mul (hd1 i) (hd2 k j) (abs_nonneg _) zero_le_one
              have ht2a : |d3LogJapaneseBracket 1 k i j x +
                  d2LogJapaneseBracket 1 k i x * dLogJapaneseBracket 1 j x| ≤ 16 :=
                (abs_add_le _ _).trans (by linarith [hd3 k i j, hp2])
              have ht2 : |d3LogJapaneseBracket 1 k i j x +
                  d2LogJapaneseBracket 1 k i x * dLogJapaneseBracket 1 j x +
                  dLogJapaneseBracket 1 i x * d2LogJapaneseBracket 1 k j x| ≤ 18 :=
                (abs_add_le _ _).trans (by linarith [ht2a, hp3])
              have hm1 := mul_le_mul (hda_bd k i j) ht1 (abs_nonneg _) hB.C_A_nonneg
              have hm2 := mul_le_mul (ha_bd i j) ht2 (abs_nonneg _) hLam0
              linarith
        _ = (d : ℝ) ^ 2 * (3 * C_A + 18 * Lam) := by simp [Finset.sum_const]; ring
    have hs2 : |∑ i : Fin d, (bsol.coeffs.db k i p * dLogJapaneseBracket 1 i x +
          bsol.coeffs.b i p * d2LogJapaneseBracket 1 k i x)| ≤
        (d : ℝ) ^ 2 * (3 * C_A) := by
      calc _ ≤ ∑ i : Fin d, |bsol.coeffs.db k i p * dLogJapaneseBracket 1 i x +
                bsol.coeffs.b i p * d2LogJapaneseBracket 1 k i x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, 3 * ((d : ℝ) * C_A) := Finset.sum_le_sum fun i _ ↦ by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul (hdb_bd k i) (hd1 i) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg d) hB.C_A_nonneg)
            have h2 := mul_le_mul (hb_bd i) (hd2 k i) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg d) hB.C_A_nonneg)
            linarith
        _ = (d : ℝ) ^ 2 * (3 * C_A) := by simp [Finset.sum_const]; ring
    exact (abs_add_le _ _).trans (by linarith)
  exact ⟨ha_bd, hda_bd, hbw_bd, hcw_bd, hdbw_bd, hdcw_bd⟩

end ConstantsAndCoeffBounds

/-! ### 2. Backward Bernstein gradient bound -/

section BackwardBernstein

private lemma fderiv_sq_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ (f z) ^ 2) x = (2 * f x) • fderiv ℝ f x := by
  have hd : HasFDerivAt (fun z ↦ (f z) ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
    have h := ((hf.differentiable (by simp) x).hasFDerivAt).pow 2
    simpa [pow_one, mul_comm, smul_smul] using h
  exact hd.fderiv

private lemma fderiv_fderiv_sq_apply {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ (f z) ^ 2)) x v₁ v₂ =
      2 * f x * fderiv ℝ (fderiv ℝ f) x v₁ v₂ +
        2 * fderiv ℝ f x v₁ * fderiv ℝ f x v₂ := by
  have hfun : fderiv ℝ (fun z ↦ (f z) ^ 2) = fun z ↦ (2 * f z) • fderiv ℝ f z :=
    funext fun z ↦ fderiv_sq_eq hf z
  rw [hfun]
  have h1 : HasFDerivAt (fun z ↦ 2 * f z) ((2 : ℝ) • fderiv ℝ f x) x :=
    ((hf.differentiable (by simp) x).hasFDerivAt).const_mul 2
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hsmul : HasFDerivAt (fun z ↦ (2 * f z) • fderiv ℝ f z)
      ((2 * f x) • fderiv ℝ (fderiv ℝ f) x +
        ((2 : ℝ) • fderiv ℝ f x).smulRight (fderiv ℝ f x)) x := h1.smul h2
  rw [hsmul.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private lemma hasDerivAt_parabolic_timeRev {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁} {α : ℝ≥0}
    (f : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (x : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : τ ∈ Ioo 0 (t₁ - t₀)) :
    HasDerivAt (fun r ↦ f (slabMk x (projIcc t₀ t₁ ht.le (t₁ - r))))
      (-timeDerivL f (slabMk x (projIcc t₀ t₁ ht.le (t₁ - τ)))) τ := by
  have hs_oo : t₁ - τ ∈ Ioo t₀ t₁ := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hs_icc : t₁ - τ ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hs_oo
  have hf1 : HasDerivAt (fun t ↦ f (slabMk x (projIcc t₀ t₁ ht.le t)))
      (timeDerivL f (slabMk x (projIcc t₀ t₁ ht.le (t₁ - τ)))) (t₁ - τ) := by
    have h0 := (f.hasTimeDerivWithinAt x ⟨t₁ - τ, hs_icc⟩).hasDerivAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
    rw [timeExtension_def] at h0
    rwa [projIcc_of_mem ht.le hs_icc]
  have hsub : HasDerivAt (fun r : ℝ ↦ t₁ - r) (-1) τ := (hasDerivAt_id' τ).const_sub t₁
  have hcomp := hf1.comp τ hsub
  simpa [Function.comp_def] using hcomp

private lemma spatialFDerivL_dv_eq_spatialSecondFDerivL {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F)
    (s : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    spatialFDerivL (bsol.dv j) (slabMk x s) (EuclideanSpace.single i 1) =
      spatialSecondFDerivL bsol.v (slabMk x s)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hfun : (fun z ↦ bsol.dv j (slabMk z s)) =
      fun z ↦ spatialFDerivL bsol.v (slabMk z s) (EuclideanSpace.single j 1) :=
    funext fun z ↦ bsol.dv_eq j (slabMk z s)
  have h1 : HasFDerivAt (fun z ↦ bsol.dv j (slabMk z s))
      (spatialFDerivL (bsol.dv j) (slabMk x s)) x := (bsol.dv j).hasSpatialFDerivAt s x
  have h2 : HasFDerivAt (fun z ↦ spatialFDerivL bsol.v (slabMk z s) (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (spatialSecondFDerivL bsol.v (slabMk x s))) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
        (bsol.v.hasSpatialSecondFDerivAt s x)
  rw [hfun] at h1
  have hu := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    (h1.unique h2)
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hu

private lemma fderiv_bernstein_comb {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {dw : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 2 w) (hdw : ∀ j, ContDiff ℝ 2 (dw j)) (τ μ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (∀ v, fderiv ℝ (fun q ↦ τ * (∑ j : Fin d, (dw j q) ^ 2) + μ * (w q) ^ 2) z v =
      τ * (∑ j : Fin d, 2 * dw j z * fderiv ℝ (dw j) z v) +
      μ * (2 * w z * fderiv ℝ w z v)) ∧
    (∀ v₁ v₂,
      fderiv ℝ (fderiv ℝ (fun q ↦ τ * (∑ j : Fin d, (dw j q) ^ 2) + μ * (w q) ^ 2)) z v₁ v₂ =
      τ * (∑ j : Fin d, (2 * dw j z * fderiv ℝ (fderiv ℝ (dw j)) z v₁ v₂ +
        2 * fderiv ℝ (dw j) z v₁ * fderiv ℝ (dw j) z v₂)) +
      μ * (2 * w z * fderiv ℝ (fderiv ℝ w) z v₁ v₂ +
        2 * fderiv ℝ w z v₁ * fderiv ℝ w z v₂)) := by
  have h1_at : ∀ q, fderiv ℝ (fun r ↦ τ * (∑ j : Fin d, (dw j r) ^ 2) + μ * (w r) ^ 2) q =
      τ • (∑ j : Fin d, fderiv ℝ (fun r ↦ (dw j r) ^ 2) q) +
      μ • fderiv ℝ (fun r ↦ (w r) ^ 2) q := fun q ↦ by
    have hd_dw : ∀ j, HasFDerivAt (fun r ↦ (dw j r) ^ 2)
        (fderiv ℝ (fun r ↦ (dw j r) ^ 2) q) q := fun j ↦
      ((hdw j).pow 2).differentiable (by simp) q |>.hasFDerivAt
    have hd_w : HasFDerivAt (fun r ↦ (w r) ^ 2) (fderiv ℝ (fun r ↦ (w r) ^ 2) q) q :=
      (hw.pow 2).differentiable (by simp) q |>.hasFDerivAt
    have hsum : HasFDerivAt (fun r ↦ ∑ j : Fin d, (dw j r) ^ 2)
        (∑ j : Fin d, fderiv ℝ (fun r ↦ (dw j r) ^ 2) q) q :=
      HasFDerivAt.fun_sum fun j _ ↦ hd_dw j
    exact ((hsum.const_mul τ).add (hd_w.const_mul μ)).fderiv
  refine ⟨fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [h1_at z]
    simp only [_root_.add_apply, _root_.smul_apply, sum_apply, smul_eq_mul,
      fderiv_sq_eq hw, fderiv_sq_eq (hdw _)]
  · have hfun : fderiv ℝ (fun r ↦ τ * (∑ j : Fin d, (dw j r) ^ 2) + μ * (w r) ^ 2) = fun q ↦
        τ • (∑ j : Fin d, fderiv ℝ (fun r ↦ (dw j r) ^ 2) q) +
        μ • fderiv ℝ (fun r ↦ (w r) ^ 2) q := funext h1_at
    have hd_w2 : HasFDerivAt (fderiv ℝ (fun r ↦ (w r) ^ 2))
        (fderiv ℝ (fderiv ℝ (fun r ↦ (w r) ^ 2)) z) z :=
      (((hw.pow 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
    have hd_dw2 : ∀ j, HasFDerivAt (fderiv ℝ (fun r ↦ (dw j r) ^ 2))
        (fderiv ℝ (fderiv ℝ (fun r ↦ (dw j r) ^ 2)) z) z := fun j ↦
      ((((hdw j).pow 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
        ).hasFDerivAt
    have hcomb : HasFDerivAt (fun q ↦
          τ • (∑ j : Fin d, fderiv ℝ (fun r ↦ (dw j r) ^ 2) q) +
          μ • fderiv ℝ (fun r ↦ (w r) ^ 2) q)
        (τ • (∑ j : Fin d, fderiv ℝ (fderiv ℝ (fun r ↦ (dw j r) ^ 2)) z) +
          μ • fderiv ℝ (fderiv ℝ (fun r ↦ (w r) ^ 2)) z) z :=
      ((HasFDerivAt.fun_sum fun j _ ↦ hd_dw2 j).const_smul τ).add (hd_w2.const_smul μ)
    rw [hfun, hcomb.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, sum_apply, smul_eq_mul,
      fderiv_fderiv_sq_apply hw, fderiv_fderiv_sq_apply (hdw _)]

private lemma bernstein_algebraic_absorb {d : ℕ} {lam Lam C_A T τ μ : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hCA : 0 ≤ C_A) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hμ_eq : μ = 1 / (2 * lam))
    {v : ℝ} {dv : Fin d → ℝ} {ddv : Fin d → Fin d → ℝ}
    {a : Fin d → Fin d → ℝ} {da : Fin d → Fin d → Fin d → ℝ}
    {db : Fin d → Fin d → ℝ} {c : ℝ} {dc : Fin d → ℝ}
    (hcoerc_w : lam * ∑ i : Fin d, (dv i) ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, a i j * dv i * dv j)
    (hcoerc_dw : ∀ k', lam * ∑ i : Fin d, (ddv k' i) ^ 2 ≤
      ∑ i : Fin d, ∑ j : Fin d, a i j * ddv k' i * ddv k' j)
    (hda : ∀ k' i j, |da k' i j| ≤ C_A)
    (hc : |c| ≤ (d : ℝ) ^ 2 * (3 * Lam + C_A))
    (hdb : ∀ k' i, |db k' i| ≤ (d : ℝ) * (3 * C_A + 4 * Lam))
    (hdc : ∀ k', |dc k'| ≤ (d : ℝ) ^ 2 * (6 * C_A + 18 * Lam)) :
    (∑ k' : Fin d, (dv k') ^ 2) +
      μ * (2 * c * v ^ 2 - 2 * ∑ i : Fin d, ∑ j : Fin d, a i j * dv i * dv j) +
      τ * (2 * c * ∑ k' : Fin d, (dv k') ^ 2 -
        2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, a i j * ddv k' i * ddv k' j +
        2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, da k' i j * dv k' * ddv j i +
        2 * ∑ k' : Fin d, ∑ i : Fin d, db k' i * dv k' * dv i +
        2 * ∑ k' : Fin d, dc k' * dv k' * v) ≤
      bernsteinGamma d lam Lam C_A T * (τ * (∑ k' : Fin d, (dv k') ^ 2) + μ * v ^ 2) := by
  have hμ : 0 < μ := by rw [hμ_eq]; positivity
  set S₁ : ℝ := ∑ k' : Fin d, (dv k') ^ 2
  set S₂ : ℝ := ∑ k' : Fin d, ∑ i : Fin d, (ddv k' i) ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set C₀ : ℝ := (d : ℝ) ^ 2 * (3 * Lam + C_A)
  set B₂ : ℝ := (d : ℝ) * (3 * C_A + 4 * Lam)
  set C₁ : ℝ := (d : ℝ) ^ 2 * (6 * C_A + 18 * Lam)
  have htermA : 2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, da k' i j * dv k' * ddv j i ≤
      ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * C_A ^ 2 / lam) * S₁ + 2 * lam * S₂ := by
    set δ : ℝ := lam / ((d : ℝ) + 1)
    have hδ : 0 < δ := div_pos hlam (by positivity)
    have hpt : ∀ k' i j : Fin d,
        2 * (da k' i j * dv k' * ddv j i) ≤
        (((d : ℝ) + 1) * C_A ^ 2 / lam) * (dv k') ^ 2 + δ * (ddv j i) ^ 2 := fun k' i j ↦ by
      have h1 : 2 * (da k' i j * dv k' * ddv j i) ≤ 2 * (C_A * |dv k'| * |ddv j i|) := by
        have := le_abs_self (da k' i j * dv k' * ddv j i)
        rw [abs_mul, abs_mul] at this
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hda k' i j) (abs_nonneg (dv k'))) (abs_nonneg (ddv j i))
        linarith
      have hsq : 0 ≤ (Real.sqrt (((d : ℝ) + 1) * C_A ^ 2 / lam) * |dv k'| -
          Real.sqrt δ * |ddv j i|) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (((d : ℝ) + 1) * C_A ^ 2 / lam) * Real.sqrt δ = C_A := by
        rw [← Real.sqrt_mul (by positivity)]
        have hc' : (((d : ℝ) + 1) * C_A ^ 2 / lam) * (lam / ((d : ℝ) + 1)) = C_A ^ 2 := by
          have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hlam.ne', hd1]
        rw [hc', Real.sqrt_sq hCA]
      have hs1 : Real.sqrt (((d : ℝ) + 1) * C_A ^ 2 / lam) ^ 2 =
          ((d : ℝ) + 1) * C_A ^ 2 / lam := Real.sq_sqrt (by positivity)
      have hs2 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      rw [sub_sq, mul_pow, mul_pow, hs1, hs2, sq_abs, sq_abs] at hsq
      have hm : 2 * (Real.sqrt (((d : ℝ) + 1) * C_A ^ 2 / lam) * |dv k'|) *
          (Real.sqrt δ * |ddv j i|) = 2 * (C_A * |dv k'| * |ddv j i|) := by
        calc _ = 2 * ((Real.sqrt (((d : ℝ) + 1) * C_A ^ 2 / lam) * Real.sqrt δ) *
              |dv k'| * |ddv j i|) := by ring
          _ = _ := by rw [hprod]
      linarith
    have hsum := Finset.sum_le_sum fun k' (_ : k' ∈ Finset.univ) ↦
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt k' i j
    simp_rw [← Finset.mul_sum] at hsum
    have hrhs1 : ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          ((((d : ℝ) + 1) * C_A ^ 2 / lam) * (dv k') ^ 2 + δ * (ddv j i) ^ 2) =
        ((d : ℝ) ^ 2 * ((d : ℝ) + 1) * C_A ^ 2 / lam) * S₁ + ((d : ℝ) * δ) * S₂ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ ↦ by ring
      · rw [show ∑ i : Fin d, ∑ j : Fin d, δ * (ddv j i) ^ 2 = δ * S₂ from by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rfl]
        ring
    have hδ_le : (d : ℝ) * δ ≤ 2 * lam := by
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have h1 : (d : ℝ) * (lam / ((d : ℝ) + 1)) ≤ lam := by
        rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith
      linarith
    have h2 := mul_le_mul_of_nonneg_right hδ_le hS₂
    linarith
  have htermB : 2 * ∑ k' : Fin d, ∑ i : Fin d, db k' i * dv k' * dv i ≤
      (2 * (d : ℝ) * B₂) * S₁ := by
    have hpt : ∀ k' i : Fin d,
        2 * (db k' i * dv k' * dv i) ≤ B₂ * (dv k') ^ 2 + B₂ * (dv i) ^ 2 := fun k' i ↦ by
      have h1 : 2 * (db k' i * dv k' * dv i) ≤ 2 * (B₂ * |dv k'| * |dv i|) := by
        have := le_abs_self (db k' i * dv k' * dv i)
        rw [abs_mul, abs_mul] at this
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hdb k' i) (abs_nonneg (dv k'))) (abs_nonneg (dv i))
        linarith
      have hsq : 0 ≤ B₂ * (|dv k'| - |dv i|) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      rw [sub_sq, sq_abs, sq_abs] at hsq
      linarith
    have hsum := Finset.sum_le_sum fun k' (_ : k' ∈ Finset.univ) ↦
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt k' i
    simp_rw [← Finset.mul_sum] at hsum
    have hrhs : ∑ k' : Fin d, ∑ i : Fin d, (B₂ * (dv k') ^ 2 + B₂ * (dv i) ^ 2) =
        (2 * (d : ℝ) * B₂) * S₁ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith
  have htermC : 2 * ∑ k' : Fin d, dc k' * dv k' * v ≤ C₁ * S₁ + ((d : ℝ) * C₁) * v ^ 2 := by
    have hpt : ∀ k' : Fin d,
        2 * (dc k' * dv k' * v) ≤ C₁ * (dv k') ^ 2 + C₁ * v ^ 2 := fun k' ↦ by
      have h1 : 2 * (dc k' * dv k' * v) ≤ 2 * (C₁ * |dv k'| * |v|) := by
        have := le_abs_self (dc k' * dv k' * v)
        rw [abs_mul, abs_mul] at this
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hdc k') (abs_nonneg (dv k'))) (abs_nonneg v)
        linarith
      have hsq : 0 ≤ C₁ * (|dv k'| - |v|) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      rw [sub_sq, sq_abs, sq_abs] at hsq
      linarith
    have hsum := Finset.sum_le_sum fun k' (_ : k' ∈ Finset.univ) ↦ hpt k'
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  have hcoerc_sum : lam * S₂ ≤ ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d,
      a i j * ddv k' i * ddv k' j := by
    have h := Finset.sum_le_sum fun k' (_ : k' ∈ Finset.univ) ↦ hcoerc_dw k'
    rwa [← Finset.mul_sum] at h
  have hc_le : c ≤ C₀ := (le_abs_self _).trans hc
  have hμlam : 2 * μ * lam = 1 := by rw [hμ_eq]; field_simp [hlam.ne']
  set γ₁ : ℝ := 2 * C₀ + (d : ℝ) ^ 2 * ((d : ℝ) + 1) * C_A ^ 2 / lam + 2 * (d : ℝ) * B₂ + C₁
  set γ₂ : ℝ := 2 * C₀ + 2 * lam * T * (d : ℝ) * C₁
  have hγ₁ : 0 ≤ γ₁ := by positivity
  have hγ₂ : 0 ≤ γ₂ := by have hT0 : 0 ≤ T := hτ0.trans hτT; positivity
  have hγ_eq : bernsteinGamma d lam Lam C_A T = γ₁ + γ₂ := rfl
  have htau_le : τ * ((d : ℝ) * C₁) * v ^ 2 ≤ (2 * lam * T * (d : ℝ) * C₁) * (μ * v ^ 2) := by
    have h1 : (2 * lam * T * (d : ℝ) * C₁) * (μ * v ^ 2) = T * ((d : ℝ) * C₁) * v ^ 2 := by
      calc _ = (2 * μ * lam) * (T * ((d : ℝ) * C₁) * v ^ 2) := by ring
        _ = _ := by rw [hμlam, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτT (by positivity)) (sq_nonneg _)
  have hbound1 : S₁ + μ * (2 * c * v ^ 2 - 2 * ∑ i : Fin d, ∑ j : Fin d, a i j * dv i * dv j) ≤
      2 * C₀ * (μ * v ^ 2) := by
    have h1 : 2 * μ * (lam * S₁) = S₁ := by
      calc 2 * μ * (lam * S₁) = (2 * μ * lam) * S₁ := by ring
        _ = S₁ := by rw [hμlam, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hcoerc_w hμ.le,
      mul_le_mul_of_nonneg_right hc_le (sq_nonneg v), hμ.le]
  have hbound2 : τ * (2 * c * S₁ -
        2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, a i j * ddv k' i * ddv k' j +
        2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, da k' i j * dv k' * ddv j i +
        2 * ∑ k' : Fin d, ∑ i : Fin d, db k' i * dv k' * dv i +
        2 * ∑ k' : Fin d, dc k' * dv k' * v) ≤
      γ₁ * (τ * S₁) + (2 * lam * T * (d : ℝ) * C₁) * (μ * v ^ 2) := by
    have hinner : 2 * c * S₁ -
        2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, a i j * ddv k' i * ddv k' j +
        2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, da k' i j * dv k' * ddv j i +
        2 * ∑ k' : Fin d, ∑ i : Fin d, db k' i * dv k' * dv i +
        2 * ∑ k' : Fin d, dc k' * dv k' * v ≤
        γ₁ * S₁ + ((d : ℝ) * C₁) * v ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hc_le hS₁, hcoerc_sum, htermA, htermB, htermC]
    have hmul := mul_le_mul_of_nonneg_left hinner hτ0
    linarith
  have hfinal : γ₁ * (τ * S₁) + γ₂ * (μ * v ^ 2) ≤
      bernsteinGamma d lam Lam C_A T * (τ * S₁ + μ * v ^ 2) := by
    rw [hγ_eq]
    nlinarith [mul_nonneg hτ0 hS₁, mul_nonneg hμ.le (sq_nonneg v)]
  linarith

private lemma bernstein_diff_algebra {d : ℕ} (τ μ v c : ℝ)
    (dv b dc : Fin d → ℝ) (a d2v ddv db : Fin d → Fin d → ℝ)
    (dddw da : Fin d → Fin d → Fin d → ℝ) :
    ((∑ k' : Fin d, (dv k') ^ 2) +
        τ * (∑ k' : Fin d, 2 * dv k' *
          ((∑ i : Fin d, ∑ j : Fin d, a i j * dddw k' i j +
              ∑ i : Fin d, b i * ddv k' i + c * dv k') +
            (∑ i : Fin d, ∑ j : Fin d, da k' i j * ddv j i +
              ∑ i : Fin d, db k' i * dv i + dc k' * v))) +
        μ * (2 * v * (∑ i : Fin d, ∑ j : Fin d, a i j * d2v i j +
          ∑ i : Fin d, b i * dv i + c * v))) -
      ((∑ i : Fin d, ∑ j : Fin d, a i j *
          (τ * (∑ k' : Fin d, (2 * dv k' * dddw k' i j + 2 * ddv k' i * ddv k' j)) +
            μ * (2 * v * d2v i j + 2 * dv i * dv j))) +
        ∑ i : Fin d, b i *
          (τ * (∑ k' : Fin d, 2 * dv k' * ddv k' i) + μ * (2 * v * dv i))) =
      (∑ k' : Fin d, (dv k') ^ 2) +
        μ * (2 * c * v ^ 2 - 2 * ∑ i : Fin d, ∑ j : Fin d, a i j * dv i * dv j) +
        τ * (2 * c * ∑ k' : Fin d, (dv k') ^ 2 -
          2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, a i j * ddv k' i * ddv k' j +
          2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, da k' i j * dv k' * ddv j i +
          2 * ∑ k' : Fin d, ∑ i : Fin d, db k' i * dv k' * dv i +
          2 * ∑ k' : Fin d, dc k' * dv k' * v) := by
  have h1 : ∑ i : Fin d, ∑ j : Fin d, a i j *
        (τ * (∑ k' : Fin d, (2 * dv k' * dddw k' i j + 2 * ddv k' i * ddv k' j)) +
          μ * (2 * v * d2v i j + 2 * dv i * dv j)) =
      τ * (∑ k' : Fin d, 2 * dv k' * (∑ i : Fin d, ∑ j : Fin d, a i j * dddw k' i j)) +
      τ * (2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, a i j * ddv k' i * ddv k' j) +
      μ * (2 * v * (∑ i : Fin d, ∑ j : Fin d, a i j * d2v i j)) +
      μ * (2 * ∑ i : Fin d, ∑ j : Fin d, a i j * dv i * dv j) := by
    have hsplit : ∀ i j : Fin d, a i j *
          (τ * (∑ k' : Fin d, (2 * dv k' * dddw k' i j + 2 * ddv k' i * ddv k' j)) +
            μ * (2 * v * d2v i j + 2 * dv i * dv j)) =
        (∑ k' : Fin d, τ * (2 * dv k' * (a i j * dddw k' i j))) +
        (∑ k' : Fin d, τ * (2 * (a i j * ddv k' i * ddv k' j))) +
        μ * (2 * v * (a i j * d2v i j)) + μ * (2 * (a i j * dv i * dv j)) := fun i j ↦ by
      rw [Finset.sum_add_distrib, mul_add, mul_add, mul_add]
      simp_rw [Finset.mul_sum]
      have ha1 : ∑ k' : Fin d, a i j * (τ * (2 * dv k' * dddw k' i j)) =
          ∑ k' : Fin d, τ * (2 * dv k' * (a i j * dddw k' i j)) :=
        Finset.sum_congr rfl fun k' _ ↦ by ring
      have ha2 : ∑ k' : Fin d, a i j * (τ * (2 * ddv k' i * ddv k' j)) =
          ∑ k' : Fin d, τ * (2 * (a i j * ddv k' i * ddv k' j)) :=
        Finset.sum_congr rfl fun k' _ ↦ by ring
      rw [ha1, ha2]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : ∑ i : Fin d, ∑ j : Fin d, ∑ k' : Fin d, τ * (2 * dv k' * (a i j * dddw k' i j)) =
        τ * (∑ k' : Fin d, 2 * dv k' * (∑ i : Fin d, ∑ j : Fin d, a i j * dddw k' i j)) := by
      trans ∑ i : Fin d, ∑ k' : Fin d, ∑ j : Fin d, τ * (2 * dv k' * (a i j * dddw k' i j))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
    have hs2 : ∑ i : Fin d, ∑ j : Fin d, ∑ k' : Fin d, τ * (2 * (a i j * ddv k' i * ddv k' j)) =
        τ * (2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, a i j * ddv k' i * ddv k' j) := by
      trans ∑ i : Fin d, ∑ k' : Fin d, ∑ j : Fin d, τ * (2 * (a i j * ddv k' i * ddv k' j))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
    have hs3 : ∑ i : Fin d, ∑ j : Fin d, μ * (2 * v * (a i j * d2v i j)) =
        μ * (2 * v * (∑ i : Fin d, ∑ j : Fin d, a i j * d2v i j)) := by
      simp_rw [← Finset.mul_sum]
    have hs4 : ∑ i : Fin d, ∑ j : Fin d, μ * (2 * (a i j * dv i * dv j)) =
        μ * (2 * ∑ i : Fin d, ∑ j : Fin d, a i j * dv i * dv j) := by
      simp_rw [← Finset.mul_sum]
    rw [hs1, hs2, hs3, hs4]
  have h2 : ∑ i : Fin d, b i *
        (τ * (∑ k' : Fin d, 2 * dv k' * ddv k' i) + μ * (2 * v * dv i)) =
      τ * (∑ k' : Fin d, 2 * dv k' * (∑ i : Fin d, b i * ddv k' i)) +
      μ * (2 * v * (∑ i : Fin d, b i * dv i)) := by
    have hsplit : ∀ i : Fin d, b i *
          (τ * (∑ k' : Fin d, 2 * dv k' * ddv k' i) + μ * (2 * v * dv i)) =
        (∑ k' : Fin d, τ * (2 * dv k' * (b i * ddv k' i))) +
        μ * (2 * v * (b i * dv i)) := fun i ↦ by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k' _ ↦ by ring
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    · simp_rw [← Finset.mul_sum]
  have h3 : ∑ k' : Fin d, 2 * dv k' *
        ((∑ i : Fin d, ∑ j : Fin d, a i j * dddw k' i j +
            ∑ i : Fin d, b i * ddv k' i + c * dv k') +
          (∑ i : Fin d, ∑ j : Fin d, da k' i j * ddv j i +
            ∑ i : Fin d, db k' i * dv i + dc k' * v)) =
      (∑ k' : Fin d, 2 * dv k' * (∑ i : Fin d, ∑ j : Fin d, a i j * dddw k' i j)) +
      (∑ k' : Fin d, 2 * dv k' * (∑ i : Fin d, b i * ddv k' i)) +
      2 * c * (∑ k' : Fin d, (dv k') ^ 2) +
      2 * (∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, da k' i j * dv k' * ddv j i) +
      2 * (∑ k' : Fin d, ∑ i : Fin d, db k' i * dv k' * dv i) +
      2 * (∑ k' : Fin d, dc k' * dv k' * v) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hc : ∑ k' : Fin d, 2 * dv k' * (c * dv k') = 2 * c * ∑ k' : Fin d, (dv k') ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by ring
    have hda : ∑ k' : Fin d, 2 * dv k' * ∑ i : Fin d, ∑ j : Fin d, da k' i j * ddv j i =
        2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, da k' i j * dv k' * ddv j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hdb : ∑ k' : Fin d, 2 * dv k' * ∑ i : Fin d, db k' i * dv i =
        2 * ∑ k' : Fin d, ∑ i : Fin d, db k' i * dv k' * dv i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdc : ∑ k' : Fin d, 2 * dv k' * (dc k' * v) =
        2 * ∑ k' : Fin d, dc k' * dv k' * v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by ring
    rw [hc, hda, hdb, hdc]
    ring
  rw [h1, h2, h3]
  ring

/-- `ε`-independent and `L_y`-independent backward Bernstein gradient bound on `[t₀, t₁)`:
`|∂_k (bsol.psi s) x| ≤ (bernsteinConst d lam Lam C_A (t₁ - t₀) / √(t₁ - s)) * M_F * ⟨x⟩`. -/
theorem BracketBackwardSolution.abs_partialDeriv_psi_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (bsol : BracketBackwardSolution A y hε ht F)
    {M_F : ℝ} (hMF : 0 ≤ M_F) (hF_bd : ∀ x, |F x| ≤ M_F)
    {s : ℝ} (hs : s ∈ Ico t₀ t₁) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |partialDeriv k (bsol.psi s) x| ≤
      (bernsteinConst d lam Lam C_A (t₁ - t₀) / Real.sqrt (t₁ - s)) * M_F * japaneseBracket x := by
  set T : ℝ := t₁ - t₀
  have hT : 0 < T := sub_pos.mpr ht
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
  set μ : ℝ := 1 / (2 * lam)
  have hμ : 0 < μ := by have := hB.lam_pos; positivity
  set γ : ℝ := bernsteinGamma d lam Lam C_A T
  have hγ : 0 ≤ γ := bernsteinGamma_nonneg d hB.lam_pos hLam0 hB.C_A_nonneg hT.le
  let b_w := euclideanWeightedFirstOrderCoeff bsol.coeffs.a bsol.coeffs.b
    (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
  let c_w := euclideanWeightedZerothOrderCoeff bsol.coeffs.a bsol.coeffs.b 0
    (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
    (d2LogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
  let db_w := weightedFirstOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1
    bsol.coeffs.a bsol.coeffs.da bsol.coeffs.db
  let dc_w := weightedZerothOrderDeriv (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1
    bsol.coeffs.a bsol.coeffs.b bsol.coeffs.da bsol.coeffs.db
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun τ z ↦ bsol.v (slabMk z (projIcc t₀ t₁ ht.le (t₁ - τ)))
  let dw : Fin d → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j τ z ↦ bsol.dv j (slabMk z (projIcc t₀ t₁ ht.le (t₁ - τ)))
  let G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun τ z ↦ τ * (∑ j : Fin d, (dw j τ z) ^ 2) + μ * (w τ z) ^ 2
  let a_t : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun τ z ↦ Matrix.of fun i j ↦ bsol.coeffs.a i j (slabMk z (projIcc t₀ t₁ ht.le (t₁ - τ)))
  let b_t : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun τ z ↦ ∑ i : Fin d, b_w i (slabMk z (projIcc t₀ t₁ ht.le (t₁ - τ))) •
      EuclideanSpace.single i 1
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ) := by
    have hproj : Continuous (projIcc t₀ t₁ ht.le) := continuous_projIcc
    have hsl : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        slabMk q.2 (projIcc t₀ t₁ ht.le (t₁ - q.1))) :=
      continuous_slabMk.comp (continuous_snd.prodMk
        (hproj.comp (continuous_const.sub continuous_fst)))
    have hw_c : Continuous (Function.uncurry w) := (valueL bsol.v).continuous.comp hsl
    have hdw_c : ∀ j, Continuous (Function.uncurry (dw j)) := fun j ↦
      (valueL (bsol.dv j)).continuous.comp hsl
    exact ((continuous_fst.mul (continuous_finsetSum _ fun j _ ↦ (hdw_c j).pow 2)).add
      (continuous_const.mul (hw_c.pow 2))).continuousOn
  have hG_bdd : BddAbove (Function.uncurry G '' (Icc 0 T ×ˢ univ)) := by
    refine ⟨T * (∑ j : Fin d, ‖bsol.dv j‖ ^ 2) + μ * ‖bsol.v‖ ^ 2, ?_⟩
    rintro _ ⟨⟨τ, z⟩, ⟨hτ, -⟩, rfl⟩
    have hw_b : (w τ z) ^ 2 ≤ ‖bsol.v‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (((valueL bsol.v).norm_coe_le_norm _).trans (norm_valueL_le bsol.v)) 2
    have hdw_b : ∑ j : Fin d, (dw j τ z) ^ 2 ≤ ∑ j : Fin d, ‖bsol.dv j‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (((valueL (bsol.dv j)).norm_coe_le_norm _).trans (norm_valueL_le (bsol.dv j))) 2
    have h1 := mul_le_mul hτ.2 hdw_b (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hT.le
    have h2 := mul_le_mul_of_nonneg_left hw_b hμ.le
    dsimp only [Function.uncurry_apply_pair, G]
    linarith
  have hG_cd : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ z, ContDiffAt ℝ 2 (G τ) z := fun τ _ z ↦
    ((contDiff_const.mul (ContDiff.sum fun j _ ↦
      ((bsol.dv j).contDiff_spatialSlice _).pow 2)).add
      (contDiff_const.mul ((bsol.v.contDiff_spatialSlice _).pow 2))).contDiffAt
  have hG_deriv : ∀ ⦃τ⦄ (hτ : τ ∈ Ioo 0 T) (z : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r ↦ G r z)
        ((∑ j : Fin d, (dw j τ z) ^ 2) +
          τ * (∑ j : Fin d, 2 * dw j τ z *
            (-timeDerivL (bsol.dv j) (slabMk z (projIcc t₀ t₁ ht.le (t₁ - τ))))) +
          μ * (2 * w τ z *
            (-timeDerivL bsol.v (slabMk z (projIcc t₀ t₁ ht.le (t₁ - τ)))))) τ := by
    intro τ hτ z
    have hw_d := (hasDerivAt_parabolic_timeRev bsol.v z hτ).pow 2
    have hdw_d : ∀ j, HasDerivAt (fun r ↦ (dw j r z) ^ 2)
        (2 * dw j τ z *
          (-timeDerivL (bsol.dv j) (slabMk z (projIcc t₀ t₁ ht.le (t₁ - τ))))) τ := fun j ↦ by
      have h := (hasDerivAt_parabolic_timeRev (bsol.dv j) z hτ).pow 2
      exact h.congr_deriv (by simp only [dw, Nat.cast_ofNat]; ring)
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hdw_d j
    have hmul_d := (hasDerivAt_id' τ).mul hsum_d
    have h2 : HasDerivAt (fun r ↦ μ * (w r z) ^ 2)
        (μ * (2 * w τ z *
          (-timeDerivL bsol.v (slabMk z (projIcc t₀ t₁ ht.le (t₁ - τ)))))) τ :=
      (hw_d.const_mul μ).congr_deriv (by simp only [w, Nat.cast_ofNat]; ring)
    refine (hmul_d.add h2).congr_deriv ?_
    ring
  have hG_sub : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ z,
      deriv (fun r ↦ G r z) τ ≤
        ∑ i : Fin d, ∑ j : Fin d, a_t τ z i j *
          fderiv ℝ (fderiv ℝ (G τ)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (G τ) z (b_t τ z) + γ * G τ z + 0 := by
    intro τ hτ z
    have hτ' : 0 < τ ∧ τ < T := mem_Ioo.mp hτ
    set sτ : Icc t₀ t₁ := ⟨t₁ - τ, mem_Icc.mpr ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩⟩
    set p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁ := slabMk z sτ
    have hproj : projIcc t₀ t₁ ht.le (t₁ - τ) = sτ := projIcc_of_mem ht.le sτ.2
    have hwp : w τ z = bsol.v p := by simp [w, p, hproj]
    have hdwp : ∀ j, dw j τ z = bsol.dv j p := fun j ↦ by simp [dw, p, hproj]
    have hcd_w : ContDiff ℝ 2 (w τ) := bsol.v.contDiff_spatialSlice _
    have hcd_dw : ∀ k', ContDiff ℝ 2 (dw k' τ) := fun k' ↦ (bsol.dv k').contDiff_spatialSlice _
    obtain ⟨hfd_G, hfd2_G⟩ := fderiv_bernstein_comb hcd_w hcd_dw τ μ z
    have hfd_w : fderiv ℝ (w τ) z = spatialFDerivL bsol.v p := by
      rw [show w τ = fun q ↦ bsol.v (slabMk q sτ) from funext fun q ↦ by simp [w, hproj]]
      exact bsol.v.fderiv_eq sτ z
    have hfd2_w : fderiv ℝ (fderiv ℝ (w τ)) z = spatialSecondFDerivL bsol.v p := by
      rw [show w τ = fun q ↦ bsol.v (slabMk q sτ) from funext fun q ↦ by simp [w, hproj]]
      exact bsol.v.fderiv_fderiv_eq sτ z
    have hfd_dw : ∀ k', fderiv ℝ (dw k' τ) z = spatialFDerivL (bsol.dv k') p := fun k' ↦ by
      rw [show dw k' τ = fun q ↦ bsol.dv k' (slabMk q sτ) from funext fun q ↦ by simp [dw, hproj]]
      exact (bsol.dv k').fderiv_eq sτ z
    have hfd2_dw : ∀ k', fderiv ℝ (fderiv ℝ (dw k' τ)) z =
        spatialSecondFDerivL (bsol.dv k') p := fun k' ↦ by
      rw [show dw k' τ = fun q ↦ bsol.dv k' (slabMk q sτ) from funext fun q ↦ by simp [dw, hproj]]
      exact (bsol.dv k').fderiv_fderiv_eq sτ z
    have hvpde : -timeDerivL bsol.v p =
        ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j p *
            spatialSecondFDerivL bsol.v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i : Fin d, b_w i p * spatialFDerivL bsol.v p (EuclideanSpace.single i 1) +
          c_w p * bsol.v p := by
      have h0 := congrArg (fun f : HolderSpace (1 / 2 : ℝ≥0) _ ℝ ↦ f p) bsol.v_pde
      rw [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply] at h0
      linarith
    have hdvpde : ∀ k', -timeDerivL (bsol.dv k') p =
        (∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j p *
            spatialSecondFDerivL (bsol.dv k') p
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i : Fin d, b_w i p *
            spatialFDerivL (bsol.dv k') p (EuclideanSpace.single i 1) +
          c_w p * bsol.dv k' p) +
        (∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.da k' i j p *
            spatialFDerivL (bsol.dv j) p (EuclideanSpace.single i 1) +
          ∑ i : Fin d, db_w k' i p * bsol.dv i p +
          dc_w k' p * bsol.v p) := fun k' ↦ by
      have h0 := bsol.dv_pde k' p
      rw [euclideanBackwardParabolicOperatorL_apply] at h0
      simp only [holderSpaceCast_apply] at h0
      have h2eq : ∀ i j, spatialSecondFDerivL bsol.v p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          spatialFDerivL (bsol.dv j) p (EuclideanSpace.single i 1) := fun i j ↦
        (spatialFDerivL_dv_eq_spatialSecondFDerivL bsol sτ z i j).symm
      have h1eq : ∀ i, spatialFDerivL bsol.v p (EuclideanSpace.single i 1) = bsol.dv i p :=
        fun i ↦ (bsol.dv_eq i p).symm
      simp_rw [h2eq, h1eq] at h0
      linarith
    have hcoeff := bracket_coeffs_pointwise_bounds hB hyK bsol p
    have ha_eq_moll : ∀ i j, bsol.coeffs.a i j p =
        mollifyDiffusionEntry (mollifierBump d hε) (A (y sτ)) i j z :=
      fun i j ↦ bsol.coeffs.a_eq i j z sτ
    have hcoerc_w : lam * ∑ i : Fin d, (bsol.dv i p) ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j p * bsol.dv i p * bsol.dv j p := by
      have h := mollifyDiffusion_sum_partial_ge hB hε (hyK sτ sτ.2) z (fun i ↦ bsol.dv i p)
      simp_rw [← ha_eq_moll] at h
      exact h
    have hcoerc_dw : ∀ k', lam * ∑ i : Fin d,
          (spatialFDerivL (bsol.dv k') p (EuclideanSpace.single i 1)) ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j p *
          (spatialFDerivL (bsol.dv k') p (EuclideanSpace.single i 1)) *
          (spatialFDerivL (bsol.dv k') p (EuclideanSpace.single j 1)) := fun k' ↦ by
      have h := mollifyDiffusion_sum_partial_ge hB hε (hyK sτ sτ.2) z
        (fun i ↦ spatialFDerivL (bsol.dv k') p (EuclideanSpace.single i 1))
      simp_rw [← ha_eq_moll] at h
      exact h
    have hdiff_eq : deriv (fun r ↦ G r z) τ -
        (∑ i : Fin d, ∑ j : Fin d, a_t τ z i j *
            fderiv ℝ (fderiv ℝ (G τ)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (G τ) z (b_t τ z)) =
        (∑ k' : Fin d, (bsol.dv k' p) ^ 2) +
        μ * (2 * c_w p * (bsol.v p) ^ 2 -
          2 * ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j p * bsol.dv i p * bsol.dv j p) +
        τ * (2 * c_w p * ∑ k' : Fin d, (bsol.dv k' p) ^ 2 -
          2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j p *
            spatialFDerivL (bsol.dv k') p (EuclideanSpace.single i 1) *
            spatialFDerivL (bsol.dv k') p (EuclideanSpace.single j 1) +
          2 * ∑ k' : Fin d, ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.da k' i j p *
            bsol.dv k' p * spatialFDerivL (bsol.dv j) p (EuclideanSpace.single i 1) +
          2 * ∑ k' : Fin d, ∑ i : Fin d, db_w k' i p * bsol.dv k' p * bsol.dv i p +
          2 * ∑ k' : Fin d, dc_w k' p * bsol.dv k' p * bsol.v p) := by
      rw [(hG_deriv hτ z).deriv, hproj]
      have hbt : fderiv ℝ (G τ) z (b_t τ z) =
          ∑ i : Fin d, b_w i p * fderiv ℝ (G τ) z (EuclideanSpace.single i 1) := by
        dsimp only [b_t]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, hproj]
      have ha_t_eq : ∀ i j, a_t τ z i j = bsol.coeffs.a i j p := fun i j ↦ by
        dsimp only [a_t, p]; rw [Matrix.of_apply, hproj]
      have hsum_a : ∑ i : Fin d, ∑ j : Fin d, a_t τ z i j *
            fderiv ℝ (fderiv ℝ (G τ)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j p *
            fderiv ℝ (fderiv ℝ (G τ)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [ha_t_eq]
      have hG_eq : G τ = fun q ↦ τ * (∑ j : Fin d, (dw j τ q) ^ 2) + μ * (w τ q) ^ 2 := rfl
      have hp_eq : slabMk z sτ = p := rfl
      rw [hbt, hsum_a, hG_eq, hp_eq]
      simp_rw [hfd_G, hfd2_G, hfd_w, hfd2_w, hfd_dw, hfd2_dw, hwp, hdwp, hvpde, hdvpde,
        ← bsol.dv_eq]
      exact bernstein_diff_algebra τ μ (bsol.v p) (c_w p) (fun k' ↦ bsol.dv k' p)
        (fun i ↦ b_w i p) (fun k' ↦ dc_w k' p) (fun i j ↦ bsol.coeffs.a i j p)
        (fun i j ↦ spatialSecondFDerivL bsol.v p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (fun k' i ↦ spatialFDerivL (bsol.dv k') p (EuclideanSpace.single i 1))
        (fun k' i ↦ db_w k' i p)
        (fun k' i j ↦ spatialSecondFDerivL (bsol.dv k') p
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (fun k' i j ↦ bsol.coeffs.da k' i j p)
    have habs := bernstein_algebraic_absorb (v := bsol.v p) hB.lam_pos hLam0 hB.C_A_nonneg
      hτ.1.le hτ.2.le rfl hcoerc_w hcoerc_dw hcoeff.2.1 hcoeff.2.2.2.1
      hcoeff.2.2.2.2.1 hcoeff.2.2.2.2.2
    have hG_eq : G τ z = τ * (∑ k' : Fin d, (bsol.dv k' p) ^ 2) + μ * (bsol.v p) ^ 2 := by
      dsimp only [G]; simp_rw [hwp, hdwp]
    have hle : deriv (fun r ↦ G r z) τ -
        (∑ i : Fin d, ∑ j : Fin d, a_t τ z i j *
            fderiv ℝ (fderiv ℝ (G τ)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (G τ) z (b_t τ z)) ≤ γ * G τ z := by
      rw [hdiff_eq, hG_eq]; exact habs
    linarith
  have hMP := le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add
    (a := a_t) (b := b_t) (c := fun _ _ ↦ γ) (T := T)
    (Lam := (d : ℝ) * Lam) (β := (d : ℝ) ^ 2 * (C_A + 2 * Lam))
    (γ := γ) (M := μ * M_F ^ 2) (F := 0)
    (fun τ _ z ξ ↦ by
      have heq : a_t τ z =
          mollifyDiffusion (mollifierBump d hε) (A (y (projIcc t₀ t₁ ht.le (t₁ - τ)))) z := by
        ext i j; simp [a_t, bsol.coeffs.a_eq, mollifyDiffusion_apply]
      rw [heq, EuclideanSpace.WithLpInterop.toQuadraticForm'_eq_inner_toEuclideanLin]
      exact le_trans (mul_nonneg hB.lam_pos.le (sq_nonneg ‖ξ‖))
        (hB.mollifyDiffusion_elliptic (mollifierBump d hε)
          (hyK _ (projIcc t₀ t₁ ht.le (t₁ - τ)).2) z ξ).1)
    (fun τ _ z ↦ by
      have htr : (a_t τ z).trace ≤ (d : ℝ) * Lam := by
        rw [Matrix.trace]
        calc ∑ i : Fin d, a_t τ z i i
            ≤ ∑ _i : Fin d, Lam := Finset.sum_le_sum fun i _ ↦
              (le_abs_self _).trans ((bracket_coeffs_pointwise_bounds hB hyK bsol _).1 i i)
          _ = (d : ℝ) * Lam := by simp [Finset.sum_const]
      exact htr.trans (le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg ‖z‖])))
    (fun τ _ z ↦ by
      have hnb : ‖b_t τ z‖ ≤ (d : ℝ) ^ 2 * (C_A + 2 * Lam) := by
        calc ‖b_t τ z‖
            ≤ ∑ i : Fin d, ‖b_w i (slabMk z (projIcc t₀ t₁ ht.le (t₁ - τ))) •
                EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin d, (d : ℝ) * (C_A + 2 * Lam) := Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
                exact (bracket_coeffs_pointwise_bounds hB hyK bsol _).2.2.1 i
          _ = (d : ℝ) ^ 2 * (C_A + 2 * Lam) := by simp [Finset.sum_const]; ring
      exact hnb.trans (le_mul_of_one_le_right (by have := hB.C_A_nonneg; positivity)
        (by linarith [norm_nonneg z])))
    (fun _ _ _ ↦ le_rfl) hγ (by positivity) le_rfl hG_cont hG_bdd hG_cd
    (fun τ hτ z ↦ (hG_deriv hτ z).differentiableAt) hG_sub
    (fun z ↦ by
      have h0 : w 0 z = F z := by
        simpa [w, projIcc_of_mem ht.le (right_mem_Icc.2 ht.le)] using bsol.v_term z
      simp only [G, zero_mul, zero_add, h0]
      exact mul_le_mul_of_nonneg_left
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hF_bd z) 2) hμ.le)
  -- Evaluate at `τ = t₁ - s ∈ (0, T]`
  set τs : ℝ := t₁ - s
  have hτs_pos : 0 < τs := sub_pos.mpr hs.2
  have hτs_mem : τs ∈ Icc 0 T := ⟨hτs_pos.le, by linarith [hs.1]⟩
  have hG_at := hMP hτs_mem x
  simp only [mul_zero, add_zero] at hG_at
  have hs_icc : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.le⟩
  have hproj_s : projIcc t₀ t₁ ht.le (t₁ - τs) = ⟨s, hs_icc⟩ := by
    rw [show t₁ - τs = s by ring, projIcc_of_mem ht.le hs_icc]
  set ps := slabMk x ⟨s, hs_icc⟩
  have hG_val : τs * (bsol.dv k ps) ^ 2 + μ * (bsol.v ps) ^ 2 ≤
      Real.exp (γ * τs) * (μ * M_F ^ 2) := by
    have hle_sum : (bsol.dv k ps) ^ 2 ≤ ∑ j : Fin d, (bsol.dv j ps) ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ (bsol.dv j ps) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hG_s : G τs x = τs * (∑ j : Fin d, (bsol.dv j ps) ^ 2) + μ * (bsol.v ps) ^ 2 := by
      simp only [G, w, dw, ps, hproj_s]
    rw [hG_s] at hG_at
    nlinarith [mul_le_mul_of_nonneg_left hle_sum hτs_pos.le]
  have hexp_le : Real.exp (γ * τs) ≤ Real.exp (γ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτs_mem.2 hγ)
  have hexp_half : Real.sqrt (Real.exp (γ * T)) = Real.exp (γ * T / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    congr 1; ring
  have hv_abs : |bsol.v ps| ≤ Real.exp (γ * T / 2) * M_F := by
    have h1 : μ * (bsol.v ps) ^ 2 ≤ μ * (Real.exp (γ * T) * M_F ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hμ.le (sq_nonneg M_F))
      have h3 : 0 ≤ τs * (bsol.dv k ps) ^ 2 := mul_nonneg hτs_pos.le (sq_nonneg _)
      linarith
    have hsq : |bsol.v ps| ^ 2 ≤ (Real.exp (γ * T / 2) * M_F) ^ 2 := by
      have h3 : (bsol.v ps) ^ 2 ≤ Real.exp (γ * T) * M_F ^ 2 := le_of_mul_le_mul_left h1 hμ
      rw [sq_abs, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (γ * T / 2) = γ * T by ring]
      exact h3
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hMF)).mp hsq
  have hdv_abs : |bsol.dv k ps| ≤
      (1 / Real.sqrt (2 * lam)) * Real.exp (γ * T / 2) * M_F / Real.sqrt τs := by
    have h1 : τs * (bsol.dv k ps) ^ 2 ≤ Real.exp (γ * T) * (μ * M_F ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hμ.le (sq_nonneg M_F))
      have h3 : 0 ≤ μ * (bsol.v ps) ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
      linarith
    have hsq : |bsol.dv k ps| ^ 2 ≤
        ((1 / Real.sqrt (2 * lam)) * Real.exp (γ * T / 2) * M_F / Real.sqrt τs) ^ 2 := by
      rw [sq_abs, div_pow, mul_pow, mul_pow, div_pow, one_pow,
        Real.sq_sqrt (by have := hB.lam_pos; positivity),
        Real.sq_sqrt hτs_pos.le, ← Real.exp_nat_mul,
        show (2 : ℕ) * (γ * T / 2) = γ * T by ring, le_div_iff₀ hτs_pos]
      have hmul : (1 / (2 * lam)) * Real.exp (γ * T) * M_F ^ 2 =
          Real.exp (γ * T) * (μ * M_F ^ 2) := by
        dsimp only [μ]; ring
      linarith
    have hrhs0 : 0 ≤ (1 / Real.sqrt (2 * lam)) * Real.exp (γ * T / 2) * M_F / Real.sqrt τs := by
      have := hB.lam_pos; positivity
    exact (sq_le_sq₀ (abs_nonneg _) hrhs0).mp hsq
  -- Combine into `∂_k (bsol.psi s) x`
  have hpd_psi : partialDeriv k (bsol.psi s) x =
      (dLogJapaneseBracket 1 k x * bsol.v ps + bsol.dv k ps) *
        japaneseBracket x := by
    have hbr_eq : (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) =
        fun z ↦ japaneseBracket z ^ (1 : ℝ) := funext fun z ↦ (Real.rpow_one _).symm
    have hbr_d : DifferentiableAt ℝ (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) x := by
      rw [hbr_eq]; exact ((contDiff_japaneseBracket_rpow 1).differentiable (by simp)) x
    have hv_d : DifferentiableAt ℝ (fun z ↦ bsol.v (slabMk z ⟨s, hs_icc⟩)) x :=
      (bsol.v.hasSpatialFDerivAt ⟨s, hs_icc⟩ x).differentiableAt
    have hpsi_eq : bsol.psi s = fun z ↦ japaneseBracket z * bsol.v (slabMk z ⟨s, hs_icc⟩) :=
      funext fun z ↦ by rw [bsol.psi_apply, projIcc_of_mem ht.le hs_icc]
    have hbr_pd : partialDeriv k (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) x =
        dLogJapaneseBracket 1 k x * japaneseBracket x := by
      conv_lhs => rw [hbr_eq]
      rw [partialDeriv_japaneseBracket_rpow 1 k x, Real.rpow_one]
    rw [hpsi_eq, partialDeriv_mul k hbr_d hv_d, hbr_pd, partialDeriv_apply,
      bsol.v.fderiv_eq ⟨s, hs_icc⟩ x, ← bsol.dv_eq k ps]
    ring
  rw [hpd_psi, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
  refine mul_le_mul_of_nonneg_right ?_ (japaneseBracket_nonneg x)
  have hd1 : |dLogJapaneseBracket 1 k x| ≤ 1 := by
    simpa using PaperLib.Analysis.SpecialFunctions.abs_dLogJapaneseBracket_le 1 k x
  have hv_scaled : |dLogJapaneseBracket 1 k x * bsol.v ps| ≤
      Real.sqrt T * Real.exp (γ * T / 2) * M_F / Real.sqrt τs := by
    rw [abs_mul]
    have h1 : |dLogJapaneseBracket 1 k x| * |bsol.v ps| ≤
        Real.exp (γ * T / 2) * M_F := by
      simpa using mul_le_mul hd1 hv_abs (abs_nonneg _) zero_le_one
    have h2 : 1 ≤ Real.sqrt T / Real.sqrt τs := by
      rw [one_le_div (Real.sqrt_pos.mpr hτs_pos)]
      exact Real.sqrt_le_sqrt hτs_mem.2
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos (γ * T / 2)).le hMF)
    linarith [show Real.sqrt T / Real.sqrt τs * (Real.exp (γ * T / 2) * M_F) =
      Real.sqrt T * Real.exp (γ * T / 2) * M_F / Real.sqrt τs by ring]
  have hsum := (abs_add_le _ _).trans (add_le_add hv_scaled hdv_abs)
  have hsimp : Real.sqrt T * Real.exp (γ * T / 2) * M_F / Real.sqrt τs +
      1 / Real.sqrt (2 * lam) * Real.exp (γ * T / 2) * M_F / Real.sqrt τs =
      bernsteinConst d lam Lam C_A T / Real.sqrt τs * M_F := by
    dsimp only [bernsteinConst, γ]; ring
  linarith

end BackwardBernstein

/-! ### 3. Elementary 1D singular Volterra kernel bounds -/

section VolterraKernel

private lemma integral_inv_sqrt_zero {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in (0 : ℝ)..a, (Real.sqrt s)⁻¹ = 2 * Real.sqrt a := by
  have heq : EqOn (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Ioc 0 a) :=
    fun s hs ↦ by dsimp only; rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.1.le]
  have h1 : ∫ s in (0 : ℝ)..a, (Real.sqrt s)⁻¹ = ∫ s in (0 : ℝ)..a, s ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
    exact setIntegral_congr_fun measurableSet_Ioc heq
  rw [h1, integral_rpow (Or.inl (by norm_num))]
  have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := by norm_num
  rw [h0, sub_zero, show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]; ring

private lemma intervalIntegrable_inv_sqrt {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt s)⁻¹) volume 0 a := by
  have hr : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha] at hr ⊢
  exact hr.congr_fun (fun s hs ↦ by dsimp only; rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.1.le])
    measurableSet_Ioc

/-- Interval integrability of `(√(s - a))⁻¹` on `[a, b]` for `a ≤ b`. -/
theorem intervalIntegrable_inv_sqrt_sub_left {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (s - a))⁻¹) volume a b := by
  simpa using (intervalIntegrable_inv_sqrt (sub_nonneg.mpr hab)).comp_sub_right a

/-- Interval integrability of `(√(b - s))⁻¹` on `[a, b]` for `a ≤ b`. -/
theorem intervalIntegrable_inv_sqrt_sub_right {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (b - s))⁻¹) volume a b := by
  simpa only [sub_zero, sub_sub_cancel] using
    ((intervalIntegrable_inv_sqrt (sub_nonneg.mpr hab)).comp_sub_left b).symm

/-- Exact evaluation `∫ s in a..b, (√(s - a))⁻¹ = 2 √(b - a)` for `a ≤ b`. -/
theorem integral_inv_sqrt_sub_left {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, (Real.sqrt (s - a))⁻¹ = 2 * Real.sqrt (b - a) := by
  simpa [sub_self, integral_inv_sqrt_zero (sub_nonneg.mpr hab)] using
    intervalIntegral.integral_comp_sub_right (f := fun s : ℝ ↦ (Real.sqrt s)⁻¹) (a := a) (b := b) a

/-- Exact evaluation `∫ s in a..b, (√(b - s))⁻¹ = 2 √(b - a)` for `a ≤ b`. -/
theorem integral_inv_sqrt_sub_right {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, (Real.sqrt (b - s))⁻¹ = 2 * Real.sqrt (b - a) := by
  simpa [sub_self, integral_inv_sqrt_zero (sub_nonneg.mpr hab)] using
    intervalIntegral.integral_comp_sub_left (f := fun s : ℝ ↦ (Real.sqrt s)⁻¹) (a := a) (b := b) b

/-- Interval integrability of `exp(-M s) / (√s √(L - s))` on `[0, L]` for `L > 0`. -/
theorem intervalIntegrable_exp_div_sqrt_mul_sqrt {L M : ℝ} (hL : 0 < L) :
    IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-M * s) / (Real.sqrt s * Real.sqrt (L - s))) volume 0 L := by
  set h : ℝ := L / 2
  have hh_eq : 2 * h = L := by dsimp only [h]; ring
  have hh : 0 < h := half_pos hL
  have hh_le : h ≤ L := by linarith
  set f : ℝ → ℝ := fun s ↦ Real.exp (-M * s) / (Real.sqrt s * Real.sqrt (L - s))
  have hf_meas : AEStronglyMeasurable f volume :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).div
      (Real.continuous_sqrt.measurable.mul
        (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)))
      ).aestronglyMeasurable
  set C : ℝ := max 1 (Real.exp (-M * L))
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hexp_le : ∀ s ∈ Ioc 0 L, Real.exp (-M * s) ≤ C := fun s hs ↦ by
    rcases le_or_gt 0 M with hM | hM
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])).trans (le_max_left _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith [hs.2])).trans (le_max_right _ _)
  have hf_nn : ∀ s, 0 ≤ f s := fun s ↦
    div_nonneg (Real.exp_pos _).le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h0h : IntervalIntegrable f volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
    have hdom : IntegrableOn (fun s ↦ (C * (Real.sqrt h)⁻¹) * (Real.sqrt s)⁻¹) (Ioc 0 h) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp
        (intervalIntegrable_inv_sqrt hh.le)).const_mul _
    refine hdom.mono' hf_meas.restrict ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun s hs ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn s)]
    have hinv : (Real.sqrt (L - s))⁻¹ ≤ (Real.sqrt h)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hh) (Real.sqrt_le_sqrt (by linarith [hs.2]))
    rw [show f s = (Real.exp (-M * s) * (Real.sqrt (L - s))⁻¹) * (Real.sqrt s)⁻¹ by
      dsimp only [f]; rw [div_eq_mul_inv, mul_inv]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hexp_le s ⟨hs.1, by linarith [hs.2]⟩) hinv
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) hC0) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hhL : IntervalIntegrable f volume h L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh_le]
    have hdom : IntegrableOn (fun s ↦ (C * (Real.sqrt h)⁻¹) * (Real.sqrt (L - s))⁻¹)
        (Ioc h L) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_le).mp
        (intervalIntegrable_inv_sqrt_sub_right hh_le)).const_mul _
    refine hdom.mono' hf_meas.restrict ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun s hs ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn s)]
    have hinv : (Real.sqrt s)⁻¹ ≤ (Real.sqrt h)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hh) (Real.sqrt_le_sqrt hs.1.le)
    rw [show f s = (Real.exp (-M * s) * (Real.sqrt s)⁻¹) * (Real.sqrt (L - s))⁻¹ by
      dsimp only [f]; rw [div_eq_mul_inv, mul_inv]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hexp_le s ⟨by linarith [hs.1], hs.2⟩) hinv
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) hC0) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact h0h.trans hhL

/-- Weighted Beta-type bound `√L ∫₀^L exp(-M s) / (√s √(L - s)) ds ≤ 8 / √M` for `L, M > 0`. -/
theorem integral_exp_div_sqrt_mul_sqrt_le {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    Real.sqrt L * ∫ s in (0 : ℝ)..L,
        Real.exp (-M * s) / (Real.sqrt s * Real.sqrt (L - s)) ≤
      8 / Real.sqrt M := by
  set h : ℝ := L / 2
  have hh_eq : 2 * h = L := by dsimp only [h]; ring
  have hh : 0 < h := half_pos hL
  have hh_le : h ≤ L := by linarith
  set δ : ℝ := min h (1 / M)
  have hδ_pos : 0 < δ := lt_min hh (one_div_pos.mpr hM)
  have hδ_le_h : δ ≤ h := min_le_left _ _
  have hδ_le_invM : δ ≤ 1 / M := min_le_right _ _
  set f : ℝ → ℝ := fun s ↦ Real.exp (-M * s) / (Real.sqrt s * Real.sqrt (L - s))
  have hf_int : IntervalIntegrable f volume 0 L := intervalIntegrable_exp_div_sqrt_mul_sqrt hL
  have hf0h : IntervalIntegrable f volume 0 h :=
    hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl ⟨hh.le, hh_le⟩)))
  have hfhL : IntervalIntegrable f volume h L :=
    hf_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hh.le, hh_le⟩)) right_mem_uIcc)
  have hf0δ : IntervalIntegrable f volume 0 δ :=
    hf0h.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, hδ_le_h⟩)))
  have hfδh : IntervalIntegrable f volume δ h :=
    hf0h.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, hδ_le_h⟩)) right_mem_uIcc)
  have hsplit : ∫ s in (0 : ℝ)..L, f s =
      (∫ s in (0 : ℝ)..δ, f s) + (∫ s in δ..h, f s) + (∫ s in h..L, f s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hf0δ hfδh,
      intervalIntegral.integral_add_adjacent_intervals hf0h hfhL]
  have hsqrt_h : Real.sqrt h = Real.sqrt L / Real.sqrt 2 := by
    dsimp only [h]; rw [Real.sqrt_div hL.le]
  have hinv_h : (Real.sqrt h)⁻¹ = Real.sqrt 2 / Real.sqrt L := by rw [hsqrt_h, inv_div]
  have hL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hpiece1 : Real.sqrt L * ∫ s in (0 : ℝ)..δ, f s ≤ 2 * Real.sqrt 2 / Real.sqrt M := by
    have hint1 : ∫ s in (0 : ℝ)..δ, f s ≤ (Real.sqrt 2 / Real.sqrt L) * (2 * Real.sqrt δ) := by
      rw [← integral_inv_sqrt_zero hδ_pos.le, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hδ_pos.le, intervalIntegral.integral_of_le hδ_pos.le]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp hf0δ)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
          (intervalIntegrable_inv_sqrt hδ_pos.le)).const_mul _)
        measurableSet_Ioc fun s hs ↦ ?_
      have he : Real.exp (-M * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hLs : (Real.sqrt (L - s))⁻¹ ≤ Real.sqrt 2 / Real.sqrt L := by
        rw [← hinv_h]
        exact inv_anti₀ (Real.sqrt_pos.mpr hh) (Real.sqrt_le_sqrt (by linarith [hs.2, hδ_le_h]))
      rw [show f s = (Real.exp (-M * s) * (Real.sqrt (L - s))⁻¹) * (Real.sqrt s)⁻¹ by
        dsimp only [f]; rw [div_eq_mul_inv, mul_inv]; ring]
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul he hLs (inv_nonneg.mpr (Real.sqrt_nonneg _)) zero_le_one)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hsqrt_δ : Real.sqrt δ ≤ 1 / Real.sqrt M := by
      calc Real.sqrt δ ≤ Real.sqrt (1 / M) := Real.sqrt_le_sqrt hδ_le_invM
        _ = 1 / Real.sqrt M := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hmul := mul_le_mul_of_nonneg_left hint1 (Real.sqrt_nonneg L)
    rw [show Real.sqrt L * ((Real.sqrt 2 / Real.sqrt L) * (2 * Real.sqrt δ)) =
      2 * Real.sqrt 2 * Real.sqrt δ by field_simp [hL_ne]] at hmul
    calc Real.sqrt L * ∫ s in (0 : ℝ)..δ, f s
        ≤ 2 * Real.sqrt 2 * Real.sqrt δ := hmul
      _ ≤ 2 * Real.sqrt 2 * (1 / Real.sqrt M) := mul_le_mul_of_nonneg_left hsqrt_δ (by positivity)
      _ = 2 * Real.sqrt 2 / Real.sqrt M := by ring
  have hpiece2 : Real.sqrt L * ∫ s in δ..h, f s ≤ Real.sqrt 2 / Real.sqrt M := by
    rcases eq_or_lt_of_le hδ_le_h with hδeq | hδlt
    · rw [hδeq, intervalIntegral.integral_same, mul_zero]; positivity
    · have hδ_val : δ = 1 / M := by
        dsimp only [δ] at hδlt ⊢
        have hlt : 1 / M < h := by by_contra hc; push Not at hc; exact hδlt.ne (min_eq_left hc)
        exact min_eq_right hlt.le
      have hint_exp : ∫ s in δ..h, Real.exp (-M * s) ≤ 1 / M := by
        have hd : ∀ s ∈ uIcc δ h,
            HasDerivAt (fun t : ℝ ↦ -Real.exp (-M * t) / M) (Real.exp (-M * s)) s := fun s _ ↦ by
          refine (((hasDerivAt_id s).const_mul (-M)).exp.neg.div_const M).congr_deriv ?_
          simp only [id_eq]; field_simp [hM.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
        have he1 : Real.exp (-M * δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos])
        have he2 : 0 ≤ Real.exp (-M * h) := (Real.exp_pos _).le
        rw [show -Real.exp (-M * h) / M - -Real.exp (-M * δ) / M =
          (Real.exp (-M * δ) - Real.exp (-M * h)) / M by ring]
        exact div_le_div_of_nonneg_right (by linarith) hM.le
      have hint2 : ∫ s in δ..h, f s ≤
          (Real.sqrt 2 * Real.sqrt M / Real.sqrt L) * ∫ s in δ..h, Real.exp (-M * s) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hδ_le_h, intervalIntegral.integral_of_le hδ_le_h]
        refine setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_h).mp hfδh)
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_h).mp
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
            ).const_mul _)
          measurableSet_Ioc fun s hs ↦ ?_
        have hs_inv : (Real.sqrt s)⁻¹ ≤ Real.sqrt M := by
          have hge : 1 / Real.sqrt M ≤ Real.sqrt s := by
            rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
            exact Real.sqrt_le_sqrt (by linarith [hs.1, hδ_val])
          rw [← inv_inv (Real.sqrt M)]
          exact inv_anti₀ (inv_pos.mpr (Real.sqrt_pos.mpr hM)) (by simpa [one_div] using hge)
        have hLs : (Real.sqrt (L - s))⁻¹ ≤ Real.sqrt 2 / Real.sqrt L := by
          rw [← hinv_h]
          exact inv_anti₀ (Real.sqrt_pos.mpr hh) (Real.sqrt_le_sqrt (by linarith [hs.2]))
        rw [show f s = ((Real.sqrt (L - s))⁻¹ * (Real.sqrt s)⁻¹) * Real.exp (-M * s) by
          dsimp only [f]; rw [div_eq_mul_inv, mul_inv]; ring]
        have hprod := mul_le_mul hLs hs_inv (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-M * s)).le
        have hre : Real.sqrt 2 / Real.sqrt L * Real.sqrt M * Real.exp (-M * s) =
            Real.sqrt 2 * Real.sqrt M / Real.sqrt L * Real.exp (-M * s) := by ring
        linarith
      have hmul1 := mul_le_mul_of_nonneg_left hint2 (Real.sqrt_nonneg L)
      have hmul2 := mul_le_mul_of_nonneg_left hint_exp (by positivity :
        0 ≤ Real.sqrt 2 * Real.sqrt M)
      have hs1 : Real.sqrt L * ((Real.sqrt 2 * Real.sqrt M / Real.sqrt L) *
          ∫ s in δ..h, Real.exp (-M * s)) =
          (Real.sqrt 2 * Real.sqrt M) * ∫ s in δ..h, Real.exp (-M * s) := by field_simp [hL_ne]
      have hs2 : Real.sqrt 2 * Real.sqrt M * (1 / M) = Real.sqrt 2 / Real.sqrt M := by
        have hMsq : M = Real.sqrt M ^ 2 := (Real.sq_sqrt hM.le).symm
        calc Real.sqrt 2 * Real.sqrt M * (1 / M)
            = Real.sqrt 2 * Real.sqrt M * (1 / Real.sqrt M ^ 2) := by rw [← hMsq]
          _ = Real.sqrt 2 / Real.sqrt M := by field_simp [hM_ne]
      linarith
  have hpiece3 : Real.sqrt L * ∫ s in h..L, f s ≤ 2 * Real.sqrt 2 / Real.sqrt M := by
    have hint3 : ∫ s in h..L, f s ≤
        (Real.exp (-M * h) * (Real.sqrt 2 / Real.sqrt L)) * (2 * Real.sqrt (L - h)) := by
      rw [← integral_inv_sqrt_sub_right hh_le, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hh_le, intervalIntegral.integral_of_le hh_le]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_le).mp hfhL)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_le).mp
          (intervalIntegrable_inv_sqrt_sub_right hh_le)).const_mul _)
        measurableSet_Ioc fun s hs ↦ ?_
      have he : Real.exp (-M * s) ≤ Real.exp (-M * h) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1])
      have hs_inv : (Real.sqrt s)⁻¹ ≤ Real.sqrt 2 / Real.sqrt L := by
        rw [← hinv_h]; exact inv_anti₀ (Real.sqrt_pos.mpr hh) (Real.sqrt_le_sqrt hs.1.le)
      rw [show f s = (Real.exp (-M * s) * (Real.sqrt s)⁻¹) * (Real.sqrt (L - s))⁻¹ by
        dsimp only [f]; rw [div_eq_mul_inv, mul_inv]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul he hs_inv (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [show L - h = h by linarith] at hint3
    have hmul := mul_le_mul_of_nonneg_left hint3 (Real.sqrt_nonneg L)
    rw [show Real.sqrt L * (Real.exp (-M * h) * (Real.sqrt 2 / Real.sqrt L) * (2 * Real.sqrt h)) =
      2 * Real.sqrt 2 * (Real.exp (-M * h) * Real.sqrt h) by field_simp [hL_ne]] at hmul
    have hexp_sqrt : Real.exp (-M * h) * Real.sqrt h ≤ 1 / Real.sqrt M := by
      have hsqrt_le : Real.sqrt (M * h) ≤ Real.exp (M * h) := by
        have h1 : Real.sqrt (M * h) ≤ M * h + 1 := by
          have hsq : 0 ≤ (Real.sqrt (M * h) - 1) ^ 2 := sq_nonneg _
          rw [sub_sq, Real.sq_sqrt (by positivity)] at hsq; nlinarith [Real.sqrt_nonneg (M * h)]
        exact h1.trans (Real.add_one_le_exp (M * h))
      have hprod : Real.exp (-M * h) * Real.sqrt (M * h) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos (-M * h)).le
        rwa [← Real.exp_add, show -M * h + M * h = 0 by ring, Real.exp_zero] at h1
      rw [Real.sqrt_mul hM.le] at hprod; rw [le_div_iff₀ (Real.sqrt_pos.mpr hM)]; linarith
    calc Real.sqrt L * ∫ s in h..L, f s
        ≤ 2 * Real.sqrt 2 * (Real.exp (-M * h) * Real.sqrt h) := hmul
      _ ≤ 2 * Real.sqrt 2 * (1 / Real.sqrt M) := mul_le_mul_of_nonneg_left hexp_sqrt (by positivity)
      _ = 2 * Real.sqrt 2 / Real.sqrt M := by ring
  have h5sqrt2 : 5 * Real.sqrt 2 ≤ 8 := by
    have hsq : (5 * Real.sqrt 2) ^ 2 ≤ (8 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hcomb : 2 * Real.sqrt 2 / Real.sqrt M + Real.sqrt 2 / Real.sqrt M +
      2 * Real.sqrt 2 / Real.sqrt M ≤ 8 / Real.sqrt M := by
    rw [show 2 * Real.sqrt 2 / Real.sqrt M + Real.sqrt 2 / Real.sqrt M +
        2 * Real.sqrt 2 / Real.sqrt M = (5 * Real.sqrt 2) / Real.sqrt M by ring]
    exact div_le_div_of_nonneg_right h5sqrt2 (Real.sqrt_nonneg M)
  rw [hsplit, mul_add, mul_add]; linarith

/-- Interval integrability of `(√(t' - s) √(s - t₀))⁻¹` on `[t₀, t']` for `t₀ < t'`. -/
theorem intervalIntegrable_inv_sqrt_mul_sqrt {t₀ t' : ℝ} (ht : t₀ < t') :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt (t' - s) * Real.sqrt (s - t₀))⁻¹)
      volume t₀ t' := by
  have h1 := (intervalIntegrable_exp_div_sqrt_mul_sqrt (L := t' - t₀) (M := 0)
    (sub_pos.mpr ht)).comp_sub_right t₀
  have heq : (fun s : ℝ ↦ Real.exp (-0 * (s - t₀)) /
        (Real.sqrt (s - t₀) * Real.sqrt (t' - t₀ - (s - t₀)))) =
      fun s : ℝ ↦ (Real.sqrt (t' - s) * Real.sqrt (s - t₀))⁻¹ := funext fun s ↦ by
    rw [neg_zero, zero_mul, Real.exp_zero, one_div,
      show t' - t₀ - (s - t₀) = t' - s by ring, mul_comm]
  rw [heq] at h1; simpa only [zero_add, sub_add_cancel] using h1

/-- Beta-type bound `∫_{t₀}^{t'} (√(t' - s) √(s - t₀))⁻¹ ds ≤ 4` for `t₀ < t'`. -/
theorem integral_inv_sqrt_mul_sqrt_le {t₀ t' : ℝ} (ht : t₀ < t') :
    ∫ s in t₀..t', (Real.sqrt (t' - s) * Real.sqrt (s - t₀))⁻¹ ≤ 4 := by
  set m : ℝ := (t₀ + t') / 2
  have htm1 : t₀ ≤ m := by dsimp only [m]; linarith
  have htm2 : m ≤ t' := by dsimp only [m]; linarith
  have hhalf : 0 < (t' - t₀) / 2 := half_pos (sub_pos.mpr ht)
  have hne : Real.sqrt ((t' - t₀) / 2) ≠ 0 := (Real.sqrt_pos.mpr hhalf).ne'
  have hval : (Real.sqrt ((t' - t₀) / 2))⁻¹ * (2 * Real.sqrt ((t' - t₀) / 2)) = 2 := by
    field_simp [hne]
  set g : ℝ → ℝ := fun s ↦ (Real.sqrt (t' - s) * Real.sqrt (s - t₀))⁻¹
  have hg := intervalIntegrable_inv_sqrt_mul_sqrt ht
  have hg1 : IntervalIntegrable g volume t₀ m :=
    hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl ⟨htm1, htm2⟩)))
  have hg2 : IntervalIntegrable g volume m t' :=
    hg.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨htm1, htm2⟩)) right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
  have h1 : ∫ s in t₀..m, g s ≤ 2 := by
    have hle : ∫ s in t₀..m, g s ≤ (Real.sqrt ((t' - t₀) / 2))⁻¹ * (2 * Real.sqrt (m - t₀)) := by
      rw [← integral_inv_sqrt_sub_left htm1, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le htm1, intervalIntegral.integral_of_le htm1]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le htm1).mp hg1)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le htm1).mp
          (intervalIntegrable_inv_sqrt_sub_left htm1)).const_mul _)
        measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [g]; rw [mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact inv_anti₀ (Real.sqrt_pos.mpr hhalf)
        (Real.sqrt_le_sqrt (by dsimp only [m] at hs; linarith [hs.2]))
    rw [show m - t₀ = (t' - t₀) / 2 by dsimp only [m]; ring] at hle; linarith
  have h2 : ∫ s in m..t', g s ≤ 2 := by
    have hle : ∫ s in m..t', g s ≤ (Real.sqrt ((t' - t₀) / 2))⁻¹ * (2 * Real.sqrt (t' - m)) := by
      rw [← integral_inv_sqrt_sub_right htm2, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le htm2, intervalIntegral.integral_of_le htm2]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le htm2).mp hg2)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le htm2).mp
          (intervalIntegrable_inv_sqrt_sub_right htm2)).const_mul _)
        measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [g]; rw [mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact inv_anti₀ (Real.sqrt_pos.mpr hhalf)
        (Real.sqrt_le_sqrt (by dsimp only [m] at hs; linarith [hs.1]))
    rw [show t' - m = (t' - t₀) / 2 by dsimp only [m]; ring] at hle; linarith
  linarith

end VolterraKernel

end

end PaperLib.Analysis.ParabolicCauchyRegularity
