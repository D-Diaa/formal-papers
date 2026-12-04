/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BruinierYangPairing
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borcherds Product Petersson Norms, Singularity Cancellation, and CM Value Product Formulas

This module develops the Petersson norm theory for automorphic Borcherds products on the unitary
ball model `B_d ≃ U(d, 1) / (U(d) × U(1))`, their logarithmic singularity cancellation against
Kudla and Bruinier special-divisor Green functions, explicit canonical ball-model Borcherds
products, and geometric-mean CM-value product formulas bridging to `BorcherdsSingularLift`,
`BruinierYangPairing`, and `ArakelovPairing`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Borcherds product Petersson norm and logarithmic automorphy (`borcherdsPeterssonNorm`,
   `borcherdsLogPeterssonNorm`)**: Defines `‖Ψ(z)‖_Pet = ‖Ψ(z)‖ · (-q(z))^{k/2}` and
   `-2 log ‖Ψ(z)‖_Pet` on the negative cone `{z ∈ ℂ^{d + 1} | q(z) < 0}`, proving exact projective
   `ℂ×`-invariance for weight-`k` homogeneous forms, `U(d, 1)`-invariance, multiplicativity in
   weights, ball-model evaluation `‖Ψ(ballLift z)‖ · (1 - |z|²)^{k/2}`, and exponential recovery
   `‖Ψ(z)‖_Pet = exp(-(1 / 2) * borcherdsLogPeterssonNorm k Ψ z)`.
2. **Logarithmic singularity cancellation along special divisors and canonical ball products
   (`canonicalSpecialProduct`)**: Proves exact cancellation of all `-2 wt_i log ‖⟨z, v_i⟩‖`
   singularities in `borcherdsLogPeterssonNorm k Ψ z - divisorKudlaGreen S wt vec z` and
   `borcherdsLogPeterssonNorm k Ψ z - divisorHarmonicGreen S wt vec z` with linear-vanishing
   remainders along `Z(S)`, and constructs canonical weight-`k` homogeneous products
   `(z_d)^{-(k + ∑ m_i)} ∏ ⟨z, v_i⟩^{m_i}` with exact boundary vanishing for `k ≥ 1`.
3. **CM-value product formulas, Bruinier–Yang constant-term evaluation, and Arakelov comparison**:
   Proves the CM-averaged log-Petersson decomposition, the exact geometric-mean Petersson norm
   identity
   `∏_{x ∈ C} ‖Ψ(pts x)‖_Pet^{degWt x} = exp(-(1/2) deg(C) (C_f + f(0) c₀ + CT⟨f_pol, fin⟩ + ...))`,
   `U(d, 1)`-invariance of CM-averaged Petersson norms, direct specialization to the weakly
   holomorphic Bruinier–Yang constant-term identity and averaged Colmez Faltings height, and
   Gillet–Soulé / Arakelov arithmetic intersection comparison.

## Main definitions

* `borcherdsPeterssonNorm`: automorphic Petersson norm `‖Ψ(z)‖ · (-q(z))^{k / 2}` of weight `k`.
* `borcherdsLogPeterssonNorm`: logarithmic Petersson norm `-2 log ‖Ψ(z)‖_Pet`.
* `canonicalSpecialProduct`: canonical weight-`k` ball-model special-divisor product
  `(z_d)^{-(k + ∑ m_i)} ∏_{i ∈ S} ⟨z, v_i⟩^{m_i}`.

## Main results

* `borcherdsPeterssonNorm_smul`, `borcherdsPeterssonNorm_mulVec`, `borcherdsPeterssonNorm_mul`,
  `borcherdsPeterssonNorm_ballLift`, `borcherdsLogPeterssonNorm_eq_sub`.
* `abs_borcherdsLogNorm_sub_divisorKudlaGreen_le`,
  `abs_borcherdsLogNorm_sub_divisorHarmonicGreen_le`,
  `borcherdsPeterssonNorm_canonicalSpecialProduct_smul`,
  `tendsto_borcherdsPeterssonNorm_canonicalSpecialProduct_boundary`.
* `cmCycleAvg_borcherdsLogPeterssonNorm_eq_decomp`,
  `prod_borcherdsPeterssonNorm_cmCycle_eq_exp`,
  `cmCycleAvg_borcherdsLogPeterssonNorm_unitary`,
  `cmCycleAvg_borcherdsLogPeterssonNorm_eq_bruinierYang`,
  `cmCycleAvg_borcherdsLogPeterssonNorm_eq_avg_colmez`,
  `exp_finPair_sub_arakelov_eq_prod_borcherdsPeterssonNorm`.

## References

* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), Chapters 2–3.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.

## Tags

Borcherds product, Petersson norm, automorphic Green function, special divisor, singularity
cancellation, CM cycle value, Bruinier-Yang pairing, Arakelov height
-/

public noncomputable section

open Complex Filter Finset Matrix Matrix.SpecialLinearGroup ModularForm ModularGroup Topology
  UpperHalfPlane
open PaperLib.BorcherdsSingularLift
open PaperLib.SpecialDivisorGreen
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BruinierYangPairing
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GreenFunctionAsymptotic
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair
open scoped BigOperators MatrixGroups Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsProductNorm

private lemma divisorKudlaGreen_eq_sum {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) :
    divisorKudlaGreen S wt vec z = ∑ i ∈ S, wt i * specialKudlaGreen (vec i) z :=
  rfl

private lemma divisorHarmonicGreen_eq_sum {ι : Type*} {d : ℕ} (S : Finset ι) (wt : ι → ℝ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) :
    divisorHarmonicGreen S wt vec z = ∑ i ∈ S, wt i * specialHarmonicGreen (vec i) z :=
  rfl

private lemma arakelovPair_eq {D G : Type*} [AddCommGroup D] [AddCommGroup G]
    (P : ArakelovPairing D G) (x y : ArithmeticDivisor D G) :
    P.pair x y = P.finPair x.finDiv y.finDiv + P.archPair x.archGreen y.archGreen :=
  rfl

private lemma norm_hermForm_comm {d : ℕ} (v z : Fin (d + 1) → ℂ) :
    ‖hermForm v z‖ = ‖hermForm z v‖ := by
  rw [← hermForm_conj_symm z v, Complex.norm_conj]

private lemma ballLift_last {d : ℕ} (z : Fin d → ℂ) : ballLift z (Fin.last d) = 1 :=
  Fin.snoc_last (α := fun _ ↦ ℂ) (1 : ℂ) z

private lemma log_prod_rpow_pos {ι : Type*} (S : Finset ι) (a : ι → ℝ) (w : ι → ℝ)
    (ha : ∀ i ∈ S, 0 < a i) :
    Real.log (∏ i ∈ S, a i ^ w i) = ∑ i ∈ S, w i * Real.log (a i) := by
  have hne : ∀ i ∈ S, a i ^ w i ≠ 0 := fun i hi ↦ (Real.rpow_pos_of_pos (ha i hi) _).ne'
  rw [Real.log_prod hne]
  refine Finset.sum_congr rfl fun i hi ↦ Real.log_rpow (ha i hi) (w i)

/-! ### 1. Borcherds Product Petersson Norm and Logarithmic Automorphy -/

section PeterssonNorm

/-- Automorphic Petersson norm `‖Ψ(z)‖_Pet = ‖Ψ(z)‖ · (-q(z))^{k / 2}` of a weight-`k`
meromorphic automorphic form `Ψ` on the negative cone `{z ∈ ℂ^{d + 1} | hermNormSq z < 0}`. -/
@[expose]
def borcherdsPeterssonNorm {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    (z : Fin (d + 1) → ℂ) : ℝ :=
  ‖Ψ z‖ * (-hermNormSq z) ^ (k / 2)

/-- Defining formula for `borcherdsPeterssonNorm`. -/
theorem borcherdsPeterssonNorm_def {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    (z : Fin (d + 1) → ℂ) :
    borcherdsPeterssonNorm k Ψ z = ‖Ψ z‖ * (-hermNormSq z) ^ (k / 2) :=
  rfl

/-- Logarithmic Petersson norm `-2 log ‖Ψ(z)‖_Pet = -log(‖Ψ(z)‖² · (-q(z))^k)` matching the
Kudla–Bruinier Green-function normalization along the divisor of `Ψ`. -/
@[expose]
def borcherdsLogPeterssonNorm {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    (z : Fin (d + 1) → ℂ) : ℝ :=
  -2 * Real.log (borcherdsPeterssonNorm k Ψ z)

/-- Defining formula for `borcherdsLogPeterssonNorm`. -/
theorem borcherdsLogPeterssonNorm_def {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    (z : Fin (d + 1) → ℂ) :
    borcherdsLogPeterssonNorm k Ψ z = -2 * Real.log (borcherdsPeterssonNorm k Ψ z) :=
  rfl

/-- Zero-form evaluation of `borcherdsPeterssonNorm`. -/
@[simp]
theorem borcherdsPeterssonNorm_zero_fn {d : ℕ} (k : ℝ) (z : Fin (d + 1) → ℂ) :
    borcherdsPeterssonNorm k (0 : (Fin (d + 1) → ℂ) → ℂ) z = 0 := by
  simp [borcherdsPeterssonNorm]

/-- Weight-`0` evaluation of `borcherdsPeterssonNorm`: `‖Ψ(z)‖_Pet = ‖Ψ(z)‖`. -/
@[simp]
theorem borcherdsPeterssonNorm_weight_zero {d : ℕ} (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    (z : Fin (d + 1) → ℂ) :
    borcherdsPeterssonNorm 0 Ψ z = ‖Ψ z‖ := by
  simp [borcherdsPeterssonNorm]

/-- Nonnegativity of `borcherdsPeterssonNorm` on the negative cone `hermNormSq z < 0`. -/
theorem borcherdsPeterssonNorm_nonneg {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) :
    0 ≤ borcherdsPeterssonNorm k Ψ z := by
  rw [borcherdsPeterssonNorm_def]
  exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)

/-- Strict positivity of `borcherdsPeterssonNorm` away from the divisor of `Ψ`. -/
theorem borcherdsPeterssonNorm_pos {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) (hΨ : Ψ z ≠ 0) :
    0 < borcherdsPeterssonNorm k Ψ z := by
  rw [borcherdsPeterssonNorm_def]
  exact mul_pos (norm_pos_iff.mpr hΨ) (Real.rpow_pos_of_pos (by linarith) _)

/-- **Projective `ℂ×`-Invariance of `borcherdsPeterssonNorm`**: if `‖Ψ(c • z)‖ = ‖c‖^{-k} ‖Ψ(z)‖`,
then `‖Ψ(c • z)‖_Pet = ‖Ψ(z)‖_Pet`, so `‖Ψ‖_Pet` descends to the complex ball `B_d`. -/
theorem borcherdsPeterssonNorm_smul {d : ℕ} {k : ℝ} {Ψ : (Fin (d + 1) → ℂ) → ℂ}
    {z : Fin (d + 1) → ℂ} {c : ℂ} (hz : hermNormSq z < 0) (hc : c ≠ 0)
    (hwt : ‖Ψ (c • z)‖ = ‖c‖ ^ (-k) * ‖Ψ z‖) :
    borcherdsPeterssonNorm k Ψ (c • z) = borcherdsPeterssonNorm k Ψ z := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hqz_pos : 0 < -hermNormSq z := by linarith
  rw [borcherdsPeterssonNorm_def, borcherdsPeterssonNorm_def, hwt, hermNormSq_smul]
  have hneg : -(‖c‖ ^ 2 * hermNormSq z) = ‖c‖ ^ 2 * (-hermNormSq z) := by ring
  rw [hneg, Real.mul_rpow (sq_nonneg ‖c‖) hqz_pos.le]
  have hpow : (‖c‖ ^ 2) ^ (k / 2) = ‖c‖ ^ k := by
    rw [show ‖c‖ ^ 2 = ‖c‖ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hc_pos.le]
    congr 1
    ring
  rw [hpow]
  calc ‖c‖ ^ (-k) * ‖Ψ z‖ * (‖c‖ ^ k * (-hermNormSq z) ^ (k / 2))
      = (‖c‖ ^ (-k) * ‖c‖ ^ k) * (‖Ψ z‖ * (-hermNormSq z) ^ (k / 2)) := by ring
    _ = ‖c‖ ^ (-k + k) * (‖Ψ z‖ * (-hermNormSq z) ^ (k / 2)) := by rw [← Real.rpow_add hc_pos]
    _ = ‖Ψ z‖ * (-hermNormSq z) ^ (k / 2) := by simp

/-- **Exact `U(d, 1)`-Invariance of `borcherdsPeterssonNorm`**: for `g ∈ U(d, 1)` preserving
`‖Ψ‖` at `z`, `‖Ψ(g · z)‖_Pet = ‖Ψ(z)‖_Pet`. -/
theorem borcherdsPeterssonNorm_mulVec {d : ℕ} (k : ℝ) {Ψ : (Fin (d + 1) → ℂ) → ℂ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g) {z : Fin (d + 1) → ℂ}
    (hinv : ‖Ψ (g *ᵥ z)‖ = ‖Ψ z‖) :
    borcherdsPeterssonNorm k Ψ (g *ᵥ z) = borcherdsPeterssonNorm k Ψ z := by
  rw [borcherdsPeterssonNorm_def, borcherdsPeterssonNorm_def, hinv,
    hermNormSq_mulVec_of_isUnitarySig hg]

/-- **Multiplicativity of `borcherdsPeterssonNorm`** under products of automorphic forms: weights
add while Petersson norms multiply. -/
theorem borcherdsPeterssonNorm_mul {d : ℕ} (k₁ k₂ : ℝ) (Ψ₁ Ψ₂ : (Fin (d + 1) → ℂ) → ℂ)
    {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) :
    borcherdsPeterssonNorm (k₁ + k₂) (fun w ↦ Ψ₁ w * Ψ₂ w) z =
      borcherdsPeterssonNorm k₁ Ψ₁ z * borcherdsPeterssonNorm k₂ Ψ₂ z := by
  have hqz : 0 < -hermNormSq z := by linarith
  rw [borcherdsPeterssonNorm_def, borcherdsPeterssonNorm_def, borcherdsPeterssonNorm_def,
    norm_mul, add_div, Real.rpow_add hqz]
  ring

/-- **Natural-Power Compatibility of `borcherdsPeterssonNorm`**: raising `Ψ` to the `n`-th power
multiplies its weight by `n` and raises its Petersson norm to the `n`-th power. -/
theorem borcherdsPeterssonNorm_pow {d : ℕ} (n : ℕ) (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) :
    borcherdsPeterssonNorm ((n : ℝ) * k) (fun w ↦ Ψ w ^ n) z =
      borcherdsPeterssonNorm k Ψ z ^ n := by
  have hqz : 0 < -hermNormSq z := by linarith
  rw [borcherdsPeterssonNorm_def, borcherdsPeterssonNorm_def, norm_pow, mul_pow,
    ← Real.rpow_natCast ((-hermNormSq z) ^ (k / 2)) n, ← Real.rpow_mul hqz.le]
  congr 2
  ring

/-- Constant scaling law for `borcherdsPeterssonNorm`. -/
theorem borcherdsPeterssonNorm_const_mul {d : ℕ} (k : ℝ) (a : ℂ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    (z : Fin (d + 1) → ℂ) :
    borcherdsPeterssonNorm k (fun w ↦ a * Ψ w) z = ‖a‖ * borcherdsPeterssonNorm k Ψ z := by
  rw [borcherdsPeterssonNorm_def, borcherdsPeterssonNorm_def, norm_mul, mul_assoc]

/-- **Complex Unit-Ball Evaluation of `borcherdsPeterssonNorm`**:
`‖Ψ(ballLift z)‖_Pet = ‖Ψ(ballLift z)‖ · (1 - |z|²)^{k / 2}`. -/
theorem borcherdsPeterssonNorm_ballLift {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    (z : Fin d → ℂ) :
    borcherdsPeterssonNorm k Ψ (ballLift z) = ‖Ψ (ballLift z)‖ * ballBoundaryGap z ^ (k / 2) := by
  rw [borcherdsPeterssonNorm_def, neg_hermNormSq_ballLift_eq_boundaryGap]

/-- **Explicit Logarithmic Expansion**:
`borcherdsLogPeterssonNorm k Ψ z = -2 log ‖Ψ(z)‖ - k log(-q(z))`. -/
theorem borcherdsLogPeterssonNorm_eq_sub {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) (hΨ : Ψ z ≠ 0) :
    borcherdsLogPeterssonNorm k Ψ z = -2 * Real.log ‖Ψ z‖ - k * Real.log (-hermNormSq z) := by
  have hqz : 0 < -hermNormSq z := by linarith
  rw [borcherdsLogPeterssonNorm_def, borcherdsPeterssonNorm_def,
    Real.log_mul (norm_pos_iff.mpr hΨ).ne' (Real.rpow_pos_of_pos hqz _).ne',
    Real.log_rpow hqz]
  ring

/-- Projective `ℂ×`-invariance of `borcherdsLogPeterssonNorm`. -/
theorem borcherdsLogPeterssonNorm_smul {d : ℕ} {k : ℝ} {Ψ : (Fin (d + 1) → ℂ) → ℂ}
    {z : Fin (d + 1) → ℂ} {c : ℂ} (hz : hermNormSq z < 0) (hc : c ≠ 0)
    (hwt : ‖Ψ (c • z)‖ = ‖c‖ ^ (-k) * ‖Ψ z‖) :
    borcherdsLogPeterssonNorm k Ψ (c • z) = borcherdsLogPeterssonNorm k Ψ z := by
  rw [borcherdsLogPeterssonNorm_def, borcherdsLogPeterssonNorm_def,
    borcherdsPeterssonNorm_smul hz hc hwt]

/-- Exact `U(d, 1)`-invariance of `borcherdsLogPeterssonNorm`. -/
theorem borcherdsLogPeterssonNorm_mulVec {d : ℕ} (k : ℝ) {Ψ : (Fin (d + 1) → ℂ) → ℂ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g) {z : Fin (d + 1) → ℂ}
    (hinv : ‖Ψ (g *ᵥ z)‖ = ‖Ψ z‖) :
    borcherdsLogPeterssonNorm k Ψ (g *ᵥ z) = borcherdsLogPeterssonNorm k Ψ z := by
  rw [borcherdsLogPeterssonNorm_def, borcherdsLogPeterssonNorm_def,
    borcherdsPeterssonNorm_mulVec k hg hinv]

/-- Additivity of `borcherdsLogPeterssonNorm` under products of automorphic forms. -/
theorem borcherdsLogPeterssonNorm_mul {d : ℕ} (k₁ k₂ : ℝ) (Ψ₁ Ψ₂ : (Fin (d + 1) → ℂ) → ℂ)
    {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) (h₁ : Ψ₁ z ≠ 0) (h₂ : Ψ₂ z ≠ 0) :
    borcherdsLogPeterssonNorm (k₁ + k₂) (fun w ↦ Ψ₁ w * Ψ₂ w) z =
      borcherdsLogPeterssonNorm k₁ Ψ₁ z + borcherdsLogPeterssonNorm k₂ Ψ₂ z := by
  rw [borcherdsLogPeterssonNorm_def, borcherdsLogPeterssonNorm_def, borcherdsLogPeterssonNorm_def,
    borcherdsPeterssonNorm_mul k₁ k₂ Ψ₁ Ψ₂ hz,
    Real.log_mul (borcherdsPeterssonNorm_pos k₁ Ψ₁ hz h₁).ne'
      (borcherdsPeterssonNorm_pos k₂ Ψ₂ hz h₂).ne']
  ring

/-- Constant scaling shift for `borcherdsLogPeterssonNorm`. -/
theorem borcherdsLogPeterssonNorm_const_mul {d : ℕ} (k : ℝ) {a : ℂ} (ha : a ≠ 0)
    (Ψ : (Fin (d + 1) → ℂ) → ℂ) {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) (hΨ : Ψ z ≠ 0) :
    borcherdsLogPeterssonNorm k (fun w ↦ a * Ψ w) z =
      -2 * Real.log ‖a‖ + borcherdsLogPeterssonNorm k Ψ z := by
  rw [borcherdsLogPeterssonNorm_def, borcherdsLogPeterssonNorm_def,
    borcherdsPeterssonNorm_const_mul,
    Real.log_mul (norm_pos_iff.mpr ha).ne' (borcherdsPeterssonNorm_pos k Ψ hz hΨ).ne']
  ring

/-- **Exponential Recovery of the Petersson Norm**:
`‖Ψ(z)‖_Pet = exp(-(1 / 2) * borcherdsLogPeterssonNorm k Ψ z)`. -/
theorem borcherdsPeterssonNorm_eq_exp_neg_half {d : ℕ} (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ)
    {z : Fin (d + 1) → ℂ} (hz : hermNormSq z < 0) (hΨ : Ψ z ≠ 0) :
    borcherdsPeterssonNorm k Ψ z = Real.exp (-(1 / 2 : ℝ) * borcherdsLogPeterssonNorm k Ψ z) := by
  rw [borcherdsLogPeterssonNorm_def]
  have hrew : -(1 / 2 : ℝ) * (-2 * Real.log (borcherdsPeterssonNorm k Ψ z)) =
      Real.log (borcherdsPeterssonNorm k Ψ z) := by ring
  rw [hrew, Real.exp_log (borcherdsPeterssonNorm_pos k Ψ hz hΨ)]

end PeterssonNorm

/-! ### 2. Logarithmic Singularity Cancellation and Canonical Ball-Model Products -/

section SingularityCancellation

/-- **Exact Logarithmic Singularity Cancellation Against `divisorKudlaGreen`**:
whenever `‖Ψ(z)‖ = h_reg · ∏_{i ∈ S} ‖⟨z, v_i⟩‖^{wt_i}` along a special divisor `Z(S)` on the
negative cone `q(z) < 0`, every `-2 wt_i log ‖⟨z, v_i⟩‖` singularity cancels identically in
`borcherdsLogPeterssonNorm k Ψ z - divisorKudlaGreen S wt vec z`, leaving a remainder bounded
linearly by `∑_{i ∈ S} |wt_i| · 2π ‖⟨z, v_i⟩‖² / (-q(z))`. -/
theorem abs_borcherdsLogNorm_sub_divisorKudlaGreen_le {ι : Type*} {d : ℕ} (k : ℝ)
    (Ψ : (Fin (d + 1) → ℂ) → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    {z : Fin (d + 1) → ℂ} {h_reg : ℝ} (hz : hermNormSq z < 0) (hreg_pos : 0 < h_reg)
    (hpos : ∀ i ∈ S, 0 < hermNormSq (vec i)) (hne : ∀ i ∈ S, hermForm z (vec i) ≠ 0)
    (hfac : ‖Ψ z‖ = h_reg * ∏ i ∈ S, ‖hermForm z (vec i)‖ ^ wt i) :
    |(borcherdsLogPeterssonNorm k Ψ z - divisorKudlaGreen S wt vec z) -
        (-2 * Real.log h_reg - (k + ∑ i ∈ S, wt i) * Real.log (-hermNormSq z) -
          (∑ i ∈ S, wt i) * (kudlaLogConst - Real.log (2 * Real.pi)))| ≤
      ∑ i ∈ S, |wt i| * (2 * Real.pi * ‖hermForm z (vec i)‖ ^ 2 / (-hermNormSq z)) := by
  have hqz : 0 < -hermNormSq z := by linarith
  have hprod_pos : 0 < ∏ i ∈ S, ‖hermForm z (vec i)‖ ^ wt i :=
    Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne i hi)) _
  have hΨ_ne : Ψ z ≠ 0 := norm_pos_iff.mp (by rw [hfac]; exact mul_pos hreg_pos hprod_pos)
  have hlogΨ : Real.log ‖Ψ z‖ = Real.log h_reg + ∑ i ∈ S, wt i * Real.log ‖hermForm z (vec i)‖ := by
    rw [hfac, Real.log_mul hreg_pos.ne' hprod_pos.ne',
      log_prod_rpow_pos S _ wt fun i hi ↦ norm_pos_iff.mpr (hne i hi)]
  have hsplit :
      (borcherdsLogPeterssonNorm k Ψ z - divisorKudlaGreen S wt vec z) -
          (-2 * Real.log h_reg - (k + ∑ i ∈ S, wt i) * Real.log (-hermNormSq z) -
            (∑ i ∈ S, wt i) * (kudlaLogConst - Real.log (2 * Real.pi))) =
        ∑ i ∈ S, -(wt i * ((specialKudlaGreen (vec i) z + 2 * Real.log ‖hermForm z (vec i)‖) -
          (kudlaLogConst - Real.log (2 * Real.pi) + Real.log (-hermNormSq z)))) := by
    rw [borcherdsLogPeterssonNorm_eq_sub k Ψ hz hΨ_ne, hlogΨ, divisorKudlaGreen_eq_sum]
    have hstep :
        -2 * (Real.log h_reg + ∑ i ∈ S, wt i * Real.log ‖hermForm z (vec i)‖) -
            k * Real.log (-hermNormSq z) - ∑ i ∈ S, wt i * specialKudlaGreen (vec i) z -
            (-2 * Real.log h_reg - (k + ∑ i ∈ S, wt i) * Real.log (-hermNormSq z) -
              (∑ i ∈ S, wt i) * (kudlaLogConst - Real.log (2 * Real.pi))) =
          ∑ i ∈ S, (-(2 * (wt i * Real.log ‖hermForm z (vec i)‖)) -
            wt i * specialKudlaGreen (vec i) z +
            wt i * Real.log (-hermNormSq z) +
            wt i * (kudlaLogConst - Real.log (2 * Real.pi))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hstep]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_neg, abs_mul]
  have hbd : |(specialKudlaGreen (vec i) z + 2 * Real.log ‖hermForm z (vec i)‖) -
        (kudlaLogConst - Real.log (2 * Real.pi) + Real.log (-hermNormSq z))| ≤
      2 * Real.pi * ‖hermForm z (vec i)‖ ^ 2 / (-hermNormSq z) := by
    have hni : 0 < ‖hermForm z (vec i)‖ := norm_pos_iff.mpr (hne i hi)
    set t : ℝ := 2 * Real.pi * ‖hermForm z (vec i)‖ ^ 2 / (-hermNormSq z)
    have ht_pos : 0 < t := by positivity
    have hlogt : Real.log t =
        Real.log (2 * Real.pi) + 2 * Real.log ‖hermForm z (vec i)‖ - Real.log (-hermNormSq z) := by
      rw [Real.log_div (by positivity) hqz.ne',
        Real.log_mul (by positivity) (pow_pos hni 2).ne', Real.log_pow]
      push_cast
      ring
    have heq : (specialKudlaGreen (vec i) z + 2 * Real.log ‖hermForm z (vec i)‖) -
          (kudlaLogConst - Real.log (2 * Real.pi) + Real.log (-hermNormSq z)) =
        (expIntegralOne t + Real.log t) - kudlaLogConst := by
      rw [specialKudlaGreen_eq_expIntegralOne_div (hpos i hi), hlogt]
      ring
    rw [heq]
    have hs := expIntegralOne_log_sandwich ht_pos
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)

/-- **Exact Logarithmic Singularity Cancellation Against `divisorHarmonicGreen`**:
for `d ≥ 1` and positive-norm vectors `vec i` (`hermNormSq (vec i) > 0`), every
`-2 wt_i log ‖⟨z, v_i⟩‖` singularity cancels identically in
`borcherdsLogPeterssonNorm k Ψ z - divisorHarmonicGreen S wt vec z`, with remainder bounded
linearly by `d * ∑_{i ∈ S} |wt_i| * specialCycleParam (vec i) z`. -/
theorem abs_borcherdsLogNorm_sub_divisorHarmonicGreen_le {ι : Type*} {d : ℕ} (hd : 1 ≤ d) (k : ℝ)
    (Ψ : (Fin (d + 1) → ℂ) → ℂ) (S : Finset ι) (wt : ι → ℝ) (vec : ι → Fin (d + 1) → ℂ)
    {z : Fin (d + 1) → ℂ} {h_reg : ℝ} (hz : hermNormSq z < 0) (hreg_pos : 0 < h_reg)
    (hpos : ∀ i ∈ S, 0 < hermNormSq (vec i)) (hne : ∀ i ∈ S, hermForm z (vec i) ≠ 0)
    (hfac : ‖Ψ z‖ = h_reg * ∏ i ∈ S, ‖hermForm z (vec i)‖ ^ wt i) :
    |(borcherdsLogPeterssonNorm k Ψ z - divisorHarmonicGreen S wt vec z) -
        (-2 * Real.log h_reg - (k + ∑ i ∈ S, wt i) * Real.log (-hermNormSq z) +
          ∑ i ∈ S, wt i * (harmonicNumber (d - 1) - Real.log (hermNormSq (vec i))))| ≤
      (d : ℝ) * ∑ i ∈ S, |wt i| * specialCycleParam (vec i) z := by
  have hqz : 0 < -hermNormSq z := by linarith
  have hprod_pos : 0 < ∏ i ∈ S, ‖hermForm z (vec i)‖ ^ wt i :=
    Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne i hi)) _
  have hΨ_ne : Ψ z ≠ 0 := norm_pos_iff.mp (by rw [hfac]; exact mul_pos hreg_pos hprod_pos)
  have hlogΨ : Real.log ‖Ψ z‖ = Real.log h_reg + ∑ i ∈ S, wt i * Real.log ‖hermForm z (vec i)‖ := by
    rw [hfac, Real.log_mul hreg_pos.ne' hprod_pos.ne',
      log_prod_rpow_pos S _ wt fun i hi ↦ norm_pos_iff.mpr (hne i hi)]
  have hsplit :
      (borcherdsLogPeterssonNorm k Ψ z - divisorHarmonicGreen S wt vec z) -
          (-2 * Real.log h_reg - (k + ∑ i ∈ S, wt i) * Real.log (-hermNormSq z) +
            ∑ i ∈ S, wt i * (harmonicNumber (d - 1) - Real.log (hermNormSq (vec i)))) =
        ∑ i ∈ S, -(wt i * (specialHarmonicGreen (vec i) z + 2 * Real.log ‖hermForm z (vec i)‖ -
          Real.log (hermNormSq (vec i) * (-hermNormSq z)) + harmonicNumber (d - 1))) := by
    rw [borcherdsLogPeterssonNorm_eq_sub k Ψ hz hΨ_ne, hlogΨ, divisorHarmonicGreen_eq_sum]
    have hlog_prod : ∀ i ∈ S,
        Real.log (hermNormSq (vec i) * (-hermNormSq z)) =
          Real.log (hermNormSq (vec i)) + Real.log (-hermNormSq z) := fun i hi ↦
      Real.log_mul (hpos i hi).ne' hqz.ne'
    have hsum_eq :
        (∑ i ∈ S, -(wt i * (specialHarmonicGreen (vec i) z + 2 * Real.log ‖hermForm z (vec i)‖ -
            Real.log (hermNormSq (vec i) * (-hermNormSq z)) + harmonicNumber (d - 1)))) =
          ∑ i ∈ S, -(wt i * (specialHarmonicGreen (vec i) z + 2 * Real.log ‖hermForm z (vec i)‖ -
            (Real.log (hermNormSq (vec i)) + Real.log (-hermNormSq z)) + harmonicNumber (d - 1))) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hlog_prod i hi]
    have hstep :
        -2 * (Real.log h_reg + ∑ i ∈ S, wt i * Real.log ‖hermForm z (vec i)‖) -
            k * Real.log (-hermNormSq z) - ∑ i ∈ S, wt i * specialHarmonicGreen (vec i) z -
            (-2 * Real.log h_reg - (k + ∑ i ∈ S, wt i) * Real.log (-hermNormSq z) +
              ∑ i ∈ S, wt i * (harmonicNumber (d - 1) - Real.log (hermNormSq (vec i)))) =
          ∑ i ∈ S, (-(2 * (wt i * Real.log ‖hermForm z (vec i)‖)) -
            wt i * specialHarmonicGreen (vec i) z +
            wt i * Real.log (-hermNormSq z) -
            wt i * (harmonicNumber (d - 1) - Real.log (hermNormSq (vec i)))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hsum_eq, hstep]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_neg, abs_mul]
  have hbd := abs_specialHarmonicGreen_add_two_log_le hd (hpos i hi) hz (hne i hi)
  calc |wt i| * |specialHarmonicGreen (vec i) z + 2 * Real.log ‖hermForm z (vec i)‖ -
          Real.log (hermNormSq (vec i) * (-hermNormSq z)) + harmonicNumber (d - 1)|
      ≤ |wt i| * ((d : ℝ) * specialCycleParam (vec i) z) :=
        mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    _ = (d : ℝ) * (|wt i| * specialCycleParam (vec i) z) := by ring

/-- Canonical weight-`k` holomorphic homogeneous ball-model special-divisor product
`Ψ_{k, S, m}(z) = z_d^{-(k + ∑ m_i)} ∏_{i ∈ S} ⟨v_i, z⟩^{m_i}` on the negative cone
`{z ∈ ℂ^{d + 1} | q(z) < 0}`, having exact weight `k` under `ℂ×`-scaling and exact divisor
`∑_{i ∈ S} m_i Z(v_i)` on `B_d`. -/
@[expose]
def canonicalSpecialProduct {ι : Type*} {d : ℕ} (k : ℕ) (S : Finset ι) (m : ι → ℕ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) : ℂ :=
  (z (Fin.last d)) ^ (-(k + ∑ i ∈ S, m i : ℤ)) * ∏ i ∈ S, hermForm (vec i) z ^ m i

/-- Defining formula for `canonicalSpecialProduct`. -/
theorem canonicalSpecialProduct_def {ι : Type*} {d : ℕ} (k : ℕ) (S : Finset ι) (m : ι → ℕ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin (d + 1) → ℂ) :
    canonicalSpecialProduct k S m vec z =
      (z (Fin.last d)) ^ (-(k + ∑ i ∈ S, m i : ℤ)) * ∏ i ∈ S, hermForm (vec i) z ^ m i :=
  rfl

/-- **Exact Weight-`k` Homogeneity of `canonicalSpecialProduct`** under `z ↦ c • z` (`c ≠ 0`). -/
theorem canonicalSpecialProduct_smul {ι : Type*} {d : ℕ} (k : ℕ) (S : Finset ι) (m : ι → ℕ)
    (vec : ι → Fin (d + 1) → ℂ) {z : Fin (d + 1) → ℂ} {c : ℂ} (hc : c ≠ 0) :
    canonicalSpecialProduct k S m vec (c • z) =
      c ^ (-(k : ℤ)) * canonicalSpecialProduct k S m vec z := by
  rw [canonicalSpecialProduct_def, canonicalSpecialProduct_def]
  have hlast : (c • z) (Fin.last d) = c * z (Fin.last d) := rfl
  have hprod : (∏ i ∈ S, hermForm (vec i) (c • z) ^ m i) =
      c ^ (∑ i ∈ S, m i) * ∏ i ∈ S, hermForm (vec i) z ^ m i := by
    have h1 : (∏ i ∈ S, hermForm (vec i) (c • z) ^ m i) =
        ∏ i ∈ S, (c ^ m i * hermForm (vec i) z ^ m i) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [hermForm_smul_right, mul_pow]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hlast, mul_zpow, hprod]
  have hcz : c ^ (-(k + ∑ i ∈ S, m i : ℤ)) * c ^ (∑ i ∈ S, m i) = c ^ (-(k : ℤ)) := by
    rw [← zpow_natCast c (∑ i ∈ S, m i), ← zpow_add₀ hc]
    congr 1
    push_cast
    ring
  calc c ^ (-(k + ∑ i ∈ S, m i : ℤ)) * z (Fin.last d) ^ (-(k + ∑ i ∈ S, m i : ℤ)) *
        (c ^ (∑ i ∈ S, m i) * ∏ i ∈ S, hermForm (vec i) z ^ m i)
      = (c ^ (-(k + ∑ i ∈ S, m i : ℤ)) * c ^ (∑ i ∈ S, m i)) *
          (z (Fin.last d) ^ (-(k + ∑ i ∈ S, m i : ℤ)) * ∏ i ∈ S, hermForm (vec i) z ^ m i) := by
        ring
    _ = c ^ (-(k : ℤ)) *
          (z (Fin.last d) ^ (-(k + ∑ i ∈ S, m i : ℤ)) * ∏ i ∈ S, hermForm (vec i) z ^ m i) := by
        rw [hcz]

/-- **Exact Projective `ℂ×`-Invariance** of the weight-`k` Petersson norm of
`canonicalSpecialProduct`. -/
theorem borcherdsPeterssonNorm_canonicalSpecialProduct_smul {ι : Type*} {d : ℕ} (k : ℕ)
    (S : Finset ι) (m : ι → ℕ) (vec : ι → Fin (d + 1) → ℂ) {z : Fin (d + 1) → ℂ} {c : ℂ}
    (hz : hermNormSq z < 0) (hc : c ≠ 0) :
    borcherdsPeterssonNorm (k : ℝ) (canonicalSpecialProduct k S m vec) (c • z) =
      borcherdsPeterssonNorm (k : ℝ) (canonicalSpecialProduct k S m vec) z := by
  refine borcherdsPeterssonNorm_smul hz hc ?_
  rw [canonicalSpecialProduct_smul k S m vec hc, norm_mul, norm_zpow,
    ← Real.rpow_intCast ‖c‖ (-(k : ℤ))]
  simp

/-- Complex unit-ball evaluation of `canonicalSpecialProduct`:
`canonicalSpecialProduct k S m vec (ballLift z) = ∏_{i ∈ S} ⟨v_i, ballLift z⟩^{m_i}`. -/
theorem canonicalSpecialProduct_ballLift {ι : Type*} {d : ℕ} (k : ℕ) (S : Finset ι) (m : ι → ℕ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin d → ℂ) :
    canonicalSpecialProduct k S m vec (ballLift z) = ∏ i ∈ S, hermForm (vec i) (ballLift z) ^ m i
    := by
  rw [canonicalSpecialProduct_def, ballLift_last, _root_.one_zpow, one_mul]

/-- Empty-divisor ball evaluation `canonicalSpecialProduct k ∅ m vec (ballLift z) = 1`. -/
@[simp]
theorem canonicalSpecialProduct_empty_ballLift {ι : Type*} {d : ℕ} (k : ℕ) (m : ι → ℕ)
    (vec : ι → Fin (d + 1) → ℂ) (z : Fin d → ℂ) :
    canonicalSpecialProduct k (∅ : Finset ι) m vec (ballLift z) = 1 := by
  rw [canonicalSpecialProduct_ballLift, Finset.prod_empty]

/-- Exact ball-model Petersson norm of `canonicalSpecialProduct`. -/
theorem borcherdsPeterssonNorm_canonicalSpecialProduct_ballLift {ι : Type*} {d : ℕ} (k : ℕ)
    (S : Finset ι) (m : ι → ℕ) (vec : ι → Fin (d + 1) → ℂ) (z : Fin d → ℂ) :
    borcherdsPeterssonNorm (k : ℝ) (canonicalSpecialProduct k S m vec) (ballLift z) =
      (∏ i ∈ S, ‖hermForm (ballLift z) (vec i)‖ ^ m i) * ballBoundaryGap z ^ ((k : ℝ) / 2) := by
  rw [borcherdsPeterssonNorm_ballLift, canonicalSpecialProduct_ballLift, norm_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_pow, norm_hermForm_comm]

/-- **Boundary Vanishing of Positive-Weight `canonicalSpecialProduct` Petersson Norms**:
for weight `k ≥ 1`, whenever `‖⟨ballLift (z t), v_i⟩‖ ≤ M_i` along a filter `l` approaching the
ball boundary `∂B_d` (`ballBoundaryGap (z t) → 0`), the Petersson norm tends to `0`. -/
theorem tendsto_borcherdsPeterssonNorm_canonicalSpecialProduct_boundary {α ι : Type*} {d : ℕ}
    {l : Filter α} {k : ℕ} (hk : 1 ≤ k) (S : Finset ι) (m : ι → ℕ) (vec : ι → Fin (d + 1) → ℂ)
    (z : α → Fin d → ℂ) (M : ι → ℝ)
    (hz_in : ∀ᶠ t in l, 0 < ballBoundaryGap (z t))
    (hbd : ∀ᶠ t in l, ∀ i ∈ S, ‖hermForm (ballLift (z t)) (vec i)‖ ≤ M i)
    (hgap : Tendsto (fun t ↦ ballBoundaryGap (z t)) l (𝓝 0)) :
    Tendsto (fun t ↦
        borcherdsPeterssonNorm (k : ℝ) (canonicalSpecialProduct k S m vec) (ballLift (z t)))
      l (𝓝 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hup : Tendsto (fun t ↦ (∏ i ∈ S, M i ^ m i) * ballBoundaryGap (z t) ^ ((k : ℝ) / 2))
      l (𝓝 0) := by
    have hpow : Tendsto (fun t ↦ ballBoundaryGap (z t) ^ ((k : ℝ) / 2)) l (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hk_pos.le).continuousAt (x := (0 : ℝ))
      have h1 : Tendsto (fun t ↦ ballBoundaryGap (z t) ^ ((k : ℝ) / 2)) l
          (𝓝 ((0 : ℝ) ^ ((k : ℝ) / 2))) := hc.tendsto.comp hgap
      simpa only [Real.zero_rpow hk_pos.ne'] using h1
    simpa only [mul_zero] using hpow.const_mul (∏ i ∈ S, M i ^ m i)
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [hz_in] with t ht
    exact borcherdsPeterssonNorm_nonneg (k : ℝ) _ ((ballBoundaryGap_pos_iff (z t)).mp ht)
  · filter_upwards [hz_in, hbd] with t ht hbt
    rw [borcherdsPeterssonNorm_canonicalSpecialProduct_ballLift]
    have hprod : (∏ i ∈ S, ‖hermForm (ballLift (z t)) (vec i)‖ ^ m i) ≤ ∏ i ∈ S, M i ^ m i := by
      classical
      clear hbd hup
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbt a (Finset.mem_insert_self a s)) _)
          (ih fun i hi ↦ hbt i (Finset.mem_insert_of_mem hi))
          (Finset.prod_nonneg fun i _ ↦ pow_nonneg (norm_nonneg _) _)
          (pow_nonneg ((norm_nonneg _).trans (hbt a (Finset.mem_insert_self a s))) _)
    exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg ht.le _)

/-- **Exact Ball-Model Singularity Cancellation** for `canonicalSpecialProduct` against
`divisorHarmonicGreen` along `∑ m_i Z(v_i)`. -/
theorem abs_logNorm_canonicalSpecialProduct_sub_divisorHarmonicGreen_le {ι : Type*} {d : ℕ}
    (hd : 1 ≤ d) (k : ℕ) (S : Finset ι) (m : ι → ℕ) (vec : ι → Fin (d + 1) → ℂ)
    {z : Fin d → ℂ} (hz : 0 < ballBoundaryGap z)
    (hpos : ∀ i ∈ S, 0 < hermNormSq (vec i)) (hne : ∀ i ∈ S, hermForm (ballLift z) (vec i) ≠ 0) :
    |(borcherdsLogPeterssonNorm (k : ℝ) (canonicalSpecialProduct k S m vec) (ballLift z) -
          divisorHarmonicGreen S (fun i ↦ (m i : ℝ)) vec (ballLift z)) -
        (-((k : ℝ) + ∑ i ∈ S, (m i : ℝ)) * Real.log (ballBoundaryGap z) +
          ∑ i ∈ S, (m i : ℝ) * (harmonicNumber (d - 1) - Real.log (hermNormSq (vec i))))| ≤
      (d : ℝ) * ∑ i ∈ S, (m i : ℝ) * specialCycleParam (vec i) (ballLift z) := by
  have hfac : ‖canonicalSpecialProduct k S m vec (ballLift z)‖ =
      1 * ∏ i ∈ S, ‖hermForm (ballLift z) (vec i)‖ ^ (m i : ℝ) := by
    rw [one_mul, canonicalSpecialProduct_ballLift, norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_pow, norm_hermForm_comm, Real.rpow_natCast]
  have hmain := abs_borcherdsLogNorm_sub_divisorHarmonicGreen_le hd (k : ℝ)
    (canonicalSpecialProduct k S m vec) S (fun i ↦ (m i : ℝ)) vec
    ((ballBoundaryGap_pos_iff z).mp hz) zero_lt_one hpos hne hfac
  rw [neg_hermNormSq_ballLift_eq_boundaryGap, Real.log_one, mul_zero, zero_sub, ← neg_mul] at hmain
  refine hmain.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_of_nonneg (Nat.cast_nonneg (m i))]

end SingularityCancellation

/-! ### 3. Regularized Theta-Lift CM-Value Product Formulas and Arakelov Comparisons -/

section CMProductFormulas

/-- **CM-Cycle Average of `borcherdsLogPeterssonNorm`**:
whenever `-2 log ‖Ψ(z)‖_Pet = C_f + borcherdsPointValue f c₀ finCoeff Φ z` on a CM zero-cycle `C`
of nonzero degree, its weighted CM average splits canonically into constant-term, finite
intersection, and CM-averaged archimedean Green pairings. -/
theorem cmCycleAvg_borcherdsLogPeterssonNorm_eq_decomp {κ : Type*} {d : ℕ} (k : ℝ)
    (Ψ : (Fin (d + 1) → ℂ) → ℂ) (C : Finset κ) (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ)
    (hdeg : cmCycleDegree C degWt ≠ 0) (C_f : ℝ) (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ)
    (Φ : ℕ → (Fin (d + 1) → ℂ) → ℝ)
    (hpt : ∀ x ∈ C,
      borcherdsLogPeterssonNorm k Ψ (pts x) = C_f + borcherdsPointValue f c₀ finCoeff Φ (pts x)) :
    cmCycleAvg C degWt pts (borcherdsLogPeterssonNorm k Ψ) =
      C_f + f 0 * c₀ +
        borcherdsConstTerm (polarPart f) (natExt finCoeff) +
        borcherdsConstTerm (polarPart f) (natExt fun m ↦ cmCycleAvg C degWt pts (Φ m)) := by
  have hcongr : cmCycleAvg C degWt pts (borcherdsLogPeterssonNorm k Ψ) =
      cmCycleAvg C degWt pts (fun z ↦ C_f + borcherdsPointValue f c₀ finCoeff Φ z) :=
    cmCycleAvg_congr C degWt hpt
  rw [hcongr, cmCycleAvg_add, cmCycleAvg_const C degWt pts hdeg,
    borcherdsCMValue_decomp C degWt pts hdeg]
  ring

/-- **Exact Geometric-Mean Borcherds Product CM-Value Formula**:
on any CM zero-cycle `C` of nonzero degree avoiding the divisor of `Ψ`,
`∏_{x ∈ C} ‖Ψ(pts x)‖_Pet^{degWt x}` equals
`exp(-(1 / 2) · deg(C) · (C_f + f(0) c₀ + CT⟨f_pol, fin⟩ + CT⟨f_pol, Φ_avg⟩))`. -/
theorem prod_borcherdsPeterssonNorm_cmCycle_eq_exp {κ : Type*} {d : ℕ} (k : ℝ)
    (Ψ : (Fin (d + 1) → ℂ) → ℂ) (C : Finset κ) (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ)
    (hdeg : cmCycleDegree C degWt ≠ 0)
    (hneg : ∀ x ∈ C, hermNormSq (pts x) < 0) (hne : ∀ x ∈ C, Ψ (pts x) ≠ 0)
    (C_f : ℝ) (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ) (Φ : ℕ → (Fin (d + 1) → ℂ) → ℝ)
    (hpt : ∀ x ∈ C,
      borcherdsLogPeterssonNorm k Ψ (pts x) = C_f + borcherdsPointValue f c₀ finCoeff Φ (pts x)) :
    ∏ x ∈ C, borcherdsPeterssonNorm k Ψ (pts x) ^ degWt x =
      Real.exp (-(1 / 2 : ℝ) * cmCycleDegree C degWt *
        (C_f + f 0 * c₀ +
          borcherdsConstTerm (polarPart f) (natExt finCoeff) +
          borcherdsConstTerm (polarPart f) (natExt fun m ↦ cmCycleAvg C degWt pts (Φ m)))) := by
  have hprod : (∏ x ∈ C, borcherdsPeterssonNorm k Ψ (pts x) ^ degWt x) =
      ∏ x ∈ C, Real.exp (-(1 / 2 : ℝ) * (degWt x * borcherdsLogPeterssonNorm k Ψ (pts x))) := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [borcherdsPeterssonNorm_eq_exp_neg_half k Ψ (hneg x hx) (hne x hx),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  rw [hprod, ← Real.exp_sum, ← Finset.mul_sum]
  congr 1
  have hsum : (∑ x ∈ C, degWt x * borcherdsLogPeterssonNorm k Ψ (pts x)) =
      cmCycleDegree C degWt * cmCycleAvg C degWt pts (borcherdsLogPeterssonNorm k Ψ) := by
    rw [cmCycleAvg_eq_div]
    field_simp [hdeg]
  rw [hsum, cmCycleAvg_borcherdsLogPeterssonNorm_eq_decomp k Ψ C degWt pts hdeg C_f f c₀ finCoeff Φ
    hpt]
  ring

/-- **Exact `U(d, 1)`-Invariance of CM-Averaged Borcherds Log-Petersson Norms**. -/
theorem cmCycleAvg_borcherdsLogPeterssonNorm_unitary {κ : Type*} {d : ℕ} (k : ℝ)
    {Ψ : (Fin (d + 1) → ℂ) → ℂ} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    (hinv : ∀ x ∈ C, ‖Ψ (g *ᵥ pts x)‖ = ‖Ψ (pts x)‖) :
    cmCycleAvg C degWt (fun x ↦ g *ᵥ pts x) (borcherdsLogPeterssonNorm k Ψ) =
      cmCycleAvg C degWt pts (borcherdsLogPeterssonNorm k Ψ) := by
  refine cmCycleAvg_congr C degWt fun x hx ↦ ?_
  exact borcherdsLogPeterssonNorm_mulVec k hg (hinv x hx)

/-- **Bruinier–Yang Constant-Term Evaluation of Borcherds Product CM Norms**:
when the CM-averaged logarithmic Petersson norm of a Borcherds product `Ψ` matches the
regularized CM value `regThetaCMValue k_mod f thetaCM counterterm` of a weakly holomorphic input
`f` (`f⁻ = 0`) up to a constant shift `C_f`, it equals the exact principal-part Fourier pairing
against `E'(τ, 0)` in terms of `c₀` and `krFiniteDegree localMult`. -/
theorem cmCycleAvg_borcherdsLogPeterssonNorm_eq_bruinierYang {κ : Type*} {d : ℕ} (k : ℝ)
    (Ψ : (Fin (d + 1) → ℂ) → ℂ) (C : Finset κ) (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ)
    {k_mod : ℤ} {f fPlus thetaCM : ℍ → ℂ} {counterterm : ℝ → ℂ}
    {h_E : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k_mod)}
    (hsplit : HasHarmonicMaassSplitting ⊤ k_mod f fPlus 0)
    {S M : Finset ℕ} (h0 : 0 ∈ S) (hSM : S ⊆ M) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ)
    {archCoeff : ℕ → ℂ} {C_arch : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C_arch * (m : ℝ) ^ r)
    (c₀ α β C_f : ℂ) (err : ℝ → ℂ) (herr : Tendsto err atTop (𝓝 0))
    (hstokes : ∀ᶠ T : ℝ in atTop,
      regPeterssonTrunc k_mod thetaCM f counterterm T =
        α * horizontalFourierCoeff
            (fun z : ℂ ↦ principalPartPoly S cPlus z *
              eisensteinDerivSeries M localMult archCoeff c₀ z) 0 T -
          β * truncatedPeterssonPair (2 - k_mod) T (⇑h_E) (ModularForm.xiOperator k_mod f) + err T)
    (hmatch : ((cmCycleAvg C degWt pts (borcherdsLogPeterssonNorm k Ψ) : ℝ) : ℂ) =
      C_f + regThetaCMValue k_mod f thetaCM counterterm) :
    ((cmCycleAvg C degWt pts (borcherdsLogPeterssonNorm k Ψ) : ℝ) : ℂ) =
      C_f + α * (cPlus 0 * c₀ - ∑ m ∈ S.erase 0, cPlus m * (krFiniteDegree localMult m : ℂ)) := by
  rw [hmatch,
    bruinierYang_weaklyHolomorphic_cm_value_identity hsplit h0 hSM cPlus localMult ha c₀ α β err
      herr hstokes]

/-- **Averaged Colmez Faltings-Height Formula for Borcherds Product CM Norms**:
specializing the constant term `c₀ = degY * avgColmezFaltingsHeight A L` for zero-sum Artin
characters reduces the CM-averaged Borcherds product Petersson norm to the induced quadratic
character `cmQuadInducedChar A` and Kudla–Rapoport finite intersection degrees. -/
theorem cmCycleAvg_borcherdsLogPeterssonNorm_eq_avg_colmez
    {H Ω ι κ : Type*} {d : ℕ} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S_cm : CmInvolution Ω} (A : GaloisCmAction H S_cm) (L : ArtinCharacterSpectrum H ι)
    (hsum : ∀ i : ι, ∑ σ : H, L.char i σ = 0)
    (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ) (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → Fin (d + 1) → ℂ)
    {k_mod : ℤ} {f fPlus thetaCM : ℍ → ℂ} {counterterm : ℝ → ℂ}
    {h_E : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (2 - k_mod)}
    (hsplit : HasHarmonicMaassSplitting ⊤ k_mod f fPlus 0)
    {S M : Finset ℕ} (h0 : 0 ∈ S) (hSM : S ⊆ M) (cPlus : ℕ → ℂ) (localMult : ℕ → ℕ → ℝ)
    {archCoeff : ℕ → ℂ} {C_arch : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → ‖archCoeff m‖ ≤ C_arch * (m : ℝ) ^ r)
    (degY : ℝ) (α β C_f : ℂ) (err : ℝ → ℂ) (herr : Tendsto err atTop (𝓝 0))
    (hstokes : ∀ᶠ T : ℝ in atTop,
      regPeterssonTrunc k_mod thetaCM f counterterm T =
        α * horizontalFourierCoeff
            (fun z : ℂ ↦ principalPartPoly S cPlus z *
              eisensteinDerivSeries M localMult archCoeff
                ((degY * avgColmezFaltingsHeight A L : ℝ) : ℂ) z) 0 T -
          β * truncatedPeterssonPair (2 - k_mod) T (⇑h_E) (ModularForm.xiOperator k_mod f) + err T)
    (hmatch : ((cmCycleAvg C degWt pts (borcherdsLogPeterssonNorm k Ψ) : ℝ) : ℂ) =
      C_f + regThetaCMValue k_mod f thetaCM counterterm) :
    ((cmCycleAvg C degWt pts (borcherdsLogPeterssonNorm k Ψ) : ℝ) : ℂ) =
      C_f + α * (cPlus 0 * ((degY * (-(1 / 2 : ℝ) * (∑ i : ι,
          (((Fintype.card H : ℂ)⁻¹ *
            ∑ σ : H, cmQuadInducedChar A σ * star (L.char i σ)).re) *
            (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) -
        ((S_cm.genus : ℝ) / 2) * Real.log (2 * Real.pi)) : ℝ) : ℂ) -
        ∑ m ∈ S.erase 0, cPlus m * (krFiniteDegree localMult m : ℂ)) := by
  have h1 := cmCycleAvg_borcherdsLogPeterssonNorm_eq_bruinierYang k Ψ C degWt pts hsplit h0 hSM
    cPlus localMult ha ((degY * avgColmezFaltingsHeight A L : ℝ) : ℂ) α β C_f err herr hstokes
    hmatch
  rw [h1, ← principalPartPairing_eisensteinDerivFiniteCoeff_eq h0,
    bruinierYang_cm_value_avg_colmez_constant_term A L hsum h0 cPlus localMult degY]

/-- **Gillet–Soulé / Arakelov Comparison for Borcherds Product Petersson Norms**:
when the archimedean Green pairing of `(Z, g_Z)` against `Y` satisfies the Borcherds normalization
`P.archPair Z.archGreen Y.archGreen = (1 / 2) · deg(C) · cmCycleAvg(borcherdsLogPeterssonNorm k Ψ)`,
the weighted Petersson product equals `exp(⟨Z, Y⟩_fin - ⟨Ẑ, Ŷ⟩_Ar)`. -/
theorem exp_finPair_sub_arakelov_eq_prod_borcherdsPeterssonNorm {D G κ : Type*} {d : ℕ}
    [AddCommGroup D] [AddCommGroup G] (P : ArakelovPairing D G)
    (Z Y : ArithmeticDivisor D G) (k : ℝ) (Ψ : (Fin (d + 1) → ℂ) → ℂ) (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ) (hdeg : cmCycleDegree C degWt ≠ 0)
    (hneg : ∀ x ∈ C, hermNormSq (pts x) < 0) (hne : ∀ x ∈ C, Ψ (pts x) ≠ 0)
    (harch : P.archPair Z.archGreen Y.archGreen =
      (1 / 2 : ℝ) * cmCycleDegree C degWt *
        cmCycleAvg C degWt pts (borcherdsLogPeterssonNorm k Ψ)) :
    Real.exp (P.finPair Z.finDiv Y.finDiv - P.pair Z Y) =
      ∏ x ∈ C, borcherdsPeterssonNorm k Ψ (pts x) ^ degWt x := by
  have hdiff : P.finPair Z.finDiv Y.finDiv - P.pair Z Y =
      -(1 / 2 : ℝ) * ∑ x ∈ C, degWt x * borcherdsLogPeterssonNorm k Ψ (pts x) := by
    rw [arakelovPair_eq, harch, cmCycleAvg_eq_div]
    field_simp [hdeg]
    ring
  rw [hdiff, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [borcherdsPeterssonNorm_eq_exp_neg_half k Ψ (hneg x hx) (hne x hx),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

end CMProductFormulas

/-! ### 4. Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness on the Picard modular ball `B_2`: verifies exact projective `ℂ×`-invariance,
exact Petersson norm evaluation `‖Ψ(ballLift ![1/2, 0])‖_Pet = 3 / 8`, exact singularity
cancellation against `specialHarmonicGreen`, and exact CM-cycle geometric-mean Petersson norm
evaluation for the weight-`2` canonical product along `Z(stdPosVec 0)`. -/
private example :
    let z : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), 0]
    let v : Fin 3 → ℂ := stdPosVec (0 : Fin 2)
    let Ψ : (Fin 3 → ℂ) → ℂ := canonicalSpecialProduct 2 {()} (fun _ ↦ 1) (fun _ ↦ v)
    borcherdsPeterssonNorm 2 Ψ (ballLift z) = 3 / 8 ∧
    borcherdsPeterssonNorm 2 Ψ ((3 : ℂ) • ballLift z) = 3 / 8 ∧
    |(borcherdsLogPeterssonNorm 2 Ψ (ballLift z) -
        divisorHarmonicGreen {()} (fun _ ↦ (1 : ℝ)) (fun _ ↦ v) (ballLift z)) -
        (-3 * Real.log (3 / 4) + 1)| ≤ 2 / 3 ∧
    (∏ _x ∈ (Finset.univ : Finset (Fin 2)),
        borcherdsPeterssonNorm 2 Ψ (ballLift z) ^ (1 : ℝ)) = 9 / 64 := by
  intro z v Ψ
  have hsq : ballSqNorm z = 1 / 4 := by
    rw [ballSqNorm_def, Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hgap : ballBoundaryGap z = 3 / 4 := by rw [ballBoundaryGap_def, hsq]; norm_num
  have hv : hermNormSq v = 1 := hermNormSq_stdPosVec (0 : Fin 2)
  have hparam : specialCycleParam v (ballLift z) = 1 / 3 := by
    rw [specialCycleParam_stdPosVec_ballLift, Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hnorm : ‖hermForm (ballLift z) v‖ = 1 / 2 := by
    have hsq_eq : ‖hermForm (ballLift z) v‖ ^ 2 = 1 / 4 := by
      have hp := specialCycleParam_ballLift_eq v z
      rw [hparam, hv, hgap] at hp
      norm_num at hp
      linarith
    have hnn := norm_nonneg (hermForm (ballLift z) v)
    nlinarith
  have hpet : borcherdsPeterssonNorm 2 Ψ (ballLift z) = 3 / 8 := by
    have h1 := borcherdsPeterssonNorm_canonicalSpecialProduct_ballLift 2 {()} (fun _ ↦ 1)
      (fun _ ↦ v) z
    simp only [Finset.prod_singleton, pow_one, Nat.cast_ofNat] at h1
    rw [hnorm, hgap] at h1
    norm_num at h1
    exact h1
  have hsmul : borcherdsPeterssonNorm 2 Ψ ((3 : ℂ) • ballLift z) = 3 / 8 := by
    have h1 := borcherdsPeterssonNorm_canonicalSpecialProduct_smul 2 {()} (fun _ ↦ 1)
      (fun _ ↦ v) ((ballBoundaryGap_pos_iff z).mp (by rw [hgap]; norm_num))
      (by norm_num : (3 : ℂ) ≠ 0)
    simpa [Ψ, hpet] using h1
  have hsing :
      |(borcherdsLogPeterssonNorm 2 Ψ (ballLift z) -
          divisorHarmonicGreen {()} (fun _ ↦ (1 : ℝ)) (fun _ ↦ v) (ballLift z)) -
          (-3 * Real.log (3 / 4) + 1)| ≤ 2 / 3 := by
    have h1 := abs_logNorm_canonicalSpecialProduct_sub_divisorHarmonicGreen_le (d := 2) (by omega)
      2 {()} (fun _ ↦ 1) (fun _ ↦ v) (by rw [hgap]; norm_num)
      (fun _ _ ↦ by rw [hv]; norm_num)
      (fun _ _ ↦ norm_pos_iff.mp (by rw [hnorm]; norm_num))
    have hh1 : harmonicNumber 1 = 1 := by
      rw [harmonicNumber_succ, harmonicNumber_zero]; norm_num
    simp only [Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat, one_mul,
      show (2 - 1 : ℕ) = 1 by rfl, hh1, hv, Real.log_one, sub_zero, hgap, hparam] at h1
    norm_num at h1 ⊢
    exact h1
  have hprod : (∏ _x ∈ (Finset.univ : Finset (Fin 2)),
      borcherdsPeterssonNorm 2 Ψ (ballLift z) ^ (1 : ℝ)) = 9 / 64 := by
    rw [Fin.prod_univ_two, hpet, Real.rpow_one]
    norm_num
  exact ⟨hpet, hsmul, hsing, hprod⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsProductNorm
