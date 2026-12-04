/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.CommutatorExponential
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Quartic Zassenhaus Asymptotics and Casas–Murua–Nadinic Recursive Factorization

This module establishes Magnus's degree-4 Zassenhaus asymptotic product expansion (W. Magnus,
*Commun. Pure Appl. Math.* 7 (1954), 649–673) over `ℝ` or `ℂ` and the recursive Zassenhaus
factorization sequence of Casas, Murua, and Nadinic (*Comput. Phys. Commun.* 183 (2012),
2386–2391) in complete real Banach algebras under standard Lean axioms, together with concrete
`2 × 2` real matrix checks.

## Main declarations

* `NormedSpace.isBigO_exp_add_sub_zassenhaus_quartic`: degree-4 Zassenhaus product expansion with
  `O(‖t‖ ^ 5)` remainder over `[RCLike 𝕜]`.
* `NormedSpace.casasR`, `NormedSpace.casasF`, `NormedSpace.casasC`, `NormedSpace.casasRInv`:
  recursive Zassenhaus remainder path, right logarithmic derivative, extracted generators, and
  explicit inverse path, with unfolding API `NormedSpace.casasR_zero`, `NormedSpace.casasR_one`,
  `NormedSpace.casasR_succ`, `NormedSpace.casasF_def`, `NormedSpace.casasC_zero`,
  `NormedSpace.casasC_one`, `NormedSpace.casasC_succ`, `NormedSpace.casasRInv_zero`,
  `NormedSpace.casasRInv_one`, `NormedSpace.casasRInv_succ`.
* `NormedSpace.casasF_zero`, `NormedSpace.casasR_eval_zero`, `NormedSpace.casasR_mul_casasRInv`,
  `NormedSpace.casasRInv_mul_casasR`, `NormedSpace.isUnit_casasR`,
  `NormedSpace.ringInverse_casasR`, `NormedSpace.contDiff_casasR`,
  `NormedSpace.contDiff_casasRInv`, `NormedSpace.contDiff_casasF`,
  `NormedSpace.hasDerivAt_casasR`: base evaluations, global invertibility, `C^∞` smoothness, and
  `Rₙ'(t) = Fₙ(t) * Rₙ(t)`.
* `NormedSpace.casasF_one_eq_suzukiGenerator`, `NormedSpace.hasDerivAt_casasR_succ`,
  `NormedSpace.casasF_succ`, `NormedSpace.casasC_two_eq`: identification of `F₁` with Suzuki's
  generator, derivative step for `R_{n + 1}`, general adjoint recursion for `F_{n + 1}`, and
  `C₂ = -(1/2) [x, y]`.
* `Matrix.zassenhaus_quartic_matrix_witness`,
  `Matrix.casasC_two_single_zero_zero_single_zero_one`: concrete `2 × 2` real matrix checks.
-/

public section

noncomputable section

open Asymptotics Filter NormedSpace Topology
open scoped ContDiff Nat

namespace NormedSpace

/-! ### Degree-4 Zassenhaus asymptotic product expansion -/

section QuarticMulSub

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]

private lemma isBigO_one_of_continuous {f : 𝕜 → A} (hf : Continuous f) :
    f =O[𝓝 (0 : 𝕜)] fun _ ↦ (1 : ℝ) :=
  (hf.tendsto 0).isBigO_one ℝ

private lemma isBigO_mul_sub_mul {f₁ g₁ f₂ g₂ : 𝕜 → A} {r : 𝕜 → ℝ}
    (h₁ : (fun t ↦ f₁ t - g₁ t) =O[𝓝 (0 : 𝕜)] r)
    (h₂ : (fun t ↦ f₂ t - g₂ t) =O[𝓝 (0 : 𝕜)] r)
    (hg₁ : g₁ =O[𝓝 (0 : 𝕜)] fun _ ↦ (1 : ℝ))
    (hf₂ : f₂ =O[𝓝 (0 : 𝕜)] fun _ ↦ (1 : ℝ)) :
    (fun t ↦ f₁ t * f₂ t - g₁ t * g₂ t) =O[𝓝 (0 : 𝕜)] r := by
  have hA : (fun t ↦ (f₁ t - g₁ t) * f₂ t) =O[𝓝 (0 : 𝕜)] r := by simpa using h₁.mul hf₂
  have hB : (fun t ↦ g₁ t * (f₂ t - g₂ t)) =O[𝓝 (0 : 𝕜)] r := by simpa using hg₁.mul h₂
  refine (hA.add hB).congr' (.of_forall fun t ↦ ?_) EventuallyEq.rfl
  simp only [sub_mul, mul_sub]; abel

end QuarticMulSub

section QuarticZassenhaus

section Helpers

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

private def poly4 (a₀ a₁ a₂ a₃ a₄ : A) (t : 𝕜) : A :=
  a₀ + t • a₁ + t ^ 2 • a₂ + t ^ 3 • a₃ + t ^ 4 • a₄

private lemma continuous_poly4 (a₀ a₁ a₂ a₃ a₄ : A) :
    Continuous (poly4 a₀ a₁ a₂ a₃ a₄ : 𝕜 → A) := by
  change Continuous fun t : 𝕜 ↦ a₀ + t • a₁ + t ^ 2 • a₂ + t ^ 3 • a₃ + t ^ 4 • a₄; fun_prop

private lemma isBigO_exp_smul_one [CompleteSpace A] {g : 𝕜 → 𝕜} (hg : Continuous g) (a : A) :
    (fun t : 𝕜 ↦ exp (g t • a)) =O[𝓝 (0 : 𝕜)] fun _ ↦ (1 : ℝ) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  exact ((exp_continuous.comp (hg.smul continuous_const)).tendsto 0).isBigO_one ℝ

private lemma isBigO_smul_const_pow_nhds_zero {m : ℕ} (hm : 5 ≤ m) (w : A) :
    (fun t : 𝕜 ↦ t ^ m • w) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
  refine (isBigO_iff.2 ⟨‖w‖, .of_forall fun t ↦ ?_⟩).trans
    (isBigO_norm_pow_norm_pow_nhds_zero_of_le hm)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg t) m)]
  exact (norm_smul_le (t ^ m) w).trans_eq (by rw [norm_pow, mul_comm])

private lemma isBigO_poly4_mul_sub (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : A) :
    (fun t : 𝕜 ↦ poly4 a₀ a₁ a₂ a₃ a₄ t * poly4 b₀ b₁ b₂ b₃ b₄ t -
      poly4 (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
        (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀)
        (a₀ * b₄ + a₁ * b₃ + a₂ * b₂ + a₃ * b₁ + a₄ * b₀) t)
      =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
  have hsum : (fun t : 𝕜 ↦
      t ^ 5 • (a₁ * b₄ + a₂ * b₃ + a₃ * b₂ + a₄ * b₁) +
      t ^ 6 • (a₂ * b₄ + a₃ * b₃ + a₄ * b₂) +
      t ^ 7 • (a₃ * b₄ + a₄ * b₃) +
      t ^ 8 • (a₄ * b₄)) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 :=
    (((isBigO_smul_const_pow_nhds_zero (𝕜 := 𝕜) (by norm_num) _).add
      (isBigO_smul_const_pow_nhds_zero (𝕜 := 𝕜) (by norm_num) _)).add
      (isBigO_smul_const_pow_nhds_zero (𝕜 := 𝕜) (by norm_num) _)).add
      (isBigO_smul_const_pow_nhds_zero (𝕜 := 𝕜) (by norm_num) _)
  refine hsum.congr' (.of_forall fun t ↦ ?_) EventuallyEq.rfl
  simp only [poly4, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
    ← pow_add]
  abel_nf; module

private lemma isBigO_exp_smul_pow_sub_partialSum [CompleteSpace A] {c : 𝕜} {d N : ℕ}
    (hd : 1 ≤ d) (a : A) :
    (fun t : 𝕜 ↦ exp ((c * t ^ d) • a) -
      ∑ i ∈ Finset.range N, (i !⁻¹ : 𝕜) • ((c * t ^ d) • a) ^ i)
      =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ (d * N) := by
  have hbase : (fun x : A ↦ exp x - ∑ i ∈ Finset.range N, (i !⁻¹ : 𝕜) • x ^ i)
      =O[𝓝 (0 : A)] fun x ↦ ‖x‖ ^ N := by
    refine ((exp_hasFPowerSeriesAt_zero (𝕂 := 𝕜) (𝔸 := A)).isBigO_sub_partialSum_pow N).congr'
      (.of_forall fun x ↦ ?_) (.of_forall fun x ↦ by simp)
    simp only [FormalMultilinearSeries.partialSum, expSeries_apply_eq, zero_add]
  have htend : Tendsto (fun t : 𝕜 ↦ (c * t ^ d) • a) (𝓝 (0 : 𝕜)) (𝓝 (0 : A)) := by
    simpa [Nat.ne_of_gt hd] using
      (show Continuous fun t : 𝕜 ↦ (c * t ^ d) • a by fun_prop).tendsto' 0 0
        (by simp [Nat.ne_of_gt hd])
  have hnorm : (fun t : 𝕜 ↦ ‖(c * t ^ d) • a‖ ^ N) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ (d * N) := by
    refine isBigO_iff.2 ⟨(‖c‖ * ‖a‖) ^ N, .of_forall fun t ↦ ?_⟩
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) N),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg t) (d * N))]
    refine (show ‖(c * t ^ d) • a‖ ^ N ≤ (‖c‖ * ‖t‖ ^ d * ‖a‖) ^ N by
      gcongr; exact (norm_smul_le _ _).trans (by rw [norm_mul, norm_pow])).trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul]; ring
  exact (hbase.comp_tendsto htend).trans hnorm

private lemma isBigO_exp_smul_sub_poly4 [CompleteSpace A] (w : A) :
    (fun t : 𝕜 ↦ exp (t • w) -
      poly4 1 w ((2⁻¹ : 𝕜) • w ^ 2) ((6⁻¹ : 𝕜) • w ^ 3) ((24⁻¹ : 𝕜) • w ^ 4) t)
      =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
  refine (isBigO_exp_smul_pow_sub_partialSum (𝕜 := 𝕜) (c := (1 : 𝕜)) (d := 1) (N := 5)
    le_rfl w).congr' (.of_forall fun t ↦ ?_) EventuallyEq.rfl
  simp only [one_mul, pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, smul_pow, smul_smul, poly4]
  rw [show (0 ! : 𝕜)⁻¹ = 1 by norm_num, show (1 ! : 𝕜)⁻¹ = 1 by norm_num,
    show (2 ! : 𝕜)⁻¹ = 2⁻¹ by norm_num, show (3 ! : 𝕜)⁻¹ = 6⁻¹ by norm_num,
    show (4 ! : 𝕜)⁻¹ = 24⁻¹ by norm_num]
  congr 1; module

private lemma isBigO_exp_smul_pow_sub_one_add [CompleteSpace A] {c : 𝕜} {d : ℕ}
    (hd : 3 ≤ d) (a : A) :
    (fun t : 𝕜 ↦ exp ((c * t ^ d) • a) - (1 + t ^ d • (c • a)))
      =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
  have h := (isBigO_exp_smul_pow_sub_partialSum (𝕜 := 𝕜) (c := c) (d := d) (N := 2)
    (by omega) a).trans
    (isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := 𝕜) (m := d * 2) (n := 5) (by omega))
  refine h.congr' (.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_one,
    show (0 !⁻¹ : 𝕜) = 1 by norm_num, show (1 !⁻¹ : 𝕜) = 1 by norm_num]
  simp only [pow_zero, pow_one, one_smul, one_mul, smul_smul, mul_comm c]

private lemma zassenhaus_coeff_two (x y : A) :
    (2⁻¹ : 𝕜) • x ^ 2 + x * y + (2⁻¹ : 𝕜) • y ^ 2 - (2⁻¹ : 𝕜) • (x * y - y * x) =
      (2⁻¹ : 𝕜) • (x + y) ^ 2 := by
  have h : (2 : 𝕜)⁻¹ • (x ^ 2 + (2 : ℕ) • (x * y) + y ^ 2 - (x * y - y * x)) =
      (2 : 𝕜)⁻¹ • (x + y) ^ 2 := by
    congr 1; simp only [nsmul_eq_mul, Nat.cast_ofNat]; noncomm_ring
  simpa [smul_add, smul_sub, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul] using h

private lemma zassenhaus_coeff_three (x y : A) :
    let c₂ : A := x * y - y * x
    let c₃ : A := (2 : 𝕜) • (y * c₂ - c₂ * y) + (x * c₂ - c₂ * x)
    ((6⁻¹ : 𝕜) • x ^ 3 + (2⁻¹ : 𝕜) • x ^ 2 * y + (2⁻¹ : 𝕜) • x * y ^ 2 + (6⁻¹ : 𝕜) • y ^ 3) -
        (2⁻¹ : 𝕜) • ((x + y) * c₂) + (6⁻¹ : 𝕜) • c₃ =
      (6⁻¹ : 𝕜) • (x + y) ^ 3 := by
  have h : (6 : 𝕜)⁻¹ • (x ^ 3 + (3 : ℕ) • (x ^ 2 * y) + (3 : ℕ) • (x * y ^ 2) + y ^ 3 -
      (3 : ℕ) • ((x + y) * (x * y - y * x)) +
      ((2 : ℕ) • (y * (x * y - y * x) - (x * y - y * x) * y) +
        (x * (x * y - y * x) - (x * y - y * x) * x))) = (6 : 𝕜)⁻¹ • (x + y) ^ 3 := by
    congr 1; simp only [nsmul_eq_mul, Nat.cast_ofNat]; noncomm_ring
  rw [← h]; simp only [smul_add, smul_sub, ← Nat.cast_smul_eq_nsmul 𝕜]
  rw [show (2⁻¹ : 𝕜) = (6⁻¹ : 𝕜) * ((3 : ℕ) : 𝕜) by norm_num,
    show (2 : 𝕜) = ((2 : ℕ) : 𝕜) by norm_num]
  simp only [smul_smul, smul_mul_assoc]

private lemma zassenhaus_coeff_four (x y : A) :
    let c₂ : A := x * y - y * x
    let c₃ : A := (2 : 𝕜) • (y * c₂ - c₂ * y) + (x * c₂ - c₂ * x)
    let c₄ : A := (x * (x * c₂ - c₂ * x) - (x * c₂ - c₂ * x) * x) +
      (3 : 𝕜) • (y * (x * c₂ - c₂ * x) - (x * c₂ - c₂ * x) * y) +
      (3 : 𝕜) • (y * (y * c₂ - c₂ * y) - (y * c₂ - c₂ * y) * y)
    ((24⁻¹ : 𝕜) • x ^ 4 + (6⁻¹ : 𝕜) • x ^ 3 * y + (4⁻¹ : 𝕜) • x ^ 2 * y ^ 2 +
          (6⁻¹ : 𝕜) • x * y ^ 3 + (24⁻¹ : 𝕜) • y ^ 4) -
        (2⁻¹ : 𝕜) • (((2⁻¹ : 𝕜) • x ^ 2 + x * y + (2⁻¹ : 𝕜) • y ^ 2) * c₂) +
        (6⁻¹ : 𝕜) • ((x + y) * c₃) +
        ((8⁻¹ : 𝕜) • c₂ ^ 2 - (24⁻¹ : 𝕜) • c₄) =
      (24⁻¹ : 𝕜) • (x + y) ^ 4 := by
  set c₂ : A := x * y - y * x
  set c₃ : A := (2 : 𝕜) • (y * c₂ - c₂ * y) + (x * c₂ - c₂ * x)
  set c₄ : A := (x * (x * c₂ - c₂ * x) - (x * c₂ - c₂ * x) * x) +
    (3 : 𝕜) • (y * (x * c₂ - c₂ * x) - (x * c₂ - c₂ * x) * y) +
    (3 : 𝕜) • (y * (y * c₂ - c₂ * y) - (y * c₂ - c₂ * y) * y)
  have h_inner : (x ^ 4 + (4 : 𝕜) • (x ^ 3 * y) + (6 : 𝕜) • (x ^ 2 * y ^ 2) +
      (4 : 𝕜) • (x * y ^ 3) + y ^ 4) -
      ((6 : 𝕜) • (x ^ 2 * c₂) + (12 : 𝕜) • (x * y * c₂) + (6 : 𝕜) • (y ^ 2 * c₂)) +
      (4 : 𝕜) • ((x + y) * c₃) + ((3 : 𝕜) • c₂ ^ 2 - c₄) = (x + y) ^ 4 := by
    simp only [c₂, c₃, c₄, Algebra.smul_def, map_ofNat]; noncomm_ring
  rw [← congrArg (fun z : A ↦ (24⁻¹ : 𝕜) • z) h_inner]
  simp only [c₃, c₄, add_mul, mul_add, smul_add, smul_sub, smul_mul_assoc, smul_smul,
    show (24⁻¹ : 𝕜) * 4 = 6⁻¹ by norm_num, show (24⁻¹ : 𝕜) * 6 = 4⁻¹ by norm_num,
    show (24⁻¹ : 𝕜) * 3 = 8⁻¹ by norm_num, show (24⁻¹ : 𝕜) * 12 = 2⁻¹ by norm_num,
    show (2⁻¹ : 𝕜) * 2⁻¹ = 4⁻¹ by norm_num]

end Helpers

/-- **Degree-4 Zassenhaus asymptotic product expansion.** In any complete normed algebra over `ℝ`
or `ℂ`, `exp (t • (x + y))` agrees with
`exp (t • x) * exp (t • y) * exp ((-(t ^ 2 / 2)) • c₂) * exp ((t ^ 3 / 6) • c₃) *`
`exp ((-(t ^ 4 / 24)) • c₄)` up to `O(‖t‖ ^ 5)` as `t → 0`, where `c₂ = [x, y]`,
`c₃ = 2 [y, c₂] + [x, c₂]`, and `c₄ = [x, [x, c₂]] + 3 [y, [x, c₂]] + 3 [y, [y, c₂]]`. -/
theorem isBigO_exp_add_sub_zassenhaus_quartic {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] (x y : A) :
    let c₂ : A := x * y - y * x
    let c₃ : A := (2 : 𝕜) • (y * c₂ - c₂ * y) + (x * c₂ - c₂ * x)
    let c₄ : A := (x * (x * c₂ - c₂ * x) - (x * c₂ - c₂ * x) * x) +
      (3 : 𝕜) • (y * (x * c₂ - c₂ * x) - (x * c₂ - c₂ * x) * y) +
      (3 : 𝕜) • (y * (y * c₂ - c₂ * y) - (y * c₂ - c₂ * y) * y)
    (fun t : 𝕜 ↦ exp (t • (x + y)) -
      exp (t • x) * exp (t • y) * exp ((-(t ^ 2 / 2)) • c₂) * exp ((t ^ 3 / 6) • c₃) *
        exp ((-(t ^ 4 / 24)) • c₄))
      =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
  intro c₂ c₃ c₄
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕜 A
  let P₀ : 𝕜 → A := poly4 1 (x + y) ((2⁻¹ : 𝕜) • (x + y) ^ 2)
    ((6⁻¹ : 𝕜) • (x + y) ^ 3) ((24⁻¹ : 𝕜) • (x + y) ^ 4)
  let P₁ : 𝕜 → A := poly4 1 x ((2⁻¹ : 𝕜) • x ^ 2) ((6⁻¹ : 𝕜) • x ^ 3) ((24⁻¹ : 𝕜) • x ^ 4)
  let P₂ : 𝕜 → A := poly4 1 y ((2⁻¹ : 𝕜) • y ^ 2) ((6⁻¹ : 𝕜) • y ^ 3) ((24⁻¹ : 𝕜) • y ^ 4)
  let P₃ : 𝕜 → A := poly4 1 0 (-(2⁻¹ : 𝕜) • c₂) 0 ((8⁻¹ : 𝕜) • c₂ ^ 2)
  let P₄ : 𝕜 → A := poly4 1 0 0 ((6⁻¹ : 𝕜) • c₃) 0
  let P₅ : 𝕜 → A := poly4 1 0 0 0 (-(24⁻¹ : 𝕜) • c₄)
  have hE₃ : (fun t : 𝕜 ↦ exp ((-(t ^ 2 / 2)) • c₂) - P₃ t) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
    have h := (isBigO_exp_smul_pow_sub_partialSum (𝕜 := 𝕜) (c := -(2⁻¹ : 𝕜)) (d := 2) (N := 3)
      (by norm_num) c₂).trans
      (isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := 𝕜) (m := 6) (n := 5) (by norm_num))
    refine h.congr' (.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (0 !⁻¹ : 𝕜) = 1 by norm_num, show (1 !⁻¹ : 𝕜) = 1 by norm_num,
      show (2 !⁻¹ : 𝕜) = 2⁻¹ by norm_num]
    simp only [pow_zero, pow_one, one_smul, one_mul, smul_pow, smul_smul, P₃, poly4,
      smul_zero, add_zero]
    rw [show -(t ^ 2 / 2) = -2⁻¹ * t ^ 2 by ring,
      show (2⁻¹ : 𝕜) * (-2⁻¹ * t ^ 2) ^ 2 = t ^ 4 * 8⁻¹ by ring,
      show (-2⁻¹ : 𝕜) * t ^ 2 = t ^ 2 * -(2⁻¹ : 𝕜) by ring]
  have hE₄ : (fun t : 𝕜 ↦ exp ((t ^ 3 / 6) • c₃) - P₄ t) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
    refine (isBigO_exp_smul_pow_sub_one_add (𝕜 := 𝕜) (c := (6⁻¹ : 𝕜)) (d := 3) (by norm_num)
      c₃).congr' (.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [show t ^ 3 / 6 = 6⁻¹ * t ^ 3 by ring]; simp [P₄, poly4]
  have hE₅ : (fun t : 𝕜 ↦ exp ((-(t ^ 4 / 24)) • c₄) - P₅ t) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
    refine (isBigO_exp_smul_pow_sub_one_add (𝕜 := 𝕜) (c := -(24⁻¹ : 𝕜)) (d := 4) (by norm_num)
      c₄).congr' (.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [show -(t ^ 4 / 24) = -24⁻¹ * t ^ 4 by ring]; simp [P₅, poly4]
  have hcP₁ : Continuous P₁ := continuous_poly4 _ _ _ _ _
  have hcP₂ : Continuous P₂ := continuous_poly4 _ _ _ _ _
  have hcP₃ : Continuous P₃ := continuous_poly4 _ _ _ _ _
  have hcP₄ : Continuous P₄ := continuous_poly4 _ _ _ _ _
  have hcP₅ : Continuous P₅ := continuous_poly4 _ _ _ _ _
  have h12 := isBigO_mul_sub_mul (isBigO_exp_smul_sub_poly4 x) (isBigO_exp_smul_sub_poly4 y)
    (isBigO_one_of_continuous hcP₁) (isBigO_exp_smul_one (𝕜 := 𝕜) continuous_id y)
  have h123 := isBigO_mul_sub_mul h12 hE₃ (isBigO_one_of_continuous (hcP₁.mul hcP₂))
    (isBigO_exp_smul_one (𝕜 := 𝕜) ((continuous_pow 2 |>.div_const 2).neg) c₂)
  have h1234 := isBigO_mul_sub_mul h123 hE₄
    (isBigO_one_of_continuous ((hcP₁.mul hcP₂).mul hcP₃))
    (isBigO_exp_smul_one (𝕜 := 𝕜) (continuous_pow 3 |>.div_const 6) c₃)
  have h12345 := isBigO_mul_sub_mul h1234 hE₅
    (isBigO_one_of_continuous (((hcP₁.mul hcP₂).mul hcP₃).mul hcP₄))
    (isBigO_exp_smul_one (𝕜 := 𝕜) ((continuous_pow 4 |>.div_const 24).neg) c₄)
  let q1 : A := (2⁻¹ : 𝕜) • x ^ 2 + x * y + (2⁻¹ : 𝕜) • y ^ 2
  let q2 : A := (6⁻¹ : 𝕜) • x ^ 3 + (2⁻¹ : 𝕜) • x ^ 2 * y + (2⁻¹ : 𝕜) • x * y ^ 2 +
    (6⁻¹ : 𝕜) • y ^ 3
  let q3 : A := (24⁻¹ : 𝕜) • x ^ 4 + (6⁻¹ : 𝕜) • x ^ 3 * y + (4⁻¹ : 𝕜) • x ^ 2 * y ^ 2 +
    (6⁻¹ : 𝕜) • x * y ^ 3 + (24⁻¹ : 𝕜) • y ^ 4
  let Q₁₂ : 𝕜 → A := poly4 1 (x + y) q1 q2 q3
  have hQ₁₂ : (fun t : 𝕜 ↦ P₁ t * P₂ t - Q₁₂ t) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
    refine (isBigO_poly4_mul_sub (𝕜 := 𝕜) 1 x ((2⁻¹ : 𝕜) • x ^ 2) ((6⁻¹ : 𝕜) • x ^ 3)
      ((24⁻¹ : 𝕜) • x ^ 4) 1 y ((2⁻¹ : 𝕜) • y ^ 2) ((6⁻¹ : 𝕜) • y ^ 3)
      ((24⁻¹ : 𝕜) • y ^ 4)).congr' (.of_forall fun t ↦ ?_) EventuallyEq.rfl
    have hc2 : (2⁻¹ : 𝕜) • y ^ 2 + x * y + (2⁻¹ : 𝕜) • x ^ 2 = q1 := by dsimp [q1]; abel
    have hc3 : (6⁻¹ : 𝕜) • y ^ 3 + x * ((2⁻¹ : 𝕜) • y ^ 2) + (2⁻¹ : 𝕜) • x ^ 2 * y +
        (6⁻¹ : 𝕜) • x ^ 3 = q2 := by
      dsimp only [q2]; simp only [mul_smul_comm, smul_mul_assoc]; abel
    have hc4 : (24⁻¹ : 𝕜) • y ^ 4 + x * ((6⁻¹ : 𝕜) • y ^ 3) +
        (2⁻¹ : 𝕜) • x ^ 2 * ((2⁻¹ : 𝕜) • y ^ 2) + (6⁻¹ : 𝕜) • x ^ 3 * y +
        (24⁻¹ : 𝕜) • x ^ 4 = q3 := by
      dsimp only [q3]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [show (2⁻¹ : 𝕜) * (2⁻¹ : 𝕜) = (4⁻¹ : 𝕜) by norm_num]; abel
    simp only [P₁, P₂, Q₁₂, one_mul, mul_one]; rw [hc2, hc3, hc4, add_comm y x]
  let Q₃₄₅ : 𝕜 → A := poly4 1 0 (-(2⁻¹ : 𝕜) • c₂) ((6⁻¹ : 𝕜) • c₃)
    ((8⁻¹ : 𝕜) • c₂ ^ 2 - (24⁻¹ : 𝕜) • c₄)
  have hQ₃₄ : (fun t : 𝕜 ↦ P₃ t * P₄ t - poly4 1 0 (-(2⁻¹ : 𝕜) • c₂) ((6⁻¹ : 𝕜) • c₃)
      ((8⁻¹ : 𝕜) • c₂ ^ 2) t) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 :=
    (isBigO_poly4_mul_sub (𝕜 := 𝕜) 1 0 (-(2⁻¹ : 𝕜) • c₂) 0 ((8⁻¹ : 𝕜) • c₂ ^ 2)
      1 0 0 ((6⁻¹ : 𝕜) • c₃) 0).congr' (.of_forall fun t ↦ by simp [P₃, P₄]) EventuallyEq.rfl
  have hQ₃₄₅ : (fun t : 𝕜 ↦ P₃ t * P₄ t * P₅ t - Q₃₄₅ t) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
    have hA : (fun t : 𝕜 ↦ P₃ t * P₄ t * P₅ t -
        poly4 1 0 (-(2⁻¹ : 𝕜) • c₂) ((6⁻¹ : 𝕜) • c₃) ((8⁻¹ : 𝕜) • c₂ ^ 2) t * P₅ t)
        =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
      simpa [sub_mul] using hQ₃₄.mul (isBigO_one_of_continuous hcP₅)
    have hB : (fun t : 𝕜 ↦
        poly4 1 0 (-(2⁻¹ : 𝕜) • c₂) ((6⁻¹ : 𝕜) • c₃) ((8⁻¹ : 𝕜) • c₂ ^ 2) t * P₅ t - Q₃₄₅ t)
        =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 :=
      (isBigO_poly4_mul_sub (𝕜 := 𝕜) 1 0 (-(2⁻¹ : 𝕜) • c₂) ((6⁻¹ : 𝕜) • c₃)
        ((8⁻¹ : 𝕜) • c₂ ^ 2) 1 0 0 0 (-(24⁻¹ : 𝕜) • c₄)).congr'
        (.of_forall fun t ↦ by simp [P₅, Q₃₄₅, sub_eq_add_neg, add_comm]) EventuallyEq.rfl
    exact (hA.add hB).congr' (.of_forall fun _ ↦ sub_add_sub_cancel _ _ _) EventuallyEq.rfl
  have hQall : (fun t : 𝕜 ↦ P₁ t * P₂ t * (P₃ t * P₄ t * P₅ t) - Q₁₂ t * Q₃₄₅ t)
      =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 :=
    isBigO_mul_sub_mul hQ₁₂ hQ₃₄₅ (isBigO_one_of_continuous (continuous_poly4 _ _ _ _ _))
      (isBigO_one_of_continuous ((hcP₃.mul hcP₄).mul hcP₅))
  have hQprod : (fun t : 𝕜 ↦ Q₁₂ t * Q₃₄₅ t - P₀ t) =O[𝓝 (0 : 𝕜)] fun t ↦ ‖t‖ ^ 5 := by
    refine (isBigO_poly4_mul_sub (𝕜 := 𝕜) 1 (x + y) q1 q2 q3
      1 0 (-(2⁻¹ : 𝕜) • c₂) ((6⁻¹ : 𝕜) • c₃) ((8⁻¹ : 𝕜) • c₂ ^ 2 - (24⁻¹ : 𝕜) • c₄)).congr'
      (.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [Q₁₂, Q₃₄₅, P₀, q1, q2, q3]; congr 2
    · simp only [mul_one]
    · simp only [mul_zero, mul_one, zero_add]
    · rw [← zassenhaus_coeff_two (𝕜 := 𝕜) x y]
      simp only [c₂, mul_one, one_mul, mul_zero, add_zero, neg_smul, sub_eq_add_neg]; abel
    · have hz := zassenhaus_coeff_three (𝕜 := 𝕜) x y; dsimp only at hz; rw [← hz]
      simp only [c₂, c₃, mul_one, one_mul, mul_zero, add_zero, mul_neg, neg_smul, mul_smul_comm,
        sub_eq_add_neg]; abel
    · have hz := zassenhaus_coeff_four (𝕜 := 𝕜) x y; dsimp only at hz; rw [← hz]
      simp only [c₂, c₃, c₄, mul_one, one_mul, mul_zero, add_zero, mul_neg, neg_smul,
        mul_smul_comm, sub_eq_add_neg]; abel
  refine (((isBigO_exp_smul_sub_poly4 (x + y)).sub h12345).sub (hQall.add hQprod)).congr'
    (.of_forall fun t ↦ ?_) EventuallyEq.rfl
  simp only [P₀, P₁, P₂, mul_assoc]; abel

end QuarticZassenhaus

/-! ### Casas–Murua–Nadinic recursive Zassenhaus sequence -/

section CasasDefs

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Casas's recursive Zassenhaus remainder path `Rₙ(t)`, starting from `R₀(t) = 1`,
`R₁(t) = exp (-(t • y)) * exp (-(t • x)) * exp (t • (x + y))`, and recursively removing the
leading Taylor exponent `t ^ (n + 1) • C_{n + 1}`. -/
def casasR (x y : A) : ℕ → ℝ → A
  | 0 => fun _ ↦ 1
  | 1 => fun t ↦ exp (-(t • y)) * exp (-(t • x)) * exp (t • (x + y))
  | n + 2 => fun t ↦
      exp (-((t ^ (n + 2)) • (((n + 2).factorial : ℝ)⁻¹ •
        iteratedDeriv (n + 1)
          (fun s ↦ deriv (casasR x y (n + 1)) s * Ring.inverse (casasR x y (n + 1) s)) 0))) *
        casasR x y (n + 1) t

/-- Right logarithmic derivative `Fₙ(t) = Rₙ'(t) * Rₙ(t)⁻¹` along the recursive Zassenhaus
remainder path. -/
def casasF (x y : A) (n : ℕ) (t : ℝ) : A :=
  deriv (casasR x y n) t * Ring.inverse (casasR x y n t)

/-- Recursive Zassenhaus Lie generator `Cₙ`, given by `C₀ = C₁ = 0` and
`C_{n + 1} = ((n + 1)!)⁻¹ • Fₙ⁽ⁿ⁾(0)` for `n ≥ 1`. -/
def casasC (x y : A) : ℕ → A
  | 0 => 0
  | 1 => 0
  | n + 2 => ((n + 2).factorial : ℝ)⁻¹ • iteratedDeriv (n + 1) (casasF x y (n + 1)) 0

/-- Explicit inverse path `Rₙ(t)⁻¹` along the recursive Zassenhaus sequence. -/
def casasRInv (x y : A) : ℕ → ℝ → A
  | 0 => fun _ ↦ 1
  | 1 => fun t ↦ exp (-(t • (x + y))) * exp (t • x) * exp (t • y)
  | n + 2 => fun t ↦ casasRInv x y (n + 1) t * exp ((t ^ (n + 2)) • casasC x y (n + 2))

@[simp] theorem casasR_zero (x y : A) (t : ℝ) : casasR x y 0 t = 1 := by rfl

@[simp] theorem casasR_one (x y : A) (t : ℝ) :
    casasR x y 1 t = exp (-(t • y)) * exp (-(t • x)) * exp (t • (x + y)) := by rfl

/-- Unfolding identity for `NormedSpace.casasR` at step `n + 1` (`1 ≤ n`). -/
theorem casasR_succ (x y : A) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    casasR x y (n + 1) t = exp (-((t ^ (n + 1)) • casasC x y (n + 1))) * casasR x y n t := by
  cases n with | zero => omega | succ _ => rfl

/-- Unfolding identity for `NormedSpace.casasF`. -/
theorem casasF_def (x y : A) (n : ℕ) (t : ℝ) :
    casasF x y n t = deriv (casasR x y n) t * Ring.inverse (casasR x y n t) := by rfl

@[simp] theorem casasC_zero (x y : A) : casasC x y 0 = 0 := by rfl

@[simp] theorem casasC_one (x y : A) : casasC x y 1 = 0 := by rfl

/-- Unfolding identity for `NormedSpace.casasC` at step `n + 1` (`1 ≤ n`). -/
theorem casasC_succ (x y : A) {n : ℕ} (hn : 1 ≤ n) :
    casasC x y (n + 1) = ((n + 1).factorial : ℝ)⁻¹ • iteratedDeriv n (casasF x y n) 0 := by
  cases n with | zero => omega | succ _ => rfl

@[simp] theorem casasRInv_zero (x y : A) (t : ℝ) : casasRInv x y 0 t = 1 := by rfl

@[simp] theorem casasRInv_one (x y : A) (t : ℝ) :
    casasRInv x y 1 t = exp (-(t • (x + y))) * exp (t • x) * exp (t • y) := by rfl

/-- Unfolding identity for `NormedSpace.casasRInv` at step `n + 1` (`1 ≤ n`). -/
theorem casasRInv_succ (x y : A) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    casasRInv x y (n + 1) t = casasRInv x y n t * exp ((t ^ (n + 1)) • casasC x y (n + 1)) := by
  cases n with | zero => omega | succ _ => rfl

/-- At step `n = 0`, the logarithmic derivative `casasF x y 0` vanishes identically. -/
@[simp] theorem casasF_zero (x y : A) (t : ℝ) : casasF x y 0 t = 0 := by
  rw [casasF_def, funext (casasR_zero x y), deriv_const', zero_mul]

/-- Every recursive Zassenhaus remainder `casasR x y n` takes the value `1` at `t = 0`. -/
@[simp] theorem casasR_eval_zero (x y : A) (n : ℕ) : casasR x y n 0 = 1 := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [casasR_one]
    · rw [casasR_succ x y (Nat.one_le_iff_ne_zero.mpr hn), zero_pow (Nat.succ_ne_zero n),
        zero_smul, neg_zero, exp_zero, one_mul, ih]

end CasasDefs

section CasasGeneral

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private lemma exp_mul_exp_neg_one (a : A) : exp a * exp (-a) = 1 := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  rw [← exp_add_of_commute (Commute.refl a).neg_right, add_neg_cancel, exp_zero]

private lemma exp_neg_mul_exp_one (a : A) : exp (-a) * exp a = 1 := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  rw [← exp_add_of_commute (Commute.refl a).neg_left, neg_add_cancel, exp_zero]

/-- `casasR x y n t * casasRInv x y n t = 1` for every `n : ℕ` and `t : ℝ`. -/
@[simp] theorem casasR_mul_casasRInv (x y : A) (n : ℕ) (t : ℝ) :
    casasR x y n t * casasRInv x y n t = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [casasR_one, casasRInv_one]
      calc _ = exp (-(t • y)) * (exp (-(t • x)) * ((exp (t • (x + y)) * exp (-(t • (x + y)))) *
              exp (t • x))) * exp (t • y) := by noncomm_ring
        _ = 1 := by
            rw [exp_mul_exp_neg_one, one_mul, exp_neg_mul_exp_one, mul_one, exp_neg_mul_exp_one]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      rw [casasR_succ x y hn1, casasRInv_succ x y hn1]
      calc _ = exp (-((t ^ (n + 1)) • casasC x y (n + 1))) *
              (casasR x y n t * casasRInv x y n t) *
              exp ((t ^ (n + 1)) • casasC x y (n + 1)) := by noncomm_ring
        _ = 1 := by rw [ih, mul_one, exp_neg_mul_exp_one]

/-- `casasRInv x y n t * casasR x y n t = 1` for every `n : ℕ` and `t : ℝ`. -/
@[simp] theorem casasRInv_mul_casasR (x y : A) (n : ℕ) (t : ℝ) :
    casasRInv x y n t * casasR x y n t = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [casasR_one, casasRInv_one]
      calc _ = exp (-(t • (x + y))) * (exp (t • x) * ((exp (t • y) * exp (-(t • y))) *
              exp (-(t • x)))) * exp (t • (x + y)) := by noncomm_ring
        _ = 1 := by
            rw [exp_mul_exp_neg_one, one_mul, exp_mul_exp_neg_one, mul_one, exp_neg_mul_exp_one]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      rw [casasR_succ x y hn1, casasRInv_succ x y hn1]
      calc _ = casasRInv x y n t * (exp ((t ^ (n + 1)) • casasC x y (n + 1)) *
              exp (-((t ^ (n + 1)) • casasC x y (n + 1)))) * casasR x y n t := by noncomm_ring
        _ = 1 := by rw [exp_mul_exp_neg_one, mul_one, ih]

/-- Every value `casasR x y n t` is a unit in `A`. -/
theorem isUnit_casasR (x y : A) (n : ℕ) (t : ℝ) : IsUnit (casasR x y n t) :=
  ⟨⟨casasR x y n t, casasRInv x y n t, casasR_mul_casasRInv x y n t,
    casasRInv_mul_casasR x y n t⟩, rfl⟩

/-- `Ring.inverse (casasR x y n t)` equals `casasRInv x y n t`. -/
@[simp] theorem ringInverse_casasR (x y : A) (n : ℕ) (t : ℝ) :
    Ring.inverse (casasR x y n t) = casasRInv x y n t :=
  Ring.inverse_unit ⟨casasR x y n t, casasRInv x y n t,
    casasR_mul_casasRInv x y n t, casasRInv_mul_casasR x y n t⟩

private lemma contDiff_exp_comp {f : ℝ → A} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ fun t : ℝ ↦ exp (f t) := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  exact (contDiff_exp ℝ : ContDiff ℝ (⊤ : ℕ∞ω) (exp : A → A)).comp hf

/-- Each recursive Zassenhaus remainder path `t ↦ casasR x y n t` is `C^∞` on `ℝ`. -/
theorem contDiff_casasR (x y : A) (n : ℕ) : ContDiff ℝ ⊤ (casasR x y n) := by
  induction n with
  | zero => rw [funext (casasR_zero x y)]; exact contDiff_const
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [funext (casasR_one x y)]
      exact ((contDiff_exp_comp (contDiff_id.smul contDiff_const).neg).mul
        (contDiff_exp_comp (contDiff_id.smul contDiff_const).neg)).mul
        (contDiff_exp_comp (contDiff_id.smul contDiff_const))
    · rw [funext (casasR_succ x y (Nat.one_le_iff_ne_zero.mpr hn))]
      exact (contDiff_exp_comp (((contDiff_id.pow (n + 1)).smul contDiff_const).neg)).mul ih

/-- Each inverse path `t ↦ casasRInv x y n t` is `C^∞` on `ℝ`. -/
theorem contDiff_casasRInv (x y : A) (n : ℕ) : ContDiff ℝ ⊤ (casasRInv x y n) := by
  induction n with
  | zero => rw [funext (casasRInv_zero x y)]; exact contDiff_const
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [funext (casasRInv_one x y)]
      exact ((contDiff_exp_comp (contDiff_id.smul contDiff_const).neg).mul
        (contDiff_exp_comp (contDiff_id.smul contDiff_const))).mul
        (contDiff_exp_comp (contDiff_id.smul contDiff_const))
    · rw [funext (casasRInv_succ x y (Nat.one_le_iff_ne_zero.mpr hn))]
      exact ih.mul (contDiff_exp_comp ((contDiff_id.pow (n + 1)).smul contDiff_const))

/-- Each logarithmic derivative `t ↦ casasF x y n t` is `C^∞` on `ℝ`. -/
theorem contDiff_casasF (x y : A) (n : ℕ) : ContDiff ℝ ⊤ (casasF x y n) := by
  rw [show casasF x y n = fun t : ℝ ↦ deriv (casasR x y n) t * casasRInv x y n t from
    funext fun t ↦ by rw [casasF_def, ringInverse_casasR]]
  exact (contDiff_casasR x y n).deriv'.mul (contDiff_casasRInv x y n)

/-- Every recursive Zassenhaus remainder path satisfies `Rₙ'(t) = Fₙ(t) * Rₙ(t)` on `ℝ`. -/
theorem hasDerivAt_casasR (x y : A) (n : ℕ) (t : ℝ) :
    HasDerivAt (casasR x y n) (casasF x y n t * casasR x y n t) t := by
  have hd := ((contDiff_casasR x y n).differentiable (by simp) t).hasDerivAt
  rwa [show deriv (casasR x y n) t = casasF x y n t * casasR x y n t by
    rw [casasF_def, ringInverse_casasR, mul_assoc, casasRInv_mul_casasR, mul_one]] at hd

/-- At `n = 1`, `casasF x y 1 t` equals Suzuki's generator `NormedSpace.suzukiGenerator x y t`. -/
theorem casasF_one_eq_suzukiGenerator (x y : A) (t : ℝ) :
    casasF x y 1 t = suzukiGenerator x y t := by
  have hderiv : HasDerivAt (casasR x y 1) (suzukiGenerator x y t * casasR x y 1 t) t := by
    rw [funext (casasR_one x y), funext fun s ↦ (dysonSeriesLeft_suzukiGenerator_eq x y s).symm]
    exact TauCeti.hasDerivAt_dysonSeriesLeft (continuous_suzukiGenerator x y) t
  rw [casasF_def, hderiv.deriv, ringInverse_casasR, mul_assoc, casasR_mul_casasRInv, mul_one]

/-- Derivative formula for `casasR x y (n + 1)` when `1 ≤ n`. -/
theorem hasDerivAt_casasR_succ (x y : A) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (casasR x y (n + 1))
      (exp (-((t ^ (n + 1)) • casasC x y (n + 1))) *
        (casasF x y n t - (t ^ n / (n ! : ℝ)) • iteratedDeriv n (casasF x y n) 0) *
        casasR x y n t) t := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  rw [funext (casasR_succ x y hn)]
  have hpow : HasDerivAt (fun s : ℝ ↦ -(s ^ (n + 1))) (-((n + 1 : ℝ) * t ^ n)) t := by
    simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (n + 1) t).fun_neg
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ exp (-((s ^ (n + 1)) • casasC x y (n + 1))))
      (exp (-((t ^ (n + 1)) • casasC x y (n + 1))) *
        ((-((n + 1 : ℝ) * t ^ n)) • casasC x y (n + 1))) t := by
    have hcomp := (hasDerivAt_exp_smul_const (casasC x y (n + 1)) (-(t ^ (n + 1)))).scomp t hpow
    rw [show (fun s : ℝ ↦ exp (-((s ^ (n + 1)) • casasC x y (n + 1)))) =
      fun s : ℝ ↦ exp ((-(s ^ (n + 1))) • casasC x y (n + 1)) from
      funext fun _ ↦ by rw [neg_smul]]
    exact hcomp.congr_deriv (by rw [neg_smul]; symm; rw [mul_smul_comm, neg_smul, neg_smul])
  refine (hexp_deriv.mul (hasDerivAt_casasR x y n t)).congr_deriv ?_
  have hc_eq : ((n + 1 : ℝ) * t ^ n) • casasC x y (n + 1) =
      (t ^ n / (n ! : ℝ)) • iteratedDeriv n (casasF x y n) 0 := by
    rw [casasC_succ x y hn, smul_smul, Nat.factorial_succ, Nat.cast_mul]; congr 1
    have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [h1, h2]
  calc _ = exp (-((t ^ (n + 1)) • casasC x y (n + 1))) *
          (casasF x y n t - ((n + 1 : ℝ) * t ^ n) • casasC x y (n + 1)) *
          casasR x y n t := by rw [neg_smul]; noncomm_ring
    _ = _ := by rw [hc_eq]

/-- **Casas–Murua–Nadinic differential recursion.** For arbitrary `x, y : A`, `1 ≤ n`, and
`t : ℝ`, `casasF x y (n + 1) t` equals the adjoint exponential
`exp (-(t ^ (n + 1) • ad C_{n + 1}))` applied to `casasF x y n t - (t ^ n / n!) • Fₙ⁽ⁿ⁾(0)`. -/
theorem casasF_succ (x y : A) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    casasF x y (n + 1) t =
      exp (-(t ^ (n + 1) • TauCeti.Lie.continuousCommutator ℝ (casasC x y (n + 1))))
        (casasF x y n t - (t ^ n / (n ! : ℝ)) • iteratedDeriv n (casasF x y n) 0) := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  rw [casasF_def, (hasDerivAt_casasR_succ x y hn t).deriv, ringInverse_casasR,
    casasRInv_succ x y hn, mul_assoc (exp _ * _) (casasR x y n t),
    ← mul_assoc (casasR x y n t), casasR_mul_casasRInv, one_mul,
    ← map_smul (TauCeti.Lie.continuousCommutator ℝ), exp_neg_continuousCommutator_apply]

/-- **Extraction of the quadratic Zassenhaus generator.** For arbitrary `x, y : A` in a real
Banach algebra, `casasC x y 2 = -(2⁻¹ : ℝ) • (x * y - y * x)`. -/
theorem casasC_two_eq (x y : A) : casasC x y 2 = -(2⁻¹ : ℝ) • (x * y - y * x) := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  have hf (a : A) : HasDerivAt (fun s : ℝ ↦ exp (s • a)) a 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const a (0 : ℝ)
  have hfn (a : A) : HasDerivAt (fun s : ℝ ↦ exp (-(s • a))) (-a) 0 := by
    simpa only [← smul_neg] using hf (-a)
  have hd : HasDerivAt
      (fun s : ℝ ↦ exp (-(s • y)) * exp (-(s • x)) * y * exp (s • x) * exp (s • y) - y)
      (-(x * y - y * x)) 0 :=
    (((((hfn y |>.fun_mul (hfn x)).mul_const y).fun_mul (hf x)).fun_mul (hf y)).sub_const
      y).congr_deriv (by simp only [zero_smul, neg_zero, exp_zero]; noncomm_ring)
  have hF1 : casasF x y 1 =
      fun s : ℝ ↦ exp (-(s • y)) * exp (-(s • x)) * y * exp (s • x) * exp (s • y) - y :=
    funext fun s ↦ (casasF_one_eq_suzukiGenerator x y s).trans (suzukiGenerator_apply_eq x y s)
  rw [casasC_succ x y (le_refl 1), iteratedDeriv_one, hF1, hd.deriv, smul_neg, neg_smul]; norm_num

end CasasGeneral

end NormedSpace

/-! ### Noncommutative `2 × 2` real matrix checks -/

namespace Matrix

section MatrixChecks

open scoped Matrix.Norms.Operator

/-- Concrete noncommutative matrix check on `Matrix (Fin 2) (Fin 2) ℝ` verifying that all three
Zassenhaus Lie polynomials `c₂`, `c₃`, `c₄` are nonzero on `E₀₀ + E₀₁` and `E₁₀`, and satisfy
`NormedSpace.isBigO_exp_add_sub_zassenhaus_quartic`. -/
theorem zassenhaus_quartic_matrix_witness :
    let x : Matrix (Fin 2) (Fin 2) ℝ := single 0 0 1 + single 0 1 1
    let y : Matrix (Fin 2) (Fin 2) ℝ := single 1 0 1
    let c₂ : Matrix (Fin 2) (Fin 2) ℝ := x * y - y * x
    let c₃ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (y * c₂ - c₂ * y) + (x * c₂ - c₂ * x)
    let c₄ : Matrix (Fin 2) (Fin 2) ℝ :=
      (x * (x * c₂ - c₂ * x) - (x * c₂ - c₂ * x) * x) +
      (3 : ℝ) • (y * (x * c₂ - c₂ * x) - (x * c₂ - c₂ * x) * y) +
      (3 : ℝ) • (y * (y * c₂ - c₂ * y) - (y * c₂ - c₂ * y) * y)
    c₂ ≠ 0 ∧ c₃ ≠ 0 ∧ c₄ ≠ 0 ∧
      (fun t : ℝ ↦ exp (t • (x + y)) -
        exp (t • x) * exp (t • y) * exp ((-(t ^ 2 / 2)) • c₂) * exp ((t ^ 3 / 6) • c₃) *
          exp ((-(t ^ 4 / 24)) • c₄)) =O[𝓝 (0 : ℝ)] fun t ↦ ‖t‖ ^ 5 := by
  intro x y c₂ c₃ c₄
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    NormedSpace.isBigO_exp_add_sub_zassenhaus_quartic (𝕜 := ℝ) x y⟩
  · have h00 := congrFun (congrFun h 0) 0
    simp [c₂, x, y, Matrix.mul_apply, Matrix.single] at h00
  · have h00 := congrFun (congrFun h 0) 0
    simp [c₃, c₂, x, y, Matrix.mul_apply, Matrix.single] at h00
  · have h00 := congrFun (congrFun h 0) 0
    simp [c₄, c₂, x, y, Matrix.mul_apply, Matrix.single] at h00; norm_num at h00

/-- Concrete evaluation of the quadratic recursive Zassenhaus generator `casasC x y 2` on the
noncommuting `2 × 2` real matrix units `E₀₀` and `E₀₁`. -/
theorem casasC_two_single_zero_zero_single_zero_one :
    let x : Matrix (Fin 2) (Fin 2) ℝ := single 0 0 1
    let y : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
    NormedSpace.casasC x y 2 = -(2⁻¹ : ℝ) • y ∧ NormedSpace.casasC x y 2 ≠ 0 := by
  intro x y
  have hcomm : x * y - y * x = y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x, y, Matrix.mul_apply, Matrix.single]
  have hc2 : NormedSpace.casasC x y 2 = -(2⁻¹ : ℝ) • y := by rw [NormedSpace.casasC_two_eq, hcomm]
  refine ⟨hc2, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun (hc2.symm.trans h) 0) 1
  simp [y, Matrix.single] at h01

end MatrixChecks

end Matrix
