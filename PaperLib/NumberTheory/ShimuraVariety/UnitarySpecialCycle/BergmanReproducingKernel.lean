/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallPolydisc
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialDivisorGreen
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bergman Reproducing Kernel, Weighted Petersson Inequalities, and Stirling Derivative Scaling

Develops the textbook weighted Bergman reproducing kernel on the complex unit ball
$B_d \cong U(d, 1) / (U(d) \times U(1))$, weighted Petersson-to-supremum and Petersson-to-derivative
operator norm inequalities for holomorphic modular sections on $U(d, 1)$, and exact factorial and
Stirling scaling bounds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weighted Bergman Reproducing Kernel and $U(d, 1)$ Transformation Law**:
   defines the ball inner product `ballInner`, the weight-$k$ Bergman reproducing kernel
   `ballBergmanKernel` ($(1 - \langle z, w \rangle)^{-k}$), the real diagonal
   `ballBergmanKernelDiag`, the weighted monomial norms `ballMonomialNormSq`, and the truncated
   reproducing kernel `truncatedBallKernel`. Proves Cauchy–Schwarz on $B_d$, the exact $U(d, 1)$
   kernel transformation law (`ballBergmanKernel_unitary_transform`), the exact reproducing formula
   on finite jet spaces (`peterssonInner_kernelJetCoeff_eq_eval`), the exact multinomial expansion
   for homogeneous multi-indices (`sum_homog_inv_ballMonomialNormSq`), and the negative-binomial
   upper bound `truncatedBallKernelDiag_le_ballBergmanKernelDiag`.
2. **Weighted Petersson-to-Supremum Operator Norm Inequalities**:
   defines `peterssonNormSq` and the $U(d, 1)$-invariant pointwise Petersson density
   `peterssonPointNormSq`, proving exact $U(d, 1)$ invariance
   (`peterssonPointNormSq_unitary_invariant`), exact reproducing-kernel point-evaluation bounds with
   sharp attainment (`norm_weightedJetEval_sq_le_kernel_mul_petersson`,
   `norm_weightedJetEval_kernelJetCoeff_eq`), the uniform Petersson-to-supremum inequality
   `peterssonPointNormSq_weightedJetEval_le`, and compact-ball / $U(d, 1)$-moved supremum bounds.
3. **Weighted Petersson-to-Derivative Inequalities and Exact Factorial/Stirling Scaling**:
   defines `originPartialDeriv`, `derivOpNormSq`, and the Cauchy saddle constant
   `saddleDerivFactor`, proving sharp Petersson-to-derivative operator norm bounds at the origin
   (`norm_originPartialDeriv_sq_le_peterssonNormSq`, `norm_originPartialDeriv_sq_eq_monomial`),
   homogeneous degree-$m$ Hilbert–Schmidt derivative bounds, the 1D Cauchy-circle and optimal
   saddle-radius ($R = \sqrt{m / (m + k)}$) Petersson-to-derivative inequalities, the algebraic
   dominance `derivOpNormSq_one_le_saddle`, and exact two-sided Pochhammer and Stirling logarithmic
   scaling bounds bridging `HarmonicStirlingRem`.
4. **Closed `0`-Binder Concrete Non-Vacuity Realization**:
   `bergmanReproducingKernel_ground_realization` verifies all core identities and inequalities on
   explicit points of $B_2$ and $B_1$ with a nontrivial diagonal element of $U(2, 1)$.

## References

* W. Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*, Grundlehren **241**, Springer,
  1980, Chapters 1, 3, and 7.
* K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, Graduate Texts in Mathematics **226**,
  Springer, 2005, Chapters 1–2.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421**, SMF, 2020, Section 7.2.
-/

public noncomputable section

open Complex Finset Matrix
open PaperLib.SpecialDivisorGreen
open PaperLib.UnitaryBallPolydisc
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open scoped BigOperators Matrix Real

namespace PaperLib.BergmanReproducingKernel

/-! ### Section 1: Weighted Bergman Reproducing Kernel on `B_d` and `U(d, 1)` Transformation -/

section BergmanKernel

/-- Standard sesquilinear Euclidean inner product `∑_{i < d} z_i * conj(w_i)` on `ℂ^d`. -/
@[expose] def ballInner {d : ℕ} (z w : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, z i * starRingEnd ℂ (w i)

/-- Definitional unfolding of `ballInner`. -/
theorem ballInner_def {d : ℕ} (z w : Fin d → ℂ) :
    ballInner z w = ∑ i : Fin d, z i * starRingEnd ℂ (w i) :=
  rfl

/-- Conjugate symmetry `conj(⟨z, w⟩) = ⟨w, z⟩` of `ballInner`. -/
theorem ballInner_conj_symm {d : ℕ} (z w : Fin d → ℂ) :
    starRingEnd ℂ (ballInner z w) = ballInner w z := by
  rw [ballInner_def, ballInner_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Self-inner product recovers the real squared Euclidean norm: `⟨z, z⟩ = (ballNormSq z : ℂ)`. -/
theorem ballInner_self {d : ℕ} (z : Fin d → ℂ) :
    ballInner z z = (ballNormSq z : ℂ) := by
  rw [ballInner_def, ballNormSq_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Exact origin evaluation `⟨z, 0⟩ = 0` and `⟨0, w⟩ = 0`. -/
@[scoped simp]
theorem ballInner_zero_right {d : ℕ} (z : Fin d → ℂ) : ballInner z 0 = 0 := by
  rw [ballInner_def]
  simp

/-- Exact origin evaluation `⟨0, w⟩ = 0`. -/
@[scoped simp]
theorem ballInner_zero_left {d : ℕ} (w : Fin d → ℂ) : ballInner 0 w = 0 := by
  rw [ballInner_def]
  simp

/-- **Cauchy–Schwarz Inequality for `ballInner`**: `‖⟨z, w⟩‖^2 ≤ ballNormSq z * ballNormSq w`. -/
theorem norm_ballInner_sq_le {d : ℕ} (z w : Fin d → ℂ) :
    ‖ballInner z w‖ ^ 2 ≤ ballNormSq z * ballNormSq w := by
  have htri : ‖ballInner z w‖ ≤ ∑ i : Fin d, ‖z i‖ * ‖w i‖ := by
    rw [ballInner_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_conj]
  have hsq : ‖ballInner z w‖ ^ 2 ≤ (∑ i : Fin d, ‖z i‖ * ‖w i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := finset_sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun i ↦ ‖z i‖) (fun i ↦ ‖w i‖)
  rw [ballNormSq_def, ballNormSq_def]
  exact hsq.trans hcs

/-- Strict unit-ball Cauchy–Schwarz bound: for `z, w ∈ B_d`, `‖⟨z, w⟩‖ < 1`. -/
theorem norm_ballInner_lt_one {d : ℕ} {z w : Fin d → ℂ}
    (hz : InUnitBall z) (hw : InUnitBall w) :
    ‖ballInner z w‖ < 1 := by
  have hz1 : ballNormSq z < 1 := hz
  have hw1 : ballNormSq w < 1 := hw
  have hsq : ‖ballInner z w‖ ^ 2 < 1 := by
    calc ‖ballInner z w‖ ^ 2 ≤ ballNormSq z * ballNormSq w := norm_ballInner_sq_le z w
      _ < 1 := by nlinarith [ballNormSq_nonneg z, ballNormSq_nonneg w]
  nlinarith [norm_nonneg (ballInner z w)]

/-- Nonvanishing `1 - ⟨z, w⟩ ≠ 0` of the Bergman denominator on `B_d × B_d`. -/
theorem one_sub_ballInner_ne_zero {d : ℕ} {z w : Fin d → ℂ}
    (hz : InUnitBall z) (hw : InUnitBall w) :
    (1 : ℂ) - ballInner z w ≠ 0 := by
  intro h0
  have heq : ballInner z w = 1 := by
    have := sub_eq_zero.mp h0
    exact this.symm
  have hlt := norm_ballInner_lt_one hz hw
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Exact identification of the lifted signature `(d, 1)` Hermitian pairing with `-(1 - ⟨z, w⟩)`:
`hermForm (ballLift w) (ballLift z) = -(1 - ballInner z w)`. -/
theorem hermForm_ballLift_eq_neg_one_sub_ballInner {d : ℕ} (z w : Fin d → ℂ) :
    hermForm (ballLift w) (ballLift z) = -((1 : ℂ) - ballInner z w) := by
  change (∑ i : Fin d,
      starRingEnd ℂ (Fin.snoc (α := fun _ ↦ ℂ) w (1 : ℂ) i.castSucc) *
        Fin.snoc (α := fun _ ↦ ℂ) z (1 : ℂ) i.castSucc) -
      starRingEnd ℂ (Fin.snoc (α := fun _ ↦ ℂ) w (1 : ℂ) (Fin.last d)) *
        Fin.snoc (α := fun _ ↦ ℂ) z (1 : ℂ) (Fin.last d) =
    -((1 : ℂ) - ballInner z w)
  simp only [Fin.snoc_castSucc, Fin.snoc_last, map_one, mul_one]
  rw [ballInner_def]
  have hcomm : ∑ i : Fin d, starRingEnd ℂ (w i) * z i =
      ∑ i : Fin d, z i * starRingEnd ℂ (w i) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm]
  ring

/-- **Exact `U(d, 1)` Denominator Transformation Law** on `B_d × B_d`:
`1 - ⟨g · z, g · w⟩ = (1 - ⟨z, w⟩) / (j(g, z) * conj(j(g, w)))`. -/
theorem one_sub_ballInner_unitaryBallAct {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {z w : Fin d → ℂ} (hz : InUnitBall z) (hw : InUnitBall w) :
    (1 : ℂ) - ballInner (unitaryBallAct g z) (unitaryBallAct g w) =
      ((1 : ℂ) - ballInner z w) /
        (unitaryAutomorphyFactor g z * starRingEnd ℂ (unitaryAutomorphyFactor g w)) := by
  have hneg :
      -((1 : ℂ) - ballInner (unitaryBallAct g z) (unitaryBallAct g w)) =
        starRingEnd ℂ (unitaryAutomorphyFactor g w)⁻¹ *
          ((unitaryAutomorphyFactor g z)⁻¹ * -((1 : ℂ) - ballInner z w)) := by
    rw [← hermForm_ballLift_eq_neg_one_sub_ballInner,
      ballLift_unitaryBallAct hg hw, ballLift_unitaryBallAct hg hz,
      hermForm_smul_left, hermForm_smul_right,
      hermForm_mulVec_of_isUnitarySig hg, hermForm_ballLift_eq_neg_one_sub_ballInner]
  have h1 : (1 : ℂ) - ballInner (unitaryBallAct g z) (unitaryBallAct g w) =
      starRingEnd ℂ (unitaryAutomorphyFactor g w)⁻¹ *
        ((unitaryAutomorphyFactor g z)⁻¹ * ((1 : ℂ) - ballInner z w)) := by
    linear_combination -hneg
  rw [h1, map_inv₀, div_eq_mul_inv, mul_inv]
  ring

/-- Weight-`k` Bergman reproducing kernel `K_k(z, w) = (1 - ⟨z, w⟩)^{-k}` on `B_d × B_d`. -/
@[expose] def ballBergmanKernel (k : ℕ) {d : ℕ} (z w : Fin d → ℂ) : ℂ :=
  (((1 : ℂ) - ballInner z w) ^ k)⁻¹

/-- Definitional unfolding of `ballBergmanKernel`. -/
theorem ballBergmanKernel_def (k : ℕ) {d : ℕ} (z w : Fin d → ℂ) :
    ballBergmanKernel k z w = (((1 : ℂ) - ballInner z w) ^ k)⁻¹ :=
  rfl

/-- Real diagonal Bergman reproducing kernel `K_k(z, z) = (1 - ‖z‖^2)^{-k}` on `B_d`. -/
@[expose] def ballBergmanKernelDiag (k : ℕ) {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  ((1 - ballNormSq z) ^ k)⁻¹

/-- Definitional unfolding of `ballBergmanKernelDiag`. -/
theorem ballBergmanKernelDiag_def (k : ℕ) {d : ℕ} (z : Fin d → ℂ) :
    ballBergmanKernelDiag k z = ((1 - ballNormSq z) ^ k)⁻¹ :=
  rfl

/-- Hermitian symmetry `conj(K_k(z, w)) = K_k(w, z)` of the Bergman reproducing kernel. -/
theorem ballBergmanKernel_conj_symm (k : ℕ) {d : ℕ} (z w : Fin d → ℂ) :
    starRingEnd ℂ (ballBergmanKernel k z w) = ballBergmanKernel k w z := by
  rw [ballBergmanKernel_def, ballBergmanKernel_def, map_inv₀, map_pow, map_sub, map_one,
    ballInner_conj_symm]

/-- Exact diagonal restriction `K_k(z, z) = (ballBergmanKernelDiag k z : ℂ)`. -/
theorem ballBergmanKernel_self (k : ℕ) {d : ℕ} (z : Fin d → ℂ) :
    ballBergmanKernel k z z = (ballBergmanKernelDiag k z : ℂ) := by
  rw [ballBergmanKernel_def, ballBergmanKernelDiag_def, ballInner_self]
  push_cast
  rfl

/-- Origin normalization `K_k(z, 0) = 1` and `ballBergmanKernelDiag k 0 = 1`. -/
@[scoped simp]
theorem ballBergmanKernel_zero_right (k : ℕ) {d : ℕ} (z : Fin d → ℂ) :
    ballBergmanKernel k z 0 = 1 := by
  rw [ballBergmanKernel_def, ballInner_zero_right, sub_zero, one_pow, inv_one]

/-- Origin diagonal normalization `ballBergmanKernelDiag k 0 = 1`. -/
@[scoped simp]
theorem ballBergmanKernelDiag_zero (k d : ℕ) :
    ballBergmanKernelDiag k (0 : Fin d → ℂ) = 1 := by
  rw [ballBergmanKernelDiag_def, ballNormSq_zero, sub_zero, one_pow, inv_one]

/-- Positivity and unit lower bound `1 ≤ ballBergmanKernelDiag k z` on `B_d`. -/
theorem one_le_ballBergmanKernelDiag (k : ℕ) {d : ℕ} {z : Fin d → ℂ} (hz : InUnitBall z) :
    1 ≤ ballBergmanKernelDiag k z := by
  rw [ballBergmanKernelDiag_def]
  have hpos : 0 < 1 - ballNormSq z := one_sub_ballNormSq_pos hz
  have hle : 1 - ballNormSq z ≤ 1 := by linarith [ballNormSq_nonneg z]
  have hpow_pos : 0 < (1 - ballNormSq z) ^ k := pow_pos hpos k
  have hpow_le : (1 - ballNormSq z) ^ k ≤ 1 := pow_le_one₀ hpos.le hle
  rw [one_le_inv₀ hpow_pos]
  exact hpow_le

/-- **Exact `U(d, 1)` Bergman Reproducing Kernel Transformation Law**: for every `g ∈ U(d, 1)` and
`z, w ∈ B_d`,
`K_k(g · z, g · w) = j(g, z)^k * conj(j(g, w))^k * K_k(z, w)`. -/
theorem ballBergmanKernel_unitary_transform (k : ℕ) {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {z w : Fin d → ℂ} (hz : InUnitBall z) (hw : InUnitBall w) :
    ballBergmanKernel k (unitaryBallAct g z) (unitaryBallAct g w) =
      unitaryAutomorphyFactor g z ^ k *
        starRingEnd ℂ (unitaryAutomorphyFactor g w) ^ k *
        ballBergmanKernel k z w := by
  rw [ballBergmanKernel_def, ballBergmanKernel_def,
    one_sub_ballInner_unitaryBallAct hg hz hw, div_pow, inv_div, mul_pow, div_eq_mul_inv]

/-- **Exact `U(d, 1)` Diagonal Bergman Kernel Transformation Law**:
`K_k(g · z, g · z) = ‖j(g, z)‖^(2 k) * K_k(z, z)`. -/
theorem ballBergmanKernelDiag_unitary_transform (k : ℕ) {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {z : Fin d → ℂ} (hz : InUnitBall z) :
    ballBergmanKernelDiag k (unitaryBallAct g z) =
      ‖unitaryAutomorphyFactor g z‖ ^ (2 * k) * ballBergmanKernelDiag k z := by
  rw [ballBergmanKernelDiag_def, ballBergmanKernelDiag_def,
    one_sub_ballNormSq_unitaryBallAct hg hz, div_pow, inv_div, ← pow_mul, div_eq_mul_inv]

/-- Finite set of homogeneous multi-indices `α : Fin d → ℕ` of exact total degree `∑ i, α i = m`.
-/
@[expose] def homogIndices (d m : ℕ) : Finset (Fin d → ℕ) :=
  (ballMultiIndices d (m + 1)).filter (fun α ↦ ∑ i : Fin d, α i = m)

/-- Membership characterization for `homogIndices d m`. -/
theorem mem_homogIndices_iff {d m : ℕ} {α : Fin d → ℕ} :
    α ∈ homogIndices d m ↔ ∑ i : Fin d, α i = m := by
  simp only [homogIndices, Finset.mem_filter, mem_ballMultiIndices_iff, and_iff_right_iff_imp]
  intro h
  omega

/-- Exact weighted Bergman monomial norm squared
`‖z^α‖_{A^2_k(B_d)}^2 = (∏_i α_i!) * (k - 1)! / (k - 1 + |α|)!` for `k ≥ 1`. -/
@[expose] def ballMonomialNormSq (k : ℕ) {d : ℕ} (α : Fin d → ℕ) : ℝ :=
  (∏ i : Fin d, ((α i).factorial : ℝ)) * (((k - 1).factorial : ℝ)) /
    (((k - 1 + ∑ i : Fin d, α i).factorial : ℝ))

/-- Definitional unfolding of `ballMonomialNormSq`. -/
theorem ballMonomialNormSq_def (k : ℕ) {d : ℕ} (α : Fin d → ℕ) :
    ballMonomialNormSq k α =
      (∏ i : Fin d, ((α i).factorial : ℝ)) * (((k - 1).factorial : ℝ)) /
        (((k - 1 + ∑ i : Fin d, α i).factorial : ℝ)) :=
  rfl

/-- Strict positivity `0 < ballMonomialNormSq k α` for every `k : ℕ` and multi-index `α`. -/
theorem ballMonomialNormSq_pos (k : ℕ) {d : ℕ} (α : Fin d → ℕ) :
    0 < ballMonomialNormSq k α := by
  rw [ballMonomialNormSq_def]
  have hprod : 0 < ∏ i : Fin d, ((α i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk : (0 : ℝ) < (((k - 1).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden : (0 : ℝ) < (((k - 1 + ∑ i : Fin d, α i).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact div_pos (mul_pos hprod hk) hden

/-- Unit normalization at the constant multi-index `α = 0`: `ballMonomialNormSq k 0 = 1`. -/
@[scoped simp]
theorem ballMonomialNormSq_zero (k d : ℕ) :
    ballMonomialNormSq k (0 : Fin d → ℕ) = 1 := by
  rw [ballMonomialNormSq_def]
  have hfac : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [hfac]

/-- **Exact Multinomial Power Expansion over Homogeneous Multi-Indices**:
`(∑_{i < d} x_i)^m = ∑_{|α| = m} (m! / ∏_i α_i!) ∏_i x_i^{α_i}`. -/
theorem multinomial_pow_eq_sum_homog (d : ℕ) :
    ∀ (m : ℕ) (x : Fin d → ℝ),
      (∑ i : Fin d, x i) ^ m =
        ∑ α ∈ homogIndices d m,
          ((m.factorial : ℝ) / ∏ i : Fin d, ((α i).factorial : ℝ)) *
            ∏ i : Fin d, x i ^ α i := by
  induction d with
  | zero =>
    intro m x
    cases m with
    | zero =>
      have hsing : homogIndices 0 0 = {Fin.elim0} := by
        ext α
        simp only [mem_homogIndices_iff, Finset.mem_singleton, Finset.univ_eq_empty,
          Finset.sum_empty, true_iff]
        ext i
        exact Fin.elim0 i
      rw [hsing, Finset.sum_singleton]
      simp
    | succ n =>
      have hemp : homogIndices 0 (n + 1) = ∅ := by
        ext α
        simp [mem_homogIndices_iff]
      rw [hemp, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty,
        zero_pow (Nat.succ_ne_zero n)]
  | succ d ih =>
    intro m x
    rw [Fin.sum_univ_castSucc, add_pow]
    have hstep :
        ∑ j ∈ Finset.range (m + 1),
            (∑ i : Fin d, x i.castSucc) ^ j * x (Fin.last d) ^ (m - j) * (m.choose j : ℝ) =
          ∑ j ∈ Finset.range (m + 1),
            ∑ β ∈ homogIndices d j,
              ((m.factorial : ℝ) /
                  ((∏ i : Fin d, ((β i).factorial : ℝ)) * (((m - j).factorial : ℕ) : ℝ))) *
                ((∏ i : Fin d, x i.castSucc ^ β i) * x (Fin.last d) ^ (m - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih j (fun i ↦ x i.castSucc), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hch : (m.choose j : ℝ) * (j.factorial : ℝ) * (((m - j).factorial : ℕ) : ℝ) =
          (m.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
      have hp_ne : ∏ i : Fin d, ((β i).factorial : ℝ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmj_ne : (((m - j).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hcoef : ((j.factorial : ℝ) / ∏ i : Fin d, ((β i).factorial : ℝ)) * (m.choose j : ℝ) =
          (m.factorial : ℝ) /
            ((∏ i : Fin d, ((β i).factorial : ℝ)) * (((m - j).factorial : ℕ) : ℝ)) := by
        field_simp [hp_ne, hmj_ne]
        linarith
      calc ((j.factorial : ℝ) / ∏ i : Fin d, ((β i).factorial : ℝ)) *
              (∏ i : Fin d, x i.castSucc ^ β i) * x (Fin.last d) ^ (m - j) * (m.choose j : ℝ)
          = (((j.factorial : ℝ) / ∏ i : Fin d, ((β i).factorial : ℝ)) * (m.choose j : ℝ)) *
              ((∏ i : Fin d, x i.castSucc ^ β i) * x (Fin.last d) ^ (m - j)) := by ring
        _ = _ := by rw [hcoef]
    rw [hstep, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Σ _ : ℕ, Fin d → ℕ) _ ↦ Fin.snoc (α := fun _ ↦ ℕ) p.2 (m - p.1))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_) (fun p _ ↦ ?_)
    · rw [Finset.mem_sigma, Finset.mem_range, mem_homogIndices_iff] at hp
      rw [mem_homogIndices_iff, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · rw [Finset.mem_sigma, Finset.mem_range, mem_homogIndices_iff] at hp₁ hp₂
      have hβ : p₁.2 = p₂.2 := funext fun i ↦ by
        have hi := congrFun heq i.castSucc
        simpa only [Fin.snoc_castSucc] using hi
      have hj : p₁.1 = p₂.1 := by rw [← hp₁.2, hβ, hp₂.2]
      exact Sigma.ext hj (heq_of_eq hβ)
    · rw [mem_homogIndices_iff, Fin.sum_univ_castSucc] at hα
      refine ⟨⟨∑ i : Fin d, α i.castSucc, fun i ↦ α i.castSucc⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, mem_homogIndices_iff]
        dsimp only
        exact ⟨by omega, rfl⟩
      · ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]
          omega
        · simp only [Fin.snoc_castSucc]
    · simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **Exact Homogeneous Monomial-Weight Generating Identity**: for `k ≥ 1`, `d, m : ℕ`, and
`x : Fin d → ℝ`,
`∑_{|α| = m} (ballMonomialNormSq k α)⁻¹ * ∏_i x_i^{α_i} = C(m + k - 1, m) * (∑_i x_i)^m`. -/
theorem sum_homog_inv_ballMonomialNormSq {d k m : ℕ} (hk : 1 ≤ k) (x : Fin d → ℝ) :
    ∑ α ∈ homogIndices d m, (ballMonomialNormSq k α)⁻¹ * ∏ i : Fin d, x i ^ α i =
      (Nat.choose (m + k - 1) m : ℝ) * (∑ i : Fin d, x i) ^ m := by
  rw [multinomial_pow_eq_sum_homog d m x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ i : Fin d, α i = m := mem_homogIndices_iff.mp hα
  rw [ballMonomialNormSq_def, hsum, inv_div]
  have hch_nat : Nat.choose (m + k - 1) m * m.factorial * (k - 1).factorial =
      (k - 1 + m).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := m + k - 1) (k := m) (by omega)
    have hsub : m + k - 1 - m = k - 1 := by omega
    have hadd : m + k - 1 = k - 1 + m := by omega
    rw [hsub] at h1
    rw [← hadd]
    exact h1
  have hch : (Nat.choose (m + k - 1) m : ℝ) * (m.factorial : ℝ) * (((k - 1).factorial : ℕ) : ℝ) =
      (((k - 1 + m).factorial : ℕ) : ℝ) := by
    exact_mod_cast hch_nat
  have hp_ne : ∏ i : Fin d, ((α i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcoef : (((k - 1 + m).factorial : ℕ) : ℝ) /
      ((∏ i : Fin d, ((α i).factorial : ℝ)) * (((k - 1).factorial : ℕ) : ℝ)) =
      (Nat.choose (m + k - 1) m : ℝ) *
        ((m.factorial : ℝ) / ∏ i : Fin d, ((α i).factorial : ℝ)) := by
    field_simp [hp_ne, hk_ne]
    linarith
  rw [hcoef, mul_assoc]

private theorem negative_binomial_partial_sum_step (r K : ℕ) (x : ℝ) :
    (1 - x) * ∑ m ∈ Finset.range K, (Nat.choose (m + r + 1) m : ℝ) * x ^ m =
      (∑ m ∈ Finset.range K, (Nat.choose (m + r) m : ℝ) * x ^ m) -
        (if K = 0 then (0 : ℝ) else (Nat.choose (K + r) (K - 1) : ℝ) * x ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    cases K with
    | zero =>
      simp only [Finset.sum_range_one, zero_add, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        mul_one, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, pow_one]
      ring
    | succ n =>
      rw [Finset.sum_range_succ, mul_add, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpas : (Nat.choose (n + 1 + r + 1) (n + 1) : ℝ) =
          (Nat.choose (n + 1 + r) n : ℝ) + (Nat.choose (n + 1 + r) (n + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ (n + 1 + r) n
      have hpow : x ^ (n + 1 + 1) = x ^ (n + 1) * x := pow_succ x (n + 1)
      have hrw : n + 1 + 1 + r = n + 1 + r + 1 := by omega
      rw [hrw, hpas, hpow]
      ring

/-- **Exact Truncated Negative-Binomial Series Upper Bound**: for every `k ≥ 1`, `K : ℕ`, and
`0 ≤ x < 1`, `∑_{m < K} C(m + k - 1, m) x^m ≤ (1 - x)^{-k}`. -/
theorem sum_choose_pow_le_inv_one_sub_pow {k : ℕ} (hk : 1 ≤ k) (K : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ m ∈ Finset.range K, (Nat.choose (m + k - 1) m : ℝ) * x ^ m ≤ ((1 - x) ^ k)⁻¹ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : ∀ m : ℕ, m + (r + 1) - 1 = m + r := fun m ↦ by omega
  simp_rw [hsub]
  clear hk hsub
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  induction r with
  | zero =>
    simp only [add_zero, Nat.choose_self, Nat.cast_one, one_mul, zero_add, pow_one]
    have hgeom : (1 - x) * ∑ m ∈ Finset.range K, x ^ m = 1 - x ^ K := by
      induction K with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hle : (1 - x) * ∑ m ∈ Finset.range K, x ^ m ≤ 1 := by linarith [pow_nonneg hx0 K]
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1mx.le)
    rwa [inv_mul_cancel_left₀ h1mx.ne', mul_one] at hmul
  | succ r ih =>
    have hstep := negative_binomial_partial_sum_step r K x
    have hrem_nn : 0 ≤ (if K = 0 then (0 : ℝ) else (Nat.choose (K + r) (K - 1) : ℝ) * x ^ K) := by
      split_ifs
      · exact le_rfl
      · positivity
    have hle1 : (1 - x) * ∑ m ∈ Finset.range K, (Nat.choose (m + r + 1) m : ℝ) * x ^ m ≤
        ((1 - x) ^ (r + 1))⁻¹ := by
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h1mx.le)
    rw [inv_mul_cancel_left₀ h1mx.ne'] at hdiv
    calc ∑ m ∈ Finset.range K, (Nat.choose (m + (r + 1)) m : ℝ) * x ^ m
        = ∑ m ∈ Finset.range K, (Nat.choose (m + r + 1) m : ℝ) * x ^ m := by
          refine Finset.sum_congr rfl fun m _ ↦ by rw [add_assoc]
      _ ≤ (1 - x)⁻¹ * ((1 - x) ^ (r + 1))⁻¹ := hdiv
      _ = ((1 - x) ^ (r + 1 + 1))⁻¹ := by
          rw [← mul_inv, ← pow_succ']

/-- Truncated weight-`k` Bergman reproducing kernel
`K_{k, <K}(z, w) = ∑_{|α| < K} (ballMonomialNormSq k α)⁻¹ z^α conj(w^α)` on `ℂ^d × ℂ^d`. -/
@[expose] def truncatedBallKernel (d k K : ℕ) (z w : Fin d → ℂ) : ℂ :=
  ∑ α ∈ ballMultiIndices d K,
    ((ballMonomialNormSq k α : ℂ)⁻¹) *
      (∏ i : Fin d, z i ^ α i) * starRingEnd ℂ (∏ i : Fin d, w i ^ α i)

/-- Definitional unfolding of `truncatedBallKernel`. -/
theorem truncatedBallKernel_def (d k K : ℕ) (z w : Fin d → ℂ) :
    truncatedBallKernel d k K z w =
      ∑ α ∈ ballMultiIndices d K,
        ((ballMonomialNormSq k α : ℂ)⁻¹) *
          (∏ i : Fin d, z i ^ α i) * starRingEnd ℂ (∏ i : Fin d, w i ^ α i) :=
  rfl

/-- Real diagonal of the truncated weight-`k` Bergman reproducing kernel:
`K_{k, <K}(z, z) = ∑_{|α| < K} (ballMonomialNormSq k α)⁻¹ ∏_i ‖z_i‖^(2 α_i)`. -/
@[expose] def truncatedBallKernelDiag (d k K : ℕ) (z : Fin d → ℂ) : ℝ :=
  ∑ α ∈ ballMultiIndices d K, (ballMonomialNormSq k α)⁻¹ * ∏ i : Fin d, ‖z i‖ ^ (2 * α i)

/-- Definitional unfolding of `truncatedBallKernelDiag`. -/
theorem truncatedBallKernelDiag_def (d k K : ℕ) (z : Fin d → ℂ) :
    truncatedBallKernelDiag d k K z =
      ∑ α ∈ ballMultiIndices d K, (ballMonomialNormSq k α)⁻¹ * ∏ i : Fin d, ‖z i‖ ^ (2 * α i) :=
  rfl

/-- Exact diagonal restriction
`truncatedBallKernel d k K z z = (truncatedBallKernelDiag d k K z : ℂ)`. -/
theorem truncatedBallKernel_self (d k K : ℕ) (z : Fin d → ℂ) :
    truncatedBallKernel d k K z z = (truncatedBallKernelDiag d k K z : ℂ) := by
  rw [truncatedBallKernel_def, truncatedBallKernelDiag_def]
  push_cast
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [mul_assoc]
  congr 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_prod, ← Finset.prod_pow,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_pow, ← pow_mul, mul_comm, Complex.ofReal_pow]

/-- Nonnegativity `0 ≤ truncatedBallKernelDiag d k K z`. -/
theorem truncatedBallKernelDiag_nonneg (d k K : ℕ) (z : Fin d → ℂ) :
    0 ≤ truncatedBallKernelDiag d k K z :=
  Finset.sum_nonneg fun α _ ↦
    mul_nonneg (inv_nonneg.mpr (ballMonomialNormSq_pos k α).le)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)

/-- Weighted Bergman/Petersson inner product on truncated jet spaces `J^(<K)`. -/
@[expose] def peterssonInner (d k K : ℕ) (c₁ c₂ : (Fin d → ℕ) → ℂ) : ℂ :=
  ∑ α ∈ ballMultiIndices d K, (ballMonomialNormSq k α : ℂ) * c₁ α * starRingEnd ℂ (c₂ α)

/-- Definitional unfolding of `peterssonInner`. -/
theorem peterssonInner_def (d k K : ℕ) (c₁ c₂ : (Fin d → ℕ) → ℂ) :
    peterssonInner d k K c₁ c₂ =
      ∑ α ∈ ballMultiIndices d K, (ballMonomialNormSq k α : ℂ) * c₁ α * starRingEnd ℂ (c₂ α) :=
  rfl

/-- Reproducing-kernel Taylor jet coefficient vector `k_w(α) = (ballMonomialNormSq k α)⁻¹ conj(w^α)`
representing the point-evaluation functional at `w`. -/
@[expose] def kernelJetCoeff (k : ℕ) {d : ℕ} (w : Fin d → ℂ) (α : Fin d → ℕ) : ℂ :=
  ((ballMonomialNormSq k α : ℂ)⁻¹) * starRingEnd ℂ (∏ i : Fin d, w i ^ α i)

/-- Definitional unfolding of `kernelJetCoeff`. -/
theorem kernelJetCoeff_def (k : ℕ) {d : ℕ} (w : Fin d → ℂ) (α : Fin d → ℕ) :
    kernelJetCoeff k w α =
      ((ballMonomialNormSq k α : ℂ)⁻¹) * starRingEnd ℂ (∏ i : Fin d, w i ^ α i) :=
  rfl

/-- Evaluation of `kernelJetCoeff k w` recovers the truncated Bergman reproducing kernel
`truncatedBallKernel d k K z w`. -/
theorem weightedJetEval_kernelJetCoeff (d k K : ℕ) (z w : Fin d → ℂ) :
    weightedJetEval d K (kernelJetCoeff k w) z = truncatedBallKernel d k K z w := by
  rw [weightedJetEval_def, truncatedBallKernel_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [kernelJetCoeff_def]
  ring

/-- **Exact Bergman Reproducing Formula on `J^(<K)`**: for every coefficient vector `c` and point
`z ∈ ℂ^d`, `peterssonInner d k K c (kernelJetCoeff k z) = weightedJetEval d K c z`. -/
theorem peterssonInner_kernelJetCoeff_eq_eval (d k K : ℕ)
    (c : (Fin d → ℕ) → ℂ) (z : Fin d → ℂ) :
    peterssonInner d k K c (kernelJetCoeff k z) = weightedJetEval d K c z := by
  rw [peterssonInner_def, weightedJetEval_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hne : (ballMonomialNormSq k α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ballMonomialNormSq_pos k α).ne'
  rw [kernelJetCoeff_def, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj]
  calc (ballMonomialNormSq k α : ℂ) * c α *
        ((ballMonomialNormSq k α : ℂ)⁻¹ * ∏ i : Fin d, z i ^ α i)
      = ((ballMonomialNormSq k α : ℂ) * (ballMonomialNormSq k α : ℂ)⁻¹) *
          (c α * ∏ i : Fin d, z i ^ α i) := by ring
    _ = c α * ∏ i : Fin d, z i ^ α i := by rw [mul_inv_cancel₀ hne, one_mul]

/-- **Exact Homogeneous Degree Decomposition of `truncatedBallKernelDiag`**: for `k ≥ 1`,
`truncatedBallKernelDiag d k K z = ∑_{m < K} C(m + k - 1, m) (ballNormSq z)^m`. -/
theorem truncatedBallKernelDiag_eq_sum_choose {d k : ℕ} (hk : 1 ≤ k) (K : ℕ) (z : Fin d → ℂ) :
    truncatedBallKernelDiag d k K z =
      ∑ m ∈ Finset.range K, (Nat.choose (m + k - 1) m : ℝ) * ballNormSq z ^ m := by
  rw [truncatedBallKernelDiag_def]
  have hpart :
      ∑ α ∈ ballMultiIndices d K,
          (ballMonomialNormSq k α)⁻¹ * ∏ i : Fin d, ‖z i‖ ^ (2 * α i) =
        ∑ m ∈ Finset.range K,
          ∑ α ∈ homogIndices d m,
            (ballMonomialNormSq k α)⁻¹ * ∏ i : Fin d, (‖z i‖ ^ 2) ^ α i := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, Fin d → ℕ) _ ↦ p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun α hα ↦ ?_) (fun p _ ↦ ?_)
    · rw [Finset.mem_sigma, Finset.mem_range, mem_homogIndices_iff] at hp
      rw [mem_ballMultiIndices_iff, hp.2]
      exact hp.1
    · rw [Finset.mem_sigma, Finset.mem_range, mem_homogIndices_iff] at hp₁ hp₂
      have hm : p₁.1 = p₂.1 := by rw [← hp₁.2, heq, hp₂.2]
      exact Sigma.ext hm (heq_of_eq heq)
    · rw [mem_ballMultiIndices_iff] at hα
      refine ⟨⟨∑ i : Fin d, α i, α⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_range, mem_homogIndices_iff]
      exact ⟨hα, rfl⟩
    · congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul]
  rw [hpart]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_homog_inv_ballMonomialNormSq hk (fun i ↦ ‖z i‖ ^ 2), ballNormSq_def]

/-- **Exact Truncated Bergman Kernel Upper Bound**: for `k ≥ 1`, every truncation order `K`, and
every `z ∈ B_d`, `truncatedBallKernelDiag d k K z ≤ ballBergmanKernelDiag k z`. -/
theorem truncatedBallKernelDiag_le_ballBergmanKernelDiag {d k : ℕ} (hk : 1 ≤ k) (K : ℕ)
    {z : Fin d → ℂ} (hz : InUnitBall z) :
    truncatedBallKernelDiag d k K z ≤ ballBergmanKernelDiag k z := by
  rw [truncatedBallKernelDiag_eq_sum_choose hk K z, ballBergmanKernelDiag_def]
  exact sum_choose_pow_le_inv_one_sub_pow hk K (ballNormSq_nonneg z) hz

end BergmanKernel

/-! ### Section 2: Weighted Petersson-to-Supremum Operator Norm Inequalities on `U(d, 1)` -/

section PeterssonToSupremum

/-- Weighted Bergman/Petersson $L^2$ norm squared on the truncated jet space `J^(<K)`:
`‖c‖_{A^2_k}^2 = ∑_{|α| < K} ballMonomialNormSq k α * ‖c α‖^2`. -/
@[expose] def peterssonNormSq (d k K : ℕ) (c : (Fin d → ℕ) → ℂ) : ℝ :=
  ∑ α ∈ ballMultiIndices d K, ballMonomialNormSq k α * ‖c α‖ ^ 2

/-- Definitional unfolding of `peterssonNormSq`. -/
theorem peterssonNormSq_def (d k K : ℕ) (c : (Fin d → ℕ) → ℂ) :
    peterssonNormSq d k K c =
      ∑ α ∈ ballMultiIndices d K, ballMonomialNormSq k α * ‖c α‖ ^ 2 :=
  rfl

/-- Nonnegativity `0 ≤ peterssonNormSq d k K c`. -/
theorem peterssonNormSq_nonneg (d k K : ℕ) (c : (Fin d → ℕ) → ℂ) :
    0 ≤ peterssonNormSq d k K c :=
  Finset.sum_nonneg fun α _ ↦ mul_nonneg (ballMonomialNormSq_pos k α).le (sq_nonneg _)

/-- Self-inner product identity: `peterssonInner d k K c c = (peterssonNormSq d k K c : ℂ)`. -/
theorem peterssonInner_self (d k K : ℕ) (c : (Fin d → ℕ) → ℂ) :
    peterssonInner d k K c c = (peterssonNormSq d k K c : ℂ) := by
  rw [peterssonInner_def, peterssonNormSq_def]
  push_cast
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Exact Petersson norm squared of the reproducing-kernel section `kernelJetCoeff k z`:
`peterssonNormSq d k K (kernelJetCoeff k z) = truncatedBallKernelDiag d k K z`. -/
theorem peterssonNormSq_kernelJetCoeff (d k K : ℕ) (z : Fin d → ℂ) :
    peterssonNormSq d k K (kernelJetCoeff k z) = truncatedBallKernelDiag d k K z := by
  rw [peterssonNormSq_def, truncatedBallKernelDiag_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hw_pos : 0 < ballMonomialNormSq k α := ballMonomialNormSq_pos k α
  rw [kernelJetCoeff_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
    Complex.norm_conj, norm_prod, mul_pow, inv_pow, ← Finset.prod_pow]
  have hprod : ∏ i : Fin d, ‖z i ^ α i‖ ^ 2 = ∏ i : Fin d, ‖z i‖ ^ (2 * α i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [norm_pow, ← pow_mul, mul_comm]
  rw [hprod]
  field_simp [hw_pos.ne']

/-- Pointwise weight-`k` Petersson norm squared `(1 - ‖z‖^2)^k * ‖f z‖^2` of a section `f` on
`B_d`. -/
@[expose] def peterssonPointNormSq (k : ℕ) {d : ℕ} (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℝ :=
  (1 - ballNormSq z) ^ k * ‖f z‖ ^ 2

/-- Definitional unfolding of `peterssonPointNormSq`. -/
theorem peterssonPointNormSq_def (k : ℕ) {d : ℕ} (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    peterssonPointNormSq k f z = (1 - ballNormSq z) ^ k * ‖f z‖ ^ 2 :=
  rfl

/-- **Exact `U(d, 1)` Invariance of Pointwise Petersson Norm** for weight-`k` holomorphic modular
sections: if `f (g · z) = j(g, z)^k * f z`, then `peterssonPointNormSq k f (g · z) =
peterssonPointNormSq k f z`. -/
theorem peterssonPointNormSq_unitary_invariant (k : ℕ) {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {z : Fin d → ℂ} (hz : InUnitBall z) {f : (Fin d → ℂ) → ℂ}
    (hf : f (unitaryBallAct g z) = unitaryAutomorphyFactor g z ^ k * f z) :
    peterssonPointNormSq k f (unitaryBallAct g z) = peterssonPointNormSq k f z := by
  have hj_ne : ‖unitaryAutomorphyFactor g z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (unitaryAutomorphyFactor_ne_zero hg hz)
  rw [peterssonPointNormSq_def, peterssonPointNormSq_def,
    one_sub_ballNormSq_unitaryBallAct hg hz, hf, norm_mul, norm_pow, mul_pow, div_pow,
    ← pow_mul, ← pow_mul, mul_comm k 2]
  field_simp [hj_ne]

/-- **Reproducing-Kernel Point Evaluation Bound** on `J^(<K)`:
`‖weightedJetEval d K c z‖^2 ≤ truncatedBallKernelDiag d k K z * peterssonNormSq d k K c`. -/
theorem norm_weightedJetEval_sq_le_kernel_mul_petersson (d k K : ℕ)
    (c : (Fin d → ℕ) → ℂ) (z : Fin d → ℂ) :
    ‖weightedJetEval d K c z‖ ^ 2 ≤
      truncatedBallKernelDiag d k K z * peterssonNormSq d k K c := by
  have htri : ‖weightedJetEval d K c z‖ ≤
      ∑ α ∈ ballMultiIndices d K,
        ((ballMonomialNormSq k α)⁻¹.sqrt * ∏ i : Fin d, ‖z i‖ ^ α i) *
          ((ballMonomialNormSq k α).sqrt * ‖c α‖) := by
    rw [weightedJetEval_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    have hw_pos : 0 < ballMonomialNormSq k α := ballMonomialNormSq_pos k α
    have hsqrt_cancel :
        (ballMonomialNormSq k α)⁻¹.sqrt * (ballMonomialNormSq k α).sqrt = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne', Real.sqrt_one]
    rw [norm_mul, norm_prod]
    have hp : ∏ i : Fin d, ‖z i ^ α i‖ = ∏ i : Fin d, ‖z i‖ ^ α i :=
      Finset.prod_congr rfl fun i _ ↦ norm_pow _ _
    rw [hp]
    refine le_of_eq ?_
    calc ‖c α‖ * ∏ i : Fin d, ‖z i‖ ^ α i
        = ((ballMonomialNormSq k α)⁻¹.sqrt * (ballMonomialNormSq k α).sqrt) *
            (‖c α‖ * ∏ i : Fin d, ‖z i‖ ^ α i) := by rw [hsqrt_cancel, one_mul]
      _ = ((ballMonomialNormSq k α)⁻¹.sqrt * ∏ i : Fin d, ‖z i‖ ^ α i) *
            ((ballMonomialNormSq k α).sqrt * ‖c α‖) := by ring
  have hsq : ‖weightedJetEval d K c z‖ ^ 2 ≤
      (∑ α ∈ ballMultiIndices d K,
        ((ballMonomialNormSq k α)⁻¹.sqrt * ∏ i : Fin d, ‖z i‖ ^ α i) *
          ((ballMonomialNormSq k α).sqrt * ‖c α‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := finset_sum_mul_sq_le_sq_mul_sq (ballMultiIndices d K)
    (fun α ↦ (ballMonomialNormSq k α)⁻¹.sqrt * ∏ i : Fin d, ‖z i‖ ^ α i)
    (fun α ↦ (ballMonomialNormSq k α).sqrt * ‖c α‖)
  have hl : ∑ α ∈ ballMultiIndices d K,
        ((ballMonomialNormSq k α)⁻¹.sqrt * ∏ i : Fin d, ‖z i‖ ^ α i) ^ 2 =
      truncatedBallKernelDiag d k K z := by
    rw [truncatedBallKernelDiag_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hw_nn : 0 ≤ (ballMonomialNormSq k α)⁻¹ := inv_nonneg.mpr (ballMonomialNormSq_pos k α).le
    rw [mul_pow, Real.sq_sqrt hw_nn, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
  have hr : ∑ α ∈ ballMultiIndices d K, ((ballMonomialNormSq k α).sqrt * ‖c α‖) ^ 2 =
      peterssonNormSq d k K c := by
    rw [peterssonNormSq_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (ballMonomialNormSq_pos k α).le]
  rw [hl, hr] at hcs
  exact hsq.trans hcs

/-- **Sharp Attainment of the Reproducing-Kernel Point-Evaluation Norm**: for the kernel section
`kernelJetCoeff k z`, equality holds in `norm_weightedJetEval_sq_le_kernel_mul_petersson`. -/
theorem norm_weightedJetEval_kernelJetCoeff_eq (d k K : ℕ) (z : Fin d → ℂ) :
    ‖weightedJetEval d K (kernelJetCoeff k z) z‖ ^ 2 =
      truncatedBallKernelDiag d k K z * peterssonNormSq d k K (kernelJetCoeff k z) := by
  rw [weightedJetEval_kernelJetCoeff, truncatedBallKernel_self, Complex.norm_real,
    Real.norm_of_nonneg (truncatedBallKernelDiag_nonneg d k K z),
    peterssonNormSq_kernelJetCoeff, sq]

/-- **Uniform Weighted Petersson-to-Supremum Operator Norm Inequality on `B_d`**: for every weight
`k ≥ 1`, every truncation order `K`, every coefficient vector `c`, and every `z ∈ B_d`,
`(1 - ‖z‖^2)^k * ‖weightedJetEval d K c z‖^2 ≤ peterssonNormSq d k K c`. -/
theorem peterssonPointNormSq_weightedJetEval_le {d k : ℕ} (hk : 1 ≤ k) (K : ℕ)
    (c : (Fin d → ℕ) → ℂ) {z : Fin d → ℂ} (hz : InUnitBall z) :
    peterssonPointNormSq k (weightedJetEval d K c) z ≤ peterssonNormSq d k K c := by
  have h1mz_pos : 0 < (1 - ballNormSq z) ^ k := pow_pos (one_sub_ballNormSq_pos hz) k
  have hk_le : truncatedBallKernelDiag d k K z ≤ ((1 - ballNormSq z) ^ k)⁻¹ := by
    simpa only [ballBergmanKernelDiag_def] using
      truncatedBallKernelDiag_le_ballBergmanKernelDiag hk K hz
  have hmul : (1 - ballNormSq z) ^ k * truncatedBallKernelDiag d k K z ≤ 1 := by
    calc (1 - ballNormSq z) ^ k * truncatedBallKernelDiag d k K z
        ≤ (1 - ballNormSq z) ^ k * ((1 - ballNormSq z) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_left hk_le h1mz_pos.le
      _ = 1 := mul_inv_cancel₀ h1mz_pos.ne'
  rw [peterssonPointNormSq_def]
  calc (1 - ballNormSq z) ^ k * ‖weightedJetEval d K c z‖ ^ 2
      ≤ (1 - ballNormSq z) ^ k *
          (truncatedBallKernelDiag d k K z * peterssonNormSq d k K c) :=
        mul_le_mul_of_nonneg_left (norm_weightedJetEval_sq_le_kernel_mul_petersson d k K c z)
          h1mz_pos.le
    _ = ((1 - ballNormSq z) ^ k * truncatedBallKernelDiag d k K z) * peterssonNormSq d k K c := by
        ring
    _ ≤ 1 * peterssonNormSq d k K c :=
        mul_le_mul_of_nonneg_right hmul (peterssonNormSq_nonneg d k K c)
    _ = peterssonNormSq d k K c := one_mul _

/-- **Sharp Origin Attainment of Unit Petersson-to-Supremum Norm**: for `K ≥ 1` and any constant
section `c_const = fun α ↦ if α = 0 then a else 0`,
`peterssonPointNormSq k (weightedJetEval d K c_const) 0 = peterssonNormSq d k K c_const`. -/
theorem peterssonPointNormSq_const_zero_eq {d k K : ℕ} (hK : 1 ≤ K) (a : ℂ) :
    peterssonPointNormSq k (weightedJetEval d K (fun α ↦ if α = 0 then a else 0)) 0 =
      peterssonNormSq d k K (fun α ↦ if α = 0 then a else 0) := by
  have h0_mem : (0 : Fin d → ℕ) ∈ ballMultiIndices d K := by
    rw [mem_ballMultiIndices_iff]
    simp
    omega
  have heval : weightedJetEval d K (fun α ↦ if α = 0 then a else 0) 0 = a := by
    rw [weightedJetEval_def, Finset.sum_eq_single (0 : Fin d → ℕ)]
    · simp
    · intro α _ hα
      simp [hα]
    · intro hnot
      exact absurd h0_mem hnot
  have hpet : peterssonNormSq d k K (fun α ↦ if α = 0 then a else 0) = ‖a‖ ^ 2 := by
    rw [peterssonNormSq_def, Finset.sum_eq_single (0 : Fin d → ℕ)]
    · simp [ballMonomialNormSq_zero]
    · intro α _ hα
      simp [hα]
    · intro hnot
      exact absurd h0_mem hnot
  rw [peterssonPointNormSq_def, ballNormSq_zero, sub_zero, one_pow, one_mul, heval, hpet]

/-- **Compact-Ball Supremum Bound from Weighted Petersson Norm**: for `k ≥ 1`, `0 ≤ ρ < 1`, and
`ballNormSq z ≤ ρ^2`,
`‖weightedJetEval d K c z‖^2 ≤ ((1 - ρ^2)^k)⁻¹ * peterssonNormSq d k K c`. -/
theorem norm_weightedJetEval_sq_le_compact {d k : ℕ} (hk : 1 ≤ k) (K : ℕ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {z : Fin d → ℂ} (hzρ : ballNormSq z ≤ ρ ^ 2)
    (c : (Fin d → ℕ) → ℂ) :
    ‖weightedJetEval d K c z‖ ^ 2 ≤ ((1 - ρ ^ 2) ^ k)⁻¹ * peterssonNormSq d k K c := by
  have hz : InUnitBall z := by
    change ballNormSq z < 1
    nlinarith
  have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1mρ_le : 1 - ρ ^ 2 ≤ 1 - ballNormSq z := by linarith
  have hpow_le : (1 - ρ ^ 2) ^ k ≤ (1 - ballNormSq z) ^ k :=
    pow_le_pow_left₀ h1mρ.le h1mρ_le k
  have hbase := peterssonPointNormSq_weightedJetEval_le hk K c hz
  rw [peterssonPointNormSq_def] at hbase
  have hmul : (1 - ρ ^ 2) ^ k * ‖weightedJetEval d K c z‖ ^ 2 ≤ peterssonNormSq d k K c :=
    (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)).trans hbase
  have hpow_pos : 0 < (1 - ρ ^ 2) ^ k := pow_pos h1mρ k
  calc ‖weightedJetEval d K c z‖ ^ 2
      = ((1 - ρ ^ 2) ^ k)⁻¹ * ((1 - ρ ^ 2) ^ k * ‖weightedJetEval d K c z‖ ^ 2) := by
        rw [inv_mul_cancel_left₀ hpow_pos.ne']
    _ ≤ ((1 - ρ ^ 2) ^ k)⁻¹ * peterssonNormSq d k K c :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpow_pos.le)

/-- **`U(d, 1)`-Moved Supremum Bound for Weight-`k` Automorphic Sections**: if `f` satisfies the
weight-`k` modular law `f (g · z) = j(g, z)^k * f z` and has pointwise Petersson density bounded by
`peterssonPointNormSq k f z ≤ peterssonNormSq d k K c`, then
`‖f (g · z)‖^2 ≤ ‖j(g, z)‖^(2 k) * ballBergmanKernelDiag k z * peterssonNormSq d k K c`. -/
theorem norm_automorphic_section_sq_le_moved {d k K : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {z : Fin d → ℂ} (hz : InUnitBall z) {f : (Fin d → ℂ) → ℂ}
    (hf : f (unitaryBallAct g z) = unitaryAutomorphyFactor g z ^ k * f z)
    {c : (Fin d → ℕ) → ℂ} (hpet : peterssonPointNormSq k f z ≤ peterssonNormSq d k K c) :
    ‖f (unitaryBallAct g z)‖ ^ 2 ≤
      ‖unitaryAutomorphyFactor g z‖ ^ (2 * k) *
        ballBergmanKernelDiag k z * peterssonNormSq d k K c := by
  have h1mz_pos : 0 < (1 - ballNormSq z) ^ k := pow_pos (one_sub_ballNormSq_pos hz) k
  rw [peterssonPointNormSq_def] at hpet
  have hfz : ‖f z‖ ^ 2 ≤ ballBergmanKernelDiag k z * peterssonNormSq d k K c := by
    rw [ballBergmanKernelDiag_def]
    calc ‖f z‖ ^ 2 = ((1 - ballNormSq z) ^ k)⁻¹ * ((1 - ballNormSq z) ^ k * ‖f z‖ ^ 2) := by
          rw [inv_mul_cancel_left₀ h1mz_pos.ne']
      _ ≤ ((1 - ballNormSq z) ^ k)⁻¹ * peterssonNormSq d k K c :=
          mul_le_mul_of_nonneg_left hpet (inv_nonneg.mpr h1mz_pos.le)
  rw [hf, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hfz (pow_nonneg (norm_nonneg _) _)

end PeterssonToSupremum

/-! ### Section 3: Weighted Petersson-to-Derivative Inequalities & Exact Stirling Scaling -/

section PeterssonToDerivativeAndStirling

/-- Exact multi-index partial derivative at the origin `∂^α P(0) = (∏_i α_i!) * c(α)` for a
holomorphic Taylor jet `P(z) = ∑ c(α) z^α`. -/
@[expose] def originPartialDeriv {d : ℕ} (c : (Fin d → ℕ) → ℂ) (α : Fin d → ℕ) : ℂ :=
  (∏ i : Fin d, ((α i).factorial : ℂ)) * c α

/-- Definitional unfolding of `originPartialDeriv`. -/
theorem originPartialDeriv_def {d : ℕ} (c : (Fin d → ℕ) → ℂ) (α : Fin d → ℕ) :
    originPartialDeriv c α = (∏ i : Fin d, ((α i).factorial : ℂ)) * c α :=
  rfl

/-- Exact squared operator norm `(∏_i α_i!) * ((k - 1 + |α|)! / (k - 1)!)` of the origin
`α`-th partial derivative functional on the weight-`k` Bergman space `A^2_k(B_d)`. -/
@[expose] def derivOpNormSq (k : ℕ) {d : ℕ} (α : Fin d → ℕ) : ℝ :=
  (∏ i : Fin d, ((α i).factorial : ℝ)) *
    ((((k - 1 + ∑ i : Fin d, α i).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ))

/-- Definitional unfolding of `derivOpNormSq`. -/
theorem derivOpNormSq_def (k : ℕ) {d : ℕ} (α : Fin d → ℕ) :
    derivOpNormSq k α =
      (∏ i : Fin d, ((α i).factorial : ℝ)) *
        ((((k - 1 + ∑ i : Fin d, α i).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ)) :=
  rfl

/-- Strict positivity `0 < derivOpNormSq k α`. -/
theorem derivOpNormSq_pos (k : ℕ) {d : ℕ} (α : Fin d → ℕ) : 0 < derivOpNormSq k α := by
  rw [derivOpNormSq_def]
  have hprod : 0 < ∏ i : Fin d, ((α i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnum : (0 : ℝ) < (((k - 1 + ∑ i : Fin d, α i).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden : (0 : ℝ) < (((k - 1).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact mul_pos hprod (div_pos hnum hden)

/-- Exact reciprocal factorization
`derivOpNormSq k α * ballMonomialNormSq k α = (∏_i α_i!)^2`. -/
theorem derivOpNormSq_mul_ballMonomialNormSq (k : ℕ) {d : ℕ} (α : Fin d → ℕ) :
    derivOpNormSq k α * ballMonomialNormSq k α = (∏ i : Fin d, ((α i).factorial : ℝ)) ^ 2 := by
  rw [derivOpNormSq_def, ballMonomialNormSq_def]
  have hnum_ne : (((k - 1 + ∑ i : Fin d, α i).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hnum_ne, hden_ne]

/-- **Sharp Weighted Petersson-to-Derivative Operator Norm Inequality at the Origin**: for every
`α ∈ ballMultiIndices d K`,
`‖originPartialDeriv c α‖^2 ≤ derivOpNormSq k α * peterssonNormSq d k K c`. -/
theorem norm_originPartialDeriv_sq_le_peterssonNormSq {d k K : ℕ}
    {α : Fin d → ℕ} (hα : α ∈ ballMultiIndices d K) (c : (Fin d → ℕ) → ℂ) :
    ‖originPartialDeriv c α‖ ^ 2 ≤ derivOpNormSq k α * peterssonNormSq d k K c := by
  have hterm : ballMonomialNormSq k α * ‖c α‖ ^ 2 ≤ peterssonNormSq d k K c := by
    rw [peterssonNormSq_def]
    exact Finset.single_le_sum (f := fun β ↦ ballMonomialNormSq k β * ‖c β‖ ^ 2)
      (fun β _ ↦ mul_nonneg (ballMonomialNormSq_pos k β).le (sq_nonneg _)) hα
  have hnorm : ‖originPartialDeriv c α‖ ^ 2 =
      derivOpNormSq k α * (ballMonomialNormSq k α * ‖c α‖ ^ 2) := by
    rw [originPartialDeriv_def, norm_mul, norm_prod, mul_pow]
    have hp : ∏ i : Fin d, ‖((α i).factorial : ℂ)‖ = ∏ i : Fin d, ((α i).factorial : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ Complex.norm_natCast _
    rw [hp, ← mul_assoc, derivOpNormSq_mul_ballMonomialNormSq]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left hterm (derivOpNormSq_pos k α).le

/-- **Sharp Attainment of the Petersson-to-Derivative Operator Norm** on the single monomial
`e_α(β) = if β = α then 1 else 0`. -/
theorem norm_originPartialDeriv_sq_eq_monomial {d k K : ℕ}
    {α : Fin d → ℕ} (hα : α ∈ ballMultiIndices d K) :
    ‖originPartialDeriv (fun β ↦ if β = α then (1 : ℂ) else 0) α‖ ^ 2 =
      derivOpNormSq k α * peterssonNormSq d k K (fun β ↦ if β = α then (1 : ℂ) else 0) := by
  have hpet : peterssonNormSq d k K (fun β ↦ if β = α then (1 : ℂ) else 0) =
      ballMonomialNormSq k α := by
    rw [peterssonNormSq_def, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [hβα]
    · intro hnot
      exact absurd hα hnot
  rw [hpet, derivOpNormSq_mul_ballMonomialNormSq, originPartialDeriv_def]
  simp only [↓reduceIte, mul_one, norm_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ Complex.norm_natCast _

/-- **Homogeneous Degree-`m` Hilbert–Schmidt Petersson-to-Derivative Bound**: for every `m < K`,
`∑_{|α| = m} ‖∂^α P(0)‖^2 / (∏_i α_i!) ≤ ((k - 1 + m)! / (k - 1)!) * peterssonNormSq d k K c`. -/
theorem sum_homog_norm_originPartialDeriv_sq_le {d k m K : ℕ} (hm : m < K)
    (c : (Fin d → ℕ) → ℂ) :
    ∑ α ∈ homogIndices d m,
        ‖originPartialDeriv c α‖ ^ 2 / (∏ i : Fin d, ((α i).factorial : ℝ)) ≤
      ((((k - 1 + m).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ)) *
        peterssonNormSq d k K c := by
  have hsub : homogIndices d m ⊆ ballMultiIndices d K := fun α hα ↦ by
    rw [mem_ballMultiIndices_iff, mem_homogIndices_iff.mp hα]
    exact hm
  have hterm : ∀ α ∈ homogIndices d m,
      ‖originPartialDeriv c α‖ ^ 2 / (∏ i : Fin d, ((α i).factorial : ℝ)) =
        ((((k - 1 + m).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ)) *
          (ballMonomialNormSq k α * ‖c α‖ ^ 2) := fun α hα ↦ by
    have hdeg : ∑ i : Fin d, α i = m := mem_homogIndices_iff.mp hα
    have hp_ne : ∏ i : Fin d, ((α i).factorial : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnorm : ‖originPartialDeriv c α‖ ^ 2 =
        (∏ i : Fin d, ((α i).factorial : ℝ)) ^ 2 * ‖c α‖ ^ 2 := by
      rw [originPartialDeriv_def, norm_mul, norm_prod, mul_pow]
      congr 2
      exact Finset.prod_congr rfl fun i _ ↦ Complex.norm_natCast _
    rw [hnorm, ballMonomialNormSq_def, hdeg]
    have hnum_ne : (((k - 1 + m).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hp_ne, hnum_ne, hden_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, peterssonNormSq_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ ↦
      mul_nonneg (ballMonomialNormSq_pos k β).le (sq_nonneg _))
    (by positivity)

/-- **1D Cauchy-Integral Petersson-to-Derivative Bound on Concentric Circles `|z| = R`**: for
`k ≥ 1`, `m < K`, and `0 < R < 1`, combining `UnitaryBallPolydisc.cauchy_coeff_bound_of_circle_sup`
with the weighted Petersson-to-supremum bound gives
`‖(m! : ℂ) * a m‖^2 ≤ ((m!)^2 / (R^(2 m) * (1 - R^2)^k)) * peterssonNormSq 1 k K (fun α ↦ a (α 0))`.
-/
theorem cauchy_petersson_deriv_bound {k m K : ℕ} (hk : 1 ≤ k) (hm : m < K)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (a : ℕ → ℂ) :
    ‖((m.factorial : ℂ) * a m)‖ ^ 2 ≤
      ((m.factorial : ℝ) ^ 2 / (R ^ (2 * m) * (1 - R ^ 2) ^ k)) *
        peterssonNormSq 1 k K (fun α ↦ a (α 0)) := by
  let c : (Fin 1 → ℕ) → ℂ := fun α ↦ a (α 0)
  have hpet_nn : 0 ≤ peterssonNormSq 1 k K c := peterssonNormSq_nonneg 1 k K c
  have h1mR : 0 < 1 - R ^ 2 := by nlinarith
  let M : ℝ := Real.sqrt (((1 - R ^ 2) ^ k)⁻¹ * peterssonNormSq 1 k K c)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = ((1 - R ^ 2) ^ k)⁻¹ * peterssonNormSq 1 k K c :=
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (pow_pos h1mR k).le) hpet_nn)
  have hcircle : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      ‖∑ j ∈ Finset.range K, a j * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j‖ ≤ M := by
    intro θ _
    let z : Fin 1 → ℂ := fun _ ↦ (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z 0‖ = R := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_ball : ballNormSq z ≤ R ^ 2 := by
      rw [ballNormSq_def, Fin.sum_univ_one, hz_norm]
    have heq : ∑ j ∈ Finset.range K, a j * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j =
        weightedJetEval 1 K c z := by
      rw [weightedJetEval_def]
      refine Finset.sum_bij (fun j _ _ ↦ j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
        (fun α hα ↦ ?_) (fun j _ ↦ ?_)
      · rw [mem_ballMultiIndices_iff, Fin.sum_univ_one]
        exact Finset.mem_range.mp hj
      · exact congrFun h 0
      · rw [mem_ballMultiIndices_iff, Fin.sum_univ_one] at hα
        exact ⟨α 0, Finset.mem_range.mpr hα, funext fun i ↦ by rw [Fin.eq_zero i]⟩
      · simp only [c, Fin.prod_univ_one, z]
    rw [heq]
    have hsup := norm_weightedJetEval_sq_le_compact hk K hR0.le hR1 hz_ball c
    rw [← hM_sq] at hsup
    nlinarith [norm_nonneg (weightedJetEval 1 K c z)]
  have hcauchy := (cauchy_coeff_bound_of_circle_sup hm hR0 a hcircle).2
  have hsq : ‖((m.factorial : ℂ) * a m)‖ ^ 2 ≤ ((m.factorial : ℝ) * M / R ^ m) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcauchy 2
  rw [div_pow, mul_pow, hM_sq, ← pow_mul, mul_comm m 2] at hsq
  have hR_ne : R ^ (2 * m) ≠ 0 := (pow_pos hR0 (2 * m)).ne'
  have h1mR_ne : (1 - R ^ 2) ^ k ≠ 0 := (pow_pos h1mR k).ne'
  calc ‖((m.factorial : ℂ) * a m)‖ ^ 2
      ≤ (m.factorial : ℝ) ^ 2 * (((1 - R ^ 2) ^ k)⁻¹ * peterssonNormSq 1 k K c) / R ^ (2 * m) :=
        hsq
    _ = ((m.factorial : ℝ) ^ 2 / (R ^ (2 * m) * (1 - R ^ 2) ^ k)) * peterssonNormSq 1 k K c := by
        field_simp [hR_ne, h1mR_ne]

/-- Optimal Cauchy-saddle factor `(m + k)^(m + k) / (m^m * k^k)` obtained by minimizing
`(R^(2 m) * (1 - R^2)^k)⁻¹` at the saddle radius `R = √(m / (m + k))`. -/
@[expose] def saddleDerivFactor (k m : ℕ) : ℝ :=
  (((m + k : ℕ) : ℝ) ^ (m + k)) / ((m : ℝ) ^ m * (k : ℝ) ^ k)

/-- Definitional unfolding of `saddleDerivFactor`. -/
theorem saddleDerivFactor_def (k m : ℕ) :
    saddleDerivFactor k m = (((m + k : ℕ) : ℝ) ^ (m + k)) / ((m : ℝ) ^ m * (k : ℝ) ^ k) :=
  rfl

/-- Strict positivity `0 < saddleDerivFactor k m` for `1 ≤ k` and `1 ≤ m`. -/
theorem saddleDerivFactor_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    0 < saddleDerivFactor k m := by
  rw [saddleDerivFactor_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (pow_pos hmk_pos _) (mul_pos (pow_pos hm_pos _) (pow_pos hk_pos _))

/-- **Optimal Saddle-Point Cauchy-Petersson Derivative Bound** at `R = √(m / (m + k))`:
for `1 ≤ k`, `1 ≤ m`, and `m < K`,
`‖(m! : ℂ) * a m‖^2 ≤ (m!)^2 * saddleDerivFactor k m * peterssonNormSq 1 k K (fun α ↦ a (α 0))`.
-/
theorem optimal_saddle_petersson_deriv_bound {k m K : ℕ}
    (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmK : m < K) (a : ℕ → ℂ) :
    ‖((m.factorial : ℂ) * a m)‖ ^ 2 ≤
      (m.factorial : ℝ) ^ 2 * saddleDerivFactor k m *
        peterssonNormSq 1 k K (fun α ↦ a (α 0)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hmk_pos : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by linarith
  let R : ℝ := Real.sqrt ((m : ℝ) / ((m : ℝ) + (k : ℝ)))
  have hR_sq : R ^ 2 = (m : ℝ) / ((m : ℝ) + (k : ℝ)) :=
    Real.sq_sqrt (div_nonneg hm_pos.le hmk_pos.le)
  have hR0 : 0 < R := Real.sqrt_pos.mpr (div_pos hm_pos hmk_pos)
  have hR1 : R < 1 := by
    have hlt : (m : ℝ) / ((m : ℝ) + (k : ℝ)) < 1 := (div_lt_one hmk_pos).mpr (by linarith)
    nlinarith
  have h1mR : 1 - R ^ 2 = (k : ℝ) / ((m : ℝ) + (k : ℝ)) := by
    rw [hR_sq]
    field_simp [hmk_pos.ne']
    ring
  have hbase := cauchy_petersson_deriv_bound hk hmK hR0 hR1 a
  have hfactor :
      (m.factorial : ℝ) ^ 2 / (R ^ (2 * m) * (1 - R ^ 2) ^ k) =
        (m.factorial : ℝ) ^ 2 * saddleDerivFactor k m := by
    rw [pow_mul, h1mR, hR_sq, saddleDerivFactor_def, Nat.cast_add, div_pow, div_pow]
    have hpow_add : ((m : ℝ) + (k : ℝ)) ^ (m + k) =
        ((m : ℝ) + (k : ℝ)) ^ m * ((m : ℝ) + (k : ℝ)) ^ k := pow_add _ m k
    rw [hpow_add]
    have h1 : (m : ℝ) ^ m ≠ 0 := (pow_pos hm_pos m).ne'
    have h2 : (k : ℝ) ^ k ≠ 0 := (pow_pos hk_pos k).ne'
    have h3 : ((m : ℝ) + (k : ℝ)) ^ m ≠ 0 := (pow_pos hmk_pos m).ne'
    have h4 : ((m : ℝ) + (k : ℝ)) ^ k ≠ 0 := (pow_pos hmk_pos k).ne'
    field_simp [h1, h2, h3, h4]
  rwa [hfactor] at hbase

/-- **Algebraic Dominance of Saddle Constant over Exact Bergman Derivative Norm**: for `1 ≤ k` and
`1 ≤ m`, `derivOpNormSq k (fun _ : Fin 1 ↦ m) ≤ (m!)^2 * saddleDerivFactor k m`. -/
theorem derivOpNormSq_one_le_saddle {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    derivOpNormSq k (fun _ : Fin 1 ↦ m) ≤ (m.factorial : ℝ) ^ 2 * saddleDerivFactor k m := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hchoose_le : (Nat.choose (m + k - 1) m : ℝ) ≤ saddleDerivFactor k m := by
    have hch1 : Nat.choose (m + k - 1) m ≤ Nat.choose (m + k) m :=
      Nat.choose_le_choose m (by omega)
    have hterm : (Nat.choose (m + k) m : ℝ) * (m : ℝ) ^ m * (k : ℝ) ^ k ≤
        (((m + k : ℕ) : ℝ) ^ (m + k)) := by
      rw [Nat.cast_add, add_pow]
      have hmem : m ∈ Finset.range (m + k + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ (m : ℝ) ^ j * (k : ℝ) ^ (m + k - j) * (Nat.choose (m + k) j : ℝ))
        (fun j _ ↦ by positivity) hmem
      have hsub : m + k - m = k := Nat.add_sub_cancel_left m k
      rw [hsub] at hsingle
      linarith
    have hch1_r : (Nat.choose (m + k - 1) m : ℝ) ≤ (Nat.choose (m + k) m : ℝ) :=
      Nat.cast_le.mpr hch1
    have hden_pos : 0 < (m : ℝ) ^ m * (k : ℝ) ^ k := mul_pos (pow_pos hm_pos m) (pow_pos hk_pos k)
    rw [saddleDerivFactor_def, le_div_iff₀ hden_pos]
    calc (Nat.choose (m + k - 1) m : ℝ) * ((m : ℝ) ^ m * (k : ℝ) ^ k)
        ≤ (Nat.choose (m + k) m : ℝ) * ((m : ℝ) ^ m * (k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hch1_r hden_pos.le
      _ = (Nat.choose (m + k) m : ℝ) * (m : ℝ) ^ m * (k : ℝ) ^ k := by ring
      _ ≤ (((m + k : ℕ) : ℝ) ^ (m + k)) := hterm
  have heq : derivOpNormSq k (fun _ : Fin 1 ↦ m) =
      (m.factorial : ℝ) ^ 2 * (Nat.choose (m + k - 1) m : ℝ) := by
    rw [derivOpNormSq_def, Fin.prod_univ_one, Fin.sum_univ_one]
    have hch_nat : Nat.choose (m + k - 1) m * m.factorial * (k - 1).factorial =
        (k - 1 + m).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (n := m + k - 1) (k := m) (by omega)
      have hsub : m + k - 1 - m = k - 1 := by omega
      have hadd : m + k - 1 = k - 1 + m := by omega
      rw [hsub] at h1
      rw [← hadd]
      exact h1
    have hch : (Nat.choose (m + k - 1) m : ℝ) * (m.factorial : ℝ) *
        (((k - 1).factorial : ℕ) : ℝ) = (((k - 1 + m).factorial : ℕ) : ℝ) := by
      exact_mod_cast hch_nat
    have hk_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hk_ne]
    nlinarith
  rw [heq]
  exact mul_le_mul_of_nonneg_left hchoose_le (sq_nonneg _)

/-- **Elementary Non-Asymptotic Pochhammer Scaling Bounds**: for `1 ≤ k` and every `m : ℕ`,
`k^m ≤ (k - 1 + m)! / (k - 1)! ≤ (k - 1 + m)^m`. -/
theorem pochhammer_ge_pow_and_le_pow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (k : ℝ) ^ m ≤
        ((((k - 1 + m).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ)) ∧
      ((((k - 1 + m).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ)) ≤
        (((k - 1 + m : ℕ) : ℝ) ^ m) := by
  have hk_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  induction m with
  | zero =>
    simp [hk_ne]
  | succ m ih =>
    have hfac : (((k - 1 + (m + 1)).factorial : ℕ) : ℝ) =
        ((k - 1 + (m + 1) : ℕ) : ℝ) * (((k - 1 + m).factorial : ℕ) : ℝ) := by
      have hnat : (k - 1 + (m + 1)).factorial = (k - 1 + (m + 1)) * (k - 1 + m).factorial := by
        rw [show k - 1 + (m + 1) = (k - 1 + m) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast hnat
    have hdiv :
        (((k - 1 + (m + 1)).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ) =
          ((k - 1 + (m + 1) : ℕ) : ℝ) *
            ((((k - 1 + m).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ)) := by
      rw [hfac, mul_div_assoc]
    rw [hdiv]
    refine ⟨?_, ?_⟩
    · have hkm : (k : ℝ) ≤ ((k - 1 + (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ k - 1 + (m + 1) by omega)
      rw [pow_succ']
      exact mul_le_mul hkm ih.1 (by positivity) (by positivity)
    · have hbase : ((k - 1 + m : ℕ) : ℝ) ≤ ((k - 1 + (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show k - 1 + m ≤ k - 1 + (m + 1) by omega)
      have hpow : ((k - 1 + m : ℕ) : ℝ) ^ m ≤ ((k - 1 + (m + 1) : ℕ) : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) hbase m
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (ih.2.trans hpow) (by positivity)

/-- **Exact Two-Sided Logarithmic Stirling Bounds for the 1D Bergman Derivative Operator Norm**:
for `2 ≤ k` and `1 ≤ m`, bridging `HarmonicStirlingRem.one_le_stirling_log_rem` and
`HarmonicStirlingRem.stirling_log_rem_le_one_add_log` yields explicit upper and lower bounds on
`log(derivOpNormSq k (fun _ : Fin 1 ↦ m))` with error at most `log m + log(k - 1 + m) + log(k - 1)`.
-/
theorem log_derivOpNormSq_one_stirling_bounds {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    let n := k - 1 + m
    let r := k - 1
    let main :=
      (m : ℝ) * Real.log (m : ℝ) + (n : ℝ) * Real.log (n : ℝ) -
        (r : ℝ) * Real.log (r : ℝ) - 2 * (m : ℝ) + 1
    main - Real.log (r : ℝ) ≤ Real.log (derivOpNormSq k (fun _ : Fin 1 ↦ m)) ∧
      Real.log (derivOpNormSq k (fun _ : Fin 1 ↦ m)) ≤
        main + Real.log (m : ℝ) + Real.log (n : ℝ) := by
  dsimp only
  have hr1 : 1 ≤ k - 1 := by omega
  have hn1 : 1 ≤ k - 1 + m := by omega
  have hfac_m_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_n_ne : (((k - 1 + m).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_r_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlog_eq : Real.log (derivOpNormSq k (fun _ : Fin 1 ↦ m)) =
      Real.log (m.factorial : ℝ) + Real.log (((k - 1 + m).factorial : ℕ) : ℝ) -
        Real.log (((k - 1).factorial : ℕ) : ℝ) := by
    rw [derivOpNormSq_def, Fin.prod_univ_one, Fin.sum_univ_one,
      Real.log_mul hfac_m_ne (div_ne_zero hfac_n_ne hfac_r_ne),
      Real.log_div hfac_n_ne hfac_r_ne]
    ring
  have hmlo := one_le_stirling_log_rem hm
  have hmhi := stirling_log_rem_le_one_add_log hm
  have hnlo := one_le_stirling_log_rem hn1
  have hnhi := stirling_log_rem_le_one_add_log hn1
  have hrlo := one_le_stirling_log_rem hr1
  have hrhi := stirling_log_rem_le_one_add_log hr1
  have hcast : ((k - 1 + m : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + (m : ℝ) := Nat.cast_add (k - 1) m
  rw [hlog_eq]
  constructor <;> linarith

/-- **Exact Logarithmic Identity for `saddleDerivFactor`**: for `1 ≤ k` and `1 ≤ m`,
`log(saddleDerivFactor k m) = (m + k) * log(m + k) - m * log m - k * log k`. -/
theorem log_saddleDerivFactor_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Real.log (saddleDerivFactor k m) =
      ((m + k : ℕ) : ℝ) * Real.log ((m + k : ℕ) : ℝ) -
        (m : ℝ) * Real.log (m : ℝ) - (k : ℝ) * Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [saddleDerivFactor_def,
    Real.log_div (pow_pos hmk_pos _).ne' (mul_pos (pow_pos hm_pos _) (pow_pos hk_pos _)).ne',
    Real.log_mul (pow_pos hm_pos _).ne' (pow_pos hk_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow]
  ring

/-- **Exact Two-Sided Logarithmic Stirling Bounds for `(m!)^2 * saddleDerivFactor k m`**: for
`1 ≤ k` and `1 ≤ m`, `log((m!)^2 * saddleDerivFactor k m)` lies between
`(m + k) log(m + k) + m log m - k log k - 2 m + 2` and the same expression plus `2 log m`. -/
theorem log_factorial_sq_saddle_stirling_bounds {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    let main :=
      ((m + k : ℕ) : ℝ) * Real.log ((m + k : ℕ) : ℝ) +
        (m : ℝ) * Real.log (m : ℝ) - (k : ℝ) * Real.log (k : ℝ) - 2 * (m : ℝ) + 2
    main ≤ Real.log ((m.factorial : ℝ) ^ 2 * saddleDerivFactor k m) ∧
      Real.log ((m.factorial : ℝ) ^ 2 * saddleDerivFactor k m) ≤
        main + 2 * Real.log (m : ℝ) := by
  dsimp only
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsad_ne : saddleDerivFactor k m ≠ 0 := (saddleDerivFactor_pos hk hm).ne'
  rw [Real.log_mul (pow_ne_zero 2 hfac_ne) hsad_ne, Real.log_pow,
    log_saddleDerivFactor_eq hk hm]
  have hmlo := one_le_stirling_log_rem hm
  have hmhi := stirling_log_rem_le_one_add_log hm
  norm_num
  constructor <;> linarith

end PeterssonToDerivativeAndStirling

/-! ### Section 4: Closed `0`-Binder Concrete Non-Vacuity Realization -/

section ConcreteWitness

private theorem isUnitarySig_diag_phase_two :
    IsUnitarySig 2 (Matrix.diagonal ![Complex.I, (-1 : ℂ), (1 : ℂ)]) := by
  change (Matrix.diagonal ![Complex.I, (-1 : ℂ), (1 : ℂ)])ᴴ *
      Matrix.diagonal (fun i : Fin 3 ↦ if i = Fin.last 2 then (-1 : ℂ) else 1) *
      Matrix.diagonal ![Complex.I, (-1 : ℂ), (1 : ℂ)] =
    Matrix.diagonal (fun i : Fin 3 ↦ if i = Fin.last 2 then (-1 : ℂ) else 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- Closed `0`-binder non-vacuity realization of `BergmanReproducingKernel`:
verifies the exact `B_2` Bergman kernel diagonal `64/27` at `k = 3`, `z = (1/2, 0)`,
the exact `U(2, 1)` Bergman kernel transformation law on the nontrivial unitary diagonal matrix
`diag(i, -1, 1)`, sharp Petersson-to-supremum attainment at `z = 0`, exact origin derivative
operator norm attainment (`derivOpNormSq 3 (1, 1) = 12`), and the 1D saddle constant
`saddleDerivFactor 2 2 = 16` dominating `derivOpNormSq 2 (2) = 12`. -/
theorem bergmanReproducingKernel_ground_realization :
    ballBergmanKernelDiag 3 (![(1 / 2 : ℂ), 0]) = 64 / 27 ∧
      ballBergmanKernel 3
          (unitaryBallAct (Matrix.diagonal ![Complex.I, (-1 : ℂ), (1 : ℂ)]) ![(1 / 2 : ℂ), 0])
          (unitaryBallAct (Matrix.diagonal ![Complex.I, (-1 : ℂ), (1 : ℂ)]) ![0, (1 / 2 : ℂ)]) =
        unitaryAutomorphyFactor (Matrix.diagonal ![Complex.I, (-1 : ℂ), (1 : ℂ)])
            ![(1 / 2 : ℂ), 0] ^ 3 *
          starRingEnd ℂ
            (unitaryAutomorphyFactor (Matrix.diagonal ![Complex.I, (-1 : ℂ), (1 : ℂ)])
              ![0, (1 / 2 : ℂ)]) ^ 3 *
          ballBergmanKernel 3 ![(1 / 2 : ℂ), 0] ![0, (1 / 2 : ℂ)] ∧
      peterssonPointNormSq 3
          (weightedJetEval 2 3 (fun α ↦ if α = 0 then (1 : ℂ) else 0)) 0 =
        peterssonNormSq 2 3 3 (fun α ↦ if α = 0 then (1 : ℂ) else 0) ∧
      derivOpNormSq 3 (![1, 1]) = 12 ∧
      saddleDerivFactor 2 2 = 16 ∧
      derivOpNormSq 2 (fun _ : Fin 1 ↦ 2) ≤
        ((2 : ℕ).factorial : ℝ) ^ 2 * saddleDerivFactor 2 2 := by
  have hz_norm : ballNormSq (![(1 / 2 : ℂ), 0]) = 1 / 4 := by
    rw [ballNormSq_def, Fin.sum_univ_two]
    norm_num
  have hw_norm : ballNormSq (![0, (1 / 2 : ℂ)]) = 1 / 4 := by
    rw [ballNormSq_def, Fin.sum_univ_two]
    norm_num
  have hz_ball : InUnitBall (![(1 / 2 : ℂ), 0]) := by
    change ballNormSq (![(1 / 2 : ℂ), 0]) < 1
    rw [hz_norm]
    norm_num
  have hw_ball : InUnitBall (![0, (1 / 2 : ℂ)]) := by
    change ballNormSq (![0, (1 / 2 : ℂ)]) < 1
    rw [hw_norm]
    norm_num
  have hdiag : ballBergmanKernelDiag 3 (![(1 / 2 : ℂ), 0]) = 64 / 27 := by
    rw [ballBergmanKernelDiag_def, hz_norm]
    norm_num
  have htrans := ballBergmanKernel_unitary_transform 3 isUnitarySig_diag_phase_two hz_ball hw_ball
  have hsup := peterssonPointNormSq_const_zero_eq (d := 2) (k := 3) (K := 3) (by decide) (1 : ℂ)
  have hderiv : derivOpNormSq 3 (![1, 1]) = 12 := by
    rw [derivOpNormSq_def, Fin.prod_univ_two, Fin.sum_univ_two]
    norm_num [Nat.factorial]
  have hsad : saddleDerivFactor 2 2 = 16 := by
    rw [saddleDerivFactor_def]
    norm_num
  have hdom := derivOpNormSq_one_le_saddle (k := 2) (m := 2) (by decide) (by decide)
  exact ⟨hdiag, htrans, hsup, hderiv, hsad, hdom⟩

end ConcreteWitness

end PaperLib.BergmanReproducingKernel
