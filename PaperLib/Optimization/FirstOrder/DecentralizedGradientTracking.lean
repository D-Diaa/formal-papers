/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SymmetricScaling
public import PaperLib.Optimization.FirstOrder.StrongSmooth

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adapt-Then-Combine Decentralized Gradient Tracking

Coordinate-free consensus contraction and linear convergence theory for the Adapt-Then-Combine
(ATC) decentralized gradient tracking algorithm minimizing a finite-sum objective
`F(x) = (1 / |V|) ∑ j, h j x` over an arbitrary real inner product space `E` and finite agent
network `V`:

1. **Node averages and orthogonal variance decomposition (`Optimization.nodeMean`)**:
   empirical network average `((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, x j`, linearity,
   zero-sum centering (`Optimization.sum_sub_nodeMean_eq_zero`), orthogonal variance identity
   (`Optimization.sum_norm_sub_eq_sum_norm_sub_nodeMean_add`), and variance-minimality and
   mean-error bounds (`Optimization.sum_norm_sub_nodeMean_sq_le`,
   `Optimization.norm_nodeMean_sub_sq_le`).
2. **Doubly stochastic mixing and consensus contraction (`Optimization.mixVec`,
   `Optimization.IsConsensusContraction`)**: matrix-vector network mixing, mean preservation under
   `Matrix.IsDoublyStochastic` (`Optimization.sum_mixVec_eq_of_isDoublyStochastic`,
   `Optimization.nodeMean_mixVec_eq_of_isDoublyStochastic`), scalar consensus contraction, the
   uniform-averaging witness (`Optimization.isConsensusContraction_uniform`), and coordinate-free
   lifting to arbitrary real inner product spaces via finite-dimensional orthonormal bases
   (`Optimization.IsConsensusContraction.sum_norm_mixVec_sub_nodeMean_sq_le`).
3. **ATC gradient tracking dynamics (`Optimization.atcGtStep`, `Optimization.atcGtTrajectory`)**:
   single-step and time-varying trajectory recurrences, exact mean update
   (`Optimization.nodeMean_atcGtStep_fst`), and exact gradient-tracking sum invariants
   (`Optimization.sum_atcGtStep_snd_eq`, `Optimization.sum_atcGtTrajectory_snd_eq`).
4. **Lyapunov contraction and geometric linear convergence (`Optimization.gtLyapunov`)**:
   one-step coupled Lyapunov contraction (`Optimization.gtLyapunov_atcGtStep_le`) and explicit
   geometric rate bounds along time-varying doubly stochastic mixing sequences
   (`Optimization.gtLyapunov_atcGtTrajectory_le`, `Optimization.norm_atcGtTrajectory_sub_le`).
5. **Positive and step-size sharpness witnesses (`Optimization.gt_finTwo_linear_witness`,
   `Optimization.gt_stepsize_sharpness_witness`)**: heterogeneous two-agent linear witness
   and step-size expansion counterexample on `Fin 2 → ℝ`.

## Main declarations

- **Node averages**: `Optimization.nodeMean`, `Optimization.nodeMean_def`,
  `Optimization.nodeMean_apply`, `Optimization.nodeMean_const`, `Optimization.nodeMean_add`,
  `Optimization.nodeMean_sub`, `Optimization.nodeMean_smul`,
  `Optimization.sum_sub_nodeMean_eq_zero`, `Optimization.sum_norm_sub_eq_sum_norm_sub_nodeMean_add`,
  `Optimization.sum_norm_sub_nodeMean_sq_le`, `Optimization.norm_nodeMean_sub_sq_le`.
- **Network mixing & consensus contraction**: `Optimization.mixVec`, `Optimization.mixVec_def`,
  `Optimization.mixVec_apply`, `Optimization.mixVec_add`, `Optimization.mixVec_sub`,
  `Optimization.mixVec_smul`, `Optimization.sum_mixVec_eq_of_isDoublyStochastic`,
  `Optimization.nodeMean_mixVec_eq_of_isDoublyStochastic`, `Optimization.IsConsensusContraction`,
  `Optimization.isConsensusContraction_def`, `Optimization.isConsensusContraction_iff`,
  `Optimization.IsConsensusContraction.nonneg`, `Optimization.IsConsensusContraction.lt_one`,
  `Optimization.IsConsensusContraction.isDoublyStochastic`,
  `Optimization.IsConsensusContraction.mono`, `Optimization.isConsensusContraction_uniform`,
  `Optimization.IsConsensusContraction.sum_norm_mixVec_sub_nodeMean_sq_le`,
  `Optimization.sum_norm_mixVec_sq_le_of_isDoublyStochastic`.
- **ATC gradient tracking**: `Optimization.atcGtStep`, `Optimization.atcGtStep_def`,
  `Optimization.atcGtStep_fst`, `Optimization.atcGtStep_snd`, `Optimization.atcGtTrajectory`,
  `Optimization.atcGtTrajectory_def`, `Optimization.atcGtTrajectory_zero`,
  `Optimization.atcGtTrajectory_succ`, `Optimization.nodeMean_atcGtStep_fst`,
  `Optimization.sum_atcGtStep_snd_eq`, `Optimization.sum_atcGtTrajectory_snd_eq`.
- **Lyapunov & linear convergence**: `Optimization.gtLyapunov`, `Optimization.gtLyapunov_def`,
  `Optimization.gtLyapunov_apply`, `Optimization.gtLyapunov_nonneg`,
  `Optimization.norm_sub_sq_le_two_mul_gtLyapunov`,
  `Optimization.norm_sub_le_sqrt_two_mul_gtLyapunov`, `Optimization.gtLyapunov_atcGtStep_le`,
  `Optimization.gtLyapunov_atcGtTrajectory_le`, `Optimization.norm_atcGtTrajectory_sub_sq_le`,
  `Optimization.norm_atcGtTrajectory_sub_le`.
- **Witnesses**: `Optimization.gt_finTwo_linear_witness`,
  `Optimization.gt_stepsize_sharpness_witness`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. Node Averages and Orthogonal Consensus Variance Decomposition -/

section NodeMean

/-- Empirical network mean `((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, x j` of a node-indexed
family `x : V → E`. -/
noncomputable def nodeMean {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (x : V → E) : E :=
  ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, x j

/-- Definitional expansion of `Optimization.nodeMean`. -/
theorem nodeMean_def {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E] (x : V → E) :
    nodeMean x = ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, x j := rfl

/-- Evaluation formula for `Optimization.nodeMean`. -/
@[simp, grind =]
theorem nodeMean_apply {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E] (x : V → E) :
    nodeMean x = ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, x j := rfl

/-- The empirical mean of a constant node family on a nonempty index set equals that constant. -/
theorem nodeMean_const {V E : Type*} [Fintype V] [Nonempty V] [AddCommMonoid E] [Module ℝ E]
    (c : E) :
    nodeMean (fun _ : V ↦ c) = c := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [nodeMean_apply, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, one_div_mul_cancel hcard, one_smul]

/-- Additivity of `Optimization.nodeMean`. -/
theorem nodeMean_add {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E] (x y : V → E) :
    nodeMean (x + y) = nodeMean x + nodeMean y := by
  rw [nodeMean_apply, nodeMean_apply, nodeMean_apply]
  simp_rw [Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- Subtractivity of `Optimization.nodeMean`. -/
theorem nodeMean_sub {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E] (x y : V → E) :
    nodeMean (x - y) = nodeMean x - nodeMean y := by
  rw [nodeMean_apply, nodeMean_apply, nodeMean_apply]
  simp_rw [Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- Scalar homogeneity of `Optimization.nodeMean`. -/
theorem nodeMean_smul {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (a : ℝ) (x : V → E) :
    nodeMean (a • x) = a • nodeMean x := by
  rw [nodeMean_apply, nodeMean_apply]
  have h : (∑ j : V, (a • x) j) = a • ∑ j : V, x j := by
    simp only [Pi.smul_apply]
    rw [← Finset.smul_sum]
  rw [h, smul_comm]

/-- Centered node deviations `x j - nodeMean x` sum to zero across the network. -/
theorem sum_sub_nodeMean_eq_zero {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (x : V → E) :
    ∑ j : V, (x j - nodeMean x) = 0 := by
  by_cases hV : Fintype.card V = 0
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    simp
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hV
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      nodeMean_apply, smul_smul, mul_one_div_cancel hcard, one_smul, sub_self]

/-- **Orthogonal variance decomposition:** for any reference point `c : E` in a real inner product
space, `∑ j, ‖x j - c‖ ^ 2` equals
`∑ j, ‖x j - nodeMean x‖ ^ 2 + (Fintype.card V : ℝ) * ‖nodeMean x - c‖ ^ 2`. -/
theorem sum_norm_sub_eq_sum_norm_sub_nodeMean_add {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) (c : E) :
    ∑ j : V, ‖x j - c‖ ^ 2 =
      ∑ j : V, ‖x j - nodeMean x‖ ^ 2 + (Fintype.card V : ℝ) * ‖nodeMean x - c‖ ^ 2 := by
  have hsplit : ∀ j : V,
      ‖x j - c‖ ^ 2 =
        ‖x j - nodeMean x‖ ^ 2 + 2 * ⟪x j - nodeMean x, nodeMean x - c⟫_ℝ +
          ‖nodeMean x - c‖ ^ 2 := by
    intro j
    rw [show x j - c = (x j - nodeMean x) + (nodeMean x - c) by abel, norm_add_sq_real]
  have h1 : (∑ j : V, ‖x j - c‖ ^ 2) =
      (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
        2 * (∑ j : V, ⟪x j - nodeMean x, nodeMean x - c⟫_ℝ) +
        (∑ _j : V, ‖nodeMean x - c‖ ^ 2) := by
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : (∑ j : V, ⟪x j - nodeMean x, nodeMean x - c⟫_ℝ) = 0 := by
    rw [← sum_inner, sum_sub_nodeMean_eq_zero, inner_zero_left]
  rw [h1, h2, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The empirical mean minimizes the sum of squared Euclidean distances across nodes. -/
theorem sum_norm_sub_nodeMean_sq_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) (c : E) :
    ∑ j : V, ‖x j - nodeMean x‖ ^ 2 ≤ ∑ j : V, ‖x j - c‖ ^ 2 := by
  rw [sum_norm_sub_eq_sum_norm_sub_nodeMean_add x c]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- On a nonempty network, the squared distance from `nodeMean x` to `c` is bounded by the average
of the nodewise squared distances `‖x j - c‖ ^ 2`. -/
theorem norm_nodeMean_sub_sq_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : V → E) (c : E) :
    ‖nodeMean x - c‖ ^ 2 ≤ ((1 : ℝ) / (Fintype.card V : ℝ)) * ∑ j : V, ‖x j - c‖ ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hle : (Fintype.card V : ℝ) * ‖nodeMean x - c‖ ^ 2 ≤ ∑ j : V, ‖x j - c‖ ^ 2 := by
    rw [sum_norm_sub_eq_sum_norm_sub_nodeMean_add x c]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (1 : ℝ) / (Fintype.card V : ℝ))
  rwa [← mul_assoc, one_div_mul_cancel hcard_pos.ne', one_mul] at hmul

end NodeMean

/-! ### 2. Doubly Stochastic Mixing and Consensus Contraction -/

section ConsensusMixing

/-- Matrix-vector mixing `(mixVec W x) j = ∑ l : V, W j l • x l` over a finite network `V`. -/
def mixVec {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (x : V → E) (j : V) : E :=
  ∑ l : V, W j l • x l

/-- Definitional expansion of `Optimization.mixVec`. -/
theorem mixVec_def {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (x : V → E) (j : V) :
    mixVec W x j = ∑ l : V, W j l • x l := rfl

/-- Evaluation formula for `Optimization.mixVec`. -/
@[simp, grind =]
theorem mixVec_apply {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (x : V → E) (j : V) :
    mixVec W x j = ∑ l : V, W j l • x l := rfl

/-- Additivity of `Optimization.mixVec` in the node vector. -/
theorem mixVec_add {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (x y : V → E) :
    mixVec W (x + y) = mixVec W x + mixVec W y := by
  ext j
  rw [Pi.add_apply, mixVec_apply, mixVec_apply, mixVec_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ smul_add (W j l) (x l) (y l)

/-- Subtractivity of `Optimization.mixVec` in the node vector. -/
theorem mixVec_sub {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : Matrix V V ℝ) (x y : V → E) :
    mixVec W (x - y) = mixVec W x - mixVec W y := by
  ext j
  rw [Pi.sub_apply, mixVec_apply, mixVec_apply, mixVec_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ smul_sub (W j l) (x l) (y l)

/-- Scalar homogeneity of `Optimization.mixVec` in the node vector. -/
theorem mixVec_smul {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]
    (W : Matrix V V ℝ) (a : ℝ) (x : V → E) :
    mixVec W (a • x) = a • mixVec W x := by
  ext j
  rw [Pi.smul_apply, mixVec_apply, mixVec_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Pi.smul_apply, smul_comm]

/-- Mixing with a doubly stochastic matrix preserves the network sum of node vectors. -/
theorem sum_mixVec_eq_of_isDoublyStochastic {V E : Type*} [Fintype V]
    [AddCommMonoid E] [Module ℝ E] {W : Matrix V V ℝ} (hW : W.IsDoublyStochastic) (x : V → E) :
    ∑ j : V, mixVec W x j = ∑ l : V, x l := by
  simp only [mixVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul, hW.colSum_eq_one l, one_smul]

/-- Mixing with a doubly stochastic matrix preserves the empirical network mean `nodeMean`. -/
theorem nodeMean_mixVec_eq_of_isDoublyStochastic {V E : Type*} [Fintype V]
    [AddCommMonoid E] [Module ℝ E] {W : Matrix V V ℝ} (hW : W.IsDoublyStochastic) (x : V → E) :
    nodeMean (mixVec W x) = nodeMean x := by
  rw [nodeMean_apply, sum_mixVec_eq_of_isDoublyStochastic hW x, ← nodeMean_apply]

/-- A real square matrix `W` is a `lam`-consensus contraction (`0 ≤ lam < 1`) if `W` is doubly
stochastic and contracts centered scalar variance by at least `lam ^ 2`. -/
def IsConsensusContraction {V : Type*} [Fintype V] (W : Matrix V V ℝ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧ W.IsDoublyStochastic ∧
    ∀ v : V → ℝ,
      ∑ j : V, (mixVec W v j - nodeMean v) ^ 2 ≤ lam ^ 2 * ∑ l : V, (v l - nodeMean v) ^ 2

/-- Definitional expansion of `Optimization.IsConsensusContraction`. -/
theorem isConsensusContraction_def {V : Type*} [Fintype V] (W : Matrix V V ℝ) (lam : ℝ) :
    IsConsensusContraction W lam ↔
      0 ≤ lam ∧ lam < 1 ∧ W.IsDoublyStochastic ∧
        ∀ v : V → ℝ,
          ∑ j : V, (mixVec W v j - nodeMean v) ^ 2 ≤ lam ^ 2 * ∑ l : V, (v l - nodeMean v) ^ 2 :=
  Iff.rfl

/-- Characterization of `Optimization.IsConsensusContraction`. -/
@[simp, grind =]
theorem isConsensusContraction_iff {V : Type*} [Fintype V] (W : Matrix V V ℝ) (lam : ℝ) :
    IsConsensusContraction W lam ↔
      0 ≤ lam ∧ lam < 1 ∧ W.IsDoublyStochastic ∧
        ∀ v : V → ℝ,
          ∑ j : V, (mixVec W v j - nodeMean v) ^ 2 ≤ lam ^ 2 * ∑ l : V, (v l - nodeMean v) ^ 2 :=
  Iff.rfl

namespace IsConsensusContraction

/-- The consensus contraction coefficient `lam` is nonnegative. -/
theorem nonneg {V : Type*} [Fintype V] {W : Matrix V V ℝ} {lam : ℝ}
    (hW : IsConsensusContraction W lam) : 0 ≤ lam := hW.1

/-- The consensus contraction coefficient `lam` is strictly less than `1`. -/
theorem lt_one {V : Type*} [Fintype V] {W : Matrix V V ℝ} {lam : ℝ}
    (hW : IsConsensusContraction W lam) : lam < 1 := hW.2.1

/-- Every consensus-contractive matrix is doubly stochastic. -/
theorem isDoublyStochastic {V : Type*} [Fintype V] {W : Matrix V V ℝ} {lam : ℝ}
    (hW : IsConsensusContraction W lam) : W.IsDoublyStochastic := hW.2.2.1

/-- Scalar variance contraction bound of `Optimization.IsConsensusContraction`. -/
theorem scalar_contraction {V : Type*} [Fintype V] {W : Matrix V V ℝ} {lam : ℝ}
    (hW : IsConsensusContraction W lam) (v : V → ℝ) :
    ∑ j : V, (mixVec W v j - nodeMean v) ^ 2 ≤ lam ^ 2 * ∑ l : V, (v l - nodeMean v) ^ 2 :=
  hW.2.2.2 v

/-- Monotonicity of `Optimization.IsConsensusContraction` in `lam ≤ lam' < 1`. -/
theorem mono {V : Type*} [Fintype V] {W : Matrix V V ℝ} {lam lam' : ℝ}
    (hW : IsConsensusContraction W lam) (hlam : lam ≤ lam') (hlam' : lam' < 1) :
    IsConsensusContraction W lam' := by
  refine ⟨hW.nonneg.trans hlam, hlam', hW.isDoublyStochastic, fun v ↦ ?_⟩
  have hsq : lam ^ 2 ≤ lam' ^ 2 := sq_le_sq' (by linarith [hW.nonneg]) hlam
  exact (hW.scalar_contraction v).trans
    (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end IsConsensusContraction

/-- On any nonempty finite network, the uniform averaging matrix with entries `1 / Fintype.card V`
is a consensus contraction with coefficient `lam = 0`. -/
theorem isConsensusContraction_uniform {V : Type*} [Fintype V] [Nonempty V] :
    IsConsensusContraction (Matrix.of (fun _ _ : V ↦ (1 : ℝ) / (Fintype.card V : ℝ))) 0 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum_unif : ∑ _ : V, ((1 : ℝ) / (Fintype.card V : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard]
  refine ⟨le_rfl, zero_lt_one,
    ⟨fun _ _ ↦ by dsimp only [Matrix.of_apply]; positivity, fun _ ↦ hsum_unif, fun _ ↦ hsum_unif⟩,
    fun v ↦ ?_⟩
  have hmix : ∀ j : V,
      mixVec (Matrix.of (fun _ _ : V ↦ (1 : ℝ) / (Fintype.card V : ℝ))) v j = nodeMean v := by
    intro j
    rw [mixVec_apply, nodeMean_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [Matrix.of_apply]
    rw [smul_eq_mul]
  have hzero : ∀ j : V,
      (mixVec (Matrix.of (fun _ _ : V ↦ (1 : ℝ) / (Fintype.card V : ℝ))) v j - nodeMean v) ^ 2 =
        0 := fun j ↦ by rw [hmix j, sub_self, sq, mul_zero]
  simp_rw [hzero, Finset.sum_const_zero]
  simp

private lemma sum_norm_sq_eq_sum_inner_sq {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S]
    (u : V → E) (hu : ∀ j, u j ∈ S) :
    ∑ j : V, ‖u j‖ ^ 2 =
      ∑ k : Fin (Module.finrank ℝ S),
        ∑ j : V, ⟪((stdOrthonormalBasis ℝ S) k : E), u j⟫_ℝ ^ 2 := by
  classical
  let b := stdOrthonormalBasis ℝ S
  have hpt : ∀ j : V,
      ‖u j‖ ^ 2 = ∑ k : Fin (Module.finrank ℝ S), ⟪(b k : E), u j⟫_ℝ ^ 2 := by
    intro j
    let uS : S := ⟨u j, hu j⟩
    have hnorm : ‖u j‖ ^ 2 = ‖uS‖ ^ 2 := rfl
    rw [hnorm, ← b.sum_sq_norm_inner_right uS]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  simp_rw [hpt]
  exact Finset.sum_comm

/-- **Coordinate-free consensus contraction:** scalar consensus contraction extends with the exact
same contraction constant `lam ^ 2` to any real inner product space `E`, without completeness or
finite-dimensionality assumptions on `E`. -/
theorem IsConsensusContraction.sum_norm_mixVec_sub_nodeMean_sq_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix V V ℝ} {lam : ℝ}
    (hW : IsConsensusContraction W lam) (x : V → E) :
    ∑ j : V, ‖mixVec W x j - nodeMean x‖ ^ 2 ≤ lam ^ 2 * ∑ l : V, ‖x l - nodeMean x‖ ^ 2 := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  have hxS : ∀ j : V, x j ∈ S := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  have hmeanS : nodeMean x ∈ S := S.smul_mem _ (S.sum_mem fun j _ ↦ hxS j)
  have hmixS : ∀ j : V, mixVec W x j ∈ S := fun j ↦ S.sum_mem fun l _ ↦ S.smul_mem _ (hxS l)
  let b := stdOrthonormalBasis ℝ S
  rw [sum_norm_sq_eq_sum_inner_sq S (fun j ↦ mixVec W x j - nodeMean x)
    (fun j ↦ S.sub_mem (hmixS j) hmeanS)]
  rw [sum_norm_sq_eq_sum_inner_sq S (fun l ↦ x l - nodeMean x)
    (fun l ↦ S.sub_mem (hxS l) hmeanS)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let v : V → ℝ := fun j ↦ ⟪(b k : E), x j⟫_ℝ
  have hv_mean : nodeMean v = ⟪(b k : E), nodeMean x⟫_ℝ := by
    rw [nodeMean_apply, nodeMean_apply, smul_eq_mul, real_inner_smul_right, inner_sum]
  have hv_mix : ∀ j : V, mixVec W v j = ⟪(b k : E), mixVec W x j⟫_ℝ := fun j ↦ by
    rw [mixVec_apply, mixVec_apply, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_eq_mul, real_inner_smul_right]
  have hcongr1 :
      (∑ j : V, ⟪(b k : E), mixVec W x j - nodeMean x⟫_ℝ ^ 2) =
        ∑ j : V, (mixVec W v j - nodeMean v) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [inner_sub_right, hv_mix j, hv_mean]
  have hcongr2 :
      (∑ l : V, ⟪(b k : E), x l - nodeMean x⟫_ℝ ^ 2) = ∑ l : V, (v l - nodeMean v) ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ by rw [inner_sub_right, hv_mean]
  rw [hcongr1, hcongr2]
  exact hW.scalar_contraction v

private lemma sum_sq_mixVec_le_of_isDoublyStochastic {V : Type*} [Fintype V]
    {W : Matrix V V ℝ} (hW : W.IsDoublyStochastic) (v : V → ℝ) :
    ∑ j : V, mixVec W v j ^ 2 ≤ ∑ l : V, v l ^ 2 := by
  have hrow : ∀ j : V, mixVec W v j ^ 2 ≤ ∑ l : V, W j l * v l ^ 2 := by
    intro j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun l ↦ Real.sqrt (W j l)) (fun l ↦ Real.sqrt (W j l) * v l)
    have h1 : ∑ l : V, Real.sqrt (W j l) * (Real.sqrt (W j l) * v l) = mixVec W v j := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hW.nonneg j l), smul_eq_mul]
    have h2 : ∑ l : V, Real.sqrt (W j l) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hW.nonneg j _)]
      exact hW.rowSum_eq_one j
    have h3 : ∑ l : V, (Real.sqrt (W j l) * v l) ^ 2 = ∑ l : V, W j l * v l ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hW.nonneg j l)]
    rwa [h1, h2, one_mul, h3] at hcs
  calc
    ∑ j : V, mixVec W v j ^ 2
        ≤ ∑ j : V, ∑ l : V, W j l * v l ^ 2 := Finset.sum_le_sum fun j _ ↦ hrow j
    _ = ∑ l : V, ∑ j : V, W j l * v l ^ 2 := Finset.sum_comm
    _ = ∑ l : V, v l ^ 2 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_mul, hW.colSum_eq_one l, one_mul]

/-- Every doubly stochastic mixing operator is nonexpansive in the `ℓ^2(V; E)` squared norm on
any real inner product space `E`. -/
theorem sum_norm_mixVec_sq_le_of_isDoublyStochastic {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix V V ℝ}
    (hW : W.IsDoublyStochastic) (x : V → E) :
    ∑ j : V, ‖mixVec W x j‖ ^ 2 ≤ ∑ l : V, ‖x l‖ ^ 2 := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  have hxS : ∀ j : V, x j ∈ S := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  have hmixS : ∀ j : V, mixVec W x j ∈ S := fun j ↦ S.sum_mem fun l _ ↦ S.smul_mem _ (hxS l)
  let b := stdOrthonormalBasis ℝ S
  rw [sum_norm_sq_eq_sum_inner_sq S (mixVec W x) hmixS, sum_norm_sq_eq_sum_inner_sq S x hxS]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let v : V → ℝ := fun j ↦ ⟪(b k : E), x j⟫_ℝ
  have hv_mix : ∀ j : V, mixVec W v j = ⟪(b k : E), mixVec W x j⟫_ℝ := fun j ↦ by
    rw [mixVec_apply, mixVec_apply, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_eq_mul, real_inner_smul_right]
  have hcongr : (∑ j : V, ⟪(b k : E), mixVec W x j⟫_ℝ ^ 2) = ∑ j : V, mixVec W v j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hv_mix j]
  rw [hcongr]
  exact sum_sq_mixVec_le_of_isDoublyStochastic hW v

end ConsensusMixing

/-! ### 3. Adapt-Then-Combine Gradient Tracking Dynamics -/

section AtcGradientTracking

/-- One step of the Adapt-Then-Combine (ATC) decentralized gradient tracking algorithm with
mixing matrix `W`, local gradient maps `g : V → E → E`, and step size `α : ℝ`. -/
def atcGtStep {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : Matrix V V ℝ) (g : V → E → E) (α : ℝ) (x z : V → E) : (V → E) × (V → E) :=
  (fun j ↦ ∑ l : V, W j l • (x l - α • z l),
    fun j ↦ (∑ l : V, W j l • z l) + g j (∑ l : V, W j l • (x l - α • z l)) - g j (x j))

/-- Definitional expansion of `Optimization.atcGtStep`. -/
theorem atcGtStep_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : Matrix V V ℝ) (g : V → E → E) (α : ℝ) (x z : V → E) :
    atcGtStep W g α x z =
      (fun j ↦ ∑ l : V, W j l • (x l - α • z l),
        fun j ↦ (∑ l : V, W j l • z l) + g j (∑ l : V, W j l • (x l - α • z l)) - g j (x j)) :=
  rfl

/-- Primal iterate update of `Optimization.atcGtStep`. -/
@[simp, grind =]
theorem atcGtStep_fst {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : Matrix V V ℝ) (g : V → E → E) (α : ℝ) (x z : V → E) :
    (atcGtStep W g α x z).1 = fun j ↦ ∑ l : V, W j l • (x l - α • z l) := rfl

/-- Gradient-tracker update of `Optimization.atcGtStep`. -/
@[simp, grind =]
theorem atcGtStep_snd {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : Matrix V V ℝ) (g : V → E → E) (α : ℝ) (x z : V → E) :
    (atcGtStep W g α x z).2 =
      fun j ↦ (∑ l : V, W j l • z l) + g j (∑ l : V, W j l • (x l - α • z l)) - g j (x j) :=
  rfl

/-- Multi-step trajectory of ATC gradient tracking along a time-varying mixing sequence
`W : ℕ → Matrix V V ℝ` starting from `(x0, z0)`. -/
def atcGtTrajectory {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : ℕ → Matrix V V ℝ) (g : V → E → E) (α : ℝ) (x0 z0 : V → E) :
    ℕ → (V → E) × (V → E)
  | 0 => (x0, z0)
  | t + 1 =>
      let cur := atcGtTrajectory W g α x0 z0 t
      atcGtStep (W t) g α cur.1 cur.2

/-- Definitional equation for `Optimization.atcGtTrajectory`. -/
theorem atcGtTrajectory_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : ℕ → Matrix V V ℝ) (g : V → E → E) (α : ℝ) (x0 z0 : V → E) :
    atcGtTrajectory W g α x0 z0 =
      Nat.rec (x0, z0) (fun t cur ↦ atcGtStep (W t) g α cur.1 cur.2) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [atcGtTrajectory, ih]

/-- Initial state of `Optimization.atcGtTrajectory`. -/
@[simp, grind =]
theorem atcGtTrajectory_zero {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : ℕ → Matrix V V ℝ) (g : V → E → E) (α : ℝ) (x0 z0 : V → E) :
    atcGtTrajectory W g α x0 z0 0 = (x0, z0) := rfl

/-- Recursive step of `Optimization.atcGtTrajectory`. -/
@[simp, grind =]
theorem atcGtTrajectory_succ {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : ℕ → Matrix V V ℝ) (g : V → E → E) (α : ℝ) (x0 z0 : V → E) (t : ℕ) :
    atcGtTrajectory W g α x0 z0 (t + 1) =
      atcGtStep (W t) g α (atcGtTrajectory W g α x0 z0 t).1
        (atcGtTrajectory W g α x0 z0 t).2 := rfl

/-- When `W` is doubly stochastic, the network mean of the ATC primal update equals
`nodeMean x - α • nodeMean z`. -/
theorem nodeMean_atcGtStep_fst {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {W : Matrix V V ℝ} (hW : W.IsDoublyStochastic) (g : V → E → E) (α : ℝ) (x z : V → E) :
    nodeMean (atcGtStep W g α x z).1 = nodeMean x - α • nodeMean z := by
  have hmix : (atcGtStep W g α x z).1 = mixVec W (x - α • z) := rfl
  rw [hmix, nodeMean_mixVec_eq_of_isDoublyStochastic hW, nodeMean_sub, nodeMean_smul]

/-- **Exact gradient-tracking sum invariant:** when `W` is doubly stochastic and
`∑ j, z j = ∑ j, g j (x j)`, the updated gradient trackers satisfy
`∑ j, (atcGtStep W g α x z).2 j = ∑ j, g j ((atcGtStep W g α x z).1 j)`. -/
theorem sum_atcGtStep_snd_eq {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {W : Matrix V V ℝ} (hW : W.IsDoublyStochastic) (g : V → E → E) (α : ℝ) {x z : V → E}
    (hz : ∑ j : V, z j = ∑ j : V, g j (x j)) :
    ∑ j : V, (atcGtStep W g α x z).2 j = ∑ j : V, g j ((atcGtStep W g α x z).1 j) := by
  have hsum_z : ∑ j : V, (∑ l : V, W j l • z l) = ∑ j : V, g j (x j) := by
    rw [← hz]
    exact sum_mixVec_eq_of_isDoublyStochastic hW z
  simp only [atcGtStep_snd, atcGtStep_fst]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hsum_z, add_comm (∑ j : V, g j (x j)), add_assoc, add_neg_cancel, add_zero]

/-- Trajectory-level gradient-tracking invariant along a sequence of doubly stochastic matrices. -/
theorem sum_atcGtTrajectory_snd_eq {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {W : ℕ → Matrix V V ℝ} (hW : ∀ t : ℕ, (W t).IsDoublyStochastic)
    (g : V → E → E) (α : ℝ) {x0 z0 : V → E}
    (hz0 : ∑ j : V, z0 j = ∑ j : V, g j (x0 j)) (t : ℕ) :
    ∑ j : V, (atcGtTrajectory W g α x0 z0 t).2 j =
      ∑ j : V, g j ((atcGtTrajectory W g α x0 z0 t).1 j) := by
  induction t with
  | zero => exact hz0
  | succ t ih => exact sum_atcGtStep_snd_eq (hW t) g α ih

end AtcGradientTracking

/-! ### 4. Lyapunov Function and Geometric Linear Convergence -/

section LyapunovConvergence

/-- Coupled Qu–Li Lyapunov energy for ATC gradient tracking with consensus parameter `lam`,
step size `α`, and global minimizer `xStar`. -/
noncomputable def gtLyapunov {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (lam α : ℝ) (xStar : E) (x z : V → E) : ℝ :=
  ‖nodeMean x - xStar‖ ^ 2 + (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
    (16 * α ^ 2 / (1 - lam ^ 2) ^ 2) * (∑ j : V, ‖z j - nodeMean z‖ ^ 2)

/-- Definitional formula for `Optimization.gtLyapunov`. -/
theorem gtLyapunov_def {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam α : ℝ) (xStar : E) (x z : V → E) :
    gtLyapunov lam α xStar x z =
      ‖nodeMean x - xStar‖ ^ 2 + (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
        (16 * α ^ 2 / (1 - lam ^ 2) ^ 2) * (∑ j : V, ‖z j - nodeMean z‖ ^ 2) :=
  rfl

/-- Evaluation formula for `Optimization.gtLyapunov`. -/
@[simp, grind =]
theorem gtLyapunov_apply {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam α : ℝ) (xStar : E) (x z : V → E) :
    gtLyapunov lam α xStar x z =
      ‖nodeMean x - xStar‖ ^ 2 + (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
        (16 * α ^ 2 / (1 - lam ^ 2) ^ 2) * (∑ j : V, ‖z j - nodeMean z‖ ^ 2) :=
  rfl

/-- Nonnegativity of `Optimization.gtLyapunov`. -/
theorem gtLyapunov_nonneg {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam α : ℝ) (xStar : E) (x z : V → E) :
    0 ≤ gtLyapunov lam α xStar x z := by
  rw [gtLyapunov_apply]
  have h1 : 0 ≤ ‖nodeMean x - xStar‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∑ j : V, ‖x j - nodeMean x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ (16 * α ^ 2 / (1 - lam ^ 2) ^ 2) * (∑ j : V, ‖z j - nodeMean z‖ ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Each agent's squared distance to `xStar` is bounded by twice `Optimization.gtLyapunov`. -/
theorem norm_sub_sq_le_two_mul_gtLyapunov {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam α : ℝ) (xStar : E) (x z : V → E) (j : V) :
    ‖x j - xStar‖ ^ 2 ≤ 2 * gtLyapunov lam α xStar x z := by
  have htri : ‖x j - xStar‖ ^ 2 ≤ 2 * ‖x j - nodeMean x‖ ^ 2 + 2 * ‖nodeMean x - xStar‖ ^ 2 := by
    have h0 : 0 ≤ ‖(x j - nodeMean x) - (nodeMean x - xStar)‖ ^ 2 := sq_nonneg _
    have h1 : ‖x j - xStar‖ ^ 2 =
        ‖x j - nodeMean x‖ ^ 2 + 2 * ⟪x j - nodeMean x, nodeMean x - xStar⟫_ℝ +
          ‖nodeMean x - xStar‖ ^ 2 := by
      rw [show x j - xStar = (x j - nodeMean x) + (nodeMean x - xStar) by abel, norm_add_sq_real]
    rw [norm_sub_sq_real] at h0
    linarith
  have hterm : ‖x j - nodeMean x‖ ^ 2 ≤ ∑ l : V, ‖x l - nodeMean x‖ ^ 2 :=
    Finset.single_le_sum (fun l _ ↦ sq_nonneg (‖x l - nodeMean x‖)) (Finset.mem_univ j)
  have h3 : 0 ≤ (16 * α ^ 2 / (1 - lam ^ 2) ^ 2) * (∑ l : V, ‖z l - nodeMean z‖ ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [gtLyapunov_apply]
  linarith

/-- Each agent's Euclidean distance to `xStar` is bounded by `Real.sqrt (2 * gtLyapunov ...)`. -/
theorem norm_sub_le_sqrt_two_mul_gtLyapunov {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam α : ℝ) (xStar : E) (x z : V → E) (j : V) :
    ‖x j - xStar‖ ≤ Real.sqrt (2 * gtLyapunov lam α xStar x z) :=
  Real.le_sqrt_of_sq_le (norm_sub_sq_le_two_mul_gtLyapunov lam α xStar x z j)

private lemma young_norm_add_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) (u v : E) :
    ‖u + v‖ ^ 2 ≤ (1 + η) * ‖u‖ ^ 2 + (1 + 1 / η) * ‖v‖ ^ 2 := by
  have h0 : 0 ≤ ‖η • u - v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, real_inner_smul_left, mul_pow] at h0
  have hinner : 2 * ⟪u, v⟫_ℝ ≤ η * ‖u‖ ^ 2 + (1 / η) * ‖v‖ ^ 2 := by
    have hmul : 2 * η * ⟪u, v⟫_ℝ ≤ η ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / η)
    have hη0 : η ≠ 0 := hη.ne'
    have h1 : 1 / η * (2 * η * ⟪u, v⟫_ℝ) = 2 * ⟪u, v⟫_ℝ := by field_simp
    have h2 : 1 / η * (η ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) = η * ‖u‖ ^ 2 + (1 / η) * ‖v‖ ^ 2 := by
      field_simp
    rwa [h1, h2] at hdiv
  rw [norm_add_sq_real]
  linarith

private lemma norm_sub_sub_sq_le_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) :
    ‖u - v - w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have h1 : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖u + w‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖v - w‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real] at h1 h2
  rw [norm_sub_sq_real] at h3
  have hexp : ‖u - v - w‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * ⟪u, v⟫_ℝ - 2 * ⟪u, w⟫_ℝ + 2 * ⟪v, w⟫_ℝ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]
    ring
  linarith

private lemma hasLipschitzGrad_avg {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : V → E → ℝ} {g : V → E → E} {L : V → ℝ} {L_loc : ℝ}
    (hL_loc : 0 < L_loc) (hsmooth : ∀ j, TauCeti.HasLipschitzGrad (L j) (h j) (g j))
    (hL_le : ∀ j, L j ≤ L_loc) :
    TauCeti.HasLipschitzGrad L_loc
      (fun x : E ↦ ((1 : ℝ) / (Fintype.card V : ℝ)) * ∑ j : V, h j x)
      (fun x : E ↦ ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, g j x) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨hL_loc.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum_deriv :
        HasFDerivAt (fun z : E ↦ ∑ j : V, h j z) (∑ j : V, innerSL ℝ (g j x)) x := by
      convert HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hsmooth j).hasFDerivAt x
      simp
    refine HasFDerivAt.congr_fderiv
      (HasFDerivAt.const_smul hsum_deriv ((1 : ℝ) / (Fintype.card V : ℝ))) ?_
    ext v
    simp [Finset.mul_sum]
  · have hdiff :
        ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, g j x -
          ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, g j y =
          ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, (g j x - g j y) := by
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum_norm : ‖∑ j : V, (g j x - g j y)‖ ≤ (Fintype.card V : ℝ) * (L_loc * ‖x - y‖) := by
      calc
        ‖∑ j : V, (g j x - g j y)‖ ≤ ∑ j : V, ‖g j x - g j y‖ := norm_sum_le _ _
        _ ≤ ∑ _j : V, L_loc * ‖x - y‖ :=
            Finset.sum_le_sum fun j _ ↦ ((hsmooth j).mono (hL_le j)).lipschitz x y
        _ = (Fintype.card V : ℝ) * (L_loc * ‖x - y‖) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_norm
      (by positivity : 0 ≤ (1 : ℝ) / (Fintype.card V : ℝ))
    rwa [← mul_assoc, one_div_mul_cancel hcard_pos.ne', one_mul] at hmul

private lemma norm_avg_sub_sq_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : V → E) :
    ‖((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, u j‖ ^ 2 ≤
      ((1 : ℝ) / (Fintype.card V : ℝ)) * ∑ j : V, ‖u j‖ ^ 2 := by
  simpa [nodeMean_apply] using norm_nodeMean_sub_sq_le u 0

private lemma atcGtStep_mean_err_sq_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {h : V → E → ℝ} {g : V → E → E} {L : V → ℝ}
    {L_loc μ_bar α : ℝ} {xStar : E} {x z : V → E}
    (hL_loc : 0 < L_loc) (hμ_bar : 0 < μ_bar)
    (hsmooth : ∀ j, TauCeti.HasLipschitzGrad (L j) (h j) (g j))
    (hL_le : ∀ j, L j ≤ L_loc)
    (hstrong : StrongConvexOn univ μ_bar
      (fun u : E ↦ ((1 : ℝ) / (Fintype.card V : ℝ)) * ∑ j : V, h j u))
    (hstat : ∑ j : V, g j xStar = 0)
    (hW : W.IsDoublyStochastic)
    (hα_pos : 0 < α) (hα_gd : α ≤ 2 / (μ_bar + L_loc)) (hμα_le : μ_bar * α ≤ 1)
    (hz_inv : ∑ j : V, z j = ∑ j : V, g j (x j)) :
    ‖nodeMean (atcGtStep W g α x z).1 - xStar‖ ^ 2 ≤
      (1 - μ_bar * α) * ‖nodeMean x - xStar‖ ^ 2 +
        (2 * α * L_loc ^ 2 / μ_bar) * ∑ j : V, ‖x j - nodeMean x‖ ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  let xBar : E := nodeMean x
  let gAvg : E → E := fun u ↦ ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, g j u
  let gTil : E := ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, g j (x j)
  have hmean_next : nodeMean (atcGtStep W g α x z).1 = xBar - α • gTil := by
    rw [nodeMean_atcGtStep_fst hW, nodeMean_apply, nodeMean_apply, hz_inv]
    rfl
  have hsplit : nodeMean (atcGtStep W g α x z).1 - xStar =
      ((xBar - α • gAvg xBar) - xStar) + α • (gAvg xBar - gTil) := by
    rw [hmean_next, smul_sub]
    abel
  have hgd : ‖(xBar - α • gAvg xBar) - xStar‖ ≤ (1 - μ_bar * α) * ‖xBar - xStar‖ := by
    have hstar : xStar - α • gAvg xStar = xStar := by simp [gAvg, hstat]
    have hsm := hasLipschitzGrad_avg hL_loc hsmooth hL_le
    simpa only [gAvg, hstar] using
      TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
        hμ_bar hL_loc hstrong hsm hα_pos.le hα_gd hμα_le xBar xStar
  have hdiff_grad : ‖gAvg xBar - gTil‖ ^ 2 ≤ L_loc ^ 2 * ∑ j : V, ‖x j - xBar‖ ^ 2 := by
    have hsub : gAvg xBar - gTil =
        ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, (g j xBar - g j (x j)) := by
      simp only [gAvg, gTil, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hsub]
    have havg := norm_avg_sub_sq_le (fun j : V ↦ g j xBar - g j (x j))
    have hlip : ∑ j : V, ‖g j xBar - g j (x j)‖ ^ 2 ≤
        L_loc ^ 2 * ∑ j : V, ‖x j - xBar‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := ((hsmooth j).mono (hL_le j)).lipschitz xBar (x j)
      rw [norm_sub_rev xBar (x j)] at h1
      have hnn : 0 ≤ L_loc * ‖x j - xBar‖ := mul_nonneg hL_loc.le (norm_nonneg _)
      nlinarith [norm_nonneg (g j xBar - g j (x j))]
    have hinv_le : (1 : ℝ) / (Fintype.card V : ℝ) ≤ 1 := div_le_one_of_le₀ hcard_ge hcard_pos.le
    have hdiv_le := mul_le_of_le_one_left
      (mul_nonneg (sq_nonneg L_loc) (Finset.univ.sum_nonneg fun (j : V) _ ↦ sq_nonneg ‖x j - xBar‖))
      hinv_le
    exact havg.trans ((mul_le_mul_of_nonneg_left hlip (by positivity)).trans hdiv_le)
  have hyoung := young_norm_add_sq (mul_pos hμ_bar hα_pos)
    ((xBar - α • gAvg xBar) - xStar) (α • (gAvg xBar - gTil))
  rw [hsplit]
  have hterm1 : (1 + μ_bar * α) * ‖(xBar - α • gAvg xBar) - xStar‖ ^ 2 ≤
      (1 - μ_bar * α) * ‖xBar - xStar‖ ^ 2 := by
    have hgd_sq : ‖(xBar - α • gAvg xBar) - xStar‖ ^ 2 ≤
        (1 - μ_bar * α) ^ 2 * ‖xBar - xStar‖ ^ 2 := by
      have hnn : 0 ≤ (1 - μ_bar * α) * ‖xBar - xStar‖ :=
        mul_nonneg (sub_nonneg.2 hμα_le) (norm_nonneg _)
      nlinarith [norm_nonneg ((xBar - α • gAvg xBar) - xStar)]
    have hprod : (1 + μ_bar * α) * (1 - μ_bar * α) ^ 2 ≤ 1 - μ_bar * α := by
      have hsq_nonneg : 0 ≤ (μ_bar * α) ^ 2 * (1 - μ_bar * α) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.2 hμα_le)
      linarith
    calc
      (1 + μ_bar * α) * ‖(xBar - α • gAvg xBar) - xStar‖ ^ 2
          ≤ (1 + μ_bar * α) * ((1 - μ_bar * α) ^ 2 * ‖xBar - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgd_sq (by positivity)
      _ = ((1 + μ_bar * α) * (1 - μ_bar * α) ^ 2) * ‖xBar - xStar‖ ^ 2 := by ring
      _ ≤ (1 - μ_bar * α) * ‖xBar - xStar‖ ^ 2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  have hterm2 : (1 + 1 / (μ_bar * α)) * ‖α • (gAvg xBar - gTil)‖ ^ 2 ≤
      (2 * α * L_loc ^ 2 / μ_bar) * ∑ j : V, ‖x j - xBar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
    have hcoef_le : (1 + 1 / (μ_bar * α)) * α ^ 2 ≤ 2 * α / μ_bar := by
      have hμ0 : μ_bar ≠ 0 := hμ_bar.ne'
      have hα0 : α ≠ 0 := hα_pos.ne'
      have h1 : (1 + 1 / (μ_bar * α)) * α ^ 2 = (μ_bar * α + 1) * α / μ_bar := by field_simp
      rw [h1]
      exact div_le_div_of_nonneg_right (by nlinarith) hμ_bar.le
    calc
      (1 + 1 / (μ_bar * α)) * (α ^ 2 * ‖gAvg xBar - gTil‖ ^ 2)
          = ((1 + 1 / (μ_bar * α)) * α ^ 2) * ‖gAvg xBar - gTil‖ ^ 2 := by ring
      _ ≤ (2 * α / μ_bar) * (L_loc ^ 2 * ∑ j : V, ‖x j - xBar‖ ^ 2) :=
            mul_le_mul hcoef_le hdiff_grad (sq_nonneg _) (by positivity)
      _ = (2 * α * L_loc ^ 2 / μ_bar) * ∑ j : V, ‖x j - xBar‖ ^ 2 := by ring
  exact hyoung.trans (add_le_add hterm1 hterm2)

private lemma atcGtStep_xConsensus_sq_le {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {lam : ℝ} (g : V → E → E) (α : ℝ) (x z : V → E)
    (hW : IsConsensusContraction W lam) :
    ∑ j : V, ‖(atcGtStep W g α x z).1 j - nodeMean (atcGtStep W g α x z).1‖ ^ 2 ≤
      ((1 + lam ^ 2) / 2) * (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
        (3 * α ^ 2 / (1 - lam ^ 2)) * (∑ j : V, ‖z j - nodeMean z‖ ^ 2) := by
  have hlam0 : 0 ≤ lam := hW.nonneg
  have hlam1 : lam < 1 := hW.lt_one
  have hΔ_pos : 0 < 1 - lam ^ 2 := by nlinarith
  let u : V → E := fun l ↦ x l - α • z l
  have hmix_eq : (atcGtStep W g α x z).1 = mixVec W u := rfl
  have hcon := hW.sum_norm_mixVec_sub_nodeMean_sq_le u
  have hu_mean : nodeMean u = nodeMean x - α • nodeMean z := by
    have hu_fun : u = x - α • z := rfl
    rw [hu_fun, nodeMean_sub, nodeMean_smul]
  have hpt : ∀ l : V,
      ‖u l - nodeMean u‖ ^ 2 ≤
        (1 + (1 - lam ^ 2) / 2) * ‖x l - nodeMean x‖ ^ 2 +
          (1 + 1 / ((1 - lam ^ 2) / 2)) * (α ^ 2 * ‖z l - nodeMean z‖ ^ 2) := by
    intro l
    have hsplit : u l - nodeMean u = (x l - nodeMean x) + (-α • (z l - nodeMean z)) := by
      dsimp only [u]
      rw [hu_mean, neg_smul, smul_sub]
      abel
    rw [hsplit]
    have hy := young_norm_add_sq (half_pos hΔ_pos)
      (x l - nodeMean x) (-α • (z l - nodeMean z))
    have hnorm_z : ‖-α • (z l - nodeMean z)‖ ^ 2 = α ^ 2 * ‖z l - nodeMean z‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    rwa [hnorm_z] at hy
  have hsum_u : ∑ l : V, ‖u l - nodeMean u‖ ^ 2 ≤
      (1 + (1 - lam ^ 2) / 2) * (∑ l : V, ‖x l - nodeMean x‖ ^ 2) +
        (1 + 1 / ((1 - lam ^ 2) / 2)) * α ^ 2 * (∑ l : V, ‖z l - nodeMean z‖ ^ 2) := by
    calc
      ∑ l : V, ‖u l - nodeMean u‖ ^ 2
          ≤ ∑ l : V, ((1 + (1 - lam ^ 2) / 2) * ‖x l - nodeMean x‖ ^ 2 +
              (1 + 1 / ((1 - lam ^ 2) / 2)) * (α ^ 2 * ‖z l - nodeMean z‖ ^ 2)) :=
            Finset.sum_le_sum fun l _ ↦ hpt l
      _ = (1 + (1 - lam ^ 2) / 2) * (∑ l : V, ‖x l - nodeMean x‖ ^ 2) +
            (1 + 1 / ((1 - lam ^ 2) / 2)) * α ^ 2 * (∑ l : V, ‖z l - nodeMean z‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  have hmul := mul_le_mul_of_nonneg_left hsum_u (sq_nonneg lam)
  have hc1 : lam ^ 2 * (1 + (1 - lam ^ 2) / 2) ≤ (1 + lam ^ 2) / 2 := by nlinarith
  have hc2 : lam ^ 2 * ((1 + 1 / ((1 - lam ^ 2) / 2)) * α ^ 2) ≤ 3 * α ^ 2 / (1 - lam ^ 2) := by
    have hΔ0 : 1 - lam ^ 2 ≠ 0 := hΔ_pos.ne'
    have hid : lam ^ 2 * ((1 + 1 / ((1 - lam ^ 2) / 2)) * α ^ 2) =
        lam ^ 2 * (3 - lam ^ 2) * α ^ 2 / (1 - lam ^ 2) := by field_simp; ring
    rw [hid]
    have hnum : lam ^ 2 * (3 - lam ^ 2) ≤ 3 := by nlinarith [sq_nonneg (1 - lam ^ 2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnum (sq_nonneg α)) hΔ_pos.le
  rw [hmix_eq, nodeMean_mixVec_eq_of_isDoublyStochastic hW.isDoublyStochastic]
  refine hcon.trans (hmul.trans ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_right hc1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_le_mul_of_nonneg_right hc2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma atcGtStep_zConsensus_sq_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {h : V → E → ℝ} {g : V → E → E} {L : V → ℝ}
    {L_loc lam : ℝ} {xStar : E} {x z : V → E}
    (hL_loc : 0 < L_loc)
    (hsmooth : ∀ j, TauCeti.HasLipschitzGrad (L j) (h j) (g j))
    (hL_le : ∀ j, L j ≤ L_loc)
    (hstat : ∑ j : V, g j xStar = 0)
    (hW : IsConsensusContraction W lam) (α : ℝ)
    (hz_inv : ∑ j : V, z j = ∑ j : V, g j (x j)) :
    ∑ j : V, ‖(atcGtStep W g α x z).2 j - nodeMean (atcGtStep W g α x z).2‖ ^ 2 ≤
      ((1 + lam ^ 2) / 2 + 12 * α ^ 2 * L_loc ^ 2 / (1 - lam ^ 2)) *
          (∑ j : V, ‖z j - nodeMean z‖ ^ 2) +
        (4 * L_loc ^ 2 / (1 - lam ^ 2)) * (12 + 3 * α ^ 2 * L_loc ^ 2) *
          (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
        (12 * (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 4 / (1 - lam ^ 2)) *
          ‖nodeMean x - xStar‖ ^ 2 := by
  have hlam0 : 0 ≤ lam := hW.nonneg
  have hlam1 : lam < 1 := hW.lt_one
  have hΔ_pos : 0 < 1 - lam ^ 2 := by nlinarith
  let xNext : V → E := (atcGtStep W g α x z).1
  let d : V → E := fun j ↦ g j (xNext j) - g j (x j)
  have hzNext_eq : (atcGtStep W g α x z).2 = mixVec W z + d := by
    ext j
    simp [atcGtStep_snd, mixVec_apply, xNext, d, add_sub_assoc]
  have hmean_zNext : nodeMean (atcGtStep W g α x z).2 = nodeMean z + nodeMean d := by
    rw [hzNext_eq, nodeMean_add, nodeMean_mixVec_eq_of_isDoublyStochastic hW.isDoublyStochastic]
  have hpt : ∀ j : V,
      ‖(atcGtStep W g α x z).2 j - nodeMean (atcGtStep W g α x z).2‖ ^ 2 ≤
        (1 + (1 - lam ^ 2) / 2) * ‖mixVec W z j - nodeMean z‖ ^ 2 +
          (1 + 1 / ((1 - lam ^ 2) / 2)) * ‖d j - nodeMean d‖ ^ 2 := by
    intro j
    have hsplit : (atcGtStep W g α x z).2 j - nodeMean (atcGtStep W g α x z).2 =
        (mixVec W z j - nodeMean z) + (d j - nodeMean d) := by
      rw [hmean_zNext, hzNext_eq, Pi.add_apply]
      abel
    rw [hsplit]
    exact young_norm_add_sq (half_pos hΔ_pos) (mixVec W z j - nodeMean z) (d j - nodeMean d)
  have hsum1 : (1 + (1 - lam ^ 2) / 2) * ∑ j : V, ‖mixVec W z j - nodeMean z‖ ^ 2 ≤
      ((1 + lam ^ 2) / 2) * ∑ j : V, ‖z j - nodeMean z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hW.sum_norm_mixVec_sub_nodeMean_sq_le z)
      (by positivity : 0 ≤ 1 + (1 - lam ^ 2) / 2)
    have hc : (1 + (1 - lam ^ 2) / 2) * lam ^ 2 ≤ (1 + lam ^ 2) / 2 := by nlinarith
    exact hmul.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hd_sum : ∑ j : V, ‖d j - nodeMean d‖ ^ 2 ≤ L_loc ^ 2 * ∑ j : V, ‖xNext j - x j‖ ^ 2 := by
    have hcen := sum_norm_sub_nodeMean_sq_le d 0
    simp only [sub_zero] at hcen
    refine hcen.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlip := ((hsmooth j).mono (hL_le j)).lipschitz (xNext j) (x j)
    have hnn : 0 ≤ L_loc * ‖xNext j - x j‖ := mul_nonneg hL_loc.le (norm_nonneg _)
    nlinarith [norm_nonneg (d j)]
  have hcoef_d : 1 + 1 / ((1 - lam ^ 2) / 2) ≤ 4 / (1 - lam ^ 2) := by
    have hΔ0 : 1 - lam ^ 2 ≠ 0 := hΔ_pos.ne'
    have hid : 1 + 1 / ((1 - lam ^ 2) / 2) = (3 - lam ^ 2) / (1 - lam ^ 2) := by field_simp; ring
    rw [hid]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg lam]) hΔ_pos.le
  have hstep_diff : ∀ j : V,
      xNext j - x j =
        (mixVec W (fun l ↦ x l - nodeMean x) j - (x j - nodeMean x)) -
          α • mixVec W (fun l ↦ z l - nodeMean z) j - α • nodeMean z := by
    intro j
    have h1 : mixVec W (fun l ↦ x l - nodeMean x) j = (∑ l : V, W j l • x l) - nodeMean x := by
      simp only [mixVec_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hW.isDoublyStochastic.rowSum_eq_one j, one_smul]
    have h2 : α • mixVec W (fun l ↦ z l - nodeMean z) j =
        (∑ l : V, W j l • (α • z l)) - α • nodeMean z := by
      simp only [mixVec_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hW.isDoublyStochastic.rowSum_eq_one j, one_smul, Finset.smul_sum, smul_comm α]
    have hxNext_eq : xNext j = (∑ l : V, W j l • x l) - ∑ l : V, W j l • (α • z l) := by
      simp only [xNext, atcGtStep_fst, smul_sub, Finset.sum_sub_distrib]
    rw [hxNext_eq, h1, h2]
    abel
  have hdx1 : ∑ j : V, ‖mixVec W (fun l ↦ x l - nodeMean x) j - (x j - nodeMean x)‖ ^ 2 ≤
      4 * ∑ j : V, ‖x j - nodeMean x‖ ^ 2 := by
    have hpt1 : ∀ j : V,
        ‖mixVec W (fun l ↦ x l - nodeMean x) j - (x j - nodeMean x)‖ ^ 2 ≤
          2 * ‖mixVec W (fun l ↦ x l - nodeMean x) j‖ ^ 2 + 2 * ‖x j - nodeMean x‖ ^ 2 := by
      intro j
      have h0 : 0 ≤ ‖mixVec W (fun l ↦ x l - nodeMean x) j + (x j - nodeMean x)‖ ^ 2 :=
        sq_nonneg _
      rw [norm_add_sq_real] at h0
      rw [norm_sub_sq_real]
      linarith
    have hmix_x := sum_norm_mixVec_sq_le_of_isDoublyStochastic hW.isDoublyStochastic
      (fun l ↦ x l - nodeMean x)
    calc
      ∑ j : V, ‖mixVec W (fun l ↦ x l - nodeMean x) j - (x j - nodeMean x)‖ ^ 2
          ≤ ∑ j : V, (2 * ‖mixVec W (fun l ↦ x l - nodeMean x) j‖ ^ 2 +
              2 * ‖x j - nodeMean x‖ ^ 2) := Finset.sum_le_sum fun j _ ↦ hpt1 j
      _ = 2 * ∑ j : V, ‖mixVec W (fun l ↦ x l - nodeMean x) j‖ ^ 2 +
            2 * ∑ j : V, ‖x j - nodeMean x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * ∑ j : V, ‖x j - nodeMean x‖ ^ 2 := by linarith
  have hdx2 : ∑ j : V, ‖α • mixVec W (fun l ↦ z l - nodeMean z) j‖ ^ 2 ≤
      α ^ 2 * ∑ j : V, ‖z j - nodeMean z‖ ^ 2 := by
    have hmix_z := sum_norm_mixVec_sq_le_of_isDoublyStochastic hW.isDoublyStochastic
      (fun l ↦ z l - nodeMean z)
    have hpt2 : ∀ j : V,
        ‖α • mixVec W (fun l ↦ z l - nodeMean z) j‖ ^ 2 =
          α ^ 2 * ‖mixVec W (fun l ↦ z l - nodeMean z) j‖ ^ 2 := fun j ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hpt2, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hmix_z (sq_nonneg α)
  have hdx3 : ∑ _j : V, ‖α • nodeMean z‖ ^ 2 ≤
      α ^ 2 * L_loc ^ 2 * (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
        (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 2 * ‖nodeMean x - xStar‖ ^ 2 := by
    have hz_mean : nodeMean z =
        ((1 : ℝ) / (Fintype.card V : ℝ)) • ∑ j : V, (g j (x j) - g j xStar) := by
      rw [nodeMean_apply, hz_inv, Finset.sum_sub_distrib, hstat, sub_zero]
    have hz_sq : ‖nodeMean z‖ ^ 2 ≤
        ((1 : ℝ) / (Fintype.card V : ℝ)) * (L_loc ^ 2 * ∑ j : V, ‖x j - xStar‖ ^ 2) := by
      rw [hz_mean]
      refine (norm_avg_sub_sq_le (fun j ↦ g j (x j) - g j xStar)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hlip := ((hsmooth j).mono (hL_le j)).lipschitz (x j) xStar
      have hnn : 0 ≤ L_loc * ‖x j - xStar‖ := mul_nonneg hL_loc.le (norm_nonneg _)
      nlinarith [norm_nonneg (g j (x j) - g j xStar)]
    have hcard0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hmul := mul_le_mul_of_nonneg_left hz_sq
      (mul_nonneg (Nat.cast_nonneg (Fintype.card V)) (sq_nonneg α))
    have hcancel : (Fintype.card V : ℝ) * α ^ 2 *
        (((1 : ℝ) / (Fintype.card V : ℝ)) * (L_loc ^ 2 * ∑ j : V, ‖x j - xStar‖ ^ 2)) =
        α ^ 2 * L_loc ^ 2 * ∑ j : V, ‖x j - xStar‖ ^ 2 := by field_simp
    rw [hcancel, sum_norm_sub_eq_sum_norm_sub_nodeMean_add x xStar] at hmul
    linarith
  have hdx_sum : ∑ j : V, ‖xNext j - x j‖ ^ 2 ≤
      3 * (4 + α ^ 2 * L_loc ^ 2) * (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
        3 * α ^ 2 * (∑ j : V, ‖z j - nodeMean z‖ ^ 2) +
        3 * (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 2 * ‖nodeMean x - xStar‖ ^ 2 := by
    have hsum_all : ∑ j : V, ‖xNext j - x j‖ ^ 2 ≤
        3 * ∑ j : V, ‖mixVec W (fun l ↦ x l - nodeMean x) j - (x j - nodeMean x)‖ ^ 2 +
          3 * ∑ j : V, ‖α • mixVec W (fun l ↦ z l - nodeMean z) j‖ ^ 2 +
          3 * ∑ _j : V, ‖α • nodeMean z‖ ^ 2 := by
      calc
        ∑ j : V, ‖xNext j - x j‖ ^ 2
            ≤ ∑ j : V,
                (3 * ‖mixVec W (fun l ↦ x l - nodeMean x) j - (x j - nodeMean x)‖ ^ 2 +
                  3 * ‖α • mixVec W (fun l ↦ z l - nodeMean z) j‖ ^ 2 +
                  3 * ‖α • nodeMean z‖ ^ 2) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [hstep_diff j]
              exact norm_sub_sub_sq_le_three _ _ _
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hsum2 : (1 + 1 / ((1 - lam ^ 2) / 2)) * ∑ j : V, ‖d j - nodeMean d‖ ^ 2 ≤
      (4 * L_loc ^ 2 / (1 - lam ^ 2)) *
        (3 * (4 + α ^ 2 * L_loc ^ 2) * (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
          3 * α ^ 2 * (∑ j : V, ‖z j - nodeMean z‖ ^ 2) +
          3 * (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 2 * ‖nodeMean x - xStar‖ ^ 2) := by
    have h1 := mul_le_mul hcoef_d hd_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have h2 : (4 / (1 - lam ^ 2)) * (L_loc ^ 2 * ∑ j : V, ‖xNext j - x j‖ ^ 2) =
        (4 * L_loc ^ 2 / (1 - lam ^ 2)) * ∑ j : V, ‖xNext j - x j‖ ^ 2 := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdx_sum (by positivity))
  calc
    ∑ j : V, ‖(atcGtStep W g α x z).2 j - nodeMean (atcGtStep W g α x z).2‖ ^ 2
        ≤ ∑ j : V, ((1 + (1 - lam ^ 2) / 2) * ‖mixVec W z j - nodeMean z‖ ^ 2 +
            (1 + 1 / ((1 - lam ^ 2) / 2)) * ‖d j - nodeMean d‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
    _ = (1 + (1 - lam ^ 2) / 2) * ∑ j : V, ‖mixVec W z j - nodeMean z‖ ^ 2 +
          (1 + 1 / ((1 - lam ^ 2) / 2)) * ∑ j : V, ‖d j - nodeMean d‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ((1 + lam ^ 2) / 2 + 12 * α ^ 2 * L_loc ^ 2 / (1 - lam ^ 2)) *
            (∑ j : V, ‖z j - nodeMean z‖ ^ 2) +
          (4 * L_loc ^ 2 / (1 - lam ^ 2)) * (12 + 3 * α ^ 2 * L_loc ^ 2) *
            (∑ j : V, ‖x j - nodeMean x‖ ^ 2) +
          (12 * (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 4 / (1 - lam ^ 2)) *
            ‖nodeMean x - xStar‖ ^ 2 := by
        refine (add_le_add hsum1 hsum2).trans_eq ?_
        ring

/-- **One-step Lyapunov contraction for ATC gradient tracking (Qu–Li / Nedić–Olshevsky–Shi):**
if each local objective `h j` is `L j`-smooth (`L j ≤ L_loc`), the network average
`((1 : ℝ) / (Fintype.card V : ℝ)) * ∑ j, h j x` is `μ_bar`-strongly convex with stationary point
`xStar`, `W` is a `lam`-consensus contraction, the gradient trackers satisfy
`∑ j, z j = ∑ j, g j (x j)`, and `0 < α ≤ μ_bar * (1 - lam ^ 2) ^ 3 / (2304 * |V| * L_loc ^ 2)`,
then `gtLyapunov` contracts by `1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4)`. -/
theorem gtLyapunov_atcGtStep_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix V V ℝ} {h : V → E → ℝ} {g : V → E → E} {L : V → ℝ}
    {L_loc μ_bar lam α : ℝ} {xStar : E} {x z : V → E}
    (hL_loc : 0 < L_loc) (hμ_bar : 0 < μ_bar) (hμL : μ_bar ≤ L_loc)
    (hsmooth : ∀ j, TauCeti.HasLipschitzGrad (L j) (h j) (g j))
    (hL_le : ∀ j, L j ≤ L_loc)
    (hstrong : StrongConvexOn univ μ_bar
      (fun u : E ↦ ((1 : ℝ) / (Fintype.card V : ℝ)) * ∑ j : V, h j u))
    (hstat : ∑ j : V, g j xStar = 0)
    (hW : IsConsensusContraction W lam)
    (hα_pos : 0 < α)
    (hα_le : α ≤ μ_bar * (1 - lam ^ 2) ^ 3 / (2304 * (Fintype.card V : ℝ) * L_loc ^ 2))
    (hz_inv : ∑ j : V, z j = ∑ j : V, g j (x j)) :
    gtLyapunov lam α xStar (atcGtStep W g α x z).1 (atcGtStep W g α x z).2 ≤
      (1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4)) * gtLyapunov lam α xStar x z := by
  have hlam0 : 0 ≤ lam := hW.nonneg
  have hlam1 : lam < 1 := hW.lt_one
  have hΔ_pos : 0 < 1 - lam ^ 2 := by nlinarith
  have hΔ_le : 1 - lam ^ 2 ≤ 1 := by nlinarith
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hα_prod : α * (2304 * (Fintype.card V : ℝ) * L_loc ^ 2) ≤ μ_bar * (1 - lam ^ 2) ^ 3 :=
    (le_div_iff₀ (by positivity)).1 hα_le
  have hcard_mul : 2304 * L_loc ^ 2 * α ≤ 2304 * (Fintype.card V : ℝ) * L_loc ^ 2 * α := by
    have := mul_le_mul_of_nonneg_right hcard_ge (by positivity : 0 ≤ 2304 * L_loc ^ 2 * α)
    linarith
  have hαL_le : α * L_loc ≤ (1 - lam ^ 2) ^ 3 / 2304 := by
    have h1 : 2304 * L_loc ^ 2 * α ≤ L_loc * (1 - lam ^ 2) ^ 3 := by
      nlinarith [pow_pos hΔ_pos 3]
    have hdiv := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (2304 * L_loc))
    have hL0 : L_loc ≠ 0 := hL_loc.ne'
    have hlhs : 2304 * L_loc ^ 2 * α * (1 / (2304 * L_loc)) = α * L_loc := by field_simp
    have hrhs : L_loc * (1 - lam ^ 2) ^ 3 * (1 / (2304 * L_loc)) = (1 - lam ^ 2) ^ 3 / 2304 := by
      field_simp
    rwa [hlhs, hrhs] at hdiv
  have hαL_small : α * L_loc ≤ 1 / 2304 :=
    hαL_le.trans (div_le_div_of_nonneg_right (pow_le_one₀ hΔ_pos.le hΔ_le) (by norm_num))
  have hμα_le : μ_bar * α ≤ 1 := by
    have h1 : μ_bar * α ≤ L_loc * α := mul_le_mul_of_nonneg_right hμL hα_pos.le
    linarith
  have hα_gd : α ≤ 2 / (μ_bar + L_loc) := by
    rw [le_div_iff₀ (add_pos hμ_bar hL_loc)]
    linarith
  have hb1 := atcGtStep_mean_err_sq_le hL_loc hμ_bar hsmooth hL_le hstrong hstat
    hW.isDoublyStochastic hα_pos hα_gd hμα_le hz_inv
  have hb2 := atcGtStep_xConsensus_sq_le g α x z hW
  have hb3 := atcGtStep_zConsensus_sq_le hL_loc hsmooth hL_le hstat hW α hz_inv
  set ex : ℝ := ‖nodeMean x - xStar‖ ^ 2
  set cx : ℝ := ∑ j : V, ‖x j - nodeMean x‖ ^ 2
  set cz : ℝ := ∑ j : V, ‖z j - nodeMean z‖ ^ 2
  set czWt : ℝ := 16 * α ^ 2 / (1 - lam ^ 2) ^ 2
  set ρ : ℝ := min (μ_bar * α / 2) ((1 - lam ^ 2) / 4)
  have hczWt_nn : 0 ≤ czWt := by positivity
  have hρ1 : ρ ≤ μ_bar * α / 2 := min_le_left _ _
  have hρ2 : ρ ≤ (1 - lam ^ 2) / 4 := min_le_right _ _
  have hΔ0 : 1 - lam ^ 2 ≠ 0 := hΔ_pos.ne'
  have hαL_nn : 0 ≤ α * L_loc := mul_nonneg hα_pos.le hL_loc.le
  have hΔ3_le : (1 - lam ^ 2) ^ 3 ≤ 1 - lam ^ 2 := by
    calc
      (1 - lam ^ 2) ^ 3 = (1 - lam ^ 2) * (1 - lam ^ 2) ^ 2 := by ring
      _ ≤ (1 - lam ^ 2) * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hΔ_pos.le
      _ = 1 - lam ^ 2 := mul_one _
  have hcoef_ex : (1 - μ_bar * α) +
      czWt * (12 * (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 4 / (1 - lam ^ 2)) ≤ 1 - ρ := by
    have hterm : czWt * (12 * (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 4 / (1 - lam ^ 2)) ≤
        μ_bar * α / 2 := by
      have hid : czWt * (12 * (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 4 / (1 - lam ^ 2)) =
          (192 * (Fintype.card V : ℝ) * L_loc ^ 2 * α) * (α * L_loc) ^ 2 * α /
            (1 - lam ^ 2) ^ 3 := by dsimp only [czWt]; field_simp; ring
      rw [hid]
      have h_a : 192 * (Fintype.card V : ℝ) * L_loc ^ 2 * α ≤ μ_bar * (1 - lam ^ 2) ^ 3 := by
        nlinarith [sq_nonneg L_loc, hα_pos.le]
      have h_b : (α * L_loc) ^ 2 ≤ 1 / 2 := by
        calc
          (α * L_loc) ^ 2 = (α * L_loc) * (α * L_loc) := sq _
          _ ≤ (1 / 2304) * (1 / 2304) := mul_self_le_mul_self hαL_nn hαL_small
          _ ≤ 1 / 2 := by norm_num
      have h_ab : (192 * (Fintype.card V : ℝ) * L_loc ^ 2 * α) * (α * L_loc) ^ 2 ≤
          (μ_bar * (1 - lam ^ 2) ^ 3) * (1 / 2) :=
        mul_le_mul h_a h_b (sq_nonneg _) (mul_nonneg hμ_bar.le (pow_nonneg hΔ_pos.le 3))
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h_ab hα_pos.le) (pow_nonneg hΔ_pos.le 3)
      have hrhs : (μ_bar * (1 - lam ^ 2) ^ 3) * (1 / 2) * α / (1 - lam ^ 2) ^ 3 =
          μ_bar * α / 2 := by field_simp
      rwa [hrhs] at hdiv
    linarith
  have hcoef_cx : (2 * α * L_loc ^ 2 / μ_bar) + ((1 + lam ^ 2) / 2) +
      czWt * ((4 * L_loc ^ 2 / (1 - lam ^ 2)) * (12 + 3 * α ^ 2 * L_loc ^ 2)) ≤ 1 - ρ := by
    have ht1 : 2 * α * L_loc ^ 2 / μ_bar ≤ (1 - lam ^ 2) / 12 := by
      rw [div_le_div_iff₀ hμ_bar (by norm_num)]
      calc
        2 * α * L_loc ^ 2 * 12 = 24 * (α * L_loc ^ 2) := by ring
        _ ≤ 2304 * (α * L_loc ^ 2) := by linarith [mul_nonneg hα_pos.le (sq_nonneg L_loc)]
        _ ≤ μ_bar * (1 - lam ^ 2) ^ 3 := by linarith
        _ ≤ μ_bar * (1 - lam ^ 2) := mul_le_mul_of_nonneg_left hΔ3_le hμ_bar.le
        _ = (1 - lam ^ 2) * μ_bar := mul_comm _ _
    have ht2 : czWt * ((4 * L_loc ^ 2 / (1 - lam ^ 2)) * (12 + 3 * α ^ 2 * L_loc ^ 2)) ≤
        (1 - lam ^ 2) / 6 := by
      have hid : czWt * ((4 * L_loc ^ 2 / (1 - lam ^ 2)) * (12 + 3 * α ^ 2 * L_loc ^ 2)) =
          64 * (α * L_loc) ^ 2 * (12 + 3 * (α * L_loc) ^ 2) / (1 - lam ^ 2) ^ 3 := by
        dsimp only [czWt]; field_simp; ring
      rw [hid]
      have hαL_sq : (α * L_loc) ^ 2 ≤ (1 - lam ^ 2) ^ 6 / 2304 ^ 2 := by
        simpa only [← sq, div_pow, ← pow_mul] using mul_self_le_mul_self hαL_nn hαL_le
      have hαL_sq_le : (α * L_loc) ^ 2 ≤ 1 / 2304 ^ 2 := by
        simpa only [← sq, div_pow, one_pow] using mul_self_le_mul_self hαL_nn hαL_small
      have hbracket : 12 + 3 * (α * L_loc) ^ 2 ≤ 13 := by linarith
      have hΔ6_le : (1 - lam ^ 2) ^ 6 ≤ (1 - lam ^ 2) ^ 4 := by
        have hΔ2_le : (1 - lam ^ 2) ^ 2 ≤ 1 := by nlinarith
        calc
          (1 - lam ^ 2) ^ 6 = (1 - lam ^ 2) ^ 4 * (1 - lam ^ 2) ^ 2 := by ring
          _ ≤ (1 - lam ^ 2) ^ 4 * 1 := mul_le_mul_of_nonneg_left hΔ2_le (pow_nonneg hΔ_pos.le 4)
          _ = (1 - lam ^ 2) ^ 4 := mul_one _
      have hnum1 : 64 * (α * L_loc) ^ 2 * (12 + 3 * (α * L_loc) ^ 2) ≤
          64 * ((1 - lam ^ 2) ^ 6 / 2304 ^ 2) * 13 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hαL_sq (by norm_num)) hbracket
          (by positivity) (by positivity)
      have hnum2 : 64 * ((1 - lam ^ 2) ^ 6 / 2304 ^ 2) * 13 ≤ (1 - lam ^ 2) ^ 4 / 6 := by
        have h1 : 64 * ((1 - lam ^ 2) ^ 6 / 2304 ^ 2) * 13 =
            (832 / 2304 ^ 2) * (1 - lam ^ 2) ^ 6 := by ring
        have h2 : (832 / 2304 ^ 2) * (1 - lam ^ 2) ^ 6 ≤ (1 / 6) * (1 - lam ^ 2) ^ 4 :=
          mul_le_mul (by norm_num) hΔ6_le (pow_nonneg hΔ_pos.le 6) (by norm_num)
        linarith
      have hdiv := div_le_div_of_nonneg_right (hnum1.trans hnum2) (pow_nonneg hΔ_pos.le 3)
      have hrhs : (1 - lam ^ 2) ^ 4 / 6 / (1 - lam ^ 2) ^ 3 = (1 - lam ^ 2) / 6 := by field_simp
      rwa [hrhs] at hdiv
    linarith
  have hcoef_cz : (3 * α ^ 2 / (1 - lam ^ 2)) +
      czWt * ((1 + lam ^ 2) / 2 + 12 * α ^ 2 * L_loc ^ 2 / (1 - lam ^ 2)) ≤
      (1 - ρ) * czWt := by
    have hextra : czWt * (12 * α ^ 2 * L_loc ^ 2 / (1 - lam ^ 2)) ≤
        (1 - lam ^ 2) / 16 * czWt := by
      have h12 : 12 * α ^ 2 * L_loc ^ 2 / (1 - lam ^ 2) ≤ (1 - lam ^ 2) / 16 := by
        rw [div_le_div_iff₀ hΔ_pos (by norm_num)]
        have h1 : α * L_loc ≤ (1 - lam ^ 2) / 2304 :=
          hαL_le.trans (div_le_div_of_nonneg_right hΔ3_le (by norm_num))
        have hsq : (α * L_loc) ^ 2 ≤ ((1 - lam ^ 2) / 2304) ^ 2 := by
          simpa only [← sq] using mul_self_le_mul_self hαL_nn h1
        have hmul : 12 * (α * L_loc) ^ 2 * 16 ≤ 12 * ((1 - lam ^ 2) / 2304) ^ 2 * 16 := by
          linarith
        have hnum : 12 * ((1 - lam ^ 2) / 2304) ^ 2 * 16 ≤ (1 - lam ^ 2) * (1 - lam ^ 2) := by
          have hid : 12 * ((1 - lam ^ 2) / 2304) ^ 2 * 16 =
              (192 / 2304 ^ 2) * ((1 - lam ^ 2) * (1 - lam ^ 2)) := by ring
          rw [hid]
          exact mul_le_of_le_one_left (mul_nonneg hΔ_pos.le hΔ_pos.le) (by norm_num)
        linarith
      simpa only [mul_comm czWt] using mul_le_mul_of_nonneg_left h12 hczWt_nn
    have hid3 : 3 * α ^ 2 / (1 - lam ^ 2) = 3 * (1 - lam ^ 2) / 16 * czWt := by
      dsimp only [czWt]; field_simp
    have hmid : czWt * ((1 + lam ^ 2) / 2) = (1 - (1 - lam ^ 2) / 2) * czWt := by ring
    rw [mul_add, hmid, hid3]
    have hbr : 3 * (1 - lam ^ 2) / 16 + ((1 - (1 - lam ^ 2) / 2) + (1 - lam ^ 2) / 16) ≤ 1 - ρ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hbr hczWt_nn
    linarith
  have hmul_b3 := mul_le_mul_of_nonneg_left hb3 hczWt_nn
  have hsum_step :
      ‖nodeMean (atcGtStep W g α x z).1 - xStar‖ ^ 2 +
          (∑ j : V, ‖(atcGtStep W g α x z).1 j - nodeMean (atcGtStep W g α x z).1‖ ^ 2) +
          czWt * (∑ j : V, ‖(atcGtStep W g α x z).2 j - nodeMean (atcGtStep W g α x z).2‖ ^ 2) ≤
        ((1 - μ_bar * α) +
            czWt * (12 * (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 4 / (1 - lam ^ 2))) * ex +
          ((2 * α * L_loc ^ 2 / μ_bar) + ((1 + lam ^ 2) / 2) +
            czWt * ((4 * L_loc ^ 2 / (1 - lam ^ 2)) * (12 + 3 * α ^ 2 * L_loc ^ 2))) * cx +
          ((3 * α ^ 2 / (1 - lam ^ 2)) +
            czWt * ((1 + lam ^ 2) / 2 + 12 * α ^ 2 * L_loc ^ 2 / (1 - lam ^ 2))) * cz :=
    (add_le_add (add_le_add hb1 hb2) hmul_b3).trans_eq (by ring)
  have hbound :
      ((1 - μ_bar * α) +
          czWt * (12 * (Fintype.card V : ℝ) * α ^ 2 * L_loc ^ 4 / (1 - lam ^ 2))) * ex +
        ((2 * α * L_loc ^ 2 / μ_bar) + ((1 + lam ^ 2) / 2) +
          czWt * ((4 * L_loc ^ 2 / (1 - lam ^ 2)) * (12 + 3 * α ^ 2 * L_loc ^ 2))) * cx +
        ((3 * α ^ 2 / (1 - lam ^ 2)) +
          czWt * ((1 + lam ^ 2) / 2 + 12 * α ^ 2 * L_loc ^ 2 / (1 - lam ^ 2))) * cz ≤
      (1 - ρ) * (ex + cx + czWt * cz) := by
    have h_ex := mul_le_mul_of_nonneg_right hcoef_ex (sq_nonneg ‖nodeMean x - xStar‖)
    have h_cx := mul_le_mul_of_nonneg_right hcoef_cx
      (Finset.univ.sum_nonneg fun (j : V) _ ↦ sq_nonneg ‖x j - nodeMean x‖)
    have h_cz := mul_le_mul_of_nonneg_right hcoef_cz
      (Finset.univ.sum_nonneg fun (j : V) _ ↦ sq_nonneg ‖z j - nodeMean z‖)
    exact (add_le_add (add_le_add h_ex h_cx) h_cz).trans_eq (by ring)
  simp only [gtLyapunov_apply]
  exact hsum_step.trans hbound

private lemma one_sub_min_rate_nonneg (μ_bar α lam : ℝ) :
    0 ≤ 1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4) := by
  have hmin_le : min (μ_bar * α / 2) ((1 - lam ^ 2) / 4) ≤ (1 - lam ^ 2) / 4 := min_le_right _ _
  have h1 : (1 - lam ^ 2) / 4 ≤ 1 := by nlinarith [sq_nonneg lam]
  linarith

/-- **Geometric Lyapunov decay along time-varying ATC gradient tracking trajectories:**
under time-varying `lam`-consensus contractive matrices `W : ℕ → Matrix V V ℝ`,
`gtLyapunov` decays geometrically by `(1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4)) ^ t`. -/
theorem gtLyapunov_atcGtTrajectory_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : ℕ → Matrix V V ℝ} {h : V → E → ℝ} {g : V → E → E} {L : V → ℝ}
    {L_loc μ_bar lam α : ℝ} {xStar : E} {x0 z0 : V → E}
    (hL_loc : 0 < L_loc) (hμ_bar : 0 < μ_bar) (hμL : μ_bar ≤ L_loc)
    (hsmooth : ∀ j, TauCeti.HasLipschitzGrad (L j) (h j) (g j))
    (hL_le : ∀ j, L j ≤ L_loc)
    (hstrong : StrongConvexOn univ μ_bar
      (fun u : E ↦ ((1 : ℝ) / (Fintype.card V : ℝ)) * ∑ j : V, h j u))
    (hstat : ∑ j : V, g j xStar = 0) (hW : ∀ t : ℕ, IsConsensusContraction (W t) lam)
    (hα_pos : 0 < α)
    (hα_le : α ≤ μ_bar * (1 - lam ^ 2) ^ 3 / (2304 * (Fintype.card V : ℝ) * L_loc ^ 2))
    (hz0_inv : ∑ j : V, z0 j = ∑ j : V, g j (x0 j)) (t : ℕ) :
    gtLyapunov lam α xStar (atcGtTrajectory W g α x0 z0 t).1
      (atcGtTrajectory W g α x0 z0 t).2 ≤
      (1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4)) ^ t * gtLyapunov lam α xStar x0 z0 := by
  have hrate_nn := one_sub_min_rate_nonneg μ_bar α lam
  induction t with
  | zero => simp
  | succ t ih =>
      have hz_t := sum_atcGtTrajectory_snd_eq (fun s ↦ (hW s).isDoublyStochastic) g α hz0_inv t
      have hstep := gtLyapunov_atcGtStep_le hL_loc hμ_bar hμL hsmooth hL_le hstrong
        hstat (hW t) hα_pos hα_le hz_t
      exact (hstep.trans (mul_le_mul_of_nonneg_left ih hrate_nn)).trans_eq (by ring)

/-- Nodewise squared-error geometric convergence bound along `Optimization.atcGtTrajectory`. -/
theorem norm_atcGtTrajectory_sub_sq_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : ℕ → Matrix V V ℝ} {h : V → E → ℝ} {g : V → E → E} {L : V → ℝ}
    {L_loc μ_bar lam α : ℝ} {xStar : E} {x0 z0 : V → E}
    (hL_loc : 0 < L_loc) (hμ_bar : 0 < μ_bar) (hμL : μ_bar ≤ L_loc)
    (hsmooth : ∀ j, TauCeti.HasLipschitzGrad (L j) (h j) (g j))
    (hL_le : ∀ j, L j ≤ L_loc)
    (hstrong : StrongConvexOn univ μ_bar
      (fun u : E ↦ ((1 : ℝ) / (Fintype.card V : ℝ)) * ∑ j : V, h j u))
    (hstat : ∑ j : V, g j xStar = 0) (hW : ∀ t : ℕ, IsConsensusContraction (W t) lam)
    (hα_pos : 0 < α)
    (hα_le : α ≤ μ_bar * (1 - lam ^ 2) ^ 3 / (2304 * (Fintype.card V : ℝ) * L_loc ^ 2))
    (hz0_inv : ∑ j : V, z0 j = ∑ j : V, g j (x0 j)) (t : ℕ) (j : V) :
    ‖(atcGtTrajectory W g α x0 z0 t).1 j - xStar‖ ^ 2 ≤
      2 * (1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4)) ^ t *
        gtLyapunov lam α xStar x0 z0 := by
  have h1 := norm_sub_sq_le_two_mul_gtLyapunov lam α xStar
    (atcGtTrajectory W g α x0 z0 t).1 (atcGtTrajectory W g α x0 z0 t).2 j
  have h2 := gtLyapunov_atcGtTrajectory_le hL_loc hμ_bar hμL hsmooth hL_le hstrong
    hstat hW hα_pos hα_le hz0_inv t
  linarith

/-- **Nodewise geometric linear convergence of ATC gradient tracking:** every node `j : V`
converges to `xStar` at rate `Real.sqrt (1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4))`. -/
theorem norm_atcGtTrajectory_sub_le {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : ℕ → Matrix V V ℝ} {h : V → E → ℝ} {g : V → E → E} {L : V → ℝ}
    {L_loc μ_bar lam α : ℝ} {xStar : E} {x0 z0 : V → E}
    (hL_loc : 0 < L_loc) (hμ_bar : 0 < μ_bar) (hμL : μ_bar ≤ L_loc)
    (hsmooth : ∀ j, TauCeti.HasLipschitzGrad (L j) (h j) (g j))
    (hL_le : ∀ j, L j ≤ L_loc)
    (hstrong : StrongConvexOn univ μ_bar
      (fun u : E ↦ ((1 : ℝ) / (Fintype.card V : ℝ)) * ∑ j : V, h j u))
    (hstat : ∑ j : V, g j xStar = 0) (hW : ∀ t : ℕ, IsConsensusContraction (W t) lam)
    (hα_pos : 0 < α)
    (hα_le : α ≤ μ_bar * (1 - lam ^ 2) ^ 3 / (2304 * (Fintype.card V : ℝ) * L_loc ^ 2))
    (hz0_inv : ∑ j : V, z0 j = ∑ j : V, g j (x0 j)) (t : ℕ) (j : V) :
    ‖(atcGtTrajectory W g α x0 z0 t).1 j - xStar‖ ≤
      Real.sqrt (2 * gtLyapunov lam α xStar x0 z0) *
        (Real.sqrt (1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4))) ^ t := by
  have hrate_nn := one_sub_min_rate_nonneg μ_bar α lam
  have hsqrt_pow : ∀ n : ℕ,
      Real.sqrt ((1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4)) ^ n) =
        (Real.sqrt (1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4))) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ _ n, Real.sqrt_mul (pow_nonneg hrate_nn n), ih, ← pow_succ]
  have hsq := norm_atcGtTrajectory_sub_sq_le hL_loc hμ_bar hμL hsmooth hL_le hstrong
    hstat hW hα_pos hα_le hz0_inv t j
  have hV_nn : 0 ≤ 2 * gtLyapunov lam α xStar x0 z0 :=
    mul_nonneg zero_le_two (gtLyapunov_nonneg lam α xStar x0 z0)
  have hmul_eq :
      2 * (1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4)) ^ t * gtLyapunov lam α xStar x0 z0 =
        (2 * gtLyapunov lam α xStar x0 z0) * (1 - min (μ_bar * α / 2) ((1 - lam ^ 2) / 4)) ^ t := by
    ring
  rw [hmul_eq] at hsq
  simpa only [Real.sqrt_mul hV_nn, hsqrt_pow t] using Real.le_sqrt_of_sq_le hsq

end LyapunovConvergence

/-! ### 5. Positive and Step-Size Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma finTwo_mixMatrix_isConsensusContraction :
    IsConsensusContraction
      (Matrix.of ![![(3 : ℝ) / 4, 1 / 4], ![1 / 4, 3 / 4]]) ((1 : ℝ) / 2) := by
  refine ⟨by norm_num, by norm_num, ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, fun v ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  · simp [mixVec_apply, nodeMean_apply, Fin.sum_univ_two]
    linarith

private lemma real_shifted_half_sq_hasLipschitzGrad (c : ℝ) :
    TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun x : ℝ ↦ (1 : ℝ) / 2 * (x - c) ^ 2) (fun x : ℝ ↦ x - c) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 : HasFDerivAt (fun z : ℝ ↦ z - c) (ContinuousLinearMap.id ℝ ℝ - 0) x :=
      HasFDerivAt.sub (hasFDerivAt_id x) (hasFDerivAt_const c x)
    have h2 : HasFDerivAt (fun y : ℝ ↦ ‖y‖ ^ 2) (2 • innerSL ℝ (x - c)) (x - c) :=
      (hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt
    have h3 : HasFDerivAt (fun z : ℝ ↦ ((1 : ℝ) / 2) • ‖z - c‖ ^ 2)
        (((1 : ℝ) / 2) • ((2 • innerSL ℝ (x - c)).comp (ContinuousLinearMap.id ℝ ℝ - 0))) x :=
      HasFDerivAt.const_smul (HasFDerivAt.comp x h2 h1) ((1 : ℝ) / 2)
    have hfn : (fun z : ℝ ↦ ((1 : ℝ) / 2) • ‖z - c‖ ^ 2) =
        fun z : ℝ ↦ (1 : ℝ) / 2 * (z - c) ^ 2 := by
      ext z; simp [Real.norm_eq_abs, sq_abs]
    rw [hfn] at h3
    refine HasFDerivAt.congr_fderiv h3 ?_
    ext; simp [nsmul_eq_mul]
  · simp

private lemma real_shifted_half_sq_convexOn (c : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ ↦ (1 : ℝ) / 2 * (x - c) ^ 2) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : a * x + b * y - c = a * (x - c) + b * (y - c) := by
    calc
      a * x + b * y - c = a * x + b * y - 1 * c := by ring
      _ = a * x + b * y - (a + b) * c := by rw [hab]
      _ = a * (x - c) + b * (y - c) := by ring
  have hid : (1 : ℝ) / 2 * (a * x + b * y - c) ^ 2 =
      a * ((1 : ℝ) / 2 * (x - c) ^ 2) + b * ((1 : ℝ) / 2 * (y - c) ^ 2) -
        (1 : ℝ) / 2 * a * b * (x - y) ^ 2 := by
    rw [h1]
    calc
      (1 : ℝ) / 2 * (a * (x - c) + b * (y - c)) ^ 2
          = (a + b) * ((1 : ℝ) / 2 * a * (x - c) ^ 2 + (1 : ℝ) / 2 * b * (y - c) ^ 2) -
            (1 : ℝ) / 2 * a * b * (x - y) ^ 2 := by ring
      _ = a * ((1 : ℝ) / 2 * (x - c) ^ 2) + b * ((1 : ℝ) / 2 * (y - c) ^ 2) -
            (1 : ℝ) / 2 * a * b * (x - y) ^ 2 := by rw [hab]; ring
  have hnonneg : 0 ≤ (1 : ℝ) / 2 * a * b * (x - y) ^ 2 := by positivity
  simp only [smul_eq_mul]
  linarith

/-- **Non-vacuity and heterogeneous linear convergence witness on `Fin 2 → ℝ`:**
for heterogeneous local objectives `h 0 x = (1 / 2) * (x - 1) ^ 2` and
`h 1 x = (1 / 2) * (x + 1) ^ 2` (whose local minimizers `1 ≠ -1` differ from the global minimizer
`xStar = 0`), non-uniform doubly stochastic matrix `W = !![3/4, 1/4; 1/4, 3/4]` (`lam = 1 / 2`),
and non-consensus initialization `x0 = ![2, 0]`, `z0 = ![1, 1]`, all hypotheses of
`Optimization.norm_atcGtTrajectory_sub_le` hold simultaneously, `gtLyapunov` starts at `3 > 0`, and
every node converges geometrically to `0`. -/
theorem gt_finTwo_linear_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (h : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ)
      (x0 z0 : Fin 2 → ℝ),
      IsConsensusContraction W ((1 : ℝ) / 2) ∧
        (∀ j, ConvexOn ℝ univ (h j)) ∧
        (∀ j, TauCeti.HasLipschitzGrad (1 : ℝ) (h j) (g j)) ∧
        StrongConvexOn univ (1 : ℝ)
          (fun u : ℝ ↦ ((1 : ℝ) / (Fintype.card (Fin 2) : ℝ)) * ∑ j : Fin 2, h j u) ∧
        ∑ j : Fin 2, g j 0 = 0 ∧
        (1 : ℝ) / 16384 ≤
          1 * (1 - ((1 : ℝ) / 2) ^ 2) ^ 3 / (2304 * (Fintype.card (Fin 2) : ℝ) * 1 ^ 2) ∧
        ∑ j : Fin 2, z0 j = ∑ j : Fin 2, g j (x0 j) ∧
        gtLyapunov ((1 : ℝ) / 2) ((1 : ℝ) / 16384) 0 x0 z0 = 3 ∧
        ∀ (t : ℕ) (j : Fin 2),
          ‖(atcGtTrajectory (fun _ ↦ W) g ((1 : ℝ) / 16384) x0 z0 t).1 j - 0‖ ≤
            Real.sqrt 6 * (Real.sqrt (1 - (1 : ℝ) / 32768)) ^ t := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 4, 1 / 4], ![1 / 4, 3 / 4]]
  let h : Fin 2 → ℝ → ℝ :=
    ![fun x ↦ (1 : ℝ) / 2 * (x - 1) ^ 2, fun x ↦ (1 : ℝ) / 2 * (x + 1) ^ 2]
  let g : Fin 2 → ℝ → ℝ := ![fun x ↦ x - 1, fun x ↦ x + 1]
  let x0 : Fin 2 → ℝ := ![2, 0]
  let z0 : Fin 2 → ℝ := ![1, 1]
  have hW := finTwo_mixMatrix_isConsensusContraction
  have hconv : ∀ j : Fin 2, ConvexOn ℝ univ (h j) := fun j ↦ by
    fin_cases j
    · exact real_shifted_half_sq_convexOn 1
    · simpa [h, sub_neg_eq_add] using real_shifted_half_sq_convexOn (-1)
  have hsmooth : ∀ j : Fin 2, TauCeti.HasLipschitzGrad (1 : ℝ) (h j) (g j) := fun j ↦ by
    fin_cases j
    · exact real_shifted_half_sq_hasLipschitzGrad 1
    · simpa [h, g, sub_neg_eq_add] using real_shifted_half_sq_hasLipschitzGrad (-1)
  have havg_eq : (fun u : ℝ ↦ ((1 : ℝ) / (Fintype.card (Fin 2) : ℝ)) * ∑ j : Fin 2, h j u) =
      fun u : ℝ ↦ (1 : ℝ) / 2 * ‖u‖ ^ 2 + (1 : ℝ) / 2 := by
    ext u; simp [h, Fin.sum_univ_two]; ring
  have hstrong : StrongConvexOn univ (1 : ℝ)
      (fun u : ℝ ↦ ((1 : ℝ) / (Fintype.card (Fin 2) : ℝ)) * ∑ j : Fin 2, h j u) := by
    rw [havg_eq, strongConvexOn_iff_convex]
    have hsub : (fun x : ℝ ↦ ((1 : ℝ) / 2 * ‖x‖ ^ 2 + (1 : ℝ) / 2) - (1 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun _ ↦ (1 : ℝ) / 2 := by ext x; ring
    rw [hsub]; exact convexOn_const _ convex_univ
  have hstat : ∑ j : Fin 2, g j 0 = 0 := by simp [g, Fin.sum_univ_two]
  have hα_le : (1 : ℝ) / 16384 ≤
      1 * (1 - ((1 : ℝ) / 2) ^ 2) ^ 3 / (2304 * (Fintype.card (Fin 2) : ℝ) * 1 ^ 2) := by norm_num
  have hz_inv : ∑ j : Fin 2, z0 j = ∑ j : Fin 2, g j (x0 j) := by
    simp [x0, z0, g, Fin.sum_univ_two]; norm_num
  have hlyap0 : gtLyapunov ((1 : ℝ) / 2) ((1 : ℝ) / 16384) 0 x0 z0 = 3 := by
    simp [gtLyapunov_apply, nodeMean_apply, x0, z0, Fin.sum_univ_two]; norm_num
  refine ⟨W, h, g, x0, z0, hW, hconv, hsmooth, hstrong, hstat, hα_le, hz_inv, hlyap0, fun t j ↦ ?_⟩
  have hrate := norm_atcGtTrajectory_sub_le (L := fun _ ↦ 1) (W := fun _ ↦ W)
    zero_lt_one zero_lt_one le_rfl hsmooth (fun _ ↦ le_rfl) hstrong hstat
    (fun _ ↦ hW) (by norm_num) hα_le hz_inv t j
  have hmin : min ((1 : ℝ) * ((1 : ℝ) / 16384) / 2) ((1 - ((1 : ℝ) / 2) ^ 2) / 4) =
      (1 : ℝ) / 32768 := by norm_num
  rw [hlyap0, hmin, show (2 : ℝ) * 3 = 6 by norm_num] at hrate
  exact hrate

/-- **Step-size sharpness witness on `Fin 2 → ℝ`:** when all structural assumptions hold
(`h j x = (1 / 2) * x ^ 2`, `W = !![3/4, 1/4; 1/4, 3/4]` with `lam = 1 / 2`, `xStar = 0`,
`x0 = ![1, 1]`, `z0 = ![1, 1]`), choosing step size `α = 3` above the threshold causes
`gtLyapunov` to strictly expand from `1` to `4` in a single step, refuting any `q ≤ 1` Lyapunov
contraction beyond the stepsize ceiling. -/
theorem gt_stepsize_sharpness_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (h : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ)
      (x0 z0 : Fin 2 → ℝ),
      IsConsensusContraction W ((1 : ℝ) / 2) ∧
        (∀ j, ConvexOn ℝ univ (h j)) ∧
        (∀ j, TauCeti.HasLipschitzGrad (1 : ℝ) (h j) (g j)) ∧
        StrongConvexOn univ (1 : ℝ)
          (fun u : ℝ ↦ ((1 : ℝ) / (Fintype.card (Fin 2) : ℝ)) * ∑ j : Fin 2, h j u) ∧
        ∑ j : Fin 2, g j 0 = 0 ∧
        ∑ j : Fin 2, z0 j = ∑ j : Fin 2, g j (x0 j) ∧
        1 * (1 - ((1 : ℝ) / 2) ^ 2) ^ 3 / (2304 * (Fintype.card (Fin 2) : ℝ) * 1 ^ 2) < 3 ∧
        gtLyapunov ((1 : ℝ) / 2) 3 0 x0 z0 = 1 ∧
        gtLyapunov ((1 : ℝ) / 2) 3 0
          (atcGtStep W g 3 x0 z0).1 (atcGtStep W g 3 x0 z0).2 = 4 ∧
        gtLyapunov ((1 : ℝ) / 2) 3 0 x0 z0 <
          gtLyapunov ((1 : ℝ) / 2) 3 0
            (atcGtStep W g 3 x0 z0).1 (atcGtStep W g 3 x0 z0).2 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 4, 1 / 4], ![1 / 4, 3 / 4]]
  let h : Fin 2 → ℝ → ℝ := fun _ x ↦ (1 : ℝ) / 2 * x ^ 2
  let g : Fin 2 → ℝ → ℝ := fun _ x ↦ x
  let x0 : Fin 2 → ℝ := ![1, 1]
  let z0 : Fin 2 → ℝ := ![1, 1]
  have hW := finTwo_mixMatrix_isConsensusContraction
  have hconv : ∀ j : Fin 2, ConvexOn ℝ univ (h j) := fun _ ↦ by
    simpa [h] using real_shifted_half_sq_convexOn 0
  have hsmooth : ∀ j : Fin 2, TauCeti.HasLipschitzGrad (1 : ℝ) (h j) (g j) := fun _ ↦ by
    simpa [h, g] using real_shifted_half_sq_hasLipschitzGrad 0
  have havg_eq : (fun u : ℝ ↦ ((1 : ℝ) / (Fintype.card (Fin 2) : ℝ)) * ∑ j : Fin 2, h j u) =
      fun u : ℝ ↦ (1 : ℝ) / 2 * ‖u‖ ^ 2 := by ext u; simp [h]
  have hstrong : StrongConvexOn univ (1 : ℝ)
      (fun u : ℝ ↦ ((1 : ℝ) / (Fintype.card (Fin 2) : ℝ)) * ∑ j : Fin 2, h j u) := by
    rw [havg_eq]; exact TauCeti.strongConvexOn_half_mul_norm_sq (1 : ℝ)
  have hstat : ∑ j : Fin 2, g j 0 = 0 := by simp [g]
  have hz_inv : ∑ j : Fin 2, z0 j = ∑ j : Fin 2, g j (x0 j) := by
    simp [x0, z0, g, Fin.sum_univ_two]
  have hα_gt :
      1 * (1 - ((1 : ℝ) / 2) ^ 2) ^ 3 / (2304 * (Fintype.card (Fin 2) : ℝ) * 1 ^ 2) < 3 := by
    norm_num
  have hlyap0 : gtLyapunov ((1 : ℝ) / 2) 3 0 x0 z0 = 1 := by
    simp [gtLyapunov_apply, nodeMean_apply, x0, z0, Fin.sum_univ_two]; norm_num
  have hlyap1 : gtLyapunov ((1 : ℝ) / 2) 3 0
      (atcGtStep W g 3 x0 z0).1 (atcGtStep W g 3 x0 z0).2 = 4 := by
    simp [gtLyapunov_apply, nodeMean_apply, atcGtStep_fst, atcGtStep_snd, W, g, x0, z0,
      Fin.sum_univ_two]; norm_num
  refine ⟨W, h, g, x0, z0, hW, hconv, hsmooth, hstrong, hstat, hz_inv, hα_gt, hlyap0, hlyap1,
    by linarith⟩

end Witnesses

end Optimization
