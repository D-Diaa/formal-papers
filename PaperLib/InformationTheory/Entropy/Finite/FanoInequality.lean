/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy
public import PaperLib.InformationTheory.Entropy.Finite.RealShannon

/-!
# Finite Markov Chains, Data Processing Inequality, and Fano's Inequality

Finite-alphabet Markov chains $X \to Y \to Z$ on finite joint probability distributions, conditional
mutual information $I(X; Z \mid Y)$ with nonnegativity and Markov-chain vanishing
characterization, the Data Processing Inequality for both Markov chains and
deterministic/randomized post-processing channels, and Fano's inequality (both sharp and weakened
forms, in both nats and base-2 bits) for arbitrary joint distributions, Markov chains, randomized
estimators, and deterministic estimators, proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.finMarginalXY`, `PaperLib.InformationTheory.finMarginalYZ`,
  `PaperLib.InformationTheory.finMarginalXZ`, `PaperLib.InformationTheory.finMarginalMid`:
  pairwise and middle marginals of a ternary weight function `p : α × β × γ → ℝ`.
- `PaperLib.InformationTheory.IsFinMarkovChain`: finite Markov chain predicate $X \to Y \to Z$.
- `PaperLib.InformationTheory.finCondMutualInfo`: finite conditional mutual information
  $I(X; Z \mid Y)$ (in nats).
- `PaperLib.InformationTheory.finKernelPushSnd`, `PaperLib.InformationTheory.finPushSnd`:
  stochastic Markov-kernel and deterministic post-processing pushforwards of the second coordinate.
- `PaperLib.InformationTheory.finErrorProb`: estimation error probability
  $P_e(q) = \sum_{x \ne \hat{x}} q(x, \hat{x})$.

## Main results

- `PaperLib.InformationTheory.finCondMutualInfo_eq_sum_log`,
  `PaperLib.InformationTheory.finCondMutualInfo_nonneg`,
  `PaperLib.InformationTheory.finCondMutualInfo_eq_zero_iff_isFinMarkovChain`: fiberwise KL
  representation, nonnegativity, and Markov-chain vanishing characterization.
- `PaperLib.InformationTheory.finMutualInfo_xy_sub_xz_eq`,
  `PaperLib.InformationTheory.finMutualInfo_xz_le_xy`,
  `PaperLib.InformationTheory.finMutualInfo_xz_le_yz`,
  `PaperLib.InformationTheory.finCondEntropy_xy_le_xz`,
  `PaperLib.InformationTheory.finMutualInfo_finKernelPushSnd_le`,
  `PaperLib.InformationTheory.finCondEntropy_le_finKernelPushSnd`,
  `PaperLib.InformationTheory.finMutualInfo_finPushSnd_le`,
  `PaperLib.InformationTheory.finCondEntropy_le_finPushSnd` (with base-2 bit variants): Data
  Processing Inequality for Markov chains, Markov kernels, and deterministic maps.
- `PaperLib.InformationTheory.finCondEntropy_le_fano`,
  `PaperLib.InformationTheory.finCondEntropyBits_le_fano`,
  `PaperLib.InformationTheory.finCondEntropy_le_log_two_add_mul_log_card`,
  `PaperLib.InformationTheory.finCondEntropyBits_le_one_add_mul_logb_card`, Markov-chain Fano
  bounds (`finCondEntropy_xy_le_fano`, etc.), randomized-kernel Fano bounds
  (`finCondEntropy_le_fano_kernel`, etc.), and deterministic-estimator Fano bounds
  (`finCondEntropy_le_fano_det`, `finShannonEntropy_sub_finMutualInfo_le_fano_det`, etc.).
- `PaperLib.InformationTheory.exists_bool_strict_finDataProcessing`: strict Data Processing
  Inequality separation on `Bool × Bool × Bool`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, Ch. 2, Sections 2.8 and 2.10, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*
  (2011), 2nd ed., Cambridge University Press, Cambridge, Ch. 3, Lemma 3.8.

## Tags

Markov chain, conditional mutual information, data processing inequality, Fano inequality,
Shannon entropy
-/

public section

noncomputable section

open scoped BigOperators
open Finset

namespace PaperLib.InformationTheory

open _root_.InformationTheory

section ThreeVarMarginals

variable {α β γ : Type*}

/-- $(X, Y)$-marginal $p_{XY}(x, y) = \sum_z p(x, y, z)$ of `p : α × β × γ → ℝ`. -/
def finMarginalXY [Fintype γ] (p : α × β × γ → ℝ) (xy : α × β) : ℝ :=
  ∑ z, p (xy.1, xy.2, z)

/-- Evaluation of `finMarginalXY`. -/
@[grind =] lemma finMarginalXY_apply [Fintype γ] (p : α × β × γ → ℝ) (x : α) (y : β) :
    finMarginalXY p (x, y) = ∑ z, p (x, y, z) := by
  rfl

/-- $(Y, Z)$-marginal $p_{YZ}(y, z) = \sum_x p(x, y, z)$ of `p : α × β × γ → ℝ`. -/
def finMarginalYZ [Fintype α] (p : α × β × γ → ℝ) (yz : β × γ) : ℝ :=
  ∑ x, p (x, yz.1, yz.2)

/-- Evaluation of `finMarginalYZ`. -/
@[grind =] lemma finMarginalYZ_apply [Fintype α] (p : α × β × γ → ℝ) (y : β) (z : γ) :
    finMarginalYZ p (y, z) = ∑ x, p (x, y, z) := by
  rfl

/-- $(X, Z)$-marginal $p_{XZ}(x, z) = \sum_y p(x, y, z)$ of `p : α × β × γ → ℝ`. -/
def finMarginalXZ [Fintype β] (p : α × β × γ → ℝ) (xz : α × γ) : ℝ :=
  ∑ y, p (xz.1, y, xz.2)

/-- Evaluation of `finMarginalXZ`. -/
@[grind =] lemma finMarginalXZ_apply [Fintype β] (p : α × β × γ → ℝ) (x : α) (z : γ) :
    finMarginalXZ p (x, z) = ∑ y, p (x, y, z) := by
  rfl

/-- Middle $Y$-marginal $p_Y(y) = \sum_x \sum_z p(x, y, z)$ of `p : α × β × γ → ℝ`. -/
def finMarginalMid [Fintype α] [Fintype γ] (p : α × β × γ → ℝ) (y : β) : ℝ :=
  ∑ x, ∑ z, p (x, y, z)

/-- Evaluation of `finMarginalMid`. -/
@[grind =] lemma finMarginalMid_apply [Fintype α] [Fintype γ] (p : α × β × γ → ℝ) (y : β) :
    finMarginalMid p y = ∑ x, ∑ z, p (x, y, z) := by
  rfl

/-- `finMarginalSnd (finMarginalXY p) = finMarginalMid p`. -/
@[simp, grind =] lemma finMarginalSnd_finMarginalXY [Fintype α] [Fintype γ]
    (p : α × β × γ → ℝ) :
    finMarginalSnd (finMarginalXY p) = finMarginalMid p := by
  funext y
  simp [finMarginalSnd_apply, finMarginalXY_apply, finMarginalMid_apply]

/-- `finMarginalFst (finMarginalYZ p) = finMarginalMid p`. -/
@[simp, grind =] lemma finMarginalFst_finMarginalYZ [Fintype α] [Fintype γ]
    (p : α × β × γ → ℝ) :
    finMarginalFst (finMarginalYZ p) = finMarginalMid p := by
  funext y
  simp only [finMarginalFst_apply, finMarginalYZ_apply, finMarginalMid_apply]
  exact Finset.sum_comm

/-- `finMarginalFst (finMarginalXY p) = finMarginalFst (finMarginalXZ p)`. -/
lemma finMarginalFst_finMarginalXY_eq_xz [Fintype β] [Fintype γ] (p : α × β × γ → ℝ) :
    finMarginalFst (finMarginalXY p) = finMarginalFst (finMarginalXZ p) := by
  funext x
  simp only [finMarginalFst_apply, finMarginalXY_apply, finMarginalXZ_apply]
  exact Finset.sum_comm

/-- `finMarginalSnd (finMarginalYZ p) = finMarginalSnd (finMarginalXZ p)`. -/
lemma finMarginalSnd_finMarginalYZ_eq_xz [Fintype α] [Fintype β] (p : α × β × γ → ℝ) :
    finMarginalSnd (finMarginalYZ p) = finMarginalSnd (finMarginalXZ p) := by
  funext z
  simp only [finMarginalSnd_apply, finMarginalYZ_apply, finMarginalXZ_apply]
  exact Finset.sum_comm

/-- `finMarginalXY p` is nonnegative whenever `p` is nonnegative. -/
lemma finMarginalXY_nonneg [Fintype γ] {p : α × β × γ → ℝ} (hp0 : ∀ w, 0 ≤ p w) (xy : α × β) :
    0 ≤ finMarginalXY p xy :=
  Finset.sum_nonneg fun z _ ↦ hp0 (xy.1, xy.2, z)

/-- `finMarginalXY p` sums to `1` whenever `p` sums to `1`. -/
lemma sum_finMarginalXY [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp1 : ∑ w, p w = 1) :
    ∑ xy, finMarginalXY p xy = 1 := by
  rw [Fintype.sum_prod_type]
  simpa [finMarginalXY_apply, Fintype.sum_prod_type] using hp1

/-- `finMarginalYZ p` is nonnegative whenever `p` is nonnegative. -/
lemma finMarginalYZ_nonneg [Fintype α] {p : α × β × γ → ℝ} (hp0 : ∀ w, 0 ≤ p w) (yz : β × γ) :
    0 ≤ finMarginalYZ p yz :=
  Finset.sum_nonneg fun x _ ↦ hp0 (x, yz.1, yz.2)

/-- `finMarginalYZ p` sums to `1` whenever `p` sums to `1`. -/
lemma sum_finMarginalYZ [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp1 : ∑ w, p w = 1) :
    ∑ yz, finMarginalYZ p yz = 1 := by
  rw [Fintype.sum_prod_type]
  have hp_sum := hp1
  rw [Fintype.sum_prod_type] at hp_sum
  simp_rw [Fintype.sum_prod_type] at hp_sum
  rw [← hp_sum]
  calc ∑ y : β, ∑ z : γ, ∑ x : α, p (x, y, z)
      = ∑ y : β, ∑ x : α, ∑ z : γ, p (x, y, z) :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    _ = ∑ x : α, ∑ y : β, ∑ z : γ, p (x, y, z) := Finset.sum_comm

/-- `finMarginalXZ p` is nonnegative whenever `p` is nonnegative. -/
lemma finMarginalXZ_nonneg [Fintype β] {p : α × β × γ → ℝ} (hp0 : ∀ w, 0 ≤ p w) (xz : α × γ) :
    0 ≤ finMarginalXZ p xz :=
  Finset.sum_nonneg fun y _ ↦ hp0 (xz.1, y, xz.2)

/-- `finMarginalXZ p` sums to `1` whenever `p` sums to `1`. -/
lemma sum_finMarginalXZ [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp1 : ∑ w, p w = 1) :
    ∑ xz, finMarginalXZ p xz = 1 := by
  rw [Fintype.sum_prod_type]
  have hp_sum := hp1
  rw [Fintype.sum_prod_type] at hp_sum
  simp_rw [Fintype.sum_prod_type] at hp_sum
  rw [← hp_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm

/-- `finMarginalMid p` is nonnegative whenever `p` is nonnegative. -/
lemma finMarginalMid_nonneg [Fintype α] [Fintype γ] {p : α × β × γ → ℝ} (hp0 : ∀ w, 0 ≤ p w)
    (y : β) :
    0 ≤ finMarginalMid p y :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z _ ↦ hp0 (x, y, z)

/-- `finMarginalMid p` sums to `1` whenever `p` sums to `1`. -/
lemma sum_finMarginalMid [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp1 : ∑ w, p w = 1) :
    ∑ y, finMarginalMid p y = 1 := by
  rw [← finMarginalSnd_finMarginalXY]
  exact sum_finMarginalSnd (sum_finMarginalXY hp1)

/-- Finite Markov chain predicate $X \to Y \to Z$ on a joint distribution `p : α × β × γ → ℝ`:
$p(x, y, z)\, p_Y(y) = p_{XY}(x, y)\, p_{YZ}(y, z)$ for all $(x, y, z)$. -/
def IsFinMarkovChain [Fintype α] [Fintype γ] (p : α × β × γ → ℝ) : Prop :=
  ∀ x y z, p (x, y, z) * finMarginalMid p y = finMarginalXY p (x, y) * finMarginalYZ p (y, z)

/-- Definitional unfolding of `PaperLib.InformationTheory.IsFinMarkovChain`. -/
lemma isFinMarkovChain_def [Fintype α] [Fintype γ] (p : α × β × γ → ℝ) :
    IsFinMarkovChain p ↔
      ∀ x y z, p (x, y, z) * finMarginalMid p y = finMarginalXY p (x, y) * finMarginalYZ p (y, z) :=
  Iff.rfl

/-- Symmetry of the finite Markov chain property: $X \to Y \to Z$ iff $Z \to Y \to X$. -/
theorem isFinMarkovChain_rev [Fintype α] [Fintype γ] {p : α × β × γ → ℝ}
    (h : IsFinMarkovChain p) :
    IsFinMarkovChain (fun zyx : γ × β × α ↦ p (zyx.2.2, zyx.2.1, zyx.1)) := by
  intro z y x
  have hmid : finMarginalMid (fun zyx : γ × β × α ↦ p (zyx.2.2, zyx.2.1, zyx.1)) y =
      finMarginalMid p y := by
    simp only [finMarginalMid_apply]
    exact Finset.sum_comm
  have hxy : finMarginalXY (fun zyx : γ × β × α ↦ p (zyx.2.2, zyx.2.1, zyx.1)) (z, y) =
      finMarginalYZ p (y, z) := rfl
  have hyz : finMarginalYZ (fun zyx : γ × β × α ↦ p (zyx.2.2, zyx.2.1, zyx.1)) (y, x) =
      finMarginalXY p (x, y) := rfl
  rw [hmid, hxy, hyz, mul_comm (finMarginalYZ p (y, z))]
  exact h x y z

/-- Finite conditional mutual information
$I(X; Z \mid Y) = H(X, Y) + H(Y, Z) - H(Y) - H(X, Y, Z)$ (in nats). -/
def finCondMutualInfo [Fintype α] [Fintype β] [Fintype γ] (p : α × β × γ → ℝ) : ℝ :=
  finJointEntropy (finMarginalXY p) + finJointEntropy (finMarginalYZ p) -
    finShannonEntropy (finMarginalMid p) - finShannonEntropy p

/-- Definitional unfolding of `PaperLib.InformationTheory.finCondMutualInfo`. -/
lemma finCondMutualInfo_def [Fintype α] [Fintype β] [Fintype γ] (p : α × β × γ → ℝ) :
    finCondMutualInfo p =
      finJointEntropy (finMarginalXY p) + finJointEntropy (finMarginalYZ p) -
        finShannonEntropy (finMarginalMid p) - finShannonEntropy p := by
  rfl

/-- Fiberwise KL-divergence representation of `finCondMutualInfo` for nonnegative `p`:
$I(X; Z \mid Y) =
\sum_{y, x, z} p(x, y, z) \log \frac{p(x, y, z)\, p_Y(y)}{p_{XY}(x, y)\, p_{YZ}(y, z)}$. -/
theorem finCondMutualInfo_eq_sum_log [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) :
    finCondMutualInfo p =
      ∑ y : β, ∑ x : α, ∑ z : γ,
        p (x, y, z) * Real.log ((p (x, y, z) * finMarginalMid p y) /
          (finMarginalXY p (x, y) * finMarginalYZ p (y, z))) := by
  rw [finCondMutualInfo_def, finJointEntropy_def, finJointEntropy_def,
    finShannonEntropy_eq_neg_sum_mul_log, finShannonEntropy_eq_neg_sum_mul_log,
    finShannonEntropy_eq_neg_sum_mul_log, finShannonEntropy_eq_neg_sum_mul_log]
  -- Step 1: expand each nonzero term via `Real.log_div` and `Real.log_mul`
  have hterm : ∀ (y : β) (x : α) (z : γ),
      p (x, y, z) * Real.log ((p (x, y, z) * finMarginalMid p y) /
          (finMarginalXY p (x, y) * finMarginalYZ p (y, z))) =
        p (x, y, z) * Real.log (p (x, y, z)) +
          p (x, y, z) * Real.log (finMarginalMid p y) -
          p (x, y, z) * Real.log (finMarginalXY p (x, y)) -
          p (x, y, z) * Real.log (finMarginalYZ p (y, z)) := by
    intro y x z
    by_cases hxyz : p (x, y, z) = 0
    · simp [hxyz]
    · have hpos : 0 < p (x, y, z) := lt_of_le_of_ne (hp0 (x, y, z)) (Ne.symm hxyz)
      have hxy_pos : 0 < finMarginalXY p (x, y) :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun z' _ ↦ hp0 (x, y, z')) (Finset.mem_univ z))
      have hyz_pos : 0 < finMarginalYZ p (y, z) :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ ↦ hp0 (x', y, z)) (Finset.mem_univ x))
      have hy_pos : 0 < finMarginalMid p y := by
        have hle : finMarginalXY p (x, y) ≤ finMarginalMid p y :=
          Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun z' _ ↦ hp0 (x', y, z'))
            (Finset.mem_univ x)
        exact lt_of_lt_of_le hxy_pos hle
      rw [Real.log_div (mul_pos hpos hy_pos).ne' (mul_pos hxy_pos hyz_pos).ne',
        Real.log_mul hpos.ne' hy_pos.ne', Real.log_mul hxy_pos.ne' hyz_pos.ne']
      ring
  -- Step 2: collapse the four separated triple sums into the four entropies
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_xyz : (∑ y : β, ∑ x : α, ∑ z : γ, p (x, y, z) * Real.log (p (x, y, z))) =
      ∑ w : α × β × γ, p w * Real.log (p w) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hsum_mid : (∑ y : β, ∑ x : α, ∑ z : γ, p (x, y, z) * Real.log (finMarginalMid p y)) =
      ∑ y : β, finMarginalMid p y * Real.log (finMarginalMid p y) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [← Finset.sum_mul, finMarginalMid_apply]
  have hsum_xy : (∑ y : β, ∑ x : α, ∑ z : γ, p (x, y, z) * Real.log (finMarginalXY p (x, y))) =
      ∑ xy : α × β, finMarginalXY p xy * Real.log (finMarginalXY p xy) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, finMarginalXY_apply]
  have hsum_yz : (∑ y : β, ∑ x : α, ∑ z : γ, p (x, y, z) * Real.log (finMarginalYZ p (y, z))) =
      ∑ yz : β × γ, finMarginalYZ p yz * Real.log (finMarginalYZ p yz) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul, finMarginalYZ_apply]
  rw [hsum_xyz, hsum_mid, hsum_xy, hsum_yz]
  ring

private lemma eq_zero_of_finMarginalMid_eq_zero [Fintype α] [Fintype γ]
    {p : α × β × γ → ℝ} (hp0 : ∀ w, 0 ≤ p w) {y : β} (hy0 : finMarginalMid p y = 0)
    (x : α) (z : γ) :
    p (x, y, z) = 0 := by
  have hx : ∑ z' : γ, p (x, y, z') = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
      Finset.sum_nonneg fun z' _ ↦ hp0 (x', y, z')).1 hy0 x (Finset.mem_univ x)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ hp0 (x, y, z')).1 hx z (Finset.mem_univ z)

private def fiberJointDist [Fintype α] [Fintype γ] (p : α × β × γ → ℝ) (y : β)
    (xz : α × γ) : ℝ :=
  p (xz.1, y, xz.2) / finMarginalMid p y

private def fiberProdDist [Fintype α] [Fintype γ] (p : α × β × γ → ℝ) (y : β)
    (xz : α × γ) : ℝ :=
  (finMarginalXY p (xz.1, y) / finMarginalMid p y) *
    (finMarginalYZ p (y, xz.2) / finMarginalMid p y)

private lemma fiber_kl_props [Fintype α] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) {y : β} (hy_pos : 0 < finMarginalMid p y) :
    (∀ xz, 0 ≤ fiberJointDist p y xz) ∧
      (∑ xz : α × γ, fiberJointDist p y xz = 1) ∧
      (∀ xz, 0 ≤ fiberProdDist p y xz) ∧
      (∑ xz : α × γ, fiberProdDist p y xz = 1) ∧
      (∀ xz, fiberProdDist p y xz = 0 → fiberJointDist p y xz = 0) ∧
      (∑ x : α, ∑ z : γ, p (x, y, z) * Real.log ((p (x, y, z) * finMarginalMid p y) /
        (finMarginalXY p (x, y) * finMarginalYZ p (y, z)))) =
        finMarginalMid p y * discreteKLDiv (fiberJointDist p y) (fiberProdDist p y) := by
  have hP0 : ∀ xz, 0 ≤ fiberJointDist p y xz :=
    fun xz ↦ div_nonneg (hp0 (xz.1, y, xz.2)) hy_pos.le
  have hP1 : ∑ xz : α × γ, fiberJointDist p y xz = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [fiberJointDist, ← Finset.sum_div]
    exact div_self hy_pos.ne'
  have hQ0 : ∀ xz, 0 ≤ fiberProdDist p y xz := fun xz ↦ mul_nonneg
    (div_nonneg (Finset.sum_nonneg fun z' _ ↦ hp0 (xz.1, y, z')) hy_pos.le)
    (div_nonneg (Finset.sum_nonneg fun x' _ ↦ hp0 (x', y, xz.2)) hy_pos.le)
  have hQ1 : ∑ xz : α × γ, fiberProdDist p y xz = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [fiberProdDist, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
    have hsum_xy : (∑ x : α, finMarginalXY p (x, y)) = finMarginalMid p y := rfl
    have hsum_yz : (∑ z : γ, finMarginalYZ p (y, z)) = finMarginalMid p y := by
      rw [← finMarginalFst_finMarginalYZ, finMarginalFst_apply]
    rw [hsum_xy, hsum_yz, div_self hy_pos.ne', one_mul]
  have hsupp : ∀ xz, fiberProdDist p y xz = 0 → fiberJointDist p y xz = 0 := fun ⟨x, z⟩ hQ0' ↦ by
    rcases mul_eq_zero.1 hQ0' with hxy0 | hyz0
    · have hxy := (div_eq_zero_iff.1 hxy0).resolve_right hy_pos.ne'
      have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ hp0 (x, y, z')).1 hxy z
        (Finset.mem_univ z)
      simp only [fiberJointDist, hp_zero, zero_div]
    · have hyz := (div_eq_zero_iff.1 hyz0).resolve_right hy_pos.ne'
      have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ hp0 (x', y, z)).1 hyz x
        (Finset.mem_univ x)
      simp only [fiberJointDist, hp_zero, zero_div]
  have hkl : (∑ x : α, ∑ z : γ, p (x, y, z) * Real.log ((p (x, y, z) * finMarginalMid p y) /
        (finMarginalXY p (x, y) * finMarginalYZ p (y, z)))) =
      finMarginalMid p y * discreteKLDiv (fiberJointDist p y) (fiberProdDist p y) := by
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [fiberJointDist, fiberProdDist]
    have hrat : (p (x, y, z) / finMarginalMid p y) /
        ((finMarginalXY p (x, y) / finMarginalMid p y) *
          (finMarginalYZ p (y, z) / finMarginalMid p y)) =
        (p (x, y, z) * finMarginalMid p y) /
          (finMarginalXY p (x, y) * finMarginalYZ p (y, z)) := by
      field_simp [hy_pos.ne']
    rw [hrat]
    field_simp [hy_pos.ne']
  exact ⟨hP0, hP1, hQ0, hQ1, hsupp, hkl⟩

private lemma fiber_condMutualInfo_nonneg [Fintype α] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (y : β) :
    0 ≤ ∑ x : α, ∑ z : γ,
      p (x, y, z) * Real.log ((p (x, y, z) * finMarginalMid p y) /
        (finMarginalXY p (x, y) * finMarginalYZ p (y, z))) := by
  by_cases hy0 : finMarginalMid p y = 0
  · have hp_zero := eq_zero_of_finMarginalMid_eq_zero hp0 hy0
    simp only [hp_zero, zero_mul, Finset.sum_const_zero, le_refl]
  · have hy_pos : 0 < finMarginalMid p y := lt_of_le_of_ne
      (finMarginalMid_nonneg hp0 y) (Ne.symm hy0)
    obtain ⟨hP0, hP1, hQ0, hQ1, hsupp, hkl⟩ := fiber_kl_props hp0 hy_pos
    rw [hkl]
    exact mul_nonneg hy_pos.le (discreteKLDiv_nonneg hP0 hQ0 hP1 hQ1 hsupp)

/-- Nonnegativity of finite conditional mutual information: $I(X; Z \mid Y) \ge 0$. -/
theorem finCondMutualInfo_nonneg [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) :
    0 ≤ finCondMutualInfo p := by
  rw [finCondMutualInfo_eq_sum_log hp0]
  exact Finset.sum_nonneg fun y _ ↦ fiber_condMutualInfo_nonneg hp0 y

/-- Vanishing characterization:
$I(X; Z \mid Y) = 0$ iff $X \to Y \to Z$ is a finite Markov chain. -/
theorem finCondMutualInfo_eq_zero_iff_isFinMarkovChain [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β × γ → ℝ} (hp0 : ∀ w, 0 ≤ p w) :
    finCondMutualInfo p = 0 ↔ IsFinMarkovChain p := by
  constructor
  · -- Step 1: isolate each `y`-fiber via nonnegativity of fiberwise conditional MI
    intro h0 x y z
    by_cases hy0 : finMarginalMid p y = 0
    · have hpz := eq_zero_of_finMarginalMid_eq_zero hp0 hy0 x z
      have hxy : finMarginalXY p (x, y) = 0 :=
        Finset.sum_eq_zero fun z' _ ↦ eq_zero_of_finMarginalMid_eq_zero hp0 hy0 x z'
      simp only [hpz, zero_mul, hxy]
    · have hy_pos : 0 < finMarginalMid p y := lt_of_le_of_ne
        (finMarginalMid_nonneg hp0 y) (Ne.symm hy0)
      rw [finCondMutualInfo_eq_sum_log hp0] at h0
      have hy_zero : ∑ x' : α, ∑ z' : γ,
          p (x', y, z') * Real.log ((p (x', y, z') * finMarginalMid p y) /
            (finMarginalXY p (x', y) * finMarginalYZ p (y, z'))) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ fiber_condMutualInfo_nonneg hp0 y').1
          h0 y (Finset.mem_univ y)
      -- Step 2: apply Gibbs equality (`discreteKLDiv_eq_zero_iff_of_prob`) on fiber `y`
      obtain ⟨hP0, hP1, hQ0, hQ1, hsupp, hkl⟩ := fiber_kl_props hp0 hy_pos
      rw [hkl, mul_eq_zero] at hy_zero
      have hkl0 : discreteKLDiv (fiberJointDist p y) (fiberProdDist p y) = 0 :=
        hy_zero.resolve_left hy_pos.ne'
      have hPQ : fiberJointDist p y = fiberProdDist p y :=
        (discreteKLDiv_eq_zero_iff_of_prob hP0 hP1 hQ0 hQ1 hsupp).1 hkl0
      have hxz := congrFun hPQ (x, z)
      dsimp only [fiberJointDist, fiberProdDist] at hxz
      have hmul := congrArg (fun t ↦ t * (finMarginalMid p y) ^ 2) hxz
      field_simp [hy_pos.ne'] at hmul
      linarith
  · -- Step 3: under the Markov condition, every nonzero summand has log argument `1`
    intro hmc
    rw [finCondMutualInfo_eq_sum_log hp0]
    refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxyz : p (x, y, z) = 0
    · simp only [hxyz, zero_mul]
    · have hpos : 0 < p (x, y, z) := lt_of_le_of_ne (hp0 (x, y, z)) (Ne.symm hxyz)
      have hxy_pos : 0 < finMarginalXY p (x, y) :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun z' _ ↦ hp0 (x, y, z')) (Finset.mem_univ z))
      have hyz_pos : 0 < finMarginalYZ p (y, z) :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ ↦ hp0 (x', y, z)) (Finset.mem_univ x))
      rw [hmc x y z, div_self (mul_pos hxy_pos hyz_pos).ne', Real.log_one, mul_zero]

end ThreeVarMarginals

section DataProcessing

variable {α β γ : Type*}

/-- Exact mutual-information deficit along a finite Markov chain $X \to Y \to Z$:
$I(X; Y) - I(X; Z) = I(X; Y \mid Z)$. -/
theorem finMutualInfo_xy_sub_xz_eq [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hmc : IsFinMarkovChain p) :
    finMutualInfo (finMarginalXY p) - finMutualInfo (finMarginalXZ p) =
      finCondMutualInfo (fun xzy : α × γ × β ↦ p (xzy.1, xzy.2.2, xzy.2.1)) := by
  let q : α × γ × β → ℝ := fun xzy ↦ p (xzy.1, xzy.2.2, xzy.2.1)
  have hmc0 : finCondMutualInfo p = 0 := (finCondMutualInfo_eq_zero_iff_isFinMarkovChain hp0).2 hmc
  have hH_eq : finShannonEntropy q = finShannonEntropy p := by
    let e : (α × γ × β) ≃ (α × β × γ) :=
      Equiv.prodCongr (Equiv.refl α) (Equiv.prodComm γ β)
    exact finShannonEntropy_comp_equiv e p
  have hq_xy : finMarginalXY q = finMarginalXZ p := rfl
  have hq_yz : finMarginalYZ q = (finMarginalYZ p) ∘ Prod.swap := rfl
  have hq_mid : finMarginalMid q = finMarginalSnd (finMarginalXZ p) := by
    funext z
    simp only [finMarginalMid_apply, finMarginalSnd_apply, finMarginalXZ_apply, q]
  have hp_x : finMarginalFst (finMarginalXY p) = finMarginalFst (finMarginalXZ p) :=
    finMarginalFst_finMarginalXY_eq_xz p
  have hp_y : finMarginalSnd (finMarginalXY p) = finMarginalMid p :=
    finMarginalSnd_finMarginalXY p
  have hH_yz : finJointEntropy (finMarginalYZ q) = finJointEntropy (finMarginalYZ p) := by
    rw [hq_yz, finJointEntropy_comp_swap]
  rw [finMutualInfo_def, finMutualInfo_def, finCondMutualInfo_def]
  rw [finCondMutualInfo_def] at hmc0
  rw [hH_eq, hq_xy, hH_yz, hq_mid, hp_x, hp_y]
  linarith

/-- Data Processing Inequality for finite Markov chains $X \to Y \to Z$ (in nats):
$I(X; Z) \le I(X; Y)$. -/
theorem finMutualInfo_xz_le_xy [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hmc : IsFinMarkovChain p) :
    finMutualInfo (finMarginalXZ p) ≤ finMutualInfo (finMarginalXY p) := by
  have hdiff := finMutualInfo_xy_sub_xz_eq hp0 hmc
  have hnn : 0 ≤ finCondMutualInfo (fun xzy : α × γ × β ↦ p (xzy.1, xzy.2.2, xzy.2.1)) :=
    finCondMutualInfo_nonneg fun xzy ↦ hp0 (xzy.1, xzy.2.2, xzy.2.1)
  linarith

/-- Base-2 Data Processing Inequality for finite Markov chains $X \to Y \to Z$:
$I_2(X; Z) \le I_2(X; Y)$. -/
theorem finMutualInfoBits_xz_le_xy [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hmc : IsFinMarkovChain p) :
    finMutualInfoBits (finMarginalXZ p) ≤ finMutualInfoBits (finMarginalXY p) := by
  rw [finMutualInfoBits_def, finMutualInfoBits_def]
  exact div_le_div_of_nonneg_right (finMutualInfo_xz_le_xy hp0 hmc)
    (Real.log_pos (by norm_num)).le

/-- Symmetric Data Processing Inequality for finite Markov chains $X \to Y \to Z$:
$I(X; Z) \le I(Y; Z)$. -/
theorem finMutualInfo_xz_le_yz [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hmc : IsFinMarkovChain p) :
    finMutualInfo (finMarginalXZ p) ≤ finMutualInfo (finMarginalYZ p) := by
  let r : γ × β × α → ℝ := fun zyx ↦ p (zyx.2.2, zyx.2.1, zyx.1)
  have hr0 : ∀ w, 0 ≤ r w := fun w ↦ hp0 (w.2.2, w.2.1, w.1)
  have hrmc : IsFinMarkovChain r := isFinMarkovChain_rev hmc
  have h_rev := finMutualInfo_xz_le_xy hr0 hrmc
  have hxz_rev : finMarginalXZ r = (finMarginalXZ p) ∘ Prod.swap := rfl
  have hxy_rev : finMarginalXY r = (finMarginalYZ p) ∘ Prod.swap := rfl
  rw [hxz_rev, hxy_rev, finMutualInfo_comp_swap, finMutualInfo_comp_swap] at h_rev
  exact h_rev

/-- Base-2 symmetric Data Processing Inequality: $I_2(X; Z) \le I_2(Y; Z)$. -/
theorem finMutualInfoBits_xz_le_yz [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hmc : IsFinMarkovChain p) :
    finMutualInfoBits (finMarginalXZ p) ≤ finMutualInfoBits (finMarginalYZ p) := by
  rw [finMutualInfoBits_def, finMutualInfoBits_def]
  exact div_le_div_of_nonneg_right (finMutualInfo_xz_le_yz hp0 hmc)
    (Real.log_pos (by norm_num)).le

/-- Conditional-entropy form of the Data Processing Inequality along $X \to Y \to Z$:
$H(X \mid Y) \le H(X \mid Z)$. -/
theorem finCondEntropy_xy_le_xz [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hmc : IsFinMarkovChain p) :
    finCondEntropy (finMarginalXY p) ≤ finCondEntropy (finMarginalXZ p) := by
  have hxy0 : ∀ xy, 0 ≤ finMarginalXY p xy := fun xy ↦
    Finset.sum_nonneg fun z _ ↦ hp0 (xy.1, xy.2, z)
  have hxz0 : ∀ xz, 0 ≤ finMarginalXZ p xz := fun xz ↦
    Finset.sum_nonneg fun y _ ↦ hp0 (xz.1, y, xz.2)
  have hI := finMutualInfo_xz_le_xy hp0 hmc
  rw [finMutualInfo_eq_sub_finCondEntropy hxy0, finMutualInfo_eq_sub_finCondEntropy hxz0,
    finMarginalFst_finMarginalXY_eq_xz] at hI
  linarith

/-- Base-2 conditional-entropy DPI: $H_2(X \mid Y) \le H_2(X \mid Z)$. -/
theorem finCondEntropyBits_xy_le_xz [Fintype α] [Fintype β] [Fintype γ] {p : α × β × γ → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hmc : IsFinMarkovChain p) :
    finCondEntropyBits (finMarginalXY p) ≤ finCondEntropyBits (finMarginalXZ p) := by
  rw [finCondEntropyBits_def, finCondEntropyBits_def]
  exact div_le_div_of_nonneg_right (finCondEntropy_xy_le_xz hp0 hmc)
    (Real.log_pos (by norm_num)).le

/-- Pushforward of the second coordinate of `p : α × β → ℝ` through a stochastic Markov kernel
`K : β → γ → ℝ`: $(p \circ K)(x, z) = \sum_y p(x, y) K(y, z)$. -/
def finKernelPushSnd [Fintype β] (p : α × β → ℝ) (K : β → γ → ℝ) (xz : α × γ) : ℝ :=
  ∑ y, p (xz.1, y) * K y xz.2

/-- Evaluation of `finKernelPushSnd`. -/
@[grind =] lemma finKernelPushSnd_apply [Fintype β] (p : α × β → ℝ) (K : β → γ → ℝ)
    (x : α) (z : γ) :
    finKernelPushSnd p K (x, z) = ∑ y, p (x, y) * K y z := by
  rfl

/-- `finKernelPushSnd p K` is nonnegative for nonnegative `p` and nonnegative kernel `K`. -/
lemma finKernelPushSnd_nonneg [Fintype β] {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z)
    {K : β → γ → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (xz : α × γ) :
    0 ≤ finKernelPushSnd p K xz :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (hp0 (xz.1, y)) (hK0 y xz.2)

/-- `finKernelPushSnd p K` sums to `1` for normalized `p` and row-stochastic kernel `K`. -/
lemma sum_finKernelPushSnd [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp1 : ∑ z, p z = 1)
    {K : β → γ → ℝ} (hK1 : ∀ y, ∑ z, K y z = 1) :
    ∑ xz, finKernelPushSnd p K xz = 1 := by
  rw [Fintype.sum_prod_type]
  have hswap : (∑ x : α, ∑ z : γ, ∑ y : β, p (x, y) * K y z) =
      ∑ x : α, ∑ y : β, ∑ z : γ, p (x, y) * K y z :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  simp_rw [finKernelPushSnd_apply]
  rw [hswap]
  simp_rw [← Finset.mul_sum, hK1, mul_one]
  simpa [Fintype.sum_prod_type] using hp1

private lemma kernelCoupling_props [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z)
    {K : β → γ → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    let q : α × β × γ → ℝ := fun xyz ↦ p (xyz.1, xyz.2.1) * K xyz.2.1 xyz.2.2
    (∀ w, 0 ≤ q w) ∧ finMarginalXY q = p ∧ finMarginalXZ q = finKernelPushSnd p K ∧
      IsFinMarkovChain q := by
  intro q
  have hq0 : ∀ w, 0 ≤ q w := fun w ↦ mul_nonneg (hp0 (w.1, w.2.1)) (hK0 w.2.1 w.2.2)
  have hxy : finMarginalXY q = p := by
    funext ⟨x, y⟩
    simp only [finMarginalXY_apply, q, ← Finset.mul_sum, hK1 y, mul_one]
  have hxz : finMarginalXZ q = finKernelPushSnd p K := rfl
  have hmc : IsFinMarkovChain q := by
    intro x y z
    have hyz : finMarginalYZ q (y, z) = finMarginalSnd p y * K y z := by
      simp only [finMarginalYZ_apply, finMarginalSnd_apply, q, ← Finset.sum_mul]
    have hmid : finMarginalMid q y = finMarginalSnd p y := by
      rw [← finMarginalSnd_finMarginalXY, hxy]
    rw [hxy, hyz, hmid]
    dsimp only [q]
    ring
  exact ⟨hq0, hxy, hxz, hmc⟩

/-- Data Processing Inequality for randomized channel / kernel post-processing:
$I(X; Z) \le I(X; Y)$ when $Z \sim K(\cdot \mid Y)$. -/
theorem finMutualInfo_finKernelPushSnd_le [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z)
    {K : β → γ → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finMutualInfo (finKernelPushSnd p K) ≤ finMutualInfo p := by
  obtain ⟨hq0, hxy, hxz, hmc⟩ := kernelCoupling_props hp0 hK0 hK1
  simpa [hxy, hxz] using finMutualInfo_xz_le_xy hq0 hmc

/-- Base-2 DPI for randomized kernel post-processing. -/
theorem finMutualInfoBits_finKernelPushSnd_le [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z)
    {K : β → γ → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finMutualInfoBits (finKernelPushSnd p K) ≤ finMutualInfoBits p := by
  rw [finMutualInfoBits_def, finMutualInfoBits_def]
  exact div_le_div_of_nonneg_right (finMutualInfo_finKernelPushSnd_le hp0 hK0 hK1)
    (Real.log_pos (by norm_num)).le

/-- Conditional-entropy DPI for randomized kernel post-processing: $H(X \mid Y) \le H(X \mid Z)$. -/
theorem finCondEntropy_le_finKernelPushSnd [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z)
    {K : β → γ → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finCondEntropy p ≤ finCondEntropy (finKernelPushSnd p K) := by
  obtain ⟨hq0, hxy, hxz, hmc⟩ := kernelCoupling_props hp0 hK0 hK1
  simpa [hxy, hxz] using finCondEntropy_xy_le_xz hq0 hmc

/-- Base-2 conditional-entropy DPI for randomized kernel post-processing:
$H_2(X \mid Y) \le H_2(X \mid Z)$. -/
theorem finCondEntropyBits_le_finKernelPushSnd [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z)
    {K : β → γ → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finCondEntropyBits p ≤ finCondEntropyBits (finKernelPushSnd p K) := by
  rw [finCondEntropyBits_def, finCondEntropyBits_def]
  exact div_le_div_of_nonneg_right (finCondEntropy_le_finKernelPushSnd hp0 hK0 hK1)
    (Real.log_pos (by norm_num)).le

/-- Deterministic pushforward of the second coordinate of `p : α × β → ℝ` along `g : β → γ`:
$p_{X, g(Y)}(x, z) = \sum_{y : g(y) = z} p(x, y)$. -/
def finPushSnd [Fintype β] (p : α × β → ℝ) (g : β → γ) (xz : α × γ) : ℝ :=
  by classical exact ∑ y, if g y = xz.2 then p (xz.1, y) else 0

/-- Evaluation of `finPushSnd`. -/
lemma finPushSnd_apply [Fintype β] [DecidableEq γ] (p : α × β → ℝ) (g : β → γ) (x : α) (z : γ) :
    finPushSnd p g (x, z) = ∑ y, if g y = z then p (x, y) else 0 := by
  rw [finPushSnd]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : g y = z <;> simp [h]

private lemma finPushSnd_eq_finKernelPushSnd [Fintype β] [DecidableEq γ] (p : α × β → ℝ)
    (g : β → γ) :
    finPushSnd p g = finKernelPushSnd p (fun y z ↦ if g y = z then 1 else 0) := by
  funext ⟨x, z⟩
  rw [finPushSnd_apply, finKernelPushSnd_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

/-- `finPushSnd p g` is nonnegative whenever `p` is nonnegative. -/
lemma finPushSnd_nonneg [Fintype β] {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (g : β → γ)
    (xz : α × γ) :
    0 ≤ finPushSnd p g xz := by
  classical
  rw [finPushSnd_eq_finKernelPushSnd]
  exact finKernelPushSnd_nonneg hp0 (fun y z ↦ by split_ifs <;> norm_num) xz

/-- `finPushSnd p g` sums to `1` whenever `p` sums to `1`. -/
lemma sum_finPushSnd [Fintype α] [Fintype β] [Fintype γ] {p : α × β → ℝ}
    (hp1 : ∑ z, p z = 1) (g : β → γ) :
    ∑ xz, finPushSnd p g xz = 1 := by
  classical
  rw [finPushSnd_eq_finKernelPushSnd]
  exact sum_finKernelPushSnd hp1 fun y ↦ by simp

/-- Data Processing Inequality for deterministic functions $Z = g(Y)$ (in nats):
$I(X; g(Y)) \le I(X; Y)$. -/
theorem finMutualInfo_finPushSnd_le [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (g : β → γ) :
    finMutualInfo (finPushSnd p g) ≤ finMutualInfo p := by
  classical
  rw [finPushSnd_eq_finKernelPushSnd]
  exact finMutualInfo_finKernelPushSnd_le hp0 (fun y z ↦ by split_ifs <;> norm_num)
    (fun y ↦ by simp)

/-- Base-2 Data Processing Inequality for deterministic functions $Z = g(Y)$:
$I_2(X; g(Y)) \le I_2(X; Y)$. -/
theorem finMutualInfoBits_finPushSnd_le [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (g : β → γ) :
    finMutualInfoBits (finPushSnd p g) ≤ finMutualInfoBits p := by
  rw [finMutualInfoBits_def, finMutualInfoBits_def]
  exact div_le_div_of_nonneg_right (finMutualInfo_finPushSnd_le hp0 g)
    (Real.log_pos (by norm_num)).le

/-- Conditional-entropy DPI for deterministic functions $Z = g(Y)$:
$H(X \mid Y) \le H(X \mid g(Y))$. -/
theorem finCondEntropy_le_finPushSnd [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (g : β → γ) :
    finCondEntropy p ≤ finCondEntropy (finPushSnd p g) := by
  classical
  rw [finPushSnd_eq_finKernelPushSnd]
  exact finCondEntropy_le_finKernelPushSnd hp0 (fun y z ↦ by split_ifs <;> norm_num)
    (fun y ↦ by simp)

/-- Base-2 conditional-entropy DPI for deterministic functions:
$H_2(X \mid Y) \le H_2(X \mid g(Y))$. -/
theorem finCondEntropyBits_le_finPushSnd [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (g : β → γ) :
    finCondEntropyBits p ≤ finCondEntropyBits (finPushSnd p g) := by
  rw [finCondEntropyBits_def, finCondEntropyBits_def]
  exact div_le_div_of_nonneg_right (finCondEntropy_le_finPushSnd hp0 g)
    (Real.log_pos (by norm_num)).le

end DataProcessing

section Fano

variable {α β : Type*}

/-- Error probability $P_e(q) = \sum_{x \ne \hat{x}} q(x, \hat{x})$ for a joint distribution
`q : α × α → ℝ` of a target `X` and an estimator `X̂`. -/
def finErrorProb [Fintype α] (q : α × α → ℝ) : ℝ :=
  by classical exact ∑ z : α × α, if z.1 ≠ z.2 then q z else 0

/-- Definitional unfolding of `finErrorProb` with decidable equality. -/
lemma finErrorProb_def [Fintype α] [DecidableEq α] (q : α × α → ℝ) :
    finErrorProb q = ∑ z : α × α, if z.1 ≠ z.2 then q z else 0 := by
  rw [finErrorProb]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : z.1 = z.2 <;> simp [h]

/-- Complement identity `1 - finErrorProb q = ∑ x, q (x, x)` for normalized `q`. -/
lemma one_sub_finErrorProb_eq_sum_diag [Fintype α] {q : α × α → ℝ}
    (hq1 : ∑ z, q z = 1) :
    1 - finErrorProb q = ∑ x : α, q (x, x) := by
  classical
  rw [finErrorProb_def]
  have hsum : (∑ z : α × α, if z.1 = z.2 then q z else 0) = ∑ x : α, q (x, x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ by simp
  have hsplit : (∑ z : α × α, if z.1 = z.2 then q z else 0) +
      (∑ z : α × α, if z.1 ≠ z.2 then q z else 0) = ∑ z : α × α, q z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases h : z.1 = z.2 <;> simp [h]
  linarith [hq1]

/-- `finErrorProb q ∈ [0, 1]` for a finite joint probability distribution `q`. -/
lemma finErrorProb_mem_Icc [Fintype α] {q : α × α → ℝ}
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) :
    finErrorProb q ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [finErrorProb_def]
    exact Finset.sum_nonneg fun z _ ↦ by split_ifs <;> [exact hq0 z; exact le_rfl]
  · have hdiag : 0 ≤ ∑ x : α, q (x, x) := Finset.sum_nonneg fun x _ ↦ hq0 (x, x)
    linarith [one_sub_finErrorProb_eq_sum_diag hq1]

/-- Error probability of a deterministic estimator `g : β → α` equals
$\sum_{(x, y) : x \ne g(y)} p(x, y)$. -/
theorem finErrorProb_finPushSnd [Fintype α] [Fintype β] [DecidableEq α]
    (p : α × β → ℝ) (g : β → α) :
    finErrorProb (finPushSnd p g) = ∑ z : α × β, if z.1 ≠ g z.2 then p z else 0 := by
  rw [finErrorProb_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [finPushSnd_apply]
  have hsplit_sum : (∑ x' : α, if x ≠ x' then ∑ y : β, if g y = x' then p (x, y) else 0 else 0) =
      ∑ x' : α, ∑ y : β, if x ≠ x' ∧ g y = x' then p (x, y) else 0 := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    split_ifs with h
    · refine Finset.sum_congr rfl fun y _ ↦ by simp [h]
    · symm; exact Finset.sum_eq_zero fun y _ ↦ by simp [h]
  rw [hsplit_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hrewrite : ∀ x' : α,
      (if x ≠ x' ∧ g y = x' then p (x, y) else 0) =
        if x' = g y then (if x ≠ g y then p (x, y) else 0) else 0 := by
    intro x'
    by_cases hgy : x' = g y
    · subst hgy; simp
    · simp [hgy, Ne.symm hgy]
  simp [hrewrite]

/-- **Sharp Fano's Inequality (nats)** for a finite joint probability distribution `q : α × α → ℝ`
of `(X, X̂)` with `2 ≤ Fintype.card α`:
$H(X \mid \hat{X}) \le h(P_e) + P_e \log(|\alpha| - 1)$. -/
theorem finCondEntropy_le_fano [Fintype α] (hcard : 2 ≤ Fintype.card α)
    {q : α × α → ℝ} (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) :
    finCondEntropy q ≤
      realBinaryEntropy (finErrorProb q) +
        finErrorProb q * Real.log ((Fintype.card α : ℝ) - 1) := by
  classical
  set pe : ℝ := finErrorProb q
  set m : ℝ := (Fintype.card α : ℝ) - 1
  have hm_pos : 0 < m := by
    have : (2 : ℝ) ≤ Fintype.card α := Nat.ofNat_le_cast.mpr hcard
    linarith
  -- Step 1: split conditional entropy into diagonal (`x = y`) and off-diagonal (`x ≠ y`) sums
  have hsplit : finCondEntropy q =
      (∑ y : α, q (y, y) * Real.log (finMarginalSnd q y / q (y, y))) +
      (∑ z : α × α, if z.1 ≠ z.2 then
        q z * Real.log (finMarginalSnd q z.2 / q z) else 0) := by
    rw [finCondEntropy_def, Fintype.sum_prod_type_right]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hdiag : (∑ x : α,
        if x = y then q (x, y) * Real.log (finMarginalSnd q y / q (x, y)) else 0) =
        q (y, y) * Real.log (finMarginalSnd q y / q (y, y)) := by
      simp
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxy : x = y <;> simp [hxy]
  have hlog_swap : ∀ a b : ℝ, Real.log (b / a) = -Real.log (a / b) := fun a b ↦ by
    rw [← inv_div, Real.log_inv]
  -- Step 2: bound the diagonal sum by `-(1 - pe) * log (1 - pe)` via `finLogSum_le`
  have hdiag_le : (∑ y : α, q (y, y) * Real.log (finMarginalSnd q y / q (y, y))) ≤
      Real.negMulLog (1 - pe) := by
    have ha0 : ∀ y : α, 0 ≤ q (y, y) := fun y ↦ hq0 (y, y)
    have hb0 : ∀ y : α, 0 ≤ finMarginalSnd q y := finMarginalSnd_nonneg hq0
    have hsupp : ∀ y : α, finMarginalSnd q y = 0 → q (y, y) = 0 := fun y hy0 ↦ by
      rw [finMarginalSnd_apply] at hy0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hq0 (x, y)).1 hy0 y (Finset.mem_univ y)
    have hls := finLogSum_le ha0 hb0 hsupp
    have hsum_a : ∑ y : α, q (y, y) = 1 - pe := (one_sub_finErrorProb_eq_sum_diag hq1).symm
    have hsum_b : ∑ y : α, finMarginalSnd q y = 1 := sum_finMarginalSnd hq1
    rw [hsum_a, hsum_b, div_one] at hls
    have hneg : (∑ y : α, q (y, y) * Real.log (finMarginalSnd q y / q (y, y))) =
        -(∑ y : α, q (y, y) * Real.log (q (y, y) / finMarginalSnd q y)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hlog_swap]; ring
    rw [hneg, Real.negMulLog_def]
    dsimp only
    linarith
  -- Step 3: bound the off-diagonal sum by `-pe * log (pe / (|α| - 1))` via `finLogSum_le`
  have hoff_le : (∑ z : α × α, if z.1 ≠ z.2 then
        q z * Real.log (finMarginalSnd q z.2 / q z) else 0) ≤
      Real.negMulLog pe + pe * Real.log m := by
    let a : α × α → ℝ := fun z ↦ if z.1 ≠ z.2 then q z else 0
    let b : α × α → ℝ := fun z ↦ if z.1 ≠ z.2 then finMarginalSnd q z.2 else 0
    have ha0 : ∀ z, 0 ≤ a z := fun z ↦ by dsimp only [a]; split_ifs <;> [exact hq0 z; exact le_rfl]
    have hb0 : ∀ z, 0 ≤ b z := fun z ↦ by
      dsimp only [b]; split_ifs <;> [exact finMarginalSnd_nonneg hq0 z.2; exact le_rfl]
    have hsupp : ∀ z, b z = 0 → a z = 0 := fun ⟨x, y⟩ h0 ↦ by
      dsimp only [a, b] at h0 ⊢
      split_ifs with hxy
      · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, finMarginalSnd_apply] at h0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ hq0 (x', y)).1 h0 x (Finset.mem_univ x)
      · rfl
    have hls := finLogSum_le ha0 hb0 hsupp
    have hsum_a : ∑ z : α × α, a z = pe := (finErrorProb_def q).symm
    have hsum_b : ∑ z : α × α, b z = m := by
      rw [Fintype.sum_prod_type_right]
      have hinner : ∀ y : α, (∑ x : α, b (x, y)) = m * finMarginalSnd q y := fun y ↦ by
        dsimp only [b]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_f : (Finset.univ.filter fun x : α ↦ x ≠ y).card = Fintype.card α - 1 := by
          have hcompl : (Finset.univ.filter fun x : α ↦ x ≠ y) = Finset.univ.erase y := by
            ext x; simp
          rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        rw [hcard_f, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
      simp_rw [hinner, ← Finset.mul_sum, sum_finMarginalSnd hq1, mul_one]
    rw [hsum_a, hsum_b] at hls
    have hneg : (∑ z : α × α, if z.1 ≠ z.2 then
          q z * Real.log (finMarginalSnd q z.2 / q z) else 0) =
        -(∑ z : α × α, a z * Real.log (a z / b z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [a, b]
      split_ifs with hne
      · rw [hlog_swap]; ring
      · simp
    have hrhs_eq : -(pe * Real.log (pe / m)) = Real.negMulLog pe + pe * Real.log m := by
      by_cases hpe0 : pe = 0
      · simp [hpe0]
      · rw [Real.log_div hpe0 hm_pos.ne', Real.negMulLog_def]
        dsimp only
        ring
    rw [hneg]
    linarith
  -- Step 4: combine the diagonal and off-diagonal bounds into `realBinaryEntropy pe + pe * log m`
  rw [hsplit, realBinaryEntropy_def]
  linarith

/-- **Sharp Fano's Inequality (base-2 bits)** for `(X, X̂)` with `2 ≤ Fintype.card α`:
$H_2(X \mid \hat{X}) \le h_2(P_e) + P_e \log_2(|\alpha| - 1)$. -/
theorem finCondEntropyBits_le_fano [Fintype α] (hcard : 2 ≤ Fintype.card α)
    {q : α × α → ℝ} (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) :
    finCondEntropyBits q ≤
      realBinaryEntropyBits (finErrorProb q) +
        finErrorProb q * Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right (finCondEntropy_le_fano hcard hq0 hq1) hlog2.le
  rw [add_div, mul_div_assoc, Real.log_div_log] at hdiv
  simpa [finCondEntropyBits_def, realBinaryEntropyBits_def] using hdiv

/-- **Weakened Fano's Inequality (nats)** for `(X, X̂)` on any finite type `α`:
$H(X \mid \hat{X}) \le \log 2 + P_e \log |\alpha|$. -/
theorem finCondEntropy_le_log_two_add_mul_log_card [Fintype α] {q : α × α → ℝ}
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) :
    finCondEntropy q ≤ Real.log 2 + finErrorProb q * Real.log (Fintype.card α : ℝ) := by
  by_cases hcard : 2 ≤ Fintype.card α
  · have hfano := finCondEntropy_le_fano hcard hq0 hq1
    have hbin : realBinaryEntropy (finErrorProb q) ≤ Real.log 2 := realBinaryEntropy_le_log_two _
    have hm_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card α := Nat.ofNat_le_cast.mpr hcard
      linarith
    have hlog_le : Real.log ((Fintype.card α : ℝ) - 1) ≤ Real.log (Fintype.card α : ℝ) :=
      Real.log_le_log hm_pos (by linarith)
    have hpe_nn : 0 ≤ finErrorProb q := (finErrorProb_mem_Icc hq0 hq1).1
    have hmul : finErrorProb q * Real.log ((Fintype.card α : ℝ) - 1) ≤
        finErrorProb q * Real.log (Fintype.card α : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le hpe_nn
    linarith
  · have hcond_le : finCondEntropy q ≤ Real.log (Fintype.card α : ℝ) :=
      le_trans (finCondEntropy_le_finShannonEntropy hq0 hq1)
        (finShannonEntropy_le_log_card (finMarginalFst_nonneg hq0) (sum_finMarginalFst hq1))
    have hcard_pos : 0 < Fintype.card α := by
      by_contra h0
      have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp (by omega)
      have hsum0 : ∑ z : α × α, q z = 0 := by simp
      linarith [hq1]
    have hcard1 : Fintype.card α = 1 := by omega
    rw [hcard1, Nat.cast_one, Real.log_one] at hcond_le ⊢
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- **Weakened Fano's Inequality (base-2 bits)** for `(X, X̂)`:
$H_2(X \mid \hat{X}) \le 1 + P_e \log_2 |\alpha|$. -/
theorem finCondEntropyBits_le_one_add_mul_logb_card [Fintype α] {q : α × α → ℝ}
    (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1) :
    finCondEntropyBits q ≤ 1 + finErrorProb q * Real.logb 2 (Fintype.card α : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv :=
    div_le_div_of_nonneg_right (finCondEntropy_le_log_two_add_mul_log_card hq0 hq1) hlog2.le
  rw [add_div, div_self hlog2.ne', mul_div_assoc, Real.log_div_log] at hdiv
  simpa [finCondEntropyBits_def] using hdiv

/-- **Markov-Chain Sharp Fano's Inequality (nats)**:
for a finite probability distribution $p$ forming $X \to Y \to \hat{X}$ with `2 ≤ Fintype.card α`,
$H(X \mid Y) \le h(P_e) + P_e \log(|\alpha| - 1)$ where $P_e = \mathbb{P}(X \ne \hat{X})$. -/
theorem finCondEntropy_xy_le_fano [Fintype α] [Fintype β] (hcard : 2 ≤ Fintype.card α)
    {p : α × β × α → ℝ} (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (hmc : IsFinMarkovChain p) :
    finCondEntropy (finMarginalXY p) ≤
      realBinaryEntropy (finErrorProb (finMarginalXZ p)) +
        finErrorProb (finMarginalXZ p) * Real.log ((Fintype.card α : ℝ) - 1) :=
  le_trans (finCondEntropy_xy_le_xz hp0 hmc)
    (finCondEntropy_le_fano hcard (finMarginalXZ_nonneg hp0) (sum_finMarginalXZ hp1))

/-- **Markov-Chain Sharp Fano's Inequality (base-2 bits)**. -/
theorem finCondEntropyBits_xy_le_fano [Fintype α] [Fintype β] (hcard : 2 ≤ Fintype.card α)
    {p : α × β × α → ℝ} (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (hmc : IsFinMarkovChain p) :
    finCondEntropyBits (finMarginalXY p) ≤
      realBinaryEntropyBits (finErrorProb (finMarginalXZ p)) +
        finErrorProb (finMarginalXZ p) * Real.logb 2 ((Fintype.card α : ℝ) - 1) :=
  le_trans (finCondEntropyBits_xy_le_xz hp0 hmc)
    (finCondEntropyBits_le_fano hcard (finMarginalXZ_nonneg hp0) (sum_finMarginalXZ hp1))

/-- **Markov-Chain Weakened Fano's Inequality (nats)**:
$H(X \mid Y) \le \log 2 + P_e \log |\alpha|$. -/
theorem finCondEntropy_xy_le_log_two_add_mul_log_card [Fintype α] [Fintype β]
    {p : α × β × α → ℝ} (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (hmc : IsFinMarkovChain p) :
    finCondEntropy (finMarginalXY p) ≤
      Real.log 2 + finErrorProb (finMarginalXZ p) * Real.log (Fintype.card α : ℝ) :=
  le_trans (finCondEntropy_xy_le_xz hp0 hmc)
    (finCondEntropy_le_log_two_add_mul_log_card (finMarginalXZ_nonneg hp0) (sum_finMarginalXZ hp1))

/-- **Markov-Chain Weakened Fano's Inequality (base-2 bits)**:
$H_2(X \mid Y) \le 1 + P_e \log_2 |\alpha|$. -/
theorem finCondEntropyBits_xy_le_one_add_mul_logb_card [Fintype α] [Fintype β]
    {p : α × β × α → ℝ} (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (hmc : IsFinMarkovChain p) :
    finCondEntropyBits (finMarginalXY p) ≤
      1 + finErrorProb (finMarginalXZ p) * Real.logb 2 (Fintype.card α : ℝ) :=
  le_trans (finCondEntropyBits_xy_le_xz hp0 hmc)
    (finCondEntropyBits_le_one_add_mul_logb_card (finMarginalXZ_nonneg hp0)
      (sum_finMarginalXZ hp1))

/-- **Randomized-Estimator Sharp Fano's Inequality (nats)** for a Markov kernel estimator
`K : β → α → ℝ`. -/
theorem finCondEntropy_le_fano_kernel [Fintype α] [Fintype β] (hcard : 2 ≤ Fintype.card α)
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    {K : β → α → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finCondEntropy p ≤
      realBinaryEntropy (finErrorProb (finKernelPushSnd p K)) +
        finErrorProb (finKernelPushSnd p K) * Real.log ((Fintype.card α : ℝ) - 1) :=
  le_trans (finCondEntropy_le_finKernelPushSnd hp0 hK0 hK1)
    (finCondEntropy_le_fano hcard (finKernelPushSnd_nonneg hp0 hK0)
      (sum_finKernelPushSnd hp1 hK1))

/-- **Randomized-Estimator Sharp Fano's Inequality (base-2 bits)**. -/
theorem finCondEntropyBits_le_fano_kernel [Fintype α] [Fintype β] (hcard : 2 ≤ Fintype.card α)
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    {K : β → α → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finCondEntropyBits p ≤
      realBinaryEntropyBits (finErrorProb (finKernelPushSnd p K)) +
        finErrorProb (finKernelPushSnd p K) * Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right (finCondEntropy_le_fano_kernel hcard hp0 hp1 hK0 hK1)
    hlog2.le
  rw [add_div, mul_div_assoc, Real.log_div_log] at hdiv
  simpa [finCondEntropyBits_def, realBinaryEntropyBits_def] using hdiv

/-- **Randomized-Estimator Weakened Fano's Inequality (nats)**:
$H(X \mid Y) \le \log 2 + P_e \log |\alpha|$. -/
theorem finCondEntropy_le_log_two_add_mul_log_card_kernel [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    {K : β → α → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finCondEntropy p ≤
      Real.log 2 + finErrorProb (finKernelPushSnd p K) * Real.log (Fintype.card α : ℝ) :=
  le_trans (finCondEntropy_le_finKernelPushSnd hp0 hK0 hK1)
    (finCondEntropy_le_log_two_add_mul_log_card (finKernelPushSnd_nonneg hp0 hK0)
      (sum_finKernelPushSnd hp1 hK1))

/-- **Randomized-Estimator Weakened Fano's Inequality (base-2 bits)**:
$H_2(X \mid Y) \le 1 + P_e \log_2 |\alpha|$. -/
theorem finCondEntropyBits_le_one_add_mul_logb_card_kernel [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    {K : β → α → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finCondEntropyBits p ≤
      1 + finErrorProb (finKernelPushSnd p K) * Real.logb 2 (Fintype.card α : ℝ) :=
  le_trans (finCondEntropyBits_le_finKernelPushSnd hp0 hK0 hK1)
    (finCondEntropyBits_le_one_add_mul_logb_card (finKernelPushSnd_nonneg hp0 hK0)
      (sum_finKernelPushSnd hp1 hK1))

/-- **Deterministic-Estimator Sharp Fano's Inequality (nats)** for `g : β → α` with
$P_e = \sum_{x \ne g(y)} p(x, y)$. -/
theorem finCondEntropy_le_fano_det [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (g : β → α) :
    finCondEntropy p ≤
      realBinaryEntropy (∑ z : α × β, if z.1 ≠ g z.2 then p z else 0) +
        (∑ z : α × β, if z.1 ≠ g z.2 then p z else 0) * Real.log ((Fintype.card α : ℝ) - 1) := by
  rw [← finErrorProb_finPushSnd p g]
  exact le_trans (finCondEntropy_le_finPushSnd hp0 g)
    (finCondEntropy_le_fano hcard (finPushSnd_nonneg hp0 g) (sum_finPushSnd hp1 g))

/-- **Deterministic-Estimator Sharp Fano's Inequality (base-2 bits)**. -/
theorem finCondEntropyBits_le_fano_det [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (g : β → α) :
    finCondEntropyBits p ≤
      realBinaryEntropyBits (∑ z : α × β, if z.1 ≠ g z.2 then p z else 0) +
        (∑ z : α × β, if z.1 ≠ g z.2 then p z else 0) *
          Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
  rw [← finErrorProb_finPushSnd p g]
  exact le_trans (finCondEntropyBits_le_finPushSnd hp0 g)
    (finCondEntropyBits_le_fano hcard (finPushSnd_nonneg hp0 g) (sum_finPushSnd hp1 g))

/-- **Deterministic-Estimator Weakened Fano's Inequality (nats)**:
$H(X \mid Y) \le \log 2 + P_e \log |\alpha|$. -/
theorem finCondEntropy_le_log_two_add_mul_log_card_det [Fintype α] [Fintype β] [DecidableEq α]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (g : β → α) :
    finCondEntropy p ≤
      Real.log 2 +
        (∑ z : α × β, if z.1 ≠ g z.2 then p z else 0) * Real.log (Fintype.card α : ℝ) := by
  rw [← finErrorProb_finPushSnd p g]
  exact le_trans (finCondEntropy_le_finPushSnd hp0 g)
    (finCondEntropy_le_log_two_add_mul_log_card (finPushSnd_nonneg hp0 g) (sum_finPushSnd hp1 g))

/-- **Deterministic-Estimator Weakened Fano's Inequality (base-2 bits)**:
$H_2(X \mid Y) \le 1 + P_e \log_2 |\alpha|$. -/
theorem finCondEntropyBits_le_one_add_mul_logb_card_det [Fintype α] [Fintype β] [DecidableEq α]
    {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (g : β → α) :
    finCondEntropyBits p ≤
      1 + (∑ z : α × β, if z.1 ≠ g z.2 then p z else 0) * Real.logb 2 (Fintype.card α : ℝ) := by
  rw [← finErrorProb_finPushSnd p g]
  exact le_trans (finCondEntropyBits_le_finPushSnd hp0 g)
    (finCondEntropyBits_le_one_add_mul_logb_card (finPushSnd_nonneg hp0 g) (sum_finPushSnd hp1 g))

/-- Mutual-information form of sharp Markov-chain Fano's inequality (nats):
$H(X) - I(X; Y) \le h(P_e) + P_e \log(|\alpha| - 1)$. -/
theorem finShannonEntropy_sub_finMutualInfo_xy_le_fano [Fintype α] [Fintype β]
    (hcard : 2 ≤ Fintype.card α) {p : α × β × α → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (hmc : IsFinMarkovChain p) :
    finShannonEntropy (finMarginalFst (finMarginalXY p)) - finMutualInfo (finMarginalXY p) ≤
      realBinaryEntropy (finErrorProb (finMarginalXZ p)) +
        finErrorProb (finMarginalXZ p) * Real.log ((Fintype.card α : ℝ) - 1) := by
  rw [finMutualInfo_eq_sub_finCondEntropy (finMarginalXY_nonneg hp0), sub_sub_cancel]
  exact finCondEntropy_xy_le_fano hcard hp0 hp1 hmc

/-- Mutual-information form of weakened Markov-chain Fano's inequality (nats):
$H(X) - I(X; Y) \le \log 2 + P_e \log |\alpha|$. -/
theorem finShannonEntropy_sub_finMutualInfo_xy_le_log_two_add_mul_log_card
    [Fintype α] [Fintype β] {p : α × β × α → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (hmc : IsFinMarkovChain p) :
    finShannonEntropy (finMarginalFst (finMarginalXY p)) - finMutualInfo (finMarginalXY p) ≤
      Real.log 2 + finErrorProb (finMarginalXZ p) * Real.log (Fintype.card α : ℝ) := by
  rw [finMutualInfo_eq_sub_finCondEntropy (finMarginalXY_nonneg hp0), sub_sub_cancel]
  exact finCondEntropy_xy_le_log_two_add_mul_log_card hp0 hp1 hmc

/-- Mutual-information form of sharp randomized-estimator Fano's inequality (nats):
$H(X) - I(X; Y) \le h(P_e) + P_e \log(|\alpha| - 1)$. -/
theorem finShannonEntropy_sub_finMutualInfo_le_fano_kernel [Fintype α] [Fintype β]
    (hcard : 2 ≤ Fintype.card α) {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    {K : β → α → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finShannonEntropy (finMarginalFst p) - finMutualInfo p ≤
      realBinaryEntropy (finErrorProb (finKernelPushSnd p K)) +
        finErrorProb (finKernelPushSnd p K) * Real.log ((Fintype.card α : ℝ) - 1) := by
  rw [finMutualInfo_eq_sub_finCondEntropy hp0, sub_sub_cancel]
  exact finCondEntropy_le_fano_kernel hcard hp0 hp1 hK0 hK1

/-- Mutual-information form of weakened randomized-estimator Fano's inequality (nats):
$H(X) - I(X; Y) \le \log 2 + P_e \log |\alpha|$. -/
theorem finShannonEntropy_sub_finMutualInfo_le_log_two_add_mul_log_card_kernel
    [Fintype α] [Fintype β] {p : α × β → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    {K : β → α → ℝ} (hK0 : ∀ y z, 0 ≤ K y z) (hK1 : ∀ y, ∑ z, K y z = 1) :
    finShannonEntropy (finMarginalFst p) - finMutualInfo p ≤
      Real.log 2 + finErrorProb (finKernelPushSnd p K) * Real.log (Fintype.card α : ℝ) := by
  rw [finMutualInfo_eq_sub_finCondEntropy hp0, sub_sub_cancel]
  exact finCondEntropy_le_log_two_add_mul_log_card_kernel hp0 hp1 hK0 hK1

/-- Mutual-information form of sharp deterministic Fano's inequality (nats):
$H(X) - I(X; Y) \le h(P_e) + P_e \log(|\alpha| - 1)$. -/
theorem finShannonEntropy_sub_finMutualInfo_le_fano_det [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (g : β → α) :
    finShannonEntropy (finMarginalFst p) - finMutualInfo p ≤
      realBinaryEntropy (∑ z : α × β, if z.1 ≠ g z.2 then p z else 0) +
        (∑ z : α × β, if z.1 ≠ g z.2 then p z else 0) * Real.log ((Fintype.card α : ℝ) - 1) := by
  rw [finMutualInfo_eq_sub_finCondEntropy hp0, sub_sub_cancel]
  exact finCondEntropy_le_fano_det hcard hp0 hp1 g

/-- Mutual-information form of weakened deterministic Fano's inequality (nats):
$H(X) - I(X; Y) \le \log 2 + P_e \log |\alpha|$. -/
theorem finShannonEntropy_sub_finMutualInfo_le_log_two_add_mul_log_card_det
    [Fintype α] [Fintype β] [DecidableEq α] {p : α × β → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (g : β → α) :
    finShannonEntropy (finMarginalFst p) - finMutualInfo p ≤
      Real.log 2 +
        (∑ z : α × β, if z.1 ≠ g z.2 then p z else 0) * Real.log (Fintype.card α : ℝ) := by
  rw [finMutualInfo_eq_sub_finCondEntropy hp0, sub_sub_cancel]
  exact finCondEntropy_le_log_two_add_mul_log_card_det hp0 hp1 g

end Fano

section StrictnessAndSharpness

/-- Strict Data Processing Inequality separation on `Bool × Bool × Bool`:
a finite Markov chain $X \to Y \to Z$ where $Y = X$ and $Z$ is constant satisfies
$0 = I(X; Z) < I(X; Y) = \log 2$. -/
theorem exists_bool_strict_finDataProcessing :
    ∃ p : Bool × Bool × Bool → ℝ,
      (∀ w, 0 ≤ p w) ∧
      (∑ w, p w = 1) ∧
      IsFinMarkovChain p ∧
      finMutualInfo (finMarginalXZ p) = 0 ∧
      finMutualInfo (finMarginalXY p) = Real.log 2 ∧
      finMutualInfo (finMarginalXZ p) < finMutualInfo (finMarginalXY p) := by
  let p : Bool × Bool × Bool → ℝ := fun w ↦ if w.1 = w.2.1 ∧ w.2.2 = false then 1 / 2 else 0
  have hp0 : ∀ w, 0 ≤ p w := fun w ↦ by dsimp only [p]; split_ifs <;> norm_num
  have hp1 : ∑ w, p w = 1 := by
    simp [p, Fintype.sum_prod_type]
  have hmc : IsFinMarkovChain p := by
    intro x y z
    cases x <;> cases y <;> cases z <;>
      simp [p, finMarginalMid_apply, finMarginalXY_apply, finMarginalYZ_apply]
  have hxz_eq : finMarginalXZ p = fun z ↦ if z.2 = false then 1 / 2 else 0 := by
    funext ⟨x, z⟩
    cases x <;> cases z <;> simp [p, finMarginalXZ_apply]
  have hIxz : finMutualInfo (finMarginalXZ p) = 0 := by
    rw [finMutualInfo_eq_zero_iff (finMarginalXZ_nonneg hp0) (sum_finMarginalXZ hp1)]
    intro x z
    rw [hxz_eq]
    cases x <;> cases z <;> simp [finMarginalFst_apply, finMarginalSnd_apply]
  have hxy_eq : finMarginalXY p = fun z ↦ if z.1 = z.2 then 1 / 2 else 0 := by
    funext ⟨x, y⟩
    cases x <;> cases y <;> simp [p, finMarginalXY_apply]
  have hIxy : finMutualInfo (finMarginalXY p) = Real.log 2 := by
    rw [hxy_eq, finMutualInfo_eq_sub_finCondEntropy (fun z ↦ by split_ifs <;> norm_num)]
    have hfst : finMarginalFst (fun z : Bool × Bool ↦ if z.1 = z.2 then (1 / 2 : ℝ) else 0) =
        fun _ ↦ 1 / 2 := by
      funext x; cases x <;> simp [finMarginalFst_apply]
    have hH : finShannonEntropy (fun _ : Bool ↦ (1 / 2 : ℝ)) = Real.log 2 := by
      simpa [one_div] using finShannonEntropy_uniform (α := Bool)
    have hcond : finCondEntropy
        (fun z : Bool × Bool ↦ if z.1 = z.2 then (1 / 2 : ℝ) else 0) = 0 := by
      rw [finCondEntropy_def]
      simp [finMarginalSnd_apply]
    rw [hfst, hH, hcond, sub_zero]
  refine ⟨p, hp0, hp1, hmc, hIxz, hIxy, ?_⟩
  rw [hIxz, hIxy]
  exact Real.log_pos (by norm_num)

-- Sharpness check for Fano's inequality on `Fin 3 × Fin 3`: the symmetric ternary channel
-- with error probability `P_e = 1 / 2` attains exact equality
-- `H(X | X̂) = h(1/2) + (1/2) log 2 = (3/2) log 2`.
example :
    ∃ q : Fin 3 × Fin 3 → ℝ,
      (∀ z, 0 ≤ q z) ∧
      (∑ z, q z = 1) ∧
      finErrorProb q = 1 / 2 ∧
      finCondEntropy q =
        realBinaryEntropy (finErrorProb q) +
          finErrorProb q * Real.log ((Fintype.card (Fin 3) : ℝ) - 1) := by
  let q : Fin 3 × Fin 3 → ℝ := fun z ↦ if z.1 = z.2 then 1 / 6 else 1 / 12
  have hq0 : ∀ z, 0 ≤ q z := fun z ↦ by dsimp only [q]; split_ifs <;> norm_num
  have hq1 : ∑ z, q z = 1 := by
    simp only [q, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue]
    norm_num
  have hpe : finErrorProb q = 1 / 2 := by
    rw [finErrorProb_def, Fintype.sum_prod_type]
    simp only [q, Fin.sum_univ_three, Fin.isValue]
    norm_num
  have hsnd : ∀ y : Fin 3, finMarginalSnd q y = 1 / 3 := fun y ↦ by
    fin_cases y <;>
      · simp only [q, finMarginalSnd_apply, Fin.sum_univ_three, Fin.isValue]
        norm_num
  have hcond : finCondEntropy q = (3 / 2 : ℝ) * Real.log 2 := by
    rw [finCondEntropy_def]
    have hinner : ∀ y : Fin 3,
        ∑ x : Fin 3, q (x, y) * Real.log (finMarginalSnd q y / q (x, y)) =
          (1 / 2 : ℝ) * Real.log 2 := fun y ↦ by
      rw [hsnd y]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      fin_cases y <;>
        · simp only [q, Fin.sum_univ_three, Fin.isValue]
          norm_num [hlog4]
          ring
    simp_rw [hinner, Fin.sum_univ_three]
    ring
  refine ⟨q, hq0, hq1, hpe, ?_⟩
  rw [hcond, hpe, realBinaryEntropy_half, Fintype.card_fin]
  norm_num
  ring

end StrictnessAndSharpness

end PaperLib.InformationTheory

end
