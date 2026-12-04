/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Proximal Alternating Minimization and Sufficient-Decrease Sequences

Abstract sufficient-decrease sequences, square-summable step bounds, shifted subsequence cluster
points, and multi-block telescoping sweep inequalities for proximal alternating minimization (PAM)
and block coordinate descent methods in normed spaces:

1. **PAM sufficient-decrease sequences (`Optimization.IsPamDescentSeq`)**: the one-step proximal
   descent condition `F (w (k + 1)) + (lam / 2) * ‖w (k + 1) - w k‖ ^ 2 ≤ F (w k)` in any
   normed additive commutative group, together with antitonicity of `k ↦ F (w k)` for `0 ≤ lam`,
   telescoping partial-sum bounds, square-summability `Summable (fun k ↦ ‖w (k + 1) - w k‖ ^ 2)`,
   and vanishing step norms `‖w (k + 1) - w k‖ → 0` and steps `w (k + 1) - w k → 0` when
   `0 < lam` and `F ∘ w` is bounded below.
2. **Cluster points and shifted subsequences**: convergence of `i ↦ w (φ i + m)` for every fixed
   shift `m : ℕ` whenever `w (φ i) → w_star` and `w (k + 1) - w k → 0`
   (`Optimization.tendsto_add_const_of_subseq_of_tendsto_sub_zero`), compactness extraction of
   convergent subsequences from bounded sequences in proper normed spaces
   (`Optimization.exists_subseq_tendsto_of_norm_le`), and joint cluster-point existence with
   shifted convergence (`Optimization.IsPamDescentSeq.exists_clusterPoint_with_shifted_tendsto`).
3. **Multi-block telescoping sweep inequalities**: one-sweep sufficient decrease across two
   sequential block updates (`Optimization.pam_two_block_step`) and three sequential block
   updates (`Optimization.pam_three_block_step`), together with their embeddings as
   `IsPamDescentSeq` trajectories in `WithLp 2` product spaces
   (`Optimization.isPamDescentSeq_withLp_prod_of_two_block` and
   `Optimization.isPamDescentSeq_withLp_prod_of_three_block`).
4. **Non-vacuity and sharpness witnesses**: an explicit geometrically convergent witness on `ℝ`
   with `F x = x ^ 2`, `lam = 2`, and `w k = (1 / 2) ^ k`, and sharpness counterexamples showing
   that vanishing step differences fail both when `lam = 0` (`F x = 0`, `w k = (-1) ^ k`) and
   when `F ∘ w` is unbounded below (`F x = x`, `lam = 2`, `w k = -k`).

## Main declarations

- **PAM sufficient-decrease sequences**:
  `Optimization.IsPamDescentSeq`, `Optimization.isPamDescentSeq_def`,
  `Optimization.isPamDescentSeq_iff`, `Optimization.IsPamDescentSeq.step`,
  `Optimization.IsPamDescentSeq.succ_le`, `Optimization.IsPamDescentSeq.antitone`,
  `Optimization.IsPamDescentSeq.apply_le_zero`,
  `Optimization.IsPamDescentSeq.sum_norm_sub_sq_add_le`,
  `Optimization.IsPamDescentSeq.sum_norm_sub_sq_le`,
  `Optimization.IsPamDescentSeq.sum_norm_sub_sq_le_of_nonneg`,
  `Optimization.IsPamDescentSeq.summable_norm_sub_sq`,
  `Optimization.IsPamDescentSeq.tendsto_norm_sub_sq_zero`,
  `Optimization.IsPamDescentSeq.tendsto_norm_sub_zero`,
  `Optimization.IsPamDescentSeq.tendsto_sub_zero`.
- **Cluster points and shifted subsequences**:
  `Optimization.tendsto_add_const_of_subseq_of_tendsto_sub_zero`,
  `Optimization.exists_subseq_tendsto_of_norm_le`,
  `Optimization.IsPamDescentSeq.exists_clusterPoint_with_shifted_tendsto`.
- **Multi-block sweep inequalities**:
  `Optimization.pam_two_block_step`, `Optimization.pam_three_block_step`,
  `Optimization.isPamDescentSeq_withLp_prod_of_two_block`,
  `Optimization.isPamDescentSeq_withLp_prod_of_three_block`.
- **Non-vacuity and sharpness witnesses**:
  `Optimization.isPamDescentSeq_halfPow_sq`, `Optimization.tendsto_halfPow_zero`,
  `Optimization.exists_not_tendsto_sub_zero_of_lam_zero`,
  `Optimization.exists_not_tendsto_sub_zero_of_unboundedBelow`.
-/

public section

open Filter Topology

namespace Optimization

/-! ### Proximal alternating minimization sufficient-decrease sequences -/

/-- A sequence `w : ℕ → E` in a normed additive commutative group satisfies the *proximal
alternating minimization (PAM) sufficient-decrease condition* for objective `F : E → ℝ` and
proximal parameter `lam : ℝ` if `F (w (k + 1)) + (lam / 2) * ‖w (k + 1) - w k‖ ^ 2 ≤ F (w k)`
for every `k : ℕ`. -/
@[expose] def IsPamDescentSeq {E : Type*} [NormedAddCommGroup E]
    (F : E → ℝ) (lam : ℝ) (w : ℕ → E) : Prop :=
  ∀ k : ℕ, F (w (k + 1)) + (lam / 2) * ‖w (k + 1) - w k‖ ^ 2 ≤ F (w k)

/-- Unapplied definitional unfolding of `IsPamDescentSeq`. -/
theorem isPamDescentSeq_def {E : Type*} [NormedAddCommGroup E] :
    @IsPamDescentSeq E _ = fun F lam w ↦
      ∀ k : ℕ, F (w (k + 1)) + (lam / 2) * ‖w (k + 1) - w k‖ ^ 2 ≤ F (w k) :=
  rfl

/-- Characterization of `IsPamDescentSeq` as a universal one-step sufficient-decrease bound. -/
theorem isPamDescentSeq_iff {E : Type*} [NormedAddCommGroup E]
    (F : E → ℝ) (lam : ℝ) (w : ℕ → E) :
    IsPamDescentSeq F lam w ↔
      ∀ k : ℕ, F (w (k + 1)) + (lam / 2) * ‖w (k + 1) - w k‖ ^ 2 ≤ F (w k) :=
  Iff.rfl

/-- Single-step sufficient decrease at index `k` extracted from `IsPamDescentSeq`. -/
theorem IsPamDescentSeq.step {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam : ℝ} {w : ℕ → E} (h : IsPamDescentSeq F lam w) (k : ℕ) :
    F (w (k + 1)) + (lam / 2) * ‖w (k + 1) - w k‖ ^ 2 ≤ F (w k) :=
  h k

/-- When `0 ≤ lam`, objective values along a PAM descent sequence do not increase at any step. -/
theorem IsPamDescentSeq.succ_le {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam : ℝ} {w : ℕ → E} (h : IsPamDescentSeq F lam w) (hlam : 0 ≤ lam) (k : ℕ) :
    F (w (k + 1)) ≤ F (w k) := by
  have hnonneg : 0 ≤ (lam / 2) * ‖w (k + 1) - w k‖ ^ 2 := by positivity
  linarith [h.step k]

/-- When `0 ≤ lam`, the objective sequence `k ↦ F (w k)` along a PAM descent sequence is
antitone. -/
theorem IsPamDescentSeq.antitone {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam : ℝ} {w : ℕ → E} (h : IsPamDescentSeq F lam w) (hlam : 0 ≤ lam) :
    Antitone (fun k ↦ F (w k)) :=
  antitone_nat_of_succ_le (fun k ↦ h.succ_le hlam k)

/-- When `0 ≤ lam`, every iterate of a PAM descent sequence satisfies `F (w k) ≤ F (w 0)`. -/
theorem IsPamDescentSeq.apply_le_zero {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam : ℝ} {w : ℕ → E} (h : IsPamDescentSeq F lam w) (hlam : 0 ≤ lam) (k : ℕ) :
    F (w k) ≤ F (w 0) :=
  h.antitone hlam (Nat.zero_le k)

/-- Telescoping partial-sum inequality along a PAM descent sequence: for every `k : ℕ`,
`(∑ i ∈ Finset.range k, (lam / 2) * ‖w (i + 1) - w i‖ ^ 2) + F (w k) ≤ F (w 0)`. -/
theorem IsPamDescentSeq.sum_norm_sub_sq_add_le {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam : ℝ} {w : ℕ → E} (h : IsPamDescentSeq F lam w) (k : ℕ) :
    (∑ i ∈ Finset.range k, (lam / 2) * ‖w (i + 1) - w i‖ ^ 2) + F (w k) ≤ F (w 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [h.step k]

/-- Partial-sum upper bound on squared step norms when `0 < lam` and `F (w k)` is bounded below
by `c`: `∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 ≤ (2 / lam) * (F (w 0) - c)`. -/
theorem IsPamDescentSeq.sum_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam c : ℝ} {w : ℕ → E}
    (h : IsPamDescentSeq F lam w) (hlam : 0 < lam) (hc : ∀ k : ℕ, c ≤ F (w k)) (k : ℕ) :
    ∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 ≤ (2 / lam) * (F (w 0) - c) := by
  have htel := h.sum_norm_sub_sq_add_le k
  rw [← Finset.mul_sum] at htel
  have hmul : (lam / 2) * ∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 ≤ F (w 0) - c := by
    linarith [hc k]
  have hscaled := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / lam)
  have hcancel :
      (2 / lam) * ((lam / 2) * ∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2) =
        ∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 := by
    field_simp [hlam.ne']
  linarith

/-- Specialization of `IsPamDescentSeq.sum_norm_sub_sq_le` when `F (w k) ≥ 0` for all `k`. -/
theorem IsPamDescentSeq.sum_norm_sub_sq_le_of_nonneg {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam : ℝ} {w : ℕ → E}
    (h : IsPamDescentSeq F lam w) (hlam : 0 < lam) (hnonneg : ∀ k : ℕ, 0 ≤ F (w k)) (k : ℕ) :
    ∑ i ∈ Finset.range k, ‖w (i + 1) - w i‖ ^ 2 ≤ (2 / lam) * F (w 0) := by
  simpa using h.sum_norm_sub_sq_le hlam hnonneg k

/-- Square-summability of consecutive step norms along a PAM descent sequence when `0 < lam` and
`F (w k)` is bounded below. -/
theorem IsPamDescentSeq.summable_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam c : ℝ} {w : ℕ → E}
    (h : IsPamDescentSeq F lam w) (hlam : 0 < lam) (hc : ∀ k : ℕ, c ≤ F (w k)) :
    Summable (fun i : ℕ ↦ ‖w (i + 1) - w i‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (h.sum_norm_sub_sq_le hlam hc)

/-- Squared consecutive step norms converge to `0` along a PAM descent sequence when `0 < lam`
and `F (w k)` is bounded below. -/
theorem IsPamDescentSeq.tendsto_norm_sub_sq_zero {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam c : ℝ} {w : ℕ → E}
    (h : IsPamDescentSeq F lam w) (hlam : 0 < lam) (hc : ∀ k : ℕ, c ≤ F (w k)) :
    Tendsto (fun k : ℕ ↦ ‖w (k + 1) - w k‖ ^ 2) atTop (nhds 0) :=
  (h.summable_norm_sub_sq hlam hc).tendsto_atTop_zero

/-- Consecutive step norms converge to `0` along a PAM descent sequence when `0 < lam` and
`F (w k)` is bounded below. -/
theorem IsPamDescentSeq.tendsto_norm_sub_zero {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam c : ℝ} {w : ℕ → E}
    (h : IsPamDescentSeq F lam w) (hlam : 0 < lam) (hc : ∀ k : ℕ, c ≤ F (w k)) :
    Tendsto (fun k : ℕ ↦ ‖w (k + 1) - w k‖) atTop (nhds 0) := by
  have hsqrt :
      Tendsto (fun k : ℕ ↦ Real.sqrt (‖w (k + 1) - w k‖ ^ 2)) atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp (h.tendsto_norm_sub_sq_zero hlam hc)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Consecutive step differences `w (k + 1) - w k` converge to `0` along a PAM descent sequence
when `0 < lam` and `F (w k)` is bounded below. -/
theorem IsPamDescentSeq.tendsto_sub_zero {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {lam c : ℝ} {w : ℕ → E}
    (h : IsPamDescentSeq F lam w) (hlam : 0 < lam) (hc : ∀ k : ℕ, c ≤ F (w k)) :
    Tendsto (fun k : ℕ ↦ w (k + 1) - w k) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (h.tendsto_norm_sub_zero hlam hc)

/-! ### Cluster points and shifted subsequences -/

/-- If a subsequence `w (φ i)` along a strictly increasing index map `φ : ℕ → ℕ` converges to
`w_star` and the consecutive step differences `w (k + 1) - w k` converge to `0`, then every
shifted subsequence `w (φ i + m)` (`m : ℕ`) also converges to `w_star`. -/
theorem tendsto_add_const_of_subseq_of_tendsto_sub_zero {E : Type*} [NormedAddCommGroup E]
    {w : ℕ → E} {φ : ℕ → ℕ} {w_star : E}
    (hφ : StrictMono φ) (hw_sub : Tendsto (fun i : ℕ ↦ w (φ i)) atTop (nhds w_star))
    (hdiff : Tendsto (fun k : ℕ ↦ w (k + 1) - w k) atTop (nhds 0)) (m : ℕ) :
    Tendsto (fun i : ℕ ↦ w (φ i + m)) atTop (nhds w_star) := by
  induction m with
  | zero => simpa using hw_sub
  | succ m ih =>
    have hshift : Tendsto (fun i : ℕ ↦ φ i + m) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨i, hi⟩ := Filter.tendsto_atTop_atTop.mp hφ.tendsto_atTop b
        exact ⟨i, fun a ha ↦ le_add_right (hi a ha)⟩
    have hstep : Tendsto (fun i : ℕ ↦ w ((φ i + m) + 1) - w (φ i + m)) atTop (nhds 0) :=
      hdiff.comp hshift
    have hsum :
        Tendsto (fun i : ℕ ↦ w (φ i + m) + (w ((φ i + m) + 1) - w (φ i + m)))
          atTop (nhds (w_star + 0)) :=
      ih.add hstep
    simpa [Nat.add_assoc, add_sub_cancel] using hsum

/-- Every norm-bounded sequence `w : ℕ → E` in a proper normed additive commutative group admits a
cluster point `w_star : E` and a strictly increasing subsequence `φ : ℕ → ℕ` with
`w (φ i) → w_star`. -/
theorem exists_subseq_tendsto_of_norm_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {w : ℕ → E} {R : ℝ} (hw : ∀ k : ℕ, ‖w k‖ ≤ R) :
    ∃ w_star : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i : ℕ ↦ w (φ i)) atTop (nhds w_star) := by
  have hmem : ∀ k : ℕ, w k ∈ Metric.closedBall (0 : E) R :=
    fun k ↦ mem_closedBall_zero_iff.mpr (hw k)
  obtain ⟨w_star, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq hmem
  exact ⟨w_star, φ, hφ, hlim⟩

/-- A norm-bounded PAM descent sequence in a proper normed additive commutative group with
`0 < lam` and `F (w k)` bounded below admits a cluster point `w_star : E` and a strictly
increasing subsequence `φ : ℕ → ℕ` such that `w (φ i + m) → w_star` for every shift `m : ℕ`. -/
theorem IsPamDescentSeq.exists_clusterPoint_with_shifted_tendsto
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {F : E → ℝ} {lam c R : ℝ} {w : ℕ → E}
    (h : IsPamDescentSeq F lam w) (hlam : 0 < lam)
    (hc : ∀ k : ℕ, c ≤ F (w k)) (hw : ∀ k : ℕ, ‖w k‖ ≤ R) :
    ∃ w_star : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m : ℕ, Tendsto (fun i : ℕ ↦ w (φ i + m)) atTop (nhds w_star) := by
  obtain ⟨w_star, φ, hφ, hlim⟩ := exists_subseq_tendsto_of_norm_le hw
  exact ⟨w_star, φ, hφ,
    fun m ↦ tendsto_add_const_of_subseq_of_tendsto_sub_zero hφ hlim (h.tendsto_sub_zero hlam hc) m⟩

/-! ### Multi-block telescoping sweep inequalities -/

/-- Two-block telescoping sufficient-decrease step: if two sequential proximal block updates
satisfy `F x' y + (lam / 2) * ‖x' - x‖ ^ 2 ≤ F x y` and
`F x' y' + (lam / 2) * ‖y' - y‖ ^ 2 ≤ F x' y`, then the combined sweep satisfies
`F x' y' + (lam / 2) * (‖x' - x‖ ^ 2 + ‖y' - y‖ ^ 2) ≤ F x y`. -/
theorem pam_two_block_step {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (F : E₁ → E₂ → ℝ) (lam : ℝ) {x x' : E₁} {y y' : E₂}
    (hx : F x' y + (lam / 2) * ‖x' - x‖ ^ 2 ≤ F x y)
    (hy : F x' y' + (lam / 2) * ‖y' - y‖ ^ 2 ≤ F x' y) :
    F x' y' + (lam / 2) * (‖x' - x‖ ^ 2 + ‖y' - y‖ ^ 2) ≤ F x y := by
  linarith

/-- Three-block telescoping sufficient-decrease step: if three sequential proximal block updates
satisfy `F x' y z + (lam / 2) * ‖x' - x‖ ^ 2 ≤ F x y z`,
`F x' y' z + (lam / 2) * ‖y' - y‖ ^ 2 ≤ F x' y z`, and
`F x' y' z' + (lam / 2) * ‖z' - z‖ ^ 2 ≤ F x' y' z`, then the combined sweep satisfies
`F x' y' z' + (lam / 2) * (‖x' - x‖ ^ 2 + ‖y' - y‖ ^ 2 + ‖z' - z‖ ^ 2) ≤ F x y z`. -/
theorem pam_three_block_step {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    (F : E₁ → E₂ → E₃ → ℝ) (lam : ℝ) {x x' : E₁} {y y' : E₂} {z z' : E₃}
    (hx : F x' y z + (lam / 2) * ‖x' - x‖ ^ 2 ≤ F x y z)
    (hy : F x' y' z + (lam / 2) * ‖y' - y‖ ^ 2 ≤ F x' y z)
    (hz : F x' y' z' + (lam / 2) * ‖z' - z‖ ^ 2 ≤ F x' y' z) :
    F x' y' z' + (lam / 2) * (‖x' - x‖ ^ 2 + ‖y' - y‖ ^ 2 + ‖z' - z‖ ^ 2) ≤ F x y z := by
  linarith

/-- A two-block sequence `(x k, y k)` whose sequential updates satisfy the PAM sufficient-decrease
inequalities embeds as an `IsPamDescentSeq` trajectory in `WithLp 2 (E₁ × E₂)`. -/
theorem isPamDescentSeq_withLp_prod_of_two_block
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (F : E₁ → E₂ → ℝ) (lam : ℝ) (x : ℕ → E₁) (y : ℕ → E₂)
    (hx : ∀ k : ℕ, F (x (k + 1)) (y k) + (lam / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ F (x k) (y k))
    (hy : ∀ k : ℕ,
      F (x (k + 1)) (y (k + 1)) + (lam / 2) * ‖y (k + 1) - y k‖ ^ 2 ≤ F (x (k + 1)) (y k)) :
    IsPamDescentSeq (fun u : WithLp 2 (E₁ × E₂) ↦ F u.fst u.snd) lam
      (fun k : ℕ ↦ WithLp.toLp 2 (x k, y k)) := by
  intro k
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact pam_two_block_step F lam (hx k) (hy k)

/-- A three-block sequence `(x k, y k, z k)` whose sequential updates satisfy the PAM
sufficient-decrease inequalities embeds as an `IsPamDescentSeq` trajectory in
`WithLp 2 (E₁ × WithLp 2 (E₂ × E₃))`. -/
theorem isPamDescentSeq_withLp_prod_of_three_block
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    (F : E₁ → E₂ → E₃ → ℝ) (lam : ℝ) (x : ℕ → E₁) (y : ℕ → E₂) (z : ℕ → E₃)
    (hx : ∀ k : ℕ,
      F (x (k + 1)) (y k) (z k) + (lam / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ F (x k) (y k) (z k))
    (hy : ∀ k : ℕ,
      F (x (k + 1)) (y (k + 1)) (z k) + (lam / 2) * ‖y (k + 1) - y k‖ ^ 2 ≤
        F (x (k + 1)) (y k) (z k))
    (hz : ∀ k : ℕ,
      F (x (k + 1)) (y (k + 1)) (z (k + 1)) + (lam / 2) * ‖z (k + 1) - z k‖ ^ 2 ≤
        F (x (k + 1)) (y (k + 1)) (z k)) :
    IsPamDescentSeq (fun u : WithLp 2 (E₁ × WithLp 2 (E₂ × E₃)) ↦ F u.fst u.snd.fst u.snd.snd) lam
      (fun k : ℕ ↦ WithLp.toLp 2 (x k, WithLp.toLp 2 (y k, z k))) := by
  intro k
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change F (x (k + 1)) (y (k + 1)) (z (k + 1)) +
      (lam / 2) * (‖x (k + 1) - x k‖ ^ 2 + (‖y (k + 1) - y k‖ ^ 2 + ‖z (k + 1) - z k‖ ^ 2)) ≤
    F (x k) (y k) (z k)
  have h := pam_three_block_step F lam (hx k) (hy k) (hz k)
  linarith

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: on `ℝ`, the quadratic objective `F x = x ^ 2` with `lam = 2` and
geometric iterates `w k = (1 / 2) ^ k` satisfies `IsPamDescentSeq F 2 w`. -/
theorem isPamDescentSeq_halfPow_sq :
    IsPamDescentSeq (fun x : ℝ ↦ x ^ 2) 2 (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
  intro k
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]
  have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
  rw [hpow]
  have hsq_nonneg : 0 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
  nlinarith

/-- The geometric witness `w k = (1 / 2) ^ k` converges to `0`. -/
theorem tendsto_halfPow_zero :
    Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Sharpness counterexample for `lam = 0`: on `ℝ`, `F x = 0`, `lam = 0`, and `w k = (-1 : ℝ) ^ k`
satisfy `IsPamDescentSeq F 0 w` with `0 ≤ F (w k)`, yet consecutive differences `w (k + 1) - w k`
do not converge to `0`. -/
theorem exists_not_tendsto_sub_zero_of_lam_zero :
    ∃ (F : ℝ → ℝ) (w : ℕ → ℝ),
      IsPamDescentSeq F 0 w ∧ (∀ k : ℕ, 0 ≤ F (w k)) ∧
        ¬ Tendsto (fun k : ℕ ↦ w (k + 1) - w k) atTop (nhds 0) := by
  refine ⟨fun _ ↦ 0, fun k ↦ (-1 : ℝ) ^ k, ?_, fun _ ↦ le_rfl, ?_⟩
  · intro k
    simp
  · intro hlim
    have heven : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      (strictMono_mul_left_of_pos (by norm_num : 0 < 2)).tendsto_atTop
    have hsub : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (2 * n + 1) - (-1 : ℝ) ^ (2 * n))
        atTop (nhds 0) := hlim.comp heven
    have hconst : (fun n : ℕ ↦ (-1 : ℝ) ^ (2 * n + 1) - (-1 : ℝ) ^ (2 * n)) = fun _ ↦ -2 := by
      ext n
      simp [pow_add, pow_mul]
      norm_num
    rw [hconst] at hsub
    have heq : (-2 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (-2 : ℝ))) hsub
    norm_num at heq

/-- Sharpness counterexample for lower-boundedness: on `ℝ`, `F x = x`, `lam = 2 > 0`, and
`w k = -(k : ℝ)` satisfy `IsPamDescentSeq F 2 w`, yet consecutive differences `w (k + 1) - w k`
do not converge to `0` because `F (w k)` is unbounded below. -/
theorem exists_not_tendsto_sub_zero_of_unboundedBelow :
    ∃ (F : ℝ → ℝ) (lam : ℝ) (w : ℕ → ℝ),
      0 < lam ∧ IsPamDescentSeq F lam w ∧
        ¬ Tendsto (fun k : ℕ ↦ w (k + 1) - w k) atTop (nhds 0) := by
  refine ⟨fun x ↦ x, 2, fun k ↦ -(k : ℝ), by norm_num, ?_, ?_⟩
  · intro k
    dsimp only
    have hstep : -(↑(k + 1) : ℝ) - -(k : ℝ) = -1 := by
      push_cast
      ring
    rw [hstep]
    norm_num
  · intro hlim
    have hconst : (fun k : ℕ ↦ -(↑(k + 1) : ℝ) - -(k : ℝ)) = fun _ ↦ -1 := by
      ext k
      push_cast
      ring
    rw [hconst] at hlim
    have heq : (-1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (-1 : ℝ))) hlim
    norm_num at heq

end Optimization
