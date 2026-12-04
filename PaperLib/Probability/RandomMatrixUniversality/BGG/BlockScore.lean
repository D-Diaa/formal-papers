/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockLeibniz
public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalizedBlock

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Score, Divergence, Coordinate Derivatives, and Monotonicity on `rigidBlockDomain`

Develops the discrete logarithmic score and divergence calculus for the wall-localized conditional
GOE block weight `wallBlockWeight` on `rigidBlockDomain ha hN Δ₀ y`:

1. **Score and divergence split**: `blockScore0` (unwalled Gibbs score), `blockScoreWall`
   (smooth-wall score), `blockScoreRig = blockScore0 + blockScoreWall`, `blockDiv0`,
   `blockDivWall`, `blockDivRig = blockDiv0 + blockDivWall`, `discreteOp0`, and the exact 3-term
   decomposition `extForce_three_term_decomp`.
2. **Continuity & smooth coordinate factorizations**: non-vanishing denominators on `blockChamber`,
   continuity of `blockScore0`/`blockScoreWall`/`blockDiv0`/`blockDivWall`/`blockDivRig`, and the
   globally smooth coordinatewise derivative `blockPolyDerivCoord` of `blockPolyRaw`.
3. **Integrability**: `integrableOn_blockScore0_mul_wallBlockWeight`,
   `integrableOn_blockDiv0_mul_wallBlockWeight`, `integrableOn_blockDivWall_mul_wallBlockWeight`,
   and `integrableOn_blockDivRig_mul_wallBlockWeight` on `closedBox K yL yR`.
4. **Coordinatewise derivatives & wall positivity**: exact partial derivatives of `extForce`,
   `-blockDiv0`, `-blockDivWall`, `-blockDivRig` matching `discreteOp0`, plus `wallDerivTerm_nonneg`
   via `abs_wallPhiDeriv_le_wallPhiDeriv2`.
5. **Coordinatewise monotonicity criterion**: `monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg`
   stepping one coordinate at a time from index `K - 1` down to `0`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Score, divergence, and discrete operator definitions -/

/-- Unwalled logarithmic partial derivative `∂_j log w_0(u)` of the conditional GOE weight. -/
def blockScore0 {N a K : ℕ} (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) (j : Fin K) : ℝ :=
  -(N : ℝ) / 2 * u j +
    (∑ i ∈ Finset.univ.erase j, 1 / (u j - u i)) +
    ∑ r : BlockExt N a K, 1 / (u j - y r)

/-- Definitional expansion of `ProbabilityTheory.blockScore0`. -/
theorem blockScore0_def {N a K : ℕ} (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) (j : Fin K) :
    blockScore0 y u j =
      -(N : ℝ) / 2 * u j +
        (∑ i ∈ Finset.univ.erase j, 1 / (u j - u i)) +
        ∑ r : BlockExt N a K, 1 / (u j - y r) := (rfl)

/-- Wall logarithmic partial derivative `∂_j log wallFactor(u)`. -/
def blockScoreWall {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (u : Fin K → ℝ) (j : Fin K) : ℝ :=
  -(1 / Δ₀) * wallPhiDeriv ((u j - classicalIncLoc N (blockIdx h j)) / Δ₀)

/-- Definitional expansion of `ProbabilityTheory.blockScoreWall`. -/
theorem blockScoreWall_def {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (u : Fin K → ℝ) (j : Fin K) :
    blockScoreWall h Δ₀ u j =
      -(1 / Δ₀) * wallPhiDeriv ((u j - classicalIncLoc N (blockIdx h j)) / Δ₀) := (rfl)

/-- Full logarithmic partial derivative `∂_j log wallBlockWeight(u)`. -/
def blockScoreRig {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (y : BlockExt N a K → ℝ)
    (u : Fin K → ℝ) (j : Fin K) : ℝ :=
  blockScore0 y u j + blockScoreWall h Δ₀ u j

/-- Definitional expansion of `ProbabilityTheory.blockScoreRig`. -/
theorem blockScoreRig_def {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (y : BlockExt N a K → ℝ)
    (u : Fin K → ℝ) (j : Fin K) :
    blockScoreRig h Δ₀ y u j = blockScore0 y u j + blockScoreWall h Δ₀ u j := (rfl)

/-- Unwalled divergence `div_0(φ)(u) = ∑_j (φ'(u_j) + φ(u_j) * blockScore0 y u j)`. -/
def blockDiv0 {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (φ φ' : ℝ → ℝ) (u : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, (φ' (u j) + φ (u j) * blockScore0 y u j)

/-- Definitional expansion of `ProbabilityTheory.blockDiv0`. -/
theorem blockDiv0_def {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (φ φ' : ℝ → ℝ) (u : Fin K → ℝ) :
    blockDiv0 y φ φ' u = ∑ j : Fin K, (φ' (u j) + φ (u j) * blockScore0 y u j) := (rfl)

@[simp] theorem blockDiv0_zero {N a K : ℕ} (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    blockDiv0 y (fun _ ↦ 0) (fun _ ↦ 0) u = 0 := by
  simp [blockDiv0_def]

/-- Wall divergence `div_wall(φ)(u) = ∑_j φ(u_j) * blockScoreWall h Δ₀ u j`. -/
def blockDivWall {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (φ : ℝ → ℝ) (u : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, φ (u j) * blockScoreWall h Δ₀ u j

/-- Definitional expansion of `ProbabilityTheory.blockDivWall`. -/
theorem blockDivWall_def {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (φ : ℝ → ℝ) (u : Fin K → ℝ) :
    blockDivWall h Δ₀ φ u = ∑ j : Fin K, φ (u j) * blockScoreWall h Δ₀ u j := (rfl)

@[simp] theorem blockDivWall_zero {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (u : Fin K → ℝ) : blockDivWall h Δ₀ (fun _ ↦ 0) u = 0 := by
  simp [blockDivWall_def]

/-- Full divergence `div_rig(φ)(u) = blockDiv0 + blockDivWall`. -/
def blockDivRig {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (y : BlockExt N a K → ℝ)
    (φ φ' : ℝ → ℝ) (u : Fin K → ℝ) : ℝ :=
  blockDiv0 y φ φ' u + blockDivWall h Δ₀ φ u

/-- Definitional expansion of `ProbabilityTheory.blockDivRig`. -/
theorem blockDivRig_def {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (y : BlockExt N a K → ℝ)
    (φ φ' : ℝ → ℝ) (u : Fin K → ℝ) :
    blockDivRig h Δ₀ y φ φ' u = blockDiv0 y φ φ' u + blockDivWall h Δ₀ φ u := (rfl)

/-- Coordinatewise sum form of `blockDivRig`. -/
theorem blockDivRig_eq_sum {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) (φ φ' : ℝ → ℝ) (u : Fin K → ℝ) :
    blockDivRig h Δ₀ y φ φ' u =
      ∑ j : Fin K, (φ' (u j) + φ (u j) * blockScoreRig h Δ₀ y u j) := by
  rw [blockDivRig_def, blockDiv0_def, blockDivWall_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockScoreRig_def]; ring

@[simp] theorem blockDivRig_zero {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    blockDivRig h Δ₀ y (fun _ ↦ 0) (fun _ ↦ 0) u = 0 := by
  simp [blockDivRig_def]

/-- Exact 3-term algebraic decomposition of `extForce`:
`extForce = (-blockDivRig φ) + blockDivWall φ + (extForce + blockDiv0 φ)`. -/
theorem extForce_three_term_decomp {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (y y' : BlockExt N a K → ℝ) (s : ℝ) (φ φ' : ℝ → ℝ) (u : Fin K → ℝ) :
    extForce y y' s u =
      (-blockDivRig h Δ₀ (extInterp y y' s) φ φ' u) +
        blockDivWall h Δ₀ φ u +
        (extForce y y' s u + blockDiv0 (extInterp y y' s) φ φ' u) := by
  rw [blockDivRig_def]; ring

/-- Discrete operator `discreteOp0 y φ φ' φ'' u k = ∂_k (-blockDiv0 y φ φ' u)`. -/
def discreteOp0 {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (φ φ' φ'' : ℝ → ℝ) (u : Fin K → ℝ) (k : Fin K) : ℝ :=
  (N : ℝ) / 2 * φ (u k)
    + ∑ j ∈ Finset.univ.erase k, (φ (u k) - φ (u j)) / (u k - u j) ^ 2
    + ∑ r : BlockExt N a K, φ (u k) / (u k - y r) ^ 2
    - φ' (u k) * (-(N : ℝ) / 2 * u k
        + ∑ j ∈ Finset.univ.erase k, 1 / (u k - u j)
        + ∑ r : BlockExt N a K, 1 / (u k - y r))
    - φ'' (u k)

/-- Definitional expansion of `ProbabilityTheory.discreteOp0`. -/
theorem discreteOp0_def {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (φ φ' φ'' : ℝ → ℝ) (u : Fin K → ℝ) (k : Fin K) :
    discreteOp0 y φ φ' φ'' u k =
      (N : ℝ) / 2 * φ (u k)
        + ∑ j ∈ Finset.univ.erase k, (φ (u k) - φ (u j)) / (u k - u j) ^ 2
        + ∑ r : BlockExt N a K, φ (u k) / (u k - y r) ^ 2
        - φ' (u k) * (-(N : ℝ) / 2 * u k
            + ∑ j ∈ Finset.univ.erase k, 1 / (u k - u j)
            + ∑ r : BlockExt N a K, 1 / (u k - y r))
        - φ'' (u k) := (rfl)

@[simp] theorem discreteOp0_zero {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (u : Fin K → ℝ) (k : Fin K) :
    discreteOp0 y (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) u k = 0 := by
  simp [discreteOp0_def]

/-! ### 2. Non-vanishing denominators & continuity on `rigidBlockDomain` -/

private lemma blockChamber_sub_ne_zero {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    {i j : Fin K} (hij : i ≠ j) : u j - u i ≠ 0 := by
  have hch := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu
  rcases lt_or_gt_of_ne hij with h | h
  · exact sub_ne_zero.mpr (ne_of_gt (hch.1 h))
  · exact sub_ne_zero.mpr (ne_of_lt (hch.1 h))

private lemma blockChamber_ext_sub_ne_zero {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (j : Fin K) (r : BlockExt N a K) : u j - y r ≠ 0 := by
  have hch := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu
  have hext := extWeylChamber_def N a K ▸ hy
  by_cases hr : r.1.val < a
  · have hle : y r ≤ y (blockLeftIdx ha hN) := by
      rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with h | h
      · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact h
        rw [this]
      · exact (hext r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact h)).le
    linarith [(hch.2 j).1]
  · have hge : a + K ≤ r.1.val := r.2.resolve_left hr
    have hle : y (blockRightIdx hN) ≤ y r := by
      rcases eq_or_lt_of_le hge with h | h
      · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact h
        rw [this]
      · exact (hext (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact h)).le
    linarith [(hch.2 j).2]

/-- `blockScore0` is continuous on `blockChamber K yL yR`. -/
theorem continuousOn_blockScore0 {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) (j : Fin K) :
    ContinuousOn (fun u ↦ blockScore0 y u j)
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  have heq : (fun u ↦ blockScore0 y u j) = fun u ↦
      -(N : ℝ) / 2 * u j +
        (∑ i ∈ Finset.univ.erase j, 1 / (u j - u i)) +
        ∑ r : BlockExt N a K, 1 / (u j - y r) := funext fun u ↦ blockScore0_def y u j
  rw [heq]
  refine ((continuousOn_const.mul (continuous_apply j).continuousOn).add ?_).add ?_
  · refine continuousOn_finsetSum _ fun i hi ↦ ?_
    refine continuousOn_const.div (((continuous_apply j).sub (continuous_apply i)).continuousOn)
      fun u hu ↦ blockChamber_sub_ne_zero ha hN hu (Finset.ne_of_mem_erase hi)
  · refine continuousOn_finsetSum _ fun r _ ↦ ?_
    refine continuousOn_const.div
      ((continuous_sub_right (y r)).comp (continuous_apply j)).continuousOn
      fun u hu ↦ blockChamber_ext_sub_ne_zero ha hN hy hu j r

/-- `blockScoreWall` is continuous on `rigidBlockBox` (hence on `rigidBlockDomain`). -/
theorem continuousOn_blockScoreWall {N a K : ℕ} (h : a + K ≤ N) {Δ₀ : ℝ} (hΔ : 0 < Δ₀)
    (j : Fin K) :
    ContinuousOn (fun u ↦ blockScoreWall h Δ₀ u j) (rigidBlockBox N a K h Δ₀) := by
  have heq : (fun u ↦ blockScoreWall h Δ₀ u j) = fun u ↦
      -(1 / Δ₀) * wallPhiDeriv ((u j - classicalIncLoc N (blockIdx h j)) / Δ₀) :=
    funext fun u ↦ blockScoreWall_def h Δ₀ u j
  rw [heq]
  have hlin : Continuous (fun u : Fin K → ℝ ↦
      (u j - classicalIncLoc N (blockIdx h j)) / Δ₀) :=
    ((continuous_sub_right (classicalIncLoc N (blockIdx h j))).comp
      (continuous_apply j)).div_const Δ₀
  refine continuousOn_const.mul (continuousOn_wallPhiDeriv.comp hlin.continuousOn fun u hu ↦ ?_)
  rw [rigidBlockBox_def] at hu
  have hlt : |(u j - classicalIncLoc N (blockIdx h j)) / Δ₀| < 1 := by
    rw [abs_div, abs_of_pos hΔ, div_lt_one hΔ]; exact hu j
  exact abs_lt.mp hlt

/-- `blockDiv0` is continuous on `rigidBlockDomain` whenever `φ, φ'` are continuous on each
coordinate interval `(γ_{a+j} - Δ₀, γ_{a+j} + Δ₀)`. -/
theorem continuousOn_blockDiv0 {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) {Δ₀ : ℝ}
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {φ φ' : ℝ → ℝ}
    (hφ : ∀ j : Fin K, ContinuousOn φ
      (Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)))
    (hφ' : ∀ j : Fin K, ContinuousOn φ'
      (Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀))) :
    ContinuousOn (blockDiv0 y φ φ') (rigidBlockDomain ha hN Δ₀ y) := by
  have heq : blockDiv0 y φ φ' =
      fun u ↦ ∑ j : Fin K, (φ' (u j) + φ (u j) * blockScore0 y u j) :=
    funext fun u ↦ blockDiv0_def y φ φ' u
  rw [heq]
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  have hmaps : MapsTo (fun u : Fin K → ℝ ↦ u j) (rigidBlockDomain ha hN Δ₀ y)
      (Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)) := by
    intro u hu
    rw [rigidBlockDomain_def] at hu
    have hb := (rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸ hu.2) j
    have := abs_lt.mp hb
    exact ⟨by linarith, by linarith⟩
  refine ((hφ' j).comp (continuous_apply j).continuousOn hmaps).add ?_
  refine ((hφ j).comp (continuous_apply j).continuousOn hmaps).mul ?_
  exact (continuousOn_blockScore0 ha hN hy j).mono (by
    rw [rigidBlockDomain_def]; exact Set.inter_subset_left)

/-- `blockDivWall` is continuous on `rigidBlockDomain`. -/
theorem continuousOn_blockDivWall {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) {Δ₀ : ℝ}
    (hΔ : 0 < Δ₀) (y : BlockExt N a K → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ j : Fin K, ContinuousOn φ
      (Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀))) :
    ContinuousOn (blockDivWall (le_of_lt hN) Δ₀ φ) (rigidBlockDomain ha hN Δ₀ y) := by
  have heq : blockDivWall (le_of_lt hN) Δ₀ φ =
      fun u ↦ ∑ j : Fin K, φ (u j) * blockScoreWall (le_of_lt hN) Δ₀ u j :=
    funext fun u ↦ blockDivWall_def (le_of_lt hN) Δ₀ φ u
  rw [heq]
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  have hmaps : MapsTo (fun u : Fin K → ℝ ↦ u j) (rigidBlockDomain ha hN Δ₀ y)
      (Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)) := by
    intro u hu
    rw [rigidBlockDomain_def] at hu
    have hb := (rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸ hu.2) j
    have := abs_lt.mp hb
    exact ⟨by linarith, by linarith⟩
  exact ((hφ j).comp (continuous_apply j).continuousOn hmaps).mul
    ((continuousOn_blockScoreWall (le_of_lt hN) hΔ j).mono (by
      rw [rigidBlockDomain_def]; exact Set.inter_subset_right))

/-- `blockDivRig` is continuous on `rigidBlockDomain`. -/
theorem continuousOn_blockDivRig {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) {Δ₀ : ℝ}
    (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ j : Fin K, ContinuousOn φ
      (Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀)))
    (hφ' : ∀ j : Fin K, ContinuousOn φ'
      (Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ₀))) :
    ContinuousOn (blockDivRig (le_of_lt hN) Δ₀ y φ φ') (rigidBlockDomain ha hN Δ₀ y) := by
  have heq : blockDivRig (le_of_lt hN) Δ₀ y φ φ' =
      fun u ↦ blockDiv0 y φ φ' u + blockDivWall (le_of_lt hN) Δ₀ φ u :=
    funext fun u ↦ blockDivRig_def (le_of_lt hN) Δ₀ y φ φ' u
  rw [heq]
  exact (continuousOn_blockDiv0 ha hN hy hφ hφ').add (continuousOn_blockDivWall ha hN hΔ y hφ)

/-! ### 3. Coordinatewise derivative of `blockPolyRaw` and continuity of score × weight -/

/-- Continuity of finite products of continuous real-valued functions. -/
theorem continuous_finset_prod_real_aux {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∏ j ∈ insert i s, f j x) =
        fun x ↦ f i x * ∏ j ∈ s, f j x :=
      funext fun x ↦ Finset.prod_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Smooth global polynomial × Gaussian pre-indicator form of `condBlockWeightReal`. -/
def blockPolyRaw {N a K : ℕ} (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) : ℝ :=
  Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
    (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
    ∏ j : Fin K, ∏ r : BlockExt N a K, if r.1.val < a then u j - y r else y r - u j

/-- Definitional expansion of `ProbabilityTheory.blockPolyRaw`. -/
theorem blockPolyRaw_def {N a K : ℕ} (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    blockPolyRaw y u =
      Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
        (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
        ∏ j : Fin K, ∏ r : BlockExt N a K, if r.1.val < a then u j - y r else y r - u j := (rfl)

/-- Signed pairwise Vandermonde factor involving coordinate `k` evaluated at `t`. -/
def vdmFactor {K : ℕ} (k : Fin K) (u : Fin K → ℝ) (t : ℝ) (i : Fin K) : ℝ :=
  if i < k then t - u i else u i - t

/-- Definitional expansion of `ProbabilityTheory.vdmFactor`. -/
theorem vdmFactor_def {K : ℕ} (k : Fin K) (u : Fin K → ℝ) (t : ℝ) (i : Fin K) :
    vdmFactor k u t i = if i < k then t - u i else u i - t := (rfl)

/-- Signed exterior Vandermonde factor for coordinate value `t` and exterior particle `r`. -/
def extCoordFactor {N a K : ℕ} (y : BlockExt N a K → ℝ) (t : ℝ)
    (r : BlockExt N a K) : ℝ :=
  if r.1.val < a then t - y r else y r - t

/-- Definitional expansion of `ProbabilityTheory.extCoordFactor`. -/
theorem extCoordFactor_def {N a K : ℕ} (y : BlockExt N a K → ℝ) (t : ℝ)
    (r : BlockExt N a K) :
    extCoordFactor y t r = if r.1.val < a then t - y r else y r - t := (rfl)

/-- Complementary factors of `blockPolyRaw y` independent of coordinate `k`. -/
def blockPolyRest {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) : ℝ :=
  Real.exp (-(N : ℝ) / 4 * ∑ j ∈ Finset.univ.erase k, (u j) ^ 2) *
    (∏ p ∈ Finset.univ.filter (fun p : {ij : Fin K × Fin K // ij.1 < ij.2} ↦
      p.1.1 ≠ k ∧ p.1.2 ≠ k), (u p.1.2 - u p.1.1)) *
    ∏ j ∈ Finset.univ.erase k, ∏ r : BlockExt N a K,
      if r.1.val < a then u j - y r else y r - u j

/-- Definitional expansion of `ProbabilityTheory.blockPolyRest`. -/
theorem blockPolyRest_def {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) :
    blockPolyRest y k u =
      Real.exp (-(N : ℝ) / 4 * ∑ j ∈ Finset.univ.erase k, (u j) ^ 2) *
        (∏ p ∈ Finset.univ.filter (fun p : {ij : Fin K × Fin K // ij.1 < ij.2} ↦
          p.1.1 ≠ k ∧ p.1.2 ≠ k), (u p.1.2 - u p.1.1)) *
        ∏ j ∈ Finset.univ.erase k, ∏ r : BlockExt N a K,
          if r.1.val < a then u j - y r else y r - u j := (rfl)

/-- Single-coordinate slice factors of `blockPolyRaw y` depending on coordinate `k`. -/
def blockPolySlice {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(N : ℝ) / 4 * t ^ 2) *
    (∏ i ∈ Finset.univ.erase k, vdmFactor k u t i) *
    ∏ r : BlockExt N a K, extCoordFactor y t r

/-- Definitional expansion of `ProbabilityTheory.blockPolySlice`. -/
theorem blockPolySlice_def {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) (t : ℝ) :
    blockPolySlice y k u t =
      Real.exp (-(N : ℝ) / 4 * t ^ 2) *
        (∏ i ∈ Finset.univ.erase k, vdmFactor k u t i) *
        ∏ r : BlockExt N a K, extCoordFactor y t r := (rfl)

/-- Derivative of `blockPolySlice y k u` with respect to its scalar argument `t`. -/
def blockPolySliceDeriv {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) (t : ℝ) : ℝ :=
  (-(N : ℝ) / 2 * t) * blockPolySlice y k u t +
    Real.exp (-(N : ℝ) / 4 * t ^ 2) *
      (∑ i ∈ Finset.univ.erase k,
        (∏ j ∈ (Finset.univ.erase k).erase i, vdmFactor k u t j) *
          (if i < k then (1 : ℝ) else -1)) *
      (∏ r : BlockExt N a K, extCoordFactor y t r) +
    Real.exp (-(N : ℝ) / 4 * t ^ 2) *
      (∏ i ∈ Finset.univ.erase k, vdmFactor k u t i) *
      ∑ r : BlockExt N a K,
        (∏ q ∈ Finset.univ.erase r, extCoordFactor y t q) *
          (if r.1.val < a then (1 : ℝ) else -1)

/-- Definitional expansion of `ProbabilityTheory.blockPolySliceDeriv`. -/
theorem blockPolySliceDeriv_def {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) (t : ℝ) :
    blockPolySliceDeriv y k u t =
      (-(N : ℝ) / 2 * t) * blockPolySlice y k u t +
        Real.exp (-(N : ℝ) / 4 * t ^ 2) *
          (∑ i ∈ Finset.univ.erase k,
            (∏ j ∈ (Finset.univ.erase k).erase i, vdmFactor k u t j) *
              (if i < k then (1 : ℝ) else -1)) *
          (∏ r : BlockExt N a K, extCoordFactor y t r) +
        Real.exp (-(N : ℝ) / 4 * t ^ 2) *
          (∏ i ∈ Finset.univ.erase k, vdmFactor k u t i) *
          ∑ r : BlockExt N a K,
            (∏ q ∈ Finset.univ.erase r, extCoordFactor y t q) *
              (if r.1.val < a then (1 : ℝ) else -1) := (rfl)

/-- Globally smooth coordinatewise partial derivative `∂_k (blockPolyRaw y)`. -/
def blockPolyDerivCoord {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) : ℝ :=
  blockPolyRest y k u * blockPolySliceDeriv y k u (u k)

/-- Definitional expansion of `ProbabilityTheory.blockPolyDerivCoord`. -/
theorem blockPolyDerivCoord_def {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) :
    blockPolyDerivCoord y k u = blockPolyRest y k u * blockPolySliceDeriv y k u (u k) := (rfl)

/-- `condBlockWeightReal` equals the `blockChamber`-indicator of `blockPolyRaw`. -/
theorem condBlockWeightReal_eq_blockPolyRaw {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    condBlockWeightReal ha hN y u =
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).indicator
        (blockPolyRaw y) u := by
  rw [condBlockWeightReal_def]; rfl

private lemma vdm_split {K : ℕ} (k : Fin K) (u : Fin K → ℝ) (t : ℝ) :
    (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2},
      (Function.update u k t p.1.2 - Function.update u k t p.1.1)) =
      (∏ p ∈ Finset.univ.filter (fun p : {ij : Fin K × Fin K // ij.1 < ij.2} ↦
        p.1.1 ≠ k ∧ p.1.2 ≠ k), (u p.1.2 - u p.1.1)) *
        ∏ i ∈ Finset.univ.erase k, vdmFactor k u t i := by
  classical
  set P := {ij : Fin K × Fin K // ij.1 < ij.2}
  set pred : P → Prop := fun p ↦ p.1.1 ≠ k ∧ p.1.2 ≠ k
  set s₀ : Finset P := Finset.univ.filter pred
  set s₁ : Finset P := Finset.univ.filter (fun p : P ↦ ¬pred p)
  have hpart : (∏ p : P, (Function.update u k t p.1.2 - Function.update u k t p.1.1)) =
      (∏ p ∈ s₀, (Function.update u k t p.1.2 - Function.update u k t p.1.1)) *
        ∏ p ∈ s₁, (Function.update u k t p.1.2 - Function.update u k t p.1.1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ pred]
  rw [hpart]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
    simp only [Function.update_of_ne h2, Function.update_of_ne h1]
  · refine Finset.prod_bij (fun p _ ↦ if p.1.1 = k then p.1.2 else p.1.1) ?_ ?_ ?_ ?_
    · intro p hp
      have hnot : ¬(p.1.1 ≠ k ∧ p.1.2 ≠ k) := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with h
      · exact ne_of_gt (h ▸ p.2)
      · have h2 : p.1.2 = k := by tauto
        exact ne_of_lt (h2 ▸ p.2)
    · intro p hp q hq heq
      have hnp : ¬(p.1.1 ≠ k ∧ p.1.2 ≠ k) := (Finset.mem_filter.mp hp).2
      have hnq : ¬(q.1.1 ≠ k ∧ q.1.2 ≠ k) := (Finset.mem_filter.mp hq).2
      by_cases hp1 : p.1.1 = k <;> by_cases hq1 : q.1.1 = k
      · simp only [hp1, hq1, ↓reduceIte] at heq
        exact Subtype.ext (Prod.ext (hp1.trans hq1.symm) heq)
      · have hq2 : q.1.2 = k := by tauto
        simp only [hp1, hq1, ↓reduceIte] at heq
        exact (lt_asymm (heq ▸ (hp1 ▸ p.2)) (hq2 ▸ q.2)).elim
      · have hp2 : p.1.2 = k := by tauto
        simp only [hp1, hq1, ↓reduceIte] at heq
        exact (lt_asymm (heq ▸ (hp2 ▸ p.2)) (hq1 ▸ q.2)).elim
      · have hp2 : p.1.2 = k := by tauto
        have hq2 : q.1.2 = k := by tauto
        simp only [hp1, hq1, ↓reduceIte] at heq
        exact Subtype.ext (Prod.ext heq (hp2.trans hq2.symm))
    · intro i hi
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨(i, k), hlt⟩, ?_, ?_⟩
        · simp [s₁, pred]
        · simp [ne_of_lt hlt]
      · refine ⟨⟨(k, i), hgt⟩, ?_, ?_⟩
        · simp [s₁, pred]
        · simp
    · intro p hp
      have hnp : ¬(p.1.1 ≠ k ∧ p.1.2 ≠ k) := (Finset.mem_filter.mp hp).2
      by_cases hp1 : p.1.1 = k
      · have hne2 : p.1.2 ≠ k := ne_of_gt (hp1 ▸ p.2)
        have hnotlt : ¬ p.1.2 < k := not_lt.mpr (le_of_lt (hp1 ▸ p.2))
        simp only [hp1, ↓reduceIte, vdmFactor, hnotlt, Function.update_self,
          Function.update_of_ne hne2]
      · have hp2 : p.1.2 = k := by tauto
        have hlt : p.1.1 < k := hp2 ▸ p.2
        simp only [hp1, ↓reduceIte, vdmFactor, hlt, hp2, Function.update_self,
          Function.update_of_ne hp1]

private lemma blockPolyRaw_update_eq {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) (t : ℝ) :
    blockPolyRaw y (Function.update u k t) =
      blockPolyRest y k u * blockPolySlice y k u t := by
  dsimp only [blockPolyRaw, blockPolyRest, blockPolySlice]
  have hsum : ∑ j : Fin K, (Function.update u k t j) ^ 2 =
      t ^ 2 + ∑ j ∈ Finset.univ.erase k, (u j) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hexp : Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (Function.update u k t j) ^ 2) =
      Real.exp (-(N : ℝ) / 4 * ∑ j ∈ Finset.univ.erase k, (u j) ^ 2) *
        Real.exp (-(N : ℝ) / 4 * t ^ 2) := by
    rw [hsum, mul_add, Real.exp_add]; ring
  have hext : (∏ j : Fin K, ∏ r : BlockExt N a K,
      if r.1.val < a then Function.update u k t j - y r else y r - Function.update u k t j) =
      (∏ j ∈ Finset.univ.erase k, ∏ r : BlockExt N a K,
        if r.1.val < a then u j - y r else y r - u j) *
      ∏ r : BlockExt N a K, extCoordFactor y t r := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [extCoordFactor]
  rw [hexp, vdm_split k u t, hext]
  ring

private lemma hasDerivAt_blockPolySlice {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) (t : ℝ) :
    HasDerivAt (blockPolySlice y k u) (blockPolySliceDeriv y k u t) t := by
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(N : ℝ) / 4 * s ^ 2))
      ((-(N : ℝ) / 2 * t) * Real.exp (-(N : ℝ) / 4 * t ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(N : ℝ) / 4 * s ^ 2) (-(N : ℝ) / 2 * t) t :=
      (((hasDerivAt_pow 2 t).const_mul (-(N : ℝ) / 4)).congr_deriv (by ring))
    exact (h1.exp).congr_deriv (by ring)
  have hd_vdm : HasDerivAt (fun s : ℝ ↦ ∏ i ∈ Finset.univ.erase k, vdmFactor k u s i)
      (∑ i ∈ Finset.univ.erase k,
        (∏ j ∈ (Finset.univ.erase k).erase i, vdmFactor k u t j) *
          (if i < k then (1 : ℝ) else -1)) t := by
    have hfac : ∀ i ∈ Finset.univ.erase k,
        HasDerivAt (fun s : ℝ ↦ vdmFactor k u s i) (if i < k then (1 : ℝ) else -1) t := by
      intro i _
      dsimp only [vdmFactor]
      split_ifs
      · exact (hasDerivAt_id' t).sub_const (u i)
      · exact ((hasDerivAt_const t (u i)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
    simpa [smul_eq_mul, mul_comm] using HasDerivAt.fun_finsetProd hfac
  have hd_ext : HasDerivAt (fun s : ℝ ↦ ∏ r : BlockExt N a K, extCoordFactor y s r)
      (∑ r : BlockExt N a K,
        (∏ q ∈ Finset.univ.erase r, extCoordFactor y t q) *
          (if r.1.val < a then (1 : ℝ) else -1)) t := by
    have hfac : ∀ r ∈ (Finset.univ : Finset (BlockExt N a K)),
        HasDerivAt (fun s : ℝ ↦ extCoordFactor y s r)
          (if r.1.val < a then (1 : ℝ) else -1) t := by
      intro r _
      dsimp only [extCoordFactor]
      split_ifs
      · exact (hasDerivAt_id' t).sub_const (y r)
      · exact ((hasDerivAt_const t (y r)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
    simpa [smul_eq_mul, mul_comm] using HasDerivAt.fun_finsetProd hfac
  have h1 := (hd_exp.fun_mul hd_vdm).fun_mul hd_ext
  have hfn : blockPolySlice y k u = fun s : ℝ ↦
      Real.exp (-(N : ℝ) / 4 * s ^ 2) *
        (∏ i ∈ Finset.univ.erase k, vdmFactor k u s i) *
        ∏ r : BlockExt N a K, extCoordFactor y s r :=
    funext fun s ↦ blockPolySlice_def y k u s
  rw [hfn]
  refine h1.congr_deriv ?_
  rw [blockPolySliceDeriv_def, blockPolySlice_def]
  ring

/-- Global 1D derivative of `t ↦ blockPolyRaw y (update u k t)`. -/
theorem hasDerivAt_blockPolyRaw_update {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K)
    (u : Fin K → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ blockPolyRaw y (Function.update u k s))
      (blockPolyDerivCoord y k (Function.update u k t)) t := by
  have heq : (fun s : ℝ ↦ blockPolyRaw y (Function.update u k s)) =
      fun s ↦ blockPolyRest y k u * blockPolySlice y k u s :=
    funext fun s ↦ blockPolyRaw_update_eq y k u s
  rw [heq]
  have hd := (hasDerivAt_blockPolySlice y k u t).const_mul (blockPolyRest y k u)
  refine hd.congr_deriv ?_
  rw [blockPolyDerivCoord_def, Function.update_self]
  congr 1
  · dsimp only [blockPolyRest]
    congr 1
    · congr 1
      · congr 1; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
    · refine Finset.prod_congr rfl fun j hj ↦ Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · have hv_eq : ∀ i ∈ Finset.univ.erase k,
        vdmFactor k (Function.update u k t) t i = vdmFactor k u t i := fun i hi ↦ by
      dsimp only [vdmFactor]
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    dsimp only [blockPolySliceDeriv, blockPolySlice]
    have hp1 : ∏ i ∈ Finset.univ.erase k, vdmFactor k (Function.update u k t) t i =
        ∏ i ∈ Finset.univ.erase k, vdmFactor k u t i := Finset.prod_congr rfl hv_eq
    have hs1 : (∑ i ∈ Finset.univ.erase k,
        (∏ j ∈ (Finset.univ.erase k).erase i, vdmFactor k (Function.update u k t) t j) *
          (if i < k then (1 : ℝ) else -1)) =
        ∑ i ∈ Finset.univ.erase k,
          (∏ j ∈ (Finset.univ.erase k).erase i, vdmFactor k u t j) *
            (if i < k then (1 : ℝ) else -1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ hv_eq j (Finset.mem_of_mem_erase hj)
    rw [hp1, hs1]

/-- `blockPolyDerivCoord y k` is globally continuous on `Fin K → ℝ`. -/
theorem continuous_blockPolyDerivCoord {N a K : ℕ} (y : BlockExt N a K → ℝ) (k : Fin K) :
    Continuous (blockPolyDerivCoord y k) := by
  have heq_f : blockPolyDerivCoord y k =
      fun u ↦ blockPolyRest y k u * blockPolySliceDeriv y k u (u k) :=
    funext fun u ↦ blockPolyDerivCoord_def y k u
  rw [heq_f]
  have hv_cont : ∀ i : Fin K,
      Continuous (fun u : Fin K → ℝ ↦ vdmFactor k u (u k) i) := fun i ↦ by
    have : (fun u : Fin K → ℝ ↦ vdmFactor k u (u k) i) =
        fun u ↦ if i < k then u k - u i else u i - u k := funext fun u ↦ vdmFactor_def k u (u k) i
    rw [this]; split_ifs
    · exact (continuous_apply k).sub (continuous_apply i)
    · exact (continuous_apply i).sub (continuous_apply k)
  have he_cont : ∀ r : BlockExt N a K,
      Continuous (fun u : Fin K → ℝ ↦ extCoordFactor y (u k) r) := fun r ↦ by
    have : (fun u : Fin K → ℝ ↦ extCoordFactor y (u k) r) =
        fun u ↦ if r.1.val < a then u k - y r else y r - u k :=
      funext fun u ↦ extCoordFactor_def y (u k) r
    rw [this]; split_ifs
    · exact (continuous_apply k).sub (continuous_const (y := y r))
    · exact (continuous_const (y := y r)).sub (continuous_apply k)
  have hrest : Continuous (blockPolyRest y k) := by
    have : blockPolyRest y k = fun u ↦
        Real.exp (-(N : ℝ) / 4 * ∑ j ∈ Finset.univ.erase k, (u j) ^ 2) *
          (∏ p ∈ Finset.univ.filter (fun p : {ij : Fin K × Fin K // ij.1 < ij.2} ↦
            p.1.1 ≠ k ∧ p.1.2 ≠ k), (u p.1.2 - u p.1.1)) *
          ∏ j ∈ Finset.univ.erase k, ∏ r : BlockExt N a K,
            if r.1.val < a then u j - y r else y r - u j :=
      funext fun u ↦ blockPolyRest_def y k u
    rw [this]
    refine ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).pow 2))).mul
      (continuous_finset_prod_real_aux _ fun p _ ↦
        (continuous_apply p.1.2).sub (continuous_apply p.1.1))).mul
      (continuous_finset_prod_real_aux _ fun j _ ↦
        continuous_finset_prod_real_aux _ fun r _ ↦ by
          split_ifs
          · exact (continuous_apply j).sub (continuous_const (y := y r))
          · exact (continuous_const (y := y r)).sub (continuous_apply j))
  have hexpk : Continuous (fun u : Fin K → ℝ ↦ Real.exp (-(N : ℝ) / 4 * (u k) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_apply k).pow 2))
  have hvp : Continuous (fun u : Fin K → ℝ ↦
      ∏ i ∈ Finset.univ.erase k, vdmFactor k u (u k) i) :=
    continuous_finset_prod_real_aux _ fun i _ ↦ hv_cont i
  have hep : Continuous (fun u : Fin K → ℝ ↦
      ∏ r : BlockExt N a K, extCoordFactor y (u k) r) :=
    continuous_finset_prod_real_aux _ fun r _ ↦ he_cont r
  have hsd : Continuous (fun u : Fin K → ℝ ↦ blockPolySliceDeriv y k u (u k)) := by
    have : (fun u : Fin K → ℝ ↦ blockPolySliceDeriv y k u (u k)) = fun u ↦
        (-(N : ℝ) / 2 * u k) * (Real.exp (-(N : ℝ) / 4 * (u k) ^ 2) *
          (∏ i ∈ Finset.univ.erase k, vdmFactor k u (u k) i) *
          ∏ r : BlockExt N a K, extCoordFactor y (u k) r) +
        Real.exp (-(N : ℝ) / 4 * (u k) ^ 2) *
          (∑ i ∈ Finset.univ.erase k,
            (∏ j ∈ (Finset.univ.erase k).erase i, vdmFactor k u (u k) j) *
              (if i < k then (1 : ℝ) else -1)) *
          (∏ r : BlockExt N a K, extCoordFactor y (u k) r) +
        Real.exp (-(N : ℝ) / 4 * (u k) ^ 2) *
          (∏ i ∈ Finset.univ.erase k, vdmFactor k u (u k) i) *
          ∑ r : BlockExt N a K,
            (∏ q ∈ Finset.univ.erase r, extCoordFactor y (u k) q) *
              (if r.1.val < a then (1 : ℝ) else -1) :=
      funext fun u ↦ by rw [blockPolySliceDeriv_def, blockPolySlice_def]
    rw [this]
    refine (((continuous_const.mul (continuous_apply k)).mul ((hexpk.mul hvp).mul hep)).add ?_).add
      ?_
    · refine (hexpk.mul (continuous_finsetSum _ fun i _ ↦
        (continuous_finset_prod_real_aux _ fun j _ ↦ hv_cont j).mul continuous_const)).mul hep
    · refine (hexpk.mul hvp).mul (continuous_finsetSum _ fun r _ ↦
        (continuous_finset_prod_real_aux _ fun q _ ↦ he_cont q).mul continuous_const)
  exact hrest.mul hsd

/-- Inside `blockChamber`, `blockPolyDerivCoord y k u = blockScore0 y u k * condBlockWeightReal`. -/
theorem blockPolyDerivCoord_eq_score0_mul {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) (k : Fin K) :
    blockPolyDerivCoord y k u = blockScore0 y u k * condBlockWeightReal ha hN y u := by
  have hcw : condBlockWeightReal ha hN y u = blockPolyRest y k u * blockPolySlice y k u (u k) := by
    rw [condBlockWeightReal_eq_blockPolyRaw, Set.indicator_of_mem hu]
    simpa [Function.update_eq_self] using blockPolyRaw_update_eq y k u (u k)
  rw [hcw, blockPolyDerivCoord_def]
  have hslice : blockPolySliceDeriv y k u (u k) =
      blockScore0 y u k * blockPolySlice y k u (u k) := by
    dsimp only [blockPolySliceDeriv, blockPolySlice, blockScore0]
    set V := ∏ i ∈ Finset.univ.erase k, vdmFactor k u (u k) i
    set X := ∏ r : BlockExt N a K, extCoordFactor y (u k) r
    have hv_sum : (∑ i ∈ Finset.univ.erase k,
        (∏ j ∈ (Finset.univ.erase k).erase i, vdmFactor k u (u k) j) *
          (if i < k then (1 : ℝ) else -1)) =
        (∑ i ∈ Finset.univ.erase k, 1 / (u k - u i)) * V := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : u k - u i ≠ 0 := blockChamber_sub_ne_zero ha hN hu (Finset.ne_of_mem_erase hi)
      have hmul : V = vdmFactor k u (u k) i *
          ∏ j ∈ (Finset.univ.erase k).erase i, vdmFactor k u (u k) j :=
        (Finset.mul_prod_erase _ _ hi).symm
      rw [hmul]
      dsimp only [vdmFactor]
      split_ifs
      · field_simp [hne]
      · field_simp [hne]; ring
    have hx_sum : (∑ r : BlockExt N a K,
        (∏ q ∈ Finset.univ.erase r, extCoordFactor y (u k) q) *
          (if r.1.val < a then (1 : ℝ) else -1)) =
        (∑ r : BlockExt N a K, 1 / (u k - y r)) * X := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hne : u k - y r ≠ 0 := blockChamber_ext_sub_ne_zero ha hN hy hu k r
      have hmul : X = extCoordFactor y (u k) r *
          ∏ q ∈ Finset.univ.erase r, extCoordFactor y (u k) q :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ r)).symm
      rw [hmul]
      dsimp only [extCoordFactor]
      split_ifs
      · field_simp [hne]
      · field_simp [hne]; ring
    rw [hv_sum, hx_sum]; ring
  rw [hslice]; ring

/-! ### 4. Measurability and `IntegrableOn` against `wallBlockWeight` -/

/-- `blockScore0 y · j` is measurable on `Fin K → ℝ`. -/
theorem measurable_blockScore0 {N a K : ℕ} (y : BlockExt N a K → ℝ) (j : Fin K) :
    Measurable (fun u : Fin K → ℝ ↦ blockScore0 y u j) := by
  have heq : (fun u : Fin K → ℝ ↦ blockScore0 y u j) = fun u ↦
      -(N : ℝ) / 2 * u j +
        (∑ i ∈ Finset.univ.erase j, 1 / (u j - u i)) +
        ∑ r : BlockExt N a K, 1 / (u j - y r) := funext fun u ↦ blockScore0_def y u j
  rw [heq]
  refine ((measurable_const.mul (measurable_pi_apply j)).add ?_).add ?_
  · exact Finset.measurable_sum _ fun i _ ↦
      measurable_const.div ((measurable_pi_apply j).sub (measurable_pi_apply i))
  · exact Finset.measurable_sum _ fun r _ ↦
      measurable_const.div ((measurable_pi_apply j).sub (measurable_const (a := y r)))

/-- `wallPhiDeriv` is measurable on `ℝ`. -/
theorem measurable_wallPhiDeriv : Measurable wallPhiDeriv := by
  have heq : wallPhiDeriv = fun v ↦
      if |v| ≤ 1 / 2 then 0
      else if |v| < 1 then
        (if 0 ≤ v then (1 : ℝ) else -1) *
          (4 * (|v| - 1 / 2) ^ 3 / (1 - |v|) + (|v| - 1 / 2) ^ 4 / (1 - |v|) ^ 2)
      else 0 := funext wallPhiDeriv_def
  rw [heq]
  have hm1 : MeasurableSet {v : ℝ | |v| ≤ 1 / 2} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hm2 : MeasurableSet {v : ℝ | |v| < 1} :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hm3 : MeasurableSet {v : ℝ | (0 : ℝ) ≤ v} :=
    (isClosed_le continuous_const continuous_id).measurableSet
  refine Measurable.ite hm1 measurable_const (Measurable.ite hm2 ?_ measurable_const)
  refine (Measurable.ite hm3 measurable_const measurable_const).mul ?_
  have habs : Measurable (fun v : ℝ ↦ |v|) := continuous_abs.measurable
  exact ((measurable_const.mul ((habs.sub measurable_const).pow_const 3)).div
      (measurable_const.sub habs)).add
    (((habs.sub measurable_const).pow_const 4).div ((measurable_const.sub habs).pow_const 2))

/-- `blockScoreWall h Δ₀ · j` is measurable on `Fin K → ℝ`. -/
theorem measurable_blockScoreWall {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (j : Fin K) :
    Measurable (fun u : Fin K → ℝ ↦ blockScoreWall h Δ₀ u j) := by
  have heq : (fun u : Fin K → ℝ ↦ blockScoreWall h Δ₀ u j) = fun u ↦
      -(1 / Δ₀) * wallPhiDeriv ((u j - classicalIncLoc N (blockIdx h j)) / Δ₀) :=
    funext fun u ↦ blockScoreWall_def h Δ₀ u j
  rw [heq]
  have hlin : Measurable (fun u : Fin K → ℝ ↦
      (u j - classicalIncLoc N (blockIdx h j)) / Δ₀) :=
    (((continuous_sub_right (classicalIncLoc N (blockIdx h j))).comp
      (continuous_apply j)).div_const Δ₀).measurable
  exact measurable_const.mul (measurable_wallPhiDeriv.comp hlin)

/-- Product cancellation identity expressing `blockScoreWall * wallFactor` via `wallExpDeriv`. -/
theorem wallScore_mul_wallFactor_eq {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    (u : Fin K → ℝ) (j : Fin K) :
    blockScoreWall h Δ₀ u j * wallFactor h Δ₀ u =
      (1 / Δ₀) * wallExpDeriv ((u j - classicalIncLoc N (blockIdx h j)) / Δ₀) *
        ∏ i ∈ Finset.univ.erase j,
          wallExp ((u i - classicalIncLoc N (blockIdx h i)) / Δ₀) := by
  rw [blockScoreWall_def, wallFactor_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  set v := (u j - classicalIncLoc N (blockIdx h j)) / Δ₀
  have h1 : -(wallPhiDeriv v) * wallExp v = wallExpDeriv v := by
    rw [wallExp_def, wallExpDeriv_def]
    by_cases hv : |v| < 1
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte, mul_zero]
  calc -(1 / Δ₀) * wallPhiDeriv v * (wallExp v *
        ∏ i ∈ Finset.univ.erase j,
          wallExp ((u i - classicalIncLoc N (blockIdx h i)) / Δ₀))
      = (1 / Δ₀) * (-(wallPhiDeriv v) * wallExp v) *
          ∏ i ∈ Finset.univ.erase j,
            wallExp ((u i - classicalIncLoc N (blockIdx h i)) / Δ₀) := by ring
    _ = (1 / Δ₀) * wallExpDeriv v *
          ∏ i ∈ Finset.univ.erase j,
            wallExp ((u i - classicalIncLoc N (blockIdx h i)) / Δ₀) := by rw [h1]

/-- `blockScore0 * wallBlockWeight` is `IntegrableOn` `closedBox K yL yR`. -/
theorem integrableOn_blockScore0_mul_wallBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (Δ₀ : ℝ) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) (j : Fin K) :
    IntegrableOn (fun u ↦ blockScore0 y u j * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  set Ω := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  have heq : (fun u ↦ blockScore0 y u j * wallBlockWeight ha hN Δ₀ y u) =
      Ω.indicator (fun u ↦ blockPolyDerivCoord y j u * wallFactor (le_of_lt hN) Δ₀ u) := by
    funext u
    rw [wallBlockWeight_def]
    by_cases hu : u ∈ Ω
    · rw [Set.indicator_of_mem hu, ← mul_assoc, blockPolyDerivCoord_eq_score0_mul ha hN hy hu j]
    · rw [Set.indicator_of_notMem hu, condBlockWeightReal_of_not_mem ha hN hu, zero_mul, mul_zero]
  rw [heq]
  have hc : Continuous (fun u ↦ blockPolyDerivCoord y j u * wallFactor (le_of_lt hN) Δ₀ u) :=
    (continuous_blockPolyDerivCoord y j).mul (continuous_wallFactor (le_of_lt hN) Δ₀)
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox K _ _)).indicator
    (isOpen_blockChamber K _ _).measurableSet

/-- Single-coordinate integrability of `φ(u_j) * blockScoreWall * wallBlockWeight`. -/
theorem integrableOn_mul_blockScoreWall_mul_wallBlockWeight {N a K : ℕ} (ha : 1 ≤ a)
    (hN : a + K < N) {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) {φ : ℝ → ℝ} (hφ_m : Measurable φ)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (j : Fin K)
    (hφ_bd : ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ → |φ t| ≤ M₀) :
    IntegrableOn (fun u ↦ φ (u j) *
        (blockScoreWall (le_of_lt hN) Δ₀ u j * wallBlockWeight ha hN Δ₀ y u))
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  obtain ⟨C_wall, _, hCw_bd⟩ := exists_bound_abs_wallExpDeriv
  have hcw_int : IntegrableOn (condBlockWeightReal ha hN y)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :=
    (continuous_condBlockWeightReal ha hN y).continuousOn.integrableOn_compact
      (isCompact_closedBox K _ _)
  have hmeas : Measurable (fun u : Fin K → ℝ ↦ φ (u j) *
      (blockScoreWall (le_of_lt hN) Δ₀ u j * wallBlockWeight ha hN Δ₀ y u)) :=
    (hφ_m.comp (measurable_pi_apply j)).mul
      ((measurable_blockScoreWall (le_of_lt hN) Δ₀ j).mul
        (continuous_wallBlockWeight ha hN Δ₀ y).measurable)
  refine Integrable.mono' (hcw_int.const_mul (M₀ * ((1 / Δ₀) * C_wall)))
    hmeas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have hrew : blockScoreWall (le_of_lt hN) Δ₀ u j * wallBlockWeight ha hN Δ₀ y u =
      condBlockWeightReal ha hN y u *
        (blockScoreWall (le_of_lt hN) Δ₀ u j * wallFactor (le_of_lt hN) Δ₀ u) := by
    rw [wallBlockWeight_def]; ring
  rw [hrew, wallScore_mul_wallFactor_eq (le_of_lt hN) Δ₀ u j]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (condBlockWeightReal_nonneg ha hN hy u)]
  set v := (u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀
  by_cases hv : |v| < 1
  · have hlt : |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ := by
      rwa [abs_div, abs_of_pos hΔ, div_lt_one hΔ] at hv
    have hprod_le : ∏ i ∈ Finset.univ.erase j,
        wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ wallExp_nonneg _) (fun _ _ ↦ wallExp_le_one _)
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j,
        wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) :=
      Finset.prod_nonneg fun _ _ ↦ wallExp_nonneg _
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hΔ), abs_of_nonneg hprod_nn]
    have h1 : (1 / Δ₀) * |wallExpDeriv v| * ∏ i ∈ Finset.univ.erase j,
        wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) ≤
        (1 / Δ₀) * C_wall := by
      calc _ ≤ (1 / Δ₀) * C_wall * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hCw_bd v) (by positivity)) hprod_le hprod_nn
              (by positivity)
        _ = (1 / Δ₀) * C_wall := mul_one _
    have hcw_nn := condBlockWeightReal_nonneg ha hN hy u
    have h2 : |φ (u j)| * (condBlockWeightReal ha hN y u *
        ((1 / Δ₀) * |wallExpDeriv v| * ∏ i ∈ Finset.univ.erase j,
          wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀))) ≤
        M₀ * (condBlockWeightReal ha hN y u * ((1 / Δ₀) * C_wall)) :=
      mul_le_mul (hφ_bd (u j) hlt)
        (mul_le_mul_of_nonneg_left h1 hcw_nn)
        (by positivity) hM₀
    linarith [show M₀ * (condBlockWeightReal ha hN y u * ((1 / Δ₀) * C_wall)) =
        M₀ * ((1 / Δ₀) * C_wall) * condBlockWeightReal ha hN y u by ring]
  · rw [wallExpDeriv_def]; simp only [hv, ↓reduceIte, mul_zero, zero_mul, abs_zero]
    have hcw_nn := condBlockWeightReal_nonneg ha hN hy u
    positivity

/-- `blockDiv0 * wallBlockWeight` is `IntegrableOn` `closedBox K yL yR`. -/
theorem integrableOn_blockDiv0_mul_wallBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {φ φ' : ℝ → ℝ} (hφ_m : Measurable φ) (hφ'_m : Measurable φ')
    {M₀ M₁ : ℝ} (_hM₀ : 0 ≤ M₀) (_hM₁ : 0 ≤ M₁)
    (hφ_bd : ∀ j : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ → |φ t| ≤ M₀)
    (hφ'_bd : ∀ j : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ → |φ' t| ≤ M₁) :
    IntegrableOn (fun u ↦ blockDiv0 y φ φ' u * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  have hsum : (fun u ↦ blockDiv0 y φ φ' u * wallBlockWeight ha hN Δ₀ y u) =
      fun u ↦ ∑ j : Fin K, (φ' (u j) * wallBlockWeight ha hN Δ₀ y u +
        φ (u j) * (blockScore0 y u j * wallBlockWeight ha hN Δ₀ y u)) := by
    funext u; rw [blockDiv0_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  refine integrable_finsetSum _ fun j _ ↦ Integrable.add ?_ ?_
  · have hwc : IntegrableOn (wallBlockWeight ha hN Δ₀ y)
        (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :=
      (continuous_wallBlockWeight ha hN Δ₀ y).continuousOn.integrableOn_compact
        (isCompact_closedBox K _ _)
    refine Integrable.mono' (hwc.const_mul M₁)
      ((hφ'_m.comp (measurable_pi_apply j)).mul
        (continuous_wallBlockWeight ha hN Δ₀ y).measurable).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u)]
    by_cases hu : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
    · exact mul_le_mul_of_nonneg_right (hφ'_bd j (u j) ((rigidBlockBox_def _ _ _ _ _ ▸ hu) j))
        (wallBlockWeight_nonneg ha hN Δ₀ hy u)
    · rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hu, mul_zero, mul_zero, mul_zero]
  · have hsc := integrableOn_blockScore0_mul_wallBlockWeight ha hN Δ₀ hy j
    refine Integrable.mono' (hsc.norm.const_mul M₀)
      ((hφ_m.comp (measurable_pi_apply j)).mul
        ((measurable_blockScore0 y j).mul
          (continuous_wallBlockWeight ha hN Δ₀ y).measurable)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    by_cases hu : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
    · exact mul_le_mul_of_nonneg_right (hφ_bd j (u j) ((rigidBlockBox_def _ _ _ _ _ ▸ hu) j))
        (abs_nonneg _)
    · simp [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hu]

/-- `blockDivWall * wallBlockWeight` is `IntegrableOn` `closedBox K yL yR`. -/
theorem integrableOn_blockDivWall_mul_wallBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {φ : ℝ → ℝ} (hφ_m : Measurable φ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hφ_bd : ∀ j : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ → |φ t| ≤ M₀) :
    IntegrableOn (fun u ↦ blockDivWall (le_of_lt hN) Δ₀ φ u * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  have hsum : (fun u ↦ blockDivWall (le_of_lt hN) Δ₀ φ u * wallBlockWeight ha hN Δ₀ y u) =
      fun u ↦ ∑ j : Fin K, φ (u j) *
        (blockScoreWall (le_of_lt hN) Δ₀ u j * wallBlockWeight ha hN Δ₀ y u) := by
    funext u; rw [blockDivWall_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact integrable_finsetSum _ fun j _ ↦
    integrableOn_mul_blockScoreWall_mul_wallBlockWeight ha hN hΔ hy hφ_m hM₀ j (hφ_bd j)

/-- `blockDivRig * wallBlockWeight` is `IntegrableOn` `closedBox K yL yR`. -/
theorem integrableOn_blockDivRig_mul_wallBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {φ φ' : ℝ → ℝ} (hφ_m : Measurable φ) (hφ'_m : Measurable φ')
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hφ_bd : ∀ j : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ → |φ t| ≤ M₀)
    (hφ'_bd : ∀ j : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ → |φ' t| ≤ M₁) :
    IntegrableOn
      (fun u ↦ blockDivRig (le_of_lt hN) Δ₀ y φ φ' u * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) := by
  have heq : (fun u ↦ blockDivRig (le_of_lt hN) Δ₀ y φ φ' u *
      wallBlockWeight ha hN Δ₀ y u) =
      fun u ↦ blockDiv0 y φ φ' u * wallBlockWeight ha hN Δ₀ y u +
        blockDivWall (le_of_lt hN) Δ₀ φ u * wallBlockWeight ha hN Δ₀ y u := by
    funext u; rw [blockDivRig_def, add_mul]
  rw [heq]
  exact (integrableOn_blockDiv0_mul_wallBlockWeight ha hN hΔ hy hφ_m hφ'_m
      hM₀ hM₁ hφ_bd hφ'_bd).add
    (integrableOn_blockDivWall_mul_wallBlockWeight ha hN hΔ hy hφ_m hM₀ hφ_bd)

/-! ### 5. Partial derivatives of `extForce`, `-blockDiv0`, `-blockDivWall`, `-blockDivRig` -/

/-- Exact coordinatewise partial derivative of `extForce`:
`∂_k (extForce y y' s u) = ∑_r (y' r - y r) / (u k - extInterp y y' s r)^2`. -/
theorem hasDerivAt_extForce_coord {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y y' : BlockExt N a K → ℝ} {s : ℝ} (hs : extInterp y y' s ∈ extWeylChamber N a K)
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (extInterp y y' s (blockLeftIdx ha hN))
      (extInterp y y' s (blockRightIdx hN)))
    (k : Fin K) :
    HasDerivAt (fun t : ℝ ↦ extForce y y' s (Function.update u k t))
      (∑ r : BlockExt N a K, (y' r - y r) / (u k - extInterp y y' s r) ^ 2) (u k) := by
  have heq : (fun t : ℝ ↦ extForce y y' s (Function.update u k t)) =
      fun t ↦ -(∑ j : Fin K, ∑ r : BlockExt N a K,
        (y' r - y r) / (Function.update u k t j - extInterp y y' s r)) :=
    funext fun t ↦ extForce_def y y' s (Function.update u k t)
  rw [heq]
  have hd_each : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun t : ℝ ↦ ∑ r : BlockExt N a K,
          (y' r - y r) / (Function.update u k t j - extInterp y y' s r))
        (if j = k then -∑ r : BlockExt N a K, (y' r - y r) / (u k - extInterp y y' s r) ^ 2
          else 0) (u k) := by
    intro j _
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Function.update_self]
      have hd_r : ∀ r ∈ (Finset.univ : Finset (BlockExt N a K)),
          HasDerivAt (fun t : ℝ ↦ (y' r - y r) / (t - extInterp y y' s r))
            (-((y' r - y r) / (u j - extInterp y y' s r) ^ 2)) (u j) := by
        intro r _
        have hne := blockChamber_ext_sub_ne_zero ha hN hs hu j r
        exact ((hasDerivAt_const (u j) (y' r - y r)).fun_div
          ((hasDerivAt_id' (u j)).sub_const _) hne).congr_deriv (by ring)
      simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum hd_r
    · simp only [hjk, ↓reduceIte, Function.update_of_ne hjk]
      exact hasDerivAt_const _ _
  have hsum := (HasDerivAt.fun_sum hd_each).fun_neg
  refine hsum.congr_deriv ?_
  simp

/-- Exact coordinatewise partial derivative of `-blockDiv0`:
`∂_k (-blockDiv0 y φ φ' u) = discreteOp0 y φ φ' φ'' u k`. -/
theorem hasDerivAt_neg_blockDiv0_coord {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    {φ φ' φ'' : ℝ → ℝ} (k : Fin K)
    (hφ : HasDerivAt φ (φ' (u k)) (u k)) (hφ' : HasDerivAt φ' (φ'' (u k)) (u k)) :
    HasDerivAt (fun t : ℝ ↦ -blockDiv0 y φ φ' (Function.update u k t))
      (discreteOp0 y φ φ' φ'' u k) (u k) := by
  have heq : (fun t : ℝ ↦ blockDiv0 y φ φ' (Function.update u k t)) =
      fun t ↦ (φ' t - (N : ℝ) / 2 * t * φ t +
        (∑ i ∈ Finset.univ.erase k, φ t / (t - u i)) +
        (∑ r : BlockExt N a K, φ t / (t - y r))) +
        (∑ j ∈ Finset.univ.erase k,
          (φ' (u j) + φ (u j) * (-(N : ℝ) / 2 * u j +
            (∑ i ∈ (Finset.univ.erase j).erase k, 1 / (u j - u i)) +
            1 / (u j - t) +
            ∑ r : BlockExt N a K, 1 / (u j - y r)))) := by
    funext t
    rw [blockDiv0_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · rw [Function.update_self, blockScore0_def, Function.update_self]
      have hs : (∑ i ∈ Finset.univ.erase k, 1 / (t - Function.update u k t i)) =
          ∑ i ∈ Finset.univ.erase k, 1 / (t - u i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hs, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp_rw [mul_one_div]
      ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne hjk, blockScore0_def, Function.update_of_ne hjk]
      congr 1; congr 1; congr 1
      have hk_mem : k ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
      rw [← Finset.add_sum_erase _ _ hk_mem, Function.update_self]
      have hrest : (∑ i ∈ (Finset.univ.erase j).erase k, 1 / (u j - Function.update u k t i)) =
          ∑ i ∈ (Finset.univ.erase j).erase k, 1 / (u j - u i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]; ring
  have hd_term1 : HasDerivAt (fun t : ℝ ↦ φ' t - (N : ℝ) / 2 * t * φ t)
      (φ'' (u k) - (N : ℝ) / 2 * φ (u k) - (N : ℝ) / 2 * u k * φ' (u k)) (u k) := by
    have hmul := ((hasDerivAt_id' (u k)).const_mul ((N : ℝ) / 2)).fun_mul hφ
    exact (hφ'.fun_sub hmul).congr_deriv (by ring)
  have hd_term2 : HasDerivAt (fun t : ℝ ↦ ∑ i ∈ Finset.univ.erase k, φ t / (t - u i))
      (∑ i ∈ Finset.univ.erase k,
        (φ' (u k) / (u k - u i) - φ (u k) / (u k - u i) ^ 2)) (u k) := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    have hne := blockChamber_sub_ne_zero ha hN hu (Finset.ne_of_mem_erase hi)
    exact (hφ.fun_div ((hasDerivAt_id' (u k)).sub_const (u i)) hne).congr_deriv (by
      field_simp [hne])
  have hd_term3 : HasDerivAt (fun t : ℝ ↦ ∑ r : BlockExt N a K, φ t / (t - y r))
      (∑ r : BlockExt N a K,
        (φ' (u k) / (u k - y r) - φ (u k) / (u k - y r) ^ 2)) (u k) := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    have hne := blockChamber_ext_sub_ne_zero ha hN hy hu k r
    exact (hφ.fun_div ((hasDerivAt_id' (u k)).sub_const (y r)) hne).congr_deriv (by
      field_simp [hne])
  have hd_term4 : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.univ.erase k,
        (φ' (u j) + φ (u j) * (-(N : ℝ) / 2 * u j +
          (∑ i ∈ (Finset.univ.erase j).erase k, 1 / (u j - u i)) +
          1 / (u j - t) +
          ∑ r : BlockExt N a K, 1 / (u j - y r))))
      (∑ j ∈ Finset.univ.erase k, φ (u j) / (u k - u j) ^ 2) (u k) := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hne : u j - u k ≠ 0 := blockChamber_sub_ne_zero ha hN hu hjk.symm
    have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / (u j - t)) (1 / (u k - u j) ^ 2) (u k) := by
      have hd_sub : HasDerivAt (fun t : ℝ ↦ u j - t) (-1) (u k) := by
        simpa using (hasDerivAt_const (u k) (u j)).fun_sub (hasDerivAt_id' (u k))
      refine ((hasDerivAt_const (u k) (1 : ℝ)).fun_div hd_sub hne).congr_deriv ?_
      have hsq : (u j - u k) ^ 2 = (u k - u j) ^ 2 := by ring
      rw [hsq]; ring
    have hd_in := ((hasDerivAt_const (u k)
      (-(N : ℝ) / 2 * u j +
        ∑ i ∈ (Finset.univ.erase j).erase k, 1 / (u j - u i))).fun_add hd_inv).add_const
      (∑ r : BlockExt N a K, 1 / (u j - y r))
    exact ((hasDerivAt_const (u k) (φ' (u j))).fun_add
      (hd_in.const_mul (φ (u j)))).congr_deriv (by ring)
  have htot := (((hd_term1.fun_add hd_term2).fun_add hd_term3).fun_add hd_term4).fun_neg
  have heq_neg : (fun t : ℝ ↦ -blockDiv0 y φ φ' (Function.update u k t)) =
      fun t ↦ -((φ' t - (N : ℝ) / 2 * t * φ t +
        (∑ i ∈ Finset.univ.erase k, φ t / (t - u i)) +
        (∑ r : BlockExt N a K, φ t / (t - y r))) +
        (∑ j ∈ Finset.univ.erase k,
          (φ' (u j) + φ (u j) * (-(N : ℝ) / 2 * u j +
            (∑ i ∈ (Finset.univ.erase j).erase k, 1 / (u j - u i)) +
            1 / (u j - t) +
            ∑ r : BlockExt N a K, 1 / (u j - y r))))) :=
    funext fun t ↦ congrArg Neg.neg (congrFun heq t)
  rw [heq_neg]
  refine htot.congr_deriv ?_
  rw [discreteOp0_def]
  have hs1 : ∑ i ∈ Finset.univ.erase k, (φ' (u k) / (u k - u i) - φ (u k) / (u k - u i) ^ 2) =
      φ' (u k) * (∑ i ∈ Finset.univ.erase k, 1 / (u k - u i)) -
        ∑ i ∈ Finset.univ.erase k, φ (u k) / (u k - u i) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [mul_one_div]
  have hs2 : ∑ r : BlockExt N a K, (φ' (u k) / (u k - y r) - φ (u k) / (u k - y r) ^ 2) =
      φ' (u k) * (∑ r : BlockExt N a K, 1 / (u k - y r)) -
        ∑ r : BlockExt N a K, φ (u k) / (u k - y r) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [mul_one_div]
  have hs3 : ∑ j ∈ Finset.univ.erase k, (φ (u k) - φ (u j)) / (u k - u j) ^ 2 =
      (∑ j ∈ Finset.univ.erase k, φ (u k) / (u k - u j) ^ 2) -
        ∑ j ∈ Finset.univ.erase k, φ (u j) / (u k - u j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ sub_div _ _ _
  rw [hs1, hs2, hs3]
  ring

/-- Exact coordinatewise partial derivative of `-blockDivWall`:
`∂_k (-blockDivWall φ u)` in terms of `wallPhiDeriv2` and `wallPhiDeriv`. -/
theorem hasDerivAt_neg_blockDivWall_coord {N a K : ℕ} (h : a + K ≤ N) {Δ₀ : ℝ}
    (hΔ : 0 < Δ₀) {u : Fin K → ℝ} (hu : u ∈ rigidBlockBox N a K h Δ₀)
    {φ φ' : ℝ → ℝ} (k : Fin K) (hφ : HasDerivAt φ (φ' (u k)) (u k)) :
    HasDerivAt (fun t : ℝ ↦ -blockDivWall h Δ₀ φ (Function.update u k t))
      ((1 / Δ₀ ^ 2) *
          wallPhiDeriv2 ((u k - classicalIncLoc N (blockIdx h k)) / Δ₀) * φ (u k) +
        (1 / Δ₀) * wallPhiDeriv ((u k - classicalIncLoc N (blockIdx h k)) / Δ₀) *
          φ' (u k))
      (u k) := by
  have heq : (fun t : ℝ ↦ -blockDivWall h Δ₀ φ (Function.update u k t)) =
      fun t ↦ (1 / Δ₀) * φ t *
        wallPhiDeriv ((t - classicalIncLoc N (blockIdx h k)) / Δ₀) +
        ∑ j ∈ Finset.univ.erase k, (1 / Δ₀) * φ (u j) *
          wallPhiDeriv ((u j - classicalIncLoc N (blockIdx h j)) / Δ₀) := by
    funext t
    rw [blockDivWall_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Function.update_self, blockScoreWall_def, Function.update_self, neg_add,
      ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), blockScoreWall_def,
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      ring
  rw [heq]
  set v := (u k - classicalIncLoc N (blockIdx h k)) / Δ₀
  have hv_mem : v ∈ Ioo (-1 : ℝ) 1 := by
    have hlt := (rigidBlockBox_def N a K h Δ₀ ▸ hu) k
    exact abs_lt.mp (by rw [abs_div, abs_of_pos hΔ, div_lt_one hΔ]; exact hlt)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ (t - classicalIncLoc N (blockIdx h k)) / Δ₀)
      (1 / Δ₀) (u k) := by
    simpa using ((hasDerivAt_id' (u k)).sub_const _).div_const Δ₀
  have hd_wd := (hasDerivAt_wallPhiDeriv hv_mem).comp (u k) hd_lin
  have hprod := (hφ.const_mul (1 / Δ₀)).fun_mul hd_wd
  refine (hprod.add_const _).congr_deriv ?_
  dsimp only [v, Function.comp_apply]; ring

/-- Nonnegativity of the wall derivative term when `0 ≤ b_val` and `Δ₀ * |b'_val| ≤ b_val`. -/
theorem wallDerivTerm_nonneg {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {v b_val b'_val : ℝ}
    (_hb : 0 ≤ b_val) (hcompat : Δ₀ * |b'_val| ≤ b_val) :
    0 ≤ (1 / Δ₀ ^ 2) * wallPhiDeriv2 v * b_val + (1 / Δ₀) * wallPhiDeriv v * b'_val := by
  have hw2_nn : 0 ≤ wallPhiDeriv2 v := wallPhiDeriv2_nonneg v
  have habs : |(1 / Δ₀) * wallPhiDeriv v * b'_val| ≤
      (1 / Δ₀ ^ 2) * wallPhiDeriv2 v * b_val := by
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hΔ)]
    calc (1 / Δ₀) * |wallPhiDeriv v| * |b'_val|
        = (1 / Δ₀ ^ 2) * |wallPhiDeriv v| * (Δ₀ * |b'_val|) := by field_simp [hΔ.ne']
      _ ≤ (1 / Δ₀ ^ 2) * wallPhiDeriv2 v * b_val :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (abs_wallPhiDeriv_le_wallPhiDeriv2 v) (by positivity))
            hcompat (by positivity) (by positivity)
  linarith [(abs_le.mp habs).1]

/-- Coordinatewise partial derivative of `-blockDivRig` combining `discreteOp0` and wall term. -/
theorem hasDerivAt_neg_blockDivRig_coord {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {u : Fin K → ℝ} (hu : u ∈ rigidBlockDomain ha hN Δ₀ y)
    {φ φ' φ'' : ℝ → ℝ} (k : Fin K)
    (hφ : HasDerivAt φ (φ' (u k)) (u k)) (hφ' : HasDerivAt φ' (φ'' (u k)) (u k)) :
    HasDerivAt (fun t : ℝ ↦ -blockDivRig (le_of_lt hN) Δ₀ y φ φ' (Function.update u k t))
      (discreteOp0 y φ φ' φ'' u k +
        ((1 / Δ₀ ^ 2) *
          wallPhiDeriv2 ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * φ (u k) +
          (1 / Δ₀) *
            wallPhiDeriv ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) *
              φ' (u k)))
      (u k) := by
  have heq : (fun t : ℝ ↦ -blockDivRig (le_of_lt hN) Δ₀ y φ φ' (Function.update u k t)) =
      fun t ↦ -blockDiv0 y φ φ' (Function.update u k t) +
        -blockDivWall (le_of_lt hN) Δ₀ φ (Function.update u k t) := by
    funext t; rw [blockDivRig_def]; ring
  rw [heq]
  have hu' := rigidBlockDomain_def ha hN Δ₀ y ▸ hu
  exact (hasDerivAt_neg_blockDiv0_coord ha hN hy hu'.1 k hφ hφ').fun_add
    (hasDerivAt_neg_blockDivWall_coord (le_of_lt hN) hΔ hu'.2 k hφ)

/-! ### 6. Coordinatewise monotonicity criterion on `rigidBlockDomain` -/

/-- **Monotonicity criterion on `rigidBlockDomain`**: if `f` has nonnegative coordinatewise
derivatives at every `u ∈ rigidBlockDomain`, then `MonotoneOn f (rigidBlockDomain ...)`.
Proved by stepping one coordinate at a time from index `K - 1` down to `0`, which preserves
both `StrictMono` and the box confinement at every intermediate point. -/
theorem monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg {N a K : ℕ} (ha : 1 ≤ a)
    (hN : a + K < N) {Δ₀ : ℝ} {y : BlockExt N a K → ℝ} {f : (Fin K → ℝ) → ℝ}
    {df : Fin K → (Fin K → ℝ) → ℝ}
    (hderiv : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y, ∀ k : Fin K,
      HasDerivAt (fun t : ℝ ↦ f (Function.update u k t)) (df k u) (u k))
    (hnn : ∀ u ∈ rigidBlockDomain ha hN Δ₀ y, ∀ k : Fin K, 0 ≤ df k u) :
    MonotoneOn f (rigidBlockDomain ha hN Δ₀ y) := by
  intro u hu v hv huv
  have hu' := rigidBlockDomain_def ha hN Δ₀ y ▸ hu
  have hv' := rigidBlockDomain_def ha hN Δ₀ y ▸ hv
  set w : ℕ → (Fin K → ℝ) := fun m j ↦ if K - m ≤ j.val then v j else u j
  have hw_mem : ∀ m ≤ K, w m ∈ rigidBlockDomain ha hN Δ₀ y := by
    intro m hm
    have hchu := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu'.1
    have hchv := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hv'.1
    have hbxu := rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸ hu'.2
    have hbxv := rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸ hv'.2
    rw [rigidBlockDomain_def]
    refine ⟨?_, ?_⟩
    · rw [blockChamber_def]
      refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [w]
        split_ifs with h1 h2 h2
        · exact hchv.1 hij
        · omega
        · exact lt_of_lt_of_le (hchu.1 hij) (huv j)
        · exact hchu.1 hij
      · dsimp only [w]; split_ifs
        · exact hchv.2 j
        · exact hchu.2 j
    · rw [rigidBlockBox_def]
      intro j; dsimp only [w]; split_ifs
      · exact hbxv j
      · exact hbxu j
  have hstep : ∀ m, m < K → f (w m) ≤ f (w (m + 1)) := by
    intro m hm
    set k : Fin K := ⟨K - 1 - m, by omega⟩
    have hupd_mem : ∀ t ∈ Icc (u k) (v k),
        Function.update (w m) k t ∈ rigidBlockDomain ha hN Δ₀ y := by
      intro t ht
      have hchu := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu'.1
      have hchv := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hv'.1
      have hbxu := rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸ hu'.2
      have hbxv := rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸ hv'.2
      have hwm := rigidBlockDomain_def ha hN Δ₀ y ▸ hw_mem m hm.le
      have hchm := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hwm.1
      have hbxm := rigidBlockBox_def N a K (le_of_lt hN) Δ₀ ▸ hwm.2
      rw [rigidBlockDomain_def]
      refine ⟨?_, ?_⟩
      · rw [blockChamber_def]
        refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
        · by_cases hi : i = k
          · subst hi
            have hjk : j ≠ k := ne_of_gt hij
            have hge : K - m ≤ j.val := by
              have : k.val < j.val := hij
              dsimp only [k] at this; omega
            rw [Function.update_self, Function.update_of_ne hjk]
            have hwj : w m j = v j := by dsimp only [w]; simp only [hge, ↓reduceIte]
            rw [hwj]
            exact lt_of_le_of_lt ht.2 (hchv.1 hij)
          · by_cases hj : j = k
            · subst hj
              have hlt : ¬ K - m ≤ i.val := by
                have : i.val < k.val := hij
                dsimp only [k] at this; omega
              rw [Function.update_self, Function.update_of_ne hi]
              have hwi : w m i = u i := by dsimp only [w]; simp only [hlt, ↓reduceIte]
              rw [hwi]
              exact lt_of_lt_of_le (hchu.1 hij) ht.1
            · rw [Function.update_of_ne hi, Function.update_of_ne hj]
              exact hchm.1 hij
        · by_cases hj : j = k
          · subst hj; rw [Function.update_self]
            exact ⟨lt_of_lt_of_le (hchu.2 k).1 ht.1, lt_of_le_of_lt ht.2 (hchv.2 k).2⟩
          · rw [Function.update_of_ne hj]; exact hchm.2 j
      · rw [rigidBlockBox_def]
        intro j
        by_cases hj : j = k
        · subst hj; rw [Function.update_self]
          have h1 := abs_lt.mp (hbxu k)
          have h2 := abs_lt.mp (hbxv k)
          exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · rw [Function.update_of_ne hj]; exact hbxm j
    have hmono_1d : MonotoneOn (fun t : ℝ ↦ f (Function.update (w m) k t))
        (Icc (u k) (v k)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t ↦ df k (Function.update (w m) k t)) (convex_Icc (u k) (v k)) ?_ ?_ ?_
      · intro t ht
        have hd := hderiv _ (hupd_mem t ht) k
        have hcongr : (fun s : ℝ ↦ f (Function.update (Function.update (w m) k t) k s)) =
            fun s ↦ f (Function.update (w m) k s) := funext fun s ↦ by rw [Function.update_idem]
        rw [hcongr, Function.update_self] at hd
        exact hd.continuousAt.continuousWithinAt
      · intro t ht
        have hd := hderiv (Function.update (w m) k t) (hupd_mem t (interior_subset ht)) k
        rw [Function.update_self] at hd
        have heq_f : (fun s : ℝ ↦ f (Function.update (Function.update (w m) k t) k s)) =
            fun s ↦ f (Function.update (w m) k s) := by
          funext s; rw [Function.update_idem]
        rw [heq_f] at hd
        exact hd.hasDerivWithinAt
      · intro t ht
        exact hnn _ (hupd_mem t (interior_subset ht)) k
    have hwm_eq : Function.update (w m) k (u k) = w m := by
      ext j
      by_cases hj : j = k
      · subst hj; rw [Function.update_self]; dsimp only [w]
        have hnot : ¬ K - m ≤ k.val := by dsimp only [k]; omega
        simp only [hnot, ↓reduceIte]
      · rw [Function.update_of_ne hj]
    have hwm1_eq : Function.update (w m) k (v k) = w (m + 1) := by
      ext j
      by_cases hj : j = k
      · subst hj; rw [Function.update_self]; dsimp only [w]
        have hok : K - (m + 1) ≤ k.val := by dsimp only [k]; omega
        simp only [hok, ↓reduceIte]
      · rw [Function.update_of_ne hj]
        have hne : j.val ≠ K - 1 - m := fun h ↦ hj (Fin.ext h)
        dsimp only [w]
        by_cases h1 : K - m ≤ j.val
        · have h2 : K - (m + 1) ≤ j.val := by omega
          simp only [h1, h2, ↓reduceIte]
        · have h2 : ¬ K - (m + 1) ≤ j.val := by omega
          simp only [h1, h2, ↓reduceIte]
    have hle := hmono_1d ⟨le_rfl, huv k⟩ ⟨huv k, le_rfl⟩ (huv k)
    dsimp only at hle
    rwa [hwm_eq, hwm1_eq] at hle
  have hind : ∀ m ≤ K, f (w 0) ≤ f (w m) := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      exact le_trans (ih (Nat.le_of_succ_le hm)) (hstep m hm)
  have hw0 : w 0 = u := by
    ext j; dsimp only [w]; have : ¬ K - 0 ≤ j.val := by omega
    simp only [this, ↓reduceIte]
  have hwK : w K = v := by
    ext j; dsimp only [w]; have : K - K ≤ j.val := by omega
    simp only [this, ↓reduceIte]
  simpa only [hw0, hwK] using hind K le_rfl

end ProbabilityTheory
