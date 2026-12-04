/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockIBP
public import PaperLib.Probability.RandomMatrixUniversality.BGG.GapFunctional
public import PaperLib.Probability.RandomMatrixUniversality.BGG.HolleyFKG
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Block Gap Observable, Monotone Envelope, and Three-Term Covariance Bound

Constructs the shifted bulk `m`-gap observable `blockGapFn` on a `K`-particle block `Fin K → ℝ`,
computes its exact coordinatewise partial derivatives `blockGapDeriv`, proves shift-invariance and
the zero-division-by-`α` gradient-cancellation bound via compact support of `O`, builds the linear
monotone sandwich envelope `blockGapEnv`, and proves the master unnormalized 3-term covariance
inequality `abs_cov_extForce_le_of_barrier` combining `BlockIBP.cov_neg_blockDivRig_eq`,
`LocalizedBlock.setIntegral_abs_wallDiv_le`, and `HolleyFKG.abs_cov_le_cov_of_monotone_sandwich`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace ProbabilityTheory

/-! ### 1. Shifted `m`-gap observable on a `K`-block and its partial derivatives -/

/-- Rescaled `m`-gap tuple `q ↦ α * (u (j₀ + q + 1) - u j₀)` inside a `K`-block. -/
def blockGapTuple {K m : ℕ} (α : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K)
    (u : Fin K → ℝ) : Fin m → ℝ :=
  fun q ↦ α * (u ⟨j₀.val + (q.val + 1), by omega⟩ - u j₀)

/-- Definitional expansion of `ProbabilityTheory.blockGapTuple`. -/
theorem blockGapTuple_def {K m : ℕ} (α : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K)
    (u : Fin K → ℝ) (q : Fin m) :
    blockGapTuple α j₀ hj₀ u q = α * (u ⟨j₀.val + (q.val + 1), by omega⟩ - u j₀) := (rfl)

/-- Continuity of `blockGapTuple`. -/
theorem continuous_blockGapTuple {K m : ℕ} (α : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K) :
    Continuous (blockGapTuple (m := m) α j₀ hj₀) :=
  continuous_pi fun q ↦
    continuous_const.mul ((continuous_apply (⟨j₀.val + (q.val + 1), by omega⟩ : Fin K)).sub
      (continuous_apply j₀))

/-- Shifted `m`-gap observable `O (blockGapTuple α j₀ hj₀ u)` on a `K`-block. -/
def blockGapFn {K m : ℕ} (O : (Fin m → ℝ) → ℝ) (α : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K)
    (u : Fin K → ℝ) : ℝ :=
  O (blockGapTuple α j₀ hj₀ u)

/-- Definitional expansion of `ProbabilityTheory.blockGapFn`. -/
theorem blockGapFn_def {K m : ℕ} (O : (Fin m → ℝ) → ℝ) (α : ℝ) (j₀ : Fin K)
    (hj₀ : j₀.val + m < K) (u : Fin K → ℝ) :
    blockGapFn O α j₀ hj₀ u = O (blockGapTuple α j₀ hj₀ u) := (rfl)

@[simp] theorem blockGapFn_zero {K m : ℕ} (α : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K)
    (u : Fin K → ℝ) : blockGapFn (0 : (Fin m → ℝ) → ℝ) α j₀ hj₀ u = 0 := (rfl)

/-- Continuity of `blockGapFn`. -/
theorem continuous_blockGapFn {K m : ℕ} {O : (Fin m → ℝ) → ℝ} (hO : Continuous O)
    (α : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K) :
    Continuous (blockGapFn O α j₀ hj₀) :=
  hO.comp (continuous_blockGapTuple α j₀ hj₀)

/-- Exact coordinatewise partial derivative `∂_k (blockGapFn O α j₀ hj₀ u)`. -/
def blockGapDeriv {K m : ℕ} (O : (Fin m → ℝ) → ℝ) (α : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K)
    (k : Fin K) (u : Fin K → ℝ) : ℝ :=
  if k = j₀ then
    -α * ∑ q : Fin m, bggPartDeriv q O (blockGapTuple α j₀ hj₀ u)
  else if h : j₀.val < k.val ∧ k.val ≤ j₀.val + m then
    α * bggPartDeriv ⟨k.val - j₀.val - 1, by omega⟩ O (blockGapTuple α j₀ hj₀ u)
  else 0

/-- Definitional expansion of `ProbabilityTheory.blockGapDeriv`. -/
theorem blockGapDeriv_def {K m : ℕ} (O : (Fin m → ℝ) → ℝ) (α : ℝ) (j₀ : Fin K)
    (hj₀ : j₀.val + m < K) (k : Fin K) (u : Fin K → ℝ) :
    blockGapDeriv O α j₀ hj₀ k u =
      if k = j₀ then
        -α * ∑ q : Fin m, bggPartDeriv q O (blockGapTuple α j₀ hj₀ u)
      else if h : j₀.val < k.val ∧ k.val ≤ j₀.val + m then
        α * bggPartDeriv ⟨k.val - j₀.val - 1, by omega⟩ O (blockGapTuple α j₀ hj₀ u)
      else 0 := (rfl)

/-- Continuity of `blockGapDeriv` for smooth `O`. -/
theorem continuous_blockGapDeriv {K m : ℕ} {O : (Fin m → ℝ) → ℝ} (hO : ContDiff ℝ ∞ O)
    (α : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K) (k : Fin K) :
    Continuous (blockGapDeriv O α j₀ hj₀ k) := by
  have heq : blockGapDeriv O α j₀ hj₀ k = fun u ↦
      if k = j₀ then
        -α * ∑ q : Fin m, bggPartDeriv q O (blockGapTuple α j₀ hj₀ u)
      else if h : j₀.val < k.val ∧ k.val ≤ j₀.val + m then
        α * bggPartDeriv ⟨k.val - j₀.val - 1, by omega⟩ O (blockGapTuple α j₀ hj₀ u)
      else 0 := funext fun u ↦ blockGapDeriv_def O α j₀ hj₀ k u
  rw [heq]
  by_cases hk : k = j₀
  · simp only [ite_eq_left hk]
    refine continuous_const.mul (continuous_finsetSum _ fun q _ ↦ ?_)
    exact (contDiff_partialDeriv q hO).continuous.comp (continuous_blockGapTuple α j₀ hj₀)
  · simp only [ite_eq_right hk]
    by_cases h : j₀.val < k.val ∧ k.val ≤ j₀.val + m
    · simp only [dite_eq_left h]
      exact continuous_const.mul
        ((contDiff_partialDeriv ⟨k.val - j₀.val - 1, by omega⟩ hO).continuous.comp
          (continuous_blockGapTuple α j₀ hj₀))
    · simp only [dite_eq_right h]
      exact continuous_const

/-- Exact coordinatewise `HasDerivAt` for `blockGapFn`. -/
theorem hasDerivAt_blockGapFn {K m : ℕ} {O : (Fin m → ℝ) → ℝ} (hO : ContDiff ℝ ∞ O)
    (α : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K) (u : Fin K → ℝ) (k : Fin K) :
    HasDerivAt (fun s : ℝ ↦ blockGapFn O α j₀ hj₀ (Function.update u k s))
      (blockGapDeriv O α j₀ hj₀ k u) (u k) := by
  set x := blockGapTuple α j₀ hj₀ u
  have hO_diff : HasFDerivAt O (fderiv ℝ O x) x :=
    (hO.differentiable (by simp) x).hasFDerivAt
  have htu_eq : blockGapTuple α j₀ hj₀ (Function.update u k (u k)) = x := by
    rw [Function.update_eq_self]
  have hO_diff' : HasFDerivAt O (fderiv ℝ O x)
      (blockGapTuple α j₀ hj₀ (Function.update u k (u k))) := by
    rw [htu_eq]; exact hO_diff
  by_cases hk : k = j₀
  · subst hk
    have hg : HasDerivAt
        (fun s : ℝ ↦ blockGapTuple α k hj₀ (Function.update u k s))
        (fun _ : Fin m ↦ -α) (u k) := by
      refine hasDerivAt_pi.mpr fun q ↦ ?_
      have hne : (⟨k.val + (q.val + 1), by omega⟩ : Fin K) ≠ k := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hfun : (fun s : ℝ ↦ blockGapTuple α k hj₀ (Function.update u k s) q) =
          fun s ↦ α * (u ⟨k.val + (q.val + 1), by omega⟩ - s) := by
        funext s
        simp only [blockGapTuple_def, Function.update_self, Function.update_of_ne hne]
      rw [hfun]
      exact (((hasDerivAt_const (u k) _).fun_sub (hasDerivAt_id' (u k))).const_mul α).congr_deriv
        (by ring)
    have hcomp := hO_diff'.comp_hasDerivAt (u k) hg
    refine hcomp.congr_deriv ?_
    rw [blockGapDeriv_def, ite_eq_left rfl]
    have hvec : (fun _ : Fin m ↦ -α) = ∑ q : Fin m, (-α) • Pi.single q (1 : ℝ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, bggPartDeriv_def]
    rfl
  · by_cases hr : j₀.val < k.val ∧ k.val ≤ j₀.val + m
    · set q₀ : Fin m := ⟨k.val - j₀.val - 1, by omega⟩
      have hg : HasDerivAt
          (fun s : ℝ ↦ blockGapTuple α j₀ hj₀ (Function.update u k s))
          (α • Pi.single q₀ (1 : ℝ)) (u k) := by
        refine hasDerivAt_pi.mpr fun q ↦ ?_
        have hne_j : j₀ ≠ k := Ne.symm hk
        by_cases hq : q = q₀
        · subst hq
          have heq_idx : (⟨j₀.val + (q₀.val + 1), by omega⟩ : Fin K) = k := by
            ext; dsimp [q₀]; omega
          have hfun : (fun s : ℝ ↦ blockGapTuple α j₀ hj₀ (Function.update u k s) q₀) =
              fun s ↦ α * (s - u j₀) := by
            funext s
            simp only [blockGapTuple_def, heq_idx, Function.update_self,
              Function.update_of_ne hne_j]
          rw [hfun, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          exact (((hasDerivAt_id' (u k)).sub_const (u j₀)).const_mul α).congr_deriv (by ring)
        · have hne_idx : (⟨j₀.val + (q.val + 1), by omega⟩ : Fin K) ≠ k := by
            intro heq
            apply hq; ext
            have hv := congrArg Fin.val heq; dsimp at hv; dsimp [q₀]; omega
          have hfun : (fun s : ℝ ↦ blockGapTuple α j₀ hj₀ (Function.update u k s) q) =
              fun _ ↦ α * (u ⟨j₀.val + (q.val + 1), by omega⟩ - u j₀) := by
            funext s
            simp only [blockGapTuple_def, Function.update_of_ne hne_idx,
              Function.update_of_ne hne_j]
          rw [hfun, Pi.smul_apply, Pi.single_eq_of_ne hq, smul_zero]
          exact hasDerivAt_const _ _
      have hcomp := hO_diff'.comp_hasDerivAt (u k) hg
      refine hcomp.congr_deriv ?_
      rw [blockGapDeriv_def, ite_eq_right hk, dite_eq_left hr]
      simp only [map_smul, smul_eq_mul, bggPartDeriv_def]
      rfl
    · have hg : HasDerivAt
          (fun s : ℝ ↦ blockGapTuple α j₀ hj₀ (Function.update u k s)) 0 (u k) := by
        refine hasDerivAt_pi.mpr fun q ↦ ?_
        have hne_j : j₀ ≠ k := Ne.symm hk
        have hne_idx : (⟨j₀.val + (q.val + 1), by omega⟩ : Fin K) ≠ k := by
          intro heq
          have hv := congrArg Fin.val heq; dsimp at hv; apply hr; omega
        have hfun : (fun s : ℝ ↦ blockGapTuple α j₀ hj₀ (Function.update u k s) q) =
            fun _ ↦ α * (u ⟨j₀.val + (q.val + 1), by omega⟩ - u j₀) := by
          funext s
          simp only [blockGapTuple_def, Function.update_of_ne hne_idx, Function.update_of_ne hne_j]
        rw [hfun, Pi.zero_apply]
        exact hasDerivAt_const _ _
      have hcomp := hO_diff'.comp_hasDerivAt (u k) hg
      refine hcomp.congr_deriv ?_
      rw [blockGapDeriv_def, ite_eq_right hk, dite_eq_right hr, map_zero]

/-! ### 2. Smooth compactly supported bounds and shift-invariance cancellation -/

/-- Outside `tsupport O`, every coordinate partial derivative `bggPartDeriv q O` vanishes. -/
theorem partialDeriv_eq_zero_of_not_mem_tsupport {m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (q : Fin m) {x : Fin m → ℝ} (hx : x ∉ tsupport O) : bggPartDeriv q O x = 0 := by
  have hev : O =ᶠ[𝓝 x] (0 : (Fin m → ℝ) → ℝ) := by
    filter_upwards [(isClosed_tsupport O).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [bggPartDeriv_def, hev.fderiv_eq]
  change (fderiv ℝ (fun _ : Fin m → ℝ ↦ (0 : ℝ)) x) (Pi.single q 1) = 0
  rw [fderiv_fun_const]; rfl

/-- Uniform value, gradient, and support-radius bounds for smooth compactly supported `O`. -/
theorem exists_bounds_smooth_compact_supp {m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ (M_O G₁ R_O : ℝ),
      0 ≤ M_O ∧ 0 ≤ G₁ ∧ 0 < R_O ∧
      (∀ x, |O x| ≤ M_O) ∧
      (∀ q : Fin m, ∀ x, |bggPartDeriv q O x| ≤ G₁) ∧
      tsupport O ⊆ Metric.closedBall 0 R_O := by
  obtain ⟨R, hR⟩ := hO_supp.isBounded.subset_closedBall (0 : Fin m → ℝ)
  set R_O : ℝ := max R 1
  have hRO_pos : 0 < R_O := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp_sub : tsupport O ⊆ Metric.closedBall 0 R_O :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C₀, hC₀⟩ := hO_supp.exists_bound_of_continuousOn hO_smooth.continuous.continuousOn
  have hbd_q : ∀ q : Fin m, ∃ C : ℝ, ∀ x ∈ tsupport O, |bggPartDeriv q O x| ≤ C := fun q ↦ by
    obtain ⟨C, hC⟩ := hO_supp.exists_bound_of_continuousOn
      (contDiff_partialDeriv q hO_smooth).continuous.continuousOn
    exact ⟨C, fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx⟩
  choose Cq hCq using hbd_q
  refine ⟨max C₀ 0, ∑ q : Fin m, max (Cq q) 0, R_O, le_max_right _ _,
    Finset.sum_nonneg fun q _ ↦ le_max_right _ _, hRO_pos, ?_, ?_, hsupp_sub⟩
  · intro x
    by_cases hx : x ∈ tsupport O
    · have h := hC₀ x hx; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  · intro q x
    by_cases hx : x ∈ tsupport O
    · exact (hCq q x hx).trans
        ((le_max_left _ _).trans (Finset.single_le_sum (fun i _ ↦ le_max_right (Cq i) 0)
          (Finset.mem_univ q)))
    · rw [partialDeriv_eq_zero_of_not_mem_tsupport q hx, abs_zero]
      exact Finset.sum_nonneg fun i _ ↦ le_max_right _ _

/-- Exact shift-invariance pairing identity:
`∑ k, ∂_k F(u) * φ(u_k) = ∑ q, α * ∂_q O(gap u) * (φ(u_{j₀+q+1}) - φ(u_{j₀}))`. -/
theorem sum_blockGapDeriv_mul_eq {K m : ℕ} (O : (Fin m → ℝ) → ℝ) (α : ℝ) (j₀ : Fin K)
    (hj₀ : j₀.val + m < K) (u : Fin K → ℝ) (φ : ℝ → ℝ) :
    ∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k) =
      ∑ q : Fin m, α * bggPartDeriv q O (blockGapTuple α j₀ hj₀ u) *
        (φ (u ⟨j₀.val + (q.val + 1), by omega⟩) - φ (u j₀)) := by
  let emb : Fin m ↪ Fin K :=
    ⟨fun q ↦ ⟨j₀.val + (q.val + 1), by omega⟩, fun q₁ q₂ h ↦ by
      ext; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
  have hemb : ∀ q : Fin m, (emb q).val = j₀.val + (q.val + 1) := fun _ ↦ rfl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hj₀_term : blockGapDeriv O α j₀ hj₀ j₀ u * φ (u j₀) =
      ∑ q : Fin m, -α * bggPartDeriv q O (blockGapTuple α j₀ hj₀ u) * φ (u j₀) := by
    rw [blockGapDeriv_def, ite_eq_left rfl]
    simp only [Finset.mul_sum, Finset.sum_mul]
  have hsub : Finset.univ.map emb ⊆ Finset.univ.erase j₀ := by
    intro k hk
    rw [Finset.mem_map] at hk
    obtain ⟨q, _, rfl⟩ := hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq; have hv := congrArg Fin.val heq; rw [hemb] at hv; omega
  have hrest_term :
      ∑ k ∈ Finset.univ.erase j₀, blockGapDeriv O α j₀ hj₀ k u * φ (u k) =
        ∑ q : Fin m, α * bggPartDeriv q O (blockGapTuple α j₀ hj₀ u) *
          φ (u ⟨j₀.val + (q.val + 1), by omega⟩) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hq := q.isLt
      have hne : emb q ≠ j₀ := by
        intro heq; have hv := congrArg Fin.val heq; rw [hemb] at hv; omega
      have hrg : j₀.val < (emb q).val ∧ (emb q).val ≤ j₀.val + m := by
        rw [hemb]; omega
      rw [blockGapDeriv_def, ite_eq_right hne, dite_eq_left hrg]
      have hidx : (⟨(emb q).val - j₀.val - 1, by omega⟩ : Fin m) = q := by
        ext; dsimp; rw [hemb]; omega
      rw [hidx]; rfl
    · intro k hk hnot
      have hne : k ≠ j₀ := Finset.ne_of_mem_erase hk
      have hnot_rg : ¬ (j₀.val < k.val ∧ k.val ≤ j₀.val + m) := by
        intro hrg
        apply hnot
        rw [Finset.mem_map]
        refine ⟨⟨k.val - j₀.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; rw [hemb]; dsimp; omega
      rw [blockGapDeriv_def, ite_eq_right hne, dite_eq_right hnot_rg, zero_mul]
  rw [hj₀_term, hrest_term, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- **Term 1 zero-division-by-`α` bound**:
compact support `tsupport O ⊆ closedBall 0 R_O` makes `α * |u_{j₀+q+1} - u_{j₀}| ≤ R_O` whenever
`∂_q O(gap u) ≠ 0`, so `|∑_k ∂_k F(u) * φ(u_k)| ≤ m * G₁ * R_O * M_φ'` using ONLY the interior
derivative bound `|φ'| ≤ M_φ'` on `[u_{j₀}, u_{j₀+m}]`. -/
theorem abs_sum_blockGapDeriv_mul_le {K m : ℕ} {O : (Fin m → ℝ) → ℝ} {α G₁ R_O M_φ' : ℝ}
    (hα : 0 ≤ α) (hG₁ : 0 ≤ G₁) (hRO : 0 ≤ R_O) (hMφ' : 0 ≤ M_φ')
    (hO_grad : ∀ q : Fin m, ∀ x, |bggPartDeriv q O x| ≤ G₁)
    (hO_supp : tsupport O ⊆ Metric.closedBall 0 R_O)
    {j₀ : Fin K} (hj₀ : j₀.val + m < K) {u : Fin K → ℝ} (hu_mono : StrictMono u)
    {φ φ' : ℝ → ℝ}
    (hφ_int : ∀ t ∈ Icc (u j₀) (u ⟨j₀.val + m, hj₀⟩),
      HasDerivAt φ (φ' t) t ∧ |φ' t| ≤ M_φ') :
    |∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)| ≤
      (m : ℝ) * G₁ * R_O * M_φ' := by
  rw [sum_blockGapDeriv_mul_eq]
  set x := blockGapTuple α j₀ hj₀ u
  by_cases hx : x ∈ Metric.closedBall 0 R_O
  · have hnorm_le : ‖x‖ ≤ R_O := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ q : Fin m, |α * bggPartDeriv q O x *
              (φ (u ⟨j₀.val + (q.val + 1), by omega⟩) - φ (u j₀))|
        ≤ ∑ _q : Fin m, G₁ * R_O * M_φ' := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          set a₀ := u j₀
          set b₀ := u ⟨j₀.val + (q.val + 1), by omega⟩
          have hab : a₀ < b₀ :=
            hu_mono (Fin.lt_def.mpr (by dsimp; omega))
          have hb_le : b₀ ≤ u ⟨j₀.val + m, hj₀⟩ :=
            hu_mono.monotone (Fin.le_def.mpr (by dsimp; omega))
          have hsub_Icc : Icc a₀ b₀ ⊆ Icc (u j₀) (u ⟨j₀.val + m, hj₀⟩) :=
            fun t ht ↦ ⟨ht.1, le_trans ht.2 hb_le⟩
          have hφ_cont : ContinuousOn φ (Icc a₀ b₀) :=
            fun t ht ↦ (hφ_int t (hsub_Icc ht)).1.continuousAt.continuousWithinAt
          have hφ_der : ∀ t ∈ Ioo a₀ b₀, HasDerivAt φ (φ' t) t :=
            fun t ht ↦ (hφ_int t (hsub_Icc ⟨ht.1.le, ht.2.le⟩)).1
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hab hφ_cont hφ_der
          have hne : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
          have hdiff : φ b₀ - φ a₀ = φ' c * (b₀ - a₀) := ((eq_div_iff hne).mp hc_eq).symm
          have hφ'_c : |φ' c| ≤ M_φ' :=
            (hφ_int c (hsub_Icc ⟨hc_mem.1.le, hc_mem.2.le⟩)).2
          have hxq_le : α * (b₀ - a₀) ≤ R_O := by
            have h1 : |x q| ≤ ‖x‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm x q
            have hnn : 0 ≤ α * (b₀ - a₀) := mul_nonneg hα (sub_nonneg.mpr hab.le)
            have hxq : x q = α * (b₀ - a₀) := rfl
            rw [hxq, abs_of_nonneg hnn] at h1
            exact h1.trans hnorm_le
          rw [abs_mul, abs_mul, abs_of_nonneg hα, hdiff, abs_mul,
            abs_of_pos (sub_pos.mpr hab)]
          calc α * |bggPartDeriv q O x| * (|φ' c| * (b₀ - a₀))
              = |bggPartDeriv q O x| * (α * (b₀ - a₀)) * |φ' c| := by ring
            _ ≤ G₁ * R_O * M_φ' := by
                exact mul_le_mul
                  (mul_le_mul (hO_grad q x) hxq_le (mul_nonneg hα (sub_nonneg.mpr hab.le)) hG₁)
                  hφ'_c (abs_nonneg _) (mul_nonneg hG₁ hRO)
      _ = (m : ℝ) * G₁ * R_O * M_φ' := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hzero : ∀ q : Fin m, bggPartDeriv q O x = 0 := fun q ↦
      partialDeriv_eq_zero_of_not_mem_tsupport q fun hm ↦ hx (hO_supp hm)
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, abs_zero]
    positivity

/-! ### 3. Linear monotone sandwich envelope `blockGapEnv` -/

/-- Linear monotone envelope dominating all coordinate partial derivatives of `blockGapFn`. -/
def blockGapEnv {K m : ℕ} (α G₁ : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K)
    (u : Fin K → ℝ) : ℝ :=
  ((m : ℝ) * G₁ * α) * u j₀ + ∑ q : Fin m, (G₁ * α) * u ⟨j₀.val + (q.val + 1), by omega⟩

/-- Definitional expansion of `ProbabilityTheory.blockGapEnv`. -/
theorem blockGapEnv_def {K m : ℕ} (α G₁ : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K)
    (u : Fin K → ℝ) :
    blockGapEnv α G₁ j₀ hj₀ u =
      ((m : ℝ) * G₁ * α) * u j₀ +
        ∑ q : Fin m, (G₁ * α) * u ⟨j₀.val + (q.val + 1), by omega⟩ := (rfl)

/-- Continuity of `blockGapEnv`. -/
theorem continuous_blockGapEnv {K m : ℕ} (α G₁ : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K) :
    Continuous (blockGapEnv (m := m) α G₁ j₀ hj₀) := by
  have heq : blockGapEnv (m := m) α G₁ j₀ hj₀ =
      fun u ↦ ((m : ℝ) * G₁ * α) * u j₀ +
        ∑ q : Fin m, (G₁ * α) * u ⟨j₀.val + (q.val + 1), by omega⟩ :=
    funext fun u ↦ blockGapEnv_def α G₁ j₀ hj₀ u
  rw [heq]
  exact (continuous_const.mul (continuous_apply j₀)).add
    (continuous_finsetSum _ fun q _ ↦ continuous_const.mul (continuous_apply _))

/-- Coordinatewise constant partial derivative `∂_k (blockGapEnv)`. -/
def blockGapEnvCoeff {K : ℕ} (m : ℕ) (α G₁ : ℝ) (j₀ : Fin K) (k : Fin K) : ℝ :=
  if k = j₀ then (m : ℝ) * G₁ * α
  else if j₀.val < k.val ∧ k.val ≤ j₀.val + m then G₁ * α
  else 0

/-- Definitional expansion of `ProbabilityTheory.blockGapEnvCoeff`. -/
theorem blockGapEnvCoeff_def {K : ℕ} (m : ℕ) (α G₁ : ℝ) (j₀ : Fin K) (k : Fin K) :
    blockGapEnvCoeff m α G₁ j₀ k =
      if k = j₀ then (m : ℝ) * G₁ * α
      else if j₀.val < k.val ∧ k.val ≤ j₀.val + m then G₁ * α
      else 0 := (rfl)

/-- Exact coordinatewise `HasDerivAt` for `blockGapEnv`. -/
theorem hasDerivAt_blockGapEnv {K m : ℕ} (α G₁ : ℝ) (j₀ : Fin K) (hj₀ : j₀.val + m < K)
    (u : Fin K → ℝ) (k : Fin K) :
    HasDerivAt (fun s : ℝ ↦ blockGapEnv α G₁ j₀ hj₀ (Function.update u k s))
      (blockGapEnvCoeff m α G₁ j₀ k) (u k) := by
  have hfun : (fun s : ℝ ↦ blockGapEnv α G₁ j₀ hj₀ (Function.update u k s)) =
      fun s ↦ ((m : ℝ) * G₁ * α) * Function.update u k s j₀ +
        ∑ q : Fin m, (G₁ * α) * Function.update u k s ⟨j₀.val + (q.val + 1), by omega⟩ :=
    funext fun s ↦ blockGapEnv_def α G₁ j₀ hj₀ (Function.update u k s)
  rw [hfun]
  have hd0 : HasDerivAt (fun s : ℝ ↦ ((m : ℝ) * G₁ * α) * Function.update u k s j₀)
      (if k = j₀ then (m : ℝ) * G₁ * α else 0) (u k) := by
    by_cases hk : k = j₀
    · subst hk; simp only [↓reduceIte, Function.update_self]
      simpa using (hasDerivAt_id' (u k)).const_mul ((m : ℝ) * G₁ * α)
    · simp only [hk, ↓reduceIte, Function.update_of_ne (Ne.symm hk)]
      exact hasDerivAt_const _ _
  have hd_each : ∀ q ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun s : ℝ ↦ (G₁ * α) * Function.update u k s ⟨j₀.val + (q.val + 1), by omega⟩)
        (if (⟨j₀.val + (q.val + 1), by omega⟩ : Fin K) = k then G₁ * α else 0) (u k) := by
    intro q _
    by_cases hq : (⟨j₀.val + (q.val + 1), by omega⟩ : Fin K) = k
    · simp only [hq, ↓reduceIte, Function.update_self]
      simpa using (hasDerivAt_id' (u k)).const_mul (G₁ * α)
    · simp only [hq, ↓reduceIte, Function.update_of_ne hq]
      exact hasDerivAt_const _ _
  refine (hd0.fun_add (HasDerivAt.fun_sum hd_each)).congr_deriv ?_
  rw [blockGapEnvCoeff_def]
  by_cases hk : k = j₀
  · subst hk
    have hsum0 : ∑ q : Fin m,
        (if (⟨k.val + (q.val + 1), by omega⟩ : Fin K) = k then G₁ * α else 0) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        have hne : (⟨k.val + (q.val + 1), by omega⟩ : Fin K) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
    simp only [↓reduceIte, hsum0, add_zero]
  · simp only [ite_eq_right hk, zero_add]
    by_cases hrg : j₀.val < k.val ∧ k.val ≤ j₀.val + m
    · rw [ite_eq_left hrg]
      set q₀ : Fin m := ⟨k.val - j₀.val - 1, by omega⟩
      rw [Finset.sum_eq_single q₀]
      · have heq : (⟨j₀.val + (q₀.val + 1), by omega⟩ : Fin K) = k := by
          ext; dsimp [q₀]; omega
        simp [heq]
      · intro q _ hne
        have hne' : (⟨j₀.val + (q.val + 1), by omega⟩ : Fin K) ≠ k := by
          intro h; apply hne; ext; have hv := congrArg Fin.val h; dsimp at hv; dsimp [q₀]; omega
        simp [hne']
      · intro hnot; exact (hnot (Finset.mem_univ q₀)).elim
    · rw [ite_eq_right hrg]
      exact Finset.sum_eq_zero fun q _ ↦ by
        have hne : (⟨j₀.val + (q.val + 1), by omega⟩ : Fin K) ≠ k := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; apply hrg; omega
        simp [hne]

/-- Pointwise gradient domination `|∂_k (blockGapFn)| ≤ blockGapEnvCoeff`. -/
theorem abs_blockGapDeriv_le_envCoeff {K m : ℕ} {O : (Fin m → ℝ) → ℝ} {α G₁ : ℝ}
    (hα : 0 ≤ α) (hG₁ : 0 ≤ G₁) (hO_grad : ∀ q : Fin m, ∀ x, |bggPartDeriv q O x| ≤ G₁)
    (j₀ : Fin K) (hj₀ : j₀.val + m < K) (k : Fin K) (u : Fin K → ℝ) :
    |blockGapDeriv O α j₀ hj₀ k u| ≤ blockGapEnvCoeff m α G₁ j₀ k := by
  have _ := hG₁
  rw [blockGapDeriv_def, blockGapEnvCoeff_def]
  by_cases hk : k = j₀
  · simp only [hk, ↓reduceIte]
    rw [abs_mul, abs_neg, abs_of_nonneg hα]
    have hsum : |∑ q : Fin m, bggPartDeriv q O (blockGapTuple α j₀ hj₀ u)| ≤ (m : ℝ) * G₁ := by
      calc |∑ q : Fin m, bggPartDeriv q O (blockGapTuple α j₀ hj₀ u)|
          ≤ ∑ q : Fin m, |bggPartDeriv q O (blockGapTuple α j₀ hj₀ u)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q : Fin m, G₁ := Finset.sum_le_sum fun q _ ↦ hO_grad q _
        _ = (m : ℝ) * G₁ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc α * |∑ q : Fin m, bggPartDeriv q O (blockGapTuple α j₀ hj₀ u)|
        ≤ α * ((m : ℝ) * G₁) := mul_le_mul_of_nonneg_left hsum hα
      _ = (m : ℝ) * G₁ * α := by ring
  · rw [ite_eq_right hk, ite_eq_right hk]
    by_cases hrg : j₀.val < k.val ∧ k.val ≤ j₀.val + m
    · rw [dite_eq_left hrg, ite_eq_left hrg, abs_mul, abs_of_nonneg hα]
      calc α * |bggPartDeriv ⟨k.val - j₀.val - 1, by omega⟩ O (blockGapTuple α j₀ hj₀ u)|
          ≤ α * G₁ := mul_le_mul_of_nonneg_left (hO_grad _ _) hα
        _ = G₁ * α := mul_comm _ _
    · rw [dite_eq_right hrg, ite_eq_right hrg, abs_zero]

/-- Evaluation bound for pairing `blockGapEnvCoeff` against a barrier function `b`:
`∑ k, blockGapEnvCoeff k * b(u k) ≤ 2 * m * G₁ * α * B_int`. -/
theorem sum_blockGapEnvCoeff_mul_le {K m : ℕ} {α G₁ B_int : ℝ}
    (hα : 0 ≤ α) (hG₁ : 0 ≤ G₁) (j₀ : Fin K) (hj₀ : j₀.val + m < K)
    {u : Fin K → ℝ} {b : ℝ → ℝ}
    (hb_bd : ∀ k : Fin K, j₀.val ≤ k.val → k.val ≤ j₀.val + m → b (u k) ≤ B_int) :
    ∑ k : Fin K, blockGapEnvCoeff m α G₁ j₀ k * b (u k) ≤
      2 * (m : ℝ) * G₁ * α * B_int := by
  let emb : Fin m ↪ Fin K :=
    ⟨fun q ↦ ⟨j₀.val + (q.val + 1), by omega⟩, fun q₁ q₂ h ↦ by
      ext; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
  have hemb : ∀ q : Fin m, (emb q).val = j₀.val + (q.val + 1) := fun _ ↦ rfl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hsub : Finset.univ.map emb ⊆ Finset.univ.erase j₀ := by
    intro k hk
    rw [Finset.mem_map] at hk
    obtain ⟨q, _, rfl⟩ := hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq; have hv := congrArg Fin.val heq; rw [hemb] at hv; omega
  have hrest :
      ∑ k ∈ Finset.univ.erase j₀, blockGapEnvCoeff m α G₁ j₀ k * b (u k) =
        ∑ q : Fin m, (G₁ * α) * b (u ⟨j₀.val + (q.val + 1), by omega⟩) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hq := q.isLt
      have hne : emb q ≠ j₀ := by
        intro heq; have hv := congrArg Fin.val heq; rw [hemb] at hv; omega
      have hrg : j₀.val < (emb q).val ∧ (emb q).val ≤ j₀.val + m := by
        rw [hemb]; omega
      rw [blockGapEnvCoeff_def, ite_eq_right hne, ite_eq_left hrg]
      rfl
    · intro k hk hnot
      have hne : k ≠ j₀ := Finset.ne_of_mem_erase hk
      have hnot_rg : ¬ (j₀.val < k.val ∧ k.val ≤ j₀.val + m) := by
        intro hrg; apply hnot; rw [Finset.mem_map]
        refine ⟨⟨k.val - j₀.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; rw [hemb]; dsimp; omega
      rw [blockGapEnvCoeff_def, ite_eq_right hne, ite_eq_right hnot_rg, zero_mul]
  have h0 : blockGapEnvCoeff m α G₁ j₀ j₀ * b (u j₀) ≤ ((m : ℝ) * G₁ * α) * B_int := by
    rw [blockGapEnvCoeff_def, ite_eq_left rfl]
    exact mul_le_mul_of_nonneg_left (hb_bd j₀ le_rfl (by omega)) (by positivity)
  have h1 : ∑ q : Fin m, (G₁ * α) * b (u ⟨j₀.val + (q.val + 1), by omega⟩) ≤
      (m : ℝ) * (G₁ * α * B_int) := by
    calc ∑ q : Fin m, (G₁ * α) * b (u ⟨j₀.val + (q.val + 1), by omega⟩)
        ≤ ∑ _q : Fin m, (G₁ * α) * B_int :=
          Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_left (hb_bd ⟨j₀.val + (q.val + 1), by omega⟩ (by dsimp; omega)
              (by dsimp; omega)) (mul_nonneg hG₁ hα)
      _ = (m : ℝ) * (G₁ * α * B_int) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrest]
  linarith

/-! ### 4. Master unnormalized three-term covariance bound -/

private lemma exists_uniform_bound_on_block_intervals {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ)
    {ψ : ℝ → ℝ}
    (hψ_cont : ∀ k : Fin K, ContinuousOn ψ
      (Icc (classicalIncLoc N (blockIdx h k) - Δ₀)
        (classicalIncLoc N (blockIdx h k) + Δ₀))) :
    ∃ M ≥ (0 : ℝ), ∀ k : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx h k)| < Δ₀ → |ψ t| ≤ M := by
  have hfin : ∀ k : Fin K, ∃ M : ℝ, ∀ t ∈ Icc
      (classicalIncLoc N (blockIdx h k) - Δ₀)
      (classicalIncLoc N (blockIdx h k) + Δ₀), |ψ t| ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ_cont k)
    exact ⟨M, fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht⟩
  choose M hM using hfin
  refine ⟨∑ k : Fin K, max (M k) 0, Finset.sum_nonneg fun k _ ↦ le_max_right _ _, fun k t ht ↦ ?_⟩
  have hm := abs_lt.mp ht
  exact (hM k t ⟨by linarith, by linarith⟩).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (fun i _ ↦ le_max_right (M i) 0)
      (Finset.mem_univ k)))

private lemma integrableOn_mul_of_bounded_cont {K : ℕ} {a b : ℝ}
    {F H w : (Fin K → ℝ) → ℝ} (hF_cont : ContinuousOn F (closedBox K a b))
    {M_F : ℝ} (hF_bd : ∀ u, |F u| ≤ M_F)
    (hHw : IntegrableOn (fun u ↦ H u * w u) (closedBox K a b)) :
    IntegrableOn (fun u ↦ F u * H u * w u) (closedBox K a b) := by
  have hrew : (fun u ↦ F u * H u * w u) = fun u ↦ F u * (H u * w u) :=
    funext fun u ↦ mul_assoc _ _ _
  rw [hrew]
  refine Integrable.mono' (hHw.norm.const_mul M_F)
    ((hF_cont.aestronglyMeasurable (measurableSet_closedBox K a b)).mul hHw.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hF_bd u) (norm_nonneg _)

/-- **Master unnormalized 3-term covariance inequality** along `y_s = extInterp y y' s`:
given a Tricomi/Hilbert pair `(φ, b)` dominating the exterior force `extForce` via `discreteOp0`
and satisfying the wall compatibility `Δ₀ * |b'| ≤ b`, the unnormalized covariance
`Cov_{w}(blockGapFn O, extForce)` splits into:
1. Term 1 (`-blockDivRig φ`): bounded via `BlockIBP` and compact-support `α`-cancellation by
   `m * G₁ * R_O * M_φ' * Z²`.
2. Term 2 (`blockDivWall φ`): bounded via `LocalizedBlock.setIntegral_abs_wallDiv_le` by
   `2 * M_O * Z * K * (M_φ / Δ₀) * C_wall * Z_σ * p_bad`.
3. Term 3 (`extForce + blockDiv0 φ`): sandwiched via `HolleyFKG` against
   `(blockGapEnv, -blockDivRig b)` and evaluated by `BlockIBP` to give
   `2 * m * G₁ * α * B_int * Z²`. -/
theorem abs_cov_extForce_le_of_barrier {N a K m : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extWeylChamber N a K) (hy' : y' ∈ extWeylChamber N a K)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {O : (Fin m → ℝ) → ℝ} (hO_smooth : ContDiff ℝ ∞ O)
    {M_O G₁ R_O : ℝ} (hMO : 0 ≤ M_O) (hG₁ : 0 ≤ G₁) (hRO : 0 ≤ R_O)
    (hO_bd : ∀ x, |O x| ≤ M_O)
    (hO_grad : ∀ q : Fin m, ∀ x, |bggPartDeriv q O x| ≤ G₁)
    (hO_supp : tsupport O ⊆ Metric.closedBall 0 R_O)
    {α : ℝ} (hα : 0 ≤ α) {j₀ : Fin K} (hj₀ : j₀.val + m < K)
    {φ φ' φ'' b b' b'' : ℝ → ℝ}
    (hφ_m : Measurable φ) (hφ'_m : Measurable φ')
    (hb_m : Measurable b) (hb'_m : Measurable b')
    (hφ_cont : ∀ k : Fin K, ContinuousOn φ
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    (hφ_deriv : ∀ k : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀),
      HasDerivAt φ (φ' t) t)
    (hφ'_cont : ∀ k : Fin K, ContinuousOn φ'
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    (hφ'_deriv : ∀ k : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀),
      HasDerivAt φ' (φ'' t) t)
    (hb_cont : ∀ k : Fin K, ContinuousOn b
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    (hb_deriv : ∀ k : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀),
      HasDerivAt b (b' t) t)
    (hb'_cont : ∀ k : Fin K, ContinuousOn b'
      (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)))
    (hb'_deriv : ∀ k : Fin K, ∀ t ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
        (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀),
      HasDerivAt b' (b'' t) t)
    (hdom_op : ∀ u ∈ rigidBlockDomain ha hN Δ₀ (extInterp y y' s), ∀ k : Fin K,
      |(∑ r : BlockExt N a K, (y' r - y r) / (u k - extInterp y y' s r) ^ 2) -
          discreteOp0 (extInterp y y' s) φ φ' φ'' u k| ≤
        discreteOp0 (extInterp y y' s) b b' b'' u k +
          ((1 / Δ₀ ^ 2) *
            wallPhiDeriv2 ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * b (u k) +
            (1 / Δ₀) *
              wallPhiDeriv ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) *
                b' (u k)))
    {M_φ M_φ' B_int C_wall : ℝ} (hMφ : 0 ≤ M_φ) (hMφ' : 0 ≤ M_φ')
    (hCw : 0 ≤ C_wall) (hCw_bd : ∀ v : ℝ, |wallExpDeriv v| ≤ C_wall)
    (hφ_bd : ∀ k : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) k)| < Δ₀ → |φ t| ≤ M_φ)
    (hφ'_int : ∀ u ∈ rigidBlockDomain ha hN Δ₀ (extInterp y y' s),
      ∀ t ∈ Icc (u j₀) (u ⟨j₀.val + m, hj₀⟩), HasDerivAt φ (φ' t) t ∧ |φ' t| ≤ M_φ')
    (hb_int : ∀ u ∈ rigidBlockDomain ha hN Δ₀ (extInterp y y' s),
      ∀ k : Fin K, j₀.val ≤ k.val → k.val ≤ j₀.val + m → b (u k) ≤ B_int) :
    let y_s := extInterp y y' s
    let box := closedBox K (y_s (blockLeftIdx ha hN)) (y_s (blockRightIdx hN))
    let w := wallBlockWeight ha hN Δ₀ y_s
    let Z := wallBlockZ ha hN Δ₀ y_s
    let F := blockGapFn O α j₀ hj₀
    |(∫ u in box, F u * extForce y y' s u * w u) * Z -
      (∫ u in box, F u * w u) * (∫ u in box, extForce y y' s u * w u)| ≤
      ((m : ℝ) * G₁ * R_O * M_φ' + 2 * (m : ℝ) * G₁ * α * B_int) * Z ^ 2 +
        2 * M_O * Z * ((K : ℝ) * (M_φ / Δ₀) * C_wall * (condBlockZ ha hN y_s).toReal *
          (goeCondBlockMeasure ha hN y_s).real
            {u : Fin K → ℝ | ∃ j : Fin K,
              Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}) := by
  intro y_s box w Z F
  have hy_s : y_s ∈ extWeylChamber N a K := extInterp_mem_extWeylChamber hy hy' hs
  have hyLR : y_s (blockLeftIdx ha hN) ≤ y_s (blockRightIdx hN) := by
    have hext := extWeylChamber_def N a K ▸ hy_s
    have hlt : (blockLeftIdx ha hN).1 < (blockRightIdx hN).1 := by
      rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega
    exact (hext _ _ hlt).le
  have hZ_eq : Z = ∫ u in box, w u := wallBlockZ_def ha hN Δ₀ y_s
  have hZ_nn : 0 ≤ Z := by
    rw [hZ_eq]
    exact setIntegral_nonneg (measurableSet_closedBox K _ _)
      fun u _ ↦ wallBlockWeight_nonneg ha hN Δ₀ hy_s u
  have hw_int : IntegrableOn w box :=
    (continuous_wallBlockWeight ha hN Δ₀ y_s).continuousOn.integrableOn_compact
      (isCompact_closedBox K _ _)
  have hF_cont : Continuous F := continuous_blockGapFn hO_smooth.continuous α j₀ hj₀
  have hF_bd : ∀ u, |F u| ≤ M_O := fun u ↦ hO_bd _
  obtain ⟨M₁φ, hM₁φ, hφ'_bd⟩ := exists_uniform_bound_on_block_intervals (le_of_lt hN) Δ₀ hφ'_cont
  obtain ⟨M₀b, hM₀b, hb_bd⟩ := exists_uniform_bound_on_block_intervals (le_of_lt hN) Δ₀ hb_cont
  obtain ⟨M₁b, hM₁b, hb'_bd⟩ := exists_uniform_bound_on_block_intervals (le_of_lt hN) Δ₀ hb'_cont
  set H₁ : (Fin K → ℝ) → ℝ := fun u ↦ -blockDivRig (le_of_lt hN) Δ₀ y_s φ φ' u
  set H₂ : (Fin K → ℝ) → ℝ := fun u ↦ blockDivWall (le_of_lt hN) Δ₀ φ u
  set H₃ : (Fin K → ℝ) → ℝ := fun u ↦ extForce y y' s u + blockDiv0 y_s φ φ' u
  have hsplit : ∀ u, extForce y y' s u = H₁ u + H₂ u + H₃ u := fun u ↦
    extForce_three_term_decomp (le_of_lt hN) Δ₀ y y' s φ φ' u
  have hH₁_int : IntegrableOn (fun u ↦ H₁ u * w u) box := by
    have h := (integrableOn_blockDivRig_mul_wallBlockWeight ha hN hΔ hy_s hφ_m hφ'_m
      hMφ hM₁φ hφ_bd hφ'_bd).neg
    refine h.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [Pi.neg_apply, H₁, w]; ring
  have hH₂_int : IntegrableOn (fun u ↦ H₂ u * w u) box :=
    integrableOn_blockDivWall_mul_wallBlockWeight ha hN hΔ hy_s hφ_m hMφ hφ_bd
  have hH₃_int : IntegrableOn (fun u ↦ H₃ u * w u) box := by
    have h1 := integrableOn_extForce_mul_wallBlockWeight ha hN hΔ hy_s le_rfl le_rfl
    have h2 := integrableOn_blockDiv0_mul_wallBlockWeight ha hN hΔ hy_s hφ_m hφ'_m
      hMφ hM₁φ hφ_bd hφ'_bd
    refine (h1.add h2).congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [Pi.add_apply, H₃, w]; ring
  have hFH₁_int := integrableOn_mul_of_bounded_cont hF_cont.continuousOn hF_bd hH₁_int
  have hFH₂_int := integrableOn_mul_of_bounded_cont hF_cont.continuousOn hF_bd hH₂_int
  have hFH₃_int := integrableOn_mul_of_bounded_cont hF_cont.continuousOn hF_bd hH₃_int
  have hsum_F : ∫ u in box, F u * extForce y y' s u * w u =
      (∫ u in box, F u * H₁ u * w u) + (∫ u in box, F u * H₂ u * w u) +
        (∫ u in box, F u * H₃ u * w u) := by
    have h12 : IntegrableOn (fun u ↦ F u * H₁ u * w u + F u * H₂ u * w u) box :=
      hFH₁_int.add hFH₂_int
    have heq : (fun u ↦ F u * extForce y y' s u * w u) =
        fun u ↦ (F u * H₁ u * w u + F u * H₂ u * w u) + F u * H₃ u * w u := by
      funext u; rw [hsplit u]; ring
    rw [heq, integral_add h12 hFH₃_int, integral_add hFH₁_int hFH₂_int]
  have hsum_H : ∫ u in box, extForce y y' s u * w u =
      (∫ u in box, H₁ u * w u) + (∫ u in box, H₂ u * w u) +
        (∫ u in box, H₃ u * w u) := by
    have h12 : IntegrableOn (fun u ↦ H₁ u * w u + H₂ u * w u) box := hH₁_int.add hH₂_int
    have heq : (fun u ↦ extForce y y' s u * w u) =
        fun u ↦ (H₁ u * w u + H₂ u * w u) + H₃ u * w u := by
      funext u; rw [hsplit u]; ring
    rw [heq, integral_add h12 hH₃_int, integral_add hH₁_int hH₂_int]
  set cov1 := (∫ u in box, F u * H₁ u * w u) * Z -
    (∫ u in box, F u * w u) * (∫ u in box, H₁ u * w u)
  set cov2 := (∫ u in box, F u * H₂ u * w u) * Z -
    (∫ u in box, F u * w u) * (∫ u in box, H₂ u * w u)
  set cov3 := (∫ u in box, F u * H₃ u * w u) * Z -
    (∫ u in box, F u * w u) * (∫ u in box, H₃ u * w u)
  have hcov_eq : (∫ u in box, F u * extForce y y' s u * w u) * Z -
      (∫ u in box, F u * w u) * (∫ u in box, extForce y y' s u * w u) =
      cov1 + cov2 + cov3 := by
    rw [hsum_F, hsum_H]; dsimp only [cov1, cov2, cov3]; ring
  -- Bound Term 1 (`-blockDivRig φ`) via IBP + compact support α-cancellation
  have hterm1 : |cov1| ≤ ((m : ℝ) * G₁ * R_O * M_φ') * Z ^ 2 := by
    have hibp := cov_neg_blockDivRig_eq ha hN hΔ hy_s
      (F := F) (dF := blockGapDeriv O α j₀ hj₀)
      hF_cont.continuousOn
      (fun u _ k ↦ hasDerivAt_blockGapFn hO_smooth α j₀ hj₀ u k)
      (fun k ↦ (continuous_blockGapDeriv hO_smooth α j₀ hj₀ k).continuousOn)
      hφ_m hφ'_m hφ_cont hφ_deriv hφ'_cont
    have hcov1_eq : cov1 =
        (∫ u in box, (∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)) * w u) * Z := hibp
    rw [hcov1_eq, abs_mul, abs_of_nonneg hZ_nn]
    have hpair_int : IntegrableOn
        (fun u ↦ (∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)) * w u) box := by
      have hrew : (fun u ↦ (∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)) * w u) =
          fun u ↦ ∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k) * w u := by
        funext u; rw [Finset.sum_mul]
      rw [hrew]
      refine integrable_finsetSum _ fun k _ ↦ ?_
      have hd_cont : ContinuousOn (blockGapDeriv O α j₀ hj₀ k) box :=
        (continuous_blockGapDeriv hO_smooth α j₀ hj₀ k).continuousOn
      obtain ⟨Md, hMd⟩ := (isCompact_closedBox K _ _).exists_bound_of_continuousOn hd_cont
      refine Integrable.mono' (hw_int.const_mul (max Md 0 * M_φ))
        (((hd_cont.aestronglyMeasurable (measurableSet_closedBox K _ _)).mul
          (hφ_m.comp (measurable_pi_apply k)).aestronglyMeasurable).mul
          (continuous_wallBlockWeight ha hN Δ₀ y_s).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_closedBox K _ _)] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
      by_cases hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
      · have h := hMd u hu; rw [Real.norm_eq_abs] at h
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (h.trans (le_max_left _ _))
            (hφ_bd k (u k) ((rigidBlockBox_def _ _ _ _ _ ▸ hbx) k))
            (abs_nonneg _) (le_max_right _ _))
          (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
      · dsimp only [w]
        rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hbx, mul_zero, mul_zero, mul_zero]
    have hpt1 : ∀ u ∈ box,
        ‖(∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)) * w u‖ ≤
          ((m : ℝ) * G₁ * R_O * M_φ') * w u := fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
      by_cases hdom : u ∈ rigidBlockDomain ha hN Δ₀ y_s
      · have hch := blockChamber_def K _ _ ▸ (rigidBlockDomain_def ha hN Δ₀ y_s ▸ hdom).1
        exact mul_le_mul_of_nonneg_right
          (abs_sum_blockGapDeriv_mul_le hα hG₁ hRO hMφ' hO_grad hO_supp hj₀ hch.1
            (hφ'_int u hdom))
          (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
      · dsimp only [w]; rw [wallBlockWeight_eq_zero_of_not_mem ha hN hΔ hdom, mul_zero, mul_zero]
    have hint_le : |∫ u in box, (∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)) * w u| ≤
        ((m : ℝ) * G₁ * R_O * M_φ') * Z := by
      calc |∫ u in box, (∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)) * w u|
          ≤ ∫ u in box, ‖(∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)) * w u‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (f := fun u ↦ (∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)) * w u)
        _ ≤ ∫ u in box, ((m : ℝ) * G₁ * R_O * M_φ') * w u :=
            setIntegral_mono_on hpair_int.norm (hw_int.const_mul _)
              (measurableSet_closedBox K _ _) hpt1
        _ = ((m : ℝ) * G₁ * R_O * M_φ') * Z := by rw [hZ_eq]; exact integral_const_mul _ _
    calc |∫ u in box, (∑ k : Fin K, blockGapDeriv O α j₀ hj₀ k u * φ (u k)) * w u| * Z
        ≤ (((m : ℝ) * G₁ * R_O * M_φ') * Z) * Z := mul_le_mul_of_nonneg_right hint_le hZ_nn
      _ = ((m : ℝ) * G₁ * R_O * M_φ') * Z ^ 2 := by ring
  -- Bound Term 2 (`blockDivWall φ`) via `LocalizedBlock.setIntegral_abs_wallDiv_le`
  have hterm2 : |cov2| ≤ 2 * M_O * Z * ((K : ℝ) * (M_φ / Δ₀) * C_wall *
      (condBlockZ ha hN y_s).toReal * (goeCondBlockMeasure ha hN y_s).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}) := by
    have hFw_le : |∫ u in box, F u * w u| ≤ M_O * Z := by
      have hFw_int : IntegrableOn (fun u ↦ F u * w u) box :=
        (hF_cont.mul (continuous_wallBlockWeight ha hN Δ₀ y_s)).continuousOn.integrableOn_compact
          (isCompact_closedBox K _ _)
      calc |∫ u in box, F u * w u|
          ≤ ∫ u in box, ‖F u * w u‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun u ↦ F u * w u)
        _ ≤ ∫ u in box, M_O * w u :=
            setIntegral_mono_on hFw_int.norm (hw_int.const_mul M_O)
              (measurableSet_closedBox K _ _) fun u _ ↦ by
                rw [Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
                exact mul_le_mul_of_nonneg_right (hF_bd u)
                  (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
        _ = M_O * Z := by rw [hZ_eq]; exact integral_const_mul _ _
    have hH2_abs_le : |∫ u in box, H₂ u * w u| ≤ ∫ u in box, |H₂ u| * w u := by
      calc |∫ u in box, H₂ u * w u|
          ≤ ∫ u in box, ‖H₂ u * w u‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun u ↦ H₂ u * w u)
        _ = ∫ u in box, |H₂ u| * w u :=
            setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
    have hFH2_abs_le : |∫ u in box, F u * H₂ u * w u| ≤ M_O * ∫ u in box, |H₂ u| * w u := by
      have hH2_norm_eq : (fun u ↦ ‖H₂ u * w u‖) = fun u ↦ |H₂ u| * w u := funext fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
      have habs_int : IntegrableOn (fun u ↦ |H₂ u| * w u) box := by
        rw [← hH2_norm_eq]; exact hH₂_int.norm
      calc |∫ u in box, F u * H₂ u * w u|
          ≤ ∫ u in box, ‖F u * H₂ u * w u‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun u ↦ F u * H₂ u * w u)
        _ ≤ ∫ u in box, M_O * (|H₂ u| * w u) :=
            setIntegral_mono_on hFH₂_int.norm (habs_int.const_mul M_O)
              (measurableSet_closedBox K _ _) fun u _ ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
                calc |F u| * |H₂ u| * w u ≤ M_O * |H₂ u| * w u :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hF_bd u)
                        (abs_nonneg _)) (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
                  _ = M_O * (|H₂ u| * w u) := by ring
        _ = M_O * ∫ u in box, |H₂ u| * w u := integral_const_mul _ _
    have hH2_eq_abs : ∫ u in box, |H₂ u| * w u =
        ∫ u in box, |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
          wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| * w u := by
      refine setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ ?_
      congr 1
      dsimp only [H₂]
      rw [blockDivWall_def]
      have hneg : (∑ j : Fin K, φ (u j) * blockScoreWall (le_of_lt hN) Δ₀ u j) =
          -(∑ j : Fin K, φ (u j) * (1 / Δ₀) *
            wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockScoreWall_def]; ring
      rw [hneg, abs_neg]
    have hwall_bd := setIntegral_abs_wallDiv_le ha hN hΔ hy_s hCw hCw_bd hφ_m hMφ hφ_bd
    have hcov2_bd : |cov2| ≤ 2 * M_O * Z * ∫ u in box, |H₂ u| * w u := by
      dsimp only [cov2]
      calc |(∫ u in box, F u * H₂ u * w u) * Z -
              (∫ u in box, F u * w u) * (∫ u in box, H₂ u * w u)|
          ≤ |(∫ u in box, F u * H₂ u * w u) * Z| +
              |(∫ u in box, F u * w u) * (∫ u in box, H₂ u * w u)| := abs_sub _ _
        _ = |∫ u in box, F u * H₂ u * w u| * Z +
              |∫ u in box, F u * w u| * |∫ u in box, H₂ u * w u| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hZ_nn]
        _ ≤ (M_O * ∫ u in box, |H₂ u| * w u) * Z +
              (M_O * Z) * ∫ u in box, |H₂ u| * w u :=
            add_le_add (mul_le_mul_of_nonneg_right hFH2_abs_le hZ_nn)
              (mul_le_mul hFw_le hH2_abs_le (abs_nonneg _) (mul_nonneg hMO hZ_nn))
        _ = 2 * M_O * Z * ∫ u in box, |H₂ u| * w u := by ring
    exact hcov2_bd.trans (by
      rw [hH2_eq_abs]
      exact mul_le_mul_of_nonneg_left hwall_bd (by positivity))
  -- Bound Term 3 (`extForce + blockDiv0 φ`) via `HolleyFKG` sandwich + `BlockIBP`
  have hterm3 : |cov3| ≤ (2 * (m : ℝ) * G₁ * α * B_int) * Z ^ 2 := by
    set Ω := rigidBlockDomain ha hN Δ₀ y_s
    set M := blockGapEnv (m := m) α G₁ j₀ hj₀
    set W : (Fin K → ℝ) → ℝ := fun u ↦ -blockDivRig (le_of_lt hN) Δ₀ y_s b b' u
    have hM_cont : Continuous M := continuous_blockGapEnv α G₁ j₀ hj₀
    obtain ⟨CM_raw, hCM_raw⟩ :=
      (isCompact_closedBox K _ _).exists_bound_of_continuousOn hM_cont.continuousOn
    have hM_bd : ∀ u ∈ Ω, |M u| ≤ max CM_raw 0 := fun u hu ↦ by
      have hsub := rigidBlockDomain_subset_closedBox ha hN Δ₀ y_s le_rfl le_rfl hu
      have h := hCM_raw u hsub; rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    have hMpF_mono : MonotoneOn (fun u ↦ M u + F u) Ω :=
      monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg ha hN
        (df := fun k u ↦ blockGapEnvCoeff m α G₁ j₀ k + blockGapDeriv O α j₀ hj₀ k u)
        (fun u _ k ↦ (hasDerivAt_blockGapEnv α G₁ j₀ hj₀ u k).fun_add
          (hasDerivAt_blockGapFn hO_smooth α j₀ hj₀ u k))
        (fun u _ k ↦ by
          have habs := abs_blockGapDeriv_le_envCoeff hα hG₁ hO_grad j₀ hj₀ k u
          linarith [(abs_le.mp habs).1])
    have hMmF_mono : MonotoneOn (fun u ↦ M u - F u) Ω :=
      monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg ha hN
        (df := fun k u ↦ blockGapEnvCoeff m α G₁ j₀ k - blockGapDeriv O α j₀ hj₀ k u)
        (fun u _ k ↦ (hasDerivAt_blockGapEnv α G₁ j₀ hj₀ u k).fun_sub
          (hasDerivAt_blockGapFn hO_smooth α j₀ hj₀ u k))
        (fun u _ k ↦ by
          have habs := abs_blockGapDeriv_le_envCoeff hα hG₁ hO_grad j₀ hj₀ k u
          linarith [(abs_le.mp habs).2])
    have hH₃_cont : ContinuousOn H₃ Ω := by
      refine ((continuousOn_extForce ha hN hy_s).mono (by
        dsimp only [Ω]; rw [rigidBlockDomain_def]; exact Set.inter_subset_left)).add ?_
      exact continuousOn_blockDiv0 ha hN hy_s
        (fun k ↦ (hφ_cont k).mono Ioo_subset_Icc_self)
        (fun k ↦ (hφ'_cont k).mono Ioo_subset_Icc_self)
    have hW_cont : ContinuousOn W Ω :=
      (continuousOn_blockDivRig ha hN hΔ hy_s
        (fun k ↦ (hb_cont k).mono Ioo_subset_Icc_self)
        (fun k ↦ (hb'_cont k).mono Ioo_subset_Icc_self)).neg
    have hH₃_deriv : ∀ u ∈ Ω, ∀ k : Fin K,
        HasDerivAt (fun t : ℝ ↦ H₃ (Function.update u k t))
          ((∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2) -
            discreteOp0 y_s φ φ' φ'' u k) (u k) := by
      intro u hu k
      have hu' : u ∈ blockChamber K (y_s (blockLeftIdx ha hN)) (y_s (blockRightIdx hN)) ∩
          rigidBlockBox N a K (le_of_lt hN) Δ₀ := rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu
      have huk_mem : u k ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
          (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀) := by
        have hlt := abs_lt.mp ((rigidBlockBox_def _ _ _ _ _ ▸ hu'.2) k)
        exact ⟨by linarith, by linarith⟩
      have hd1 := hasDerivAt_extForce_coord ha hN hy_s hu'.1 k
      have hd2 := (hasDerivAt_neg_blockDiv0_coord ha hN hy_s hu'.1 k
        (hφ_deriv k (u k) huk_mem) (hφ'_deriv k (u k) huk_mem)).fun_neg
      have hd2' : HasDerivAt (fun t : ℝ ↦ blockDiv0 y_s φ φ' (Function.update u k t))
          (-discreteOp0 y_s φ φ' φ'' u k) (u k) := by
        simpa only [neg_neg] using hd2
      exact (hd1.fun_add hd2').congr_deriv (by ring)
    have hW_deriv : ∀ u ∈ Ω, ∀ k : Fin K,
        HasDerivAt (fun t : ℝ ↦ W (Function.update u k t))
          (discreteOp0 y_s b b' b'' u k +
            ((1 / Δ₀ ^ 2) *
              wallPhiDeriv2 ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) *
                b (u k) +
              (1 / Δ₀) *
                wallPhiDeriv ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) *
                b' (u k))) (u k) := by
      intro u hu k
      have hu' : u ∈ blockChamber K (y_s (blockLeftIdx ha hN)) (y_s (blockRightIdx hN)) ∩
          rigidBlockBox N a K (le_of_lt hN) Δ₀ := rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu
      have huk_mem : u k ∈ Ioo (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
          (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀) := by
        have hlt := abs_lt.mp ((rigidBlockBox_def _ _ _ _ _ ▸ hu'.2) k)
        exact ⟨by linarith, by linarith⟩
      exact hasDerivAt_neg_blockDivRig_coord ha hN hΔ hy_s hu k
        (hb_deriv k (u k) huk_mem) (hb'_deriv k (u k) huk_mem)
    have hWpH_mono : MonotoneOn (fun u ↦ W u + H₃ u) Ω :=
      monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg ha hN
        (fun u hu k ↦ (hW_deriv u hu k).fun_add (hH₃_deriv u hu k))
        (fun u hu k ↦ by
          have hd_le := hdom_op u hu k
          linarith [(abs_le.mp hd_le).1])
    have hWmH_mono : MonotoneOn (fun u ↦ W u - H₃ u) Ω :=
      monotoneOn_rigidBlockDomain_of_hasDerivAt_nonneg ha hN
        (fun u hu k ↦ (hW_deriv u hu k).fun_sub (hH₃_deriv u hu k))
        (fun u hu k ↦ by
          have hd_le := hdom_op u hu k
          linarith [(abs_le.mp hd_le).2])
    have hW_int : IntegrableOn (fun u ↦ W u * w u) box := by
      have h := (integrableOn_blockDivRig_mul_wallBlockWeight ha hN hΔ hy_s hb_m hb'_m
        hM₀b hM₁b hb_bd hb'_bd).neg
      refine h.congr (ae_of_all _ fun u ↦ ?_)
      dsimp only [Pi.neg_apply, W, w]; ring
    have hfkg := abs_cov_le_cov_of_monotone_sandwich hyLR
      (isOpen_rigidBlockDomain ha hN Δ₀ y_s)
      (fun u hu v hv ↦ rigidBlockDomain_sup_inf ha hN Δ₀ y_s hu hv)
      (continuous_wallBlockWeight ha hN Δ₀ y_s).continuousOn
      (fun u _ ↦ wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
      (fun u _ hnot ↦ wallBlockWeight_eq_zero_of_not_mem ha hN hΔ hnot)
      (fun u _ v _ ↦ wallBlockWeight_logSupermodular ha hN Δ₀ hy_s u v)
      hF_cont.continuousOn hM_cont.continuousOn hH₃_cont hW_cont
      hMpF_mono hMmF_mono hWpH_mono hWmH_mono
      hMO (le_max_right CM_raw 0) (fun u _ ↦ hF_bd u) hM_bd hH₃_int hW_int
    have hibp_M := cov_neg_blockDivRig_eq ha hN hΔ hy_s
      (F := M) (dF := fun k _ ↦ blockGapEnvCoeff m α G₁ j₀ k)
      hM_cont.continuousOn
      (fun u _ k ↦ hasDerivAt_blockGapEnv α G₁ j₀ hj₀ u k)
      (fun _ ↦ continuousOn_const)
      hb_m hb'_m hb_cont hb_deriv hb'_cont
    have hb_pair_int : IntegrableOn
        (fun u ↦ (∑ k : Fin K, blockGapEnvCoeff m α G₁ j₀ k * b (u k)) * w u) box := by
      have hrew : (fun u ↦ (∑ k : Fin K, blockGapEnvCoeff m α G₁ j₀ k * b (u k)) * w u) =
          fun u ↦ ∑ k : Fin K, blockGapEnvCoeff m α G₁ j₀ k * b (u k) * w u := by
        funext u; rw [Finset.sum_mul]
      rw [hrew]
      refine integrable_finsetSum _ fun k _ ↦ ?_
      refine Integrable.mono' (hw_int.const_mul (|blockGapEnvCoeff m α G₁ j₀ k| * M₀b))
        (((measurable_const.mul (hb_m.comp (measurable_pi_apply k))).mul
          (continuous_wallBlockWeight ha hN Δ₀ y_s).measurable).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)]
      by_cases hbx : u ∈ rigidBlockBox N a K (le_of_lt hN) Δ₀
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb_bd k (u k) ((rigidBlockBox_def _ _ _ _ _ ▸ hbx) k))
            (abs_nonneg _))
          (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
      · dsimp only [w]
        rw [wallBlockWeight_def, wallFactor_eq_zero_of_not_mem hΔ hbx, mul_zero, mul_zero, mul_zero]
    have hMW_le : (∫ u in box, (∑ k : Fin K, blockGapEnvCoeff m α G₁ j₀ k * b (u k)) * w u) ≤
        (2 * (m : ℝ) * G₁ * α * B_int) * Z := by
      calc (∫ u in box, (∑ k : Fin K, blockGapEnvCoeff m α G₁ j₀ k * b (u k)) * w u)
          ≤ ∫ u in box, (2 * (m : ℝ) * G₁ * α * B_int) * w u :=
            setIntegral_mono_on hb_pair_int (hw_int.const_mul _)
              (measurableSet_closedBox K _ _) fun u _ ↦ by
                by_cases hdom : u ∈ Ω
                · exact mul_le_mul_of_nonneg_right
                    (sum_blockGapEnvCoeff_mul_le hα hG₁ j₀ hj₀ (hb_int u hdom))
                    (wallBlockWeight_nonneg ha hN Δ₀ hy_s u)
                · dsimp only [w]
                  rw [wallBlockWeight_eq_zero_of_not_mem ha hN hΔ hdom, mul_zero, mul_zero]
        _ = (2 * (m : ℝ) * G₁ * α * B_int) * Z := by rw [hZ_eq]; exact integral_const_mul _ _
    have hfkg' : |cov3| ≤ (∫ u in box, M u * W u * w u) * Z -
        (∫ u in box, M u * w u) * (∫ u in box, W u * w u) := by
      dsimp only [cov3]
      rw [hZ_eq]
      exact hfkg
    calc |cov3|
        ≤ (∫ u in box, M u * W u * w u) * Z -
            (∫ u in box, M u * w u) * (∫ u in box, W u * w u) := hfkg'
      _ = (∫ u in box, (∑ k : Fin K, blockGapEnvCoeff m α G₁ j₀ k * b (u k)) * w u) * Z := hibp_M
      _ ≤ ((2 * (m : ℝ) * G₁ * α * B_int) * Z) * Z := mul_le_mul_of_nonneg_right hMW_le hZ_nn
      _ = (2 * (m : ℝ) * G₁ * α * B_int) * Z ^ 2 := by ring
  -- Combine all 3 terms via triangle inequality
  rw [hcov_eq]
  have htri : |cov1 + cov2 + cov3| ≤ |cov1| + |cov2| + |cov3| := by
    linarith [abs_add_le (cov1 + cov2) cov3, abs_add_le cov1 cov2]
  linarith

end ProbabilityTheory
