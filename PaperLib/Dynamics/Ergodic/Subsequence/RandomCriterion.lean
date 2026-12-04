/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Ergodic.Subsequence.Basic
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Nat.Nth

import PaperLib.Dynamics.LinearDynamics.UpperDensity.Extraction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Van der Corput Inequality, Random $L^2$-Ergodic Criterion, and Furstenberg Recurrence

Unweighted Hilbert-space van der Corput inequality with its $L^2$ measure-preserving corollary,
the general random $L^2$-ergodic sequence criterion for dependent $\{0, 1\}$-valued random
variables (following Donoso--Maass--Saavedra-Araya and Frantzikinakis--Lesigne--Wierdl), and
Furstenberg combinatorial recurrence along pointwise universally ergodic subsequences.

## Main declarations

- `PaperLib.Dynamics.norm_sum_Icc_sq_le_vanDerCorput_exact`,
  `PaperLib.Dynamics.norm_sum_Icc_sq_le_vanDerCorput`,
  `PaperLib.Dynamics.integral_sq_sum_Icc_mul_iterate_le_vanDerCorput`: unweighted Hilbert-space
  van der Corput inequalities and $L^2$ measure-preserving decoupling corollary.
- `PaperLib.Dynamics.ae_tendsto_asymptotic_power_weighted_birkhoff_condExp`: asymptotically
  power-weighted Birkhoff pointwise ergodic theorem.
- `PaperLib.Dynamics.ae_isPointwiseUniversallyErgodic_of_random_criterion`: general random
  $L^2$-ergodic sequence criterion yielding almost sure infinitude, pointwise universal
  $L^2$-ergodicity, pointwise universal $L^2$-goodness, and mean $L^2$-ergodicity.
- `PaperLib.Dynamics.frequently_pair_mem_of_isPointwiseUniversallyErgodic`,
  `PaperLib.Dynamics.exists_large_pair_mem_of_isPointwiseUniversallyErgodic`: Furstenberg
  recurrence along pointwise universally ergodic subsequences for sets of positive upper natural
  density.
-/

public section

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
open Dynamics

namespace PaperLib.Dynamics

universe u

/-! ### 1. Unweighted Hilbert-Space Van der Corput Inequality -/

section VanDerCorput

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sum_range_sq_real (w : ℕ → E) (M : ℕ) :
    ‖∑ h ∈ Finset.range M, w h‖ ^ 2 = ∑ h ∈ Finset.range M, ‖w h‖ ^ 2 +
      2 * ∑ h₁ ∈ Finset.range M, ∑ h₂ ∈ Finset.Ico (h₁ + 1) M, ⟪w h₁, w h₂⟫_ℝ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, norm_add_sq_real, ih, Finset.sum_range_succ, sum_inner]
    have hpair :
        ∑ h₁ ∈ Finset.range (M + 1), ∑ h₂ ∈ Finset.Ico (h₁ + 1) (M + 1), ⟪w h₁, w h₂⟫_ℝ =
        (∑ h₁ ∈ Finset.range M, ∑ h₂ ∈ Finset.Ico (h₁ + 1) M, ⟪w h₁, w h₂⟫_ℝ) +
          ∑ h₁ ∈ Finset.range M, ⟪w h₁, w M⟫_ℝ := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h₁ hh₁ ↦ ?_
      rw [Nat.Ico_succ_right_eq_insert_Ico (Nat.succ_le_of_lt (Finset.mem_range.mp hh₁)),
        Finset.sum_insert Finset.right_notMem_Ico, add_comm]
    rw [hpair]; ring

private lemma sum_Icc_shift_window {F : Type*} [AddCommMonoid F] (v : ℕ → F) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (N + M - 1),
      ∑ h ∈ Finset.range M, (if 1 + h ≤ k ∧ k ≤ N + h then v (k - h) else 0) =
      M • ∑ n ∈ Finset.Icc 1 N, v n := by
  rw [Finset.sum_comm]
  have hinner (h : ℕ) (hh : h ∈ Finset.range M) :
      ∑ k ∈ Finset.Icc 1 (N + M - 1), (if 1 + h ≤ k ∧ k ≤ N + h then v (k - h) else 0) =
        ∑ n ∈ Finset.Icc 1 N, v n := by
    have hhM : h < M := Finset.mem_range.mp hh
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 (N + M - 1)).filter (fun k ↦ 1 + h ≤ k ∧ k ≤ N + h) =
        Finset.Icc (1 + h) (N + h) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    exact Finset.sum_bij (fun k _ ↦ k - h)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun n hn ↦ ⟨n + h, by simp only [Finset.mem_Icc] at hn ⊢; omega, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range]

private lemma sum_Icc_offdiag_window (B : ℕ → ℕ → ℝ) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (N + M - 1),
      ∑ h₁ ∈ Finset.range M, ∑ h₂ ∈ Finset.Ico (h₁ + 1) M,
        (if (1 + h₁ ≤ k ∧ k ≤ N + h₁) ∧ (1 + h₂ ≤ k ∧ k ≤ N + h₂)
          then B (k - h₁) (k - h₂) else 0) =
      ∑ m ∈ Finset.Icc 1 (M - 1), ((M - m : ℕ) : ℝ) *
        ∑ n ∈ Finset.Icc 1 (N - m), B (n + m) n := by
  rw [Finset.sum_comm]
  have hstep1 : ∑ h₁ ∈ Finset.range M, ∑ k ∈ Finset.Icc 1 (N + M - 1),
      ∑ h₂ ∈ Finset.Ico (h₁ + 1) M,
        (if (1 + h₁ ≤ k ∧ k ≤ N + h₁) ∧ (1 + h₂ ≤ k ∧ k ≤ N + h₂)
          then B (k - h₁) (k - h₂) else 0) =
      ∑ h₁ ∈ Finset.range M, ∑ h₂ ∈ Finset.Ico (h₁ + 1) M,
        ∑ n ∈ Finset.Icc 1 (N - (h₂ - h₁)), B (n + (h₂ - h₁)) n := by
    refine Finset.sum_congr rfl fun h₁ hh₁ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ hh₂ ↦ ?_
    have hh1 := Finset.mem_range.mp hh₁; have hh2 := Finset.mem_Ico.mp hh₂
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k - h₂)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun n hn ↦ ⟨n + h₂, by simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega,
        by omega⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        rw [show k - h₁ = k - h₂ + (h₂ - h₁) by omega])
  rw [hstep1]
  let g : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Icc 1 (N - m), B (n + m) n
  change ∑ h₁ ∈ Finset.range M, ∑ h₂ ∈ Finset.Ico (h₁ + 1) M, g (h₂ - h₁) =
    ∑ m ∈ Finset.Icc 1 (M - 1), ((M - m : ℕ) : ℝ) * g m
  have hshift (h₁ : ℕ) (hh₁ : h₁ ∈ Finset.range M) :
      ∑ h₂ ∈ Finset.Ico (h₁ + 1) M, g (h₂ - h₁) =
        ∑ m ∈ Finset.Icc 1 (M - 1), (if h₁ + m < M then g m else 0) := by
    rw [← Finset.sum_filter]; have hlt := Finset.mem_range.mp hh₁
    exact Finset.sum_bij (fun h₂ _ ↦ h₂ - h₁)
      (fun h₂ hh₂ ↦ by
        simp only [Finset.mem_Ico] at hh₂; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      (fun a ha b hb hab ↦ by simp only [Finset.mem_Ico] at ha hb; omega)
      (fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        exact ⟨h₁ + m, Finset.mem_Ico.mpr ⟨by omega, hm.2⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl hshift, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 := Finset.mem_Icc.mp hm
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 2
  have hfilt : (Finset.range M).filter (fun h₁ ↦ h₁ + m < M) = Finset.range (M - m) := by
    ext h₁; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.card_range]

/-- **Exact unweighted Hilbert-space van der Corput inequality** for a real inner product space $E$,
vectors $v : \mathbb{N} \to E$, and $1 \le M$, $1 \le N$. -/
theorem norm_sum_Icc_sq_le_vanDerCorput_exact (v : ℕ → E) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, v n‖ ^ 2 ≤
      (((N + M - 1 : ℕ) : ℝ) / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖v n‖ ^ 2 +
      (2 * ((N + M - 1 : ℕ) : ℝ) / (M : ℝ) ^ 2) *
        ∑ m ∈ Finset.Icc 1 (M - 1), ((M - m : ℕ) : ℝ) *
          ∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let U : ℕ → ℕ → E := fun k h ↦ if 1 + h ≤ k ∧ k ≤ N + h then v (k - h) else 0
  have hcs : (M : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, v n‖ ^ 2 ≤
      ((N + M - 1 : ℕ) : ℝ) *
        ∑ k ∈ Finset.Icc 1 (N + M - 1), ‖∑ h ∈ Finset.range M, U k h‖ ^ 2 := by
    have hlhs : (M : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, v n‖ ^ 2 =
        ‖∑ k ∈ Finset.Icc 1 (N + M - 1), ∑ h ∈ Finset.range M, U k h‖ ^ 2 := by
      rw [sum_Icc_shift_window v hM hN, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
        Real.norm_natCast, mul_pow]
    rw [hlhs]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (N + M - 1))
      (fun k ↦ ‖∑ h ∈ Finset.range M, U k h‖) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul] at hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (hsq.trans_eq (mul_comm _ _))
  have hdiag : ∑ k ∈ Finset.Icc 1 (N + M - 1), ∑ h ∈ Finset.range M, ‖U k h‖ ^ 2 =
      (M : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖v n‖ ^ 2 := by
    have hterm (k h : ℕ) :
        ‖U k h‖ ^ 2 = if 1 + h ≤ k ∧ k ≤ N + h then ‖v (k - h)‖ ^ 2 else 0 := by
      dsimp [U]; split_ifs <;> simp
    simp_rw [hterm]; simpa [nsmul_eq_mul] using sum_Icc_shift_window (fun n ↦ ‖v n‖ ^ 2) hM hN
  have hoff : ∑ k ∈ Finset.Icc 1 (N + M - 1), ∑ h₁ ∈ Finset.range M,
      ∑ h₂ ∈ Finset.Ico (h₁ + 1) M, ⟪U k h₁, U k h₂⟫_ℝ =
      ∑ m ∈ Finset.Icc 1 (M - 1), ((M - m : ℕ) : ℝ) *
        ∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ := by
    have hterm (k h₁ h₂ : ℕ) : ⟪U k h₁, U k h₂⟫_ℝ =
        if (1 + h₁ ≤ k ∧ k ≤ N + h₁) ∧ (1 + h₂ ≤ k ∧ k ≤ N + h₂)
          then ⟪v (k - h₁), v (k - h₂)⟫_ℝ else 0 := by
      dsimp only [U]; split_ifs <;> first | rfl | tauto | simp
    simp_rw [hterm]; exact sum_Icc_offdiag_window (fun i j ↦ ⟪v i, v j⟫_ℝ) hM hN
  have hexpand : ∑ k ∈ Finset.Icc 1 (N + M - 1), ‖∑ h ∈ Finset.range M, U k h‖ ^ 2 =
      (M : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖v n‖ ^ 2 +
      2 * ∑ m ∈ Finset.Icc 1 (M - 1), ((M - m : ℕ) : ℝ) *
        ∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ := by
    rw [Finset.sum_congr rfl fun k _ ↦ norm_sum_range_sq_real (U k) M,
      Finset.sum_add_distrib, ← Finset.mul_sum, hdiag, hoff]
  rw [hexpand] at hcs
  have hdiv := mul_le_mul_of_nonneg_right hcs (inv_nonneg.mpr (sq_nonneg (M : ℝ)))
  rw [show (M : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, v n‖ ^ 2 * ((M : ℝ) ^ 2)⁻¹ =
    ‖∑ n ∈ Finset.Icc 1 N, v n‖ ^ 2 by field_simp [hMp.ne']] at hdiv
  exact hdiv.trans_eq (by field_simp [hMp.ne'])

/-- **Simplified unweighted Hilbert-space van der Corput inequality**: for a real inner product
space $E$, $v : \mathbb{N} \to E$, and $1 \le M$, $1 \le N$,
$\|\sum_{n=1}^N v_n\|^2 \le \frac{N+M}{M} \sum_{n=1}^N \|v_n\|^2 +
\frac{2(N+M)}{M} \sum_{m=1}^M |\sum_{n=1}^{N-m} \langle v_{n+m}, v_n\rangle|$. -/
theorem norm_sum_Icc_sq_le_vanDerCorput (v : ℕ → E) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, v n‖ ^ 2 ≤
      (((N + M : ℕ) : ℝ) / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖v n‖ ^ 2 +
      (2 * ((N + M : ℕ) : ℝ) / (M : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ| := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hNM : ((N + M - 1 : ℕ) : ℝ) ≤ ((N + M : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le (N + M) 1
  have hex := norm_sum_Icc_sq_le_vanDerCorput_exact v hM hN
  have ht1 : (((N + M - 1 : ℕ) : ℝ) / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖v n‖ ^ 2 ≤
      (((N + M : ℕ) : ℝ) / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖v n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNM hMp.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have ht2 : ∑ m ∈ Finset.Icc 1 (M - 1), ((M - m : ℕ) : ℝ) *
        ∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ ≤
      (M : ℝ) * ∑ m ∈ Finset.Icc 1 M,
        |∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ| := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun m _ ↦
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M m) (abs_nonneg _))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le M 1))
        fun _ _ _ ↦ mul_nonneg hMp.le (abs_nonneg _))
  have ht2' : (2 * ((N + M - 1 : ℕ) : ℝ) / (M : ℝ) ^ 2) *
        ∑ m ∈ Finset.Icc 1 (M - 1), ((M - m : ℕ) : ℝ) *
          ∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ ≤
      (2 * ((N + M : ℕ) : ℝ) / (M : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ| := by
    have h1 := mul_le_mul_of_nonneg_left ht2
      (by positivity : 0 ≤ 2 * ((N + M - 1 : ℕ) : ℝ) / (M : ℝ) ^ 2)
    have h2 : (2 * ((N + M - 1 : ℕ) : ℝ) / (M : ℝ) ^ 2) * ((M : ℝ) *
        ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ|) =
        (2 * ((N + M - 1 : ℕ) : ℝ) / (M : ℝ)) *
          ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ| := by
      field_simp [hMp.ne']
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hMp.le)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  linarith

/-- **$L^2$ measure-preserving van der Corput decoupling corollary**: for any measure-preserving
system $(X, \mu, T)$, $f \in L^2(\mu)$, scalar weights $Y : \mathbb{N} \to \mathbb{R}$, and
$1 \le M, N$, the $L^2$-norm squared of $\sum_{n=1}^N Y_n f \circ T^n$ is bounded by a purely
scalar expression in $Y$ times $\int f^2\,d\mu$. -/
theorem integral_sq_sum_Icc_mul_iterate_le_vanDerCorput {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ}
    (hf : MemLp f 2 μ) (Y : ℕ → ℝ) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ∫ x, (∑ n ∈ Finset.Icc 1 N, Y n * f (T^[n] x)) ^ 2 ∂μ ≤
      ((((N + M : ℕ) : ℝ) / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (Y n) ^ 2 +
        (2 * ((N + M : ℕ) : ℝ) / (M : ℝ)) *
          ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N - m), Y (n + m) * Y n|) *
      ∫ x, (f x) ^ 2 ∂μ := by
  let fLp : Lp ℝ 2 μ := hf.toLp f
  let U : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ T hT
  let v : ℕ → Lp ℝ 2 μ := fun n ↦ Y n • (U^[n] fLp)
  have hnorm_sq (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ x, ((g : X → ℝ) x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
  have hf_norm_sq : ‖fLp‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := (hnorm_sq fLp).trans
    (integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only [fLp]; rw [hx]))
  have hU_iter_norm (n : ℕ) : ‖U^[n] fLp‖ = ‖fLp‖ := by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', U.norm_map, ih]
  have hU_iter_inner (n m : ℕ) : ⟪U^[n + m] fLp, U^[n] fLp⟫_ℝ = ⟪U^[m] fLp, fLp⟫_ℝ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + m = (n + m) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', U.inner_map_map, ih]
  have hv_norm_sq (n : ℕ) : ‖v n‖ ^ 2 = (Y n) ^ 2 * ‖fLp‖ ^ 2 := by
    dsimp [v]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hU_iter_norm]
  have hv_inner (n m : ℕ) : ⟪v (n + m), v n⟫_ℝ = (Y (n + m) * Y n) * ⟪U^[m] fLp, fLp⟫_ℝ := by
    dsimp [v]; rw [real_inner_smul_left, real_inner_smul_right, hU_iter_inner]; ring
  have hsum_ae : ((∑ n ∈ Finset.Icc 1 N, v n : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ ∑ n ∈ Finset.Icc 1 N, Y n * f (T^[n] x) := by
    have hU_ae (n : ℕ) : ((U^[n] fLp : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x ↦ f (T^[n] x) := by
      induction n with
      | zero => exact hf.coeFn_toLp
      | succ k ih =>
        have hstep : U (U^[k] fLp) = Lp.compMeasurePreserving T hT (U^[k] fLp) :=
          Lp.compMeasurePreservingₗᵢ_apply ℝ hT (U^[k] fLp)
        rw [Function.iterate_succ_apply', hstep]
        filter_upwards [Lp.coeFn_compMeasurePreserving (U^[k] fLp) hT,
          hT.quasiMeasurePreserving.ae_eq_comp ih] with x hx1 hx2
        simpa [Function.iterate_succ_apply, Function.comp_apply] using hx1.trans hx2
    have h2 (n : ℕ) : ((v n : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x ↦ Y n * f (T^[n] x) := by
      filter_upwards [Lp.coeFn_smul (Y n) (U^[n] fLp), hU_ae n] with x hx1 hx2
      simpa [v, smul_eq_mul] using hx1.trans (congrArg (Y n * ·) hx2)
    have hfin (s : Finset ℕ) : ((∑ n ∈ s, v n : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
        fun x ↦ ∑ n ∈ s, Y n * f (T^[n] x) := by
      induction s using Finset.induction with
      | empty => exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by simpa using hx
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (v a) (∑ n ∈ s, v n), h2 a, ih] with x hx1 hx2 hx3
        simp only [Pi.add_apply, Finset.sum_insert ha] at hx1 ⊢; rw [hx1, hx2, hx3]
    exact hfin (Finset.Icc 1 N)
  have hlhs_eq : ∫ x, (∑ n ∈ Finset.Icc 1 N, Y n * f (T^[n] x)) ^ 2 ∂μ =
      ‖∑ n ∈ Finset.Icc 1 N, v n‖ ^ 2 := by
    rw [hnorm_sq]
    exact integral_congr_ae (hsum_ae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hvdc := norm_sum_Icc_sq_le_vanDerCorput v hM hN
  rw [hlhs_eq, ← hf_norm_sq]
  have hterm1 : ∑ n ∈ Finset.Icc 1 N, ‖v n‖ ^ 2 =
      (∑ n ∈ Finset.Icc 1 N, (Y n) ^ 2) * ‖fLp‖ ^ 2 := by
    simp_rw [hv_norm_sq, ← Finset.sum_mul]
  have hsum2 : ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N - m), ⟪v (n + m), v n⟫_ℝ| ≤
      (∑ m ∈ Finset.Icc 1 M,
        |∑ n ∈ Finset.Icc 1 (N - m), Y (n + m) * Y n|) * ‖fLp‖ ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
    simp_rw [hv_inner, ← Finset.sum_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [hU_iter_norm, sq])) (abs_nonneg _)
  have hcalc := hvdc.trans (add_le_add (by rw [hterm1])
    (mul_le_mul_of_nonneg_left hsum2 (by positivity)))
  linarith

end VanDerCorput

/-! ### 2. Asymptotically Power-Weighted Birkhoff Theorem & Random $L^2$-Ergodic Criterion -/

section RandomCriterion

/-- **Asymptotically power-weighted Birkhoff pointwise ergodic theorem**: if $w_n / n^{-a} \to c_0$
with $c_0 > 0$ and $a \in [0, 1)$, then for every integrable $f : X \to \mathbb{R}$ on a finite
measure-preserving system $(X, \mu, T)$,
$\frac{1-a}{c_0 N^{1-a}} \sum_{n=1}^N w_n f(T^n x) \to \mu[f \mid \mathcal{I}_T](x)$
$\mu$-almost everywhere. -/
theorem ae_tendsto_asymptotic_power_weighted_birkhoff_condExp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) {a c₀ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hc₀ : 0 < c₀) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ ↦ w n / (n : ℝ) ^ (-a)) atTop (nhds c₀)) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) *
      ∑ n ∈ Finset.Icc 1 N, w n * f (T^[n] x))
      atTop (nhds (μ[f | MeasurableSpace.invariants T] x)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  filter_upwards [ae_tendsto_power_weighted_birkhoff_condExp hT hf ha0 ha1,
    ae_tendsto_power_weighted_birkhoff_condExp hT hf.abs ha0 ha1] with x hfx habsx
  have herr : Tendsto (fun N : ℕ ↦ ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) *
      ∑ n ∈ Finset.Icc 1 N, (w n - c₀ * (n : ℝ) ^ (-a)) * f (T^[n] x)) atTop (nhds 0) := by
    let B : ℝ := max (μ[fun y ↦ |f y| | MeasurableSpace.invariants T] x) 0 + 1
    have hB_pos : 0 < B := by positivity
    have habs_bdd : ∀ᶠ N : ℕ in atTop, ((1 - a) / (N : ℝ) ^ (1 - a)) *
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * |f (T^[n] x)| ≤ B :=
      (habsx.eventually (Iio_mem_nhds (by
        dsimp [B]
        linarith [le_max_left (μ[fun y ↦ |f y| | MeasurableSpace.invariants T] x) 0]))).mono
        fun _ h ↦ h.le
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := ε * c₀ / (2 * B); have hδ : 0 < δ := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hw δ hδ
    let C : ℝ := ∑ n ∈ Finset.Icc 1 M, |w n - c₀ * (n : ℝ) ^ (-a)| * |f (T^[n] x)|
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
    have htail : Tendsto (fun N : ℕ ↦ ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) * C)
        atTop (nhds 0) := by
      have hinv := (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop h1a).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul ((1 - a) / c₀ * C)
      rw [mul_zero] at hinv; exact hinv.congr fun N ↦ by dsimp only [Function.comp_apply]; ring
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp habs_bdd
    refine ⟨max (max (M + 1) N₁) N₂, fun N hN ↦ ?_⟩
    have hpow : (0 : ℝ) < (N : ℝ) ^ (1 - a) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (div_pos h1a (mul_pos hc₀ hpow))]
    have hsum_le : |∑ n ∈ Finset.Icc 1 N, (w n - c₀ * (n : ℝ) ^ (-a)) * f (T^[n] x)| ≤
        C + δ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * |f (T^[n] x)| := by
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
        rw [Finset.disjoint_left]; intro n hn1 hn2; simp only [Finset.mem_Icc] at hn1 hn2; omega
      have h1 : |∑ n ∈ Finset.Icc 1 N, (w n - c₀ * (n : ℝ) ^ (-a)) * f (T^[n] x)| ≤
          C + ∑ n ∈ Finset.Icc (M + 1) N, |w n - c₀ * (n : ℝ) ^ (-a)| * |f (T^[n] x)| := by
        rw [← Finset.sum_union hdisj, ← hsplit]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      have h2 : ∑ n ∈ Finset.Icc (M + 1) N, |w n - c₀ * (n : ℝ) ^ (-a)| * |f (T^[n] x)| ≤
          δ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * |f (T^[n] x)| := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
          fun n _ _ ↦ mul_nonneg hδ.le (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            (abs_nonneg _)))
        have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hnp : (0 : ℝ) < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
        have hbd : |w n / (n : ℝ) ^ (-a) - c₀| < δ := by
          simpa [Real.dist_eq] using hM n (by have := (Finset.mem_Icc.mp hn).1; omega)
        have hwn : |w n - c₀ * (n : ℝ) ^ (-a)| < δ * (n : ℝ) ^ (-a) := by
          have heq : |w n - c₀ * (n : ℝ) ^ (-a)| =
              |w n / (n : ℝ) ^ (-a) - c₀| * (n : ℝ) ^ (-a) := by
            rw [← abs_of_pos hnp, ← abs_mul, sub_mul, abs_of_pos hnp,
              div_mul_cancel₀ _ hnp.ne']
          rw [heq]; exact mul_lt_mul_of_pos_right hbd hnp
        exact (mul_le_mul_of_nonneg_right hwn.le (abs_nonneg _)).trans_eq (by ring)
      linarith
    have hC_lt : ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) * C < ε / 2 := by
      have hbd := hN₁ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (div_nonneg h1a.le (mul_nonneg hc₀.le hpow.le)) hC_nn)] at hbd
    have hsecond : ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) *
        (δ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * |f (T^[n] x)|) ≤ ε / 2 :=
      ((by ring : ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) *
          (δ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * |f (T^[n] x)|) =
        (δ / c₀) * (((1 - a) / (N : ℝ) ^ (1 - a)) *
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * |f (T^[n] x)|)).trans_le
        (mul_le_mul_of_nonneg_left (hN₂ N (le_trans (le_max_right _ _) hN))
          (by positivity))).trans_eq
        (by dsimp [δ]; field_simp [hc₀.ne', hB_pos.ne'])
    have hfinal := mul_le_mul_of_nonneg_left hsum_le
      (div_nonneg h1a.le (mul_nonneg hc₀.le hpow.le))
    linarith
  have hcomb := hfx.add herr; rw [add_zero] at hcomb
  refine hcomb.congr fun N ↦ ?_
  have hsum_eq : c₀ * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-a) * f (T^[n] x)) +
      ∑ n ∈ Finset.Icc 1 N, (w n - c₀ * (n : ℝ) ^ (-a)) * f (T^[n] x) =
      ∑ n ∈ Finset.Icc 1 N, w n * f (T^[n] x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hsum_eq]; field_simp [hc₀.ne']

private lemma half_le_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hlt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using hx)
  linarith

private lemma summable_floor_pow_rpow_neg {γ δ : ℝ} (hγ : 1 < γ) (hδ : 0 < δ) :
    Summable (fun r : ℕ ↦ ((⌊γ ^ r⌋₊ : ℝ) ^ (-δ))) := by
  have hgeom : Summable (fun r : ℕ ↦ (2 : ℝ) ^ δ * (γ ^ (-δ)) ^ r) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_lt_one_of_one_lt_of_neg hγ (neg_lt_zero.mpr hδ))).mul_left _
  refine Summable.of_nonneg_of_le (fun r ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun r ↦ ?_)
    hgeom
  have hfl := half_le_floor_of_one_le (one_le_pow₀ hγ.le (n := r))
  calc ((⌊γ ^ r⌋₊ : ℝ) ^ (-δ))
      ≤ (γ ^ r / 2) ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hfl (neg_nonpos.mpr hδ.le)
    _ = (γ ^ r) ^ (-δ) / (2 : ℝ) ^ (-δ) := Real.div_rpow (by positivity) (by norm_num) (-δ)
    _ = (2 : ℝ) ^ δ * (γ ^ (-δ)) ^ r := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm,
          ← Real.rpow_natCast γ r, ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast (γ ^ (-δ)) r, ← Real.rpow_mul (by linarith),
          mul_comm (-δ) (r : ℝ)]

private lemma ae_summable_of_summable_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF_int : ∀ r, Integrable (F r) P) (hF_nn : ∀ r ω, 0 ≤ F r ω)
    (hsum : Summable (fun r ↦ ∫ ω, F r ω ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun r ↦ F r ω) := by
  have hfin : ∫⁻ ω, ∑' r, ENNReal.ofReal (F r ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun r ↦ (hF_int r).aemeasurable.ennreal_ofReal]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hF_int _) (Eventually.of_forall (hF_nn _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ integral_nonneg (hF_nn r)) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun r ↦
    (hF_int r).aemeasurable.ennreal_ofReal) hfin] with ω hω
  exact (ENNReal.summable_toReal hω.ne).congr fun r ↦ ENNReal.toReal_ofReal (hF_nn r ω)

private lemma sum_Icc_indicator_eq_sum_range_nth (x : ℕ → ℝ)
    (hx01 : ∀ n, x n = 0 ∨ x n = 1)
    (hinf : {n : ℕ | 1 ≤ n ∧ x n = 1}.Infinite) (g : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (∑ n ∈ Finset.Icc 1 (Nat.nth (fun n ↦ 1 ≤ n ∧ x n = 1) (K - 1)), x n = (K : ℝ)) ∧
    (∑ n ∈ Finset.Icc 1 (Nat.nth (fun n ↦ 1 ≤ n ∧ x n = 1) (K - 1)), x n * g n =
      ∑ j ∈ Finset.range K, g (Nat.nth (fun n ↦ 1 ≤ n ∧ x n = 1) j)) := by
  classical
  let P : ℕ → Prop := fun n ↦ 1 ≤ n ∧ x n = 1; have hinf' : (Set.ofPred P).Infinite := hinf
  let a : ℕ → ℕ := Nat.nth P; have ha_mono : StrictMono a := Nat.nth_strictMono hinf'
  have ha_mem (j : ℕ) : 1 ≤ a j ∧ x (a j) = 1 := Nat.nth_mem_of_infinite hinf' j
  let S : Finset ℕ := (Finset.Icc 1 (a (K - 1))).filter (fun n ↦ x n = 1)
  have hsum_gen (h : ℕ → ℝ) :
      ∑ n ∈ Finset.Icc 1 (a (K - 1)), x n * h n = ∑ j ∈ Finset.range K, h (a j) := by
    have hfilt : ∑ n ∈ Finset.Icc 1 (a (K - 1)), x n * h n = ∑ n ∈ S, h n := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by rcases hx01 n with h0 | h1 <;> simp [*]
    rw [hfilt]; symm
    refine Finset.sum_bij (fun j _ ↦ a j)
      (fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        have hjk : j ≤ K - 1 := by have := Finset.mem_range.mp hj; omega
        exact ⟨⟨(ha_mem j).1, ha_mono.monotone hjk⟩, (ha_mem j).2⟩)
      (fun _ _ _ _ heq ↦ ha_mono.injective heq)
      (fun n hn ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
        have hPn : P n := ⟨hn.1.1, hn.2⟩
        refine ⟨Nat.count P n, Finset.mem_range.mpr ?_, Nat.nth_count hPn⟩
        have hle : Nat.count P n ≤ K - 1 := by
          by_contra hgt; push Not at hgt
          have hlt : a (K - 1) < n := (ha_mono hgt).trans_eq (Nat.nth_count hPn)
          omega
        omega)
      (fun _ _ ↦ rfl)
  exact ⟨by simpa using hsum_gen (fun _ ↦ 1), hsum_gen g⟩

private lemma tendsto_weighted_nonneg_of_random {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {x σ : ℕ → ℝ} {a c₀ b : ℝ} (ha0 : 0 ≤ a) (hc₀ : 0 < c₀)
    (hba : a < b) (hb1 : b < 1) (hx_nn : ∀ n, 1 ≤ n → 0 ≤ x n)
    (hσ_asymp : Tendsto (fun n : ℕ ↦ σ n / (n : ℝ) ^ (-a)) atTop (nhds c₀)) {Cx : ℝ}
    (hY2 : ∀ N, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (x n - σ n) ^ 2 ≤ Cx * (N : ℝ) ^ (1 - a))
    (hV'_sum : ∀ k : ℕ, Summable (fun r : ℕ ↦
      let N := ⌊(1 + ((k : ℝ) + 1)⁻¹) ^ r⌋₊
      (N : ℝ) ^ (-1 + 2 * a - b) * ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ b⌋₊,
        |∑ n ∈ Finset.Icc 1 (N - m), (x (n + m) - σ (n + m)) * (x n - σ n)|))
    {g : X → ℝ} (hg : MemLp g 2 μ) (hg_nn : ∀ z, 0 ≤ g z) :
    ∀ᵐ z ∂μ, Tendsto (fun N : ℕ ↦ ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) *
      ∑ n ∈ Finset.Icc 1 N, x n * g (T^[n] z))
      atTop (nhds (μ[g | MeasurableSpace.invariants T] z)) := by
  have ha1' : a < 1 := by linarith
  have h1a : 0 < 1 - a := by linarith
  let Y : ℕ → ℝ := fun n ↦ x n - σ n; let γ : ℕ → ℝ := fun k ↦ 1 + ((k : ℝ) + 1)⁻¹
  have hγ_gt (k : ℕ) : 1 < γ k := lt_add_of_pos_right 1 (inv_pos.mpr (by positivity))
  have hγ_tend : Tendsto γ atTop (nhds 1) := by
    simpa [γ] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hY_lac (k : ℕ) : ∀ᵐ z ∂μ, Tendsto (fun r : ℕ ↦ (⌊(γ k) ^ r⌋₊ : ℝ) ^ (-(1 - a)) *
      ∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ r⌋₊, Y n * g (T^[n] z)) atTop (nhds 0) := by
    let N : ℕ → ℕ := fun r ↦ ⌊(γ k) ^ r⌋₊
    let F : ℕ → X → ℝ := fun r z ↦
      ((N r : ℝ) ^ (-(1 - a)) * ∑ n ∈ Finset.Icc 1 (N r), Y n * g (T^[n] z)) ^ 2
    have hF_int (r : ℕ) : Integrable (F r) μ := by
      have hsum : MemLp (∑ n ∈ Finset.Icc 1 (N r), fun z ↦ Y n * g (T^[n] z)) 2 μ :=
        memLp_finsetSum' _ fun n _ ↦ (hg.comp_measurePreserving (hT.iterate n)).const_mul (Y n)
      have hsc : MemLp (fun z ↦ (N r : ℝ) ^ (-(1 - a)) *
          ∑ n ∈ Finset.Icc 1 (N r), Y n * g (T^[n] z)) 2 μ := by
        simpa [Finset.sum_apply] using hsum.const_mul ((N r : ℝ) ^ (-(1 - a)))
      exact hsc.integrable_sq
    have hF_bound (r : ℕ) : ∫ z, F r z ∂μ ≤
        (4 * Cx * (N r : ℝ) ^ (a - b) + 8 * ((N r : ℝ) ^ (-1 + 2 * a - b) *
          ∑ m ∈ Finset.Icc 1 ⌊(N r : ℝ) ^ b⌋₊,
            |∑ n ∈ Finset.Icc 1 (N r - m), Y (n + m) * Y n|)) * ∫ z, (g z) ^ 2 ∂μ := by
      have hNr1 : 1 ≤ N r := Nat.le_floor (by simpa using one_le_pow₀ (hγ_gt k).le (n := r))
      have hNrp : (0 : ℝ) < N r := Nat.cast_pos.mpr hNr1
      have hNr_ge1 : (1 : ℝ) ≤ N r := by exact_mod_cast hNr1
      let M : ℕ := ⌊(N r : ℝ) ^ b⌋₊
      have hMb_ge1 : 1 ≤ (N r : ℝ) ^ b := Real.one_le_rpow hNr_ge1 (by linarith)
      have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hMb_ge1)
      have hM_le_N : (M : ℝ) ≤ (N r : ℝ) := (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hNr_ge1 hb1.le).trans_eq (Real.rpow_one _))
      have hNM_ratio : (((N r + M : ℕ) : ℝ) / (M : ℝ)) ≤ 4 * (N r : ℝ) ^ (1 - b) := by
        have hnum : ((N r + M : ℕ) : ℝ) ≤ 2 * (N r : ℝ) := by push_cast; linarith
        exact (div_le_div₀ (by positivity) hnum (by positivity)
          (half_le_floor_of_one_le hMb_ge1)).trans_eq
          (by rw [Real.rpow_sub hNrp, Real.rpow_one]; ring)
      have hvdc := integral_sq_sum_Icc_mul_iterate_le_vanDerCorput hT hg Y hM1 hNr1
      have hpull : ∫ z, F r z ∂μ = (N r : ℝ) ^ (-2 + 2 * a) *
          ∫ z, (∑ n ∈ Finset.Icc 1 (N r), Y n * g (T^[n] z)) ^ 2 ∂μ := by
        simp only [F, mul_pow, integral_const_mul]
        congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNrp.le]; congr 1; push_cast; ring
      rw [hpull]
      have hpow1 : (N r : ℝ) ^ (-2 + 2 * a) * ((4 * (N r : ℝ) ^ (1 - b)) *
          (Cx * (N r : ℝ) ^ (1 - a))) = 4 * Cx * (N r : ℝ) ^ (a - b) := by
        have h1 : (N r : ℝ) ^ (-2 + 2 * a) * (N r : ℝ) ^ (1 - b) * (N r : ℝ) ^ (1 - a) =
            (N r : ℝ) ^ (a - b) := by
          rw [← Real.rpow_add hNrp, ← Real.rpow_add hNrp]; congr 1; ring
        linear_combination 4 * Cx * h1
      have hpow2 : (N r : ℝ) ^ (-2 + 2 * a) * (2 * (4 * (N r : ℝ) ^ (1 - b))) =
          8 * (N r : ℝ) ^ (-1 + 2 * a - b) := by
        have h1 : (N r : ℝ) ^ (-2 + 2 * a) * (N r : ℝ) ^ (1 - b) =
            (N r : ℝ) ^ (-1 + 2 * a - b) := by rw [← Real.rpow_add hNrp]; congr 1; ring
        linear_combination 8 * h1
      have hstep : ((N r : ℝ) ^ (-2 + 2 * a)) *
          ((((N r + M : ℕ) : ℝ) / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 (N r), (Y n) ^ 2 +
            (2 * ((N r + M : ℕ) : ℝ) / (M : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N r - m), Y (n + m) * Y n|) ≤
          4 * Cx * (N r : ℝ) ^ (a - b) + 8 * ((N r : ℝ) ^ (-1 + 2 * a - b) *
            ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N r - m), Y (n + m) * Y n|) := by
        have h1 := mul_le_mul hNM_ratio (hY2 (N r) hNr1)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        have h2 : (2 * ((N r + M : ℕ) : ℝ) / (M : ℝ)) *
            ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N r - m), Y (n + m) * Y n| ≤
            (2 * (4 * (N r : ℝ) ^ (1 - b))) *
            ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 (N r - m), Y (n + m) * Y n| :=
          mul_le_mul_of_nonneg_right
            (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hNM_ratio (by norm_num))
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
          (Real.rpow_nonneg hNrp.le (-2 + 2 * a))).trans_eq ?_
        rw [mul_add, hpow1, ← mul_assoc, hpow2]; ring
      exact (mul_le_mul_of_nonneg_left hvdc (Real.rpow_nonneg hNrp.le _)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hstep (integral_nonneg fun _ ↦ sq_nonneg _))
    have hsum_int : Summable (fun r ↦ ∫ z, F r z ∂μ) := by
      have hs1 : Summable (fun r ↦ (4 * Cx * (N r : ℝ) ^ (a - b)) * ∫ z, (g z) ^ 2 ∂μ) :=
        (((summable_floor_pow_rpow_neg (hγ_gt k) (by linarith : 0 < b - a)).mul_left
          (4 * Cx)).mul_right (∫ z, (g z) ^ 2 ∂μ)).congr fun _ ↦ by
            rw [show -(b - a) = a - b by ring]
      exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (fun r ↦ (hF_bound r).trans_eq (add_mul _ _ _))
        (hs1.add (((hV'_sum k).mul_left 8).mul_right (∫ z, (g z) ^ 2 ∂μ)))
    filter_upwards [ae_summable_of_summable_integral hF_int
      (fun _ _ ↦ sq_nonneg _) hsum_int] with z hz
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hz.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun r ↦ by
      dsimp only [Function.comp_apply, F, N]; rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs])
  have hsub (k : ℕ) : ∀ᵐ z ∂μ, Tendsto (fun r : ℕ ↦
      (∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ r⌋₊, x n * g (T^[n] z)) /
        ((c₀ / (1 - a)) * (⌊(γ k) ^ r⌋₊ : ℝ) ^ (1 - a)))
      atTop (nhds (μ[g | MeasurableSpace.invariants T] z)) := by
    have hfl_tend : Tendsto (fun r : ℕ ↦ ⌊(γ k) ^ r⌋₊) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro B
      obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
        (hγ_gt k)).eventually (eventually_ge_atTop (B : ℝ)))
      exact ⟨R, fun r hr ↦ Nat.le_floor (hR r hr)⟩
    filter_upwards [hY_lac k, ae_tendsto_asymptotic_power_weighted_birkhoff_condExp hT
      (hg.integrable (by norm_num)) ha0 ha1' hc₀ hσ_asymp] with z hzY hzσ
    have h1 := (hzY.const_mul ((1 - a) / c₀)).add (hzσ.comp hfl_tend)
    rw [mul_zero, zero_add] at h1; refine h1.congr fun r ↦ ?_
    have hNr : (0 : ℝ) < (⌊(γ k) ^ r⌋₊ : ℝ) :=
      Nat.cast_pos.mpr (Nat.le_floor (by simpa using one_le_pow₀ (hγ_gt k).le (n := r)))
    have hpow : (0 : ℝ) < (⌊(γ k) ^ r⌋₊ : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos hNr _
    have hsum_add : ∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ r⌋₊, Y n * g (T^[n] z) +
        ∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ r⌋₊, σ n * g (T^[n] z) =
        ∑ n ∈ Finset.Icc 1 ⌊(γ k) ^ r⌋₊, x n * g (T^[n] z) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [Y]; ring
    dsimp only [Function.comp_apply]; rw [Real.rpow_neg hNr.le, ← div_eq_inv_mul, ← hsum_add]
    field_simp [hc₀.ne', h1a.ne', hpow.ne']
  have hW_mono : Monotone (fun N : ℕ ↦ (c₀ / (1 - a)) * (N : ℝ) ^ (1 - a)) := fun m n hmn ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) h1a.le)
      (by positivity)
  have hW_pos (N : ℕ) (hN : 1 ≤ N) : 0 < (c₀ / (1 - a)) * (N : ℝ) ^ (1 - a) :=
    mul_pos (div_pos hc₀ h1a) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hW_ratio : Tendsto (fun t : ℝ ↦ limsup (fun m : ℕ ↦
      ((c₀ / (1 - a)) * (⌊t ^ (m + 1)⌋₊ : ℝ) ^ (1 - a)) /
        ((c₀ / (1 - a)) * (⌊t ^ m⌋₊ : ℝ) ^ (1 - a))) atTop)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    simpa [mul_div_mul_left _ _ (div_pos hc₀ h1a).ne'] using
      tendsto_limsup_rpow_lacunary_ratio (1 - a)
  filter_upwards [ae_tendsto_div_sum_Icc_of_lacunary
    (fun n hn ↦ Eventually.of_forall fun z ↦ mul_nonneg (hx_nn n hn) (hg_nn _))
    hW_mono hW_pos hW_ratio hγ_gt hγ_tend hsub] with z hz
  refine hz.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hpow : (0 : ℝ) < (N : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  field_simp [hc₀.ne', h1a.ne', hpow.ne']

/-- **Random $L^2$-ergodic sequence criterion** (Donoso--Maass--Saavedra-Araya /
Frantzikinakis--Lesigne--Wierdl): if $(X_n)$ are $\{0, 1\}$-valued random variables with
$\sigma_n = \mathbb{E}[X_n] \sim c_0 n^{-a}$ ($0 < a$, $2a < b < 1$, $c_0 > 0$), satisfying
the strong law of large numbers $\sum_{n=1}^N X_n / \sum_{n=1}^N \sigma_n \to 1$ a.s. and the
$L^1$ van der Corput correlation decay bound
$\mathbb{E}[\sum_{m=1}^{\lfloor N^b \rfloor} |\sum_{n=1}^{N-m} Y_{n+m} Y_n|] \le
C N^{1 - 2a + b - \varepsilon}$ for some $\varepsilon > 0$, then for $P$-almost every $\omega$,
the hitting set $\{n \ge 1 \mid X_n(\omega) = 1\}$ is infinite and its strictly increasing
enumeration `Nat.nth (fun n ↦ 1 ≤ n ∧ X n ω = 1)` is pointwise universally $L^2$-ergodic,
pointwise universally $L^2$-good, and mean $L^2$-ergodic. -/
theorem ae_isPointwiseUniversallyErgodic_of_random_criterion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, AEStronglyMeasurable (X n) P) (hX01 : ∀ n ω, X n ω = 0 ∨ X n ω = 1)
    {a c₀ b ε C : ℝ} (ha0 : 0 < a) (hc₀ : 0 < c₀) (hba : 2 * a < b) (hb1 : b < 1)
    (hε : 0 < ε)
    (hσ_asymp : Tendsto (fun n : ℕ ↦ (∫ ω, X n ω ∂P) / (n : ℝ) ^ (-a)) atTop (nhds c₀))
    (hLLN : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, X n ω) / (∑ n ∈ Finset.Icc 1 N, ∫ ω', X n ω' ∂P)) atTop (nhds 1))
    (hVdC : ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ b⌋₊,
        |∑ n ∈ Finset.Icc 1 (N - m),
          (X (n + m) ω - ∫ ω', X (n + m) ω' ∂P) * (X n ω - ∫ ω', X n ω' ∂P)|) ∂P ≤
        C * (N : ℝ) ^ (1 - 2 * a + b - ε)) :
    ∀ᵐ ω ∂P,
      ({n : ℕ | 1 ≤ n ∧ X n ω = 1}).Infinite ∧
      IsPointwiseUniversallyErgodic.{u} 2 (Nat.nth (fun n ↦ 1 ≤ n ∧ X n ω = 1)) ∧
      IsPointwiseUniversallyGood.{u} 2 (Nat.nth (fun n ↦ 1 ≤ n ∧ X n ω = 1)) ∧
      IsMeanErgodicSeq.{u} (Nat.nth (fun n ↦ 1 ≤ n ∧ X n ω = 1)) := by
  have ha1' : a < 1 := by linarith
  have h1a : 0 < 1 - a := by linarith
  let σ : ℕ → ℝ := fun n ↦ ∫ ω, X n ω ∂P
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X n ω - σ n
  have hX_bdd (n : ℕ) (ω : Ω) : ‖X n ω‖ ≤ 1 := by
    rcases hX01 n ω with h | h <;> simp [h]
  have hX_nn (n : ℕ) (ω : Ω) : 0 ≤ X n ω := by rcases hX01 n ω with h | h <;> simp [h]
  have hX_le1 (n : ℕ) (ω : Ω) : X n ω ≤ 1 := by rcases hX01 n ω with h | h <;> simp [h]
  have hσ_nn (n : ℕ) : 0 ≤ σ n := integral_nonneg (hX_nn n)
  have hσ_le1 (n : ℕ) : σ n ≤ 1 :=
    (integral_mono (Integrable.of_bound (hX_meas n) 1 (Eventually.of_forall (hX_bdd n)))
      (integrable_const 1) (hX_le1 n)).trans_eq (by simp)
  have hY_int (n m : ℕ) : Integrable (fun ω ↦ Y (n + m) ω * Y n ω) P := by
    have hYm (k : ℕ) : AEStronglyMeasurable (Y k) P := (hX_meas k).sub aestronglyMeasurable_const
    refine Integrable.of_bound ((hYm (n + m)).mul (hYm n)) 4 (Eventually.of_forall fun ω ↦ ?_)
    have hYb (k : ℕ) : |Y k ω| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hX_nn k ω, hσ_le1 k], by linarith [hX_le1 k ω, hσ_nn k]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hYb _) (hYb _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  let γ : ℕ → ℝ := fun k ↦ 1 + ((k : ℝ) + 1)⁻¹
  have hγ_gt (k : ℕ) : 1 < γ k := lt_add_of_pos_right 1 (inv_pos.mpr (by positivity))
  let V' : ℕ → Ω → ℝ := fun N ω ↦ (N : ℝ) ^ (-1 + 2 * a - b) *
    ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ b⌋₊,
      |∑ n ∈ Finset.Icc 1 (N - m), Y (n + m) ω * Y n ω|
  have hV'_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, Summable (fun r : ℕ ↦ V' ⌊(γ k) ^ r⌋₊ ω) := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hV'_int (r : ℕ) : Integrable (V' ⌊(γ k) ^ r⌋₊) P :=
      (integrable_finsetSum _ fun m _ ↦
        (integrable_finsetSum _ fun n _ ↦ hY_int n m).abs).const_mul _
    have hV'_nn (r : ℕ) (ω : Ω) : 0 ≤ V' ⌊(γ k) ^ r⌋₊ ω := mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hV'_sum : Summable (fun r ↦ ∫ ω, V' ⌊(γ k) ^ r⌋₊ ω ∂P) := by
      refine Summable.of_nonneg_of_le (fun r ↦ integral_nonneg (hV'_nn r)) (fun r ↦ ?_)
        ((summable_floor_pow_rpow_neg (hγ_gt k) hε).mul_left C)
      have hN1 : 1 ≤ ⌊(γ k) ^ r⌋₊ :=
        Nat.le_floor (by simpa using one_le_pow₀ (hγ_gt k).le (n := r))
      have hNp : (0 : ℝ) < (⌊(γ k) ^ r⌋₊ : ℝ) := Nat.cast_pos.mpr hN1
      dsimp only [V']; rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hVdC _ hN1) (Real.rpow_nonneg hNp.le _)).trans_eq ?_
      rw [← mul_assoc, mul_comm ((⌊(γ k) ^ r⌋₊ : ℝ) ^ _) C, mul_assoc, ← Real.rpow_add hNp]
      congr 2; ring
    exact ae_summable_of_summable_integral hV'_int hV'_nn hV'_sum
  have hσ_sum_tend : Tendsto
      (fun N : ℕ ↦ ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) * ∑ n ∈ Finset.Icc 1 N, σ n)
      atTop (nhds 1) := by
    have h1 := ae_tendsto_asymptotic_power_weighted_birkhoff_condExp
      (MeasurePreserving.id (Measure.dirac ())) (integrable_const (1 : ℝ))
      ha0.le ha1' hc₀ hσ_asymp
    have hconst : (Measure.dirac () : Measure Unit)[fun _ : Unit ↦ (1 : ℝ) |
        MeasurableSpace.invariants id] () = 1 :=
      congr_fun (condExp_const (MeasurableSpace.invariants_le id) (1 : ℝ)) ()
    have hpt := (ae_dirac_iff (MeasurableSet.of_discrete)).mp h1
    rw [hconst] at hpt; simpa [mul_one] using hpt
  filter_upwards [hLLN, hV'_ae] with ω hω_LLN hω_V'
  have hX_sum_tend : Tendsto
      (fun N : ℕ ↦ ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) * ∑ n ∈ Finset.Icc 1 N, X n ω)
      atTop (nhds 1) := by
    have hprod := hω_LLN.mul hσ_sum_tend; rw [one_mul] at hprod; refine hprod.congr' ?_
    filter_upwards [hσ_sum_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop 1] with N hNpos _
    have hsum_pos : ∑ n ∈ Finset.Icc 1 N, σ n ≠ 0 :=
      fun h0 ↦ by rw [h0, mul_zero] at hNpos; linarith
    dsimp only [σ] at hsum_pos ⊢; field_simp [hsum_pos]
  have hinf : ({n : ℕ | 1 ≤ n ∧ X n ω = 1}).Infinite := by
    by_contra hfin; rw [Set.not_infinite] at hfin; obtain ⟨B, hB⟩ := hfin.bddAbove
    have hle (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, X n ω ≤ (B : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 N, X n ω
          = ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ X n ω = 1), (1 : ℝ) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun n _ ↦ by rcases hX01 n ω with h | h <;> simp [h]
        _ ≤ ∑ _n ∈ Finset.Icc 1 B, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn ↦ by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              exact ⟨hn.1.1, hB ⟨hn.1.1, hn.2⟩⟩) (fun _ _ _ ↦ zero_le_one)
        _ = (B : ℝ) := by simp [Nat.card_Icc]
    have h0 : Tendsto (fun N : ℕ ↦ ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) * (B : ℝ))
        atTop (nhds 0) := by
      have hinv := (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop h1a).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul ((1 - a) / c₀ * (B : ℝ))
      rw [mul_zero] at hinv; exact hinv.congr fun N ↦ by dsimp only [Function.comp_apply]; ring
    have hle1 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hX_sum_tend h0
      ((eventually_ge_atTop 1).mono fun N hN ↦ mul_le_mul_of_nonneg_left (hle N) (by
        have : (0 : ℝ) < (N : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
        positivity))
    linarith
  have hCx : ∃ Cx, ∀ N, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (Y n ω) ^ 2 ≤ Cx * (N : ℝ) ^ (1 - a) := by
    have hcomb : Tendsto
        (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (X n ω + σ n)) / (N : ℝ) ^ (1 - a))
        atTop (nhds (2 * c₀ / (1 - a))) := by
      have h1 := (hX_sum_tend.add hσ_sum_tend).const_mul (c₀ / (1 - a))
      rw [show c₀ / (1 - a) * (1 + 1) = 2 * c₀ / (1 - a) by ring] at h1
      refine h1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      have hpow : (0 : ℝ) < (N : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
      dsimp only; rw [Finset.sum_add_distrib]; field_simp [hc₀.ne', h1a.ne', hpow.ne']
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hcomb.eventually
      (Iio_mem_nhds (by linarith : 2 * c₀ / (1 - a) < 2 * c₀ / (1 - a) + 1)))
    let Cx : ℝ := max (2 * c₀ / (1 - a) + 1) (2 * (N₀ : ℝ))
    refine ⟨Cx, fun N hN ↦ ?_⟩
    have hpow : (0 : ℝ) < (N : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    have hY2_le : ∑ n ∈ Finset.Icc 1 N, (Y n ω) ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, (X n ω + σ n) :=
      Finset.sum_le_sum fun n _ ↦ by
        dsimp [Y]; have h0 := hσ_nn n; have h1 := hσ_le1 n
        rcases hX01 n ω with h | h <;> rw [h] <;> nlinarith
    rcases le_or_gt N₀ N with hge | hlt
    · exact hY2_le.trans ((div_le_iff₀ hpow).mp ((hN₀ N hge).le.trans (le_max_left _ _)))
    · have htriv : ∑ n ∈ Finset.Icc 1 N, (X n ω + σ n) ≤ 2 * (N₀ : ℝ) := calc
        ∑ n ∈ Finset.Icc 1 N, (X n ω + σ n) ≤ ∑ _n ∈ Finset.Icc 1 N, (2 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ by linarith [hX_le1 n ω, hσ_le1 n]
        _ = 2 * (N : ℝ) := by simp [Nat.card_Icc]; ring
        _ ≤ 2 * (N₀ : ℝ) := by gcongr
      have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - a) :=
        Real.one_le_rpow (by exact_mod_cast hN) h1a.le
      exact hY2_le.trans (htriv.trans ((le_max_right _ _).trans (by
        calc Cx = Cx * 1 := (mul_one Cx).symm
          _ ≤ Cx * (N : ℝ) ^ (1 - a) :=
            mul_le_mul_of_nonneg_left hpow1 (le_trans (by positivity) (le_max_left _ _)))))
  obtain ⟨Cx, hY2⟩ := hCx
  have herg : IsPointwiseUniversallyErgodic.{u} 2 (Nat.nth (fun n ↦ 1 ≤ n ∧ X n ω = 1)) := by
    rw [isPointwiseUniversallyErgodic_iff]
    intro Z _ μ _ T hT f hf
    let fpos : Z → ℝ := fun z ↦ max (f z) 0; let fneg : Z → ℝ := fun z ↦ max (-f z) 0
    have hfpos_mem : MemLp fpos 2 μ := hf.mono
      (hf.aestronglyMeasurable.sup aestronglyMeasurable_const) (Eventually.of_forall fun z ↦ by
        dsimp only [fpos]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self (f z)) (abs_nonneg (f z)))
    have hfneg_mem : MemLp fneg 2 μ := hf.mono
      (hf.aestronglyMeasurable.neg.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun z ↦ by
        dsimp only [fneg]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs (f z)) (abs_nonneg (f z)))
    have hdecomp : f = fpos - fneg := by
      ext z; simp only [Pi.sub_apply, fpos, fneg]; rcases le_total (f z) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    have hce_sub : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun z ↦
        μ[fpos | MeasurableSpace.invariants T] z - μ[fneg | MeasurableSpace.invariants T] z :=
      hdecomp ▸ condExp_sub (m := MeasurableSpace.invariants T)
        (hfpos_mem.integrable (by norm_num)) (hfneg_mem.integrable (by norm_num))
    have hba' : a < b := by linarith
    filter_upwards [tendsto_weighted_nonneg_of_random hT ha0.le hc₀ hba' hb1
        (fun n _ ↦ hX_nn n ω) hσ_asymp hY2 hω_V' hfpos_mem (fun z ↦ le_max_right _ _),
      tendsto_weighted_nonneg_of_random hT ha0.le hc₀ hba' hb1
        (fun n _ ↦ hX_nn n ω) hσ_asymp hY2 hω_V' hfneg_mem (fun z ↦ le_max_right _ _),
      hce_sub] with z hzp hzn hzce
    have hnum : Tendsto (fun N : ℕ ↦ ((1 - a) / (c₀ * (N : ℝ) ^ (1 - a))) *
        ∑ n ∈ Finset.Icc 1 N, X n ω * f (T^[n] z))
        atTop (nhds (μ[f | MeasurableSpace.invariants T] z)) := by
      rw [hzce]; refine (hzp.sub hzn).congr fun N ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun n _ ↦ by
        have hpt : f (T^[n] z) = fpos (T^[n] z) - fneg (T^[n] z) := by rw [hdecomp]; rfl
        rw [hpt]; ring
    have hquot : Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, X n ω * f (T^[n] z)) / (∑ n ∈ Finset.Icc 1 N, X n ω))
        atTop (nhds (μ[f | MeasurableSpace.invariants T] z)) := by
      have hd := hnum.div hX_sum_tend one_ne_zero; rw [div_one] at hd
      refine hd.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      have hpow : (0 : ℝ) < (N : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
      exact mul_div_mul_left _ _ (by positivity : (1 - a) / (c₀ * (N : ℝ) ^ (1 - a)) ≠ 0)
    have hseq_tend : Tendsto (fun K ↦ Nat.nth (fun n ↦ 1 ≤ n ∧ X n ω = 1) (K - 1))
        atTop atTop := (Nat.nth_strictMono hinf).tendsto_atTop.comp
      (tendsto_atTop_atTop.mpr fun B ↦ ⟨B + 1, fun K hK ↦ by omega⟩)
    refine (hquot.comp hseq_tend).congr' ((eventually_ge_atTop 1).mono fun K hK ↦ ?_)
    have ⟨hden, hnum_eq⟩ := sum_Icc_indicator_eq_sum_range_nth (fun n ↦ X n ω)
      (fun n ↦ hX01 n ω) hinf (fun n ↦ f (T^[n] z)) hK
    dsimp only [Function.comp_apply]; rw [hnum_eq, hden, ergodicSubseqAverage_def, div_eq_inv_mul]
  exact ⟨hinf, herg, isPointwiseUniversallyGood_of_isPointwiseUniversallyErgodic herg,
    isMeanErgodicSeq_of_isPointwiseUniversallyErgodic herg⟩

end RandomCriterion

/-! ### 3. Furstenberg Recurrence Along Ergodic Subsequences -/

section FurstenbergRecurrence

private abbrev shiftMapAux : (ℕ → Bool) → (ℕ → Bool) := fun ω n ↦ ω (n + 1)

private lemma continuous_shiftMapAux : Continuous shiftMapAux :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

private lemma iterate_shiftMapAux (m : ℕ) (ω : ℕ → Bool) :
    shiftMapAux^[m] ω = fun n ↦ ω (n + m) := by
  induction m generalizing ω with
  | zero => ext n; simp
  | succ m ih => ext n; simp only [Function.iterate_succ_apply, ih, shiftMapAux, add_assoc]

private noncomputable def clopenIndicatorBCFAux {C : Set (ℕ → Bool)} (hC : IsClopen C) :
    BoundedContinuousFunction (ℕ → Bool) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨C.indicator (1 : (ℕ → Bool) → ℝ), continuous_indicator (by rw [hC.frontier_eq]; simp)
      continuous_const.continuousOn⟩
    1 fun x y ↦ by
      rw [Real.dist_eq]; by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy]

private lemma clopenIndicatorBCFAux_apply {C : Set (ℕ → Bool)} (hC : IsClopen C) (ω) :
    clopenIndicatorBCFAux hC ω = C.indicator (1 : (ℕ → Bool) → ℝ) ω := rfl

private lemma integral_clopenIndicatorBCFAux {C : Set (ℕ → Bool)} (hC : IsClopen C)
    (μ : Measure (ℕ → Bool)) : ∫ ω, clopenIndicatorBCFAux hC ω ∂μ = μ.real C :=
  integral_indicator_one hC.isOpen.measurableSet

private lemma isClopen_cyl0Aux : IsClopen {ω : ℕ → Bool | ω 0 = true} :=
  (isClopen_discrete {true}).preimage (continuous_apply 0)

private lemma isClopen_iInter_cyl0Aux (k d : ℕ) :
    IsClopen (⋂ i : Fin k, shiftMapAux^[i.1 * d] ⁻¹' {ω : ℕ → Bool | ω 0 = true}) :=
  isClopen_iInter_of_finite fun i ↦
    isClopen_cyl0Aux.preimage (continuous_shiftMapAux.iterate (i.1 * d))

private noncomputable def empiricalMeasureAux (x₀ : ℕ → Bool) (N : ℕ) :
    Measure (ℕ → Bool) :=
  (N : ℝ≥0∞)⁻¹ • Measure.sum fun i : Fin N ↦ Measure.dirac (shiftMapAux^[i.1] x₀)

private lemma isProbabilityMeasure_empiricalMeasureAux (x₀ : ℕ → Bool) {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (empiricalMeasureAux x₀ N) := ⟨by
  rw [empiricalMeasureAux, smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)⟩

private lemma integral_empiricalMeasureAux (x₀ : ℕ → Bool) (N : ℕ)
    (f : BoundedContinuousFunction (ℕ → Bool) ℝ) :
    ∫ ω, f ω ∂(empiricalMeasureAux x₀ N) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (shiftMapAux^[n] x₀) := by
  let ν : Measure (ℕ → Bool) :=
    Measure.sum fun i : Fin N ↦ Measure.dirac (shiftMapAux^[i.1] x₀)
  have hfin : IsFiniteMeasure ν := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.natCast_lt_top N⟩
  rw [empiricalMeasureAux, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_sum_measure (f.integrable ν), tsum_fintype,
    ← Fin.sum_univ_eq_sum_range]
  exact congrArg _ <| Finset.sum_congr rfl fun i _ ↦
    integral_dirac' f (shiftMapAux^[i.1] x₀) f.continuous.stronglyMeasurable

private lemma eq_of_mapClusterPt_of_tendsto_aux {α : Type*} {F : Filter α} {u : α → ℝ}
    {x y : ℝ} (hcl : MapClusterPt x F u) (ht : Filter.Tendsto u F (nhds y)) : x = y :=
  eq_of_nhds_neBot (ClusterPt.mono hcl ht)

private lemma furstenberg_correspondence_principle_aux (A : Set ℕ) :
    ∃ (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ ∧
      MeasurePreserving (fun ω n ↦ ω (n + 1)) μ μ ∧
      μ.real {ω : ℕ → Bool | ω 0 = true} = upperNaturalDensity A ∧
      ∀ (k d : ℕ),
        0 < μ (⋂ i : Fin k, (fun ω : ℕ → Bool ↦ fun n ↦ ω (n + 1))^[i.1 * d] ⁻¹'
          {ω | ω 0 = true}) →
        ∃ a : ℕ, ∀ i < k, a + i * d ∈ A := by
  classical
  let xA : ℕ → Bool := fun n ↦ decide (n ∈ A)
  obtain ⟨seq, hmono, hpos, hlim⟩ := exists_strictMono_pos_tendsto_upperNaturalDensity A
  let p : ℕ → ProbabilityMeasure (ℕ → Bool) := fun m ↦
    ⟨empiricalMeasureAux xA (seq m), isProbabilityMeasure_empiricalMeasureAux xA (hpos m)⟩
  obtain ⟨μP, _, hcl⟩ :=
    isCompact_univ.exists_mapClusterPt (f := Filter.atTop) (u := p) (by simp)
  let μ : Measure (ℕ → Bool) := (μP : Measure (ℕ → Bool))
  have hprob : IsProbabilityMeasure μ := μP.prop
  have hcl_int (f : BoundedContinuousFunction (ℕ → Bool) ℝ) :
      MapClusterPt (∫ ω, f ω ∂μ) Filter.atTop
        (fun m ↦ (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), f (shiftMapAux^[n] xA)) := by
    have h1 := hcl.continuousAt_comp
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt
    have hfun :
        (fun q : ProbabilityMeasure (ℕ → Bool) ↦ ∫ ω, f ω ∂(q : Measure _)) ∘ p =
          fun m ↦ (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), f (shiftMapAux^[n] xA) := by
      ext m; exact integral_empiricalMeasureAux xA (seq m) f
    rwa [hfun] at h1
  have hmp : MeasurePreserving shiftMapAux μ μ := by
    refine ⟨continuous_shiftMapAux.measurable, ?_⟩
    have _ := Measure.isFiniteMeasure_map μ shiftMapAux
    refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map continuous_shiftMapAux.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    let fS : BoundedContinuousFunction (ℕ → Bool) ℝ :=
      f.compContinuous ⟨shiftMapAux, continuous_shiftMapAux⟩
    let g : BoundedContinuousFunction (ℕ → Bool) ℝ := fS - f
    have htend_g : Filter.Tendsto
        (fun m ↦ (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), g (shiftMapAux^[n] xA))
        Filter.atTop (nhds 0) := by
      have htele (m : ℕ) :
          (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), g (shiftMapAux^[n] xA) =
            (f (shiftMapAux^[seq m] xA) - f xA) / (seq m : ℝ) := by
        have hterm (n : ℕ) :
            g (shiftMapAux^[n] xA) = f (shiftMapAux^[n + 1] xA) - f (shiftMapAux^[n] xA) := by
          simp [g, fS, Function.iterate_succ_apply']
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun n ↦ f (shiftMapAux^[n] xA)) (seq m), Function.iterate_zero,
          id_eq, div_eq_inv_mul]
      simp_rw [htele]
      refine squeeze_zero_norm (fun m ↦ ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)).comp hmono.tendsto_atTop)
      have hdenom : |(seq m : ℝ)| = (seq m : ℝ) := abs_of_nonneg (Nat.cast_nonneg (seq m))
      rw [Real.norm_eq_abs, abs_div, hdenom]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (seq m))
      calc |f (shiftMapAux^[seq m] xA) - f xA|
          ≤ |f (shiftMapAux^[seq m] xA)| + |f xA| := abs_sub _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := by ring
    have hg0 : ∫ ω, g ω ∂μ = 0 := eq_of_mapClusterPt_of_tendsto_aux (hcl_int g) htend_g
    have hsub : ∫ ω, g ω ∂μ = (∫ ω, fS ω ∂μ) - ∫ ω, f ω ∂μ :=
      integral_sub (fS.integrable μ) (f.integrable μ)
    have hfS : ∫ ω, fS ω ∂μ = ∫ ω, f (shiftMapAux ω) ∂μ := rfl
    linarith
  have hdens : μ.real {ω : ℕ → Bool | ω 0 = true} = upperNaturalDensity A := by
    let f0 := clopenIndicatorBCFAux isClopen_cyl0Aux
    have hcl0 := hcl_int f0
    rw [integral_clopenIndicatorBCFAux isClopen_cyl0Aux] at hcl0
    have hEqSeq :
        (fun m ↦ (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), f0 (shiftMapAux^[n] xA)) =
          fun m ↦ (prefixCard A (seq m) : ℝ) / (seq m : ℝ) := by
      ext m; rw [prefixCard_eq_card_filter, div_eq_inv_mul]; congr 1
      have hterm (n : ℕ) : f0 (shiftMapAux^[n] xA) = if n ∈ A then (1 : ℝ) else 0 := by
        simp [f0, clopenIndicatorBCFAux_apply, Set.indicator, iterate_shiftMapAux, xA]
      simp_rw [hterm]; simp
    rw [hEqSeq] at hcl0; exact eq_of_mapClusterPt_of_tendsto_aux hcl0 hlim
  refine ⟨μ, hprob, hmp, hdens, fun k d hposC ↦ ?_⟩
  let C : Set (ℕ → Bool) :=
    ⋂ i : Fin k, shiftMapAux^[i.1 * d] ⁻¹' {ω : ℕ → Bool | ω 0 = true}
  have hC : IsClopen C := isClopen_iInter_cyl0Aux k d
  let fC := clopenIndicatorBCFAux hC
  have hclC := hcl_int fC; rw [integral_clopenIndicatorBCFAux hC] at hclC
  have hreal_pos : 0 < μ.real C := ENNReal.toReal_pos hposC.ne' (measure_ne_top μ C)
  obtain ⟨m, hm_pos⟩ := (hclC.frequently (Ioi_mem_nhds hreal_pos)).exists
  have hsum_pos : 0 < ∑ n ∈ Finset.range (seq m), fC (shiftMapAux^[n] xA) := by
    have : (0 : ℝ) < (seq m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hpos m)); nlinarith
  have hex : ∃ a ∈ Finset.range (seq m), fC (shiftMapAux^[a] xA) ≠ 0 := by
    by_contra! hall; linarith [Finset.sum_eq_zero hall]
  obtain ⟨a, _, ha_ne⟩ := hex
  have haC : shiftMapAux^[a] xA ∈ C := by
    by_contra hnot
    exact ha_ne (by simp [fC, clopenIndicatorBCFAux_apply, Set.indicator_of_notMem hnot])
  refine ⟨a, fun i hi ↦ ?_⟩
  have hi_mem := Set.mem_iInter.mp haC ⟨i, hi⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, iterate_shiftMapAux, zero_add, xA,
    decide_eq_true_eq] at hi_mem
  rwa [add_comm] at hi_mem

/-- **Furstenberg recurrence along pointwise universally ergodic subsequences**: if $a : \mathbb{N}
\to \mathbb{N}$ is pointwise universally $L^p$-ergodic (for any $p \in [0, \infty]$) and
$A \subseteq \mathbb{N}$ has positive upper natural density $\overline{d}(A) > 0$, then for
infinitely many $k \in \mathbb{N}$ there exists $n \in \mathbb{N}$ with $n \in A$ and
$n + a(k) \in A$. -/
theorem frequently_pair_mem_of_isPointwiseUniversallyErgodic {p : ENNReal} {a : ℕ → ℕ}
    (ha : IsPointwiseUniversallyErgodic.{0} p a) {A : Set ℕ} (hA : 0 < upperNaturalDensity A) :
    ∃ᶠ k in atTop, ∃ n : ℕ, n ∈ A ∧ n + a k ∈ A := by
  obtain ⟨μ, hprob, hmp, hdens, hret⟩ := furstenberg_correspondence_principle_aux A
  let T : (ℕ → Bool) → (ℕ → Bool) := fun ω n ↦ ω (n + 1)
  let E : Set (ℕ → Bool) := {ω | ω 0 = true}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  let f : (ℕ → Bool) → ℝ := E.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hE
  have hf_bdd (x : ℕ → Bool) : |f x| ≤ 1 := by dsimp [f]; by_cases hx : x ∈ E <;> simp [hx]
  have hf_mem : MemLp f p μ := MemLp.of_bound hf_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x)
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x)
  let g : (ℕ → Bool) → ℝ := μ[f | MeasurableSpace.invariants T]
  have hae := (isPointwiseUniversallyErgodic_iff.{0} p a).mp ha μ T hmp f hf_mem
  have havg_bdd (N : ℕ) (x : ℕ → Bool) : |ergodicSubseqAverage a T f N x| ≤ 1 := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [ergodicSubseqAverage_zero]
    · rw [ergodicSubseqAverage_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ hf_bdd _)) (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)
  have hprod_tend : Tendsto (fun N ↦ ∫ x, f x * ergodicSubseqAverage a T f N x ∂μ) atTop
      (nhds (∫ x, f x * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun N ↦ ?_)
      (integrable_const 1) (fun N ↦ Eventually.of_forall fun x ↦ ?_)
      (hae.mono fun x hx ↦ tendsto_const_nhds.mul hx)
    · have hsum : AEStronglyMeasurable (fun x ↦ ∑ k ∈ Finset.range N, f (T^[a k] x)) μ :=
        Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          hf_meas.aestronglyMeasurable.comp_measurePreserving (hmp.iterate (a k))
      have havg : AEStronglyMeasurable (fun x ↦ ergodicSubseqAverage a T f N x) μ := by
        simpa [ergodicSubseqAverage_def] using hsum.const_mul (N : ℝ)⁻¹
      exact hf_meas.aestronglyMeasurable.mul havg
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hf_bdd x) (havg_bdd N x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hfg_pos : (upperNaturalDensity A) ^ 2 ≤ ∫ x, f x * g x ∂μ := by
    have hg_bdd : ∀ᵐ x ∂μ, |g x| ≤ 1 :=
      hae.mono fun x hx ↦ le_of_tendsto hx.abs (Eventually.of_forall fun N ↦ havg_bdd N x)
    have hg_meas : StronglyMeasurable[MeasurableSpace.invariants T] g := stronglyMeasurable_condExp
    have hg_int : Integrable g μ := integrable_condExp
    have hg_ae : AEStronglyMeasurable g μ :=
      (hg_meas.mono (MeasurableSpace.invariants_le T)).aestronglyMeasurable
    have hfg_int : Integrable (fun x ↦ f x * g x) μ :=
      Integrable.of_bound (hf_meas.aestronglyMeasurable.mul hg_ae) 1 (hg_bdd.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hf_bdd x) hx (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hgg_int : Integrable (fun x ↦ (g x) ^ 2) μ := Integrable.of_bound
      ((hg_ae.mul hg_ae).congr (Eventually.of_forall fun x ↦ (sq (g x)).symm)) 1
      (hg_bdd.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans_eq (one_pow 2))
    have hpull : ∫ x, f x * g x ∂μ = ∫ x, (g x) ^ 2 ∂μ := by
      have h1 := integral_condExp (m := MeasurableSpace.invariants T) (μ := μ)
        (f := fun y ↦ g y * f y) (MeasurableSpace.invariants_le T)
      have h2 : μ[fun y ↦ g y * f y | MeasurableSpace.invariants T] =ᵐ[μ]
          fun y ↦ g y * g y := condExp_mul_of_stronglyMeasurable_left hg_meas
        (hfg_int.congr (Eventually.of_forall fun x ↦ mul_comm _ _)) hf_int
      calc ∫ x, f x * g x ∂μ = ∫ x, g x * f x ∂μ :=
            integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
        _ = ∫ x, (g x) ^ 2 ∂μ := by
            rw [← h1, integral_congr_ae h2]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ (sq (g x)).symm)
    have hcs : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂μ := by
      let m : ℝ := ∫ y, g y ∂μ
      have hnn : 0 ≤ ∫ x, (g x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ x, (g x - m) ^ 2 ∂μ = (∫ x, (g x) ^ 2 ∂μ) - m ^ 2 := by
        have hsub : Integrable (fun x ↦ (g x) ^ 2 - (2 * m) * g x) μ :=
          hgg_int.sub (hg_int.const_mul (2 * m))
        rw [show (fun x ↦ (g x - m) ^ 2) = fun x ↦ ((g x) ^ 2 - (2 * m) * g x) + m ^ 2 by
            ext x; ring, integral_add hsub (integrable_const (m ^ 2)),
          integral_sub hgg_int (hg_int.const_mul (2 * m)), integral_const_mul, integral_const,
          probReal_univ, one_smul]
        change (∫ x, (g x) ^ 2 ∂μ) - (2 * m) * m + m ^ 2 = (∫ x, (g x) ^ 2 ∂μ) - m ^ 2
        ring
      linarith
    rw [hpull, ← show ∫ x, g x ∂μ = upperNaturalDensity A by
      rw [integral_condExp (MeasurableSpace.invariants_le T), integral_indicator_one hE, hdens]]
    exact hcs
  have havg_eq (N : ℕ) : ∫ x, f x * ergodicSubseqAverage a T f N x ∂μ =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, μ.real (E ∩ T^[a k] ⁻¹' E) := by
    have hterm (k : ℕ) : ∫ x, f x * f (T^[a k] x) ∂μ = μ.real (E ∩ T^[a k] ⁻¹' E) := by
      rw [show (fun x ↦ f x * f (T^[a k] x)) =
          (E ∩ T^[a k] ⁻¹' E).indicator (1 : (ℕ → Bool) → ℝ) by
        ext x; by_cases hx : x ∈ E <;> by_cases hTx : T^[a k] x ∈ E <;>
          simp [f, hx, hTx, Set.mem_preimage],
        integral_indicator_one (hE.inter ((hmp.iterate (a k)).measurable hE))]
    have hrew : (fun x ↦ f x * ergodicSubseqAverage a T f N x) =
        fun x ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f x * f (T^[a k] x) := by
      ext x; rw [ergodicSubseqAverage_def, ← mul_assoc, mul_comm (f x), mul_assoc, Finset.mul_sum]
    rw [hrew, integral_const_mul, integral_finsetSum]
    · simp_rw [hterm]
    · intro k _
      exact Integrable.of_bound (hf_meas.aestronglyMeasurable.mul
        (hf_meas.aestronglyMeasurable.comp_measurePreserving (hmp.iterate (a k)))) 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hf_bdd x) (hf_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [frequently_atTop]; intro K₀; by_contra! hno
  have hzero (k : ℕ) (hk : K₀ ≤ k) : μ.real (E ∩ T^[a k] ⁻¹' E) = 0 := by
    by_contra hne
    have hpos : 0 < μ (⋂ i : Fin 2, T^[i.1 * a k] ⁻¹' E) := by
      rw [show (⋂ i : Fin 2, T^[i.1 * a k] ⁻¹' E) = E ∩ T^[a k] ⁻¹' E by
        ext x; simp [Fin.forall_fin_two]]
      exact (ENNReal.toReal_pos_iff.mp (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne))).1
    obtain ⟨n, hn⟩ := hret 2 (a k) hpos
    exact hno k hk n (by simpa using hn 0 (by omega)) (by simpa using hn 1 (by omega))
  have hle (N : ℕ) :
      ∫ x, f x * ergodicSubseqAverage a T f N x ∂μ ≤ (K₀ : ℝ) / (N : ℝ) := by
    rw [havg_eq N, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    calc ∑ k ∈ Finset.range N, μ.real (E ∩ T^[a k] ⁻¹' E)
        = ∑ k ∈ (Finset.range N).filter (· < K₀), μ.real (E ∩ T^[a k] ⁻¹' E) := by
          symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkf ↦
            hzero k (by simp only [Finset.mem_filter, hk, true_and, not_lt] at hkf; exact hkf)
      _ ≤ ∑ _k ∈ Finset.range K₀, (1 : ℝ) :=
          (Finset.sum_le_sum fun _ _ ↦ measureReal_le_one).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
              (Finset.mem_filter.mp hk).2) fun _ _ _ ↦ zero_le_one)
      _ = (K₀ : ℝ) := by simp
  have hlim_le : ∫ x, f x * g x ∂μ ≤ 0 := le_of_tendsto_of_tendsto hprod_tend
    (tendsto_const_div_atTop_nhds_zero_nat (K₀ : ℝ)) (Eventually.of_forall hle)
  nlinarith [sq_pos_of_pos hA]

/-- Strengthened Furstenberg recurrence along an ergodic subsequence: for every threshold $M$,
there exist $k \ge M$ and $n \ge M$ with $n \in A$ and $n + a(k) \in A$. -/
theorem exists_large_pair_mem_of_isPointwiseUniversallyErgodic {p : ENNReal} {a : ℕ → ℕ}
    (ha : IsPointwiseUniversallyErgodic.{0} p a) {A : Set ℕ} (hA : 0 < upperNaturalDensity A)
    (M : ℕ) : ∃ k ≥ M, ∃ n ≥ M, n ∈ A ∧ n + a k ∈ A := by
  have hpos : 0 < upperNaturalDensity (A \ Set.Iio M) := by
    rwa [upperNaturalDensity_diff_finite A (Set.finite_Iio M)]
  obtain ⟨k, hk, n, hn1, hn2⟩ :=
    frequently_atTop.mp (frequently_pair_mem_of_isPointwiseUniversallyErgodic ha hpos) M
  exact ⟨k, hk, n, not_lt.mp hn1.2, hn1.1, hn2.1⟩

end FurstenbergRecurrence

end PaperLib.Dynamics
