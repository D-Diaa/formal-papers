/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.GeneralizedHyperbolic.Defs
public import PaperLib.Dynamics.Hyperbolic.GeneralizedHyperbolic.FiniteShadowing

import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Lipschitz Shadowing and Periodic Shadowing for Generalized-Hyperbolic Diffeomorphisms

This module proves quantitative Lipschitz shadowing and Lipschitz periodic shadowing for uniform
global $C^1$ generalized-hyperbolic diffeomorphisms $f \in \mathfrak{D}(E)$ on real Banach
spaces $E$, via finite-block Perron sums along local exact orbits, a piecewise linear tent
partition of unity, geometric right-inverse iteration, and the quantitative Lyusternik–Graves
successive-corrections theorem on `ℤ →ᵇ E` and its closed $m$-periodic submodules.

## Main declarations

* `PaperLib.Dynamics.exists_lipschitzShadowing_and_periodic_of_hasGeneralizedHyperbolicityWith`:
  explicit-constant Lipschitz shadowing and Lipschitz periodic shadowing for `f ∈ 𝔇(E)` satisfying
  `HasGeneralizedHyperbolicityWith f P Q C lam`.
* `PaperLib.Dynamics.exists_lipschitzShadowing_and_periodic_of_hasGeneralizedHyperbolicity`:
  existential Lipschitz shadowing and Lipschitz periodic shadowing from
  `HasGeneralizedHyperbolicity f`.
* `PaperLib.Dynamics.hasTwoSidedLipschitzShadowingWith_of_hasGeneralizedHyperbolicity`: local
  `d₀`-guarded two-sided Lipschitz shadowing corollary from `HasGeneralizedHyperbolicity f`.
* `PaperLib.Dynamics.hasBiInfiniteShadowing_of_hasGeneralizedHyperbolicity`: qualitative two-sided
  shadowing (`PaperLib.Dynamics.HasBiInfiniteShadowing f`) from `HasGeneralizedHyperbolicity f`.
* `PaperLib.Dynamics.dilateTwoHomeomorph_lipschitzShadowing_and_periodic`,
  `PaperLib.Dynamics.exists_nontrivial_lipschitzShadowing_and_periodic`,
  `PaperLib.Dynamics.not_lipschitzShadowing_refl`,
  `PaperLib.Dynamics.exists_nontrivial_not_lipschitzShadowing`: `[Nontrivial]` positive and
  negative witnesses.
-/

public section

open Filter Topology

namespace PaperLib.Dynamics

section PerronBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_Icc_one_pow_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, lam ^ d ≤ lam / (1 - lam) := by
  have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := rfl
  rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hsum : ∑ k ∈ Finset.range M, lam ^ (1 + k) = lam * ∑ k ∈ Finset.range M, lam ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm, pow_succ']
  rw [hsum, geom_sum_eq hlam1.ne M]
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hdiv : (lam ^ M - 1) / (lam - 1) = (1 - lam ^ M) / (1 - lam) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hdiv]
  have hnum : 1 - lam ^ M ≤ 1 := sub_le_self 1 (pow_nonneg hlam0.le M)
  calc lam * ((1 - lam ^ M) / (1 - lam))
      ≤ lam * (1 / (1 - lam)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum h1lam.le) hlam0.le
    _ = lam / (1 - lam) := by ring

private noncomputable def perronBlockStable (A : ℤ → (E ≃L[ℝ] E)) (P : ℤ → E →L[ℝ] E)
    {N : ℕ} (g : Fin N → E) (i : ℕ) : E :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < i),
    seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1)) (P ((j : ℤ) + 1) (g j))

private noncomputable def perronBlockUnstable (A : ℤ → (E ≃L[ℝ] E)) (Q : ℤ → E →L[ℝ] E)
    {N : ℕ} (g : Fin N → E) (i : ℕ) : E :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≤ (j : ℕ)),
    seqCocycleBwd A ((j : ℤ) + 1) (((j : ℕ) + 1) - i) (Q ((j : ℕ) + 1) (g j))

private noncomputable def perronBlock (A : ℤ → (E ≃L[ℝ] E)) (P Q : ℤ → E →L[ℝ] E)
    {N : ℕ} (g : Fin N → E) (i : ℕ) : E :=
  perronBlockStable A P g i - perronBlockUnstable A Q g i

private lemma perronBlockStable_step (A : ℤ → (E ≃L[ℝ] E)) (P : ℤ → E →L[ℝ] E)
    {N : ℕ} (g : Fin N → E) {i : ℕ} (hi : i < N) :
    perronBlockStable A P g (i + 1) - A (i : ℤ) (perronBlockStable A P g i) =
      P ((i : ℤ) + 1) (g ⟨i, hi⟩) := by
  let S := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < i)
  let S1 := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < i + 1)
  have hS1 : S1 = insert ⟨i, hi⟩ S := by
    ext j
    simp only [S1, S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]
    omega
  have hnot : (⟨i, hi⟩ : Fin N) ∉ S := by
    simp [S]
  have hstep1 : perronBlockStable A P g (i + 1) = P ((i : ℤ) + 1) (g ⟨i, hi⟩) +
      ∑ j ∈ S, seqCocycleFwd A ((j : ℤ) + 1) (i + 1 - ((j : ℕ) + 1))
        (P ((j : ℤ) + 1) (g j)) := by
    change ∑ j ∈ S1, _ = _
    rw [hS1, Finset.sum_insert hnot, Nat.sub_self, seqCocycleFwd_zero,
      ContinuousLinearEquiv.refl_apply]
  have hstep2 : A (i : ℤ) (perronBlockStable A P g i) =
      ∑ j ∈ S, seqCocycleFwd A ((j : ℤ) + 1) (i + 1 - ((j : ℕ) + 1))
        (P ((j : ℤ) + 1) (g j)) := by
    change A (i : ℤ) (∑ j ∈ S, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : (j : ℕ) < i := (Finset.mem_filter.mp hj).2
    have hsub : i + 1 - ((j : ℕ) + 1) = (i - ((j : ℕ) + 1)) + 1 := by omega
    have hidx : ((j : ℤ) + 1) + ((i - ((j : ℕ) + 1) : ℕ) : ℤ) = (i : ℤ) := by omega
    rw [hsub, seqCocycleFwd_succ, hidx]
  rw [hstep1, hstep2, add_sub_cancel_right]

private lemma perronBlockUnstable_step (A : ℤ → (E ≃L[ℝ] E)) (Q : ℤ → E →L[ℝ] E)
    {N : ℕ} (g : Fin N → E) {i : ℕ} (hi : i < N) :
    A (i : ℤ) (perronBlockUnstable A Q g i) - perronBlockUnstable A Q g (i + 1) =
      Q ((i : ℤ) + 1) (g ⟨i, hi⟩) := by
  let T := Finset.univ.filter (fun j : Fin N ↦ i ≤ (j : ℕ))
  let T1 := Finset.univ.filter (fun j : Fin N ↦ i + 1 ≤ (j : ℕ))
  have hT : T = insert ⟨i, hi⟩ T1 := by
    ext j
    simp only [T, T1, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]
    omega
  have hnot : (⟨i, hi⟩ : Fin N) ∉ T1 := by
    simp [T1]
  have hhead : A (i : ℤ) (seqCocycleBwd A ((i : ℤ) + 1) ((i + 1) - i)
      (Q ((i : ℤ) + 1) (g ⟨i, hi⟩))) = Q ((i : ℤ) + 1) (g ⟨i, hi⟩) := by
    rw [show (i + 1) - i = 0 + 1 by omega, seqCocycleBwd_succ, seqCocycleBwd_zero,
      ContinuousLinearEquiv.refl_apply, Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add,
      add_sub_cancel_right, ContinuousLinearEquiv.apply_symm_apply]
  have htail : ∀ j ∈ T1, A (i : ℤ) (seqCocycleBwd A ((j : ℤ) + 1) (((j : ℕ) + 1) - i)
      (Q ((j : ℤ) + 1) (g j))) =
      seqCocycleBwd A ((j : ℤ) + 1) (((j : ℕ) + 1) - (i + 1)) (Q ((j : ℤ) + 1) (g j)) := by
    intro j hj
    have hj_ge : i + 1 ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
    have hsub : (j : ℕ) + 1 - i = ((j : ℕ) + 1 - (i + 1)) + 1 := by omega
    have hidx : ((j : ℤ) + 1) - ((((j : ℕ) + 1 - (i + 1) + 1 : ℕ) : ℤ)) = (i : ℤ) := by omega
    rw [hsub, seqCocycleBwd_succ, hidx, ContinuousLinearEquiv.apply_symm_apply]
  have hstep1 : A (i : ℤ) (perronBlockUnstable A Q g i) = Q ((i : ℤ) + 1) (g ⟨i, hi⟩) +
      perronBlockUnstable A Q g (i + 1) := by
    change A (i : ℤ) (∑ j ∈ T, _) = _ + ∑ j ∈ T1, _
    rw [hT, Finset.sum_insert hnot, map_add, hhead]
    congr 1
    rw [map_sum]
    exact Finset.sum_congr rfl htail
  rw [hstep1, add_sub_cancel_right]

private lemma perronBlock_step {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E} {C lam : ℝ}
    (hseq : HasSeqGeneralizedHyperbolicityWith A P Q C lam) {N : ℕ} (g : Fin N → E)
    {i : ℕ} (hi : i < N) :
    perronBlock A P Q g (i + 1) - A (i : ℤ) (perronBlock A P Q g i) = g ⟨i, hi⟩ := by
  have hs := perronBlockStable_step A P g hi
  have hu := perronBlockUnstable_step A Q g hi
  have hpq : P ((i : ℤ) + 1) (g ⟨i, hi⟩) + Q ((i : ℤ) + 1) (g ⟨i, hi⟩) = g ⟨i, hi⟩ := by
    simpa only [add_apply, one_apply_eq_self] using
      DFunLike.congr_fun (hseq.proj_add_proj_eq_one ((i : ℤ) + 1)) (g ⟨i, hi⟩)
  dsimp only [perronBlock]
  rw [map_sub]
  calc (perronBlockStable A P g (i + 1) - perronBlockUnstable A Q g (i + 1)) -
          (A (i : ℤ) (perronBlockStable A P g i) - A (i : ℤ) (perronBlockUnstable A Q g i))
      = (perronBlockStable A P g (i + 1) - A (i : ℤ) (perronBlockStable A P g i)) +
          (A (i : ℤ) (perronBlockUnstable A Q g i) - perronBlockUnstable A Q g (i + 1)) := by
        abel
    _ = P ((i : ℤ) + 1) (g ⟨i, hi⟩) + Q ((i : ℤ) + 1) (g ⟨i, hi⟩) := by rw [hs, hu]
    _ = g ⟨i, hi⟩ := hpq

private lemma norm_perronBlockStable_le {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E} {C lam : ℝ}
    (hseq : HasSeqGeneralizedHyperbolicityWith A P Q C lam) {N : ℕ} (g : Fin N → E)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ j : Fin N, ‖g j‖ ≤ B) (i : ℕ) :
    ‖perronBlockStable A P g i‖ ≤ (C + C ^ 2 * lam / (1 - lam)) * B := by
  have hC : 0 < C := hseq.const_pos
  have hlam0 : 0 < lam := hseq.rate_pos
  have hlam1 : lam < 1 := hseq.rate_lt_one
  let S := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < i)
  let S1 := S.filter (fun j : Fin N ↦ (j : ℕ) + 1 = i)
  let S2 := S.filter (fun j : Fin N ↦ (j : ℕ) + 1 ≠ i)
  have hsplit : ∑ j ∈ S, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
      (P ((j : ℤ) + 1) (g j))‖ =
      (∑ j ∈ S1, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
        (P ((j : ℤ) + 1) (g j))‖) +
      (∑ j ∈ S2, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
        (P ((j : ℤ) + 1) (g j))‖) :=
    (Finset.sum_filter_add_sum_filter_not S (fun j : Fin N ↦ (j : ℕ) + 1 = i) _).symm
  have hS1_card : S1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha1 : (a : ℕ) + 1 = i := (Finset.mem_filter.mp ha).2
    have hb1 : (b : ℕ) + 1 = i := (Finset.mem_filter.mp hb).2
    exact Fin.ext (by omega)
  have hS1_bd : ∑ j ∈ S1, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
      (P ((j : ℤ) + 1) (g j))‖ ≤ C * B := by
    have hterm : ∀ j ∈ S1, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
        (P ((j : ℤ) + 1) (g j))‖ ≤ C * B := fun j hj ↦ by
      have hj1 : (j : ℕ) + 1 = i := (Finset.mem_filter.mp hj).2
      rw [show i - ((j : ℕ) + 1) = 0 by omega, seqCocycleFwd_zero,
        ContinuousLinearEquiv.refl_apply]
      calc ‖P ((j : ℤ) + 1) (g j)‖ ≤ ‖P ((j : ℤ) + 1)‖ * ‖g j‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * B := mul_le_mul (hseq.norm_stable_proj_le _) (hg j) (norm_nonneg _) hC.le
    calc ∑ j ∈ S1, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
            (P ((j : ℤ) + 1) (g j))‖
        ≤ ∑ _j ∈ S1, (C * B) := Finset.sum_le_sum hterm
      _ = (S1.card : ℝ) * (C * B) := by simp [nsmul_eq_mul]
      _ ≤ 1 * (C * B) :=
          mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_one] using Nat.cast_le.mpr hS1_card)
            (mul_nonneg hC.le hB)
      _ = C * B := one_mul _
  have hS2_bd : ∑ j ∈ S2, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
      (P ((j : ℤ) + 1) (g j))‖ ≤ (C ^ 2 * lam / (1 - lam)) * B := by
    have hterm : ∀ j ∈ S2, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
        (P ((j : ℤ) + 1) (g j))‖ ≤ (C ^ 2 * B) * lam ^ (i - ((j : ℕ) + 1)) := fun j _ ↦ by
      have h1 := hseq.norm_seqCocycleFwd_stable_le ((j : ℤ) + 1) (i - ((j : ℕ) + 1)) (g j)
      have h2 : ‖P ((j : ℤ) + 1) (g j)‖ ≤ C * B :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hseq.norm_stable_proj_le _) (hg j) (norm_nonneg _) hC.le)
      calc ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1)) (P ((j : ℤ) + 1) (g j))‖
          ≤ C * lam ^ (i - ((j : ℕ) + 1)) * ‖P ((j : ℤ) + 1) (g j)‖ := h1
        _ ≤ C * lam ^ (i - ((j : ℕ) + 1)) * (C * B) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le (pow_nonneg hlam0.le _))
        _ = (C ^ 2 * B) * lam ^ (i - ((j : ℕ) + 1)) := by ring
    have hinj : Set.InjOn (fun j : Fin N ↦ i - ((j : ℕ) + 1)) (S2 : Set (Fin N)) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : (a : ℕ) < i := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hb' : (b : ℕ) < i := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      exact Fin.ext (by omega)
    have hmaps : ∀ j ∈ S2, i - ((j : ℕ) + 1) ∈ Finset.Icc 1 i := fun j hj ↦ by
      have hlt : (j : ℕ) < i := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hne : (j : ℕ) + 1 ≠ i := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_Icc]
      omega
    calc ∑ j ∈ S2, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
            (P ((j : ℤ) + 1) (g j))‖
        ≤ ∑ j ∈ S2, (C ^ 2 * B) * lam ^ (i - ((j : ℕ) + 1)) := Finset.sum_le_sum hterm
      _ ≤ ∑ d ∈ Finset.Icc 1 i, (C ^ 2 * B) * lam ^ d :=
          Finset.sum_le_sum_of_injOn (fun j : Fin N ↦ i - ((j : ℕ) + 1)) hinj
            (Finset.image_subset_iff.mpr hmaps) (fun _ _ ↦ le_rfl)
            (fun d _ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg C) hB) (pow_nonneg hlam0.le d))
      _ = (C ^ 2 * B) * ∑ d ∈ Finset.Icc 1 i, lam ^ d := (Finset.mul_sum _ _ _).symm
      _ ≤ (C ^ 2 * B) * (lam / (1 - lam)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_pow_le hlam0 hlam1 i)
            (mul_nonneg (sq_nonneg C) hB)
      _ = (C ^ 2 * lam / (1 - lam)) * B := by ring
  calc ‖perronBlockStable A P g i‖
      ≤ ∑ j ∈ S, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
          (P ((j : ℤ) + 1) (g j))‖ := norm_sum_le _ _
    _ = (∑ j ∈ S1, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
          (P ((j : ℤ) + 1) (g j))‖) +
        (∑ j ∈ S2, ‖seqCocycleFwd A ((j : ℤ) + 1) (i - ((j : ℕ) + 1))
          (P ((j : ℤ) + 1) (g j))‖) := hsplit
    _ ≤ C * B + (C ^ 2 * lam / (1 - lam)) * B := add_le_add hS1_bd hS2_bd
    _ = (C + C ^ 2 * lam / (1 - lam)) * B := by ring

private lemma norm_perronBlockUnstable_le {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E} {C lam : ℝ}
    (hseq : HasSeqGeneralizedHyperbolicityWith A P Q C lam) {N : ℕ} (g : Fin N → E)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ j : Fin N, ‖g j‖ ≤ B) (i : ℕ) :
    ‖perronBlockUnstable A Q g i‖ ≤ (C ^ 2 * lam / (1 - lam)) * B := by
  have hC : 0 < C := hseq.const_pos
  have hlam0 : 0 < lam := hseq.rate_pos
  have hlam1 : lam < 1 := hseq.rate_lt_one
  let T := Finset.univ.filter (fun j : Fin N ↦ i ≤ (j : ℕ))
  have hterm : ∀ j ∈ T, ‖seqCocycleBwd A ((j : ℤ) + 1) (((j : ℕ) + 1) - i)
      (Q ((j : ℤ) + 1) (g j))‖ ≤ (C ^ 2 * B) * lam ^ (((j : ℕ) + 1) - i) := fun j _ ↦ by
    have h1 := hseq.norm_seqCocycleBwd_unstable_le ((j : ℤ) + 1) (((j : ℕ) + 1) - i) (g j)
    have h2 : ‖Q ((j : ℤ) + 1) (g j)‖ ≤ C * B :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hseq.norm_unstable_proj_le _) (hg j) (norm_nonneg _) hC.le)
    calc ‖seqCocycleBwd A ((j : ℤ) + 1) (((j : ℕ) + 1) - i) (Q ((j : ℤ) + 1) (g j))‖
        ≤ C * lam ^ (((j : ℕ) + 1) - i) * ‖Q ((j : ℤ) + 1) (g j)‖ := h1
      _ ≤ C * lam ^ (((j : ℕ) + 1) - i) * (C * B) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le (pow_nonneg hlam0.le _))
      _ = (C ^ 2 * B) * lam ^ (((j : ℕ) + 1) - i) := by ring
  have hinj : Set.InjOn (fun j : Fin N ↦ (j : ℕ) + 1 - i) (T : Set (Fin N)) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' : i ≤ (a : ℕ) := (Finset.mem_filter.mp ha).2
    have hb' : i ≤ (b : ℕ) := (Finset.mem_filter.mp hb).2
    exact Fin.ext (by omega)
  have hmaps : ∀ j ∈ T, (j : ℕ) + 1 - i ∈ Finset.Icc 1 (N + 1) := fun j hj ↦ by
    have hge : i ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
    have hlt : (j : ℕ) < N := j.isLt
    rw [Finset.mem_Icc]
    omega
  calc ‖perronBlockUnstable A Q g i‖
      ≤ ∑ j ∈ T, ‖seqCocycleBwd A ((j : ℤ) + 1) (((j : ℕ) + 1) - i)
          (Q ((j : ℤ) + 1) (g j))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ T, (C ^ 2 * B) * lam ^ (((j : ℕ) + 1) - i) := Finset.sum_le_sum hterm
    _ ≤ ∑ d ∈ Finset.Icc 1 (N + 1), (C ^ 2 * B) * lam ^ d :=
        Finset.sum_le_sum_of_injOn (fun j : Fin N ↦ (j : ℕ) + 1 - i) hinj
          (Finset.image_subset_iff.mpr hmaps) (fun _ _ ↦ le_rfl)
          (fun d _ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg C) hB) (pow_nonneg hlam0.le d))
    _ = (C ^ 2 * B) * ∑ d ∈ Finset.Icc 1 (N + 1), lam ^ d := (Finset.mul_sum _ _ _).symm
    _ ≤ (C ^ 2 * B) * (lam / (1 - lam)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_pow_le hlam0 hlam1 (N + 1))
          (mul_nonneg (sq_nonneg C) hB)
    _ = (C ^ 2 * lam / (1 - lam)) * B := by ring

private lemma norm_perronBlock_le {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℤ → E →L[ℝ] E} {C lam : ℝ}
    (hseq : HasSeqGeneralizedHyperbolicityWith A P Q C lam) {N : ℕ} (g : Fin N → E)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ j : Fin N, ‖g j‖ ≤ B) (i : ℕ) :
    ‖perronBlock A P Q g i‖ ≤ (C + 2 * C ^ 2 * lam / (1 - lam)) * B := by
  calc ‖perronBlock A P Q g i‖
      ≤ ‖perronBlockStable A P g i‖ + ‖perronBlockUnstable A Q g i‖ := norm_sub_le _ _
    _ ≤ (C + C ^ 2 * lam / (1 - lam)) * B + (C ^ 2 * lam / (1 - lam)) * B :=
        add_le_add (norm_perronBlockStable_le hseq g hB hg i)
          (norm_perronBlockUnstable_le hseq g hB hg i)
    _ = (C + 2 * C ^ 2 * lam / (1 - lam)) * B := by ring

end PerronBlock

section TentPartition

private noncomputable def blockTentWeight (K : ℕ) (n k : ℤ) : ℝ :=
  (K : ℝ)⁻¹ * max 0 (1 - |(k : ℝ) - (n : ℝ)| / (K : ℝ))

private lemma blockTentWeight_nonneg (K : ℕ) (n k : ℤ) : 0 ≤ blockTentWeight K n k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (le_max_left _ _)

private lemma blockTentWeight_shift (K : ℕ) (n k m : ℤ) :
    blockTentWeight K (n + m) (k + m) = blockTentWeight K n k := by
  dsimp only [blockTentWeight]
  push_cast
  rw [show ((k : ℝ) + m) - ((n : ℝ) + m) = k - n by ring]

private lemma blockTentWeight_eq_zero_of_not_mem_Ioo {K : ℕ} (hK : 1 ≤ K) {n k : ℤ}
    (hn : n ∉ Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ))) :
    blockTentWeight K n k = 0 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [Finset.mem_Ioo] at hn
  simp only [not_and, not_lt] at hn
  have hge : (K : ℝ) ≤ |(k : ℝ) - (n : ℝ)| := by
    by_cases hkn : k - (K : ℤ) < n
    · have hle : k + (K : ℤ) ≤ n := hn hkn
      have hleR : (K : ℝ) ≤ (n : ℝ) - (k : ℝ) := by exact_mod_cast (by omega : (K : ℤ) ≤ n - k)
      rw [abs_sub_comm, abs_of_nonneg (le_trans hKpos.le hleR)]
      exact hleR
    · have hle : n ≤ k - (K : ℤ) := not_lt.mp hkn
      have hleR : (K : ℝ) ≤ (k : ℝ) - (n : ℝ) := by exact_mod_cast (by omega : (K : ℤ) ≤ k - n)
      rw [abs_of_nonneg (le_trans hKpos.le hleR)]
      exact hleR
  have hsub : 1 - |(k : ℝ) - (n : ℝ)| / (K : ℝ) ≤ 0 :=
    sub_nonpos.mpr ((one_le_div hKpos).mpr hge)
  dsimp only [blockTentWeight]
  rw [max_eq_left hsub, mul_zero]

private lemma sum_blockTentWeight_Ioo_eq_one {K : ℕ} (hK : 1 ≤ K) (k : ℤ) :
    ∑ n ∈ Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)), blockTentWeight K n k = 1 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsplit : Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)) =
      Finset.Ico (k - (K : ℤ) + 1) k ∪ Finset.Ico k (k + (K : ℤ)) := by
    ext n
    simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico (k - (K : ℤ) + 1) k) (Finset.Ico k (k + (K : ℤ))) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Finset.mem_Ico] at h1 h2
      omega
  have hleft : ∑ n ∈ Finset.Ico (k - (K : ℤ) + 1) k, blockTentWeight K n k =
      ∑ m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ * ((m : ℝ) / (K : ℝ)) := by
    refine Finset.sum_bij (fun n _ ↦ (n - (k - (K : ℤ))).toNat) (fun n hn ↦ ?_)
      (fun a ha b hb hab ↦ ?_) (fun m hm ↦ ?_) (fun n hn ↦ ?_)
    · rw [Finset.mem_Ico] at hn ⊢
      omega
    · rw [Finset.mem_Ico] at ha hb
      omega
    · rw [Finset.mem_Ico] at hm
      exact ⟨k - (K : ℤ) + (m : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hn
      let m : ℕ := (n - (k - (K : ℤ))).toNat
      have hm1 : 1 ≤ m := by omega
      have hmK : m < K := by omega
      have hn_eq : (n : ℝ) = (k : ℝ) - (K : ℝ) + (m : ℝ) := by
        exact_mod_cast (by omega : n = k - (K : ℤ) + (m : ℤ))
      dsimp only [blockTentWeight]
      rw [hn_eq, show (k : ℝ) - ((k : ℝ) - (K : ℝ) + (m : ℝ)) = (K : ℝ) - (m : ℝ) by ring]
      have hm_le : (m : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hmK.le
      rw [abs_of_nonneg (sub_nonneg.mpr hm_le)]
      have hdiv : 1 - ((K : ℝ) - (m : ℝ)) / (K : ℝ) = (m : ℝ) / (K : ℝ) := by
        field_simp [hKpos.ne']
        ring
      rw [hdiv, max_eq_right (div_nonneg (Nat.cast_nonneg m) hKpos.le)]
  have hright : ∑ n ∈ Finset.Ico k (k + (K : ℤ)), blockTentWeight K n k =
      ∑ m ∈ Finset.range K, (K : ℝ)⁻¹ * (((K : ℝ) - (m : ℝ)) / (K : ℝ)) := by
    refine Finset.sum_bij (fun n _ ↦ (n - k).toNat) (fun n hn ↦ ?_)
      (fun a ha b hb hab ↦ ?_) (fun m hm ↦ ?_) (fun n hn ↦ ?_)
    · rw [Finset.mem_Ico] at hn
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_Ico] at ha hb
      omega
    · rw [Finset.mem_range] at hm
      exact ⟨k + (m : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hn
      let m : ℕ := (n - k).toNat
      have hmK : m < K := by omega
      have hn_eq : (n : ℝ) = (k : ℝ) + (m : ℝ) := by
        exact_mod_cast (by omega : n = k + (m : ℤ))
      dsimp only [blockTentWeight]
      rw [hn_eq, show (k : ℝ) - ((k : ℝ) + (m : ℝ)) = -(m : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg m)]
      have hm_le : (m : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hmK.le
      have hdiv : 1 - (m : ℝ) / (K : ℝ) = ((K : ℝ) - (m : ℝ)) / (K : ℝ) := by
        field_simp [hKpos.ne']
      rw [hdiv, max_eq_right (div_nonneg (sub_nonneg.mpr hm_le) hKpos.le)]
  have hrange : ∑ m ∈ Finset.range K, (K : ℝ)⁻¹ * (((K : ℝ) - (m : ℝ)) / (K : ℝ)) =
      (K : ℝ)⁻¹ + ∑ m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ * (((K : ℝ) - (m : ℝ)) / (K : ℝ)) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hK]
    simp [hKpos.ne']
  rw [hsplit, Finset.sum_union hdisj, hleft, hright, hrange]
  have hcombine : (∑ m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ * ((m : ℝ) / (K : ℝ))) +
      ∑ m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ * (((K : ℝ) - (m : ℝ)) / (K : ℝ)) =
      ∑ _m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hKpos.ne']
    ring
  calc (∑ m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ * ((m : ℝ) / (K : ℝ))) +
          ((K : ℝ)⁻¹ + ∑ m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ * (((K : ℝ) - (m : ℝ)) / (K : ℝ)))
      = (K : ℝ)⁻¹ + ((∑ m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ * ((m : ℝ) / (K : ℝ))) +
          ∑ m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ * (((K : ℝ) - (m : ℝ)) / (K : ℝ))) := by ring
    _ = (K : ℝ)⁻¹ + ∑ _m ∈ Finset.Ico 1 K, (K : ℝ)⁻¹ := by rw [hcombine]
    _ = (K : ℝ)⁻¹ + ((K - 1 : ℕ) : ℝ) * (K : ℝ)⁻¹ := by
        simp [Nat.card_Ico, nsmul_eq_mul]
    _ = (1 + ((K - 1 : ℕ) : ℝ)) * (K : ℝ)⁻¹ := by ring
    _ = (K : ℝ) * (K : ℝ)⁻¹ := by
        rw [show (1 : ℝ) + ((K - 1 : ℕ) : ℝ) = (K : ℝ) by
          exact_mod_cast (by omega : 1 + (K - 1) = K)]
    _ = 1 := mul_inv_cancel₀ hKpos.ne'

private lemma sum_blockTentWeight_eq_one_of_subset {K : ℕ} (hK : 1 ≤ K) {k : ℤ} {S : Finset ℤ}
    (hS : Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)) ⊆ S) :
    ∑ n ∈ S, blockTentWeight K n k = 1 := by
  rw [← sum_blockTentWeight_Ioo_eq_one hK k]
  exact (Finset.sum_subset hS fun _ _ hn ↦ blockTentWeight_eq_zero_of_not_mem_Ioo hK hn).symm

private lemma sum_abs_blockTentWeight_sub_le {K : ℕ} (hK : 1 ≤ K) (k : ℤ) :
    ∑ n ∈ Finset.Icc (k - (K : ℤ) + 1) (k + (K : ℤ)),
      |blockTentWeight K n (k + 1) - blockTentWeight K n k| ≤ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hterm : ∀ n : ℤ,
      |blockTentWeight K n (k + 1) - blockTentWeight K n k| ≤ (K : ℝ)⁻¹ ^ 2 := fun n ↦ by
    dsimp only [blockTentWeight]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hKpos.le)]
    have hmax := abs_max_sub_max_le_abs
      (1 - |((k + 1 : ℤ) : ℝ) - (n : ℝ)| / (K : ℝ))
      (1 - |(k : ℝ) - (n : ℝ)| / (K : ℝ)) 0
    rw [max_comm 0 _, max_comm 0 _]
    have h1 : |(1 - |((k + 1 : ℤ) : ℝ) - (n : ℝ)| / (K : ℝ)) -
        (1 - |(k : ℝ) - (n : ℝ)| / (K : ℝ))| =
        abs (|(k : ℝ) - (n : ℝ)| - |((k + 1 : ℤ) : ℝ) - (n : ℝ)|) / (K : ℝ) := by
      rw [show (1 - |((k + 1 : ℤ) : ℝ) - (n : ℝ)| / (K : ℝ)) -
          (1 - |(k : ℝ) - (n : ℝ)| / (K : ℝ)) =
          (|(k : ℝ) - (n : ℝ)| - |((k + 1 : ℤ) : ℝ) - (n : ℝ)|) / (K : ℝ) by ring,
        abs_div, abs_of_nonneg hKpos.le]
    have h2 : abs (|(k : ℝ) - (n : ℝ)| - |((k + 1 : ℤ) : ℝ) - (n : ℝ)|) ≤ 1 := by
      calc abs (|(k : ℝ) - (n : ℝ)| - |((k + 1 : ℤ) : ℝ) - (n : ℝ)|)
          ≤ |((k : ℝ) - (n : ℝ)) - (((k + 1 : ℤ) : ℝ) - (n : ℝ))| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = 1 := by push_cast; norm_num
    calc (K : ℝ)⁻¹ * |max (1 - |((k + 1 : ℤ) : ℝ) - (n : ℝ)| / (K : ℝ)) 0 -
            max (1 - |(k : ℝ) - (n : ℝ)| / (K : ℝ)) 0|
        ≤ (K : ℝ)⁻¹ * |(1 - |((k + 1 : ℤ) : ℝ) - (n : ℝ)| / (K : ℝ)) -
            (1 - |(k : ℝ) - (n : ℝ)| / (K : ℝ))| :=
          mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr hKpos.le)
      _ = (K : ℝ)⁻¹ * (abs (|(k : ℝ) - (n : ℝ)| - |((k + 1 : ℤ) : ℝ) - (n : ℝ)|) / (K : ℝ)) := by
          rw [h1]
      _ ≤ (K : ℝ)⁻¹ * (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hKpos.le)
            (inv_nonneg.mpr hKpos.le)
      _ = (K : ℝ)⁻¹ ^ 2 := by ring
  have hcard : (Finset.Icc (k - (K : ℤ) + 1) (k + (K : ℤ))).card = 2 * K := by
    rw [Int.card_Icc]
    omega
  calc ∑ n ∈ Finset.Icc (k - (K : ℤ) + 1) (k + (K : ℤ)),
          |blockTentWeight K n (k + 1) - blockTentWeight K n k|
      ≤ ∑ _n ∈ Finset.Icc (k - (K : ℤ) + 1) (k + (K : ℤ)), (K : ℝ)⁻¹ ^ 2 :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = ((Finset.Icc (k - (K : ℤ) + 1) (k + (K : ℤ))).card : ℝ) * (K : ℝ)⁻¹ ^ 2 := by
        simp [nsmul_eq_mul]
    _ = (2 * (K : ℝ)) * (K : ℝ)⁻¹ ^ 2 := by rw [hcard]; push_cast; ring
    _ = 2 / (K : ℝ) := by field_simp [hKpos.ne']

end TentPartition

section OrbitDeviation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exact_orbit_dev_le {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) {d : ℝ} (hd : 0 ≤ d) {y : ℤ → E}
    (hy : IsDeltaPseudotrajectory f d y) (a : ℤ) (i : ℕ) :
    ‖y (a + (i : ℤ)) - (f ^ (i : ℤ)) (y a)‖ ≤ d * (i : ℝ) * (max R 1) ^ i := by
  have hlip := lipschitzWith_of_isUniformGlobalC1With hf
  have hMR1 : 1 ≤ max R 1 := le_max_right R 1
  have hMR_ge : R ≤ max R 1 := le_max_left R 1
  induction i with
  | zero => simp
  | succ i ih =>
    have hpow : (f ^ ((i + 1 : ℕ) : ℤ)) (y a) = f ((f ^ (i : ℤ)) (y a)) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]
    have hidx : a + ((i + 1 : ℕ) : ℤ) = (a + (i : ℤ)) + 1 := by push_cast; ring
    have hstep1 : ‖y ((a + (i : ℤ)) + 1) - f (y (a + (i : ℤ)))‖ ≤ d :=
      (isDeltaPseudotrajectory_iff.mp hy) (a + (i : ℤ))
    have hstep2 : ‖f (y (a + (i : ℤ))) - f ((f ^ (i : ℤ)) (y a))‖ ≤
        R * ‖y (a + (i : ℤ)) - (f ^ (i : ℤ)) (y a)‖ := by
      have hdist := hlip.dist_le_mul (y (a + (i : ℤ))) ((f ^ (i : ℤ)) (y a))
      rwa [Real.coe_toNNReal _ hf.bound_pos.le, dist_eq_norm, dist_eq_norm] at hdist
    have htri : ‖y (a + ((i + 1 : ℕ) : ℤ)) - (f ^ ((i + 1 : ℕ) : ℤ)) (y a)‖ ≤
        d + R * ‖y (a + (i : ℤ)) - (f ^ (i : ℤ)) (y a)‖ := by
      rw [hidx, hpow]
      calc ‖y ((a + (i : ℤ)) + 1) - f ((f ^ (i : ℤ)) (y a))‖
          = ‖(y ((a + (i : ℤ)) + 1) - f (y (a + (i : ℤ)))) +
              (f (y (a + (i : ℤ))) - f ((f ^ (i : ℤ)) (y a)))‖ := by abel_nf
        _ ≤ ‖y ((a + (i : ℤ)) + 1) - f (y (a + (i : ℤ)))‖ +
            ‖f (y (a + (i : ℤ))) - f ((f ^ (i : ℤ)) (y a))‖ := norm_add_le _ _
        _ ≤ d + R * ‖y (a + (i : ℤ)) - (f ^ (i : ℤ)) (y a)‖ := add_le_add hstep1 hstep2
    have h1_pow : 1 ≤ (max R 1) ^ (i + 1) := one_le_pow₀ hMR1
    have hR_mul : R * (max R 1) ^ i ≤ (max R 1) ^ (i + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hMR_ge (pow_nonneg (le_trans zero_le_one hMR1) i)
    calc ‖y (a + ((i + 1 : ℕ) : ℤ)) - (f ^ ((i + 1 : ℕ) : ℤ)) (y a)‖
        ≤ d + R * (d * (i : ℝ) * (max R 1) ^ i) :=
          htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hf.bound_pos.le))
      _ = d * 1 + d * (i : ℝ) * (R * (max R 1) ^ i) := by ring
      _ ≤ d * (max R 1) ^ (i + 1) + d * (i : ℝ) * (max R 1) ^ (i + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h1_pow hd)
            (mul_le_mul_of_nonneg_left hR_mul (mul_nonneg hd (Nat.cast_nonneg i)))
      _ = d * ((i + 1 : ℕ) : ℝ) * (max R 1) ^ (i + 1) := by push_cast; ring

private lemma exact_orbit_dev_le_bound {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) {d : ℝ} (hd : 0 ≤ d) {y : ℤ → E}
    (hy : IsDeltaPseudotrajectory f d y) (a : ℤ) {i N : ℕ} (hiN : i ≤ N) :
    ‖y (a + (i : ℤ)) - (f ^ (i : ℤ)) (y a)‖ ≤ d * (N : ℝ) * (max R 1) ^ N := by
  have hMR1 : 1 ≤ max R 1 := le_max_right R 1
  have hpow : (max R 1) ^ i ≤ (max R 1) ^ N := pow_le_pow_right₀ hMR1 hiN
  have hcast : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hiN
  have hprod : (i : ℝ) * (max R 1) ^ i ≤ (N : ℝ) * (max R 1) ^ N :=
    mul_le_mul hcast hpow (pow_nonneg (le_trans zero_le_one hMR1) i) (Nat.cast_nonneg N)
  calc ‖y (a + (i : ℤ)) - (f ^ (i : ℤ)) (y a)‖
      ≤ d * (i : ℝ) * (max R 1) ^ i := exact_orbit_dev_le hf hd hy a i
    _ = d * ((i : ℝ) * (max R 1) ^ i) := mul_assoc _ _ _
    _ ≤ d * ((N : ℝ) * (max R 1) ^ N) := mul_le_mul_of_nonneg_left hprod hd
    _ = d * (N : ℝ) * (max R 1) ^ N := (mul_assoc _ _ _).symm

end OrbitDeviation

section ApproxRightInv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def approxInvRaw {f : E ≃ₜ E} (P Q : E → E →L[ℝ] E) {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (K : ℕ) (y : ℤ → E)
    (w : BoundedContinuousFunction ℤ E) (k : ℤ) : E :=
  ∑ n ∈ Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)),
    blockTentWeight K n k •
      perronBlock (fun j ↦ fderivEquiv hf ((f ^ j) (y (n - (K : ℤ)))))
        (fun j ↦ P ((f ^ j) (y (n - (K : ℤ)))))
        (fun j ↦ Q ((f ^ j) (y (n - (K : ℤ)))))
        (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ)))
        (k - (n - (K : ℤ))).toNat

private lemma norm_approxInvRaw_le {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E} {C lam R : ℝ}
    {r : ℝ → ℝ} (hf : IsUniformGlobalC1With f R r)
    (hGH : HasGeneralizedHyperbolicityWith f P Q C lam) {K : ℕ} (hK : 1 ≤ K)
    (y : ℤ → E) (w : BoundedContinuousFunction ℤ E) (k : ℤ) :
    ‖approxInvRaw P Q hf K y w k‖ ≤ (C + 2 * C ^ 2 * lam / (1 - lam)) * ‖w‖ := by
  let L_c := C + 2 * C ^ 2 * lam / (1 - lam)
  have hLc_nonneg : 0 ≤ L_c := by
    have hC := hGH.const_pos
    have hlam0 := hGH.rate_pos
    have hlam1 := hGH.rate_lt_one
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
    positivity
  have hterm : ∀ n ∈ Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)),
      ‖blockTentWeight K n k •
        perronBlock (fun j ↦ fderivEquiv hf ((f ^ j) (y (n - (K : ℤ)))))
          (fun j ↦ P ((f ^ j) (y (n - (K : ℤ)))))
          (fun j ↦ Q ((f ^ j) (y (n - (K : ℤ)))))
          (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ)))
          (k - (n - (K : ℤ))).toNat‖ ≤ blockTentWeight K n k * (L_c * ‖w‖) := fun n _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (blockTentWeight_nonneg K n k)]
    refine mul_le_mul_of_nonneg_left ?_ (blockTentWeight_nonneg K n k)
    exact norm_perronBlock_le (hGH.orbitSeq hf (y (n - (K : ℤ))))
      (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ))) (norm_nonneg w)
      (fun j ↦ w.norm_coe_le_norm _) _
  calc ‖approxInvRaw P Q hf K y w k‖
      ≤ ∑ n ∈ Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)),
          ‖blockTentWeight K n k •
            perronBlock (fun j ↦ fderivEquiv hf ((f ^ j) (y (n - (K : ℤ)))))
              (fun j ↦ P ((f ^ j) (y (n - (K : ℤ)))))
              (fun j ↦ Q ((f ^ j) (y (n - (K : ℤ)))))
              (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ)))
              (k - (n - (K : ℤ))).toNat‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)), blockTentWeight K n k * (L_c * ‖w‖) :=
        Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)), blockTentWeight K n k) * (L_c * ‖w‖) :=
        (Finset.sum_mul _ _ _).symm
    _ = L_c * ‖w‖ := by rw [sum_blockTentWeight_Ioo_eq_one hK k, one_mul]

private lemma approxInvRaw_periodic {f : E ≃ₜ E} (P Q : E → E →L[ℝ] E) {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (K : ℕ) {y : ℤ → E}
    {w : BoundedContinuousFunction ℤ E} {m : ℤ}
    (hy_per : ∀ k : ℤ, y (k + m) = y k) (hw_per : ∀ k : ℤ, w (k + m) = w k) (k : ℤ) :
    approxInvRaw P Q hf K y w (k + m) = approxInvRaw P Q hf K y w k := by
  dsimp only [approxInvRaw]
  refine Finset.sum_bij (fun n _ ↦ n - m) (fun n hn ↦ ?_) (fun a _ b _ hab ↦ by omega)
    (fun n hn ↦ ⟨n + m, Finset.mem_Ioo.mpr (by rw [Finset.mem_Ioo] at hn; omega), by omega⟩)
    (fun n _ ↦ ?_)
  · rw [Finset.mem_Ioo] at hn ⊢
    omega
  · have hshift : blockTentWeight K n (k + m) = blockTentWeight K (n - m) k := by
      simpa only [sub_add_cancel] using blockTentWeight_shift K (n - m) k m
    have hy_eq : y (n - (K : ℤ)) = y (n - m - (K : ℤ)) := by
      rw [show n - (K : ℤ) = (n - m - (K : ℤ)) + m by omega, hy_per]
    have hw_eq : (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ))) =
        (fun j : Fin (2 * K) ↦ w (n - m - (K : ℤ) + (j : ℤ))) := by
      funext j
      rw [show n - (K : ℤ) + (j : ℤ) = (n - m - (K : ℤ) + (j : ℤ)) + m by omega, hw_per]
    have hidx : (k + m - (n - (K : ℤ))).toNat = (k - (n - m - (K : ℤ))).toNat := by omega
    simp only [hshift, hy_eq, hw_eq, hidx]

private noncomputable def approxInvBCF {f : E ≃ₜ E} (P Q : E → E →L[ℝ] E) {C lam R : ℝ}
    {r : ℝ → ℝ} (hf : IsUniformGlobalC1With f R r)
    (hGH : HasGeneralizedHyperbolicityWith f P Q C lam) {K : ℕ} (hK : 1 ≤ K)
    (y : ℤ → E) (w : BoundedContinuousFunction ℤ E) : BoundedContinuousFunction ℤ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (approxInvRaw P Q hf K y w) ((C + 2 * C ^ 2 * lam / (1 - lam)) * ‖w‖)
    (norm_approxInvRaw_le hf hGH hK y w)

private lemma approxInvBCF_apply {f : E ≃ₜ E} (P Q : E → E →L[ℝ] E) {C lam R : ℝ}
    {r : ℝ → ℝ} (hf : IsUniformGlobalC1With f R r)
    (hGH : HasGeneralizedHyperbolicityWith f P Q C lam) {K : ℕ} (hK : 1 ≤ K)
    (y : ℤ → E) (w : BoundedContinuousFunction ℤ E) (k : ℤ) :
    approxInvBCF P Q hf hGH hK y w k = approxInvRaw P Q hf K y w k := rfl

private lemma norm_approxInvBCF_le {f : E ≃ₜ E} (P Q : E → E →L[ℝ] E) {C lam R : ℝ}
    {r : ℝ → ℝ} (hf : IsUniformGlobalC1With f R r)
    (hGH : HasGeneralizedHyperbolicityWith f P Q C lam) {K : ℕ} (hK : 1 ≤ K)
    (y : ℤ → E) (w : BoundedContinuousFunction ℤ E) :
    ‖approxInvBCF P Q hf hGH hK y w‖ ≤ (C + 2 * C ^ 2 * lam / (1 - lam)) * ‖w‖ := by
  have hLc : 0 ≤ C + 2 * C ^ 2 * lam / (1 - lam) := by
    have hC := hGH.const_pos
    have hlam0 := hGH.rate_pos
    have hlam1 := hGH.rate_lt_one
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
    positivity
  exact (BoundedContinuousFunction.norm_le (mul_nonneg hLc (norm_nonneg w))).mpr
    (norm_approxInvRaw_le hf hGH hK y w)

private lemma approxInvRaw_split {f : E ≃ₜ E} (P Q : E → E →L[ℝ] E) {C lam R : ℝ}
    {r : ℝ → ℝ} (hf : IsUniformGlobalC1With f R r)
    (hGH : HasGeneralizedHyperbolicityWith f P Q C lam) {K : ℕ} (hK : 1 ≤ K)
    (y : ℤ → E) (w : BoundedContinuousFunction ℤ E) (k : ℤ) :
    approxInvRaw P Q hf K y w (k + 1) - fderivEquiv hf (y k) (approxInvRaw P Q hf K y w k) -
      w k =
      (∑ n ∈ Finset.Icc (k - (K : ℤ) + 1) (k + (K : ℤ)),
          (blockTentWeight K n (k + 1) - blockTentWeight K n k) •
            perronBlock (fun j ↦ fderivEquiv hf ((f ^ j) (y (n - (K : ℤ)))))
              (fun j ↦ P ((f ^ j) (y (n - (K : ℤ)))))
              (fun j ↦ Q ((f ^ j) (y (n - (K : ℤ)))))
              (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ)))
              ((k - (n - (K : ℤ))).toNat + 1)) -
        ∑ n ∈ Finset.Icc (k - (K : ℤ) + 1) (k + (K : ℤ)), blockTentWeight K n k •
          (fderiv ℝ f (y k) -
            fderiv ℝ f ((f ^ ((k - (n - (K : ℤ))).toNat : ℤ)) (y (n - (K : ℤ)))))
            (perronBlock (fun j ↦ fderivEquiv hf ((f ^ j) (y (n - (K : ℤ)))))
              (fun j ↦ P ((f ^ j) (y (n - (K : ℤ)))))
              (fun j ↦ Q ((f ^ j) (y (n - (K : ℤ)))))
              (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ)))
              (k - (n - (K : ℤ))).toNat) := by
  let S := Finset.Icc (k - (K : ℤ) + 1) (k + (K : ℤ))
  let u : ℤ → ℕ → E := fun n i ↦
    perronBlock (fun j ↦ fderivEquiv hf ((f ^ j) (y (n - (K : ℤ)))))
      (fun j ↦ P ((f ^ j) (y (n - (K : ℤ)))))
      (fun j ↦ Q ((f ^ j) (y (n - (K : ℤ)))))
      (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ))) i
  have hsub0 : Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)) ⊆ S := fun n hn ↦ by
    rw [Finset.mem_Ioo] at hn
    rw [Finset.mem_Icc]
    omega
  have hsub1 : Finset.Ioo (k + 1 - (K : ℤ)) (k + 1 + (K : ℤ)) ⊆ S := fun n hn ↦ by
    rw [Finset.mem_Ioo] at hn
    rw [Finset.mem_Icc]
    omega
  have hk_sum : approxInvRaw P Q hf K y w k =
      ∑ n ∈ S, blockTentWeight K n k • u n (k - (n - (K : ℤ))).toNat := by
    dsimp only [approxInvRaw]
    refine Finset.sum_subset hsub0 fun n _ hn ↦ ?_
    rw [blockTentWeight_eq_zero_of_not_mem_Ioo hK hn, zero_smul]
  have hk1_sum : approxInvRaw P Q hf K y w (k + 1) =
      ∑ n ∈ S, blockTentWeight K n (k + 1) • u n ((k - (n - (K : ℤ))).toNat + 1) := by
    dsimp only [approxInvRaw]
    rw [← Finset.sum_subset hsub1 (fun n _ hn ↦ by
      rw [blockTentWeight_eq_zero_of_not_mem_Ioo hK hn, zero_smul])]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ioo] at hn
    have hidx : (k + 1 - (n - (K : ℤ))).toNat = (k - (n - (K : ℤ))).toNat + 1 := by omega
    dsimp only [u]
    rw [hidx]
  have hw_sum : w k = ∑ n ∈ S, blockTentWeight K n k • w k := by
    rw [← Finset.sum_smul, sum_blockTentWeight_eq_one_of_subset hK hsub0, one_smul]
  rw [hk1_sum, hk_sum, map_sum]
  conv_lhs =>
    arg 1; arg 2; arg 2; ext n; rw [map_smul]
  conv_lhs => arg 2; rw [hw_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  let i := (k - (n - (K : ℤ))).toNat
  have hi_lt : i < 2 * K := by omega
  have hni_eq : n - (K : ℤ) + (i : ℤ) = k := by omega
  have hstep := perronBlock_step (hGH.orbitSeq hf (y (n - (K : ℤ))))
    (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ))) hi_lt
  dsimp only at hstep
  change u n (i + 1) -
    fderivEquiv hf ((f ^ (i : ℤ)) (y (n - (K : ℤ)))) (u n i) = w (n - (K : ℤ) + (i : ℤ)) at hstep
  rw [hni_eq] at hstep
  have hf1 : fderivEquiv hf (y k) (u n i) -
      fderivEquiv hf ((f ^ (i : ℤ)) (y (n - (K : ℤ)))) (u n i) =
      (fderiv ℝ f (y k) - fderiv ℝ f ((f ^ (i : ℤ)) (y (n - (K : ℤ))))) (u n i) := by
    simp only [sub_apply, fderivEquiv_apply]
  have hps : fderivEquiv hf (y k) (u n i) + w k =
      u n (i + 1) + (fderiv ℝ f (y k) - fderiv ℝ f ((f ^ (i : ℤ)) (y (n - (K : ℤ))))) (u n i) := by
    rw [← hf1, ← hstep]
    abel
  calc blockTentWeight K n (k + 1) • u n (i + 1) -
          blockTentWeight K n k • fderivEquiv hf (y k) (u n i) - blockTentWeight K n k • w k
      = blockTentWeight K n (k + 1) • u n (i + 1) -
          blockTentWeight K n k • (fderivEquiv hf (y k) (u n i) + w k) := by rw [smul_add]; abel
    _ = blockTentWeight K n (k + 1) • u n (i + 1) -
          blockTentWeight K n k • (u n (i + 1) +
            (fderiv ℝ f (y k) - fderiv ℝ f ((f ^ (i : ℤ)) (y (n - (K : ℤ))))) (u n i)) := by
        rw [hps]
    _ = (blockTentWeight K n (k + 1) - blockTentWeight K n k) • u n (i + 1) -
          blockTentWeight K n k •
            (fderiv ℝ f (y k) - fderiv ℝ f ((f ^ (i : ℤ)) (y (n - (K : ℤ))))) (u n i) := by
        rw [sub_smul, smul_add]; abel

private lemma approxInvRaw_err_le {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E} {C lam R : ℝ}
    {r : ℝ → ℝ} (hf : IsUniformGlobalC1With f R r)
    (hGH : HasGeneralizedHyperbolicityWith f P Q C lam) {K : ℕ} (hK : 1 ≤ K)
    (hK_bd : 2 * (C + 2 * C ^ 2 * lam / (1 - lam)) / (K : ℝ) ≤ 1 / 4)
    {d : ℝ} (hd : 0 ≤ d) {y : ℤ → E} (hy : IsDeltaPseudotrajectory f d y)
    (hr_bd : r (d * (2 * K : ℝ) * (max R 1) ^ (2 * K)) *
      (C + 2 * C ^ 2 * lam / (1 - lam)) ≤ 1 / 4)
    (w : BoundedContinuousFunction ℤ E) (k : ℤ) :
    ‖approxInvRaw P Q hf K y w (k + 1) - fderivEquiv hf (y k) (approxInvRaw P Q hf K y w k) -
      w k‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
  let L_c := C + 2 * C ^ 2 * lam / (1 - lam)
  let S := Finset.Icc (k - (K : ℤ) + 1) (k + (K : ℤ))
  let u : ℤ → ℕ → E := fun n i ↦
    perronBlock (fun j ↦ fderivEquiv hf ((f ^ j) (y (n - (K : ℤ)))))
      (fun j ↦ P ((f ^ j) (y (n - (K : ℤ)))))
      (fun j ↦ Q ((f ^ j) (y (n - (K : ℤ)))))
      (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ))) i
  have hu_bd : ∀ n i, ‖u n i‖ ≤ L_c * ‖w‖ := fun n i ↦
    norm_perronBlock_le (hGH.orbitSeq hf (y (n - (K : ℤ))))
      (fun j : Fin (2 * K) ↦ w (n - (K : ℤ) + (j : ℤ))) (norm_nonneg w)
      (fun j ↦ w.norm_coe_le_norm _) i
  have hsub0 : Finset.Ioo (k - (K : ℤ)) (k + (K : ℤ)) ⊆ S := fun n hn ↦ by
    rw [Finset.mem_Ioo] at hn
    rw [Finset.mem_Icc]
    omega
  have hterm1 : ‖∑ n ∈ S, (blockTentWeight K n (k + 1) - blockTentWeight K n k) •
      u n ((k - (n - (K : ℤ))).toNat + 1)‖ ≤ (1 / 4 : ℝ) * ‖w‖ := by
    have hLcw : 0 ≤ L_c * ‖w‖ := by
      have hC := hGH.const_pos
      have hlam0 := hGH.rate_pos
      have h1lam : 0 < 1 - lam := sub_pos.mpr hGH.rate_lt_one
      positivity
    calc ‖∑ n ∈ S, (blockTentWeight K n (k + 1) - blockTentWeight K n k) •
            u n ((k - (n - (K : ℤ))).toNat + 1)‖
        ≤ ∑ n ∈ S, ‖(blockTentWeight K n (k + 1) - blockTentWeight K n k) •
            u n ((k - (n - (K : ℤ))).toNat + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S, |blockTentWeight K n (k + 1) - blockTentWeight K n k| * (L_c * ‖w‖) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hu_bd n _) (abs_nonneg _)
      _ = (∑ n ∈ S, |blockTentWeight K n (k + 1) - blockTentWeight K n k|) * (L_c * ‖w‖) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 / (K : ℝ)) * (L_c * ‖w‖) :=
          mul_le_mul_of_nonneg_right (sum_abs_blockTentWeight_sub_le hK k) hLcw
      _ = (2 * L_c / (K : ℝ)) * ‖w‖ := by ring
      _ ≤ (1 / 4 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_right hK_bd (norm_nonneg w)
  have hterm2 : ‖∑ n ∈ S, blockTentWeight K n k •
      (fderiv ℝ f (y k) -
        fderiv ℝ f ((f ^ ((k - (n - (K : ℤ))).toNat : ℤ)) (y (n - (K : ℤ)))))
        (u n (k - (n - (K : ℤ))).toNat)‖ ≤ (1 / 4 : ℝ) * ‖w‖ := by
    let D := d * (2 * K : ℝ) * (max R 1) ^ (2 * K)
    have hD_nonneg : 0 ≤ D := mul_nonneg (mul_nonneg hd (by positivity))
      (pow_nonneg (le_trans zero_le_one (le_max_right R 1)) (2 * K))
    have hsub_bd : ∀ n ∈ S, ‖fderiv ℝ f (y k) -
        fderiv ℝ f ((f ^ ((k - (n - (K : ℤ))).toNat : ℤ)) (y (n - (K : ℤ))))‖ ≤ r D := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      let i := (k - (n - (K : ℤ))).toNat
      have hi_le : i ≤ 2 * K := by omega
      have hni_eq : n - (K : ℤ) + (i : ℤ) = k := by omega
      have hdev := exact_orbit_dev_le_bound hf hd hy (n - (K : ℤ)) hi_le
      rw [hni_eq] at hdev
      exact (hf.norm_fderiv_sub_le (y k) ((f ^ (i : ℤ)) (y (n - (K : ℤ))))).trans
        (hf.monotoneOn_modulus (norm_nonneg _) hD_nonneg
          (by simpa only [D, Nat.cast_mul, Nat.cast_ofNat] using hdev))
    calc ‖∑ n ∈ S, blockTentWeight K n k •
            (fderiv ℝ f (y k) -
              fderiv ℝ f ((f ^ ((k - (n - (K : ℤ))).toNat : ℤ)) (y (n - (K : ℤ)))))
              (u n (k - (n - (K : ℤ))).toNat)‖
        ≤ ∑ n ∈ S, ‖blockTentWeight K n k •
            (fderiv ℝ f (y k) -
              fderiv ℝ f ((f ^ ((k - (n - (K : ℤ))).toNat : ℤ)) (y (n - (K : ℤ)))))
              (u n (k - (n - (K : ℤ))).toNat)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S, blockTentWeight K n k * (r D * (L_c * ‖w‖)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (blockTentWeight_nonneg K n k)]
          refine mul_le_mul_of_nonneg_left ?_ (blockTentWeight_nonneg K n k)
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hsub_bd n hn) (hu_bd n _) (norm_nonneg _) (hf.modulus_nonneg hD_nonneg))
      _ = (∑ n ∈ S, blockTentWeight K n k) * (r D * L_c * ‖w‖) := by
          rw [← Finset.sum_mul]
          congr 1
          ring
      _ = (r D * L_c) * ‖w‖ := by
          rw [sum_blockTentWeight_eq_one_of_subset hK hsub0, one_mul]
      _ ≤ (1 / 4 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_right hr_bd (norm_nonneg w)
  calc ‖approxInvRaw P Q hf K y w (k + 1) - fderivEquiv hf (y k) (approxInvRaw P Q hf K y w k) -
          w k‖
      ≤ ‖∑ n ∈ S, (blockTentWeight K n (k + 1) - blockTentWeight K n k) •
          u n ((k - (n - (K : ℤ))).toNat + 1)‖ +
        ‖∑ n ∈ S, blockTentWeight K n k •
          (fderiv ℝ f (y k) -
            fderiv ℝ f ((f ^ ((k - (n - (K : ℤ))).toNat : ℤ)) (y (n - (K : ℤ)))))
            (u n (k - (n - (K : ℤ))).toNat)‖ := by
        rw [approxInvRaw_split P Q hf hGH hK y w k]; exact norm_sub_le _ _
    _ ≤ (1 / 4 : ℝ) * ‖w‖ + (1 / 4 : ℝ) * ‖w‖ := add_le_add hterm1 hterm2
    _ = (1 / 2 : ℝ) * ‖w‖ := by ring

end ApproxRightInv

section OrbitOperators

private noncomputable def periodicSubmodule (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) : ClosedSubmodule ℝ (BoundedContinuousFunction ℤ E) where
  carrier := {v : BoundedContinuousFunction ℤ E | ∀ k : ℤ, v (k + (m : ℤ)) = v k}
  zero_mem' k := by simp
  add_mem' {u v} hu hv k := by simp [hu k, hv k]
  smul_mem' c {v} hv k := by simp [hv k]
  isClosed' := by
    have heq : {v : BoundedContinuousFunction ℤ E | ∀ k : ℤ, v (k + (m : ℤ)) = v k} =
        ⋂ k : ℤ, {v : BoundedContinuousFunction ℤ E | v (k + (m : ℤ)) = v k} := by
      ext v
      simp
    rw [heq]
    exact isClosed_iInter fun k ↦
      isClosed_eq (BoundedContinuousFunction.lipschitz_eval_const (k + (m : ℤ))).continuous
        (BoundedContinuousFunction.lipschitz_eval_const k).continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def orbitLinearOp {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (y : ℤ → E) :
    BoundedContinuousFunction ℤ E →L[ℝ] BoundedContinuousFunction ℤ E :=
  have hbd : ∀ (v : BoundedContinuousFunction ℤ E) (k : ℤ),
      ‖v (k + 1) - fderivEquiv hf (y k) (v k)‖ ≤ (1 + R) * ‖v‖ := fun v k ↦
    (norm_sub_le _ _).trans <|
      (add_le_add (v.norm_coe_le_norm (k + 1))
        ((fderivEquiv hf (y k) : E →L[ℝ] E).le_opNorm _)).trans <|
      (add_le_add le_rfl (mul_le_mul (norm_fderivEquiv_le hf (y k)) (v.norm_coe_le_norm k)
        (norm_nonneg _) hf.bound_pos.le)).trans_eq (by ring)
  LinearMap.mkContinuous
    { toFun := fun v ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun k : ℤ ↦ v (k + 1) - fderivEquiv hf (y k) (v k)) ((1 + R) * ‖v‖) (hbd v)
      map_add' := fun u v ↦ by
        ext k
        change (u + v) (k + 1) - fderivEquiv hf (y k) ((u + v) k) =
          (u (k + 1) - fderivEquiv hf (y k) (u k)) + (v (k + 1) - fderivEquiv hf (y k) (v k))
        simp only [add_apply, map_add]
        abel
      map_smul' := fun c v ↦ by
        ext k
        change (c • v) (k + 1) - fderivEquiv hf (y k) ((c • v) k) =
          c • (v (k + 1) - fderivEquiv hf (y k) (v k))
        simp only [smul_apply, map_smul, smul_sub] }
    (1 + R)
    fun v ↦ (BoundedContinuousFunction.norm_le (mul_nonneg (by linarith [hf.bound_pos])
      (norm_nonneg v))).mpr (hbd v)

private lemma orbitLinearOp_apply {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (y : ℤ → E)
    (v : BoundedContinuousFunction ℤ E) (k : ℤ) :
    orbitLinearOp hf y v k = v (k + 1) - fderivEquiv hf (y k) (v k) := rfl

private noncomputable def nonlinearOp {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (y : ℤ → E) (d : ℝ)
    (hy : IsDeltaPseudotrajectory f d y) (v : BoundedContinuousFunction ℤ E) :
    BoundedContinuousFunction ℤ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k : ℤ ↦ nonlinearRemainder f (y k) (v k) - (y (k + 1) - f (y k)))
    (‖v‖ * r ‖v‖ + d)
    fun k ↦ by
      have h1 : ‖nonlinearRemainder f (y k) (v k)‖ ≤ ‖v‖ * r ‖v‖ := by
        refine (norm_nonlinearRemainder_le hf (y k) (v k)).trans ?_
        exact mul_le_mul (v.norm_coe_le_norm k)
          (hf.monotoneOn_modulus (norm_nonneg _) (norm_nonneg _) (v.norm_coe_le_norm k))
          (hf.modulus_nonneg (norm_nonneg _)) (norm_nonneg v)
      have h2 : ‖y (k + 1) - f (y k)‖ ≤ d := (isDeltaPseudotrajectory_iff.mp hy) k
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private lemma nonlinearOp_apply {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (y : ℤ → E) (d : ℝ)
    (hy : IsDeltaPseudotrajectory f d y) (v : BoundedContinuousFunction ℤ E) (k : ℤ) :
    nonlinearOp hf y d hy v k = nonlinearRemainder f (y k) (v k) - (y (k + 1) - f (y k)) := rfl

private lemma norm_nonlinearOp_zero_le {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (y : ℤ → E) {d : ℝ} (hd : 0 ≤ d)
    (hy : IsDeltaPseudotrajectory f d y) :
    ‖nonlinearOp hf y d hy 0‖ ≤ d := by
  refine (BoundedContinuousFunction.norm_le hd).mpr fun k ↦ ?_
  rw [nonlinearOp_apply, FunLike.coe_zero, Pi.zero_apply,
    nonlinearRemainder_zero, zero_sub, norm_neg]
  exact (isDeltaPseudotrajectory_iff.mp hy) k

private lemma lipschitzOn_nonlinearOp {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (y : ℤ → E) (d : ℝ)
    (hy : IsDeltaPseudotrajectory f d y) {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzOnWith ⟨r ρ, hf.modulus_nonneg hρ.le⟩ (nonlinearOp hf y d hy)
      (Metric.closedBall (0 : BoundedContinuousFunction ℤ E) ρ) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv
  have hr_nonneg : 0 ≤ r ρ := hf.modulus_nonneg hρ.le
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hr_nonneg (norm_nonneg (u - v)))).mpr
    fun k ↦ ?_
  change ‖nonlinearOp hf y d hy u k - nonlinearOp hf y d hy v k‖ ≤ r ρ * ‖u - v‖
  rw [nonlinearOp_apply, nonlinearOp_apply,
    show (nonlinearRemainder f (y k) (u k) - (y (k + 1) - f (y k))) -
        (nonlinearRemainder f (y k) (v k) - (y (k + 1) - f (y k))) =
      nonlinearRemainder f (y k) (u k) - nonlinearRemainder f (y k) (v k) by abel]
  have huk : ‖u k‖ ≤ ρ := (u.norm_coe_le_norm k).trans hu
  have hvk : ‖v k‖ ≤ ρ := (v.norm_coe_le_norm k).trans hv
  have hrem := norm_nonlinearRemainder_sub_le hf hρ (x := y k) huk hvk
  have hdiff : ‖u k - v k‖ ≤ ‖u - v‖ := (u - v).norm_coe_le_norm k
  exact hrem.trans (mul_le_mul_of_nonneg_left hdiff hr_nonneg)

private lemma geom_rightInv_of_approx {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : X →L[ℝ] X) (approx : X → X) {L_c : ℝ} (hLc : 0 ≤ L_c)
    (happrox_norm : ∀ g : X, ‖approx g‖ ≤ L_c * ‖g‖)
    (happrox_err : ∀ g : X, ‖S (approx g) - g‖ ≤ (1 / 2 : ℝ) * ‖g‖) :
    ∀ w : X, ∃ u : X, S u = w ∧ ‖u‖ ≤ 2 * L_c * ‖w‖ := by
  intro w
  let κ : ℝ := 1 / 2
  have hκ0 : 0 ≤ κ := by norm_num
  have hκ1 : κ < 1 := by norm_num
  let wSeq : ℕ → X := Nat.rec w (fun _ prev ↦ prev - S (approx prev))
  let uSeq : ℕ → X := fun j ↦ approx (wSeq j)
  have hw_bd : ∀ j : ℕ, ‖wSeq j‖ ≤ κ ^ j * ‖w‖ := fun j ↦ by
    induction j with
    | zero => simp [wSeq]
    | succ j ih =>
      calc ‖wSeq (j + 1)‖ = ‖S (approx (wSeq j)) - wSeq j‖ := norm_sub_rev _ _
        _ ≤ κ * ‖wSeq j‖ := happrox_err (wSeq j)
        _ ≤ κ * (κ ^ j * ‖w‖) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (j + 1) * ‖w‖ := by rw [pow_succ']; ring
  have hgeom : Summable fun j : ℕ ↦ (L_c * ‖w‖) * κ ^ j :=
    (summable_geometric_of_lt_one hκ0 hκ1).mul_left (L_c * ‖w‖)
  have hu_le : ∀ j : ℕ, ‖uSeq j‖ ≤ (L_c * ‖w‖) * κ ^ j := fun j ↦
    (happrox_norm (wSeq j)).trans ((mul_le_mul_of_nonneg_left (hw_bd j) hLc).trans_eq (by ring))
  have hsn : Summable fun j : ℕ ↦ ‖uSeq j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_le hgeom
  have hu_sum : Summable uSeq := Summable.of_norm hsn
  refine ⟨∑' j : ℕ, uSeq j, ?_, ?_⟩
  · have hpart : ∀ n : ℕ, S (∑ j ∈ Finset.range n, uSeq j) = w - wSeq n := fun n ↦ by
      induction n with
      | zero => simp [wSeq]
      | succ n ih =>
        rw [Finset.sum_range_succ, map_add, ih]
        dsimp only [uSeq, wSeq]
        abel
    have hlim_u : Tendsto (fun n : ℕ ↦ S (∑ j ∈ Finset.range n, uSeq j)) atTop
        (𝓝 (S (∑' j : ℕ, uSeq j))) :=
      S.continuous.continuousAt.tendsto.comp hu_sum.hasSum.tendsto_sum_nat
    have hw_lim : Tendsto wSeq atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) hw_bd
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const ‖w‖)
    have hlim_w : Tendsto (fun n : ℕ ↦ w - wSeq n) atTop (𝓝 w) := by
      simpa using tendsto_const_nhds.sub hw_lim
    exact tendsto_nhds_unique hlim_u (by simpa only [hpart] using hlim_w)
  · refine (norm_tsum_le_tsum_norm hsn).trans <| (hsn.tsum_le_tsum hu_le hgeom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hκ0 hκ1]
    norm_num [κ]
    ring

private lemma orbit_eq_zpow_of_step {f : E ≃ₜ E} {R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) {y : ℤ → E} {v : BoundedContinuousFunction ℤ E} {d : ℝ}
    (hy : IsDeltaPseudotrajectory f d y) (heq : orbitLinearOp hf y v = nonlinearOp hf y d hy v)
    (k : ℤ) :
    y k + v k = (f ^ k) (y 0 + v 0) := by
  have hstep : ∀ n : ℤ, y (n + 1) + v (n + 1) = f (y n + v n) := fun n ↦ by
    have hn := DFunLike.congr_fun heq n
    rw [orbitLinearOp_apply, nonlinearOp_apply, nonlinearRemainder_apply, fderivEquiv_apply] at hn
    calc y (n + 1) + v (n + 1)
        = (v (n + 1) - fderiv ℝ f (y n) (v n)) + (y (n + 1) + fderiv ℝ f (y n) (v n)) := by
          abel
      _ = (f (y n + v n) - f (y n) - fderiv ℝ f (y n) (v n) - (y (n + 1) - f (y n))) +
            (y (n + 1) + fderiv ℝ f (y n) (v n)) := by rw [hn]
      _ = f (y n + v n) := by abel
  induction k using Int.induction_on with
  | zero => rfl
  | succ i ih =>
    rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ← ih, add_comm 1 (i : ℤ)]
    exact hstep (i : ℤ)
  | pred i ih =>
    have hsub := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel] at hsub
    have hsymm : y (-(i : ℤ) - 1) + v (-(i : ℤ) - 1) = f.symm (y (-(i : ℤ)) + v (-(i : ℤ))) :=
      f.injective (by rw [f.apply_symm_apply, ← hsub])
    rw [hsymm, ih, sub_eq_add_neg, add_comm (-(i : ℤ)) (-1), zpow_add, zpow_neg_one,
      Homeomorph.mul_apply]
    rfl

end OrbitOperators

section MainShadowing

private lemma shadowing_general_of_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E} {C lam R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (hGH : HasGeneralizedHyperbolicityWith f P Q C lam)
    {K : ℕ} (hK : 1 ≤ K) (hK_bd : 2 * (C + 2 * C ^ 2 * lam / (1 - lam)) / (K : ℝ) ≤ 1 / 4)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d)
    (h1θ_le : (1 - 2 * (C + 2 * C ^ 2 * lam / (1 - lam)) * r ρ)⁻¹ ≤ 2)
    (hθ_lt : 2 * (C + 2 * C ^ 2 * lam / (1 - lam)) * r ρ < 1)
    (h4L_d : 4 * (C + 2 * C ^ 2 * lam / (1 - lam)) * d ≤ ρ)
    (hrD_bd : r (d * (2 * K : ℝ) * (max R 1) ^ (2 * K)) *
      (C + 2 * C ^ 2 * lam / (1 - lam)) ≤ 1 / 4)
    {y : ℤ → E} (hy : IsDeltaPseudotrajectory f d y) :
    ∃ x : E, ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤ 4 * (C + 2 * C ^ 2 * lam / (1 - lam)) * d := by
  let L_c : ℝ := C + 2 * C ^ 2 * lam / (1 - lam)
  have hLc_pos : 0 < L_c := by
    have hC := hGH.const_pos
    have hlam0 := hGH.rate_pos
    have h1lam : 0 < 1 - lam := sub_pos.mpr hGH.rate_lt_one
    positivity
  have hsurj : ∀ w : BoundedContinuousFunction ℤ E,
      ∃ q : BoundedContinuousFunction ℤ E,
        orbitLinearOp hf y q = w ∧ ‖q‖ ≤ (2 * L_c) * ‖w‖ :=
    geom_rightInv_of_approx (orbitLinearOp hf y) (approxInvBCF P Q hf hGH hK y) hLc_pos.le
      (norm_approxInvBCF_le P Q hf hGH hK y)
      (fun g ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr fun k ↦
        approxInvRaw_err_le hf hGH hK hK_bd hd.le hy hrD_bd g k)
  have hN0 := norm_nonlinearOp_zero_le hf y hd.le hy
  have hlg : ∀ a : ℝ, a ≤ d → (2 * L_c) * a / (1 - (2 * L_c) * r ρ) ≤ 4 * L_c * d := fun a ha ↦ by
    calc (2 * L_c) * a / (1 - (2 * L_c) * r ρ)
        = (2 * L_c) * a * (1 - (2 * L_c) * r ρ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * L_c) * d * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) h1θ_le
            (inv_nonneg.mpr (sub_pos.mpr hθ_lt).le) (by positivity)
      _ = 4 * L_c * d := by ring
  have hball : (2 * L_c) * ‖nonlinearOp hf y d hy 0‖ / (1 - (2 * L_c) * r ρ) ≤ ρ :=
    (hlg _ hN0).trans h4L_d
  obtain ⟨v, hv_eq, hv_bd, -⟩ := lyusternikGravesCorrection (by positivity : 0 < 2 * L_c)
    hsurj hρ (hf.modulus_nonneg hρ.le) (lipschitzOn_nonlinearOp hf y d hy hρ) hθ_lt hball
  have hv_le : ‖v‖ ≤ 4 * L_c * d := hv_bd.trans (hlg _ hN0)
  refine ⟨y 0 + v 0, fun k ↦ ?_⟩
  rw [← orbit_eq_zpow_of_step hf hy hv_eq k, sub_add_cancel_left, norm_neg]
  exact (v.norm_coe_le_norm k).trans hv_le

private lemma shadowing_periodic_of_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E} {C lam R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r) (hGH : HasGeneralizedHyperbolicityWith f P Q C lam)
    {K : ℕ} (hK : 1 ≤ K) (hK_bd : 2 * (C + 2 * C ^ 2 * lam / (1 - lam)) / (K : ℝ) ≤ 1 / 4)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d)
    (h1θ_le : (1 - 2 * (C + 2 * C ^ 2 * lam / (1 - lam)) * r ρ)⁻¹ ≤ 2)
    (hθ_lt : 2 * (C + 2 * C ^ 2 * lam / (1 - lam)) * r ρ < 1)
    (h4L_d : 4 * (C + 2 * C ^ 2 * lam / (1 - lam)) * d ≤ ρ)
    (hrD_bd : r (d * (2 * K : ℝ) * (max R 1) ^ (2 * K)) *
      (C + 2 * C ^ 2 * lam / (1 - lam)) ≤ 1 / 4)
    {m : ℕ} {y : ℤ → E} (hy_per : ∀ k : ℤ, y (k + (m : ℤ)) = y k)
    (hy : IsDeltaPseudotrajectory f d y) :
    ∃ x : E, (f ^ (m : ℤ)) x = x ∧ ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤
      4 * (C + 2 * C ^ 2 * lam / (1 - lam)) * d := by
  let L_c : ℝ := C + 2 * C ^ 2 * lam / (1 - lam)
  have hLc_pos : 0 < L_c := by
    have hC := hGH.const_pos
    have hlam0 := hGH.rate_pos
    have h1lam : 0 < 1 - lam := sub_pos.mpr hGH.rate_lt_one
    positivity
  let P_m := periodicSubmodule E m
  have hlin_per : ∀ v : BoundedContinuousFunction ℤ E, v ∈ P_m →
      orbitLinearOp hf y v ∈ P_m := fun v hv k ↦ by
    rw [orbitLinearOp_apply, orbitLinearOp_apply,
      show (k + (m : ℤ)) + 1 = (k + 1) + (m : ℤ) by ring, hv (k + 1), hy_per k, hv k]
  have hnonlin_per : ∀ v : BoundedContinuousFunction ℤ E, v ∈ P_m →
      nonlinearOp hf y d hy v ∈ P_m := fun v hv k ↦ by
    rw [nonlinearOp_apply, nonlinearOp_apply,
      show (k + (m : ℤ)) + 1 = (k + 1) + (m : ℤ) by ring, hy_per k, hv k, hy_per (k + 1)]
  have happrox_per : ∀ w : BoundedContinuousFunction ℤ E, w ∈ P_m →
      approxInvBCF P Q hf hGH hK y w ∈ P_m := fun w hw k ↦ by
    rw [approxInvBCF_apply, approxInvBCF_apply]
    exact approxInvRaw_periodic P Q hf K hy_per hw k
  let L_m : P_m →L[ℝ] P_m :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ⟨orbitLinearOp hf y v.1, hlin_per v.1 v.2⟩
        map_add' := fun u v ↦ Subtype.ext (map_add (orbitLinearOp hf y) u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul (orbitLinearOp hf y) c u.1) }
      ‖orbitLinearOp hf y‖
      fun v ↦ by
        change ‖orbitLinearOp hf y v.1‖ ≤ ‖orbitLinearOp hf y‖ * ‖v.1‖
        exact (orbitLinearOp hf y).le_opNorm v.1
  let approx_m : P_m → P_m := fun w ↦ ⟨approxInvBCF P Q hf hGH hK y w.1, happrox_per w.1 w.2⟩
  have hsurj_m : ∀ w : P_m, ∃ q : P_m, L_m q = w ∧ ‖q‖ ≤ (2 * L_c) * ‖w‖ :=
    geom_rightInv_of_approx L_m approx_m hLc_pos.le
      (fun w ↦ by
        change ‖approxInvBCF P Q hf hGH hK y w.1‖ ≤ L_c * ‖w.1‖
        exact norm_approxInvBCF_le P Q hf hGH hK y w.1)
      (fun w ↦ by
        change ‖orbitLinearOp hf y (approxInvBCF P Q hf hGH hK y w.1) - w.1‖ ≤
          (1 / 2 : ℝ) * ‖w.1‖
        exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun k ↦
          approxInvRaw_err_le hf hGH hK hK_bd hd.le hy hrD_bd w.1 k)
  let N_m : P_m → P_m := fun v ↦ ⟨nonlinearOp hf y d hy v.1, hnonlin_per v.1 v.2⟩
  have hN_m_lip : LipschitzOnWith ⟨r ρ, hf.modulus_nonneg hρ.le⟩ N_m
      (Metric.closedBall (0 : P_m) ρ) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    have hu' : u.1 ∈ Metric.closedBall (0 : BoundedContinuousFunction ℤ E) ρ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, ClosedSubmodule.norm_coe] using hu
    have hv' : v.1 ∈ Metric.closedBall (0 : BoundedContinuousFunction ℤ E) ρ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, ClosedSubmodule.norm_coe] using hv
    exact (lipschitzOn_nonlinearOp hf y d hy hρ).dist_le_mul u.1 hu' v.1 hv'
  have hN0 : ‖N_m 0‖ ≤ d := by
    change ‖nonlinearOp hf y d hy 0‖ ≤ d
    exact norm_nonlinearOp_zero_le hf y hd.le hy
  have hlg : (2 * L_c) * ‖N_m 0‖ / (1 - (2 * L_c) * r ρ) ≤ 4 * L_c * d := by
    calc (2 * L_c) * ‖N_m 0‖ / (1 - (2 * L_c) * r ρ)
        = (2 * L_c) * ‖N_m 0‖ * (1 - (2 * L_c) * r ρ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * L_c) * d * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN0 (by positivity)) h1θ_le
            (inv_nonneg.mpr (sub_pos.mpr hθ_lt).le) (by positivity)
      _ = 4 * L_c * d := by ring
  obtain ⟨v, hv_eq, hv_bd, -⟩ := lyusternikGravesCorrection (by positivity : 0 < 2 * L_c)
    hsurj_m hρ (hf.modulus_nonneg hρ.le) hN_m_lip hθ_lt (hlg.trans h4L_d)
  have hv_eq' : orbitLinearOp hf y v.1 = nonlinearOp hf y d hy v.1 := congrArg Subtype.val hv_eq
  have hv_le : ‖v.1‖ ≤ 4 * L_c * d :=
    (ClosedSubmodule.norm_coe v).symm ▸ hv_bd.trans hlg
  refine ⟨y 0 + v.1 0, ?_, fun k ↦ ?_⟩
  · rw [← orbit_eq_zpow_of_step hf hy hv_eq' (m : ℤ)]
    have hy0 : y (m : ℤ) = y 0 := by simpa only [zero_add] using hy_per 0
    have hv0 : v.1 (m : ℤ) = v.1 0 := by simpa only [zero_add] using v.2 0
    rw [hy0, hv0]
  · rw [← orbit_eq_zpow_of_step hf hy hv_eq' k, sub_add_cancel_left, norm_neg]
    exact (v.1.norm_coe_le_norm k).trans hv_le

/-- Quantitative Lipschitz shadowing and Lipschitz periodic shadowing for any uniform global $C^1$
diffeomorphism `f : E ≃ₜ E` on a real Banach space `E` satisfying explicit-projection
generalized hyperbolicity `HasGeneralizedHyperbolicityWith f P Q C lam`: there exist `M > 0`
and `d₀ > 0` (independent of `d`, the pseudotrajectory, and the period) such that for every
`0 < d < d₀`, every `d`-pseudotrajectory is `M * d`-shadowed by an exact orbit, and every
`m`-periodic `d`-pseudotrajectory (`1 ≤ m`) is `M * d`-shadowed by an `m`-periodic orbit. -/
theorem exists_lipschitzShadowing_and_periodic_of_hasGeneralizedHyperbolicityWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E ≃ₜ E} {P Q : E → E →L[ℝ] E} {C lam R : ℝ} {r : ℝ → ℝ}
    (hf : IsUniformGlobalC1With f R r)
    (hGH : HasGeneralizedHyperbolicityWith f P Q C lam) :
    ∃ M > 0, ∃ d₀ > 0, ∀ d : ℝ, 0 < d → d < d₀ →
      (∀ y : ℤ → E, IsDeltaPseudotrajectory f d y →
        ∃ x : E, ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤ M * d) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ y : ℤ → E, (∀ k : ℤ, y (k + (m : ℤ)) = y k) →
        IsDeltaPseudotrajectory f d y →
        ∃ x : E, (f ^ (m : ℤ)) x = x ∧ ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤ M * d) := by
  have hC : 0 < C := hGH.const_pos
  have hlam0 : 0 < lam := hGH.rate_pos
  have hlam1 : lam < 1 := hGH.rate_lt_one
  let L_c : ℝ := C + 2 * C ^ 2 * lam / (1 - lam)
  have hLc_pos : 0 < L_c := by
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
    positivity
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (8 * L_c)
  have hK_pos : (0 : ℝ) < K := lt_trans (by positivity) hK_gt
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp hK_pos)
  have hK_bd : 2 * L_c / (K : ℝ) ≤ 1 / 4 :=
    ((div_lt_iff₀ hK_pos).mpr (by linarith)).le
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto_modulus
    (8 * L_c)⁻¹ (by positivity)
  let ρ : ℝ := δ₁ / 2
  have hρ : 0 < ρ := half_pos hδ₁
  have hrρ_le : r ρ ≤ (8 * L_c)⁻¹ := by
    have hdist : dist ρ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.le]
      exact half_lt_self hδ₁
    have hr := hδ₁_lt hρ.le hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf.modulus_nonneg hρ.le)] at hr
    exact hr.le
  have hθ_half : 4 * L_c * r ρ ≤ 1 / 2 := by
    calc 4 * L_c * r ρ ≤ 4 * L_c * (8 * L_c)⁻¹ :=
          mul_le_mul_of_nonneg_left hrρ_le (by positivity)
      _ = 1 / 2 := by field_simp [hLc_pos.ne']; norm_num
  have hθ_lt : (2 * L_c) * r ρ < 1 := by linarith
  have h1θ_le : (1 - (2 * L_c) * r ρ)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hθ_lt)]
    linarith
  obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto_modulus
    (4 * L_c)⁻¹ (by positivity)
  let S_R : ℝ := (2 * K : ℝ) * (max R 1) ^ (2 * K)
  have hSR_pos : 0 < S_R :=
    mul_pos (by positivity) (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right R 1)) (2 * K))
  let d₀ : ℝ := min (ρ / (4 * L_c)) ((δ₂ / 2) / S_R)
  have hd₀_pos : 0 < d₀ := lt_min (div_pos hρ (by positivity)) (div_pos (half_pos hδ₂) hSR_pos)
  refine ⟨4 * L_c, by positivity, d₀, hd₀_pos, fun d hd hd₀ ↦ ?_⟩
  have h4L_d : 4 * L_c * d ≤ ρ := by
    have hd_le : d ≤ ρ / (4 * L_c) := hd₀.le.trans (min_le_left _ _)
    calc 4 * L_c * d ≤ 4 * L_c * (ρ / (4 * L_c)) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = ρ := by field_simp [hLc_pos.ne']
  have hrD_bd : r (d * (2 * K : ℝ) * (max R 1) ^ (2 * K)) * L_c ≤ 1 / 4 := by
    let D := d * (2 * K : ℝ) * (max R 1) ^ (2 * K)
    have hD_nonneg : 0 ≤ D := mul_nonneg (mul_nonneg hd.le (by positivity))
      (pow_nonneg (le_trans zero_le_one (le_max_right R 1)) (2 * K))
    have hD_lt : D < δ₂ := by
      have hd_le : d ≤ (δ₂ / 2) / S_R := hd₀.le.trans (min_le_right _ _)
      calc D = d * S_R := by simp only [D, S_R]; ring
        _ ≤ ((δ₂ / 2) / S_R) * S_R := mul_le_mul_of_nonneg_right hd_le hSR_pos.le
        _ = δ₂ / 2 := div_mul_cancel₀ _ hSR_pos.ne'
        _ < δ₂ := half_lt_self hδ₂
    have hdist : dist D 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hD_nonneg]
      exact hD_lt
    have hr := hδ₂_lt hD_nonneg hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf.modulus_nonneg hD_nonneg)] at hr
    calc r D * L_c ≤ (4 * L_c)⁻¹ * L_c := mul_le_mul_of_nonneg_right hr.le hLc_pos.le
      _ = 1 / 4 := by field_simp [hLc_pos.ne']
  exact ⟨fun y hy ↦ shadowing_general_of_bounds hf hGH hK hK_bd hρ hd h1θ_le hθ_lt h4L_d hrD_bd hy,
    fun m _hm y hy_per hy ↦
      shadowing_periodic_of_bounds hf hGH hK hK_bd hρ hd h1θ_le hθ_lt h4L_d hrD_bd hy_per hy⟩

/-- Existential Lipschitz shadowing and Lipschitz periodic shadowing for any generalized-hyperbolic
diffeomorphism `f : E ≃ₜ E` on a real Banach space `E`. -/
theorem exists_lipschitzShadowing_and_periodic_of_hasGeneralizedHyperbolicity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E ≃ₜ E} (hGH : HasGeneralizedHyperbolicity f) :
    ∃ M > 0, ∃ d₀ > 0, ∀ d : ℝ, 0 < d → d < d₀ →
      (∀ y : ℤ → E, IsDeltaPseudotrajectory f d y →
        ∃ x : E, ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤ M * d) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ y : ℤ → E, (∀ k : ℤ, y (k + (m : ℤ)) = y k) →
        IsDeltaPseudotrajectory f d y →
        ∃ x : E, (f ^ (m : ℤ)) x = x ∧ ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤ M * d) := by
  obtain ⟨P, Q, C, lam, hGHw⟩ := hasGeneralizedHyperbolicity_iff.mp hGH
  obtain ⟨R, r, hf⟩ := isUniformGlobalC1_iff.mp hGHw.isUniformGlobalC1
  exact exists_lipschitzShadowing_and_periodic_of_hasGeneralizedHyperbolicityWith hf hGHw

/-- Local `d₀`-guarded two-sided Lipschitz shadowing for any generalized-hyperbolic diffeomorphism
`f : E ≃ₜ E` on a real Banach space `E`. -/
theorem hasTwoSidedLipschitzShadowingWith_of_hasGeneralizedHyperbolicity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E ≃ₜ E} (hGH : HasGeneralizedHyperbolicity f) :
    ∃ M > 0, ∃ d₀ > 0, ∀ d : ℝ, 0 < d → d < d₀ →
      ∀ y : ℤ → E, IsDeltaPseudotrajectory f d y →
        ∃ x : E, ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤ M * d := by
  obtain ⟨M, hM, d₀, hd₀, hshad⟩ :=
    exists_lipschitzShadowing_and_periodic_of_hasGeneralizedHyperbolicity hGH
  exact ⟨M, hM, d₀, hd₀, fun d hd hd0 ↦ (hshad d hd hd0).1⟩

/-- Qualitative two-sided shadowing (`PaperLib.Dynamics.HasBiInfiniteShadowing f`) for any
generalized-hyperbolic diffeomorphism `f : E ≃ₜ E` on a real Banach space `E`. -/
theorem hasBiInfiniteShadowing_of_hasGeneralizedHyperbolicity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E ≃ₜ E} (hGH : HasGeneralizedHyperbolicity f) :
    HasBiInfiniteShadowing f := by
  obtain ⟨M, hM, d₀, hd₀, hshad⟩ :=
    hasTwoSidedLipschitzShadowingWith_of_hasGeneralizedHyperbolicity hGH
  rw [hasBiInfiniteShadowing_iff]
  intro ε hε
  let d : ℝ := min (d₀ / 2) (ε / M)
  have hd_pos : 0 < d := lt_min (half_pos hd₀) (div_pos hε hM)
  have hd_lt : d < d₀ := (min_le_left _ _).trans_lt (half_lt_self hd₀)
  refine ⟨d, hd_pos, fun y hy ↦ ?_⟩
  obtain ⟨x, hx⟩ := hshad d hd_pos hd_lt y hy
  exact ⟨x, fun k ↦ (hx k).trans <|
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq (mul_div_cancel₀ ε hM.ne')⟩

end MainShadowing

section Witnesses

/-- Positive benchmark on any real Banach space `E`: `dilateTwoHomeomorph E` satisfies both
Lipschitz shadowing and Lipschitz periodic shadowing. -/
theorem dilateTwoHomeomorph_lipschitzShadowing_and_periodic (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∃ M > 0, ∃ d₀ > 0, ∀ d : ℝ, 0 < d → d < d₀ →
      (∀ y : ℤ → E, IsDeltaPseudotrajectory (dilateTwoHomeomorph E) d y →
        ∃ x : E, ∀ k : ℤ, ‖y k - ((dilateTwoHomeomorph E) ^ k) x‖ ≤ M * d) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ y : ℤ → E, (∀ k : ℤ, y (k + (m : ℤ)) = y k) →
        IsDeltaPseudotrajectory (dilateTwoHomeomorph E) d y →
        ∃ x : E, ((dilateTwoHomeomorph E) ^ (m : ℤ)) x = x ∧
          ∀ k : ℤ, ‖y k - ((dilateTwoHomeomorph E) ^ k) x‖ ≤ M * d) :=
  exists_lipschitzShadowing_and_periodic_of_hasGeneralizedHyperbolicity
    (hasGeneralizedHyperbolicity_dilateTwoHomeomorph E)

/-- Positive non-vacuity witness on any nontrivial real Banach space `E`: `dilateTwoHomeomorph E`
differs from `Homeomorph.refl E`, belongs to `𝔇(E)`, is generalized hyperbolic, and satisfies
both Lipschitz shadowing and Lipschitz periodic shadowing. -/
theorem exists_nontrivial_lipschitzShadowing_and_periodic (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ f : E ≃ₜ E, f ≠ Homeomorph.refl E ∧ IsUniformGlobalC1 f ∧
      HasGeneralizedHyperbolicity f ∧
      ∃ M > 0, ∃ d₀ > 0, ∀ d : ℝ, 0 < d → d < d₀ →
        (∀ y : ℤ → E, IsDeltaPseudotrajectory f d y →
          ∃ x : E, ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤ M * d) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ y : ℤ → E, (∀ k : ℤ, y (k + (m : ℤ)) = y k) →
          IsDeltaPseudotrajectory f d y →
          ∃ x : E, (f ^ (m : ℤ)) x = x ∧ ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤ M * d) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨dilateTwoHomeomorph E, fun h ↦ hv ?_, isUniformGlobalC1_dilateTwoHomeomorph E,
    hasGeneralizedHyperbolicity_dilateTwoHomeomorph E,
    dilateTwoHomeomorph_lipschitzShadowing_and_periodic E⟩
  have heq : (2 : ℝ) • v = v := by
    simpa [dilateTwoHomeomorph_apply] using congrFun (congrArg DFunLike.coe h) v
  have hzero : (2 - 1 : ℝ) • v = 0 := by rw [sub_smul, one_smul, heq, sub_self]
  norm_num at hzero
  exact hzero

/-- Negative witness on any nontrivial real normed space `E`: `Homeomorph.refl E` fails
`d₀`-guarded bounded two-sided shadowing at every `M` and `d₀ > 0`, via unit-speed linear
drift. -/
theorem not_lipschitzShadowing_refl (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (M : ℝ) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ¬ (∀ d : ℝ, 0 < d → d < d₀ →
      ∀ y : ℤ → E, IsDeltaPseudotrajectory (Homeomorph.refl E) d y →
        ∃ x : E, ∀ k : ℤ, ‖y k - ((Homeomorph.refl E) ^ k) x‖ ≤ M * d) := by
  intro hshad
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let d : ℝ := d₀ / 2
  have hd_pos : 0 < d := half_pos hd₀
  have hd_lt : d < d₀ := half_lt_self hd₀
  let u₀ : E := (d / ‖v₀‖) • v₀
  have hu₀_norm : ‖u₀‖ = d := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hd_pos.le hv₀_pos.le),
      div_mul_cancel₀ d hv₀_pos.ne']
  let y : ℤ → E := fun k ↦ (k : ℝ) • u₀
  have hy : IsDeltaPseudotrajectory (Homeomorph.refl E) d y :=
    isDeltaPseudotrajectory_iff.mpr fun k ↦ by
      change ‖((k + 1 : ℤ) : ℝ) • u₀ - (k : ℝ) • u₀‖ ≤ d
      rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_sub_cancel_left, hu₀_norm]
  obtain ⟨x, hx⟩ := hshad d hd_pos hd_lt y hy
  obtain ⟨N, hN⟩ := exists_nat_gt (M + ‖x‖ / d)
  have hNx : ‖(N : ℝ) • u₀ - x‖ ≤ M * d := by
    have hrefl : ((Homeomorph.refl E) ^ (N : ℤ)) x = x := by
      have h1 : Homeomorph.refl E = (1 : E ≃ₜ E) := rfl
      rw [h1, one_zpow]
      rfl
    simpa only [y, Int.cast_natCast, hrefl] using hx (N : ℤ)
  have hle : (N : ℝ) * d ≤ M * d + ‖x‖ := by
    calc (N : ℝ) * d = (N : ℝ) * ‖u₀‖ := by rw [hu₀_norm]
      _ = ‖(N : ℝ) • u₀‖ := by
          rw [norm_smul (N : ℝ) u₀, Real.norm_of_nonneg (Nat.cast_nonneg N)]
      _ = ‖((N : ℝ) • u₀ - x) + x‖ := by abel_nf
      _ ≤ ‖(N : ℝ) • u₀ - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ M * d + ‖x‖ := add_le_add hNx le_rfl
  have hdiv : (N : ℝ) ≤ M + ‖x‖ / d := by
    rw [← le_div_iff₀ hd_pos] at hle
    calc (N : ℝ) ≤ (M * d + ‖x‖) / d := hle
      _ = M + ‖x‖ / d := by rw [add_div, mul_div_cancel_right₀ _ hd_pos.ne']
  exact hN.not_ge hdiv

/-- Non-tautology witness on any nontrivial real normed space `E`: `Homeomorph.refl E` is
uniformly globally $C^1$ yet fails bounded two-sided shadowing at every `M > 0, d₀ > 0`. -/
theorem exists_nontrivial_not_lipschitzShadowing (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ f : E ≃ₜ E, IsUniformGlobalC1 f ∧
      ∀ M > 0, ∀ d₀ > 0, ¬ (∀ d : ℝ, 0 < d → d < d₀ →
        ∀ y : ℤ → E, IsDeltaPseudotrajectory f d y →
          ∃ x : E, ∀ k : ℤ, ‖y k - (f ^ k) x‖ ≤ M * d) :=
  ⟨Homeomorph.refl E, isUniformGlobalC1_refl E,
    fun M _ _ hd₀ ↦ not_lipschitzShadowing_refl E M hd₀⟩

end Witnesses

end PaperLib.Dynamics
