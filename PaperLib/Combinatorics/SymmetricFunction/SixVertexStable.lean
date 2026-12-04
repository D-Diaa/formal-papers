/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VertexModel.SixVertexAlgebra
public import PaperLib.Combinatorics.SymmetricFunction.SixVertexRational
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Filter.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bornology.Basic

/-!
# Stable Six-Vertex Symmetric Functions, Infinite-Parameter Limits, and Stability

This module develops the stable rational symmetric functions `Combinatorics.sixVertexH` associated
with the stochastic six-vertex model, their construction via infinite-spectral-parameter limits,
the exact evaluation of the degenerate domain-wall partition function
`Combinatorics.sixVertexInftyDWPF`, primary-alphabet permutation symmetry, and stability as a
primary variable tends to infinity.

All declarations depend only on standard Lean axioms.

## Main declarations

* `Combinatorics.boundedInv_one_eq_sum`, `Combinatorics.boundedInv_one_eq_card_lt_gt`,
  `Combinatorics.boundedInv_one_append_rev_compl`: binary inversion identities for `boundedInv 1`.
* `Combinatorics.sixVertexH`: the stable six-vertex rational symmetric function $H_S(x; z)$, with
  boundary specializations `Combinatorics.sixVertexH_eq_sixVertexF`,
  `Combinatorics.sixVertexH_zero`, and `Combinatorics.sixVertexH_eq_zero_of_lt`.
* `Combinatorics.multiRowFinOpVec`, `Combinatorics.sixVertexInftyDWPF`,
  `Combinatorics.sixVertexInftyLeftBlock`: finite-volume multi-row operators with arbitrary left
  and right boundary vectors, the degenerate domain-wall partition function $Z_N(q)$, and the
  left-block factorization `Combinatorics.sixVertexInftyLeftBlock_eq` and dotted counterpart
  `Combinatorics.sixVertexInfty_leftBlock_dot_eval`.
* `Combinatorics.sixVertexInftyDWPF_eq_prod`, `Combinatorics.sixVertexInftyDWPF_three`,
  `Combinatorics.sixVertex_dwpf_tendsto_infty`: exact evaluation
  $Z_N(q) = \prod_{i=1}^N (1 - q^{-i})$ and complex cobounded limit.
* `Combinatorics.prependSeq`, `Combinatorics.sixVertexF_prepend_tendsto_infty`,
  `Combinatorics.sixVertexH_eq_lim_div`: infinite-parameter limiting realization of $H_S$.
* `Combinatorics.sixVertexH_perm`, `Combinatorics.sixVertexH_tendsto_stability_of_le`,
  `Combinatorics.sixVertexH_tendsto_stability_of_eq`: permutation symmetry and stability of $H_S$.
* `Combinatorics.sixVertexH_witness`: concrete non-degenerate rational witness.
-/

public section

open scoped BigOperators Topology

namespace Combinatorics

open VertexModel

/-! ### 1. Binary inversion identities -/

section BinaryInversions

/-- Express `boundedInv 1 I` as a nested sum over `i < j`. -/
theorem boundedInv_one_eq_sum {N : ℕ} (I : Fin N → Fin 2) :
    boundedInv 1 I =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        (I i : ℕ) * (1 - (I j : ℕ)) := by
  rw [boundedInv_def]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter ..).symm

/-- Express `boundedInv 1 I` as the cardinality of `{(a, b) | a < b ∧ I b < I a}`. -/
theorem boundedInv_one_eq_card_lt_gt {N : ℕ} (I : Fin N → Fin 2) :
    boundedInv 1 I =
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ I p.2 < I p.1).card :=
  boundedInv_one_eq_card_inversions I

/-- The constant-`1` binary word has zero inversions. -/
@[simp] theorem boundedInv_one_const_one (N : ℕ) :
    boundedInv 1 (fun _ : Fin N ↦ (1 : Fin 2)) = 0 := boundedInv_const_top 1 N

/-- The constant-`0` binary word has zero inversions. -/
theorem boundedInv_one_const_zero (N : ℕ) :
    boundedInv 1 (fun _ : Fin N ↦ (0 : Fin 2)) = 0 := boundedInv_const_zero 1 N

/-- Prepending `0` preserves the binary inversion number. -/
theorem boundedInv_one_zero_cons {N : ℕ} (I : Fin N → Fin 2) :
    boundedInv 1 (Fin.cons (0 : Fin 2) I) = boundedInv 1 I := boundedInv_cons_zero 1 I

private theorem fin2_sub_one_val (a : Fin 2) :
    ((1 - a : Fin 2) : ℕ) = 1 - (a : ℕ) := by fin_cases a <;> decide

private theorem fin2_one_sub_sub (a : Fin 2) :
    1 - ((1 - a : Fin 2) : ℕ) = (a : ℕ) := by fin_cases a <;> decide

/-- Binary inversion number of `Fin.append I (fun s ↦ 1 - J s.rev)`:
`inv(I, J̄^rev) = inv(I) + inv(J) + |I| * |J|`. -/
theorem boundedInv_one_append_rev_compl {N M : ℕ} (I : Fin N → Fin 2) (J : Fin M → Fin 2) :
    boundedInv 1 (Fin.append I (fun s : Fin M ↦ 1 - J s.rev)) =
      boundedInv 1 I + boundedInv 1 J +
        (∑ r : Fin N, (I r : ℕ)) * (∑ s : Fin M, (J s : ℕ)) := by
  let f : Fin (N + M) → Fin 2 := Fin.append I (fun s : Fin M ↦ 1 - J s.rev)
  change boundedInv 1 f = _
  rw [boundedInv_def, Fin.sum_univ_add]
  have hL :
      (∑ i : Fin N, ∑ j : Fin (N + M),
          if Fin.castAdd M i < j then (f (Fin.castAdd M i) : ℕ) * (1 - (f j : ℕ)) else 0) =
        boundedInv 1 I + (∑ r : Fin N, (I r : ℕ)) * (∑ s : Fin M, (J s : ℕ)) := by
    simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib, Finset.sum_mul, boundedInv_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : Fin.castAdd M i < Fin.castAdd M j ↔ i < j := by
        simp only [Fin.lt_def, Fin.val_castAdd]
      simp only [f, Fin.append_left, hlt]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2 :
          (∑ j : Fin M,
              if Fin.castAdd M i < Fin.natAdd N j then
                (f (Fin.castAdd M i) : ℕ) * (1 - (f (Fin.natAdd N j) : ℕ))
              else 0) = (I i : ℕ) * ∑ j : Fin M, (J j.rev : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlt : Fin.castAdd M i < Fin.natAdd N j := by
          simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
        simp only [hlt, ↓reduceIte, f, Fin.append_left, Fin.append_right, fin2_one_sub_sub]
      rw [h2, Finset.mul_sum, Finset.mul_sum]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  have hR :
      (∑ i : Fin M, ∑ j : Fin (N + M),
          if Fin.natAdd N i < j then (f (Fin.natAdd N i) : ℕ) * (1 - (f j : ℕ)) else 0) =
        boundedInv 1 J := by
    have hinner :
        ∀ i : Fin M,
          (∑ j : Fin (N + M),
              if Fin.natAdd N i < j then (f (Fin.natAdd N i) : ℕ) * (1 - (f j : ℕ)) else 0) =
            ∑ j : Fin M, if j.rev < i.rev then (J j.rev : ℕ) * (1 - (J i.rev : ℕ)) else 0 := by
      intro i
      rw [Fin.sum_univ_add, Finset.sum_eq_zero (fun j _ ↦ by
        have hnot : ¬ Fin.natAdd N i < Fin.castAdd M j := by
          simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
        simp [hnot]), zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : Fin.natAdd N i < Fin.natAdd N j ↔ j.rev < i.rev := by
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_rev]; omega
      simp only [hiff, f, Fin.append_right]
      rw [fin2_sub_one_val, fin2_one_sub_sub, mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm, boundedInv_def]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
  rw [hL, hR]; omega

private theorem swap_adj_lt_of_ne {N k : ℕ} (hk : k + 1 < N) {x y : Fin N}
    (hlt : x < y) (hne : ¬ (x = ⟨k, by omega⟩ ∧ y = ⟨k + 1, hk⟩)) :
    Equiv.swap (⟨k, by omega⟩ : Fin N) ⟨k + 1, hk⟩ x <
      Equiv.swap (⟨k, by omega⟩ : Fin N) ⟨k + 1, hk⟩ y := by
  have hltv : (x : ℕ) < (y : ℕ) := hlt
  have hnev : ¬ ((x : ℕ) = k ∧ (y : ℕ) = k + 1) := fun ⟨hx, hy⟩ ↦ hne ⟨Fin.ext hx, Fin.ext hy⟩
  have hk1 : k + 1 ≠ k := by omega
  have hv : ∀ z : Fin N, ((Equiv.swap (⟨k, by omega⟩ : Fin N) ⟨k + 1, hk⟩ z : Fin N) : ℕ) =
      if (z : ℕ) = k then k + 1 else if (z : ℕ) = k + 1 then k else (z : ℕ) := fun z ↦ by
    by_cases h1 : (z : ℕ) = k
    · rw [show z = ⟨k, by omega⟩ from Fin.ext h1, Equiv.swap_apply_left]; simp
    · by_cases h2 : (z : ℕ) = k + 1
      · rw [show z = ⟨k + 1, hk⟩ from Fin.ext h2, Equiv.swap_apply_right]; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (congrArg Fin.val h))
          (fun h ↦ h2 (congrArg Fin.val h))]; simp [h1, h2]
  change ((Equiv.swap (⟨k, by omega⟩ : Fin N) ⟨k + 1, hk⟩ x : Fin N) : ℕ) < _
  rw [hv x, hv y]
  by_cases hx1 : (x : ℕ) = k
  · simp only [hx1, show (y : ℕ) ≠ k by omega, show (y : ℕ) ≠ k + 1 from fun h ↦ hnev ⟨hx1, h⟩,
      ↓reduceIte]; omega
  · by_cases hx2 : (x : ℕ) = k + 1
    · simp only [hx2, hk1, show (y : ℕ) ≠ k by omega, show (y : ℕ) ≠ k + 1 by omega, ↓reduceIte]
      omega
    · by_cases hy1 : (y : ℕ) = k
      · simp only [hx1, hx2, hy1, ↓reduceIte]; omega
      · by_cases hy2 : (y : ℕ) = k + 1
        · simp only [hx1, hx2, hy2, hk1, ↓reduceIte]; omega
        · simp only [hx1, hx2, hy1, hy2, ↓reduceIte]; omega

private theorem boundedInv_one_swap_adj {N : ℕ} (I : Fin N → Fin 2) {k : ℕ}
    (hk : k + 1 < N) (h1 : I ⟨k, by omega⟩ = 1) (h0 : I ⟨k + 1, hk⟩ = 0) :
    boundedInv 1 I = boundedInv 1 (I ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) + 1 := by
  let a : Fin N := ⟨k, by omega⟩; let b : Fin N := ⟨k + 1, hk⟩
  let σ : Equiv.Perm (Fin N) := Equiv.swap a b
  rw [boundedInv_one_eq_card_inversions, boundedInv_one_eq_card_inversions]
  have hab : (a, b) ∈ Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ I p.2 < I p.1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, b, h1, h0, Fin.lt_def]; omega
  rw [← Finset.card_erase_add_one hab]
  congr 1
  refine Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2)) ?_
    (fun _ _ _ _ h ↦ Prod.ext (σ.injective (congrArg Prod.fst h))
      (σ.injective (congrArg Prod.snd h))) ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨swap_adj_lt_of_ne hk hp.2.1 (fun h ↦ hp.1 (Prod.ext h.1 h.2)),
      by simpa [σ, a, b] using hp.2.2⟩
  · rintro ⟨x, y⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hq
    refine ⟨(σ x, σ y), ?_, Prod.ext (Equiv.swap_apply_self a b x) (Equiv.swap_apply_self a b y)⟩
    have hnotab : ¬ (x = a ∧ y = b) := by
      rintro ⟨rfl, rfl⟩
      have hI : I (σ b) < I (σ a) := hq.2
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left] at hI
      dsimp only [a, b] at hI; rw [h1, h0] at hI; exact absurd hI (by decide)
    have hneab : (σ x, σ y) ≠ (a, b) := fun h ↦ by
      have hx : x = b := by simpa [σ] using congrArg (σ ·) (congrArg Prod.fst h)
      have hy : y = a := by simpa [σ] using congrArg (σ ·) (congrArg Prod.snd h)
      have hlt_val : (x : ℕ) < (y : ℕ) :=
        hq.1; rw [hx, hy] at hlt_val; dsimp only [a, b] at hlt_val; omega
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hneab, swap_adj_lt_of_ne hk hq.1 hnotab, hq.2⟩

end BinaryInversions

/-! ### 2. Stable six-vertex symmetric functions `H_S` -/

section StableFunction

variable {K : Type*} [Field K]

/-- The stable six-vertex rational symmetric function $H_S(x_1, \dots, x_N; z)$, defined as the
inversion-weighted sum over left boundary vectors $I \in \{0, 1\}^N$ of total weight $|S|$. -/
noncomputable def sixVertexH {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    (S : BoundedString 1) : K :=
  ∑ I ∈ (Finset.univ : Finset (Fin N → Fin 2)).filter
      (fun I ↦ ∑ r : Fin N, (I r : ℕ) = S.weight),
    (q ^ boundedInv 1 I)⁻¹ * sixVertexFI q I x z S

/-- Definitional unfolding of `sixVertexH`. -/
theorem sixVertexH_def {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    (S : BoundedString 1) :
    sixVertexH q x z S =
      ∑ I ∈ (Finset.univ : Finset (Fin N → Fin 2)).filter
          (fun I ↦ ∑ r : Fin N, (I r : ℕ) = S.weight),
        (q ^ boundedInv 1 I)⁻¹ * sixVertexFI q I x z S := by
  rfl

/-- Express `sixVertexH` as an unfiltered sum over all `I : Fin N → Fin 2`. -/
theorem sixVertexH_eq_sum_univ {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    (S : BoundedString 1) :
    sixVertexH q x z S =
      ∑ I : Fin N → Fin 2, (q ^ boundedInv 1 I)⁻¹ * sixVertexFI q I x z S := by
  rw [sixVertexH_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hI : ∑ r : Fin N, (I r : ℕ) = S.weight
  · simp [hI]
  · simp [hI, sixVertexFI_eq_zero_of_weight_ne q I x z hI]

/-- Extreme specialization `|S| = N`: `sixVertexH` reduces to `sixVertexF`. -/
theorem sixVertexH_eq_sixVertexF {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    {S : BoundedString 1} (hS : S.weight = N) :
    sixVertexH q x z S = sixVertexF q x z S := by
  rw [sixVertexH_def, sixVertexF_def]
  have hfilt : (Finset.univ : Finset (Fin N → Fin 2)).filter
      (fun I ↦ ∑ r : Fin N, (I r : ℕ) = S.weight) = {fun _ ↦ 1} := by
    ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hS]
    refine ⟨fun hsum ↦ funext fun r ↦ by_contra fun hne ↦ ?_, by rintro rfl; simp⟩
    have hr0 : (I r : ℕ) = 0 := by
      have := (I r).isLt; have : (I r : ℕ) ≠ 1 := fun h ↦ hne (Fin.ext h); omega
    have hlt : ∑ j : Fin N, (I j : ℕ) < N := by
      calc ∑ j : Fin N, (I j : ℕ) < ∑ _j : Fin N, 1 :=
            Finset.sum_lt_sum (fun j _ ↦ Nat.le_of_lt_succ (I j).isLt)
              ⟨r, Finset.mem_univ r, by omega⟩
        _ = N := by simp
    omega
  rw [hfilt, Finset.sum_singleton, boundedInv_one_const_one, pow_zero, inv_one, one_mul]

/-- Extreme specialization `S = 0`: `sixVertexH q x z 0 = 1`. -/
@[simp]
theorem sixVertexH_zero {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K) :
    sixVertexH q x z 0 = 1 := by
  rw [sixVertexH_def]
  have hfilt : (Finset.univ : Finset (Fin N → Fin 2)).filter
      (fun I ↦ ∑ r : Fin N, (I r : ℕ) = (0 : BoundedString 1).weight) = {fun _ ↦ 0} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      BoundedString.weight_zero]
    exact ⟨fun hsum ↦ funext fun r ↦ Fin.ext (Finset.sum_eq_zero_iff.mp hsum r (Finset.mem_univ r)),
      by rintro rfl; simp⟩
  rw [hfilt, Finset.sum_singleton, boundedInv_one_const_zero, pow_zero, inv_one, one_mul,
    sixVertexFI_zero_left]

/-- Vanishing of `sixVertexH` when `N < S.weight`. -/
theorem sixVertexH_eq_zero_of_lt {N : ℕ} (q : K) (x : Fin N → K) (z : ℕ → K)
    {S : BoundedString 1} (hlt : N < S.weight) : sixVertexH q x z S = 0 := by
  rw [sixVertexH_def]
  refine Finset.sum_eq_zero fun I hI ↦ ?_
  have hsum : ∑ r : Fin N, (I r : ℕ) = S.weight := (Finset.mem_filter.mp hI).2
  have hle : ∑ r : Fin N, (I r : ℕ) ≤ N :=
    (Finset.sum_le_sum fun r _ ↦ Nat.le_of_lt_succ (I r).isLt).trans (by simp)
  omega

end StableFunction

/-! ### 3. General-boundary multi-row operators and infinite-parameter left blocks -/

section InftyLeftBlock

variable {d : ℕ} {K : Type*}

/-- Finite-volume multi-row transfer operator with arbitrary left boundary vector
`a : Fin N → Fin d` and right boundary vector `b : Fin N → Fin d`. -/
def multiRowFinOpVec [Semiring K] (w : VertexWeights d K) (L : ℕ) :
    ∀ {N : ℕ}, (Fin N → Fin d) → (Fin N → Fin d) → (Fin N → K) → (Fin L → K) →
      Matrix (Fin L → Fin d) (Fin L → Fin d) K
  | 0, _, _, _, _ => 1
  | _ + 1, a, b, x, z =>
    w.rowOp L (a 0) (b 0) (x 0) z *
      multiRowFinOpVec w L (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z

/-- Definitional unfolding of `multiRowFinOpVec`. -/
theorem multiRowFinOpVec_def [Semiring K] (w : VertexWeights d K) (L : ℕ) :
    @multiRowFinOpVec d K _ w L =
      @fun N a b x z ↦
        match N with
        | 0 => 1
        | _ + 1 =>
          w.rowOp L (a 0) (b 0) (x 0) z *
            multiRowFinOpVec w L (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z := by
  funext N; cases N <;> rfl

/-- Zero-row evaluation of `multiRowFinOpVec`. -/
@[simp]
theorem multiRowFinOpVec_zero [Semiring K] (w : VertexWeights d K) (L : ℕ)
    (a b : Fin 0 → Fin d) (x : Fin 0 → K) (z : Fin L → K) :
    multiRowFinOpVec w L a b x z = 1 := by
  rfl

/-- Head factorization of `multiRowFinOpVec` splitting off row `0`. -/
@[simp]
theorem multiRowFinOpVec_succ [Semiring K] (w : VertexWeights d K) (L : ℕ) {N : ℕ}
    (a b : Fin (N + 1) → Fin d) (x : Fin (N + 1) → K) (z : Fin L → K) :
    multiRowFinOpVec w L a b x z =
      w.rowOp L (a 0) (b 0) (x 0) z *
        multiRowFinOpVec w L (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z := by
  rfl

/-- `multiRowFinOpVec` with a constant right boundary vector reduces to `multiRowFinOp`. -/
theorem multiRowFinOpVec_const_right [Semiring K] (w : VertexWeights d K) (L : ℕ) (b₀ : Fin d)
    {N : ℕ} (a : Fin N → Fin d) (x : Fin N → K) (z : Fin L → K) :
    multiRowFinOpVec w L a (fun _ ↦ b₀) x z = w.multiRowFinOp L b₀ a x z := by
  induction N with
  | zero => rw [multiRowFinOpVec_zero, VertexWeights.multiRowFinOp_zero]
  | succ N ih =>
    rw [multiRowFinOpVec_succ, VertexWeights.multiRowFinOp_succ]
    exact congrArg (w.rowOp L (a 0) b₀ (x 0) z * ·) (ih (a ∘ Fin.succ) (x ∘ Fin.succ))

/-- Express `multiRowFinOpVec` as the ordered list product of single-row operators. -/
theorem multiRowFinOpVec_eq_list_prod [Semiring K] (w : VertexWeights d K) (L : ℕ) {N : ℕ}
    (a b : Fin N → Fin d) (x : Fin N → K) (z : Fin L → K) :
    multiRowFinOpVec w L a b x z =
      (List.ofFn fun r : Fin N ↦ w.rowOp L (a r) (b r) (x r) z).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [multiRowFinOpVec_succ, List.ofFn_succ, List.prod_cons, ih]
    rfl

/-- Row-concatenation factorization for `multiRowFinOpVec`. -/
theorem multiRowFinOpVec_append_rows [Semiring K] (w : VertexWeights d K) (L : ℕ) {N M : ℕ}
    (a₁ b₁ : Fin N → Fin d) (a₂ b₂ : Fin M → Fin d) (x₁ : Fin N → K) (x₂ : Fin M → K)
    (z : Fin L → K) :
    multiRowFinOpVec w L (Fin.append a₁ a₂) (Fin.append b₁ b₂) (Fin.append x₁ x₂) z =
      multiRowFinOpVec w L a₁ b₁ x₁ z * multiRowFinOpVec w L a₂ b₂ x₂ z := by
  rw [multiRowFinOpVec_eq_list_prod, multiRowFinOpVec_eq_list_prod,
    multiRowFinOpVec_eq_list_prod, ← List.prod_append, ← List.ofFn_fin_append]
  refine congrArg List.prod (congrArg List.ofFn ?_)
  funext r
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r <;> simp

/-- Pointwise rescaling of vertex weights by a constant `c` scales `multiRowFinOpVec` by
`c ^ (N * L)`. -/
theorem multiRowFinOpVec_scale_const [CommSemiring K] (c : K) (w : VertexWeights d K) (L : ℕ)
    {N : ℕ} (a b : Fin N → Fin d) (x : Fin N → K) (z : Fin L → K) :
    multiRowFinOpVec (w.scale fun _ _ ↦ c) L a b x z =
      (c ^ (N * L)) • multiRowFinOpVec w L a b x z := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [multiRowFinOpVec_succ, multiRowFinOpVec_succ, VertexWeights.rowOp_scale,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ih (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
    rw [show L + N * L = (N + 1) * L by ring]

private theorem rowMat_eq_list_prod [Semiring K] (w : VertexWeights d K) {L : ℕ} (x : K)
    (z : Fin L → K) (j i : Fin L → Fin d) :
    w.rowMat L x z j i = (List.ofFn fun k : Fin L ↦ w.vertexMat x (z k) (j k) (i k)).prod := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [VertexWeights.rowMat_succ, List.ofFn_succ, List.prod_cons, ih]
    rfl

private theorem rowMat_add [Semiring K] (w : VertexWeights d K) {M L : ℕ} (x : K)
    (z : Fin (M + L) → K) (j i : Fin (M + L) → Fin d) :
    w.rowMat (M + L) x z j i =
      w.rowMat M x (z ∘ Fin.castAdd L) (j ∘ Fin.castAdd L) (i ∘ Fin.castAdd L) *
        w.rowMat L x (z ∘ Fin.natAdd M) (j ∘ Fin.natAdd M) (i ∘ Fin.natAdd M) := by
  rw [rowMat_eq_list_prod, rowMat_eq_list_prod, rowMat_eq_list_prod, ← List.prod_append,
    ← List.ofFn_fin_append]
  refine congrArg List.prod (congrArg List.ofFn ?_)
  funext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k <;> simp

/-- Column-block splitting for finite-volume row weights. -/
theorem rowWeight_add [Semiring K] (w : VertexWeights d K) {M L : ℕ} (a b : Fin d) (x : K)
    (z : Fin (M + L) → K) (j i : Fin (M + L) → Fin d) :
    w.rowWeight (M + L) a b x z j i =
      ∑ c : Fin d,
        w.rowWeight M a c x (z ∘ Fin.castAdd L) (j ∘ Fin.castAdd L) (i ∘ Fin.castAdd L) *
          w.rowWeight L c b x (z ∘ Fin.natAdd M) (j ∘ Fin.natAdd M) (i ∘ Fin.natAdd M) := by
  rw [VertexWeights.rowWeight_def, rowMat_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ by
    rw [VertexWeights.rowWeight_def, VertexWeights.rowWeight_def]

private def finAddFunEquiv {α : Type*} (M L : ℕ) :
    (Fin (M + L) → α) ≃ (Fin M → α) × (Fin L → α) where
  toFun u := (u ∘ Fin.castAdd L, u ∘ Fin.natAdd M)
  invFun p := Fin.append p.1 p.2
  left_inv u := funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  right_inv p := by ext k <;> simp

/-- Column-block factorization of `multiRowFinOpVec (M + L)` into the leftmost `M` columns and
rightmost `L` columns. -/
theorem multiRowFinOpVec_col_add [CommSemiring K] (w : VertexWeights d K) {N M L : ℕ}
    (a b : Fin N → Fin d) (x : Fin N → K) (z : Fin (M + L) → K)
    (bot top : Fin (M + L) → Fin d) :
    multiRowFinOpVec w (M + L) a b x z bot top =
      ∑ c : Fin N → Fin d,
        multiRowFinOpVec w M a c x (z ∘ Fin.castAdd L)
            (bot ∘ Fin.castAdd L) (top ∘ Fin.castAdd L) *
          multiRowFinOpVec w L c b x (z ∘ Fin.natAdd M)
            (bot ∘ Fin.natAdd M) (top ∘ Fin.natAdd M) := by
  let z₁ := z ∘ Fin.castAdd L; let z₂ := z ∘ Fin.natAdd M
  let t₁ := top ∘ Fin.castAdd L; let t₂ := top ∘ Fin.natAdd M
  induction N generalizing bot with
  | zero =>
    rw [multiRowFinOpVec_zero, Matrix.one_apply, Fintype.sum_unique,
      multiRowFinOpVec_zero, multiRowFinOpVec_zero, Matrix.one_apply, Matrix.one_apply]
    have hiff : bot = top ↔ bot ∘ Fin.castAdd L = t₁ ∧ bot ∘ Fin.natAdd M = t₂ :=
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦
        funext fun k ↦ Fin.addCases (fun i ↦ congr_fun h1 i) (fun j ↦ congr_fun h2 j) k⟩
    by_cases hbt : bot = top
    · simp [hbt]
    · simp only [hbt, ↓reduceIte, mul_ite, mul_one, mul_zero]
      split_ifs with h1 h2
      · exact absurd (hiff.mpr ⟨h2, h1⟩) hbt
      · rfl
      · rfl
  | succ N ih =>
    let b₁ := bot ∘ Fin.castAdd L; let b₂ := bot ∘ Fin.natAdd M
    let a' := a ∘ Fin.succ; let b' := b ∘ Fin.succ; let x' := x ∘ Fin.succ
    rw [multiRowFinOpVec_succ, Matrix.mul_apply,
      (Fintype.sum_equiv (finAddFunEquiv M L).symm
        (fun p ↦ w.rowOp (M + L) (a 0) (b 0) (x 0) z bot (Fin.append p.1 p.2) *
          multiRowFinOpVec w (M + L) a' b' x' z (Fin.append p.1 p.2) top) _ fun _ ↦ rfl).symm,
      Fintype.sum_prod_type]
    have hterm : ∀ (u₁ : Fin M → Fin d) (u₂ : Fin L → Fin d),
        w.rowOp (M + L) (a 0) (b 0) (x 0) z bot (Fin.append u₁ u₂) *
            multiRowFinOpVec w (M + L) a' b' x' z (Fin.append u₁ u₂) top =
          ∑ c₀ : Fin d, ∑ c' : Fin N → Fin d,
            (w.rowWeight M (a 0) c₀ (x 0) z₁ b₁ u₁ * multiRowFinOpVec w M a' c' x' z₁ u₁ t₁) *
            (w.rowWeight L c₀ (b 0) (x 0) z₂ b₂ u₂ * multiRowFinOpVec w L c' b' x' z₂ u₂ t₂) := by
      intro u₁ u₂
      have h1 : Fin.append u₁ u₂ ∘ Fin.castAdd L = u₁ := funext fun _ ↦ by simp
      have h2 : Fin.append u₁ u₂ ∘ Fin.natAdd M = u₂ := funext fun _ ↦ by simp
      rw [VertexWeights.rowOp_apply, rowWeight_add, h1, h2, ih a' b' x' (Fin.append u₁ u₂), h1, h2,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl
    simp_rw [hterm]
    trans ∑ c₀ : Fin d, ∑ c' : Fin N → Fin d,
        multiRowFinOpVec w M a (Fin.cons c₀ c') x z₁ b₁ t₁ *
          multiRowFinOpVec w L (Fin.cons c₀ c') b x z₂ b₂ t₂
    · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L → Fin d)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, multiRowFinOpVec_succ, Matrix.mul_apply]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Fin.cons_zero, Fin.cons_comp_succ, VertexWeights.rowOp_apply]; rfl
    · rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (N + 1) ↦ Fin d) _ _ fun _ ↦ rfl

section InftyDWPFAndBlocks

variable {F : Type*} [Field F]

/-- The degenerate ($u \to \infty$) domain-wall partition function $Z_N(q)$ of the stochastic
six-vertex model on an $N \times N$ lattice. -/
def sixVertexInftyDWPF (q : F) (N : ℕ) : F :=
  (sixVertexInftyWeights q).multiRowFinOp N 0 (fun _ : Fin N ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional unfolding of `sixVertexInftyDWPF`. -/
theorem sixVertexInftyDWPF_def (q : F) (N : ℕ) :
    sixVertexInftyDWPF q N =
      (sixVertexInftyWeights q).multiRowFinOp N 0 (fun _ : Fin N ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 1) := by
  rfl

/-- The degenerate ($u \to \infty$) left-block partition function on an $N \times M$ lattice with
left boundary `1`, right boundary `I : Fin N → Fin 2`, bottom `0`, and top `1`. -/
def sixVertexInftyLeftBlock (q : F) (N M : ℕ) (I : Fin N → Fin 2) : F :=
  multiRowFinOpVec (sixVertexInftyWeights q) M (fun _ : Fin N ↦ 1) I (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional unfolding of `sixVertexInftyLeftBlock`. -/
theorem sixVertexInftyLeftBlock_def (q : F) (N M : ℕ) (I : Fin N → Fin 2) :
    sixVertexInftyLeftBlock q N M I =
      multiRowFinOpVec (sixVertexInftyWeights q) M (fun _ : Fin N ↦ 1) I (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 1) := by
  rfl

/-- Independence of `multiRowFinOpVec (sixVertexInftyWeights q)` from spectral parameters. -/
theorem multiRowFinOpVec_sixVertexInfty_indep (q : F) (M : ℕ) {N : ℕ}
    (a b : Fin N → Fin 2) (x₁ x₂ : Fin N → F) (z₁ z₂ : Fin M → F) :
    multiRowFinOpVec (sixVertexInftyWeights q) M a b x₁ z₁ =
      multiRowFinOpVec (sixVertexInftyWeights q) M a b x₂ z₂ := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [multiRowFinOpVec_succ, multiRowFinOpVec_succ,
      show (sixVertexInftyWeights q).rowOp M (a 0) (b 0) (x₁ 0) z₁ =
          (sixVertexInftyWeights q).rowOp M (a 0) (b 0) (x₂ 0) z₂ from by
        simpa only [sixVertexInftyRowOp_def] using
          sixVertexInftyRowOp_indep q M (a 0) (b 0) (x₁ 0) (x₂ 0) z₁ z₂,
      ih (a ∘ Fin.succ) (b ∘ Fin.succ) (x₁ ∘ Fin.succ) (x₂ ∘ Fin.succ)]

private theorem multiRowFinOpVec_sixVertexInfty_swap_adj {q : F} (hq : q ≠ 0) (M : ℕ) {N : ℕ}
    (I : Fin N → Fin 2) {k : ℕ} (hk : k + 1 < N)
    (h1 : I ⟨k, by omega⟩ = 1) (h0 : I ⟨k + 1, hk⟩ = 0) :
    q • multiRowFinOpVec (sixVertexInftyWeights q) M (fun _ : Fin N ↦ 1) I
          (fun _ ↦ 0) (fun _ ↦ 0) =
      multiRowFinOpVec (sixVertexInftyWeights q) M (fun _ : Fin N ↦ 1)
          (I ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) (fun _ ↦ 0) (fun _ ↦ 0) := by
  induction N generalizing k with
  | zero => omega
  | succ N ih =>
    cases k with
    | zero =>
      cases N with
      | zero => omega
      | succ N' =>
        let σ : Equiv.Perm (Fin (N' + 2)) := Equiv.swap 0 1
        have hσeq : Equiv.swap (⟨0, by omega⟩ : Fin (N' + 2)) ⟨0 + 1, hk⟩ = σ := rfl
        have hσ0 : I (σ 0) = 0 := by
          dsimp only [σ]; rw [Equiv.swap_apply_left]; exact h0
        have hσ1 : I (σ (Fin.succ 0)) = 1 := by
          dsimp only [σ]; rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right]; exact h1
        have hσtail : I ∘ σ ∘ Fin.succ ∘ Fin.succ = I ∘ Fin.succ ∘ Fin.succ := funext fun r ↦ by
          change I (Equiv.swap (0 : Fin (N' + 2)) 1 r.succ.succ) = I r.succ.succ
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])]
        rw [hσeq, multiRowFinOpVec_succ, multiRowFinOpVec_succ, multiRowFinOpVec_succ,
          multiRowFinOpVec_succ]
        simp only [Function.comp_apply, Function.comp_assoc, show I 0 = 1 from h1,
          show I (Fin.succ 0) = 0 from h0, hσ0, hσ1, ← Matrix.mul_assoc]
        rw [hσtail, ← Matrix.smul_mul]; congr 1
        simpa only [sixVertexInftyRowOp_def] using
          sixVertexInftyRowOp_qexchange hq M 0 0 (fun _ ↦ 0)
    | succ k' =>
      have hk' : k' + 1 < N := by omega
      let a : Fin (N + 1) := ⟨k' + 1, by omega⟩; let b : Fin (N + 1) := ⟨k' + 2, hk⟩
      have h0eq : (I ∘ Equiv.swap a b) 0 = I 0 := by
        change I (Equiv.swap a b 0) = I 0
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [a, Fin.ext_iff]) (by simp [b, Fin.ext_iff])]
      have hsucc : (I ∘ Equiv.swap a b) ∘ Fin.succ =
          (I ∘ Fin.succ) ∘ Equiv.swap ⟨k', by omega⟩ ⟨k' + 1, hk'⟩ := funext fun r ↦ by
        change I (Equiv.swap a b r.succ) =
          I ((Equiv.swap (⟨k', by omega⟩ : Fin N) ⟨k' + 1, hk'⟩ r).succ)
        congr 1; apply Fin.ext
        simp only [Equiv.swap_apply_def, a, b, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> simp only [Fin.val_succ] <;> omega
      rw [multiRowFinOpVec_succ, multiRowFinOpVec_succ, ← Matrix.mul_smul, h0eq, hsucc]
      exact congrArg ((sixVertexInftyWeights q).rowOp M 1 (I 0) 0 (fun _ ↦ 0) * ·)
        (ih (I ∘ Fin.succ) hk' h1 h0)

private def sortedBinWord (N K : ℕ) : Fin N → Fin 2 :=
  fun r ↦ if r.1 < N - K then 0 else 1

private theorem sum_sortedBinWord {N K : ℕ} (hKN : K ≤ N) :
    ∑ r : Fin N, (sortedBinWord N K r : ℕ) = K := by
  have h1 : ∑ r : Fin N, (sortedBinWord N K r : ℕ) =
      (Finset.univ.filter fun r : Fin N ↦ ¬ r.1 < N - K).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [sortedBinWord]; split_ifs <;> simp
  rw [h1]
  have hbij :
      (Finset.univ.filter fun r : Fin N ↦ ¬ r.1 < N - K).card = (Finset.Ico (N - K) N).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      exact Finset.mem_Ico.mpr ⟨hr, r.2⟩
    · intro m hm; rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact hm.1, rfl⟩
  rw [hbij, Nat.card_Ico]; omega

private theorem mono_binWord_eq_of_sum_eq {N : ℕ} {f g : Fin N → Fin 2}
    (hf : ∀ i j : Fin N, i < j → (f i : ℕ) ≤ (f j : ℕ))
    (hg : ∀ i j : Fin N, i < j → (g i : ℕ) ≤ (g j : ℕ))
    (hsum : ∑ r : Fin N, (f r : ℕ) = ∑ r : Fin N, (g r : ℕ)) : f = g := by
  have haux : ∀ (u v : Fin N → Fin 2),
      (∀ i j, i < j → (u i : ℕ) ≤ (u j : ℕ)) → (∀ i j, i < j → (v i : ℕ) ≤ (v j : ℕ)) →
      ∑ r, (u r : ℕ) = ∑ r, (v r : ℕ) → ∀ r, ¬ (u r : ℕ) < (v r : ℕ) := by
    intro u v hu hv hs r hlt_r
    have hu0 : (u r : ℕ) = 0 := by have := (v r).isLt; omega
    have hv1 : (v r : ℕ) = 1 := by have := (v r).isLt; omega
    have hle : ∀ s : Fin N, (u s : ℕ) ≤ (v s : ℕ) := fun s ↦ by
      rcases lt_trichotomy s r with hlt | rfl | hgt
      · have := hu s r hlt; omega
      · exact le_of_lt hlt_r
      · have := hv r s hgt; have := (u s).isLt; omega
    have hlt := Finset.sum_lt_sum (fun s _ ↦ hle s) ⟨r, Finset.mem_univ r, hlt_r⟩; omega
  funext r; apply Fin.ext
  exact le_antisymm (not_lt.mp (haux g f hg hf hsum.symm r)) (not_lt.mp (haux f g hf hg hsum r))

private theorem eq_sortedBinWord_of_boundedInv_zero {N K : ℕ} (hKN : K ≤ N)
    (I : Fin N → Fin 2) (hW : ∑ r : Fin N, (I r : ℕ) = K) (hinv : boundedInv 1 I = 0) :
    I = sortedBinWord N K := by
  refine mono_binWord_eq_of_sum_eq (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    (by rw [hW, sum_sortedBinWord hKN])
  · have hinv' : ∑ a : Fin N, ∑ b : Fin N,
        (if a < b then (I a : ℕ) * (1 - (I b : ℕ)) else 0) = 0 := by
      simpa only [boundedInv_def] using hinv
    have h0 := Finset.sum_eq_zero_iff.mp
      (Finset.sum_eq_zero_iff.mp hinv' i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simp only [hij, ↓reduceIte, mul_eq_zero] at h0
    have := (I i).isLt; have := (I j).isLt; omega
  · dsimp only [sortedBinWord]; have hij' : i.1 < j.1 := hij
    split_ifs <;> [exact le_refl _; exact Nat.zero_le _; omega; exact le_refl _]

private theorem exists_adj_inv_of_boundedInv_pos {N : ℕ} (I : Fin N → Fin 2)
    (hpos : 0 < boundedInv 1 I) :
    ∃ (k : ℕ) (hk : k + 1 < N), I ⟨k, by omega⟩ = 1 ∧ I ⟨k + 1, hk⟩ = 0 := by
  by_contra hno; push Not at hno
  have hmono : ∀ (a m : ℕ) (hb : a + m < N),
      (I ⟨a, by omega⟩ : ℕ) ≤ (I ⟨a + m, hb⟩ : ℕ) := by
    intro a m; induction m with
    | zero => intro _; exact le_refl _
    | succ m ih =>
      intro hb
      have hstep : (I ⟨a + m, by omega⟩ : ℕ) ≤ (I ⟨a + m + 1, hb⟩ : ℕ) := by
        have h := hno (a + m) hb
        have := (I ⟨a + m, by omega⟩).isLt; have := (I ⟨a + m + 1, hb⟩).isLt
        by_cases hI : I ⟨a + m, by omega⟩ = 1
        · have : (I ⟨a + m + 1, hb⟩ : ℕ) ≠ 0 := fun h0 ↦ h hI (Fin.ext h0); omega
        · have : (I ⟨a + m, by omega⟩ : ℕ) ≠ 1 := fun h1' ↦ hI (Fin.ext h1'); omega
      exact le_trans (ih (by omega)) hstep
  have hzero : boundedInv 1 I = 0 := by
    rw [boundedInv_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hlt
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_of_lt hlt)
      have hle := hmono i.1 m (hm ▸ j.2)
      rw [show (⟨i.1 + m, hm ▸ j.2⟩ : Fin N) = j from Fin.ext hm.symm] at hle
      have hle' : (I i : ℕ) ≤ (I j : ℕ) := by
        simpa only [show (⟨i.1, by omega⟩ : Fin N) = i from Fin.ext rfl] using hle
      have := (I i).isLt; have := (I j).isLt
      rcases (show (I i : ℕ) = 0 ∨ (I j : ℕ) = 1 by omega) with h | h <;> simp [h]
    · rfl
  omega

private theorem multiRowFinOpVec_sixVertexInfty_eq_sorted {q : F} (hq : q ≠ 0) (M : ℕ)
    {N K : ℕ} (hKN : K ≤ N) (I : Fin N → Fin 2) (hW : ∑ r : Fin N, (I r : ℕ) = K) :
    (q ^ boundedInv 1 I) •
        multiRowFinOpVec (sixVertexInftyWeights q) M (fun _ : Fin N ↦ 1) I
          (fun _ ↦ 0) (fun _ ↦ 0) =
      multiRowFinOpVec (sixVertexInftyWeights q) M (fun _ : Fin N ↦ 1) (sortedBinWord N K)
        (fun _ ↦ 0) (fun _ ↦ 0) := by
  generalize hn : boundedInv 1 I = n
  induction n generalizing I with
  | zero => rw [eq_sortedBinWord_of_boundedInv_zero hKN I hW hn, pow_zero, one_smul]
  | succ n ih =>
    obtain ⟨k, hk, h1, h0⟩ := exists_adj_inv_of_boundedInv_pos I (by omega)
    let σ : Equiv.Perm (Fin N) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩
    have hinv_swap : boundedInv 1 (I ∘ σ) = n := by
      have hstep := boundedInv_one_swap_adj I hk h1 h0
      change boundedInv 1 I = boundedInv 1 (I ∘ σ) + 1 at hstep; omega
    rw [pow_succ, mul_smul, multiRowFinOpVec_sixVertexInfty_swap_adj hq M I hk h1 h0]
    exact ih (I ∘ σ) (by rw [← hW]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl) hinv_swap

/-- Permutation invariance of the inversion-weighted degenerate left-block transfer matrix. -/
theorem sixVertexInfty_chi_perm {q : F} (hq : q ≠ 0) (M : ℕ) {N : ℕ}
    (I : Fin N → Fin 2) (π : Equiv.Perm (Fin N)) :
    (q ^ boundedInv 1 (I ∘ π)) •
        multiRowFinOpVec (sixVertexInftyWeights q) M (fun _ : Fin N ↦ 1) (I ∘ π)
          (fun _ ↦ 0) (fun _ ↦ 0) =
      (q ^ boundedInv 1 I) •
        multiRowFinOpVec (sixVertexInftyWeights q) M (fun _ : Fin N ↦ 1) I
          (fun _ ↦ 0) (fun _ ↦ 0) := by
  let K := ∑ r : Fin N, (I r : ℕ)
  have hKN : K ≤ N := by
    calc K ≤ ∑ _r : Fin N, 1 := Finset.sum_le_sum fun r _ ↦ Nat.le_of_lt_succ (I r).isLt
      _ = N := by simp
  rw [multiRowFinOpVec_sixVertexInfty_eq_sorted hq M hKN (I ∘ π)
      (Fintype.sum_equiv π _ _ fun _ ↦ rfl),
    multiRowFinOpVec_sixVertexInfty_eq_sorted hq M hKN I rfl]

private theorem sixVertexInfty_rowWeight_11_top_one (q : F) (M : ℕ) (u : Fin M → Fin 2) :
    (sixVertexInftyWeights q).rowWeight M 1 1 0 (fun _ ↦ 0) u (fun _ ↦ 1) =
      if u = fun _ ↦ 1 then 1 else 0 := by
  by_cases hu : u = fun _ ↦ 1
  · subst hu; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    induction M with
    | zero => simp
    | succ M ih =>
      rw [VertexWeights.rowWeight_succ, Fin.sum_univ_two]
      have h0 : (sixVertexInftyWeights q).weight 0 0 1 1 1 0 = 0 :=
        (sixVertexInftyWeights_isConserving q).eq_zero_of_ne (by decide)
      simp only [h0, zero_mul, zero_add, sixVertexInftyWeights_1111, one_mul]; exact ih
  · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
    refine VertexWeights.rowWeight_eq_zero_of_ne (sixVertexInftyWeights_isConserving q)
      M 1 1 0 (fun _ ↦ 0) u (fun _ ↦ 1) ?_
    obtain ⟨k, hk⟩ : ∃ k : Fin M, u k ≠ 1 := by by_contra h; push Not at h; exact hu (funext h)
    have hlt : ∑ r : Fin M, (u r : ℕ) < M := by
      have : (u k : ℕ) < 1 := by
        have := (u k).isLt; have : (u k : ℕ) ≠ 1 := fun h ↦ hk (Fin.ext h); omega
      calc ∑ r : Fin M, (u r : ℕ) < ∑ _r : Fin M, 1 :=
            Finset.sum_lt_sum (fun r _ ↦ Nat.le_of_lt_succ (u r).isLt) ⟨k, Finset.mem_univ k, this⟩
        _ = M := by simp
    simp only [Fin.val_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]; omega

private theorem multiRowFinOp_sixVertexInfty_11_top_one (q : F) (M K : ℕ) (u : Fin M → Fin 2) :
    (sixVertexInftyWeights q).multiRowFinOp M 1 (fun _ : Fin K ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        u (fun _ ↦ 1) =
      if u = fun _ ↦ 1 then 1 else 0 := by
  induction K generalizing u with
  | zero => rw [VertexWeights.multiRowFinOp_zero, Matrix.one_apply]
  | succ K ih =>
    rw [VertexWeights.multiRowFinOp_succ, Matrix.mul_apply]
    change (∑ v : Fin M → Fin 2, (sixVertexInftyWeights q).rowOp M 1 1 0 (fun _ ↦ 0) u v *
      (sixVertexInftyWeights q).multiRowFinOp M 1 (fun _ : Fin K ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        v (fun _ ↦ 1)) = _
    simp_rw [ih]
    rw [Finset.sum_eq_single (fun _ ↦ (1 : Fin 2))]
    · simpa using sixVertexInfty_rowWeight_11_top_one q M u
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Factorization of `sixVertexInftyLeftBlock`: when `K ≤ N` and `∑ r, (I r : ℕ) = K`,
`sixVertexInftyLeftBlock q N (N - K) I = (q ^ boundedInv 1 I)⁻¹ * sixVertexInftyDWPF q (N - K)`.
-/
theorem sixVertexInftyLeftBlock_eq {q : F} (hq : q ≠ 0) {N K : ℕ} (hKN : K ≤ N)
    (I : Fin N → Fin 2) (hW : ∑ r : Fin N, (I r : ℕ) = K) :
    sixVertexInftyLeftBlock q N (N - K) I =
      (q ^ boundedInv 1 I)⁻¹ * sixVertexInftyDWPF q (N - K) := by
  have hsorted := congrArg (fun M ↦ M (fun _ ↦ 0) (fun _ ↦ 1))
    (multiRowFinOpVec_sixVertexInfty_eq_sorted hq (N - K) hKN I hW)
  simp only [Matrix.smul_apply, smul_eq_mul] at hsorted
  have hsplit :
      multiRowFinOpVec (sixVertexInftyWeights q) (N - K) (fun _ : Fin N ↦ 1)
          (sortedBinWord N K) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) =
        sixVertexInftyDWPF q (N - K) := by
    have happ : ∀ (M : ℕ) (hEq : N = M + K),
        multiRowFinOpVec (sixVertexInftyWeights q) M (fun _ : Fin N ↦ 1)
            (sortedBinWord N K) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) =
          sixVertexInftyDWPF q M := by
      intro M hEq; subst hEq
      rw [show sortedBinWord (M + K) K =
            Fin.append (fun _ : Fin M ↦ (0 : Fin 2)) (fun _ : Fin K ↦ (1 : Fin 2)) from
          funext fun r ↦ Fin.addCases (fun i ↦ by simp [sortedBinWord, i.2])
            (fun _ ↦ by simp [sortedBinWord]) r,
        show (fun _ : Fin (M + K) ↦ (1 : Fin 2)) =
            Fin.append (fun _ : Fin M ↦ (1 : Fin 2)) (fun _ : Fin K ↦ (1 : Fin 2)) from
          funext fun r ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r,
        show (fun _ : Fin (M + K) ↦ (0 : F)) =
            Fin.append (fun _ : Fin M ↦ (0 : F)) (fun _ : Fin K ↦ (0 : F)) from
          funext fun r ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r,
        multiRowFinOpVec_append_rows, multiRowFinOpVec_const_right, multiRowFinOpVec_const_right,
        Matrix.mul_apply]
      simp_rw [multiRowFinOp_sixVertexInfty_11_top_one]
      rw [Finset.sum_eq_single (fun _ ↦ (1 : Fin 2))]
      · simp [sixVertexInftyDWPF_def]
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact happ (N - K) (Nat.sub_add_cancel hKN).symm
  rw [hsplit] at hsorted; rw [sixVertexInftyLeftBlock_def, ← hsorted,
    inv_mul_cancel_left₀ (pow_ne_zero _ hq)]

/-- Evaluation of the mixed undotted-and-dotted degenerate left block of width `N` with `N`
undotted rows below `M` dotted rows (rescaled by `q`), left boundary `1`, right boundaries `I`
and `1 - J ∘ Fin.rev`, bottom `0`, and top `1`, whenever `|I| = |J|`. -/
theorem sixVertexInfty_leftBlock_dot_eval {q : F} (hq : q ≠ 0) {N M : ℕ}
    (I : Fin N → Fin 2) (J : Fin M → Fin 2)
    (hW : ∑ r : Fin N, (I r : ℕ) = ∑ s : Fin M, (J s : ℕ)) :
    (multiRowFinOpVec (sixVertexInftyWeights q) N (fun _ : Fin N ↦ 1) I (fun _ ↦ 0) (fun _ ↦ 0) *
      multiRowFinOpVec ((sixVertexInftyWeights q).scale fun _ _ ↦ q) N
        (fun _ : Fin M ↦ 1) (fun s : Fin M ↦ 1 - J s.rev) (fun _ ↦ 0) (fun _ ↦ 0))
      (fun _ ↦ 0) (fun _ ↦ 1) =
    q ^ (M * N) *
      (q ^ (boundedInv 1 I + boundedInv 1 J +
        (∑ r : Fin N, (I r : ℕ)) * (∑ s : Fin M, (J s : ℕ))))⁻¹ *
      sixVertexInftyDWPF q N := by
  rw [multiRowFinOpVec_scale_const, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    ← multiRowFinOpVec_append_rows,
    show Fin.append (fun _ : Fin N ↦ (1 : Fin 2)) (fun _ : Fin M ↦ (1 : Fin 2)) = fun _ ↦ 1 from
      funext fun r ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r,
    show Fin.append (fun _ : Fin N ↦ (0 : F)) (fun _ : Fin M ↦ (0 : F)) = fun _ ↦ 0 from
      funext fun r ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r]
  let IJ : Fin (N + M) → Fin 2 := Fin.append I (fun s : Fin M ↦ 1 - J s.rev)
  have hWIJ : ∑ r : Fin (N + M), (IJ r : ℕ) = M := by
    rw [Fin.sum_univ_add]
    have hL : ∑ r : Fin N, (IJ (Fin.castAdd M r) : ℕ) = ∑ r : Fin N, (I r : ℕ) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [IJ]
    have hR : ∑ s : Fin M, (IJ (Fin.natAdd N s) : ℕ) + ∑ s : Fin M, (J s : ℕ) = M := by
      rw [← Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl, ← Finset.sum_add_distrib]
      have hpt : ∀ s : Fin M, (IJ (Fin.natAdd N s.rev) : ℕ) + (J s : ℕ) = 1 := fun s ↦ by
        simp only [IJ, Fin.append_right, Fin.rev_rev, fin2_sub_one_val]; have := (J s).isLt; omega
      simp [hpt]
    rw [hL, hW]; omega
  have hlb := sixVertexInftyLeftBlock_eq (q := q) hq (N := N + M) (K := M)
    (Nat.le_add_left M N) IJ hWIJ
  rw [sixVertexInftyLeftBlock_def, Nat.add_sub_cancel] at hlb
  rw [hlb, boundedInv_one_append_rev_compl, mul_assoc]

end InftyDWPFAndBlocks

end InftyLeftBlock

/-! ### 4. Exact evaluation of the degenerate domain-wall partition function `Z_N(q)` -/

section InftyDWPFEval

variable {K : Type*} [Field K]

private theorem sixVertexInfty_rowOp_00 (q : K) (L : ℕ) (x : K) (z : Fin L → K) :
    (sixVertexInftyWeights q).rowOp L 0 0 x z = 1 := by
  ext j i; rw [VertexWeights.rowOp_apply, Matrix.one_apply]
  induction L with
  | zero => simp [show j = i from funext fun r ↦ Fin.elim0 r]
  | succ L ih =>
    rw [VertexWeights.rowWeight_succ, Fin.sum_univ_two]
    have h1 : (sixVertexInftyWeights q).weight x (z 0) (j 0) 0 (i 0) 1 = 0 := by
      generalize j 0 = a; generalize i 0 = b
      fin_cases a <;> fin_cases b <;> simp [sixVertexInftyWeights_def]
    have h0 : (sixVertexInftyWeights q).weight x (z 0) (j 0) 0 (i 0) 0 =
        if j 0 = i 0 then 1 else 0 := by
      generalize j 0 = a; generalize i 0 = b
      fin_cases a <;> fin_cases b <;> simp [sixVertexInftyWeights_def]
    rw [h1, zero_mul, add_zero, ih (z ∘ Fin.succ) (j ∘ Fin.succ) (i ∘ Fin.succ), h0]
    have hiff : j = i ↔ j 0 = i 0 ∧ j ∘ Fin.succ = i ∘ Fin.succ :=
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0', hs⟩ ↦ funext (Fin.cases h0' fun k ↦ congr_fun hs k)⟩
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte, mul_ite, mul_one, mul_zero]
      split_ifs with h0' hs
      · exact absurd (hiff.mpr ⟨hs, h0'⟩) hji
      · rfl
      · rfl

private def singleZeroWord {N : ℕ} (r₀ : Fin (N + 1)) : Fin (N + 1) → Fin 2 :=
  fun r ↦ if r = r₀ then 0 else 1

private theorem colTowerWeight_sixVertexInfty_all_one (q : K) (M : ℕ) :
    colTowerWeight (sixVertexInftyWeights q) (fun _ : Fin M ↦ 1) (fun _ : Fin M ↦ 1)
      (fun _ ↦ 0) 0 1 1 = 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [colTowerWeight_succ, Fin.sum_univ_two]
    have h0 : (sixVertexInftyWeights q).weight 0 0 1 1 0 1 = 0 :=
      (sixVertexInftyWeights_isConserving q).eq_zero_of_ne (by decide)
    simp only [h0, zero_mul, zero_add, sixVertexInftyWeights_1111, one_mul]; exact ih

private theorem colTowerWeight_sixVertexInfty_singleZero {q : K} (hq : q ≠ 0) {N : ℕ}
    (r₀ : Fin (N + 1)) :
    colTowerWeight (sixVertexInftyWeights q) (fun _ : Fin (N + 1) ↦ 1) (singleZeroWord r₀)
        (fun _ ↦ 0) 0 0 1 = (q⁻¹) ^ (r₀ : ℕ) * (1 - q⁻¹) := by
  induction N with
  | zero =>
    rw [Fin.eq_zero r₀, colTowerWeight_succ, Fin.sum_univ_two]
    have h0 : (sixVertexInftyWeights q).weight 0 0 0 1 0 0 = 0 :=
      (sixVertexInftyWeights_isConserving q).eq_zero_of_ne (by decide)
    simp only [singleZeroWord, ↓reduceIte, h0, zero_mul, zero_add, colTowerWeight_zero, mul_one,
      sixVertexInftyWeights_0110, Fin.val_zero, pow_zero, one_mul]
    field_simp [hq]; ring
  | succ N ih =>
    refine Fin.cases ?_ (fun r' ↦ ?_) r₀
    · rw [colTowerWeight_succ, Fin.sum_univ_two]
      have h0 : (sixVertexInftyWeights q).weight 0 0 0 1 0 0 = 0 :=
        (sixVertexInftyWeights_isConserving q).eq_zero_of_ne (by decide)
      simp only [singleZeroWord, Fin.succ_ne_zero, ↓reduceIte, h0, zero_mul, zero_add,
        sixVertexInftyWeights_0110, Fin.val_zero, pow_zero, one_mul, Function.comp_def]
      rw [colTowerWeight_sixVertexInfty_all_one, mul_one]
      field_simp [hq]; ring
    · rw [colTowerWeight_succ, Fin.sum_univ_two]
      have h1 : (sixVertexInftyWeights q).weight 0 0 0 1 1 1 = 0 :=
        (sixVertexInftyWeights_isConserving q).eq_zero_of_ne (by decide)
      simp only [singleZeroWord, (Fin.succ_ne_zero r').symm, Fin.succ_inj, ↓reduceIte, h1, zero_mul,
        add_zero, sixVertexInftyWeights_0101, Function.comp_def]
      rw [show (fun x : Fin (N + 1) ↦ if x = r' then (0 : Fin 2) else 1) = singleZeroWord r' from
        rfl, ih r', Fin.val_succ, pow_succ', one_div, mul_assoc]

private theorem multiRowFinOp_sixVertexInfty_singleZero (q : K) (N : ℕ) (r₀ : Fin (N + 1)) :
    (sixVertexInftyWeights q).multiRowFinOp N 0 (singleZeroWord r₀) (fun _ ↦ 0) (fun _ ↦ 0) =
      (sixVertexInftyWeights q).multiRowFinOp N 0 (fun _ : Fin N ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hgen : ∀ (L M : ℕ) (r₀ : Fin (M + 1)),
      (sixVertexInftyWeights q).multiRowFinOp L 0 (singleZeroWord r₀) (fun _ ↦ 0) (fun _ ↦ 0) =
        (sixVertexInftyWeights q).multiRowFinOp L 0 (fun _ : Fin M ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
          := by
    intro L M; induction M with
    | zero =>
      intro r₀; rw [Fin.eq_zero r₀, VertexWeights.multiRowFinOp_succ,
        VertexWeights.multiRowFinOp_zero,
        VertexWeights.multiRowFinOp_zero, mul_one]
      simpa [singleZeroWord] using sixVertexInfty_rowOp_00 q L 0 (fun _ ↦ 0)
    | succ M ih =>
      intro r₀; refine Fin.cases ?_ (fun r' ↦ ?_) r₀
      · rw [VertexWeights.multiRowFinOp_succ,
          show singleZeroWord (0 : Fin (M + 2)) 0 = 0 by simp [singleZeroWord],
          show singleZeroWord (0 : Fin (M + 2)) ∘ Fin.succ = fun _ : Fin (M + 1) ↦ 1 from
            funext fun r ↦ by simp [singleZeroWord, Fin.succ_ne_zero],
          sixVertexInfty_rowOp_00, one_mul]; rfl
      · conv_lhs => rw [VertexWeights.multiRowFinOp_succ]
        conv_rhs => rw [VertexWeights.multiRowFinOp_succ]
        rw [show singleZeroWord r'.succ 0 = 1 by simp [singleZeroWord, (Fin.succ_ne_zero r').symm],
          show singleZeroWord r'.succ ∘ Fin.succ = singleZeroWord r' from
            funext fun r ↦ by simp [singleZeroWord]]
        exact congrArg ((sixVertexInftyWeights q).rowOp L 1 0 0 (fun _ ↦ 0) * ·) (ih r')
  exact hgen N N r₀

private theorem exists_singleZeroWord_of_sum_eq {N : ℕ} {c : Fin (N + 1) → Fin 2}
    (hc : ∑ r : Fin (N + 1), (c r : ℕ) = N) :
    ∃ r₀ : Fin (N + 1), c = singleZeroWord r₀ := by
  have hcard : (Finset.univ.filter fun r : Fin (N + 1) ↦ c r = 0).card = 1 := by
    have hsum1 : ∑ r : Fin (N + 1), (c r : ℕ) =
        (Finset.univ.filter fun r : Fin (N + 1) ↦ ¬ c r = 0).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hlt := (c r).isLt
      by_cases h : c r = 0
      · simp [h]
      · have : (c r : ℕ) ≠ 0 := fun h0 ↦ h (Fin.ext h0); simp [h]; omega
    have hcompl := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset (Fin (N + 1)))) (p := fun r ↦ c r = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hcompl; omega
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hcard
  refine ⟨r₀, funext fun r ↦ ?_⟩
  have hmem : ∀ s, c s = 0 ↔ s = r₀ := fun s ↦ by
    simpa [Finset.mem_singleton] using Finset.ext_iff.mp hr₀ s
  dsimp only [singleZeroWord]; split_ifs with hr
  · exact (hmem r).mpr hr
  · have := (c r).isLt; have hne : (c r : ℕ) ≠ 0 := fun h ↦ hr ((hmem r).mp (Fin.ext h))
    exact Fin.ext (by omega)

/-- Recurrence `Z_{N + 1}(q) = (1 - (q ^ (N + 1))⁻¹) * Z_N(q)` for the degenerate domain-wall
partition function. -/
theorem sixVertexInftyDWPF_succ {q : K} (hq : q ≠ 0) (N : ℕ) :
    sixVertexInftyDWPF q (N + 1) = (1 - (q ^ (N + 1))⁻¹) * sixVertexInftyDWPF q N := by
  rw [sixVertexInftyDWPF_def, multiRowFinOp_col_succ]
  let term : (Fin (N + 1) → Fin 2) → K := fun c ↦
    colTowerWeight (sixVertexInftyWeights q) (fun _ ↦ 1) c (fun _ ↦ 0) 0 0 1 *
      (sixVertexInftyWeights q).multiRowFinOp N 0 c (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
  change ∑ c : Fin (N + 1) → Fin 2, term c = _
  have hred : ∑ c : Fin (N + 1) → Fin 2, term c = ∑ r₀ : Fin (N + 1), term (singleZeroWord r₀) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun c : Fin (N + 1) → Fin 2 ↦
        ∑ r : Fin (N + 1), (c r : ℕ) = N) Finset.univ) (fun c _ hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      dsimp only [term]
      rw [colTowerWeight_eq_zero_of_ne (sixVertexInftyWeights_isConserving q), zero_mul]
      simp only [Fin.val_zero, Fin.val_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, zero_add]; omega)]
    symm
    refine Finset.sum_bij (fun r₀ _ ↦ singleZeroWord r₀) (fun r₀ _ ↦ ?_) (fun r₁ _ r₂ _ h ↦ ?_)
      (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      have he : ∑ r ∈ Finset.univ.erase r₀, (singleZeroWord r₀ r : ℕ) =
          ∑ _r ∈ Finset.univ.erase r₀, 1 :=
        Finset.sum_congr rfl fun r hr ↦ by simp [singleZeroWord, (Finset.mem_erase.mp hr).1]
      rw [he]; simp [singleZeroWord]
    · have h0 := congr_fun h r₁; simp only [singleZeroWord, ↓reduceIte] at h0
      by_contra hne; simp [hne] at h0
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨r₀, hr₀⟩ := exists_singleZeroWord_of_sum_eq hc
      exact ⟨r₀, Finset.mem_univ r₀, hr₀.symm⟩
  rw [hred]
  have hterms : ∑ r₀ : Fin (N + 1), term (singleZeroWord r₀) =
      (∑ r₀ : Fin (N + 1), (q⁻¹) ^ (r₀ : ℕ) * (1 - q⁻¹)) * sixVertexInftyDWPF q N := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r₀ _ ↦ by
      dsimp only [term]
      rw [colTowerWeight_sixVertexInfty_singleZero hq r₀,
        multiRowFinOp_sixVertexInfty_singleZero q N r₀, sixVertexInftyDWPF_def]
  rw [hterms]; congr 1
  have htele : ∀ m : ℕ, ∑ i ∈ Finset.range m, (q⁻¹) ^ i * (1 - q⁻¹) = 1 - (q ^ m)⁻¹ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ, mul_inv, inv_pow]; ring
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (q⁻¹) ^ i * (1 - q⁻¹)) (N + 1), htele]

/-- Exact product evaluation of the degenerate domain-wall partition function:
`Z_N(q) = ∏_{i=0}^{N-1} (1 - (q ^ (i + 1))⁻¹)`. -/
theorem sixVertexInftyDWPF_eq_prod {q : K} (hq : q ≠ 0) (N : ℕ) :
    sixVertexInftyDWPF q N = ∏ i ∈ Finset.range N, (1 - (q ^ (i + 1))⁻¹) := by
  induction N with
  | zero =>
    rw [sixVertexInftyDWPF_def, VertexWeights.multiRowFinOp_zero, Matrix.one_apply,
      Finset.prod_range_zero]
    simp [show (fun _ : Fin 0 ↦ (0 : Fin 2)) = (fun _ : Fin 0 ↦ (1 : Fin 2)) from
      funext fun r ↦ Fin.elim0 r]
  | succ N ih => rw [sixVertexInftyDWPF_succ hq N, ih, Finset.prod_range_succ, mul_comm]

/-- Explicit `N = 3` specialization of `sixVertexInftyDWPF`. -/
theorem sixVertexInftyDWPF_three {q : K} (hq : q ≠ 0) :
    sixVertexInftyDWPF q 3 = (1 - q⁻¹) * (1 - (q ^ 2)⁻¹) * (1 - (q ^ 3)⁻¹) := by
  rw [sixVertexInftyDWPF_eq_prod hq 3, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one, pow_one]

end InftyDWPFEval

/-! ### 5. Infinite-spectral-parameter limits over `ℂ` -/

section ComplexLimits

/-- Prepend a finite tuple `u : Fin M → α` in front of an infinite sequence `z : ℕ → α`. -/
def prependSeq {M : ℕ} {α : Type*} (u : Fin M → α) (z : ℕ → α) : ℕ → α :=
  fun k ↦ if h : k < M then u ⟨k, h⟩ else z (k - M)

/-- Definitional unfolding of `prependSeq`. -/
theorem prependSeq_def {M : ℕ} {α : Type*} (u : Fin M → α) (z : ℕ → α) :
    prependSeq u z = fun k ↦ if h : k < M then u ⟨k, h⟩ else z (k - M) := by
  rfl

@[simp]
theorem prependSeq_lt {M : ℕ} {α : Type*} (u : Fin M → α) (z : ℕ → α) {k : ℕ} (hk : k < M) :
    prependSeq u z k = u ⟨k, hk⟩ := by
  simp only [prependSeq_def, hk, ↓reduceDIte]

@[simp]
theorem prependSeq_add {M : ℕ} {α : Type*} (u : Fin M → α) (z : ℕ → α) (k : ℕ) :
    prependSeq u z (M + k) = z k := by
  rw [prependSeq_def]; dsimp only
  rw [dite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel_left]

private theorem tendsto_finset_sum_c {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem tendsto_sixVertex_rowWeight_cobounded_right {q x₀ : ℂ} (hq : q ≠ 0) :
    ∀ (M : ℕ) (a b : Fin 2) (j i : Fin M → Fin 2),
      Filter.Tendsto (fun u : Fin M → ℂ ↦ (sixVertexWeights q).rowWeight M a b x₀ u j i)
        (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
        (𝓝 ((sixVertexInftyWeights q).rowWeight M a b 0 (fun _ ↦ 0) j i))
  | 0, _, _, _, _ => by simp only [VertexWeights.rowWeight_zero]; exact tendsto_const_nhds
  | M + 1, a, b, j, i => by
    simp_rw [VertexWeights.rowWeight_succ]
    refine tendsto_finset_sum_c Finset.univ fun c _ ↦ Filter.Tendsto.mul ?_ ?_
    · simpa only [Function.comp_def, sixVertexInftyWeights_def] using
        (tendsto_sixVertexWeights_cobounded_right (q := q) (x := x₀) hq (j 0) a (i 0) c).comp
          (Filter.tendsto_eval_pi (fun _ : Fin (M + 1) ↦ Bornology.cobounded ℂ) 0)
    · have hs : Filter.Tendsto (fun u : Fin (M + 1) → ℂ ↦ u ∘ Fin.succ)
          (Filter.pi fun _ ↦ Bornology.cobounded ℂ) (Filter.pi fun _ ↦ Bornology.cobounded ℂ) :=
        Filter.tendsto_pi.mpr fun k ↦
          Filter.tendsto_eval_pi (fun _ : Fin (M + 1) ↦ Bornology.cobounded ℂ) k.succ
      exact (tendsto_sixVertex_rowWeight_cobounded_right hq M c b (j ∘ Fin.succ)
        (i ∘ Fin.succ)).comp hs

private theorem tendsto_sixVertex_multiRowFinOpVec_cobounded_right {q : ℂ} (hq : q ≠ 0) (M : ℕ) :
    ∀ {N : ℕ} (a b : Fin N → Fin 2) (x : Fin N → ℂ) (bot top : Fin M → Fin 2),
      Filter.Tendsto (fun u : Fin M → ℂ ↦ multiRowFinOpVec (sixVertexWeights q) M a b x u bot top)
        (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
        (𝓝 (multiRowFinOpVec (sixVertexInftyWeights q) M a b (fun _ ↦ 0) (fun _ ↦ 0) bot top))
  | 0, _, _, _, _, _ => by simp only [multiRowFinOpVec_zero]; exact tendsto_const_nhds
  | _ + 1, a, b, x, bot, top => by
    simp_rw [multiRowFinOpVec_succ, Matrix.mul_apply, VertexWeights.rowOp_apply]
    refine tendsto_finset_sum_c Finset.univ fun v _ ↦ Filter.Tendsto.mul
      (tendsto_sixVertex_rowWeight_cobounded_right hq M (a 0) (b 0) bot v)
      (tendsto_sixVertex_multiRowFinOpVec_cobounded_right hq M
        (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) v top)

/-- Complex cobounded limit of the finite-alphabet domain-wall partition function:
as `u_1, …, u_N → ∞`, `F_{(1^N)}(x; u)` tends to `Z_N(q) = ∏_{i=1}^N (1 - q^{-i})`. -/
theorem sixVertex_dwpf_tendsto_infty {N : ℕ} {q : ℂ} (hq : q ≠ 0) (x : Fin N → ℂ) :
    Filter.Tendsto
      (fun u : Fin N → ℂ ↦
        sixVertexF q x (fun k ↦ if h : k < N then u ⟨k, h⟩ else 0)
          (BoundedString.constPrefix 1 N 1 (le_refl 1)))
      (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
      (𝓝 (∏ i ∈ Finset.range N, (1 - (q ^ (i + 1))⁻¹))) := by
  have heq : ∀ u : Fin N → ℂ,
      sixVertexF q x (fun k ↦ if h : k < N then u ⟨k, h⟩ else 0)
          (BoundedString.constPrefix 1 N 1 (le_refl 1)) =
        multiRowFinOpVec (sixVertexWeights q) N (fun _ ↦ 1) (fun _ ↦ 0) x u
          (fun _ ↦ 0) (fun _ ↦ 1) := fun u ↦ by
    rw [sixVertexF_eq_finite q x _ (BoundedString.supportBound_constPrefix_le 1 N 1 (le_refl 1)),
      ← multiRowFinOpVec_const_right]
    have hz : (fun k : Fin N ↦ if h : (k : ℕ) < N then u ⟨k, h⟩ else 0) = u :=
      funext fun k ↦ by simp [k.2]
    have h0 : (0 : BoundedString 1).toFin N = fun _ ↦ 0 := funext fun _ ↦ Fin.ext (by simp)
    have h1 : (BoundedString.constPrefix 1 N 1 (le_refl 1)).toFin N = fun _ ↦ 1 :=
      funext fun k ↦ Fin.ext (by simp [k.2])
    rw [hz, h0, h1]
  simp_rw [heq]
  rw [← sixVertexInftyDWPF_eq_prod hq N, sixVertexInftyDWPF_def, ← multiRowFinOpVec_const_right]
  exact tendsto_sixVertex_multiRowFinOpVec_cobounded_right hq N _ _ x _ _

/-- Numerator cobounded limit: as `u : Fin (N - K) → ℂ` tends to infinity,
`F_{(1^{N-K}, S)}(x; u ∪ z)` tends to `Z_{N - K}(q) * H_S(x; z)`. -/
theorem sixVertexF_prepend_tendsto_infty {N K : ℕ} (hKN : K ≤ N) {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (z : ℕ → ℂ) {S : BoundedString 1} (hS : S.weight = K) :
    Filter.Tendsto
      (fun u : Fin (N - K) → ℂ ↦
        sixVertexF q x (prependSeq u z)
          (BoundedString.prepend (fun _ : Fin (N - K) ↦ (1 : Fin 2)) S))
      (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
      (𝓝 (sixVertexInftyDWPF q (N - K) * sixVertexH q x z S)) := by
  let M := N - K; let L := S.supportBound
  have heq : ∀ u : Fin M → ℂ,
      sixVertexF q x (prependSeq u z) (BoundedString.prepend (fun _ : Fin M ↦ (1 : Fin 2)) S) =
        ∑ I : Fin N → Fin 2,
          multiRowFinOpVec (sixVertexWeights q) M (fun _ ↦ 1) I x u (fun _ ↦ 0) (fun _ ↦ 1) *
            sixVertexFI q I x z S := fun u ↦ by
    rw [sixVertexF_eq_finite q x (prependSeq u z) (BoundedString.supportBound_prepend_le _ S),
      ← multiRowFinOpVec_const_right, multiRowFinOpVec_col_add]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    congr 1
    · have hz : (fun k : Fin (M + L) ↦ prependSeq u z k) ∘ Fin.castAdd L = u :=
        funext fun k ↦ by simp [k.2]
      have h0 : (0 : BoundedString 1).toFin (M + L) ∘ Fin.castAdd L = fun _ ↦ 0 :=
        funext fun _ ↦ Fin.ext (by simp)
      have h1 : (BoundedString.prepend (fun _ : Fin M ↦ (1 : Fin 2)) S).toFin (M + L) ∘
          Fin.castAdd L = fun _ ↦ 1 := funext fun k ↦ Fin.ext (by simp [k.2])
      rw [hz, h0, h1]
    · rw [sixVertexFI_eq_finite q I x z (le_refl L), ← multiRowFinOpVec_const_right]
      have hz : (fun k : Fin (M + L) ↦ prependSeq u z k) ∘ Fin.natAdd M = fun k : Fin L ↦ z k :=
        funext fun k ↦ by simp
      have h0 : (0 : BoundedString 1).toFin (M + L) ∘ Fin.natAdd M =
        (0 : BoundedString 1).toFin L :=
        funext fun _ ↦ Fin.ext (by simp)
      have h1 : (BoundedString.prepend (fun _ : Fin M ↦ (1 : Fin 2)) S).toFin (M + L) ∘
          Fin.natAdd M = S.toFin L := funext fun k ↦ Fin.ext (by
        simp only [Function.comp_apply, BoundedString.toFin_apply_val,
          BoundedString.prepend_apply, Fin.val_natAdd,
          not_lt.mpr (Nat.le_add_right M k.1), ↓reduceDIte, Nat.add_sub_cancel_left])
      rw [hz, h0, h1]
  have hlim : Filter.Tendsto
      (fun u : Fin M → ℂ ↦ ∑ I : Fin N → Fin 2,
        multiRowFinOpVec (sixVertexWeights q) M (fun _ ↦ 1) I x u (fun _ ↦ 0) (fun _ ↦ 1) *
          sixVertexFI q I x z S)
      (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
      (𝓝 (∑ I : Fin N → Fin 2, sixVertexInftyLeftBlock q N M I * sixVertexFI q I x z S)) :=
    tendsto_finset_sum_c Finset.univ fun I _ ↦ Filter.Tendsto.mul_const _ (by
      rw [sixVertexInftyLeftBlock_def]
      exact tendsto_sixVertex_multiRowFinOpVec_cobounded_right hq M _ _ x _ _)
  have hsum : (∑ I : Fin N → Fin 2, sixVertexInftyLeftBlock q N M I * sixVertexFI q I x z S) =
      sixVertexInftyDWPF q M * sixVertexH q x z S := by
    rw [sixVertexH_eq_sum_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hW : ∑ r : Fin N, (I r : ℕ) = K
    · rw [sixVertexInftyLeftBlock_eq hq hKN I hW]; ring
    · rw [sixVertexFI_eq_zero_of_weight_ne q I x z (hS.symm ▸ hW), mul_zero, mul_zero, mul_zero]
  rw [hsum] at hlim
  exact hlim.congr fun u ↦ (heq u).symm

/-- Limiting procedure constructing `sixVertexH`: for `q ≠ 0` with `q^(i+1) ≠ 1` for
`0 ≤ i < N - K`, the ratio `F_{(1^{N-K}, S)}(x; u ∪ z) / F_{(1^{N-K})}(x'; u ∪ z)` tends to
`H_S(x; z)` as `u → ∞`. -/
theorem sixVertexH_eq_lim_div {N K : ℕ} (hKN : K ≤ N) {q : ℂ} (hq : q ≠ 0)
    (hq1 : ∀ i ∈ Finset.range (N - K), q ^ (i + 1) ≠ 1)
    (x : Fin N → ℂ) (x' : Fin (N - K) → ℂ) (z : ℕ → ℂ)
    {S : BoundedString 1} (hS : S.weight = K) :
    Filter.Tendsto
      (fun u : Fin (N - K) → ℂ ↦
        sixVertexF q x (prependSeq u z)
            (BoundedString.prepend (fun _ : Fin (N - K) ↦ (1 : Fin 2)) S) /
          sixVertexF q x' (prependSeq u z)
            (BoundedString.constPrefix 1 (N - K) 1 (le_refl 1)))
      (Filter.pi fun _ ↦ Bornology.cobounded ℂ)
      (𝓝 (sixVertexH q x z S)) := by
  have hZne : sixVertexInftyDWPF q (N - K) ≠ 0 := by
    rw [sixVertexInftyDWPF_eq_prod hq (N - K)]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr (hq1 i hi)))
  have hden : Filter.Tendsto
      (fun u : Fin (N - K) → ℂ ↦ sixVertexF q x' (prependSeq u z)
        (BoundedString.constPrefix 1 (N - K) 1 (le_refl 1)))
      (Filter.pi fun _ ↦ Bornology.cobounded ℂ) (𝓝 (sixVertexInftyDWPF q (N - K))) := by
    have heq : ∀ u : Fin (N - K) → ℂ,
        sixVertexF q x' (prependSeq u z) (BoundedString.constPrefix 1 (N - K) 1 (le_refl 1)) =
          sixVertexF q x' (fun k ↦ if h : k < N - K then u ⟨k, h⟩ else 0)
            (BoundedString.constPrefix 1 (N - K) 1 (le_refl 1)) := fun u ↦ by
      rw [sixVertexF_eq_finite q x' _ (BoundedString.supportBound_constPrefix_le 1 (N -
        K) 1 (le_refl 1)),
        sixVertexF_eq_finite q x' _ (BoundedString.supportBound_constPrefix_le 1 (N -
          K) 1 (le_refl 1))]
      congr 1; funext k; simp [k.2]
    simp_rw [heq]; rw [sixVertexInftyDWPF_eq_prod hq (N - K)]
    exact sixVertex_dwpf_tendsto_infty hq x'
  have hdiv := (sixVertexF_prepend_tendsto_infty hKN hq x z hS).div hden hZne
  rwa [mul_div_cancel_left₀ _ hZne] at hdiv

end ComplexLimits

/-! ### 6. Symmetry and stability of `H_S` -/

section SymmetryAndStability

private theorem eventually_ne_cobounded (c : ℂ) :
    ∀ᶠ t : ℂ in Bornology.cobounded ℂ, t ≠ c :=
  Bornology.isBounded_singleton

/-- Primary-alphabet permutation symmetry of `sixVertexH` over `ℂ`. -/
theorem sixVertexH_perm {N : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (z : ℕ → ℂ) (S : BoundedString 1)
    (hq1 : ∀ i ∈ Finset.range (N - S.weight), q ^ (i + 1) ≠ 1)
    (hx : ∀ i j : Fin N, i ≠ j → x i - q * x j ≠ 0)
    (hxz : ∀ (i : Fin N) (k : ℕ), x i - q * z k ≠ 0)
    (π : Equiv.Perm (Fin N)) :
    sixVertexH q (x ∘ π) z S = sixVertexH q x z S := by
  by_cases hSN : S.weight ≤ N
  · have hlim1 := sixVertexH_eq_lim_div hSN hq hq1 (x ∘ π) (fun _ ↦ 0) z rfl
    have hlim2 := sixVertexH_eq_lim_div hSN hq hq1 x (fun _ ↦ 0) z rfl
    have hall : ∀ᶠ u : Fin (N - S.weight) → ℂ in Filter.pi fun _ ↦ Bornology.cobounded ℂ,
        ∀ (j : Fin (N - S.weight)) (i : Fin N), x i - q * u j ≠ 0 := by
      rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro i
      refine ((Filter.tendsto_eval_pi (fun _ ↦ Bornology.cobounded ℂ) j).eventually
        (eventually_ne_cobounded (q⁻¹ * x i))).mono fun u hu hzero ↦ hu ?_
      have hqx : q * u j = x i := (sub_eq_zero.mp hzero).symm
      calc u j = q⁻¹ * (q * u j) := by rw [inv_mul_cancel_left₀ hq]
        _ = q⁻¹ * x i := by rw [hqx]
    have hev : ∀ᶠ u : Fin (N - S.weight) → ℂ in Filter.pi fun _ ↦ Bornology.cobounded ℂ,
        sixVertexF q (x ∘ π) (prependSeq u z)
            (BoundedString.prepend (fun _ : Fin (N - S.weight) ↦ (1 : Fin 2)) S) =
          sixVertexF q x (prependSeq u z)
            (BoundedString.prepend (fun _ : Fin (N - S.weight) ↦ (1 : Fin 2)) S) :=
      hall.mono fun u hu ↦ sixVertexF_perm q x (prependSeq u z) hx (fun i k ↦ by
        rw [prependSeq_def]; dsimp only
        split_ifs with hk
        · exact hu ⟨k, hk⟩ i
        · exact hxz i (k - (N - S.weight))) π _
    exact tendsto_nhds_unique (hlim1.congr' (hev.mono fun u hu ↦ by rw [hu])) hlim2
  · rw [sixVertexH_eq_zero_of_lt q (x ∘ π) z (by omega),
      sixVertexH_eq_zero_of_lt q x z (by omega)]

private theorem sixVertexZero_rowWeight_zero_bot_one_left (q : ℂ) :
    ∀ (L : ℕ) (z : Fin L → ℂ) (u : Fin L → Fin 2),
      (sixVertexZeroWeights q).rowWeight L 1 0 0 z (fun _ ↦ 0) u = 0
  | 0, _, _ => by simp
  | L + 1, z, u => by
    rw [VertexWeights.rowWeight_succ, Fin.sum_univ_two]
    have h0 : (sixVertexZeroWeights q).weight 0 (z 0) 0 1 (u 0) 0 = 0 := by
      generalize u 0 = a; fin_cases a <;> simp [sixVertexZeroWeights_def]
    simp only [h0, zero_mul, zero_add]
    change (sixVertexZeroWeights q).weight 0 (z 0) 0 1 (u 0) 1 *
      (sixVertexZeroWeights q).rowWeight L 1 0 0 (z ∘ Fin.succ) (fun _ ↦ 0) (u ∘ Fin.succ) = 0
    rw [sixVertexZero_rowWeight_zero_bot_one_left q L (z ∘ Fin.succ) (u ∘ Fin.succ), mul_zero]

private theorem sixVertexZero_rowWeight_zero_bot_zero_left (q : ℂ) :
    ∀ (L : ℕ) (z : Fin L → ℂ) (u : Fin L → Fin 2),
      (sixVertexZeroWeights q).rowWeight L 0 0 0 z (fun _ ↦ 0) u =
        if u = fun _ ↦ 0 then 1 else 0
  | 0, _, u => by simp [show u = fun _ ↦ 0 from funext fun r ↦ Fin.elim0 r]
  | L + 1, z, u => by
    rw [VertexWeights.rowWeight_succ, Fin.sum_univ_two]
    have h1 : (sixVertexZeroWeights q).weight 0 (z 0) 0 0 (u 0) 1 = 0 :=
      (sixVertexZeroWeights_isConserving q).eq_zero_of_ne (by
        have := (u 0).isLt; simp only [Fin.val_zero, Fin.val_one]; omega)
    have h0 : (sixVertexZeroWeights q).weight 0 (z 0) 0 0 (u 0) 0 =
        if u 0 = 0 then 1 else 0 := by
      generalize u 0 = a; fin_cases a <;> simp [sixVertexZeroWeights_def]
    simp only [h1, zero_mul, add_zero, h0]
    change (if u 0 = 0 then (1 : ℂ) else 0) *
      (sixVertexZeroWeights q).rowWeight L 0 0 0 (z ∘ Fin.succ) (fun _ ↦ 0) (u ∘ Fin.succ) = _
    rw [sixVertexZero_rowWeight_zero_bot_zero_left q L (z ∘ Fin.succ) (u ∘ Fin.succ)]
    have hiff : u = (fun _ ↦ 0) ↔ u 0 = 0 ∧ u ∘ Fin.succ = fun _ ↦ 0 :=
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩,
        fun ⟨h0', hs⟩ ↦ funext (Fin.cases h0' fun k ↦ congr_fun hs k)⟩
    by_cases hu : u = fun _ ↦ 0
    · simp [hu, Function.comp_def]
    · by_cases hu0 : u 0 = 0
      · simp [hu, hu0, show u ∘ Fin.succ ≠ fun _ ↦ 0 from fun hs ↦ hu (hiff.mpr ⟨hu0, hs⟩)]
      · simp [hu, hu0]

private theorem tendsto_sixVertex_rowWeight_cobounded_left (q : ℂ) :
    ∀ (L : ℕ) (a b : Fin 2) (z : Fin L → ℂ) (j i : Fin L → Fin 2),
      Filter.Tendsto (fun t : ℂ ↦ (sixVertexWeights q).rowWeight L a b t z j i)
        (Bornology.cobounded ℂ)
        (𝓝 ((sixVertexZeroWeights q).rowWeight L a b 0 z j i))
  | 0, _, _, _, _, _ => by simp only [VertexWeights.rowWeight_zero]; exact tendsto_const_nhds
  | L + 1, a, b, z, j, i => by
    simp_rw [VertexWeights.rowWeight_succ]
    refine tendsto_finset_sum_c Finset.univ fun c _ ↦ Filter.Tendsto.mul
      (tendsto_sixVertexWeights_cobounded_left q (z 0) (j 0) a (i 0) c)
      (tendsto_sixVertex_rowWeight_cobounded_left q L c b (z ∘ Fin.succ)
        (j ∘ Fin.succ) (i ∘ Fin.succ))

private theorem tendsto_sixVertexFI_cons_cobounded_left {N : ℕ} (q : ℂ)
    (I : Fin (N + 1) → Fin 2) (x : Fin N → ℂ) (z : ℕ → ℂ) (S : BoundedString 1) :
    Filter.Tendsto (fun t : ℂ ↦ sixVertexFI q I (Fin.cons t x) z S)
      (Bornology.cobounded ℂ) (𝓝 (if I 0 = 0 then sixVertexFI q (I ∘ Fin.succ) x z S else 0)) := by
  let L := S.supportBound
  let B := fun u ↦ (sixVertexWeights q).multiRowFinOp L 0 (I ∘ Fin.succ) x
    (fun k ↦ z k) u (S.toFin L)
  have heq : ∀ t : ℂ, sixVertexFI q I (Fin.cons t x) z S =
      ∑ u : Fin L → Fin 2, (sixVertexWeights q).rowWeight L (I 0) 0 t (fun k ↦ z k) (fun _ ↦ 0) u *
        B u := fun t ↦ by
    rw [sixVertexFI_eq_finite q I (Fin.cons t x) z (le_refl L),
      VertexWeights.multiRowFinOp_succ, Matrix.mul_apply]
    have h0 : (0 : BoundedString 1).toFin L = fun _ ↦ 0 := funext fun _ ↦ Fin.ext (by simp)
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Fin.cons_zero, Fin.cons_comp_succ, VertexWeights.rowOp_apply, h0, B]
  simp_rw [heq]
  have hlim : Filter.Tendsto
      (fun t : ℂ ↦ ∑ u : Fin L → Fin 2,
        (sixVertexWeights q).rowWeight L (I 0) 0 t (fun k ↦ z k) (fun _ ↦ 0) u * B u)
      (Bornology.cobounded ℂ)
      (𝓝 (∑ u : Fin L → Fin 2,
        (sixVertexZeroWeights q).rowWeight L (I 0) 0 0 (fun k ↦ z k) (fun _ ↦ 0) u * B u)) :=
    tendsto_finset_sum_c Finset.univ fun u _ ↦
      (tendsto_sixVertex_rowWeight_cobounded_left q L (I 0) 0 (fun k ↦ z k) (fun _ ↦ 0)
        u).mul_const _
  have hval : (∑ u : Fin L → Fin 2,
        (sixVertexZeroWeights q).rowWeight L (I 0) 0 0 (fun k ↦ z k) (fun _ ↦ 0) u * B u) =
      if I 0 = 0 then sixVertexFI q (I ∘ Fin.succ) x z S else 0 := by
    have hcases : I 0 = 0 ∨ I 0 = 1 := by
      have := (I 0).isLt
      cases h : (I 0 : ℕ) with
      | zero => left; exact Fin.ext h
      | succ n => right; exact Fin.ext (by omega)
    rcases hcases with hI0 | hI1
    · rw [hI0]
      simp only [↓reduceIte, sixVertexZero_rowWeight_zero_bot_zero_left]
      rw [Finset.sum_eq_single (fun _ ↦ (0 : Fin 2))]
      · simp only [↓reduceIte, one_mul, sixVertexFI_eq_finite q (I ∘ Fin.succ) x z (le_refl L), B]
        have h0 : (0 : BoundedString 1).toFin L = fun _ ↦ 0 := funext fun _ ↦ Fin.ext (by simp)
        rw [h0]
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hI1]
      simp only [one_ne_zero, ↓reduceIte, sixVertexZero_rowWeight_zero_bot_one_left, zero_mul,
        Finset.sum_const_zero]
  rwa [hval] at hlim

private theorem tendsto_sixVertexH_cons_cobounded_left {N : ℕ} (q : ℂ)
    (x : Fin N → ℂ) (z : ℕ → ℂ) (S : BoundedString 1) :
    Filter.Tendsto (fun t : ℂ ↦ sixVertexH q (Fin.cons t x) z S)
      (Bornology.cobounded ℂ) (𝓝 (sixVertexH q x z S)) := by
  simp_rw [sixVertexH_eq_sum_univ]
  have hlim := tendsto_finset_sum_c (Finset.univ : Finset (Fin (N + 1) → Fin 2)) fun I _ ↦
    (tendsto_sixVertexFI_cons_cobounded_left q I x z S).const_mul (q ^ boundedInv 1 I)⁻¹
  have hsum : (∑ I : Fin (N + 1) → Fin 2,
        (q ^ boundedInv 1 I)⁻¹ * (if I 0 = 0 then sixVertexFI q (I ∘ Fin.succ) x z S else 0)) =
      ∑ I' : Fin N → Fin 2, (q ^ boundedInv 1 I')⁻¹ * sixVertexFI q I' x z S := by
    let e := (Fin.consEquiv fun _ : Fin (N + 1) ↦ Fin 2).symm
    rw [Fintype.sum_equiv e _ (fun p : Fin 2 × (Fin N → Fin 2) ↦
        (q ^ boundedInv 1 (Fin.cons p.1 p.2))⁻¹ *
          (if p.1 = 0 then sixVertexFI q p.2 x z S else 0))
      (fun I ↦ by simp [e]; rfl), Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [↓reduceIte, one_ne_zero, mul_zero, Finset.sum_const_zero, add_zero,
      boundedInv_one_zero_cons]
  rwa [hsum] at hlim

private theorem sixVertexH_eventually_snoc_eq_cons {N : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (z : ℕ → ℂ) (S : BoundedString 1)
    (hq1 : ∀ i ∈ Finset.range (N + 1 - S.weight), q ^ (i + 1) ≠ 1)
    (hx : ∀ i j : Fin N, i ≠ j → x i - q * x j ≠ 0)
    (hxz : ∀ (i : Fin N) (k : ℕ), x i - q * z k ≠ 0) :
    ∀ᶠ t : ℂ in Bornology.cobounded ℂ,
      sixVertexH q (Fin.snoc x t) z S = sixVertexH q (Fin.cons t x) z S := by
  let L := S.supportBound; let z' : ℕ → ℂ := fun k ↦ if k < L then z k else z 0
  have hHz : ∀ y : Fin (N + 1) → ℂ, sixVertexH q y z S = sixVertexH q y z' S := fun y ↦ by
    rw [sixVertexH_def, sixVertexH_def]
    refine Finset.sum_congr rfl fun I _ ↦ congrArg _ ?_
    rw [sixVertexFI_eq_finite q I y z (le_refl L), sixVertexFI_eq_finite q I y z' (le_refl L)]
    congr 1; funext k; simp [z']
  have hev_x1 : ∀ᶠ t : ℂ in Bornology.cobounded ℂ, ∀ i : Fin N, t - q * x i ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      (eventually_ne_cobounded (q * x i)).mono fun _ ht h ↦ ht (sub_eq_zero.mp h)
  have hev_x2 : ∀ᶠ t : ℂ in Bornology.cobounded ℂ, ∀ i : Fin N, x i - q * t ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      (eventually_ne_cobounded (q⁻¹ * x i)).mono fun t ht h ↦ ht (by
        rw [← inv_mul_cancel_left₀ hq t, (sub_eq_zero.mp h).symm])
  have hev_z : ∀ᶠ t : ℂ in Bornology.cobounded ℂ, ∀ k : ℕ, t - q * z' k ≠ 0 := by
    refine (Filter.eventually_all.mpr fun k : Fin (L + 1) ↦
      (eventually_ne_cobounded (q * z k)).mono fun _ ht h ↦ ht (sub_eq_zero.mp h)).mono
      fun t ht k ↦ ?_
    dsimp only [z']; split_ifs with hk
    · exact ht ⟨k, by omega⟩
    · exact ht ⟨0, Nat.zero_lt_succ L⟩
  filter_upwards [hev_x1, hev_x2, hev_z] with t ht1 ht2 htz
  rw [hHz (Fin.snoc x t), hHz (Fin.cons t x)]
  let π : Equiv.Perm (Fin (N + 1)) :=
    { toFun := fun r ↦ Fin.lastCases 0 Fin.succ r
      invFun := fun r ↦ Fin.cases (Fin.last N) Fin.castSucc r
      left_inv := fun r ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) r
      right_inv := fun r ↦ Fin.cases (by simp) (fun _ ↦ by simp) r }
  rw [show Fin.snoc x t = Fin.cons t x ∘ π from
    funext fun r ↦ Fin.lastCases (by simp [π]) (fun _ ↦ by simp [π]) r]
  refine sixVertexH_perm hq (Fin.cons t x) z' S hq1 (fun i j ↦ ?_) (fun i k ↦ ?_) π
  · refine Fin.cases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i
    · refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ by simpa using ht1 j') j hij
    · refine Fin.cases (fun _ ↦ by simpa using ht2 i')
        (fun j' hne ↦ hx i' j' fun h ↦ hne (congrArg Fin.succ h)) j hij
  · refine Fin.cases (by simpa using htz k) (fun i' ↦ ?_) i
    dsimp only [Fin.cons_succ, z']; split_ifs <;> exact hxz i' _

/-- Stability of `sixVertexH` when `S.weight ≤ N`: sending the last primary variable `t` to
infinity reduces `H_S(x_1, …, x_N, t; z)` to `H_S(x_1, …, x_N; z)`. -/
theorem sixVertexH_tendsto_stability_of_le {N : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (z : ℕ → ℂ) {S : BoundedString 1}
    (hq1 : ∀ i ∈ Finset.range (N + 1 - S.weight), q ^ (i + 1) ≠ 1)
    (hx : ∀ i j : Fin N, i ≠ j → x i - q * x j ≠ 0)
    (hxz : ∀ (i : Fin N) (k : ℕ), x i - q * z k ≠ 0) :
    Filter.Tendsto (fun t : ℂ ↦ sixVertexH q (Fin.snoc x t) z S)
      (Bornology.cobounded ℂ) (𝓝 (sixVertexH q x z S)) :=
  (tendsto_sixVertexH_cons_cobounded_left q x z S).congr'
    ((sixVertexH_eventually_snoc_eq_cons hq x z S hq1 hx hxz).mono fun _ h ↦ h.symm)

/-- Stability vanishing of `sixVertexH` when `S.weight = N + 1`: sending the last primary
variable `t` to infinity sends `H_S(x_1, …, x_N, t; z)` to `0`. -/
theorem sixVertexH_tendsto_stability_of_eq {N : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (z : ℕ → ℂ) {S : BoundedString 1} (hS : S.weight = N + 1)
    (hx : ∀ i j : Fin N, i ≠ j → x i - q * x j ≠ 0)
    (hxz : ∀ (i : Fin N) (k : ℕ), x i - q * z k ≠ 0) :
    Filter.Tendsto (fun t : ℂ ↦ sixVertexH q (Fin.snoc x t) z S)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  have hq1 : ∀ i ∈ Finset.range (N + 1 - S.weight), q ^ (i + 1) ≠ 1 := by
    rw [hS, Nat.sub_self, Finset.range_zero]; intro _ h; exact absurd h (Finset.notMem_empty _)
  have hlim := sixVertexH_tendsto_stability_of_le hq x z hq1 hx hxz
  rwa [sixVertexH_eq_zero_of_lt q x z (by omega)] at hlim

end SymmetryAndStability

/-! ### 7. Concrete non-degenerate rational witness -/

section Witness

/-- Concrete rational witness at `N = 2`, `K = 1`, `q = 1 / 2`, `x = ![3, 5]`, `z = const 4`,
and `S = e_0`: both `sixVertexH` and `sixVertexInftyDWPF` are explicit nonzero rationals. -/
theorem sixVertexH_witness :
    let q : ℚ := 1 / 2; let x : Fin 2 → ℚ := ![3, 5]; let z : ℕ → ℚ := fun _ ↦ 4
    let S : BoundedString 1 := BoundedString.single 1 0 1 (le_refl 1)
    sixVertexH q x z S = 4 / 3 ∧ sixVertexInftyDWPF q 2 = 3 := by
  dsimp only; constructor
  · rw [sixVertexH_eq_sum_univ]
    let F := fun I ↦ sixVertexFI (1 / 2 : ℚ) I ![3, 5] (fun _ ↦ 4)
      (BoundedString.single 1 0 1 (le_refl 1))
    change (∑ I : Fin 2 → Fin 2, ((1 / 2 : ℚ) ^ boundedInv 1 I)⁻¹ * F I) = 4 / 3
    rw [show (∑ I : Fin 2 → Fin 2, ((1 / 2 : ℚ) ^ boundedInv 1 I)⁻¹ * F I) =
        ∑ a : Fin 2, ∑ b : Fin 2, ((1 / 2 : ℚ) ^ boundedInv 1 ![a, b])⁻¹ * F ![a, b] from by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv ⟨fun p : Fin 2 × Fin 2 ↦ ![p.1, p.2], fun I ↦ (I 0, I 1),
        fun _ ↦ rfl, fun I ↦ funext fun r ↦ by fin_cases r <;> rfl⟩ _ _ fun _ ↦ rfl).symm,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : F ![0, 0] = 0 := sixVertexFI_eq_zero_of_weight_ne _ _ _ _ (by simp)
    have h11 : F ![1, 1] = 0 := sixVertexFI_eq_zero_of_weight_ne _ _ _ _ (by simp)
    have hfin1 : ∀ a b : Fin 2, F ![a, b] = ∑ u : Fin 2,
        (sixVertexWeights (1 / 2 : ℚ)).weight 3 4 0 a u 0 *
          (sixVertexWeights (1 / 2 : ℚ)).weight 5 4 u b 1 0 := fun a b ↦ by
      dsimp only [F]
      rw [sixVertexFI_eq_finite _ _ _ _ (BoundedString.supportBound_single_le 1 0 1 (le_refl 1)),
        VertexWeights.multiRowFinOp_succ, VertexWeights.multiRowFinOp_succ,
        VertexWeights.multiRowFinOp_zero, mul_one, Matrix.mul_apply]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun u ↦ ?_
      have h0v : (0 : BoundedString 1).toFin 1 (0 : Fin 1) = 0 := Fin.ext (by simp)
      have h1v : (BoundedString.single 1 0 1 (le_refl 1)).toFin 1 (0 : Fin 1) = 1 :=
        Fin.ext (by simp)
      simp only [VertexWeights.rowOp_apply, VertexWeights.rowWeight_succ,
        VertexWeights.rowWeight_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Function.comp_apply,
        Fin.succ_zero_eq_one, Matrix.cons_val_one, Equiv.funUnique_apply, h0v, h1v, ↓reduceIte,
        one_ne_zero, mul_one, mul_zero, add_zero, Fin.default_eq_zero]
    have h01 : F ![0, 1] = 2 / 3 := by rw [hfin1, Fin.sum_univ_two]; norm_num [sixVertexWeights_def]
    have h10 : F ![1, 0] = 1 / 3 := by rw [hfin1, Fin.sum_univ_two]; norm_num [sixVertexWeights_def]
    have hinv01 : boundedInv 1 (![0, 1] : Fin 2 → Fin 2) = 0 := by rw [boundedInv_def]; decide
    have hinv10 : boundedInv 1 (![1, 0] : Fin 2 → Fin 2) = 1 := by rw [boundedInv_def]; decide
    rw [h00, h11, h01, h10, hinv01, hinv10]; norm_num
  · rw [sixVertexInftyDWPF_eq_prod (by norm_num : (1 / 2 : ℚ) ≠ 0) 2, Finset.prod_range_succ,
      Finset.prod_range_one]; norm_num

end Witness

end Combinatorics
