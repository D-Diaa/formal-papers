/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.VanishingCycles.IgusaLubinTate.WeilDeligneMonodromy
public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.WeightFiltration
public import PaperLib.RepresentationTheory.Langlands.LFactor
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weight-Monodromy Purity, Caraiani's Rank Formula, and Centered Special Representations

This module develops the weight-monodromy combinatorics and Frobenius weight purity underlying
Harris–Taylor and Caraiani's local-global compatibility:
1. Monodromy weight-graded dimensions `monodromyGradedDim`, Hard Lefschetz symmetry, unique
   partition recovery $m_L = d_{L-1} - d_{L+1}$, Caraiani's exact power-rank formula
   $\dim_k \mathrm{im}(N^r) = d_r + 2 \sum_{j > r} d_j$, and weight-monodromy rigidity.
2. Centered special representations $\mathrm{Sp}^{\circ}_{q_{1/2}, \alpha}(n)$ and direct-sum
   segment families, explicit Jordan-chain bases, exact local Weil–Deligne inverse $L$-factors,
   and Frobenius weight-monodromy purity `IsWeightMonodromyPure`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGeometry.IgusaLubinTate

open Module (End)
open Polynomial
open scoped BigOperators DirectSum

/-! ### Section 1: Weight-Monodromy Graded Dimensions, Symmetry, and Caraiani's Rank Formula -/

section WeightMonodromyCombinatorics

variable {k V V₁ V₂ : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

/-- Weight-graded dimension $\dim_k \mathrm{gr}^M_{w_0 + j}(V)$ of the monodromy weight
filtration of $N$ centered at $w_0$. -/
noncomputable def monodromyGradedDim (N : End k V) (w₀ j : ℤ) : ℕ :=
  Module.finrank k (LinearMap.filtrationGraded (N.monodromyWeightFiltration w₀) (w₀ + j))

theorem monodromyGradedDim_def (N : End k V) (w₀ j : ℤ) :
    monodromyGradedDim N w₀ j =
      Module.finrank k (LinearMap.filtrationGraded (N.monodromyWeightFiltration w₀) (w₀ + j)) := by
  unfold monodromyGradedDim; rfl

/-- Combinatorial weight-$j$ multiplicity of a Jordan-chain basis `c`. -/
def jordanWeightMult {N : End k V} {ι : Type*} [Fintype ι] (c : N.JordanChainBasis ι)
    (j : ℤ) : ℕ :=
  Fintype.card {p : Σ α : ι, Fin (c.len α) // (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = j}

theorem jordanWeightMult_def {N : End k V} {ι : Type*} [Fintype ι] (c : N.JordanChainBasis ι)
    (j : ℤ) :
    jordanWeightMult c j =
      Fintype.card {p : Σ α : ι, Fin (c.len α) //
        (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = j} := by
  unfold jordanWeightMult; rfl

/-- Multiplicity $m_L$ of Jordan blocks of size $L$ in a Jordan-chain basis `c`. -/
def jordanBlockCount {N : End k V} {ι : Type*} [Fintype ι] (c : N.JordanChainBasis ι)
    (L : ℕ) : ℕ :=
  Fintype.card {α : ι // c.len α = L}

theorem jordanBlockCount_def {N : End k V} {ι : Type*} [Fintype ι] (c : N.JordanChainBasis ι)
    (L : ℕ) :
    jordanBlockCount c L = Fintype.card {α : ι // c.len α = L} := by
  unfold jordanBlockCount; rfl

/-- The weight-graded dimension $\dim_k \mathrm{gr}^M_{w_0 + j}(V)$ equals `jordanWeightMult c j`
for every Jordan-chain basis `c` of $N$. -/
theorem monodromyGradedDim_eq_jordanWeightMult {N : End k V} {ι : Type*} [Fintype ι]
    (c : N.JordanChainBasis ι) (w₀ j : ℤ) :
    monodromyGradedDim N w₀ j = jordanWeightMult c j := by
  have hle : N.monodromyWeightFiltration w₀ (w₀ + j - 1) ≤
      N.monodromyWeightFiltration w₀ (w₀ + j) := N.monodromyWeightFiltration_mono w₀ (by omega)
  have : FiniteDimensional k (N.monodromyWeightFiltration w₀ (w₀ + j)) :=
    Module.Finite.of_basis (c.monodromyWeightFiltrationBasis w₀ (w₀ + j))
  have hadd := Submodule.finrank_quotient_add_finrank
    ((N.monodromyWeightFiltration w₀ (w₀ + j - 1)).comap
      (N.monodromyWeightFiltration w₀ (w₀ + j)).subtype)
  have hcomap : Module.finrank k ((N.monodromyWeightFiltration w₀ (w₀ + j - 1)).comap
      (N.monodromyWeightFiltration w₀ (w₀ + j)).subtype) =
      Module.finrank k (N.monodromyWeightFiltration w₀ (w₀ + j - 1)) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [hcomap, Module.finrank_eq_card_basis (c.monodromyWeightFiltrationBasis w₀ (w₀ + j)),
    Module.finrank_eq_card_basis (c.monodromyWeightFiltrationBasis w₀ (w₀ + j - 1))] at hadd
  have hcard :
      Fintype.card {p : Σ α : ι, Fin (c.len α) //
        w₀ + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ w₀ + j} =
      jordanWeightMult c j +
        Fintype.card {p : Σ α : ι, Fin (c.len α) //
          w₀ + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ w₀ + j - 1} := by
    rw [jordanWeightMult_def, ← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ ↦
          if h : (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = j then Sum.inl ⟨p, h⟩
          else Sum.inr ⟨p, by omega⟩
        invFun := fun
          | Sum.inl ⟨p, _⟩ => ⟨p, by omega⟩
          | Sum.inr ⟨p, _⟩ => ⟨p, by omega⟩
        left_inv := fun ⟨p, _⟩ ↦ by
          by_cases h : (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = j <;> simp [h]
        right_inv := fun x ↦ by
          cases x with
          | inl a => simp [a.2]
          | inr a =>
            have hne : (c.len a.1.1 : ℤ) - 1 - 2 * ((a.1.2 : ℕ) : ℤ) ≠ j := by
              have := a.2; omega
            simp [hne] }
  rw [monodromyGradedDim_def]
  change Module.finrank k ((N.monodromyWeightFiltration w₀ (w₀ + j)) ⧸
    ((N.monodromyWeightFiltration w₀ (w₀ + j - 1)).comap
      (N.monodromyWeightFiltration w₀ (w₀ + j)).subtype)) = jordanWeightMult c j
  omega

/-- Independence of `monodromyGradedDim N w₀ j` from the center weight $w_0$. -/
theorem monodromyGradedDim_indep_center [FiniteDimensional k V] {N : End k V} (hN : IsNilpotent N)
    (w₁ w₂ j : ℤ) : monodromyGradedDim N w₁ j = monodromyGradedDim N w₂ j := by
  obtain ⟨ι, _, ⟨c⟩⟩ := End.exists_jordanChainBasis hN
  rw [monodromyGradedDim_eq_jordanWeightMult c w₁ j, monodromyGradedDim_eq_jordanWeightMult c w₂ j]

/-- Symmetry of combinatorial Jordan weight multiplicities: $d_{-j} = d_j$. -/
theorem jordanWeightMult_neg {N : End k V} {ι : Type*} [Fintype ι] (c : N.JordanChainBasis ι)
    (j : ℤ) : jordanWeightMult c (-j) = jordanWeightMult c j := by
  rw [jordanWeightMult_def, jordanWeightMult_def]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨α, i⟩, hi⟩ ↦
        ⟨⟨α, ⟨c.len α - 1 - (i : ℕ), by omega⟩⟩, by dsimp only at hi ⊢; omega⟩
      invFun := fun ⟨⟨α, i⟩, hi⟩ ↦
        ⟨⟨α, ⟨c.len α - 1 - (i : ℕ), by omega⟩⟩, by dsimp only at hi ⊢; omega⟩
      left_inv := fun ⟨⟨α, i⟩, _⟩ ↦
        Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
      right_inv := fun ⟨⟨α, i⟩, _⟩ ↦
        Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))) }

/-- **Weight Symmetry Theorem (Hard Lefschetz).** For any nilpotent $N \in \mathrm{End}_k(V)$ on a
finite-dimensional space $V$, $\dim_k \mathrm{gr}^M_{w_0 - j}(V) = \dim_k \mathrm{gr}^M_{w_0 +
j}(V)$
for all $j \in \mathbb{Z}$. -/
theorem monodromyGradedDim_neg [FiniteDimensional k V] {N : End k V} (hN : IsNilpotent N)
    (w₀ j : ℤ) : monodromyGradedDim N w₀ (-j) = monodromyGradedDim N w₀ j := by
  obtain ⟨ι, _, ⟨c⟩⟩ := End.exists_jordanChainBasis hN
  rw [monodromyGradedDim_def, monodromyGradedDim_def]
  rcases le_total 0 j with hj | hj
  · set r : ℕ := j.toNat; have hr : (r : ℤ) = j := Int.toNat_of_nonneg hj
    rw [show w₀ + (-j) = w₀ - (r : ℤ) by omega, show w₀ + j = w₀ + (r : ℤ) by omega]
    exact (c.lefschetzGradedEquiv w₀ r).finrank_eq.symm
  · set r : ℕ := (-j).toNat; have hr : (r : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    rw [show w₀ + (-j) = w₀ + (r : ℤ) by omega, show w₀ + j = w₀ - (r : ℤ) by omega]
    exact (c.lefschetzGradedEquiv w₀ r).finrank_eq

private lemma jordanWeightMult_nat_eq_card_chains {N : End k V} {ι : Type*} [Fintype ι]
    (c : N.JordanChainBasis ι) (m : ℕ) :
    jordanWeightMult c (m : ℤ) =
      Fintype.card {α : ι // m + 1 ≤ c.len α ∧ (c.len α - (m + 1)) % 2 = 0} := by
  rw [jordanWeightMult_def]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨α, i⟩, hi⟩ ↦ ⟨α, by dsimp only at hi; omega, by dsimp only at hi; omega⟩
      invFun := fun ⟨α, hle, hev⟩ ↦
        ⟨⟨α, ⟨(c.len α - (m + 1)) / 2, by omega⟩⟩, by dsimp only; omega⟩
      left_inv := fun ⟨⟨α, i⟩, hi⟩ ↦
        Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only at hi ⊢; omega))))
      right_inv := fun ⟨α, _, _⟩ ↦ Subtype.ext rfl }

/-- Additive weight-difference identity: $m_L + d_{L+1} = d_{L-1}$ for every $L \ge 1$. -/
theorem jordanBlockCount_add_weightMult_succ {N : End k V} {ι : Type*} [Fintype ι]
    (c : N.JordanChainBasis ι) {L : ℕ} (hL : 1 ≤ L) :
    jordanBlockCount c L + jordanWeightMult c ((L : ℤ) + 1) =
      jordanWeightMult c ((L : ℤ) - 1) := by
  rw [jordanBlockCount_def, show ((L : ℤ) - 1) = ((L - 1 : ℕ) : ℤ) by omega,
    show ((L : ℤ) + 1) = ((L + 1 : ℕ) : ℤ) by omega, jordanWeightMult_nat_eq_card_chains,
    jordanWeightMult_nat_eq_card_chains, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun x ↦ match x with
        | Sum.inl ⟨α, _⟩ => ⟨α, by omega, by omega⟩
        | Sum.inr ⟨α, _, _⟩ => ⟨α, by omega, by omega⟩
      invFun := fun ⟨α, _, _⟩ ↦
        if h : c.len α = L then Sum.inl ⟨α, h⟩ else Sum.inr ⟨α, by omega, by omega⟩
      left_inv := fun x ↦ by
        cases x with
        | inl a => simp [a.2]
        | inr a => have hne : c.len a.1 ≠ L := by have := a.2.1; omega
                   simp [hne]
      right_inv := fun ⟨α, _, _⟩ ↦ by by_cases h : c.len α = L <;> simp [h] }

/-- **Unique Partition Recovery from Monodromy Weights.** For every $L \ge 1$, the Jordan block
multiplicity $m_L$ is uniquely determined by $m_L = d_{L - 1} - d_{L + 1}$. -/
theorem jordanBlockCount_eq_weightMult_sub {N : End k V} {ι : Type*} [Fintype ι]
    (c : N.JordanChainBasis ι) {L : ℕ} (hL : 1 ≤ L) :
    jordanBlockCount c L =
      jordanWeightMult c ((L : ℤ) - 1) - jordanWeightMult c ((L : ℤ) + 1) := by
  have h := jordanBlockCount_add_weightMult_succ c hL; omega

/-- Connecting `Module.finrank k (LinearMap.range (N ^ r))` directly to `segmentMonodromyRank`. -/
theorem finrank_range_pow_eq_segmentMonodromyRank {N : End k V} {ι : Type*} [Fintype ι]
    (c : N.JordanChainBasis ι) (r : ℕ) :
    Module.finrank k (LinearMap.range (N ^ r)) = segmentMonodromyRank c.len r := by
  rw [c.finrank_range_pow r, segmentMonodromyRank_def]

private def chainWeightInd (L j : ℕ) : ℕ :=
  if j + 1 ≤ L ∧ (L - (j + 1)) % 2 = 0 then 1 else 0

private lemma jordanWeightMult_nat_eq_sum_ind {N : End k V} {ι : Type*} [Fintype ι]
    (c : N.JordanChainBasis ι) (j : ℕ) :
    jordanWeightMult c (j : ℤ) = ∑ α : ι, chainWeightInd (c.len α) j := by
  rw [jordanWeightMult_nat_eq_card_chains, Fintype.card_subtype, Finset.card_filter]; rfl

private lemma single_chain_caraiani_rank (L B r : ℕ) (hLB : L ≤ B + 1) :
    L - r = chainWeightInd L r + 2 * ∑ j ∈ Finset.Ioc r B, chainWeightInd L j := by
  have haux : ∀ d r : ℕ, B - r = d →
      L - r = chainWeightInd L r + 2 * ∑ j ∈ Finset.Ioc r B, chainWeightInd L j := by
    intro d; induction d with
    | zero =>
      intro r hd; rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
      unfold chainWeightInd; split_ifs <;> omega
    | succ d ih =>
      intro r hd
      have hstep : Finset.Ioc r B = insert (r + 1) (Finset.Ioc (r + 1) B) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hih := ih (r + 1) (by omega)
      rw [hstep, Finset.sum_insert (by simp)]
      have hpair : chainWeightInd L r + chainWeightInd L (r + 1) = (L - r) - (L - (r + 1)) := by
        unfold chainWeightInd; split_ifs <;> omega
      omega
  exact haux (B - r) r rfl

/-- **Caraiani's Exact Monodromy Rank Formula** (in terms of a Jordan-chain basis `c`):
for every $r \in \mathbb{N}$ and upper bound $B$ with $\mathrm{len}(\alpha) \le B + 1$,
$\dim_k \mathrm{im}(N^r) = d_r + 2 \sum_{j = r + 1}^{B} d_j$. -/
theorem caraiani_rank_pow_eq_weightSum {N : End k V} {ι : Type*} [Fintype ι]
    (c : N.JordanChainBasis ι) {B : ℕ} (hB : ∀ α : ι, c.len α ≤ B + 1) (r : ℕ) :
    Module.finrank k (LinearMap.range (N ^ r)) =
      jordanWeightMult c (r : ℤ) + 2 * ∑ j ∈ Finset.Ioc r B, jordanWeightMult c (j : ℤ) := by
  rw [c.finrank_range_pow r, jordanWeightMult_nat_eq_sum_ind]
  simp_rw [jordanWeightMult_nat_eq_sum_ind]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ single_chain_caraiani_rank (c.len α) B r (hB α)

/-- Caraiani's exact monodromy rank formula with canonical bound $B = \dim_k V$. -/
theorem caraiani_rank_pow_eq_monodromyGradedDim [FiniteDimensional k V] {N : End k V}
    (hN : IsNilpotent N) (w₀ : ℤ) (r : ℕ) :
    Module.finrank k (LinearMap.range (N ^ r)) =
      monodromyGradedDim N w₀ (r : ℤ) +
        2 * ∑ j ∈ Finset.Ioc r (Module.finrank k V), monodromyGradedDim N w₀ (j : ℤ) := by
  obtain ⟨ι, _, ⟨c⟩⟩ := End.exists_jordanChainBasis hN
  rw [monodromyGradedDim_eq_jordanWeightMult c w₀ (r : ℤ)]
  simp_rw [monodromyGradedDim_eq_jordanWeightMult c w₀]
  refine caraiani_rank_pow_eq_weightSum c (fun α ↦ ?_) r
  have hle : c.len α ≤ ∑ β : ι, c.len β :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
  rw [← c.finrank_eq_sum_len] at hle; omega

/-- **Weight-Monodromy Rigidity / Uniqueness Corollary.** Two nilpotent endomorphisms with
identical monodromy weight-graded multiplicities have the same Jordan block multiplicities,
the same power ranks, and are conjugate by an explicit linear equivalence. -/
theorem jordanBlockCount_eq_of_weightMult_eq {N₁ : End k V₁} {N₂ : End k V₂}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c₁ : N₁.JordanChainBasis ι₁) (c₂ : N₂.JordanChainBasis ι₂) {w₁ w₂ : ℤ}
    (hwt : ∀ j : ℤ, monodromyGradedDim N₁ w₁ j = monodromyGradedDim N₂ w₂ j) :
    (∀ L : ℕ, 1 ≤ L → jordanBlockCount c₁ L = jordanBlockCount c₂ L) ∧
      (∀ r : ℕ, Module.finrank k (LinearMap.range (N₁ ^ r)) =
        Module.finrank k (LinearMap.range (N₂ ^ r))) ∧
      ∃ e : V₁ ≃ₗ[k] V₂, e.conj N₁ = N₂ := by
  have hj : ∀ j : ℤ, jordanWeightMult c₁ j = jordanWeightMult c₂ j := fun j ↦ by
    rw [← monodromyGradedDim_eq_jordanWeightMult c₁ w₁ j,
      ← monodromyGradedDim_eq_jordanWeightMult c₂ w₂ j, hwt j]
  have hblock : ∀ L : ℕ, 1 ≤ L → jordanBlockCount c₁ L = jordanBlockCount c₂ L := fun L hL ↦ by
    rw [jordanBlockCount_eq_weightMult_sub c₁ hL, jordanBlockCount_eq_weightMult_sub c₂ hL,
      hj ((L : ℤ) - 1), hj ((L : ℤ) + 1)]
  let B : ℕ := max (Module.finrank k V₁) (Module.finrank k V₂)
  have hB₁ : ∀ α : ι₁, c₁.len α ≤ B + 1 := fun α ↦ by
    have hle : c₁.len α ≤ ∑ β : ι₁, c₁.len β :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
    rw [← c₁.finrank_eq_sum_len] at hle; omega
  have hB₂ : ∀ α : ι₂, c₂.len α ≤ B + 1 := fun α ↦ by
    have hle : c₂.len α ≤ ∑ β : ι₂, c₂.len β :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
    rw [← c₂.finrank_eq_sum_len] at hle; omega
  have hrank : ∀ r : ℕ, Module.finrank k (LinearMap.range (N₁ ^ r)) =
      Module.finrank k (LinearMap.range (N₂ ^ r)) := fun r ↦ by
    rw [caraiani_rank_pow_eq_weightSum c₁ hB₁ r, caraiani_rank_pow_eq_weightSum c₂ hB₂ r,
      hj (r : ℤ)]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ hj (j : ℤ)
  have hdim : Module.finrank k V₁ = Module.finrank k V₂ := by
    have h0 := hrank 0; rw [c₁.finrank_range_pow 0, c₂.finrank_range_pow 0] at h0
    simpa [c₁.finrank_eq_sum_len, c₂.finrank_eq_sum_len] using h0
  have : FiniteDimensional k V₁ := Module.Finite.of_basis c₁.basis
  have : FiniteDimensional k V₂ := Module.Finite.of_basis c₂.basis
  have hker : ∀ r : ℕ, Module.finrank k (LinearMap.ker (N₁ ^ r)) =
      Module.finrank k (LinearMap.ker (N₂ ^ r)) := fun r ↦ by
    have h1 := LinearMap.finrank_range_add_finrank_ker (N₁ ^ r)
    have h2 := LinearMap.finrank_range_add_finrank_ker (N₂ ^ r)
    have hr := hrank r; omega
  obtain ⟨σ, hσ⟩ := c₁.exists_equiv_len_eq c₂ hker
  exact ⟨hblock, hrank, ⟨c₁.equiv c₂ σ hσ, c₁.conj_equiv c₂ σ hσ⟩⟩

end WeightMonodromyCombinatorics

/-! ### Section 2: Centered Special Representations, Segment Families, and Weight Purity -/

section CenteredSpecialAndPurity

section CenteredDefs
variable {k : Type*} [CommRing k]

/-- Frobenius eigenvalue $\alpha \cdot q_{1/2}^j$ of integer monodromy weight $j$. -/
def weightEigenvalue (q_half α : kˣ) (j : ℤ) : k := ((α * q_half ^ j : kˣ) : k)

theorem weightEigenvalue_def (q_half α : kˣ) (j : ℤ) :
    weightEigenvalue q_half α j = ((α * q_half ^ j : kˣ) : k) := by unfold weightEigenvalue; rfl

/-- When $q_{1/2}$ is not of finite order, distinct integer weights yield distinct Frobenius
eigenvalues. -/
theorem weightEigenvalue_injective {q_half : kˣ} (hq : ¬ IsOfFinOrder q_half) (α : kˣ) :
    Function.Injective (weightEigenvalue q_half α) := by
  intro j₁ j₂ heq; rw [weightEigenvalue_def, weightEigenvalue_def] at heq
  have hz : q_half ^ (j₁ - j₂) = 1 := by
    rw [zpow_sub, mul_left_cancel (Units.ext heq), mul_inv_cancel]
  by_contra hne
  have hpow : q_half ^ (j₁ - j₂).natAbs = 1 := by
    rcases Int.natAbs_eq (j₁ - j₂) with h | h
    · have h' : q_half ^ ((j₁ - j₂).natAbs : ℤ) = 1 := by rw [← h]; exact hz
      simpa [zpow_natCast] using h'
    · have hinv : q_half ^ (-((j₁ - j₂).natAbs : ℤ)) = 1 := by rw [← h]; exact hz
      rwa [zpow_neg, inv_eq_one, zpow_natCast] at hinv
  exact hq (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Int.natAbs_pos.mpr (sub_ne_zero.mpr hne), hpow⟩)

/-- Centered special representation $\mathrm{Sp}^{\circ}_{q_{1/2}, \alpha}(n)$ on $k^n$ with
geometric Frobenius eigenvalues $\alpha q_{1/2}^{n-1}, \dots, \alpha q_{1/2}^{-(n-1)}$. -/
def centeredSp (q_half α : kˣ) (n : ℕ) : Representation k (Multiplicative ℤ) (Fin n → k) where
  toFun w :=
    { toFun := fun v i ↦
        (((α * q_half ^ ((n : ℤ) - 1 - 2 * (i : ℤ))) ^ Multiplicative.toAdd w : kˣ) : k) * v i
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  map_one' := by apply LinearMap.ext; intro v; ext i; simp
  map_mul' a b := by
    apply LinearMap.ext; intro v; ext i
    simp only [toAdd_mul, zpow_add, Units.val_mul, mul_apply_eq_comp,
      LinearMap.coe_mk, AddHom.coe_mk]; ring

@[simp, grind =] theorem centeredSp_apply (q_half α : kˣ) (n : ℕ) (w : Multiplicative ℤ)
    (v : Fin n → k) (i : Fin n) :
    centeredSp q_half α n w v i =
      (((α * q_half ^ ((n : ℤ) - 1 - 2 * (i : ℤ))) ^ Multiplicative.toAdd w : kˣ) : k) *
        v i := by rfl

@[grind =] theorem centeredSp_apply_one (q_half α : kˣ) (n : ℕ) (v : Fin n → k)
    (i : Fin n) :
    centeredSp q_half α n (Multiplicative.ofAdd (1 : ℤ)) v i =
      weightEigenvalue q_half α ((n : ℤ) - 1 - 2 * (i : ℤ)) * v i := by
  rw [centeredSp_apply, toAdd_ofAdd, zpow_one, weightEigenvalue_def]

theorem isMonodromy_centeredSp (q_half α : kˣ) (n : ℕ) :
    (centeredSp q_half α n).IsMonodromy (specialScaleChar (q_half ^ 2)) (specialMonodromy n) := by
  rw [Representation.isMonodromy_iff]; intro w; apply LinearMap.ext; intro v; ext j
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    centeredSp_apply, specialMonodromy_apply, val_specialScaleChar_apply]
  by_cases hj : (j : ℕ) = 0
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    have hcast : (((j : ℕ) - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    rw [← mul_assoc, ← Units.val_mul]; congr 2
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_natCast q_half 2, ← zpow_mul,
      mul_left_comm (q_half ^ _) (α ^ _), ← zpow_add]
    congr 2; rw [hcast]; ring

theorem isWeilDeligne_centeredSp (q_half α : kˣ) (n : ℕ) :
    (centeredSp q_half α n).IsWeilDeligne (specialScaleChar (q_half ^ 2))
      (specialMonodromy n) :=
  Representation.isWeilDeligne_iff.mpr
    ⟨isNilpotent_specialMonodromy n, isMonodromy_centeredSp q_half α n⟩

/-- Combinatorial weight-$j$ multiplicity of a finite family of segment lengths. -/
def segmentWeightMult {ι : Type*} [Fintype ι] (lengths : ι → ℕ) (j : ℤ) : ℕ :=
  Fintype.card {p : Σ a : ι, Fin (lengths a) //
    (lengths p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = j}

theorem segmentWeightMult_def {ι : Type*} [Fintype ι] (lengths : ι → ℕ) (j : ℤ) :
    segmentWeightMult lengths j =
      Fintype.card {p : Σ a : ι, Fin (lengths a) //
        (lengths p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = j} := by unfold segmentWeightMult; rfl

/-- Centered direct-sum segment representation $\bigoplus_{a \in \iota}
\mathrm{Sp}^{\circ}_{q_{1/2}, \alpha}(k_a)$ on $\prod_a k^{k_a}$. -/
def centeredSegmentFamilyRep {ι : Type*} (q_half α : kˣ) (lengths : ι → ℕ) :
    Representation k (Multiplicative ℤ) (∀ a : ι, Fin (lengths a) → k) where
  toFun w :=
    { toFun := fun v a ↦ centeredSp q_half α (lengths a) w (v a)
      map_add' := fun _ _ ↦ funext fun a ↦ map_add (centeredSp q_half α (lengths a) w) _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  map_one' := by apply LinearMap.ext; intro v; ext a i; simp
  map_mul' _ _ := by apply LinearMap.ext; intro v; ext a i; simp [map_mul]

@[simp, grind =] theorem centeredSegmentFamilyRep_apply {ι : Type*} (q_half α : kˣ)
    (lengths : ι → ℕ) (w : Multiplicative ℤ) (v : ∀ a : ι, Fin (lengths a) → k) (a : ι) :
    centeredSegmentFamilyRep q_half α lengths w v a =
      centeredSp q_half α (lengths a) w (v a) := by rfl

theorem isMonodromy_centeredSegmentFamilyRep {ι : Type*} (q_half α : kˣ) (lengths : ι → ℕ) :
    (centeredSegmentFamilyRep q_half α lengths).IsMonodromy (specialScaleChar (q_half ^ 2))
      (segmentFamilyMonodromy lengths) := by
  rw [Representation.isMonodromy_iff]; intro w; apply LinearMap.ext; intro v; ext a j
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    centeredSegmentFamilyRep_apply, segmentFamilyMonodromy_apply]
  have h := congrFun (LinearMap.congr_fun
    ((Representation.isMonodromy_iff.mp (isMonodromy_centeredSp q_half α (lengths a))) w) (v a)) j
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] using h

theorem isWeilDeligne_centeredSegmentFamilyRep {ι : Type*} [Finite ι] (q_half α : kˣ)
    (lengths : ι → ℕ) :
    (centeredSegmentFamilyRep q_half α lengths).IsWeilDeligne (specialScaleChar (q_half ^ 2))
      (segmentFamilyMonodromy lengths) :=
  Representation.isWeilDeligne_iff.mpr
    ⟨(isWeilDeligne_segmentFamilyRep (k := k) (q_half ^ 2) lengths).isNilpotent,
      isMonodromy_centeredSegmentFamilyRep q_half α lengths⟩

end CenteredDefs

section CenteredField
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Under the $\chi_{q_{1/2}^2}$-monodromy relation, $N$ shifts Frobenius weight
$j \mapsto j - 2$. -/
theorem mapsTo_weightEigenspace_of_isMonodromy {q_half α : kˣ}
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hN : ρ.IsMonodromy (specialScaleChar (q_half ^ 2)) N) (j : ℤ) {v : V}
    (hv : v ∈ End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)) :
    N v ∈ End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
      (weightEigenvalue q_half α (j - 2)) := by
  rw [End.mem_eigenspace_iff] at hv ⊢
  rw [hN.apply, hv, map_smul, smul_smul, val_specialScaleChar_apply, toAdd_ofAdd,
    weightEigenvalue_def, weightEigenvalue_def, ← Units.val_mul]; congr 2
  rw [zpow_neg_one, ← inv_pow, inv_pow, ← zpow_natCast q_half 2, ← zpow_neg,
    mul_left_comm, ← zpow_add]
  congr 2; omega

theorem mapsTo_weightEigenspace_pow_of_isMonodromy {q_half α : kˣ}
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hN : ρ.IsMonodromy (specialScaleChar (q_half ^ 2)) N) (r : ℕ) (j : ℤ) {v : V}
    (hv : v ∈ End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)) :
    (N ^ r) v ∈ End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
      (weightEigenvalue q_half α (j - 2 * (r : ℤ))) := by
  induction r generalizing j v with
  | zero => simpa using hv
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h1 := mapsTo_weightEigenspace_of_isMonodromy hN (j - 2 * (r : ℤ)) (ih j hv)
    have hexp : j - 2 * ((r : ℤ) + 1) = j - 2 * (r : ℤ) - 2 := by ring
    simpa [Nat.cast_add, Nat.cast_one, hexp] using h1

/-- Standard basis vector of $\prod_{a \in \iota} k^{k_a}$ at block $a$ and coordinate $i$. -/
def segmentBasisVec {ι : Type*} [DecidableEq ι] (lengths : ι → ℕ) (a : ι)
    (i : Fin (lengths a)) : ∀ b : ι, Fin (lengths b) → k :=
  fun b ↦ if h : b = a then Pi.single (M := fun _ : Fin (lengths b) ↦ k) (h ▸ i) (1 : k) else 0

@[simp, grind =] theorem segmentBasisVec_apply {ι : Type*} [DecidableEq ι] (lengths : ι → ℕ)
    (a : ι) (i : Fin (lengths a)) (b : ι) (j : Fin (lengths b)) :
    segmentBasisVec (k := k) lengths a i b j =
      if h : b = a then Pi.single (M := fun _ : Fin (lengths b) ↦ k) (h ▸ i) (1 : k) j
      else 0 := by unfold segmentBasisVec; split_ifs <;> rfl

theorem segmentFamilyMonodromy_pow_head {ι : Type*} [DecidableEq ι] (lengths : ι → ℕ)
    (hlen : ∀ a, 1 ≤ lengths a) (a : ι) (r : ℕ) :
    (segmentFamilyMonodromy (k := k) lengths ^ r)
        (segmentBasisVec lengths a ⟨0, hlen a⟩) =
      if hr : r < lengths a then segmentBasisVec lengths a ⟨r, hr⟩ else 0 := by
  ext b j; rw [segmentFamilyMonodromy_pow_apply, specialMonodromy_pow_apply]
  by_cases hba : b = a
  · subst hba
    by_cases hr : r < lengths b
    · simp only [hr, ↓reduceDIte, segmentBasisVec_apply, Pi.single_apply]
      by_cases hle : r ≤ (j : ℕ)
      · simp only [hle, ↓reduceDIte]
        have hiff : (⟨(j : ℕ) - r, by omega⟩ : Fin (lengths b)) = ⟨0, hlen b⟩ ↔
            j = ⟨r, hr⟩ :=
          ⟨fun h ↦ Fin.ext (by
              have hval : (j : ℕ) - r = 0 := congrArg Fin.val h
              change (j : ℕ) = r; omega),
           fun h ↦ Fin.ext (by
              have hval : (j : ℕ) = r := congrArg Fin.val h
              change (j : ℕ) - r = 0; omega)⟩
        by_cases hjr : j = ⟨r, hr⟩ <;> simp [hjr, mt hiff.mp]
      · simp only [hle, ↓reduceDIte]
        have hne : j ≠ ⟨r, hr⟩ := fun hc ↦ hle (by
          have hval : (j : ℕ) = r := congrArg Fin.val hc
          omega)
        simp [hne]
    · simp only [hr, ↓reduceDIte, Pi.zero_apply]
      simp [show ¬ r ≤ (j : ℕ) by omega]
  · split_ifs <;> simp [hba]

/-- Explicit Jordan-chain basis of `segmentFamilyMonodromy lengths` when all lengths are $\ge 1$. -/
noncomputable def segmentFamilyJordanChainBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lengths : ι → ℕ) (hlen : ∀ a, 1 ≤ lengths a) :
    (segmentFamilyMonodromy (k := k) lengths).JordanChainBasis ι where
  len := lengths
  head a := segmentBasisVec lengths a ⟨0, hlen a⟩
  len_pos a := hlen a
  pow_len_apply_head a := by rw [segmentFamilyMonodromy_pow_head lengths hlen a (lengths a)]; simp
  span_eq_top := by
    rw [eq_top_iff]; intro v _
    have hexp : v = ∑ p : Σ a : ι, Fin (lengths a),
        v p.1 p.2 • (segmentFamilyMonodromy (k := k) lengths ^ (p.2 : ℕ))
          (segmentBasisVec lengths p.1 ⟨0, hlen p.1⟩) := by
      ext b j; rw [Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_single (⟨b, j⟩ : Σ a : ι, Fin (lengths a))]
      · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          segmentFamilyMonodromy_pow_head lengths hlen b (j : ℕ)]; simp [j.2]
      · intro p _ hp
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          segmentFamilyMonodromy_pow_head lengths hlen p.1 (p.2 : ℕ)]
        simp only [p.2.2, ↓reduceDIte, segmentBasisVec_apply]
        by_cases hbp : b = p.1
        · subst hbp; simp [show j ≠ p.2 from fun hc ↦ hp (Sigma.ext rfl (heq_of_eq hc.symm))]
        · simp [hbp]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hexp]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]; intro g hg p
    have hval := congrFun (congrFun hg p.1) p.2
    rw [Finset.sum_apply, Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single p] at hval
    · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        segmentFamilyMonodromy_pow_head lengths hlen p.1 (p.2 : ℕ)] at hval
      simpa [p.2.2] using hval
    · intro q _ hqp
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        segmentFamilyMonodromy_pow_head lengths hlen q.1 (q.2 : ℕ)]
      simp only [q.2.2, ↓reduceDIte, segmentBasisVec_apply]
      by_cases hpq : p.1 = q.1
      · rcases p with ⟨a, i⟩; rcases q with ⟨a', i'⟩; dsimp only at hpq; subst hpq
        simp [show i ≠ i' from fun hc ↦ hqp (Sigma.ext rfl (heq_of_eq hc.symm))]
      · simp [hpq]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

@[simp, grind =] theorem segmentFamilyJordanChainBasis_len {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lengths : ι → ℕ) (hlen : ∀ a, 1 ≤ lengths a) (a : ι) :
    (segmentFamilyJordanChainBasis (k := k) lengths hlen).len a = lengths a := by
  unfold segmentFamilyJordanChainBasis; rfl

@[simp, grind =] theorem segmentFamilyJordanChainBasis_head {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lengths : ι → ℕ) (hlen : ∀ a, 1 ≤ lengths a) (a : ι) :
    (segmentFamilyJordanChainBasis (k := k) lengths hlen).head a =
      segmentBasisVec lengths a ⟨0, hlen a⟩ := by
  unfold segmentFamilyJordanChainBasis; rfl

theorem monodromyGradedDim_segmentFamilyMonodromy {ι : Type*} [Fintype ι]
    (lengths : ι → ℕ) (hlen : ∀ a, 1 ≤ lengths a) (w₀ j : ℤ) :
    monodromyGradedDim (segmentFamilyMonodromy (k := k) lengths) w₀ j =
      segmentWeightMult lengths j := by
  classical
  rw [monodromyGradedDim_eq_jordanWeightMult (segmentFamilyJordanChainBasis lengths hlen) w₀ j,
    jordanWeightMult_def, segmentWeightMult_def]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨a, i⟩, hi⟩ ↦
        ⟨⟨a, ⟨(i : ℕ), by
          have := i.2; have := segmentFamilyJordanChainBasis_len (k := k) lengths hlen a; omega⟩⟩,
         by have := segmentFamilyJordanChainBasis_len (k := k) lengths hlen a
            dsimp only at hi ⊢; omega⟩
      invFun := fun ⟨⟨a, i⟩, hi⟩ ↦
        ⟨⟨a, ⟨(i : ℕ), by
          have := i.2; have := segmentFamilyJordanChainBasis_len (k := k) lengths hlen a; omega⟩⟩,
         by have := segmentFamilyJordanChainBasis_len (k := k) lengths hlen a
            dsimp only at hi ⊢; omega⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- Exact local Weil–Deligne inverse $L$-factor of a centered segment family. -/
theorem weilDeligneInvLFactor_centeredSegmentFamilyRep {ι : Type*} [Fintype ι]
    (q_half α : kˣ) (lengths : ι → ℕ) (hlen : ∀ a, 1 ≤ lengths a) :
    Representation.weilDeligneInvLFactor ⊥
        (isWeilDeligne_centeredSegmentFamilyRep q_half α lengths).isMonodromy
        (Multiplicative.ofAdd (1 : ℤ)) =
      ∏ a : ι, (1 - Polynomial.C ((α * q_half ^ (-((lengths a : ℤ) - 1)) : kˣ) : k) *
        Polynomial.X) := by
  let e : (ι → k) ≃ₗ[k]
      Representation.unramifiedMonodromySubmodule ⊥
        (centeredSegmentFamilyRep q_half α lengths) (segmentFamilyMonodromy lengths) :=
    { toFun := fun c ↦
        ⟨fun a ↦ Pi.single (M := fun _ : Fin (lengths a) ↦ k)
            ⟨lengths a - 1, by have := hlen a; omega⟩ (c a),
          Representation.mem_unramifiedMonodromySubmodule_iff.mpr
            ⟨fun σ hσ ↦ by rw [Subgroup.mem_bot.mp hσ, map_one, one_apply_eq_self],
             funext fun a ↦ funext fun j ↦ by
               rw [segmentFamilyMonodromy_apply, specialMonodromy_apply, Pi.zero_apply]
               by_cases hj : (j : ℕ) = 0
               · simp [hj]
               · simp only [hj, ↓reduceDIte, Pi.single_apply]
                 have hne : (⟨(j : ℕ) - 1, by omega⟩ : Fin (lengths a)) ≠
                     ⟨lengths a - 1, by have := hlen a; omega⟩ := fun hc ↦ by
                   have := congrArg Fin.val hc; dsimp only at this; omega
                 simp [hne]⟩⟩
      invFun := fun v a ↦ v.1 a ⟨lengths a - 1, by have := hlen a; omega⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun a ↦ funext fun i ↦ by
        by_cases hi : i = ⟨lengths a - 1, by have := hlen a; omega⟩ <;> simp [hi]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun a ↦ funext fun i ↦ by
        by_cases hi : i = ⟨lengths a - 1, by have := hlen a; omega⟩ <;> simp [hi]
      left_inv := fun _ ↦ funext fun a ↦ by simp
      right_inv := fun v ↦ Subtype.ext <| funext fun a ↦ funext fun i ↦ by
        have hker := (mem_ker_specialMonodromy_pow_iff (lengths a) 1 (v.1 a)).mp <| by
          have hv := congrFun (Representation.mem_unramifiedMonodromySubmodule_iff.mp v.2).2 a
          simpa [LinearMap.mem_ker] using hv
        by_cases hi : i = ⟨lengths a - 1, by have := hlen a; omega⟩
        · subst hi; simp
        · have hne : (i : ℕ) ≠ lengths a - 1 := fun h ↦ hi (Fin.ext h)
          have := hlen a; simp [hi, hker i (by omega)] }
  let μ : ι → k := fun a ↦ ((α * q_half ^ (-((lengths a : ℤ) - 1)) : kˣ) : k)
  let D : End k (ι → k) :=
    { toFun := fun c a ↦ μ a * c a, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _,
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  have hcomp : ∀ c : ι → k,
      Representation.frobeniusUnramifiedEndo ⊥
        (isWeilDeligne_centeredSegmentFamilyRep q_half α lengths).isMonodromy
        (Multiplicative.ofAdd (1 : ℤ)) (e c) = e (D c) := fun c ↦ by
    apply Subtype.ext; funext a; funext i
    rw [Representation.coe_frobeniusUnramifiedEndo_apply, centeredSegmentFamilyRep_apply,
      centeredSp_apply_one]
    change weightEigenvalue q_half α ((lengths a : ℤ) - 1 - 2 * (i : ℤ)) *
        Pi.single (M := fun _ : Fin (lengths a) ↦ k)
          ⟨lengths a - 1, by have := hlen a; omega⟩ (c a) i =
      Pi.single (M := fun _ : Fin (lengths a) ↦ k)
        ⟨lengths a - 1, by have := hlen a; omega⟩ (μ a * c a) i
    by_cases hi : i = ⟨lengths a - 1, by have := hlen a; omega⟩
    · subst hi; rw [Pi.single_eq_same, Pi.single_eq_same]
      have hha := hlen a
      rw [show (lengths a : ℤ) - 1 - 2 * (((lengths a - 1 : ℕ) : ℤ)) =
        -((lengths a : ℤ) - 1) by omega, weightEigenvalue_def]
    · simp [hi]
  have hmap := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
    (θ := RingHom.id k) (θ' := RingHom.id k) e (f := D)
    (g := Representation.frobeniusUnramifiedEndo ⊥
      (isWeilDeligne_centeredSegmentFamilyRep q_half α lengths).isMonodromy
      (Multiplicative.ofAdd (1 : ℤ))) hcomp
  rw [Polynomial.map_id] at hmap
  rw [Representation.weilDeligneInvLFactor_def, hmap,
    LinearMap.projectiveCharpolyRev_eq_reverse_charpoly]
  exact (Pi.basisFun k ι).reverse_charpoly_of_apply D μ fun a ↦ by
    ext b
    classical
    rw [Pi.basisFun_apply]
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hb : b = a <;> simp [hb]

/-- Exact local Weil–Deligne inverse $L$-factor of a single centered $\mathrm{Sp}^{\circ}(n)$. -/
theorem weilDeligneInvLFactor_centeredSp (q_half α : kˣ) {n : ℕ} (hn : 1 ≤ n) :
    Representation.weilDeligneInvLFactor ⊥
        (isWeilDeligne_centeredSp q_half α n).isMonodromy
        (Multiplicative.ofAdd (1 : ℤ)) =
      1 - Polynomial.C ((α * q_half ^ (-((n : ℤ) - 1)) : kˣ) : k) * Polynomial.X := by
  let e : (centeredSp q_half α n).Equiv
      (centeredSegmentFamilyRep q_half α (fun _ : Unit ↦ n)) :=
    { toLinearEquiv :=
        { toFun := fun v _ ↦ v, invFun := fun f ↦ f (), map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      isIntertwining' := fun _ ↦ by apply LinearMap.ext; intro _; rfl }
  have he : e.toIntertwiningMap.IsWeilDeligneHom (specialMonodromy n)
      (segmentFamilyMonodromy (fun _ : Unit ↦ n)) := by
    rw [Representation.IntertwiningMap.isWeilDeligneHom_iff]
    apply LinearMap.ext; intro v; ext _ j; simp [e, segmentFamilyMonodromy_apply]
  rw [e.weilDeligneInvLFactor_eq ⊥ (isWeilDeligne_centeredSp q_half α n).isMonodromy
      (isWeilDeligne_centeredSegmentFamilyRep q_half α (fun _ : Unit ↦ n)).isMonodromy he,
    weilDeligneInvLFactor_centeredSegmentFamilyRep q_half α (fun _ : Unit ↦ n) (fun _ ↦ hn),
    Finset.univ_unique, Finset.prod_singleton]

/-- **Frobenius Weight-Monodromy Purity.** Geometric Frobenius $\rho(\Phi)$ is diagonalizable
with eigenvalues in $\{\alpha q_{1/2}^j : j \in \mathbb{Z}\}$ and every weight-$j$ Frobenius
eigenspace has dimension equal to $\dim_k \mathrm{gr}^M_{w_0 + j}(V)$. -/
def IsWeightMonodromyPure (q_half α : kˣ) (w₀ : ℤ)
    (ρ : Representation k (Multiplicative ℤ) V) (N : End k V) : Prop :=
  (⨆ j : ℤ,
      End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j) = ⊤) ∧
    ∀ j : ℤ,
      Module.finrank k
        (End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)) =
      monodromyGradedDim N w₀ j

theorem isWeightMonodromyPure_iff {q_half α : kˣ} {w₀ : ℤ}
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V} :
    IsWeightMonodromyPure q_half α w₀ ρ N ↔
      (⨆ j : ℤ,
          End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j) = ⊤) ∧
        ∀ j : ℤ,
          Module.finrank k
            (End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)) =
          monodromyGradedDim N w₀ j := by unfold IsWeightMonodromyPure; rfl

/-- Exact Frobenius weight-$j$ eigenspace dimension of `centeredSegmentFamilyRep`. -/
theorem finrank_eigenspace_centeredSegmentFamilyRep {ι : Type*} [Fintype ι] {q_half : kˣ}
    (hq : ¬ IsOfFinOrder q_half) (α : kˣ) (lengths : ι → ℕ) (j : ℤ) :
    Module.finrank k
        (End.eigenspace (centeredSegmentFamilyRep q_half α lengths (Multiplicative.ofAdd (1 : ℤ)))
          (weightEigenvalue q_half α j)) =
      segmentWeightMult lengths j := by
  classical
  let idx := {p : Σ a : ι, Fin (lengths a) // (lengths p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = j}
  have hinj := weightEigenvalue_injective hq α
  let e : End.eigenspace
        (centeredSegmentFamilyRep q_half α lengths (Multiplicative.ofAdd (1 : ℤ)))
        (weightEigenvalue q_half α j) ≃ₗ[k] (idx → k) :=
    { toFun := fun v p ↦ v.1 p.1.1 p.1.2
      invFun := fun f ↦
        ⟨fun a i ↦ if h : (lengths a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = j then f ⟨⟨a, i⟩, h⟩ else 0,
         End.mem_eigenspace_iff.mpr <| funext fun a ↦ funext fun i ↦ by
           rw [centeredSegmentFamilyRep_apply, centeredSp_apply_one, Pi.smul_apply, Pi.smul_apply,
             smul_eq_mul]; by_cases h : (lengths a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = j <;> simp [h]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext <| funext fun a ↦ funext fun i ↦ by
        by_cases h : (lengths a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = j
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hv := congrFun (congrFun (End.mem_eigenspace_iff.mp v.2) a) i
          rw [centeredSegmentFamilyRep_apply, centeredSp_apply_one, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul] at hv
          have hsub : (weightEigenvalue q_half α ((lengths a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) -
              weightEigenvalue q_half α j) * v.1 a i = 0 := by rw [sub_mul, hv, sub_self]
          exact ((mul_eq_zero.mp hsub).resolve_left
            (sub_ne_zero.mpr fun hc ↦ h (hinj hc))).symm
      right_inv := fun f ↦ funext fun ⟨⟨a, i⟩, h⟩ ↦ by simp [h] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, segmentWeightMult_def]

/-- Every centered segment family with positive lengths is weight-monodromy pure. -/
theorem isWeightMonodromyPure_centeredSegmentFamilyRep {ι : Type*} [Finite ι] {q_half : kˣ}
    (hq : ¬ IsOfFinOrder q_half) (α : kˣ) (w₀ : ℤ) (lengths : ι → ℕ)
    (hlen : ∀ a, 1 ≤ lengths a) :
    IsWeightMonodromyPure q_half α w₀
      (centeredSegmentFamilyRep q_half α lengths) (segmentFamilyMonodromy lengths) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [isWeightMonodromyPure_iff]
  refine ⟨?_, fun j ↦ by
    rw [finrank_eigenspace_centeredSegmentFamilyRep hq α lengths j,
      monodromyGradedDim_segmentFamilyMonodromy lengths hlen w₀ j]⟩
  rw [eq_top_iff]; intro v _
  have hexp : v = ∑ p : Σ a : ι, Fin (lengths a),
      v p.1 p.2 • segmentBasisVec lengths p.1 p.2 := by
    ext a i
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (⟨a, i⟩ : Σ b, Fin (lengths b))]
    · simp
    · intro q _ hq
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, segmentBasisVec_apply]
      by_cases haq : a = q.1
      · rcases q with ⟨a', i'⟩; dsimp only at haq; subst haq
        simp [show i ≠ i' from fun hc ↦ hq (Sigma.ext rfl (heq_of_eq hc.symm))]
      · simp [haq]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hexp]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ <|
    Submodule.mem_iSup_of_mem ((lengths p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ)) ?_
  rw [End.mem_eigenspace_iff]; ext b i
  rw [centeredSegmentFamilyRep_apply, centeredSp_apply_one, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, segmentBasisVec_apply]
  by_cases hb : b = p.1
  · subst hb; by_cases hi : i = p.2 <;> simp [hi]
  · simp [hb]

/-- Transport of `monodromyGradedDim` across a linear equivalence intertwining two nilpotent
endomorphisms. -/
theorem monodromyGradedDim_eq_of_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₁] {N₁ : End k V₁} {N₂ : End k V₂}
    (hN₁ : IsNilpotent N₁) (e : V₁ ≃ₗ[k] V₂) (hcomm : e.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ e.toLinearMap)
    (w₀ j : ℤ) : monodromyGradedDim N₁ w₀ j = monodromyGradedDim N₂ w₀ j := by
  obtain ⟨ι, _, ⟨c₁⟩⟩ := End.exists_jordanChainBasis hN₁
  have hpow : ∀ (r : ℕ) (v : V₁), (N₂ ^ r) (e v) = e ((N₁ ^ r) v) := fun r ↦ by
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro v; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      exact (LinearMap.congr_fun hcomm ((N₁ ^ r) v)).symm
  have hr : (fun p : Σ α, Fin (c₁.len α) ↦ (N₂ ^ (p.2 : ℕ)) (e (c₁.head p.1))) =
      (e.toLinearMap ∘ fun p : Σ α, Fin (c₁.len α) ↦ (N₁ ^ (p.2 : ℕ)) (c₁.head p.1)) :=
    funext fun p ↦ hpow (p.2 : ℕ) (c₁.head p.1)
  let c₂ : N₂.JordanChainBasis ι :=
    { len := c₁.len, head := fun α ↦ e (c₁.head α), len_pos := c₁.len_pos
      pow_len_apply_head := fun α ↦ by rw [hpow, c₁.pow_len_apply_head, map_zero]
      span_eq_top := by
        rw [hr, Set.range_comp, ← Submodule.map_span, c₁.span_eq_top]
        exact (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.surjective)
      linearIndependent := by rw [hr]; exact c₁.linearIndependent.map' e.toLinearMap e.ker }
  rw [monodromyGradedDim_eq_jordanWeightMult c₁ w₀ j,
    monodromyGradedDim_eq_jordanWeightMult c₂ w₀ j]; rfl

/-- Every centered special representation $\mathrm{Sp}^{\circ}_{q_{1/2}, \alpha}(n)$ ($n \ge 1$)
is weight-monodromy pure. -/
theorem isWeightMonodromyPure_centeredSp {q_half : kˣ} (hq : ¬ IsOfFinOrder q_half) (α : kˣ)
    (w₀ : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    IsWeightMonodromyPure q_half α w₀ (centeredSp q_half α n) (specialMonodromy n) := by
  have hpure := isWeightMonodromyPure_centeredSegmentFamilyRep hq α w₀ (fun _ : Unit ↦ n)
    (fun _ ↦ hn)
  let e : (Fin n → k) ≃ₗ[k] (∀ _ : Unit, Fin n → k) :=
    { toFun := fun v _ ↦ v, invFun := fun f ↦ f (), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [isWeightMonodromyPure_iff] at hpure ⊢
  have heig : ∀ j : ℤ,
      (End.eigenspace (centeredSp q_half α n (Multiplicative.ofAdd (1 : ℤ)))
        (weightEigenvalue q_half α j)).map e.toLinearMap =
      End.eigenspace (centeredSegmentFamilyRep q_half α (fun _ : Unit ↦ n)
        (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j) := fun j ↦ by
    ext f; simp only [Submodule.mem_map, End.mem_eigenspace_iff]
    exact ⟨fun ⟨v, hv, hvf⟩ ↦ hvf ▸ funext fun _ ↦ hv,
      fun hf ↦ ⟨f (), congrFun hf (), rfl⟩⟩
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [eq_top_iff]; intro v _
    have hv : e v ∈ ⨆ j : ℤ,
        End.eigenspace (centeredSegmentFamilyRep q_half α (fun _ : Unit ↦ n)
          (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j) := by
      rw [hpure.1]; exact Submodule.mem_top
    simp_rw [← heig] at hv; rw [← Submodule.map_iSup] at hv
    obtain ⟨u, hu, huv⟩ := hv; exact (e.injective huv) ▸ hu
  · have h1 := (e.submoduleMap (End.eigenspace
      (centeredSp q_half α n (Multiplicative.ofAdd (1 : ℤ)))
      (weightEigenvalue q_half α j))).finrank_eq
    rw [heig j] at h1
    have hcomm : e.toLinearMap ∘ₗ specialMonodromy (k := k) n =
        segmentFamilyMonodromy (k := k) (fun _ : Unit ↦ n) ∘ₗ e.toLinearMap := by
      apply LinearMap.ext; intro v; ext _ i; simp [e, segmentFamilyMonodromy_apply]
    rw [h1, hpure.2 j,
      monodromyGradedDim_eq_of_equiv (isNilpotent_specialMonodromy n) e hcomm w₀ j]

end CenteredField
end CenteredSpecialAndPurity

end PaperLib.AlgebraicGeometry.IgusaLubinTate
