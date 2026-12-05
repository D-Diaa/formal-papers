/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Combinatorics.Partition.LogAsymptotic
import PaperLib.Combinatorics.Young.DominanceKostka
import PaperLib.Combinatorics.Young.FrobeniusHookLength
import PaperLib.RepresentationTheory.SymmetricGroup.TwoRowDimensions
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Witten Zeta Function of Symmetric Groups and the Liebeck--Shalev Bound

This module defines the Witten zeta function $\zeta_{\mathfrak{S}_n}(s)$ and its nontrivial
non-sign (reduced) sum $\zeta_{\mathfrak{S}_n}^*(s)$ for the symmetric groups
$\mathfrak{S}_n = \mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$, establishes basic properties and
small-$n$ evaluations, and proves the Liebeck--Shalev asymptotic upper bound
$\zeta_{\mathfrak{S}_n}^*(s) = O(n^{-s})$ for every $s > 0$ under standard Lean axioms, together
with $\lim_{n \to \infty} \zeta_{\mathfrak{S}_n}(s) = 2$ and sharpness of the exponent $-s$.

## Main definitions

* `PaperLib.RepresentationTheory.SymmetricGroup.symmWittenZeta`: the Witten zeta function
  $\zeta_{\mathfrak{S}_n}(s) = \sum_{\lambda \vdash n} d_\lambda^{-s}$ of the symmetric group
  $\mathfrak{S}_n$, where $d_\lambda = \chi^\lambda(1) = \dim_{\mathbb{Q}} S^\lambda = f^\lambda$.
* `PaperLib.RepresentationTheory.SymmetricGroup.symmWittenZetaReduced`: the nontrivial non-sign
  sum $\zeta_{\mathfrak{S}_n}^*(s) = \sum_{\lambda \vdash n,\, \lambda \notin \{(n), (1^n)\}}
  d_\lambda^{-s}$.

## Main results

* `PaperLib.RepresentationTheory.SymmetricGroup.symmWittenZeta_nonneg`,
  `symmWittenZetaReduced_nonneg`, `symmWittenZeta_antitone`, `symmWittenZetaReduced_antitone`,
  `symmWittenZetaReduced_zero`, `symmWittenZeta_zero`, `symmWittenZetaReduced_one`,
  `symmWittenZeta_one`, `symmWittenZetaReduced_two`, `symmWittenZeta_two`,
  `symmWittenZeta_eq_two_add_reduced`, `symmWittenZetaReduced_three`,
  `symmWittenZetaReduced_four`: nonnegativity, antitone monotonicity in $s$, splitting for
  $n \ge 2$, and exact evaluations for $n \le 4$.
* `PaperLib.RepresentationTheory.SymmetricGroup.card_filter_sub_rowLen_zero_eq_le`: partition
  count bound $|\{\lambda \vdash n \mid n - \lambda_0 = k\}| \le p(k)$.
* `PaperLib.RepresentationTheory.SymmetricGroup.two_pow_div_le_spechtChar_one_of_deep`:
  exponential degree lower bound $d_\lambda \ge 2^{\lfloor n / 96 \rfloor}$ for deep partitions
  with $\lambda'_0 \le \lambda_0$ and $8\lambda_0 < 7n$ ($n \ge 96$).
* `PaperLib.RepresentationTheory.SymmetricGroup.three_mul_sqrt_le_add`,
  `exp_three_mul_sqrt_le`: completing-the-square sublinear exponential bound.
* `PaperLib.RepresentationTheory.SymmetricGroup.symmWittenZetaReduced_le_eventually`: the
  Liebeck--Shalev bound $\zeta_{\mathfrak{S}_n}^*(s) \le 2(4^s + 4) n^{-s}$ for all sufficiently
  large $n$, proved under standard Lean axioms.
* `PaperLib.RepresentationTheory.SymmetricGroup.tendsto_symmWittenZetaReduced`,
  `tendsto_symmWittenZeta`: $\lim_{n \to \infty} \zeta_{\mathfrak{S}_n}^*(s) = 0$ and
  $\lim_{n \to \infty} \zeta_{\mathfrak{S}_n}(s) = 2$ for $s > 0$.
* `PaperLib.RepresentationTheory.SymmetricGroup.sub_one_rpow_le_symmWittenZetaReduced`,
  `symmWittenZetaReduced_pos`, `rpow_lt_symmWittenZetaReduced`,
  `not_symmWittenZetaReduced_le_eventually_of_lt`: standard representation lower bound
  $\zeta_{\mathfrak{S}_n}^*(s) \ge (n - 1)^{-s} > 0$ and sharpness of the exponent $-s$.

## References

* M. W. Liebeck and A. Shalev, *Fuchsian groups, coverings of Riemann surfaces, subgroup growth,
  random quotients and random walks*, J. Algebra **276** (2004), no. 2, 552--601,
  DOI `10.1016/j.jalgebra.2003.11.006`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer-Verlag, New York (2001),
  DOI `10.1007/978-1-4757-6804-6`.
* G. H. Hardy and S. Ramanujan, *Asymptotic Formulaæ in Combinatory Analysis*, Proc. London Math.
  Soc. (2) **17** (1918), 75--115, DOI `10.1112/plms/s2-17.1.75`.

## Tags

Witten zeta function, symmetric group, Specht module, representation growth, Liebeck-Shalev bound
-/

public section

open Filter Topology
open scoped BigOperators Nat

namespace PaperLib.RepresentationTheory.SymmetricGroup

/-! ### 1. Definitions and Basic Properties -/

/-- The **Witten zeta function** $\zeta_{\mathfrak{S}_n}(s) := \sum_{\lambda \vdash n}
d_\lambda^{-s}$ of the symmetric group $\mathfrak{S}_n$, where $d_\lambda = \chi^\lambda(1) =
\dim_{\mathbb{Q}} S^\lambda = f^\lambda \ge 1$. -/
@[expose] noncomputable def symmWittenZeta (n : ℕ) (s : ℝ) : ℝ :=
  ∑ μ : n.Partition, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)

/-- The **nontrivial non-sign (reduced) Witten zeta sum**
$\zeta_{\mathfrak{S}_n}^*(s) := \sum_{\lambda \vdash n,\, \lambda \notin \{(n), (1^n)\}}
d_\lambda^{-s}$ of the symmetric group $\mathfrak{S}_n$. -/
@[expose] noncomputable def symmWittenZetaReduced (n : ℕ) (s : ℝ) : ℝ :=
  ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦
      μ ≠ Nat.Partition.indiscrete n ∧ μ ≠ TauCeti.Nat.Partition.ones n),
    (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)

section PrivateHelpers

private lemma spechtChar_one_cast_pos {n : ℕ} (μ : n.Partition) :
    (0 : ℝ) < (TauCeti.spechtChar μ 1 : ℝ) := by
  exact_mod_cast TauCeti.spechtChar_one_pos μ

private lemma one_le_spechtChar_one_cast {n : ℕ} (μ : n.Partition) :
    (1 : ℝ) ≤ (TauCeti.spechtChar μ 1 : ℝ) := by
  have hpos : 1 ≤ TauCeti.spechtChar μ 1 := TauCeti.spechtChar_one_pos μ
  exact_mod_cast hpos

private lemma spechtChar_one_rpow_pos {n : ℕ} (μ : n.Partition) (s : ℝ) :
    0 < (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) :=
  Real.rpow_pos_of_pos (spechtChar_one_cast_pos μ) (-s)

private lemma spechtChar_one_rpow_nonneg {n : ℕ} (μ : n.Partition) (s : ℝ) :
    0 ≤ (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) :=
  (spechtChar_one_rpow_pos μ s).le

private lemma spechtChar_one_eq_standardCount {n : ℕ} (μ : n.Partition) :
    (TauCeti.spechtChar μ 1 : ℝ) =
      (TauCeti.standardCount (YoungDiagram.ofPartition μ) : ℝ) := by
  rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule]
  norm_cast

private lemma rowLen_zero_ofPartition_indiscrete {n : ℕ} (hn : n ≠ 0) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
  rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts hn]
  simp

private lemma rowLen_zero_le_card {n : ℕ} (μ : n.Partition) :
    (YoungDiagram.ofPartition μ).rowLen 0 ≤ n := by
  by_contra hlt
  have hle : n + 1 ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by omega
  have hsub : Finset.image (fun j ↦ (0, j)) (Finset.range (n + 1)) ⊆
      (YoungDiagram.ofPartition μ).cells := by
    intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).2),
    Finset.card_range] at hc
  have hcard : (YoungDiagram.ofPartition μ).cells.card = n :=
    YoungDiagram.card_ofPartition μ
  omega

private lemma cells_eq_row_of_rowLen_zero_eq {n : ℕ} {D : YoungDiagram}
    (hcard : D.card = n) (hrow : D.rowLen 0 = n) :
    D.cells = Finset.image (fun j ↦ (0, j)) (Finset.range n) := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow]
    exact hj
  · rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).2),
      Finset.card_range]
    exact hcard.le

private lemma eq_indiscrete_of_rowLen_zero_eq {n : ℕ} (hn : n ≠ 0) {μ : n.Partition}
    (hrow : (YoungDiagram.ofPartition μ).rowLen 0 = n) :
    μ = Nat.Partition.indiscrete n := by
  apply YoungDiagram.ofPartition_injective
  apply YoungDiagram.ext
  have h1 := cells_eq_row_of_rowLen_zero_eq (YoungDiagram.card_ofPartition μ) hrow
  have h2 := cells_eq_row_of_rowLen_zero_eq
    (YoungDiagram.card_ofPartition (Nat.Partition.indiscrete n))
    (rowLen_zero_ofPartition_indiscrete hn)
  rw [h1, h2]

private lemma cells_eq_col_of_colLen_zero_eq {n : ℕ} {D : YoungDiagram}
    (hcard : D.card = n) (hcol : D.colLen 0 = n) :
    D.cells = Finset.image (fun i ↦ (i, 0)) (Finset.range n) := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hcol]
    exact hi
  · rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_range]
    exact hcard.le

private lemma conjugate_indiscrete (n : ℕ) :
    (Nat.Partition.indiscrete n).conjugate = TauCeti.Nat.Partition.ones n := by
  by_cases hn : n = 0
  · subst hn
    exact Subsingleton.elim _ _
  · apply YoungDiagram.ofPartition_injective
    rw [YoungDiagram.ofPartition_conjugate]
    have hcard_t : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).transpose.card = n := by
      rw [YoungDiagram.card_transpose, YoungDiagram.card_ofPartition]
    have hcol_t :
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).transpose.colLen 0 = n := by
      rw [YoungDiagram.colLen_transpose, rowLen_zero_ofPartition_indiscrete hn]
    have hcol_ones : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).colLen 0 = n := by
      rw [YoungDiagram.colLen_ofPartition, TauCeti.Nat.Partition.ones_parts]
      have hfilt : Multiset.filter (fun x : ℕ ↦ 0 < x) (Multiset.replicate n 1) =
          Multiset.replicate n 1 := by
        rw [Multiset.filter_eq_self]
        intro a ha
        rw [Multiset.mem_replicate] at ha
        omega
      rw [hfilt, Multiset.card_replicate]
    have h1 := cells_eq_col_of_colLen_zero_eq hcard_t hcol_t
    have h2 := cells_eq_col_of_colLen_zero_eq
      (YoungDiagram.card_ofPartition (TauCeti.Nat.Partition.ones n)) hcol_ones
    apply YoungDiagram.ext
    rw [h1, h2]

private lemma conjugate_ones (n : ℕ) :
    (TauCeti.Nat.Partition.ones n).conjugate = Nat.Partition.indiscrete n := by
  rw [← conjugate_indiscrete, Nat.Partition.conjugate_conjugate]

private lemma indiscrete_ne_ones {n : ℕ} (hn : 2 ≤ n) :
    Nat.Partition.indiscrete n ≠ TauCeti.Nat.Partition.ones n := by
  intro h
  have hp := congr_arg Nat.Partition.parts h
  rw [Nat.Partition.indiscrete_parts (by omega), TauCeti.Nat.Partition.ones_parts] at hp
  have hmem : n ∈ Multiset.replicate n 1 := hp ▸ Multiset.mem_singleton_self n
  rw [Multiset.mem_replicate] at hmem
  omega

private lemma spechtChar_indiscrete_one (n : ℕ) :
    TauCeti.spechtChar (Nat.Partition.indiscrete n) 1 = 1 :=
  TauCeti.spechtChar_indiscrete n 1

private lemma spechtChar_ones_one (n : ℕ) :
    TauCeti.spechtChar (TauCeti.Nat.Partition.ones n) 1 = 1 := by
  rw [TauCeti.spechtChar_ones]
  simp

private lemma spechtChar_twoRow_one {n h : ℕ} (hh : 2 * h ≤ n) :
    TauCeti.spechtChar (Nat.Partition.twoRow n h hh) 1 =
      ((n.choose h - if h = 0 then 0 else n.choose (h - 1) : ℕ) : ℤ) := by
  rw [TauCeti.spechtChar_one, Nat.Partition.finrank_spechtModule_twoRow hh]

private lemma sort_replicate_one (n : ℕ) :
    (Multiset.replicate n (1 : ℕ)).sort (· ≥ ·) = List.replicate n 1 := by
  rw [← Multiset.coe_replicate]
  exact List.mergeSort_eq_self _ (List.pairwise_replicate.mpr (Or.inr le_rfl))

private lemma sort_two_one_one :
    ({2, 1, 1} : Multiset ℕ).sort (· ≥ ·) = [2, 1, 1] := by
  have hcoe : ({2, 1, 1} : Multiset ℕ) = (([2, 1, 1] : List ℕ) : Multiset ℕ) := rfl
  rw [hcoe]
  exact List.mergeSort_eq_self _ (by simp)

private lemma sort_three_one :
    ({3, 1} : Multiset ℕ).sort (· ≥ ·) = [3, 1] := by
  have hcoe : ({3, 1} : Multiset ℕ) = (([3, 1] : List ℕ) : Multiset ℕ) := rfl
  rw [hcoe]
  exact List.mergeSort_eq_self _ (by simp)

private lemma partition_eq_indiscrete_of_mem {n : ℕ} (hn : n ≠ 0) {μ : Nat.Partition n}
    (hmem : n ∈ μ.parts) : μ = Nat.Partition.indiscrete n := by
  ext
  rw [Nat.Partition.indiscrete_parts hn]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  have hsum : s.sum = 0 := by have := μ.parts_sum; rw [hs, Multiset.sum_cons] at this; omega
  have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
    (μ.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)).ne' (Multiset.sum_eq_zero_iff.mp hsum x hx)
  rw [hs, hs0]; rfl

private lemma partition_eq_ones_of_forall_eq_one {n : ℕ} {μ : Nat.Partition n}
    (hones : ∀ x ∈ μ.parts, x = 1) : μ = TauCeti.Nat.Partition.ones n := by
  ext
  rw [TauCeti.Nat.Partition.ones_parts]
  have hrep := Multiset.eq_replicate_card.mpr hones
  have hcard : μ.parts.card = n := by
    have hs := congr_arg Multiset.sum hrep
    rw [μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    exact hs.symm
  rw [hrep, hcard]

private lemma partition_twoRow_one_of_mem {n : ℕ} (hn : 3 ≤ n) {μ : Nat.Partition n}
    (hmem : n - 1 ∈ μ.parts) : μ = Nat.Partition.twoRow n 1 (by omega) := by
  ext
  have h1 : (0 : ℕ) < 1 := Nat.zero_lt_one
  rw [Nat.Partition.twoRow_parts n 1 (by omega)]
  simp only [h1, ↓reduceIte]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  have hsum : s.sum = 1 := by have := μ.parts_sum; rw [hs, Multiset.sum_cons] at this; omega
  have hones : ∀ x ∈ s, x = 1 := fun x hx ↦ by
    have hxpos := μ.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
    have hxle := Multiset.single_le_sum (fun y _ ↦ Nat.zero_le y) x hx
    omega
  have hrep := Multiset.eq_replicate_card.mpr hones
  have hcard : s.card = 1 := by
    have hs' := congr_arg Multiset.sum hrep
    rw [hsum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs'
    exact hs'.symm
  rw [hs, hrep, hcard]; rfl

private lemma partition_two_cases (μ : Nat.Partition 2) :
    μ = Nat.Partition.indiscrete 2 ∨ μ = TauCeti.Nat.Partition.ones 2 := by
  by_cases h2 : 2 ∈ μ.parts
  · exact Or.inl (partition_eq_indiscrete_of_mem (by decide) h2)
  · refine Or.inr (partition_eq_ones_of_forall_eq_one fun x hx ↦ ?_)
    have hxpos := μ.parts_pos hx
    have hxle := Multiset.single_le_sum (fun y _ ↦ Nat.zero_le y) x hx
    rw [μ.parts_sum] at hxle
    have hxne : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
    omega

private lemma partition_three_cases (μ : Nat.Partition 3) :
    μ = Nat.Partition.indiscrete 3 ∨
      μ = Nat.Partition.twoRow 3 1 (by omega) ∨
      μ = TauCeti.Nat.Partition.ones 3 := by
  by_cases h3 : 3 ∈ μ.parts
  · exact Or.inl (partition_eq_indiscrete_of_mem (by decide) h3)
  · by_cases h2 : 2 ∈ μ.parts
    · exact Or.inr (Or.inl (partition_twoRow_one_of_mem (by decide) h2))
    · refine Or.inr (Or.inr (partition_eq_ones_of_forall_eq_one fun x hx ↦ ?_))
      have hxpos := μ.parts_pos hx
      have hxle := Multiset.single_le_sum (fun y _ ↦ Nat.zero_le y) x hx
      rw [μ.parts_sum] at hxle
      have hx2 : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
      have hx3 : x ≠ 3 := fun h ↦ h3 (h ▸ hx)
      omega

private lemma partition_four_cases (μ : Nat.Partition 4) :
    μ = Nat.Partition.indiscrete 4 ∨
      μ = Nat.Partition.twoRow 4 1 (by omega) ∨
      μ = Nat.Partition.twoRow 4 2 (by omega) ∨
      μ = (Nat.Partition.twoRow 4 1 (by omega)).conjugate ∨
      μ = TauCeti.Nat.Partition.ones 4 := by
  by_cases h4 : 4 ∈ μ.parts
  · exact Or.inl (partition_eq_indiscrete_of_mem (by decide) h4)
  · by_cases h3 : 3 ∈ μ.parts
    · exact Or.inr (Or.inl (partition_twoRow_one_of_mem (by decide) h3))
    · by_cases h2 : 2 ∈ μ.parts
      · obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2
        have hsum : s.sum = 2 := by
          have := μ.parts_sum; rw [hs, Multiset.sum_cons] at this; omega
        by_cases h2s : 2 ∈ s
        · right; right; left; ext
          rw [Nat.Partition.twoRow_parts 4 2 (by omega)]
          simp only [Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
          obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h2s
          have htsum : t.sum = 0 := by have := hsum; rw [ht, Multiset.sum_cons] at this; omega
          have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
            (μ.parts_pos (hs ▸ Multiset.mem_cons_of_mem (ht ▸ Multiset.mem_cons_of_mem hx))).ne'
              (Multiset.sum_eq_zero_iff.mp htsum x hx)
          rw [hs, ht, ht0]; rfl
        · right; right; right; left
          have hones : ∀ x ∈ s, x = 1 := fun x hx ↦ by
            have hxpos := μ.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
            have hxle := Multiset.single_le_sum (fun y _ ↦ Nat.zero_le y) x hx
            have hx2 : x ≠ 2 := fun h ↦ h2s (h ▸ hx)
            omega
          have hrep := Multiset.eq_replicate_card.mpr hones
          have hcard : s.card = 2 := by
            have hs' := congr_arg Multiset.sum hrep
            rw [hsum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs'
            exact hs'.symm
          have hμ_parts : μ.parts = {2, 1, 1} := by rw [hs, hrep, hcard]; rfl
          apply YoungDiagram.ofPartition_injective
          rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.ext_iff, Finset.ext_iff]
          intro ⟨i, j⟩
          rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
          dsimp only [Prod.swap]
          rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
            YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
            hμ_parts, Nat.Partition.twoRow_parts 4 1 (by omega)]
          simp only [Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
          rw [sort_two_one_one, sort_three_one]
          rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
              Option.getD_none] <;> omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr (partition_eq_ones_of_forall_eq_one fun x hx ↦ ?_))))
        have hxpos := μ.parts_pos hx
        have hxle := Multiset.single_le_sum (fun y _ ↦ Nat.zero_le y) x hx
        rw [μ.parts_sum] at hxle
        have hx2 : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
        have hx3 : x ≠ 3 := fun h ↦ h3 (h ▸ hx)
        have hx4 : x ≠ 4 := fun h ↦ h4 (h ▸ hx)
        omega

end PrivateHelpers

/-- Nonnegativity of `symmWittenZeta n s` for all `n : ℕ` and `s : ℝ`. -/
theorem symmWittenZeta_nonneg (n : ℕ) (s : ℝ) : 0 ≤ symmWittenZeta n s :=
  Finset.sum_nonneg fun μ _ ↦ spechtChar_one_rpow_nonneg μ s

/-- Nonnegativity of `symmWittenZetaReduced n s` for all `n : ℕ` and `s : ℝ`. -/
theorem symmWittenZetaReduced_nonneg (n : ℕ) (s : ℝ) : 0 ≤ symmWittenZetaReduced n s :=
  Finset.sum_nonneg fun μ _ ↦ spechtChar_one_rpow_nonneg μ s

/-- `symmWittenZeta n` is antitone in the real exponent `s`. -/
theorem symmWittenZeta_antitone (n : ℕ) : Antitone (symmWittenZeta n) := by
  intro s₁ s₂ hs
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  exact Real.rpow_le_rpow_of_exponent_le (one_le_spechtChar_one_cast μ) (neg_le_neg hs)

/-- `symmWittenZetaReduced n` is antitone in the real exponent `s`. -/
theorem symmWittenZetaReduced_antitone (n : ℕ) : Antitone (symmWittenZetaReduced n) := by
  intro s₁ s₂ hs
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  exact Real.rpow_le_rpow_of_exponent_le (one_le_spechtChar_one_cast μ) (neg_le_neg hs)

/-- For `n = 0`, `symmWittenZetaReduced 0 s = 0`. -/
theorem symmWittenZetaReduced_zero (s : ℝ) : symmWittenZetaReduced 0 s = 0 := by
  dsimp only [symmWittenZetaReduced]
  rw [Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ h.1 (Subsingleton.elim _ _), Finset.sum_empty]

/-- For `n = 0`, `symmWittenZeta 0 s = 1`. -/
theorem symmWittenZeta_zero (s : ℝ) : symmWittenZeta 0 s = 1 := by
  dsimp only [symmWittenZeta]
  rw [show (Finset.univ : Finset (Nat.Partition 0)) =
      {Nat.Partition.indiscrete 0} from Finset.ext fun _ ↦
      ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ ↦ Finset.mem_univ _⟩,
    Finset.sum_singleton, spechtChar_indiscrete_one 0, Int.cast_one, Real.one_rpow]

/-- For `n = 1`, `symmWittenZetaReduced 1 s = 0`. -/
theorem symmWittenZetaReduced_one (s : ℝ) : symmWittenZetaReduced 1 s = 0 := by
  dsimp only [symmWittenZetaReduced]
  rw [Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ h.1 (Subsingleton.elim _ _), Finset.sum_empty]

/-- For `n = 1`, `symmWittenZeta 1 s = 1`. -/
theorem symmWittenZeta_one (s : ℝ) : symmWittenZeta 1 s = 1 := by
  dsimp only [symmWittenZeta]
  rw [show (Finset.univ : Finset (Nat.Partition 1)) =
      {Nat.Partition.indiscrete 1} from Finset.ext fun _ ↦
      ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ ↦ Finset.mem_univ _⟩,
    Finset.sum_singleton, spechtChar_indiscrete_one 1, Int.cast_one, Real.one_rpow]

/-- For every `n ≥ 2`, `symmWittenZeta n s = 2 + symmWittenZetaReduced n s`. -/
theorem symmWittenZeta_eq_two_add_reduced {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    symmWittenZeta n s = 2 + symmWittenZetaReduced n s := by
  dsimp only [symmWittenZeta, symmWittenZetaReduced]
  have hne : Nat.Partition.indiscrete n ≠ TauCeti.Nat.Partition.ones n :=
    indiscrete_ne_ones hn
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (n.Partition))
    (fun μ : n.Partition ↦ μ ≠ Nat.Partition.indiscrete n ∧ μ ≠ TauCeti.Nat.Partition.ones n)
    (fun μ : n.Partition ↦ (TauCeti.spechtChar μ 1 : ℝ) ^ (-s))
  have htwo : Finset.univ.filter (fun μ : n.Partition ↦
      ¬(μ ≠ Nat.Partition.indiscrete n ∧ μ ≠ TauCeti.Nat.Partition.ones n)) =
      {Nat.Partition.indiscrete n, TauCeti.Nat.Partition.ones n} := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [← hsplit, htwo, Finset.sum_pair hne, spechtChar_indiscrete_one, spechtChar_ones_one,
    Int.cast_one, Real.one_rpow]
  ring

/-- For `n = 2`, `symmWittenZetaReduced 2 s = 0`. -/
theorem symmWittenZetaReduced_two (s : ℝ) : symmWittenZetaReduced 2 s = 0 := by
  dsimp only [symmWittenZetaReduced]
  have hempty : Finset.univ.filter (fun μ : Nat.Partition 2 ↦
      μ ≠ Nat.Partition.indiscrete 2 ∧ μ ≠ TauCeti.Nat.Partition.ones 2) = ∅ := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro ⟨h1, h2⟩
    rcases partition_two_cases μ with rfl | rfl <;> contradiction
  rw [hempty, Finset.sum_empty]

/-- For `n = 2`, `symmWittenZeta 2 s = 2`. -/
theorem symmWittenZeta_two (s : ℝ) : symmWittenZeta 2 s = 2 := by
  rw [symmWittenZeta_eq_two_add_reduced (by omega), symmWittenZetaReduced_two, add_zero]

/-- For `n = 3`, `symmWittenZetaReduced 3 s = 2 ^ (-s)`. -/
theorem symmWittenZetaReduced_three (s : ℝ) : symmWittenZetaReduced 3 s = (2 : ℝ) ^ (-s) := by
  dsimp only [symmWittenZetaReduced]
  let p₂ := Nat.Partition.twoRow 3 1 (by omega)
  have hne1 : p₂ ≠ Nat.Partition.indiscrete 3 := by
    intro h
    have hr := congr_arg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h
    rw [YoungDiagram.rowLen_ofPartition_twoRow_zero, rowLen_zero_ofPartition_indiscrete (by decide)]
      at hr
    omega
  have hne2 : p₂ ≠ TauCeti.Nat.Partition.ones 3 := by
    intro h
    have hp := congr_arg Nat.Partition.parts h
    rw [Nat.Partition.twoRow_parts 3 1 (by omega), TauCeti.Nat.Partition.ones_parts] at hp
    simp only [Nat.reduceLT, ↓reduceIte, Nat.reduceSub] at hp
    have hmem : 2 ∈ Multiset.replicate 3 1 := hp ▸ (by simp)
    rw [Multiset.mem_replicate] at hmem
    omega
  have hfilt : Finset.univ.filter (fun μ : Nat.Partition 3 ↦
      μ ≠ Nat.Partition.indiscrete 3 ∧ μ ≠ TauCeti.Nat.Partition.ones 3) = {p₂} := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨h1, h2⟩
      rcases partition_three_cases μ with rfl | rfl | rfl
      · exact (h1 rfl).elim
      · rfl
      · exact (h2 rfl).elim
    · rintro rfl
      exact ⟨hne1, hne2⟩
  rw [hfilt, Finset.sum_singleton, spechtChar_twoRow_one]
  norm_num

/-- For `n = 4`, `symmWittenZetaReduced 4 s = 2 * 3 ^ (-s) + 2 ^ (-s)`. -/
theorem symmWittenZetaReduced_four (s : ℝ) :
    symmWittenZetaReduced 4 s = 2 * (3 : ℝ) ^ (-s) + (2 : ℝ) ^ (-s) := by
  dsimp only [symmWittenZetaReduced]
  let p₃₁ := Nat.Partition.twoRow 4 1 (by omega)
  let p₂₂ := Nat.Partition.twoRow 4 2 (by omega)
  let p₂₁₁ := p₃₁.conjugate
  have hp₃₁_row : (YoungDiagram.ofPartition p₃₁).rowLen 0 = 3 :=
    YoungDiagram.rowLen_ofPartition_twoRow_zero 4 1 (by omega)
  have hp₂₂_row : (YoungDiagram.ofPartition p₂₂).rowLen 0 = 2 :=
    YoungDiagram.rowLen_ofPartition_twoRow_zero 4 2 (by omega)
  have hp₂₂_row1 : (YoungDiagram.ofPartition p₂₂).rowLen 1 = 2 :=
    YoungDiagram.rowLen_ofPartition_twoRow_one 4 2 (by omega)
  have hp₂₁₁_row : (YoungDiagram.ofPartition p₂₁₁).rowLen 0 = 2 := by
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
      YoungDiagram.colLen_ofPartition, Nat.Partition.twoRow_parts 4 1 (by omega)]
    decide
  have hp₂₁₁_row1 : (YoungDiagram.ofPartition p₂₁₁).rowLen 1 = 1 := by
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
      YoungDiagram.colLen_ofPartition, Nat.Partition.twoRow_parts 4 1 (by omega)]
    decide
  have hones_row : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 4)).rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts, sort_replicate_one 4]
    rfl
  have hind_row : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 4)).rowLen 0 = 4 :=
    rowLen_zero_ofPartition_indiscrete (by decide)
  have h12 : p₃₁ ≠ p₂₂ := fun h ↦ by
    have hr := congr_arg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h
    omega
  have h13 : p₃₁ ≠ p₂₁₁ := fun h ↦ by
    have hr := congr_arg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h
    omega
  have h23 : p₂₂ ≠ p₂₁₁ := fun h ↦ by
    have hr := congr_arg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 1) h
    omega
  have hfilt : Finset.univ.filter (fun μ : Nat.Partition 4 ↦
      μ ≠ Nat.Partition.indiscrete 4 ∧ μ ≠ TauCeti.Nat.Partition.ones 4) =
      {p₃₁, p₂₂, p₂₁₁} := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro ⟨h1, h2⟩
      rcases partition_four_cases μ with rfl | rfl | rfl | rfl | rfl
      · exact (h1 rfl).elim
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · exact (h2 rfl).elim
    · rintro (rfl | rfl | rfl) <;>
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        have hr := congr_arg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h <;>
        omega
  rw [hfilt, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  have hd1 : TauCeti.spechtChar p₃₁ 1 = 3 := by
    rw [spechtChar_twoRow_one]; norm_num
  have hd2 : TauCeti.spechtChar p₂₂ 1 = 2 := by
    rw [spechtChar_twoRow_one]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub]
    decide
  have hd3 : TauCeti.spechtChar p₂₁₁ 1 = 3 := by
    dsimp only [p₂₁₁]
    rw [TauCeti.spechtChar_conjugate]
    simp [hd1]
  rw [hd1, hd2, hd3]
  norm_num
  ring

/-! ### 2. Combinatorial and Analytic Estimates -/

/-- Partition count bound by first-row deficit: for `k ≤ n`,
$|\{\lambda \vdash n \mid n - \lambda_0 = k\}| \le p(k)$. -/
theorem card_filter_sub_rowLen_zero_eq_le {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun μ : Nat.Partition n ↦
      n - (YoungDiagram.ofPartition μ).rowLen 0 = k)).card ≤
      Fintype.card (Nat.Partition k) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hk0 : k = 0 := by omega
    subst hk0
    calc
      (Finset.univ.filter (fun μ : Nat.Partition 0 ↦
          0 - (YoungDiagram.ofPartition μ).rowLen 0 = 0)).card
        ≤ (Finset.univ : Finset (Nat.Partition 0)).card := Finset.card_filter_le _ _
      _ = Fintype.card (Nat.Partition 0) := Finset.card_univ
  · rcases eq_or_lt_of_le hk with hkn_eq | hkn
    · subst k
      have hempty : Finset.univ.filter (fun μ : Nat.Partition n ↦
          n - (YoungDiagram.ofPartition μ).rowLen 0 = n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro μ _ hdiff
        have hr_le := rowLen_zero_le_card μ
        have hr0 : (YoungDiagram.ofPartition μ).rowLen 0 = 0 := by omega
        have hcard0 : (YoungDiagram.ofPartition μ).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rw [YoungDiagram.mem_cells] at hc
          have h00 : (0, 0) ∈ YoungDiagram.ofPartition μ :=
            (YoungDiagram.ofPartition μ).up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc
          rw [YoungDiagram.mem_iff_lt_rowLen, hr0] at h00
          exact Nat.not_lt_zero 0 h00
        rw [YoungDiagram.card_ofPartition] at hcard0
        exact hn0 hcard0
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hmem_part : ∀ μ : Nat.Partition n,
          n - (YoungDiagram.ofPartition μ).rowLen 0 = k → (n - k) ∈ μ.parts := by
        intro μ hdiff
        have hr_le := rowLen_zero_le_card μ
        have hr_eq : (YoungDiagram.ofPartition μ).rowLen 0 = n - k := by omega
        have hsorted := YoungDiagram.rowLen_ofPartition μ 0
        have hne : μ.parts.sort (· ≥ ·) ≠ [] := by
          intro hem
          rw [hem] at hsorted
          simp only [List.getD_nil] at hsorted
          omega
        have hget : (μ.parts.sort (· ≥ ·)).getD 0 0 ∈ μ.parts.sort (· ≥ ·) := by
          cases hL : μ.parts.sort (· ≥ ·) with
          | nil => exact (hne hL).elim
          | cons a tl => simp
        rw [← hsorted, hr_eq] at hget
        exact (Multiset.mem_sort (· ≥ ·)).mp hget
      let S := Finset.univ.filter (fun μ : Nat.Partition n ↦
        n - (YoungDiagram.ofPartition μ).rowLen 0 = k)
      let f : Nat.Partition n → Nat.Partition k := fun μ ↦
        if h : n - (YoungDiagram.ofPartition μ).rowLen 0 = k then
          { parts := μ.parts.erase (n - k)
            parts_pos := fun hx ↦ μ.parts_pos (Multiset.mem_of_mem_erase hx)
            parts_sum := by
              have hmem := hmem_part μ h
              have hadd := Multiset.sum_erase hmem
              have := μ.parts_sum
              omega }
        else Nat.Partition.indiscrete k
      have hinj : Set.InjOn f S := by
        intro μ₁ hμ₁ μ₂ hμ₂ hfeq
        have h1 : n - (YoungDiagram.ofPartition μ₁).rowLen 0 = k :=
          (Finset.mem_filter.mp hμ₁).2
        have h2 : n - (YoungDiagram.ofPartition μ₂).rowLen 0 = k :=
          (Finset.mem_filter.mp hμ₂).2
        have hparts : μ₁.parts.erase (n - k) = μ₂.parts.erase (n - k) := by
          have hp := congr_arg Nat.Partition.parts hfeq
          simpa only [f, h1, h2, ↓reduceDIte] using hp
        apply Nat.Partition.ext
        rw [← Multiset.cons_erase (hmem_part μ₁ h1),
          ← Multiset.cons_erase (hmem_part μ₂ h2), hparts]
      have hcard_le : S.card ≤ (Finset.univ : Finset (Nat.Partition k)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
      simpa only [Finset.card_univ] using hcard_le

/-- Exponential dimension lower bound for deep partitions: for `n ≥ 96` and `μ : n.Partition`
satisfying `λ'_0 ≤ λ_0` and `8 * λ_0 < 7 * n`, one has `2 ^ (n / 96) ≤ d_μ`. -/
theorem two_pow_div_le_spechtChar_one_of_deep {n : ℕ} (hn : 96 ≤ n) (μ : n.Partition)
    (hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0)
    (hrow : 8 * (YoungDiagram.ofPartition μ).rowLen 0 < 7 * n) :
    (2 : ℝ) ^ (n / 96) ≤ (TauCeti.spechtChar μ 1 : ℝ) := by
  set D := YoungDiagram.ofPartition μ
  set r0 := D.rowLen 0
  set k' := n / 96
  have hk'_pos : 1 ≤ k' := by omega
  have h96k' : 96 * k' ≤ n := Nat.mul_div_le n 96
  rw [spechtChar_one_eq_standardCount]
  by_cases hsmall : 12 * r0 ≤ n
  · have hc_small : 12 * D.colLen 0 ≤ D.card := by rw [YoungDiagram.card_ofPartition]; omega
    have hr_small : 12 * D.rowLen 0 ≤ D.card := by rw [YoungDiagram.card_ofPartition]; exact hsmall
    have hpow := YoungDiagram.standardCount_ge_two_pow_of_small_edges D hr_small hc_small
    rw [YoungDiagram.card_ofPartition] at hpow
    have hk'_le_n : k' ≤ n := Nat.div_le_self n 96
    calc (2 : ℝ) ^ k' ≤ (2 : ℝ) ^ n := by gcongr; norm_num
      _ ≤ (TauCeti.standardCount D : ℝ) := hpow
  · set m := r0 + k'
    have hm_le_n : m ≤ n := by omega
    have hD_card : D.card = n := YoungDiagram.card_ofPartition μ
    obtain ⟨ν, hν_le, hν_card, hν_row⟩ :=
      YoungDiagram.exists_le_card_eq_rowLen_zero_eq (μ := D) (Nat.le_add_right r0 k')
        (hD_card ▸ hm_le_n)
    have hmono : (TauCeti.standardCount ν : ℝ) ≤ (TauCeti.standardCount D : ℝ) := by
      exact_mod_cast YoungDiagram.standardCount_mono hν_le
    have hshal := YoungDiagram.standardCount_ge_pow_of_sub_rowLen_le ν
      (by rw [hν_card, hν_row]; omega) (by rw [hν_card, hν_row]; omega)
    rw [show ν.card - ν.rowLen 0 = k' by rw [hν_card, hν_row]; omega] at hshal
    have htwo_le : (2 : ℝ) ≤ (ν.card : ℝ) / (4 * (k' : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h8k' : 8 * k' ≤ ν.card := by rw [hν_card]; omega
      rw [show (2 : ℝ) * (4 * (k' : ℝ)) = ((8 * k' : ℕ) : ℝ) by push_cast; ring]
      exact_mod_cast h8k'
    calc (2 : ℝ) ^ k' ≤ ((ν.card : ℝ) / (4 * (k' : ℝ))) ^ k' := by gcongr
      _ ≤ (TauCeti.standardCount ν : ℝ) := hshal
      _ ≤ (TauCeti.standardCount D : ℝ) := hmono

/-- Completing-the-square linear upper bound for `3 * √x`: for `a > 0` and `x ≥ 0`,
`3 * √x ≤ a * x + 9 / (4 * a)`. -/
theorem three_mul_sqrt_le_add {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    3 * Real.sqrt x ≤ a * x + 9 / (4 * a) := by
  have hsq : 0 ≤ a * (Real.sqrt x - 3 / (2 * a)) ^ 2 :=
    mul_nonneg ha.le (sq_nonneg _)
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hexp : a * (Real.sqrt x - 3 / (2 * a)) ^ 2 =
      a * x - 3 * Real.sqrt x + 9 / (4 * a) := by
    calc
      a * (Real.sqrt x - 3 / (2 * a)) ^ 2
        = a * (Real.sqrt x) ^ 2 - 3 * Real.sqrt x + 9 / (4 * a) := by
          field_simp [ha.ne']
          ring
      _ = a * x - 3 * Real.sqrt x + 9 / (4 * a) := by rw [hs]
  linarith

/-- Sublinear exponential bound: for `a > 0` and `x ≥ 0`,
`exp (3 * √x) ≤ exp (9 / (4 * a)) * exp (a * x)`. -/
theorem exp_three_mul_sqrt_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    Real.exp (3 * Real.sqrt x) ≤ Real.exp (9 / (4 * a)) * Real.exp (a * x) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith [three_mul_sqrt_le_add ha hx]

/-! ### 3. The Liebeck--Shalev Bound and Consequences -/

section LiebeckShalevHelpers

private lemma partition_card_le_exp_three_sqrt (m : ℕ) :
    (Fintype.card (Nat.Partition m) : ℝ) ≤ Real.exp (3 * Real.sqrt m) := by
  have hpi : Real.pi * Real.sqrt (2 * (m : ℝ) / 3) ≤ 3 * Real.sqrt m := by
    have hmul : 2 * (m : ℝ) / 3 = (2 / 3 : ℝ) * (m : ℝ) := by ring
    rw [hmul, Real.sqrt_mul (by norm_num)]
    have hcoeff : Real.pi * Real.sqrt (2 / 3 : ℝ) ≤ 3 := by
      have hsq : (Real.pi * Real.sqrt (2 / 3 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hpi_le : Real.pi ≤ 3.15 := le_of_lt Real.pi_lt_d2
        have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
        nlinarith
      exact le_of_sq_le_sq hsq (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    nlinarith
  exact (Nat.Partition.card_partition_le_exp m).trans (Real.exp_le_exp.mpr hpi)

private lemma nat_sqrt_le_div_eight {n : ℕ} (hn : 64 ≤ n) : Nat.sqrt n ≤ n / 8 := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hle : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
  by_contra hlt
  have h1 : n < 8 * Nat.sqrt n := by omega
  have h2 : 8 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  nlinarith

private lemma sum_A1_le {n : ℕ} (hn : 96 ≤ n) {s : ℝ} (hs : 0 < s)
    (A : Finset (Nat.Partition n)) :
    ∑ μ ∈ A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = 1),
      (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (4 : ℝ) ^ s * (n : ℝ) ^ (-s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let A₁ := A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = 1)
  have hterm : ∀ μ ∈ A₁, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (4 : ℝ) ^ s * (n : ℝ) ^ (-s) := by
    intro μ hμ
    have hk1 : n - (YoungDiagram.ofPartition μ).rowLen 0 = 1 := (Finset.mem_filter.mp hμ).2
    have hcard_D : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
    have hshal := YoungDiagram.standardCount_ge_pow_of_sub_rowLen_le
      (YoungDiagram.ofPartition μ) (by rw [hcard_D]; omega) (by rw [hcard_D]; omega)
    rw [hcard_D, hk1, pow_one, ← spechtChar_one_eq_standardCount,
      Nat.cast_one, mul_one] at hshal
    have hpow : (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ ((n : ℝ) / 4) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hshal (neg_nonpos.mpr hs.le)
    have hrew : ((n : ℝ) / 4) ^ (-s) = (4 : ℝ) ^ s * (n : ℝ) ^ (-s) := by
      rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
    exact hpow.trans_eq hrew
  have hcard_le : A₁.card ≤ 1 := by
    have hsub : A₁ ⊆ Finset.univ.filter (fun μ : Nat.Partition n ↦
        n - (YoungDiagram.ofPartition μ).rowLen 0 = 1) := by
      intro μ hμ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hμ).2⟩
    have h1 := (Finset.card_le_card hsub).trans (card_filter_sub_rowLen_zero_eq_le (by omega))
    have hp1 : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique
    omega
  calc
    ∑ μ ∈ A₁, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)
      ≤ ∑ _μ ∈ A₁, (4 : ℝ) ^ s * (n : ℝ) ^ (-s) := Finset.sum_le_sum hterm
    _ = (A₁.card : ℝ) * ((4 : ℝ) ^ s * (n : ℝ) ^ (-s)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * ((4 : ℝ) ^ s * (n : ℝ) ^ (-s)) := by
      gcongr
      exact_mod_cast hcard_le
    _ = (4 : ℝ) ^ s * (n : ℝ) ^ (-s) := one_mul _

private lemma sum_fiber_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (A : Finset (Nat.Partition n)) {k : ℕ} (hk2 : 2 ≤ k) (hk8 : k ≤ n / 8) :
    ∑ μ ∈ A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = k),
      (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤
      Real.exp (9 / (2 * s * Real.log 2)) *
        (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ μ ∈ A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = k),
      (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (4 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := by
    intro μ hμ
    have hk_eq : n - (YoungDiagram.ofPartition μ).rowLen 0 = k := (Finset.mem_filter.mp hμ).2
    have hcard_D : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
    have hshal := YoungDiagram.standardCount_ge_pow_of_sub_rowLen_le
      (YoungDiagram.ofPartition μ) (by rw [hcard_D]; omega) (by rw [hcard_D]; omega)
    rw [hcard_D, hk_eq, ← spechtChar_one_eq_standardCount] at hshal
    have hbase_pos : 0 < (n : ℝ) / (4 * (k : ℝ)) := by positivity
    have hpow1 := Real.rpow_le_rpow_of_nonpos (by positivity) hshal (neg_nonpos.mpr hs.le)
    have hpow2 : (((n : ℝ) / (4 * (k : ℝ))) ^ k) ^ (-s) =
        (4 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := by
      rw [← Real.rpow_natCast ((n : ℝ) / (4 * (k : ℝ))) k, ← Real.rpow_mul hbase_pos.le,
        show (k : ℝ) * (-s) = -((k : ℝ) * s) by ring,
        Real.rpow_neg hbase_pos.le, ← Real.inv_rpow hbase_pos.le, inv_div]
    exact hpow1.trans_eq hpow2
  have hcard_le : (A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = k)).card ≤
      Fintype.card (Nat.Partition k) := by
    have hsub : A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = k) ⊆
        Finset.univ.filter (fun μ : Nat.Partition n ↦
          n - (YoungDiagram.ofPartition μ).rowLen 0 = k) :=
      fun μ hμ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hμ).2⟩
    exact (Finset.card_le_card hsub).trans (card_filter_sub_rowLen_zero_eq_le (by omega))
  have hpk_le : (Fintype.card (Nat.Partition k) : ℝ) ≤
      Real.exp (9 / (2 * s * Real.log 2)) * (2 : ℝ) ^ ((k : ℝ) * s / 2) := by
    have hexp := exp_three_mul_sqrt_le (by positivity : 0 < s * Real.log 2 / 2) (Nat.cast_nonneg k)
    rw [show 9 / (4 * (s * Real.log 2 / 2)) = 9 / (2 * s * Real.log 2) by ring,
      show Real.exp (s * Real.log 2 / 2 * (k : ℝ)) = (2 : ℝ) ^ ((k : ℝ) * s / 2) by
        rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring] at hexp
    exact (partition_card_le_exp_three_sqrt k).trans hexp
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  calc ∑ μ ∈ A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = k),
        (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)
      ≤ ((A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = k)).card : ℝ) *
          (4 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := hsum_le
    _ ≤ (Fintype.card (Nat.Partition k) : ℝ) *
          (4 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := by gcongr
    _ ≤ Real.exp (9 / (2 * s * Real.log 2)) * (2 : ℝ) ^ ((k : ℝ) * s / 2) *
          (4 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := by gcongr
    _ = Real.exp (9 / (2 * s * Real.log 2)) *
          (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := by
      have hsqrt2 : (2 : ℝ) ^ ((k : ℝ) * s / 2) = (Real.sqrt 2) ^ ((k : ℝ) * s) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [mul_assoc, hsqrt2, ← Real.mul_rpow (Real.sqrt_nonneg 2) (by positivity)]
      congr 2; ring

private lemma sum_filter_kfn_Icc {n a b : ℕ} (A : Finset (Nat.Partition n))
    (f : Nat.Partition n → ℝ) :
    ∑ μ ∈ A.filter (fun μ ↦ a ≤ n - (YoungDiagram.ofPartition μ).rowLen 0 ∧
        n - (YoungDiagram.ofPartition μ).rowLen 0 ≤ b), f μ =
      ∑ k ∈ Finset.Icc a b,
        ∑ μ ∈ A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = k), f μ := by
  have heq : A.filter (fun μ ↦ a ≤ n - (YoungDiagram.ofPartition μ).rowLen 0 ∧
      n - (YoungDiagram.ofPartition μ).rowLen 0 ≤ b) = (Finset.Icc a b).biUnion
      (fun k ↦ A.filter (fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0 = k)) := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun ⟨hA, ha, hb⟩ ↦ ⟨_, ⟨ha, hb⟩, hA, rfl⟩,
      fun ⟨k, ⟨ha, hb⟩, hA, hk⟩ ↦ ⟨hA, hk ▸ ha, hk ▸ hb⟩⟩
  rw [heq, Finset.sum_biUnion]
  intro i _ j _ hij
  exact Finset.disjoint_filter.mpr (fun _ _ hi hj ↦ hij (hi.symm.trans hj))

private lemma sum_A2_le {n k₀ : ℕ} (hn_ge_8k : 8 * k₀ ≤ n) (hk₀_ge3 : 3 ≤ k₀)
    {s : ℝ} (hs : 0 < s)
    (hB2 : (Real.exp (9 / (2 * s * Real.log 2)) * (k₀ : ℝ)) ^ (1 / s) *
        (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ 2 ≤ (n : ℝ))
    (A : Finset (Nat.Partition n)) :
    ∑ μ ∈ A.filter (fun μ ↦ 2 ≤ n - (YoungDiagram.ofPartition μ).rowLen 0 ∧
        n - (YoungDiagram.ofPartition μ).rowLen 0 < k₀),
      (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-s) := by
  let M_s : ℝ := Real.exp (9 / (2 * s * Real.log 2))
  have hMs_pos : 0 < M_s := Real.exp_pos _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let kfn : Nat.Partition n → ℕ := fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0
  have hlt_eq : A.filter (fun μ ↦ 2 ≤ kfn μ ∧ kfn μ < k₀) =
      A.filter (fun μ ↦ 2 ≤ kfn μ ∧ kfn μ ≤ k₀ - 1) := by
    ext μ; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hA, h1, h2⟩ <;> exact ⟨hA, h1, by omega⟩
  change ∑ μ ∈ A.filter (fun μ ↦ 2 ≤ kfn μ ∧ kfn μ < k₀), _ ≤ _
  rw [hlt_eq, sum_filter_kfn_Icc]
  have hterm_k : ∀ k ∈ Finset.Icc 2 (k₀ - 1),
      ∑ μ ∈ A.filter (fun μ ↦ kfn μ = k), (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤
        M_s * (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ (2 * s) * (n : ℝ) ^ (-2 * s) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hfib := sum_fiber_le hs A hk.1 (by omega)
    have hratio_pos : 0 < 4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hk_le_k₀ : (k : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : k ≤ k₀)
    have hratio_le1 : 4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h8k_real : 8 * (k₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_8k
      nlinarith
    have hpow1 : (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) ≤
        (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ (2 * s) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.1) hs.le)
    have hpow2 : (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ (2 * s) ≤
        (4 * Real.sqrt 2 * (k₀ : ℝ) / (n : ℝ)) ^ (2 * s) :=
      Real.rpow_le_rpow hratio_pos.le (by gcongr) (by positivity)
    have hrew : (4 * Real.sqrt 2 * (k₀ : ℝ) / (n : ℝ)) ^ (2 * s) =
        (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ (2 * s) * (n : ℝ) ^ (-2 * s) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, show -(2 * s) = -2 * s by ring]
    calc ∑ μ ∈ A.filter (fun μ ↦ kfn μ = k), (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)
        ≤ M_s * (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := hfib
      _ ≤ M_s * (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ (2 * s) := by gcongr
      _ ≤ M_s * (4 * Real.sqrt 2 * (k₀ : ℝ) / (n : ℝ)) ^ (2 * s) := by gcongr
      _ = M_s * (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ (2 * s) * (n : ℝ) ^ (-2 * s) := by
        rw [hrew, ← mul_assoc]
  have hsum_Ico := Finset.sum_le_sum hterm_k
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_Ico
  have hcard_le : ((k₀ - 1 + 1 - 2 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by
    exact_mod_cast (by omega : k₀ - 1 + 1 - 2 ≤ k₀)
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hB2_pow : M_s * (k₀ : ℝ) * (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ (2 * s) ≤ (n : ℝ) ^ s := by
    have hpow_s := Real.rpow_le_rpow (by positivity) hB2 hs.le
    have hB2_eq : ((M_s * (k₀ : ℝ)) ^ (1 / s) * (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ 2) ^ s =
        M_s * (k₀ : ℝ) * (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ (2 * s) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hs.ne', Real.rpow_one,
        ← Real.rpow_natCast (4 * Real.sqrt 2 * (k₀ : ℝ)) 2,
        ← Real.rpow_mul (by positivity), show (2 : ℕ) * s = 2 * s by norm_cast]
    linarith [hB2_eq]
  calc ∑ k ∈ Finset.Icc 2 (k₀ - 1),
        ∑ μ ∈ A.filter (fun μ ↦ kfn μ = k), (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)
      ≤ ((k₀ - 1 + 1 - 2 : ℕ) : ℝ) *
          (M_s * (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ (2 * s) * (n : ℝ) ^ (-2 * s)) := hsum_Ico
    _ ≤ (k₀ : ℝ) *
          (M_s * (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ (2 * s) * (n : ℝ) ^ (-2 * s)) := by gcongr
    _ = (M_s * (k₀ : ℝ) * (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ (2 * s)) * (n : ℝ) ^ (-2 * s) := by ring
    _ ≤ (n : ℝ) ^ s * (n : ℝ) ^ (-2 * s) := by gcongr
    _ = (n : ℝ) ^ (-s) := by rw [← Real.rpow_add hn_pos]; congr 1; ring

private lemma sum_A3_le {n k₀ : ℕ} (hn96 : 96 ≤ n) (hk₀_ge3 : 3 ≤ k₀)
    {s : ℝ} (hs : 0 < s) (hk₀_half : s + 1 ≤ (k₀ : ℝ) * s / 2)
    (hB3 : Real.exp (9 / (2 * s * Real.log 2)) ^ 2 *
        (4 * Real.sqrt 2) ^ (2 * (k₀ : ℝ) * s) ≤ (n : ℝ))
    (A : Finset (Nat.Partition n)) :
    ∑ μ ∈ A.filter (fun μ ↦ k₀ ≤ n - (YoungDiagram.ofPartition μ).rowLen 0 ∧
        n - (YoungDiagram.ofPartition μ).rowLen 0 ≤ Nat.sqrt n),
      (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-s) := by
  let M_s : ℝ := Real.exp (9 / (2 * s * Real.log 2))
  have hMs_pos : 0 < M_s := Real.exp_pos _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_le_div8 : Nat.sqrt n ≤ n / 8 := nat_sqrt_le_div_eight (by omega)
  let kfn : Nat.Partition n → ℕ := fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0
  change ∑ μ ∈ A.filter (fun μ ↦ k₀ ≤ kfn μ ∧ kfn μ ≤ Nat.sqrt n), _ ≤ _
  rw [sum_filter_kfn_Icc]
  have hterm_k : ∀ k ∈ Finset.Icc k₀ (Nat.sqrt n),
      ∑ μ ∈ A.filter (fun μ ↦ kfn μ = k), (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤
        M_s * (4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s) * (n : ℝ) ^ (-s - 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hfib := sum_fiber_le hs A (by omega) (hk.2.trans hsqrt_le_div8)
    have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt n := (by exact_mod_cast hk.2 : (k : ℝ) ≤ Nat.sqrt n).trans
      (Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n))
    have hratio_pos : 0 < 4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hratio_le_sqrt : 4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ) ≤
        4 * Real.sqrt 2 / Real.sqrt n := by
      rw [div_le_div_iff₀ hn_pos hsqrt_pos]
      have hmul_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc 4 * Real.sqrt 2 * (k : ℝ) * Real.sqrt n
          ≤ 4 * Real.sqrt 2 * Real.sqrt n * Real.sqrt n := by gcongr
        _ = 4 * Real.sqrt 2 * (Real.sqrt n * Real.sqrt n) := by ring
        _ = 4 * Real.sqrt 2 * (n : ℝ) := by rw [hmul_sq]
    have hsqrt_ge8 : 8 ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 64 ≤ n by omega))
    have hbound_le1 : 4 * Real.sqrt 2 / Real.sqrt n ≤ 1 := by
      rw [div_le_one hsqrt_pos]
      have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    have hpow1 : (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) ≤
        (4 * Real.sqrt 2 / Real.sqrt n) ^ ((k : ℝ) * s) :=
      Real.rpow_le_rpow hratio_pos.le hratio_le_sqrt (by positivity)
    have hpow2 : (4 * Real.sqrt 2 / Real.sqrt n) ^ ((k : ℝ) * s) ≤
        (4 * Real.sqrt 2 / Real.sqrt n) ^ ((k₀ : ℝ) * s) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hbound_le1
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.1) hs.le)
    have hrew : (4 * Real.sqrt 2 / Real.sqrt n) ^ ((k₀ : ℝ) * s) =
        (4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s) * (n : ℝ) ^ (-((k₀ : ℝ) * s / 2)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (Real.sqrt_nonneg n), Real.sqrt_eq_rpow (n : ℝ),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
      congr 2; ring
    have hpow_n : (n : ℝ) ^ (-((k₀ : ℝ) * s / 2)) ≤ (n : ℝ) ^ (-s - 1) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by linarith [hk₀_half])
    calc ∑ μ ∈ A.filter (fun μ ↦ kfn μ = k), (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)
        ≤ M_s * (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := hfib
      _ ≤ M_s * (4 * Real.sqrt 2 / Real.sqrt n) ^ ((k : ℝ) * s) := by gcongr
      _ ≤ M_s * (4 * Real.sqrt 2 / Real.sqrt n) ^ ((k₀ : ℝ) * s) := by gcongr
      _ = M_s * ((4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s) *
          (n : ℝ) ^ (-((k₀ : ℝ) * s / 2))) := by rw [hrew]
      _ ≤ M_s * ((4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s) * (n : ℝ) ^ (-s - 1)) := by gcongr
      _ = M_s * (4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s) * (n : ℝ) ^ (-s - 1) := by ring
  have hsum_Icc := Finset.sum_le_sum hterm_k
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_Icc
  have hcard_le : ((Finset.Icc k₀ (Nat.sqrt n)).card : ℝ) ≤ Real.sqrt n := by
    rw [Nat.card_Icc]
    exact ((Nat.cast_le (α := ℝ)).mpr (by omega : Nat.sqrt n + 1 - k₀ ≤ Nat.sqrt n)).trans
      (Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n))
  have hB3_sqrt : M_s * (4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    have hB3_eq : (M_s * (4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s)) ^ 2 =
        M_s ^ 2 * (4 * Real.sqrt 2) ^ (2 * (k₀ : ℝ) * s) := by
      rw [mul_pow, ← Real.rpow_natCast ((4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s)) 2,
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    exact hB3_eq.symm ▸ hB3
  have hns_split : Real.sqrt n * (n : ℝ) ^ (-s - 1) = (Real.sqrt n)⁻¹ * (n : ℝ) ^ (-s) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1; ring
  calc ∑ k ∈ Finset.Icc k₀ (Nat.sqrt n),
        ∑ μ ∈ A.filter (fun μ ↦ kfn μ = k), (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)
      ≤ ((Finset.Icc k₀ (Nat.sqrt n)).card : ℝ) *
          (M_s * (4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s) * (n : ℝ) ^ (-s - 1)) := hsum_Icc
    _ ≤ Real.sqrt n *
          (M_s * (4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s) * (n : ℝ) ^ (-s - 1)) := by gcongr
    _ = (M_s * (4 * Real.sqrt 2) ^ ((k₀ : ℝ) * s)) * (Real.sqrt n * (n : ℝ) ^ (-s - 1)) := by ring
    _ ≤ Real.sqrt n * (Real.sqrt n * (n : ℝ) ^ (-s - 1)) := by gcongr
    _ = Real.sqrt n * ((Real.sqrt n)⁻¹ * (n : ℝ) ^ (-s)) := by rw [hns_split]
    _ = (n : ℝ) ^ (-s) := by rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]

private lemma mul_rpow_le_exp {c x a b p : ℝ} {m : ℕ} (hx1 : 1 ≤ x)
    (ha : 0 < a) (hpm : p + 1 ≤ (m : ℝ)) (hab : a * b = 1)
    (hB : c * (m.factorial : ℝ) * b ^ m ≤ x) :
    c * x ^ p ≤ Real.exp (a * x) := by
  have hx0 : 0 < x := by linarith
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hxp : x ^ p * x = x ^ (p + 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
  have hxpm : x ^ (p + 1) ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hpm
  have hstep : c * x ^ p ≤ (a * x) ^ m / (m.factorial : ℝ) := by
    rw [le_div_iff₀ hfac, mul_pow, ← Real.rpow_natCast x m]
    calc c * x ^ p * (m.factorial : ℝ)
        = c * (m.factorial : ℝ) * (a * b) ^ m * x ^ p := by rw [hab, one_pow, mul_one]; ring
      _ = (c * (m.factorial : ℝ) * b ^ m) * (a ^ m * x ^ p) := by rw [mul_pow]; ring
      _ ≤ x * (a ^ m * x ^ p) := by gcongr
      _ = a ^ m * (x ^ p * x) := by ring
      _ = a ^ m * x ^ (p + 1) := by rw [hxp]
      _ ≤ a ^ m * x ^ (m : ℝ) := by gcongr
  exact hstep.trans (Real.pow_div_factorial_le_exp (a * x) (by positivity) m)

private lemma sum_A4_le {n m₁ : ℕ} (hn96 : 96 ≤ n) {s : ℝ} (hs : 0 < s)
    (hm₁_ge : 2 * s + 3 ≤ (m₁ : ℝ))
    (hB4 : (Real.exp (9 / (2 * s * Real.log 2)) * (m₁.factorial : ℝ) *
        (2 / (s * Real.log 2)) ^ m₁) ^ 2 ≤ (n : ℝ))
    (A : Finset (Nat.Partition n)) :
    ∑ μ ∈ A.filter (fun μ ↦ Nat.sqrt n + 1 ≤ n - (YoungDiagram.ofPartition μ).rowLen 0 ∧
        n - (YoungDiagram.ofPartition μ).rowLen 0 ≤ n / 8),
      (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-s) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M_s : ℝ := Real.exp (9 / (2 * s * Real.log 2))
  have hMs_pos : 0 < M_s := Real.exp_pos _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let kfn : Nat.Partition n → ℕ := fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0
  change ∑ μ ∈ A.filter (fun μ ↦ Nat.sqrt n + 1 ≤ kfn μ ∧ kfn μ ≤ n / 8), _ ≤ _
  rw [sum_filter_kfn_Icc]
  have hterm_k : ∀ k ∈ Finset.Icc (Nat.sqrt n + 1) (n / 8),
      ∑ μ ∈ A.filter (fun μ ↦ kfn μ = k), (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤
        M_s * Real.exp (-(s * Real.log 2 / 2 * Real.sqrt n)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hsqrt_ge2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hfib := sum_fiber_le hs A (by omega) hk.2
    have hratio_le : 4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
      have hk_real : (k : ℝ) ≤ (n : ℝ) / 8 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (show k * 8 ≤ n by omega)
      have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [div_le_iff₀ hn_pos]
      have : (Real.sqrt 2)⁻¹ * (n : ℝ) = Real.sqrt 2 * (n : ℝ) / 2 := by
        rw [eq_div_iff (by norm_num)]
        calc
          (Real.sqrt 2)⁻¹ * (n : ℝ) * 2
            = (Real.sqrt 2)⁻¹ * (n : ℝ) * (Real.sqrt 2 * Real.sqrt 2) := by rw [hsqrt2_sq]
          _ = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * (Real.sqrt 2 * (n : ℝ)) := by ring
          _ = Real.sqrt 2 * (n : ℝ) := by rw [inv_mul_cancel₀ (by positivity), one_mul]
      nlinarith [hk_real, Real.sqrt_nonneg 2]
    have hpow1 : (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) ≤
        ((Real.sqrt 2)⁻¹) ^ ((k : ℝ) * s) :=
      Real.rpow_le_rpow (by positivity) hratio_le (by positivity)
    have hinv_eq : ((Real.sqrt 2)⁻¹) ^ ((k : ℝ) * s) =
        Real.exp (-(s * Real.log 2 / 2 * (k : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      congr 1; ring
    have hsqrt_lt_k : Real.sqrt n ≤ (k : ℝ) := by
      have hle1 : Real.sqrt n < ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_lt' (by positivity)]
        exact_mod_cast (by rw [sq]; exact Nat.lt_succ_sqrt n : n < (Nat.sqrt n + 1) ^ 2)
      exact (hle1.trans_le (by exact_mod_cast hk.1)).le
    have hexp_mono : Real.exp (-(s * Real.log 2 / 2 * (k : ℝ))) ≤
        Real.exp (-(s * Real.log 2 / 2 * Real.sqrt n)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_le_neg_iff]; gcongr
    calc
      ∑ μ ∈ A.filter (fun μ ↦ kfn μ = k), (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)
        ≤ M_s * (4 * Real.sqrt 2 * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * s) := hfib
      _ ≤ M_s * ((Real.sqrt 2)⁻¹) ^ ((k : ℝ) * s) := by gcongr
      _ = M_s * Real.exp (-(s * Real.log 2 / 2 * (k : ℝ))) := by rw [hinv_eq]
      _ ≤ M_s * Real.exp (-(s * Real.log 2 / 2 * Real.sqrt n)) := by gcongr
  have hsum_Icc := Finset.sum_le_sum hterm_k
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_Icc
  have hcard_le : ((Finset.Icc (Nat.sqrt n + 1) (n / 8)).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : n / 8 + 1 - (Nat.sqrt n + 1) ≤ n)
  let y : ℝ := s * Real.log 2 / 2 * Real.sqrt n
  have hexp_ge : M_s * (n : ℝ) ^ (s + 1) ≤ Real.exp y := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ n))
    have hB4_sqrt : M_s * (m₁.factorial : ℝ) * (2 / (s * Real.log 2)) ^ m₁ ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le hB4
    have hab : s * Real.log 2 / 2 * (2 / (s * Real.log 2)) = 1 := by
      field_simp [hs.ne', hlog2_pos.ne']
    have hx := mul_rpow_le_exp (p := 2 * s + 2)
      hsqrt1 (by positivity) (by linarith) hab hB4_sqrt
    have hpow_eq : (Real.sqrt n) ^ (2 * s + 2) = (n : ℝ) ^ (s + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    simpa only [hpow_eq] using hx
  have hexp_neg : Real.exp (-y) ≤ (M_s * (n : ℝ) ^ (s + 1))⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hexp_ge
  have hns_eq : (n : ℝ) * ((n : ℝ) ^ (s + 1))⁻¹ = (n : ℝ) ^ (-s) := by
    rw [← Real.rpow_neg hn_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc
    ∑ k ∈ Finset.Icc (Nat.sqrt n + 1) (n / 8),
        ∑ μ ∈ A.filter (fun μ ↦ kfn μ = k), (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)
      ≤ ((Finset.Icc (Nat.sqrt n + 1) (n / 8)).card : ℝ) *
          (M_s * Real.exp (-y)) := hsum_Icc
    _ ≤ (n : ℝ) * (M_s * Real.exp (-y)) := by gcongr
    _ ≤ (n : ℝ) * (M_s * (M_s * (n : ℝ) ^ (s + 1))⁻¹) := by gcongr
    _ = (n : ℝ) * ((n : ℝ) ^ (s + 1))⁻¹ := by field_simp [hMs_pos.ne']
    _ = (n : ℝ) ^ (-s) := hns_eq

private lemma sum_A5_le {n m₂ : ℕ} (hn96 : 96 ≤ n) {s : ℝ} (hs : 0 < s)
    (hm₂_ge : s + 1 ≤ (m₂ : ℝ))
    (hB5 : (2 : ℝ) ^ s * Real.exp (432 / (s * Real.log 2)) * (m₂.factorial : ℝ) *
        (192 / (s * Real.log 2)) ^ m₂ ≤ (n : ℝ))
    (A : Finset (Nat.Partition n))
    (hA_col : ∀ μ ∈ A,
      (YoungDiagram.ofPartition μ).colLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0) :
    ∑ μ ∈ A.filter (fun μ ↦ n / 8 < n - (YoungDiagram.ofPartition μ).rowLen 0),
      (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-s) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L_s : ℝ := (2 : ℝ) ^ s * Real.exp (432 / (s * Real.log 2))
  have hLs_pos : 0 < L_s := mul_pos (Real.rpow_pos_of_pos (by norm_num) s) (Real.exp_pos _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let A₅ := A.filter (fun μ ↦ n / 8 < n - (YoungDiagram.ofPartition μ).rowLen 0)
  have hterm : ∀ μ ∈ A₅, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤
      (2 : ℝ) ^ s * Real.exp (-(s * Real.log 2 / 96 * (n : ℝ))) := by
    intro μ hμ
    have h8row : 8 * (YoungDiagram.ofPartition μ).rowLen 0 < 7 * n := by
      have := (Finset.mem_filter.mp hμ).2; omega
    have hdeep := two_pow_div_le_spechtChar_one_of_deep hn96 μ
      (hA_col μ (Finset.mem_filter.mp hμ).1) h8row
    have hpow1 : (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ ((2 : ℝ) ^ (n / 96)) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdeep (neg_nonpos.mpr hs.le)
    have hdiv_ge : (n : ℝ) / 96 - 1 ≤ ((n / 96 : ℕ) : ℝ) := by
      have hlt_real : (n : ℝ) < 96 * (((n / 96 : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ n (by norm_num)
      linarith
    have hpow2 : ((2 : ℝ) ^ (n / 96)) ^ (-s) = (2 : ℝ) ^ (-(((n / 96 : ℕ) : ℝ) * s)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (n / 96), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hpow3 : (2 : ℝ) ^ (-(((n / 96 : ℕ) : ℝ) * s)) ≤
        (2 : ℝ) ^ (-(((n : ℝ) / 96 - 1) * s)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hrew : (2 : ℝ) ^ (-(((n : ℝ) / 96 - 1) * s)) =
        (2 : ℝ) ^ s * Real.exp (-(s * Real.log 2 / 96 * (n : ℝ))) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
      congr 1; ring
    exact hpow1.trans (le_trans hpow2.le (hpow3.trans_eq hrew))
  have hcard_le : A₅.card ≤ Fintype.card (Nat.Partition n) :=
    (Finset.card_filter_le _ _).trans (Finset.card_le_univ A)
  have ha_pos : 0 < s * Real.log 2 / 192 := by positivity
  let z : ℝ := s * Real.log 2 / 192 * (n : ℝ)
  have hpn_le : (Fintype.card (Nat.Partition n) : ℝ) ≤
      Real.exp (432 / (s * Real.log 2)) * Real.exp z := by
    have hexp := exp_three_mul_sqrt_le ha_pos hn_pos.le
    rw [show 9 / (4 * (s * Real.log 2 / 192)) = 432 / (s * Real.log 2) by ring] at hexp
    exact (partition_card_le_exp_three_sqrt n).trans hexp
  have hexp_ge : L_s * (n : ℝ) ^ s ≤ Real.exp z := by
    have hab : s * Real.log 2 / 192 * (192 / (s * Real.log 2)) = 1 := by
      field_simp [hs.ne', hlog2_pos.ne']
    exact mul_rpow_le_exp hn_ge_1 ha_pos hm₂_ge hab hB5
  have hexp_neg : Real.exp (-z) ≤ (L_s * (n : ℝ) ^ s)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp_ge
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hexp_comb : Real.exp z * Real.exp (-(s * Real.log 2 / 96 * (n : ℝ))) = Real.exp (-z) := by
    rw [← Real.exp_add]
    congr 1; dsimp [z]; ring
  calc
    ∑ μ ∈ A₅, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)
      ≤ (A₅.card : ℝ) * ((2 : ℝ) ^ s * Real.exp (-(s * Real.log 2 / 96 * (n : ℝ)))) := hsum_le
    _ ≤ (Fintype.card (Nat.Partition n) : ℝ) *
          ((2 : ℝ) ^ s * Real.exp (-(s * Real.log 2 / 96 * (n : ℝ)))) := by gcongr
    _ ≤ (Real.exp (432 / (s * Real.log 2)) * Real.exp z) *
          ((2 : ℝ) ^ s * Real.exp (-(s * Real.log 2 / 96 * (n : ℝ)))) := by gcongr
    _ = L_s * (Real.exp z * Real.exp (-(s * Real.log 2 / 96 * (n : ℝ)))) := by
      dsimp [L_s]; ring
    _ = L_s * Real.exp (-z) := by rw [hexp_comb]
    _ ≤ L_s * (L_s * (n : ℝ) ^ s)⁻¹ := by gcongr
    _ = (n : ℝ) ^ (-s) := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hLs_pos.ne', one_mul, ← Real.rpow_neg hn_pos.le]

private lemma sum_filter_split_five {α : Type*} (A : Finset α) (f : α → ℝ) (k : α → ℕ)
    (a b c : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hk : ∀ x ∈ A, 1 ≤ k x) :
    ∑ x ∈ A, f x =
      (∑ x ∈ A.filter (fun x ↦ k x = 1), f x) +
      (∑ x ∈ A.filter (fun x ↦ 2 ≤ k x ∧ k x < a), f x) +
      (∑ x ∈ A.filter (fun x ↦ a ≤ k x ∧ k x ≤ b), f x) +
      (∑ x ∈ A.filter (fun x ↦ b + 1 ≤ k x ∧ k x ≤ c), f x) +
      (∑ x ∈ A.filter (fun x ↦ c < k x), f x) := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hkx := hk x hx
  have ht {P : Prop} [Decidable P] (h : P) : (if P then f x else 0) = f x := by split_ifs; rfl
  have hf {P : Prop} [Decidable P] (h : ¬P) : (if P then f x else 0) = 0 := by split_ifs; rfl
  by_cases c1 : k x = 1
  · rw [ht c1, hf (by omega), hf (by omega), hf (by omega), hf (by omega)]; ring
  · by_cases c2 : k x < a
    · rw [hf c1, ht ⟨by omega, c2⟩, hf (by omega), hf (by omega), hf (by omega)]; ring
    · by_cases c3 : k x ≤ b
      · rw [hf c1, hf (by omega), ht ⟨by omega, c3⟩, hf (by omega), hf (by omega)]; ring
      · by_cases c4 : k x ≤ c
        · rw [hf c1, hf (by omega), hf (by omega), ht ⟨by omega, c4⟩, hf (by omega)]; ring
        · rw [hf c1, hf (by omega), hf (by omega), hf (by omega), ht (by omega)]; ring

end LiebeckShalevHelpers

/-- **Liebeck--Shalev bound on the Witten zeta function of $\mathfrak{S}_n$**: for every
real `s > 0`, there exists `N : ℕ` such that for every `n ≥ N`,
`symmWittenZetaReduced n s ≤ 2 * (4 ^ s + 4) * (n : ℝ) ^ (-s)`.

Reference: M. W. Liebeck and A. Shalev, *J. Algebra* **276** (2004), no. 2, 552--601. -/
theorem symmWittenZetaReduced_le_eventually {s : ℝ} (hs : 0 < s) :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      symmWittenZetaReduced n s ≤ 2 * ((4 : ℝ) ^ s + 4) * (n : ℝ) ^ (-s) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M_s : ℝ := Real.exp (9 / (2 * s * Real.log 2))
  let k₀ : ℕ := Nat.ceil (2 / s) + 3
  let m₁ : ℕ := 2 * Nat.ceil (s + 1) + 1
  let L_s : ℝ := (2 : ℝ) ^ s * Real.exp (432 / (s * Real.log 2))
  let m₂ : ℕ := Nat.ceil s + 1
  have hk₀_ge3 : 3 ≤ k₀ := by omega
  have hk₀_s : 2 * s + 2 ≤ (k₀ : ℝ) * s := by
    have hceil : 2 / s ≤ (Nat.ceil (2 / s) : ℝ) := Nat.le_ceil _
    have hmul : (2 / s + 3) * s = 2 + 3 * s := by field_simp [hs.ne']
    have : (k₀ : ℝ) = (Nat.ceil (2 / s) : ℝ) + 3 := by simp [k₀]
    nlinarith
  have hk₀_half : s + 1 ≤ (k₀ : ℝ) * s / 2 := by linarith
  have hm₁_ge : 2 * s + 3 ≤ (m₁ : ℝ) := by
    simp only [m₁, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith [Nat.le_ceil (s + 1)]
  have hm₂_ge : s + 1 ≤ (m₂ : ℝ) := by
    simp only [m₂, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil s]
  let B₁ : ℝ := max 96 (max (8 * (k₀ : ℝ)) (((k₀ : ℝ) + 1) ^ 2))
  let B₂ : ℝ := (M_s * (k₀ : ℝ)) ^ (1 / s) * (4 * Real.sqrt 2 * (k₀ : ℝ)) ^ 2
  let B₃ : ℝ := M_s ^ 2 * (4 * Real.sqrt 2) ^ (2 * (k₀ : ℝ) * s)
  let B₄ : ℝ := (M_s * (m₁.factorial : ℝ) * (2 / (s * Real.log 2)) ^ m₁) ^ 2
  let B₅ : ℝ := L_s * (m₂.factorial : ℝ) * (192 / (s * Real.log 2)) ^ m₂
  refine ⟨Nat.ceil (max B₁ (max B₂ (max B₃ (max B₄ B₅)))), ?_⟩
  intro n hn
  have hn_real : max B₁ (max B₂ (max B₃ (max B₄ B₅))) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  simp only [max_le_iff] at hn_real
  rcases hn_real with ⟨hB1, hB2, hB3, hB4, hB5⟩
  simp only [B₁, max_le_iff] at hB1
  rcases hB1 with ⟨h96, h8k, hsq⟩
  have hn_ge_96 : 96 ≤ n := by exact_mod_cast h96
  have hn_ge_8k : 8 * k₀ ≤ n := by exact_mod_cast h8k
  have hn_ge_sq : (k₀ + 1) ^ 2 ≤ n := by exact_mod_cast hsq
  let Pstar : Finset (Nat.Partition n) := Finset.univ.filter (fun μ : Nat.Partition n ↦
    μ ≠ Nat.Partition.indiscrete n ∧ μ ≠ TauCeti.Nat.Partition.ones n)
  let A : Finset (Nat.Partition n) := Pstar.filter (fun μ ↦
    (YoungDiagram.ofPartition μ).colLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0)
  let B : Finset (Nat.Partition n) := Pstar.filter (fun μ ↦
    (YoungDiagram.ofPartition μ).rowLen 0 < (YoungDiagram.ofPartition μ).colLen 0)
  have hPstar_split : symmWittenZetaReduced n s =
      (∑ μ ∈ A, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)) +
        (∑ μ ∈ B, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)) := by
    dsimp only [symmWittenZetaReduced]
    have h := Finset.sum_filter_add_sum_filter_not Pstar
      (fun μ ↦ (YoungDiagram.ofPartition μ).colLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0)
      (fun μ ↦ (TauCeti.spechtChar μ 1 : ℝ) ^ (-s))
    have hB_eq : Pstar.filter (fun μ ↦
        ¬((YoungDiagram.ofPartition μ).colLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0)) = B := by
      ext μ; simp only [B, Finset.mem_filter, not_le]
    rw [← h, hB_eq]
  have hB_le_A : ∑ μ ∈ B, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤
      ∑ μ ∈ A, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) := by
    refine Finset.sum_le_sum_of_injOn (fun μ ↦ μ.conjugate) ?_ ?_ ?_
      (fun μ _ _ ↦ spechtChar_one_rpow_nonneg μ s)
    · intro μ₁ _ μ₂ _ heq
      have := congr_arg Nat.Partition.conjugate heq
      rwa [Nat.Partition.conjugate_conjugate, Nat.Partition.conjugate_conjugate] at this
    · intro μ hμ
      rw [Finset.mem_image] at hμ
      rcases hμ with ⟨ν, hν, rfl⟩
      simp only [B, A, Pstar, Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
      rcases hν with ⟨⟨h1, h2⟩, hlt⟩
      refine ⟨⟨fun h ↦ h2 ?_, fun h ↦ h1 ?_⟩, ?_⟩
      · have := congr_arg Nat.Partition.conjugate h
        rwa [Nat.Partition.conjugate_conjugate, conjugate_indiscrete] at this
      · have := congr_arg Nat.Partition.conjugate h
        rwa [Nat.Partition.conjugate_conjugate, conjugate_ones] at this
      · rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose,
          YoungDiagram.rowLen_transpose]
        exact hlt.le
    · intro μ _
      rw [TauCeti.spechtChar_conjugate]; simp
  have hred_le : symmWittenZetaReduced n s ≤
      2 * ∑ μ ∈ A, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) := by
    linarith [hPstar_split, hB_le_A]
  let kfn : Nat.Partition n → ℕ := fun μ ↦ n - (YoungDiagram.ofPartition μ).rowLen 0
  have hkfn_pos : ∀ μ ∈ A, 1 ≤ kfn μ := by
    intro μ hμ
    have hP := (Finset.mem_filter.mp hμ).1
    have hne : μ ≠ Nat.Partition.indiscrete n := (Finset.mem_filter.mp hP).2.1
    have hr_le := rowLen_zero_le_card μ
    have hr_lt : (YoungDiagram.ofPartition μ).rowLen 0 < n := by
      rcases lt_or_eq_of_le hr_le with h | heq
      · exact h
      · exact (hne (eq_indiscrete_of_rowLen_zero_eq (by omega) heq)).elim
    dsimp [kfn]; omega
  let A₁ := A.filter (fun μ ↦ kfn μ = 1)
  let A₂ := A.filter (fun μ ↦ 2 ≤ kfn μ ∧ kfn μ < k₀)
  let A₃ := A.filter (fun μ ↦ k₀ ≤ kfn μ ∧ kfn μ ≤ Nat.sqrt n)
  let A₄ := A.filter (fun μ ↦ Nat.sqrt n + 1 ≤ kfn μ ∧ kfn μ ≤ n / 8)
  let A₅ := A.filter (fun μ ↦ n / 8 < kfn μ)
  have hk₀_le_sqrt : k₀ ≤ Nat.sqrt n := by
    have : k₀ + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; exact hn_ge_sq)
    omega
  have hsqrt_le_div8 : Nat.sqrt n ≤ n / 8 := nat_sqrt_le_div_eight (by omega)
  have hA_split :
      ∑ μ ∈ A, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) =
        (∑ μ ∈ A₁, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)) +
        (∑ μ ∈ A₂, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)) +
        (∑ μ ∈ A₃, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)) +
        (∑ μ ∈ A₄, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)) +
        (∑ μ ∈ A₅, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s)) :=
    sum_filter_split_five A _ kfn k₀ (Nat.sqrt n) (n / 8)
      hk₀_ge3 hk₀_le_sqrt hsqrt_le_div8 hkfn_pos
  have hS1 : ∑ μ ∈ A₁, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (4 : ℝ) ^ s * (n : ℝ) ^ (-s) :=
    sum_A1_le hn_ge_96 hs A
  have hS2 : ∑ μ ∈ A₂, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-s) :=
    sum_A2_le hn_ge_8k hk₀_ge3 hs hB2 A
  have hS3 : ∑ μ ∈ A₃, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-s) :=
    sum_A3_le hn_ge_96 hk₀_ge3 hs hk₀_half hB3 A
  have hS4 : ∑ μ ∈ A₄, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-s) :=
    sum_A4_le hn_ge_96 hs hm₁_ge hB4 A
  have hS5 : ∑ μ ∈ A₅, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-s) :=
    sum_A5_le hn_ge_96 hs hm₂_ge hB5 A (fun μ hμ ↦ (Finset.mem_filter.mp hμ).2)
  have hsum_A : ∑ μ ∈ A, (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) ≤
      ((4 : ℝ) ^ s + 4) * (n : ℝ) ^ (-s) := by
    linarith [hA_split, hS1, hS2, hS3, hS4, hS5]
  linarith [hred_le, hsum_A]

/-- For every `s > 0`, `symmWittenZetaReduced n s → 0` as `n → ∞`. -/
theorem tendsto_symmWittenZetaReduced {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ symmWittenZetaReduced n s) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := symmWittenZetaReduced_le_eventually hs
  have hbound : Tendsto (fun n : ℕ ↦ 2 * ((4 : ℝ) ^ s + 4) * (n : ℝ) ^ (-s)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-s)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hrpow.const_mul (2 * ((4 : ℝ) ^ s + 4))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall (fun n ↦ symmWittenZetaReduced_nonneg n s)) (eventually_atTop.mpr ⟨N, hN⟩)

/-- For every `s > 0`, `symmWittenZeta n s → 2` as `n → ∞`. -/
theorem tendsto_symmWittenZeta {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ symmWittenZeta n s) atTop (𝓝 2) := by
  have hev : (fun n : ℕ ↦ symmWittenZeta n s) =ᶠ[atTop]
      (fun n : ℕ ↦ 2 + symmWittenZetaReduced n s) := by
    rw [EventuallyEq, eventually_atTop]
    exact ⟨2, fun n hn ↦ symmWittenZeta_eq_two_add_reduced hn s⟩
  refine Tendsto.congr' hev.symm ?_
  simpa only [add_zero] using (tendsto_symmWittenZetaReduced hs).const_add 2

/-- Standard-representation lower bound: for every `n ≥ 3` and `s : ℝ`,
`((n : ℝ) - 1) ^ (-s) ≤ symmWittenZetaReduced n s`. -/
theorem sub_one_rpow_le_symmWittenZetaReduced {n : ℕ} (hn : 3 ≤ n) (s : ℝ) :
    ((n : ℝ) - 1) ^ (-s) ≤ symmWittenZetaReduced n s := by
  dsimp only [symmWittenZetaReduced]
  let p := Nat.Partition.twoRow n 1 (by omega)
  have hrow_p : (YoungDiagram.ofPartition p).rowLen 0 = n - 1 :=
    YoungDiagram.rowLen_ofPartition_twoRow_zero n 1 (by omega)
  have hp_mem : p ∈ Finset.univ.filter (fun μ : n.Partition ↦
      μ ≠ Nat.Partition.indiscrete n ∧ μ ≠ TauCeti.Nat.Partition.ones n) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro h
      have hr := congr_arg (fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0) h
      rw [hrow_p, rowLen_zero_ofPartition_indiscrete (by omega)] at hr; omega
    · intro h
      have hp := congr_arg Nat.Partition.parts h
      rw [Nat.Partition.twoRow_parts n 1 (by omega), TauCeti.Nat.Partition.ones_parts] at hp
      simp only [Nat.reduceLT, ↓reduceIte] at hp
      have hmem : n - 1 ∈ Multiset.replicate n 1 := hp ▸ (by simp)
      rw [Multiset.mem_replicate] at hmem; omega
  have hdim : (TauCeti.spechtChar p 1 : ℝ) = (n : ℝ) - 1 := by
    rw [spechtChar_twoRow_one (by omega)]
    have h1 : n.choose 1 - (if (1 : ℕ) = 0 then 0 else n.choose (1 - 1)) = n - 1 := by simp
    rw [h1]
    exact_mod_cast Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  calc
    ((n : ℝ) - 1) ^ (-s)
      = (TauCeti.spechtChar p 1 : ℝ) ^ (-s) := by rw [hdim]
    _ ≤ ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦
          μ ≠ Nat.Partition.indiscrete n ∧ μ ≠ TauCeti.Nat.Partition.ones n),
        (TauCeti.spechtChar μ 1 : ℝ) ^ (-s) :=
      Finset.single_le_sum (fun μ _ ↦ spechtChar_one_rpow_nonneg μ s) hp_mem

/-- For every `n ≥ 3` and `s : ℝ`, `0 < symmWittenZetaReduced n s`. -/
theorem symmWittenZetaReduced_pos {n : ℕ} (hn : 3 ≤ n) (s : ℝ) :
    0 < symmWittenZetaReduced n s := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hn1_pos (-s))
    (sub_one_rpow_le_symmWittenZetaReduced hn s)

/-- For every `n ≥ 3` and `s > 0`, `(n : ℝ) ^ (-s) < symmWittenZetaReduced n s`. -/
theorem rpow_lt_symmWittenZetaReduced {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : 0 < s) :
    (n : ℝ) ^ (-s) < symmWittenZetaReduced n s := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlt : (n : ℝ) ^ (-s) < ((n : ℝ) - 1) ^ (-s) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hn1_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hn1_pos s)
      (Real.rpow_lt_rpow hn1_pos.le (by linarith) hs)
  exact hlt.trans_le (sub_one_rpow_le_symmWittenZetaReduced hn s)

/-- Sharpness of the Liebeck--Shalev exponent `-s`: for `0 < s < t` and `C' > 0`, no decay bound
`symmWittenZetaReduced n s ≤ C' * (n : ℝ) ^ (-t)` holds for all `n ≥ N'`. -/
theorem not_symmWittenZetaReduced_le_eventually_of_lt {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {C' : ℝ} (hC' : 0 < C') (N' : ℕ) :
    ¬ ∀ ⦃n : ℕ⦄, N' ≤ n → symmWittenZetaReduced n s ≤ C' * (n : ℝ) ^ (-t) := by
  intro hbound
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  set n : ℕ := max (max 3 N') (Nat.ceil (C' ^ (1 / (t - s))) + 1)
  have hn3 : 3 ≤ n := le_trans (le_max_left 3 N') (le_max_left _ _)
  have hnN' : N' ≤ n := le_trans (le_max_right 3 N') (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hC'_lt_pow : C' < (n : ℝ) ^ (t - s) := by
    have hceil_lt : C' ^ (1 / (t - s)) < (n : ℝ) := by
      have h1 : C' ^ (1 / (t - s)) ≤ (Nat.ceil (C' ^ (1 / (t - s))) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C' ^ (1 / (t - s))) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right (max 3 N') (Nat.ceil (C' ^ (1 / (t - s))) + 1))
      linarith
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hC' _).le hceil_lt hts_pos
    have heq : (C' ^ (1 / (t - s))) ^ (t - s) = C' := by
      rw [← Real.rpow_mul hC'.le, one_div_mul_cancel hts_pos.ne', Real.rpow_one]
    rwa [heq] at hpow
  have hlt := rpow_lt_symmWittenZetaReduced hn3 hs
  have hle := hbound hnN'
  have hcomb : (n : ℝ) ^ (-s) < C' * (n : ℝ) ^ (-t) := hlt.trans_le hle
  have hnt_pos : 0 < (n : ℝ) ^ t := Real.rpow_pos_of_pos hn_pos t
  have hmul := mul_lt_mul_of_pos_right hcomb hnt_pos
  have hlhs : (n : ℝ) ^ (-s) * (n : ℝ) ^ t = (n : ℝ) ^ (t - s) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hrhs : C' * (n : ℝ) ^ (-t) * (n : ℝ) ^ t = C' := by
    rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hlhs, hrhs] at hmul
  linarith

end PaperLib.RepresentationTheory.SymmetricGroup
