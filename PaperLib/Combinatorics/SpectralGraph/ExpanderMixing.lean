/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger.Basic
public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Expander Mixing Lemma, Nontrivial Spectral Bound, and Conductance Bounds

This module develops the nontrivial normalized adjacency spectral bound
`SimpleGraph.normAdjSpectralBound`, small-set conductance `SimpleGraph.smallSetConductance` built on
canonical `PaperLib.SimpleGraph.volume`, `PaperLib.SimpleGraph.cheegerCutRatio`, and
`PaperLib.SimpleGraph.edgeCheegerConstant` (from
`PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger.Basic`), the strong and weak undirected
Expander Mixing Lemmas for arbitrary (not necessarily connected) `d`-regular graphs with `1 ≤ d`,
the resulting two-sided edge-cut and conductance lower bounds, and concrete `[Nontrivial]` sharpness
and boundary witnesses on `K_3`, `K_2 ⊔ K_2`, and `K_4 □ K_2`.

## Main declarations

- **Nontrivial normalized adjacency spectral bound**: `SimpleGraph.normAdjSpectralBound`,
  `SimpleGraph.normAdjSpectralBound_def`,
  `SimpleGraph.normAdjSpectralBound_eq_zero_of_card_le_one`,
  `SimpleGraph.normAdjSpectralBound_nonneg`,
  `SimpleGraph.abs_normAdjEigenvalue_le_normAdjSpectralBound`,
  `SimpleGraph.normAdjSpectralBound_le_one`, `SimpleGraph.one_lt_card_of_regular`,
  `SimpleGraph.normAdjSpectralBound_eq_max`,
  `SimpleGraph.normAdjSpectralBound_eq_max_normAdjMatrix`,
  `SimpleGraph.normAdjSpectralBound_eq_max_sub_neg_normAdjMatrix`.
- **Small-set conductance and cut bridges**: `SimpleGraph.card_edgeBoundaryFinset_eq_edgeCutCount`,
  `SimpleGraph.cheegerCutRatio_eq_div_edgeCutCount`,
  `SimpleGraph.cheegerCutRatio_eq_of_regular_of_card_le_half`,
  `SimpleGraph.smallSetConductance`, `SimpleGraph.smallSetConductance_def`,
  `SimpleGraph.smallSetConductance_le_cheegerCutRatio`, `SimpleGraph.le_smallSetConductance`,
  `SimpleGraph.smallSetConductance_antitone`, `SimpleGraph.smallSetConductance_nonneg`,
  `SimpleGraph.smallSetConductance_le_one`,
  `SimpleGraph.edgeCheegerConstant_eq_smallSetConductance_sub_one`,
  `SimpleGraph.edgeCheegerConstant_le_smallSetConductance`.
- **Expander mixing and conductance bounds**: `SimpleGraph.abs_interedges_card_sub_strong`,
  `SimpleGraph.abs_interedges_card_sub_weak`, `SimpleGraph.le_interedges_compl`,
  `SimpleGraph.interedges_compl_le`, `SimpleGraph.le_cheegerCutRatio_of_regular`,
  `SimpleGraph.le_smallSetConductance_of_regular`,
  `SimpleGraph.one_sub_normAdjSpectralBound_div_two_le_edgeCheegerConstant`.
- **Concrete `[Nontrivial]` witnesses**: `SimpleGraph.twoDisjointEdges`,
  `SimpleGraph.twoDisjointEdges_adj`, `SimpleGraph.isRegularOfDegree_twoDisjointEdges`,
  `SimpleGraph.prismK4`, `SimpleGraph.prismK4_adj`, `SimpleGraph.isRegularOfDegree_prismK4`,
  `SimpleGraph.expanderMixing_witness_completeGraph_fin_three`,
  `SimpleGraph.expanderMixing_witness_twoDisjointEdges`,
  `SimpleGraph.expanderMixing_witness_prismK4`.
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace

namespace SimpleGraph

/-! ### 1. Nontrivial Normalized Adjacency Spectral Bound -/

section SpectralBound

private lemma normAdjEigenvalue_congr {V : Type*} [Fintype V] (d₁ d₂ : DecidableEq V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    @normAdjEigenvalue V _ d₁ G _ i = @normAdjEigenvalue V _ d₂ G _ i := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- The nontrivial normalized adjacency spectral bound
`λ(G) := max_{0 < i} |μᵢ(G)|` for `1 < |V|`, and `0` when `|V| ≤ 1`. -/
noncomputable def normAdjSpectralBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ := by
  classical
  exact if h : 1 < Fintype.card V then
    (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < (i : ℕ))).sup'
      ⟨⟨1, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.one_pos⟩⟩
      (fun i ↦ |G.normAdjEigenvalue i|)
  else 0

/-- Definitional expansion of `SimpleGraph.normAdjSpectralBound`. -/
theorem normAdjSpectralBound_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.normAdjSpectralBound =
      if h : 1 < Fintype.card V then
        (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < (i : ℕ))).sup'
          ⟨⟨1, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.one_pos⟩⟩
          (fun i ↦ |G.normAdjEigenvalue i|)
      else 0 := by
  dsimp only [normAdjSpectralBound]
  split_ifs
  · exact Finset.sup'_congr _ rfl fun i _ ↦ congrArg abs (normAdjEigenvalue_congr _ _ G i)
  · rfl

/-- When `Fintype.card V ≤ 1`, `G.normAdjSpectralBound = 0`. -/
theorem normAdjSpectralBound_eq_zero_of_card_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : Fintype.card V ≤ 1) :
    G.normAdjSpectralBound = 0 := by
  classical
  rw [normAdjSpectralBound_def]
  split_ifs with hgt
  · omega
  · rfl

/-- Nonnegativity of `SimpleGraph.normAdjSpectralBound`. -/
theorem normAdjSpectralBound_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 ≤ G.normAdjSpectralBound := by
  classical
  rw [normAdjSpectralBound_def]
  split_ifs with h
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |G.normAdjEigenvalue i|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨1, h⟩, Nat.one_pos⟩))
  · exact le_rfl

/-- Every nontrivial normalized adjacency eigenvalue `G.normAdjEigenvalue i` (`0 < i`) satisfies
`|G.normAdjEigenvalue i| ≤ G.normAdjSpectralBound`. -/
theorem abs_normAdjEigenvalue_le_normAdjSpectralBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    |G.normAdjEigenvalue i| ≤ G.normAdjSpectralBound := by
  have hcard : 1 < Fintype.card V := lt_of_le_of_lt hi i.isLt
  rw [normAdjSpectralBound_def]
  split_ifs
  exact Finset.le_sup' (fun j ↦ |G.normAdjEigenvalue j|)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Uniform upper bound `G.normAdjSpectralBound ≤ 1`. -/
theorem normAdjSpectralBound_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.normAdjSpectralBound ≤ 1 := by
  classical
  rw [normAdjSpectralBound_def]
  split_ifs with h
  · exact Finset.sup'_le _ _ fun i _ ↦ G.abs_normAdjEigenvalue_le_one i
  · norm_num

/-- A nonempty `d`-regular graph with `1 ≤ d` has at least two vertices (`1 < Fintype.card V`). -/
theorem one_lt_card_of_regular {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    1 < Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hdeg : 0 < G.degree v := by rw [hreg.degree_eq v]; omega
  rw [← G.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg
  exact Fintype.one_lt_card_iff.mpr ⟨v, w, G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)⟩

/-- Whenever `1 < Fintype.card V`, `G.normAdjSpectralBound` equals
`max |G.normAdjEigenvalue 1| |G.normAdjEigenvalue (n - 1)|`. -/
theorem normAdjSpectralBound_eq_max {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 1 < Fintype.card V) :
    G.normAdjSpectralBound =
      max |G.normAdjEigenvalue ⟨1, hcard⟩|
        |G.normAdjEigenvalue ⟨Fintype.card V - 1, by omega⟩| := by
  let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
  let iLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  refine le_antisymm ?_ (max_le
    (G.abs_normAdjEigenvalue_le_normAdjSpectralBound Nat.one_pos)
    (G.abs_normAdjEigenvalue_le_normAdjSpectralBound (by dsimp [iLast]; omega)))
  rw [normAdjSpectralBound_def]
  split_ifs
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have hi_pos : 0 < (i : ℕ) := (Finset.mem_filter.mp hi).2
  have hle1 : G.normAdjEigenvalue i ≤ G.normAdjEigenvalue i₁ :=
    G.normAdjEigenvalue_antitone (Fin.mk_le_mk.mpr hi_pos)
  have hleLast : G.normAdjEigenvalue iLast ≤ G.normAdjEigenvalue i :=
    G.normAdjEigenvalue_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hneg : -|G.normAdjEigenvalue iLast| ≤ G.normAdjEigenvalue iLast := neg_abs_le _
    exact le_trans (neg_le_neg (le_max_right _ _)) (hneg.trans hleLast)
  · exact le_trans (hle1.trans (le_abs_self _)) (le_max_left _ _)

/-- On a nonempty `d`-regular graph with `1 ≤ d`, `G.normAdjSpectralBound` equals the maximum of
`|μ₁|` and `|μ_{n-1}|` for `(G.isHermitian_normAdjMatrix d).eigenvalues₀`. -/
theorem normAdjSpectralBound_eq_max_normAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    let hnorm := G.isHermitian_normAdjMatrix d
    G.normAdjSpectralBound =
      max |hnorm.eigenvalues₀ ⟨1, G.one_lt_card_of_regular hreg hd⟩|
        |hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩| := by
  intro hnorm
  have hcard : 1 < Fintype.card V := G.one_lt_card_of_regular hreg hd
  rw [G.normAdjSpectralBound_eq_max hcard,
    G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg hd ⟨1, hcard⟩,
    G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg hd
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩]

/-- On a nonempty `d`-regular graph with `1 ≤ d`, `G.normAdjSpectralBound` equals
`max μ₁ (-μ_{n-1})` for `(G.isHermitian_normAdjMatrix d).eigenvalues₀`. -/
theorem normAdjSpectralBound_eq_max_sub_neg_normAdjMatrix {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    let hnorm := G.isHermitian_normAdjMatrix d
    G.normAdjSpectralBound =
      max (hnorm.eigenvalues₀ ⟨1, G.one_lt_card_of_regular hreg hd⟩)
        (-hnorm.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  intro hnorm
  have hcard : 1 < Fintype.card V := G.one_lt_card_of_regular hreg hd
  let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
  let iLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlast_neg : hnorm.eigenvalues₀ iLast < 0 :=
    G.eigenvalues₀_last_normAdjMatrix_lt_zero hreg hd
  have habs_last : |hnorm.eigenvalues₀ iLast| = -hnorm.eigenvalues₀ iLast :=
    abs_of_neg hlast_neg
  rw [G.normAdjSpectralBound_eq_max_normAdjMatrix hreg hd]
  change max |hnorm.eigenvalues₀ i₁| |hnorm.eigenvalues₀ iLast| =
    max (hnorm.eigenvalues₀ i₁) (-hnorm.eigenvalues₀ iLast)
  rw [habs_last]
  rcases le_total 0 (hnorm.eigenvalues₀ i₁) with h1_nn | h1_np
  · rw [abs_of_nonneg h1_nn]
  · have h1_le_last : -hnorm.eigenvalues₀ i₁ ≤ -hnorm.eigenvalues₀ iLast :=
      neg_le_neg (hnorm.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)))
    rw [abs_of_nonpos h1_np, max_eq_right h1_le_last,
      max_eq_right (h1_np.trans (neg_pos.mpr hlast_neg).le)]

end SpectralBound

/-! ### 2. Cut Bridges and Small-Set Conductance -/

section Conductance

/-- The number of edge-boundary edges `(G.edgeBoundaryFinset S).card` equals
`G.edgeCutCount S`. -/
theorem card_edgeBoundaryFinset_eq_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.edgeBoundaryFinset S).card = G.edgeCutCount S := by
  rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, G.edgeCutCount_eq_card_filter,
    Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ u : V,
      (∑ v : V, if u ∈ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0) =
        if u ∈ S then (G.neighborFinset u \ S).card else 0 := fun u ↦ by
    by_cases hu : u ∈ S
    · have hite : (∑ v : V, if u ∈ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0) =
          ∑ v : V, if v ∈ G.neighborFinset u \ S then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [hu, true_and, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_comm]
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      simp only [hu, ↓reduceIte]
    · simp [hu]
  simp_rw [hrow, Finset.sum_ite_mem, Finset.univ_inter]

/-- Expresses `PaperLib.SimpleGraph.cheegerCutRatio G S` using `G.edgeCutCount S`. -/
theorem cheegerCutRatio_eq_div_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    PaperLib.SimpleGraph.cheegerCutRatio G S =
      (G.edgeCutCount S : ℝ) /
        (min (PaperLib.SimpleGraph.volume G S) (PaperLib.SimpleGraph.volume G Sᶜ) : ℝ) := by
  rw [PaperLib.SimpleGraph.cheegerCutRatio_def, G.card_edgeBoundaryFinset_eq_edgeCutCount]

/-- For a `d`-regular graph (`1 ≤ d`) and `1 ≤ S.card` with `2 * S.card ≤ Fintype.card V`,
`(G.edgeCutCount S : ℝ) = (d : ℝ) * PaperLib.SimpleGraph.cheegerCutRatio G S * (S.card : ℝ)` and
`PaperLib.SimpleGraph.cheegerCutRatio G S = (G.edgeCutCount S : ℝ) / ((d : ℝ) * S.card)`. -/
theorem cheegerCutRatio_eq_of_regular_of_card_le_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card V) :
    (G.edgeCutCount S : ℝ) =
        (d : ℝ) * PaperLib.SimpleGraph.cheegerCutRatio G S * (S.card : ℝ) ∧
      PaperLib.SimpleGraph.cheegerCutRatio G S = (G.edgeCutCount S : ℝ) / ((d : ℝ) * S.card) := by
  have hle_compl : S.card ≤ Sᶜ.card := by
    rw [Finset.card_compl]
    omega
  have hvol_le : PaperLib.SimpleGraph.volume G S ≤ PaperLib.SimpleGraph.volume G Sᶜ := by
    rw [PaperLib.SimpleGraph.IsRegularOfDegree.volume_eq hreg S,
      PaperLib.SimpleGraph.IsRegularOfDegree.volume_eq hreg Sᶜ]
    exact Nat.mul_le_mul_right d hle_compl
  have hcond : PaperLib.SimpleGraph.cheegerCutRatio G S =
      (G.edgeCutCount S : ℝ) / ((d : ℝ) * S.card) := by
    rw [G.cheegerCutRatio_eq_div_edgeCutCount, ← Nat.cast_min, min_eq_left hvol_le,
      PaperLib.SimpleGraph.IsRegularOfDegree.volume_eq hreg S]
    push_cast
    ring
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, hcond⟩
  rw [hcond]
  field_simp [hd_ne, hs_ne]

/-- The `k`-small-set conductance `Φ_k(G)`, defined as the infimum of
`PaperLib.SimpleGraph.cheegerCutRatio G S` over all nonempty subsets `S` with `S.card ≤ k` and
`S.card < Fintype.card V`. -/
noncomputable def smallSetConductance {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  sInf ((fun S : Finset V ↦ PaperLib.SimpleGraph.cheegerCutRatio G S) ''
    {S : Finset V | 1 ≤ S.card ∧ S.card ≤ k ∧ S.card < Fintype.card V})

/-- Definitional expansion of `SimpleGraph.smallSetConductance`. -/
theorem smallSetConductance_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.smallSetConductance k =
      sInf ((fun S : Finset V ↦ PaperLib.SimpleGraph.cheegerCutRatio G S) ''
        {S : Finset V | 1 ≤ S.card ∧ S.card ≤ k ∧ S.card < Fintype.card V}) := rfl

private lemma bddBelow_cheegerCutRatio_image {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    BddBelow ((fun S : Finset V ↦ PaperLib.SimpleGraph.cheegerCutRatio G S) ''
      {S : Finset V | 1 ≤ S.card ∧ S.card ≤ k ∧ S.card < Fintype.card V}) :=
  ⟨0, by rintro _ ⟨S, _, rfl⟩; exact PaperLib.SimpleGraph.cheegerCutRatio_nonneg G S⟩

private lemma nonempty_cheegerCutRatio_image {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) (hcard : 1 < Fintype.card V) :
    ((fun S : Finset V ↦ PaperLib.SimpleGraph.cheegerCutRatio G S) ''
      {S : Finset V | 1 ≤ S.card ∧ S.card ≤ k ∧ S.card < Fintype.card V}).Nonempty := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  exact ⟨PaperLib.SimpleGraph.cheegerCutRatio G {v}, {v},
    ⟨by simp, by simpa using hk, by simpa using hcard⟩, rfl⟩

private lemma cheegerCutRatio_image_eq_empty_of_card_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcard : Fintype.card V ≤ 1) (m : ℕ) :
    ((fun S : Finset V ↦ PaperLib.SimpleGraph.cheegerCutRatio G S) ''
      {S : Finset V | 1 ≤ S.card ∧ S.card ≤ m ∧ S.card < Fintype.card V}) = ∅ := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  rintro S ⟨⟨h1, _, hSn⟩, _⟩
  omega

private lemma cheegerCutRatio_image_zero_eq_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ((fun S : Finset V ↦ PaperLib.SimpleGraph.cheegerCutRatio G S) ''
      {S : Finset V | 1 ≤ S.card ∧ S.card ≤ 0 ∧ S.card < Fintype.card V}) = ∅ := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  rintro S ⟨⟨h1, h0, _⟩, _⟩
  omega

/-- Every eligible subset `S` (`1 ≤ S.card`, `S.card ≤ k`, `S.card < Fintype.card V`) bounds
`G.smallSetConductance k ≤ PaperLib.SimpleGraph.cheegerCutRatio G S`. -/
theorem smallSetConductance_le_cheegerCutRatio {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} {S : Finset V} (h1 : 1 ≤ S.card) (hk : S.card ≤ k) (hn : S.card < Fintype.card V) :
    G.smallSetConductance k ≤ PaperLib.SimpleGraph.cheegerCutRatio G S :=
  csInf_le (G.bddBelow_cheegerCutRatio_image k) ⟨S, ⟨h1, hk, hn⟩, rfl⟩

/-- Lower-bound introduction for `G.smallSetConductance k` when `1 ≤ k` and `1 < Fintype.card V`.
-/
theorem le_smallSetConductance {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) (hcard : 1 < Fintype.card V) {c : ℝ}
    (hc : ∀ S : Finset V, 1 ≤ S.card → S.card ≤ k → S.card < Fintype.card V →
      c ≤ PaperLib.SimpleGraph.cheegerCutRatio G S) :
    c ≤ G.smallSetConductance k := by
  refine le_csInf (G.nonempty_cheegerCutRatio_image hk hcard) ?_
  rintro _ ⟨S, ⟨h1, hSk, hSn⟩, rfl⟩
  exact hc S h1 hSk hSn

/-- Monotonicity (antitonicity) of `G.smallSetConductance` for `1 ≤ k₁ ≤ k₂`. -/
theorem smallSetConductance_antitone {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    G.smallSetConductance k₂ ≤ G.smallSetConductance k₁ := by
  by_cases hcard : 1 < Fintype.card V
  · refine csInf_le_csInf (G.bddBelow_cheegerCutRatio_image k₂)
      (G.nonempty_cheegerCutRatio_image hk₁ hcard) ?_
    rintro _ ⟨S, ⟨h1, hSk, hSn⟩, rfl⟩
    exact ⟨S, ⟨h1, hSk.trans hk, hSn⟩, rfl⟩
  · have hle1 : Fintype.card V ≤ 1 := by omega
    rw [smallSetConductance_def, smallSetConductance_def,
      G.cheegerCutRatio_image_eq_empty_of_card_le_one hle1 k₁,
      G.cheegerCutRatio_image_eq_empty_of_card_le_one hle1 k₂]

/-- Nonnegativity of `SimpleGraph.smallSetConductance`. -/
theorem smallSetConductance_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ G.smallSetConductance k :=
  Real.sInf_nonneg fun _ ⟨S, _, hS⟩ ↦ hS ▸ PaperLib.SimpleGraph.cheegerCutRatio_nonneg G S

/-- Uniform upper bound `G.smallSetConductance k ≤ 1`. -/
theorem smallSetConductance_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.smallSetConductance k ≤ 1 := by
  by_cases hcard : 1 < Fintype.card V
  · by_cases hk : 1 ≤ k
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      exact (G.smallSetConductance_le_cheegerCutRatio (S := {v}) (by simp) (by simpa using hk)
        (by simpa using hcard)).trans (PaperLib.SimpleGraph.cheegerCutRatio_le_one G {v})
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [smallSetConductance_def, G.cheegerCutRatio_image_zero_eq_empty, Real.sInf_empty]
      norm_num
  · have hle1 : Fintype.card V ≤ 1 := by omega
    rw [smallSetConductance_def, G.cheegerCutRatio_image_eq_empty_of_card_le_one hle1 k,
      Real.sInf_empty]
    norm_num

/-- `PaperLib.SimpleGraph.edgeCheegerConstant G` coincides with
`G.smallSetConductance (Fintype.card V - 1)`. -/
theorem edgeCheegerConstant_eq_smallSetConductance_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    PaperLib.SimpleGraph.edgeCheegerConstant G = G.smallSetConductance (Fintype.card V - 1) := by
  classical
  rw [PaperLib.SimpleGraph.edgeCheegerConstant_def, G.smallSetConductance_def]
  by_cases h2 : 2 ≤ Fintype.card V
  · simp only [h2, ↓reduceIte]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, ⟨hS, hSc⟩, rfl⟩
      have hpos : 0 < Sᶜ.card := Finset.card_pos.mpr hSc
      have := Finset.card_add_card_compl S
      exact ⟨S, ⟨Finset.card_pos.mpr hS, by omega, by omega⟩, rfl⟩
    · rintro ⟨S, ⟨h1, _, hlt⟩, rfl⟩
      refine ⟨S, ⟨Finset.card_pos.mp h1, Finset.card_pos.mp ?_⟩, rfl⟩
      rw [Finset.card_compl]
      omega
  · simp only [h2, ↓reduceIte]
    rw [G.cheegerCutRatio_image_eq_empty_of_card_le_one (by omega), Real.sInf_empty]

/-- For every `1 ≤ k`, `PaperLib.SimpleGraph.edgeCheegerConstant G ≤ G.smallSetConductance k`. -/
theorem edgeCheegerConstant_le_smallSetConductance {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    PaperLib.SimpleGraph.edgeCheegerConstant G ≤ G.smallSetConductance k := by
  rw [G.edgeCheegerConstant_eq_smallSetConductance_sub_one]
  by_cases hcard : 1 < Fintype.card V
  · by_cases hk_le : k ≤ Fintype.card V - 1
    · exact G.smallSetConductance_antitone hk hk_le
    · refine G.le_smallSetConductance hk hcard fun S h1 _ hn ↦ ?_
      exact G.smallSetConductance_le_cheegerCutRatio h1 (Nat.le_sub_one_of_lt hn) hn
  · have hle1 : Fintype.card V ≤ 1 := by omega
    have hn0 : Fintype.card V - 1 = 0 := by omega
    rw [hn0, smallSetConductance_def, smallSetConductance_def,
      G.cheegerCutRatio_image_eq_empty_of_card_le_one hle1 0,
      G.cheegerCutRatio_image_eq_empty_of_card_le_one hle1 k]

end Conductance

/-! ### 3. Strong & Weak Expander Mixing Lemmas and Conductance Lower Bounds -/

section MixingAndConductanceBounds

private lemma abs_dotProduct_normSymmAdjMatrix_mulVec_le {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {x y : V → ℝ}
    (hx : ∑ u : V, x u = 0) :
    |x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)| ≤
      G.normAdjSpectralBound * Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := G.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
  let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hnorm_sq : ∀ z : V → ℝ, z ⬝ᵥ z = ∑ j : Fin (Fintype.card V),
      (b.repr (WithLp.toLp 2 z) j) ^ 2 := fun z ↦ by
    let zL : EuclideanSpace ℝ V := WithLp.toLp 2 z
    calc z ⬝ᵥ z = ‖zL‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [zL, dotProduct, sq]
      _ = ‖b.repr zL‖ ^ 2 := (LinearIsometryEquiv.norm_map b.repr zL).symm ▸ rfl
      _ = ∑ j, (b.repr zL j) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  have hBeig : ∀ j : Fin (Fintype.card V),
      G.normSymmAdjMatrix *ᵥ ⇑(b j) = G.normAdjEigenvalue j • ⇑(b j) := fun j ↦ by
    simpa [b, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, normAdjEigenvalue_def, e] using
      G.isHermitian_normSymmAdjMatrix.mulVec_eigenvectorBasis (e j)
  have hrepr : ∀ (z : V → ℝ) (j : Fin (Fintype.card V)),
      b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix (WithLp.toLp 2 z)) j =
        G.normAdjEigenvalue j * b.repr (WithLp.toLp 2 z) j := fun z j ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    rw [dotProduct_comm, ← G.isSymm_normSymmAdjMatrix.dotProduct_mulVec_comm, hBeig j,
      dotProduct_smul, smul_eq_mul]
  have hbil : x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) =
      ∑ j : Fin (Fintype.card V), G.normAdjEigenvalue j * (b.repr xL j * b.repr yL j) := by
    calc x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)
        = ⟪xL, Matrix.toEuclideanLin G.normSymmAdjMatrix yL⟫_ℝ := by
            rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
      _ = ⟪b.repr xL, b.repr (Matrix.toEuclideanLin G.normSymmAdjMatrix yL)⟫_ℝ :=
            (b.repr.inner_map_map _ _).symm
      _ = ∑ j, G.normAdjEigenvalue j * (b.repr xL j * b.repr yL j) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hrepr y j]
            ring
  let j₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let lam := G.normAdjSpectralBound
  have hterm : ∀ j : Fin (Fintype.card V),
      |G.normAdjEigenvalue j * (b.repr xL j * b.repr yL j)| ≤
        lam * (|b.repr xL j| * |b.repr yL j|) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      by_cases hlam : lam < 1
      · let uL : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
        have hMu : Matrix.toEuclideanLin G.normSymmAdjMatrix uL = uL := by
          apply WithLp.ofLp_injective 2
          change G.normSymmAdjMatrix *ᵥ (1 : V → ℝ) = 1
          rw [G.normSymmAdjMatrix_eq_normAdjMatrix_of_regular hreg hd,
            G.normAdjMatrix_mulVec_one hreg hd]
        have hu_tail : ∀ k : Fin (Fintype.card V), k ≠ j₀ → b.repr uL k = 0 := fun k hk ↦ by
          have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
          have hlt1 : G.normAdjEigenvalue k < 1 :=
            (le_abs_self _).trans_lt
              ((G.abs_normAdjEigenvalue_le_normAdjSpectralBound hk_pos).trans_lt hlam)
          have hmul : G.normAdjEigenvalue k * b.repr uL k = b.repr uL k := by
            rw [← hrepr 1 k]
            exact congrArg (fun z ↦ b.repr z k) hMu
          have hsub0 : (G.normAdjEigenvalue k - 1) * b.repr uL k = 0 := by linarith
          exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hlt1.ne)
        have hdiff_sq : ‖uL - b.repr uL j₀ • b j₀‖ ^ 2 = 0 := by
          rw [← LinearIsometryEquiv.norm_map b.repr, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp only [Real.norm_eq_abs, sq_abs, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, b.repr_self]
          by_cases hk : k = j₀
          · subst hk; simp
          · simp [hk, hu_tail k hk]
        have hu_eq : uL = b.repr uL j₀ • b j₀ :=
          sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
        have hu_ne : uL ≠ 0 := by
          obtain ⟨v₀⟩ := ‹Nonempty V›
          intro h0
          have hv : (1 : ℝ) = 0 := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) h0
          norm_num at hv
        have hc_ne : b.repr uL j₀ ≠ 0 := fun hc0 ↦ hu_ne (by rw [hu_eq, hc0, zero_smul])
        have hinner0 : ⟪uL, xL⟫_ℝ = 0 := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
          simpa [dotProduct, uL] using hx
        have hx0 : b.repr xL j₀ = 0 := by
          rw [b.repr_apply_apply]
          rw [hu_eq, inner_smul_left, starRingEnd_apply, star_trivial] at hinner0
          exact (mul_eq_zero.mp hinner0).resolve_left hc_ne
        rw [hx0, zero_mul, mul_zero, abs_zero]
        exact mul_nonneg G.normAdjSpectralBound_nonneg (by positivity)
      · have h1_le : 1 ≤ lam := le_of_not_gt hlam
        rw [abs_mul, abs_mul, G.normAdjEigenvalue_zero_eq_one, abs_one]
        exact mul_le_mul_of_nonneg_right h1_le (by positivity)
    · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (G.abs_normAdjEigenvalue_le_normAdjSpectralBound hj_pos) (by positivity)
  calc |x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)|
      = |∑ j, G.normAdjEigenvalue j * (b.repr xL j * b.repr yL j)| := by rw [hbil]
    _ ≤ ∑ j, |G.normAdjEigenvalue j * (b.repr xL j * b.repr yL j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, lam * (|b.repr xL j| * |b.repr yL j|) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = lam * ∑ j, |b.repr xL j| * |b.repr yL j| := (Finset.mul_sum ..).symm
    _ ≤ lam * Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
        refine mul_le_mul_of_nonneg_left ?_ G.normAdjSpectralBound_nonneg
        rw [hnorm_sq x, hnorm_sq y]
        refine Real.le_sqrt_of_sq_le ?_
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j ↦ |b.repr xL j|) (fun j ↦ |b.repr yL j|)
        simpa only [sq_abs] using hcs

private lemma centered_indicator_dot_self_compl {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (S : Finset V) :
    let x : V → ℝ := fun v ↦ (if v ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / Fintype.card V
    x ⬝ᵥ x = (S.card : ℝ) * (Sᶜ.card : ℝ) / Fintype.card V := by
  intro x
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c : ℝ := (S.card : ℝ) / Fintype.card V
  have hexp : ∀ v : V, x v * x v =
      (if v ∈ S then (1 : ℝ) else 0) - 2 * c * (if v ∈ S then (1 : ℝ) else 0) + c * c := fun v ↦ by
    dsimp only [x, c]
    split_ifs <;> ring
  have hcompl : (Sᶜ.card : ℝ) = (Fintype.card V : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
  rw [hcompl]
  simp only [dotProduct, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsumS : (∑ v : V, if v ∈ S then (1 : ℝ) else 0) = S.card := by
    simp [Finset.sum_ite_mem]
  rw [hsumS]
  dsimp only [c]
  field_simp [hn_ne]
  ring

private lemma centered_indicator_sum_zero' {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (S : Finset V) :
    ∑ v : V, ((if v ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / Fintype.card V) = 0 := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsumS : (∑ v : V, if v ∈ S then (1 : ℝ) else 0) = S.card := by
    simp [Finset.sum_ite_mem]
  rw [Finset.sum_sub_distrib, hsumS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn_ne]
  ring

/-- **Strong Expander Mixing Lemma**: for any nonempty `d`-regular finite simple graph `G` with
`1 ≤ d` (without requiring connectedness) and any `S, T : Finset V`,
`|e(S, T) - (d / |V|) |S| |T|| ≤ λ(G) (d / |V|) √(|S| |Sᶜ| |T| |Tᶜ|)`. -/
theorem abs_interedges_card_sub_strong {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (S T : Finset V) :
    |((Rel.interedges G.Adj S T).card : ℝ) -
        (d : ℝ) / Fintype.card V * (S.card : ℝ) * (T.card : ℝ)| ≤
      G.normAdjSpectralBound * ((d : ℝ) / Fintype.card V) *
        Real.sqrt ((S.card : ℝ) * (Sᶜ.card : ℝ) * (T.card : ℝ) * (Tᶜ.card : ℝ)) := by
  let n : ℝ := Fintype.card V
  let s : ℝ := S.card
  let t : ℝ := T.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let fS : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
  let fT : V → ℝ := fun v ↦ if v ∈ T then 1 else 0
  let x : V → ℝ := fun u ↦ fS u - s / n
  let y : V → ℝ := fun v ↦ fT v - t / n
  have hx_sum : ∑ u : V, x u = 0 := centered_indicator_sum_zero' S
  have hy_sum : ∑ v : V, y v = 0 := centered_indicator_sum_zero' T
  have hx_dot : x ⬝ᵥ x = s * (Sᶜ.card : ℝ) / n := centered_indicator_dot_self_compl S
  have hy_dot : y ⬝ᵥ y = t * (Tᶜ.card : ℝ) / n := centered_indicator_dot_self_compl T
  have hf_dot : fS ⬝ᵥ (G.normAdjMatrix d *ᵥ fT) =
      ((Rel.interedges G.Adj S T).card : ℝ) / (d : ℝ) := by
    have hcard : ((Rel.interedges G.Adj S T).card : ℝ) =
        ∑ p : V × V, if p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2 then (1 : ℝ) else 0 := by
      have hfilt : Rel.interedges G.Adj S T =
          Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2 := by
        ext ⟨u, v⟩
        simp [Rel.mem_interedges_iff]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
    rw [hcard, Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, G.normAdjMatrix_apply, fS, fT, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ T <;> by_cases huv : G.Adj u v <;>
      simp [hu, hv, huv, div_eq_mul_inv]
  have hN1 : G.normAdjMatrix d *ᵥ (1 : V → ℝ) = 1 := G.normAdjMatrix_mulVec_one hreg hd
  have hx1 : x ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hx_sum
  have hy1 : y ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hy_sum
  have h1Ny : (1 : V → ℝ) ⬝ᵥ (G.normAdjMatrix d *ᵥ y) = 0 := by
    rw [Matrix.IsSymm.dotProduct_mulVec_comm (G.isSymm_normAdjMatrix d), hN1, hy1]
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = n := by simp [dotProduct, n]
  have hfS_eq : fS = x + (s / n) • (1 : V → ℝ) := funext fun u ↦ by simp [fS, x]
  have hfT_eq : fT = y + (t / n) • (1 : V → ℝ) := funext fun v ↦ by simp [fT, y]
  have hbil_eq : fS ⬝ᵥ (G.normAdjMatrix d *ᵥ fT) =
      x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) + s * t / n := by
    rw [hfS_eq, hfT_eq, G.normSymmAdjMatrix_eq_normAdjMatrix_of_regular hreg hd,
      Matrix.mulVec_add, Matrix.mulVec_smul, hN1]
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, hx1, h1Ny, h11,
      smul_eq_mul]
    field_simp [hn_ne]
    ring
  have hdiff_eq : ((Rel.interedges G.Adj S T).card : ℝ) - (d : ℝ) / n * s * t =
      (d : ℝ) * (x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)) := by
    have hdiv : ((Rel.interedges G.Adj S T).card : ℝ) / (d : ℝ) =
        x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y) + s * t / n := hf_dot.symm.trans hbil_eq
    have hmul := congrArg ((d : ℝ) * ·) hdiv
    have hlhs : (d : ℝ) * (((Rel.interedges G.Adj S T).card : ℝ) / (d : ℝ)) =
        ((Rel.interedges G.Adj S T).card : ℝ) := mul_div_cancel₀ _ hd_ne
    rw [hlhs] at hmul
    rw [hmul]
    ring
  have hspec := G.abs_dotProduct_normSymmAdjMatrix_mulVec_le hreg hd (y := y) hx_sum
  have hsqrt_eq : Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) =
      Real.sqrt (s * (Sᶜ.card : ℝ) * t * (Tᶜ.card : ℝ)) / n := by
    have hprod : (x ⬝ᵥ x) * (y ⬝ᵥ y) =
        (s * (Sᶜ.card : ℝ) * t * (Tᶜ.card : ℝ)) / n ^ 2 := by
      rw [hx_dot, hy_dot]
      ring
    rw [hprod, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
  calc |((Rel.interedges G.Adj S T).card : ℝ) - (d : ℝ) / n * s * t|
      = |(d : ℝ) * (x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y))| := by rw [hdiff_eq]
    _ = (d : ℝ) * |x ⬝ᵥ (G.normSymmAdjMatrix *ᵥ y)| := by
        rw [abs_mul, abs_of_pos hd_pos]
    _ ≤ (d : ℝ) * (G.normAdjSpectralBound * Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y))) :=
        mul_le_mul_of_nonneg_left hspec hd_pos.le
    _ = G.normAdjSpectralBound * ((d : ℝ) / n) *
          Real.sqrt (s * (Sᶜ.card : ℝ) * t * (Tᶜ.card : ℝ)) := by
        rw [hsqrt_eq]
        ring

/-- **Weak Expander Mixing Lemma**: for any nonempty `d`-regular finite simple graph `G` with
`1 ≤ d` and any `S, T : Finset V`,
`|e(S, T) - |S| |T| d / |V|| ≤ λ(G) d √(|S| |T|)`. -/
theorem abs_interedges_card_sub_weak {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (S T : Finset V) :
    |((Rel.interedges G.Adj S T).card : ℝ) -
        (S.card : ℝ) * (T.card : ℝ) * (d : ℝ) / Fintype.card V| ≤
      G.normAdjSpectralBound * (d : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  have hSc : (Sᶜ.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (Finset.card_le_univ Sᶜ)
  have hTc : (Tᶜ.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (Finset.card_le_univ Tᶜ)
  have hrad : (S.card : ℝ) * (Sᶜ.card : ℝ) * (T.card : ℝ) * (Tᶜ.card : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 * ((S.card : ℝ) * (T.card : ℝ)) := by
    calc (S.card : ℝ) * (Sᶜ.card : ℝ) * (T.card : ℝ) * (Tᶜ.card : ℝ)
        ≤ (S.card : ℝ) * (Fintype.card V : ℝ) * (T.card : ℝ) * (Fintype.card V : ℝ) := by
          gcongr
      _ = (Fintype.card V : ℝ) ^ 2 * ((S.card : ℝ) * (T.card : ℝ)) := by ring
  have hsqrt : Real.sqrt ((S.card : ℝ) * (Sᶜ.card : ℝ) * (T.card : ℝ) * (Tᶜ.card : ℝ)) ≤
      (Fintype.card V : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
    calc Real.sqrt ((S.card : ℝ) * (Sᶜ.card : ℝ) * (T.card : ℝ) * (Tᶜ.card : ℝ))
        ≤ Real.sqrt ((Fintype.card V : ℝ) ^ 2 * ((S.card : ℝ) * (T.card : ℝ))) :=
          Real.sqrt_le_sqrt hrad
      _ = (Fintype.card V : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  have hstrong := G.abs_interedges_card_sub_strong hreg hd S T
  have hpre : G.normAdjSpectralBound * ((d : ℝ) / Fintype.card V) ≥ 0 :=
    mul_nonneg G.normAdjSpectralBound_nonneg (by positivity)
  calc |((Rel.interedges G.Adj S T).card : ℝ) -
          (S.card : ℝ) * (T.card : ℝ) * (d : ℝ) / Fintype.card V|
      = |((Rel.interedges G.Adj S T).card : ℝ) -
          (d : ℝ) / Fintype.card V * (S.card : ℝ) * (T.card : ℝ)| := by ring_nf
    _ ≤ G.normAdjSpectralBound * ((d : ℝ) / Fintype.card V) *
          Real.sqrt ((S.card : ℝ) * (Sᶜ.card : ℝ) * (T.card : ℝ) * (Tᶜ.card : ℝ)) := hstrong
    _ ≤ G.normAdjSpectralBound * ((d : ℝ) / Fintype.card V) *
          ((Fintype.card V : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt hpre
    _ = G.normAdjSpectralBound * (d : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
        field_simp [hn_ne]

private lemma abs_edgeCutCount_sub_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (S : Finset V) :
    |(G.edgeCutCount S : ℝ) -
        (d : ℝ) / Fintype.card V * (S.card : ℝ) * (Sᶜ.card : ℝ)| ≤
      G.normAdjSpectralBound * ((d : ℝ) / Fintype.card V) *
        ((S.card : ℝ) * (Sᶜ.card : ℝ)) := by
  have hstrong := G.abs_interedges_card_sub_strong hreg hd S Sᶜ
  have hcut : (G.edgeCutCount S : ℝ) = ((Rel.interedges G.Adj S Sᶜ).card : ℝ) := by
    rw [G.edgeCutCount_def]
    rfl
  have hrad : (S.card : ℝ) * (Sᶜ.card : ℝ) * (Sᶜ.card : ℝ) * (Sᶜᶜ.card : ℝ) =
      ((S.card : ℝ) * (Sᶜ.card : ℝ)) ^ 2 := by
    rw [compl_compl]
    ring
  rw [← hcut, hrad, Real.sqrt_sq (by positivity)] at hstrong
  exact hstrong

/-- Lower bound on edge cuts in a regular graph:
`(1 - λ(G)) (d / |V|) |S| |Sᶜ| ≤ G.edgeCutCount S`. -/
theorem le_interedges_compl {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (S : Finset V) :
    (1 - G.normAdjSpectralBound) * ((d : ℝ) / Fintype.card V) *
        (S.card : ℝ) * (Sᶜ.card : ℝ) ≤
      (G.edgeCutCount S : ℝ) := by
  have habs := (abs_sub_le_iff.mp (G.abs_edgeCutCount_sub_le hreg hd S)).2
  linarith

/-- Upper bound on edge cuts in a regular graph:
`G.edgeCutCount S ≤ (1 + λ(G)) (d / |V|) |S| |Sᶜ|`. -/
theorem interedges_compl_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (S : Finset V) :
    (G.edgeCutCount S : ℝ) ≤
      (1 + G.normAdjSpectralBound) * ((d : ℝ) / Fintype.card V) *
        (S.card : ℝ) * (Sᶜ.card : ℝ) := by
  have habs := (abs_sub_le_iff.mp (G.abs_edgeCutCount_sub_le hreg hd S)).1
  linarith

/-- Spectral lower bound on subset conductance in a `d`-regular graph (`1 ≤ d`) for subsets `S`
with `1 ≤ S.card` and `2 * S.card ≤ Fintype.card V`:
`(1 - λ(G)) (1 - |S| / |V|) ≤ PaperLib.SimpleGraph.cheegerCutRatio G S`. -/
theorem le_cheegerCutRatio_of_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {S : Finset V}
    (hS1 : 1 ≤ S.card) (hS2 : 2 * S.card ≤ Fintype.card V) :
    (1 - G.normAdjSpectralBound) * (1 - (S.card : ℝ) / Fintype.card V) ≤
      PaperLib.SimpleGraph.cheegerCutRatio G S := by
  classical
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS1
  have hds_pos : (0 : ℝ) < (d : ℝ) * S.card := mul_pos hd_pos hs_pos
  have hcut_lb := G.le_interedges_compl hreg hd S
  have hcut_eq := (G.cheegerCutRatio_eq_of_regular_of_card_le_half hreg hd hS1 hS2).1
  have hcompl : (Sᶜ.card : ℝ) = (Fintype.card V : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
  have hscaled : (1 - G.normAdjSpectralBound) * (1 - (S.card : ℝ) / Fintype.card V) *
      ((d : ℝ) * S.card) ≤ PaperLib.SimpleGraph.cheegerCutRatio G S * ((d : ℝ) * S.card) := by
    calc (1 - G.normAdjSpectralBound) * (1 - (S.card : ℝ) / Fintype.card V) *
          ((d : ℝ) * S.card)
        = (1 - G.normAdjSpectralBound) * ((d : ℝ) / Fintype.card V) *
            (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by
          field_simp [hn_ne]
      _ = (1 - G.normAdjSpectralBound) * ((d : ℝ) / Fintype.card V) *
            (S.card : ℝ) * (Sᶜ.card : ℝ) := by rw [hcompl]
      _ ≤ (G.edgeCutCount S : ℝ) := hcut_lb
      _ = PaperLib.SimpleGraph.cheegerCutRatio G S * ((d : ℝ) * S.card) := by rw [hcut_eq]; ring
  exact le_of_mul_le_mul_right hscaled hds_pos

/-- Spectral lower bound on `k`-small-set conductance in a `d`-regular graph (`1 ≤ d`) for
`1 ≤ k`, `2 * k ≤ Fintype.card V`, and `k < Fintype.card V`:
`(1 - λ(G)) (1 - k / |V|) ≤ G.smallSetConductance k`. -/
theorem le_smallSetConductance_of_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ Fintype.card V) (hkn : k < Fintype.card V) :
    (1 - G.normAdjSpectralBound) * (1 - (k : ℝ) / Fintype.card V) ≤
      G.smallSetConductance k := by
  have hcard : 1 < Fintype.card V := lt_of_le_of_lt hk1 hkn
  refine G.le_smallSetConductance hk1 hcard fun S hS1 hSk _ ↦ ?_
  have hS2 : 2 * S.card ≤ Fintype.card V := by omega
  have hgap : 0 ≤ 1 - G.normAdjSpectralBound := sub_nonneg.mpr G.normAdjSpectralBound_le_one
  have hfrac : 1 - (k : ℝ) / Fintype.card V ≤ 1 - (S.card : ℝ) / Fintype.card V :=
    sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hSk) (Nat.cast_nonneg _)) 1
  calc (1 - G.normAdjSpectralBound) * (1 - (k : ℝ) / Fintype.card V)
      ≤ (1 - G.normAdjSpectralBound) * (1 - (S.card : ℝ) / Fintype.card V) :=
        mul_le_mul_of_nonneg_left hfrac hgap
    _ ≤ PaperLib.SimpleGraph.cheegerCutRatio G S := G.le_cheegerCutRatio_of_regular hreg hd hS1 hS2

/-- Spectral lower bound on global conductance in a nonempty `d`-regular graph (`1 ≤ d`):
`(1 - λ(G)) / 2 ≤ PaperLib.SimpleGraph.edgeCheegerConstant G`. -/
theorem one_sub_normAdjSpectralBound_div_two_le_edgeCheegerConstant {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    (1 - G.normAdjSpectralBound) / 2 ≤ PaperLib.SimpleGraph.edgeCheegerConstant G := by
  classical
  have hcard : 1 < Fintype.card V := G.one_lt_card_of_regular hreg hd
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hgap : 0 ≤ 1 - G.normAdjSpectralBound := sub_nonneg.mpr G.normAdjSpectralBound_le_one
  rw [PaperLib.SimpleGraph.edgeCheegerConstant_def]
  simp only [show 2 ≤ Fintype.card V by omega, ↓reduceIte]
  have hne : ((fun S ↦ PaperLib.SimpleGraph.cheegerCutRatio G S) ''
      {S : Finset V | S.Nonempty ∧ Sᶜ.Nonempty}).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hSc : ({v} : Finset V)ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
      omega
    exact ⟨PaperLib.SimpleGraph.cheegerCutRatio G {v}, {v},
      ⟨Finset.singleton_nonempty v, hSc⟩, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨S, ⟨hS, hSc⟩, rfl⟩
  have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hS
  by_cases hhalf : 2 * S.card ≤ Fintype.card V
  · have hle : (1 : ℝ) / 2 ≤ 1 - (S.card : ℝ) / Fintype.card V := by
      have h2s : (2 : ℝ) * S.card ≤ Fintype.card V := by exact_mod_cast hhalf
      rw [le_sub_comm, div_le_iff₀ hn_pos]
      linarith
    calc (1 - G.normAdjSpectralBound) / 2
        = (1 - G.normAdjSpectralBound) * (1 / 2) := by ring
      _ ≤ (1 - G.normAdjSpectralBound) * (1 - (S.card : ℝ) / Fintype.card V) :=
          mul_le_mul_of_nonneg_left hle hgap
      _ ≤ PaperLib.SimpleGraph.cheegerCutRatio G S :=
          G.le_cheegerCutRatio_of_regular hreg hd hS1 hhalf
  · have hSc1 : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hSc
    have hSc2 : 2 * Sᶜ.card ≤ Fintype.card V := by rw [Finset.card_compl]; omega
    have hle : (1 : ℝ) / 2 ≤ 1 - (Sᶜ.card : ℝ) / Fintype.card V := by
      have h2s : (2 : ℝ) * Sᶜ.card ≤ Fintype.card V := by exact_mod_cast hSc2
      rw [le_sub_comm, div_le_iff₀ hn_pos]
      linarith
    calc (1 - G.normAdjSpectralBound) / 2
        = (1 - G.normAdjSpectralBound) * (1 / 2) := by ring
      _ ≤ (1 - G.normAdjSpectralBound) * (1 - (Sᶜ.card : ℝ) / Fintype.card V) :=
          mul_le_mul_of_nonneg_left hle hgap
      _ ≤ PaperLib.SimpleGraph.cheegerCutRatio G Sᶜ :=
          G.le_cheegerCutRatio_of_regular hreg hd hSc1 hSc2
      _ = PaperLib.SimpleGraph.cheegerCutRatio G S := PaperLib.SimpleGraph.cheegerCutRatio_compl G S

end MixingAndConductanceBounds

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma cheegerCutRatio_completeGraph_fin_three (T : Finset (Fin 3))
    (hT1 : 1 ≤ T.card) (hTn : T.card < 3) :
    PaperLib.SimpleGraph.cheegerCutRatio (⊤ : SimpleGraph (Fin 3)) T = 1 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using IsRegularOfDegree.top (V := Fin 3)
  have hcut : (⊤ : SimpleGraph (Fin 3)).edgeCutCount T = 2 := by
    rw [edgeCutCount_eq_card_filter]
    fin_cases T <;> simp at hT1 hTn <;> decide
  have hmin : min (PaperLib.SimpleGraph.volume (⊤ : SimpleGraph (Fin 3)) T)
      (PaperLib.SimpleGraph.volume (⊤ : SimpleGraph (Fin 3)) Tᶜ) = 2 := by
    rw [PaperLib.SimpleGraph.IsRegularOfDegree.volume_eq hreg T,
      PaperLib.SimpleGraph.IsRegularOfDegree.volume_eq hreg Tᶜ, Finset.card_compl]
    change min (T.card * 2) ((3 - T.card) * 2) = 2
    omega
  rw [cheegerCutRatio_eq_div_edgeCutCount, ← Nat.cast_min, hcut, hmin]
  norm_num

/-- Concrete witness on `K_3 = ⊤ : SimpleGraph (Fin 3)`:
`normAdjSpectralBound = 1 / 2`, `cheegerCutRatio {0} = 1`, `edgeCheegerConstant = 1`, and exact
equality in the upper cut bound `interedges_compl_le` for `{0}`. -/
theorem expanderMixing_witness_completeGraph_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let S : Finset (Fin 3) := {0}
    G.normAdjSpectralBound = 1 / 2 ∧
      PaperLib.SimpleGraph.cheegerCutRatio G S = 1 ∧
      PaperLib.SimpleGraph.edgeCheegerConstant G = 1 ∧
      (G.edgeCutCount S : ℝ) =
        (1 + G.normAdjSpectralBound) * ((2 : ℝ) / Fintype.card (Fin 3)) *
          (S.card : ℝ) * (Sᶜ.card : ℝ) := by
  intro G S
  have hreg : G.IsRegularOfDegree 2 := by simpa using IsRegularOfDegree.top (V := Fin 3)
  have hlam : G.normAdjSpectralBound = 1 / 2 := by
    rw [G.normAdjSpectralBound_eq_max_normAdjMatrix hreg (by norm_num)]
    have h1 : ((⊤ : SimpleGraph (Fin 3)).isHermitian_normAdjMatrix 2).eigenvalues₀
        ⟨1, G.one_lt_card_of_regular hreg (by norm_num)⟩ = -1 / 2 := by
      rw [eigenvalues₀_normAdjMatrix_completeGraph_fin_three]
      rfl
    have h2 : ((⊤ : SimpleGraph (Fin 3)).isHermitian_normAdjMatrix 2).eigenvalues₀
        ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = -1 / 2 := by
      rw [eigenvalues₀_normAdjMatrix_completeGraph_fin_three]
      rfl
    rw [h1, h2]
    norm_num
  have hcut : G.edgeCutCount S = 2 := by
    rw [G.edgeCutCount_eq_card_filter]
    decide
  have hS_cond : PaperLib.SimpleGraph.cheegerCutRatio G S = 1 :=
    cheegerCutRatio_completeGraph_fin_three S (by decide) (by decide)
  have hG_cond : PaperLib.SimpleGraph.edgeCheegerConstant G = 1 := by
    refine le_antisymm
      ((PaperLib.SimpleGraph.edgeCheegerConstant_le_cheegerCutRatio G (by decide)
        (by decide)).trans_eq hS_cond) ?_
    rw [PaperLib.SimpleGraph.edgeCheegerConstant_def]
    simp only [show 2 ≤ Fintype.card (Fin 3) by decide, ↓reduceIte]
    refine le_csInf ⟨1, {0}, ⟨by decide, by decide⟩, hS_cond⟩ ?_
    rintro _ ⟨T, ⟨hT, hTc⟩, rfl⟩
    have hT1 : 1 ≤ T.card := Finset.card_pos.mpr hT
    have hTn : T.card < 3 := by
      have hpos : 0 < Tᶜ.card := Finset.card_pos.mpr hTc
      rw [Finset.card_compl, Fintype.card_fin] at hpos
      omega
    exact (cheegerCutRatio_completeGraph_fin_three T hT1 hTn).ge
  have hSc : Sᶜ.card = 2 := by decide
  refine ⟨hlam, hS_cond, hG_cond, ?_⟩
  rw [hcut, hlam, hSc]
  norm_num [S]

/-- Disconnected `1`-regular simple graph on `Fin 4` consisting of two disjoint edges
`{0, 1}` and `{2, 3}`. -/
def twoDisjointEdges : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.val / 2 = v.val / 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `SimpleGraph.twoDisjointEdges`. -/
@[simp, grind =]
theorem twoDisjointEdges_adj (u v : Fin 4) :
    twoDisjointEdges.Adj u v ↔ u ≠ v ∧ u.val / 2 = v.val / 2 := .rfl

/-- Decidable adjacency instance for `SimpleGraph.twoDisjointEdges`. -/
instance instDecidableRelTwoDisjointEdges : DecidableRel twoDisjointEdges.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val / 2 = v.val / 2))

/-- `twoDisjointEdges` is `1`-regular. -/
theorem isRegularOfDegree_twoDisjointEdges : twoDisjointEdges.IsRegularOfDegree 1 := by
  intro v
  rw [← twoDisjointEdges.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

/-- Disconnected boundary witness on `twoDisjointEdges` (`Fin 4`):
`normAdjSpectralBound = 1`, `cheegerCutRatio {0, 1} = 0`, `edgeCheegerConstant = 0`, and equality
`0 = 0` in `le_cheegerCutRatio_of_regular`. -/
theorem expanderMixing_witness_twoDisjointEdges :
    let S : Finset (Fin 4) := {0, 1}
    twoDisjointEdges.normAdjSpectralBound = 1 ∧
      PaperLib.SimpleGraph.cheegerCutRatio twoDisjointEdges S = 0 ∧
      PaperLib.SimpleGraph.edgeCheegerConstant twoDisjointEdges = 0 ∧
      (1 - twoDisjointEdges.normAdjSpectralBound) *
          (1 - (S.card : ℝ) / Fintype.card (Fin 4)) =
        PaperLib.SimpleGraph.cheegerCutRatio twoDisjointEdges S := by
  intro S
  have hnotconn : ¬ twoDisjointEdges.Connected := by
    intro hconn
    have hadj_div : ∀ {u v : Fin 4}, twoDisjointEdges.Adj u v → u.val / 2 = v.val / 2 :=
      fun h ↦ h.2
    have hwalk_div : ∀ {u v : Fin 4}, twoDisjointEdges.Walk u v → u.val / 2 = v.val / 2 :=
      @fun u v w ↦ by
        induction w with
        | nil => rfl
        | cons hadj _ ih => exact (hadj_div hadj).trans ih
    obtain ⟨w⟩ := hconn 0 2
    have hdiv := hwalk_div w
    revert hdiv
    decide
  have hμ1 : twoDisjointEdges.normAdjEigenvalue ⟨1, by norm_num⟩ = 1 :=
    (twoDisjointEdges.normAdjEigenvalue_one_eq_one_iff (by norm_num)).mpr hnotconn
  have hlam : twoDisjointEdges.normAdjSpectralBound = 1 := by
    refine le_antisymm twoDisjointEdges.normAdjSpectralBound_le_one ?_
    have hle := twoDisjointEdges.abs_normAdjEigenvalue_le_normAdjSpectralBound
      (i := ⟨1, by norm_num⟩) Nat.one_pos
    rwa [hμ1, abs_one] at hle
  have hcut : twoDisjointEdges.edgeCutCount S = 0 := by
    rw [twoDisjointEdges.edgeCutCount_eq_card_filter]
    decide
  have hS_cond : PaperLib.SimpleGraph.cheegerCutRatio twoDisjointEdges S = 0 := by
    rw [cheegerCutRatio_eq_div_edgeCutCount, hcut, Nat.cast_zero, zero_div]
  have hG_cond : PaperLib.SimpleGraph.edgeCheegerConstant twoDisjointEdges = 0 :=
    le_antisymm
      ((PaperLib.SimpleGraph.edgeCheegerConstant_le_cheegerCutRatio twoDisjointEdges (by decide)
        (by decide)).trans_eq hS_cond)
      (PaperLib.SimpleGraph.edgeCheegerConstant_nonneg twoDisjointEdges)
  refine ⟨hlam, hS_cond, hG_cond, ?_⟩
  rw [hlam, hS_cond]
  ring

/-- The connected `4`-regular prism graph `K_4 □ K_2` on `Fin 4 × Fin 2`. -/
def prismK4 : SimpleGraph (Fin 4 × Fin 2) where
  Adj u v := (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h ↦
    h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1 rfl; exact h2 rfl]⟩

/-- Definitional characterization of adjacency in `SimpleGraph.prismK4`. -/
@[simp, grind =]
theorem prismK4_adj (u v : Fin 4 × Fin 2) :
    prismK4.Adj u v ↔ (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := .rfl

/-- Decidable adjacency instance for `SimpleGraph.prismK4`. -/
instance instDecidableRelPrismK4 : DecidableRel prismK4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)))

/-- `prismK4` is `4`-regular. -/
theorem isRegularOfDegree_prismK4 : prismK4.IsRegularOfDegree 4 := by
  intro v
  rw [← prismK4.card_neighborFinset_eq_degree]
  rcases v with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma prismK4_connected : prismK4.Connected := by
  refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ ?_⟩
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hb : b₁ = b₂
    · subst hb; exact Reachable.refl _
    · exact Adj.reachable (Or.inr ⟨rfl, hb⟩)
  · have h1 : prismK4.Adj (a₁, b₁) (a₂, b₁) := Or.inl ⟨ha, rfl⟩
    by_cases hb : b₁ = b₂
    · subst hb; exact h1.reachable
    · exact h1.reachable.trans (Adj.reachable (Or.inr ⟨rfl, hb⟩))

private lemma prismK4_adjMatrix_mulVec_apply (f : Fin 4 × Fin 2 → ℝ) (a : Fin 4) (b : Fin 2) :
    (prismK4.adjMatrix ℝ *ᵥ f) (a, b) = (∑ a' : Fin 4, f (a', b)) - f (a, b) + f (a, 1 - b) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, adjMatrix_apply, prismK4_adj]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four] <;> ring

private lemma prismK4_adj_eig_abs_le {y : Fin 4 × Fin 2 → ℝ} (hy_ne : y ≠ 0)
    (hy_sum : ∑ u : Fin 4 × Fin 2, y u = 0)
    {θ : ℝ} (heig : prismK4.adjMatrix ℝ *ᵥ y = θ • y) :
    |θ| ≤ 2 := by
  let c : ℝ := (∑ a : Fin 4, (y (a, 0) - y (a, 1)) / 2) / 4
  let w : Fin 4 × Fin 2 → ℝ := fun u ↦ if u.2 = 0 then c else -c
  let yPlus : Fin 4 × Fin 2 → ℝ := fun u ↦ (y (u.1, 0) + y (u.1, 1)) / 2
  let zMinus : Fin 4 × Fin 2 → ℝ := fun u ↦ (y (u.1, u.2) - y (u.1, 1 - u.2)) / 2 - w u
  have hy_split : ∀ a b, y (a, b) = w (a, b) + yPlus (a, b) + zMinus (a, b) := by
    intro a b
    fin_cases b <;> simp [w, yPlus, zMinus] <;> ring
  have hw_action : ∀ a b, (prismK4.adjMatrix ℝ *ᵥ w) (a, b) = 2 * w (a, b) := by
    intro a b
    rw [prismK4_adjMatrix_mulVec_apply]
    fin_cases b <;> simp [w] <;> ring
  have hyPlus_sum : ∑ a : Fin 4, yPlus (a, 0) = 0 := by
    have hprod : ∑ u : Fin 4 × Fin 2, y u = ∑ a : Fin 4, (y (a, 0) + y (a, 1)) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ ↦ Fin.sum_univ_two _
    have hsum2 : ∑ a : Fin 4, (y (a, 0) + y (a, 1)) = 0 := hprod.symm.trans hy_sum
    simp only [yPlus, ← Finset.sum_div, hsum2, zero_div]
  have hyPlus_action : ∀ a b, (prismK4.adjMatrix ℝ *ᵥ yPlus) (a, b) = 0 := by
    intro a b
    rw [prismK4_adjMatrix_mulVec_apply]
    have hsum_b : ∑ a' : Fin 4, yPlus (a', b) = 0 := by
      simpa [yPlus] using hyPlus_sum
    have hsym_b : yPlus (a, 1 - b) = yPlus (a, b) := by simp [yPlus]
    linarith
  have hzMinus_sum : ∀ b : Fin 2, ∑ a : Fin 4, zMinus (a, b) = 0 := by
    intro b
    fin_cases b <;> simp [zMinus, w, c, Fin.sum_univ_four] <;> ring
  have hzMinus_action : ∀ a b, (prismK4.adjMatrix ℝ *ᵥ zMinus) (a, b) = -2 * zMinus (a, b) := by
    intro a b
    rw [prismK4_adjMatrix_mulVec_apply, hzMinus_sum b]
    fin_cases b <;> simp [zMinus, w] <;> ring
  have hy_fun : y = w + yPlus + zMinus := funext fun ⟨a, b⟩ ↦ hy_split a b
  have hAy_fun : prismK4.adjMatrix ℝ *ᵥ y = (2 : ℝ) • w - (2 : ℝ) • zMinus := by
    ext ⟨a, b⟩
    have hadd : (prismK4.adjMatrix ℝ *ᵥ y) (a, b) =
        (prismK4.adjMatrix ℝ *ᵥ w) (a, b) + (prismK4.adjMatrix ℝ *ᵥ yPlus) (a, b) +
          (prismK4.adjMatrix ℝ *ᵥ zMinus) (a, b) := by
      rw [hy_fun, Matrix.mulVec_add, Matrix.mulVec_add]
      rfl
    rw [hadd, hw_action, hyPlus_action, hzMinus_action]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hw_yPlus : w ⬝ᵥ yPlus = 0 := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, w, yPlus, ↓reduceIte, h10]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    ring
  have hz_yPlus : zMinus ⬝ᵥ yPlus = 0 := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, zMinus, w, yPlus, ↓reduceIte, h10, sub_zero, sub_self]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    ring
  have hw_zMinus : w ⬝ᵥ zMinus = 0 := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.sum_univ_two, w, ↓reduceIte, h10, ← Finset.mul_sum, hzMinus_sum,
      mul_zero, add_zero]
  have hy_dot : y ⬝ᵥ y = w ⬝ᵥ w + yPlus ⬝ᵥ yPlus + zMinus ⬝ᵥ zMinus := by
    have hyP_w : yPlus ⬝ᵥ w = 0 := (dotProduct_comm _ _).trans hw_yPlus
    have hyP_z : yPlus ⬝ᵥ zMinus = 0 := (dotProduct_comm _ _).trans hz_yPlus
    have hz_w : zMinus ⬝ᵥ w = 0 := (dotProduct_comm _ _).trans hw_zMinus
    calc y ⬝ᵥ y
        = (w + yPlus + zMinus) ⬝ᵥ (w + yPlus + zMinus) := by rw [hy_fun]
      _ = w ⬝ᵥ w + yPlus ⬝ᵥ yPlus + zMinus ⬝ᵥ zMinus := by
          simp only [add_dotProduct, dotProduct_add, hw_yPlus, hz_yPlus, hw_zMinus,
            hyP_w, hyP_z, hz_w]
          ring
  have hAy_dot : (prismK4.adjMatrix ℝ *ᵥ y) ⬝ᵥ (prismK4.adjMatrix ℝ *ᵥ y) =
      4 * (w ⬝ᵥ w) + 4 * (zMinus ⬝ᵥ zMinus) := by
    have hz_w : zMinus ⬝ᵥ w = 0 := (dotProduct_comm _ _).trans hw_zMinus
    rw [hAy_fun]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      hw_zMinus, hz_w, smul_eq_mul]
    ring
  have hAy_eig : (prismK4.adjMatrix ℝ *ᵥ y) ⬝ᵥ (prismK4.adjMatrix ℝ *ᵥ y) =
      θ ^ 2 * (y ⬝ᵥ y) := by
    rw [heig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hyP_nn : 0 ≤ yPlus ⬝ᵥ yPlus :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hle_dot : θ ^ 2 * (y ⬝ᵥ y) ≤ 4 * (y ⬝ᵥ y) := by
    linarith
  have hy_pos : 0 < y ⬝ᵥ y := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy_ne
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨u₀, Finset.mem_univ u₀, mul_self_pos.mpr hu₀⟩
  have hsq_le : θ ^ 2 ≤ 2 ^ 2 := by
    have h4 : θ ^ 2 ≤ 4 := le_of_mul_le_mul_right hle_dot hy_pos
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by norm_num))

/-- Concrete connected non-bipartite `4`-regular witness on `prismK4` (`K_4 □ K_2` on
`Fin 4 × Fin 2`): `normAdjSpectralBound = 1 / 2`, `cheegerCutRatio S = 1 / 4` for the half-prism
`S = Finset.univ.filter (fun u ↦ u.2 = 0)`, and exact non-degenerate equality in
`le_cheegerCutRatio_of_regular`. -/
theorem expanderMixing_witness_prismK4 :
    let S : Finset (Fin 4 × Fin 2) := Finset.univ.filter (fun u ↦ u.2 = 0)
    prismK4.IsRegularOfDegree 4 ∧
      prismK4.Connected ∧
      prismK4.normAdjSpectralBound = 1 / 2 ∧
      PaperLib.SimpleGraph.cheegerCutRatio prismK4 S = 1 / 4 ∧
      (1 - prismK4.normAdjSpectralBound) *
          (1 - (S.card : ℝ) / Fintype.card (Fin 4 × Fin 2)) =
        PaperLib.SimpleGraph.cheegerCutRatio prismK4 S := by
  intro S
  have hreg : prismK4.IsRegularOfDegree 4 := isRegularOfDegree_prismK4
  have hconn : prismK4.Connected := prismK4_connected
  have hS1 : 1 ≤ S.card := by decide
  have hS2 : 2 * S.card ≤ Fintype.card (Fin 4 × Fin 2) := by decide
  have hcut : prismK4.edgeCutCount S = 4 := by
    rw [prismK4.edgeCutCount_eq_card_filter]
    decide
  have hS_cond : PaperLib.SimpleGraph.cheegerCutRatio prismK4 S = 1 / 4 := by
    have hcond := (prismK4.cheegerCutRatio_eq_of_regular_of_card_le_half hreg (by norm_num)
      hS1 hS2).2
    have hScard : S.card = 4 := by decide
    rw [hcond, hcut, hScard]
    norm_num
  have hlam_ge : 1 / 2 ≤ prismK4.normAdjSpectralBound := by
    have hle := prismK4.le_cheegerCutRatio_of_regular hreg (by norm_num) hS1 hS2
    have hScard : (S.card : ℝ) = 4 := by norm_num [show S.card = 4 by decide]
    have hVcard : (Fintype.card (Fin 4 × Fin 2) : ℝ) = 8 := by norm_num
    rw [hS_cond, hScard, hVcard] at hle
    linarith
  have hmat : prismK4.normSymmAdjMatrix = prismK4.normAdjMatrix 4 := by
    have h := prismK4.normSymmAdjMatrix_eq_normAdjMatrix_of_regular hreg (by norm_num)
    norm_num at h
    exact h
  have hlam_le : prismK4.normAdjSpectralBound ≤ 1 / 2 := by
    rw [prismK4.normAdjSpectralBound_def]
    split_ifs with hcard
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      have hi_pos : 0 < (i : ℕ) := (Finset.mem_filter.mp hi).2
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 4 × Fin 2)))
      let b := prismK4.isHermitian_normSymmAdjMatrix.eigenvectorBasis.reindex e.symm
      let y : Fin 4 × Fin 2 → ℝ := ⇑(b i)
      have hy_ne : y ≠ 0 := by
        intro h0
        have hb0 : b i = 0 := by ext u; exact congrFun h0 u
        exact b.orthonormal.ne_zero i hb0
      have hy_eig_symm : prismK4.normSymmAdjMatrix *ᵥ y = prismK4.normAdjEigenvalue i • y := by
        simpa [y, b, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, normAdjEigenvalue_def, e]
          using prismK4.isHermitian_normSymmAdjMatrix.mulVec_eigenvectorBasis (e i)
      have hy_eig_norm : prismK4.normAdjMatrix 4 *ᵥ y = prismK4.normAdjEigenvalue i • y := by
        rwa [← hmat]
      have hy_eig_adj : prismK4.adjMatrix ℝ *ᵥ y = ((4 : ℝ) * prismK4.normAdjEigenvalue i) • y :=
        (prismK4.normAdjMatrix_mulVec_eq_smul_iff (by norm_num) y _).mp hy_eig_norm
      let j₀ : Fin (Fintype.card (Fin 4 × Fin 2)) := ⟨0, Fintype.card_pos⟩
      have hj0_ne : j₀ ≠ i := fun h ↦ by
        have := Fin.ext_iff.mp h
        dsimp [j₀] at this
        omega
      have hb0_eig_symm : prismK4.normSymmAdjMatrix *ᵥ ⇑(b j₀) = (1 : ℝ) • ⇑(b j₀) := by
        have h0 := prismK4.isHermitian_normSymmAdjMatrix.mulVec_eigenvectorBasis (e j₀)
        have hzero : prismK4.normAdjEigenvalue ⟨0, Fintype.card_pos⟩ = 1 :=
          prismK4.normAdjEigenvalue_zero_eq_one
        have heig0 : prismK4.isHermitian_normSymmAdjMatrix.eigenvalues (e j₀) = 1 := by
          rw [prismK4.isHermitian_normSymmAdjMatrix.eigenvalues_apply_equivOfCardEq]
          exact hzero
        simpa [b, heig0] using h0
      have hb0_mem : b j₀ ∈ prismK4.adjEuclideanEigenspace ((4 : ℕ) : ℝ) := by
        rw [← mul_one ((4 : ℕ) : ℝ),
          ← prismK4.toEuclideanLin_normAdjMatrix_eq_smul_iff (by norm_num) _ 1]
        ext u
        have h1 : prismK4.normAdjMatrix 4 *ᵥ ⇑(b j₀) = (1 : ℝ) • ⇑(b j₀) := by
          rwa [← hmat]
        simpa [Matrix.toLpLin_apply] using congrFun h1 u
      have hspan := hconn.adjEuclideanEigenspace_degree_eq_span_one hreg
      rw [hspan, Submodule.mem_span_singleton] at hb0_mem
      obtain ⟨c0, hc0⟩ := hb0_mem
      have hc0_ne : c0 ≠ 0 := fun h ↦ by
        rw [h, zero_smul] at hc0
        exact b.orthonormal.ne_zero j₀ hc0.symm
      have horth : ⟪b j₀, b i⟫_ℝ = 0 := b.orthonormal.2 hj0_ne
      have hy_sum : ∑ u : Fin 4 × Fin 2, y u = 0 := by
        rw [← hc0, inner_smul_left, starRingEnd_apply, star_trivial, mul_eq_zero] at horth
        have h1_inner : ⟪WithLp.toLp 2 (fun _ : Fin 4 × Fin 2 ↦ (1 : ℝ)), b i⟫_ℝ = 0 :=
          horth.resolve_left hc0_ne
        rw [PiLp.inner_apply] at h1_inner
        simpa [y] using h1_inner
      have habs_le : |(4 : ℝ) * prismK4.normAdjEigenvalue i| ≤ 2 :=
        prismK4_adj_eig_abs_le hy_ne hy_sum hy_eig_adj
      rw [abs_mul, abs_of_pos (by norm_num)] at habs_le
      linarith
    · omega
  have hlam : prismK4.normAdjSpectralBound = 1 / 2 := le_antisymm hlam_le hlam_ge
  refine ⟨hreg, hconn, hlam, hS_cond, ?_⟩
  have hScard : (S.card : ℝ) = 4 := by norm_num [show S.card = 4 by decide]
  have hVcard : (Fintype.card (Fin 4 × Fin 2) : ℝ) = 8 := by norm_num
  rw [hlam, hS_cond, hScard, hVcard]
  norm_num

end Witnesses

end SimpleGraph
