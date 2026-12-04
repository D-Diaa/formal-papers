/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.AtomBondSum
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.TopologicalIndex.AtomBondStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Joins and Turán Graphs for the Atom-Bond Sum-Connectivity Index

Reusable (under standard Lean axioms) structural invariants and exact ABS evaluations for complete
joins $\overline{K}_\alpha \vee K_m$, complete multipartite graphs, and Turán graphs
$T_{n, \chi}$:

1. **Complete joins $\overline{K}_\alpha \vee K_{n - \alpha}$ (`JoinClique`)**:
   - Connectedness (`SimpleGraph.connected_join_bot_top`), independence number
     (`SimpleGraph.indepNum_join_bot_top`), and exact ABS evaluation
     (`SimpleGraph.absIndex_join_bot_top`, `SimpleGraph.absIndex_join_bot_top_of_lt`).
2. **Complete multipartite and Turán graphs $T_{n, \chi}$ (`TuranABS`)**:
   - Exact ABS formula for `SimpleGraph.completeMultipartiteGraphFin`
     (`SimpleGraph.two_mul_absIndex_completeMultipartiteGraphFin`), balanced multipartite-to-Turán
     isomorphism (`SimpleGraph.completeMultipartiteGraphFin_iso_turanGraph`), connectedness
     (`SimpleGraph.connected_turanGraph`), chromatic number
     (`SimpleGraph.chromaticNumber_turanGraph`), and exact 3-term formula for
     `SimpleGraph.turanGraph` (`SimpleGraph.absIndex_turanGraph`).

## Main declarations

- `SimpleGraph.connected_join_bot_top`, `SimpleGraph.indepNum_join_bot_top`,
  `SimpleGraph.absIndex_join_bot_top`, `SimpleGraph.absIndex_join_bot_top_of_lt`.
- `SimpleGraph.two_mul_absIndex_completeMultipartiteGraphFin`,
  `SimpleGraph.completeMultipartiteGraphFin_iso_turanGraph`, `SimpleGraph.connected_turanGraph`,
  `SimpleGraph.chromaticNumber_turanGraph`, `SimpleGraph.absIndex_turanGraph`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Complete Join $\overline{K}_\alpha \vee K_{n - \alpha}$ -/

section JoinClique

/-- Connectedness of $\overline{K}_\alpha \vee K_m$ for $\alpha \ge 1$ and $m \ge 1$. -/
theorem connected_join_bot_top {α m : ℕ} (hα : 1 ≤ α) (hm : 1 ≤ m) :
    ((⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin m))).Connected := by
  let u₀ : Fin α := ⟨0, hα⟩
  let v₀ : Fin m := ⟨0, hm⟩
  have hnonempty : Nonempty (Fin α ⊕ Fin m) := ⟨.inl u₀⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl u₀, fun x ↦ ?_⟩
  rcases x with i | j
  · exact (Adj.reachable (join_adj_inl_inr u₀ v₀)).trans
      (Adj.reachable (join_adj_inr_inl v₀ i))
  · exact Adj.reachable (join_adj_inl_inr u₀ j)

/-- Independence number of $\overline{K}_\alpha \vee K_m$ equals $\alpha$ whenever
$\alpha \ge 1$. -/
theorem indepNum_join_bot_top {α m : ℕ} (hα : 1 ≤ α) :
    ((⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin m))).indepNum = α := by
  let G := (⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin m))
  apply le_antisymm
  · obtain ⟨S, hS_ind, hS_card⟩ := G.exists_isNIndepSet_indepNum
    rw [← hS_card]
    by_cases hexR : ∃ j : Fin m, Sum.inr j ∈ S
    · obtain ⟨j₀, hj₀⟩ := hexR
      have hsub : S ⊆ {Sum.inr j₀} := by
        intro x hx
        rcases x with i | j
        · exact absurd (join_adj_inl_inr i j₀) (hS_ind hx hj₀ (by simp))
        · by_cases hj : j = j₀
          · simp [hj]
          · exact absurd (join_adj_inr.mpr hj) (hS_ind hx hj₀ (by simp [hj]))
      exact (Finset.card_le_card hsub).trans (by simp [hα])
    · push Not at hexR
      have hsub : S ⊆ Finset.univ.image Sum.inl := by
        intro x hx
        rcases x with i | j
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · exact absurd hx (hexR j)
      exact (Finset.card_le_card hsub).trans
        (by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
          Fintype.card_fin])
  · have hind : G.IsIndepSet ((Finset.univ.image Sum.inl : Finset (Fin α ⊕ Fin m)) :
        Set (Fin α ⊕ Fin m)) := by
      intro x hx y hy _
      rcases Finset.mem_image.mp hx with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨i₂, _, rfl⟩
      simp [G]
    have hle := hind.card_le_indepNum
    rwa [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin] at hle

private lemma neighborFinset_join_bot_top_inl (α m : ℕ) (i : Fin α) :
    ((⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin m))).neighborFinset (.inl i) =
      Finset.univ.image Sum.inr := by
  ext x
  rcases x with i' | j
  · simp
  · simp

private lemma neighborFinset_join_bot_top_inr (α m : ℕ) (j : Fin m) :
    ((⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin m))).neighborFinset (.inr j) =
      Finset.univ.image Sum.inl ∪ (Finset.univ.erase j).image Sum.inr := by
  ext x
  rcases x with i | j'
  · simp
  · simp [ne_comm]

private lemma disjoint_join_inl_inr {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset A) (t : Finset B) :
    Disjoint (s.image Sum.inl) (t.image Sum.inr) := by
  rw [Finset.disjoint_left]
  rintro _ h1 h2
  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
  cases h

private lemma degree_join_bot_top_inl (α m : ℕ) (i : Fin α) :
    ((⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin m))).degree (.inl i) = m := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_join_bot_top_inl,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

private lemma degree_join_bot_top_inr (α m : ℕ) (j : Fin m) :
    ((⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin m))).degree (.inr j) =
      α + (m - 1) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_join_bot_top_inr,
    Finset.card_union_of_disjoint (disjoint_join_inl_inr _ _),
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Exact ABS index of $\overline{K}_\alpha \vee K_m$ for all $\alpha, m \in \mathbb{N}$. -/
theorem absIndex_join_bot_top (α m : ℕ) :
    ((⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin m))).absIndex =
      (α : ℝ) * (m : ℝ) * absWeight (m : ℝ) ((α : ℝ) + (m : ℝ) - 1) +
        ((m : ℝ) * ((m : ℝ) - 1) / 2) *
          absWeight ((α : ℝ) + (m : ℝ) - 1) ((α : ℝ) + (m : ℝ) - 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hempty : ((⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin 0))).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with i | j <;> rcases y with i' | j'
        · simp
        · exact Fin.elim0 j'
        · exact Fin.elim0 j
        · exact Fin.elim0 j
    rw [absIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hempty, Finset.sum_empty]
    ring
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let G := (⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin m))
  have h2 := two_mul_absIndex G
  rw [Fintype.sum_sum_type] at h2
  have hdegR : ((α + (m - 1) : ℕ) : ℝ) = (α : ℝ) + (m : ℝ) - 1 := by
    rw [Nat.cast_add, Nat.cast_sub hm1, Nat.cast_one]
    ring
  have hL : ∑ i : Fin α, ∑ v ∈ G.neighborFinset (.inl i),
      absWeight (G.degree (.inl i) : ℝ) (G.degree v : ℝ) =
      (α : ℝ) * (m : ℝ) * absWeight (m : ℝ) ((α : ℝ) + (m : ℝ) - 1) := by
    have hterm : ∀ i : Fin α, ∑ v ∈ G.neighborFinset (.inl i),
        absWeight (G.degree (.inl i) : ℝ) (G.degree v : ℝ) =
        (m : ℝ) * absWeight (m : ℝ) ((α : ℝ) + (m : ℝ) - 1) := by
      intro i
      rw [neighborFinset_join_bot_top_inl, Finset.sum_image (fun x _ y _ h ↦ Sum.inr_injective h)]
      have hconst : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          absWeight (G.degree (.inl i) : ℝ) (G.degree (.inr j) : ℝ) =
          absWeight (m : ℝ) ((α : ℝ) + (m : ℝ) - 1) := fun j _ ↦ by
        rw [degree_join_bot_top_inl, degree_join_bot_top_inr, hdegR]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hR : ∑ j : Fin m, ∑ v ∈ G.neighborFinset (.inr j),
      absWeight (G.degree (.inr j) : ℝ) (G.degree v : ℝ) =
      (α : ℝ) * (m : ℝ) * absWeight (m : ℝ) ((α : ℝ) + (m : ℝ) - 1) +
        (m : ℝ) * ((m : ℝ) - 1) *
          absWeight ((α : ℝ) + (m : ℝ) - 1) ((α : ℝ) + (m : ℝ) - 1) := by
    have hterm : ∀ j : Fin m, ∑ v ∈ G.neighborFinset (.inr j),
        absWeight (G.degree (.inr j) : ℝ) (G.degree v : ℝ) =
        (α : ℝ) * absWeight (m : ℝ) ((α : ℝ) + (m : ℝ) - 1) +
          ((m : ℝ) - 1) *
            absWeight ((α : ℝ) + (m : ℝ) - 1) ((α : ℝ) + (m : ℝ) - 1) := by
      intro j
      rw [neighborFinset_join_bot_top_inr, Finset.sum_union (disjoint_join_inl_inr _ _),
        Finset.sum_image (fun x _ y _ h ↦ Sum.inl_injective h),
        Finset.sum_image (fun x _ y _ h ↦ Sum.inr_injective h)]
      have hA : ∑ i ∈ (Finset.univ : Finset (Fin α)),
          absWeight (G.degree (.inr j) : ℝ) (G.degree (.inl i) : ℝ) =
          (α : ℝ) * absWeight (m : ℝ) ((α : ℝ) + (m : ℝ) - 1) := by
        have hconst : ∀ i ∈ (Finset.univ : Finset (Fin α)),
            absWeight (G.degree (.inr j) : ℝ) (G.degree (.inl i) : ℝ) =
            absWeight (m : ℝ) ((α : ℝ) + (m : ℝ) - 1) := fun i _ ↦ by
          rw [degree_join_bot_top_inr, degree_join_bot_top_inl, hdegR, absWeight_comm]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have hB : ∑ j' ∈ Finset.univ.erase j,
          absWeight (G.degree (.inr j) : ℝ) (G.degree (.inr j') : ℝ) =
          ((m : ℝ) - 1) * absWeight ((α : ℝ) + (m : ℝ) - 1) ((α : ℝ) + (m : ℝ) - 1) := by
        have hconst : ∀ j' ∈ Finset.univ.erase j,
            absWeight (G.degree (.inr j) : ℝ) (G.degree (.inr j') : ℝ) =
            absWeight ((α : ℝ) + (m : ℝ) - 1) ((α : ℝ) + (m : ℝ) - 1) := fun j' _ ↦ by
          rw [degree_join_bot_top_inr, degree_join_bot_top_inr, hdegR]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
      rw [hA, hB]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hL, hR] at h2
  linarith

/-- Radical form of $\mathrm{ABS}(\overline{K}_\alpha \vee K_{n - \alpha})$ for all
$1 \le \alpha < n$. -/
theorem absIndex_join_bot_top_of_lt {n α : ℕ} (hα : 1 ≤ α) (hαn : α < n) :
    ((⊥ : SimpleGraph (Fin α)).join (⊤ : SimpleGraph (Fin (n - α)))).absIndex =
      (α : ℝ) * ((n : ℝ) - (α : ℝ)) *
        Real.sqrt ((2 * (n : ℝ) - (α : ℝ) - 3) / (2 * (n : ℝ) - (α : ℝ) - 1)) +
      (((n : ℝ) - (α : ℝ)) * ((n : ℝ) - (α : ℝ) - 1) / 2) *
        Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  rw [absIndex_join_bot_top]
  have hm_cast : ((n - α : ℕ) : ℝ) = (n : ℝ) - (α : ℝ) := by
    simp [Nat.cast_sub hαn.le]
  rw [hm_cast]
  have hsum2 : ((α : ℝ) + ((n : ℝ) - (α : ℝ)) - 1) = (n : ℝ) - 1 := by ring
  rw [hsum2]
  rcases eq_or_lt_of_le (by omega : 1 ≤ n - α) with hm1 | hm2
  · have hm_eq : (n : ℝ) - (α : ℝ) = 1 := by
      rw [← hm_cast, ← hm1, Nat.cast_one]
    rw [hm_eq]
    have hnum : (1 : ℝ) + ((n : ℝ) - 1) - 2 = (n : ℝ) - 2 := by ring
    have hden : (1 : ℝ) + ((n : ℝ) - 1) = (n : ℝ) := by ring
    have hnumR : 2 * (n : ℝ) - (α : ℝ) - 3 = (n : ℝ) - 2 := by linarith
    have hdenR : 2 * (n : ℝ) - (α : ℝ) - 1 = (n : ℝ) := by linarith
    rw [absWeight_def, hnum, hden, hnumR, hdenR]
    ring
  · have h1le : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    have hsum1 : ((n : ℝ) - (α : ℝ)) + ((n : ℝ) - 1) = 2 * (n : ℝ) - (α : ℝ) - 1 := by ring
    rw [absWeight_self h1le, absWeight_def, hsum1]
    have hsub1 : (2 * (n : ℝ) - (α : ℝ) - 1) - 2 = 2 * (n : ℝ) - (α : ℝ) - 3 := by ring
    have hsub2 : ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 := by ring
    rw [hsub1, hsub2]

end JoinClique

/-! ### 2. Complete Multipartite and Turán Graphs $T_{n, \chi}$ -/

section TuranABS

/-- Exact double-ABS sum of `SimpleGraph.completeMultipartiteGraphFin a`. -/
theorem two_mul_absIndex_completeMultipartiteGraphFin {χ : ℕ} (a : Fin χ → ℕ) :
    2 * (completeMultipartiteGraphFin a).absIndex =
      ∑ i : Fin χ, ∑ j ∈ Finset.univ.erase i,
        (a i : ℝ) * (a j : ℝ) *
          absWeight (((∑ k, a k) - a i : ℕ) : ℝ) (((∑ k, a k) - a j : ℕ) : ℝ) := by
  let G := completeMultipartiteGraphFin a
  have h2 := two_mul_absIndex G
  rw [Fintype.sum_sigma] at h2
  have houter : ∀ i : Fin χ,
      (∑ u : Fin (a i), ∑ v ∈ G.neighborFinset ⟨i, u⟩,
        absWeight (G.degree ⟨i, u⟩ : ℝ) (G.degree v : ℝ)) =
      ∑ j ∈ Finset.univ.erase i,
        (a i : ℝ) * (a j : ℝ) *
          absWeight (((∑ k, a k) - a i : ℕ) : ℝ) (((∑ k, a k) - a j : ℕ) : ℝ) := by
    intro i
    have hinner : ∀ u : Fin (a i),
        (∑ v ∈ G.neighborFinset ⟨i, u⟩,
          absWeight (G.degree ⟨i, u⟩ : ℝ) (G.degree v : ℝ)) =
        ∑ j ∈ Finset.univ.erase i,
          (a j : ℝ) *
            absWeight (((∑ k, a k) - a i : ℕ) : ℝ) (((∑ k, a k) - a j : ℕ) : ℝ) := by
      intro u
      rw [neighborFinset_completeMultipartiteGraphFin a ⟨i, u⟩, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconst : ∀ w ∈ (Finset.univ : Finset (Fin (a j))),
          absWeight (G.degree ⟨i, u⟩ : ℝ) (G.degree ⟨j, w⟩ : ℝ) =
          absWeight (((∑ k, a k) - a i : ℕ) : ℝ) (((∑ k, a k) - a j : ℕ) : ℝ) := by
        intro w _
        rw [degree_completeMultipartiteGraphFin a ⟨i, u⟩,
          degree_completeMultipartiteGraphFin a ⟨j, w⟩]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ hinner u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ houter i] at h2
  exact h2

private lemma balanced_part_cases {χ n : ℕ} (hχ : 0 < χ) {a : Fin χ → ℕ}
    (hsum : ∑ i : Fin χ, a i = n) (hbal : ∀ i j : Fin χ, a i ≤ a j + 1) :
    (∀ i : Fin χ, a i = n / χ ∨ a i = n / χ + 1) ∧
      #(Finset.univ.filter fun i : Fin χ ↦ a i = n / χ + 1) = n % χ := by
  let q : ℕ := n / χ
  let r : ℕ := n % χ
  have hnqr : n = q * χ + r := (Nat.div_add_mod n χ).symm.trans (by ring)
  have hrχ : r < χ := Nat.mod_lt n hχ
  have hrange : ∀ i : Fin χ, a i = q ∨ a i = q + 1 := by
    intro i
    have hlo : q ≤ a i := by
      by_contra! hlt
      have hall : ∀ j : Fin χ, a j ≤ q := fun j ↦ by have := hbal j i; omega
      have hsum_lt : ∑ j : Fin χ, a j < ∑ _j : Fin χ, q :=
        Finset.sum_lt_sum (fun j _ ↦ hall j) ⟨i, Finset.mem_univ _, hlt⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm, hsum] at hsum_lt
      omega
    have hhi : a i ≤ q + 1 := by
      by_contra! hgt
      have hall : ∀ j : Fin χ, q + 1 ≤ a j := fun j ↦ by have := hbal i j; omega
      have hsum_lt : ∑ _j : Fin χ, (q + 1) < ∑ j : Fin χ, a j :=
        Finset.sum_lt_sum (fun j _ ↦ hall j) ⟨i, Finset.mem_univ _, hgt⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm, add_mul, one_mul, hsum] at hsum_lt
      omega
    omega
  refine ⟨hrange, ?_⟩
  let R : Finset (Fin χ) := Finset.univ.filter fun i : Fin χ ↦ a i = q + 1
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin χ ↦ a i = q + 1) a
  have hR : ∑ i ∈ R, a i = #R * (q + 1) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
      Finset.sum_const, smul_eq_mul]
  have hQ : ∑ i ∈ Finset.univ.filter (fun i : Fin χ ↦ ¬ a i = q + 1), a i =
      (χ - #R) * q := by
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin χ ↦ ¬ a i = q + 1), a i = q := by
      intro i hi
      rcases hrange i with h1 | h2
      · exact h1
      · exact absurd h2 (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, Fintype.card_fin]
  have hR_le : #R ≤ χ := (Finset.card_le_univ _).trans_eq (Fintype.card_fin χ)
  rw [hsum, hR, hQ] at hsplit
  change #R = r
  have hsplit_z : (#R : ℤ) * ((q : ℤ) + 1) + ((χ : ℤ) - (#R : ℤ)) * (q : ℤ) = (n : ℤ) := by
    zify [hR_le] at hsplit ⊢
    exact hsplit
  have hnqr_z : (n : ℤ) = (q : ℤ) * (χ : ℤ) + (r : ℤ) := by exact_mod_cast hnqr
  have hR_eq_r : (#R : ℤ) = (r : ℤ) := by nlinarith
  exact_mod_cast hR_eq_r

/-- Any balanced $\chi$-partition `a : Fin χ → ℕ` with $\sum_i a_i = n$ yields a graph
isomorphism `completeMultipartiteGraphFin a ≃g turanGraph n χ`. -/
theorem completeMultipartiteGraphFin_iso_turanGraph {χ n : ℕ} (hχ : 0 < χ)
    {a : Fin χ → ℕ} (hsum : ∑ i : Fin χ, a i = n) (hbal : ∀ i j : Fin χ, a i ≤ a j + 1) :
    Nonempty (completeMultipartiteGraphFin a ≃g turanGraph n χ) := by
  let b : Fin χ → ℕ := fun k ↦ #{v : Fin n | v.val % χ = k.val}
  have hb_sum : ∑ k : Fin χ, b k = n := by
    unfold b
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun k : Fin χ ↦ Finset.univ.filter fun v : Fin n ↦
          v.val % χ = k.val) = Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨⟨v.val % χ, Nat.mod_lt v.val hχ⟩, rfl⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro k₁ _ k₂ _ hk
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro v _ h1 h2
      exact hk (Fin.ext (h1.symm.trans h2))
  have hb_eq : ∀ k : Fin χ, b k = n / χ + if k.val < n % χ then 1 else 0 := by
    intro k
    let q : ℕ := n / χ
    let r : ℕ := n % χ
    have hnqr : n = q * χ + r := (Nat.div_add_mod n χ).symm.trans (by ring)
    have hrχ : r < χ := Nat.mod_lt n hχ
    split_ifs with hk
    · have hcard : b k = q + 1 := by
        unfold b
        have hbij : (Finset.univ.filter fun v : Fin n ↦ v.val % χ = k.val).card =
            (Finset.range (q + 1)).card := by
          refine Finset.card_bij (fun v _ ↦ v.val / χ)
            (fun v hv ↦ Finset.mem_range.mpr ?_)
            (fun v₁ hv₁ v₂ hv₂ hdiv ↦ Fin.ext ?_)
            (fun t ht ↦ ?_)
          · have hv_eq : v.val % χ = k.val := (Finset.mem_filter.mp hv).2
            have hv_div : v.val = χ * (v.val / χ) + k.val := by
              rw [← hv_eq]; exact (Nat.div_add_mod v.val χ).symm
            nlinarith [v.isLt]
          · have hv₁_eq : v₁.val % χ = k.val := (Finset.mem_filter.mp hv₁).2
            have hv₂_eq : v₂.val % χ = k.val := (Finset.mem_filter.mp hv₂).2
            have h1 := Nat.div_add_mod v₁.val χ
            have h2 := Nat.div_add_mod v₂.val χ
            have hdiv' : v₁.val / χ = v₂.val / χ := hdiv
            rw [hdiv', hv₁_eq] at h1
            rw [hv₂_eq] at h2
            exact h1.symm.trans h2
          · have ht_lt : t < q + 1 := Finset.mem_range.mp ht
            have hmul : χ * t ≤ q * χ := by
              rw [mul_comm]
              exact Nat.mul_le_mul_right χ (by omega)
            have hval_lt : χ * t + k.val < n := by omega
            refine ⟨⟨χ * t + k.val, hval_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt k.isLt]
            · rw [Nat.mul_add_div hχ, Nat.div_eq_of_lt k.isLt, add_zero]
        rwa [Finset.card_range] at hbij
      exact hcard
    · have hcard : b k = q := by
        unfold b
        have hbij : (Finset.univ.filter fun v : Fin n ↦ v.val % χ = k.val).card =
            (Finset.range q).card := by
          refine Finset.card_bij (fun v _ ↦ v.val / χ)
            (fun v hv ↦ Finset.mem_range.mpr ?_)
            (fun v₁ hv₁ v₂ hv₂ hdiv ↦ Fin.ext ?_)
            (fun t ht ↦ ?_)
          · have hv_eq : v.val % χ = k.val := (Finset.mem_filter.mp hv).2
            have hv_div : v.val = χ * (v.val / χ) + k.val := by
              rw [← hv_eq]; exact (Nat.div_add_mod v.val χ).symm
            by_contra! hle
            have hmul : q * χ ≤ χ * (v.val / χ) := by
              rw [mul_comm]
              exact Nat.mul_le_mul_left χ hle
            omega
          · have hv₁_eq : v₁.val % χ = k.val := (Finset.mem_filter.mp hv₁).2
            have hv₂_eq : v₂.val % χ = k.val := (Finset.mem_filter.mp hv₂).2
            have h1 := Nat.div_add_mod v₁.val χ
            have h2 := Nat.div_add_mod v₂.val χ
            have hdiv' : v₁.val / χ = v₂.val / χ := hdiv
            rw [hdiv', hv₁_eq] at h1
            rw [hv₂_eq] at h2
            exact h1.symm.trans h2
          · have ht_lt : t < q := Finset.mem_range.mp ht
            have hval_lt : χ * t + k.val < n := by nlinarith [k.isLt]
            refine ⟨⟨χ * t + k.val, hval_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt k.isLt]
            · rw [Nat.mul_add_div hχ, Nat.div_eq_of_lt k.isLt, add_zero]
        rwa [Finset.card_range] at hbij
      exact hcard
  have hb_bal : ∀ i j : Fin χ, b i ≤ b j + 1 := fun i j ↦ by
    rw [hb_eq i, hb_eq j]
    split_ifs <;> omega
  obtain ⟨ha_range, ha_card⟩ := balanced_part_cases hχ hsum hbal
  obtain ⟨hb_range, hb_card⟩ := balanced_part_cases hχ hb_sum hb_bal
  let Ra := Finset.univ.filter fun i : Fin χ ↦ a i = n / χ + 1
  let Rb := Finset.univ.filter fun i : Fin χ ↦ b i = n / χ + 1
  have hRa_card : #Ra = #Rb := ha_card.trans hb_card.symm
  have hQa_card : #(Finset.univ \ Ra) = #(Finset.univ \ Rb) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hRa_card]
  let eR : Ra ≃ Rb := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hRa_card)
  let eQ : (Finset.univ \ Ra : Finset (Fin χ)) ≃ (Finset.univ \ Rb : Finset (Fin χ)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hQa_card)
  classical
  let perm : Fin χ ≃ Fin χ :=
    { toFun := fun i ↦ if hi : i ∈ Ra then (eR ⟨i, hi⟩).1
        else (eQ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1
      invFun := fun k ↦ if hk : k ∈ Rb then (eR.symm ⟨k, hk⟩).1
        else (eQ.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ Ra
        · have hmem : (eR ⟨i, hi⟩).1 ∈ Rb := (eR ⟨i, hi⟩).2
          simp [hi, hmem]
        · have hmem : (eQ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1 ∉ Rb :=
            (Finset.mem_sdiff.mp (eQ ⟨i, _⟩).2).2
          simp [hi, hmem]
      right_inv := fun k ↦ by
        by_cases hk : k ∈ Rb
        · have hmem : (eR.symm ⟨k, hk⟩).1 ∈ Ra := (eR.symm ⟨k, hk⟩).2
          simp [hk, hmem]
        · have hmem : (eQ.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩).1 ∉ Ra :=
            (Finset.mem_sdiff.mp (eQ.symm ⟨k, _⟩).2).2
          simp [hk, hmem] }
  have hperm_eq : ∀ i : Fin χ, a i = b (perm i) := by
    intro i
    by_cases hi : i ∈ Ra
    · have ha_i : a i = n / χ + 1 := (Finset.mem_filter.mp hi).2
      have hmem : perm i ∈ Rb := by simp [perm, hi]
      have hb_i : b (perm i) = n / χ + 1 := (Finset.mem_filter.mp hmem).2
      exact ha_i.trans hb_i.symm
    · have ha_i : a i = n / χ := (ha_range i).resolve_right fun h ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hmem : perm i ∉ Rb := by
        have : perm i ∈ Finset.univ \ Rb := by simp [perm, hi]
        exact (Finset.mem_sdiff.mp this).2
      have hb_i : b (perm i) = n / χ := (hb_range (perm i)).resolve_right fun h ↦
        hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact ha_i.trans hb_i.symm
  have hfiber : ∀ k : Fin χ, Nonempty (Fin (b k) ≃ {v : Fin n // v.val % χ = k.val}) := by
    intro k
    have hcard : Fintype.card (Fin (b k)) = Fintype.card {v : Fin n // v.val % χ = k.val} := by
      rw [Fintype.card_fin, Fintype.card_subtype]
    exact ⟨Fintype.equivOfCardEq hcard⟩
  let φ : ∀ k : Fin χ, Fin (b k) ≃ {v : Fin n // v.val % χ = k.val} :=
    fun k ↦ Classical.choice (hfiber k)
  let e_fib : (Σ i : Fin χ, Fin (a i)) ≃ Σ k : Fin χ, {v : Fin n // v.val % χ = k.val} :=
    Equiv.sigmaCongr perm fun i ↦ (Fin.castOrderIso (hperm_eq i)).toEquiv.trans (φ (perm i))
  let e_sig : (Σ k : Fin χ, {v : Fin n // v.val % χ = k.val}) ≃ Fin n :=
    { toFun := fun ⟨_, v⟩ ↦ v.1
      invFun := fun v ↦ ⟨⟨v.val % χ, Nat.mod_lt v.val hχ⟩, ⟨v, rfl⟩⟩
      left_inv := fun ⟨k, ⟨v, hv⟩⟩ ↦ by
        obtain rfl : (⟨v.val % χ, Nat.mod_lt v.val hχ⟩ : Fin χ) = k := Fin.ext hv
        rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨⟨e_fib.trans e_sig, ?_⟩⟩
  rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
  simp only [completeMultipartiteGraphFin_adj, turanGraph_adj, Equiv.trans_apply]
  have hmod1 : (e_sig (e_fib ⟨i₁, u₁⟩)).val % χ = (perm i₁).val := (φ (perm i₁) _).2
  have hmod2 : (e_sig (e_fib ⟨i₂, u₂⟩)).val % χ = (perm i₂).val := (φ (perm i₂) _).2
  rw [hmod1, hmod2, Fin.val_ne_iff, perm.injective.ne_iff]

/-- Connectedness of `SimpleGraph.turanGraph n χ` for $\chi \ge 2$ and $n \ge 1$. -/
theorem connected_turanGraph {n χ : ℕ} (hn : 1 ≤ n) (hχ : 2 ≤ χ) :
    (turanGraph n χ).Connected := by
  let v₀ : Fin n := ⟨0, hn⟩
  have hnonempty : Nonempty (Fin n) := ⟨v₀⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨v₀, fun v ↦ ?_⟩
  by_cases hv : v.val % χ = 0
  · by_cases h0 : v.val = 0
    · obtain rfl : v = v₀ := Fin.ext h0
      exact Reachable.rfl
    · have h1lt : 1 < n := by
        have hpos : 0 < v.val / χ := Nat.pos_of_ne_zero fun hdiv0 ↦ h0 <| by
          have h := Nat.div_add_mod v.val χ
          rw [hdiv0, hv, mul_zero, zero_add] at h
          exact h.symm
        have hdiv := Nat.div_add_mod v.val χ
        have : χ ≤ v.val := by nlinarith
        omega
      let v₁ : Fin n := ⟨1, h1lt⟩
      have hadj1 : (turanGraph n χ).Adj v₀ v₁ := by
        rw [turanGraph_adj]
        have hmod1 : 1 % χ = 1 := Nat.mod_eq_of_lt (by omega)
        simp [v₀, v₁, hmod1]
      have hadj2 : (turanGraph n χ).Adj v₁ v := by
        rw [turanGraph_adj]
        have hmod1 : 1 % χ = 1 := Nat.mod_eq_of_lt (by omega)
        simp [v₁, hv, hmod1]
      exact hadj1.reachable.trans hadj2.reachable
  · exact Adj.reachable (by rw [turanGraph_adj]; simp [v₀, Ne.symm hv])

/-- Chromatic number of `SimpleGraph.turanGraph n χ` equals $\chi$ whenever $1 \le \chi \le n$. -/
theorem chromaticNumber_turanGraph {n χ : ℕ} (hχ : 1 ≤ χ) (hχn : χ ≤ n) :
    (turanGraph n χ).chromaticNumber = χ := by
  have hcol : (turanGraph n χ).Colorable χ := by
    refine ⟨Coloring.mk (fun v ↦ ⟨v.val % χ, Nat.mod_lt v.val hχ⟩) ?_⟩
    intro u v huv hmod
    exact huv (Fin.ext_iff.mp hmod)
  refine le_antisymm hcol.chromaticNumber_le ?_
  let f : Fin χ ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, i.isLt.trans_le hχn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hclique : (turanGraph n χ).IsClique (Finset.univ.map f) := by
    rintro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h ↦ hxy (by rw [h])
    have hmod_i : (f i).val % χ = i.val := Nat.mod_eq_of_lt i.isLt
    have hmod_j : (f j).val % χ = j.val := Nat.mod_eq_of_lt j.isLt
    rw [turanGraph_adj, hmod_i, hmod_j]
    exact Fin.val_ne_of_ne hij
  have hle := hclique.card_le_chromaticNumber
  rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle

/-- Exact 3-term formula for $\mathrm{ABS}(T_{n, \chi})$ for $3 \le \chi \le n$. -/
theorem absIndex_turanGraph {n χ : ℕ} (hχ3 : 3 ≤ χ) (hχn : χ ≤ n) :
    (turanGraph n χ).absIndex =
      (((χ : ℝ) - ((n % χ : ℕ) : ℝ)) * ((χ : ℝ) - ((n % χ : ℕ) : ℝ) - 1) *
        ((n / χ : ℕ) : ℝ) ^ 2 / 2) *
          Real.sqrt (((n : ℝ) - ((n / χ : ℕ) : ℝ) - 1) / ((n : ℝ) - ((n / χ : ℕ) : ℝ))) +
      ((n % χ : ℕ) : ℝ) * ((χ : ℝ) - ((n % χ : ℕ) : ℝ)) *
        ((n / χ : ℕ) : ℝ) * (((n / χ : ℕ) : ℝ) + 1) *
          Real.sqrt ((2 * (n : ℝ) - 2 * ((n / χ : ℕ) : ℝ) - 3) /
            (2 * (n : ℝ) - 2 * ((n / χ : ℕ) : ℝ) - 1)) +
      (((n % χ : ℕ) : ℝ) * (((n % χ : ℕ) : ℝ) - 1) *
        (((n / χ : ℕ) : ℝ) + 1) ^ 2 / 2) *
          Real.sqrt (((n : ℝ) - ((n / χ : ℕ) : ℝ) - 2) /
            ((n : ℝ) - ((n / χ : ℕ) : ℝ) - 1)) := by
  have hχ_pos : 0 < χ := by omega
  let q : ℕ := n / χ
  let r : ℕ := n % χ
  let a : Fin χ → ℕ := fun i ↦ q + if i.val < r then 1 else 0
  have ha_sum : ∑ i : Fin χ, a i = n := by
    simp only [a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun i : Fin χ ↦ i.val < r).card = r := by
      have hrχ : r ≤ χ := (Nat.mod_lt n hχ_pos).le
      have hbij : (Finset.univ.filter fun i : Fin χ ↦ i.val < r).card = (Finset.range r).card :=
        Finset.card_bij (fun i _ ↦ i.val)
          (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun x hx ↦ ⟨⟨x, (Finset.mem_range.mp hx).trans_le hrχ⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
      rwa [Finset.card_range] at hbij
    rw [hfilt]
    have hdiv := Nat.div_add_mod n χ
    dsimp only [q, r]
    linarith
  have ha_bal : ∀ i j : Fin χ, a i ≤ a j + 1 := fun i j ↦ by
    dsimp only [a]
    split_ifs <;> omega
  obtain ⟨e⟩ := completeMultipartiteGraphFin_iso_turanGraph hχ_pos ha_sum ha_bal
  rw [← e.absIndex_eq]
  have h2 := two_mul_absIndex_completeMultipartiteGraphFin a
  simp_rw [ha_sum] at h2
  let R : Finset (Fin χ) := Finset.univ.filter fun i : Fin χ ↦ i.val < r
  let Q : Finset (Fin χ) := Finset.univ.filter fun i : Fin χ ↦ ¬ i.val < r
  have hR_card : #R = r := by
    have hrχ : r ≤ χ := (Nat.mod_lt n hχ_pos).le
    have hbij : R.card = (Finset.range r).card :=
      Finset.card_bij (fun i _ ↦ i.val)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_range.mp hx).trans_le hrχ⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
    rwa [Finset.card_range] at hbij
  have hQ_card : #Q = χ - r := by
    rw [show Q = Finset.univ \ R from by ext; simp [Q, R],
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hR_card]
  have hr_le_χ : r ≤ χ := (Nat.mod_lt n hχ_pos).le
  let W : Fin χ → Fin χ → ℝ := fun i j ↦
    (a i : ℝ) * (a j : ℝ) * absWeight (((n - a i : ℕ) : ℝ)) (((n - a j : ℕ) : ℝ))
  have hpart : (∑ i : Fin χ, ∑ j ∈ Finset.univ.erase i, W i j) =
      (∑ i ∈ Q, ∑ j ∈ Q.erase i, W i j) +
      (∑ i ∈ Q, ∑ j ∈ R, W i j) +
      (∑ i ∈ R, ∑ j ∈ Q, W i j) +
      (∑ i ∈ R, ∑ j ∈ R.erase i, W i j) := by
    have hsplit_inner : ∀ i : Fin χ,
        (∑ j ∈ Finset.univ.erase i, W i j) =
        (∑ j ∈ Q.erase i, W i j) + ∑ j ∈ R.erase i, W i j := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j ↦ j.val < r),
        add_comm]
      congr 1
      · refine Finset.sum_congr (by ext x; simp [Q, Finset.mem_erase, and_comm]) fun _ _ ↦ rfl
      · refine Finset.sum_congr (by ext x; simp [R, Finset.mem_erase, and_comm]) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit_inner i, Finset.sum_add_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin χ ↦ i.val < r)
        (fun i ↦ ∑ j ∈ Q.erase i, W i j),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin χ ↦ i.val < r)
        (fun i ↦ ∑ j ∈ R.erase i, W i j)]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin χ ↦ i.val < r), ∑ j ∈ Q.erase i, W i j) =
        ∑ i ∈ R, ∑ j ∈ Q, W i j := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      rw [Finset.erase_eq_self.mpr]
      intro hmem
      exact (Finset.mem_filter.mp hmem).2 (Finset.mem_filter.mp hi).2
    have h2' : (∑ i ∈ Finset.univ.filter (fun i : Fin χ ↦ ¬ i.val < r),
        ∑ j ∈ R.erase i, W i j) = ∑ i ∈ Q, ∑ j ∈ R, W i j := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      rw [Finset.erase_eq_self.mpr]
      intro hmem
      exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hmem).2
    change (∑ i ∈ R, ∑ j ∈ Q.erase i, W i j) + (∑ i ∈ Q, ∑ j ∈ Q.erase i, W i j) +
        ((∑ i ∈ R, ∑ j ∈ R.erase i, W i j) + (∑ i ∈ Q, ∑ j ∈ R.erase i, W i j)) = _
    rw [h1, h2']
    ring
  have hQ_a : ∀ i ∈ Q, a i = q := fun i hi ↦ by
    simp [a, (Finset.mem_filter.mp hi).2]
  have hR_a : ∀ i ∈ R, a i = q + 1 := fun i hi ↦ by
    simp [a, (Finset.mem_filter.mp hi).2]
  have hq_ge1 : 1 ≤ q := Nat.div_pos hχn hχ_pos
  have hdiv : χ * q + r = n := Nat.div_add_mod n χ
  have hn_ge_q1 : q + 1 ≤ n := by nlinarith
  have hQQ : (∑ i ∈ Q, ∑ j ∈ Q.erase i, W i j) =
      ((χ : ℝ) - (r : ℝ)) * ((χ : ℝ) - (r : ℝ) - 1) * (q : ℝ) ^ 2 *
        Real.sqrt (((n : ℝ) - (q : ℝ) - 1) / ((n : ℝ) - (q : ℝ))) := by
    rcases le_or_gt #Q 1 with hQ1 | hQ2
    · have hzero : ∑ i ∈ Q, ∑ j ∈ Q.erase i, W i j = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
          have : #Q ≤ 1 := hQ1
          have hsub : {i, j} ⊆ Q := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hi
            · rw [Finset.mem_singleton.mp hx]; exact (Finset.mem_erase.mp hj).2
          have h2le : 2 ≤ #Q :=
            (Finset.card_pair (Finset.mem_erase.mp hj).1.symm).symm.trans_le
              (Finset.card_le_card hsub)
          omega
      rw [hzero]
      have hQr : (χ : ℝ) - (r : ℝ) = 0 ∨ (χ : ℝ) - (r : ℝ) - 1 = 0 := by
        have : χ - r = 0 ∨ χ - r = 1 := by omega
        rcases this with h | h
        · left
          have hcast : ((χ - r : ℕ) : ℝ) = ((0 : ℕ) : ℝ) := congrArg Nat.cast h
          simpa [Nat.cast_sub hr_le_χ] using hcast
        · right
          have hcast : ((χ - r : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := congrArg Nat.cast h
          rw [Nat.cast_sub hr_le_χ, Nat.cast_one] at hcast
          linarith
      rcases hQr with h | h <;> simp [h]
    · have hnq2 : 2 ≤ n - q := by
        have h1 : q + 2 ≤ n := by nlinarith
        omega
      have hconst : ∀ i ∈ Q, ∀ j ∈ Q.erase i,
          W i j = (q : ℝ) ^ 2 *
            Real.sqrt (((n : ℝ) - (q : ℝ) - 1) / ((n : ℝ) - (q : ℝ))) := by
        intro i hi j hj
        have hjQ : j ∈ Q := (Finset.mem_erase.mp hj).2
        simp only [W, hQ_a i hi, hQ_a j hjQ]
        have hnq_r : (((n - q : ℕ) : ℝ)) = (n : ℝ) - (q : ℝ) :=
          Nat.cast_sub (by omega : q ≤ n)
        rw [hnq_r, absWeight_self (by
          have : (2 : ℝ) ≤ (n : ℝ) - (q : ℝ) := by rw [← hnq_r]; exact_mod_cast hnq2
          linarith)]
        have hsub : ((n : ℝ) - (q : ℝ)) - 1 = (n : ℝ) - (q : ℝ) - 1 := by ring
        rw [hsub]
        ring
      have hsum_eq : (∑ i ∈ Q, ∑ j ∈ Q.erase i, W i j) =
          (#Q : ℝ) * ((#Q : ℝ) - 1) * ((q : ℝ) ^ 2 *
            Real.sqrt (((n : ℝ) - (q : ℝ) - 1) / ((n : ℝ) - (q : ℝ)))) := by
        have h1 : ∀ i ∈ Q, (∑ j ∈ Q.erase i, W i j) =
            ((#Q : ℝ) - 1) * ((q : ℝ) ^ 2 *
              Real.sqrt (((n : ℝ) - (q : ℝ) - 1) / ((n : ℝ) - (q : ℝ)))) := by
          intro i hi
          rw [Finset.sum_congr rfl (hconst i hi), Finset.sum_const,
            Finset.card_erase_of_mem hi, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ #Q), Nat.cast_one]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum_eq, hQ_card, Nat.cast_sub hr_le_χ]
      ring
  have hQR : (∑ i ∈ Q, ∑ j ∈ R, W i j) =
      (r : ℝ) * ((χ : ℝ) - (r : ℝ)) * (q : ℝ) * ((q : ℝ) + 1) *
        Real.sqrt ((2 * (n : ℝ) - 2 * (q : ℝ) - 3) /
          (2 * (n : ℝ) - 2 * (q : ℝ) - 1)) := by
    have hconst : ∀ i ∈ Q, ∀ j ∈ R,
        W i j = (q : ℝ) * ((q : ℝ) + 1) *
          Real.sqrt ((2 * (n : ℝ) - 2 * (q : ℝ) - 3) /
            (2 * (n : ℝ) - 2 * (q : ℝ) - 1)) := by
      intro i hi j hj
      simp only [W, hQ_a i hi, hR_a j hj]
      have hnq_r : (((n - q : ℕ) : ℝ)) = (n : ℝ) - (q : ℝ) :=
        Nat.cast_sub (by omega : q ≤ n)
      have hnq1_r : (((n - (q + 1) : ℕ) : ℝ)) = (n : ℝ) - (q : ℝ) - 1 := by
        rw [Nat.cast_sub hn_ge_q1, Nat.cast_add, Nat.cast_one]; ring
      rw [hnq_r, hnq1_r, absWeight_def, Nat.cast_add, Nat.cast_one]
      have hnum : ((n : ℝ) - (q : ℝ)) + ((n : ℝ) - (q : ℝ) - 1) - 2 =
          2 * (n : ℝ) - 2 * (q : ℝ) - 3 := by ring
      have hden : ((n : ℝ) - (q : ℝ)) + ((n : ℝ) - (q : ℝ) - 1) =
          2 * (n : ℝ) - 2 * (q : ℝ) - 1 := by ring
      rw [hnum, hden]
    have h1 : ∀ i ∈ Q, (∑ j ∈ R, W i j) =
        (#R : ℝ) * ((q : ℝ) * ((q : ℝ) + 1) *
          Real.sqrt ((2 * (n : ℝ) - 2 * (q : ℝ) - 3) /
            (2 * (n : ℝ) - 2 * (q : ℝ) - 1))) := by
      intro i hi
      rw [Finset.sum_congr rfl (hconst i hi), Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hQ_card, hR_card,
      Nat.cast_sub hr_le_χ]
    ring
  have hRQ : (∑ i ∈ R, ∑ j ∈ Q, W i j) =
      (r : ℝ) * ((χ : ℝ) - (r : ℝ)) * (q : ℝ) * ((q : ℝ) + 1) *
        Real.sqrt ((2 * (n : ℝ) - 2 * (q : ℝ) - 3) /
          (2 * (n : ℝ) - 2 * (q : ℝ) - 1)) := by
    rw [Finset.sum_comm]
    have hWsym : ∀ j ∈ Q, ∀ i ∈ R, W i j = W j i := fun j _ i _ ↦ by
      simp only [W, mul_comm (a i : ℝ) (a j : ℝ), absWeight_comm]
    rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ hWsym j hj i hi]
    exact hQR
  have hRR : (∑ i ∈ R, ∑ j ∈ R.erase i, W i j) =
      (r : ℝ) * ((r : ℝ) - 1) * ((q : ℝ) + 1) ^ 2 *
        Real.sqrt (((n : ℝ) - (q : ℝ) - 2) / ((n : ℝ) - (q : ℝ) - 1)) := by
    rcases le_or_gt #R 1 with hR1 | hR2
    · have hzero : ∑ i ∈ R, ∑ j ∈ R.erase i, W i j = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
          have : #R ≤ 1 := hR1
          have hsub : {i, j} ⊆ R := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hi
            · rw [Finset.mem_singleton.mp hx]; exact (Finset.mem_erase.mp hj).2
          have h2le : 2 ≤ #R :=
            (Finset.card_pair (Finset.mem_erase.mp hj).1.symm).symm.trans_le
              (Finset.card_le_card hsub)
          omega
      rw [hzero]
      have hr01 : (r : ℝ) = 0 ∨ (r : ℝ) - 1 = 0 := by
        have : r = 0 ∨ r = 1 := by omega
        rcases this with h | h <;> simp [h]
      rcases hr01 with h | h <;> simp [h]
    · have hnq2 : 2 ≤ n - (q + 1) := by
        have hr2 : 2 ≤ r := by omega
        have h1 : q + 3 ≤ n := by nlinarith
        omega
      have hconst : ∀ i ∈ R, ∀ j ∈ R.erase i,
          W i j = ((q : ℝ) + 1) ^ 2 *
            Real.sqrt (((n : ℝ) - (q : ℝ) - 2) / ((n : ℝ) - (q : ℝ) - 1)) := by
        intro i hi j hj
        have hjR : j ∈ R := (Finset.mem_erase.mp hj).2
        simp only [W, hR_a i hi, hR_a j hjR]
        have hnq1_r : (((n - (q + 1) : ℕ) : ℝ)) = (n : ℝ) - (q : ℝ) - 1 := by
          rw [Nat.cast_sub hn_ge_q1, Nat.cast_add, Nat.cast_one]; ring
        rw [hnq1_r, absWeight_self (by
          have : (2 : ℝ) ≤ (n : ℝ) - (q : ℝ) - 1 := by rw [← hnq1_r]; exact_mod_cast hnq2
          linarith), Nat.cast_add, Nat.cast_one]
        have hsub : ((n : ℝ) - (q : ℝ) - 1) - 1 = (n : ℝ) - (q : ℝ) - 2 := by ring
        rw [hsub]
        ring
      have hsum_eq : (∑ i ∈ R, ∑ j ∈ R.erase i, W i j) =
          (#R : ℝ) * ((#R : ℝ) - 1) * (((q : ℝ) + 1) ^ 2 *
            Real.sqrt (((n : ℝ) - (q : ℝ) - 2) / ((n : ℝ) - (q : ℝ) - 1))) := by
        have h1 : ∀ i ∈ R, (∑ j ∈ R.erase i, W i j) =
            ((#R : ℝ) - 1) * (((q : ℝ) + 1) ^ 2 *
              Real.sqrt (((n : ℝ) - (q : ℝ) - 2) / ((n : ℝ) - (q : ℝ) - 1))) := by
          intro i hi
          rw [Finset.sum_congr rfl (hconst i hi), Finset.sum_const,
            Finset.card_erase_of_mem hi, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ #R), Nat.cast_one]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum_eq, hR_card]
      ring
  have h2W : 2 * (completeMultipartiteGraphFin a).absIndex =
      ∑ i : Fin χ, ∑ j ∈ Finset.univ.erase i, W i j := h2
  rw [hpart, hQQ, hQR, hRQ, hRR] at h2W
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [h2W]
  ring

end TuranABS

end SimpleGraph
