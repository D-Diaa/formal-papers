/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SpectralGraph.Nosal
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.BranchComponents

/-!
# Smith Graphs and Connected Graphs of Spectral Radius at Most Two

This module defines the canonical Smith graph families — cycles $C_n$ (`n ≥ 3`), the four-leaf star
$K_{1,4}$ (`starGraph (0 : Fin 5)`), double-fork trees $W_{k+6}$ (`smithDoubleForkGraph k`), and
the three exceptional affine-type trees $F_7 = T(2, 2, 2)$, $F_8 = T(1, 3, 3)$, and
$F_9 = T(1, 2, 5)$ (`smithF7Graph`, `smithF8Graph`, `smithF9Graph`) — proves that each is connected
with real adjacency spectral radius `2`, introduces the `SimpleGraph.IsSmithGraph` and
`SimpleGraph.IsSmithSubgraph` predicates, and establishes **Smith's classification theorem (1970)**
characterizing all finite connected simple graphs with `ρ(G) ≤ 2` and `ρ(G) = 2`.

## Main declarations

- **Smith graph families (`W_n, F_7, F_8, F_9`)**:
  `SimpleGraph.smithDoubleForkGraph`, `SimpleGraph.smithDoubleForkGraph_def`,
  `SimpleGraph.smithDoubleForkGraph_adj`, `SimpleGraph.instDecidableRelSmithDoubleForkGraphAdj`,
  `SimpleGraph.smithF7Graph`, `SimpleGraph.smithF7Graph_def`, `SimpleGraph.smithF7Graph_adj`,
  `SimpleGraph.instDecidableRelSmithF7GraphAdj`,
  `SimpleGraph.smithF8Graph`, `SimpleGraph.smithF8Graph_def`, `SimpleGraph.smithF8Graph_adj`,
  `SimpleGraph.instDecidableRelSmithF8GraphAdj`,
  `SimpleGraph.smithF9Graph`, `SimpleGraph.smithF9Graph_def`, `SimpleGraph.smithF9Graph_adj`,
  `SimpleGraph.instDecidableRelSmithF9GraphAdj`.
- **Connectedness and exact spectral radii**:
  `SimpleGraph.connected_cycleGraph_of_three_le`,
  `SimpleGraph.connected_smithDoubleForkGraph`, `SimpleGraph.connected_smithF7Graph`,
  `SimpleGraph.connected_smithF8Graph`, `SimpleGraph.connected_smithF9Graph`,
  `SimpleGraph.adjSpectralRadius_cycleGraph_of_three_le`,
  `SimpleGraph.adjSpectralRadius_starGraph_fin_five`,
  `SimpleGraph.adjSpectralRadius_starGraph_fin_six`,
  `SimpleGraph.adjSpectralRadius_smithDoubleForkGraph`,
  `SimpleGraph.adjSpectralRadius_smithF7Graph`, `SimpleGraph.adjSpectralRadius_smithF8Graph`,
  `SimpleGraph.adjSpectralRadius_smithF9Graph`.
- **Smith graph & Smith subgraph predicates**:
  `SimpleGraph.IsSmithGraph`, `SimpleGraph.isSmithGraph_def`,
  `SimpleGraph.IsSmithSubgraph`, `SimpleGraph.isSmithSubgraph_def`,
  `SimpleGraph.IsSmithGraph.isSmithSubgraph`, `SimpleGraph.Iso.isSmithGraph_iff`,
  `SimpleGraph.Iso.isSmithSubgraph_iff`, `SimpleGraph.Embedding.isSmithSubgraph`,
  `SimpleGraph.IsSmithGraph.connected`, `SimpleGraph.IsSmithGraph.nonempty`,
  `SimpleGraph.IsSmithGraph.adjSpectralRadius_eq_two`,
  `SimpleGraph.IsSmithSubgraph.adjSpectralRadius_le_two`.
- **Smith's classification theorem**:
  `SimpleGraph.Connected.adjSpectralRadius_le_two_iff_isSmithSubgraph`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_two_iff_isSmithGraph`,
  `SimpleGraph.Connected.two_lt_adjSpectralRadius_of_not_isSmithSubgraph`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_two_of_isSmithSubgraph_of_not_isSmithGraph`.
- **Non-line-graph & `[Nontrivial]` witnesses**:
  `SimpleGraph.not_isClawFree_starGraph_fin_five`,
  `SimpleGraph.not_isClawFree_smithDoubleForkGraph`,
  `SimpleGraph.not_nonempty_iso_lineGraph_starGraph_fin_five`,
  `SimpleGraph.not_nonempty_iso_lineGraph_smithDoubleForkGraph`,
  `SimpleGraph.isSmithGraph_cycleGraph_three`, `SimpleGraph.isSmithGraph_starGraph_fin_five`,
  `SimpleGraph.isSmithGraph_smithDoubleForkGraph`, `SimpleGraph.isSmithGraph_smithF7Graph`,
  `SimpleGraph.isSmithGraph_smithF8Graph`, `SimpleGraph.isSmithGraph_smithF9Graph`,
  `SimpleGraph.isSmithSubgraph_pathGraph`, `SimpleGraph.not_isSmithGraph_pathGraph_three`,
  `SimpleGraph.adjSpectralRadius_pathGraph_three_lt_two`,
  `SimpleGraph.not_isSmithSubgraph_starGraph_fin_six`,
  `SimpleGraph.two_lt_adjSpectralRadius_starGraph_fin_six`,
  `SimpleGraph.not_isSmithSubgraph_completeGraph_fin_four`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Smith Graph Families (`W_n, F_7, F_8, F_9`) -/

section Families

/-- The double-fork Smith graph $W_{k+6}$ on `Fin (k + 6)`: two leaves `0, 1` attached to `2`,
a path spine `2 - 3 - ... - (k + 3)`, and two leaves `k + 4, k + 5` attached to `k + 3`. -/
def smithDoubleForkGraph (k : ℕ) : SimpleGraph (Fin (k + 6)) where
  Adj u v :=
    ((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 1 ∧ v.1 = 2) ∨
      (2 ≤ u.1 ∧ u.1 + 1 = v.1 ∧ v.1 ≤ k + 4) ∨ (u.1 = k + 3 ∧ v.1 = k + 5)) ∨
    ((v.1 = 0 ∧ u.1 = 2) ∨ (v.1 = 1 ∧ u.1 = 2) ∨
      (2 ≤ v.1 ∧ v.1 + 1 = u.1 ∧ u.1 ≤ k + 4) ∨ (v.1 = k + 3 ∧ u.1 = k + 5))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1, _⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Definitional unfolding of `SimpleGraph.smithDoubleForkGraph`. -/
theorem smithDoubleForkGraph_def (k : ℕ) :
    (smithDoubleForkGraph k).Adj = fun u v ↦
      ((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 1 ∧ v.1 = 2) ∨
        (2 ≤ u.1 ∧ u.1 + 1 = v.1 ∧ v.1 ≤ k + 4) ∨ (u.1 = k + 3 ∧ v.1 = k + 5)) ∨
      ((v.1 = 0 ∧ u.1 = 2) ∨ (v.1 = 1 ∧ u.1 = 2) ∨
        (2 ≤ v.1 ∧ v.1 + 1 = u.1 ∧ u.1 ≤ k + 4) ∨ (v.1 = k + 3 ∧ u.1 = k + 5)) := rfl

/-- Adjacency characterization for `SimpleGraph.smithDoubleForkGraph`. -/
@[simp, grind =]
theorem smithDoubleForkGraph_adj (k : ℕ) (u v : Fin (k + 6)) :
    (smithDoubleForkGraph k).Adj u v ↔
      ((u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 1 ∧ v.1 = 2) ∨
        (2 ≤ u.1 ∧ u.1 + 1 = v.1 ∧ v.1 ≤ k + 4) ∨ (u.1 = k + 3 ∧ v.1 = k + 5)) ∨
      ((v.1 = 0 ∧ u.1 = 2) ∨ (v.1 = 1 ∧ u.1 = 2) ∨
        (2 ≤ v.1 ∧ v.1 + 1 = u.1 ∧ u.1 ≤ k + 4) ∨ (v.1 = k + 3 ∧ u.1 = k + 5)) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.smithDoubleForkGraph`. -/
instance instDecidableRelSmithDoubleForkGraphAdj (k : ℕ) :
    DecidableRel (smithDoubleForkGraph k).Adj :=
  fun u v ↦ by rw [smithDoubleForkGraph_adj]; infer_instance

/-- The Smith tree $F_7 = T(2, 2, 2) = \tilde{E}_6$ on `Fin 7`: center `0` with three arms
`(1, 2)`, `(3, 4)`, and `(5, 6)` of length `2`. -/
def smithF7Graph : SimpleGraph (Fin 7) where
  Adj u v :=
    ((u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 5)) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 6)) ∨
    ((v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 5)) ∨ (v = 1 ∧ u = 2) ∨ (v = 3 ∧ u = 4) ∨ (v = 5 ∧ u = 6))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Definitional unfolding of `SimpleGraph.smithF7Graph`. -/
theorem smithF7Graph_def :
    smithF7Graph.Adj = fun u v ↦
      ((u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 5)) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 6)) ∨
      ((v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 5)) ∨ (v = 1 ∧ u = 2) ∨ (v = 3 ∧ u = 4) ∨ (v = 5 ∧ u = 6)) :=
  rfl

/-- Adjacency characterization for `SimpleGraph.smithF7Graph`. -/
@[simp, grind =]
theorem smithF7Graph_adj (u v : Fin 7) :
    smithF7Graph.Adj u v ↔
      ((u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 5)) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 6)) ∨
      ((v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 5)) ∨ (v = 1 ∧ u = 2) ∨ (v = 3 ∧ u = 4) ∨ (v = 5 ∧ u = 6)) :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.smithF7Graph`. -/
instance instDecidableRelSmithF7GraphAdj : DecidableRel smithF7Graph.Adj :=
  fun u v ↦ by rw [smithF7Graph_adj]; infer_instance

/-- The Smith tree $F_8 = T(1, 3, 3) = \tilde{E}_7$ on `Fin 8`: center `0` with arms `(1)`,
`(2, 3, 4)`, and `(5, 6, 7)`. -/
def smithF8Graph : SimpleGraph (Fin 8) where
  Adj u v :=
    ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 5)) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
      (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7)) ∨
    ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 5)) ∨ (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 4) ∨
      (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Definitional unfolding of `SimpleGraph.smithF8Graph`. -/
theorem smithF8Graph_def :
    smithF8Graph.Adj = fun u v ↦
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 5)) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
        (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7)) ∨
      ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 5)) ∨ (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 4) ∨
        (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7)) := rfl

/-- Adjacency characterization for `SimpleGraph.smithF8Graph`. -/
@[simp, grind =]
theorem smithF8Graph_adj (u v : Fin 8) :
    smithF8Graph.Adj u v ↔
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 5)) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
        (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7)) ∨
      ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 5)) ∨ (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 4) ∨
        (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7)) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.smithF8Graph`. -/
instance instDecidableRelSmithF8GraphAdj : DecidableRel smithF8Graph.Adj :=
  fun u v ↦ by rw [smithF8Graph_adj]; infer_instance

/-- The Smith tree $F_9 = T(1, 2, 5) = \tilde{E}_8$ on `Fin 9`: center `0` with arms `(1)`,
`(2, 3)`, and `(4, 5, 6, 7, 8)`. -/
def smithF9Graph : SimpleGraph (Fin 9) where
  Adj u v :=
    ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨
      (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 8)) ∨
    ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 4)) ∨ (v = 2 ∧ u = 3) ∨ (v = 4 ∧ u = 5) ∨
      (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7) ∨ (v = 7 ∧ u = 8))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Definitional unfolding of `SimpleGraph.smithF9Graph`. -/
theorem smithF9Graph_def :
    smithF9Graph.Adj = fun u v ↦
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨
        (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 8)) ∨
      ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 4)) ∨ (v = 2 ∧ u = 3) ∨ (v = 4 ∧ u = 5) ∨
        (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7) ∨ (v = 7 ∧ u = 8)) := rfl

/-- Adjacency characterization for `SimpleGraph.smithF9Graph`. -/
@[simp, grind =]
theorem smithF9Graph_adj (u v : Fin 9) :
    smithF9Graph.Adj u v ↔
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨
        (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 8)) ∨
      ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 4)) ∨ (v = 2 ∧ u = 3) ∨ (v = 4 ∧ u = 5) ∨
        (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7) ∨ (v = 7 ∧ u = 8)) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.smithF9Graph`. -/
instance instDecidableRelSmithF9GraphAdj : DecidableRel smithF9Graph.Adj :=
  fun u v ↦ by rw [smithF9Graph_adj]; infer_instance

end Families

/-! ### 2. Connectedness and Exact Spectral Radii of Smith Graphs -/

section Spectra

private lemma connected_of_exists_lt_adj {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    (hpred : ∀ v : Fin (m + 1), v ≠ 0 → ∃ u : Fin (m + 1), u.1 < v.1 ∧ G.Adj u v) :
    G.Connected := by
  have hreach : ∀ n : ℕ, ∀ hn : n < m + 1, G.Reachable 0 ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Reachable.refl 0
      · obtain ⟨u, hu, hadj⟩ := hpred ⟨n, hn⟩ (Fin.ne_of_val_ne (by simp; omega))
        exact (ih u.1 hu u.isLt).trans hadj.reachable
  exact ⟨fun u v ↦ (hreach u.1 u.isLt).symm.trans (hreach v.1 v.isLt)⟩

private lemma adjSpectralRadius_eq_of_pos_eigenvector {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (w : V → ℝ) (hw_pos : ∀ i, 0 < w i) (r : ℝ)
    (heig : ∀ i, (∑ j : V, if G.Adj i j then w j else 0) = r * w i) :
    G.adjSpectralRadius = r := by
  have : Nonempty V := hG.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hw_ne : w ≠ 0 := Function.ne_iff.mpr ⟨i₀, (hw_pos i₀).ne'⟩
  have hmul : G.adjMatrix ℝ *ᵥ w = r • w := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← heig i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjMatrix_apply]
    split_ifs <;> ring
  exact (hG.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hw_nn hw_ne hmul).symm

private lemma adjSpectralRadius_eq_of_nat_eigenvector {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (hG : G.Connected) (w : Fin (m + 1) → ℕ)
    (hw_pos : ∀ i, 0 < w i) (r : ℕ)
    (heig : ∀ i, (∑ j : Fin (m + 1), if G.Adj i j then w j else 0) = r * w i) :
    G.adjSpectralRadius = (r : ℝ) := by
  refine adjSpectralRadius_eq_of_pos_eigenvector hG (fun i ↦ (w i : ℝ))
    (fun i ↦ Nat.cast_pos.mpr (hw_pos i)) (r : ℝ) fun i ↦ ?_
  have hcast : ((∑ j : Fin (m + 1), if G.Adj i j then w j else 0 : ℕ) : ℝ) = ((r * w i : ℕ) : ℝ) :=
    congrArg Nat.cast (heig i)
  simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_mul] using hcast

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is connected. -/
theorem connected_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

/-- Every double-fork Smith graph `smithDoubleForkGraph k` is connected. -/
theorem connected_smithDoubleForkGraph (k : ℕ) :
    (smithDoubleForkGraph k).Connected := by
  let c : Fin (k + 6) := ⟨2, by omega⟩
  have hspine : ∀ m : ℕ, (hm : m ≤ k + 2) →
      (smithDoubleForkGraph k).Reachable c ⟨2 + m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; exact Reachable.refl c
    | succ m ih =>
      intro hm
      have hadj : (smithDoubleForkGraph k).Adj ⟨2 + m, by omega⟩ ⟨2 + (m + 1), by omega⟩ := by
        rw [smithDoubleForkGraph_adj]
        dsimp only
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
      exact (ih (by omega)).trans hadj.reachable
  have hfrom : ∀ v : Fin (k + 6), (smithDoubleForkGraph k).Reachable c v := by
    intro v
    rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ (2 ≤ v.1 ∧ v.1 ≤ k + 4) ∨ v.1 = k + 5) with
      hv | hv | ⟨hv1, hv2⟩ | hv
    · have hadj : (smithDoubleForkGraph k).Adj c v := by
        rw [smithDoubleForkGraph_adj]; exact Or.inr (Or.inl ⟨hv, rfl⟩)
      exact hadj.reachable
    · have hadj : (smithDoubleForkGraph k).Adj c v := by
        rw [smithDoubleForkGraph_adj]; exact Or.inr (Or.inr (Or.inl ⟨hv, rfl⟩))
      exact hadj.reachable
    · have hv_eq : (⟨2 + (v.1 - 2), by omega⟩ : Fin (k + 6)) = v :=
        Fin.ext (by dsimp only; omega)
      exact hv_eq ▸ hspine (v.1 - 2) (by omega)
    · have hadj : (smithDoubleForkGraph k).Adj ⟨2 + (k + 1), by omega⟩ v := by
        rw [smithDoubleForkGraph_adj]; dsimp only
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by omega, hv⟩)))
      exact (hspine (k + 1) (by omega)).trans hadj.reachable
  exact ⟨fun u v ↦ (hfrom u).symm.trans (hfrom v)⟩

/-- The Smith tree `smithF7Graph` ($F_7 = T(2, 2, 2)$) is connected. -/
theorem connected_smithF7Graph : smithF7Graph.Connected :=
  connected_of_exists_lt_adj smithF7Graph (by decide)

/-- The Smith tree `smithF8Graph` ($F_8 = T(1, 3, 3)$) is connected. -/
theorem connected_smithF8Graph : smithF8Graph.Connected :=
  connected_of_exists_lt_adj smithF8Graph (by decide)

/-- The Smith tree `smithF9Graph` ($F_9 = T(1, 2, 5)$) is connected. -/
theorem connected_smithF9Graph : smithF9Graph.Connected :=
  connected_of_exists_lt_adj smithF9Graph (by decide)

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).adjSpectralRadius = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hconn := connected_cycleGraph_of_three_le (n := m + 3) (by omega)
  let w : Fin (m + 3) → ℝ := Function.const _ 1
  have hw_nn : ∀ i, 0 ≤ w i := fun _ ↦ zero_le_one
  have hw_ne : w ≠ 0 := Function.ne_iff.mpr ⟨0, one_ne_zero⟩
  have hmul : (cycleGraph (m + 3)).adjMatrix ℝ *ᵥ w = (2 : ℝ) • w := by
    ext i
    rw [adjMatrix_mulVec_const_apply, cycleGraph_degree_three_le]
    simp [w]
  exact (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hw_nn hw_ne hmul).symm

/-- The four-leaf star `starGraph (0 : Fin 5)` ($K_{1, 4}$) has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_starGraph_fin_five :
    (starGraph (0 : Fin 5)).adjSpectralRadius = 2 := by
  simpa using adjSpectralRadius_eq_of_nat_eigenvector (starGraph (0 : Fin 5))
    (connected_starGraph 0) ![2, 1, 1, 1, 1] (by decide) 2 (by decide)

/-- The five-leaf star `starGraph (0 : Fin 6)` ($K_{1, 5}$) has adjacency spectral radius `√5`. -/
theorem adjSpectralRadius_starGraph_fin_six :
    (starGraph (0 : Fin 6)).adjSpectralRadius = Real.sqrt 5 := by
  let w : Fin 6 → ℝ := fun i ↦ if i.1 = 0 then Real.sqrt 5 else 1
  refine adjSpectralRadius_eq_of_pos_eigenvector (connected_starGraph 0) w
    (fun i ↦ by dsimp only [w]; split_ifs <;> positivity) (Real.sqrt 5) fun i ↦ ?_
  fin_cases i
  · simp [Fin.sum_univ_succ, w]
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  all_goals simp [Fin.sum_univ_succ, w]

private lemma sum_ite_adj_eq_sum_of_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {s : Finset V}
    (hs : ∀ u : V, G.Adj v u ↔ u ∈ s) (w : V → ℝ) :
    (∑ u : V, if G.Adj v u then w u else 0) = ∑ u ∈ s, w u := by
  rw [← Finset.sum_filter]
  congr 1; ext u; rw [Finset.mem_filter, hs]; simp

private lemma sum_ite_adj_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a : V}
    (hs : ∀ u : V, G.Adj v u ↔ u = a) (w : V → ℝ) :
    (∑ u : V, if G.Adj v u then w u else 0) = w a := by
  rw [sum_ite_adj_eq_sum_of_iff G (s := {a}) (fun u ↦ (hs u).trans Finset.mem_singleton.symm),
    Finset.sum_singleton]

private lemma sum_ite_adj_pair {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b)
    (hs : ∀ u : V, G.Adj v u ↔ u = a ∨ u = b) (w : V → ℝ) :
    (∑ u : V, if G.Adj v u then w u else 0) = w a + w b := by
  classical
  rw [sum_ite_adj_eq_sum_of_iff G (s := {a, b}) (fun u ↦ by
    rw [hs u, Finset.mem_insert, Finset.mem_singleton]), Finset.sum_pair hab]

private lemma sum_ite_adj_triple {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : ∀ u : V, G.Adj v u ↔ u = a ∨ u = b ∨ u = c) (w : V → ℝ) :
    (∑ u : V, if G.Adj v u then w u else 0) = w a + w b + w c := by
  classical
  rw [sum_ite_adj_eq_sum_of_iff G (s := {a, b, c}) (fun u ↦ by
    rw [hs u, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]),
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

private lemma smithDoubleForkGraph_adj_iff (k : ℕ) (i u : Fin (k + 6)) :
    (smithDoubleForkGraph k).Adj i u ↔
      (i.1 ≤ 1 ∧ u.1 = 2) ∨
      (i.1 = 2 ∧ (u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 3)) ∨
      (3 ≤ i.1 ∧ i.1 ≤ k + 2 ∧ (u.1 = i.1 - 1 ∨ u.1 = i.1 + 1)) ∨
      (i.1 = k + 3 ∧ (u.1 = k + 2 ∨ u.1 = k + 4 ∨ u.1 = k + 5)) ∨
      (k + 4 ≤ i.1 ∧ u.1 = k + 3) := by
  have hi := i.isLt
  have hu := u.isLt
  rw [smithDoubleForkGraph_adj]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)) <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩)
    · rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h0
      · exact Or.inl (Or.inl ⟨h0, h2⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨h0, h2⟩))
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
    · rcases (by omega : i.1 = k + 4 ∨ i.1 = k + 5) with h4 | h4
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h4⟩)))

/-- Every double-fork Smith graph `smithDoubleForkGraph k` ($W_{k+6}$) has adjacency spectral
radius `2`. -/
theorem adjSpectralRadius_smithDoubleForkGraph (k : ℕ) :
    (smithDoubleForkGraph k).adjSpectralRadius = 2 := by
  let w : Fin (k + 6) → ℝ := fun i ↦ if i.1 ≤ 1 then 1 else if k + 4 ≤ i.1 then 1 else 2
  refine adjSpectralRadius_eq_of_pos_eigenvector (connected_smithDoubleForkGraph k) w
    (fun i ↦ by dsimp only [w]; split_ifs <;> norm_num) 2 fun i ↦ ?_
  have hi_lt := i.isLt
  rcases (by omega : i.1 ≤ 1 ∨ i.1 = 2 ∨ (3 ≤ i.1 ∧ i.1 ≤ k + 2) ∨
      i.1 = k + 3 ∨ k + 4 ≤ i.1) with hi | hi | ⟨hi1, hi2⟩ | hi | hi
  · rw [sum_ite_adj_singleton (smithDoubleForkGraph k) (a := ⟨2, by omega⟩) (fun u ↦ by
      simp only [smithDoubleForkGraph_adj_iff, Fin.ext_iff]; omega)]
    simp only [w, hi]; split_ifs <;> norm_num <;> omega
  · rw [sum_ite_adj_triple (smithDoubleForkGraph k)
      (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨3, by omega⟩)
      (by simp) (by simp) (by simp) (fun u ↦ by
        simp only [smithDoubleForkGraph_adj_iff, Fin.ext_iff]; omega)]
    simp only [w, hi]; split_ifs <;> norm_num <;> omega
  · rw [sum_ite_adj_pair (smithDoubleForkGraph k)
      (a := ⟨i.1 - 1, by omega⟩) (b := ⟨i.1 + 1, by omega⟩)
      (by simp only [ne_eq, Fin.ext_iff]; omega) (fun u ↦ by
        simp only [smithDoubleForkGraph_adj_iff, Fin.ext_iff]; omega)]
    simp only [w]; split_ifs <;> norm_num <;> omega
  · rw [sum_ite_adj_triple (smithDoubleForkGraph k)
      (a := ⟨k + 2, by omega⟩) (b := ⟨k + 4, by omega⟩) (c := ⟨k + 5, by omega⟩)
      (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega) (fun u ↦ by
        simp only [smithDoubleForkGraph_adj_iff, Fin.ext_iff]; omega)]
    simp only [w, hi]; split_ifs <;> norm_num <;> omega
  · rw [sum_ite_adj_singleton (smithDoubleForkGraph k) (a := ⟨k + 3, by omega⟩) (fun u ↦ by
      simp only [smithDoubleForkGraph_adj_iff, Fin.ext_iff]; omega)]
    simp only [w, hi]; split_ifs <;> norm_num <;> omega

/-- The Smith tree `smithF7Graph` ($F_7 = T(2, 2, 2)$) has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_smithF7Graph : smithF7Graph.adjSpectralRadius = 2 := by
  simpa using adjSpectralRadius_eq_of_nat_eigenvector smithF7Graph connected_smithF7Graph
    ![3, 2, 1, 2, 1, 2, 1] (by decide) 2 (by decide)

/-- The Smith tree `smithF8Graph` ($F_8 = T(1, 3, 3)$) has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_smithF8Graph : smithF8Graph.adjSpectralRadius = 2 := by
  simpa using adjSpectralRadius_eq_of_nat_eigenvector smithF8Graph connected_smithF8Graph
    ![4, 2, 3, 2, 1, 3, 2, 1] (by decide) 2 (by decide)

/-- The Smith tree `smithF9Graph` ($F_9 = T(1, 2, 5)$) has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_smithF9Graph : smithF9Graph.adjSpectralRadius = 2 := by
  simpa using adjSpectralRadius_eq_of_nat_eigenvector smithF9Graph connected_smithF9Graph
    ![6, 3, 4, 2, 5, 4, 3, 2, 1] (by decide) 2 (by decide)

end Spectra

/-! ### 3. Smith Graph and Smith Subgraph Predicates -/

section Predicates

/-- A simple graph `G` is a **Smith graph** if it is isomorphic to a cycle $C_n$ ($n \ge 3$),
the four-leaf star $K_{1,4}$, a double-fork $W_{k+6}$ ($k \ge 0$), or one of the three exceptional
trees $F_7 = T(2,2,2)$, $F_8 = T(1,3,3)$, or $F_9 = T(1,2,5)$. -/
def IsSmithGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ n ≥ 3, Nonempty (G ≃g cycleGraph n)) ∨
    Nonempty (G ≃g starGraph (0 : Fin 5)) ∨
    (∃ k, Nonempty (G ≃g smithDoubleForkGraph k)) ∨
    Nonempty (G ≃g smithF7Graph) ∨
    Nonempty (G ≃g smithF8Graph) ∨
    Nonempty (G ≃g smithF9Graph)

/-- Definitional expansion of `SimpleGraph.IsSmithGraph`. -/
theorem isSmithGraph_def {V : Type*} (G : SimpleGraph V) :
    G.IsSmithGraph ↔
      (∃ n ≥ 3, Nonempty (G ≃g cycleGraph n)) ∨
        Nonempty (G ≃g starGraph (0 : Fin 5)) ∨
        (∃ k, Nonempty (G ≃g smithDoubleForkGraph k)) ∨
        Nonempty (G ≃g smithF7Graph) ∨
        Nonempty (G ≃g smithF8Graph) ∨
        Nonempty (G ≃g smithF9Graph) := Iff.rfl

/-- A simple graph `G` is a **Smith subgraph** if it embeds as an induced subgraph (`↪g`) of
some Smith graph. -/
def IsSmithSubgraph {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ n ≥ 3, Nonempty (G ↪g cycleGraph n)) ∨
    Nonempty (G ↪g starGraph (0 : Fin 5)) ∨
    (∃ k, Nonempty (G ↪g smithDoubleForkGraph k)) ∨
    Nonempty (G ↪g smithF7Graph) ∨
    Nonempty (G ↪g smithF8Graph) ∨
    Nonempty (G ↪g smithF9Graph)

/-- Definitional expansion of `SimpleGraph.IsSmithSubgraph`. -/
theorem isSmithSubgraph_def {V : Type*} (G : SimpleGraph V) :
    G.IsSmithSubgraph ↔
      (∃ n ≥ 3, Nonempty (G ↪g cycleGraph n)) ∨
        Nonempty (G ↪g starGraph (0 : Fin 5)) ∨
        (∃ k, Nonempty (G ↪g smithDoubleForkGraph k)) ∨
        Nonempty (G ↪g smithF7Graph) ∨
        Nonempty (G ↪g smithF8Graph) ∨
        Nonempty (G ↪g smithF9Graph) := Iff.rfl

private inductive SmithModel : Type
  | cycle (n : ℕ) (hn : 3 ≤ n) | star5 | doubleFork (k : ℕ) | f7 | f8 | f9

@[reducible]
private def SmithModel.order : SmithModel → ℕ
  | .cycle n _ => n | .star5 => 5 | .doubleFork k => k + 6 | .f7 => 7 | .f8 => 8 | .f9 => 9

@[reducible]
private def SmithModel.graph : (m : SmithModel) → SimpleGraph (Fin m.order)
  | .cycle n _ => cycleGraph n | .star5 => starGraph (0 : Fin 5)
  | .doubleFork k => smithDoubleForkGraph k | .f7 => smithF7Graph
  | .f8 => smithF8Graph | .f9 => smithF9Graph

private instance SmithModel.instDecidableRelAdj (m : SmithModel) : DecidableRel m.graph.Adj := by
  cases m <;> dsimp only [SmithModel.graph] <;> infer_instance

private lemma SmithModel.connected (m : SmithModel) : m.graph.Connected := by
  cases m with
  | cycle _ hn => exact connected_cycleGraph_of_three_le hn
  | star5 => exact connected_starGraph (0 : Fin 5)
  | doubleFork k => exact connected_smithDoubleForkGraph k
  | f7 => exact connected_smithF7Graph
  | f8 => exact connected_smithF8Graph
  | f9 => exact connected_smithF9Graph

private lemma SmithModel.adjSpectralRadius_eq_two (m : SmithModel) :
    m.graph.adjSpectralRadius = 2 := by
  cases m with
  | cycle _ hn => exact adjSpectralRadius_cycleGraph_of_three_le hn
  | star5 => exact adjSpectralRadius_starGraph_fin_five
  | doubleFork k => exact adjSpectralRadius_smithDoubleForkGraph k
  | f7 => exact adjSpectralRadius_smithF7Graph
  | f8 => exact adjSpectralRadius_smithF8Graph
  | f9 => exact adjSpectralRadius_smithF9Graph

private lemma smith_disj_iff (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) :
    ((∃ n ≥ 3, P (cycleGraph n)) ∨ P (starGraph (0 : Fin 5)) ∨
      (∃ k, P (smithDoubleForkGraph k)) ∨ P smithF7Graph ∨ P smithF8Graph ∨ P smithF9Graph) ↔
    ∃ m : SmithModel, P m.graph := by
  constructor
  · rintro (⟨n, hn, h⟩ | h | ⟨k, h⟩ | h | h | h)
    · exact ⟨.cycle n hn, h⟩
    · exact ⟨.star5, h⟩
    · exact ⟨.doubleFork k, h⟩
    · exact ⟨.f7, h⟩
    · exact ⟨.f8, h⟩
    · exact ⟨.f9, h⟩
  · rintro ⟨m, h⟩
    cases m with
    | cycle n hn => exact Or.inl ⟨n, hn, h⟩
    | star5 => exact Or.inr (Or.inl h)
    | doubleFork k => exact Or.inr (Or.inr (Or.inl ⟨k, h⟩))
    | f7 => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    | f8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    | f9 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private lemma isSmithGraph_iff_exists_smithModel {V : Type*} (G : SimpleGraph V) :
    G.IsSmithGraph ↔ ∃ m : SmithModel, Nonempty (G ≃g m.graph) :=
  smith_disj_iff (fun H ↦ Nonempty (G ≃g H))

private lemma isSmithSubgraph_iff_exists_smithModel {V : Type*} (G : SimpleGraph V) :
    G.IsSmithSubgraph ↔ ∃ m : SmithModel, Nonempty (G ↪g m.graph) :=
  smith_disj_iff (fun H ↦ Nonempty (G ↪g H))

/-- Every Smith graph is a Smith subgraph. -/
theorem IsSmithGraph.isSmithSubgraph {V : Type*} {G : SimpleGraph V} (hG : G.IsSmithGraph) :
    G.IsSmithSubgraph := by
  obtain ⟨m, ⟨e⟩⟩ := (isSmithGraph_iff_exists_smithModel G).mp hG
  exact (isSmithSubgraph_iff_exists_smithModel G).mpr ⟨m, ⟨e.toEmbedding⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsSmithGraph`. -/
theorem Iso.isSmithGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsSmithGraph ↔ H.IsSmithGraph := by
  rw [isSmithGraph_iff_exists_smithModel, isSmithGraph_iff_exists_smithModel]
  exact ⟨fun ⟨m, ⟨f⟩⟩ ↦ ⟨m, ⟨e.symm.trans f⟩⟩, fun ⟨m, ⟨f⟩⟩ ↦ ⟨m, ⟨e.trans f⟩⟩⟩

/-- `SimpleGraph.IsSmithSubgraph` pulls back along induced graph embeddings `G ↪g H`. -/
theorem Embedding.isSmithSubgraph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : H.IsSmithSubgraph) : G.IsSmithSubgraph := by
  obtain ⟨m, ⟨g⟩⟩ := (isSmithSubgraph_iff_exists_smithModel H).mp hH
  exact (isSmithSubgraph_iff_exists_smithModel G).mpr ⟨m, ⟨f.trans g⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsSmithSubgraph`. -/
theorem Iso.isSmithSubgraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsSmithSubgraph ↔ H.IsSmithSubgraph :=
  ⟨e.symm.toEmbedding.isSmithSubgraph, e.toEmbedding.isSmithSubgraph⟩

/-- Every Smith graph is connected. -/
theorem IsSmithGraph.connected {V : Type*} {G : SimpleGraph V} (hG : G.IsSmithGraph) :
    G.Connected := by
  obtain ⟨m, ⟨e⟩⟩ := (isSmithGraph_iff_exists_smithModel G).mp hG
  exact e.connected_iff.mpr m.connected

/-- Every Smith graph has a nonempty vertex set. -/
theorem IsSmithGraph.nonempty {V : Type*} {G : SimpleGraph V} (hG : G.IsSmithGraph) : Nonempty V :=
  hG.connected.nonempty

/-- Every finite Smith graph has adjacency spectral radius `2`. -/
theorem IsSmithGraph.adjSpectralRadius_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsSmithGraph) : G.adjSpectralRadius = 2 := by
  obtain ⟨m, ⟨e⟩⟩ := (isSmithGraph_iff_exists_smithModel G).mp hG
  exact e.adjSpectralRadius_eq.trans m.adjSpectralRadius_eq_two

/-- Every finite Smith subgraph has adjacency spectral radius at most `2`. -/
theorem IsSmithSubgraph.adjSpectralRadius_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsSmithSubgraph) : G.adjSpectralRadius ≤ 2 := by
  obtain ⟨m, ⟨f⟩⟩ := (isSmithSubgraph_iff_exists_smithModel G).mp hG
  exact (Hom.adjSpectralRadius_le_of_injective f.toHom f.injective).trans_eq
    m.adjSpectralRadius_eq_two

end Predicates

/-! ### 4. Smith's Classification Theorem (`ρ(G) ≤ 2` and `ρ(G) = 2`) -/

section Classification

/-- **Master rigidity lemma**: an injective homomorphism `f : H →g G` from a nonempty graph `H`
into a finite connected graph `G` with `ρ(G) ≤ ρ(H)` is automatically a graph isomorphism. -/
private lemma Connected.nonempty_iso_of_injective_of_adjSpectralRadius_ge
    {V W : Type*} [Fintype V] [Fintype W] {H : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] [Nonempty W] (hG : G.Connected)
    (f : H →g G) (hf : Function.Injective f)
    (hle : G.adjSpectralRadius ≤ H.adjSpectralRadius) :
    Nonempty (G ≃g H) := by
  classical
  let H' : SimpleGraph V :=
    { Adj := fun x y ↦ ∃ a b : W, f a = x ∧ f b = y ∧ H.Adj a b
      symm := ⟨fun _ _ ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, hab.symm⟩⟩
      loopless := ⟨fun _ ⟨a, b, ha, hb, hab⟩ ↦ H.loopless.irrefl a (hf (ha.trans hb.symm) ▸ hab)⟩ }
  have hH'G : H' ≤ G := fun _ _ ⟨a, b, ha, hb, hab⟩ ↦ ha ▸ hb ▸ f.map_rel hab
  let f' : H →g H' := ⟨f, fun hab ↦ ⟨_, _, rfl, rfl, hab⟩⟩
  have heq_ρ : H'.adjSpectralRadius = G.adjSpectralRadius :=
    le_antisymm (adjSpectralRadius_mono hH'G)
      (hle.trans (Hom.adjSpectralRadius_le_of_injective f' hf))
  have hH'_eq : H' = G := (hG.adjSpectralRadius_eq_iff_eq_of_le_right hH'G).mp heq_ρ
  have hreach_range : ∀ {u y : V}, G.Walk u y → u ∈ Set.range f → y ∈ Set.range f := by
    intro u y p
    induction p with
    | nil => exact id
    | @cons _ v _ hadj _ ih =>
      rintro ⟨a, rfl⟩
      have hadj' : H'.Adj (f a) v := by rwa [hH'_eq]
      obtain ⟨_, b, _, rfl, _⟩ := hadj'
      exact ih ⟨b, rfl⟩
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨p⟩ := hG (f w₀) y
    exact hreach_range p ⟨w₀, rfl⟩
  let e : W ≃ V := Equiv.ofBijective f ⟨hf, hsurj⟩
  have hrel : ∀ a b : W, G.Adj (f a) (f b) ↔ H.Adj a b := fun a b ↦ by
    have heq_adj : G.Adj (f a) (f b) ↔ H'.Adj (f a) (f b) := by rw [hH'_eq]
    rw [heq_adj]
    exact ⟨fun ⟨a', b', ha, hb, hab⟩ ↦ hf ha ▸ hf hb ▸ hab, fun hab ↦ ⟨a, b, rfl, rfl, hab⟩⟩
  exact ⟨RelIso.symm { toEquiv := e, map_rel_iff' := fun {a b} ↦ hrel a b }⟩

private def pathGraphInducedCycleEmb (n : ℕ) : pathGraph n ↪g cycleGraph (n + 2) where
  toFun := Fin.castAdd 2
  inj' := Fin.castAdd_injective n 2
  map_rel_iff' {i j} := by
    change (cycleGraph (n + 2)).Adj (Fin.castAdd 2 i) (Fin.castAdd 2 j) ↔ (pathGraph n).Adj i j
    rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', pathGraph_adj,
      Fin.ext_iff, Fin.ext_iff]
    simp only [Fin.val_castAdd, Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 2),
      Nat.mod_eq_of_lt (by omega : j.1 + 1 < n + 2),
      Nat.mod_eq_of_lt (by omega : i.1 + 1 < n + 2)]
    omega

private lemma nonempty_inj_hom_starGraph_of_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {m : ℕ} (hm : m ≤ G.degree v) :
    ∃ f : starGraph (0 : Fin (m + 1)) →g G, Function.Injective f := by
  have hcard : m ≤ (G.neighborFinset v).card := by rwa [card_neighborFinset_eq_degree]
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin m ≃ s := (Finset.equivFinOfCardEq hs_card).symm
  have hadj_e : ∀ i : Fin m, G.Adj v (e i).1 := fun i ↦ by
    have hmem : (e i).1 ∈ G.neighborFinset v := hs_sub (e i).2
    rwa [mem_neighborFinset] at hmem
  let fFun : Fin (m + 1) → V := fun i ↦ if h : i.1 = 0 then v else (e ⟨i.1 - 1, by omega⟩).1
  have hf_inj : Function.Injective fFun := fun a b hab ↦ by
    dsimp only [fFun] at hab
    split_ifs at hab with ha0 hb0 hb0'
    · exact Fin.ext (by omega)
    · exact absurd hab (G.ne_of_adj (hadj_e _))
    · exact absurd hab.symm (G.ne_of_adj (hadj_e _))
    · have hval := congrArg Fin.val (e.injective (Subtype.ext hab))
      exact Fin.ext (by dsimp only at hval; omega)
  refine ⟨⟨fFun, fun {a b} hab ↦ ?_⟩, hf_inj⟩
  rw [starGraph_adj] at hab
  rcases hab with ⟨hne, rfl | rfl⟩
  · have hb0 : b.1 ≠ 0 := Fin.val_ne_of_ne hne.symm
    simp only [fFun, Fin.val_zero, ↓reduceDIte, hb0]
    exact hadj_e ⟨b.1 - 1, by omega⟩
  · have ha0 : a.1 ≠ 0 := Fin.val_ne_of_ne hne
    simp only [fFun, ha0, Fin.val_zero, ↓reduceDIte]
    exact (hadj_e ⟨a.1 - 1, by omega⟩).symm

private lemma nonempty_inj_hom_smithDoubleFork_of_two_deg_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hacyc : G.IsAcyclic) {u w : V}
    (huw : u ≠ w) (hu : G.degree u = 3) (hw : G.degree w = 3)
    (p : G.Walk u w) (hp : p.IsPath) :
    ∃ f : smithDoubleForkGraph (p.length - 1) →g G, Function.Injective f := by
  classical
  let d := p.length
  have hd : 0 < d := by
    by_contra hlt
    exact huw (p.eq_of_length_eq_zero (by omega))
  let k := d - 1
  have hkd : k + 1 = d := by omega
  let u₁ := p.getVert 1
  have hu₁_adj : G.Adj u u₁ := by simpa [u₁] using p.adj_getVert_succ hd
  have hu₁_mem : u₁ ∈ G.neighborFinset u := by rw [mem_neighborFinset]; exact hu₁_adj
  have hNu_card : 1 < ((G.neighborFinset u).erase u₁).card := by
    rw [Finset.card_erase_of_mem hu₁_mem, card_neighborFinset_eq_degree, hu]; omega
  obtain ⟨x₀, hx₀, x₁, hx₁, hx₀₁⟩ := Finset.one_lt_card.mp hNu_card
  rw [Finset.mem_erase, mem_neighborFinset] at hx₀ hx₁
  let w₁ := p.getVert k
  have hw₁_adj : G.Adj w w₁ := by
    have hstep := p.adj_getVert_succ (i := k) (by omega)
    rw [show k + 1 = p.length from hkd, p.getVert_length] at hstep
    exact hstep.symm
  have hw₁_mem : w₁ ∈ G.neighborFinset w := by rw [mem_neighborFinset]; exact hw₁_adj
  have hNw_card : 1 < ((G.neighborFinset w).erase w₁).card := by
    rw [Finset.card_erase_of_mem hw₁_mem, card_neighborFinset_eq_degree, hw]; omega
  obtain ⟨y₀, hy₀, y₁, hy₁, hy₀₁⟩ := Finset.one_lt_card.mp hNw_card
  rw [Finset.mem_erase, mem_neighborFinset] at hy₀ hy₁
  have hx_not_p : ∀ {x : V}, G.Adj u x → x ≠ u₁ → ∀ j : ℕ, x ≠ p.getVert j := fun hux hxu₁ j hxj ↦
    hxu₁ (hacyc.eq_snd_of_adj_start hp hux (hxj ▸ p.getVert_mem_support j))
  have hy_not_p : ∀ {y : V}, G.Adj w y → y ≠ w₁ → ∀ j : ℕ, y ≠ p.getVert j := fun hwy hyw₁ j hyj ↦
    hyw₁ (hacyc.eq_penultimate_of_adj_end hp hwy (hyj ▸ p.getVert_mem_support j))
  have hxy_ne : ∀ {x y : V}, G.Adj u x → x ≠ u₁ → G.Adj w y → y ≠ w₁ → x ≠ y := by
    intro x y hux hxu₁ hwy _ hxy
    subst hxy
    let q : G.Walk u w := .cons hux (.cons hwy.symm .nil)
    have hq : q.IsPath := by
      refine (Walk.cons_isPath_iff hux _).mpr
        ⟨(Walk.cons_isPath_iff hwy.symm .nil).mpr ⟨.nil, by simp [(G.ne_of_adj hwy).symm]⟩, ?_⟩
      simp [G.ne_of_adj hux, huw]
    have hpq : p = q := Subtype.mk.inj (hacyc.subsingleton_path u w |>.elim ⟨p, hp⟩ ⟨q, hq⟩)
    exact hxu₁ (hacyc.eq_snd_of_adj_start hp hux (by rw [hpq]; simp [q]))
  let Sp : Finset V := (Finset.range (k + 2)).image p.getVert
  have hnot_sp : ∀ {z : V}, (∀ j : ℕ, z ≠ p.getVert j) → z ∉ Sp := fun hz h ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact hz j hj.symm
  have hx₀_sp : x₀ ∉ Sp := hnot_sp (hx_not_p hx₀.2 hx₀.1)
  have hx₁_sp : x₁ ∉ Sp := hnot_sp (hx_not_p hx₁.2 hx₁.1)
  have hy₀_sp : y₀ ∉ Sp := hnot_sp (hy_not_p hy₀.2 hy₀.1)
  have hy₁_sp : y₁ ∉ Sp := hnot_sp (hy_not_p hy₁.2 hy₁.1)
  have hne_sp : ∀ {z : V}, z ∉ Sp → ∀ m ≤ k + 1, p.getVert m = z → False := fun hz m hm hmz ↦
    hz (hmz ▸ Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)
  let fFun : Fin (k + 6) → V := fun i ↦
    if i.1 = 0 then x₀
    else if i.1 = 1 then x₁
    else if i.1 ≤ k + 3 then p.getVert (i.1 - 2)
    else if i.1 = k + 4 then y₀
    else y₁
  have hf_inj : Function.Injective fFun := by
    intro a b hab
    dsimp only [fFun] at hab
    split_ifs at hab with ha0 ha1 hak hb0 hb1 hbk hb0' hb1' hbk' ha4 hb4 hb4' hb4''
    all_goals
      try exact Fin.ext (by omega)
      try exact absurd hab hx₀₁
      try exact absurd hab hx₀₁.symm
      try exact absurd hab hy₀₁
      try exact absurd hab hy₀₁.symm
      try exact absurd hab (hxy_ne hx₀.2 hx₀.1 hy₀.2 hy₀.1)
      try exact absurd hab.symm (hxy_ne hx₀.2 hx₀.1 hy₀.2 hy₀.1)
      try exact absurd hab (hxy_ne hx₀.2 hx₀.1 hy₁.2 hy₁.1)
      try exact absurd hab.symm (hxy_ne hx₀.2 hx₀.1 hy₁.2 hy₁.1)
      try exact absurd hab (hxy_ne hx₁.2 hx₁.1 hy₀.2 hy₀.1)
      try exact absurd hab.symm (hxy_ne hx₁.2 hx₁.1 hy₀.2 hy₀.1)
      try exact absurd hab (hxy_ne hx₁.2 hx₁.1 hy₁.2 hy₁.1)
      try exact absurd hab.symm (hxy_ne hx₁.2 hx₁.1 hy₁.2 hy₁.1)
      try exact False.elim (hne_sp (by assumption) _ (by omega) hab)
      try exact False.elim (hne_sp (by assumption) _ (by omega) hab.symm)
    have hinj := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hab
    exact Fin.ext (by omega)
  have hf_eq0 : ∀ i : Fin (k + 6), i.1 = 0 → fFun i = x₀ := fun i hi ↦ by
    dsimp only [fFun]; split_ifs; rfl
  have hf_eq1 : ∀ i : Fin (k + 6), i.1 = 1 → fFun i = x₁ := fun i hi ↦ by
    dsimp only [fFun]; split_ifs <;> first | omega | rfl
  have hf_mid : ∀ i : Fin (k + 6), 2 ≤ i.1 → i.1 ≤ k + 3 →
      fFun i = p.getVert (i.1 - 2) := fun i hi1 hi2 ↦ by
    dsimp only [fFun]; split_ifs <;> first | omega | rfl
  have hf_eq4 : ∀ i : Fin (k + 6), i.1 = k + 4 → fFun i = y₀ := fun i hi ↦ by
    dsimp only [fFun]; split_ifs <;> first | omega | rfl
  have hf_eq5 : ∀ i : Fin (k + 6), i.1 = k + 5 → fFun i = y₁ := fun i hi ↦ by
    dsimp only [fFun]; split_ifs <;> first | omega | rfl
  have hrel : ∀ {a b : Fin (k + 6)},
      ((a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 1 ∧ b.1 = 2) ∨
        (2 ≤ a.1 ∧ a.1 + 1 = b.1 ∧ b.1 ≤ k + 4) ∨ (a.1 = k + 3 ∧ b.1 = k + 5)) →
      G.Adj (fFun a) (fFun b) := by
    intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha1, hab, hb2⟩ | ⟨ha, hb⟩
    · rw [hf_eq0 a ha, hf_mid b (by omega) (by omega), hb, Walk.getVert_zero]; exact hx₀.2.symm
    · rw [hf_eq1 a ha, hf_mid b (by omega) (by omega), hb, Walk.getVert_zero]; exact hx₁.2.symm
    · rw [hf_mid a ha1 (by omega)]
      by_cases hb_fork : b.1 ≤ k + 3
      · rw [hf_mid b (by omega) hb_fork]
        have hstep := p.adj_getVert_succ (i := a.1 - 2) (by omega)
        rwa [show a.1 - 2 + 1 = b.1 - 2 by omega] at hstep
      · rw [hf_eq4 b (by omega), show a.1 - 2 = p.length by omega, Walk.getVert_length]
        exact hy₀.2
    · rw [hf_mid a (by omega) (by omega), hf_eq5 b hb,
        show a.1 - 2 = p.length by omega, Walk.getVert_length]
      exact hy₁.2
  refine ⟨⟨fFun, fun {a b} hab ↦ ?_⟩, hf_inj⟩
  rw [smithDoubleForkGraph_adj] at hab
  rcases hab with h | h
  · exact hrel h
  · exact (hrel h).symm

private inductive StarlikeIdx (a b c : ℕ) : Type
  | center | arm1 (i : Fin a) | arm2 (i : Fin b) | arm3 (i : Fin c)
  deriving DecidableEq

private def starlikeIdxEquiv (a b c : ℕ) :
    StarlikeIdx a b c ≃ Option (Fin a ⊕ Fin b ⊕ Fin c) where
  toFun
    | .center => none | .arm1 i => some (.inl i)
    | .arm2 i => some (.inr (.inl i)) | .arm3 i => some (.inr (.inr i))
  invFun
    | none => .center | some (.inl i) => .arm1 i
    | some (.inr (.inl i)) => .arm2 i | some (.inr (.inr i)) => .arm3 i
  left_inv := by rintro (_ | i | i | i) <;> rfl
  right_inv := by rintro (_ | i | i | i) <;> rfl

private instance instFintypeStarlikeIdx (a b c : ℕ) : Fintype (StarlikeIdx a b c) :=
  Fintype.ofEquiv _ (starlikeIdxEquiv a b c).symm

private def starlikeAdj (a b c : ℕ) : StarlikeIdx a b c → StarlikeIdx a b c → Prop
  | .center, .arm1 i => i.1 = 0
  | .center, .arm2 i => i.1 = 0
  | .center, .arm3 i => i.1 = 0
  | .arm1 i, .center => i.1 = 0
  | .arm2 i, .center => i.1 = 0
  | .arm3 i, .center => i.1 = 0
  | .arm1 i, .arm1 j => (pathGraph a).Adj i j
  | .arm2 i, .arm2 j => (pathGraph b).Adj i j
  | .arm3 i, .arm3 j => (pathGraph c).Adj i j
  | _, _ => False

private instance instDecidableStarlikeAdj (a b c : ℕ) :
    DecidableRel (starlikeAdj a b c) := fun x y ↦ by
  cases x <;> cases y <;> dsimp only [starlikeAdj] <;> infer_instance

/-- Canonical three-armed starlike tree $T(a, b, c)$ with center `.center` and three path arms of
lengths `a`, `b`, and `c`. -/
private def starlikeTree (a b c : ℕ) : SimpleGraph (StarlikeIdx a b c) where
  Adj := starlikeAdj a b c
  symm := ⟨by rintro (_ | i | i | i) (_ | j | j | j) h <;> simp_all [starlikeAdj, Adj.symm]⟩
  loopless := ⟨by rintro (_ | i | i | i) h <;> simp [starlikeAdj] at h⟩

private instance instDecidableRelStarlikeTreeAdj (a b c : ℕ) :
    DecidableRel (starlikeTree a b c).Adj :=
  instDecidableStarlikeAdj a b c

private def starlikeTreeSwapLeft (a b c : ℕ) :
    starlikeTree a b c ≃g starlikeTree b a c where
  toFun | .center => .center | .arm1 i => .arm2 i | .arm2 i => .arm1 i | .arm3 i => .arm3 i
  invFun | .center => .center | .arm1 i => .arm2 i | .arm2 i => .arm1 i | .arm3 i => .arm3 i
  left_inv := by rintro (_ | i | i | i) <;> rfl
  right_inv := by rintro (_ | i | i | i) <;> rfl
  map_rel_iff' := by rintro (_ | i | i | i) (_ | j | j | j) <;> rfl

private def starlikeTreeSwapRight (a b c : ℕ) :
    starlikeTree a b c ≃g starlikeTree a c b where
  toFun | .center => .center | .arm1 i => .arm1 i | .arm2 i => .arm3 i | .arm3 i => .arm2 i
  invFun | .center => .center | .arm1 i => .arm1 i | .arm2 i => .arm3 i | .arm3 i => .arm2 i
  left_inv := by rintro (_ | i | i | i) <;> rfl
  right_inv := by rintro (_ | i | i | i) <;> rfl
  map_rel_iff' := by rintro (_ | i | i | i) (_ | j | j | j) <;> rfl

private def starlikeTreeMonoEmb {a' b' c' a b c : ℕ} (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    starlikeTree a' b' c' ↪g starlikeTree a b c :=
  let f : StarlikeIdx a' b' c' → StarlikeIdx a b c := fun
    | .center => .center
    | .arm1 i => .arm1 (Fin.castLE ha i)
    | .arm2 i => .arm2 (Fin.castLE hb i)
    | .arm3 i => .arm3 (Fin.castLE hc i)
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | center => cases y with | center => rfl | _ => nomatch h
    | arm1 i => cases y with
      | arm1 j => injection h with h1; exact congrArg StarlikeIdx.arm1 (Fin.castLE_injective ha h1)
      | _ => nomatch h
    | arm2 i => cases y with
      | arm2 j => injection h with h1; exact congrArg StarlikeIdx.arm2 (Fin.castLE_injective hb h1)
      | _ => nomatch h
    | arm3 i => cases y with
      | arm3 j => injection h with h1; exact congrArg StarlikeIdx.arm3 (Fin.castLE_injective hc h1)
      | _ => nomatch h
  have hrel : ∀ x y, (starlikeTree a b c).Adj (f x) (f y) ↔ (starlikeTree a' b' c').Adj x y := by
    rintro (_ | i | i | i) (_ | j | j | j) <;>
      dsimp only [f, starlikeTree, starlikeAdj] <;> simp [pathGraph_adj]
  { toFun := f, inj' := hf, map_rel_iff' := fun {x y} ↦ hrel x y }

private def starlike222IsoF7 : starlikeTree 2 2 2 ≃g smithF7Graph where
  toFun
    | .center => 0 | .arm1 i => ⟨i.1 + 1, by omega⟩
    | .arm2 i => ⟨i.1 + 3, by omega⟩ | .arm3 i => ⟨i.1 + 5, by omega⟩
  invFun x :=
    if hx0 : x.1 = 0 then .center
    else if hx1 : x.1 ≤ 2 then .arm1 ⟨x.1 - 1, by omega⟩
    else if hx2 : x.1 ≤ 4 then .arm2 ⟨x.1 - 3, by omega⟩
    else .arm3 ⟨x.1 - 5, by omega⟩
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private def starlike133IsoF8 : starlikeTree 1 3 3 ≃g smithF8Graph where
  toFun
    | .center => 0 | .arm1 _ => 1
    | .arm2 i => ⟨i.1 + 2, by omega⟩ | .arm3 i => ⟨i.1 + 5, by omega⟩
  invFun x :=
    if hx0 : x.1 = 0 then .center
    else if hx1 : x.1 = 1 then .arm1 0
    else if hx2 : x.1 ≤ 4 then .arm2 ⟨x.1 - 2, by omega⟩
    else .arm3 ⟨x.1 - 5, by omega⟩
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private def starlike125IsoF9 : starlikeTree 1 2 5 ≃g smithF9Graph where
  toFun
    | .center => 0 | .arm1 _ => 1
    | .arm2 i => ⟨i.1 + 2, by omega⟩ | .arm3 i => ⟨i.1 + 4, by omega⟩
  invFun x :=
    if hx0 : x.1 = 0 then .center
    else if hx1 : x.1 = 1 then .arm1 0
    else if hx2 : x.1 ≤ 3 then .arm2 ⟨x.1 - 2, by omega⟩
    else .arm3 ⟨x.1 - 4, by omega⟩
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private def starlike11cFun (c : ℕ) : StarlikeIdx 1 1 c → Fin ((c - 1) + 6)
  | .center => ⟨2, by omega⟩
  | .arm1 _ => ⟨0, by omega⟩
  | .arm2 _ => ⟨1, by omega⟩
  | .arm3 i => ⟨i.1 + 3, by omega⟩

private def starlike11cEmbDoubleFork {c : ℕ} (hc : 1 ≤ c) :
    starlikeTree 1 1 c ↪g smithDoubleForkGraph (c - 1) :=
  have hinj : Function.Injective (starlike11cFun c) := by
    intro x y h
    cases x <;> cases y <;>
      simp only [starlike11cFun.eq_1, starlike11cFun.eq_2, starlike11cFun.eq_3,
        starlike11cFun.eq_4] at h
    all_goals try exact rfl
    all_goals try exact congrArg StarlikeIdx.arm1 (Subsingleton.elim _ _)
    all_goals try exact congrArg StarlikeIdx.arm2 (Subsingleton.elim _ _)
    all_goals try exact congrArg StarlikeIdx.arm3 (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only at hv; omega))
    all_goals (have hv := congrArg Fin.val h; dsimp only at hv; omega)
  have hrel : ∀ x y, (smithDoubleForkGraph (c - 1)).Adj
      (starlike11cFun c x) (starlike11cFun c y) ↔ (starlikeTree 1 1 c).Adj x y := by
    rintro (_ | i | i | i) (_ | j | j | j)
    all_goals try have hi := i.isLt
    all_goals try have hj := j.isLt
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals
      simp only [starlike11cFun.eq_1, starlike11cFun.eq_2, starlike11cFun.eq_3,
        starlike11cFun.eq_4, starlikeTree, starlikeAdj, smithDoubleForkGraph_adj,
        pathGraph_adj]
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩) |
          (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)) <;> omega
      · intro h; try rcases h with h | h
        all_goals first | omega | simp
  { toFun := starlike11cFun c, inj' := hinj, map_rel_iff' := fun {x y} ↦ hrel x y }

@[simp]
private lemma connectedComponent_toSimpleGraph_adj {V : Type*}
    {G : SimpleGraph V} {s : Set V} (C : (G.induce s).ConnectedComponent)
    (u v : ↑C.supp) :
    C.toSimpleGraph.Adj u v ↔ G.Adj u.1.1 v.1.1 :=
  (C.toSimpleGraph_adj u.2 v.2).trans induce_adj

private lemma exists_iso_pathGraph_root_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u : V) (hu : G.degree u ≤ 1)
    (hiso : Nonempty (G ≃g pathGraph (Fintype.card V))) :
    ∃ f : G ≃g pathGraph (Fintype.card V), (f u : ℕ) = 0 := by
  classical
  obtain ⟨e⟩ := hiso
  have hend : (e u : ℕ) = 0 ∨ (e u : ℕ) + 1 = Fintype.card V := by
    by_contra h
    push Not at h
    let a : Fin (Fintype.card V) := ⟨(e u : ℕ) - 1, by omega⟩
    let b : Fin (Fintype.card V) := ⟨(e u : ℕ) + 1, by omega⟩
    have ha : a ∈ (pathGraph (Fintype.card V)).neighborFinset (e u) := by
      rw [mem_neighborFinset, pathGraph_adj]; exact Or.inr (by simp only [a]; omega)
    have hb : b ∈ (pathGraph (Fintype.card V)).neighborFinset (e u) := by
      rw [mem_neighborFinset, pathGraph_adj]; exact Or.inl (by simp only [b])
    have hab : a ≠ b := fun hab ↦ by
      have hv := congrArg Fin.val hab; simp only [a, b] at hv; omega
    have htwo : 1 < (pathGraph (Fintype.card V)).degree (e u) := by
      rw [← card_neighborFinset_eq_degree, Finset.one_lt_card]
      exact ⟨a, ha, b, hb, hab⟩
    rw [e.degree_eq] at htwo; omega
  rcases hend with hend | hend
  · exact ⟨e, hend⟩
  · refine ⟨e.trans (TauCeti.pathGraphRevIso _), ?_⟩
    simp only [RelIso.trans_apply, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega

private lemma exists_iso_starlikeTree_of_unique_deg_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hTree : G.IsTree) (r : V)
    (hr : G.degree r = 3) (hother : ∀ v : V, v ≠ r → G.degree v ≤ 2) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ Nonempty (G ≃g starlikeTree a b c) := by
  classical
  let H : SimpleGraph ↥({r}ᶜ : Set V) := G.induce ({r}ᶜ : Set V)
  have hdeg_compl : ∀ v : ↥({r}ᶜ : Set V), H.degree v ≤ 2 := fun v ↦
    le_trans ((Embedding.induce (G := G) ({r}ᶜ : Set V)).toCopy.degree_le v)
      (hother v.1 (Set.mem_compl_singleton_iff.mp v.2))
  obtain ⟨e, hf_ex⟩ := TauCeti.IsTree.exists_equiv_pathGraph_components hTree r hr hdeg_compl
  let L : Fin 3 → ℕ := fun i ↦ Fintype.card ↥(ConnectedComponent.supp (e i))
  let nbEquiv := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hTree r
  have hq_ex : ∀ i : Fin 3, ∃ q : ↥(ConnectedComponent.supp (e i)),
      G.Adj r q.1.1 ∧ (∀ y : ↥(ConnectedComponent.supp (e i)), G.Adj r y.1.1 → y = q) ∧
        (e i).toSimpleGraph.degree q ≤ 1 := by
    intro i
    let x := nbEquiv.symm (e i)
    have hx_adj : G.Adj r x.1 := x.2
    let u : ↥({r}ᶜ : Set V) := ⟨x.1, Set.mem_compl_singleton_iff.mpr (G.ne_of_adj hx_adj).symm⟩
    have hu_comp : H.connectedComponentMk u = e i := by
      have h1 := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hTree r x
      simpa [nbEquiv, u] using h1.symm.trans (nbEquiv.apply_symm_apply (e i))
    let q : ↥(ConnectedComponent.supp (e i)) := ⟨u, hu_comp⟩
    refine ⟨q, hx_adj, fun y hy ↦ ?_, ?_⟩
    · have hy_eq : nbEquiv ⟨y.1.1, hy⟩ = nbEquiv x := by
        rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply, nbEquiv.apply_symm_apply]
        exact y.2
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(G.neighborSet r) ↦ z.1)
        (nbEquiv.injective hy_eq)))
    · by_contra hgt
      have htwo : 1 < (e i).toSimpleGraph.degree q := by omega
      rw [← (e i).toSimpleGraph.card_neighborFinset_eq_degree q, Finset.one_lt_card] at htwo
      obtain ⟨a, ha, b, hb, hab⟩ := htwo
      rw [mem_neighborFinset, connectedComponent_toSimpleGraph_adj] at ha hb
      have hthree : 2 < G.degree x.1 := by
        rw [← G.card_neighborFinset_eq_degree x.1, Finset.two_lt_card]
        exact ⟨r, (G.mem_neighborFinset x.1 r).mpr hx_adj.symm,
          a.1.1, (G.mem_neighborFinset x.1 a.1.1).mpr ha,
          b.1.1, (G.mem_neighborFinset x.1 b.1.1).mpr hb,
          fun h ↦ Set.mem_compl_singleton_iff.mp a.1.2 h.symm,
          fun h ↦ Set.mem_compl_singleton_iff.mp b.1.2 h.symm,
          fun h ↦ hab (Subtype.ext (Subtype.ext h))⟩
      have hxle := hother x.1 (G.ne_of_adj hx_adj).symm
      omega
  choose q hq_adj hq_uniq hq_deg using hq_ex
  have hf_zero : ∀ i : Fin 3, ∃ f : (e i).toSimpleGraph ≃g pathGraph (L i),
      (f (q i)).1 = 0 := fun i ↦ by
    have hiso : Nonempty ((e i).toSimpleGraph ≃g pathGraph (L i)) := by
      have h := hf_ex i; rwa [Nat.card_eq_fintype_card] at h
    exact exists_iso_pathGraph_root_zero (q i) (hq_deg i) hiso
  choose f hf0 using hf_zero
  have hL_pos : ∀ i : Fin 3, 1 ≤ L i := fun i ↦ Fintype.card_pos_iff.mpr ⟨q i⟩
  have hadj_r : ∀ (i : Fin 3) (t : Fin (L i)),
      G.Adj r ((f i).symm t).1.1 ↔ t.1 = 0 := fun i t ↦ by
    constructor
    · intro hrt
      have hqt : (f i).symm t = q i := hq_uniq i _ hrt
      calc t.1 = (f i ((f i).symm t)).1 := by rw [RelIso.apply_symm_apply]
        _ = (f i (q i)).1 := by rw [hqt]
        _ = 0 := hf0 i
    · intro ht
      have htf : t = f i (q i) := Fin.ext (ht.trans (hf0 i).symm)
      rw [htf, RelIso.symm_apply_apply]; exact hq_adj i
  have hadj_diff : ∀ {i j : Fin 3}, i ≠ j → ∀ (ti : Fin (L i)) (tj : Fin (L j)),
      ¬ G.Adj ((f i).symm ti).1.1 ((f j).symm tj).1.1 := by
    intro i j hij ti tj hadj
    have hcomp : H.connectedComponentMk ((f i).symm ti).1 =
        H.connectedComponentMk ((f j).symm tj).1 :=
      ConnectedComponent.connectedComponentMk_eq_of_adj (induce_adj.mpr hadj)
    exact hij (e.injective (((f i).symm ti).2.symm.trans (hcomp.trans ((f j).symm tj).2)))
  let toV : StarlikeIdx (L 0) (L 1) (L 2) → V
    | .center => r | .arm1 t => ((f 0).symm t).1.1
    | .arm2 t => ((f 1).symm t).1.1 | .arm3 t => ((f 2).symm t).1.1
  let armOfNat (u : ↥({r}ᶜ : Set V)) : (n : ℕ) → (hn : n < 3) →
      H.connectedComponentMk u = e ⟨n, hn⟩ → StarlikeIdx (L 0) (L 1) (L 2)
    | 0, _, hu => .arm1 (f 0 ⟨u, hu⟩)
    | 1, _, hu => .arm2 (f 1 ⟨u, hu⟩)
    | 2, _, hu => .arm3 (f 2 ⟨u, hu⟩)
    | n + 3, hn, _ => absurd hn (by omega)
  let invFun : V → StarlikeIdx (L 0) (L 1) (L 2) := fun v ↦
    if hv : v = r then .center
    else
      let u : ↥({r}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩
      let j : Fin 3 := e.symm (H.connectedComponentMk u)
      armOfNat u j.1 j.2 (e.apply_symm_apply _).symm
  have harm_congr : ∀ (u : ↥({r}ᶜ : Set V)) (j i : Fin 3) (hji : j = i)
      (hj : H.connectedComponentMk u = e j) (hi : H.connectedComponentMk u = e i),
      armOfNat u j.1 j.2 hj = armOfNat u i.1 i.2 hi := by
    intro u j i hji hj hi; subst hji; rfl
  have hleft_arm : ∀ (i : Fin 3) (t : Fin (L i)) (s : StarlikeIdx (L 0) (L 1) (L 2)),
      armOfNat ((f i).symm t).1 i.1 i.2 ((f i).symm t).2 = s →
      invFun ((f i).symm t).1.1 = s := by
    intro i t s hs
    have hne : ((f i).symm t).1.1 ≠ r := Set.mem_compl_singleton_iff.mp ((f i).symm t).1.2
    have hcomp : e.symm (H.connectedComponentMk
        ⟨((f i).symm t).1.1, Set.mem_compl_singleton_iff.mpr hne⟩) = i := by
      apply e.injective; rw [e.apply_symm_apply]; exact ((f i).symm t).2
    dsimp only [invFun]
    split_ifs with h_eq
    · exact absurd h_eq hne
    · exact (harm_congr _ _ i hcomp _ ((f i).symm t).2).trans hs
  have hleft : ∀ s, invFun (toV s) = s := by
    rintro (_ | t | t | t)
    · simp [invFun, toV]
    · exact hleft_arm 0 t _ (congrArg StarlikeIdx.arm1 ((f 0).apply_symm_apply t))
    · exact hleft_arm 1 t _ (congrArg StarlikeIdx.arm2 ((f 1).apply_symm_apply t))
    · exact hleft_arm 2 t _ (congrArg StarlikeIdx.arm3 ((f 2).apply_symm_apply t))
  have hright : ∀ v, toV (invFun v) = v := fun v ↦ by
    by_cases hv : v = r
    · simp [invFun, toV, hv]
    · dsimp only [invFun]
      split_ifs
      let u : ↥({r}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩
      have haux : ∀ (j : Fin 3) (hj : H.connectedComponentMk u = e j),
          toV (armOfNat u j.1 j.2 hj) = v := by
        rintro ⟨_ | _ | _ | m, hm⟩ hj
        · exact congrArg (fun z : ↥(ConnectedComponent.supp (e 0)) ↦ z.1.1)
            ((f 0).symm_apply_apply _)
        · exact congrArg (fun z : ↥(ConnectedComponent.supp (e 1)) ↦ z.1.1)
            ((f 1).symm_apply_apply _)
        · exact congrArg (fun z : ↥(ConnectedComponent.supp (e 2)) ↦ z.1.1)
            ((f 2).symm_apply_apply _)
        · omega
      exact haux _ _
  have hmap : ∀ s₁ s₂, G.Adj (toV s₁) (toV s₂) ↔ (starlikeTree (L 0) (L 1) (L 2)).Adj s₁ s₂ := by
    rintro (_ | t₁ | t₁ | t₁) (_ | t₂ | t₂ | t₂)
    all_goals dsimp only [toV, starlikeTree, starlikeAdj]
    all_goals try exact hadj_r _ _
    all_goals try (rw [G.adj_comm]; exact hadj_r _ _)
    all_goals try exact iff_of_false (hadj_diff (by decide) _ _) id
    · simp
    · rw [← (f 0).symm.map_rel_iff, connectedComponent_toSimpleGraph_adj]
    · rw [← (f 1).symm.map_rel_iff, connectedComponent_toSimpleGraph_adj]
    · rw [← (f 2).symm.map_rel_iff, connectedComponent_toSimpleGraph_adj]
  let iso0 : starlikeTree (L 0) (L 1) (L 2) ≃g G :=
    { toFun := toV, invFun := invFun, left_inv := hleft, right_inv := hright,
      map_rel_iff' := fun {s₁ s₂} ↦ hmap s₁ s₂ }
  have hstep1 : ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x ≤ y ∧
      Nonempty (G ≃g starlikeTree x y z) := by
    by_cases h01 : L 0 ≤ L 1
    · exact ⟨L 0, L 1, L 2, hL_pos 0, hL_pos 1, hL_pos 2, h01, ⟨iso0.symm⟩⟩
    · exact ⟨L 1, L 0, L 2, hL_pos 1, hL_pos 0, hL_pos 2, by omega,
        ⟨iso0.symm.trans (starlikeTreeSwapLeft (L 0) (L 1) (L 2))⟩⟩
  obtain ⟨x, y, z, hx, hy, hz, hxy, ⟨iso1⟩⟩ := hstep1
  by_cases hyz : y ≤ z
  · exact ⟨x, y, z, hx, hxy, hyz, ⟨iso1⟩⟩
  · by_cases hxz : x ≤ z
    · exact ⟨x, z, y, hx, hxz, by omega, ⟨iso1.trans (starlikeTreeSwapRight x y z)⟩⟩
    · exact ⟨z, x, y, hz, by omega, hxy,
        ⟨iso1.trans ((starlikeTreeSwapRight x y z).trans (starlikeTreeSwapLeft x z y))⟩⟩

private lemma isSmithSubgraph_of_starlike_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hle : G.adjSpectralRadius ≤ 2)
    {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (e : G ≃g starlikeTree a b c) : G.IsSmithSubgraph := by
  have hrig : ∀ {k : ℕ} (M : SimpleGraph (Fin (k + 1))) [DecidableRel M.Adj]
      (hM : M.adjSpectralRadius = 2) (g : M →g G), Function.Injective g → Nonempty (G ≃g M) :=
    fun M _ hM g hg ↦ hG.nonempty_iso_of_injective_of_adjSpectralRadius_ge g hg
      (by rw [hM]; exact hle)
  by_cases ha2 : 2 ≤ a
  · let m := starlikeTreeMonoEmb ha2 (ha2.trans hab) ((ha2.trans hab).trans hbc)
    obtain ⟨iso⟩ := hrig smithF7Graph adjSpectralRadius_smithF7Graph
      (e.symm.toHom.comp (m.toHom.comp starlike222IsoF7.symm.toHom))
      (e.symm.injective.comp (m.injective.comp starlike222IsoF7.symm.injective))
    exact IsSmithGraph.isSmithSubgraph (Or.inr (Or.inr (Or.inr (Or.inl ⟨iso⟩))))
  · have ha1 : a = 1 := by omega
    subst ha1
    rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | hb3
    · exact Or.inr (Or.inr (Or.inl ⟨c - 1,
        ⟨e.toEmbedding.trans (starlike11cEmbDoubleFork (by omega))⟩⟩))
    · by_cases hc5 : c ≤ 5
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨e.toEmbedding.trans ((starlikeTreeMonoEmb (a' := 1) (b' := 2) (c' := c)
            (a := 1) (b := 2) (c := 5) le_rfl le_rfl hc5).trans
            starlike125IsoF9.toEmbedding)⟩))))
      · let m := starlikeTreeMonoEmb (a' := 1) (b' := 2) (c' := 5)
          (a := 1) (b := 2) (c := c) le_rfl le_rfl (by omega)
        obtain ⟨iso⟩ := hrig smithF9Graph adjSpectralRadius_smithF9Graph
          (e.symm.toHom.comp (m.toHom.comp starlike125IsoF9.symm.toHom))
          (e.symm.injective.comp (m.injective.comp starlike125IsoF9.symm.injective))
        exact IsSmithGraph.isSmithSubgraph (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨iso⟩)))))
    · let m := starlikeTreeMonoEmb (a' := 1) (b' := 3) (c' := 3)
        (a := 1) (b := b) (c := c) le_rfl hb3 (hb3.trans hbc)
      obtain ⟨iso⟩ := hrig smithF8Graph adjSpectralRadius_smithF8Graph
        (e.symm.toHom.comp (m.toHom.comp starlike133IsoF8.symm.toHom))
        (e.symm.injective.comp (m.injective.comp starlike133IsoF8.symm.injective))
      exact IsSmithGraph.isSmithSubgraph (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨iso⟩)))))

private lemma isSmithSubgraph_of_connected_of_adjSpectralRadius_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hle : G.adjSpectralRadius ≤ 2) :
    G.IsSmithSubgraph := by
  classical
  by_cases hacyc : G.IsAcyclic
  · have hTree : G.IsTree := ⟨hG, hacyc⟩
    have hdeg4 : ∀ v : V, G.degree v ≤ 4 := by
      intro v; by_contra hgt
      obtain ⟨f, hf⟩ :=
        nonempty_inj_hom_starGraph_of_le_degree (G := G) (v := v) (m := 5) (by omega)
      have h5 : (starGraph (0 : Fin 6)).adjSpectralRadius ≤ G.adjSpectralRadius :=
        Hom.adjSpectralRadius_le_of_injective f hf
      rw [adjSpectralRadius_starGraph_fin_six] at h5
      linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (2 : ℝ) ^ 2 < 5)]
    by_cases hex4 : ∃ v : V, G.degree v = 4
    · obtain ⟨v, hv⟩ := hex4
      obtain ⟨f, hf⟩ := nonempty_inj_hom_starGraph_of_le_degree (G := G) (v := v) (m := 4)
        (le_of_eq hv.symm)
      obtain ⟨e⟩ := hG.nonempty_iso_of_injective_of_adjSpectralRadius_ge f hf
        (by rw [adjSpectralRadius_starGraph_fin_five]; exact hle)
      exact Or.inr (Or.inl ⟨e⟩)
    · push Not at hex4
      have hdeg3 : ∀ v : V, G.degree v ≤ 3 := fun v ↦ by
        have h4 := hdeg4 v; have hne := hex4 v; omega
      let S₃ : Finset V := Finset.univ.filter fun v ↦ G.degree v = 3
      rcases (by omega : S₃.card = 0 ∨ S₃.card = 1 ∨ 2 ≤ S₃.card) with hS0 | hS1 | hS2
      · have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
          have hv : v ∉ S₃ := by rw [Finset.card_eq_zero.mp hS0]; exact Finset.notMem_empty v
          simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have h3 := hdeg3 v; omega
        obtain ⟨e⟩ := hTree.nonempty_iso_pathGraph_of_degree_le_two hdeg2
        have hcard : 3 ≤ Fintype.card V + 2 := by
          have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty; omega
        exact Or.inl ⟨Fintype.card V + 2, hcard,
          ⟨e.toEmbedding.trans (pathGraphInducedCycleEmb (Fintype.card V))⟩⟩
      · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hS1
        have hr_mem : r ∈ S₃ := hr_eq.symm ▸ Finset.mem_singleton_self r
        have hr : G.degree r = 3 := (Finset.mem_filter.mp hr_mem).2
        have hother : ∀ v : V, v ≠ r → G.degree v ≤ 2 := fun v hvr ↦ by
          have hnot : v ∉ S₃ := by rw [hr_eq]; exact Finset.notMem_singleton.mpr hvr
          simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have h3 := hdeg3 v; omega
        obtain ⟨a, b, c, ha, hab, hbc, ⟨e⟩⟩ :=
          exists_iso_starlikeTree_of_unique_deg_three hTree r hr hother
        exact isSmithSubgraph_of_starlike_iso hG hle ha hab hbc e
      · obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hS2
        simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
        obtain ⟨p, hp⟩ := hG.exists_isPath u w
        obtain ⟨f, hf⟩ := nonempty_inj_hom_smithDoubleFork_of_two_deg_three hacyc huw hu hw p hp
        obtain ⟨iso⟩ := hG.nonempty_iso_of_injective_of_adjSpectralRadius_ge f hf
          (by rw [adjSpectralRadius_smithDoubleForkGraph]; exact hle)
        exact Or.inr (Or.inr (Or.inl ⟨p.length - 1, ⟨iso⟩⟩))
  · obtain ⟨v, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hacyc
    have hc3 : 3 ≤ c.length := hc.three_le_length
    obtain ⟨f⟩ := (cycleGraph_isContained_iff (by omega : 2 < c.length)).mpr ⟨v, c, hc, rfl⟩
    have : Nonempty (Fin c.length) := ⟨⟨0, by omega⟩⟩
    obtain ⟨iso⟩ := hG.nonempty_iso_of_injective_of_adjSpectralRadius_ge f.toHom f.injective
      (by rw [adjSpectralRadius_cycleGraph_of_three_le hc3]; exact hle)
    exact Or.inl ⟨c.length, hc3, ⟨iso⟩⟩

/-- **Smith's classification theorem (`ρ(G) ≤ 2`)**: a finite connected simple graph `G` has
adjacency spectral radius at most `2` if and only if `G` is a Smith subgraph. -/
theorem Connected.adjSpectralRadius_le_two_iff_isSmithSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius ≤ 2 ↔ G.IsSmithSubgraph :=
  ⟨isSmithSubgraph_of_connected_of_adjSpectralRadius_le_two hG,
    IsSmithSubgraph.adjSpectralRadius_le_two⟩

/-- **Smith's classification theorem (`ρ(G) = 2`)**: a finite connected simple graph `G` has
adjacency spectral radius equal to `2` if and only if `G` is a Smith graph. -/
theorem Connected.adjSpectralRadius_eq_two_iff_isSmithGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius = 2 ↔ G.IsSmithGraph := by
  refine ⟨fun heq ↦ ?_, IsSmithGraph.adjSpectralRadius_eq_two⟩
  have hsub : G.IsSmithSubgraph := hG.adjSpectralRadius_le_two_iff_isSmithSubgraph.mp heq.le
  obtain ⟨m, ⟨f⟩⟩ := (isSmithSubgraph_iff_exists_smithModel G).mp hsub
  have : Nonempty V := hG.nonempty
  obtain ⟨iso⟩ := m.connected.nonempty_iso_of_injective_of_adjSpectralRadius_ge
    f.toHom f.injective (by rw [m.adjSpectralRadius_eq_two, heq])
  exact (isSmithGraph_iff_exists_smithModel G).mpr ⟨m, ⟨iso.symm⟩⟩

/-- Every finite connected simple graph that is not a Smith subgraph has adjacency spectral radius
strictly greater than `2`. -/
theorem Connected.two_lt_adjSpectralRadius_of_not_isSmithSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (h : ¬ G.IsSmithSubgraph) :
    2 < G.adjSpectralRadius :=
  lt_of_not_ge (mt hG.adjSpectralRadius_le_two_iff_isSmithSubgraph.mp h)

/-- Every finite connected proper Smith subgraph (i.e., a Smith subgraph that is not itself a
Smith graph) has adjacency spectral radius strictly less than `2`. -/
theorem Connected.adjSpectralRadius_lt_two_of_isSmithSubgraph_of_not_isSmithGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hsub : G.IsSmithSubgraph) (hnot : ¬ G.IsSmithGraph) :
    G.adjSpectralRadius < 2 :=
  lt_of_le_of_ne hsub.adjSpectralRadius_le_two
    (mt hG.adjSpectralRadius_eq_two_iff_isSmithGraph.mp hnot)

end Classification

/-! ### 5. Non-Line-Graph Witnesses and Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma lineGraph_isClawFree_aux {W : Type*} (H : SimpleGraph W) :
    H.lineGraph.IsClawFree := by
  classical
  rw [H.lineGraph.isClawFree_iff]
  rintro e₀ t ht ⟨hind, hcard⟩
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, ht_eq⟩ := Finset.card_eq_three.mp hcard
  rw [ht_eq] at ht hind
  have hex : ∀ x ∈ ({e₁, e₂, e₃} : Finset H.edgeSet), ∃ v, v ∈ (e₀ : Sym2 W) ∧ v ∈ (x : Sym2 W) :=
    fun x hx ↦ ((lineGraph_adj_iff_exists.mp ((H.lineGraph.mem_neighborSet e₀ x).mp (ht hx))).2)
  obtain ⟨v₁, hv₁₀, hv₁₁⟩ := hex e₁ (by simp)
  obtain ⟨v₂, hv₂₀, hv₂₂⟩ := hex e₂ (by simp)
  obtain ⟨v₃, hv₃₀, hv₃₃⟩ := hex e₃ (by simp)
  rcases e₀ with ⟨⟨u, w⟩, _⟩
  simp only [Sym2.mem_iff] at hv₁₀ hv₂₀ hv₃₀
  have hpair : ∀ {a b : H.edgeSet}, a ∈ ({e₁, e₂, e₃} : Finset H.edgeSet) →
      b ∈ ({e₁, e₂, e₃} : Finset H.edgeSet) → a ≠ b →
      ∀ v, v ∈ (a : Sym2 W) → v ∈ (b : Sym2 W) → False :=
    fun ha hb hab v hva hvb ↦ hind ha hb hab (lineGraph_adj_iff_exists.mpr ⟨hab, v, hva, hvb⟩)
  rcases hv₁₀ with rfl | rfl <;> rcases hv₂₀ with h2 | h2 <;> rcases hv₃₀ with h3 | h3
  all_goals
    first
    | exact hpair (by simp) (by simp) h12 _ hv₁₁ (h2 ▸ hv₂₂)
    | exact hpair (by simp) (by simp) h13 _ hv₁₁ (h3 ▸ hv₃₃)
    | exact hpair (by simp) (by simp) h23 _ (h2 ▸ hv₂₂) (h3 ▸ hv₃₃)

private lemma not_isClawFree_of_triple {V : Type*} {G : SimpleGraph V}
    (c a b d : V) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hca : G.Adj c a) (hcb : G.Adj c b) (hcd : G.Adj c d)
    (hnab : ¬ G.Adj a b) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    ¬ G.IsClawFree := by
  classical
  intro hG
  let t : Finset V := {a, b, d}
  have hsub : (t : Set V) ⊆ G.neighborSet c := fun x hx ↦ by
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hind : G.IsNIndepSet 3 t := by
    refine ⟨fun x hx y hy hxy hadj ↦ ?_,
      by rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]⟩
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact hxy rfl | exact hnab hadj | exact hnad hadj | exact hnbd hadj
      | exact hnab hadj.symm | exact hnad hadj.symm | exact hnbd hadj.symm
  exact G.isClawFree_iff.mp hG c t hsub hind

private lemma not_nonempty_iso_lineGraph_of_not_isClawFree {V W : Type*}
    {G : SimpleGraph V} (hG : ¬ G.IsClawFree) (H : SimpleGraph W) :
    ¬ Nonempty (G ≃g H.lineGraph) :=
  fun ⟨e⟩ ↦ hG (e.isClawFree_iff.mpr (lineGraph_isClawFree_aux H))

/-- The four-leaf star `starGraph (0 : Fin 5)` ($K_{1, 4}$) is not claw-free. -/
theorem not_isClawFree_starGraph_fin_five : ¬ (starGraph (0 : Fin 5)).IsClawFree :=
  not_isClawFree_of_triple 0 1 2 3 (by decide) (by decide) (by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Every double-fork Smith graph `smithDoubleForkGraph k` ($W_{k+6}$) is not claw-free. -/
theorem not_isClawFree_smithDoubleForkGraph (k : ℕ) : ¬ (smithDoubleForkGraph k).IsClawFree := by
  refine not_isClawFree_of_triple ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
    (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [smithDoubleForkGraph_adj]

/-- The four-leaf star `starGraph (0 : Fin 5)` ($K_{1, 4}$) is not isomorphic to the line graph
of any simple graph `H`. -/
theorem not_nonempty_iso_lineGraph_starGraph_fin_five {W : Type*} (H : SimpleGraph W) :
    ¬ Nonempty (starGraph (0 : Fin 5) ≃g H.lineGraph) :=
  not_nonempty_iso_lineGraph_of_not_isClawFree not_isClawFree_starGraph_fin_five H

/-- No double-fork Smith graph `smithDoubleForkGraph k` ($W_{k+6}$) is isomorphic to the line
graph of any simple graph `H`. -/
theorem not_nonempty_iso_lineGraph_smithDoubleForkGraph (k : ℕ) {W : Type*} (H : SimpleGraph W) :
    ¬ Nonempty (smithDoubleForkGraph k ≃g H.lineGraph) :=
  not_nonempty_iso_lineGraph_of_not_isClawFree (not_isClawFree_smithDoubleForkGraph k) H

/-- Positive `[Nontrivial]` witness: `cycleGraph 3` ($C_3$) is a Smith graph. -/
theorem isSmithGraph_cycleGraph_three : (cycleGraph 3).IsSmithGraph :=
  Or.inl ⟨3, le_rfl, ⟨RelIso.refl _⟩⟩

/-- Positive `[Nontrivial]` witness: `starGraph (0 : Fin 5)` ($K_{1, 4}$) is a Smith graph. -/
theorem isSmithGraph_starGraph_fin_five : (starGraph (0 : Fin 5)).IsSmithGraph :=
  Or.inr (Or.inl ⟨RelIso.refl _⟩)

/-- Positive `[Nontrivial]` witness family: every `smithDoubleForkGraph k` ($W_{k+6}$) is a
Smith graph. -/
theorem isSmithGraph_smithDoubleForkGraph (k : ℕ) : (smithDoubleForkGraph k).IsSmithGraph :=
  Or.inr (Or.inr (Or.inl ⟨k, ⟨RelIso.refl _⟩⟩))

/-- Positive `[Nontrivial]` witness: `smithF7Graph` ($F_7 = T(2, 2, 2)$) is a Smith graph. -/
theorem isSmithGraph_smithF7Graph : smithF7Graph.IsSmithGraph :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨RelIso.refl _⟩)))

/-- Positive `[Nontrivial]` witness: `smithF8Graph` ($F_8 = T(1, 3, 3)$) is a Smith graph. -/
theorem isSmithGraph_smithF8Graph : smithF8Graph.IsSmithGraph :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨RelIso.refl _⟩))))

/-- Positive `[Nontrivial]` witness: `smithF9Graph` ($F_9 = T(1, 2, 5)$) is a Smith graph. -/
theorem isSmithGraph_smithF9Graph : smithF9Graph.IsSmithGraph :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨RelIso.refl _⟩))))

/-- Positive `[Nontrivial]` witness family: every nonempty path graph `pathGraph n` (`1 ≤ n`) is
a Smith subgraph. -/
theorem isSmithSubgraph_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).IsSmithSubgraph :=
  Or.inl ⟨n + 2, by omega, ⟨pathGraphInducedCycleEmb n⟩⟩

/-- Negative `[Nontrivial]` witness: `pathGraph 3` ($P_3$) is not a Smith graph. -/
theorem not_isSmithGraph_pathGraph_three : ¬ (pathGraph 3).IsSmithGraph := by
  intro h; have h2 := h.adjSpectralRadius_eq_two; rw [adjSpectralRadius_pathGraph_three] at h2
  linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]

/-- Strict spectral-radius witness on a proper Smith subgraph:
`(pathGraph 3).adjSpectralRadius < 2`. -/
theorem adjSpectralRadius_pathGraph_three_lt_two : (pathGraph 3).adjSpectralRadius < 2 :=
  (connected_pathGraph_add_one 2).adjSpectralRadius_lt_two_of_isSmithSubgraph_of_not_isSmithGraph
    (isSmithSubgraph_pathGraph (by omega)) not_isSmithGraph_pathGraph_three

/-- Negative `[Nontrivial]` witness: `starGraph (0 : Fin 6)` ($K_{1, 5}$) is not a Smith
subgraph. -/
theorem not_isSmithSubgraph_starGraph_fin_six : ¬ (starGraph (0 : Fin 6)).IsSmithSubgraph := by
  intro h; have hle := h.adjSpectralRadius_le_two; rw [adjSpectralRadius_starGraph_fin_six] at hle
  linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (2 : ℝ) ^ 2 < 5)]

/-- Strict spectral-radius witness above `2`: `2 < (starGraph (0 : Fin 6)).adjSpectralRadius`. -/
theorem two_lt_adjSpectralRadius_starGraph_fin_six :
    2 < (starGraph (0 : Fin 6)).adjSpectralRadius :=
  (connected_starGraph 0).two_lt_adjSpectralRadius_of_not_isSmithSubgraph
    not_isSmithSubgraph_starGraph_fin_six

/-- Negative `[Nontrivial]` witness: `completeGraph (Fin 4)` ($K_4$, spectral radius `3`) is not
a Smith subgraph. -/
theorem not_isSmithSubgraph_completeGraph_fin_four :
    ¬ (completeGraph (Fin 4)).IsSmithSubgraph := by
  intro h; have hle := h.adjSpectralRadius_le_two
  rw [adjSpectralRadius_top, Fintype.card_fin] at hle; norm_num at hle

end Witnesses

end SimpleGraph
