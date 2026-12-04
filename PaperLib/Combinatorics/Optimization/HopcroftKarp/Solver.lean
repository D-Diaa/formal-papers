/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Optimization.HopcroftKarp.DfsPhase
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Constructive Hopcroft–Karp Solver, Permutation Decision, and Permanent Positivity

Combines `SimpleGraph.bfsPhase` and `SimpleGraph.dfsPhase` with the bipartite phase-progress
theorem `SimpleGraph.hopcroftKarp_terminates_bipartite_le` to give a complete polynomial-time
bipartite maximum-matching solver `SimpleGraph.hopcroftKarp` running in
`O((n + m + edges.length) * √n)` algebraic operations, a square permutation decision procedure
`SimpleGraph.checkPerm` running in `O(edges.length * √n)` operations, a matrix permanent positivity
equivalence `SimpleGraph.permanent_pos_iff_checkPerm`, and concrete phase-progress and obstruction
witnesses under standard Lean axioms.

## Main declarations

- `SimpleGraph.hopcroftKarpAux`, `SimpleGraph.hopcroftKarp`, `SimpleGraph.hopcroftKarp_spec`,
  `SimpleGraph.hopcroftKarp_ops_le`.
- `SimpleGraph.permOfBipartiteMatchVec`, `SimpleGraph.permOfBipartiteMatchVec_mem`,
  `SimpleGraph.checkPerm`, `SimpleGraph.checkPerm_spec`, `SimpleGraph.checkPerm_ops_le`,
  `SimpleGraph.permanent_pos_iff_checkPerm`.
- `SimpleGraph.p4Graph`, `SimpleGraph.p4DisjointP2Graph`,
  `SimpleGraph.p4_phase_progress_witness`, `SimpleGraph.p4DisjointP2_phase_progress_witness`,
  `SimpleGraph.hopcroftKarp_p4_witness`, `SimpleGraph.checkPerm_k22_witness`,
  `SimpleGraph.checkPerm_hallObstruction_witness`.
-/

@[expose] public section

namespace SimpleGraph

open Finset

section ConstructiveBipartiteHopcroftKarp

/-- Run up to `fuel` BFS + DFS Hopcroft–Karp phases from matching vectors `(mL, mR)`. -/
def hopcroftKarpAux {n m : ℕ} (adj : Vector (List (Fin m)) n) :
    ℕ → Vector (Option (Fin m)) n → Vector (Option (Fin n)) m → ℕ →
      Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ
  | 0, mL, mR, ops => (mL, mR, ops)
  | fuel + 1, mL, mR, ops =>
      let (res, ops1) := bfsPhase adj mL mR
      match res with
      | none => (mL, mR, ops + ops1)
      | some (t, distL) =>
          let (mL', mR', ops2) := dfsPhase adj t distL mL mR
          hopcroftKarpAux adj fuel mL' mR' (ops + ops1 + ops2)

/-- Full constructive bipartite Hopcroft–Karp maximum-cardinality matching solver on `Fin n ⊕ Fin m`
in `O((n + m + edges.length) * √n)` operations. -/
def hopcroftKarp (n m : ℕ) (edges : List (Fin n × Fin m)) :
    Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ :=
  let (adj, ops0) := buildBipartiteAdj n m edges
  hopcroftKarpAux adj (2 * Nat.sqrt n + 3)
    (Vector.replicate n none) (Vector.replicate m none) (n + m + ops0)

private def hkStep {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (st : Vector (Option (Fin m)) n × Vector (Option (Fin n)) m) :
    Vector (Option (Fin m)) n × Vector (Option (Fin n)) m :=
  match (bfsPhase adj st.1 st.2).1 with
  | none => st
  | some (t, distL) =>
      let (mL', mR', _) := dfsPhase adj t distL st.1 st.2
      (mL', mR')

private def hkTraj {n m : ℕ} (adj : Vector (List (Fin m)) n) :
    ℕ → Vector (Option (Fin m)) n × Vector (Option (Fin n)) m
  | 0 => (Vector.replicate n none, Vector.replicate m none)
  | k + 1 => hkStep adj (hkTraj adj k)

private lemma matchingOfMatchL_replicate_none (n m : ℕ) :
    matchingOfMatchL (Vector.replicate n (none : Option (Fin m))) = ∅ := by
  ext e
  simp only [mem_matchingOfMatchL_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro u _ h
  simp at h

private lemma hkTraj_spec {n m : ℕ} (edges : List (Fin n × Fin m))
    {adj : Vector (List (Fin m)) n} (hadj : ∀ u v, v ∈ adj[u.1] ↔ (u, v) ∈ edges) :
    (∀ k : ℕ, IsBipartiteMatchVec edges (hkTraj adj k).1 (hkTraj adj k).2) ∧
      (bipartiteEdgeListGraph n m edges).IsHopcroftKarpPhaseSeq
        fun k ↦ matchingOfMatchL (hkTraj adj k).1 := by
  have hv_all : ∀ k : ℕ, IsBipartiteMatchVec edges (hkTraj adj k).1 (hkTraj adj k).2 := by
    intro k
    induction k with
    | zero => exact isBipartiteMatchVec_empty n m edges
    | succ k ih =>
      dsimp only [hkTraj, hkStep]
      cases hbfs : (bfsPhase adj (hkTraj adj k).1 (hkTraj adj k).2).1 with
      | none => exact ih
      | some p =>
        obtain ⟨t, distL⟩ := p
        have hbs := (bfsPhase_spec edges hadj ih).2 t distL hbfs
        exact (dfsPhase_spec edges hadj ih hbs.2.1 hbs.2.2).1
  refine ⟨hv_all, matchingOfMatchL_replicate_none n m, fun k ↦ ?_⟩
  have hvk := hv_all k
  have hm := isMatchingFinset_matchingOfMatchL hvk
  cases hbfs : (bfsPhase adj (hkTraj adj k).1 (hkTraj adj k).2).1 with
  | none =>
    left
    have hno := (bfsPhase_spec edges hadj hvk).1 hbfs
    have hmax := (isMaxCardMatching_iff_not_exists_isAugmentingPath hm).mpr
      fun ⟨a, b, p, hp⟩ ↦ hno ⟨a, b, p, hp⟩
    refine ⟨hmax, ?_⟩
    dsimp only [hkTraj, hkStep]
    rw [hbfs]
  | some p =>
    right
    obtain ⟨t, distL⟩ := p
    obtain ⟨hmin, hzero, hcomp⟩ := (bfsPhase_spec edges hadj hvk).2 t distL hbfs
    obtain ⟨_, Pfam, hPfam, heqM⟩ := dfsPhase_spec edges hadj hvk hzero hcomp
    refine ⟨2 * t + 1, Pfam, hmin, hPfam, ?_⟩
    dsimp only [hkTraj, hkStep]
    rw [hbfs]
    exact heqM

private lemma hopcroftKarpAux_of_exists_max {n m : ℕ} (edges : List (Fin n × Fin m))
    {adj : Vector (List (Fin m)) n} (hadj : ∀ u v, v ∈ adj[u.1] ↔ (u, v) ∈ edges)
    (hmax_all : ∀ k : ℕ, IsBipartiteMatchVec edges (hkTraj adj k).1 (hkTraj adj k).2) :
    ∀ (fuel k ops : ℕ),
      (∃ j < fuel, (bipartiteEdgeListGraph n m edges).IsMaxCardMatching
        (matchingOfMatchL (hkTraj adj (k + j)).1)) →
      ∃ k' : ℕ,
        (hopcroftKarpAux adj fuel (hkTraj adj k).1 (hkTraj adj k).2 ops).1 =
          (hkTraj adj k').1 ∧
        (hopcroftKarpAux adj fuel (hkTraj adj k).1 (hkTraj adj k).2 ops).2.1 =
          (hkTraj adj k').2 ∧
        (bipartiteEdgeListGraph n m edges).IsMaxCardMatching
          (matchingOfMatchL (hkTraj adj k').1)
  | 0, _, _, ⟨j, hj, _⟩ => (Nat.not_lt_zero j hj).elim
  | fuel + 1, k, ops, ⟨j, hj, hmj⟩ => by
    dsimp only [hopcroftKarpAux]
    cases hbfs : (bfsPhase adj (hkTraj adj k).1 (hkTraj adj k).2).1 with
    | none =>
      have hvk := hmax_all k
      have hm := isMatchingFinset_matchingOfMatchL hvk
      have hno := (bfsPhase_spec edges hadj hvk).1 hbfs
      have hmax := (isMaxCardMatching_iff_not_exists_isAugmentingPath hm).mpr
        fun ⟨a, b, p, hp⟩ ↦ hno ⟨a, b, p, hp⟩
      exact ⟨k, rfl, rfl, hmax⟩
    | some p =>
      obtain ⟨t, distL⟩ := p
      have hj_ne : j ≠ 0 := by
        rintro rfl
        have hvk := hmax_all k
        have hm := isMatchingFinset_matchingOfMatchL hvk
        have htop := (isMaxCardMatching_iff_minAugPathLen_eq_top hm).mp
          (by simpa using hmj)
        have hnat := ((bfsPhase_spec edges hadj hvk).2 t distL hbfs).1
        rw [htop] at hnat
        exact ENat.natCast_ne_top (2 * t + 1) hnat.symm
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
      have heq_step : (let (mL', mR', _) := dfsPhase adj t distL (hkTraj adj k).1 (hkTraj adj k).2
          (mL', mR')) = hkTraj adj (k + 1) := by
        dsimp only [hkTraj, hkStep]
        rw [hbfs]
      have hml' : (dfsPhase adj t distL (hkTraj adj k).1 (hkTraj adj k).2).1 =
          (hkTraj adj (k + 1)).1 :=
        congrArg Prod.fst heq_step
      have hmr' : (dfsPhase adj t distL (hkTraj adj k).1 (hkTraj adj k).2).2.1 =
          (hkTraj adj (k + 1)).2 :=
        congrArg Prod.snd heq_step
      dsimp only
      rw [hml', hmr']
      refine hopcroftKarpAux_of_exists_max edges hadj hmax_all fuel (k + 1) _
        ⟨j', Nat.lt_of_succ_lt_succ hj, ?_⟩
      rwa [show k + 1 + j' = k + (j' + 1) by omega]

/-- Correctness of `SimpleGraph.hopcroftKarp`: returns a valid matching representation whose induced
matching has maximum cardinality in `bipartiteEdgeListGraph n m edges`. -/
theorem hopcroftKarp_spec (n m : ℕ) (edges : List (Fin n × Fin m)) :
    IsBipartiteMatchVec edges (hopcroftKarp n m edges).1 (hopcroftKarp n m edges).2.1 ∧
      (bipartiteEdgeListGraph n m edges).IsMaxCardMatching
        (matchingOfMatchL (hopcroftKarp n m edges).1) := by
  have hadj := (buildBipartiteAdj_spec n m edges).1
  obtain ⟨hv_all, hseq⟩ := hkTraj_spec edges hadj
  have hbip := isBipartiteWith_bipartiteEdgeListGraph n m edges
  have hX : (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin m)).card ≤ n := by
    calc (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin m)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  have hterm := hopcroftKarp_terminates_bipartite_le hbip hX hseq
  obtain ⟨k', hkL, hkR, hmax⟩ := hopcroftKarpAux_of_exists_max edges hadj hv_all
    (2 * Nat.sqrt n + 3) 0 (n + m + (buildBipartiteAdj n m edges).2)
    ⟨2 * Nat.sqrt n + 2, by omega, by simpa using hterm⟩
  have hL : (hopcroftKarp n m edges).1 = (hkTraj (buildBipartiteAdj n m edges).1 k').1 := hkL
  have hR : (hopcroftKarp n m edges).2.1 = (hkTraj (buildBipartiteAdj n m edges).1 k').2 := hkR
  rw [hL, hR]
  exact ⟨hv_all k', hmax⟩

private lemma hopcroftKarpAux_ops_le {n m : ℕ} {edges : List (Fin n × Fin m)}
    {adj : Vector (List (Fin m)) n} (hadj : (∑ u : Fin n, adj[u.1].length) = edges.length) :
    ∀ (fuel : ℕ) (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) (ops : ℕ),
      (hopcroftKarpAux adj fuel mL mR ops).2.2 ≤ ops + fuel * (7 * n + 2 * edges.length)
  | 0, mL, mR, ops => by dsimp only [hopcroftKarpAux]; omega
  | fuel + 1, mL, mR, ops => by
    dsimp only [hopcroftKarpAux]
    have hbfs := bfsPhase_ops_le hadj mL mR
    cases h : (bfsPhase adj mL mR).1 with
    | none =>
      dsimp only
      calc ops + (bfsPhase adj mL mR).2
          ≤ ops + (2 * n + edges.length) := Nat.add_le_add_left hbfs ops
        _ ≤ ops + (fuel + 1) * (7 * n + 2 * edges.length) := by
          have h1 : 2 * n + edges.length ≤ 1 * (7 * n + 2 * edges.length) := by omega
          exact Nat.add_le_add_left
            (h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left 1 fuel))) ops
    | some p =>
      obtain ⟨t, distL⟩ := p
      dsimp only
      have hdfs := dfsPhase_ops_le hadj t distL mL mR
      have ih := hopcroftKarpAux_ops_le hadj fuel
        (dfsPhase adj t distL mL mR).1 (dfsPhase adj t distL mL mR).2.1
        (ops + (bfsPhase adj mL mR).2 + (dfsPhase adj t distL mL mR).2.2)
      calc (hopcroftKarpAux adj fuel _ _ _).2.2
          ≤ ops + (bfsPhase adj mL mR).2 + (dfsPhase adj t distL mL mR).2.2 +
              fuel * (7 * n + 2 * edges.length) := ih
        _ ≤ ops + (2 * n + edges.length) + (4 * n + edges.length) +
              fuel * (7 * n + 2 * edges.length) := by omega
        _ ≤ ops + (fuel + 1) * (7 * n + 2 * edges.length) := by
          rw [show (fuel + 1) * (7 * n + 2 * edges.length) =
            7 * n + 2 * edges.length + fuel * (7 * n + 2 * edges.length) by ring]
          omega

private lemma hopcroftKarp_ops_exact_le (n m : ℕ) (edges : List (Fin n × Fin m)) :
    (hopcroftKarp n m edges).2.2 ≤
      2 * n + m + edges.length + (2 * Nat.sqrt n + 3) * (7 * n + 2 * edges.length) := by
  have hadj := (buildBipartiteAdj_spec n m edges).2.1
  have hops0 := (buildBipartiteAdj_spec n m edges).2.2
  dsimp only [hopcroftKarp]
  have haux := hopcroftKarpAux_ops_le hadj (2 * Nat.sqrt n + 3)
    (Vector.replicate n none) (Vector.replicate m none)
    (n + m + (buildBipartiteAdj n m edges).2)
  omega

/-- Explicit `O((n + m + edges.length) * √n)` operation count bound for
`SimpleGraph.hopcroftKarp`. -/
theorem hopcroftKarp_ops_le (n m : ℕ) (edges : List (Fin n × Fin m)) :
    (hopcroftKarp n m edges).2.2 ≤
      16 * (n + m + edges.length + 1) * (Nat.sqrt n + 1) := by
  have hex := hopcroftKarp_ops_exact_le n m edges
  set s := Nat.sqrt n
  have hn_lt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hs_cases : (14 * s + 23) * n ≤ 16 * (n + 1) * (s + 1) := by
    by_cases hs : s ≤ 3
    · interval_cases s <;> nlinarith
    · have hs4 : 4 ≤ s := by omega
      nlinarith
  have hE : (4 * s + 7) * edges.length ≤ 16 * edges.length * (s + 1) := by nlinarith
  have hm : m ≤ 16 * m * (s + 1) := by nlinarith
  calc (hopcroftKarp n m edges).2.2
      ≤ 2 * n + m + edges.length + (2 * s + 3) * (7 * n + 2 * edges.length) := hex
    _ = (14 * s + 23) * n + m + (4 * s + 7) * edges.length := by ring
    _ ≤ 16 * (n + 1) * (s + 1) + 16 * m * (s + 1) + 16 * edges.length * (s + 1) := by omega
    _ = 16 * (n + m + edges.length + 1) * (s + 1) := by ring

/-- Base case of `SimpleGraph.hopcroftKarpAux` when remaining fuel is `0`. -/
@[simp] theorem hopcroftKarpAux_zero {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) (ops : ℕ) :
    hopcroftKarpAux adj 0 mL mR ops = (mL, mR, ops) := rfl

private lemma matchingOfMatchL_card_le_left {n m : ℕ} (mL : Vector (Option (Fin m)) n) :
    (matchingOfMatchL mL).card ≤ n := by
  rw [card_matchingOfMatchL]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Construct the `Equiv.Perm (Fin n)` encoded by a complete square bipartite matching vector. -/
def permOfBipartiteMatchVec {n : ℕ} (edges : List (Fin n × Fin n))
    (mL : Vector (Option (Fin n)) n) (mR : Vector (Option (Fin n)) n)
    (hhv : IsBipartiteMatchVec edges mL mR)
    (hall : ∀ u : Fin n, mL[u.1].isSome) : Equiv.Perm (Fin n) :=
  let toFun : Fin n → Fin n := fun u ↦ mL[u.1].get (hall u)
  let invFun : Fin n → Fin n := fun v ↦ mR[v.1].getD v
  have hto_eq : ∀ u : Fin n, mL[u.1] = some (toFun u) := fun u ↦ (Option.some_get (hall u)).symm
  have hinj : Function.Injective toFun := fun u₁ u₂ heq ↦ by
    have h1 := (hhv.1 u₁ (toFun u₁) (hto_eq u₁)).2
    have h2 := (hhv.1 u₂ (toFun u₂) (hto_eq u₂)).2
    rw [heq] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  have hsurj : Function.Surjective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, rfl⟩ |>.2
  { toFun := toFun
    invFun := invFun
    left_inv := fun u ↦ by
      have hmr := (hhv.1 u (toFun u) (hto_eq u)).2
      simp [invFun, hmr]
    right_inv := fun v ↦ by
      obtain ⟨u, rfl⟩ := hsurj v
      have hmr := (hhv.1 u (toFun u) (hto_eq u)).2
      simp [invFun, hmr] }

/-- Every pair `(i, σ i)` of the extracted permutation `permOfBipartiteMatchVec` lies in `edges`.
-/
theorem permOfBipartiteMatchVec_mem {n : ℕ} (edges : List (Fin n × Fin n))
    (mL : Vector (Option (Fin n)) n) (mR : Vector (Option (Fin n)) n)
    (hhv : IsBipartiteMatchVec edges mL mR)
    (hall : ∀ u : Fin n, mL[u.1].isSome) (i : Fin n) :
    (i, permOfBipartiteMatchVec edges mL mR hhv hall i) ∈ edges :=
  (hhv.1 i _ (Option.some_get (hall i)).symm).1

/-- Constructive permutation checker via Hopcroft–Karp on `n × n` edge list `edges`, returning
`(ok, permOpt, ops)` in `O((edges.length + 1) * (√n + 1))` operations. -/
def checkPerm (n : ℕ) (edges : List (Fin n × Fin n)) :
    Bool × Option (Equiv.Perm (Fin n)) × ℕ :=
  if edges.length < n then (false, none, 1)
  else
    let res := hopcroftKarp n n edges
    if hall : ∀ u : Fin n, res.1[u.1].isSome then
      (true, some (permOfBipartiteMatchVec edges res.1 res.2.1
        (hopcroftKarp_spec n n edges).1 hall), res.2.2 + n)
    else (false, none, res.2.2 + n)

/-- On an empty edge list with `0 < n`, `SimpleGraph.checkPerm` returns `(false, none, 1)`. -/
@[simp] theorem checkPerm_nil {n : ℕ} (hn : 0 < n) :
    checkPerm n [] = (false, none, 1) := by
  simp [checkPerm, hn]

/-- Soundness and completeness of `SimpleGraph.checkPerm`. -/
theorem checkPerm_spec (n : ℕ) (edges : List (Fin n × Fin n)) :
    ((checkPerm n edges).1 = true ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (i, σ i) ∈ edges) ∧
      ((checkPerm n edges).1 = true → ∃ σ : Equiv.Perm (Fin n),
        (checkPerm n edges).2.1 = some σ ∧ ∀ i : Fin n, (i, σ i) ∈ edges) ∧
      ((checkPerm n edges).1 = false → (checkPerm n edges).2.1 = none) := by
  by_cases hlen : edges.length < n
  · have hcp : checkPerm n edges = (false, none, 1) := by
      dsimp only [checkPerm]
      split_ifs
      rfl
    rw [hcp]
    refine ⟨⟨fun h ↦ by contradiction, fun ⟨σ, hσ⟩ ↦ ?_⟩, fun h ↦ by contradiction,
      fun _ ↦ rfl⟩
    let f : Fin n → Fin n × Fin n := fun i ↦ (i, σ i)
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ (Prod.mk.inj heq).1
    have hcard : n ≤ edges.toFinset.card := by
      calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
        _ = ((Finset.univ : Finset (Fin n)).image f).card :=
            (Finset.card_image_of_injective Finset.univ hf_inj).symm
        _ ≤ edges.toFinset.card := Finset.card_le_card fun p hp ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
            exact List.mem_toFinset.mpr (hσ i)
    have := List.toFinset_card_le edges
    omega
  · by_cases hall : ∀ u : Fin n, (hopcroftKarp n n edges).1[u.1].isSome
    · let σ₀ := permOfBipartiteMatchVec edges (hopcroftKarp n n edges).1
        (hopcroftKarp n n edges).2.1 (hopcroftKarp_spec n n edges).1 hall
      have hcp : checkPerm n edges = (true, some σ₀, (hopcroftKarp n n edges).2.2 + n) := by
        dsimp only [checkPerm]
        split_ifs
        rfl
      rw [hcp]
      refine ⟨⟨fun _ ↦ ⟨σ₀, fun i ↦ permOfBipartiteMatchVec_mem _ _ _ _ hall i⟩, fun _ ↦ rfl⟩,
        fun _ ↦ ⟨σ₀, rfl, fun i ↦ permOfBipartiteMatchVec_mem _ _ _ _ hall i⟩,
        fun h ↦ by contradiction⟩
    · have hcp : checkPerm n edges = (false, none, (hopcroftKarp n n edges).2.2 + n) := by
        dsimp only [checkPerm]
        split_ifs
        rfl
      rw [hcp]
      refine ⟨⟨fun h ↦ by contradiction, fun ⟨σ, hσ⟩ ↦ ?_⟩, fun h ↦ by contradiction,
        fun _ ↦ rfl⟩
      exfalso
      apply hall
      let Mσ : Finset (Sym2 (Fin n ⊕ Fin n)) :=
        (Finset.univ : Finset (Fin n)).image fun i ↦ s(Sum.inl i, Sum.inr (σ i))
      have hMσ : (bipartiteEdgeListGraph n n edges).IsMatchingFinset Mσ := by
        rw [isMatchingFinset_iff]
        refine ⟨fun e he ↦ ?_,
          fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
          exact hσ i
        · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp he₁
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp he₂
          rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx₁) with rfl | rfl <;>
            rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx₂) with hx | hx
          · cases Sum.inl.inj hx; rfl
          · cases hx
          · cases hx
          · cases σ.injective (Sum.inr.inj hx); rfl
      have hMσ_card : Mσ.card = n := by
        calc Mσ.card = (Finset.univ : Finset (Fin n)).card :=
              Finset.card_image_of_injective Finset.univ fun i₁ i₂ heq ↦ by
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact Sum.inl.inj h1
                · cases h1
          _ = n := Finset.card_fin n
      have hmax := (hopcroftKarp_spec n n edges).2
      have hle := hmax.2 Mσ hMσ
      rw [hMσ_card, card_matchingOfMatchL] at hle
      have hle_univ := Finset.card_filter_le (Finset.univ : Finset (Fin n))
        fun u ↦ (hopcroftKarp n n edges).1[u.1].isSome
      rw [Finset.card_fin] at hle_univ
      have heq_filter :
          (Finset.univ : Finset (Fin n)).filter
            (fun u ↦ (hopcroftKarp n n edges).1[u.1].isSome) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [Finset.card_fin]; omega)
      intro u
      have hu : u ∈ (Finset.univ : Finset (Fin n)).filter
          (fun u ↦ (hopcroftKarp n n edges).1[u.1].isSome) := by
        rw [heq_filter]; exact Finset.mem_univ u
      exact (Finset.mem_filter.mp hu).2

/-- Explicit `O((edges.length + 1) * (√n + 1))` operation bound for `SimpleGraph.checkPerm`. -/
theorem checkPerm_ops_le (n : ℕ) (edges : List (Fin n × Fin n)) :
    (checkPerm n edges).2.2 ≤ 48 * (edges.length + 1) * (Nat.sqrt n + 1) := by
  by_cases hlen : edges.length < n
  · have hcp : checkPerm n edges = (false, none, 1) := by
      dsimp only [checkPerm]
      split_ifs
      rfl
    rw [hcp]
    have h1 : 1 ≤ edges.length + 1 := Nat.succ_pos _
    have h2 : 1 ≤ Nat.sqrt n + 1 := Nat.succ_pos _
    nlinarith
  · have hn_le : n ≤ edges.length := Nat.le_of_not_lt hlen
    have hex := hopcroftKarp_ops_exact_le n n edges
    have hbound : (hopcroftKarp n n edges).2.2 + n ≤
        48 * (edges.length + 1) * (Nat.sqrt n + 1) := by
      let s := Nat.sqrt n
      have h1 : (hopcroftKarp n n edges).2.2 + n ≤
          (2 * n + n + edges.length + (2 * s + 3) * (7 * n + 2 * edges.length)) + n := by
        dsimp only [s]; omega
      calc (hopcroftKarp n n edges).2.2 + n
          ≤ (2 * n + n + edges.length + (2 * s + 3) * (7 * n + 2 * edges.length)) + n := h1
        _ = (14 * s + 25) * n + (4 * s + 7) * edges.length := by ring
        _ ≤ (14 * s + 25) * edges.length + (4 * s + 7) * edges.length := by gcongr
        _ = (18 * s + 32) * edges.length := by ring
        _ ≤ 48 * (edges.length + 1) * (s + 1) := by nlinarith
    dsimp only [checkPerm]
    split_ifs <;> exact hbound

/-- **Matrix permanent positivity bridge.** Over any linearly ordered commutative semiring `K`
with strict order-compatibility, a matrix `P` with nonnegative entries has strictly positive
permanent if and only if `SimpleGraph.checkPerm` detects a permutation on `{ (i, j) | 0 < P i j }`.
-/
theorem permanent_pos_iff_checkPerm {K : Type*} [CommSemiring K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (edges : List (Fin n × Fin n))
    (P : Matrix (Fin n) (Fin n) K) (hnonneg : ∀ i j, 0 ≤ P i j)
    (hsupp : ∀ i j, (i, j) ∈ edges ↔ 0 < P i j) :
    0 < P.permanent ↔ (checkPerm n edges).1 = true := by
  rw [(checkPerm_spec n edges).1]
  have hperm_row : P.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, P i (σ i) := by
    rw [Matrix.permanent]
    refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun σ ↦ ∏ i : Fin n, P (σ i) i)).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    refine Fintype.prod_equiv σ.symm (fun j ↦ P (σ⁻¹ j) j) (fun i ↦ P i (σ i)) fun j ↦ ?_
    simp
  rw [hperm_row]
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero_term : ∀ σ : Equiv.Perm (Fin n), ∏ i : Fin n, P i (σ i) = 0 := fun σ ↦ by
      obtain ⟨i, hi⟩ := hno σ
      rw [hsupp] at hi
      have hpi0 : P i (σ i) = 0 := le_antisymm (not_lt.mp hi) (hnonneg i (σ i))
      exact Finset.prod_eq_zero (Finset.mem_univ i) hpi0
    have hsum0 : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, P i (σ i)) = 0 :=
      Finset.sum_eq_zero fun σ _ ↦ hzero_term σ
    rw [hsum0] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨σ, hσ⟩
    have hterm_pos : 0 < ∏ i : Fin n, P i (σ i) :=
      Finset.prod_pos fun i _ ↦ (hsupp i (σ i)).mp (hσ i)
    have hterm_le : ∏ i : Fin n, P i (σ i) ≤
        ∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, P i (τ i) :=
      Finset.single_le_sum
        (fun τ _ ↦ Finset.prod_nonneg fun i _ ↦ hnonneg i (τ i)) (Finset.mem_univ σ)
    exact lt_of_lt_of_le hterm_pos hterm_le

end ConstructiveBipartiteHopcroftKarp

section Witnesses

/-- Path graph `P_4` on vertices `Fin 4` (`0 - 1 - 2 - 3`). -/
def p4Graph : SimpleGraph (Fin 4) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization for `SimpleGraph.p4Graph`. -/
@[simp] theorem p4Graph_adj (i j : Fin 4) :
    p4Graph.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

/-- Disjoint union `P_4 ⊔ P_2` on vertices `Fin 6` (`0 - 1 - 2 - 3` and `4 - 5`). -/
def p4DisjointP2Graph : SimpleGraph (Fin 6) where
  Adj i j :=
    (i.1 < 4 ∧ j.1 < 4 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)
  symm := ⟨fun {x y} h ↦ by
    rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h2, h1, Or.inr h3⟩
    · exact Or.inl ⟨h2, h1, Or.inl h3⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun {x} h ↦ by
    rcases h with ⟨_, _, h3 | h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2⟩

/-- Adjacency characterization for `SimpleGraph.p4DisjointP2Graph`. -/
@[simp] theorem p4DisjointP2Graph_adj (i j : Fin 6) :
    p4DisjointP2Graph.Adj i j ↔
      (i.1 < 4 ∧ j.1 < 4 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
        (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := Iff.rfl

private lemma adj_of_walk_length_eq_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (hq : q.length = 1) : G.Adj u v := by
  cases q with
  | nil => simp at hq
  | cons h q' =>
    cases q' with
    | nil => exact h
    | cons _ _ => simp at hq

/-- Concrete phase-progress witness on `P_4`: from `M₀ = {{1, 2}}`, `minAugPathLen = 3`, and one
augmentation yields the maximum matching `{{0, 1}, {2, 3}}` with `minAugPathLen = ⊤`. -/
theorem p4_phase_progress_witness :
    let M0 : Finset (Sym2 (Fin 4)) := {s(1, 2)}
    let M1 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
    p4Graph.IsMatchingFinset M0 ∧ p4Graph.minAugPathLen M0 = (3 : ℕ∞) ∧
      p4Graph.IsMaxCardMatching M1 ∧ p4Graph.minAugPathLen M1 = ⊤ := by
  let M0 : Finset (Sym2 (Fin 4)) := {s(1, 2)}
  let M1 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  have hM0 : p4Graph.IsMatchingFinset M0 := by simp [M0]
  have hM1 : p4Graph.IsMatchingFinset M1 := by
    rw [isMatchingFinset_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [M1, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp
    · simp only [M1, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact (hne rfl).elim
      · decide
      · decide
      · exact (hne rfl).elim
  have hfree0 : ∀ v : Fin 4, v ∈ edgeMatchingVerts M0 ↔ v = 1 ∨ v = 2 := fun v ↦ by
    simp only [M0, mem_edgeMatchingVerts_iff, Finset.mem_singleton, exists_eq_left, Sym2.mem_iff]
  have hcov1 : ∀ v : Fin 4, v ∈ edgeMatchingVerts M1 := fun v ↦ by
    fin_cases v
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(0, 1), by simp [M1], Sym2.mem_mk_left 0 1⟩
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(0, 1), by simp [M1], Sym2.mem_mk_right 0 1⟩
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(2, 3), by simp [M1], Sym2.mem_mk_left 2 3⟩
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(2, 3), by simp [M1], Sym2.mem_mk_right 2 3⟩
  have hno1 : ¬ ∃ (u v : Fin 4) (p : p4Graph.Walk u v), p4Graph.IsAugmentingPath M1 p := by
    rintro ⟨u, _, _, hp⟩
    exact hp.2.2.1 (hcov1 u)
  have hmax1 : p4Graph.IsMaxCardMatching M1 :=
    (isMaxCardMatching_iff_not_exists_isAugmentingPath hM1).mpr hno1
  have hmin1 : p4Graph.minAugPathLen M1 = ⊤ := (minAugPathLen_eq_top_iff p4Graph M1).mpr hno1
  have h01 : p4Graph.Adj 0 1 := by simp
  have h12 : p4Graph.Adj 1 2 := by simp
  have h23 : p4Graph.Adj 2 3 := by simp
  let p : p4Graph.Walk 0 3 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p]
  have hp_aug : p4Graph.IsAugmentingPath M0 p := by
    refine ⟨hp_path, by simp [p], by simp [hfree0], by simp [hfree0], fun i hi ↦ ?_⟩
    have hi3 : i < 3 := by simpa [p] using hi
    interval_cases i <;> simp [p, M0]
  have hp_min : ∀ (u v : Fin 4) (q : p4Graph.Walk u v),
      p4Graph.IsAugmentingPath M0 q → 3 ≤ q.length := by
    intro u v q hq
    by_contra hlt
    obtain ⟨k, hk⟩ := hq.odd_length
    have hq1 : q.length = 1 := by have := hq.2.1; omega
    have hu : u = 0 ∨ u = 3 := by
      have hu' := hq.2.2.1; fin_cases u <;> simp_all
    have hv : v = 0 ∨ v = 3 := by
      have hv' := hq.2.2.2.1; fin_cases v <;> simp_all
    have hadj := adj_of_walk_length_eq_one q hq1
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at hadj
  have hmin0 : p4Graph.minAugPathLen M0 = (3 : ℕ∞) :=
    (minAugPathLen_eq_natCast_iff).mpr ⟨⟨0, 3, p, hp_aug, by simp [p]⟩, hp_min⟩
  exact ⟨hM0, hmin0, hmax1, hmin1⟩

/-- Concrete phase-progress witness on `P_4 ⊔ P_2`: length-`1` phase (`P_2`) raises
`minAugPathLen` from `1` to `3`, and the next phase reaches a maximum matching. -/
theorem p4DisjointP2_phase_progress_witness :
    let M0 : Finset (Sym2 (Fin 6)) := {s(1, 2)}
    let M1 : Finset (Sym2 (Fin 6)) := {s(1, 2), s(4, 5)}
    let M2 : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3), s(4, 5)}
    p4DisjointP2Graph.IsMatchingFinset M0 ∧ p4DisjointP2Graph.minAugPathLen M0 = (1 : ℕ∞) ∧
      p4DisjointP2Graph.IsMatchingFinset M1 ∧ p4DisjointP2Graph.minAugPathLen M1 = (3 : ℕ∞) ∧
      p4DisjointP2Graph.IsMaxCardMatching M2 ∧ p4DisjointP2Graph.minAugPathLen M2 = ⊤ := by
  let M0 : Finset (Sym2 (Fin 6)) := {s(1, 2)}
  let M1 : Finset (Sym2 (Fin 6)) := {s(1, 2), s(4, 5)}
  let M2 : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3), s(4, 5)}
  have hM0 : p4DisjointP2Graph.IsMatchingFinset M0 := by simp [M0]
  have hM1 : p4DisjointP2Graph.IsMatchingFinset M1 := by
    rw [isMatchingFinset_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [M1, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp
    · simp only [M1, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact (hne rfl).elim
      · decide
      · decide
      · exact (hne rfl).elim
  have hM2 : p4DisjointP2Graph.IsMatchingFinset M2 := by
    rw [isMatchingFinset_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [M2, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp
    · simp only [M2, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
  have hfree1 : ∀ v : Fin 6,
      v ∈ edgeMatchingVerts M1 ↔ v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5 := fun v ↦ by
    simp only [M1, mem_edgeMatchingVerts_iff, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, Sym2.mem_iff]
    tauto
  have hcov2 : ∀ v : Fin 6, v ∈ edgeMatchingVerts M2 := fun v ↦ by
    fin_cases v
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(0, 1), by simp [M2], Sym2.mem_mk_left 0 1⟩
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(0, 1), by simp [M2], Sym2.mem_mk_right 0 1⟩
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(2, 3), by simp [M2], Sym2.mem_mk_left 2 3⟩
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(2, 3), by simp [M2], Sym2.mem_mk_right 2 3⟩
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(4, 5), by simp [M2], Sym2.mem_mk_left 4 5⟩
    · exact mem_edgeMatchingVerts_iff.mpr ⟨s(4, 5), by simp [M2], Sym2.mem_mk_right 4 5⟩
  have hno2 : ¬ ∃ (u v : Fin 6) (p : p4DisjointP2Graph.Walk u v),
      p4DisjointP2Graph.IsAugmentingPath M2 p := by
    rintro ⟨u, _, _, hp⟩
    exact hp.2.2.1 (hcov2 u)
  have h45 : p4DisjointP2Graph.Adj 4 5 := by simp
  let p45 : p4DisjointP2Graph.Walk 4 5 := Walk.cons h45 Walk.nil
  have hp45_aug : p4DisjointP2Graph.IsAugmentingPath M0 p45 := by
    refine ⟨by rw [Walk.isPath_def]; simp [p45], by simp [p45], ?_, ?_, fun i hi ↦ ?_⟩
    · simp [M0, mem_edgeMatchingVerts_iff, Sym2.mem_iff]
    · simp [M0, mem_edgeMatchingVerts_iff, Sym2.mem_iff]
    · have hi1 : i < 1 := by simpa [p45] using hi
      interval_cases i; simp [p45, M0]
  have hmin0 : p4DisjointP2Graph.minAugPathLen M0 = (1 : ℕ∞) :=
    (minAugPathLen_eq_natCast_iff).mpr
      ⟨⟨4, 5, p45, hp45_aug, by simp [p45]⟩, fun _ _ _ hq ↦ hq.2.1⟩
  have h01 : p4DisjointP2Graph.Adj 0 1 := by simp
  have h12 : p4DisjointP2Graph.Adj 1 2 := by simp
  have h23 : p4DisjointP2Graph.Adj 2 3 := by simp
  let p03 : p4DisjointP2Graph.Walk 0 3 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
  have hp03_aug : p4DisjointP2Graph.IsAugmentingPath M1 p03 := by
    refine ⟨by rw [Walk.isPath_def]; simp [p03], by simp [p03], ?_, ?_, fun i hi ↦ ?_⟩
    · simp [hfree1]
    · simp [hfree1]
    · have hi3 : i < 3 := by simpa [p03] using hi
      interval_cases i <;> simp [p03, M1]
  have hp03_min : ∀ (u v : Fin 6) (q : p4DisjointP2Graph.Walk u v),
      p4DisjointP2Graph.IsAugmentingPath M1 q → 3 ≤ q.length := by
    intro u v q hq
    by_contra hlt
    obtain ⟨k, hk⟩ := hq.odd_length
    have hq1 : q.length = 1 := by have := hq.2.1; omega
    have hu : u = 0 ∨ u = 3 := by have hu' := hq.2.2.1; fin_cases u <;> simp_all
    have hv : v = 0 ∨ v = 3 := by have hv' := hq.2.2.2.1; fin_cases v <;> simp_all
    have hadj := adj_of_walk_length_eq_one q hq1
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at hadj
  have hmin1 : p4DisjointP2Graph.minAugPathLen M1 = (3 : ℕ∞) :=
    (minAugPathLen_eq_natCast_iff).mpr ⟨⟨0, 3, p03, hp03_aug, by simp [p03]⟩, hp03_min⟩
  exact ⟨hM0, hmin0, hM1, hmin1, (isMaxCardMatching_iff_not_exists_isAugmentingPath hM2).mpr hno2,
    (minAugPathLen_eq_top_iff p4DisjointP2Graph M2).mpr hno2⟩

/-- Concrete execution witness of `SimpleGraph.hopcroftKarp` on bipartite `P_4`: finds a maximum
matching of cardinality `2`. -/
theorem hopcroftKarp_p4_witness :
    let edges : List (Fin 2 × Fin 2) := [(0, 0), (1, 0), (1, 1)]
    let res := hopcroftKarp 2 2 edges
    IsBipartiteMatchVec edges res.1 res.2.1 ∧
      (bipartiteEdgeListGraph 2 2 edges).IsMaxCardMatching (matchingOfMatchL res.1) ∧
      (matchingOfMatchL res.1).card = 2 := by
  let edges : List (Fin 2 × Fin 2) := [(0, 0), (1, 0), (1, 1)]
  obtain ⟨hv, hmax⟩ := hopcroftKarp_spec 2 2 edges
  let M2 : Finset (Sym2 (Fin 2 ⊕ Fin 2)) :=
    {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 1, Sum.inr 1)}
  have hM2 : (bipartiteEdgeListGraph 2 2 edges).IsMatchingFinset M2 := by
    rw [isMatchingFinset_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [M2, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [edges]
    · simp only [M2, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact (hne rfl).elim
      · decide
      · decide
      · exact (hne rfl).elim
  have hcard2 : M2.card = 2 := by decide
  have hge := hmax.2 M2 hM2
  have hle := matchingOfMatchL_card_le_left (hopcroftKarp 2 2 edges).1
  exact ⟨hv, hmax, le_antisymm hle (hcard2.symm.le.trans hge)⟩

/-- Concrete positive permutation & permanent witness on `K_{2, 2} ≅ C_4`. -/
theorem checkPerm_k22_witness :
    let edges : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]
    let P : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun _ _ ↦ 1
    (checkPerm 2 edges).1 = true ∧ P.permanent = 2 ∧ 0 < P.permanent := by
  let edges : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]
  let P : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun _ _ ↦ 1
  have hperm : P.permanent = 2 := by
    simp [P, Matrix.permanent, Fintype.card_perm]
  have hchk : (checkPerm 2 edges).1 = true :=
    (checkPerm_spec 2 edges).1.mpr
      ⟨Equiv.refl (Fin 2), fun i ↦ by fin_cases i <;> simp [edges]⟩
  have hpos : 0 < P.permanent := by omega
  exact ⟨hchk, hperm, hpos⟩

/-- Concrete `3 × 3` Hall-obstruction negative witness: `{0, 1}` only connect to `0`, so
`checkPerm` returns `false` and the adjacency matrix permanent is `0`. -/
theorem checkPerm_hallObstruction_witness :
    let edges : List (Fin 3 × Fin 3) := [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)]
    let P : Matrix (Fin 3) (Fin 3) ℕ :=
      Matrix.of fun i j ↦ if i = 2 ∨ j = 0 then 1 else 0
    (checkPerm 3 edges).1 = false ∧ P.permanent = 0 := by
  let edges : List (Fin 3 × Fin 3) := [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)]
  let P : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j ↦ if i = 2 ∨ j = 0 then 1 else 0
  have hno : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, (i, σ i) ∈ edges := by
    rintro ⟨σ, hσ⟩
    have hm0 : (0, σ 0) ∈ edges := hσ 0
    have hm1 : (1, σ 1) ∈ edges := hσ 1
    dsimp only [edges] at hm0 hm1
    have h0 : σ 0 = 0 :=
      (by decide : ∀ y : Fin 3, (0, y) ∈
          ([(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)] : List (Fin 3 × Fin 3)) → y = 0)
        (σ 0) hm0
    have h1 : σ 1 = 0 :=
      (by decide : ∀ y : Fin 3, (1, y) ∈
          ([(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)] : List (Fin 3 × Fin 3)) → y = 0)
        (σ 1) hm1
    have hinj := σ.injective (h0.trans h1.symm)
    cases hinj
  have hchk : (checkPerm 3 edges).1 = false := by
    rw [Bool.eq_false_iff, ne_eq, (checkPerm_spec 3 edges).1]
    exact hno
  have hperm : P.permanent = 0 := by
    by_contra hne
    have hpos : 0 < P.permanent := Nat.pos_of_ne_zero hne
    have hchk' := (permanent_pos_iff_checkPerm edges P (fun _ _ ↦ Nat.zero_le _) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [P, edges]).mp hpos
    rw [hchk] at hchk'
    cases hchk'
  exact ⟨hchk, hperm⟩

end Witnesses

end SimpleGraph
