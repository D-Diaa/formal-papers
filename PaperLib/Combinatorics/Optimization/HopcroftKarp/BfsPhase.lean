/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Optimization.HopcroftKarp.PhaseTheory

import Mathlib.Tactic.FinCases

/-!
# Bipartite Edge-List Graph Representation and Constructive BFS Layering

Provides the constructive bipartite edge-list graph `bipartiteEdgeListGraph`, adjacency-list
builder `buildBipartiteAdj`, option-vector matching representation `matchingOfMatchL` /
`IsBipartiteMatchVec`, alternating-walk builder `buildAltWalk`, and the breadth-first search
layering phase `bfsPhase` together with its operation bound `bfsPhase_ops_le` and exact
shortest-augmenting-path specification `bfsPhase_spec` under standard Lean axioms.

## Main declarations

- `SimpleGraph.bipartiteEdgeListGraph`, `SimpleGraph.buildBipartiteAdj`,
  `SimpleGraph.matchingOfMatchL`, `SimpleGraph.IsBipartiteMatchVec`, `SimpleGraph.buildAltWalk`.
- `SimpleGraph.bfsInitAux`, `SimpleGraph.bfsScanAdj`, `SimpleGraph.bfsStep`,
  `SimpleGraph.bfsLoop`, `SimpleGraph.bfsPhase`, `SimpleGraph.bfsPhase_ops_le`,
  `SimpleGraph.bfsPhase_spec`.
-/

@[expose] public section

namespace SimpleGraph

open Finset

section ConstructiveBipartiteHopcroftKarp

private lemma vector_getElem_set_fin {α : Type*} {n : ℕ} (v : Vector α n) (i j : Fin n) (x : α) :
    (v.set i.1 x)[j.1] = if i = j then x else v[j.1] := by
  rw [Vector.getElem_set]; by_cases h : i = j
  · subst h; simp
  · have hne : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq)
    simp [h, hne]

/-- Simple bipartite graph on `Fin n ⊕ Fin m` induced by a finite edge list. -/
def bipartiteEdgeListGraph (n m : ℕ) (edges : List (Fin n × Fin m)) :
    SimpleGraph (Fin n ⊕ Fin m) where
  Adj x y := match x, y with
    | .inl u, .inr v => (u, v) ∈ edges | .inr v, .inl u => (u, v) ∈ edges | _, _ => False
  symm := ⟨by intro x y h; rcases x with u | v <;> rcases y with u' | v' <;> exact h⟩
  loopless := ⟨by intro x h; rcases x with u | v <;> exact h⟩

theorem bipartiteEdgeListGraph_def (n m : ℕ) (edges : List (Fin n × Fin m)) (x y : Fin n ⊕ Fin m) :
    (bipartiteEdgeListGraph n m edges).Adj x y ↔ match x, y with
      | .inl u, .inr v => (u, v) ∈ edges | .inr v, .inl u => (u, v) ∈ edges | _, _ => False :=
  Iff.rfl

@[simp, grind =] theorem bipartiteEdgeListGraph_adj_inl_inr (n m : ℕ)
    (edges : List (Fin n × Fin m)) (u : Fin n) (v : Fin m) :
    (bipartiteEdgeListGraph n m edges).Adj (Sum.inl u) (Sum.inr v) ↔ (u, v) ∈ edges := Iff.rfl

@[simp, grind =] theorem bipartiteEdgeListGraph_adj_inr_inl (n m : ℕ)
    (edges : List (Fin n × Fin m)) (v : Fin m) (u : Fin n) :
    (bipartiteEdgeListGraph n m edges).Adj (Sum.inr v) (Sum.inl u) ↔ (u, v) ∈ edges := Iff.rfl

/-- `bipartiteEdgeListGraph n m edges` is bipartite between `Sum.inl '' univ` and
`Sum.inr '' univ`. -/
theorem isBipartiteWith_bipartiteEdgeListGraph (n m : ℕ) (edges : List (Fin n × Fin m)) :
    (bipartiteEdgeListGraph n m edges).IsBipartiteWith
      ((Finset.univ.image Sum.inl : Finset (Fin n ⊕ Fin m)) : Set (Fin n ⊕ Fin m))
      ((Finset.univ.image Sum.inr : Finset (Fin n ⊕ Fin m)) : Set (Fin n ⊕ Fin m)) := by
  refine ⟨Set.disjoint_left.mpr fun x h1 h2 ↦ ?_, fun v w h ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, h'⟩ := h2; cases h'
  · rcases v with u | v <;> rcases w with u' | v'
    · exact False.elim h
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩
    · exact False.elim h

/-- Adjacency-list builder loop with explicit operation counter. -/
def buildBipartiteAdjLoop {n m : ℕ} :
    List (Fin n × Fin m) → Vector (List (Fin m)) n → ℕ → Vector (List (Fin m)) n × ℕ
  | [], adj, ops => (adj, ops)
  | (u, v) :: rest, adj, ops =>
      buildBipartiteAdjLoop rest (adj.set u.1 (v :: adj[u.1])) (ops + 1)

/-- Construct left-adjacency lists from `edges` in `n + edges.length` operations. -/
def buildBipartiteAdj (n m : ℕ) (edges : List (Fin n × Fin m)) : Vector (List (Fin m)) n × ℕ :=
  buildBipartiteAdjLoop edges (Vector.replicate n []) n

private lemma buildBipartiteAdjLoop_spec {n m : ℕ} :
    ∀ (rest : List (Fin n × Fin m)) (adj : Vector (List (Fin m)) n) (ops : ℕ),
      (∀ (u : Fin n) (v : Fin m),
        v ∈ (buildBipartiteAdjLoop rest adj ops).1[u.1] ↔ v ∈ adj[u.1] ∨ (u, v) ∈ rest) ∧
      (∑ u : Fin n, (buildBipartiteAdjLoop rest adj ops).1[u.1].length) =
        (∑ u : Fin n, adj[u.1].length) + rest.length ∧
      (buildBipartiteAdjLoop rest adj ops).2 = ops + rest.length
  | [], adj, ops => by simp [buildBipartiteAdjLoop]
  | (u₀, v₀) :: rest, adj, ops => by
    obtain ⟨hm, hs, ho⟩ :=
      buildBipartiteAdjLoop_spec rest (adj.set u₀.1 (v₀ :: adj[u₀.1])) (ops + 1)
    dsimp only [buildBipartiteAdjLoop]
    refine ⟨fun u v ↦ ?_, ?_, by rw [ho, List.length_cons]; omega⟩
    · rw [hm u v, vector_getElem_set_fin]; by_cases hu : u₀ = u
      · subst hu; simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and]; tauto
      · simp only [hu, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
        exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ Or.inr (Or.inr h')),
          fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (fun ⟨heq, _⟩ ↦ (hu heq.symm).elim) Or.inr⟩
    · have hsum_e : ∑ u ∈ Finset.univ.erase u₀,
          (adj.set u₀.1 (v₀ :: adj[u₀.1]))[u.1].length =
          ∑ u ∈ Finset.univ.erase u₀, adj[u.1].length :=
        Finset.sum_congr rfl fun u hu ↦ by
          rw [vector_getElem_set_fin]
          simp [show u₀ ≠ u from fun h ↦ (Finset.mem_erase.mp hu).1 h.symm]
      have h0 : (∑ u : Fin n, (adj.set u₀.1 (v₀ :: adj[u₀.1]))[u.1].length) =
          (∑ u : Fin n, adj[u.1].length) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
          ← Finset.add_sum_erase _ (fun u : Fin n ↦ adj[u.1].length) (Finset.mem_univ u₀),
          hsum_e, vector_getElem_set_fin]; simp; omega
      rw [hs, h0, List.length_cons]; omega

/-- Correctness, total list-length sum, and `n + edges.length` operation count of
`SimpleGraph.buildBipartiteAdj`. -/
theorem buildBipartiteAdj_spec (n m : ℕ) (edges : List (Fin n × Fin m)) :
    (∀ (u : Fin n) (v : Fin m), v ∈ (buildBipartiteAdj n m edges).1[u.1] ↔ (u, v) ∈ edges) ∧
      (∑ u : Fin n, (buildBipartiteAdj n m edges).1[u.1].length) = edges.length ∧
      (buildBipartiteAdj n m edges).2 = n + edges.length := by
  obtain ⟨hm, hs, ho⟩ := buildBipartiteAdjLoop_spec edges (Vector.replicate n []) n
  dsimp only [buildBipartiteAdj]; exact ⟨fun u v ↦ by simpa using hm u v, by simpa using hs, ho⟩

/-- Invariant tying left and right matching vectors to edges of `edges`. -/
def IsBipartiteMatchVec {n m : ℕ} (edges : List (Fin n × Fin m))
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) : Prop :=
  (∀ (u : Fin n) (v : Fin m), mL[u.1] = some v → (u, v) ∈ edges ∧ mR[v.1] = some u) ∧
    (∀ (v : Fin m) (u : Fin n), mR[v.1] = some u → mL[u.1] = some v)

theorem isBipartiteMatchVec_def {n m : ℕ} (edges : List (Fin n × Fin m))
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) :
    IsBipartiteMatchVec edges mL mR ↔
      (∀ (u : Fin n) (v : Fin m), mL[u.1] = some v → (u, v) ∈ edges ∧ mR[v.1] = some u) ∧
        (∀ (v : Fin m) (u : Fin n), mR[v.1] = some u → mL[u.1] = some v) := Iff.rfl

/-- All-`none` option vectors satisfy `SimpleGraph.IsBipartiteMatchVec`. -/
theorem isBipartiteMatchVec_empty (n m : ℕ) (edges : List (Fin n × Fin m)) :
    IsBipartiteMatchVec edges (Vector.replicate n none) (Vector.replicate m none) := by
  simp [IsBipartiteMatchVec]

/-- Edge finset on `Fin n ⊕ Fin m` corresponding to a left-matching vector `mL`. -/
def matchingOfMatchL {n m : ℕ} (mL : Vector (Option (Fin m)) n) : Finset (Sym2 (Fin n ⊕ Fin m)) :=
  (Finset.univ : Finset (Fin n)).biUnion fun u ↦
    match mL[u.1] with | none => ∅ | some v => {s(Sum.inl u, Sum.inr v)}

@[simp] theorem mem_matchingOfMatchL_iff {n m : ℕ} {mL : Vector (Option (Fin m)) n}
    {e : Sym2 (Fin n ⊕ Fin m)} :
    e ∈ matchingOfMatchL mL ↔ ∃ (u : Fin n) (v : Fin m), mL[u.1] = some v ∧
      e = s(Sum.inl u, Sum.inr v) := by
  simp only [matchingOfMatchL, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, v, h, he⟩ ↦ ⟨u, by simp [h, he]⟩⟩
  cases h : mL[u.1] with
  | none => rw [h] at hu; simp at hu
  | some v => rw [h] at hu; simp only [Finset.mem_singleton] at hu; exact ⟨u, v, h, hu⟩

/-- Any valid bipartite matching vector pair `(mL, mR)` induces a finite edge matching
`matchingOfMatchL mL` in `bipartiteEdgeListGraph n m edges`. -/
theorem isMatchingFinset_matchingOfMatchL {n m : ℕ} {edges : List (Fin n × Fin m)}
    {mL : Vector (Option (Fin m)) n} {mR : Vector (Option (Fin n)) m}
    (hv : IsBipartiteMatchVec edges mL mR) :
    (bipartiteEdgeListGraph n m edges).IsMatchingFinset (matchingOfMatchL mL) := by
  rw [isMatchingFinset_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_⟩
  · obtain ⟨u, v, h, rfl⟩ := mem_matchingOfMatchL_iff.mp he; exact (hv.1 u v h).1
  · obtain ⟨u₁, v₁, h₁, rfl⟩ := mem_matchingOfMatchL_iff.mp he₁
    obtain ⟨u₂, v₂, h₂, rfl⟩ := mem_matchingOfMatchL_iff.mp he₂
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx₁) with rfl | rfl <;>
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx₂) with hx | hx
    · have := Sum.inl.inj hx; subst this; rw [h₁] at h₂; cases h₂; rfl
    · cases hx
    · cases hx
    · have := Sum.inr.inj hx; subst this
      have h1' := (hv.1 u₁ v₁ h₁).2; rw [(hv.1 u₂ v₁ h₂).2] at h1'; cases h1'; rfl

theorem inl_mem_edgeMatchingVerts_matchingOfMatchL_iff {n m : ℕ}
    (mL : Vector (Option (Fin m)) n) (u : Fin n) :
    Sum.inl u ∈ edgeMatchingVerts (matchingOfMatchL mL) ↔ mL[u.1].isSome := by
  simp only [mem_edgeMatchingVerts_iff, mem_matchingOfMatchL_iff]
  refine ⟨fun ⟨_, ⟨u', v, h, rfl⟩, hm⟩ ↦ ?_, fun hs ↦ ?_⟩
  · rcases Sym2.mem_iff.mp hm with h' | h'
    · cases Sum.inl.inj h'; simp [h]
    · cases h'
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨_, ⟨u, v, hv, rfl⟩, Sym2.mem_mk_left _ _⟩

theorem inr_mem_edgeMatchingVerts_matchingOfMatchL_iff {n m : ℕ}
    {edges : List (Fin n × Fin m)} {mL : Vector (Option (Fin m)) n}
    {mR : Vector (Option (Fin n)) m} (hv : IsBipartiteMatchVec edges mL mR) (v : Fin m) :
    Sum.inr v ∈ edgeMatchingVerts (matchingOfMatchL mL) ↔ mR[v.1].isSome := by
  simp only [mem_edgeMatchingVerts_iff, mem_matchingOfMatchL_iff]
  refine ⟨fun ⟨_, ⟨u, v', h, rfl⟩, hm⟩ ↦ ?_, fun hs ↦ ?_⟩
  · rcases Sym2.mem_iff.mp hm with h' | h'
    · cases h'
    · cases Sum.inr.inj h'; rw [(hv.1 u v h).2]; simp
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨_, ⟨u, v, hv.2 v u hu, rfl⟩, Sym2.mem_mk_right _ _⟩

/-- Cardinality of `matchingOfMatchL mL` equals the number of matched left vertices. -/
theorem card_matchingOfMatchL {n m : ℕ} (mL : Vector (Option (Fin m)) n) :
    (matchingOfMatchL mL).card =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦ mL[u.1].isSome).card := by
  let f : Fin n → Finset (Sym2 (Fin n ⊕ Fin m)) :=
    fun u ↦ match mL[u.1] with | none => ∅ | some v => {s(Sum.inl u, Sum.inr v)}
  have him : matchingOfMatchL mL =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦ mL[u.1].isSome).biUnion f := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_matchingOfMatchL_iff, f]
    refine ⟨fun ⟨u, v, h, he⟩ ↦ ⟨u, by simp [h], by simp [h, he]⟩, fun ⟨u, _, he⟩ ↦ ?_⟩
    cases h : mL[u.1] with
    | none => rw [h] at he; simp at he
    | some v => rw [h] at he; simp only [Finset.mem_singleton] at he; exact ⟨u, v, h, he⟩
  rw [him, Finset.card_biUnion]
  · calc ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ mL[u.1].isSome), (f u).card
        = ∑ _u ∈ Finset.univ.filter (fun u : Fin n ↦ mL[u.1].isSome), 1 :=
          Finset.sum_congr rfl fun u hu ↦ by
            cases h : mL[u.1] with | none => simp [h] at hu | some v => simp [f, h]
      _ = (Finset.univ.filter fun u : Fin n ↦ mL[u.1].isSome).card := by simp
  · intro u₁ hu₁ u₂ hu₂ hne
    cases h₁ : mL[u₁.1] with | none => simp [h₁] at hu₁ | some v₁ =>
    cases h₂ : mL[u₂.1] with | none => simp [h₂] at hu₂ | some v₂ =>
    dsimp only [Function.onFun, f]; rw [h₁, h₂]
    simp only [Finset.disjoint_singleton_left, Finset.mem_singleton, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hne (Sum.inl.inj h)
    · cases h

/-- BFS queue initialization over free left vertices. -/
def bfsInitAux {n m : ℕ} (mL : Vector (Option (Fin m)) n) :
    List (Fin n) → Vector (Option ℕ) n → List (Fin n) → ℕ →
      Vector (Option ℕ) n × List (Fin n) × ℕ
  | [], distL, front, ops => (distL, front, ops)
  | u :: us, distL, front, ops =>
      if mL[u.1].isNone then bfsInitAux mL us (distL.set u.1 (some 0)) (u :: front) (ops + 1)
      else bfsInitAux mL us distL front (ops + 1)

/-- BFS adjacency scan for one left vertex at distance `d`. -/
def bfsScanAdj {n m : ℕ} (mR : Vector (Option (Fin n)) m) (d : ℕ) :
    List (Fin m) → Vector (Option ℕ) n → List (Fin n) → Bool → ℕ →
      Vector (Option ℕ) n × List (Fin n) × Bool × ℕ
  | [], distL, nq, hit, ops => (distL, nq, hit, ops)
  | v :: vs, distL, nq, hit, ops =>
      match mR[v.1] with
      | none => bfsScanAdj mR d vs distL nq true (ops + 1)
      | some u' =>
          if distL[u'.1].isNone then
            bfsScanAdj mR d vs (distL.set u'.1 (some (d + 1))) (u' :: nq) hit (ops + 1)
          else bfsScanAdj mR d vs distL nq hit (ops + 1)

/-- BFS layer expansion over current frontier `front`. -/
def bfsStep {n m : ℕ} (adj : Vector (List (Fin m)) n) (mR : Vector (Option (Fin n)) m) (d : ℕ) :
    List (Fin n) → Vector (Option ℕ) n → List (Fin n) → Bool → ℕ →
      Vector (Option ℕ) n × List (Fin n) × Bool × ℕ
  | [], distL, nq, hit, ops => (distL, nq, hit, ops)
  | u :: us, distL, nq, hit, ops =>
      let (distL', nq', hit', ops') := bfsScanAdj mR d adj[u.1] distL nq hit (ops + 1)
      bfsStep adj mR d us distL' nq' hit' ops'

/-- Multi-layer BFS loop bounded by fuel `n + 1`. -/
def bfsLoop {n m : ℕ} (adj : Vector (List (Fin m)) n) (mR : Vector (Option (Fin n)) m) :
    ℕ → ℕ → List (Fin n) → Vector (Option ℕ) n → ℕ → Option (ℕ × Vector (Option ℕ) n) × ℕ
  | 0, _, _, _, ops => (none, ops)
  | fuel + 1, d, front, distL, ops =>
      if front.isEmpty then (none, ops)
      else
        let (distL', nq, hit, ops') := bfsStep adj mR d front distL [] false ops
        if hit then (some (d, distL'), ops') else bfsLoop adj mR fuel (d + 1) nq distL' ops'

/-- Run BFS from all `mL`-free left vertices to find minimum alternating distance `t`. -/
def bfsPhase {n m : ℕ} (adj : Vector (List (Fin m)) n) (mL : Vector (Option (Fin m)) n)
    (mR : Vector (Option (Fin n)) m) : Option (ℕ × Vector (Option ℕ) n) × ℕ :=
  let (dist0, front0, ops0) := bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0
  bfsLoop adj mR (n + 1) 0 front0 dist0 ops0

private def bfsPot {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (distL : Vector (Option ℕ) n) (q : List (Fin n)) : ℕ :=
  (∑ u ∈ q.toFinset, (adj[u.1].length + 1)) +
    ∑ u : Fin n, if distL[u.1].isNone then adj[u.1].length + 1 else 0

private lemma sum_if_set_none {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (distL : Vector (Option ℕ) n) (u : Fin n) (k : ℕ) (h : distL[u.1].isNone) :
    (∑ x : Fin n, if (distL.set u.1 (some k))[x.1].isNone then adj[x.1].length + 1 else 0) +
      (adj[u.1].length + 1) =
      ∑ x : Fin n, if distL[x.1].isNone then adj[x.1].length + 1 else 0 := by
  have hcongr : ∑ x ∈ Finset.univ.erase u,
      (if (distL.set u.1 (some k))[x.1].isNone then adj[x.1].length + 1 else 0) =
      ∑ x ∈ Finset.univ.erase u, (if distL[x.1].isNone then adj[x.1].length + 1 else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [vector_getElem_set_fin]; simp [show u ≠ x from fun h ↦ (Finset.mem_erase.mp hx).1 h.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ (fun x : Fin n ↦ if distL[x.1].isNone then adj[x.1].length + 1 else 0)
      (Finset.mem_univ u), hcongr, vector_getElem_set_fin]; simp [h]; omega

private lemma bfsInitAux_spec {n m : ℕ} (mL : Vector (Option (Fin m)) n) :
    ∀ (us : List (Fin n)) (distL : Vector (Option ℕ) n) (front : List (Fin n)) (ops : ℕ),
      us.Nodup → (∀ u ∈ us, distL[u.1] = none ∧ u ∉ front) →
      (∀ u ∈ front, distL[u.1] = some 0) → front.Nodup →
      (∀ (u : Fin n), distL[u.1].isSome → distL[u.1] = some 0 ∧ u ∈ front) →
      (bfsInitAux mL us distL front ops).2.2 = ops + us.length ∧
        (bfsInitAux mL us distL front ops).2.1.Nodup ∧
        (∀ (u : Fin n), u ∈ (bfsInitAux mL us distL front ops).2.1 ↔
          (u ∈ front ∨ (u ∈ us ∧ mL[u.1] = none))) ∧
        (∀ (u : Fin n), (bfsInitAux mL us distL front ops).1[u.1] = some 0 ↔
          (u ∈ front ∨ (u ∈ us ∧ mL[u.1] = none))) ∧
        (∀ (u : Fin n) (k : ℕ), (bfsInitAux mL us distL front ops).1[u.1] = some k → k = 0)
  | [], distL, front, ops, _, _, hfd, hfn, hsome => by
    dsimp only [bfsInitAux]; rw [List.length_nil, Nat.add_zero]
    refine ⟨rfl, hfn, fun u ↦ by simp, fun u ↦ ⟨fun h ↦ Or.inl (hsome u (by rw [h]; rfl)).2,
      fun hu ↦ hu.elim (hfd u) fun ⟨hu, _⟩ ↦ by simp at hu⟩,
      fun u k h ↦ by have h0 := (hsome u (by rw [h]; rfl)).1; rw [h0] at h; cases h; rfl⟩
  | u :: us, distL, front, ops, hnod, hun, hfd, hfn, hsome => by
    obtain ⟨huns, husn⟩ := List.nodup_cons.mp hnod
    have hu0 := hun u List.mem_cons_self
    dsimp only [bfsInitAux]; split_ifs with hnone
    · have hmL : mL[u.1] = none := Option.isNone_iff_eq_none.mp hnone
      have ih := bfsInitAux_spec mL us (distL.set u.1 (some 0)) (u :: front) (ops + 1) husn
        (fun x hx ↦ ⟨by rw [vector_getElem_set_fin]; simp [show u ≠ x from fun h ↦ huns (h ▸ hx),
          (hun x (List.mem_cons_of_mem _ hx)).1],
          fun hxf ↦ (List.mem_cons.mp hxf).elim (fun h ↦ huns (h ▸ hx))
            (hun x (List.mem_cons_of_mem _ hx)).2⟩)
        (fun x hx ↦ by
          rw [vector_getElem_set_fin]; rcases List.mem_cons.mp hx with rfl | hxf
          · simp
          · by_cases hux : u = x
            · subst hux; simp
            · simp [hux, hfd x hxf])
        (List.nodup_cons.mpr ⟨hu0.2, hfn⟩)
        (fun x hx ↦ by
          rw [vector_getElem_set_fin] at hx ⊢; by_cases hux : u = x
          · subst hux; simp
          · simp only [hux, ↓reduceIte] at hx ⊢
            exact ⟨(hsome x hx).1, List.mem_cons_of_mem _ (hsome x hx).2⟩)
      refine ⟨by rw [ih.1]; simp only [List.length_cons]; omega, ih.2.1, fun x ↦ ?_, fun x ↦ ?_,
        ih.2.2.2.2⟩
      · rw [ih.2.2.1]; simp only [List.mem_cons]; by_cases hux : x = u <;> simp [hux, hmL]
      · rw [ih.2.2.2.1]; simp only [List.mem_cons]; by_cases hux : x = u <;> simp [hux, hmL]
    · have hmL : mL[u.1] ≠ none := fun h ↦ hnone (by simp [h])
      have ih := bfsInitAux_spec mL us distL front (ops + 1) husn
        (fun x hx ↦ hun x (List.mem_cons_of_mem _ hx)) hfd hfn hsome
      refine ⟨by rw [ih.1]; simp only [List.length_cons]; omega, ih.2.1, fun x ↦ ?_, fun x ↦ ?_,
        ih.2.2.2.2⟩
      · rw [ih.2.2.1]; simp only [List.mem_cons]; by_cases hux : x = u <;> simp [hux, hmL, hu0.2]
      · rw [ih.2.2.2.1]; simp only [List.mem_cons]; by_cases hux : x = u <;> simp [hux, hmL, hu0.2]

private def BfsLayerStep {n : ℕ} (d : ℕ) (distL distL' : Vector (Option ℕ) n)
    (nq nq' : List (Fin n)) : Prop :=
  (∀ x ∈ nq', distL'[x.1].isSome) ∧ nq'.Nodup ∧ (∀ x ∈ nq, x ∈ nq') ∧
    (∀ (x : Fin n), distL[x.1].isSome → distL'[x.1] = distL[x.1]) ∧
    (∀ (x : Fin n) (k : ℕ), distL'[x.1] = some k → distL[x.1] = some k ∨
      (distL[x.1] = none ∧ k = d + 1 ∧ x ∈ nq'))

private lemma bfsScanAdj_pot {n m : ℕ} (mR : Vector (Option (Fin n)) m)
    (adj : Vector (List (Fin m)) n) (d : ℕ) :
    ∀ (vs : List (Fin m)) (distL : Vector (Option ℕ) n) (nq : List (Fin n))
      (hit : Bool) (ops : ℕ),
      (∀ x ∈ nq, distL[x.1].isSome) → nq.Nodup →
      BfsLayerStep d distL (bfsScanAdj mR d vs distL nq hit ops).1 nq
        (bfsScanAdj mR d vs distL nq hit ops).2.1 ∧
        (bfsScanAdj mR d vs distL nq hit ops).2.2.2 +
          bfsPot adj (bfsScanAdj mR d vs distL nq hit ops).1
            (bfsScanAdj mR d vs distL nq hit ops).2.1 ≤ ops + vs.length + bfsPot adj distL nq
  | [], distL, nq, hit, ops, hnq, hnd => by
    dsimp only [bfsScanAdj, BfsLayerStep]; rw [List.length_nil, Nat.add_zero]
    exact ⟨⟨hnq, hnd, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ h ↦ Or.inl h⟩, le_rfl⟩
  | v :: vs, distL, nq, hit, ops, hnq, hnd => by
    simp only [List.length_cons]
    cases hm : mR[v.1] with
    | none =>
      dsimp only [bfsScanAdj]; rw [hm]; dsimp only
      obtain ⟨hstep, hpot⟩ := bfsScanAdj_pot mR adj d vs distL nq true (ops + 1) hnq hnd
      exact ⟨hstep, by omega⟩
    | some u' =>
      dsimp only [bfsScanAdj]; rw [hm]; dsimp only
      split_ifs with hnone
      · have hu'nq : u' ∉ nq := fun h ↦ by
          have h1 := hnq u' h; rw [Option.isNone_iff_eq_none.mp hnone] at h1; simp at h1
        obtain ⟨hstep, hpot⟩ := bfsScanAdj_pot mR adj d vs (distL.set u'.1 (some (d + 1)))
          (u' :: nq) hit (ops + 1)
          (fun x hx ↦ by
            rw [vector_getElem_set_fin]; rcases List.mem_cons.mp hx with rfl | hx'
            · simp
            · by_cases hux : u' = x
              · subst hux; simp
              · simp [hux, hnq x hx'])
          (List.nodup_cons.mpr ⟨hu'nq, hnd⟩)
        have hpot_eq : bfsPot adj (distL.set u'.1 (some (d + 1))) (u' :: nq) =
            bfsPot adj distL nq := by
          simp only [bfsPot, List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hu'nq)]
          have hs := sum_if_set_none adj distL u' (d + 1) hnone; omega
        refine ⟨⟨hstep.1, hstep.2.1, fun x hx ↦ hstep.2.2.1 x (List.mem_cons_of_mem _ hx),
          fun x hx ↦ ?_, fun x k hx ↦ ?_⟩, by rw [← hpot_eq]; omega⟩
        · have hne : u' ≠ x := fun h ↦ by
            subst h; rw [Option.isNone_iff_eq_none.mp hnone] at hx; simp at hx
          rw [hstep.2.2.2.1 x (by rw [vector_getElem_set_fin]; simp [hne, hx]),
            vector_getElem_set_fin]; simp [hne]
        · rcases hstep.2.2.2.2 x k hx with h' | ⟨hn, rfl, hxin⟩
          · rw [vector_getElem_set_fin] at h'; split_ifs at h' with heq
            · subst heq; cases h'; exact Or.inr ⟨Option.isNone_iff_eq_none.mp hnone, rfl,
                hstep.2.2.1 u' List.mem_cons_self⟩
            · exact Or.inl h'
          · rw [vector_getElem_set_fin] at hn; by_cases heq : u' = x
            · subst heq; simp at hn
            · simp only [heq, ↓reduceIte] at hn; exact Or.inr ⟨hn, rfl, hxin⟩
      · obtain ⟨hstep, hpot⟩ := bfsScanAdj_pot mR adj d vs distL nq hit (ops + 1) hnq hnd
        exact ⟨hstep, by omega⟩

private lemma bfsStep_pot {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (mR : Vector (Option (Fin n)) m) (d : ℕ) :
    ∀ (us : List (Fin n)) (distL : Vector (Option ℕ) n) (nq : List (Fin n))
      (hit : Bool) (ops : ℕ),
      us.Nodup → (∀ x ∈ nq, distL[x.1].isSome) → nq.Nodup →
      BfsLayerStep d distL (bfsStep adj mR d us distL nq hit ops).1 nq
        (bfsStep adj mR d us distL nq hit ops).2.1 ∧
        (bfsStep adj mR d us distL nq hit ops).2.2.2 +
          bfsPot adj (bfsStep adj mR d us distL nq hit ops).1
            (bfsStep adj mR d us distL nq hit ops).2.1 ≤
          ops + (∑ u ∈ us.toFinset, (adj[u.1].length + 1)) + bfsPot adj distL nq
  | [], distL, nq, hit, ops, _, hnq, hnd => by
    dsimp only [bfsStep, BfsLayerStep]; rw [List.toFinset_nil, Finset.sum_empty, Nat.add_zero]
    exact ⟨⟨hnq, hnd, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ h ↦ Or.inl h⟩, le_rfl⟩
  | u :: us, distL, nq, hit, ops, hnod, hnq, hnd => by
    obtain ⟨hu_us, hus⟩ := List.nodup_cons.mp hnod
    obtain ⟨h1, hp1⟩ := bfsScanAdj_pot mR adj d adj[u.1] distL nq hit (ops + 1) hnq hnd
    obtain ⟨ih, hp2⟩ := bfsStep_pot adj mR d us
      (bfsScanAdj mR d adj[u.1] distL nq hit (ops + 1)).1
      (bfsScanAdj mR d adj[u.1] distL nq hit (ops + 1)).2.1
      (bfsScanAdj mR d adj[u.1] distL nq hit (ops + 1)).2.2.1
      (bfsScanAdj mR d adj[u.1] distL nq hit (ops + 1)).2.2.2 hus h1.1 h1.2.1
    dsimp only [bfsStep]
    have hsum_us : ∑ x ∈ (u :: us).toFinset, (adj[x.1].length + 1) =
        (adj[u.1].length + 1) + ∑ x ∈ us.toFinset, (adj[x.1].length + 1) := by
      simp [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hu_us)]
    refine ⟨⟨ih.1, ih.2.1, fun x hx ↦ ih.2.2.1 x (h1.2.2.1 x hx),
      fun x hx ↦ (ih.2.2.2.1 x (by rw [h1.2.2.2.1 x hx]; exact hx)).trans (h1.2.2.2.1 x hx),
      fun x k hx ↦ ?_⟩, by rw [hsum_us]; exact le_trans hp2 (by omega)⟩
    rcases ih.2.2.2.2 x k hx with h' | ⟨hn, rfl, hxin⟩
    · exact (h1.2.2.2.2 x k h').elim Or.inl fun ⟨hn0, hk, hx1⟩ ↦
        Or.inr ⟨hn0, hk, ih.2.2.1 x hx1⟩
    · by_cases hx0 : distL[x.1].isSome
      · rw [h1.2.2.2.1 x hx0] at hn
        exact absurd (Option.isSome_iff_exists.mp hx0) (by simp [hn])
      · exact Or.inr ⟨Option.not_isSome_iff_eq_none.mp hx0, rfl, hxin⟩

private lemma bfsLoop_pot {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (mR : Vector (Option (Fin n)) m) :
    ∀ (fuel d : ℕ) (front : List (Fin n)) (distL : Vector (Option ℕ) n) (ops : ℕ),
      front.Nodup → (∀ x ∈ front, distL[x.1].isSome) →
      (bfsLoop adj mR fuel d front distL ops).2 ≤ ops + bfsPot adj distL front
  | 0, _, _, _, _, _, _ => by simp [bfsLoop]
  | fuel + 1, d, front, distL, ops, hnod, hfd => by
    dsimp only [bfsLoop]; split_ifs with hemp hhit
    · exact Nat.le_add_right _ _
    · obtain ⟨_, hpot⟩ :=
        bfsStep_pot adj mR d front distL [] false ops hnod (by simp) List.nodup_nil
      have hpot_front : bfsPot adj distL front =
          (∑ u ∈ front.toFinset, (adj[u.1].length + 1)) + bfsPot adj distL [] := by simp [bfsPot]
      rw [hpot_front, ← Nat.add_assoc]; exact le_trans (Nat.le_add_right _ _) hpot
    · obtain ⟨hstep, hpot⟩ :=
        bfsStep_pot adj mR d front distL [] false ops hnod (by simp) List.nodup_nil
      have hpot_front : bfsPot adj distL front =
          (∑ u ∈ front.toFinset, (adj[u.1].length + 1)) + bfsPot adj distL [] := by simp [bfsPot]
      rw [hpot_front]
      have ih := bfsLoop_pot adj mR fuel (d + 1)
        (bfsStep adj mR d front distL [] false ops).2.1
        (bfsStep adj mR d front distL [] false ops).1
        (bfsStep adj mR d front distL [] false ops).2.2.2 hstep.2.1 hstep.1
      exact le_trans ih (by omega)

theorem bfsPhase_ops_le {n m : ℕ} {edges : List (Fin n × Fin m)}
    {adj : Vector (List (Fin m)) n} (hadj : (∑ u : Fin n, adj[u.1].length) = edges.length)
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) :
    (bfsPhase adj mL mR).2 ≤ 2 * n + edges.length := by
  have hinit := bfsInitAux_spec mL (List.finRange n) (Vector.replicate n none) [] 0
    (List.nodup_finRange n) (fun u _ ↦ by simp) (by simp) List.nodup_nil (fun u h ↦ by simp at h)
  have hloop := bfsLoop_pot adj mR (n + 1) 0
    (bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0).2.1
    (bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0).1
    (bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0).2.2 hinit.2.1 fun u hu ↦ by
    rw [(hinit.2.2.2.1 u).mpr ((hinit.2.2.1 u).mp hu)]; simp
  let s1 := (bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0).2.1.toFinset
  let s2 := Finset.univ.filter fun u : Fin n ↦
    (bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0).1[u.1].isNone
  have hdisj : Disjoint s1 s2 := Finset.disjoint_left.mpr fun (u : Fin n) hu1 hu2 ↦ by
    have h1 := (hinit.2.2.2.1 u).mpr ((hinit.2.2.1 u).mp (List.mem_toFinset.mp hu1))
    simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and, h1] at hu2; simp at hu2
  have hpot_le : bfsPot adj
      (bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0).1
      (bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0).2.1 ≤ n + edges.length :=
    calc bfsPot adj _ _
        = (∑ u ∈ s1, (adj[u.1].length + 1)) + ∑ u ∈ s2, (adj[u.1].length + 1) := by
          simp [bfsPot, s1, s2, Finset.sum_filter]
      _ = ∑ u ∈ s1 ∪ s2, (adj[u.1].length + 1) := (Finset.sum_union hdisj).symm
      _ ≤ ∑ u : Fin n, (adj[u.1].length + 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = (∑ u : Fin n, adj[u.1].length) + n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      _ = n + edges.length := by rw [hadj, Nat.add_comm]
  have hops0 : (bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0).2.2 = n := by
    simpa [List.length_finRange] using hinit.1
  dsimp only [bfsPhase]; exact le_trans hloop (by omega)

private inductive BipartiteReach {n m : ℕ} (edges : List (Fin n × Fin m))
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) : ℕ → Fin n → Prop
  | zero (u : Fin n) : mL[u.1] = none → BipartiteReach edges mL mR 0 u
  | succ {k : ℕ} {u u' : Fin n} (v : Fin m) :
      BipartiteReach edges mL mR k u → (u, v) ∈ edges → mR[v.1] = some u' → u ≠ u' →
      BipartiteReach edges mL mR (k + 1) u'

private def BfsSound {n m : ℕ} (edges : List (Fin n × Fin m)) (mL : Vector (Option (Fin m)) n)
    (mR : Vector (Option (Fin n)) m) (d : ℕ) (distL : Vector (Option ℕ) n) : Prop :=
  (∀ (x : Fin n) (k : ℕ), distL[x.1] = some k → k ≤ d ∧ BipartiteReach edges mL mR k x) ∧
    (∀ (x : Fin n) (k : ℕ), distL[x.1] = some (k + 1) →
      ∃ (u : Fin n) (v : Fin m), distL[u.1] = some k ∧ (u, v) ∈ edges ∧ mR[v.1] = some x)

private lemma bfsScanAdj_sound {n m : ℕ} (edges : List (Fin n × Fin m))
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) (d : ℕ) (u₀ : Fin n) :
    ∀ (vs : List (Fin m)) (distL : Vector (Option ℕ) n) (nq : List (Fin n))
      (hit : Bool) (ops : ℕ),
      distL[u₀.1] = some d → (∀ v ∈ vs, (u₀, v) ∈ edges) →
      BfsSound edges mL mR (d + 1) distL → (∀ x ∈ nq, distL[x.1] = some (d + 1)) → nq.Nodup →
      BfsSound edges mL mR (d + 1) (bfsScanAdj mR d vs distL nq hit ops).1 ∧
        (∀ x ∈ (bfsScanAdj mR d vs distL nq hit ops).2.1,
          (bfsScanAdj mR d vs distL nq hit ops).1[x.1] = some (d + 1)) ∧
        ((bfsScanAdj mR d vs distL nq hit ops).2.2.1 = true ↔
          hit = true ∨ ∃ v ∈ vs, mR[v.1] = none) ∧
        ((bfsScanAdj mR d vs distL nq hit ops).2.2.1 = false →
          ∀ v ∈ vs, ∃ u', mR[v.1] = some u' ∧
            (bfsScanAdj mR d vs distL nq hit ops).1[u'.1].isSome)
  | [], distL, nq, hit, ops, _, _, hs, hnqd, _ => by
    dsimp only [bfsScanAdj]
    exact ⟨hs, hnqd, by simp, fun _ _ hv ↦ False.elim (List.not_mem_nil hv)⟩
  | v :: vs, distL, nq, hit, ops, hu₀, hvs, hs, hnqd, hnd => by
    have hv_edge : (u₀, v) ∈ edges := hvs v List.mem_cons_self
    have hvs' : ∀ v' ∈ vs, (u₀, v') ∈ edges := fun v' hv' ↦ hvs v' (List.mem_cons_of_mem _ hv')
    have hnq_som : ∀ x ∈ nq, distL[x.1].isSome := fun x hx ↦ by simp [hnqd x hx]
    cases hm : mR[v.1] with
    | none =>
      dsimp only [bfsScanAdj]; rw [hm]; dsimp only
      have ih := bfsScanAdj_sound edges mL mR d u₀ vs distL nq true (ops + 1) hu₀ hvs' hs hnqd hnd
      refine ⟨ih.1, ih.2.1,
        ⟨fun _ ↦ Or.inr ⟨v, List.mem_cons_self, hm⟩, fun _ ↦ ih.2.2.1.mpr (Or.inl rfl)⟩,
        fun hfalse ↦ absurd (ih.2.2.1.mpr (Or.inl rfl)) (hfalse ▸ Bool.false_ne_true)⟩
    | some u' =>
      dsimp only [bfsScanAdj]; rw [hm]; dsimp only
      split_ifs with hnone
      · have hne : u₀ ≠ u' := fun h ↦ by
          subst h; rw [Option.isNone_iff_eq_none.mp hnone] at hu₀; cases hu₀
        have hne' : u' ≠ u₀ := hne.symm
        have hu'nq : u' ∉ nq := fun h ↦ by
          have h1 := hnqd u' h; rw [Option.isNone_iff_eq_none.mp hnone] at h1; cases h1
        let d1 := distL.set u'.1 (some (d + 1))
        have hd1_u₀ : d1[u₀.1] = some d := by
          dsimp only [d1]; rw [vector_getElem_set_fin]; simp [hne', hu₀]
        have hd1_sound : BfsSound edges mL mR (d + 1) d1 := by
          refine ⟨fun x k hx ↦ ?_, fun x k hx ↦ ?_⟩
          · dsimp only [d1] at hx; rw [vector_getElem_set_fin] at hx; split_ifs at hx with heq
            · subst heq; cases hx
              exact ⟨le_rfl, BipartiteReach.succ v (hs.1 u₀ d hu₀).2 hv_edge hm hne⟩
            · exact hs.1 x k hx
          · dsimp only [d1] at hx; rw [vector_getElem_set_fin] at hx; split_ifs at hx with heq
            · subst heq; cases hx; exact ⟨u₀, v, hd1_u₀, hv_edge, hm⟩
            · obtain ⟨u₁, v₁, hu₁, he₁, hm₁⟩ := hs.2 x k hx
              have hne1 : u' ≠ u₁ := fun h ↦ by
                subst h; rw [Option.isNone_iff_eq_none.mp hnone] at hu₁; cases hu₁
              exact ⟨u₁, v₁, by dsimp only [d1]; rw [vector_getElem_set_fin]; simp [hne1, hu₁],
                he₁, hm₁⟩
        have hnq1 : ∀ x ∈ u' :: nq, d1[x.1] = some (d + 1) := fun x hx ↦ by
          dsimp only [d1]; rw [vector_getElem_set_fin]; rcases List.mem_cons.mp hx with rfl | hx'
          · simp
          · by_cases heq : u' = x
            · subst heq; simp
            · simp [heq, hnqd x hx']
        have hpot1 := bfsScanAdj_pot mR (Vector.replicate n []) d vs d1 (u' :: nq) hit (ops + 1)
          (fun x hx ↦ by simp [hnq1 x hx]) (List.nodup_cons.mpr ⟨hu'nq, hnd⟩)
        have ih := bfsScanAdj_sound edges mL mR d u₀ vs d1 (u' :: nq) hit (ops + 1)
          hd1_u₀ hvs' hd1_sound hnq1 (List.nodup_cons.mpr ⟨hu'nq, hnd⟩)
        refine ⟨ih.1, ih.2.1, ⟨fun h ↦ (ih.2.2.1.mp h).imp_right fun ⟨w, hw, hm'⟩ ↦
            ⟨w, List.mem_cons_of_mem _ hw, hm'⟩,
          fun h ↦ ih.2.2.1.mpr (h.imp_right fun ⟨w, hw, hm'⟩ ↦
            (List.mem_cons.mp hw).elim (fun hwu ↦ by subst hwu; rw [hm] at hm'; cases hm')
              fun hw' ↦ ⟨w, hw', hm'⟩)⟩, fun hfalse w hw ↦ ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · have hd1u' : d1[u'.1].isSome := by dsimp only [d1]; rw [vector_getElem_set_fin]; simp
          exact ⟨u', hm, by rw [hpot1.1.2.2.2.1 u' hd1u']; exact hd1u'⟩
        · exact ih.2.2.2 hfalse w hw'
      · have hpot1 := bfsScanAdj_pot mR (Vector.replicate n []) d vs distL nq hit (ops + 1)
          hnq_som hnd
        have ih := bfsScanAdj_sound edges mL mR d u₀ vs distL nq hit (ops + 1)
          hu₀ hvs' hs hnqd hnd
        refine ⟨ih.1, ih.2.1, ⟨fun h ↦ (ih.2.2.1.mp h).imp_right fun ⟨w, hw, hm'⟩ ↦
            ⟨w, List.mem_cons_of_mem _ hw, hm'⟩,
          fun h ↦ ih.2.2.1.mpr (h.imp_right fun ⟨w, hw, hm'⟩ ↦
            (List.mem_cons.mp hw).elim (fun hwu ↦ by subst hwu; rw [hm] at hm'; cases hm')
              fun hw' ↦ ⟨w, hw', hm'⟩)⟩, fun hfalse w hw ↦ ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · have hu'_som : distL[u'.1].isSome := by cases h : distL[u'.1] <;> simp_all
          exact ⟨u', hm, by rw [hpot1.1.2.2.2.1 u' hu'_som]; exact hu'_som⟩
        · exact ih.2.2.2 hfalse w hw'

private lemma bfsStep_sound {n m : ℕ} (edges : List (Fin n × Fin m))
    (adj : Vector (List (Fin m)) n) (hadj : ∀ u v, v ∈ adj[u.1] ↔ (u, v) ∈ edges)
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) (d : ℕ) :
    ∀ (us : List (Fin n)) (distL : Vector (Option ℕ) n) (nq : List (Fin n))
      (hit : Bool) (ops : ℕ),
      us.Nodup → (∀ u ∈ us, distL[u.1] = some d) →
      BfsSound edges mL mR (d + 1) distL → (∀ x ∈ nq, distL[x.1] = some (d + 1)) → nq.Nodup →
      BfsSound edges mL mR (d + 1) (bfsStep adj mR d us distL nq hit ops).1 ∧
        (∀ x ∈ (bfsStep adj mR d us distL nq hit ops).2.1,
          (bfsStep adj mR d us distL nq hit ops).1[x.1] = some (d + 1)) ∧
        ((bfsStep adj mR d us distL nq hit ops).2.2.1 = true ↔
          hit = true ∨ ∃ u ∈ us, ∃ v : Fin m, (u, v) ∈ edges ∧ mR[v.1] = none) ∧
        ((bfsStep adj mR d us distL nq hit ops).2.2.1 = false →
          ∀ u ∈ us, ∀ v : Fin m, (u, v) ∈ edges →
            ∃ u', mR[v.1] = some u' ∧ (bfsStep adj mR d us distL nq hit ops).1[u'.1].isSome)
  | [], distL, nq, hit, ops, _, _, hs, hnqd, _ => by
    dsimp only [bfsStep]
    exact ⟨hs, hnqd, by simp, fun _ _ hu ↦ False.elim (List.not_mem_nil hu)⟩
  | u :: us, distL, nq, hit, ops, hnod, husd, hs, hnqd, hnd => by
    obtain ⟨_, hus⟩ := List.nodup_cons.mp hnod
    have hnq_som : ∀ x ∈ nq, distL[x.1].isSome := fun x hx ↦ by simp [hnqd x hx]
    have hp1 := bfsScanAdj_pot mR adj d adj[u.1] distL nq hit (ops + 1) hnq_som hnd
    have hs1 := bfsScanAdj_sound edges mL mR d u adj[u.1] distL nq hit (ops + 1)
      (husd u List.mem_cons_self) (fun v hv ↦ (hadj u v).mp hv) hs hnqd hnd
    let r1 := bfsScanAdj mR d adj[u.1] distL nq hit (ops + 1)
    have ih := bfsStep_sound edges adj hadj mL mR d us r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 hus
      (fun x hx ↦ by
        have hx0 := husd x (List.mem_cons_of_mem _ hx)
        rw [hp1.1.2.2.2.1 x (by simp [hx0]), hx0])
      hs1.1 hs1.2.1 hp1.1.2.1
    dsimp only [bfsStep]
    refine ⟨ih.1, ih.2.1, ⟨fun h ↦ ?_, fun h ↦ ih.2.2.1.mpr ?_⟩, fun hfalse x hx v hv ↦ ?_⟩
    · rcases ih.2.2.1.mp h with hr1 | ⟨x, hx, v, hxv, hmr⟩
      · rcases hs1.2.2.1.mp hr1 with rfl | ⟨v, hv, hmr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, List.mem_cons_self, v, (hadj u v).mp hv, hmr⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, v, hxv, hmr⟩
    · rcases h with rfl | ⟨x, hx, v, hxv, hmr⟩
      · exact Or.inl (hs1.2.2.1.mpr (Or.inl rfl))
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (hs1.2.2.1.mpr (Or.inr ⟨v, (hadj x v).mpr hxv, hmr⟩))
        · exact Or.inr ⟨x, hx', v, hxv, hmr⟩
    · have hstep := bfsStep_pot adj mR d us r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 hus
        (fun y hy ↦ by rw [hs1.2.1 y hy]; rfl) hp1.1.2.1
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hr1f : r1.2.2.1 = false := by_contra fun ht ↦ by
          simp only [Bool.not_eq_false] at ht
          exact absurd (ih.2.2.1.mpr (Or.inl ht)) (hfalse ▸ Bool.false_ne_true)
        obtain ⟨u', hm, hu'⟩ := hs1.2.2.2 hr1f v ((hadj x v).mpr hv)
        exact ⟨u', hm, by rw [hstep.1.2.2.2.1 u' hu']; exact hu'⟩
      · exact ih.2.2.2 hfalse x hx' v hv

private lemma not_reachable_of_empty_front {n m : ℕ} (edges : List (Fin n × Fin m))
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) (d : ℕ)
    (distL : Vector (Option ℕ) n) (hfront : ∀ x : Fin n, distL[x.1] ≠ some d)
    (hs : BfsSound edges mL mR d distL)
    (hcomp : ∀ (j : ℕ) (x : Fin n), j ≤ d → BipartiteReach edges mL mR j x →
      ∃ k ≤ j, distL[x.1] = some k)
    (hno : ¬ ∃ (j : ℕ), j < d ∧ ∃ (u : Fin n) (v : Fin m),
      BipartiteReach edges mL mR j u ∧ (u, v) ∈ edges ∧ mR[v.1] = none) :
    ¬ ∃ (j : ℕ) (u : Fin n) (v : Fin m),
      BipartiteReach edges mL mR j u ∧ (u, v) ∈ edges ∧ mR[v.1] = none := by
  have hlt : ∀ {j : ℕ} {x : Fin n}, BipartiteReach edges mL mR j x →
      ∃ k < d, distL[x.1] = some k := by
    intro j x hx; induction hx with
    | zero u h0 =>
      obtain ⟨k, hk, hdk⟩ := hcomp 0 u (Nat.zero_le _) (.zero u h0)
      have hne : k ≠ d := fun heq ↦ hfront u (heq ▸ hdk)
      exact ⟨k, by omega, hdk⟩
    | succ v hx huv hmr hne ih =>
      obtain ⟨k, hk, hdk⟩ := ih
      have hreach : BipartiteReach edges mL mR (k + 1) _ :=
        .succ v (hs.1 _ k hdk).2 huv hmr hne
      obtain ⟨k', hk', hdk'⟩ := hcomp (k + 1) _ (by omega) hreach
      have hne' : k' ≠ d := fun heq ↦ hfront _ (heq ▸ hdk')
      exact ⟨k', by omega, hdk'⟩
  rintro ⟨j, u, v, hj, huv, hmr⟩
  obtain ⟨k, hk, hdk⟩ := hlt hj
  exact hno ⟨k, hk, u, v, (hs.1 u k hdk).2, huv, hmr⟩

private lemma bfsLoop_spec {n m : ℕ} (edges : List (Fin n × Fin m))
    (adj : Vector (List (Fin m)) n) (hadj : ∀ u v, v ∈ adj[u.1] ↔ (u, v) ∈ edges)
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) :
    ∀ (fuel d : ℕ) (front : List (Fin n)) (distL : Vector (Option ℕ) n) (ops : ℕ),
      front.Nodup → (∀ x : Fin n, x ∈ front ↔ distL[x.1] = some d) →
      BfsSound edges mL mR d distL →
      (∀ (j : ℕ) (x : Fin n), j ≤ d → BipartiteReach edges mL mR j x →
        ∃ k ≤ j, distL[x.1] = some k) →
      (¬ ∃ (j : ℕ), j < d ∧ ∃ (u : Fin n) (v : Fin m),
        BipartiteReach edges mL mR j u ∧ (u, v) ∈ edges ∧ mR[v.1] = none) →
      (∀ k ≤ d, front ≠ [] → ∃ x : Fin n, distL[x.1] = some k) → n + 1 ≤ d + fuel →
      ((bfsLoop adj mR fuel d front distL ops).1 = none →
        ¬ ∃ (j : ℕ) (u : Fin n) (v : Fin m),
          BipartiteReach edges mL mR j u ∧ (u, v) ∈ edges ∧ mR[v.1] = none) ∧
      (∀ t distL', (bfsLoop adj mR fuel d front distL ops).1 = some (t, distL') →
        BfsSound edges mL mR (t + 1) distL' ∧
        (∃ (u : Fin n) (v : Fin m), distL'[u.1] = some t ∧ (u, v) ∈ edges ∧ mR[v.1] = none) ∧
        (¬ ∃ (j : ℕ), j < t ∧ ∃ (u : Fin n) (v : Fin m),
          BipartiteReach edges mL mR j u ∧ (u, v) ∈ edges ∧ mR[v.1] = none) ∧
        (∀ (j : ℕ) (x : Fin n), j ≤ t → BipartiteReach edges mL mR j x →
          ∃ k ≤ j, distL'[x.1] = some k))
  | 0, d, front, distL, ops, _, hfront, hs, hcomp, hno, hnon, hdf => by
    have hempty : front = [] := by_contra fun hne ↦ by
      let f : Fin (d + 1) → Fin n := fun k ↦ (hnon k.1 (Nat.lt_succ_iff.mp k.2) hne).choose
      have hinj : Function.Injective f := fun k₁ k₂ heq ↦ Fin.ext <| by
        have h1 := (hnon k₁.1 (Nat.lt_succ_iff.mp k₁.2) hne).choose_spec
        have h2 := (hnon k₂.1 (Nat.lt_succ_iff.mp k₂.2) hne).choose_spec
        have hm := congrArg (fun x : Fin n ↦ distL[x.1]) heq
        change distL[(f k₁).1] = some k₁.1 at h1; change distL[(f k₂).1] = some k₂.1 at h2
        rw [h1, h2] at hm; exact Option.some.inj hm
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hcard; omega
    dsimp only [bfsLoop]
    refine ⟨fun _ ↦ not_reachable_of_empty_front edges mL mR d distL
        (fun x hx ↦ by have hfx := (hfront x).mpr hx; rw [hempty] at hfx; simp at hfx)
        hs hcomp hno,
      fun _ _ h ↦ by cases h⟩
  | fuel + 1, d, front, distL, ops, hnod, hfront, hs, hcomp, hno, hnon, hdf => by
    dsimp only [bfsLoop]; split_ifs with hemp hhit
    · have hempty : front = [] := List.isEmpty_iff.mp hemp
      refine ⟨fun _ ↦ not_reachable_of_empty_front edges mL mR d distL
          (fun x hx ↦ by have hfx := (hfront x).mpr hx; rw [hempty] at hfx; simp at hfx)
          hs hcomp hno,
        fun _ _ h ↦ by cases h⟩
    · have hs' : BfsSound edges mL mR (d + 1) distL :=
        ⟨fun x k hx ↦ ⟨(hs.1 x k hx).1.trans (Nat.le_succ _), (hs.1 x k hx).2⟩, hs.2⟩
      have hstep := bfsStep_pot adj mR d front distL [] false ops hnod (by simp) List.nodup_nil
      have hsound := bfsStep_sound edges adj hadj mL mR d front distL [] false ops hnod
        (fun u hu ↦ (hfront u).mp hu) hs' (by simp) List.nodup_nil
      refine ⟨fun h ↦ by simp at h, fun t distL' heq ↦ ?_⟩
      dsimp only at heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
      rcases hsound.2.2.1.mp hhit with hfalse | ⟨u, hu, v, huv, hmr⟩
      · cases hfalse
      · have hu_d : (bfsStep adj mR d front distL [] false ops).1[u.1] = some d := by
          have h0 := (hfront u).mp hu
          rw [hstep.1.2.2.2.1 u (by simp [h0]), h0]
        refine ⟨hsound.1, ⟨u, v, hu_d, huv, hmr⟩, hno, fun j x hj hreach ↦ ?_⟩
        obtain ⟨k, hk, hdk⟩ := hcomp j x hj hreach
        exact ⟨k, hk, by rw [hstep.1.2.2.2.1 x (by simp [hdk]), hdk]⟩
    · have hs' : BfsSound edges mL mR (d + 1) distL :=
        ⟨fun x k hx ↦ ⟨(hs.1 x k hx).1.trans (Nat.le_succ _), (hs.1 x k hx).2⟩, hs.2⟩
      have hstep := bfsStep_pot adj mR d front distL [] false ops hnod (by simp) List.nodup_nil
      have hsound := bfsStep_sound edges adj hadj mL mR d front distL [] false ops hnod
        (fun u hu ↦ (hfront u).mp hu) hs' (by simp) List.nodup_nil
      let r := bfsStep adj mR d front distL [] false ops
      have hnq_iff : ∀ x : Fin n, x ∈ r.2.1 ↔ r.1[x.1] = some (d + 1) := fun x ↦ by
        refine ⟨hsound.2.1 x, fun hx ↦ ?_⟩
        rcases hstep.1.2.2.2.2 x (d + 1) hx with h0 | ⟨_, _, hmem⟩
        · exact absurd (hs.1 x (d + 1) h0).1 (by omega)
        · exact hmem
      have hcomp' : ∀ (j : ℕ) (x : Fin n), j ≤ d + 1 → BipartiteReach edges mL mR j x →
          ∃ k ≤ j, r.1[x.1] = some k := fun j x hj hreach ↦ by
        cases hreach with
        | zero x h0 =>
          obtain ⟨k, hk, hdk⟩ := hcomp 0 x (Nat.zero_le _) (.zero x h0)
          exact ⟨k, hk, by rw [hstep.1.2.2.2.1 x (by simp [hdk]), hdk]⟩
        | @succ j' u _ v hu huv hmr hne =>
          obtain ⟨k, hk, hdk⟩ := hcomp j' u (by omega) hu
          by_cases hkd : k = d
          · have hr_false : r.2.2.1 = false := Bool.eq_false_iff.mpr hhit
            obtain ⟨u', hm', hu'⟩ := hsound.2.2.2 hr_false u ((hfront u).mpr (hkd ▸ hdk)) v huv
            rw [hmr] at hm'; cases hm'
            obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hu'
            exact ⟨k', by have := (hsound.1.1 x k' hk').1; omega, hk'⟩
          · have hreach' : BipartiteReach edges mL mR (k + 1) x :=
              .succ v (hs.1 u k hdk).2 huv hmr hne
            obtain ⟨k', hk', hdk'⟩ := hcomp (k + 1) x (by omega) hreach'
            exact ⟨k', by omega, by rw [hstep.1.2.2.2.1 x (by simp [hdk']), hdk']⟩
      have hno' : ¬ ∃ (j : ℕ), j < d + 1 ∧ ∃ (u : Fin n) (v : Fin m),
          BipartiteReach edges mL mR j u ∧ (u, v) ∈ edges ∧ mR[v.1] = none := by
        rintro ⟨j, hj, u, v, hreach, huv, hmr⟩
        by_cases hjd : j < d
        · exact hno ⟨j, hjd, u, v, hreach, huv, hmr⟩
        · have hjeq : j = d := by omega
          subst hjeq
          obtain ⟨k, hk, hdk⟩ := hcomp j u le_rfl hreach
          by_cases hkj : k < j
          · exact hno ⟨k, hkj, u, v, (hs.1 u k hdk).2, huv, hmr⟩
          · have hkeq : k = j := by omega
            have huf : u ∈ front := (hfront u).mpr (hkeq ▸ hdk)
            exact hhit (hsound.2.2.1.mpr (Or.inr ⟨u, huf, v, huv, hmr⟩))
      have hnon' : ∀ k ≤ d + 1, r.2.1 ≠ [] → ∃ x : Fin n, r.1[x.1] = some k := fun k hk hne ↦ by
        by_cases hkd : k = d + 1
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r.2.1 hne
          exact ⟨x, hkd ▸ hsound.2.1 x hx⟩
        · have hfront_ne : front ≠ [] := by
            intro hf; rw [hf] at hstep
            have : r.2.1 = [] := by
              by_contra hne'; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r.2.1 hne'
              have hdx := hsound.2.1 x hx
              have h0 : r.1 = distL := by
                dsimp only [r]; rw [hf]; simp [bfsStep]
              rw [h0] at hdx; exact absurd (hs.1 x (d + 1) hdx).1 (by omega)
            exact hne this
          obtain ⟨x, hx⟩ := hnon k (by omega) hfront_ne
          exact ⟨x, by rw [hstep.1.2.2.2.1 x (by simp [hx]), hx]⟩
      exact bfsLoop_spec edges adj hadj mL mR fuel (d + 1) r.2.1 r.1 r.2.2.2
        hstep.1.2.1 hnq_iff hsound.1 hcomp' hno' hnon' (by omega)

/-- Construct an alternating bipartite walk from vertex sequences `f : Fin (k + 1) → Fin n`
and `g : Fin (k + 1) → Fin m`. -/
def buildAltWalk {n m : ℕ} (edges : List (Fin n × Fin m)) :
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin n) (g : Fin (k + 1) → Fin m),
      (∀ i : Fin (k + 1), (f i, g i) ∈ edges) →
      (∀ i : Fin k, (bipartiteEdgeListGraph n m edges).Adj
        (Sum.inr (g i.castSucc)) (Sum.inl (f i.succ))) →
      (bipartiteEdgeListGraph n m edges).Walk (Sum.inl (f 0)) (Sum.inr (g (Fin.last k)))
  | 0, f, g, hadj, _ =>
      ((bipartiteEdgeListGraph_adj_inl_inr n m edges (f 0) (g 0)).mpr (hadj 0)).toWalk
  | k + 1, f, g, hadj, hstep =>
      Walk.cons ((bipartiteEdgeListGraph_adj_inl_inr n m edges (f 0) (g 0)).mpr (hadj 0))
        (Walk.cons (by simpa using hstep 0 :
            (bipartiteEdgeListGraph n m edges).Adj (Sum.inr (g 0)) (Sum.inl ((f ∘ Fin.succ) 0)))
          (buildAltWalk edges k (f ∘ Fin.succ) (g ∘ Fin.succ)
            (fun i ↦ hadj i.succ) (fun i ↦ hstep i.succ)))

lemma buildAltWalk_length {n m : ℕ} (edges : List (Fin n × Fin m)) :
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin n) (g : Fin (k + 1) → Fin m)
      (hadj : ∀ i : Fin (k + 1), (f i, g i) ∈ edges)
      (hstep : ∀ i : Fin k, (bipartiteEdgeListGraph n m edges).Adj
        (Sum.inr (g i.castSucc)) (Sum.inl (f i.succ))),
      (buildAltWalk edges k f g hadj hstep).length = 2 * k + 1
  | 0, _, _, _, _ => rfl
  | k + 1, f, g, hadj, hstep => by
    unfold buildAltWalk; rw [Walk.length_cons, Walk.length_cons, buildAltWalk_length edges k]
    omega

lemma buildAltWalk_getVert {n m : ℕ} (edges : List (Fin n × Fin m)) :
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin n) (g : Fin (k + 1) → Fin m)
      (hadj : ∀ i : Fin (k + 1), (f i, g i) ∈ edges)
      (hstep : ∀ i : Fin k, (bipartiteEdgeListGraph n m edges).Adj
        (Sum.inr (g i.castSucc)) (Sum.inl (f i.succ)))
      (i : Fin (k + 1)),
      (buildAltWalk edges k f g hadj hstep).getVert (2 * i.1) = Sum.inl (f i) ∧
        (buildAltWalk edges k f g hadj hstep).getVert (2 * i.1 + 1) = Sum.inr (g i)
  | 0, f, g, hadj, hstep, i => by
    fin_cases i; simp [buildAltWalk, SimpleGraph.Adj.toWalk]
  | k + 1, f, g, hadj, hstep, i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [buildAltWalk]
    · have ih := buildAltWalk_getVert edges k (f ∘ Fin.succ) (g ∘ Fin.succ)
        (fun i ↦ hadj i.succ) (fun i ↦ hstep i.succ) j
      have h1 : 2 * j.succ.1 = (2 * j.1 + 1) + 1 := by simp; omega
      have h2 : 2 * j.succ.1 + 1 = ((2 * j.1 + 1) + 1) + 1 := by simp; omega
      rw [h2, h1]; unfold buildAltWalk
      rw [Walk.getVert_cons, Walk.getVert_cons, Walk.getVert_cons, Walk.getVert_cons] <;>
        first | omega | simpa using ih

lemma buildAltWalk_edges {n m : ℕ} (edges : List (Fin n × Fin m))
    (k : ℕ) (f : Fin (k + 1) → Fin n) (g : Fin (k + 1) → Fin m)
    (hadj : ∀ i : Fin (k + 1), (f i, g i) ∈ edges)
    (hstep : ∀ i : Fin k, (bipartiteEdgeListGraph n m edges).Adj
      (Sum.inr (g i.castSucc)) (Sum.inl (f i.succ))) :
    (∀ (i : Fin (k + 1)) (h : 2 * i.1 < (buildAltWalk edges k f g hadj hstep).edges.length),
      (buildAltWalk edges k f g hadj hstep).edges[2 * i.1] = s(Sum.inl (f i), Sum.inr (g i))) ∧
    (∀ (i : Fin k) (h : 2 * i.1 + 1 < (buildAltWalk edges k f g hadj hstep).edges.length),
      (buildAltWalk edges k f g hadj hstep).edges[2 * i.1 + 1] =
        s(Sum.inr (g i.castSucc), Sum.inl (f i.succ))) := by
  let p := buildAltWalk edges k f g hadj hstep
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hv := buildAltWalk_getVert edges k f g hadj hstep i
    rw [p.getElem_edges hi, hv.1, hv.2]
  · have hv1 := buildAltWalk_getVert edges k f g hadj hstep i.castSucc
    have hv2 := buildAltWalk_getVert edges k f g hadj hstep i.succ
    rw [p.getElem_edges hi, show 2 * i.1 + 1 = 2 * i.castSucc.1 + 1 from rfl, hv1.2,
      show 2 * i.castSucc.1 + 1 + 1 = 2 * i.succ.1 by simp; omega, hv2.1]

lemma buildAltWalk_mem_support {n m : ℕ} (edges : List (Fin n × Fin m))
    (k : ℕ) (f : Fin (k + 1) → Fin n) (g : Fin (k + 1) → Fin m)
    (hadj : ∀ i : Fin (k + 1), (f i, g i) ∈ edges)
    (hstep : ∀ i : Fin k, (bipartiteEdgeListGraph n m edges).Adj
      (Sum.inr (g i.castSucc)) (Sum.inl (f i.succ))) (x : Fin n ⊕ Fin m) :
    x ∈ (buildAltWalk edges k f g hadj hstep).support ↔
      (∃ i : Fin (k + 1), x = Sum.inl (f i)) ∨ (∃ i : Fin (k + 1), x = Sum.inr (g i)) := by
  let p := buildAltWalk edges k f g hadj hstep
  have hlen : p.length = 2 * k + 1 := buildAltWalk_length edges k f g hadj hstep
  constructor
  · intro hx
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [hlen] at hj
    have hv := buildAltWalk_getVert edges k f g hadj hstep ⟨j / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · rw [show 2 * (j / 2) = j by omega] at hv
      exact Or.inl ⟨⟨j / 2, by omega⟩, hv.1⟩
    · rw [show 2 * (j / 2) + 1 = j by omega] at hv
      exact Or.inr ⟨⟨j / 2, by omega⟩, hv.2⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hv := buildAltWalk_getVert edges k f g hadj hstep i
      rw [← hv.1]; exact p.getVert_mem_support _
    · have hv := buildAltWalk_getVert edges k f g hadj hstep i
      rw [← hv.2]; exact p.getVert_mem_support _

lemma buildAltWalk_mem_edges {n m : ℕ} (edges : List (Fin n × Fin m))
    (k : ℕ) (f : Fin (k + 1) → Fin n) (g : Fin (k + 1) → Fin m)
    (hadj : ∀ i : Fin (k + 1), (f i, g i) ∈ edges)
    (hstep : ∀ i : Fin k, (bipartiteEdgeListGraph n m edges).Adj
      (Sum.inr (g i.castSucc)) (Sum.inl (f i.succ))) (e : Sym2 (Fin n ⊕ Fin m)) :
    e ∈ (buildAltWalk edges k f g hadj hstep).edges ↔
      (∃ i : Fin (k + 1), e = s(Sum.inl (f i), Sum.inr (g i))) ∨
        (∃ i : Fin k, e = s(Sum.inr (g i.castSucc), Sum.inl (f i.succ))) := by
  let p := buildAltWalk edges k f g hadj hstep
  have hlen : p.length = 2 * k + 1 := buildAltWalk_length edges k f g hadj hstep
  have heds := buildAltWalk_edges edges k f g hadj hstep
  constructor
  · intro he
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
    have hr' := hr
    rw [p.length_edges, hlen] at hr'
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · let j : Fin (k + 1) := ⟨r / 2, by omega⟩
      have hidx : 2 * j.1 = r := by dsimp [j]; omega
      have hget := heds.1 j (by rw [hidx]; exact hr)
      simp only [hidx] at hget; exact Or.inl ⟨j, hget⟩
    · let j : Fin k := ⟨r / 2, by omega⟩
      have hidx : 2 * j.1 + 1 = r := by dsimp [j]; omega
      have hget := heds.2 j (by rw [hidx]; exact hr)
      simp only [hidx] at hget; exact Or.inr ⟨j, hget⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hlt : 2 * i.1 < p.edges.length := by rw [p.length_edges, hlen]; omega
      rw [← heds.1 i hlt]; exact List.getElem_mem hlt
    · have hlt : 2 * i.1 + 1 < p.edges.length := by rw [p.length_edges, hlen]; omega
      rw [← heds.2 i hlt]; exact List.getElem_mem hlt

lemma buildAltWalk_isAugmentingPath {n m : ℕ} {edges : List (Fin n × Fin m)}
    {mL : Vector (Option (Fin m)) n} {mR : Vector (Option (Fin n)) m}
    (hv : IsBipartiteMatchVec edges mL mR) (k : ℕ) (f : Fin (k + 1) → Fin n)
    (g : Fin (k + 1) → Fin m) (hadj : ∀ i : Fin (k + 1), (f i, g i) ∈ edges)
    (hf0 : mL[(f 0).1] = none) (hgl : mR[(g (Fin.last k)).1] = none)
    (hstep : ∀ i : Fin k, mR[(g i.castSucc).1] = some (f i.succ)) (hinjF : Function.Injective f) :
    let hlink : ∀ i : Fin k, (bipartiteEdgeListGraph n m edges).Adj
        (Sum.inr (g i.castSucc)) (Sum.inl (f i.succ)) := fun i ↦
      (bipartiteEdgeListGraph_adj_inr_inl n m edges _ _).mpr
        (hv.1 (f i.succ) (g i.castSucc) (hv.2 (g i.castSucc) (f i.succ) (hstep i))).1
    (bipartiteEdgeListGraph n m edges).IsAugmentingPath (matchingOfMatchL mL)
      (buildAltWalk edges k f g hadj hlink) := by
  intro hlink
  let p := buildAltWalk edges k f g hadj hlink
  have hlen : p.length = 2 * k + 1 := buildAltWalk_length edges k f g hadj hlink
  have hinjG : Function.Injective g := fun i₁ i₂ heq ↦ by
    by_cases h1 : i₁.1 < k <;> by_cases h2 : i₂.1 < k
    · have e1 : mR[(g i₁).1] = some (f ⟨i₁.1 + 1, by omega⟩) :=
        (congrArg (fun v : Fin m ↦ mR[v.1]) (congrArg g (Fin.ext rfl))).symm.trans
          (hstep ⟨i₁.1, h1⟩)
      have e2 : mR[(g i₂).1] = some (f ⟨i₂.1 + 1, by omega⟩) :=
        (congrArg (fun v : Fin m ↦ mR[v.1]) (congrArg g (Fin.ext rfl))).symm.trans
          (hstep ⟨i₂.1, h2⟩)
      have hm := congrArg (fun v : Fin m ↦ mR[v.1]) heq
      rw [e1, e2] at hm
      exact Fin.ext (by have := Fin.mk.inj (hinjF (Option.some.inj hm)); omega)
    · have e1 : mR[(g i₁).1] = some (f ⟨i₁.1 + 1, by omega⟩) :=
        (congrArg (fun v : Fin m ↦ mR[v.1]) (congrArg g (Fin.ext rfl))).symm.trans
          (hstep ⟨i₁.1, h1⟩)
      have hi2 : i₂ = Fin.last k := Fin.ext (by simp; omega)
      have hm := congrArg (fun v : Fin m ↦ mR[v.1]) (heq.trans (congrArg g hi2))
      rw [e1, hgl] at hm; cases hm
    · have e2 : mR[(g i₂).1] = some (f ⟨i₂.1 + 1, by omega⟩) :=
        (congrArg (fun v : Fin m ↦ mR[v.1]) (congrArg g (Fin.ext rfl))).symm.trans
          (hstep ⟨i₂.1, h2⟩)
      have hi1 : i₁ = Fin.last k := Fin.ext (by simp; omega)
      have hm := congrArg (fun v : Fin m ↦ mR[v.1]) ((congrArg g hi1).symm.trans heq)
      rw [hgl, e2] at hm; cases hm
    · exact Fin.ext (by omega)
  have hpath : p.IsPath := (Walk.IsPath.getVert_injOn_iff p).mp fun a ha b hb heq ↦ by
    rw [Set.mem_ofPred_eq, hlen] at ha hb
    have hga := buildAltWalk_getVert edges k f g hadj hlink ⟨a / 2, by omega⟩
    have hgb := buildAltWalk_getVert edges k f g hadj hlink ⟨b / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · rw [show 2 * (a / 2) = a by omega] at hga; rw [show 2 * (b / 2) = b by omega] at hgb
      rw [hga.1, hgb.1] at heq
      have := Fin.mk.inj (hinjF (Sum.inl.inj heq)); omega
    · rw [show 2 * (a / 2) = a by omega] at hga; rw [show 2 * (b / 2) + 1 = b by omega] at hgb
      rw [hga.1, hgb.2] at heq; cases heq
    · rw [show 2 * (a / 2) + 1 = a by omega] at hga; rw [show 2 * (b / 2) = b by omega] at hgb
      rw [hga.2, hgb.1] at heq; cases heq
    · rw [show 2 * (a / 2) + 1 = a by omega] at hga; rw [show 2 * (b / 2) + 1 = b by omega] at hgb
      rw [hga.2, hgb.2] at heq
      have := Fin.mk.inj (hinjG (Sum.inr.inj heq)); omega
  have hedges := buildAltWalk_edges edges k f g hadj hlink
  refine (isAugmentingPath_def _ _ _).mpr ⟨hpath, by rw [hlen]; omega, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [inl_mem_edgeMatchingVerts_matchingOfMatchL_iff, hf0]; simp
  · rw [inr_mem_edgeMatchingVerts_matchingOfMatchL_iff hv, hgl]; simp
  · rw [p.length_edges, hlen] at hi
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · refine ⟨fun _ hmem ↦ ?_, fun h1 ↦ by omega⟩
      let j : Fin (k + 1) := ⟨i / 2, by omega⟩
      have hidx : 2 * j.1 = i := by dsimp [j]; omega
      have hlt' : 2 * j.1 < (buildAltWalk edges k f g hadj hlink).edges.length := by
        rw [hidx, Walk.length_edges, buildAltWalk_length]; exact hi
      have hed := hedges.1 j hlt'
      simp only [hidx] at hed
      change p.edges[i] = s(Sum.inl (f j), Sum.inr (g j)) at hed
      rw [hed, mem_matchingOfMatchL_iff] at hmem
      obtain ⟨u', v', hu'v', hsym⟩ := hmem
      have hmr := (hv.1 u' v' hu'v').2
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases Sum.inl.inj h1; cases Sum.inr.inj h2
        by_cases hjk : j.1 < k
        · have hs : mR[(g j).1] = some (f ⟨j.1 + 1, by omega⟩) :=
            (congrArg (fun v : Fin m ↦ mR[v.1]) (congrArg g (Fin.ext rfl))).symm.trans
              (hstep ⟨j.1, hjk⟩)
          rw [hs] at hmr
          have := Fin.mk.inj (hinjF (Option.some.inj hmr)); omega
        · have hjl : j = Fin.last k := Fin.ext (by simp; omega)
          have hmr' : mR[(g j).1] = none :=
            (congrArg (fun v : Fin m ↦ mR[v.1]) (congrArg g hjl)).trans hgl
          rw [hmr'] at hmr; cases hmr
      · cases h1
    · refine ⟨fun h0 ↦ by omega, fun _ ↦ ?_⟩
      let j : Fin k := ⟨i / 2, by omega⟩
      have hidx : 2 * j.1 + 1 = i := by dsimp [j]; omega
      have hlt' : 2 * j.1 + 1 < (buildAltWalk edges k f g hadj hlink).edges.length := by
        rw [hidx, Walk.length_edges, buildAltWalk_length]; exact hi
      have hed := hedges.2 j hlt'
      simp only [hidx] at hed
      change p.edges[i] = s(Sum.inr (g j.castSucc), Sum.inl (f j.succ)) at hed
      rw [hed, mem_matchingOfMatchL_iff]
      exact ⟨f j.succ, g j.castSucc, hv.2 _ _ (hstep j), Sym2.eq_swap⟩

private lemma isAugmentingPath_bipartite_layered {n m : ℕ} {edges : List (Fin n × Fin m)}
    {mL : Vector (Option (Fin m)) n} {mR : Vector (Option (Fin n)) m}
    (hv : IsBipartiteMatchVec edges mL mR) {a b : Fin n ⊕ Fin m}
    {p : (bipartiteEdgeListGraph n m edges).Walk a b}
    (hp : (bipartiteEdgeListGraph n m edges).IsAugmentingPath (matchingOfMatchL mL) p)
    {u₀ : Fin n} (ha : a = Sum.inl u₀) :
    ∃ (k : ℕ) (f : Fin (k + 1) → Fin n) (g : Fin (k + 1) → Fin m),
      p.length = 2 * k + 1 ∧ (∀ i : Fin (k + 1), p.getVert (2 * i.1) = Sum.inl (f i) ∧
        p.getVert (2 * i.1 + 1) = Sum.inr (g i) ∧ (f i, g i) ∈ edges ∧
        BipartiteReach edges mL mR i.1 (f i)) ∧
      (∀ i : Fin k, mR[(g i.castSucc).1] = some (f i.succ)) ∧ mR[(g (Fin.last k)).1] = none := by
  obtain ⟨k, hk⟩ := hp.odd_length
  have hlen : p.length = 2 * k + 1 := hk
  have hpv : ∀ j ≤ 2 * k + 1,
      (j % 2 = 0 → ∃ u : Fin n, p.getVert j = Sum.inl u) ∧
      (j % 2 = 1 → ∃ v : Fin m, p.getVert j = Sum.inr v) := fun j hj ↦ by
    induction j with
    | zero => exact ⟨fun _ ↦ ⟨u₀, p.getVert_zero.trans ha⟩, fun h ↦ by omega⟩
    | succ j ih =>
      have hadj : (bipartiteEdgeListGraph n m edges).Adj (p.getVert j) (p.getVert (j + 1)) :=
        p.adj_getVert_succ (by omega)
      rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
      · obtain ⟨u, hu⟩ := (ih (by omega)).1 hj0; rw [hu] at hadj
        cases hgv : p.getVert (j + 1) with
        | inl u' => rw [hgv] at hadj; simp [bipartiteEdgeListGraph_def] at hadj
        | inr v' => exact ⟨fun h ↦ by omega, fun _ ↦ ⟨v', rfl⟩⟩
      · obtain ⟨v, hv'⟩ := (ih (by omega)).2 hj1; rw [hv'] at hadj
        cases hgv : p.getVert (j + 1) with
        | inl u' => exact ⟨fun _ ↦ ⟨u', rfl⟩, fun h ↦ by omega⟩
        | inr v' => rw [hgv] at hadj; simp [bipartiteEdgeListGraph_def] at hadj
  let f : Fin (k + 1) → Fin n := fun i ↦ ((hpv (2 * i.1) (by omega)).1 (by omega)).choose
  let g : Fin (k + 1) → Fin m := fun i ↦ ((hpv (2 * i.1 + 1) (by omega)).2 (by omega)).choose
  have hf_eq : ∀ i : Fin (k + 1), p.getVert (2 * i.1) = Sum.inl (f i) := fun i ↦
    ((hpv (2 * i.1) (by omega)).1 (by omega)).choose_spec
  have hg_eq : ∀ i : Fin (k + 1), p.getVert (2 * i.1 + 1) = Sum.inr (g i) := fun i ↦
    ((hpv (2 * i.1 + 1) (by omega)).2 (by omega)).choose_spec
  have hadj_fg : ∀ i : Fin (k + 1), (f i, g i) ∈ edges := fun i ↦ by
    have ha' := p.adj_getVert_succ (show 2 * i.1 < p.length by omega)
    rw [hf_eq i, hg_eq i, bipartiteEdgeListGraph_adj_inl_inr] at ha'; exact ha'
  have hstep : ∀ i : Fin k, mR[(g i.castSucc).1] = some (f i.succ) := fun i ↦ by
    have hi : 2 * i.1 + 1 < p.edges.length := by rw [p.length_edges, hlen]; omega
    have hed : p.edges[2 * i.1 + 1] = s(Sum.inr (g i.castSucc), Sum.inl (f i.succ)) := by
      rw [p.getElem_edges hi, show 2 * i.1 + 1 = 2 * i.castSucc.1 + 1 from rfl, hg_eq i.castSucc,
        show 2 * i.castSucc.1 + 1 + 1 = 2 * i.succ.1 by simp; omega, hf_eq i.succ]
    have hmem := (hp.2.2.2.2 (2 * i.1 + 1) hi).2 (by omega)
    rw [hed, mem_matchingOfMatchL_iff] at hmem
    obtain ⟨u', v', hu'v', hsym⟩ := hmem
    have hmr := (hv.1 u' v' hu'v').2
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · cases h1
    · cases Sum.inr.inj h1; cases Sum.inl.inj h2; exact hmr
  have hreach : ∀ i : Fin (k + 1), BipartiteReach edges mL mR i.1 (f i) := fun i ↦ by
    rcases i with ⟨iv, hiv⟩; induction iv with
    | zero =>
      refine BipartiteReach.zero _ ?_
      have hfree := hp.2.2.1
      rw [← p.getVert_zero, ← show p.getVert (2 * (0 : Fin (k + 1)).1) = p.getVert 0 from rfl,
        hf_eq 0, inl_mem_edgeMatchingVerts_matchingOfMatchL_iff] at hfree
      exact Option.not_isSome_iff_eq_none.mp hfree
    | succ iv ih =>
      have hne : f ⟨iv, by omega⟩ ≠ f ⟨iv + 1, hiv⟩ := fun heq ↦ by
        have hinj := hp.1.getVert_injOn (show 2 * iv ≤ p.length by omega)
          (show 2 * (iv + 1) ≤ p.length by omega)
          (by rw [show 2 * iv = 2 * (⟨iv, by omega⟩ : Fin (k + 1)).1 from rfl,
              show 2 * (iv + 1) = 2 * (⟨iv + 1, hiv⟩ : Fin (k + 1)).1 from rfl,
              hf_eq _, hf_eq _, heq])
        omega
      exact BipartiteReach.succ (g ⟨iv, by omega⟩) (ih (by omega)) (hadj_fg ⟨iv, by omega⟩)
        (hstep ⟨iv, by omega⟩) hne
  have hgl : mR[(g (Fin.last k)).1] = none := by
    have hfree := hp.2.2.2.1
    rw [← p.getVert_length, hlen, show 2 * k + 1 = 2 * (Fin.last k).1 + 1 by simp,
      hg_eq (Fin.last k), inr_mem_edgeMatchingVerts_matchingOfMatchL_iff hv] at hfree
    exact Option.not_isSome_iff_eq_none.mp hfree
  exact ⟨k, f, g, hlen, fun i ↦ ⟨hf_eq i, hg_eq i, hadj_fg i, hreach i⟩, hstep, hgl⟩

/-- Extract vertex chains `(f, g)` from an augmenting path starting on the left side. -/
lemma isAugmentingPath_bipartite_chains {n m : ℕ} {edges : List (Fin n × Fin m)}
    {mL : Vector (Option (Fin m)) n} {mR : Vector (Option (Fin n)) m}
    (hv : IsBipartiteMatchVec edges mL mR) {a b : Fin n ⊕ Fin m}
    {p : (bipartiteEdgeListGraph n m edges).Walk a b}
    (hp : (bipartiteEdgeListGraph n m edges).IsAugmentingPath (matchingOfMatchL mL) p)
    {u₀ : Fin n} (ha : a = Sum.inl u₀) :
    ∃ (k : ℕ) (f : Fin (k + 1) → Fin n) (g : Fin (k + 1) → Fin m),
      p.length = 2 * k + 1 ∧ (∀ i : Fin (k + 1), p.getVert (2 * i.1) = Sum.inl (f i) ∧
        p.getVert (2 * i.1 + 1) = Sum.inr (g i) ∧ (f i, g i) ∈ edges) ∧
      (∀ i : Fin k, mR[(g i.castSucc).1] = some (f i.succ)) ∧ mR[(g (Fin.last k)).1] = none := by
  obtain ⟨k, f, g, hlen, hfg, hstep, hgl⟩ := isAugmentingPath_bipartite_layered hv hp ha
  exact ⟨k, f, g, hlen, fun i ↦ ⟨(hfg i).1, (hfg i).2.1, (hfg i).2.2.1⟩, hstep, hgl⟩

theorem bfsPhase_spec {n m : ℕ} (edges : List (Fin n × Fin m))
    {adj : Vector (List (Fin m)) n} (hadj : ∀ u v, v ∈ adj[u.1] ↔ (u, v) ∈ edges)
    {mL : Vector (Option (Fin m)) n} {mR : Vector (Option (Fin n)) m}
    (hv : IsBipartiteMatchVec edges mL mR) :
    ((bfsPhase adj mL mR).1 = none →
      ¬ ∃ (a b : Fin n ⊕ Fin m) (p : (bipartiteEdgeListGraph n m edges).Walk a b),
        (bipartiteEdgeListGraph n m edges).IsAugmentingPath (matchingOfMatchL mL) p) ∧
    (∀ (t : ℕ) (distL : Vector (Option ℕ) n), (bfsPhase adj mL mR).1 = some (t, distL) →
      (bipartiteEdgeListGraph n m edges).minAugPathLen (matchingOfMatchL mL) =
        ((2 * t + 1 : ℕ) : ℕ∞) ∧
      (∀ u : Fin n, distL[u.1] = some 0 → mL[u.1] = none) ∧
      (∀ {a b : Fin n ⊕ Fin m} {p : (bipartiteEdgeListGraph n m edges).Walk a b} {u₀ : Fin n},
        a = Sum.inl u₀ →
        (bipartiteEdgeListGraph n m edges).IsAugmentingPath (matchingOfMatchL mL) p →
        p.length = 2 * t + 1 →
        ∀ i : Fin (t + 1),
          ∃ u : Fin n, p.getVert (2 * i.1) = Sum.inl u ∧ distL[u.1] = some i.1)) := by
  have hinit := bfsInitAux_spec mL (List.finRange n) (Vector.replicate n none) [] 0
    (List.nodup_finRange n) (fun u _ ↦ by simp) (by simp) List.nodup_nil (fun u h ↦ by simp at h)
  let init := bfsInitAux mL (List.finRange n) (Vector.replicate n none) [] 0
  have hloop := bfsLoop_spec edges adj hadj mL mR (n + 1) 0 init.2.1 init.1 init.2.2 hinit.2.1
    (fun x ↦ by rw [hinit.2.2.1 x, hinit.2.2.2.1 x])
    ⟨fun x k hk ↦ ⟨by have := hinit.2.2.2.2 x k hk; omega, by
      have hk0 := hinit.2.2.2.2 x k hk; subst hk0
      have hm := (hinit.2.2.2.1 x).mp hk
      exact .zero x (hm.elim (fun h ↦ by simp at h) And.right)⟩,
     fun x k hk ↦ by have := hinit.2.2.2.2 x (k + 1) hk; omega⟩
    (fun j x hj hx ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; cases hx with | zero _ h0 =>
      exact ⟨0, le_rfl, (hinit.2.2.2.1 x).mpr (Or.inr ⟨List.mem_finRange x, h0⟩)⟩)
    (by simp)
    (fun k hk hne ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil init.2.1 hne
      exact ⟨x, (hinit.2.2.2.1 x).mpr ((hinit.2.2.1 x).mp hx)⟩)
    (by omega)
  have hchain_reach : ∀ {k : ℕ} {f : Fin (k + 1) → Fin n} {g : Fin (k + 1) → Fin m}
      (hadj : ∀ i : Fin (k + 1), (f i, g i) ∈ edges)
      (hstep : ∀ i : Fin k, mR[(g i.castSucc).1] = some (f i.succ))
      {i₀ : ℕ} (hi₀ : i₀ ≤ k) {d₀ : ℕ},
      BipartiteReach edges mL mR d₀ (f ⟨i₀, by omega⟩) →
      ∃ j ≤ d₀ + (k - i₀), BipartiteReach edges mL mR j (f (Fin.last k)) := by
    intro k f g hadj hstep i₀ hi₀ d₀ hr0
    suffices ∀ r : ℕ, ∀ hr : i₀ + r ≤ k,
        ∃ j ≤ d₀ + r, BipartiteReach edges mL mR j (f ⟨i₀ + r, by omega⟩) by
      obtain ⟨j, hj, hr'⟩ := this (k - i₀) (by omega)
      refine ⟨j, hj, ?_⟩
      convert hr' using 2; exact Fin.ext (by simp; omega)
    intro r; induction r with
    | zero => intro _; exact ⟨d₀, le_rfl, hr0⟩
    | succ r ih =>
      intro hr
      obtain ⟨j, hj, hr'⟩ := ih (by omega)
      by_cases heq : f ⟨i₀ + r, by omega⟩ = f ⟨i₀ + r + 1, by omega⟩
      · exact ⟨j, by omega, heq ▸ hr'⟩
      · exact ⟨j + 1, by omega, BipartiteReach.succ (g ⟨i₀ + r, by omega⟩) hr'
          (hadj ⟨i₀ + r, by omega⟩) (hstep ⟨i₀ + r, by omega⟩) heq⟩
  have hpar : ∀ {a b : Fin n ⊕ Fin m} (p : (bipartiteEdgeListGraph n m edges).Walk a b),
      (p.length % 2 = 0 → (a.isLeft ↔ b.isLeft)) ∧
        (p.length % 2 = 1 → (a.isLeft ↔ ¬ b.isLeft)) := by
    intro a b p; induction p with
    | nil => simp
    | @cons u v w hadj q ih =>
      rcases u with u | v' <;> rcases v with u' | v''
      · simp [bipartiteEdgeListGraph_def] at hadj
      · simp only [Walk.length_cons, Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true,
          true_iff, false_iff, Bool.not_eq_true] at ih ⊢
        exact ⟨fun h ↦ by have := ih.2 (by omega); simpa using this,
          fun h ↦ by have := ih.1 (by omega); simpa using this⟩
      · simp only [Walk.length_cons, Sum.isLeft_inr, Sum.isLeft_inl, Bool.false_eq_true,
          false_iff, Bool.not_eq_true, true_iff] at ih ⊢
        exact ⟨fun h ↦ by have := ih.2 (by omega); simpa using this,
          fun h ↦ by have := ih.1 (by omega); simpa using this⟩
      · simp [bipartiteEdgeListGraph_def] at hadj
  constructor
  · intro hnone ⟨a, b, p, hp⟩
    rcases a with u₀ | v₀
    · obtain ⟨k, f, g, _, hfg, _, hgl⟩ := isAugmentingPath_bipartite_layered hv hp rfl
      exact hloop.1 hnone ⟨k, f (Fin.last k), g (Fin.last k), (hfg (Fin.last k)).2.2.2,
        (hfg (Fin.last k)).2.2.1, hgl⟩
    · have hrev := hp.reverse
      rcases b with u₀ | v₀'
      · obtain ⟨k, f, g, _, hfg, _, hgl⟩ := isAugmentingPath_bipartite_layered hv hrev rfl
        exact hloop.1 hnone ⟨k, f (Fin.last k), g (Fin.last k), (hfg (Fin.last k)).2.2.2,
          (hfg (Fin.last k)).2.2.1, hgl⟩
      · have hbad := (hpar p).2 (Nat.odd_iff.mp hp.odd_length)
        simp at hbad
  · intro t distL hsome
    obtain ⟨hs, ⟨u_t, v_t, hut, huvt, hmrt⟩, hno, hcomp⟩ := hloop.2 t distL hsome
    have hzero : ∀ u : Fin n, distL[u.1] = some 0 → mL[u.1] = none := fun u hu ↦ by
      cases (hs.1 u 0 hu).2 with | zero _ h0 => exact h0
    have hchain_of_dist : ∀ (k : ℕ) (u : Fin n), distL[u.1] = some k →
        ∃ (f : Fin (k + 1) → Fin n) (g : Fin k → Fin m),
          f (Fin.last k) = u ∧ (∀ i : Fin (k + 1), distL[(f i).1] = some i.1) ∧
          (∀ i : Fin k, (f i.castSucc, g i) ∈ edges ∧ mR[(g i).1] = some (f i.succ)) := by
      intro k; induction k with
      | zero =>
        intro u hu
        exact ⟨fun _ ↦ u, Fin.elim0, rfl, fun i ↦ by fin_cases i; exact hu, fun i ↦ i.elim0⟩
      | succ k ih =>
        intro u hu
        obtain ⟨u', v', hu', huv', hmv'⟩ := hs.2 u k hu
        obtain ⟨f', g', hfl, hfd, hfg⟩ := ih u' hu'
        refine ⟨Fin.snoc f' u, Fin.snoc g' v', by simp, fun i ↦ ?_, fun i ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [hu]
          · simpa [Fin.snoc_castSucc] using hfd j
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.succ_last, Fin.snoc_last]
            rw [show (Fin.castSucc (Fin.last k) : Fin (k + 2)) =
              (Fin.last k).castSucc from rfl, Fin.snoc_castSucc, hfl]
            exact ⟨huv', hmv'⟩
          · have h2 : (j.castSucc.succ : Fin (k + 2)) = (j.succ : Fin (k + 1)).castSucc := rfl
            simp only [h2, Fin.snoc_castSucc]; exact hfg j
    obtain ⟨f₀, g₀, hfl₀, hfd₀, hfg₀⟩ := hchain_of_dist t u_t hut
    let g₁ : Fin (t + 1) → Fin m := Fin.snoc g₀ v_t
    have hadj₁ : ∀ i : Fin (t + 1), (f₀ i, g₁ i) ∈ edges := fun i ↦
      Fin.lastCases (by simpa [g₁, hfl₀] using huvt)
        (fun j ↦ by simpa [g₁, Fin.snoc_castSucc] using (hfg₀ j).1) i
    have hstep₁ : ∀ i : Fin t, mR[(g₁ i.castSucc).1] = some (f₀ i.succ) := fun i ↦ by
      simpa [g₁, Fin.snoc_castSucc] using (hfg₀ i).2
    have hinj₁ : Function.Injective f₀ := fun i₁ i₂ heq ↦ Fin.ext <| by
      have hm := congrArg (fun u : Fin n ↦ distL[u.1]) heq
      rw [hfd₀ i₁, hfd₀ i₂] at hm
      exact Option.some.inj hm
    have hp₀ := buildAltWalk_isAugmentingPath hv t f₀ g₁ hadj₁
      (hzero (f₀ 0) (by simpa using hfd₀ 0)) (by simpa [g₁] using hmrt) hstep₁ hinj₁
    have hlen₀ := buildAltWalk_length edges t f₀ g₁ hadj₁
      fun i ↦ (bipartiteEdgeListGraph_adj_inr_inl n m edges _ _).mpr
        (hv.1 (f₀ i.succ) (g₁ i.castSucc) (hv.2 (g₁ i.castSucc) (f₀ i.succ) (hstep₁ i))).1
    have hmin : ∀ (a b : Fin n ⊕ Fin m) (p : (bipartiteEdgeListGraph n m edges).Walk a b),
        (bipartiteEdgeListGraph n m edges).IsAugmentingPath (matchingOfMatchL mL) p →
        2 * t + 1 ≤ p.length := fun a b p hp ↦ by
      rcases a with u₀ | v₀
      · obtain ⟨k, f, g, hlen, hfg, _, hgl⟩ := isAugmentingPath_bipartite_layered hv hp rfl
        have hk_ge : ¬ (k < t) := fun hlt ↦ hno ⟨k, hlt, f (Fin.last k), g (Fin.last k),
          (hfg (Fin.last k)).2.2.2, (hfg (Fin.last k)).2.2.1, hgl⟩
        omega
      · rcases b with u₀ | v₀'
        · have hrev := hp.reverse
          obtain ⟨k, f, g, hlen, hfg, _, hgl⟩ := isAugmentingPath_bipartite_layered hv hrev rfl
          have hk_ge : ¬ (k < t) := fun hlt ↦ hno ⟨k, hlt, f (Fin.last k), g (Fin.last k),
            (hfg (Fin.last k)).2.2.2, (hfg (Fin.last k)).2.2.1, hgl⟩
          rw [Walk.length_reverse] at hlen; omega
        · have hbad := (hpar p).2 (Nat.odd_iff.mp hp.odd_length); simp at hbad
    refine ⟨(minAugPathLen_eq_natCast_iff).mpr ⟨⟨_, _, _, hp₀, hlen₀⟩, hmin⟩, hzero, ?_⟩
    intro a b p u₀ ha hp hlen i
    obtain ⟨k, f, g, hk, hfg, hstep, hgl⟩ := isAugmentingPath_bipartite_layered hv hp ha
    have hkt : k = t := by omega
    subst hkt
    obtain ⟨dᵢ, hdᵢ_le, hdu⟩ := hcomp i.1 (f i) (Nat.le_of_lt_succ i.2) (hfg i).2.2.2
    have hdᵢ_eq : dᵢ = i.1 := by_contra fun hne ↦ by
      have hlt : dᵢ < i.1 := by omega
      obtain ⟨j, hj, hrj⟩ := hchain_reach (fun j ↦ (hfg j).2.2.1) hstep (Nat.le_of_lt_succ i.2)
        (hs.1 (f i) dᵢ hdu).2
      exact hno ⟨j, by omega, f (Fin.last k), g (Fin.last k), hrj, (hfg (Fin.last k)).2.2.1, hgl⟩
    exact ⟨f i, (hfg i).1, hdᵢ_eq ▸ hdu⟩

end ConstructiveBipartiteHopcroftKarp
end SimpleGraph
