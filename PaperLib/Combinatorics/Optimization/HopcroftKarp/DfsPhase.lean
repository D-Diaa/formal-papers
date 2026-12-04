/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Optimization.HopcroftKarp.BfsPhase

/-!
# Constructive Bipartite DFS Augmentation Phase for Hopcroft–Karp

Provides the single-visit depth-first extraction phase (`dfsScan`, `dfsVertex`, `dfsLoop`,
`dfsPhase`), its linear-time potential bound (`dfsPhase_ops_le`), and its exact maximal
vertex-disjoint shortest-augmenting-path specification (`dfsPhase_spec`) under standard Lean
axioms.

## Main declarations

- `SimpleGraph.dfsScan`, `SimpleGraph.dfsVertex`, `SimpleGraph.dfsLoop`, `SimpleGraph.dfsPhase`.
- `SimpleGraph.dfsPhase_ops_le`, `SimpleGraph.dfsPhase_spec`.
-/

@[expose] public section

namespace SimpleGraph

open Finset

section ConstructiveBipartiteHopcroftKarp

/-- Scan adjacency list `vs` of `u` in DFS phase to extract a layered augmenting suffix. -/
def dfsScan {n m : ℕ} (mR0 : Vector (Option (Fin n)) m) (u : Fin n) (isLast : Bool)
    (go : Fin n → Vector (Option ℕ) n → Vector (Option (Fin m)) n →
      Vector (Option (Fin n)) m → ℕ →
      Bool × Vector (Option ℕ) n × Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ) :
    List (Fin m) → Vector (Option ℕ) n → Vector (Option (Fin m)) n →
      Vector (Option (Fin n)) m → ℕ →
    Bool × Vector (Option ℕ) n × Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ
  | [], distL, mL, mR, ops => (false, distL, mL, mR, ops)
  | v :: vs, distL, mL, mR, ops =>
      if isLast then
        match mR[v.1] with
        | none => (true, distL, mL.set u.1 (some v), mR.set v.1 (some u), ops + 2)
        | some _ => dfsScan mR0 u isLast go vs distL mL mR (ops + 1)
      else
        match mR0[v.1] with
        | none => dfsScan mR0 u isLast go vs distL mL mR (ops + 1)
        | some u' =>
            let (ok, distL1, mL1, mR1, ops1) := go u' distL mL mR ops
            if ok then (true, distL1, mL1.set u.1 (some v), mR1.set v.1 (some u), ops1 + 1)
            else dfsScan mR0 u isLast go vs distL1 mL1 mR1 ops1

/-- Single-visit DFS from `u` at remaining depth `rem` (`k = t - rem`). -/
def dfsVertex {n m : ℕ} (adj : Vector (List (Fin m)) n) (mR0 : Vector (Option (Fin n)) m)
    (t : ℕ) : ℕ → Fin n → Vector (Option ℕ) n → Vector (Option (Fin m)) n →
    Vector (Option (Fin n)) m → ℕ →
    Bool × Vector (Option ℕ) n × Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ
  | rem, u, distL, mL, mR, ops =>
      if distL[u.1] != some (t - rem) then (false, distL, mL, mR, ops + 1)
      else
        let distL' := distL.set u.1 none
        match rem with
        | 0 => dfsScan mR0 u true (fun _ d l r o ↦ (false, d, l, r, o))
            adj[u.1] distL' mL mR (ops + 1)
        | rem' + 1 =>
            dfsScan mR0 u false (dfsVertex adj mR0 t rem') adj[u.1] distL' mL mR (ops + 1)

/-- Iterate `dfsVertex` over left vertices `us` at depth `0` (remaining depth `t`). -/
def dfsLoop {n m : ℕ} (adj : Vector (List (Fin m)) n) (mR0 : Vector (Option (Fin n)) m)
    (t : ℕ) : List (Fin n) → Vector (Option ℕ) n → Vector (Option (Fin m)) n →
    Vector (Option (Fin n)) m → ℕ →
    Vector (Option ℕ) n × Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ
  | [], distL, mL, mR, ops => (distL, mL, mR, ops)
  | u :: us, distL, mL, mR, ops =>
      let (_, distL1, mL1, mR1, ops1) := dfsVertex adj mR0 t t u distL mL mR ops
      dfsLoop adj mR0 t us distL1 mL1 mR1 ops1

/-- Run the DFS phase starting from BFS layers `(t, distL)` to augment a maximal shortest family. -/
def dfsPhase {n m : ℕ} (adj : Vector (List (Fin m)) n) (t : ℕ)
    (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
    (mR : Vector (Option (Fin n)) m) :
    Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ :=
  let (_, mL1, mR1, ops1) := dfsLoop adj mR t (List.finRange n) distL mL mR 0
  (mL1, mR1, ops1)

/-- Base case of `SimpleGraph.dfsScan` on an empty neighbor list. -/
@[simp] theorem dfsScan_nil {n m : ℕ} (mR0 : Vector (Option (Fin n)) m) (u : Fin n)
    (isLast : Bool) (go : Fin n → Vector (Option ℕ) n → Vector (Option (Fin m)) n →
      Vector (Option (Fin n)) m → ℕ →
      Bool × Vector (Option ℕ) n × Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ)
    (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
    (mR : Vector (Option (Fin n)) m) (ops : ℕ) :
    dfsScan mR0 u isLast go [] distL mL mR ops = (false, distL, mL, mR, ops) := rfl

/-- Base case of `SimpleGraph.dfsLoop` on an empty vertex list. -/
@[simp] theorem dfsLoop_nil {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (mR0 : Vector (Option (Fin n)) m) (t : ℕ) (distL : Vector (Option ℕ) n)
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m) (ops : ℕ) :
    dfsLoop adj mR0 t [] distL mL mR ops = (distL, mL, mR, ops) := rfl

private lemma vector_getElem_set_fin {α : Type*} {n : ℕ} (v : Vector α n) (i j : Fin n) (x : α) :
    (v.set i.1 x)[j.1] = if i = j then x else v[j.1] := by
  rw [Vector.getElem_set]; by_cases h : i = j
  · subst h; simp
  · have hne : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq)
    simp [h, hne]

private def dfsPot {n m : ℕ} (adj : Vector (List (Fin m)) n) (distL : Vector (Option ℕ) n) : ℕ :=
  ∑ u : Fin n, if distL[u.1].isSome then adj[u.1].length + 3 else 0

private lemma sum_if_set_isSome {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (distL : Vector (Option ℕ) n) (u : Fin n) (h : distL[u.1].isSome) :
    dfsPot adj (distL.set u.1 none) + (adj[u.1].length + 3) = dfsPot adj distL := by
  have hcongr : ∑ x ∈ Finset.univ.erase u,
      (if (distL.set u.1 none)[x.1].isSome then adj[x.1].length + 3 else 0) =
      ∑ x ∈ Finset.univ.erase u,
        (if distL[x.1].isSome then adj[x.1].length + 3 else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [vector_getElem_set_fin]
      simp [show u ≠ x from fun h' ↦ (Finset.mem_erase.mp hx).1 h'.symm]
  simp only [dfsPot]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _
      (fun x : Fin n ↦ if distL[x.1].isSome then adj[x.1].length + 3 else 0) (Finset.mem_univ u),
    hcongr, vector_getElem_set_fin]
  simp [h]; omega

private lemma dfsScan_pot {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (mR0 : Vector (Option (Fin n)) m) (u : Fin n) (isLast : Bool)
    (go : Fin n → Vector (Option ℕ) n → Vector (Option (Fin m)) n →
      Vector (Option (Fin n)) m → ℕ →
      Bool × Vector (Option ℕ) n × Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ)
    (hgo : ∀ u' d l r o,
      (go u' d l r o).2.2.2.2 + dfsPot adj (go u' d l r o).2.1 ≤ o + 1 + dfsPot adj d) :
    ∀ (vs : List (Fin m)) (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
      (mR : Vector (Option (Fin n)) m) (ops : ℕ),
      (dfsScan mR0 u isLast go vs distL mL mR ops).2.2.2.2 +
        dfsPot adj (dfsScan mR0 u isLast go vs distL mL mR ops).2.1 ≤
        ops + vs.length + 1 + dfsPot adj distL
  | [], distL, mL, mR, ops => by dsimp only [dfsScan]; rw [List.length_nil]; omega
  | v :: vs, distL, mL, mR, ops => by
    dsimp only [dfsScan]; simp only [List.length_cons]
    split_ifs with hlast
    · cases hm : mR[v.1] with
      | none => dsimp only; omega
      | some _ =>
        exact le_trans (dfsScan_pot adj mR0 u isLast go hgo vs distL mL mR (ops + 1)) (by omega)
    · cases hm0 : mR0[v.1] with
      | none =>
        exact le_trans (dfsScan_pot adj mR0 u isLast go hgo vs distL mL mR (ops + 1)) (by omega)
      | some u' =>
        have hg := hgo u' distL mL mR ops
        rcases hgo_res : go u' distL mL mR ops with ⟨ok, d1, l1, r1, o1⟩
        rw [hgo_res] at hg; dsimp only at hg
        dsimp only; rw [hgo_res]; dsimp only
        cases ok
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := dfsScan_pot adj mR0 u isLast go hgo vs d1 l1 r1 o1
          omega
        · simp only [↓reduceIte]; omega

private lemma dfsVertex_pot {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (mR0 : Vector (Option (Fin n)) m) (t : ℕ) :
    ∀ (rem : ℕ) (u : Fin n) (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
      (mR : Vector (Option (Fin n)) m) (ops : ℕ),
      (dfsVertex adj mR0 t rem u distL mL mR ops).2.2.2.2 +
        dfsPot adj (dfsVertex adj mR0 t rem u distL mL mR ops).2.1 ≤ ops + 1 + dfsPot adj distL
  | rem, u, distL, mL, mR, ops => by
    unfold dfsVertex; split_ifs with hne
    · dsimp only; omega
    · have hu_eq : distL[u.1] = some (t - rem) := by simpa [bne_iff_ne] using hne
      have husom : distL[u.1].isSome := by simp [hu_eq]
      have hdrop := sum_if_set_isSome adj distL u husom
      cases rem with
      | zero =>
        have hs := dfsScan_pot adj mR0 u true (fun _ d l r o ↦ (false, d, l, r, o))
          (fun _ d _ _ o ↦ by dsimp only; omega) adj[u.1] (distL.set u.1 none) mL mR (ops + 1)
        exact le_trans hs (by omega)
      | succ rem' =>
        have hs := dfsScan_pot adj mR0 u false (dfsVertex adj mR0 t rem')
          (dfsVertex_pot adj mR0 t rem') adj[u.1] (distL.set u.1 none) mL mR (ops + 1)
        exact le_trans hs (by omega)

private lemma dfsLoop_pot {n m : ℕ} (adj : Vector (List (Fin m)) n)
    (mR0 : Vector (Option (Fin n)) m) (t : ℕ) :
    ∀ (us : List (Fin n)) (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
      (mR : Vector (Option (Fin n)) m) (ops : ℕ),
      (dfsLoop adj mR0 t us distL mL mR ops).2.2.2 +
        dfsPot adj (dfsLoop adj mR0 t us distL mL mR ops).1 ≤
        ops + us.length + dfsPot adj distL
  | [], distL, mL, mR, ops => by dsimp only [dfsLoop]; simp
  | u :: us, distL, mL, mR, ops => by
    dsimp only [dfsLoop]
    have hv := dfsVertex_pot adj mR0 t t u distL mL mR ops
    have ih := dfsLoop_pot adj mR0 t us (dfsVertex adj mR0 t t u distL mL mR ops).2.1
      (dfsVertex adj mR0 t t u distL mL mR ops).2.2.1
      (dfsVertex adj mR0 t t u distL mL mR ops).2.2.2.1
      (dfsVertex adj mR0 t t u distL mL mR ops).2.2.2.2
    simp only [List.length_cons]; exact le_trans ih (by omega)

/-- **Linear-time operation bound for `SimpleGraph.dfsPhase`:** when the adjacency lists sum to
`edges.length`, the constructive DFS phase runs in at most `4 * n + edges.length` operations. -/
theorem dfsPhase_ops_le {n m : ℕ} {edges : List (Fin n × Fin m)}
    {adj : Vector (List (Fin m)) n} (hadj : (∑ u : Fin n, adj[u.1].length) = edges.length)
    (t : ℕ) (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
    (mR : Vector (Option (Fin n)) m) :
    (dfsPhase adj t distL mL mR).2.2 ≤ 4 * n + edges.length := by
  have hpot : dfsPot adj distL ≤ 3 * n + edges.length := by
    calc dfsPot adj distL
        ≤ ∑ u : Fin n, (adj[u.1].length + 3) :=
          Finset.sum_le_sum fun u _ ↦ by split_ifs <;> omega
      _ = (∑ u : Fin n, adj[u.1].length) + 3 * n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]
      _ = 3 * n + edges.length := by rw [hadj, Nat.add_comm]
  have hloop := dfsLoop_pot adj mR t (List.finRange n) distL mL mR 0
  rw [List.length_finRange] at hloop
  rcases hloop_res : dfsLoop adj mR t (List.finRange n) distL mL mR 0 with ⟨d1, l1, r1, o1⟩
  dsimp only [dfsPhase]; rw [hloop_res] at hloop ⊢; dsimp only at hloop ⊢; omega

private def GoodSuffix {n m : ℕ} (edges : List (Fin n × Fin m))
    (mR0 : Vector (Option (Fin n)) m) (t : ℕ) (distL : Vector (Option ℕ) n)
    (mR : Vector (Option (Fin n)) m) (k : ℕ) (u : Fin n) : Prop :=
  ∃ (f : Fin (t - k + 1) → Fin n) (g : Fin (t - k + 1) → Fin m),
    f 0 = u ∧
    (∀ i : Fin (t - k + 1), (0 < i.1 → distL[(f i).1] = some (k + i.1)) ∧ (f i, g i) ∈ edges) ∧
    (∀ i : Fin (t - k), mR0[(g i.castSucc).1] = some (f i.succ)) ∧
    mR[(g (Fin.last (t - k))).1] = none

private lemma GoodSuffix.mono {n m : ℕ} {edges : List (Fin n × Fin m)}
    {mR0 : Vector (Option (Fin n)) m} {t : ℕ} {distL distL' : Vector (Option ℕ) n}
    {mR mR' : Vector (Option (Fin n)) m} {k : ℕ} {u : Fin n}
    (hd : ∀ (x : Fin n) (d : ℕ), distL'[x.1] = some d → distL[x.1] = some d)
    (hr : ∀ v : Fin m, mR'[v.1] = none → mR[v.1] = none)
    (hg : GoodSuffix edges mR0 t distL' mR' k u) :
    GoodSuffix edges mR0 t distL mR k u := by
  obtain ⟨f, g, h0, hfg, hstep, hgl⟩ := hg
  exact ⟨f, g, h0, fun i ↦ ⟨fun hi ↦ hd (f i) (k + i.1) ((hfg i).1 hi), (hfg i).2⟩,
    hstep, hr _ hgl⟩

private def DfsDistInv {n m : ℕ} (edges : List (Fin n × Fin m)) (t : ℕ)
    (distL0 : Vector (Option ℕ) n) (mR0 : Vector (Option (Fin n)) m)
    (distL : Vector (Option ℕ) n) (mR : Vector (Option (Fin n)) m) (used : Finset (Fin n)) : Prop :=
  (∀ x ∈ used, distL[x.1] = none) ∧
    (∀ (x : Fin n) (d : ℕ), distL[x.1] = some d → distL0[x.1] = some d) ∧
    (∀ v : Fin m, mR0[v.1] ≠ none → mR[v.1] ≠ none) ∧
    (∀ (x : Fin n) (d : ℕ), distL0[x.1] = some d → d ≤ t → distL[x.1] = none →
      x ∈ used ∨ ¬ GoodSuffix edges mR0 t distL mR d x)

private def DfsGoPost {n m : ℕ} (edges : List (Fin n × Fin m)) (t : ℕ)
    (distL0 : Vector (Option ℕ) n) (mR0 : Vector (Option (Fin n)) m) (rem : ℕ) (u : Fin n)
    (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
    (mR : Vector (Option (Fin n)) m) (used : Finset (Fin n))
    (res : Bool × Vector (Option ℕ) n × Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ) :
    Prop :=
  let (ok, distL', mL', mR', _) := res
  (∀ (x : Fin n) (d : ℕ), distL'[x.1] = some d → distL[x.1] = some d) ∧
    (∀ v : Fin m, mR'[v.1] = none → mR[v.1] = none) ∧
    (ok = false → mL' = mL ∧ mR' = mR ∧
      distL'[u.1] ≠ some (t - rem) ∧ DfsDistInv edges t distL0 mR0 distL' mR' used) ∧
    (ok = true → ∃ (f : Fin (rem + 1) → Fin n) (g : Fin (rem + 1) → Fin m),
      f 0 = u ∧ (∀ i : Fin (rem + 1), distL[(f i).1] = some (t - rem + i.1) ∧
        distL'[(f i).1] = none ∧ (f i, g i) ∈ edges) ∧
      (∀ i : Fin rem, mR0[(g i.castSucc).1] = some (f i.succ)) ∧
      mR[(g (Fin.last rem)).1] = none ∧
      (∀ x : Fin n, (∀ i, x ≠ f i) → mL'[x.1] = mL[x.1]) ∧
      (∀ i : Fin (rem + 1), mL'[(f i).1] = some (g i)) ∧
      (∀ y : Fin m, (∀ i, y ≠ g i) → mR'[y.1] = mR[y.1]) ∧
      (∀ i : Fin (rem + 1), mR'[(g i).1] = some (f i)) ∧
      DfsDistInv edges t distL0 mR0 distL' mR' (used ∪ Finset.univ.image f))

private lemma dfsScan_spec {n m : ℕ} (edges : List (Fin n × Fin m))
    (t : ℕ) (distL0 : Vector (Option ℕ) n) (mR0 : Vector (Option (Fin n)) m)
    (rem : ℕ) (hrem : rem ≤ t) (u : Fin n)
    (go : Fin n → Vector (Option ℕ) n → Vector (Option (Fin m)) n →
      Vector (Option (Fin n)) m → ℕ →
      Bool × Vector (Option ℕ) n × Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ)
    (hgo : ∀ (u' : Fin n) (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
      (mR : Vector (Option (Fin n)) m) (ops : ℕ) (used : Finset (Fin n)),
      DfsDistInv edges t distL0 mR0 distL mR used →
      ∀ (rem' : ℕ), rem = rem' + 1 →
      DfsGoPost edges t distL0 mR0 rem' u' distL mL mR used (go u' distL mL mR ops)) :
    ∀ (vs : List (Fin m)) (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
      (mR : Vector (Option (Fin n)) m) (ops : ℕ) (used : Finset (Fin n)),
      (∀ v ∈ vs, (u, v) ∈ edges) → distL0[u.1] = some (t - rem) → distL[u.1] = none →
      DfsDistInv edges t distL0 mR0 distL mR used →
      let res := dfsScan mR0 u (rem == 0) go vs distL mL mR ops
      (∀ (x : Fin n) (d : ℕ), res.2.1[x.1] = some d → distL[x.1] = some d) ∧
        (∀ v : Fin m, res.2.2.2.1[v.1] = none → mR[v.1] = none) ∧
        (res.1 = false → res.2.2.1 = mL ∧ res.2.2.2.1 = mR ∧
          DfsDistInv edges t distL0 mR0 res.2.1 res.2.2.2.1 used ∧
          ¬ ∃ (f : Fin (rem + 1) → Fin n) (g : Fin (rem + 1) → Fin m),
            f 0 = u ∧ g 0 ∈ vs ∧
            (∀ i : Fin (rem + 1), (0 < i.1 → res.2.1[(f i).1] = some (t - rem + i.1)) ∧
              (f i, g i) ∈ edges) ∧
            (∀ i : Fin rem, mR0[(g i.castSucc).1] = some (f i.succ)) ∧
            res.2.2.2.1[(g (Fin.last rem)).1] = none) ∧
        (res.1 = true → ∃ (f : Fin (rem + 1) → Fin n) (g : Fin (rem + 1) → Fin m),
          f 0 = u ∧ (∀ i : Fin (rem + 1),
            (0 < i.1 → distL[(f i).1] = some (t - rem + i.1)) ∧
            res.2.1[(f i).1] = none ∧ (f i, g i) ∈ edges) ∧
          (∀ i : Fin rem, mR0[(g i.castSucc).1] = some (f i.succ)) ∧
          mR[(g (Fin.last rem)).1] = none ∧
          (∀ x : Fin n, (∀ i, x ≠ f i) → res.2.2.1[x.1] = mL[x.1]) ∧
          (∀ i : Fin (rem + 1), res.2.2.1[(f i).1] = some (g i)) ∧
          (∀ y : Fin m, (∀ i, y ≠ g i) → res.2.2.2.1[y.1] = mR[y.1]) ∧
          (∀ i : Fin (rem + 1), res.2.2.2.1[(g i).1] = some (f i)) ∧
          DfsDistInv edges t distL0 mR0 res.2.1 res.2.2.2.1 (used ∪ Finset.univ.image f))
  | [], distL, mL, mR, ops, used, _, _, _, hinv => by
    dsimp only [dfsScan]
    refine ⟨fun _ _ h ↦ h, fun _ h ↦ h, fun _ ↦ ⟨rfl, rfl, hinv, fun ⟨_, g, _, hg0, _⟩ ↦ by
      simp at hg0⟩, fun h ↦ by cases h⟩
  | v :: vs, distL, mL, mR, ops, used, hvs, hu0, hun, hinv => by
    have huv : (u, v) ∈ edges := hvs v List.mem_cons_self
    have hvs' : ∀ w ∈ vs, (u, w) ∈ edges := fun w hw ↦ hvs w (List.mem_cons_of_mem _ hw)
    cases rem with
    | zero =>
      dsimp only [dfsScan]; simp only [beq_self_eq_true, ↓reduceIte]
      cases hm : mR[v.1] with
      | none =>
        dsimp only
        refine ⟨fun _ _ h ↦ h, fun w hw ↦ ?_, fun h ↦ by simp at h, fun _ ↦ ?_⟩
        · rw [vector_getElem_set_fin] at hw; split_ifs at hw; simp_all
        · refine ⟨fun _ ↦ u, fun _ ↦ v, rfl, fun i ↦ ⟨fun hi ↦ by omega, hun, huv⟩,
            fun i ↦ i.elim0, hm, fun x hx ↦ ?_, fun i ↦ ?_, fun y hy ↦ ?_, fun i ↦ ?_, ?_⟩
          · rw [vector_getElem_set_fin]; simp [Ne.symm (hx 0)]
          · rw [vector_getElem_set_fin]; simp
          · rw [vector_getElem_set_fin]; simp [Ne.symm (hy 0)]
          · rw [vector_getElem_set_fin]; simp
          · refine ⟨fun x hx ↦ ?_, hinv.2.1, fun w hw ↦ ?_, fun x d hd0 hdt hx ↦ ?_⟩
            · rcases Finset.mem_union.mp hx with hx1 | hx2
              · exact hinv.1 x hx1
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx2; exact hun
            · rw [vector_getElem_set_fin]; split_ifs with hvw
              · simp
              · exact hinv.2.2.1 w hw
            · have hgs := (hinv.2.2.2 x d hd0 hdt hx).imp_left
                (Finset.mem_union_left (Finset.univ.image fun _ : Fin 1 ↦ u))
              exact hgs.imp_right fun hno hg ↦ hno (hg.mono (fun _ _ h ↦ h) fun w hw ↦ by
                rw [vector_getElem_set_fin] at hw; split_ifs at hw; simp_all)
      | some _ =>
        dsimp only
        have ih := dfsScan_spec edges t distL0 mR0 0 hrem u go hgo vs distL mL mR (ops + 1) used
          hvs' hu0 hun hinv
        refine ⟨ih.1, ih.2.1, fun h ↦ ?_, ih.2.2.2⟩
        obtain ⟨hl, hr, hinv', hno⟩ := ih.2.2.1 h
        refine ⟨hl, hr, hinv', fun ⟨f, g, hf0, hg0, hfg, hst, hgl⟩ ↦ ?_⟩
        rcases List.mem_cons.mp hg0 with hgv | hgvs
        · have heq : g (Fin.last 0) = v := by simpa using hgv
          have hgl' : (dfsScan mR0 u true go vs distL mL mR (ops + 1)).2.2.2.1[v.1] = none :=
            (congrArg (fun w : Fin m ↦ _[w.1]) heq).symm.trans hgl
          simp only [beq_self_eq_true] at hr
          rw [hr, hm] at hgl'; cases hgl'
        · exact hno ⟨f, g, hf0, hgvs, hfg, hst, hgl⟩
    | succ rem' =>
      dsimp only [dfsScan]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
        beq_iff_eq, ↓reduceIte]
      cases hm0 : mR0[v.1] with
      | none =>
        dsimp only
        have ih := dfsScan_spec edges t distL0 mR0 (rem' + 1) hrem u go hgo vs distL mL mR
          (ops + 1) used hvs' hu0 hun hinv
        refine ⟨ih.1, ih.2.1, fun h ↦ ?_, ih.2.2.2⟩
        obtain ⟨hl, hr, hinv', hno⟩ := ih.2.2.1 h
        refine ⟨hl, hr, hinv', fun ⟨f, g, hf0, hg0, hfg, hst, hgl⟩ ↦ ?_⟩
        rcases List.mem_cons.mp hg0 with hgv | hgvs
        · have heq : g (0 : Fin (rem' + 1)).castSucc = v := by simpa using hgv
          have hm0' : mR0[v.1] = some (f (0 : Fin (rem' + 1)).succ) :=
            (congrArg (fun w : Fin m ↦ mR0[w.1]) heq).symm.trans (hst 0)
          rw [hm0] at hm0'; cases hm0'
        · exact hno ⟨f, g, hf0, hgvs, hfg, hst, hgl⟩
      | some u' =>
        have hg := hgo u' distL mL mR ops used hinv rem' rfl
        have hun' : (go u' distL mL mR ops).2.1[u.1] = none := by
          by_contra hne
          obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
          have := hg.1 u d hd; rw [hun] at this; cases this
        dsimp only
        split_ifs with hok
        · obtain ⟨f', g', hf0', hfg', hst', hgl', hmlo, hmli, hmro, hmri, hinv'⟩ := hg.2.2.2 hok
          have hu_ne_f : ∀ i : Fin (rem' + 1), u ≠ f' i := fun i heq ↦ by
            have h1 := (hfg' i).1
            have hm := congrArg (fun x : Fin n ↦ distL[x.1]) heq
            rw [hun, h1] at hm; cases hm
          have hv_ne_g : ∀ i : Fin (rem' + 1), v ≠ g' i := fun i heq ↦ by
            by_cases hil : i.1 < rem'
            · have hs := hst' ⟨i.1, hil⟩
              have hgi : g' (⟨i.1, hil⟩ : Fin rem').castSucc = g' i := congrArg g' (Fin.ext rfl)
              have hm := congrArg (fun w : Fin m ↦ mR0[w.1]) (heq.trans hgi.symm)
              rw [hm0, hs] at hm
              have hu'eq : u' = f' (⟨i.1, hil⟩ : Fin rem').succ := Option.some.inj hm
              have h1 := (hfg' (⟨i.1, hil⟩ : Fin rem').succ).1
              have h0 := (hfg' 0).1
              have hmd := congrArg (fun x : Fin n ↦ distL[x.1]) (hf0'.trans hu'eq)
              rw [h0, h1] at hmd
              have h_eq := Option.some.inj hmd
              simp only [Fin.val_zero, add_zero, Fin.val_succ] at h_eq; omega
            · have hil' : i = Fin.last rem' := Fin.ext (by simp; omega)
              have hm := congrArg (fun w : Fin m ↦ mR0[w.1]) (heq.trans (congrArg g' hil'))
              rw [hm0] at hm
              have hnone : mR0[(g' (Fin.last rem')).1] = none := by
                by_contra hne
                exact hinv.2.2.1 _ hne hgl'
              rw [hnone] at hm; cases hm
          let f : Fin (rem' + 2) → Fin n := Fin.cons u f'
          let g : Fin (rem' + 2) → Fin m := Fin.cons v g'
          refine ⟨fun x d hx ↦ hg.1 x d hx, fun w hw ↦ ?_,
            fun h ↦ by simp at h, fun _ ↦ ?_⟩
          · rw [vector_getElem_set_fin] at hw
            by_cases heq : v = w
            · simp [heq] at hw
            · simp only [heq, ↓reduceIte] at hw; exact hg.2.1 w hw
          · refine ⟨f, g, rfl, fun i ↦ ?_, fun i ↦ ?_, ?_, fun x hx ↦ ?_, fun i ↦ ?_,
              fun y hy ↦ ?_, fun i ↦ ?_, ?_⟩
            · refine Fin.cases ⟨fun h0 ↦ by simp at h0, hun', huv⟩ (fun j ↦ ?_) i
              refine ⟨fun _ ↦ ?_, (hfg' j).2.1, (hfg' j).2.2⟩
              have hd := (hfg' j).1
              have hidx : t - (rem' + 1) + (j.1 + 1) = t - rem' + j.1 := by omega
              simpa [f, hidx] using hd
            · refine Fin.cases ?_ (fun j ↦ ?_) i
              · simpa [f, g, hf0'] using hm0
              · simpa [f, g] using hst' j
            · simpa [g] using hgl'
            · rw [vector_getElem_set_fin]
              have hne : u ≠ x := fun h ↦ hx 0 (by simpa [f] using h.symm)
              simp only [hne, ↓reduceIte]
              exact hmlo x fun j ↦ hx j.succ
            · refine Fin.cases ?_ (fun j ↦ ?_) i
              · rw [vector_getElem_set_fin]; simp [f, g]
              · have hne : u ≠ f' j := hu_ne_f j
                rw [vector_getElem_set_fin]; simp [f, g, hne, hmli j]
            · rw [vector_getElem_set_fin]
              have hne : v ≠ y := fun h ↦ hy 0 (by simpa [g] using h.symm)
              simp only [hne, ↓reduceIte]
              exact hmro y fun j ↦ hy j.succ
            · refine Fin.cases ?_ (fun j ↦ ?_) i
              · rw [vector_getElem_set_fin]; simp [f, g]
              · have hne : v ≠ g' j := hv_ne_g j
                rw [vector_getElem_set_fin]; simp [f, g, hne, hmri j]
            · refine ⟨fun x hx ↦ ?_, hinv'.2.1, fun w hw ↦ ?_, fun x d hd0 hdt hx ↦ ?_⟩
              · rcases Finset.mem_union.mp hx with hx1 | hx2
                · exact hinv'.1 x (Finset.mem_union_left _ hx1)
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx2
                  refine Fin.cases (by simpa [f] using hun') (fun j ↦ ?_) i
                  exact hinv'.1 _ (Finset.mem_union_right _
                    (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
              · rw [vector_getElem_set_fin]; split_ifs with heq
                · simp
                · exact hinv'.2.2.1 w hw
              · rcases hinv'.2.2.2 x d hd0 hdt hx with hx1 | hno
                · rcases Finset.mem_union.mp hx1 with h1 | h2
                  · exact Or.inl (Finset.mem_union_left _ h1)
                  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
                    exact Or.inl (Finset.mem_union_right _
                      (Finset.mem_image_of_mem f (Finset.mem_univ j.succ)))
                · exact Or.inr fun hgs ↦ hno (hgs.mono (fun _ _ h ↦ h) fun w hw ↦ by
                    rw [vector_getElem_set_fin] at hw; split_ifs at hw; simp_all)
        · obtain ⟨hl, hr, hu'ne, hinv'⟩ := hg.2.2.1 (Bool.eq_false_iff.mpr hok)
          have ih := dfsScan_spec edges t distL0 mR0 (rem' + 1) hrem u go hgo vs
            (go u' distL mL mR ops).2.1 (go u' distL mL mR ops).2.2.1
            (go u' distL mL mR ops).2.2.2.1 (go u' distL mL mR ops).2.2.2.2
            used hvs' hu0 hun' hinv'
          refine ⟨fun x d hx ↦ hg.1 x d (ih.1 x d hx),
            fun w hw ↦ by have hmr := ih.2.1 w hw; rw [hr] at hmr; exact hmr,
            fun h ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨hl2, hr2, hinv2, hno2⟩ := ih.2.2.1 h
            refine ⟨hl2.trans hl, hr2.trans hr, hinv2, fun ⟨f, g, hf0, hg0, hfg, hst, hgl⟩ ↦ ?_⟩
            rcases List.mem_cons.mp hg0 with hgv | hgvs
            · have h0 := congrArg (fun w : Fin m ↦ mR0[w.1])
                ((congrArg g (show (0 : Fin (rem' + 1)).castSucc = 0 from rfl)).trans hgv)
              rw [hst 0, hm0] at h0
              have hu'eq : f (0 : Fin (rem' + 1)).succ = u' := Option.some.inj h0
              have h1 := (hfg (0 : Fin (rem' + 1)).succ).1 (by simp)
              have hidx : t - (rem' + 1) + (0 : Fin (rem' + 1)).succ.1 = t - rem' := by
                simp; omega
              rw [hidx] at h1
              have hd_r : (go u' distL mL mR ops).2.1[u'.1] = some (t - rem') :=
                (congrArg (fun x : Fin n ↦ (go u' distL mL mR ops).2.1[x.1]) hu'eq).symm.trans
                  (ih.1 _ (t - rem') h1)
              exact hu'ne hd_r
            · exact hno2 ⟨f, g, hf0, hgvs, hfg, hst, hgl⟩
          · obtain ⟨f, g, hf0, hfg, hst, hgl, hmlo, hmli, hmro, hmri, hinv2⟩ := ih.2.2.2 h
            rw [hr] at hgl
            refine ⟨f, g, hf0, fun i ↦ ⟨fun hi ↦ hg.1 _ _ ((hfg i).1 hi), (hfg i).2⟩, hst, hgl,
              fun x hx ↦ (hmlo x hx).trans (by rw [hl]), hmli,
              fun y hy ↦ (hmro y hy).trans (by rw [hr]), hmri, hinv2⟩

private lemma dfsVertex_spec {n m : ℕ} (edges : List (Fin n × Fin m))
    (adj : Vector (List (Fin m)) n) (hadj : ∀ u v, v ∈ adj[u.1] ↔ (u, v) ∈ edges)
    (t : ℕ) (distL0 : Vector (Option ℕ) n) (mR0 : Vector (Option (Fin n)) m) :
    ∀ (rem : ℕ), rem ≤ t →
    ∀ (u : Fin n) (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
      (mR : Vector (Option (Fin n)) m) (ops : ℕ) (used : Finset (Fin n)),
      DfsDistInv edges t distL0 mR0 distL mR used →
      DfsGoPost edges t distL0 mR0 rem u distL mL mR used
        (dfsVertex adj mR0 t rem u distL mL mR ops)
  | rem, hrem, u, distL, mL, mR, ops, used, hinv => by
    unfold dfsVertex; split_ifs with hne
    · refine ⟨fun _ _ h ↦ h, fun _ h ↦ h,
        fun _ ↦ ⟨rfl, rfl, by simpa [bne_iff_ne] using hne, hinv⟩, fun h ↦ by cases h⟩
    · have hu_eq : distL[u.1] = some (t - rem) := by simpa [bne_iff_ne] using hne
      have hu_eq0 : distL0[u.1] = some (t - rem) := hinv.2.1 u (t - rem) hu_eq
      let distL1 := distL.set u.1 none
      have hd1_le : ∀ (x : Fin n) (d : ℕ), distL1[x.1] = some d → distL[x.1] = some d := by
        intro x d hx; dsimp only [distL1] at hx; rw [vector_getElem_set_fin] at hx
        by_cases hux : u = x
        · simp [hux] at hx
        · simpa [hux] using hx
      have hun1 : distL1[u.1] = none := by
        dsimp only [distL1]; rw [vector_getElem_set_fin]; simp
      have hinv1 : DfsDistInv edges t distL0 mR0 distL1 mR (insert u used) := by
        refine ⟨fun x hx ↦ ?_, fun x d hx ↦ hinv.2.1 x d (hd1_le x d hx), hinv.2.2.1,
          fun x d hd0 hdt hx ↦ ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hun1
          · by_cases heq : u = x
            · subst heq; exact hun1
            · dsimp only [distL1]; rw [vector_getElem_set_fin]; simp [heq, hinv.1 x hx']
        · by_cases heq : u = x
          · subst heq; exact Or.inl (Finset.mem_insert_self _ _)
          · dsimp only [distL1] at hx; rw [vector_getElem_set_fin] at hx
            simp only [heq, ↓reduceIte] at hx
            exact (hinv.2.2.2 x d hd0 hdt hx).imp Finset.mem_insert_of_mem
              fun hno hg ↦ hno (hg.mono hd1_le fun _ h ↦ h)
      have hspec : ∀ (go : Fin n → Vector (Option ℕ) n → Vector (Option (Fin m)) n →
          Vector (Option (Fin n)) m → ℕ →
          Bool × Vector (Option ℕ) n × Vector (Option (Fin m)) n × Vector (Option (Fin n)) m × ℕ),
          (∀ u' d l r o used' (rem' : ℕ), DfsDistInv edges t distL0 mR0 d r used' →
            rem = rem' + 1 →
            DfsGoPost edges t distL0 mR0 rem' u' d l r used' (go u' d l r o)) →
          DfsGoPost edges t distL0 mR0 rem u distL mL mR used
            (dfsScan mR0 u (rem == 0) go adj[u.1] distL1 mL mR (ops + 1)) := fun go hgo ↦ by
        have hs := dfsScan_spec edges t distL0 mR0 rem hrem u go
          (fun u' d l r o used' hinv' rem' hre ↦ hgo u' d l r o used' rem' hinv' hre)
          adj[u.1] distL1 mL mR (ops + 1) (insert u used)
          (fun v hv ↦ (hadj u v).mp hv) hu_eq0 hun1 hinv1
        refine ⟨fun x d hx ↦ hd1_le x d (hs.1 x d hx), hs.2.1, fun hf ↦ ?_, fun ht ↦ ?_⟩
        · obtain ⟨hl, hr, hinv', hno⟩ := hs.2.2.1 hf
          have hune : (dfsScan mR0 u (rem == 0) go adj[u.1] distL1 mL mR (ops + 1)).2.1[u.1] =
              none := by
            by_contra hne'
            obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne'
            have := hs.1 u d hd; rw [hun1] at this; cases this
          have hno_u : ¬ GoodSuffix edges mR0 t
              (dfsScan mR0 u (rem == 0) go adj[u.1] distL1 mL mR (ops + 1)).2.1
              (dfsScan mR0 u (rem == 0) go adj[u.1] distL1 mL mR (ops + 1)).2.2.2.1
              (t - rem) u := fun ⟨f, g, hf0, hfg, hst, hgl⟩ ↦ by
            have htr : t - (t - rem) + 1 = rem + 1 := by omega
            have hf0' : (f ∘ Fin.cast htr.symm) 0 = u := by simpa using hf0
            have hg0 : (g ∘ Fin.cast htr.symm) 0 ∈ adj[u.1] :=
              (hadj u _).mpr (hf0' ▸ (hfg (Fin.cast htr.symm 0)).2)
            refine hno ⟨f ∘ Fin.cast htr.symm, g ∘ Fin.cast htr.symm, hf0', hg0,
              fun i ↦ ⟨fun hi ↦ by
                have h1 := (hfg (Fin.cast htr.symm i)).1 (by simpa using hi)
                simpa [show (t - rem) + i.1 = t - rem + i.1 from rfl] using h1,
                (hfg (Fin.cast htr.symm i)).2⟩,
              fun i ↦ by
                let j : Fin (t - (t - rem)) := ⟨i.1, by omega⟩
                have h1 : Fin.cast htr.symm i.succ = j.succ := Fin.ext rfl
                have h2 : Fin.cast htr.symm i.castSucc = j.castSucc := Fin.ext rfl
                exact (congrArg (fun k_idx ↦ mR0[(g k_idx).1]) h2).trans
                  ((hst j).trans (congrArg (fun k_idx ↦ some (f k_idx)) h1.symm)), ?_⟩
            simpa [show Fin.cast htr.symm (Fin.last rem) = Fin.last (t - (t - rem)) from
              Fin.ext (by dsimp; omega)] using hgl
          refine ⟨hl, hr, by simp [hune], ⟨fun x hx ↦ hinv'.1 x (Finset.mem_insert_of_mem hx),
            hinv'.2.1, hinv'.2.2.1, fun x d hd0 hdt hx ↦ ?_⟩⟩
          rcases hinv'.2.2.2 x d hd0 hdt hx with hx1 | hno'
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · rw [hu_eq0] at hd0; cases hd0; exact Or.inr hno_u
            · exact Or.inl hx2
          · exact Or.inr hno'
        · obtain ⟨f, g, hf0, hfg, hst, hgl, hmlo, hmli, hmro, hmri, hinv'⟩ := hs.2.2.2 ht
          have hunion : (insert u used) ∪ Finset.univ.image f = used ∪ Finset.univ.image f := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image,
              Finset.mem_univ, true_and]
            constructor
            · rintro ((rfl | h) | h)
              · exact Or.inr ⟨0, hf0⟩
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
          refine ⟨f, g, hf0, fun i ↦ ?_, hst, hgl, hmlo, hmli, hmro, hmri, hunion ▸ hinv'⟩
          rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
          · have hi0' : i = 0 := Fin.ext hi0
            refine ⟨?_, ?_, ?_⟩
            · simpa [hi0', hf0] using hu_eq
            · simpa [hi0'] using (hfg 0).2.1
            · simpa [hi0'] using (hfg 0).2.2
          · exact ⟨hd1_le (f i) _ ((hfg i).1 hipos), (hfg i).2.1, (hfg i).2.2⟩
      cases rem with
      | zero =>
        exact hspec (fun _ d l r o ↦ (false, d, l, r, o))
          (fun _ _ _ _ _ _ _ _ hre ↦ by cases hre)
      | succ rem' =>
        exact hspec (dfsVertex adj mR0 t rem')
          (fun u' d l r o used' _ hinv' hre ↦ by
            cases hre; exact dfsVertex_spec edges adj hadj t distL0 mR0 rem' (by omega)
              u' d l r o used' hinv')

private def usedLeftVerts {n m : ℕ} {edges : List (Fin n × Fin m)}
    (Pfam : Finset ((a : Fin n ⊕ Fin m) × (b : Fin n ⊕ Fin m) ×
      (bipartiteEdgeListGraph n m edges).Walk a b)) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ Sum.inl x ∈ augFamilyVerts Pfam

private lemma mem_usedLeftVerts_iff {n m : ℕ} {edges : List (Fin n × Fin m)}
    (Pfam : Finset ((a : Fin n ⊕ Fin m) × (b : Fin n ⊕ Fin m) ×
      (bipartiteEdgeListGraph n m edges).Walk a b)) (x : Fin n) :
    x ∈ usedLeftVerts Pfam ↔ Sum.inl x ∈ augFamilyVerts Pfam := by
  simp [usedLeftVerts]

private def DfsLoopInv {n m : ℕ} (edges : List (Fin n × Fin m)) (t : ℕ)
    (distL0 : Vector (Option ℕ) n) (mL0 : Vector (Option (Fin m)) n)
    (mR0 : Vector (Option (Fin n)) m) (distL : Vector (Option ℕ) n)
    (mL : Vector (Option (Fin m)) n) (mR : Vector (Option (Fin n)) m)
    (Pfam : Finset ((a : Fin n ⊕ Fin m) × (b : Fin n ⊕ Fin m) ×
      (bipartiteEdgeListGraph n m edges).Walk a b)) : Prop :=
  IsBipartiteMatchVec edges mL mR ∧
    (bipartiteEdgeListGraph n m edges).IsAugPathFamily (matchingOfMatchL mL0) Pfam ∧
    (∀ P ∈ Pfam, P.2.2.length = 2 * t + 1) ∧
    matchingOfMatchL mL = symmDiff (matchingOfMatchL mL0) (augFamilyEdges Pfam) ∧
    DfsDistInv edges t distL0 mR0 distL mR (usedLeftVerts Pfam) ∧
    (∀ x : Fin n, distL[x.1].isSome → mL[x.1] = mL0[x.1]) ∧
    (∀ v : Fin m, mR0[v.1] = none → (mR[v.1] = none ↔ Sum.inr v ∉ augFamilyVerts Pfam))

private lemma mem_support_of_mem_matching_of_mem_support {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M)
    {a b : V} {p : G.Walk a b} (hp : G.IsAugmentingPath M p) {w z : V}
    (hm : s(w, z) ∈ M) (hw : w ∈ p.support) : z ∈ p.support := by
  obtain ⟨j, hjw, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hne0 : j ≠ 0 := fun h ↦ by
    have haw : a = w := by rw [← hjw, h, p.getVert_zero]
    exact hp.2.2.1 (mem_edgeMatchingVerts_iff.mpr
      ⟨s(w, z), hm, by rw [haw]; exact Sym2.mem_mk_left w z⟩)
  have hnel : j ≠ p.length := fun h ↦ by
    have hbw : b = w := by rw [← hjw, h, p.getVert_length]
    exact hp.2.2.2.1 (mem_edgeMatchingVerts_iff.mpr
      ⟨s(w, z), hm, by rw [hbw]; exact Sym2.mem_mk_left w z⟩)
  let k := if j % 2 = 0 then j - 1 else j
  have hk : k < p.edges.length := by rw [p.length_edges]; dsimp [k]; split_ifs <;> omega
  have hwk : w ∈ p.edges[k] := by
    rw [← hjw, p.getElem_edges hk, Sym2.mem_iff]; dsimp [k]; split_ifs
    · exact Or.inr (by rw [show j - 1 + 1 = j by omega])
    · exact Or.inl rfl
  have heq : s(w, z) = p.edges[k] := hM.eq_of_mem hm ((hp.2.2.2.2 k hk).2
    (by dsimp [k]; split_ifs <;> omega)) (Sym2.mem_mk_left w z) hwk
  exact Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr
    ⟨s(w, z), heq ▸ List.getElem_mem hk, Sym2.mem_mk_right w z⟩)

private lemma dfsLoop_spec {n m : ℕ} (edges : List (Fin n × Fin m))
    {adj : Vector (List (Fin m)) n} (hadj : ∀ u v, v ∈ adj[u.1] ↔ (u, v) ∈ edges)
    (t : ℕ) (distL0 : Vector (Option ℕ) n) {mL0 : Vector (Option (Fin m)) n}
    {mR0 : Vector (Option (Fin n)) m}
    (hzero : ∀ u : Fin n, distL0[u.1] = some 0 → mL0[u.1] = none)
    (hv0 : IsBipartiteMatchVec edges mL0 mR0) :
    ∀ (us : List (Fin n)) (distL : Vector (Option ℕ) n) (mL : Vector (Option (Fin m)) n)
      (mR : Vector (Option (Fin n)) m) (ops : ℕ)
      (Pfam : Finset ((a : Fin n ⊕ Fin m) × (b : Fin n ⊕ Fin m) ×
        (bipartiteEdgeListGraph n m edges).Walk a b)),
      DfsLoopInv edges t distL0 mL0 mR0 distL mL mR Pfam →
      ∃ Pfam' : Finset ((a : Fin n ⊕ Fin m) × (b : Fin n ⊕ Fin m) ×
          (bipartiteEdgeListGraph n m edges).Walk a b),
        let res := dfsLoop adj mR0 t us distL mL mR ops
        DfsLoopInv edges t distL0 mL0 mR0 res.1 res.2.1 res.2.2.1 Pfam' ∧
          (∀ (x : Fin n) (d : ℕ), res.1[x.1] = some d → distL[x.1] = some d) ∧
          (∀ u ∈ us, res.1[u.1] ≠ some 0)
  | [], distL, mL, mR, ops, Pfam, hinv =>
      ⟨Pfam, hinv, fun _ _ h ↦ h, fun _ hu ↦ False.elim (List.not_mem_nil hu)⟩
  | u :: us, distL, mL, mR, ops, Pfam, hinv => by
    obtain ⟨hv, hpfam, hlen, heqM, hdinv, hml_som, hmr_free⟩ := hinv
    have hspec := dfsVertex_spec edges adj hadj t distL0 mR0 t le_rfl u distL mL mR ops
      (usedLeftVerts Pfam) hdinv
    let r1 := dfsVertex adj mR0 t t u distL mL mR ops
    have hr1_som : ∀ x : Fin n, r1.2.1[x.1].isSome → r1.2.1[x.1] = distL[x.1] := fun x hx ↦ by
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
      rw [hd, hspec.1 x d hd]
    rcases hbool : r1.1 with _ | _
    · obtain ⟨hl1, hr1, hu_ne, hdinv1⟩ := hspec.2.2.1 hbool
      have hinv1 : DfsLoopInv edges t distL0 mL0 mR0 r1.2.1 r1.2.2.1 r1.2.2.2.1 Pfam := by
        refine ⟨hl1 ▸ hr1 ▸ hv, hpfam, hlen, hl1 ▸ heqM, hdinv1, fun x hx ↦ ?_, ?_⟩
        · rw [hl1]; exact hml_som x (by rw [← hr1_som x hx]; exact hx)
        · exact hr1 ▸ hmr_free
      obtain ⟨Pfam', hinv', hmono, hdone⟩ := dfsLoop_spec edges hadj t distL0 hzero hv0 us r1.2.1
        r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 Pfam hinv1
      dsimp only [dfsLoop]
      refine ⟨Pfam', hinv', fun x d hx ↦ hspec.1 x d (hmono x d hx), fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · intro hx0; exact hu_ne (by simpa [Nat.sub_self] using hmono x 0 hx0)
      · exact hdone x hx'
    · obtain ⟨f, g, _, hfg, hst, hgl, hmlo, hmli, hmro, hmri, hdinv'⟩ := hspec.2.2.2 hbool
      simp only [Nat.sub_self, Nat.zero_add] at hfg
      have hzero_f0 : mL0[(f 0).1] = none := hzero (f 0) (hdinv.2.1 (f 0) 0 (hfg 0).1)
      have hgl0 : mR0[(g (Fin.last t)).1] = none := by_contra fun h ↦ hdinv.2.2.1 _ h hgl
      have hinjF : Function.Injective f := fun i₁ i₂ heq ↦ Fin.ext <| by
        have hm := congrArg (fun x : Fin n ↦ distL[x.1]) heq
        rw [(hfg i₁).1, (hfg i₂).1] at hm; exact Option.some.inj hm
      have hinjG : Function.Injective g := fun i₁ i₂ heq ↦ by
        by_cases h1 : i₁.1 < t <;> by_cases h2 : i₂.1 < t
        · have e1 : mR0[(g i₁).1] = some (f ⟨i₁.1 + 1, by omega⟩) :=
            (congrArg (fun v : Fin m ↦ mR0[v.1]) (congrArg g (Fin.ext rfl))).symm.trans
              (hst ⟨i₁.1, h1⟩)
          have e2 : mR0[(g i₂).1] = some (f ⟨i₂.1 + 1, by omega⟩) :=
            (congrArg (fun v : Fin m ↦ mR0[v.1]) (congrArg g (Fin.ext rfl))).symm.trans
              (hst ⟨i₂.1, h2⟩)
          have hm := congrArg (fun v : Fin m ↦ mR0[v.1]) heq; rw [e1, e2] at hm
          exact Fin.ext (by have := Fin.mk.inj (hinjF (Option.some.inj hm)); omega)
        · have e1 : mR0[(g i₁).1] = some (f ⟨i₁.1 + 1, by omega⟩) :=
            (congrArg (fun v : Fin m ↦ mR0[v.1]) (congrArg g (Fin.ext rfl))).symm.trans
              (hst ⟨i₁.1, h1⟩)
          have hi2 : i₂ = Fin.last t := Fin.ext (by simp; omega)
          have hm := congrArg (fun v : Fin m ↦ mR0[v.1]) (heq.trans (congrArg g hi2))
          rw [e1, hgl0] at hm; cases hm
        · have e2 : mR0[(g i₂).1] = some (f ⟨i₂.1 + 1, by omega⟩) :=
            (congrArg (fun v : Fin m ↦ mR0[v.1]) (congrArg g (Fin.ext rfl))).symm.trans
              (hst ⟨i₂.1, h2⟩)
          have hi1 : i₁ = Fin.last t := Fin.ext (by simp; omega)
          have hm := congrArg (fun v : Fin m ↦ mR0[v.1]) ((congrArg g hi1).symm.trans heq)
          rw [hgl0, e2] at hm; cases hm
        · exact Fin.ext (by omega)
      let hlink : ∀ i : Fin t, (bipartiteEdgeListGraph n m edges).Adj
          (Sum.inr (g i.castSucc)) (Sum.inl (f i.succ)) := fun i ↦
        (bipartiteEdgeListGraph_adj_inr_inl n m edges _ _).mpr
          (hv0.1 (f i.succ) (g i.castSucc) (hv0.2 (g i.castSucc) (f i.succ) (hst i))).1
      let q := buildAltWalk edges t f g (fun i ↦ (hfg i).2.2) hlink
      have hq_aug : (bipartiteEdgeListGraph n m edges).IsAugmentingPath (matchingOfMatchL mL0) q :=
        buildAltWalk_isAugmentingPath hv0 t f g (fun i ↦ (hfg i).2.2) hzero_f0 hgl0 hst hinjF
      have hq_len : q.length = 2 * t + 1 := buildAltWalk_length edges t f g _ hlink
      have hdisj : ∀ P ∈ Pfam, Disjoint q.support.toFinset P.2.2.support.toFinset := fun P hP ↦ by
        rw [Finset.disjoint_left]; intro x hx hxp
        have hx_sup := (buildAltWalk_mem_support edges t f g _ hlink x).mp (List.mem_toFinset.mp hx)
        have hx_fam : x ∈ augFamilyVerts Pfam :=
          mem_augFamilyVerts_iff.mpr ⟨P, hP, List.mem_toFinset.mp hxp⟩
        rcases hx_sup with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have hd := hdinv.1 (f i) ((mem_usedLeftVerts_iff Pfam (f i)).mpr hx_fam)
          rw [(hfg i).1] at hd; cases hd
        · by_cases hit : i.1 < t
          · let j : Fin t := ⟨i.1, hit⟩
            have hgj : g j.castSucc = g i := congrArg g (Fin.ext rfl)
            have hmr0j : mR0[(g j.castSucc).1] = some (f j.succ) := hst j
            have hml0j : mL0[(f j.succ).1] = some (g j.castSucc) := hv0.2 _ _ hmr0j
            have hm_mem : s(Sum.inr (g i), Sum.inl (f j.succ)) ∈ matchingOfMatchL mL0 := by
              rw [← hgj, mem_matchingOfMatchL_iff]
              exact ⟨f j.succ, g j.castSucc, hml0j, Sym2.eq_swap⟩
            have hsup := mem_support_of_mem_matching_of_mem_support
              (isMatchingFinset_matchingOfMatchL hv0) (hpfam.1 P hP) hm_mem
              (List.mem_toFinset.mp hxp)
            have hfam' : Sum.inl (f j.succ) ∈ augFamilyVerts Pfam :=
              mem_augFamilyVerts_iff.mpr ⟨P, hP, hsup⟩
            have hd := hdinv.1 (f j.succ) ((mem_usedLeftVerts_iff Pfam (f j.succ)).mpr hfam')
            rw [(hfg j.succ).1] at hd; cases hd
          · have hit' : i = Fin.last t := Fin.ext (by simp; omega)
            rw [hit'] at hx_fam
            have hsom := (hmr_free (g (Fin.last t)) hgl0).not.mpr (not_not.mpr hx_fam)
            exact hsom hgl
      let Q : (a : Fin n ⊕ Fin m) × (b : Fin n ⊕ Fin m) ×
          (bipartiteEdgeListGraph n m edges).Walk a b :=
        ⟨Sum.inl (f 0), Sum.inr (g (Fin.last t)), q⟩
      let Pfam1 := insert Q Pfam
      have hpfam1 : (bipartiteEdgeListGraph n m edges).IsAugPathFamily
          (matchingOfMatchL mL0) Pfam1 := by
        refine ⟨fun P hP ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hP with rfl | hP'
          · exact hq_aug
          · exact hpfam.1 P hP'
        · rw [Finset.coe_insert, Set.pairwise_insert]
          exact ⟨hpfam.2, fun P hP _ ↦ ⟨hdisj P hP, (hdisj P hP).symm⟩⟩
      have hlen1 : ∀ P ∈ Pfam1, P.2.2.length = 2 * t + 1 := fun P hP ↦
        (Finset.mem_insert.mp hP).elim (fun h ↦ h ▸ hq_len) (hlen P)
      have hused1 : usedLeftVerts Pfam1 = usedLeftVerts Pfam ∪ Finset.univ.image f := by
        ext x
        simp only [mem_usedLeftVerts_iff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, Pfam1]
        constructor
        · intro hx
          obtain ⟨P, hP, hxP⟩ := mem_augFamilyVerts_iff.mp hx
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · obtain (⟨i, hi⟩ | ⟨_, hi⟩) :=
              (buildAltWalk_mem_support edges t f g _ hlink _).mp hxP
            · exact Or.inr ⟨i, (Sum.inl.inj hi).symm⟩
            · cases hi
          · exact Or.inl (mem_augFamilyVerts_iff.mpr ⟨P, hP', hxP⟩)
        · rintro (hx | ⟨i, rfl⟩)
          · obtain ⟨P, hP, hxP⟩ := mem_augFamilyVerts_iff.mp hx
            exact mem_augFamilyVerts_iff.mpr ⟨P, Finset.mem_insert_of_mem hP, hxP⟩
          · exact mem_augFamilyVerts_iff.mpr ⟨Q, Finset.mem_insert_self _ _,
              (buildAltWalk_mem_support edges t f g _ hlink _).mpr (Or.inl ⟨i, rfl⟩)⟩
      have hv1 : IsBipartiteMatchVec edges r1.2.2.1 r1.2.2.2.1 := by
        constructor
        · intro x y hxy
          by_cases hx : ∃ i, x = f i
          · obtain ⟨i, rfl⟩ := hx
            have h1 := hmli i
            change r1.2.2.1[(f i).1] = some (g i) at h1
            rw [h1] at hxy; cases Option.some.inj hxy
            exact ⟨(hfg i).2.2, hmri i⟩
          · push Not at hx
            have hx' := hmlo x hx
            change r1.2.2.1[x.1] = mL[x.1] at hx'
            rw [hx'] at hxy
            obtain ⟨he, hmr⟩ := hv.1 x y hxy
            refine ⟨he, ?_⟩
            have hy : ∀ i, y ≠ g i := fun i heq ↦ by
              subst heq
              by_cases hit : i.1 < t
              · let j : Fin t := ⟨i.1, hit⟩
                have hgj : g j.castSucc = g i := congrArg g (Fin.ext rfl)
                have hml0j : mL0[(f j.succ).1] = some (g i) := by
                  simpa [hgj] using hv0.2 _ _ (hst j)
                have hmlj : mL[(f j.succ).1] = some (g i) :=
                  (hml_som (f j.succ) (by simp [(hfg j.succ).1])).trans hml0j
                have hmrj := (hv.1 (f j.succ) (g i) hmlj).2
                rw [hmr] at hmrj
                exact hx j.succ (Option.some.inj hmrj)
              · have hit' : i = Fin.last t := Fin.ext (by simp; omega)
                rw [hit', hgl] at hmr; cases hmr
            exact (hmro y hy).trans hmr
        · intro y x hyx
          by_cases hy : ∃ i, y = g i
          · obtain ⟨i, rfl⟩ := hy
            have h1 := hmri i
            change r1.2.2.2.1[(g i).1] = some (f i) at h1
            rw [h1] at hyx; cases Option.some.inj hyx
            exact hmli i
          · push Not at hy
            have hy' := hmro y hy
            change r1.2.2.2.1[y.1] = mR[y.1] at hy'
            rw [hy'] at hyx
            have hml := hv.2 y x hyx
            have hx : ∀ i, x ≠ f i := fun i heq ↦ by
              subst heq
              have hml_i := hml_som (f i) (by simp [(hfg i).1])
              rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
              · rw [hml_i, hzero_f0] at hml; cases hml
              · have hml0j : mL0[(f j.succ).1] = some (g j.castSucc) := hv0.2 _ _ (hst j)
                rw [hml_i, hml0j] at hml
                exact hy j.castSucc (Option.some.inj hml).symm
            exact (hmlo x hx).trans hml
      have heq_edges_disj : Disjoint (augFamilyEdges Pfam) q.edges.toFinset := by
        rw [Finset.disjoint_left]; intro e he1 he2
        obtain ⟨P, hP, heP⟩ := mem_augFamilyEdges_iff.mp he1
        induction e using Sym2.ind with | _ a b =>
        exact Finset.disjoint_left.mp (hdisj P hP)
          (List.mem_toFinset.mpr (Walk.mem_support_iff_exists_mem_edges.mpr
            (Or.inr ⟨s(a, b), List.mem_toFinset.mp he2, Sym2.mem_mk_left a b⟩)))
          (List.mem_toFinset.mpr (Walk.mem_support_iff_exists_mem_edges.mpr
            (Or.inr ⟨s(a, b), heP, Sym2.mem_mk_left a b⟩)))
      have hfam_edges1 :
          augFamilyEdges Pfam1 = symmDiff (augFamilyEdges Pfam) q.edges.toFinset := by
        ext e
        simp only [mem_augFamilyEdges_iff, Finset.mem_symmDiff, List.mem_toFinset, Pfam1]
        constructor
        · rintro ⟨P, hP, heP⟩
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · exact Or.inr ⟨heP, fun ⟨P', hP', heP'⟩ ↦ Finset.disjoint_left.mp heq_edges_disj
              (mem_augFamilyEdges_iff.mpr ⟨P', hP', heP'⟩) (List.mem_toFinset.mpr heP)⟩
          · exact Or.inl ⟨⟨P, hP', heP⟩, fun heq ↦ Finset.disjoint_left.mp heq_edges_disj
              (mem_augFamilyEdges_iff.mpr ⟨P, hP', heP⟩) (List.mem_toFinset.mpr heq)⟩
        · rintro (⟨⟨P, hP, heP⟩, _⟩ | ⟨heq, _⟩)
          · exact ⟨P, Finset.mem_insert_of_mem hP, heP⟩
          · exact ⟨Q, Finset.mem_insert_self _ _, heq⟩
      have heqM1 : matchingOfMatchL r1.2.2.1 =
          symmDiff (matchingOfMatchL mL0) (augFamilyEdges Pfam1) := by
        rw [hfam_edges1, ← symmDiff_assoc, ← heqM]
        have h_inl_inr : ∀ (u' : Fin n) (v' : Fin m),
            s(Sum.inl u', Sum.inr v') ∈ matchingOfMatchL r1.2.2.1 ↔
              s(Sum.inl u', Sum.inr v') ∈ symmDiff (matchingOfMatchL mL) q.edges.toFinset := by
          intro u' v'
          simp only [mem_matchingOfMatchL_iff, Finset.mem_symmDiff, List.mem_toFinset]
          dsimp only [q]; simp only [buildAltWalk_mem_edges]
          by_cases hu : ∃ i, u' = f i
          · obtain ⟨i, rfl⟩ := hu
            have hml'_i := hmli i; change r1.2.2.1[(f i).1] = some (g i) at hml'_i
            have hml_i : mL[(f i).1] = mL0[(f i).1] :=
              hml_som (f i) (by simp [(hfg i).1])
            have hl_only : ∀ (x : Fin n) (y : Fin m),
                s(Sum.inl (f i), Sum.inr v') = s(Sum.inl x, Sum.inr y) →
                x = f i ∧ y = v' := fun x y h ↦
              (Sym2.eq_iff.mp h).elim
                (fun ⟨h1, h2⟩ ↦ ⟨(Sum.inl.inj h1).symm, (Sum.inr.inj h2).symm⟩)
                fun ⟨h1, _⟩ ↦ by cases h1
            have hr_only : ∀ (x : Fin n) (y : Fin m),
                s(Sum.inl (f i), Sum.inr v') = s(Sum.inr y, Sum.inl x) →
                x = f i ∧ y = v' := fun x y h ↦
              (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ by cases h1)
                fun ⟨h1, h2⟩ ↦ ⟨(Sum.inl.inj h1).symm, (Sum.inr.inj h2).symm⟩
            by_cases hv_gi : v' = g i
            · subst hv_gi
              constructor
              · intro _
                refine Or.inr ⟨Or.inl ⟨i, rfl⟩, fun ⟨x, y, hxy, hsym⟩ ↦ ?_⟩
                obtain ⟨rfl, rfl⟩ := hl_only x y hsym
                rw [hml_i] at hxy
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                · rw [hzero_f0] at hxy; cases hxy
                · rw [hv0.2 _ _ (hst j), Option.some.injEq] at hxy
                  have hval := congrArg Fin.val (hinjG hxy)
                  simp only [Fin.val_castSucc, Fin.val_succ] at hval; omega
              · intro _; exact ⟨f i, g i, hml'_i, rfl⟩
            · constructor
              · rintro ⟨x, y, hxy, hsym⟩
                obtain ⟨rfl, rfl⟩ := hl_only x y hsym
                rw [hml'_i] at hxy; exact absurd (Option.some.inj hxy).symm hv_gi
              · rintro (⟨⟨x, y, hxy, hsym⟩, hnq⟩ | ⟨(⟨j, hj⟩ | ⟨j, hj⟩), hnm⟩)
                · obtain ⟨rfl, rfl⟩ := hl_only x y hsym
                  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                  · rw [hml_i, hzero_f0] at hxy; cases hxy
                  · rw [hml_i, hv0.2 _ _ (hst j)] at hxy
                    cases Option.some.inj hxy
                    exact absurd (Or.inr ⟨j, Sym2.eq_swap⟩) hnq
                · obtain ⟨h1, h2⟩ := hl_only (f j) (g j) hj
                  cases hinjF h1.symm; exact absurd h2.symm hv_gi
                · obtain ⟨h1, h2⟩ := hr_only (f j.succ) (g j.castSucc) hj
                  have hji := hinjF h1.symm; subst hji; subst h2
                  exact absurd ⟨f j.succ, g j.castSucc, hml_i.trans (hv0.2 _ _ (hst j)), rfl⟩ hnm
          · push Not at hu
            have hml'_u : r1.2.2.1[u'.1] = mL[u'.1] := hmlo u' hu
            have hnq : ¬ ((∃ i : Fin (t + 1),
                  s(Sum.inl u', Sum.inr v') = s(Sum.inl (f i), Sum.inr (g i))) ∨
                (∃ i : Fin t,
                  s(Sum.inl u', Sum.inr v') = s(Sum.inr (g i.castSucc), Sum.inl (f i.succ)))) := by
              rintro (⟨i, h⟩ | ⟨i, h⟩)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hu i (Sum.inl.inj h1)
                · cases h1
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                · cases h1
                · exact hu i.succ (Sum.inl.inj h1)
            simp only [hnq, false_and, or_false, not_false_eq_true, and_true]
            constructor
            · rintro ⟨x, y, hxy, hsym⟩
              rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
              · cases Sum.inl.inj h1; cases Sum.inr.inj h2
                exact ⟨u', v', hml'_u ▸ hxy, rfl⟩
              · cases h1
            · rintro ⟨x, y, hxy, hsym⟩
              rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
              · cases Sum.inl.inj h1; cases Sum.inr.inj h2
                exact ⟨u', v', hml'_u.symm ▸ hxy, rfl⟩
              · cases h1
        ext e; induction e using Sym2.ind with | _ a b =>
        rcases a with u' | v' <;> rcases b with u'' | v''
        · simp only [mem_matchingOfMatchL_iff, Finset.mem_symmDiff, List.mem_toFinset]
          dsimp only [q]; simp only [buildAltWalk_mem_edges]
          constructor
          · rintro ⟨_, _, _, h⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
          · rintro (⟨⟨_, _, _, h⟩, _⟩ | ⟨(⟨_, h⟩ | ⟨_, h⟩), _⟩) <;>
              (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
        · exact h_inl_inr u' v''
        · rw [Sym2.eq_swap]; exact h_inl_inr u'' v'
        · simp only [mem_matchingOfMatchL_iff, Finset.mem_symmDiff, List.mem_toFinset]
          dsimp only [q]; simp only [buildAltWalk_mem_edges]
          constructor
          · rintro ⟨_, _, _, h⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
          · rintro (⟨⟨_, _, _, h⟩, _⟩ | ⟨(⟨_, h⟩ | ⟨_, h⟩), _⟩) <;>
              (rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
      have hinv1 : DfsLoopInv edges t distL0 mL0 mR0 r1.2.1 r1.2.2.1 r1.2.2.2.1 Pfam1 := by
        refine ⟨hv1, hpfam1, hlen1, heqM1, hused1 ▸ hdinv', fun x hx ↦ ?_, fun v hv_none ↦ ?_⟩
        · have hx_ne : ∀ i : Fin (t + 1), x ≠ f i := fun i heq ↦ by
            subst heq
            have hnone := (hfg i).2.1
            rw [hnone] at hx; cases hx
          exact (hmlo x hx_ne).trans (hml_som x (by rw [← hr1_som x hx]; exact hx))
        · by_cases hv_gi : ∃ i, v = g i
          · obtain ⟨i, rfl⟩ := hv_gi
            have hi_last : i = Fin.last t := by_contra fun hne ↦ by
              have hne1 : i.1 ≠ t := fun h ↦ hne (Fin.ext h)
              have hlt : i.1 < t := by have := i.isLt; omega
              have hs := hst ⟨i.1, hlt⟩
              have heq_g : g (⟨i.1, hlt⟩ : Fin t).castSucc = g i := congrArg g (Fin.ext rfl)
              have hs' : mR0[(g i).1] = some (f (⟨i.1, hlt⟩ : Fin t).succ) :=
                (congrArg (fun v : Fin m ↦ mR0[v.1]) heq_g).symm.trans hs
              rw [hv_none] at hs'; cases hs'
            subst hi_last
            have hri := hmri (Fin.last t)
            change r1.2.2.2.1[(g (Fin.last t)).1] = some (f (Fin.last t)) at hri
            have hmemQ : Sum.inr (g (Fin.last t)) ∈ augFamilyVerts Pfam1 :=
              mem_augFamilyVerts_iff.mpr ⟨Q, Finset.mem_insert_self _ _,
                (buildAltWalk_mem_support edges t f g _ hlink _).mpr
                  (Or.inr ⟨Fin.last t, rfl⟩)⟩
            constructor
            · intro hbad; rw [hri] at hbad; cases hbad
            · intro hnot; exact absurd hmemQ hnot
          · push Not at hv_gi
            have hr_eq : r1.2.2.2.1[v.1] = mR[v.1] := hmro v hv_gi
            have hnot_q : Sum.inr v ∉ q.support := by
              rw [buildAltWalk_mem_support]; rintro (⟨_, h⟩ | ⟨i, h⟩)
              · cases h
              · exact hv_gi i (Sum.inr.inj h)
            have hiff_fam : Sum.inr v ∉ augFamilyVerts Pfam1 ↔ Sum.inr v ∉ augFamilyVerts Pfam := by
              simp only [mem_augFamilyVerts_iff, Pfam1, Finset.mem_insert]
              constructor
              · intro h ⟨P, hP, hvP⟩; exact h ⟨P, Or.inr hP, hvP⟩
              · rintro h ⟨P, rfl | hP, hvP⟩
                · exact hnot_q hvP
                · exact h ⟨P, hP, hvP⟩
            rw [hr_eq, hiff_fam]; exact hmr_free v hv_none
      obtain ⟨Pfam', hinv', hmono, hdone⟩ := dfsLoop_spec edges hadj t distL0 hzero hv0 us r1.2.1
        r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 Pfam1 hinv1
      dsimp only [dfsLoop]
      refine ⟨Pfam', hinv', fun x d hx ↦ hspec.1 x d (hmono x d hx), fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · intro hx0
        have := hmono (f 0) 0 (by simpa [‹f 0 = x›] using hx0)
        rw [(hfg 0).2.1] at this; cases this
      · exact hdone x hx'

/-- **Soundness and maximality of `SimpleGraph.dfsPhase`:** given valid bipartite matching vectors
`(mL, mR)` and complete BFS distance layering `(t, distL)`, `dfsPhase` outputs valid matching
vectors `(mL', mR')` representing `symmDiff (matchingOfMatchL mL) (augFamilyEdges Pfam)` for a
maximal pairwise vertex-disjoint family `Pfam` of length-`(2 * t + 1)` augmenting paths. -/
theorem dfsPhase_spec {n m : ℕ} (edges : List (Fin n × Fin m))
    {adj : Vector (List (Fin m)) n} (hadj : ∀ u v, v ∈ adj[u.1] ↔ (u, v) ∈ edges)
    {mL : Vector (Option (Fin m)) n} {mR : Vector (Option (Fin n)) m}
    (hv : IsBipartiteMatchVec edges mL mR) {t : ℕ} {distL : Vector (Option ℕ) n}
    (hzero : ∀ u : Fin n, distL[u.1] = some 0 → mL[u.1] = none)
    (hcomp : ∀ {a b : Fin n ⊕ Fin m} {p : (bipartiteEdgeListGraph n m edges).Walk a b}
      {u₀ : Fin n}, a = Sum.inl u₀ →
      (bipartiteEdgeListGraph n m edges).IsAugmentingPath (matchingOfMatchL mL) p →
      p.length = 2 * t + 1 →
      ∀ i : Fin (t + 1), ∃ u : Fin n, p.getVert (2 * i.1) = Sum.inl u ∧ distL[u.1] = some i.1) :
    let (mL', mR', _) := dfsPhase adj t distL mL mR
    IsBipartiteMatchVec edges mL' mR' ∧
      ∃ Pfam : Finset ((a : Fin n ⊕ Fin m) × (b : Fin n ⊕ Fin m) ×
          (bipartiteEdgeListGraph n m edges).Walk a b),
        (bipartiteEdgeListGraph n m edges).IsMaximalAugPathFamilyOfLen (matchingOfMatchL mL)
          (2 * t + 1) Pfam ∧
        matchingOfMatchL mL' = symmDiff (matchingOfMatchL mL) (augFamilyEdges Pfam) := by
  have hinit : DfsLoopInv edges t distL mL mR distL mL mR ∅ := by
    refine ⟨hv, ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      by ext; simp [mem_augFamilyEdges_iff, Finset.mem_symmDiff],
      ?_, fun _ _ ↦ rfl, fun v hv0 ↦ by simp [hv0, mem_augFamilyVerts_iff]⟩
    refine ⟨fun x hx ↦ ?_, fun _ _ h ↦ h, fun _ h ↦ h, fun x d hd0 _ hx ↦ ?_⟩
    · simp [usedLeftVerts] at hx
    · rw [hd0] at hx; cases hx
  obtain ⟨Pfam, ⟨hv', hpfam', hlen', heqM', hdinv', _, hmr_free'⟩, hmono', hdone'⟩ :=
    dfsLoop_spec edges hadj t distL hzero hv (List.finRange n) distL mL mR 0 ∅ hinit
  dsimp only [dfsPhase]
  refine ⟨hv', Pfam, ⟨hpfam', hlen', fun a b p hp hplen ↦ ?_⟩, heqM'⟩
  by_contra hdisj
  push Not at hdisj
  have hdisj' : ∀ P ∈ Pfam, Disjoint p.support.toFinset P.2.2.support.toFinset := hdisj
  have hnot_fam : ∀ x : Fin n ⊕ Fin m, x ∈ p.support → x ∉ augFamilyVerts Pfam := fun x hx hfam ↦ by
    obtain ⟨P, hP, hxP⟩ := mem_augFamilyVerts_iff.mp hfam
    exact Finset.disjoint_left.mp (hdisj' P hP)
      (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hxP)
  have hlayer_walk : ∀ {a₀ b₀ : Fin n ⊕ Fin m} {q : (bipartiteEdgeListGraph n m edges).Walk a₀ b₀}
      {u₀ : Fin n}, a₀ = Sum.inl u₀ →
      (bipartiteEdgeListGraph n m edges).IsAugmentingPath (matchingOfMatchL mL) q →
      q.length = 2 * t + 1 → (∀ x ∈ q.support, x ∉ augFamilyVerts Pfam) →
      False := by
    intro a₀ b₀ q u₀ ha hq hqlen hq_not
    obtain ⟨k, f, g, hkq, hfg, hstep, hgl⟩ := isAugmentingPath_bipartite_chains hv hq ha
    have hkt : k = t := by omega
    subst k
    have hdist0 : ∀ i : Fin (t + 1), distL[(f i).1] = some i.1 := fun i ↦ by
      obtain ⟨u, hu1, hu2⟩ := hcomp ha hq hqlen i
      have hfu : f i = u := Sum.inl.inj ((hfg i).1.symm.trans hu1)
      simpa [hfu] using hu2
    let res := dfsLoop adj mR t (List.finRange n) distL mL mR 0
    have h0_none : res.1[(f 0).1] = none := by
      by_contra hne
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
      have hd0 := hmono' (f 0) d hd
      rw [hdist0 0] at hd0
      have hd_eq : d = 0 := Option.some.inj hd0.symm
      subst hd_eq
      exact hdone' (f 0) (List.mem_finRange _) hd
    let S : Finset (Fin (t + 1)) := Finset.univ.filter fun i : Fin (t + 1) ↦ res.1[(f i).1] = none
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_none⟩⟩
    let i := S.max' hS_ne
    have hi_none : res.1[(f i).1] = none := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have hi_not_used : f i ∉ usedLeftVerts Pfam := by
      rw [mem_usedLeftVerts_iff]
      exact hq_not _ (by rw [← (hfg i).1]; exact q.getVert_mem_support (2 * i.1))
    have hno_gs : ¬ GoodSuffix edges mR t res.1 res.2.2.1 i.1 (f i) :=
      (hdinv'.2.2.2 (f i) i.1 (hdist0 i) (Nat.le_of_lt_succ i.isLt) hi_none).resolve_left
        hi_not_used
    have hsuffix : GoodSuffix edges mR t res.1 res.2.2.1 i.1 (f i) := by
      let f' : Fin (t - i.1 + 1) → Fin n := fun j ↦ f ⟨i.1 + j.1, by omega⟩
      let g' : Fin (t - i.1 + 1) → Fin m := fun j ↦ g ⟨i.1 + j.1, by omega⟩
      refine ⟨f', g', by simp [f'], fun j ↦ ⟨fun hj ↦ ?_, (hfg _).2.2⟩, fun j ↦ ?_, ?_⟩
      · have hj_gt : i < ⟨i.1 + j.1, by omega⟩ := Fin.lt_def.mpr (Nat.lt_add_of_pos_right hj)
        have hnotS : ⟨i.1 + j.1, by omega⟩ ∉ S := fun hmem ↦
          Nat.not_lt_of_ge (S.le_max' _ hmem) hj_gt
        have hne : res.1[(f' j).1] ≠ none := by
          simpa [S, f'] using hnotS
        obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
        have hd0 := hmono' (f' j) d hd
        rw [hdist0 ⟨i.1 + j.1, by omega⟩] at hd0
        cases Option.some.inj hd0; exact hd
      · let kt : Fin t := ⟨i.1 + j.1, by omega⟩
        have heq1 : (⟨i.1 + j.castSucc.1, by omega⟩ : Fin (t + 1)) = kt.castSucc := Fin.ext rfl
        have heq2 : (⟨i.1 + j.succ.1, by omega⟩ : Fin (t + 1)) = kt.succ :=
          Fin.ext (by dsimp [kt]; omega)
        exact (congrArg (fun k_idx ↦ mR[(g k_idx).1]) heq1).trans
          ((hstep kt).trans (congrArg (fun k_idx ↦ some (f k_idx)) heq2.symm))
      · have hgl_i : g' (Fin.last (t - i.1)) = g (Fin.last t) :=
          congrArg g (Fin.ext (by simp; omega))
        have hnot_r : Sum.inr (g (Fin.last t)) ∉ augFamilyVerts Pfam :=
          hq_not _ (by rw [← (hfg (Fin.last t)).2.1]; exact q.getVert_mem_support (2 * t + 1))
        have hmr_v := (hmr_free' (g (Fin.last t)) hgl).mpr hnot_r
        exact (congrArg (fun v : Fin m ↦ res.2.2.1[v.1]) hgl_i).trans hmr_v
    exact hno_gs hsuffix
  rcases a with u₀ | v₀
  · exact hlayer_walk rfl hp hplen hnot_fam
  · rcases b with u₀ | v₀'
    · have hrev := hp.reverse
      have hnot_rev : ∀ x ∈ p.reverse.support, x ∉ augFamilyVerts Pfam := fun x hx ↦
        hnot_fam x (List.mem_reverse.mp (p.support_reverse ▸ hx))
      exact hlayer_walk rfl hrev (by simpa using hplen) hnot_rev
    · obtain ⟨k, hk⟩ := hp.odd_length
      have hpar : ∀ {x y : Fin n ⊕ Fin m} (w : (bipartiteEdgeListGraph n m edges).Walk x y),
          (w.length % 2 = 0 → (x.isLeft ↔ y.isLeft)) ∧
            (w.length % 2 = 1 → (x.isLeft ↔ ¬ y.isLeft)) := by
        intro x y w; induction w with
        | nil => simp
        | @cons u v w' hadj_w _ ih =>
          rcases u with _ | _ <;> rcases v with _ | _
          · simp [bipartiteEdgeListGraph_def] at hadj_w
          · simp only [Walk.length_cons, Sum.isLeft_inl, Sum.isLeft_inr, true_iff,
              Bool.not_eq_true] at ih ⊢
            exact ⟨fun h ↦ by have := ih.2 (by omega); simpa using this,
              fun h ↦ by have := ih.1 (by omega); simpa using this⟩
          · simp only [Walk.length_cons, Sum.isLeft_inr, Sum.isLeft_inl,
              Bool.not_eq_true, true_iff] at ih ⊢
            exact ⟨fun h ↦ by have := ih.2 (by omega); simpa using this,
              fun h ↦ by have := ih.1 (by omega); simpa using this⟩
          · simp [bipartiteEdgeListGraph_def] at hadj_w
      have hbad := (hpar p).2 (by omega)
      simp at hbad

end ConstructiveBipartiteHopcroftKarp
end SimpleGraph
