module

public import PaperLib.Combinatorics.HypergraphRegularity.RegularityDegree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Randomized Greedy Embedding Tree and Invariants for the Blow-Up Lemma

This module formalizes the state space, deterministic invariants, early queue-free guarantee, and
finite probability tree expectation operator for the Komlós–Sárközy–Szemerédi Blow-Up Lemma with
target restrictions:

1. **Embedding state and configuration**: `SimpleGraph.EmbedState` and `SimpleGraph.BlowUpCfg`
   package the partial embedding (`dom`, `val`, `stepNum`, `enteredQ`) and the priority ordering
   `sList ++ bList.flatMap nbBlock ++ bulkList` on `V(H) \ B0`.
2. **Candidate sets and transition step**: `BlowUpCfg.initCand`, `BlowUpCfg.cand`,
   `BlowUpCfg.freeCluster`, `BlowUpCfg.availCand`, `BlowUpCfg.goodChoices`, `BlowUpCfg.nextVertex`,
   and `BlowUpCfg.step`, together with exact one-step update formulas.
3. **Closed-form deterministic invariant (`BlowUpCfg.EmbedInv`)**: maintains partial copy validity,
   `stepNum` injectivity, buffer separation (`dom ∩ B0 ⊆ enteredQ`), queue-free and in-queue
   available-candidate bounds, and the global early-phase lower bound. Implies
   `#(goodChoices σ v) ≥ δ₃ * #(V (c v)) > 0` before halting and `enteredQ = ∅` throughout the
   entire `S ∪ N_H(B0)` prefix.
4. **Finite tree expectation (`BlowUpCfg.expVal`)**: recursive averaging over `goodChoices`,
   monotonicity, linearity, and reachable halted-state extraction (`exists_halted_of_expVal_lt`).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-- State of the randomized greedy embedding algorithm: already-embedded domain `dom`,
partial assignment `val`, injective step timestamp `stepNum`, and cumulative queue `enteredQ`. -/
structure EmbedState (α β : Type*) where
  /-- Set of vertices of `H` embedded so far. -/
  dom : Finset β
  /-- Current vertex assignment (meaningful on `dom`). -/
  val : β → α
  /-- Step index at which each embedded vertex was placed. -/
  stepNum : β → ℕ
  /-- Cumulative set of vertices that have ever entered the priority queue. -/
  enteredQ : Finset β

/-- Active (unembedded) vertices currently waiting in the queue. -/
def EmbedState.activeQ {α β : Type*} [DecidableEq β] (σ : EmbedState α β) : Finset β :=
  σ.enteredQ \ σ.dom

/-- First element of a list belonging to `A`, falling back to `d` if none exists. -/
def firstIn {β : Type*} [DecidableEq β] (l : List β) (A : Finset β) (d : β) : β :=
  (l.find? fun u ↦ decide (u ∈ A)).getD d

theorem firstIn_mem {β : Type*} [DecidableEq β] {l : List β} {A : Finset β} {d : β}
    (h : ∃ u ∈ l, u ∈ A) : firstIn l A d ∈ A ∧ firstIn l A d ∈ l := by
  unfold firstIn
  cases hfind : l.find? (fun u ↦ decide (u ∈ A)) with
  | none =>
    rcases h with ⟨u, hul, huA⟩
    have := List.find?_eq_none.1 hfind u hul
    simp [huA] at this
  | some w =>
    simp only [Option.getD_some]
    have hsome : decide (w ∈ A) = true := List.find?_some (p := fun u ↦ decide (u ∈ A)) hfind
    exact ⟨of_decide_eq_true hsome, List.mem_of_find?_eq_some hfind⟩

theorem firstIn_eq_getElem {β : Type*} [DecidableEq β] {l : List β} {A : Finset β} {d : β} {k : ℕ}
    (hk : k < l.length) (hprev : ∀ j, (hj : j < k) → l[j] ∉ A) (hkA : l[k] ∈ A) :
    firstIn l A d = l[k] := by
  unfold firstIn
  have hfind : l.find? (fun u ↦ decide (u ∈ A)) = some l[k] := by
    rw [List.find?_eq_some_iff_getElem]
    exact ⟨decide_eq_true hkA, k, hk, rfl, fun j hjk ↦ by simp [hprev j hjk]⟩
  simp [hfind]

/-- Bundled configuration for the asymptotic exact-fiber phase of the restricted Blow-Up Lemma. -/
structure BlowUpCfg {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {r : ℕ} (R : SimpleGraph (Fin r)) (G : SimpleGraph α) [DecidableRel G.Adj]
    (H : SimpleGraph β) [DecidableRel H.Adj] where
  /-- Positive cluster count. -/
  hr : 1 ≤ r
  /-- Maximum degree bound. -/
  Δ : ℕ
  /-- Positive maximum degree bound. -/
  hΔ_pos : 1 ≤ Δ
  /-- Super-regularity minimum relative degree. -/
  δ : ℝ
  /-- Target density threshold. -/
  γ : ℝ
  /-- Cluster-size ratio bound. -/
  κ : ℝ
  /-- Regularity error parameter. -/
  ε₀ : ℝ
  /-- Restricted-vertex fraction cap. -/
  α₀ : ℝ
  /-- Buffer density parameter. -/
  β₀ : ℝ
  /-- Queue trigger threshold. -/
  δ₁ : ℝ
  /-- Queue total-size density bound. -/
  δ₂ : ℝ
  /-- Uniform lower bound on relative good-choice size. -/
  δ₃ : ℝ
  /-- Queue abort threshold. -/
  q : ℕ
  /-- Cluster family in `G`. -/
  V : Fin r → Finset α
  /-- Homomorphism `H →g R`. -/
  c : H →g R
  /-- Restricted vertex set in `H`. -/
  S : Finset β
  /-- Target subsets for restricted vertices. -/
  T : β → Finset α
  /-- Distance-4 separated buffer set in `H`. -/
  B0 : Finset β
  /-- Duplicate-free list enumerating `S`. -/
  sList : List β
  /-- Duplicate-free list enumerating `B0`. -/
  bList : List β
  /-- For each buffer vertex `b`, a duplicate-free list enumerating `H.neighborFinset b`. -/
  nbBlock : β → List β
  /-- Duplicate-free list enumerating `univ \ (B0 ∪ S ∪ N_H(B0))`. -/
  bulkList : List β
  /-- Complete enumeration of `β` used for deterministic queue tie-breaking. -/
  orderAll : List β
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1
  hγ0 : 0 < γ
  hγ1 : γ ≤ 1
  hκ : 1 ≤ κ
  hε₀0 : 0 < ε₀
  hε₀_half : ε₀ ≤ δ / 2
  hα₀0 : 0 < α₀
  hβ₀0 : 0 < β₀
  hδ₁0 : 0 < δ₁
  hδ₂0 : 0 < δ₂
  hδ₃0 : 0 < δ₃
  hq_pos : 1 ≤ q
  hΔ : ∀ u : β, H.degree u ≤ Δ
  hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)
  hbal : ∀ i j : Fin r, (#(V i) : ℝ) ≤ κ * (#(V j) : ℝ)
  hVne : ∀ i : Fin r, (V i).Nonempty
  hcard : ∀ i : Fin r, #{u : β | c u = i} = #(V i)
  hsr : ∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε₀ δ (V i) (V j)
  hS : ∀ i : Fin r, (#{u ∈ S | c u = i} : ℝ) ≤ α₀ * (#(V i) : ℝ)
  hT : ∀ u ∈ S, T u ⊆ V (c u) ∧ γ * (#(V (c u)) : ℝ) ≤ (#(T u) : ℝ)
  hB0_card : ∀ i : Fin r, (#(B0.filter fun u ↦ c u = i) : ℝ) ≤ β₀ * (#(V i) : ℝ)
  hB0_sepS : ∀ b ∈ B0, ∀ s ∈ S, b ∉ H.closedBall2 s
  hB0_sepB : ∀ b₁ ∈ B0, ∀ b₂ ∈ B0, b₁ ≠ b₂ → b₂ ∉ H.closedBall3 b₁
  hsList_nodup : sList.Nodup
  hsList_mem : ∀ u : β, u ∈ sList ↔ u ∈ S
  hbList_nodup : bList.Nodup
  hbList_mem : ∀ b : β, b ∈ bList ↔ b ∈ B0
  hnbBlock_nodup : ∀ b ∈ B0, (nbBlock b).Nodup
  hnbBlock_mem : ∀ b ∈ B0, ∀ w : β, w ∈ nbBlock b ↔ w ∈ H.neighborFinset b
  hbulkList_nodup : bulkList.Nodup
  hbulkList_mem : ∀ u : β, u ∈ bulkList ↔
    u ∉ B0 ∧ u ∉ S ∧ u ∉ B0.biUnion fun b ↦ H.neighborFinset b
  horderAll_mem : ∀ u : β, u ∈ orderAll
  hEarlyS : δ₁ ≤ (δ - ε₀) ^ Δ * γ - α₀
  hEarlyNB : δ₁ ≤ (δ - ε₀) ^ Δ - (α₀ + (Δ : ℝ) * (r : ℝ) * κ * β₀)
  hq_le : ∀ i : Fin r, (q : ℝ) ≤ δ₂ * (#(V i) : ℝ)
  hδ₃_le_Q : 2 * δ₃ ≤ (δ - ε₀) ^ Δ * δ₁ - δ₂
  hδ₃_le_δ₁ : 2 * δ₃ ≤ δ₁
  hε₀_le_avail : ε₀ ≤ 2 * δ₃
  hε₀_le_good : (Δ : ℝ) * ε₀ ≤ δ₃

namespace BlowUpCfg

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {r : ℕ} {R : SimpleGraph (Fin r)} {G : SimpleGraph α} [DecidableRel G.Adj]
variable {H : SimpleGraph β} [DecidableRel H.Adj]
variable (cfg : BlowUpCfg R G H)

/-! ### Section 1: Derived Sets, Ordering, and Basic Separations -/

/-- The union of `H`-neighborhoods of all buffer vertices in `B0`. -/
def nbB0 : Finset β := cfg.B0.biUnion fun b ↦ H.neighborFinset b

/-- Concatenation of buffer-neighbor blocks in the order of `bList`. -/
def nbList : List β := cfg.bList.flatMap cfg.nbBlock

/-- The preset priority list on `V(H) \ B0`: first `S`, then `N_H(B0)`, then the bulk. -/
def order : List β := cfg.sList ++ cfg.nbList ++ cfg.bulkList

/-- Initial candidate set for `u`: `T u` if `u ∈ S`, otherwise the whole cluster `V (c u)`. -/
def initCand (u : β) : Finset α :=
  if u ∈ cfg.S then cfg.T u else cfg.V (cfg.c u)

/-- Candidate set of `u` at state `σ`: vertices of `initCand u` adjacent in `G` to all
already-embedded `H`-neighbors of `u`. -/
def cand (σ : EmbedState α β) (u : β) : Finset α :=
  (cfg.initCand u).filter fun a ↦ ∀ w ∈ H.neighborFinset u ∩ σ.dom, G.Adj (σ.val w) a

/-- Unused vertices of cluster `i` at state `σ`. -/
def freeCluster (σ : EmbedState α β) (i : Fin r) : Finset α :=
  cfg.V i \ σ.dom.image σ.val

/-- Available candidate set of `u` at state `σ`. -/
def availCand (σ : EmbedState α β) (u : β) : Finset α :=
  cfg.cand σ u ∩ cfg.freeCluster σ (cfg.c u)

/-- Good choices for embedding `v` at state `σ`: vertices in `availCand σ v` preserving
`(δ - ε₀)`-relative degree into `availCand σ y` for every unembedded neighbor `y` of `v`. -/
noncomputable def goodChoices (σ : EmbedState α β) (v : β) : Finset α :=
  @Finset.filter α (fun x ↦
    ∀ y ∈ H.neighborFinset v \ σ.dom,
      (cfg.δ - cfg.ε₀) * (#(cfg.availCand σ y) : ℝ) ≤
        (#(G.neighborFinset x ∩ cfg.availCand σ y) : ℝ))
    (Classical.decPred _) (cfg.availCand σ v)

/-- Halting predicate for Phase 1: either `q` vertices entered the queue (abort), or all of
`V(H) \ B0` and all queued vertices have been embedded. -/
def isHalted (σ : EmbedState α β) : Prop :=
  cfg.q ≤ #σ.enteredQ ∨ ((univ \ cfg.B0) ⊆ σ.dom ∧ σ.enteredQ ⊆ σ.dom)

/-- Remaining unembedded non-buffer vertices. -/
def remOrder (σ : EmbedState α β) : Finset β := (univ \ cfg.B0) \ σ.dom

/-- Arbitrary witness vertex in `α` (from nonemptiness of `V 0`). -/
noncomputable def defaultA : α := (cfg.hVne ⟨0, cfg.hr⟩).choose

/-- Arbitrary witness vertex in `β` (from exact fiber size `#W_0 = #(V 0) > 0`). -/
noncomputable def defaultB : β := by
  have hpos : 0 < #{u : β | cfg.c u = ⟨0, cfg.hr⟩} := by
    rw [cfg.hcard ⟨0, cfg.hr⟩]
    exact (cfg.hVne ⟨0, cfg.hr⟩).card_pos
  exact (card_pos.1 hpos).choose

/-- Next vertex to embed at state `σ`: first active queue vertex if any, else first remaining
vertex in `cfg.order`. -/
noncomputable def nextVertex (σ : EmbedState α β) : β :=
  if σ.activeQ.Nonempty then
    firstIn cfg.orderAll σ.activeQ cfg.defaultB
  else
    firstIn cfg.order (cfg.remOrder σ) cfg.defaultB

/-- Initial empty embedding state. -/
noncomputable def initState : EmbedState α β :=
  ⟨∅, fun _ ↦ cfg.defaultA, fun _ ↦ 0, ∅⟩

/-- Single embedding step placing `v = cfg.nextVertex σ` at `x : α` and pushing any unembedded
vertex whose available candidate set drops below `δ₁ * #(V (c u))` into `enteredQ`. -/
noncomputable def step (σ : EmbedState α β) (x : α) : EmbedState α β :=
  let v := cfg.nextVertex σ
  let dom' := insert v σ.dom
  let val' := Function.update σ.val v x
  let stepNum' := Function.update σ.stepNum v (#σ.dom)
  let σMid : EmbedState α β := ⟨dom', val', stepNum', σ.enteredQ⟩
  let newlyQ := @Finset.filter β (fun u ↦
    (#(cfg.availCand σMid u) : ℝ) < cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ))
    (Classical.decPred _) (univ \ dom')
  ⟨dom', val', stepNum', σ.enteredQ ∪ newlyQ⟩

@[simp]
theorem initState_dom : cfg.initState.dom = ∅ := rfl

@[simp]
theorem initState_enteredQ : cfg.initState.enteredQ = ∅ := rfl

@[simp]
theorem step_dom (σ : EmbedState α β) (x : α) :
    (cfg.step σ x).dom = insert (cfg.nextVertex σ) σ.dom := rfl

@[simp]
theorem step_val (σ : EmbedState α β) (x : α) :
    (cfg.step σ x).val = Function.update σ.val (cfg.nextVertex σ) x := rfl

@[simp]
theorem step_stepNum (σ : EmbedState α β) (x : α) :
    (cfg.step σ x).stepNum = Function.update σ.stepNum (cfg.nextVertex σ) (#σ.dom) := rfl

theorem order_def : cfg.order = cfg.sList ++ cfg.nbList ++ cfg.bulkList := rfl

theorem nbList_def : cfg.nbList = cfg.bList.flatMap cfg.nbBlock := rfl

theorem initCand_of_mem {u : β} (hu : u ∈ cfg.S) : cfg.initCand u = cfg.T u := by
  simp [initCand, hu]

theorem initCand_of_notMem {u : β} (hu : u ∉ cfg.S) : cfg.initCand u = cfg.V (cfg.c u) := by
  simp [initCand, hu]

theorem mem_cand_iff {σ : EmbedState α β} {u : β} {a : α} :
    a ∈ cfg.cand σ u ↔ a ∈ cfg.initCand u ∧
      ∀ w ∈ H.neighborFinset u ∩ σ.dom, G.Adj (σ.val w) a := by
  simp [cand]

theorem freeCluster_def (σ : EmbedState α β) (i : Fin r) :
    cfg.freeCluster σ i = cfg.V i \ σ.dom.image σ.val := rfl

theorem mem_freeCluster_iff {σ : EmbedState α β} {i : Fin r} {a : α} :
    a ∈ cfg.freeCluster σ i ↔ a ∈ cfg.V i ∧ a ∉ σ.dom.image σ.val := by
  simp [freeCluster]

theorem availCand_def (σ : EmbedState α β) (u : β) :
    cfg.availCand σ u = cfg.cand σ u ∩ cfg.freeCluster σ (cfg.c u) := rfl

theorem mem_availCand_iff {σ : EmbedState α β} {u : β} {a : α} :
    a ∈ cfg.availCand σ u ↔ a ∈ cfg.cand σ u ∧ a ∈ cfg.freeCluster σ (cfg.c u) := by
  simp [availCand]

theorem mem_step_enteredQ_iff {σ : EmbedState α β} {x : α} {u : β} :
    u ∈ (cfg.step σ x).enteredQ ↔
      u ∈ σ.enteredQ ∨
        (u ∉ (cfg.step σ x).dom ∧
          (#(cfg.availCand (cfg.step σ x) u) : ℝ) < cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ)) := by
  simp [step, availCand, cand, freeCluster]

theorem mem_nbB0_iff {w : β} : w ∈ cfg.nbB0 ↔ ∃ b ∈ cfg.B0, H.Adj b w := by
  simp [nbB0, mem_biUnion, mem_neighborFinset]

theorem mem_nbList_iff {w : β} : w ∈ cfg.nbList ↔ w ∈ cfg.nbB0 := by
  simp only [nbList, List.mem_flatMap, nbB0, mem_biUnion]
  constructor
  · rintro ⟨b, hb, hw⟩
    have hb0 := (cfg.hbList_mem b).1 hb
    exact ⟨b, hb0, (cfg.hnbBlock_mem b hb0 w).1 hw⟩
  · rintro ⟨b, hb0, hw⟩
    exact ⟨b, (cfg.hbList_mem b).2 hb0, (cfg.hnbBlock_mem b hb0 w).2 hw⟩

theorem disjoint_S_B0 : Disjoint cfg.S cfg.B0 := by
  rw [Finset.disjoint_left]
  intro u huS huB
  exact cfg.hB0_sepS u huB u huS (mem_closedBall2_iff.2 (Or.inl rfl))

theorem disjoint_S_nbB0 : Disjoint cfg.S cfg.nbB0 := by
  rw [Finset.disjoint_left]
  intro u huS hunb
  rcases cfg.mem_nbB0_iff.1 hunb with ⟨b, hb0, hbu⟩
  exact cfg.hB0_sepS b hb0 u huS (mem_closedBall2_iff.2 (Or.inr (Or.inl hbu.symm)))

theorem disjoint_B0_nbB0 : Disjoint cfg.B0 cfg.nbB0 := by
  rw [Finset.disjoint_left]
  intro b hb0 hbnb
  rcases cfg.mem_nbB0_iff.1 hbnb with ⟨b', hb'0, hb'b⟩
  have hne : b' ≠ b := fun h ↦ H.loopless.irrefl _ (h ▸ hb'b)
  exact (disjoint_neighbors_of_notMem_closedBall2
    (not_adj_neighbors_of_notMem_closedBall3 (cfg.hB0_sepB b' hb'0 b hb0 hne)).1).2.1 hb'b

theorem not_adj_S_nbB0 {s w : β} (hs : s ∈ cfg.S) (hw : w ∈ cfg.nbB0) : ¬ H.Adj s w := by
  rcases cfg.mem_nbB0_iff.1 hw with ⟨b, hb0, hbw⟩
  intro hsw
  exact cfg.hB0_sepS b hb0 s hs (mem_closedBall2_iff.2 (Or.inr (Or.inr ⟨w, hsw, hbw.symm⟩)))

theorem nbList_nodup : cfg.nbList.Nodup := by
  rw [nbList, List.nodup_flatMap]
  refine ⟨fun b hb ↦ cfg.hnbBlock_nodup b ((cfg.hbList_mem b).1 hb), ?_⟩
  refine cfg.hbList_nodup.imp_of_mem ?_
  intro b₁ b₂ hb₁ hb₂ hne w hw₁ hw₂
  have h1 := (cfg.hbList_mem b₁).1 hb₁
  have h2 := (cfg.hbList_mem b₂).1 hb₂
  have hdisj := (disjoint_neighbors_of_notMem_closedBall2
    (not_adj_neighbors_of_notMem_closedBall3 (cfg.hB0_sepB b₁ h1 b₂ h2 hne)).1).2.2
  exact Finset.disjoint_left.1 hdisj ((cfg.hnbBlock_mem b₁ h1 w).1 hw₁)
    ((cfg.hnbBlock_mem b₂ h2 w).1 hw₂)

theorem order_nodup : cfg.order.Nodup := by
  have h1 : (cfg.sList ++ cfg.nbList).Nodup := by
    rw [List.nodup_append]
    refine ⟨cfg.hsList_nodup, cfg.nbList_nodup, fun u hu v hv heq ↦ ?_⟩
    subst heq
    exact Finset.disjoint_left.1 cfg.disjoint_S_nbB0
      ((cfg.hsList_mem u).1 hu) (cfg.mem_nbList_iff.1 hv)
  rw [order, List.nodup_append]
  refine ⟨h1, cfg.hbulkList_nodup, fun u hu v hv heq ↦ ?_⟩
  subst heq
  have hbulk := (cfg.hbulkList_mem u).1 hv
  rcases List.mem_append.1 hu with huS | hunb
  · exact hbulk.2.1 ((cfg.hsList_mem u).1 huS)
  · exact hbulk.2.2 (cfg.mem_nbList_iff.1 hunb)

theorem mem_order_iff {u : β} : u ∈ cfg.order ↔ u ∉ cfg.B0 := by
  simp only [order, List.mem_append, cfg.hsList_mem, cfg.mem_nbList_iff, cfg.hbulkList_mem]
  constructor
  · rintro ((huS | hunb) | ⟨huB, _, _⟩)
    · exact fun huB ↦ Finset.disjoint_left.1 cfg.disjoint_S_B0 huS huB
    · exact fun huB ↦ Finset.disjoint_left.1 cfg.disjoint_B0_nbB0 huB hunb
    · exact huB
  · intro huB
    by_cases huS : u ∈ cfg.S
    · exact Or.inl (Or.inl huS)
    · by_cases hunb : u ∈ cfg.nbB0
      · exact Or.inl (Or.inr hunb)
      · exact Or.inr ⟨huB, huS, hunb⟩

theorem card_nbB0_le (i : Fin r) :
    (#cfg.nbB0 : ℝ) ≤ (cfg.Δ : ℝ) * (r : ℝ) * cfg.κ * cfg.β₀ * (#(cfg.V i) : ℝ) := by
  have h1 : #cfg.nbB0 ≤ #cfg.B0 * cfg.Δ := by
    calc
      #cfg.nbB0 ≤ ∑ b ∈ cfg.B0, #(H.neighborFinset b) := card_biUnion_le
      _ ≤ ∑ _b ∈ cfg.B0, cfg.Δ := sum_le_sum fun b _ ↦ cfg.hΔ b
      _ = #cfg.B0 * cfg.Δ := by rw [sum_const, smul_eq_mul]
  have hB0_sum : (#cfg.B0 : ℝ) = ∑ j : Fin r, (#(cfg.B0.filter fun u ↦ cfg.c u = j) : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := cfg.c) (t := univ) (fun _ _ ↦ mem_univ _)
  have hB0_le : (#cfg.B0 : ℝ) ≤ (r : ℝ) * cfg.κ * cfg.β₀ * (#(cfg.V i) : ℝ) := by
    rw [hB0_sum]
    calc
      ∑ j : Fin r, (#(cfg.B0.filter fun u ↦ cfg.c u = j) : ℝ)
          ≤ ∑ j : Fin r, cfg.β₀ * (#(cfg.V j) : ℝ) :=
        sum_le_sum fun j _ ↦ cfg.hB0_card j
      _ ≤ ∑ _j : Fin r, cfg.β₀ * (cfg.κ * (#(cfg.V i) : ℝ)) :=
        sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (cfg.hbal j i) cfg.hβ₀0.le
      _ = (r : ℝ) * cfg.κ * cfg.β₀ * (#(cfg.V i) : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h1R : (#cfg.nbB0 : ℝ) ≤ (#cfg.B0 : ℝ) * (cfg.Δ : ℝ) := by exact_mod_cast h1
  nlinarith [Nat.cast_nonneg (α := ℝ) cfg.Δ]

theorem initCand_subset (u : β) : cfg.initCand u ⊆ cfg.V (cfg.c u) := by
  by_cases hu : u ∈ cfg.S
  · simp [initCand, hu, (cfg.hT u hu).1]
  · simp [initCand, hu]

theorem cand_subset_initCand (σ : EmbedState α β) (u : β) :
    cfg.cand σ u ⊆ cfg.initCand u := filter_subset _ _

theorem availCand_subset_cand (σ : EmbedState α β) (u : β) :
    cfg.availCand σ u ⊆ cfg.cand σ u := inter_subset_left

theorem availCand_subset_V (σ : EmbedState α β) (u : β) :
    cfg.availCand σ u ⊆ cfg.V (cfg.c u) :=
  ((cfg.availCand_subset_cand σ u).trans (cfg.cand_subset_initCand σ u)).trans
    (cfg.initCand_subset u)

theorem goodChoices_subset_availCand (σ : EmbedState α β) (v : β) :
    cfg.goodChoices σ v ⊆ cfg.availCand σ v :=
  @filter_subset _ _ (Classical.decPred _) _

theorem mem_goodChoices_iff {σ : EmbedState α β} {v : β} {x : α} :
    x ∈ cfg.goodChoices σ v ↔
      x ∈ cfg.availCand σ v ∧
      ∀ y ∈ H.neighborFinset v \ σ.dom,
        (cfg.δ - cfg.ε₀) * (#(cfg.availCand σ y) : ℝ) ≤
          (#(G.neighborFinset x ∩ cfg.availCand σ y) : ℝ) := by
  simp [goodChoices]

/-! ### Section 2: `nextVertex` Properties -/

theorem nextVertex_mem_activeQ {σ : EmbedState α β} (h : σ.activeQ.Nonempty) :
    cfg.nextVertex σ ∈ σ.activeQ := by
  rcases h with ⟨u, hu⟩
  have hne : σ.activeQ.Nonempty := ⟨u, hu⟩
  simp only [nextVertex, hne, ↓reduceIte]
  exact (firstIn_mem ⟨u, cfg.horderAll_mem u, hu⟩).1

theorem nextVertex_mem_remOrder {σ : EmbedState α β} (hnot : ¬ cfg.isHalted σ)
    (hemp : ¬ σ.activeQ.Nonempty) :
    cfg.nextVertex σ ∈ cfg.remOrder σ := by
  simp only [nextVertex, hemp, ↓reduceIte]
  have hQsub : σ.enteredQ ⊆ σ.dom := by
    intro u hu
    by_contra hnotdom
    exact hemp ⟨u, mem_sdiff.2 ⟨hu, hnotdom⟩⟩
  have hnotB : ¬ (univ \ cfg.B0) ⊆ σ.dom := fun hsub ↦
    hnot (Or.inr ⟨hsub, hQsub⟩)
  rw [Finset.not_subset] at hnotB
  rcases hnotB with ⟨u, huB, hunotdom⟩
  have huOrd : u ∈ cfg.order := cfg.mem_order_iff.2 (mem_sdiff.1 huB).2
  exact (firstIn_mem ⟨u, huOrd, mem_sdiff.2 ⟨huB, hunotdom⟩⟩).1

theorem nextVertex_notMem_dom {σ : EmbedState α β} (hnot : ¬ cfg.isHalted σ) :
    cfg.nextVertex σ ∉ σ.dom := by
  by_cases hq : σ.activeQ.Nonempty
  · exact (mem_sdiff.1 (cfg.nextVertex_mem_activeQ hq)).2
  · exact (mem_sdiff.1 (cfg.nextVertex_mem_remOrder hnot hq)).2

theorem nextVertex_eq_order_getElem {σ : EmbedState α β} {k : ℕ}
    (hQ : σ.enteredQ = ∅) (hdom : σ.dom = (cfg.order.take k).toFinset)
    (hk : k < cfg.order.length) :
    cfg.nextVertex σ = cfg.order[k] := by
  have hemp : ¬ σ.activeQ.Nonempty := by simp [EmbedState.activeQ, hQ]
  simp only [nextVertex, hemp, ↓reduceIte]
  refine firstIn_eq_getElem hk (fun j hjk ↦ ?_) ?_
  · rw [remOrder, mem_sdiff, not_and_or]
    right
    rw [not_not, hdom, List.mem_toFinset]
    have hj_len : j < (cfg.order.take k).length := by simp [Nat.min_eq_left (le_of_lt hk), hjk]
    have hget : (cfg.order.take k)[j] = cfg.order[j] := List.getElem_take
    rw [← hget]
    exact List.getElem_mem hj_len
  · rw [remOrder, mem_sdiff, mem_sdiff]
    refine ⟨⟨mem_univ _, (cfg.mem_order_iff.1 (List.getElem_mem hk))⟩, ?_⟩
    rw [hdom, List.mem_toFinset]
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hget⟩
    have hjk : j < k := by
      have : (cfg.order.take k).length ≤ k := List.length_take_le k cfg.order
      omega
    rw [List.getElem_take] at hget
    have heq : j = k := (cfg.order_nodup.getElem_inj_iff (i := j) (j := k)
      (hi := by omega) (hj := hk)).1 hget
    omega

/-! ### Section 3: Exact One-Step Candidate-Set Updates -/

theorem cand_step_adj {σ : EmbedState α β} {x : α} {y : β}
    (hvnot : cfg.nextVertex σ ∉ σ.dom) (hadj : H.Adj (cfg.nextVertex σ) y) :
    cfg.cand (cfg.step σ x) y = G.neighborFinset x ∩ cfg.cand σ y := by
  set v := cfg.nextVertex σ
  ext a
  simp only [cand, step_dom, step_val, mem_filter, mem_inter, mem_neighborFinset, mem_insert]
  constructor
  · rintro ⟨hinit, hall⟩
    refine ⟨?_, hinit, fun w ⟨hw, hwdom⟩ ↦ ?_⟩
    · have h1 := hall v ⟨hadj.symm, Or.inl rfl⟩
      simpa only [v, Function.update_self] using h1
    · have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hwdom)
      have h1 := hall w ⟨hw, Or.inr hwdom⟩
      rwa [Function.update_of_ne hwne] at h1
  · rintro ⟨hxa, hinit, hall⟩
    refine ⟨hinit, fun w ⟨hw, hwdom⟩ ↦ ?_⟩
    rcases hwdom with rfl | hwdom
    · simpa only [Function.update_self] using hxa
    · have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hwdom)
      rw [Function.update_of_ne hwne]
      exact hall w ⟨hw, hwdom⟩

theorem cand_step_not_adj {σ : EmbedState α β} {x : α} {y : β}
    (hvnot : cfg.nextVertex σ ∉ σ.dom) (hnadj : ¬ H.Adj (cfg.nextVertex σ) y) :
    cfg.cand (cfg.step σ x) y = cfg.cand σ y := by
  set v := cfg.nextVertex σ
  ext a
  simp only [cand, step_dom, step_val, mem_filter, mem_inter, mem_neighborFinset, mem_insert]
  refine and_congr_right fun _ ↦ ⟨fun hall w ⟨hw, hwdom⟩ ↦ ?_, fun hall w ⟨hw, hwdom⟩ ↦ ?_⟩
  · have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hwdom)
    have h1 := hall w ⟨hw, Or.inr hwdom⟩
    rwa [Function.update_of_ne hwne] at h1
  · rcases hwdom with rfl | hwdom
    · exact absurd hw.symm hnadj
    · have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hwdom)
      rw [Function.update_of_ne hwne]
      exact hall w ⟨hw, hwdom⟩

theorem image_step_val {σ : EmbedState α β} {x : α} (hvnot : cfg.nextVertex σ ∉ σ.dom) :
    (cfg.step σ x).dom.image (cfg.step σ x).val = insert x (σ.dom.image σ.val) := by
  ext a
  simp only [step_dom, step_val, mem_image, mem_insert]
  constructor
  · rintro ⟨u, rfl | hudom, rfl⟩
    · exact Or.inl (by simp)
    · have hne : u ≠ cfg.nextVertex σ := fun h ↦ hvnot (h ▸ hudom)
      rw [Function.update_of_ne hne]
      exact Or.inr ⟨u, hudom, rfl⟩
  · rintro (rfl | ⟨u, hudom, rfl⟩)
    · exact ⟨cfg.nextVertex σ, Or.inl rfl, by simp⟩
    · have hne : u ≠ cfg.nextVertex σ := fun h ↦ hvnot (h ▸ hudom)
      exact ⟨u, Or.inr hudom, by rw [Function.update_of_ne hne]⟩

theorem freeCluster_step_eq {σ : EmbedState α β} {x : α} {i : Fin r}
    (hvnot : cfg.nextVertex σ ∉ σ.dom) :
    cfg.freeCluster (cfg.step σ x) i = (cfg.freeCluster σ i).erase x := by
  ext a
  simp only [freeCluster, cfg.image_step_val hvnot, mem_sdiff, mem_insert, mem_erase, not_or]
  tauto

theorem freeCluster_step_of_ne {σ : EmbedState α β} {x : α} {i : Fin r}
    (hvnot : cfg.nextVertex σ ∉ σ.dom) (hxV : x ∈ cfg.V (cfg.c (cfg.nextVertex σ)))
    (hne : cfg.c (cfg.nextVertex σ) ≠ i) :
    cfg.freeCluster (cfg.step σ x) i = cfg.freeCluster σ i := by
  rw [cfg.freeCluster_step_eq hvnot]
  refine erase_eq_of_notMem fun hx ↦ ?_
  exact Finset.disjoint_left.1 (cfg.hdisj _ _ hne) hxV (mem_sdiff.1 hx).1

theorem availCand_step_adj {σ : EmbedState α β} {x : α} {y : β}
    (hvnot : cfg.nextVertex σ ∉ σ.dom) (hxV : x ∈ cfg.V (cfg.c (cfg.nextVertex σ)))
    (hadj : H.Adj (cfg.nextVertex σ) y) :
    cfg.availCand (cfg.step σ x) y = G.neighborFinset x ∩ cfg.availCand σ y := by
  have hcne : cfg.c (cfg.nextVertex σ) ≠ cfg.c y :=
    R.ne_of_adj (cfg.c.map_rel hadj)
  simp only [availCand, cfg.cand_step_adj hvnot hadj, cfg.freeCluster_step_of_ne hvnot hxV hcne,
    inter_assoc]

theorem availCand_step_not_adj_same {σ : EmbedState α β} {x : α} {y : β}
    (hvnot : cfg.nextVertex σ ∉ σ.dom) (hnadj : ¬ H.Adj (cfg.nextVertex σ) y) :
    cfg.availCand (cfg.step σ x) y = (cfg.availCand σ y).erase x := by
  ext a
  simp only [availCand, cfg.cand_step_not_adj hvnot hnadj, cfg.freeCluster_step_eq hvnot,
    mem_inter, mem_erase]
  tauto

theorem availCand_step_not_adj_ne {σ : EmbedState α β} {x : α} {y : β}
    (hvnot : cfg.nextVertex σ ∉ σ.dom) (hxV : x ∈ cfg.V (cfg.c (cfg.nextVertex σ)))
    (hnadj : ¬ H.Adj (cfg.nextVertex σ) y) (hcne : cfg.c (cfg.nextVertex σ) ≠ cfg.c y) :
    cfg.availCand (cfg.step σ x) y = cfg.availCand σ y := by
  simp only [availCand, cfg.cand_step_not_adj hvnot hnadj,
    cfg.freeCluster_step_of_ne hvnot hxV hcne]

/-! ### Section 4: Closed-Form Deterministic Invariant (`EmbedInv`) -/

/-- Closed-form invariant preserved at every step of the randomized greedy embedding algorithm. -/
structure EmbedInv (σ : EmbedState α β) : Prop where
  injOn : Set.InjOn σ.val (σ.dom : Set β)
  mem_initCand : ∀ u ∈ σ.dom, σ.val u ∈ cfg.initCand u
  map_adj : ∀ u ∈ σ.dom, ∀ w ∈ σ.dom, H.Adj u w → G.Adj (σ.val u) (σ.val w)
  stepNum_lt : ∀ u ∈ σ.dom, σ.stepNum u < #σ.dom
  stepNum_inj : Set.InjOn σ.stepNum (σ.dom : Set β)
  buf_sub_Q : σ.dom ∩ cfg.B0 ⊆ σ.enteredQ
  notQ_avail : ∀ u ∉ σ.dom, u ∉ σ.enteredQ →
    cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ) ≤ (#(cfg.availCand σ u) : ℝ)
  inQ_avail : ∀ u ∉ σ.dom, u ∈ σ.enteredQ →
    (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ σ.dom)) *
        (cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ)) -
      (#(σ.dom ∩ σ.enteredQ) : ℝ) - 1 ≤ (#(cfg.availCand σ u) : ℝ)
  early_avail : ∀ u ∉ σ.dom,
    (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ σ.dom)) * (#(cfg.initCand u) : ℝ) -
      (#(σ.dom.filter fun w ↦ cfg.c w = cfg.c u) : ℝ) ≤ (#(cfg.availCand σ u) : ℝ)

theorem embedInv_init : cfg.EmbedInv cfg.initState := by
  have hδ₁_le_γ : cfg.δ₁ ≤ cfg.γ := by
    have hpow : (cfg.δ - cfg.ε₀) ^ cfg.Δ ≤ 1 :=
      pow_le_one₀ (by linarith [cfg.hε₀_half, cfg.hδ0]) (by linarith [cfg.hδ1, cfg.hε₀0])
    nlinarith [cfg.hEarlyS, cfg.hα₀0, cfg.hγ0]
  have hδ₁_le_one : cfg.δ₁ ≤ 1 := hδ₁_le_γ.trans cfg.hγ1
  have havail : ∀ u : β, cfg.availCand cfg.initState u = cfg.initCand u := fun u ↦ by
    ext a
    simp only [availCand, cand, freeCluster, initState, mem_inter, mem_filter, inter_empty,
      notMem_empty, false_imp_iff, implies_true, and_true, image_empty, sdiff_empty,
      and_iff_left_iff_imp]
    exact fun h ↦ cfg.initCand_subset u h
  refine ⟨by simp [initState], by simp [initState], by simp [initState], by simp [initState],
    by simp [initState], by simp [initState], ?_, by simp [initState], ?_⟩
  · intro u _ _
    rw [havail u]
    by_cases huS : u ∈ cfg.S
    · simp only [initCand, huS, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right hδ₁_le_γ (Nat.cast_nonneg _)).trans (cfg.hT u huS).2
    · simp only [initCand, huS, ↓reduceIte]
      nlinarith [Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c u))]
  · intro u _
    rw [havail u]
    simp [initState]

theorem embedInv_step {σ : EmbedState α β} {x : α}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ)
    (hx : x ∈ cfg.goodChoices σ (cfg.nextVertex σ)) :
    cfg.EmbedInv (cfg.step σ x) := by
  set v := cfg.nextVertex σ
  have hvnot : v ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
  have hx_avail : x ∈ cfg.availCand σ v := cfg.goodChoices_subset_availCand σ v hx
  have hx_cand : x ∈ cfg.cand σ v := cfg.availCand_subset_cand σ v hx_avail
  have hx_init : x ∈ cfg.initCand v := cfg.cand_subset_initCand σ v hx_cand
  have hx_V : x ∈ cfg.V (cfg.c v) := cfg.initCand_subset v hx_init
  have hx_free : x ∈ cfg.freeCluster σ (cfg.c v) := (mem_inter.1 hx_avail).2
  have hx_notimg : x ∉ σ.dom.image σ.val := (mem_sdiff.1 hx_free).2
  have hx_good := (cfg.mem_goodChoices_iff.1 hx).2
  have hde0 : 0 ≤ cfg.δ - cfg.ε₀ := by linarith [cfg.hε₀_half, cfg.hδ0]
  have hde1 : cfg.δ - cfg.ε₀ ≤ 1 := by linarith [cfg.hδ1, cfg.hε₀0]
  have hQsub : σ.enteredQ ⊆ (cfg.step σ x).enteredQ := subset_union_left
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- injOn
    intro u hu w hw heq
    simp only [step_dom, coe_insert, Set.mem_insert_iff, mem_coe] at hu hw
    simp only [step_val] at heq
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · rfl
    · have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hw)
      rw [Function.update_self, Function.update_of_ne hwne] at heq
      exact absurd (heq ▸ mem_image_of_mem σ.val hw) hx_notimg
    · have hune : u ≠ v := fun h ↦ hvnot (h ▸ hu)
      rw [Function.update_self, Function.update_of_ne hune] at heq
      exact absurd (heq.symm ▸ mem_image_of_mem σ.val hu) hx_notimg
    · have hune : u ≠ v := fun h ↦ hvnot (h ▸ hu)
      have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hw)
      rw [Function.update_of_ne hune, Function.update_of_ne hwne] at heq
      exact hinv.injOn hu hw heq
  · -- mem_initCand
    intro u hu
    simp only [step_dom, mem_insert, step_val] at hu ⊢
    rcases hu with rfl | hu
    · simpa using hx_init
    · have hune : u ≠ v := fun h ↦ hvnot (h ▸ hu)
      rw [Function.update_of_ne hune]
      exact hinv.mem_initCand u hu
  · -- map_adj
    intro u hu w hw hadj
    simp only [step_dom, mem_insert, step_val] at hu hw ⊢
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · exact absurd hadj (H.loopless.irrefl _)
    · have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hw)
      rw [Function.update_self, Function.update_of_ne hwne]
      exact ((mem_filter.1 hx_cand).2 w
        (mem_inter.2 ⟨(mem_neighborFinset H v w).2 hadj, hw⟩)).symm
    · have hune : u ≠ v := fun h ↦ hvnot (h ▸ hu)
      rw [Function.update_self, Function.update_of_ne hune]
      exact (mem_filter.1 hx_cand).2 u
        (mem_inter.2 ⟨(mem_neighborFinset H v u).2 hadj.symm, hu⟩)
    · have hune : u ≠ v := fun h ↦ hvnot (h ▸ hu)
      have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hw)
      rw [Function.update_of_ne hune, Function.update_of_ne hwne]
      exact hinv.map_adj u hu w hw hadj
  · -- stepNum_lt
    intro u hu
    simp only [step_dom, mem_insert, step_stepNum] at hu ⊢
    rw [card_insert_of_notMem (cfg.nextVertex_notMem_dom hnot)]
    rcases hu with rfl | hu
    · simp
    · have hune : u ≠ v := fun h ↦ hvnot (h ▸ hu)
      rw [Function.update_of_ne hune]
      exact Nat.lt_succ_of_lt (hinv.stepNum_lt u hu)
  · -- stepNum_inj
    intro u hu w hw heq
    simp only [step_dom, coe_insert, Set.mem_insert_iff, mem_coe] at hu hw
    simp only [step_stepNum] at heq
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · rfl
    · have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hw)
      rw [Function.update_self, Function.update_of_ne hwne] at heq
      have hlt := hinv.stepNum_lt w hw
      omega
    · have hune : u ≠ v := fun h ↦ hvnot (h ▸ hu)
      rw [Function.update_self, Function.update_of_ne hune] at heq
      have hlt := hinv.stepNum_lt u hu
      omega
    · have hune : u ≠ v := fun h ↦ hvnot (h ▸ hu)
      have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hw)
      rw [Function.update_of_ne hune, Function.update_of_ne hwne] at heq
      exact hinv.stepNum_inj hu hw heq
  · -- buf_sub_Q
    intro u hu
    rcases mem_inter.1 hu with ⟨hudom, huB⟩
    rcases mem_insert.1 hudom with rfl | hudom
    · by_cases hq : σ.activeQ.Nonempty
      · exact hQsub (mem_sdiff.1 (cfg.nextVertex_mem_activeQ hq)).1
      · exact absurd huB (mem_sdiff.1 (mem_sdiff.1 (cfg.nextVertex_mem_remOrder hnot hq)).1).2
    · exact hQsub (hinv.buf_sub_Q (mem_inter.2 ⟨hudom, huB⟩))
  · -- notQ_avail
    intro u hunotdom hunotQ
    by_contra hlt
    push Not at hlt
    have hmem : u ∈ (cfg.step σ x).enteredQ := by
      simp only [step, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      exact Or.inr ⟨hunotdom, hlt⟩
    exact hunotQ hmem
  · -- inQ_avail
    intro u hunotdom huQ'
    have hunotdom_old : u ∉ σ.dom := fun h ↦ hunotdom (mem_insert_of_mem h)
    have hdomQ_mono : #(σ.dom ∩ σ.enteredQ) ≤ #((cfg.step σ x).dom ∩ (cfg.step σ x).enteredQ) :=
      card_le_card (inter_subset_inter (subset_insert _ _) hQsub)
    by_cases huQ : u ∈ σ.enteredQ
    · -- u was ALREADY in enteredQ \ dom, so activeQ σ was nonempty and v ∈ σ.enteredQ!
      have hvQ : v ∈ σ.enteredQ :=
        (mem_sdiff.1 (cfg.nextVertex_mem_activeQ ⟨u, mem_sdiff.2 ⟨huQ, hunotdom_old⟩⟩)).1
      have hdomQ_inc : #(σ.dom ∩ σ.enteredQ) + 1 ≤
          #((cfg.step σ x).dom ∩ (cfg.step σ x).enteredQ) := by
        have hsub : insert v (σ.dom ∩ σ.enteredQ) ⊆
            (cfg.step σ x).dom ∩ (cfg.step σ x).enteredQ := by
          refine insert_subset (mem_inter.2 ⟨mem_insert_self _ _, hQsub hvQ⟩) ?_
          exact inter_subset_inter (subset_insert _ _) hQsub
        have hvnotinter : v ∉ σ.dom ∩ σ.enteredQ := fun h ↦ hvnot (mem_inter.1 h).1
        simpa [card_insert_of_notMem hvnotinter] using card_le_card hsub
      have hold := hinv.inQ_avail u hunotdom_old huQ
      by_cases hadj : H.Adj v u
      · have hnb_eq : H.neighborFinset u ∩ (cfg.step σ x).dom =
            insert v (H.neighborFinset u ∩ σ.dom) := by
          ext w
          simp only [step_dom, mem_inter, mem_insert, mem_neighborFinset]
          constructor
          · rintro ⟨hw, rfl | h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hw, h2⟩
          · rintro (rfl | ⟨hw, h2⟩)
            · exact ⟨hadj.symm, Or.inl rfl⟩
            · exact ⟨hw, Or.inr h2⟩
        have hvnotnb : v ∉ H.neighborFinset u ∩ σ.dom := fun h ↦ hvnot (mem_inter.1 h).2
        have hcard_nb : #(H.neighborFinset u ∩ (cfg.step σ x).dom) =
            #(H.neighborFinset u ∩ σ.dom) + 1 := by
          rw [hnb_eq, card_insert_of_notMem hvnotnb]
        have hu_nb : u ∈ H.neighborFinset v \ σ.dom :=
          mem_sdiff.2 ⟨(mem_neighborFinset H v u).2 hadj, hunotdom_old⟩
        have hgood_u := hx_good u hu_nb
        rw [cfg.availCand_step_adj hvnot hx_V hadj, hcard_nb, pow_succ']
        have hdomQ_R : (#(σ.dom ∩ σ.enteredQ) : ℝ) ≤
            (#((cfg.step σ x).dom ∩ (cfg.step σ x).enteredQ) : ℝ) := by
          exact_mod_cast hdomQ_mono
        nlinarith [Nat.cast_nonneg (α := ℝ) #(σ.dom ∩ σ.enteredQ)]
      · have hnb_eq : H.neighborFinset u ∩ (cfg.step σ x).dom = H.neighborFinset u ∩ σ.dom := by
          ext w
          simp only [step_dom, mem_inter, mem_insert, mem_neighborFinset]
          constructor
          · rintro ⟨hw, rfl | h2⟩
            · exact absurd hw.symm hadj
            · exact ⟨hw, h2⟩
          · rintro ⟨hw, h2⟩
            exact ⟨hw, Or.inr h2⟩
        rw [cfg.availCand_step_not_adj_same hvnot hadj, hnb_eq]
        have herase : (#(cfg.availCand σ u) : ℝ) - 1 ≤ (#((cfg.availCand σ u).erase x) : ℝ) := by
          have h1 : #(cfg.availCand σ u) ≤ #((cfg.availCand σ u).erase x) + 1 := by
            by_cases hmem : x ∈ cfg.availCand σ u
            · rw [card_erase_add_one hmem]
            · rw [erase_eq_of_notMem hmem]; omega
          have h1R : (#(cfg.availCand σ u) : ℝ) ≤ (#((cfg.availCand σ u).erase x) : ℝ) + 1 := by
            exact_mod_cast h1
          linarith
        have hincR : (#(σ.dom ∩ σ.enteredQ) : ℝ) + 1 ≤
            (#((cfg.step σ x).dom ∩ (cfg.step σ x).enteredQ) : ℝ) := by
          exact_mod_cast hdomQ_inc
        linarith
    · -- u was NOT in σ.enteredQ before this step!
      have hold : cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ) ≤ (#(cfg.availCand σ u) : ℝ) :=
        hinv.notQ_avail u hunotdom_old huQ
      by_cases hadj : H.Adj v u
      · have hv_mem : v ∈ H.neighborFinset u ∩ (cfg.step σ x).dom :=
          mem_inter.2 ⟨(mem_neighborFinset H u v).2 hadj.symm, mem_insert_self _ _⟩
        have hpos_nb : 1 ≤ #(H.neighborFinset u ∩ (cfg.step σ x).dom) :=
          card_pos.2 ⟨v, hv_mem⟩
        have hpow_le : (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ (cfg.step σ x).dom)) ≤
            cfg.δ - cfg.ε₀ := by
          calc
            (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ (cfg.step σ x).dom))
                ≤ (cfg.δ - cfg.ε₀) ^ 1 := pow_le_pow_of_le_one hde0 hde1 hpos_nb
            _ = cfg.δ - cfg.ε₀ := pow_one _
        have hu_nb : u ∈ H.neighborFinset v \ σ.dom :=
          mem_sdiff.2 ⟨(mem_neighborFinset H v u).2 hadj, hunotdom_old⟩
        have hgood_u := hx_good u hu_nb
        rw [cfg.availCand_step_adj hvnot hx_V hadj]
        have hnonneg : 0 ≤ cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ) :=
          mul_nonneg cfg.hδ₁0.le (Nat.cast_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) #((cfg.step σ x).dom ∩ (cfg.step σ x).enteredQ)]
      · rw [cfg.availCand_step_not_adj_same hvnot hadj]
        have herase : (#(cfg.availCand σ u) : ℝ) - 1 ≤ (#((cfg.availCand σ u).erase x) : ℝ) := by
          have h1 : #(cfg.availCand σ u) ≤ #((cfg.availCand σ u).erase x) + 1 := by
            by_cases hmem : x ∈ cfg.availCand σ u
            · rw [card_erase_add_one hmem]
            · rw [erase_eq_of_notMem hmem]; omega
          have h1R : (#(cfg.availCand σ u) : ℝ) ≤ (#((cfg.availCand σ u).erase x) : ℝ) + 1 := by
            exact_mod_cast h1
          linarith
        have hpow_le : (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ (cfg.step σ x).dom)) ≤ 1 :=
          pow_le_one₀ hde0 hde1
        have hnonneg : 0 ≤ cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ) :=
          mul_nonneg cfg.hδ₁0.le (Nat.cast_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) #((cfg.step σ x).dom ∩ (cfg.step σ x).enteredQ)]
  · -- early_avail
    intro u hunotdom
    have hunotdom_old : u ∉ σ.dom := fun h ↦ hunotdom (mem_insert_of_mem h)
    have hold := hinv.early_avail u hunotdom_old
    by_cases hadj : H.Adj v u
    · have hcne : cfg.c v ≠ cfg.c u := R.ne_of_adj (cfg.c.map_rel hadj)
      have hnb_eq : H.neighborFinset u ∩ (cfg.step σ x).dom =
          insert v (H.neighborFinset u ∩ σ.dom) := by
        ext w
        simp only [step_dom, mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨hw, rfl | h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hw, h2⟩
        · rintro (rfl | ⟨hw, h2⟩)
          · exact ⟨hadj.symm, Or.inl rfl⟩
          · exact ⟨hw, Or.inr h2⟩
      have hvnotnb : v ∉ H.neighborFinset u ∩ σ.dom := fun h ↦ hvnot (mem_inter.1 h).2
      have hcard_nb : #(H.neighborFinset u ∩ (cfg.step σ x).dom) =
          #(H.neighborFinset u ∩ σ.dom) + 1 := by
        rw [hnb_eq, card_insert_of_notMem hvnotnb]
      have hfilt_eq : (cfg.step σ x).dom.filter (fun w ↦ cfg.c w = cfg.c u) =
          σ.dom.filter (fun w ↦ cfg.c w = cfg.c u) := by
        ext w
        simp only [step_dom, mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | h2, hc⟩
          · exact absurd hc hcne
          · exact ⟨h2, hc⟩
        · rintro ⟨h2, hc⟩
          exact ⟨Or.inr h2, hc⟩
      have hu_nb : u ∈ H.neighborFinset v \ σ.dom :=
        mem_sdiff.2 ⟨(mem_neighborFinset H v u).2 hadj, hunotdom_old⟩
      have hgood_u := hx_good u hu_nb
      rw [cfg.availCand_step_adj hvnot hx_V hadj, hcard_nb, pow_succ', hfilt_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) #(σ.dom.filter fun w ↦ cfg.c w = cfg.c u)]
    · have hnb_eq : H.neighborFinset u ∩ (cfg.step σ x).dom = H.neighborFinset u ∩ σ.dom := by
        ext w
        simp only [step_dom, mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨hw, rfl | h2⟩
          · exact absurd hw.symm hadj
          · exact ⟨hw, h2⟩
        · rintro ⟨hw, h2⟩
          exact ⟨hw, Or.inr h2⟩
      by_cases hceq : cfg.c v = cfg.c u
      · have hfilt_eq : (cfg.step σ x).dom.filter (fun w ↦ cfg.c w = cfg.c u) =
            insert v (σ.dom.filter fun w ↦ cfg.c w = cfg.c u) := by
          ext w
          simp only [step_dom, mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | h2, hc⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h2, hc⟩
          · rintro (rfl | ⟨h2, hc⟩)
            · exact ⟨Or.inl rfl, hceq⟩
            · exact ⟨Or.inr h2, hc⟩
        have hvnotf : v ∉ σ.dom.filter (fun w ↦ cfg.c w = cfg.c u) :=
          fun h ↦ hvnot (mem_filter.1 h).1
        have hcard_f : #((cfg.step σ x).dom.filter fun w ↦ cfg.c w = cfg.c u) =
            #(σ.dom.filter fun w ↦ cfg.c w = cfg.c u) + 1 := by
          rw [hfilt_eq, card_insert_of_notMem hvnotf]
        rw [cfg.availCand_step_not_adj_same hvnot hadj, hnb_eq, hcard_f]
        have herase : (#(cfg.availCand σ u) : ℝ) - 1 ≤ (#((cfg.availCand σ u).erase x) : ℝ) := by
          have h1 : #(cfg.availCand σ u) ≤ #((cfg.availCand σ u).erase x) + 1 := by
            by_cases hmem : x ∈ cfg.availCand σ u
            · rw [card_erase_add_one hmem]
            · rw [erase_eq_of_notMem hmem]; omega
          have h1R : (#(cfg.availCand σ u) : ℝ) ≤ (#((cfg.availCand σ u).erase x) : ℝ) + 1 := by
            exact_mod_cast h1
          linarith
        push_cast
        linarith
      · have hfilt_eq : (cfg.step σ x).dom.filter (fun w ↦ cfg.c w = cfg.c u) =
            σ.dom.filter (fun w ↦ cfg.c w = cfg.c u) := by
          ext w
          simp only [step_dom, mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | h2, hc⟩
            · exact absurd hc hceq
            · exact ⟨h2, hc⟩
          · rintro ⟨h2, hc⟩
            exact ⟨Or.inr h2, hc⟩
        rw [cfg.availCand_step_not_adj_ne hvnot hx_V hadj hceq, hnb_eq, hfilt_eq]
        exact hold

/-! ### Section 5: Nonemptiness of `goodChoices` and Early Queue-Free Prefix -/

theorem availCand_ge_two_delta3 {σ : EmbedState α β}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ) {u : β} (hu : u ∉ σ.dom) :
    2 * cfg.δ₃ * (#(cfg.V (cfg.c u)) : ℝ) ≤ (#(cfg.availCand σ u) : ℝ) := by
  have hQlt : #σ.enteredQ < cfg.q := Nat.lt_of_not_ge fun h ↦ hnot (Or.inl h)
  by_cases huQ : u ∈ σ.enteredQ
  · have h1 := hinv.inQ_avail u hu huQ
    have hnb_le : #(H.neighborFinset u ∩ σ.dom) ≤ cfg.Δ :=
      (card_le_card inter_subset_left).trans (cfg.hΔ u)
    have hde0 : 0 ≤ cfg.δ - cfg.ε₀ := by linarith [cfg.hε₀_half, cfg.hδ0]
    have hde1 : cfg.δ - cfg.ε₀ ≤ 1 := by linarith [cfg.hδ1, cfg.hε₀0]
    have hpow : (cfg.δ - cfg.ε₀) ^ cfg.Δ ≤ (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ σ.dom)) :=
      pow_le_pow_of_le_one hde0 hde1 hnb_le
    have hdomQ_le : #(σ.dom ∩ σ.enteredQ) + 1 ≤ cfg.q :=
      Nat.succ_le_of_lt ((card_le_card inter_subset_right).trans_lt hQlt)
    have hdomQ_R : (#(σ.dom ∩ σ.enteredQ) : ℝ) + 1 ≤ cfg.δ₂ * (#(cfg.V (cfg.c u)) : ℝ) := by
      have hcast : (#(σ.dom ∩ σ.enteredQ) : ℝ) + 1 ≤ (cfg.q : ℝ) := by exact_mod_cast hdomQ_le
      exact hcast.trans (cfg.hq_le (cfg.c u))
    have hmul : (cfg.δ - cfg.ε₀) ^ cfg.Δ * (cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ)) ≤
        (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ σ.dom)) *
          (cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg cfg.hδ₁0.le (Nat.cast_nonneg _))
    nlinarith [cfg.hδ₃_le_Q, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c u))]
  · have h1 := hinv.notQ_avail u hu huQ
    nlinarith [cfg.hδ₃_le_δ₁, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c u))]

theorem card_goodChoices_ge {σ : EmbedState α β}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ) :
    cfg.δ₃ * (#(cfg.V (cfg.c (cfg.nextVertex σ))) : ℝ) ≤
      (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) := by
  classical
  let v := cfg.nextVertex σ
  have hvnot : v ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
  have havail_v := cfg.availCand_ge_two_delta3 hinv hnot hvnot
  let Y := H.neighborFinset v \ σ.dom
  let bad := (cfg.V (cfg.c v)).filter fun a ↦
    ∃ y ∈ Y, (#(G.neighborFinset a ∩ cfg.availCand σ y) : ℝ) <
      (cfg.δ - cfg.ε₀) * (#(cfg.availCand σ y) : ℝ)
  have hbad_le : (#bad : ℝ) ≤ (#Y : ℝ) * ((#(cfg.V (cfg.c v)) : ℝ) * cfg.ε₀) := by
    refine card_union_bad_neighbors_le Y (fun y ↦ cfg.V (cfg.c y)) (fun y ↦ cfg.availCand σ y)
      (cfg.hVne (cfg.c v)) ?_ (fun y _ ↦ cfg.hVne (cfg.c y))
      (fun y _ ↦ cfg.availCand_subset_V σ y) ?_
    · intro y hy
      exact cfg.hsr _ _ (cfg.c.map_rel ((mem_neighborFinset H v y).1 (mem_sdiff.1 hy).1))
    · intro y hy
      have h2 := cfg.availCand_ge_two_delta3 hinv hnot (mem_sdiff.1 hy).2
      nlinarith [cfg.hε₀_le_avail, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c y))]
  have hY_le : (#Y : ℝ) ≤ (cfg.Δ : ℝ) := by
    exact_mod_cast (card_le_card sdiff_subset).trans (cfg.hΔ v)
  have hsub : cfg.availCand σ v \ bad ⊆ cfg.goodChoices σ v := by
    intro a ha
    rcases mem_sdiff.1 ha with ⟨ha_avail, ha_notbad⟩
    rw [cfg.mem_goodChoices_iff]
    refine ⟨ha_avail, fun y hy ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact ha_notbad (mem_filter.2 ⟨cfg.availCand_subset_V σ v ha_avail, y, hy, hlt⟩)
  have hcard_diff : (#(cfg.availCand σ v) : ℝ) - (#bad : ℝ) ≤ (#(cfg.goodChoices σ v) : ℝ) := by
    have h1 : #(cfg.availCand σ v) ≤ #(cfg.availCand σ v \ bad) + #bad :=
      card_le_card_sdiff_add_card
    have h2 : #(cfg.availCand σ v \ bad) ≤ #(cfg.goodChoices σ v) := card_le_card hsub
    have h12 : (#(cfg.availCand σ v) : ℝ) ≤ (#(cfg.goodChoices σ v) : ℝ) + (#bad : ℝ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    linarith
  have hbad_le2 : (#bad : ℝ) ≤ cfg.δ₃ * (#(cfg.V (cfg.c v)) : ℝ) := by
    have hmul : (#Y : ℝ) * ((#(cfg.V (cfg.c v)) : ℝ) * cfg.ε₀) ≤
        (cfg.Δ : ℝ) * ((#(cfg.V (cfg.c v)) : ℝ) * cfg.ε₀) :=
      mul_le_mul_of_nonneg_right hY_le (mul_nonneg (Nat.cast_nonneg _) cfg.hε₀0.le)
    nlinarith [cfg.hε₀_le_good, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c v))]
  linarith

theorem goodChoices_nonempty {σ : EmbedState α β}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ) :
    (cfg.goodChoices σ (cfg.nextVertex σ)).Nonempty := by
  have hge := cfg.card_goodChoices_ge hinv hnot
  have hpos : (0 : ℝ) < (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) :=
    (mul_pos cfg.hδ₃0 (Nat.cast_pos.2 (cfg.hVne _).card_pos)).trans_le hge
  exact card_pos.1 (Nat.cast_pos.1 hpos)

theorem not_isHalted_of_prefix {σ : EmbedState α β} {k : ℕ}
    (hQ : σ.enteredQ = ∅) (hdom : σ.dom = (cfg.order.take k).toFinset)
    (hk : k < cfg.order.length) : ¬ cfg.isHalted σ := by
  rintro (hq | ⟨hsub, _⟩)
  · rw [hQ, card_empty] at hq
    have := cfg.hq_pos; omega
  · have hmem : cfg.order[k] ∈ univ \ cfg.B0 :=
      mem_sdiff.2 ⟨mem_univ _, cfg.mem_order_iff.1 (List.getElem_mem hk)⟩
    have hdom_mem : cfg.order[k] ∈ (cfg.order.take k).toFinset := hdom ▸ hsub hmem
    rw [List.mem_toFinset, List.mem_iff_getElem] at hdom_mem
    rcases hdom_mem with ⟨j, hj, hget⟩
    have hjk : j < k := by
      have := List.length_take_le k cfg.order; omega
    rw [List.getElem_take] at hget
    have heq : j = k := (cfg.order_nodup.getElem_inj_iff (i := j) (j := k)
      (hi := by omega) (hj := hk)).1 hget
    omega

theorem step_prefix_early {σ : EmbedState α β} {k : ℕ} {x : α}
    (hinv : cfg.EmbedInv σ) (hQ : σ.enteredQ = ∅)
    (hdom : σ.dom = (cfg.order.take k).toFinset)
    (hk : k < cfg.sList.length + cfg.nbList.length)
    (hx : x ∈ cfg.goodChoices σ (cfg.nextVertex σ)) :
    (cfg.step σ x).enteredQ = ∅ ∧
      (cfg.step σ x).dom = (cfg.order.take (k + 1)).toFinset := by
  have hk_ord : k < cfg.order.length := by
    simp only [order, List.length_append]; omega
  have hnot := cfg.not_isHalted_of_prefix hQ hdom hk_ord
  have hinv' := cfg.embedInv_step hinv hnot hx
  have hnext : cfg.nextVertex σ = cfg.order[k] := cfg.nextVertex_eq_order_getElem hQ hdom hk_ord
  have hdom' : (cfg.step σ x).dom = (cfg.order.take (k + 1)).toFinset := by
    rw [step_dom, hnext, hdom, List.take_succ_eq_append_getElem hk_ord, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, union_insert, union_empty]
  refine ⟨?_, hdom'⟩
  have hde0 : 0 ≤ cfg.δ - cfg.ε₀ := by linarith [cfg.hε₀_half, cfg.hδ0]
  have hde1 : cfg.δ - cfg.ε₀ ≤ 1 := by linarith [cfg.hδ1, cfg.hε₀0]
  have hnewly : ∀ u ∉ (cfg.step σ x).dom,
      cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ) ≤ (#(cfg.availCand (cfg.step σ x) u) : ℝ) := by
    intro u hunotdom
    have hearly := hinv'.early_avail u hunotdom
    have hnb_le : #(H.neighborFinset u ∩ (cfg.step σ x).dom) ≤ cfg.Δ :=
      (card_le_card inter_subset_left).trans (cfg.hΔ u)
    have hpow : (cfg.δ - cfg.ε₀) ^ cfg.Δ ≤
        (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ (cfg.step σ x).dom)) :=
      pow_le_pow_of_le_one hde0 hde1 hnb_le
    by_cases hkS : k + 1 ≤ cfg.sList.length
    · -- Still within S: dom' ⊆ S
      have hdom'_S : (cfg.step σ x).dom ⊆ cfg.S := by
        intro w hw
        rw [hdom', List.mem_toFinset] at hw
        have htake : cfg.order.take (k + 1) = cfg.sList.take (k + 1) := by
          rw [order, List.append_assoc, List.take_append_of_le_length hkS]
        rw [htake] at hw
        exact (cfg.hsList_mem w).1 (List.mem_of_mem_take hw)
      have hfilt_le : (#((cfg.step σ x).dom.filter fun w ↦ cfg.c w = cfg.c u) : ℝ) ≤
          cfg.α₀ * (#(cfg.V (cfg.c u)) : ℝ) := by
        have h1 : #((cfg.step σ x).dom.filter fun w ↦ cfg.c w = cfg.c u) ≤
            #{w ∈ cfg.S | cfg.c w = cfg.c u} :=
          card_le_card (filter_subset_filter _ hdom'_S)
        exact (Nat.cast_le.2 h1).trans (cfg.hS (cfg.c u))
      have hinit_ge : cfg.γ * (#(cfg.V (cfg.c u)) : ℝ) ≤ (#(cfg.initCand u) : ℝ) := by
        by_cases huS : u ∈ cfg.S
        · simp only [initCand, huS, ↓reduceIte]; exact (cfg.hT u huS).2
        · simp only [initCand, huS, ↓reduceIte]
          nlinarith [cfg.hγ1, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c u))]
      have hmul : (cfg.δ - cfg.ε₀) ^ cfg.Δ * (cfg.γ * (#(cfg.V (cfg.c u)) : ℝ)) ≤
          (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ (cfg.step σ x).dom)) *
            (#(cfg.initCand u) : ℝ) := by
        calc
          (cfg.δ - cfg.ε₀) ^ cfg.Δ * (cfg.γ * (#(cfg.V (cfg.c u)) : ℝ))
              ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#(cfg.initCand u) : ℝ) :=
            mul_le_mul_of_nonneg_left hinit_ge (pow_nonneg hde0 _)
          _ ≤ (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ (cfg.step σ x).dom)) *
                (#(cfg.initCand u) : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      nlinarith [cfg.hEarlyS, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c u))]
    · -- Past S: S ⊆ dom' ⊆ S ∪ nbB0
      push Not at hkS
      have hS_sub : cfg.S ⊆ (cfg.step σ x).dom := by
        intro w hw
        rw [hdom', List.mem_toFinset]
        have htake : cfg.sList ⊆ cfg.order.take (k + 1) := by
          intro z hz
          rw [order, List.append_assoc, List.take_append,
            List.take_of_length_le (by omega)]
          exact List.mem_append_left _ hz
        exact htake ((cfg.hsList_mem w).2 hw)
      have huNotS : u ∉ cfg.S := fun h ↦ hunotdom (hS_sub h)
      have hinit_eq : cfg.initCand u = cfg.V (cfg.c u) := by simp [initCand, huNotS]
      have hdom'_sub : (cfg.step σ x).dom ⊆ cfg.S ∪ cfg.nbB0 := by
        intro w hw
        rw [hdom', List.mem_toFinset] at hw
        have htake : cfg.order.take (k + 1) = (cfg.sList ++ cfg.nbList).take (k + 1) := by
          rw [order, List.take_append_of_le_length]
          rw [List.length_append]; omega
        rw [htake] at hw
        rcases List.mem_append.1 (List.mem_of_mem_take hw) with hwS | hwnb
        · exact mem_union_left _ ((cfg.hsList_mem w).1 hwS)
        · exact mem_union_right _ (cfg.mem_nbList_iff.1 hwnb)
      have hfilt_le : (#((cfg.step σ x).dom.filter fun w ↦ cfg.c w = cfg.c u) : ℝ) ≤
          (cfg.α₀ + (cfg.Δ : ℝ) * (r : ℝ) * cfg.κ * cfg.β₀) * (#(cfg.V (cfg.c u)) : ℝ) := by
        have hsub_u : (cfg.step σ x).dom.filter (fun w ↦ cfg.c w = cfg.c u) ⊆
            (cfg.S.filter fun w ↦ cfg.c w = cfg.c u) ∪ cfg.nbB0 := by
          intro w hw
          rcases mem_filter.1 hw with ⟨hwdom, hcw⟩
          rcases mem_union.1 (hdom'_sub hwdom) with hwS | hwnb
          · exact mem_union_left _ (mem_filter.2 ⟨hwS, hcw⟩)
          · exact mem_union_right _ hwnb
        have hcard_u : #((cfg.step σ x).dom.filter fun w ↦ cfg.c w = cfg.c u) ≤
            #(cfg.S.filter fun w ↦ cfg.c w = cfg.c u) + #cfg.nbB0 :=
          (card_le_card hsub_u).trans (card_union_le _ _)
        have hcard_uR : (#((cfg.step σ x).dom.filter fun w ↦ cfg.c w = cfg.c u) : ℝ) ≤
            (#(cfg.S.filter fun w ↦ cfg.c w = cfg.c u) : ℝ) + (#cfg.nbB0 : ℝ) := by
          exact_mod_cast hcard_u
        linarith [cfg.hS (cfg.c u), cfg.card_nbB0_le (cfg.c u)]
      have hmul : (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#(cfg.V (cfg.c u)) : ℝ) ≤
          (cfg.δ - cfg.ε₀) ^ (#(H.neighborFinset u ∩ (cfg.step σ x).dom)) *
            (#(cfg.initCand u) : ℝ) := by
        rw [hinit_eq]
        exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      nlinarith [cfg.hEarlyNB, Nat.cast_nonneg (α := ℝ) #(cfg.V (cfg.c u))]
  ext u
  simp only [step, hQ, empty_union, mem_filter, mem_sdiff, mem_univ, true_and, notMem_empty,
    iff_false, not_and, not_lt]
  intro hunotdom
  exact hnewly u hunotdom

/-! ### Section 6: Finite Probability Tree Expectation (`expVal`) -/

theorem step_rem_lt {σ : EmbedState α β} (hnot : ¬ cfg.isHalted σ) (x : α) :
    Fintype.card β - #(cfg.step σ x).dom < Fintype.card β - #σ.dom := by
  have hvnot : cfg.nextVertex σ ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
  have h1 : #(insert (cfg.nextVertex σ) σ.dom) ≤ Fintype.card β := card_le_univ _
  rw [card_insert_of_notMem hvnot] at h1
  rw [step_dom, card_insert_of_notMem hvnot]
  omega

/-- Recursive expectation of a state functional `f` over the finite randomized greedy execution
tree starting from state `σ`. -/
noncomputable def expVal (σ : EmbedState α β) (f : EmbedState α β → ℝ) : ℝ :=
  @dite ℝ (cfg.isHalted σ ∨ ¬ (cfg.goodChoices σ (cfg.nextVertex σ)).Nonempty)
    (Classical.propDecidable _)
    (fun _ ↦ f σ)
    (fun _ ↦
      (∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), expVal (cfg.step σ x) f) /
        (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ))
termination_by Fintype.card β - #σ.dom
decreasing_by
  rename_i h
  exact cfg.step_rem_lt (fun hh ↦ h (Or.inl hh)) x

theorem expVal_of_halted {σ : EmbedState α β} (h : cfg.isHalted σ) (f : EmbedState α β → ℝ) :
    cfg.expVal σ f = f σ := by
  rw [expVal, dite_eq_left (Or.inl h)]

theorem expVal_of_not_halted {σ : EmbedState α β} (hinv : cfg.EmbedInv σ)
    (hnot : ¬ cfg.isHalted σ) (f : EmbedState α β → ℝ) :
    cfg.expVal σ f =
      (∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), cfg.expVal (cfg.step σ x) f) /
        (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) := by
  have hne := cfg.goodChoices_nonempty hinv hnot
  rw [expVal, dite_eq_right (by push Not; exact ⟨hnot, hne⟩)]

theorem expVal_mono (σ : EmbedState α β) {f g : EmbedState α β → ℝ} (hfg : ∀ τ, f τ ≤ g τ) :
    cfg.expVal σ f ≤ cfg.expVal σ g := by
  induction hn : Fintype.card β - #σ.dom using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    rw [expVal, expVal]
    split_ifs with h
    · exact hfg σ
    · refine div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ ?_) (Nat.cast_nonneg _)
      exact ih _ (hn ▸ cfg.step_rem_lt (fun hh ↦ h (Or.inl hh)) x) (cfg.step σ x) rfl

theorem expVal_const (σ : EmbedState α β) (c : ℝ) :
    cfg.expVal σ (fun _ ↦ c) = c := by
  induction hn : Fintype.card β - #σ.dom using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    rw [expVal]
    split_ifs with h
    · rfl
    · have hne : (cfg.goodChoices σ (cfg.nextVertex σ)).Nonempty := by
        by_contra he; exact h (Or.inr he)
      have hsum : ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ),
          cfg.expVal (cfg.step σ x) (fun _ ↦ c) =
          ∑ _x ∈ cfg.goodChoices σ (cfg.nextVertex σ), c :=
        sum_congr rfl fun x _ ↦
          ih _ (hn ▸ cfg.step_rem_lt (fun hh ↦ h (Or.inl hh)) x) (cfg.step σ x) rfl
      rw [hsum, sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
      exact Nat.cast_ne_zero.2 hne.card_pos.ne'

theorem expVal_add (σ : EmbedState α β) (f g : EmbedState α β → ℝ) :
    cfg.expVal σ (fun τ ↦ f τ + g τ) = cfg.expVal σ f + cfg.expVal σ g := by
  induction hn : Fintype.card β - #σ.dom using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    conv_lhs => rw [expVal]
    conv_rhs => rw [expVal, expVal]
    split_ifs with h
    · rfl
    · have hsum : ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ),
          cfg.expVal (cfg.step σ x) (fun τ ↦ f τ + g τ) =
          (∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), cfg.expVal (cfg.step σ x) f) +
          (∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), cfg.expVal (cfg.step σ x) g) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ ↦
          ih _ (hn ▸ cfg.step_rem_lt (fun hh ↦ h (Or.inl hh)) x) (cfg.step σ x) rfl
      rw [hsum, add_div]

theorem expVal_sum {ι : Type*} (I : Finset ι) (σ : EmbedState α β)
    (f : ι → EmbedState α β → ℝ) :
    cfg.expVal σ (fun τ ↦ ∑ i ∈ I, f i τ) = ∑ i ∈ I, cfg.expVal σ (f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [cfg.expVal_const]
  | @insert a I ha ih =>
    simp_rw [sum_insert ha]
    rw [cfg.expVal_add, ih]

theorem expVal_mul_const (σ : EmbedState α β) (c : ℝ) (f : EmbedState α β → ℝ) :
    cfg.expVal σ (fun τ ↦ c * f τ) = c * cfg.expVal σ f := by
  induction hn : Fintype.card β - #σ.dom using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    conv_lhs => rw [expVal]
    conv_rhs => rw [expVal]
    split_ifs with h
    · rfl
    · have hsum : ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ),
          cfg.expVal (cfg.step σ x) (fun τ ↦ c * f τ) =
          c * ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), cfg.expVal (cfg.step σ x) f := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ ↦
          ih _ (hn ▸ cfg.step_rem_lt (fun hh ↦ h (Or.inl hh)) x) (cfg.step σ x) rfl
      rw [hsum, mul_div_assoc]

theorem expVal_nonneg (σ : EmbedState α β) {f : EmbedState α β → ℝ} (hf : ∀ τ, 0 ≤ f τ) :
    0 ≤ cfg.expVal σ f := by
  have h1 := cfg.expVal_mono σ hf
  rwa [cfg.expVal_const] at h1

/-- First-moment extraction carrying any step-preserved invariant `P`. -/
theorem exists_halted_of_expVal_lt_inv {σ : EmbedState α β} {P : EmbedState α β → Prop}
    (hinv : cfg.EmbedInv σ) (hP : P σ)
    (hPstep : ∀ τ x, cfg.EmbedInv τ → ¬ cfg.isHalted τ →
      x ∈ cfg.goodChoices τ (cfg.nextVertex τ) → P τ → P (cfg.step τ x))
    {f : EmbedState α β → ℝ} {M : ℝ} (hlt : cfg.expVal σ f < M) :
    ∃ σ' : EmbedState α β, cfg.EmbedInv σ' ∧ P σ' ∧ cfg.isHalted σ' ∧ f σ' < M := by
  induction hn : Fintype.card β - #σ.dom using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    by_cases hh : cfg.isHalted σ
    · exact ⟨σ, hinv, hP, hh, by rwa [cfg.expVal_of_halted hh] at hlt⟩
    · rw [cfg.expVal_of_not_halted hinv hh] at hlt
      have hne := cfg.goodChoices_nonempty hinv hh
      have hpos : (0 : ℝ) < (#(cfg.goodChoices σ (cfg.nextVertex σ)) : ℝ) :=
        Nat.cast_pos.2 hne.card_pos
      have hsum_lt : ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), cfg.expVal (cfg.step σ x) f <
          ∑ _x ∈ cfg.goodChoices σ (cfg.nextVertex σ), M := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact (div_lt_iff₀ hpos).1 hlt
      obtain ⟨x, hx, hxlt⟩ := exists_lt_of_sum_lt hsum_lt
      exact ih _ (hn ▸ cfg.step_rem_lt hh x) (cfg.embedInv_step hinv hh hx)
        (hPstep σ x hinv hh hx hP) hxlt rfl

/-- First-moment extraction on the execution tree: if `σ` satisfies `EmbedInv` and
`expVal σ f < M`, then there exists a reachable halted state `σ'` satisfying `EmbedInv` with
`f σ' < M`. -/
theorem exists_halted_of_expVal_lt {σ : EmbedState α β} (hinv : cfg.EmbedInv σ)
    {f : EmbedState α β → ℝ} {M : ℝ} (hlt : cfg.expVal σ f < M) :
    ∃ σ' : EmbedState α β, cfg.EmbedInv σ' ∧ cfg.isHalted σ' ∧ f σ' < M := by
  obtain ⟨σ', h1, _, h2, h3⟩ :=
    cfg.exists_halted_of_expVal_lt_inv (P := fun _ ↦ True) hinv trivial (fun _ _ _ _ _ _ ↦ trivial)
      hlt
  exact ⟨σ', h1, h2, h3⟩

end BlowUpCfg

end SimpleGraph
