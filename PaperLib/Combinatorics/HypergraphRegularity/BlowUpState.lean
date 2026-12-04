module

public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpBuffer

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blow-Up Lemma: Embedding State, Candidate Sets, and Combined Potential `Φ`

This module defines the embedding environment `BlowUpEnv`, partial-embedding state `BlowUpState`,
the single-vertex update `stepCore`, core invariants `InvBasic` and `InvHit`, and the combined
potential `Φ = Φ₁₂ + Φ₁₃ + Φ₂` together with its initial bound `Φ(init) ≤ 3 / 4` and its general
one-step `Φ₂` supermartingale inequality.
-/

public section

open Finset

namespace SimpleGraph

private noncomputable abbrev cfilter {γ : Type*} (p : γ → Prop) (s : Finset γ) : Finset γ :=
  @Finset.filter γ p (Classical.decPred p) s

private noncomputable abbrev cite {γ : Type*} (p : Prop) (a b : γ) : γ :=
  @ite γ p (Classical.propDecidable p) a b

/-! ### Section 1: Embedding Environment, State, and Candidate Sets -/

/-- Environment bundling a reduced graph `R`, host graph `G`, guest graph `H`, clusters `V`,
scale-gap threshold `kScale`, distance-4 buffer `B`, and deterministic reservoir `Res`. -/
structure BlowUpEnv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {r : ℕ} (R : SimpleGraph (Fin r)) [DecidableRel R.Adj]
    (G : SimpleGraph α) [DecidableRel G.Adj] (H : SimpleGraph β) [DecidableRel H.Adj]
    (Δ : ℕ) (δ : ℝ) where
  hr : 1 ≤ r
  hΔ : 1 ≤ Δ
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1
  /-- Non-circular parameter bundle for `(r, Δ, δ)`. -/
  P : BlowUpParams r Δ δ
  /-- Host vertex clusters indexed by `Fin r`. -/
  V : Fin r → Finset α
  /-- Graph homomorphism from `H` to the reduced graph `R`. -/
  c : H →g R
  hΔH : ∀ u : β, H.degree u ≤ Δ
  hdisjV : ∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)
  hcard : ∀ i : Fin r, #{u : β | c u = i} = #(V i)
  hunif : ∀ i j : Fin r, R.Adj i j → G.IsUniform P.ε (V i) (V j)
  hdegL : ∀ i j : Fin r, R.Adj i j → ∀ a ∈ V i,
    δ * (#(V j) : ℝ) ≤ (#(G.neighborFinset a ∩ V j) : ℝ)
  /-- Scale-tower gap index separating small and large clusters. -/
  kScale : ℕ
  hkScale : kScale ≤ r
  hgap : ∀ i : Fin r, #(V i) < P.Cstep ^ kScale * P.N₀ ∨
    P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i)
  /-- Distance-4 independent buffer sets for each cluster. -/
  B : Fin r → Finset β
  hBout : ∀ i : Fin r, #(V i) < P.Cstep ^ kScale * P.N₀ → B i = ∅
  hBin : ∀ i : Fin r, P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i) →
    B i ⊆ ({u : β | c u = i} : Finset β) ∧
    Disjoint (B i) ({x : β | c x = i ∧ ∃ u : β, H.Adj x u ∧
      #(V (c u)) < P.Cstep ^ kScale * P.N₀} : Finset β) ∧
    #(B i) = Nat.floor (P.α * (#(V i) : ℝ))
  hBind : ∀ i j : Fin r, ∀ b₁ ∈ B i, ∀ b₂ ∈ B j, b₁ ≠ b₂ →
    ¬ H.Adj b₁ b₂ ∧
    Disjoint (H.neighborFinset b₁) (H.neighborFinset b₂) ∧
    ∀ w₁ ∈ H.neighborFinset b₁, ∀ w₂ ∈ H.neighborFinset b₂, ¬ H.Adj w₁ w₂
  hBload : ∀ j : Fin r,
    (#({u : β | c u = j ∧ ∃ i ∈ (Finset.univ.filter fun i : Fin r ↦
        P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i)),
      ∃ b ∈ B i, H.Adj u b} : Finset β) : ℝ) ≤
      4 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * P.α * (#(V j) : ℝ)
  /-- Deterministic reservoir subsets reserved for Phase 3 Hall matching. -/
  Res : Fin r → Finset α
  hResSub : ∀ i : Fin r, Res i ⊆ V i
  hResCard : ∀ i : Fin r, P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i) →
    #(Res i) = Nat.floor ((P.α / 2) * (#(V i) : ℝ))

/-- Mutable state tracked across Phases 1 and 2 of the randomized greedy embedding. -/
structure BlowUpState (α : Type*) (β : Type*) (r : ℕ) where
  /-- Guest vertices embedded so far. -/
  emb : Finset β
  /-- Current partial embedding map from `β` to `α`. -/
  φ : β → α
  /-- Active priority queue of vertices whose candidate set shrank below `σ₁ * n`. -/
  Q : Finset β
  /-- Cumulative set of vertices that have ever entered the priority queue. -/
  Qhist : Finset β
  /-- Buffer vertices whose neighborhoods have been completely embedded in Phase 1. -/
  procB : Finset β
  /-- Number of bad shrinking events observed for `(i, T, S')`. -/
  hits : Fin r → Finset α → Finset β → ℕ
  /-- Total number of neighborhood exposures observed for `(i, T, S')`. -/
  seen : Fin r → Finset α → Finset β → ℕ
  /-- Subset of `S'` that experienced at least one bad shrinking event on `T`. -/
  hitSet : Fin r → Finset α → Finset β → Finset β

namespace BlowUpEnv

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {r Δ : ℕ} {δ : ℝ} {R : SimpleGraph (Fin r)} [DecidableRel R.Adj]
  {G : SimpleGraph α} [DecidableRel G.Adj] {H : SimpleGraph β} [DecidableRel H.Adj]
  (E : BlowUpEnv R G H Δ δ)

/-- Upper threshold `Cstep ^ kScale * N₀` for small clusters. -/
def M : ℕ := E.P.Cstep ^ E.kScale * E.P.N₀

/-- Cardinality `#(E.V i)` of host cluster `i`. -/
def n (i : Fin r) : ℕ := #(E.V i)

/-- Set of indices `i` whose cluster size exceeds the scale-tower gap. -/
def Large : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ E.P.Cstep ^ (E.kScale + 1) * E.P.N₀ ≤ E.n i

/-- Guest vertex fiber `{u : β | E.c u = i}` mapped to cluster `i`. -/
def X (i : Fin r) : Finset β := {u : β | E.c u = i}

/-- Guest vertices in cluster `i` adjacent to at least one small-cluster vertex. -/
def Touch (i : Fin r) : Finset β :=
  {x : β | E.c x = i ∧ ∃ u : β, H.Adj x u ∧ E.n (E.c u) < E.M}

/-- Host vertices in `V j` adjacent to every vertex of every adjacent small cluster. -/
def U (j : Fin r) : Finset α :=
  (E.V j).filter fun b ↦ ∀ i : Fin r, E.n i < E.M → R.Adj i j → ∀ a ∈ E.V i, G.Adj a b

/-- Union of buffer sets `E.B i` over all large clusters. -/
def BAll : Finset β := E.Large.biUnion E.B

/-- Union of guest fibers `E.X i` over all large clusters. -/
def HLarge : Finset β := E.Large.biUnion E.X

/-- Non-buffer guest vertices in large clusters (`HLarge \ BAll`). -/
def HMain : Finset β := E.HLarge \ E.BAll

/-- Union of `H`-neighborhoods of all buffer vertices `E.BAll`. -/
def NB : Finset β := E.BAll.biUnion (fun b ↦ H.neighborFinset b)

/-- Guest vertices embedded in Phase 2 (`HMain \ NB`). -/
def HRest : Finset β := E.HMain \ E.NB

/-- Size of disjoint-neighborhood witnesses extracted from historical queue sets. -/
noncomputable def k' (i : Fin r) : ℕ :=
  Nat.ceil (E.P.cQ * (E.n i : ℝ) / ((Δ ^ 2 + 1 : ℕ) : ℝ))

/-- Upper bound `2 * ε / σ₂` on per-step bad-hit probability in `Φ₂`. -/
noncomputable def p₂ : ℝ := 2 * E.P.ε / E.P.σ₂

/-- Family of large host subsets of `V i \ Res i` tracked by `Φ₂`. -/
noncomputable def TSet (i : Fin r) : Finset (Finset α) :=
  cfilter (fun T ↦ (E.P.α / 3) * (E.n i : ℝ) ≤ (#T : ℝ)) (E.V i \ E.Res i).powerset

/-- Family of `k' i`-element disjoint-neighborhood subsets of `HRest ∩ X i` tracked by `Φ₂`. -/
noncomputable def SSet (i : Fin r) : Finset (Finset β) :=
  (E.HRest ∩ E.X i).powerset.filter fun S' ↦ #S' = E.k' i ∧
    ∀ y₁ ∈ S', ∀ y₂ ∈ S', y₁ ≠ y₂ → Disjoint (H.neighborFinset y₁) (H.neighborFinset y₂)

/-- Family of subsets `T ⊆ V i` of size at least `c₃ * #(B i)` tracked by `Φ₁₂`. -/
noncomputable def T12Set (i : Fin r) : Finset (Finset α) :=
  cfilter (fun T ↦ E.P.c₃ * (#(E.B i) : ℝ) ≤ (#T : ℝ)) (E.V i).powerset

/-- Full candidate set in `V (c y)` of common neighbors of embedded `H`-neighbors of `y`. -/
def candFull (st : BlowUpState α β r) (y : β) : Finset α :=
  (E.V (E.c y)).filter fun v ↦ ∀ u ∈ H.neighborFinset y ∩ st.emb, G.Adj (st.φ u) v

/-- Host vertices in `V i` already occupied by embedded guest vertices. -/
def used (st : BlowUpState α β r) (i : Fin r) : Finset α :=
  (st.emb ∩ E.X i).image st.φ

/-- Unoccupied non-reservoir host vertices in `V i \ Res i`. -/
def free (st : BlowUpState α β r) (i : Fin r) : Finset α :=
  (E.V i \ E.Res i) \ E.used st i

/-- Available candidate vertices in `free (c y)` for guest vertex `y`. -/
def cand (st : BlowUpState α β r) (y : β) : Finset α :=
  E.candFull st y ∩ E.free st (E.c y)

/-- Reservoir candidate vertices in `Res (c b)` for buffer vertex `b`. -/
def candR (st : BlowUpState α β r) (b : β) : Finset α :=
  E.candFull st b ∩ E.Res (E.c b)

/-- Vertices in `V i` having fewer than `(δ - ε) * #T` neighbors in `T`. -/
noncomputable def badSet (i : Fin r) (T : Finset α) : Finset α :=
  cfilter (fun a ↦ (#(G.neighborFinset a ∩ T) : ℝ) < (δ - E.P.ε) * (#T : ℝ)) (E.V i)

/-- Bad shrinking event when embedding a neighbor at `w` shrinks `candFull st y ∩ T` below rate
`δ - ε`. -/
def isHit (st : BlowUpState α β r) (T : Finset α) (y : β) (w : α) : Prop :=
  (δ - E.P.ε) ^ Δ * (#T : ℝ) ≤ (#(E.candFull st y ∩ T) : ℝ) ∧
  (#(G.neighborFinset w ∩ (E.candFull st y ∩ T)) : ℝ) < (δ - E.P.ε) * (#(E.candFull st y ∩ T) : ℝ)

/-! #### Equation and Membership API (`@[simp]`) -/

@[simp] theorem M_eq : E.M = E.P.Cstep ^ E.kScale * E.P.N₀ := by rfl

@[simp] theorem n_eq (i : Fin r) : E.n i = #(E.V i) := by rfl

@[simp] theorem card_X_eq (i : Fin r) : #(E.X i) = E.n i := E.hcard i

@[simp] theorem mem_X_iff {i : Fin r} {u : β} : u ∈ E.X i ↔ E.c u = i := by
  simp [X]

@[simp] theorem mem_Large_iff {i : Fin r} :
    i ∈ E.Large ↔ E.P.Cstep ^ (E.kScale + 1) * E.P.N₀ ≤ E.n i := by
  simp [Large]

@[simp] theorem mem_Touch_iff {i : Fin r} {x : β} :
    x ∈ E.Touch i ↔ E.c x = i ∧ ∃ u : β, H.Adj x u ∧ E.n (E.c u) < E.M := by
  simp [Touch]

@[simp] theorem mem_U_iff {j : Fin r} {b : α} :
    b ∈ E.U j ↔ b ∈ E.V j ∧ ∀ i : Fin r, E.n i < E.M → R.Adj i j → ∀ a ∈ E.V i, G.Adj a b := by
  simp [U]

@[simp] theorem mem_H_main_iff {u : β} : u ∈ E.HMain ↔ u ∈ E.HLarge ∧ u ∉ E.BAll := by
  simp [HMain]

@[simp] theorem mem_NB_iff {u : β} : u ∈ E.NB ↔ ∃ b ∈ E.BAll, H.Adj b u := by
  simp [NB, mem_neighborFinset]

@[simp] theorem mem_H_rest_iff {u : β} : u ∈ E.HRest ↔ u ∈ E.HMain ∧ u ∉ E.NB := by
  simp [HRest]

theorem k'_eq (i : Fin r) :
    E.k' i = Nat.ceil (E.P.cQ * (E.n i : ℝ) / ((Δ ^ 2 + 1 : ℕ) : ℝ)) := by rfl

theorem p2_eq : E.p₂ = 2 * E.P.ε / E.P.σ₂ := by rfl

@[simp] theorem mem_TSet_iff {i : Fin r} {T : Finset α} :
    T ∈ E.TSet i ↔ T ⊆ E.V i \ E.Res i ∧ (E.P.α / 3) * (E.n i : ℝ) ≤ (#T : ℝ) := by
  simp [TSet, cfilter]

@[simp] theorem mem_SSet_iff {i : Fin r} {S' : Finset β} :
    S' ∈ E.SSet i ↔ S' ⊆ E.HRest ∩ E.X i ∧ #S' = E.k' i ∧
      ∀ y₁ ∈ S', ∀ y₂ ∈ S', y₁ ≠ y₂ → Disjoint (H.neighborFinset y₁) (H.neighborFinset y₂) := by
  simp [SSet]

@[simp] theorem mem_T12Set_iff {i : Fin r} {T : Finset α} :
    T ∈ E.T12Set i ↔ T ⊆ E.V i ∧ E.P.c₃ * (#(E.B i) : ℝ) ≤ (#T : ℝ) := by
  simp [T12Set, cfilter]

@[simp] theorem mem_candFull_iff {st : BlowUpState α β r} {y : β} {v : α} :
    v ∈ E.candFull st y ↔ v ∈ E.V (E.c y) ∧ ∀ u ∈ H.neighborFinset y ∩ st.emb, G.Adj (st.φ u) v :=
  by simp [candFull]

@[simp] theorem candFull_sub_V (st : BlowUpState α β r) (y : β) :
    E.candFull st y ⊆ E.V (E.c y) := filter_subset _ _

@[simp] theorem mem_used_iff {st : BlowUpState α β r} {i : Fin r} {a : α} :
    a ∈ E.used st i ↔ ∃ u ∈ st.emb, E.c u = i ∧ st.φ u = a := by
  simp only [used, mem_image, mem_inter, mem_X_iff]
  exact ⟨fun ⟨u, ⟨hu, hc⟩, hφ⟩ ↦ ⟨u, hu, hc, hφ⟩, fun ⟨u, hu, hc, hφ⟩ ↦ ⟨u, ⟨hu, hc⟩, hφ⟩⟩

@[simp] theorem mem_free_iff {st : BlowUpState α β r} {i : Fin r} {a : α} :
    a ∈ E.free st i ↔ a ∈ E.V i ∧ a ∉ E.Res i ∧ a ∉ E.used st i := by
  simp [free, and_assoc]

@[simp] theorem free_sub_V (st : BlowUpState α β r) (i : Fin r) : E.free st i ⊆ E.V i :=
  sdiff_subset.trans sdiff_subset

@[simp] theorem cand_eq (st : BlowUpState α β r) (y : β) :
    E.cand st y = E.candFull st y ∩ E.free st (E.c y) := by rfl

theorem cand_sub_candFull (st : BlowUpState α β r) (y : β) :
    E.cand st y ⊆ E.candFull st y := inter_subset_left

theorem cand_sub_V (st : BlowUpState α β r) (y : β) :
    E.cand st y ⊆ E.V (E.c y) := (E.cand_sub_candFull st y).trans (E.candFull_sub_V st y)

@[simp] theorem candR_eq (st : BlowUpState α β r) (b : β) :
    E.candR st b = E.candFull st b ∩ E.Res (E.c b) := by rfl

theorem candR_sub_V (st : BlowUpState α β r) (b : β) :
    E.candR st b ⊆ E.V (E.c b) := inter_subset_right.trans (E.hResSub (E.c b))

@[simp] theorem mem_badSet_iff {i : Fin r} {T : Finset α} {a : α} :
    a ∈ E.badSet i T ↔ a ∈ E.V i ∧ (#(G.neighborFinset a ∩ T) : ℝ) < (δ - E.P.ε) * (#T : ℝ) := by
  simp [badSet, cfilter]

/-! #### Basic Arithmetic and Membership Lemmas -/

theorem Cstep_ge_one : 1 ≤ E.P.Cstep := by
  rw [E.P.hCstep_eq]
  have := E.hr; have := E.hΔ
  nlinarith

theorem M_le_Mr : E.M ≤ E.P.Cstep ^ r * E.P.N₀ :=
  Nat.mul_le_mul_right E.P.N₀ (Nat.pow_le_pow_right E.Cstep_ge_one E.hkScale)

theorem not_mem_Large_iff {i : Fin r} : i ∉ E.Large ↔ E.n i < E.M := by
  rw [E.mem_Large_iff]
  rcases E.hgap i with h | h
  · exact ⟨fun _ ↦ h, fun _ hge ↦ by
      have hle : E.M ≤ E.P.Cstep ^ (E.kScale + 1) * E.P.N₀ :=
        Nat.mul_le_mul_right E.P.N₀ (Nat.pow_le_pow_right E.Cstep_ge_one (Nat.le_succ _))
      exact absurd (lt_of_lt_of_le h hle) (not_lt.2 hge)⟩
  · exact ⟨fun hnot ↦ absurd h hnot, fun hlt ↦ by
      have hle : E.M ≤ E.P.Cstep ^ (E.kScale + 1) * E.P.N₀ :=
        Nat.mul_le_mul_right E.P.N₀ (Nat.pow_le_pow_right E.Cstep_ge_one (Nat.le_succ _))
      exact absurd (lt_of_lt_of_le hlt hle) (not_lt.2 h)⟩

theorem n_ge_N0 {i : Fin r} (hi : i ∈ E.Large) : E.P.N₀ ≤ E.n i := by
  have h1 := E.mem_Large_iff.1 hi
  have hpow : 1 ≤ E.P.Cstep ^ (E.kScale + 1) := Nat.one_le_pow _ _ E.Cstep_ge_one
  exact (Nat.le_mul_of_pos_left E.P.N₀ hpow).trans h1

theorem N0_pos : 0 < E.P.N₀ := by
  by_contra h
  have h0 : E.P.N₀ = 0 := by omega
  have := E.P.hN₀_α
  rw [h0, Nat.cast_zero, mul_zero] at this
  linarith

theorem V_nonempty {i : Fin r} (hi : i ∈ E.Large) : (E.V i).Nonempty :=
  card_pos.1 (lt_of_lt_of_le E.N0_pos (E.n_ge_N0 hi))

theorem delta_sub_eps_ge : δ / 2 ≤ δ - E.P.ε := by linarith [E.P.hε_half_δ]

theorem delta_sub_eps_pos : 0 < δ - E.P.ε := by linarith [E.hδ0, E.P.hε_half_δ]

theorem delta_sub_eps_le_one : δ - E.P.ε ≤ 1 := by linarith [E.hδ1, E.P.hε_pos]

theorem sigma1_pos : 0 < E.P.σ₁ := by
  rw [E.P.hσ₁_eq]; have := E.hδ0; have := E.P.hα_pos; positivity

theorem sigma2_pos : 0 < E.P.σ₂ := by
  rw [E.P.hσ₂_eq]; have := E.hδ0; have := E.sigma1_pos; positivity

theorem cQ_pos : 0 < E.P.cQ := by
  rw [E.P.hcQ_eq]; have := E.hδ0; have := E.sigma1_pos; positivity

theorem c1_pos : 0 < E.P.c₁ := by
  rw [E.P.hc₁_eq]; have := E.hδ0; positivity

theorem c3_pos : 0 < E.P.c₃ := by
  rw [E.P.hc₃_eq]
  have : (0 : ℝ) < (E.P.tCh : ℝ) := Nat.cast_pos.2 E.P.htCh_pos
  positivity

theorem p2_pos : 0 < E.p₂ := by
  dsimp [p₂]; have := E.P.hε_pos; have := E.sigma2_pos; positivity

theorem p2_le_one : E.p₂ ≤ 1 := by
  have h1 := E.P.hε_K₂
  have hσ := E.sigma2_pos
  have hε := E.P.hε_pos
  have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ (Δ + 1) := by
    have : 2 ≤ Δ + 1 := Nat.succ_le_succ E.hΔ
    have hnat : 4 ≤ 2 ^ (Δ + 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (Δ + 1) := Nat.pow_le_pow_right (by decide) this
    exact_mod_cast hnat
  have hK2 : (1 : ℝ) ≤ (2 : ℝ) ^ E.P.K₂ := one_le_pow₀ (by norm_num)
  have h2 : 4 * E.P.ε / E.P.σ₂ ≤ (2 : ℝ) ^ (Δ + 1) * E.P.ε / E.P.σ₂ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow2 hε.le) hσ.le
  have h3 : (2 : ℝ) ^ (Δ + 1) * E.P.ε / E.P.σ₂ ≤ 1 := by
    have hnn : 0 ≤ (2 : ℝ) ^ (Δ + 1) * E.P.ε / E.P.σ₂ := by positivity
    nlinarith
  have h24 : 2 * E.P.ε / E.P.σ₂ ≤ 4 * E.P.ε / E.P.σ₂ :=
    div_le_div_of_nonneg_right (by linarith) hσ.le
  dsimp [p₂]
  linarith

theorem eps_le_sigma2 : E.P.ε ≤ E.P.σ₂ := by
  have h1 := E.P.hε_bad_p2
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast E.hΔ
  have hnn : (0 : ℝ) ≤ (r : ℝ) * ((E.P.Cstep ^ r * E.P.N₀ : ℕ) : ℝ) * E.P.ε := by
    have := E.P.hε_pos; positivity
  nlinarith [E.P.hε_pos, E.sigma2_pos]

theorem sigma2_le_sigma1 : E.P.σ₂ ≤ E.P.σ₁ := by
  rw [E.P.hσ₂_eq]
  have hpow : (δ / 2) ^ Δ ≤ 1 := pow_le_one₀ (by linarith [E.hδ0]) (by linarith [E.hδ1])
  nlinarith [E.sigma1_pos]

theorem sigma2_half_le_p1 : E.P.σ₂ / 2 ≤ (1 / 4 : ℝ) * (δ / 2) ^ Δ := by
  rw [E.P.hσ₂_eq, E.P.hσ₁_eq]
  have hpow : (δ / 2) ^ Δ ≤ 1 := pow_le_one₀ (by linarith [E.hδ0]) (by linarith [E.hδ1])
  have hpos : (0 : ℝ) < (δ / 2) ^ Δ := by have := E.hδ0; positivity
  have hα := E.P.hα_le_half
  have hα0 := E.P.hα_pos
  have h1 : (δ / 2) ^ Δ * (E.P.α / 4) ≤ 1 / 8 := by nlinarith
  nlinarith

theorem alpha_n_ge_six {i : Fin r} (hi : i ∈ E.Large) : 6 ≤ E.P.α * (E.n i : ℝ) := by
  have h1 : (E.P.N₀ : ℝ) ≤ (E.n i : ℝ) := by exact_mod_cast E.n_ge_N0 hi
  nlinarith [E.P.hN₀_α, E.P.hα_pos]

theorem m_ge_half {i : Fin r} (hi : i ∈ E.Large) :
    (E.P.α / 2) * (E.n i : ℝ) ≤ (#(E.B i) : ℝ) := by
  have hBcard := (E.hBin i (E.mem_Large_iff.1 hi)).2.2
  rw [hBcard]
  have hfl : E.P.α * (E.n i : ℝ) - 1 < (Nat.floor (E.P.α * (E.n i : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one (E.P.α * (E.n i : ℝ))]
  have h6 := E.alpha_n_ge_six hi
  dsimp [n] at hfl h6 ⊢
  linarith

theorem m_le_alpha_n {i : Fin r} (hi : i ∈ E.Large) :
    (#(E.B i) : ℝ) ≤ E.P.α * (E.n i : ℝ) := by
  rw [(E.hBin i (E.mem_Large_iff.1 hi)).2.2]
  exact Nat.floor_le (by have := E.P.hα_pos; positivity)

theorem k_ge_third {i : Fin r} (hi : i ∈ E.Large) :
    (E.P.α / 3) * (E.n i : ℝ) ≤ (#(E.Res i) : ℝ) := by
  rw [E.hResCard i (E.mem_Large_iff.1 hi)]
  have hfl : (E.P.α / 2) * (E.n i : ℝ) - 1 < (Nat.floor ((E.P.α / 2) * (E.n i : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one ((E.P.α / 2) * (E.n i : ℝ))]
  have h6 := E.alpha_n_ge_six hi
  dsimp [n] at hfl h6 ⊢
  linarith

theorem k_le_half_alpha_n {i : Fin r} (hi : i ∈ E.Large) :
    (#(E.Res i) : ℝ) ≤ (E.P.α / 2) * (E.n i : ℝ) := by
  rw [E.hResCard i (E.mem_Large_iff.1 hi)]
  exact Nat.floor_le (by have := E.P.hα_pos; positivity)

theorem k_ge_m_div_three {i : Fin r} (hi : i ∈ E.Large) :
    (#(E.B i) : ℝ) / 3 ≤ (#(E.Res i) : ℝ) := by
  linarith [E.m_le_alpha_n hi, E.k_ge_third hi]

theorem m_sub_k_ge_third {i : Fin r} (hi : i ∈ E.Large) :
    (E.P.α / 3) * (E.n i : ℝ) ≤ (#(E.B i) : ℝ) - (#(E.Res i) : ℝ) := by
  rw [(E.hBin i (E.mem_Large_iff.1 hi)).2.2, E.hResCard i (E.mem_Large_iff.1 hi)]
  have hfl : E.P.α * (E.n i : ℝ) - 1 < (Nat.floor (E.P.α * (E.n i : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one (E.P.α * (E.n i : ℝ))]
  have hk : (Nat.floor ((E.P.α / 2) * (E.n i : ℝ)) : ℝ) ≤ (E.P.α / 2) * (E.n i : ℝ) :=
    Nat.floor_le (by have := E.P.hα_pos; positivity)
  have h6 := E.alpha_n_ge_six hi
  dsimp [n] at hfl hk h6 ⊢
  linarith

@[simp] theorem mem_B_all_iff {b : β} : b ∈ E.BAll ↔ E.c b ∈ E.Large ∧ b ∈ E.B (E.c b) := by
  simp only [BAll, mem_biUnion]
  refine ⟨fun ⟨i, hiL, hb⟩ ↦ ?_, fun ⟨hcL, hb⟩ ↦ ⟨E.c b, hcL, hb⟩⟩
  have hsub := (E.hBin i (E.mem_Large_iff.1 hiL)).1
  have hcb : E.c b = i := (mem_filter.1 (hsub hb)).2
  rw [hcb]
  exact ⟨hiL, hb⟩

@[simp] theorem mem_H_large_iff {u : β} : u ∈ E.HLarge ↔ E.c u ∈ E.Large := by
  simp only [HLarge, X, mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hiL, hcu⟩ ↦ hcu ▸ hiL, fun h ↦ ⟨E.c u, h, rfl⟩⟩

theorem c_mem_Large_of_mem_H_main {u : β} (hu : u ∈ E.HMain) : E.c u ∈ E.Large :=
  E.mem_H_large_iff.1 (mem_sdiff.1 hu).1

theorem c_mem_Large_of_mem_B_all {b : β} (hb : b ∈ E.BAll) : E.c b ∈ E.Large :=
  (E.mem_B_all_iff.1 hb).1

theorem NB_sub_H_main : E.NB ⊆ E.HMain := by
  intro x hx
  rcases mem_biUnion.1 hx with ⟨b, hbB, hxb⟩
  rcases E.mem_B_all_iff.1 hbB with ⟨hcbL, hbBi⟩
  have hdisjT := (E.hBin (E.c b) (E.mem_Large_iff.1 hcbL)).2.1
  have hbnotT : b ∉ E.Touch (E.c b) := Finset.disjoint_left.1 hdisjT hbBi
  have hcxL : E.c x ∈ E.Large := by
    by_contra hnot
    have hxM : E.n (E.c x) < E.M := E.not_mem_Large_iff.1 hnot
    exact hbnotT (E.mem_Touch_iff.2 ⟨rfl, x, (mem_neighborFinset H b x).1 hxb, hxM⟩)
  refine mem_sdiff.2 ⟨E.mem_H_large_iff.2 hcxL, fun hxB ↦ ?_⟩
  rcases E.mem_B_all_iff.1 hxB with ⟨_, hxBj⟩
  have hadj : H.Adj b x := (mem_neighborFinset H b x).1 hxb
  have hne : b ≠ x := H.ne_of_adj hadj
  exact (E.hBind (E.c b) (E.c x) b hbBi x hxBj hne).1 hadj

theorem H_rest_sub_H_main : E.HRest ⊆ E.HMain := sdiff_subset

theorem disj_B_all_NB : Disjoint E.BAll E.NB := by
  rw [Finset.disjoint_right]
  intro x hx
  exact (mem_sdiff.1 (E.NB_sub_H_main hx)).2

theorem card_NB_inter_X_le (j : Fin r) :
    (#(E.NB ∩ E.X j) : ℝ) ≤ 4 * (r : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * E.P.α * (E.n j : ℝ) := by
  have hEq : E.NB ∩ E.X j =
      ({u : β | E.c u = j ∧ ∃ i ∈ E.Large, ∃ b ∈ E.B i, H.Adj u b} : Finset β) := by
    ext u
    simp only [NB, BAll, X, mem_inter, mem_biUnion, mem_filter, mem_univ, true_and,
      mem_neighborFinset]
    constructor
    · rintro ⟨⟨b, ⟨i, hiL, hb⟩, hbu⟩, hcu⟩
      exact ⟨hcu, i, hiL, b, hb, hbu.symm⟩
    · rintro ⟨hcu, i, hiL, b, hb, hub⟩
      exact ⟨⟨b, ⟨i, hiL, hb⟩, hub.symm⟩, hcu⟩
  rw [hEq]
  exact E.hBload j

theorem card_badSet_lt {i j : Fin r} (hi : i ∈ E.Large) (hj : j ∈ E.Large)
    (hij : R.Adj i j) {T : Finset α} (hT : T ⊆ E.V j)
    (hcardT : (E.n j : ℝ) * E.P.ε ≤ (#T : ℝ)) :
    (#(E.badSet i T) : ℝ) < (E.n i : ℝ) * E.P.ε := by
  classical
  have hdens : δ ≤ (G.edgeDensity (E.V i) (E.V j) : ℝ) :=
    blowUp_le_edgeDensity (E.V_nonempty hi) (E.V_nonempty hj) (E.hdegL i j hij)
  have hlt := blowUp_card_bad_lt (E.hunif i j hij) hdens (E.V_nonempty hi) (E.V_nonempty hj)
    hT hcardT
  have hEq : E.badSet i T =
      (E.V i).filter (fun a ↦ (#(G.neighborFinset a ∩ T) : ℝ) < (δ - E.P.ε) * (#T : ℝ)) := by
    ext a; simp [E.mem_badSet_iff]
  rw [hEq, E.n_eq i]
  exact hlt

theorem card_sdiff_U_le (j : Fin r) :
    (#(E.V j \ E.U j) : ℝ) ≤
      (r : ℝ) * ((E.P.Cstep ^ r * E.P.N₀ : ℕ) : ℝ) * E.P.ε * (E.n j : ℝ) := by
  have hMε : (E.M : ℝ) * E.P.ε ≤ 1 := by
    have hle : (E.M : ℝ) ≤ ((E.P.Cstep ^ r * E.P.N₀ : ℕ) : ℝ) := by exact_mod_cast E.M_le_Mr
    nlinarith [E.P.hε_Mr, E.P.hε_pos]
  have hεδ : E.P.ε < δ := by linarith [E.P.hε_half_δ, E.hδ0]
  have h1 := blowUp_card_sdiff_universal_le R G E.V E.P.hε_pos hεδ hMε E.hunif E.hdegL j
  have h2 : (E.M : ℝ) ≤ ((E.P.Cstep ^ r * E.P.N₀ : ℕ) : ℝ) := by exact_mod_cast E.M_le_Mr
  have h3 : (r : ℝ) * (E.M : ℝ) * E.P.ε * (E.n j : ℝ) ≤
      (r : ℝ) * ((E.P.Cstep ^ r * E.P.N₀ : ℕ) : ℝ) * E.P.ε * (E.n j : ℝ) := by
    have := E.P.hε_pos
    have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (show (0 : ℝ) ≤ E.P.ε * (E.n j : ℝ) by positivity)
    linarith
  exact h1.trans h3

theorem not_mem_badSet_ge {i : Fin r} {T : Finset α} {w : α}
    (hwV : w ∈ E.V i) (hwnot : w ∉ E.badSet i T) :
    (δ - E.P.ε) * (#T : ℝ) ≤ (#(G.neighborFinset w ∩ T) : ℝ) := by
  by_contra hlt
  push Not at hlt
  exact hwnot (E.mem_badSet_iff.2 ⟨hwV, hlt⟩)

/-! #### State Transitions and Candidate-Set Updates -/

/-- Single-vertex embedding update inserting `x ↦ w` and updating `Φ₂` hit/exposure counters. -/
noncomputable def stepCore (st : BlowUpState α β r) (x : β) (w : α) : BlowUpState α β r :=
  { emb := insert x st.emb
    φ := Function.update st.φ x w
    Q := st.Q
    Qhist := st.Qhist
    procB := st.procB
    hits := fun i T S' ↦
      if h : ∃ y ∈ S', H.Adj x y then
        cite (E.isHit st T h.choose w) (st.hits i T S' + 1) (st.hits i T S')
      else st.hits i T S'
    seen := fun i T S' ↦
      if ∃ y ∈ S', H.Adj x y then st.seen i T S' + 1 else st.seen i T S'
    hitSet := fun i T S' ↦
      if h : ∃ y ∈ S', H.Adj x y then
        cite (E.isHit st T h.choose w) (insert h.choose (st.hitSet i T S')) (st.hitSet i T S')
      else st.hitSet i T S' }

@[simp] theorem stepCore_emb (st : BlowUpState α β r) (x : β) (w : α) :
    (E.stepCore st x w).emb = insert x st.emb := by rfl

@[simp] theorem stepCore_φ (st : BlowUpState α β r) (x : β) (w : α) :
    (E.stepCore st x w).φ = Function.update st.φ x w := by rfl

@[simp] theorem stepCore_Q (st : BlowUpState α β r) (x : β) (w : α) :
    (E.stepCore st x w).Q = st.Q := by rfl

@[simp] theorem stepCore_Qhist (st : BlowUpState α β r) (x : β) (w : α) :
    (E.stepCore st x w).Qhist = st.Qhist := by rfl

@[simp] theorem stepCore_procB (st : BlowUpState α β r) (x : β) (w : α) :
    (E.stepCore st x w).procB = st.procB := by rfl

theorem candFull_stepCore_not_adj {st : BlowUpState α β r} {x y : β} {w : α}
    (hx : x ∉ st.emb) (hnadj : ¬ H.Adj x y) :
    E.candFull (E.stepCore st x w) y = E.candFull st y := by
  ext v
  simp only [candFull, stepCore, mem_filter, mem_inter, mem_insert, mem_neighborFinset]
  refine and_congr_right fun _ ↦ ⟨fun h u ⟨huy, huemb⟩ ↦ ?_, fun h u ⟨huy, hu⟩ ↦ ?_⟩
  · have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ huemb)
    have := h u ⟨huy, Or.inr huemb⟩
    rwa [Function.update_of_ne hne] at this
  · rcases hu with rfl | huemb
    · exact absurd huy.symm hnadj
    · have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ huemb)
      rw [Function.update_of_ne hne]
      exact h u ⟨huy, huemb⟩

theorem candFull_stepCore_adj {st : BlowUpState α β r} {x y : β} {w : α}
    (hx : x ∉ st.emb) (hadj : H.Adj x y) :
    E.candFull (E.stepCore st x w) y = G.neighborFinset w ∩ E.candFull st y := by
  ext v
  simp only [candFull, stepCore, mem_filter, mem_inter, mem_insert, mem_neighborFinset]
  constructor
  · rintro ⟨hvV, h⟩
    refine ⟨?_, hvV, fun u ⟨huy, huemb⟩ ↦ ?_⟩
    · have := h x ⟨hadj.symm, Or.inl rfl⟩
      rwa [Function.update_self] at this
    · have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ huemb)
      have := h u ⟨huy, Or.inr huemb⟩
      rwa [Function.update_of_ne hne] at this
  · rintro ⟨hwv, hvV, h⟩
    refine ⟨hvV, fun u ⟨huy, hu⟩ ↦ ?_⟩
    rcases hu with rfl | huemb
    · rwa [Function.update_self]
    · have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ huemb)
      rw [Function.update_of_ne hne]
      exact h u ⟨huy, huemb⟩

theorem candFull_stepCore_sub {st : BlowUpState α β r} {x y : β} {w : α} (hx : x ∉ st.emb) :
    E.candFull (E.stepCore st x w) y ⊆ E.candFull st y := by
  by_cases hadj : H.Adj x y
  · rw [E.candFull_stepCore_adj hx hadj]; exact inter_subset_right
  · rw [E.candFull_stepCore_not_adj hx hadj]

theorem used_stepCore_ne {st : BlowUpState α β r} {x : β} {w : α} {i : Fin r}
    (hx : x ∉ st.emb) (hcx : E.c x ≠ i) :
    E.used (E.stepCore st x w) i = E.used st i := by
  ext a
  simp only [used, stepCore, X, mem_image, mem_inter, mem_insert, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, ⟨rfl | hu, hcu⟩, rfl⟩
    · exact absurd hcu hcx
    · have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ hu)
      exact ⟨u, ⟨hu, hcu⟩, (Function.update_of_ne hne _ _).symm⟩
  · rintro ⟨u, ⟨hu, hcu⟩, rfl⟩
    have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ hu)
    exact ⟨u, ⟨Or.inr hu, hcu⟩, Function.update_of_ne hne _ _⟩

theorem used_stepCore_eq {st : BlowUpState α β r} {x : β} {w : α} (hx : x ∉ st.emb) :
    E.used (E.stepCore st x w) (E.c x) = insert w (E.used st (E.c x)) := by
  ext a
  simp only [used, stepCore, X, mem_image, mem_inter, mem_insert, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, ⟨rfl | hu, hcu⟩, rfl⟩
    · exact Or.inl (Function.update_self _ _ _)
    · have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ hu)
      exact Or.inr ⟨u, ⟨hu, hcu⟩, (Function.update_of_ne hne _ _).symm⟩
  · rintro (rfl | ⟨u, ⟨hu, hcu⟩, rfl⟩)
    · exact ⟨x, ⟨Or.inl rfl, rfl⟩, Function.update_self _ _ _⟩
    · have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ hu)
      exact ⟨u, ⟨Or.inr hu, hcu⟩, Function.update_of_ne hne _ _⟩

theorem free_stepCore_ne {st : BlowUpState α β r} {x : β} {w : α} {i : Fin r}
    (hx : x ∉ st.emb) (hcx : E.c x ≠ i) :
    E.free (E.stepCore st x w) i = E.free st i := by
  simp only [free, E.used_stepCore_ne hx hcx]

theorem free_stepCore_eq {st : BlowUpState α β r} {x : β} {w : α} (hx : x ∉ st.emb) :
    E.free (E.stepCore st x w) (E.c x) = (E.free st (E.c x)).erase w := by
  ext a
  simp only [free, E.used_stepCore_eq hx, mem_sdiff, mem_insert, mem_erase, not_or]
  tauto

theorem free_stepCore_sub {st : BlowUpState α β r} {x : β} {w : α} (hx : x ∉ st.emb)
    (i : Fin r) : E.free (E.stepCore st x w) i ⊆ E.free st i := by
  by_cases hcx : E.c x = i
  · subst hcx; rw [E.free_stepCore_eq hx]; exact erase_subset _ _
  · rw [E.free_stepCore_ne hx hcx]

theorem cand_stepCore_adj {st : BlowUpState α β r} {x y : β} {w : α}
    (hx : x ∉ st.emb) (hadj : H.Adj x y) :
    E.cand (E.stepCore st x w) y = G.neighborFinset w ∩ E.cand st y := by
  have hne : E.c x ≠ E.c y := R.ne_of_adj (E.c.map_rel hadj)
  simp only [cand, E.candFull_stepCore_adj hx hadj, E.free_stepCore_ne hx hne, inter_assoc]

theorem cand_stepCore_not_adj_ne {st : BlowUpState α β r} {x y : β} {w : α}
    (hx : x ∉ st.emb) (hnadj : ¬ H.Adj x y) (hne : E.c x ≠ E.c y) :
    E.cand (E.stepCore st x w) y = E.cand st y := by
  simp only [cand, E.candFull_stepCore_not_adj hx hnadj, E.free_stepCore_ne hx hne]

theorem cand_stepCore_not_adj_eq {st : BlowUpState α β r} {x y : β} {w : α}
    (hx : x ∉ st.emb) (hnadj : ¬ H.Adj x y) (heq : E.c x = E.c y) :
    E.cand (E.stepCore st x w) y = (E.cand st y).erase w := by
  simp only [cand, E.candFull_stepCore_not_adj hx hnadj, ← heq, E.free_stepCore_eq hx]
  ext a; simp only [mem_inter, mem_erase]; tauto

theorem cand_stepCore_sub {st : BlowUpState α β r} {x y : β} {w : α} (hx : x ∉ st.emb) :
    E.cand (E.stepCore st x w) y ⊆ E.cand st y :=
  inter_subset_inter (E.candFull_stepCore_sub hx) (E.free_stepCore_sub hx (E.c y))

theorem candR_stepCore_not_adj {st : BlowUpState α β r} {x b : β} {w : α}
    (hx : x ∉ st.emb) (hnadj : ¬ H.Adj x b) :
    E.candR (E.stepCore st x w) b = E.candR st b := by
  simp only [candR, E.candFull_stepCore_not_adj hx hnadj]

theorem candR_stepCore_adj {st : BlowUpState α β r} {x b : β} {w : α}
    (hx : x ∉ st.emb) (hadj : H.Adj x b) :
    E.candR (E.stepCore st x w) b = G.neighborFinset w ∩ E.candR st b := by
  simp only [candR, E.candFull_stepCore_adj hx hadj, inter_assoc]

/-! ### Section 2: Core Invariants, Combined Potential `Φ`, and `Φ₂` Supermartingale -/

/-- Partial-embedding validity invariant maintained throughout Phases 1 and 2. -/
structure InvBasic (st : BlowUpState α β r) : Prop where
  emb_sub : st.emb ⊆ E.HMain
  procB_sub : st.procB ⊆ E.BAll
  mem_V : ∀ u ∈ st.emb, st.φ u ∈ E.V (E.c u) \ E.Res (E.c u)
  inj : ∀ u ∈ st.emb, ∀ v ∈ st.emb, st.φ u = st.φ v → u = v
  adj : ∀ u ∈ st.emb, ∀ v ∈ st.emb, H.Adj u v → G.Adj (st.φ u) (st.φ v)
  touch : ∀ u ∈ st.emb, u ∈ E.Touch (E.c u) → st.φ u ∈ E.U (E.c u)

/-- Bad-hit tracking invariant connecting unhit vertices in `S' ∈ SSet i` to `candFull ∩ T`. -/
structure InvHit (st : BlowUpState α β r) : Prop where
  not_hit : ∀ i ∈ E.Large, ∀ T ∈ E.TSet i, ∀ S' ∈ E.SSet i, ∀ y ∈ S',
    y ∉ st.hitSet i T S' →
      (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (#T : ℝ) ≤
        (#(E.candFull st y ∩ T) : ℝ)
  card_hitSet : ∀ i ∈ E.Large, ∀ T ∈ E.TSet i, ∀ S' ∈ E.SSet i,
    #(st.hitSet i T S') ≤ st.hits i T S'
  seen_le : ∀ i ∈ E.Large, ∀ T ∈ E.TSet i, ∀ S' ∈ E.SSet i,
    st.seen i T S' ≤ #(st.emb ∩ S'.biUnion (fun y ↦ H.neighborFinset y))

theorem stepCore_invBasic {st : BlowUpState α β r} (hB : E.InvBasic st)
    {x : β} {w : α} (hxM : x ∈ E.HMain) (hx : x ∉ st.emb)
    (hw : w ∈ E.cand st x) (hwU : x ∈ E.Touch (E.c x) → w ∈ E.U (E.c x)) :
    E.InvBasic (E.stepCore st x w) := by
  have hwCF : w ∈ E.candFull st x := (mem_inter.1 hw).1
  have hwF : w ∈ E.free st (E.c x) := (mem_inter.1 hw).2
  have hwVR : w ∈ E.V (E.c x) \ E.Res (E.c x) := (mem_sdiff.1 hwF).1
  have hwnotU : w ∉ E.used st (E.c x) := (mem_sdiff.1 hwF).2
  refine ⟨insert_subset hxM hB.emb_sub, hB.procB_sub, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases mem_insert.1 hu with hux | hu'
    · subst hux; simpa [stepCore] using hwVR
    · have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ hu')
      simpa [stepCore, Function.update_of_ne hne] using hB.mem_V u hu'
  · intro u hu v hv heq
    rcases mem_insert.1 hu with hux | hu' <;> rcases mem_insert.1 hv with hvx | hv'
    · rw [hux, hvx]
    · rw [hux] at heq
      have hne : v ≠ x := fun hEq ↦ hx (hEq ▸ hv')
      simp only [stepCore, Function.update_self, Function.update_of_ne hne] at heq
      exfalso
      by_cases hcv : E.c v = E.c x
      · exact hwnotU (E.mem_used_iff.2 ⟨v, hv', hcv, heq.symm⟩)
      · exact Finset.disjoint_left.1 (E.hdisjV (E.c x) (E.c v) (Ne.symm hcv))
          (mem_sdiff.1 hwVR).1 (heq ▸ (mem_sdiff.1 (hB.mem_V v hv')).1)
    · rw [hvx] at heq
      have hne : u ≠ x := fun hEq ↦ hx (hEq ▸ hu')
      simp only [stepCore, Function.update_self, Function.update_of_ne hne] at heq
      exfalso
      by_cases hcu : E.c u = E.c x
      · exact hwnotU (E.mem_used_iff.2 ⟨u, hu', hcu, heq⟩)
      · exact Finset.disjoint_left.1 (E.hdisjV (E.c x) (E.c u) (Ne.symm hcu))
          (mem_sdiff.1 hwVR).1 (heq.symm ▸ (mem_sdiff.1 (hB.mem_V u hu')).1)
    · have hneu : u ≠ x := fun hEq ↦ hx (hEq ▸ hu')
      have hnev : v ≠ x := fun hEq ↦ hx (hEq ▸ hv')
      simp only [stepCore, Function.update_of_ne hneu, Function.update_of_ne hnev] at heq
      exact hB.inj u hu' v hv' heq
  · intro u hu v hv hadj
    rcases mem_insert.1 hu with hux | hu' <;> rcases mem_insert.1 hv with hvx | hv'
    · rw [hux, hvx] at hadj
      exact absurd hadj (H.loopless.irrefl x)
    · rw [hux] at hadj ⊢
      have hnev : v ≠ x := fun hEq ↦ hx (hEq ▸ hv')
      simp only [stepCore, Function.update_self, Function.update_of_ne hnev]
      exact ((mem_filter.1 hwCF).2 v (mem_inter.2 ⟨(mem_neighborFinset H x v).2 hadj, hv'⟩)).symm
    · rw [hvx] at hadj ⊢
      have hneu : u ≠ x := fun hEq ↦ hx (hEq ▸ hu')
      simp only [stepCore, Function.update_self, Function.update_of_ne hneu]
      exact (mem_filter.1 hwCF).2 u (mem_inter.2 ⟨(mem_neighborFinset H x u).2 hadj.symm, hu'⟩)
    · have hneu : u ≠ x := fun hEq ↦ hx (hEq ▸ hu')
      have hnev : v ≠ x := fun hEq ↦ hx (hEq ▸ hv')
      simp only [stepCore, Function.update_of_ne hneu, Function.update_of_ne hnev]
      exact hB.adj u hu' v hv' hadj
  · intro u hu huT
    rcases mem_insert.1 hu with hux | hu'
    · subst hux; simpa [stepCore] using hwU huT
    · have hneu : u ≠ x := fun hEq ↦ hx (hEq ▸ hu')
      simpa [stepCore, Function.update_of_ne hneu] using hB.touch u hu' huT

theorem unique_adj_of_mem_SSet {i : Fin r} {S' : Finset β} (hS' : S' ∈ E.SSet i)
    {x y₁ y₂ : β} (hy₁ : y₁ ∈ S') (h1 : H.Adj x y₁) (hy₂ : y₂ ∈ S') (h2 : H.Adj x y₂) :
    y₁ = y₂ := by
  by_contra hne
  have hdisj := (E.mem_SSet_iff.1 hS').2.2 y₁ hy₁ y₂ hy₂ hne
  exact Finset.disjoint_left.1 hdisj ((mem_neighborFinset H y₁ x).2 h1.symm)
    ((mem_neighborFinset H y₂ x).2 h2.symm)

theorem stepCore_invHit {st : BlowUpState α β r} (hH : E.InvHit st)
    {x : β} {w : α} (hx : x ∉ st.emb) :
    E.InvHit (E.stepCore st x w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hiL T hT S' hS' y hyS' hynot'
    by_cases hadj : H.Adj x y
    · have hex : ∃ y' ∈ S', H.Adj x y' := ⟨y, hyS', hadj⟩
      have hch : hex.choose = y :=
        E.unique_adj_of_mem_SSet hS' hex.choose_spec.1 hex.choose_spec.2 hyS' hadj
      have hnotHit : ¬ E.isHit st T y w := by
        intro hhit
        apply hynot'
        dsimp [stepCore, cite]
        rw [dite_eq_left hex]
        have hhit' : E.isHit st T hex.choose w := hch.symm ▸ hhit
        rw [ite_eq_left hhit', hch]
        exact mem_insert_self y _
      have hynot : y ∉ st.hitSet i T S' := by
        intro hyin
        apply hynot'
        dsimp [stepCore, cite]
        rw [dite_eq_left hex]
        have hnotHit' : ¬ E.isHit st T hex.choose w := hch.symm ▸ hnotHit
        rw [ite_eq_right hnotHit']
        exact hyin
      have hprev := hH.not_hit i hiL T hT S' hS' y hyS' hynot
      have hdeg_le : #(H.neighborFinset y ∩ st.emb) ≤ Δ :=
        (card_le_card inter_subset_left).trans
          (by rw [card_neighborFinset_eq_degree]; exact E.hΔH y)
      have hpow_le : (δ - E.P.ε) ^ Δ ≤ (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) :=
        pow_le_pow_of_le_one E.delta_sub_eps_pos.le E.delta_sub_eps_le_one hdeg_le
      have hbig : (δ - E.P.ε) ^ Δ * (#T : ℝ) ≤ (#(E.candFull st y ∩ T) : ℝ) :=
        (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans hprev
      have hgood : (δ - E.P.ε) * (#(E.candFull st y ∩ T) : ℝ) ≤
          (#(G.neighborFinset w ∩ (E.candFull st y ∩ T)) : ℝ) := by
        by_contra hlt
        push Not at hlt
        exact hnotHit ⟨hbig, hlt⟩
      have hnb_eq : H.neighborFinset y ∩ insert x st.emb =
          insert x (H.neighborFinset y ∩ st.emb) := by
        ext u; simp only [mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨huy, rfl | hu⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huy, hu⟩
        · rintro (rfl | ⟨huy, hu⟩)
          · exact ⟨hadj.symm, Or.inl rfl⟩
          · exact ⟨huy, Or.inr hu⟩
      have hxnot : x ∉ H.neighborFinset y ∩ st.emb := fun h ↦ hx (mem_inter.1 h).2
      have hcard_nb : #(H.neighborFinset y ∩ (E.stepCore st x w).emb) =
          #(H.neighborFinset y ∩ st.emb) + 1 := by
        simp only [stepCore, hnb_eq, card_insert_of_notMem hxnot]
      rw [hcard_nb, E.candFull_stepCore_adj hx hadj, inter_assoc, pow_succ']
      calc
        (δ - E.P.ε) * (δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (#T : ℝ)
            = (δ - E.P.ε) * ((δ - E.P.ε) ^ #(H.neighborFinset y ∩ st.emb) * (#T : ℝ)) := by ring
        _ ≤ (δ - E.P.ε) * (#(E.candFull st y ∩ T) : ℝ) :=
          mul_le_mul_of_nonneg_left hprev E.delta_sub_eps_pos.le
        _ ≤ (#(G.neighborFinset w ∩ (E.candFull st y ∩ T)) : ℝ) := hgood
    · have hynot : y ∉ st.hitSet i T S' := by
        intro hyin
        apply hynot'
        simp only [stepCore, cite]
        split_ifs
        · exact mem_insert_of_mem hyin
        · exact hyin
        · exact hyin
      have hnb_eq : H.neighborFinset y ∩ (E.stepCore st x w).emb =
          H.neighborFinset y ∩ st.emb := by
        ext u; simp only [stepCore, mem_inter, mem_insert, mem_neighborFinset]
        constructor
        · rintro ⟨huy, rfl | hu⟩
          · exact absurd huy.symm hadj
          · exact ⟨huy, hu⟩
        · rintro ⟨huy, hu⟩; exact ⟨huy, Or.inr hu⟩
      rw [hnb_eq, E.candFull_stepCore_not_adj hx hadj]
      exact hH.not_hit i hiL T hT S' hS' y hyS' hynot
  · intro i hiL T hT S' hS'
    have hprev := hH.card_hitSet i hiL T hT S' hS'
    simp only [stepCore, cite]
    split_ifs
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right hprev 1)
    · exact hprev
    · exact hprev
  · intro i hiL T hT S' hS'
    have hprev := hH.seen_le i hiL T hT S' hS'
    simp only [stepCore]
    split_ifs with hex
    · rcases hex with ⟨y, hyS', hadj⟩
      have hxmem : x ∈ S'.biUnion (fun y ↦ H.neighborFinset y) :=
        mem_biUnion.2 ⟨y, hyS', (mem_neighborFinset H y x).2 hadj.symm⟩
      have hEq : insert x st.emb ∩ S'.biUnion (fun y ↦ H.neighborFinset y) =
          insert x (st.emb ∩ S'.biUnion (fun y ↦ H.neighborFinset y)) := by
        ext u; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hu, hbi⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hu, hbi⟩
        · rintro (rfl | ⟨hu, hbi⟩)
          · exact ⟨Or.inl rfl, hxmem⟩
          · exact ⟨Or.inr hu, hbi⟩
      have hxnot : x ∉ st.emb ∩ S'.biUnion (fun y ↦ H.neighborFinset y) :=
        fun h ↦ hx (mem_inter.1 h).1
      rw [hEq, card_insert_of_notMem hxnot]
      exact Nat.add_le_add_right hprev 1
    · exact hprev.trans (card_le_card (inter_subset_inter_right (subset_insert x st.emb)))

theorem free_card_ge {st : BlowUpState α β r} (hB : E.InvBasic st)
    {i : Fin r} (hi : i ∈ E.Large) :
    (E.P.α / 3) * (E.n i : ℝ) ≤ (#(E.free st i) : ℝ) := by
  have hdisj_sub : E.used st i ⊆ E.V i \ E.Res i := by
    intro a ha
    rcases E.mem_used_iff.1 ha with ⟨u, huemb, hcu, rfl⟩
    simpa [hcu] using hB.mem_V u huemb
  have hused_le : #(E.used st i) ≤ E.n i - #(E.B i) := by
    have hsub : st.emb ∩ E.X i ⊆ E.X i \ E.B i := by
      intro u hu
      rcases mem_inter.1 hu with ⟨huemb, huX⟩
      refine mem_sdiff.2 ⟨huX, fun huB ↦ ?_⟩
      exact (mem_sdiff.1 (hB.emb_sub huemb)).2 (mem_biUnion.2 ⟨i, hi, huB⟩)
    calc
      #(E.used st i) ≤ #(st.emb ∩ E.X i) := card_image_le
      _ ≤ #(E.X i \ E.B i) := card_le_card hsub
      _ = #(E.X i) - #(E.B i) := card_sdiff_of_subset (E.hBin i (E.mem_Large_iff.1 hi)).1
      _ = E.n i - #(E.B i) := by rw [E.card_X_eq i]
  have hB_le_n : #(E.B i) ≤ E.n i := by
    have := card_le_card (E.hBin i (E.mem_Large_iff.1 hi)).1
    rwa [E.hcard i] at this
  have hRes_le_n : #(E.Res i) ≤ E.n i := card_le_card (E.hResSub i)
  have hfree_eq : #(E.free st i) = E.n i - #(E.Res i) - #(E.used st i) := by
    rw [free, card_sdiff_of_subset hdisj_sub, card_sdiff_of_subset (E.hResSub i)]
    rfl
  have hfree_ge_nat : #(E.B i) - #(E.Res i) ≤ #(E.free st i) := by omega
  have hRes_le_B : (#(E.Res i) : ℝ) ≤ (#(E.B i) : ℝ) := by
    have hnn : (0 : ℝ) ≤ (E.P.α / 3) * (E.n i : ℝ) := by have := E.P.hα_pos; positivity
    linarith [E.m_sub_k_ge_third hi]
  have hRes_le_B_nat : #(E.Res i) ≤ #(E.B i) := by exact_mod_cast hRes_le_B
  have hR : ((#(E.B i) : ℝ) - (#(E.Res i) : ℝ)) ≤ (#(E.free st i) : ℝ) := by
    have : ((#(E.B i) - #(E.Res i) : ℕ) : ℝ) ≤ (#(E.free st i) : ℝ) := by
      exact_mod_cast hfree_ge_nat
    rwa [Nat.cast_sub hRes_le_B_nat] at this
  exact (E.m_sub_k_ge_third hi).trans hR

theorem free_mem_TSet {st : BlowUpState α β r} (hB : E.InvBasic st)
    {i : Fin r} (hi : i ∈ E.Large) : E.free st i ∈ E.TSet i :=
  E.mem_TSet_iff.2 ⟨sdiff_subset, E.free_card_ge hB hi⟩

/-! #### Combined Potential Functions `Φ₁₂`, `Φ₁₃`, `Φ₂`, `Φ` -/

/-- Per-buffer-vertex multiplicative factor for the Regime-2 Hall potential `Φ₁₂`. -/
noncomputable def factor12 (st : BlowUpState α β r) (T : Finset α) (b : β) : ℝ :=
  if Disjoint (E.candFull st b) T then (2 : ℝ) ^ E.P.K₁ / 2 else 1 / 2

/-- Per-buffer-vertex multiplicative factor for the Regime-3 Hall potential `Φ₁₃`. -/
noncomputable def factor13 (st : BlowUpState α β r) (v : α) (b : β) : ℝ :=
  if v ∈ E.candFull st b then (1 / 2 : ℝ) / (1 - E.P.q / 2) else 1 / (1 - E.P.q / 2)

/-- Regime-2 Hall potential `Φ₁₂` controlling empty candidate sets against large `T ⊆ V i`. -/
noncomputable def phi12 (st : BlowUpState α β r) : ℝ :=
  ∑ i ∈ E.Large, (1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n i)) *
    ∑ T ∈ E.T12Set i, ∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b

/-- Regime-3 Hall potential `Φ₁₃` ensuring every `v ∈ V i` belongs to many buffer candidate sets. -/
noncomputable def phi13 (st : BlowUpState α β r) : ℝ :=
  ∑ i ∈ E.Large, (1 / (4 * (r : ℝ) * (E.n i : ℝ))) *
    ∑ v ∈ E.V i, ∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b

/-- Per-witness exponential martingale term for the priority-queue potential `Φ₂`. -/
noncomputable def term2 (st : BlowUpState α β r) (i : Fin r) (T : Finset α)
    (S' : Finset β) : ℝ :=
  (1 / E.p₂) ^ st.hits i T S' * (1 / 2 : ℝ) ^ st.seen i T S'

/-- Priority-queue potential `Φ₂` bounding historical queue sizes in every large cluster. -/
noncomputable def phi2 (st : BlowUpState α β r) : ℝ :=
  ∑ i ∈ E.Large, (1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n i)) *
    ∑ T ∈ E.TSet i, ∑ S' ∈ E.SSet i, E.term2 st i T S'

/-- Combined potential `Φ = Φ₁₂ + Φ₁₃ + Φ₂` kept at most `3 / 4` throughout Phases 1 and 2. -/
noncomputable def phi (st : BlowUpState α β r) : ℝ :=
  E.phi12 st + E.phi13 st + E.phi2 st

theorem factor12_eq (st : BlowUpState α β r) (T : Finset α) (b : β) :
    E.factor12 st T b =
      if Disjoint (E.candFull st b) T then (2 : ℝ) ^ E.P.K₁ / 2 else 1 / 2 := by rfl

theorem factor13_eq (st : BlowUpState α β r) (v : α) (b : β) :
    E.factor13 st v b =
      if v ∈ E.candFull st b then (1 / 2 : ℝ) / (1 - E.P.q / 2) else 1 / (1 - E.P.q / 2) := by rfl

theorem phi12_eq (st : BlowUpState α β r) :
    E.phi12 st = ∑ i ∈ E.Large, (1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n i)) *
      ∑ T ∈ E.T12Set i, ∏ b ∈ E.B i ∩ st.procB, E.factor12 st T b := by rfl

theorem phi13_eq (st : BlowUpState α β r) :
    E.phi13 st = ∑ i ∈ E.Large, (1 / (4 * (r : ℝ) * (E.n i : ℝ))) *
      ∑ v ∈ E.V i, ∏ b ∈ E.B i ∩ st.procB, E.factor13 st v b := by rfl

theorem term2_eq (st : BlowUpState α β r) (i : Fin r) (T : Finset α) (S' : Finset β) :
    E.term2 st i T S' = (1 / E.p₂) ^ st.hits i T S' * (1 / 2 : ℝ) ^ st.seen i T S' := by rfl

theorem phi2_eq (st : BlowUpState α β r) :
    E.phi2 st = ∑ i ∈ E.Large, (1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n i)) *
      ∑ T ∈ E.TSet i, ∑ S' ∈ E.SSet i, E.term2 st i T S' := by rfl

theorem phi_eq (st : BlowUpState α β r) :
    E.phi st = E.phi12 st + E.phi13 st + E.phi2 st := by rfl

@[simp] theorem candFull_with_procB (st : BlowUpState α β r) (p : Finset β) (y : β) :
    E.candFull { st with procB := p } y = E.candFull st y := by rfl

theorem candR_with_procB (st : BlowUpState α β r) (p : Finset β) (b : β) :
    E.candR { st with procB := p } b = E.candR st b := by rfl

@[simp] theorem phi2_with_procB (st : BlowUpState α β r) (p : Finset β) :
    E.phi2 { st with procB := p } = E.phi2 st := by rfl

@[simp] theorem candFull_with_Q (st : BlowUpState α β r) (q qh : Finset β) (y : β) :
    E.candFull { st with Q := q, Qhist := qh } y = E.candFull st y := by rfl

@[simp] theorem free_with_Q (st : BlowUpState α β r) (q qh : Finset β) (i : Fin r) :
    E.free { st with Q := q, Qhist := qh } i = E.free st i := by rfl

theorem cand_with_Q (st : BlowUpState α β r) (q qh : Finset β) (y : β) :
    E.cand { st with Q := q, Qhist := qh } y = E.cand st y := by rfl

theorem candR_with_Q (st : BlowUpState α β r) (q qh : Finset β) (b : β) :
    E.candR { st with Q := q, Qhist := qh } b = E.candR st b := by rfl

@[simp] theorem phi12_with_Q (st : BlowUpState α β r) (q qh : Finset β) :
    E.phi12 { st with Q := q, Qhist := qh } = E.phi12 st := by rfl

@[simp] theorem phi13_with_Q (st : BlowUpState α β r) (q qh : Finset β) :
    E.phi13 { st with Q := q, Qhist := qh } = E.phi13 st := by rfl

@[simp] theorem phi2_with_Q (st : BlowUpState α β r) (q qh : Finset β) :
    E.phi2 { st with Q := q, Qhist := qh } = E.phi2 st := by rfl

@[simp] theorem phi_with_Q (st : BlowUpState α β r) (q qh : Finset β) :
    E.phi { st with Q := q, Qhist := qh } = E.phi st := by rfl

theorem factor12_nonneg (st : BlowUpState α β r) (T : Finset α) (b : β) :
    0 ≤ E.factor12 st T b := by
  dsimp [factor12]; split_ifs <;> positivity

theorem factor13_nonneg (st : BlowUpState α β r) (v : α) (b : β) :
    0 ≤ E.factor13 st v b := by
  dsimp [factor13]
  have hden : 0 < 1 - E.P.q / 2 := by linarith [E.P.hq_le_one]
  split_ifs <;> positivity

theorem term2_nonneg (st : BlowUpState α β r) (i : Fin r) (T : Finset α) (S' : Finset β) :
    0 ≤ E.term2 st i T S' := by
  dsimp [term2]; have := E.p2_pos; positivity

theorem phi12_nonneg (st : BlowUpState α β r) : 0 ≤ E.phi12 st :=
  sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ E.factor12_nonneg st _ _)

theorem phi13_nonneg (st : BlowUpState α β r) : 0 ≤ E.phi13 st :=
  sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ E.factor13_nonneg st _ _)

theorem phi2_nonneg (st : BlowUpState α β r) : 0 ≤ E.phi2 st :=
  sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ E.term2_nonneg st _ _ _)

/-- Initial empty embedding state at the start of Phase 1. -/
noncomputable def initState : BlowUpState α β r :=
  { emb := ∅
    φ := fun u ↦ (by
      have hne : (E.V (E.c u)).Nonempty := by
        rw [← card_pos, ← E.hcard (E.c u)]
        exact card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      exact hne.choose)
    Q := ∅
    Qhist := ∅
    procB := ∅
    hits := fun _ _ _ ↦ 0
    seen := fun _ _ _ ↦ 0
    hitSet := fun _ _ _ ↦ ∅ }

@[simp] theorem initState_emb : E.initState.emb = ∅ := by rfl

@[simp] theorem initState_procB : E.initState.procB = ∅ := by rfl

@[simp] theorem initState_Q : E.initState.Q = ∅ := by rfl

@[simp] theorem initState_Qhist : E.initState.Qhist = ∅ := by rfl

@[simp] theorem candFull_initState (y : β) : E.candFull E.initState y = E.V (E.c y) := by
  ext v; simp [candFull, initState]

theorem init_invBasic : E.InvBasic E.initState := by
  refine ⟨empty_subset _, empty_subset _, ?_, ?_, ?_, ?_⟩ <;>
    intro u hu <;> exact False.elim (notMem_empty _ hu)

theorem init_invHit : E.InvHit E.initState := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _ T hT S' hS' y hyS' _
    have hyX : y ∈ E.X i := (mem_inter.1 ((E.mem_SSet_iff.1 hS').1 hyS')).2
    have hcy : E.c y = i := E.mem_X_iff.1 hyX
    have hTsub : T ⊆ E.V i := (E.mem_TSet_iff.1 hT).1.trans sdiff_subset
    rw [E.initState_emb, inter_empty, card_empty, pow_zero, one_mul, E.candFull_initState, hcy,
      inter_eq_right.2 hTsub]
  · intro _ _ _ _ _ _; simp [initState]
  · intro _ _ _ _ _ _; simp [initState]

theorem phi_init_le : E.phi E.initState ≤ 3 / 4 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 E.hr
  have hLarge_le : (#E.Large : ℝ) ≤ (r : ℝ) := by
    have := card_le_univ E.Large
    simpa using (Nat.cast_le (α := ℝ).2 this)
  have h12 : E.phi12 E.initState ≤ 1 / 4 := by
    have hterm : ∀ i ∈ E.Large,
        (1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n i)) *
          ∑ T ∈ E.T12Set i, ∏ b ∈ E.B i ∩ E.initState.procB,
            E.factor12 E.initState T b ≤ 1 / (4 * (r : ℝ)) := by
      intro i _
      simp only [initState, inter_empty, prod_empty, sum_const, nsmul_eq_mul, mul_one]
      have hcard : (#(E.T12Set i) : ℝ) ≤ (2 : ℝ) ^ E.n i := by
        have hnat : #(E.T12Set i) ≤ 2 ^ E.n i :=
          (card_le_card (filter_subset _ _)).trans (by rw [card_powerset]; rfl)
        exact_mod_cast hnat
      calc
        1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n i) * (#(E.T12Set i) : ℝ)
            ≤ 1 / (4 * (r : ℝ) * (2 : ℝ) ^ E.n i) * (2 : ℝ) ^ E.n i :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = 1 / (4 * (r : ℝ)) := by
          have h2 : (2 : ℝ) ^ E.n i ≠ 0 := by positivity
          field_simp [hr_pos.ne', h2]
    calc
      E.phi12 E.initState ≤ ∑ _i ∈ E.Large, (1 / (4 * (r : ℝ))) := sum_le_sum hterm
      _ = (#E.Large : ℝ) * (1 / (4 * (r : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (1 / (4 * (r : ℝ))) := mul_le_mul_of_nonneg_right hLarge_le (by positivity)
      _ = 1 / 4 := by field_simp [hr_pos.ne']
  have h13 : E.phi13 E.initState ≤ 1 / 4 := by
    have hterm : ∀ i ∈ E.Large,
        (1 / (4 * (r : ℝ) * (E.n i : ℝ))) *
          ∑ v ∈ E.V i, ∏ b ∈ E.B i ∩ E.initState.procB,
            E.factor13 E.initState v b = 1 / (4 * (r : ℝ)) := by
      intro i hi
      simp only [initState, inter_empty, prod_empty, sum_const, nsmul_eq_mul, mul_one]
      have hn_pos : (0 : ℝ) < (E.n i : ℝ) := Nat.cast_pos.2 (E.V_nonempty hi).card_pos
      change 1 / (4 * (r : ℝ) * (E.n i : ℝ)) * (E.n i : ℝ) = 1 / (4 * (r : ℝ))
      field_simp [hr_pos.ne', hn_pos.ne']
    calc
      E.phi13 E.initState = ∑ _i ∈ E.Large, (1 / (4 * (r : ℝ))) := sum_congr rfl hterm
      _ = (#E.Large : ℝ) * (1 / (4 * (r : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (1 / (4 * (r : ℝ))) := mul_le_mul_of_nonneg_right hLarge_le (by positivity)
      _ = 1 / 4 := by field_simp [hr_pos.ne']
  have h2 : E.phi2 E.initState ≤ 1 / 4 := by
    have hterm : ∀ i ∈ E.Large,
        (1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n i)) *
          ∑ T ∈ E.TSet i, ∑ S' ∈ E.SSet i, E.term2 E.initState i T S' ≤ 1 / (4 * (r : ℝ)) := by
      intro i _
      simp only [term2, initState, pow_zero, mul_one, sum_const, nsmul_eq_mul]
      have hT : (#(E.TSet i) : ℝ) ≤ (2 : ℝ) ^ E.n i := by
        have hnat : #(E.TSet i) ≤ 2 ^ E.n i := by
          calc
            #(E.TSet i) ≤ #(E.V i \ E.Res i).powerset := card_le_card (filter_subset _ _)
            _ = 2 ^ #(E.V i \ E.Res i) := card_powerset _
            _ ≤ 2 ^ E.n i := Nat.pow_le_pow_right (by decide) (card_le_card sdiff_subset)
        exact_mod_cast hnat
      have hS : (#(E.SSet i) : ℝ) ≤ (2 : ℝ) ^ E.n i := by
        have hnat : #(E.SSet i) ≤ 2 ^ E.n i := by
          calc
            #(E.SSet i) ≤ #(E.HRest ∩ E.X i).powerset := card_le_card (filter_subset _ _)
            _ = 2 ^ #(E.HRest ∩ E.X i) := card_powerset _
            _ ≤ 2 ^ #(E.X i) := Nat.pow_le_pow_right (by decide) (card_le_card inter_subset_right)
            _ = 2 ^ E.n i := by rw [E.card_X_eq i]
        exact_mod_cast hnat
      have hprod : (#(E.TSet i) : ℝ) * (#(E.SSet i) : ℝ) ≤ (4 : ℝ) ^ E.n i := by
        calc
          (#(E.TSet i) : ℝ) * (#(E.SSet i) : ℝ) ≤ (2 : ℝ) ^ E.n i * (2 : ℝ) ^ E.n i :=
            mul_le_mul hT hS (Nat.cast_nonneg _) (by positivity)
          _ = (4 : ℝ) ^ E.n i := by rw [← mul_pow]; norm_num
      calc
        1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n i) * ((#(E.TSet i) : ℝ) * (#(E.SSet i) : ℝ))
            ≤ 1 / (4 * (r : ℝ) * (4 : ℝ) ^ E.n i) * (4 : ℝ) ^ E.n i :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 1 / (4 * (r : ℝ)) := by
          have h4 : (4 : ℝ) ^ E.n i ≠ 0 := by positivity
          field_simp [hr_pos.ne', h4]
    calc
      E.phi2 E.initState ≤ ∑ _i ∈ E.Large, (1 / (4 * (r : ℝ))) := sum_le_sum hterm
      _ = (#E.Large : ℝ) * (1 / (4 * (r : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (1 / (4 * (r : ℝ))) := mul_le_mul_of_nonneg_right hLarge_le (by positivity)
      _ = 1 / 4 := by field_simp [hr_pos.ne']
  dsimp [phi]
  linarith

/-! #### General One-Step `Φ₂` Supermartingale -/

private lemma avg_term2_stepCore_le {st : BlowUpState α β r} {x : β} {A : Finset α}
    (hxL : E.c x ∈ E.Large) (hAsub : A ⊆ E.V (E.c x))
    (hAcard : (E.P.σ₂ / 2) * (E.n (E.c x) : ℝ) ≤ (#A : ℝ))
    {i : Fin r} (hiL : i ∈ E.Large) {T : Finset α} (hT : T ∈ E.TSet i)
    {S' : Finset β} (hS' : S' ∈ E.SSet i) :
    (1 / (#A : ℝ)) * ∑ w ∈ A, E.term2 (E.stepCore st x w) i T S' ≤ E.term2 st i T S' := by
  classical
  have hApos : (0 : ℝ) < (#A : ℝ) := by
    have hn : (0 : ℝ) < (E.n (E.c x) : ℝ) := Nat.cast_pos.2 (E.V_nonempty hxL).card_pos
    have := E.sigma2_pos
    nlinarith
  by_cases hex : ∃ y ∈ S', H.Adj x y
  · set y := hex.choose
    have hyS' : y ∈ S' := hex.choose_spec.1
    have hxy : H.Adj x y := hex.choose_spec.2
    have hcy : E.c y = i := E.mem_X_iff.1 (mem_inter.1 ((E.mem_SSet_iff.1 hS').1 hyS')).2
    have hR : R.Adj (E.c x) i := hcy ▸ E.c.map_rel hxy
    have hstep : ∀ w ∈ A, E.term2 (E.stepCore st x w) i T S' ≤
        E.term2 st i T S' *
          ((1 / 2 : ℝ) + cite (E.isHit st T y w) (1 / (2 * E.p₂)) 0) := by
      intro w _
      have hold_nn := E.term2_nonneg st i T S'
      simp only [term2, stepCore, cite, dite_eq_left hex, ite_eq_left hex]
      change (1 / E.p₂) ^ (@ite ℕ (E.isHit st T y w) _ (st.hits i T S' + 1) (st.hits i T S')) *
          (1 / 2 : ℝ) ^ (st.seen i T S' + 1) ≤
        (1 / E.p₂) ^ st.hits i T S' * (1 / 2 : ℝ) ^ st.seen i T S' *
          ((1 / 2 : ℝ) + @ite ℝ (E.isHit st T y w) _ (1 / (2 * E.p₂)) 0)
      by_cases hhit : E.isHit st T y w
      · simp only [ite_eq_left hhit, pow_succ]
        have hEq : (1 / E.p₂) ^ st.hits i T S' * (1 / E.p₂) *
            ((1 / 2 : ℝ) ^ st.seen i T S' * (1 / 2)) =
            (1 / E.p₂) ^ st.hits i T S' * (1 / 2 : ℝ) ^ st.seen i T S' * (1 / (2 * E.p₂)) := by
          ring
        rw [hEq]
        have hle : (1 / (2 * E.p₂)) ≤ (1 / 2 : ℝ) + 1 / (2 * E.p₂) := by linarith
        exact mul_le_mul_of_nonneg_left hle hold_nn
      · simp only [ite_eq_right hhit, pow_succ, add_zero]
        have hEq : (1 / E.p₂) ^ st.hits i T S' * ((1 / 2 : ℝ) ^ st.seen i T S' * (1 / 2)) =
            (1 / E.p₂) ^ st.hits i T S' * (1 / 2 : ℝ) ^ st.seen i T S' * (1 / 2) := by ring
        exact hEq.le
    set hitA := cfilter (fun w ↦ E.isHit st T y w) A
    have hhitA_le : (#hitA : ℝ) ≤ E.p₂ * (#A : ℝ) := by
      by_cases hbig : (δ - E.P.ε) ^ Δ * (#T : ℝ) ≤ (#(E.candFull st y ∩ T) : ℝ)
      · have hTsub : T ⊆ E.V i := (E.mem_TSet_iff.1 hT).1.trans sdiff_subset
        have hTcard : (E.P.α / 3) * (E.n i : ℝ) ≤ (#T : ℝ) := (E.mem_TSet_iff.1 hT).2
        have hpow_ge : (δ / 2) ^ Δ ≤ (δ - E.P.ε) ^ Δ :=
          pow_le_pow_left₀ (by linarith [E.hδ0]) E.delta_sub_eps_ge Δ
        have hcfT_ge : (E.n i : ℝ) * E.P.ε ≤ (#(E.candFull st y ∩ T) : ℝ) := by
          have h1 : (E.P.σ₁ : ℝ) * (E.n i : ℝ) ≤ (δ / 2) ^ Δ * ((E.P.α / 3) * (E.n i : ℝ)) := by
            rw [E.P.hσ₁_eq]
            have hnn : (0 : ℝ) ≤ (δ / 2) ^ Δ * (E.P.α * (E.n i : ℝ)) := by
              have := E.hδ0; have := E.P.hα_pos; positivity
            nlinarith
          have h2 : (δ / 2) ^ Δ * ((E.P.α / 3) * (E.n i : ℝ)) ≤
              (δ - E.P.ε) ^ Δ * (#T : ℝ) :=
            mul_le_mul hpow_ge hTcard (by have := E.P.hα_pos; positivity)
              (pow_nonneg E.delta_sub_eps_pos.le Δ)
          have h3 : (E.n i : ℝ) * E.P.ε ≤ E.P.σ₁ * (E.n i : ℝ) := by
            have := E.P.hε_σ₁
            nlinarith [Nat.cast_nonneg (α := ℝ) (E.n i)]
          linarith
        have hbad_lt := E.card_badSet_lt hxL hiL hR (inter_subset_right.trans hTsub) hcfT_ge
        have hhit_sub : hitA ⊆ E.badSet (E.c x) (E.candFull st y ∩ T) := by
          intro w hw
          rcases mem_filter.1 hw with ⟨hwA, hhit⟩
          exact E.mem_badSet_iff.2 ⟨hAsub hwA, hhit.2⟩
        have hhit_lt : (#hitA : ℝ) < (E.n (E.c x) : ℝ) * E.P.ε :=
          lt_of_le_of_lt (by exact_mod_cast card_le_card hhit_sub) hbad_lt
        have hp2_mul : (E.n (E.c x) : ℝ) * E.P.ε ≤ E.p₂ * (#A : ℝ) := by
          have hσ := E.sigma2_pos
          dsimp [p₂]
          have h1 : 2 * E.P.ε / E.P.σ₂ * ((E.P.σ₂ / 2) * (E.n (E.c x) : ℝ)) =
              (E.n (E.c x) : ℝ) * E.P.ε := by field_simp [hσ.ne']
          have h2 : 2 * E.P.ε / E.P.σ₂ * ((E.P.σ₂ / 2) * (E.n (E.c x) : ℝ)) ≤
              2 * E.P.ε / E.P.σ₂ * (#A : ℝ) :=
            mul_le_mul_of_nonneg_left hAcard (by have := E.P.hε_pos; positivity)
          linarith
        exact hhit_lt.le.trans hp2_mul
      · have hemp : hitA = ∅ := by
          ext w; simp only [hitA, cfilter, mem_filter, notMem_empty, iff_false, not_and]
          intro _ hhit; exact hbig hhit.1
        rw [hemp, card_empty, Nat.cast_zero]
        have := E.p2_pos; positivity
    have hsum_ind : ∑ w ∈ A, ((1 / 2 : ℝ) + cite (E.isHit st T y w) (1 / (2 * E.p₂)) 0) ≤
        (#A : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      have hite_sum : ∑ w ∈ A, cite (E.isHit st T y w) (1 / (2 * E.p₂)) 0 =
          (#hitA : ℝ) * (1 / (2 * E.p₂)) := by
        have hEq : ∑ w ∈ A, cite (E.isHit st T y w) (1 / (2 * E.p₂)) 0 =
            ∑ w ∈ A, if E.isHit st T y w then (1 / (2 * E.p₂)) else 0 :=
          sum_congr rfl fun w _ ↦ by
            by_cases h : E.isHit st T y w <;> simp [cite, h]
        rw [hEq, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      rw [hite_sum]
      have hp2 := E.p2_pos
      have h1 : (#hitA : ℝ) * (1 / (2 * E.p₂)) ≤ (E.p₂ * (#A : ℝ)) * (1 / (2 * E.p₂)) :=
        mul_le_mul_of_nonneg_right hhitA_le (by positivity)
      have h2 : (E.p₂ * (#A : ℝ)) * (1 / (2 * E.p₂)) = (#A : ℝ) * (1 / 2) := by
        field_simp [hp2.ne']
      linarith
    calc
      (1 / (#A : ℝ)) * ∑ w ∈ A, E.term2 (E.stepCore st x w) i T S'
          ≤ (1 / (#A : ℝ)) * ∑ w ∈ A, (E.term2 st i T S' *
              ((1 / 2 : ℝ) + cite (E.isHit st T y w) (1 / (2 * E.p₂)) 0)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hstep) (by positivity)
      _ = E.term2 st i T S' * ((1 / (#A : ℝ)) *
            ∑ w ∈ A, ((1 / 2 : ℝ) + cite (E.isHit st T y w) (1 / (2 * E.p₂)) 0)) := by
        rw [← mul_sum]; ring
      _ ≤ E.term2 st i T S' * ((1 / (#A : ℝ)) * (#A : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_ind (by positivity))
          (E.term2_nonneg st i T S')
      _ = E.term2 st i T S' := by field_simp [hApos.ne']
  · have hEq : ∀ w ∈ A, E.term2 (E.stepCore st x w) i T S' = E.term2 st i T S' := by
      intro w _; simp [term2, stepCore, dite_eq_right hex, ite_eq_right hex]
    rw [sum_congr rfl hEq, sum_const, nsmul_eq_mul]
    have h1 : (1 / (#A : ℝ)) * ((#A : ℝ) * E.term2 st i T S') = E.term2 st i T S' := by
      field_simp [hApos.ne']
    exact h1.le

/-- General one-step `Φ₂` supermartingale for embedding `x` uniformly into any candidate set
`A ⊆ V (c x)` of cardinality at least `(σ₂ / 2) * n (c x)`. -/
theorem avg_phi2_stepCore_le {st : BlowUpState α β r} {x : β} {A : Finset α}
    (hxL : E.c x ∈ E.Large) (hAsub : A ⊆ E.V (E.c x))
    (hAcard : (E.P.σ₂ / 2) * (E.n (E.c x) : ℝ) ≤ (#A : ℝ)) :
    (1 / (#A : ℝ)) * ∑ w ∈ A, E.phi2 (E.stepCore st x w) ≤ E.phi2 st := by
  dsimp [phi2]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i hiL ↦ ?_
  rw [← mul_sum, ← mul_assoc, mul_comm (1 / (#A : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun T hT ↦ ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun S' hS' ↦ E.avg_term2_stepCore_le hxL hAsub hAcard hiL hT hS'

end BlowUpEnv

end SimpleGraph
