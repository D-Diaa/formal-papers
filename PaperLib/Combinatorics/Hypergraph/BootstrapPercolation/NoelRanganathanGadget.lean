module

public import PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.Civilised

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noel–Ranganathan Dimension-Lifting Transition Gadget

This module defines the vertex set, transition gadget windows and faces, and lifted initial
hypergraph `noelRanganathanLift G₀ m` of the Noel–Ranganathan dimension-lifting construction from
uniformity `r` to `r + 1`.

## Main declarations

- `HypergraphBootstrapPercolation.NoelRanganathanLiftVertex`: disjoint union vertex type
  `V ⊔ Fin m ⊔ (Fin (m - 1) × Fin (2 * (r + 1)))` of the lifted hypergraph.
- `HypergraphBootstrapPercolation.noelRanganathanLiftVertexEquivSum` and
  `HypergraphBootstrapPercolation.card_noelRanganathanLiftVertex`: sum equivalence and exact vertex
  count `|V| + m + 2(r + 1)(m - 1)`.
- `HypergraphBootstrapPercolation.noelRanganathanGadgetVertex`,
  `HypergraphBootstrapPercolation.noelRanganathanGadgetFace`,
  `HypergraphBootstrapPercolation.noelRanganathanGadgetWindow`, and
  `HypergraphBootstrapPercolation.noelRanganathanGadgetEdges`: the `4(r + 1)`-vertex transition
  chain `z_{i,1}, ..., z_{i,4(r+1)}`, sliding `(r + 1)`-faces `F_{i,s}`, `(r + 2)`-windows
  `W_{i,s}`, and initial gadget edges `B_{i,s}`.
- `TauCeti.UniformHypergraph.noelRanganathanLiftEdgesOfWitness` and
  `TauCeti.UniformHypergraph.noelRanganathanLift`: the lifted `(r + 1)`-uniform hypergraph `G̃₀`
  on `HypergraphBootstrapPercolation.NoelRanganathanLiftVertex r V m`.
-/

public section

open Finset

namespace HypergraphBootstrapPercolation

section NoelRanganathanGadget

variable {r : ℕ} {V : Type*}

/-- Vertex set of the Noel–Ranganathan dimension-lifting construction from uniformity `r` to
`r + 1` with `m` phases (`V ⊔ Fin m ⊔ (Fin (m - 1) × Fin (2 * (r + 1)))`). -/
inductive NoelRanganathanLiftVertex (r : ℕ) (V : Type*) (m : ℕ) : Type _ where
  | base (v : V)
  | apex (i : Fin m)
  | dummy (i : Fin (m - 1)) (c : Fin (2 * (r + 1)))
  deriving DecidableEq

/-- Canonical equivalence decomposing `NoelRanganathanLiftVertex r V m` into a disjoint sum. -/
def noelRanganathanLiftVertexEquivSum (r : ℕ) (V : Type*) (m : ℕ) :
    NoelRanganathanLiftVertex r V m ≃
      V ⊕ Fin m ⊕ (Fin (m - 1) × Fin (2 * (r + 1))) where
  toFun
    | .base v => .inl v
    | .apex i => .inr (.inl i)
    | .dummy i c => .inr (.inr (i, c))
  invFun
    | .inl v => .base v
    | .inr (.inl i) => .apex i
    | .inr (.inr (i, c)) => .dummy i c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | i | ⟨i, c⟩ <;> rfl

instance instFintypeNoelRanganathanLiftVertex [Fintype V] (r m : ℕ) :
    Fintype (NoelRanganathanLiftVertex r V m) :=
  Fintype.ofEquiv _ (noelRanganathanLiftVertexEquivSum r V m).symm

/-- Exact vertex count `|V| + m + 2(r + 1)(m - 1)` of `NoelRanganathanLiftVertex r V m`. -/
theorem card_noelRanganathanLiftVertex [Fintype V] (r m : ℕ) :
    Fintype.card (NoelRanganathanLiftVertex r V m) =
      Fintype.card V + m + 2 * (r + 1) * (m - 1) := by
  rw [Fintype.card_congr (noelRanganathanLiftVertexEquivSum r V m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Canonical embedding of base vertices `V` into `NoelRanganathanLiftVertex r V m`. -/
def noelRanganathanBaseEmb (r : ℕ) (V : Type*) (m : ℕ) :
    V ↪ NoelRanganathanLiftVertex r V m :=
  ⟨.base, fun _ _ h ↦ NoelRanganathanLiftVertex.base.inj h⟩

/-- Evaluation of `noelRanganathanBaseEmb` on a base vertex `v : V`. -/
@[simp, grind =] theorem noelRanganathanBaseEmb_apply (r : ℕ) (V : Type*) (m : ℕ) (v : V) :
    noelRanganathanBaseEmb r V m v = .base v := by rfl

/-- Cone of a base vertex set `f : Finset V` with phase apex `u_i`. -/
noncomputable def noelRanganathanApexEdge (r : ℕ) (V : Type*) (m : ℕ) (i : Fin m)
    (f : Finset V) : Finset (NoelRanganathanLiftVertex r V m) := by
  classical
  exact insert (.apex i) (f.map (noelRanganathanBaseEmb r V m))

/-- Definitional expansion of `noelRanganathanApexEdge`. -/
theorem noelRanganathanApexEdge_def (r : ℕ) (V : Type*) (m : ℕ) (i : Fin m)
    (f : Finset V) :
    noelRanganathanApexEdge r V m i f = by
      classical
      exact insert (.apex i) (f.map (noelRanganathanBaseEmb r V m)) := by rfl

/-- Membership characterization of `noelRanganathanApexEdge`. -/
@[simp, grind =] theorem mem_noelRanganathanApexEdge_iff {r : ℕ} {V : Type*} {m : ℕ}
    {i : Fin m} {f : Finset V} {x : NoelRanganathanLiftVertex r V m} :
    x ∈ noelRanganathanApexEdge r V m i f ↔ x = .apex i ∨ ∃ v ∈ f, .base v = x := by
  classical
  rw [noelRanganathanApexEdge_def, mem_insert, mem_map]
  simp only [noelRanganathanBaseEmb_apply]

/-- Card of `noelRanganathanApexEdge r V m i f` when `#f = r`. -/
theorem card_noelRanganathanApexEdge {r : ℕ} {V : Type*} {m : ℕ} (i : Fin m) {f : Finset V}
    (hf : #f = r) : #(noelRanganathanApexEdge r V m i f) = r + 1 := by
  classical
  have hnot : (NoelRanganathanLiftVertex.apex i : NoelRanganathanLiftVertex r V m) ∉
      f.map (noelRanganathanBaseEmb r V m) := by
    simp [noelRanganathanBaseEmb]
  rw [noelRanganathanApexEdge, card_insert_of_notMem hnot, card_map, hf]

/-- Injectivity of `noelRanganathanApexEdge r V m` in both the phase index and base set. -/
theorem noelRanganathanApexEdge_inj {r : ℕ} {V : Type*} {m : ℕ} {i₁ i₂ : Fin m}
    {f₁ f₂ : Finset V}
    (hEq : noelRanganathanApexEdge r V m i₁ f₁ = noelRanganathanApexEdge r V m i₂ f₂) :
    i₁ = i₂ ∧ f₁ = f₂ := by
  classical
  have hi₁ : (NoelRanganathanLiftVertex.apex i₁ : NoelRanganathanLiftVertex r V m) ∈
      noelRanganathanApexEdge r V m i₂ f₂ := hEq ▸ mem_insert_self _ _
  rw [noelRanganathanApexEdge, mem_insert, mem_map] at hi₁
  rcases hi₁ with hapex | ⟨_, _, hbase⟩
  · cases hapex
    refine ⟨rfl, ?_⟩
    ext v
    have hv : (NoelRanganathanLiftVertex.base v : NoelRanganathanLiftVertex r V m) ∈
        noelRanganathanApexEdge r V m i₁ f₁ ↔
        (NoelRanganathanLiftVertex.base v : NoelRanganathanLiftVertex r V m) ∈
        noelRanganathanApexEdge r V m i₁ f₂ := by rw [hEq]
    simp only [noelRanganathanApexEdge, noelRanganathanBaseEmb, mem_insert, mem_map,
      reduceCtorEq, false_or] at hv
    rcases hv with ⟨h1, h2⟩
    exact ⟨fun hv₁ ↦ by obtain ⟨a, ha, hEq⟩ := h1 ⟨v, hv₁, rfl⟩; cases hEq; exact ha,
      fun hv₂ ↦ by obtain ⟨a, ha, hEq⟩ := h2 ⟨v, hv₂, rfl⟩; cases hEq; exact ha⟩
  · cases hbase

/-- Terminal hyperedge `e_T` of a sequence `e₀, e₁, ..., e_T`. -/
def noelRanganathanLastEdge {V : Type*} (e₀ : Finset V) {T : ℕ} (e : Fin T → Finset V) :
    Finset V :=
  Fin.cases e₀ e (Fin.last T)

/-- Definitional expansion of `noelRanganathanLastEdge`. -/
theorem noelRanganathanLastEdge_def {V : Type*} (e₀ : Finset V) {T : ℕ} (e : Fin T → Finset V) :
    noelRanganathanLastEdge e₀ e = Fin.cases e₀ e (Fin.last T) := by rfl

/-- Card of `noelRanganathanLastEdge e₀ e`. -/
theorem card_noelRanganathanLastEdge {r : ℕ} {V : Type*} {e₀ : Finset V} (he₀ : #e₀ = r)
    {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r) :
    #(noelRanganathanLastEdge e₀ e) = r := by
  cases T with
  | zero => exact he₀
  | succ k => exact he (Fin.last k)

private noncomputable def liftEnumApex {r : ℕ} {V : Type*} {m : ℕ} (i : Fin m) {f : Finset V}
    (hf : #f = r) : Fin (r + 1) ≃ ↑(noelRanganathanApexEdge r V m i f) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_noelRanganathanApexEdge i hf])).symm

/-- The `4(r + 1)` vertices `z_{i, 1}, ..., z_{i, 4(r + 1)}` of transition gadget `i`:
the first `r + 1` enumerate `e_T ∪ {u_i}`, the middle `2(r + 1)` are `d_{i, 1}, ..., d_{i, 2(r+1)}`,
and the last `r + 1` enumerate `e_0 ∪ {u_{i+1}}`. -/
noncomputable def noelRanganathanGadgetVertex {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (idx : Fin (4 * (r + 1))) : NoelRanganathanLiftVertex r V m :=
  if h1 : idx.1 < r + 1 then
    (liftEnumApex (⟨i.1, by omega⟩ : Fin m) (card_noelRanganathanLastEdge he₀ he) ⟨idx.1, h1⟩).1
  else if h2 : idx.1 < 3 * (r + 1) then
    .dummy i ⟨idx.1 - (r + 1), by omega⟩
  else
    (liftEnumApex (⟨i.1 + 1, by omega⟩ : Fin m) he₀ ⟨idx.1 - 3 * (r + 1), by omega⟩).1

/-- On the middle index range `r + 1 ≤ idx.1 < 3 * (r + 1)`, `noelRanganathanGadgetVertex`
is the dummy vertex `.dummy i ⟨idx.1 - (r + 1), _⟩`. -/
theorem noelRanganathanGadgetVertex_of_dummy {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (idx : Fin (4 * (r + 1)))
    (hlo : r + 1 ≤ idx.1) (hhi : idx.1 < 3 * (r + 1)) :
    noelRanganathanGadgetVertex he₀ he i idx = .dummy i ⟨idx.1 - (r + 1), by omega⟩ := by
  have h1 : ¬ idx.1 < r + 1 := by omega
  simp [noelRanganathanGadgetVertex, h1, hhi]

/-- Injectivity of `noelRanganathanGadgetVertex` on the initial prefix `{0, ..., 3(r + 1) - 1}`. -/
theorem noelRanganathanGadgetVertex_inj_left {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) {a b : Fin (4 * (r + 1))} (ha : a.1 < 3 * (r + 1)) (hb : b.1 < 3 * (r + 1))
    (hEq : noelRanganathanGadgetVertex he₀ he i a = noelRanganathanGadgetVertex he₀ he i b) :
    a = b := by
  classical
  by_cases ha1 : a.1 < r + 1 <;> by_cases hb1 : b.1 < r + 1
  · simp only [noelRanganathanGadgetVertex, ha1, hb1, ↓reduceDIte] at hEq
    have hfin := (liftEnumApex (⟨i.1, by omega⟩ : Fin m)
      (card_noelRanganathanLastEdge he₀ he)).injective (Subtype.ext hEq)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · simp only [noelRanganathanGadgetVertex, ha1, hb1, hb, ↓reduceDIte] at hEq
    have hmem := (liftEnumApex (⟨i.1, by omega⟩ : Fin m)
      (card_noelRanganathanLastEdge he₀ he) ⟨a.1, ha1⟩).2
    rw [hEq, noelRanganathanApexEdge, mem_insert, mem_map] at hmem
    rcases hmem with h1 | ⟨_, _, h2⟩
    · cases h1
    · cases h2
  · simp only [noelRanganathanGadgetVertex, ha1, hb1, ha, ↓reduceDIte] at hEq
    have hmem := (liftEnumApex (⟨i.1, by omega⟩ : Fin m)
      (card_noelRanganathanLastEdge he₀ he) ⟨b.1, hb1⟩).2
    rw [← hEq, noelRanganathanApexEdge, mem_insert, mem_map] at hmem
    rcases hmem with h1 | ⟨_, _, h2⟩
    · cases h1
    · cases h2
  · simp only [noelRanganathanGadgetVertex, ha1, hb1, ha, hb, ↓reduceDIte] at hEq
    have hval := congrArg Fin.val (NoelRanganathanLiftVertex.dummy.inj hEq).2
    exact Fin.ext (by dsimp at hval; omega)

/-- Injectivity of `noelRanganathanGadgetVertex` on the suffix `{r + 1, ..., 4(r + 1) - 1}`. -/
theorem noelRanganathanGadgetVertex_inj_right {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) {a b : Fin (4 * (r + 1))} (ha : r + 1 ≤ a.1) (hb : r + 1 ≤ b.1)
    (hEq : noelRanganathanGadgetVertex he₀ he i a = noelRanganathanGadgetVertex he₀ he i b) :
    a = b := by
  classical
  have ha1 : ¬ a.1 < r + 1 := by omega
  have hb1 : ¬ b.1 < r + 1 := by omega
  by_cases ha2 : a.1 < 3 * (r + 1) <;> by_cases hb2 : b.1 < 3 * (r + 1)
  · simp only [noelRanganathanGadgetVertex, ha1, hb1, ha2, hb2, ↓reduceDIte] at hEq
    have hval := congrArg Fin.val (NoelRanganathanLiftVertex.dummy.inj hEq).2
    exact Fin.ext (by dsimp at hval; omega)
  · simp only [noelRanganathanGadgetVertex, ha1, hb1, ha2, hb2, ↓reduceDIte] at hEq
    have hmem := (liftEnumApex (⟨i.1 + 1, by omega⟩ : Fin m) he₀
      ⟨b.1 - 3 * (r + 1), by omega⟩).2
    rw [← hEq, noelRanganathanApexEdge, mem_insert, mem_map] at hmem
    rcases hmem with h1 | ⟨_, _, h2⟩
    · cases h1
    · cases h2
  · simp only [noelRanganathanGadgetVertex, ha1, hb1, ha2, hb2, ↓reduceDIte] at hEq
    have hmem := (liftEnumApex (⟨i.1 + 1, by omega⟩ : Fin m) he₀
      ⟨a.1 - 3 * (r + 1), by omega⟩).2
    rw [hEq, noelRanganathanApexEdge, mem_insert, mem_map] at hmem
    rcases hmem with h1 | ⟨_, _, h2⟩
    · cases h1
    · cases h2
  · simp only [noelRanganathanGadgetVertex, ha1, hb1, ha2, hb2, ↓reduceDIte] at hEq
    have hfin := (liftEnumApex (⟨i.1 + 1, by omega⟩ : Fin m) he₀).injective (Subtype.ext hEq)
    have hval := congrArg Fin.val hfin
    exact Fin.ext (by dsimp at hval; omega)

/-- Characterization of when `noelRanganathanGadgetVertex` equals a dummy vertex. -/
theorem noelRanganathanGadgetVertex_eq_dummy_iff {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (idx : Fin (4 * (r + 1))) (i' : Fin (m - 1)) (c : Fin (2 * (r + 1))) :
    noelRanganathanGadgetVertex he₀ he i idx = .dummy i' c ↔
      i' = i ∧ idx.1 = r + 1 + c.1 := by
  classical
  by_cases h1 : idx.1 < r + 1
  · simp only [noelRanganathanGadgetVertex, h1, ↓reduceDIte]
    have hmem := (liftEnumApex (⟨i.1, by omega⟩ : Fin m)
      (card_noelRanganathanLastEdge he₀ he) ⟨idx.1, h1⟩).2
    refine ⟨fun hEq ↦ ?_, fun ⟨_, hidx⟩ ↦ by omega⟩
    rw [hEq, noelRanganathanApexEdge, mem_insert, mem_map] at hmem
    rcases hmem with h | ⟨_, _, h⟩
    · cases h
    · cases h
  · by_cases h2 : idx.1 < 3 * (r + 1)
    · simp only [noelRanganathanGadgetVertex, h1, h2, ↓reduceDIte,
        NoelRanganathanLiftVertex.dummy.injEq, Fin.ext_iff]
      omega
    · simp only [noelRanganathanGadgetVertex, h1, h2, ↓reduceDIte]
      have hmem := (liftEnumApex (⟨i.1 + 1, by omega⟩ : Fin m) he₀
        ⟨idx.1 - 3 * (r + 1), by omega⟩).2
      refine ⟨fun hEq ↦ ?_, fun ⟨_, hidx⟩ ↦ by omega⟩
      rw [hEq, noelRanganathanApexEdge, mem_insert, mem_map] at hmem
      rcases hmem with h | ⟨_, _, h⟩
      · cases h
      · cases h

/-- Sliding `(r + 1)`-element transition face `F_{i, s} = {z_{i, s}, ..., z_{i, s + r}}`. -/
noncomputable def noelRanganathanGadgetFace {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (s : Fin (3 * (r + 1) + 1)) :
    Finset (NoelRanganathanLiftVertex r V m) := by
  classical
  exact (univ.filter fun idx : Fin (4 * (r + 1)) ↦ s.1 ≤ idx.1 ∧ idx.1 < s.1 + (r + 1)).image
    (noelRanganathanGadgetVertex he₀ he i)

/-- Definitional expansion of `noelRanganathanGadgetFace`. -/
theorem noelRanganathanGadgetFace_def {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (s : Fin (3 * (r + 1) + 1)) :
    noelRanganathanGadgetFace he₀ he i s = by
      classical
      exact (univ.filter fun idx : Fin (4 * (r + 1)) ↦
        s.1 ≤ idx.1 ∧ idx.1 < s.1 + (r + 1)).image
          (noelRanganathanGadgetVertex he₀ he i) := by rfl

/-- Sliding `(r + 2)`-element transition window `W_{i, s} = {z_{i, s}, ..., z_{i, s + r + 1}}`. -/
noncomputable def noelRanganathanGadgetWindow {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (s : Fin (3 * (r + 1))) :
    Finset (NoelRanganathanLiftVertex r V m) := by
  classical
  exact (univ.filter fun idx : Fin (4 * (r + 1)) ↦ s.1 ≤ idx.1 ∧ idx.1 < s.1 + (r + 2)).image
    (noelRanganathanGadgetVertex he₀ he i)

/-- Definitional expansion of `noelRanganathanGadgetWindow`. -/
theorem noelRanganathanGadgetWindow_def {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (s : Fin (3 * (r + 1))) :
    noelRanganathanGadgetWindow he₀ he i s = by
      classical
      exact (univ.filter fun idx : Fin (4 * (r + 1)) ↦ s.1 ≤ idx.1 ∧ idx.1 < s.1 + (r + 2)).image
        (noelRanganathanGadgetVertex he₀ he i) := by rfl

/-- Initial `(r + 1)`-hyperedges
`B_{i, s} = \binom{W_{i, s}}{r + 1} \setminus \{F_{i, s}, F_{i, s+1}\}`
installed in transition window `(i, s)`. -/
noncomputable def noelRanganathanGadgetEdges {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (s : Fin (3 * (r + 1))) :
    Finset (Finset (NoelRanganathanLiftVertex r V m)) := by
  classical
  exact (((noelRanganathanGadgetWindow he₀ he i s).powersetCard (r + 1)).erase
    (noelRanganathanGadgetFace he₀ he i s.castSucc)).erase
    (noelRanganathanGadgetFace he₀ he i s.succ)

/-- Definitional expansion of `noelRanganathanGadgetEdges`. -/
theorem noelRanganathanGadgetEdges_def {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (s : Fin (3 * (r + 1))) :
    noelRanganathanGadgetEdges he₀ he i s = by
      classical
      exact (((noelRanganathanGadgetWindow he₀ he i s).powersetCard (r + 1)).erase
        (noelRanganathanGadgetFace he₀ he i s.castSucc)).erase
        (noelRanganathanGadgetFace he₀ he i s.succ) := by rfl

/-- Every transition face `F_{i, s}` has cardinality `r + 1`. -/
theorem card_noelRanganathanGadgetFace {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (s : Fin (3 * (r + 1) + 1)) :
    #(noelRanganathanGadgetFace he₀ he i s) = r + 1 := by
  classical
  rw [noelRanganathanGadgetFace, card_image_of_injOn]
  · have hbij : #(univ.filter fun idx : Fin (4 * (r + 1)) ↦
        s.1 ≤ idx.1 ∧ idx.1 < s.1 + (r + 1)) = #(Finset.Ico s.1 (s.1 + (r + 1))) := by
      refine card_bij (fun idx _ ↦ idx.1) ?_ ?_ ?_
      · intro idx hidx; exact Finset.mem_Ico.mpr (mem_filter.mp hidx).2
      · intro a _ b _ hEq; exact Fin.ext hEq
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hlo, hhi⟩
        exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hlo, hhi⟩, rfl⟩
    rw [hbij, Nat.card_Ico, Nat.add_sub_cancel_left]
  · intro a ha b hb hEq
    rcases (mem_filter.mp ha).2 with ⟨ha1, ha2⟩
    rcases (mem_filter.mp hb).2 with ⟨hb1, hb2⟩
    by_cases hs : s.1 ≤ 2 * (r + 1)
    · exact noelRanganathanGadgetVertex_inj_left he₀ he i (by omega) (by omega) hEq
    · exact noelRanganathanGadgetVertex_inj_right he₀ he i (by omega) (by omega) hEq

/-- Every transition window `W_{i, s}` has cardinality `r + 2`. -/
theorem card_noelRanganathanGadgetWindow {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) (s : Fin (3 * (r + 1))) :
    #(noelRanganathanGadgetWindow he₀ he i s) = r + 2 := by
  classical
  rw [noelRanganathanGadgetWindow, card_image_of_injOn]
  · have hbij : #(univ.filter fun idx : Fin (4 * (r + 1)) ↦
        s.1 ≤ idx.1 ∧ idx.1 < s.1 + (r + 2)) = #(Finset.Ico s.1 (s.1 + (r + 2))) := by
      refine card_bij (fun idx _ ↦ idx.1) ?_ ?_ ?_
      · intro idx hidx; exact Finset.mem_Ico.mpr (mem_filter.mp hidx).2
      · intro a _ b _ hEq; exact Fin.ext hEq
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hlo, hhi⟩
        exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hlo, hhi⟩, rfl⟩
    rw [hbij, Nat.card_Ico, Nat.add_sub_cancel_left]
  · intro a ha b hb hEq
    rcases (mem_filter.mp ha).2 with ⟨ha1, ha2⟩
    rcases (mem_filter.mp hb).2 with ⟨hb1, hb2⟩
    by_cases hs : s.1 < 2 * (r + 1)
    · exact noelRanganathanGadgetVertex_inj_left he₀ he i (by omega) (by omega) hEq
    · exact noelRanganathanGadgetVertex_inj_right he₀ he i (by omega) (by omega) hEq

/-- Initial face `F_{i, 1}` equals `e_T ∪ {u_i}`. -/
theorem noelRanganathanGadgetFace_zero {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) :
    noelRanganathanGadgetFace he₀ he i 0 =
      noelRanganathanApexEdge r V m ⟨i.1, by omega⟩ (noelRanganathanLastEdge e₀ e) := by
  classical
  ext x
  rw [noelRanganathanGadgetFace, mem_image]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    have hlt : idx.1 < r + 1 := by simpa using (mem_filter.mp hidx).2
    simp only [noelRanganathanGadgetVertex, hlt, ↓reduceDIte]
    exact (liftEnumApex (⟨i.1, by omega⟩ : Fin m)
      (card_noelRanganathanLastEdge he₀ he) ⟨idx.1, hlt⟩).2
  · intro hx
    let α := liftEnumApex (⟨i.1, by omega⟩ : Fin m) (card_noelRanganathanLastEdge he₀ he)
    let k := α.symm ⟨x, hx⟩
    refine ⟨⟨k.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, by dsimp; omega⟩, ?_⟩
    simp only [noelRanganathanGadgetVertex, k.2, ↓reduceDIte]
    exact congrArg Subtype.val (α.apply_symm_apply ⟨x, hx⟩)

/-- Terminal face `F_{i, 3(r + 1) + 1}` equals `e_0 ∪ {u_{i+1}}`. -/
theorem noelRanganathanGadgetFace_last {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) :
    noelRanganathanGadgetFace he₀ he i (Fin.last (3 * (r + 1))) =
      noelRanganathanApexEdge r V m ⟨i.1 + 1, by omega⟩ e₀ := by
  classical
  ext x
  rw [noelRanganathanGadgetFace, mem_image]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    rcases (mem_filter.mp hidx).2 with ⟨hlo, _⟩
    dsimp [Fin.last] at hlo
    have h1 : ¬ idx.1 < r + 1 := by omega
    have h2 : ¬ idx.1 < 3 * (r + 1) := by omega
    simp only [noelRanganathanGadgetVertex, h1, h2, ↓reduceDIte]
    exact (liftEnumApex (⟨i.1 + 1, by omega⟩ : Fin m) he₀ ⟨idx.1 - 3 * (r + 1), by omega⟩).2
  · intro hx
    let α := liftEnumApex (⟨i.1 + 1, by omega⟩ : Fin m) he₀
    let k := α.symm ⟨x, hx⟩
    refine ⟨⟨3 * (r + 1) + k.1, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp [Fin.last]; omega, by dsimp [Fin.last]; omega⟩, ?_⟩
    have h1 : ¬ (3 * (r + 1) + k.1 < r + 1) := by omega
    have h2 : ¬ (3 * (r + 1) + k.1 < 3 * (r + 1)) := by omega
    simp only [noelRanganathanGadgetVertex, h1, h2, ↓reduceDIte]
    have hsub : 3 * (r + 1) + k.1 - 3 * (r + 1) = k.1 := by omega
    have hfin : (⟨3 * (r + 1) + k.1 - 3 * (r + 1), by omega⟩ : Fin (r + 1)) = k := Fin.ext hsub
    rw [hfin]
    exact congrArg Subtype.val (α.apply_symm_apply ⟨x, hx⟩)

/-- `F_{i, s}` is an `(r + 1)`-face of `W_{i, s}`. -/
theorem noelRanganathanGadgetFace_castSucc_mem_window_powersetCard {r : ℕ} {V : Type*} {m : ℕ}
    {e₀ : Finset V} (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V}
    (he : ∀ t : Fin T, #(e t) = r) (i : Fin (m - 1)) (s : Fin (3 * (r + 1))) :
    noelRanganathanGadgetFace he₀ he i s.castSucc ∈
      (noelRanganathanGadgetWindow he₀ he i s).powersetCard (r + 1) := by
  classical
  refine mem_powersetCard.mpr ⟨?_, card_noelRanganathanGadgetFace he₀ he i s.castSucc⟩
  intro x hx
  rcases mem_image.mp hx with ⟨idx, hidx, rfl⟩
  rcases (mem_filter.mp hidx).2 with ⟨hlo, hhi⟩
  exact mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, hlo, by dsimp at hhi; omega⟩, rfl⟩

/-- `F_{i, s + 1}` is an `(r + 1)`-face of `W_{i, s}`. -/
theorem noelRanganathanGadgetFace_succ_mem_window_powersetCard {r : ℕ} {V : Type*} {m : ℕ}
    {e₀ : Finset V} (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V}
    (he : ∀ t : Fin T, #(e t) = r) (i : Fin (m - 1)) (s : Fin (3 * (r + 1))) :
    noelRanganathanGadgetFace he₀ he i s.succ ∈
      (noelRanganathanGadgetWindow he₀ he i s).powersetCard (r + 1) := by
  classical
  refine mem_powersetCard.mpr ⟨?_, card_noelRanganathanGadgetFace he₀ he i s.succ⟩
  intro x hx
  rcases mem_image.mp hx with ⟨idx, hidx, rfl⟩
  rcases (mem_filter.mp hidx).2 with ⟨hlo, hhi⟩
  exact mem_image.mpr
    ⟨idx, mem_filter.mpr ⟨mem_univ _, by dsimp at hlo; omega, by dsimp at hhi; omega⟩, rfl⟩

/-- Every initial gadget hyperedge `B ∈ B_{i, s}` contains at least one dummy vertex of
gadget `i`. -/
theorem mem_noelRanganathanGadgetEdges_has_dummy {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    {i : Fin (m - 1)} {s : Fin (3 * (r + 1))} {B : Finset (NoelRanganathanLiftVertex r V m)}
    (hB : B ∈ noelRanganathanGadgetEdges he₀ he i s) :
    ∃ c : Fin (2 * (r + 1)), .dummy i c ∈ B := by
  classical
  have h1 := mem_erase.mp hB
  have h2 := mem_erase.mp h1.2
  have h3 := mem_powersetCard.mp h2.2
  have hne_succ := h1.1
  have hne_cast := h2.1
  have hsub := h3.1
  have hcard := h3.2
  have hdiff : #((noelRanganathanGadgetWindow he₀ he i s) \ B) = 1 := by
    rw [card_sdiff_of_subset hsub, card_noelRanganathanGadgetWindow he₀ he i s, hcard]; omega
  obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
  have hz_mem : ∀ x ∈ noelRanganathanGadgetWindow he₀ he i s, x ≠ z → x ∈ B := by
    intro x hx hxz
    by_contra hxB
    have hx_sdiff : x ∈ (noelRanganathanGadgetWindow he₀ he i s) \ B := mem_sdiff.mpr ⟨hx, hxB⟩
    rw [hz, mem_singleton] at hx_sdiff
    exact hxz hx_sdiff
  let z₀ := noelRanganathanGadgetVertex he₀ he i ⟨s.1, by omega⟩
  let z₁ := noelRanganathanGadgetVertex he₀ he i ⟨s.1 + (r + 1), by omega⟩
  have hz₀W : z₀ ∈ noelRanganathanGadgetWindow he₀ he i s :=
    mem_image.mpr ⟨⟨s.1, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩
  have hz₁W : z₁ ∈ noelRanganathanGadgetWindow he₀ he i s :=
    mem_image.mpr ⟨⟨s.1 + (r + 1), by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩
  have hboth : z₀ ∈ B ∧ z₁ ∈ B := by
    refine ⟨?_, ?_⟩
    · by_contra hz₀B
      apply hne_succ.symm
      refine eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [card_noelRanganathanGadgetFace he₀ he i s.succ, hcard])
      rcases mem_image.mp hx with ⟨idx, hidx, rfl⟩
      rcases (mem_filter.mp hidx).2 with ⟨hlo, hhi⟩
      dsimp at hlo hhi
      refine hz_mem _ (mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩, rfl⟩)
        fun hEq ↦ hz₀B ?_
      have hz₀_eq : z₀ = z := mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hz₀W, hz₀B⟩)
      have hidx_eq : idx = ⟨s.1, by omega⟩ := by
        by_cases hs : s.1 < 2 * (r + 1)
        · exact noelRanganathanGadgetVertex_inj_left he₀ he i
            (a := idx) (b := ⟨s.1, by omega⟩) (by omega) (by simp)
            (hEq.trans hz₀_eq.symm)
        · exact noelRanganathanGadgetVertex_inj_right he₀ he i
            (a := idx) (b := ⟨s.1, by omega⟩) (by omega) (by simp; omega)
            (hEq.trans hz₀_eq.symm)
      have := congrArg Fin.val hidx_eq
      dsimp at this; omega
    · by_contra hz₁B
      apply hne_cast.symm
      refine eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [card_noelRanganathanGadgetFace he₀ he i s.castSucc, hcard])
      rcases mem_image.mp hx with ⟨idx, hidx, rfl⟩
      rcases (mem_filter.mp hidx).2 with ⟨hlo, hhi⟩
      dsimp at hlo hhi
      refine hz_mem _ (mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩, rfl⟩)
        fun hEq ↦ hz₁B ?_
      have hz₁_eq : z₁ = z := mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hz₁W, hz₁B⟩)
      have hidx_eq : idx = ⟨s.1 + (r + 1), by omega⟩ := by
        by_cases hs : s.1 < 2 * (r + 1)
        · exact noelRanganathanGadgetVertex_inj_left he₀ he i
            (a := idx) (b := ⟨s.1 + (r + 1), by omega⟩) (by omega) (by simp; omega)
            (hEq.trans hz₁_eq.symm)
        · exact noelRanganathanGadgetVertex_inj_right he₀ he i
            (a := idx) (b := ⟨s.1 + (r + 1), by omega⟩) (by omega) (by simp)
            (hEq.trans hz₁_eq.symm)
      have := congrArg Fin.val hidx_eq
      dsimp at this; omega
  by_cases hs : s.1 < 2 * (r + 1)
  · refine ⟨⟨s.1, hs⟩, ?_⟩
    have hzd : z₁ = .dummy i ⟨s.1, hs⟩ := by
      have h1 : ¬ (s.1 + (r + 1) < r + 1) := by omega
      have h2 : s.1 + (r + 1) < 3 * (r + 1) := by omega
      simp only [z₁, noelRanganathanGadgetVertex, h1, h2, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    exact hzd ▸ hboth.2
  · refine ⟨⟨s.1 - (r + 1), by omega⟩, ?_⟩
    have hzd : z₀ = .dummy i ⟨s.1 - (r + 1), by omega⟩ := by
      have h1 : ¬ (s.1 < r + 1) := by omega
      have h2 : s.1 < 3 * (r + 1) := by omega
      simp only [z₀, noelRanganathanGadgetVertex, h1, h2, ↓reduceDIte]
    exact hzd ▸ hboth.1

/-- Every interior transition face `F_{i, s}` (`1 ≤ s ≤ 3(r + 1) - 1`) contains a dummy vertex. -/
theorem noelRanganathanGadgetFace_inner_has_dummy {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (i : Fin (m - 1)) {s : Fin (3 * (r + 1) + 1)} (hs0 : 0 < s.1) (hs1 : s.1 < 3 * (r + 1)) :
    ∃ c : Fin (2 * (r + 1)), .dummy i c ∈ noelRanganathanGadgetFace he₀ he i s := by
  classical
  by_cases hsr : s.1 ≤ r + 1
  · refine ⟨⟨0, by omega⟩, mem_image.mpr ⟨⟨r + 1, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩⟩
    have h1 : ¬ (r + 1 < r + 1) := by omega
    have h2 : r + 1 < 3 * (r + 1) := by omega
    simp only [noelRanganathanGadgetVertex, h1, h2, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  · refine ⟨⟨s.1 - (r + 1), by omega⟩, mem_image.mpr ⟨⟨s.1, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩⟩
    have h1 : ¬ (s.1 < r + 1) := by omega
    have h2 : s.1 < 3 * (r + 1) := hs1
    simp only [noelRanganathanGadgetVertex, h1, h2, ↓reduceDIte]

/-- No interior transition face `F_{i, s}` lies in any initial gadget edge family `B_{i', s'}`. -/
theorem noelRanganathanGadgetFace_inner_notMem_gadgetEdges {r : ℕ} {V : Type*} {m : ℕ}
    {e₀ : Finset V} (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V}
    (he : ∀ t : Fin T, #(e t) = r) (i : Fin (m - 1)) {s : Fin (3 * (r + 1) + 1)}
    (hs0 : 0 < s.1) (hs1 : s.1 < 3 * (r + 1))
    (i' : Fin (m - 1)) (s' : Fin (3 * (r + 1))) :
    noelRanganathanGadgetFace he₀ he i s ∉ noelRanganathanGadgetEdges he₀ he i' s' := by
  classical
  intro hmem
  have h1 := mem_erase.mp hmem
  have h2 := mem_erase.mp h1.2
  have hsub := (mem_powersetCard.mp h2.2).1
  obtain ⟨c, hc⟩ := noelRanganathanGadgetFace_inner_has_dummy he₀ he i hs0 hs1
  rcases mem_image.mp (hsub hc) with ⟨idx, hidx_mem, hidxEq⟩
  rcases (mem_filter.mp hidx_mem).2 with ⟨hidx_lo, _⟩
  rcases (noelRanganathanGadgetVertex_eq_dummy_iff he₀ he i' idx i c).mp hidxEq with ⟨rfl, hidx_val⟩
  have hzlo : noelRanganathanGadgetVertex he₀ he i ⟨s.1, by omega⟩ ∈
      noelRanganathanGadgetWindow he₀ he i s' :=
    hsub (mem_image.mpr ⟨⟨s.1, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩)
  have hzhi : noelRanganathanGadgetVertex he₀ he i ⟨s.1 + r, by omega⟩ ∈
      noelRanganathanGadgetWindow he₀ he i s' :=
    hsub (mem_image.mpr ⟨⟨s.1 + r, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩)
  rcases mem_image.mp hzlo with ⟨a, ha, haEq⟩
  rcases mem_image.mp hzhi with ⟨b, hb, hbEq⟩
  rcases (mem_filter.mp ha).2 with ⟨ha1, ha2⟩
  rcases (mem_filter.mp hb).2 with ⟨hb1, hb2⟩
  have hidx_bounds : s'.1 ≤ s.1 ∧ s.1 + r < s'.1 + (r + 2) := by
    by_cases hsr : s.1 ≤ r + 1
    · rcases mem_image.mp hc with ⟨idxF, hidxF, hidxFEq⟩
      rcases (mem_filter.mp hidxF).2 with ⟨_, hidxF_hi⟩
      rcases (noelRanganathanGadgetVertex_eq_dummy_iff he₀ he i idxF i c).mp hidxFEq with
        ⟨_, hidxF_val⟩
      have hs'_lt : s'.1 < 2 * (r + 1) := by omega
      have ha' := congrArg Fin.val
        (noelRanganathanGadgetVertex_inj_left he₀ he i
          (a := a) (b := ⟨s.1, by omega⟩) (by omega) (by dsimp; omega) haEq)
      have hb' := congrArg Fin.val
        (noelRanganathanGadgetVertex_inj_left he₀ he i
          (a := b) (b := ⟨s.1 + r, by omega⟩) (by omega) (by dsimp; omega) hbEq)
      simp at ha' hb'; omega
    · have ha_dummy : noelRanganathanGadgetVertex he₀ he i a =
          .dummy i ⟨s.1 - (r + 1), by omega⟩ := by
        rw [haEq]
        have h1' : ¬ (s.1 < r + 1) := by omega
        simp only [noelRanganathanGadgetVertex, h1', hs1, ↓reduceDIte]
      rcases (noelRanganathanGadgetVertex_eq_dummy_iff he₀ he i a i
        ⟨s.1 - (r + 1), by omega⟩).mp ha_dummy with ⟨_, ha_val⟩
      dsimp at ha_val
      have hsr_lt : r + 1 < s.1 := Nat.lt_of_not_le hsr
      have hb_ge : r + 1 ≤ b.1 := by
        by_cases hsr2 : s.1 + r < 3 * (r + 1)
        · by_contra hlt
          have hb_dum : noelRanganathanGadgetVertex he₀ he i b =
              .dummy i ⟨s.1 + r - (r + 1), by omega⟩ := by
            rw [hbEq]
            have h1' : ¬ (s.1 + r < r + 1) := by omega
            simp only [noelRanganathanGadgetVertex, h1', hsr2, ↓reduceDIte]
          rcases (noelRanganathanGadgetVertex_eq_dummy_iff he₀ he i b i
            ⟨s.1 + r - (r + 1), by omega⟩).mp hb_dum with ⟨_, hb_val⟩
          omega
        · have hsr2' : 3 * (r + 1) ≤ s.1 + r := Nat.not_lt.mp hsr2
          omega
      have hb' := congrArg Fin.val
        (noelRanganathanGadgetVertex_inj_right he₀ he i
          (a := b) (b := ⟨s.1 + r, by omega⟩) hb_ge (by dsimp; omega) hbEq)
      simp at hb'; omega
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : s.1 < s'.1 + 2) with hlt | hEqS
  · exact h2.1 (congrArg (noelRanganathanGadgetFace he₀ he i) (Fin.ext (by dsimp; omega)))
  · exact h1.1 (congrArg (noelRanganathanGadgetFace he₀ he i) (Fin.ext (by dsimp; omega)))

/-- No apex-cone edge `f ∪ {u_j}` lies in `noelRanganathanGadgetEdges`. -/
theorem noelRanganathanApexEdge_notMem_gadgetEdges {r : ℕ} {V : Type*} {m : ℕ} {e₀ : Finset V}
    (he₀ : #e₀ = r) {T : ℕ} {e : Fin T → Finset V} (he : ∀ t : Fin T, #(e t) = r)
    (j : Fin m) (f : Finset V) (i : Fin (m - 1)) (s : Fin (3 * (r + 1))) :
    noelRanganathanApexEdge r V m j f ∉ noelRanganathanGadgetEdges he₀ he i s := by
  classical
  intro hmem
  obtain ⟨c, hc⟩ := mem_noelRanganathanGadgetEdges_has_dummy he₀ he hmem
  rw [noelRanganathanApexEdge, mem_insert, mem_map] at hc
  rcases hc with h1 | ⟨_, _, h2⟩
  · cases h1
  · cases h2

end NoelRanganathanGadget

end HypergraphBootstrapPercolation

namespace TauCeti.UniformHypergraph

open HypergraphBootstrapPercolation

section NoelRanganathanLift

variable {r : ℕ} {V : Type*}

/-- Initial hyperedge set `E(G̃₀)` built from a base hypergraph `G₀` and witness `(e₀, e)`. -/
noncomputable def noelRanganathanLiftEdgesOfWitness [Fintype V] (G₀ : UniformHypergraph r V)
    (e₀ : Finset V) {T : ℕ} (e : Fin T → Finset V) (m : ℕ) (hm : 1 ≤ m) :
    Finset (Finset (NoelRanganathanLiftVertex r V m)) := by
  classical
  exact if h : e₀ ∈ G₀.edges ∧ ∀ t : Fin T, #(e t) = r then
    insert (noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀)
      (((univ.image (noelRanganathanBaseEmb r V m)).powersetCard (r + 1)) ∪
        ((univ.biUnion fun i : Fin m ↦
            (G₀.eraseEdge e₀).edges.image (noelRanganathanApexEdge r V m i)) ∪
          (univ.biUnion fun i : Fin (m - 1) ↦ univ.biUnion fun s : Fin (3 * (r + 1)) ↦
            noelRanganathanGadgetEdges (G₀.edge_card e₀ h.1) h.2 i s)))
  else ∅

/-- Definitional expansion of `noelRanganathanLiftEdgesOfWitness`. -/
theorem noelRanganathanLiftEdgesOfWitness_def [Fintype V] (G₀ : UniformHypergraph r V)
    (e₀ : Finset V) {T : ℕ} (e : Fin T → Finset V) (m : ℕ) (hm : 1 ≤ m) :
    noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm = by
      classical
      exact if h : e₀ ∈ G₀.edges ∧ ∀ t : Fin T, #(e t) = r then
        insert (noelRanganathanApexEdge r V m ⟨0, hm⟩ e₀)
          (((univ.image (noelRanganathanBaseEmb r V m)).powersetCard (r + 1)) ∪
            ((univ.biUnion fun i : Fin m ↦
                (G₀.eraseEdge e₀).edges.image (noelRanganathanApexEdge r V m i)) ∪
              (univ.biUnion fun i : Fin (m - 1) ↦ univ.biUnion fun s : Fin (3 * (r + 1)) ↦
                noelRanganathanGadgetEdges (G₀.edge_card e₀ h.1) h.2 i s)))
      else ∅ := by rfl

/-- Every hyperedge in `noelRanganathanLiftEdgesOfWitness` has cardinality `r + 1`. -/
theorem card_noelRanganathanLiftEdgesOfWitness [Fintype V] (G₀ : UniformHypergraph r V)
    (e₀ : Finset V) {T : ℕ} (e : Fin T → Finset V) (m : ℕ) (hm : 1 ≤ m)
    {f : Finset (NoelRanganathanLiftVertex r V m)}
    (hf : f ∈ noelRanganathanLiftEdgesOfWitness G₀ e₀ e m hm) : #f = r + 1 := by
  classical
  simp only [noelRanganathanLiftEdgesOfWitness] at hf
  split_ifs at hf with h
  · rcases mem_insert.mp hf with rfl | hf1
    · exact card_noelRanganathanApexEdge ⟨0, hm⟩ (G₀.edge_card e₀ h.1)
    · rcases mem_union.mp hf1 with hfbase | hf2
      · exact (mem_powersetCard.mp hfbase).2
      · rcases mem_union.mp hf2 with hfapex | hfgad
        · rcases mem_biUnion.mp hfapex with ⟨i, _, hfi⟩
          rcases mem_image.mp hfi with ⟨g, hg, rfl⟩
          exact card_noelRanganathanApexEdge i (G₀.edge_card g (mem_eraseEdge_edges_iff.mp hg).2)
        · rcases mem_biUnion.mp hfgad with ⟨i, _, hfi⟩
          rcases mem_biUnion.mp hfi with ⟨s, _, hfs⟩
          have h1 := mem_erase.mp hfs
          have h2 := mem_erase.mp h1.2
          exact (mem_powersetCard.mp h2.2).2
  · simp at hf

/-- The Noel–Ranganathan dimension-lifting `(r + 1)`-uniform hypergraph `G̃₀` on
`NoelRanganathanLiftVertex r V m` constructed from a forward `K_{r+1}^{(r)}`-civilised
`r`-uniform hypergraph `G₀` (`m ≥ 1`). -/
noncomputable def noelRanganathanLift [Fintype V] (G₀ : UniformHypergraph r V) (m : ℕ) :
    UniformHypergraph (r + 1) (NoelRanganathanLiftVertex r V m) := by
  classical
  exact if hc : G₀.IsCivilised ∧ 1 ≤ m then
    let w := hc.1.exists_chain_witness
    ⟨noelRanganathanLiftEdgesOfWitness G₀ (Classical.choose w)
      (Classical.choose (Classical.choose_spec w)) m hc.2,
      fun _ hf ↦ card_noelRanganathanLiftEdgesOfWitness G₀ _ _ m hc.2 hf⟩
  else if hf : G₀.IsForwardCivilised ∧ 1 ≤ m then
    let w := hf.1.exists_chain_witness
    ⟨noelRanganathanLiftEdgesOfWitness G₀ (Classical.choose w)
      (Classical.choose (Classical.choose_spec w)) m hf.2,
      fun _ hmem ↦ card_noelRanganathanLiftEdgesOfWitness G₀ _ _ m hf.2 hmem⟩
  else empty (r + 1) (NoelRanganathanLiftVertex r V m)

/-- Definitional expansion of `noelRanganathanLift`. -/
theorem noelRanganathanLift_def [Fintype V] (G₀ : UniformHypergraph r V) (m : ℕ) :
    noelRanganathanLift G₀ m = by
      classical
      exact if hc : G₀.IsCivilised ∧ 1 ≤ m then
        let w := hc.1.exists_chain_witness
        ⟨noelRanganathanLiftEdgesOfWitness G₀ (Classical.choose w)
          (Classical.choose (Classical.choose_spec w)) m hc.2,
          fun _ hf ↦ card_noelRanganathanLiftEdgesOfWitness G₀ _ _ m hc.2 hf⟩
      else if hf : G₀.IsForwardCivilised ∧ 1 ≤ m then
        let w := hf.1.exists_chain_witness
        ⟨noelRanganathanLiftEdgesOfWitness G₀ (Classical.choose w)
          (Classical.choose (Classical.choose_spec w)) m hf.2,
          fun _ hmem ↦ card_noelRanganathanLiftEdgesOfWitness G₀ _ _ m hf.2 hmem⟩
      else empty (r + 1) (NoelRanganathanLiftVertex r V m) := by rfl

end NoelRanganathanLift

end TauCeti.UniformHypergraph
