/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Fan

import PaperLib.Combinatorics.StructuralDecomposition.GraphThreeConnectivity
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linear Representability, Three-Connectivity, and Non-Reducibility of Wheels and Whirls

This module develops the representation-theoretic and connectivity foundations for Tutte's
Wheels-and-Whirls Theorem (Tutte 1966; Oxley 2011, Propositions 8.4.3–8.4.4 and Section 8.8):

1. **Reachability characterization of wheel bases and explicit whirl representations**:
   - `PaperLib.Matroid.wheelMatroid_isBase_iff_reachable`: an `n`-element subset `B` of
     `Fin (2 * n)` is a base of `wheelMatroid n hn` (`n ≥ 3`) if and only if every rim vertex is
     reachable from the hub in the spanning subgraph restricted to `B`.
   - `PaperLib.Matroid.whirlRepWeight`, `PaperLib.Matroid.whirlRepVec`,
     `PaperLib.Matroid.whirlRepMatroid`, and `PaperLib.Matroid.whirlMatroid_eq_whirlRepMatroid`:
     explicit vector representation of every canonical whirl `whirlMatroid n hn` (`n ≥ 2`) over any
     division ring `K` containing an element `a ∉ {0, 1}`.
   - `PaperLib.Matroid.whirlMatroid_isRepresentableOver_iff`,
     `PaperLib.Matroid.whirlMatroid_isRepresentableOver_iff_three_le_card`,
     `PaperLib.Matroid.whirlMatroid_isTernary`, `PaperLib.Matroid.isWhirl_isRepresentableOver`,
     `PaperLib.Matroid.isWhirl_isTernary`: exact division-ring representability characterization
     and ternarity of all whirl matroids.
2. **Three-connectivity and single-element minor obstruction for wheels and whirls**:
   - `PaperLib.Matroid.tutteConn_le_relax`, `PaperLib.Matroid.not_isTutteSeparation_relax`,
     `PaperLib.Matroid.threeConnected_relax`: Tutte connectivity monotonicity and preservation of
     `3`-connectivity under circuit–hyperplane relaxation.
   - `PaperLib.Matroid.wheelMatroid_threeConnected`, `PaperLib.Matroid.whirlMatroid_threeConnected`,
     `PaperLib.Matroid.isWheel_threeConnected`, `PaperLib.Matroid.isWhirl_threeConnected`: every
     wheel and every whirl is Tutte `3`-connected.
   - `PaperLib.Matroid.not_threeConnected_contract_of_mem_isTriangle`,
     `PaperLib.Matroid.not_threeConnected_delete_of_mem_isTriad`,
     `PaperLib.Matroid.wheelMatroid_not_threeConnected_delete_and_contract`,
     `PaperLib.Matroid.whirlMatroid_not_threeConnected_delete_and_contract`: contracting an element
     of a triangle or deleting an element of a triad destroys `3`-connectivity when `5 ≤ |E(M)|`,
     and no single-element deletion or contraction of `wheelMatroid n hn` or `whirlMatroid n`
     (`n ≥ 3`) is `3`-connected.

## References

- W. T. Tutte, *Connectivity in Matroids*, Canad. J. Math. **18** (1966), 1301–1324,
  `doi:10.4153/cjm-1966-129-2`.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Propositions 8.4.3–8.4.4
  and Section 8.8, `doi:10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function
open scoped Graph

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Reachability Characterization of Wheel Bases and Linear Representations of Whirls -/

section WhirlRepresentation

private lemma wheelGraph_edgeSet_univ (n : ℕ) (hn : 3 ≤ n) :
    E(Matroid.wheelGraph n hn (Function.Embedding.refl _)) = Set.univ := by
  rw [wheelGraph_edgeSet]
  exact Set.range_eq_univ.mpr fun x ↦ ⟨x, rfl⟩

private lemma wheelGraph_isLink_spoke (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (Matroid.wheelGraph n hn (Function.Embedding.refl _)).IsLink
      ⟨2 * i.val, by omega⟩ none (some i) :=
  ⟨⟨2 * i.val, by omega⟩, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheelGraph_isLink_rim (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (Matroid.wheelGraph n hn (Function.Embedding.refl _)).IsLink
      ⟨2 * i.val + 1, by omega⟩ (some i)
      (some ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  refine ⟨⟨2 * i.val + 1, by omega⟩, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]
  · simp [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]

/-- **Reachability Characterization of Wheel Bases**: an `n`-element subset `B ⊆ Fin (2 * n)` is a
base of the canonical wheel matroid `wheelMatroid n hn` (`n ≥ 3`) if and only if every rim vertex
`some k` (`k : Fin n`) is reachable from the hub vertex `none` in the spanning subgraph of the wheel
graph restricted to `B`. -/
theorem wheelMatroid_isBase_iff_reachable (n : ℕ) (hn : 3 ≤ n) {B : Set (Fin (2 * n))}
    (hB : B.ncard = n) :
    (wheelMatroid n hn).IsBase B ↔
      ∀ k : Fin n,
        ((Matroid.wheelGraph n hn (Function.Embedding.refl _)).restrict B).Reachable
          none (some k) := by
  let G := Matroid.wheelGraph n hn (Function.Embedding.refl _)
  have hEG : E(G) = Set.univ := wheelGraph_edgeSet_univ n hn
  have hGconn : G.Connected := Graph.connected_iff_forall_reachable.mpr
    ⟨⟨none, Set.mem_univ _⟩, fun {x y} _ _ ↦ by
      have h0 : ∀ z : Option (Fin n), G.Reachable none z := fun z ↦ by
        cases z with
        | none => exact Graph.Reachable.refl (Set.mem_univ _)
        | some j => exact (wheelGraph_isLink_spoke n hn j).reachable
      exact (h0 x).symm.trans (h0 y)⟩
  have hEres : E(G.restrict B) = B := by rw [Graph.edgeSet_restrict, hEG, Set.univ_inter]
  have hVres : V(G.restrict B) = Set.univ := by rw [Graph.vertexSet_restrict, wheelGraph_vertexSet]
  have _ : Finite V(G.restrict B) := by rw [hVres]; exact Set.finite_univ.to_subtype
  have _ : Finite E(G.restrict B) := by rw [hEres]; exact (Set.toFinite B).to_subtype
  have hVcard : V(G.restrict B).ncard = E(G.restrict B).ncard + 1 := by
    rw [hVres, hEres, hB, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_fin]
  rw [wheelMatroid_def, hGconn.cycleMatroid_isBase_iff, hEG, and_iff_right (Set.subset_univ _),
    Graph.isSpanningTree_def, and_iff_right (G.restrict_isSpanningSubgraph B),
    Graph.isTree_iff_connected_and_ncard_vertexSet_eq, and_iff_left hVcard,
    Graph.connected_iff_forall_reachable, hVres, and_iff_right ⟨none, Set.mem_univ _⟩]
  constructor
  · intro h k
    exact h (Set.mem_univ none) (Set.mem_univ (some k))
  · intro h x y _ _
    have h0 : ∀ z : Option (Fin n), (G.restrict B).Reachable none z := fun z ↦ by
      cases z with
      | none => exact Graph.Reachable.refl (by rw [hVres]; exact Set.mem_univ _)
      | some k => exact h k
    exact (h0 x).symm.trans (h0 y)

/-- Edge-weight function `γ : Fin n → K` for the canonical vector representation of the whirl
matroid $\mathcal{W}^n$: equal to `1` on `j < n - 1` and equal to `a` on `j = n - 1`. -/
@[expose] def whirlRepWeight (n : ℕ) {K : Type*} [One K] (a : K) (j : Fin n) : K :=
  if j.val + 1 < n then 1 else a

/-- Unfolding equation for `PaperLib.Matroid.whirlRepWeight`. -/
theorem whirlRepWeight_def (n : ℕ) {K : Type*} [One K] (a : K) (j : Fin n) :
    whirlRepWeight n a j = if j.val + 1 < n then 1 else a := rfl

/-- Canonical vector family `v_{n, a} : Fin (2 * n) → (Fin n → K)` representing the whirl matroid
$\mathcal{W}^n$ in the left `K`-module `Fin n → K`: spokes `2 * i` map to standard basis vectors
`e_i`, and rim edges `2 * j + 1` map to `e_j - γ(j) • e_{(j + 1) mod n}`. -/
@[expose] def whirlRepVec (n : ℕ) {K : Type*} [Ring K] (a : K) (e : Fin (2 * n)) : Fin n → K :=
  if e.val % 2 = 0 then
    Pi.single (⟨e.val / 2, by have := e.isLt; omega⟩ : Fin n) (1 : K)
  else
    let j : Fin n := ⟨e.val / 2, by have := e.isLt; omega⟩
    let j' : Fin n := ⟨(e.val / 2 + 1) % n, Nat.mod_lt _ (by have := e.isLt; omega)⟩
    Pi.single j (1 : K) - whirlRepWeight n a j • Pi.single j' (1 : K)

/-- Unfolding equation for `PaperLib.Matroid.whirlRepVec`. -/
theorem whirlRepVec_def (n : ℕ) {K : Type*} [Ring K] (a : K) (e : Fin (2 * n)) :
    whirlRepVec n a e =
      if e.val % 2 = 0 then
        Pi.single (⟨e.val / 2, by have := e.isLt; omega⟩ : Fin n) (1 : K)
      else
        let j : Fin n := ⟨e.val / 2, by have := e.isLt; omega⟩
        let j' : Fin n := ⟨(e.val / 2 + 1) % n, Nat.mod_lt _ (by have := e.isLt; omega)⟩
        Pi.single j (1 : K) - whirlRepWeight n a j • Pi.single j' (1 : K) := rfl

/-- The canonical vector matroid `M(n, K, a)` of `whirlRepVec n a` over a division ring `K` on
ground set `Set.univ : Set (Fin (2 * n))`. -/
@[expose] noncomputable def whirlRepMatroid (n : ℕ) (K : Type*) [DivisionRing K] (a : K) :
    Matroid (Fin (2 * n)) :=
  vectorMatroid K (whirlRepVec n a) Set.univ

/-- Unfolding equation for `PaperLib.Matroid.whirlRepMatroid`. -/
theorem whirlRepMatroid_def (n : ℕ) (K : Type*) [DivisionRing K] (a : K) :
    whirlRepMatroid n K a = vectorMatroid K (whirlRepVec n a) Set.univ := rfl

/-- The ground set of `whirlRepMatroid n K a` is `Set.univ : Set (Fin (2 * n))`. -/
@[simp] theorem whirlRepMatroid_ground (n : ℕ) (K : Type*) [DivisionRing K] (a : K) :
    (whirlRepMatroid n K a).E = Set.univ := by
  rw [whirlRepMatroid_def, vectorMatroid_ground]

private lemma whirlRepWeight_ne_zero {n : ℕ} {K : Type*} [DivisionRing K] {a : K} (ha0 : a ≠ 0)
    (j : Fin n) : whirlRepWeight n a j ≠ 0 := by
  rw [whirlRepWeight_def]
  split_ifs
  · exact one_ne_zero
  · exact ha0

private lemma whirlRepVec_even (n : ℕ) {K : Type*} [Ring K] (a : K) (i : Fin n) :
    whirlRepVec n a ⟨2 * i.val, by omega⟩ = Pi.single i (1 : K) := by
  rw [whirlRepVec_def]
  have hmod : (2 * i.val) % 2 = 0 := by omega
  have hdiv : (2 * i.val) / 2 = i.val := by omega
  simp [hmod, hdiv]

private lemma whirlRepVec_odd (n : ℕ) {K : Type*} [Ring K] (a : K) (j : Fin n) :
    whirlRepVec n a ⟨2 * j.val + 1, by omega⟩ =
      Pi.single j (1 : K) -
        whirlRepWeight n a j •
          Pi.single ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := j.isLt; omega)⟩ (1 : K) := by
  rw [whirlRepVec_def]
  have hmod : (2 * j.val + 1) % 2 = 1 := by omega
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  simp [hmod, hdiv]

private lemma span_whirlRepVec_univ_eq_top (n : ℕ) (K : Type*) [DivisionRing K] (a : K) :
    Submodule.span K (whirlRepVec n a '' Set.univ) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  exact Submodule.subset_span ⟨⟨2 * i.val, by omega⟩, Set.mem_univ _, whirlRepVec_even n a i⟩

private lemma whirlRepMatroid_rank (n : ℕ) (K : Type*) [DivisionRing K] (a : K) :
    (whirlRepMatroid n K a).rank = n := by
  rw [whirlRepMatroid_def, vectorMatroid_rank_eq_finrank K (whirlRepVec n a) Set.univ,
    span_whirlRepVec_univ_eq_top, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma isBase_of_indep_of_ncard_eq_rank {α : Type*} {M : Matroid α} [M.Finite]
    {B : Set α} (hI : M.Indep B) (hcard : B.ncard = M.rank) : M.IsBase B := by
  obtain ⟨B', hB', hBB'⟩ := hI.exists_isBase_superset
  have hEq : B = B' := Set.eq_of_subset_of_ncard_le hBB'
    (by rw [hB'.ncard_eq_rank, hcard]) hB'.finite
  rwa [hEq]

private lemma isBase_of_rk_eq_of_ncard_eq_rank {α : Type*} {M : Matroid α} [M.Finite]
    {B : Set α} (hBE : B ⊆ M.E) (hrk : M.rk B = M.rank) (hcard : B.ncard = M.rank) :
    M.IsBase B := by
  obtain ⟨I, hI⟩ := M.exists_isBasis B hBE
  have hEq : I = B := Set.eq_of_subset_of_ncard_le hI.subset
    (by rw [← hI.rk_eq_ncard, hrk, hcard]) (M.ground_finite.subset hBE)
  exact isBase_of_indep_of_ncard_eq_rank (hEq ▸ hI.indep) hcard

private lemma linearIndepOn_pair_iff {α K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {v : α → V} {x y : α} (hxy : x ≠ y) :
    LinearIndepOn K v ({x, y} : Set α) ↔
      ∀ c d : K, c • v x + d • v y = 0 → c = 0 ∧ d = 0 := by
  classical
  rw [linearIndepOn_iff']
  constructor
  · intro h c d hcd
    let t : Finset α := {x, y}
    let g : α → K := fun z ↦ if z = x then c else if z = y then d else 0
    have hsub : (t : Set α) ⊆ ({x, y} : Set α) := by simp [t]
    have hsum : ∑ i ∈ t, g i • v i = 0 := by
      simp only [t, Finset.sum_pair hxy, g, ↓reduceIte, hxy.symm, hcd]
    have h0 := h t g hsub hsum
    have hx := h0 x (by simp [t])
    have hy := h0 y (by simp [t])
    simp only [g, ↓reduceIte, hxy.symm] at hx hy
    exact ⟨hx, hy⟩
  · intro h t g ht hsum z hz
    have hmem : ∀ w ∈ t, w = x ∨ w = y := fun w hw ↦ by
      have := ht hw
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    let cx : K := if x ∈ t then g x else 0
    let cy : K := if y ∈ t then g y else 0
    have hcomb : cx • v x + cy • v y = 0 := by
      rw [← hsum]
      have htsub : t ⊆ ({x, y} : Finset α) := fun w hw ↦ by
        rcases hmem w hw with rfl | rfl <;> simp
      have hsum' : ∑ i ∈ ({x, y} : Finset α), (if i ∈ t then g i else 0) • v i =
          ∑ i ∈ t, g i • v i := by
        rw [← Finset.sum_subset htsub]
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i _ hit; simp [hit]
      rw [← hsum', Finset.sum_pair hxy]
    obtain ⟨hcx, hcy⟩ := h cx cy hcomb
    rcases hmem z hz with rfl | rfl
    · simpa [cx, hz] using hcx
    · simpa [cy, hz] using hcy

private lemma whirlRepVec_two_pair_indep {K : Type*} [DivisionRing K] {a : K}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) {x y : Fin 4} (hxy : x ≠ y) :
    LinearIndepOn K (whirlRepVec 2 a) ({x, y} : Set (Fin 4)) := by
  have hv0 : whirlRepVec 2 a 0 = ![1, 0] := by
    ext i; fin_cases i <;> simp [whirlRepVec_def]
  have hv1 : whirlRepVec 2 a 1 = ![1, -1] := by
    ext i; fin_cases i <;> simp [whirlRepVec_def, whirlRepWeight_def]
  have hv2 : whirlRepVec 2 a 2 = ![0, 1] := by
    ext i; fin_cases i <;> simp [whirlRepVec_def]
  have hv3 : whirlRepVec 2 a 3 = ![-a, 1] := by
    ext i; fin_cases i <;> simp [whirlRepVec_def, whirlRepWeight_def]
  have h1a : (1 : K) - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hsymm : ∀ {u w : Fin 4}, u < w →
      LinearIndepOn K (whirlRepVec 2 a) ({u, w} : Set (Fin 4)) := by
    intro u w huw
    rw [linearIndepOn_pair_iff (ne_of_lt huw)]
    intro c d hcd
    have h0 := congr_fun hcd 0
    have h1 := congr_fun hcd 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h0 h1
    fin_cases u <;> fin_cases w
    · exact (lt_irrefl _ huw).elim
    · change c * whirlRepVec 2 a 0 0 + d * whirlRepVec 2 a 1 0 = 0 at h0
      change c * whirlRepVec 2 a 0 1 + d * whirlRepVec 2 a 1 1 = 0 at h1
      rw [hv0, hv1] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_zero, mul_neg, zero_add] at h0 h1
      have hd0 : d = 0 := neg_eq_zero.mp h1
      subst hd0; simp only [add_zero] at h0; exact ⟨h0, rfl⟩
    · change c * whirlRepVec 2 a 0 0 + d * whirlRepVec 2 a 2 0 = 0 at h0
      change c * whirlRepVec 2 a 0 1 + d * whirlRepVec 2 a 2 1 = 0 at h1
      rw [hv0, hv2] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · change c * whirlRepVec 2 a 0 0 + d * whirlRepVec 2 a 3 0 = 0 at h0
      change c * whirlRepVec 2 a 0 1 + d * whirlRepVec 2 a 3 1 = 0 at h1
      rw [hv0, hv3] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_zero, mul_neg, zero_add] at h0 h1
      subst h1; simp only [zero_mul, neg_zero, add_zero] at h0; exact ⟨h0, rfl⟩
    · exact absurd huw (by decide)
    · exact (lt_irrefl _ huw).elim
    · change c * whirlRepVec 2 a 1 0 + d * whirlRepVec 2 a 2 0 = 0 at h0
      change c * whirlRepVec 2 a 1 1 + d * whirlRepVec 2 a 2 1 = 0 at h1
      rw [hv1, hv2] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_zero, mul_neg, add_zero] at h0 h1
      subst h0; simp only [neg_zero, zero_add] at h1; exact ⟨rfl, h1⟩
    · change c * whirlRepVec 2 a 1 0 + d * whirlRepVec 2 a 3 0 = 0 at h0
      change c * whirlRepVec 2 a 1 1 + d * whirlRepVec 2 a 3 1 = 0 at h1
      rw [hv1, hv3] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_neg] at h0 h1
      have hcd_eq : c = d := by
        have hsub : d - c = 0 := by rwa [sub_eq_add_neg, add_comm]
        exact (sub_eq_zero.mp hsub).symm
      subst hcd_eq
      have hmul : c * (1 - a) = 0 := by rw [mul_sub, mul_one, sub_eq_add_neg]; exact h0
      have hc0 : c = 0 := (mul_eq_zero.mp hmul).resolve_right h1a
      exact ⟨hc0, hc0⟩
    · exact absurd huw (by decide)
    · exact absurd huw (by decide)
    · exact (lt_irrefl _ huw).elim
    · change c * whirlRepVec 2 a 2 0 + d * whirlRepVec 2 a 3 0 = 0 at h0
      change c * whirlRepVec 2 a 2 1 + d * whirlRepVec 2 a 3 1 = 0 at h1
      rw [hv2, hv3] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_zero, mul_neg, zero_add] at h0 h1
      have hd0 : d = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_right ha0
      subst hd0; simp only [add_zero] at h1; exact ⟨h1, rfl⟩
    · exact absurd huw (by decide)
    · exact absurd huw (by decide)
    · exact absurd huw (by decide)
    · exact (lt_irrefl _ huw).elim
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hsymm hlt
  · rw [Set.pair_comm]; exact hsymm hgt

private lemma whirlRepVec_rim_linearIndepOn (n : ℕ) (hn : 3 ≤ n) {K : Type*} [DivisionRing K]
    {a : K} (ha1 : a ≠ 1) :
    LinearIndepOn K (whirlRepVec n a) (wheelRimSet n) := by
  rw [linearIndepOn_iff']
  intro t g ht hsum
  let c : Fin n → K := fun j ↦
    if ⟨2 * j.val + 1, by omega⟩ ∈ t then g ⟨2 * j.val + 1, by omega⟩ else 0
  have hcomb : ∑ j : Fin n, c j • whirlRepVec n a ⟨2 * j.val + 1, by omega⟩ = 0 := by
    let emb : Fin n ↪ Fin (2 * n) :=
      ⟨fun j ↦ ⟨2 * j.val + 1, by omega⟩, fun i j h ↦ by
        ext; have := congr_arg Fin.val h; dsimp at this; omega⟩
    have ht_sub : t ⊆ Finset.univ.map emb := fun e he ↦ by
      have hodd : e.val % 2 = 1 := mem_wheelRimSet_iff.mp (ht he)
      refine Finset.mem_map.mpr ⟨⟨e.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by change 2 * (e.val / 2) + 1 = e.val; omega)
    have hsum_eq :
        ∑ j : Fin n, c j • whirlRepVec n a ⟨2 * j.val + 1, by omega⟩ =
          ∑ e ∈ Finset.univ.map emb, (if e ∈ t then g e else 0) • whirlRepVec n a e := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rfl
    rw [hsum_eq, ← Finset.sum_subset ht_sub]
    · rw [← hsum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      simp [he]
    · intro e _ het; simp [het]
  have hcoord : ∀ k : Fin n,
      c k - c ⟨(k.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩ *
        whirlRepWeight n a ⟨(k.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩ = 0 := by
    intro k
    have hk := congr_fun hcomb k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, whirlRepVec_odd,
      Pi.sub_apply] at hk
    have hsplit :
        ∑ j : Fin n,
          c j * ((Pi.single j (1 : K) : Fin n → K) k -
            whirlRepWeight n a j *
              (Pi.single (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) (1 : K) :
                Fin n → K) k) =
        (∑ j : Fin n, c j * (Pi.single j (1 : K) : Fin n → K) k) -
          ∑ j : Fin n,
            c j * (whirlRepWeight n a j *
              (Pi.single (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) (1 : K) :
                Fin n → K) k) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit] at hk
    have hfirst : ∑ j : Fin n, c j * (Pi.single j (1 : K) : Fin n → K) k = c k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hmem; exact (hmem (Finset.mem_univ k)).elim
    let prev : Fin n := ⟨(k.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hprev_succ : (⟨(prev.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = k := by
      ext; dsimp [prev]
      by_cases hk0 : k.val = 0
      · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
          show n - 1 + 1 = n by omega, Nat.mod_self]
      · rw [show k.val + n - 1 = n + (k.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : k.val - 1 < n),
          show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
    have hsecond :
        ∑ j : Fin n,
          c j * (whirlRepWeight n a j *
            (Pi.single (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) (1 : K) :
              Fin n → K) k) =
        c prev * whirlRepWeight n a prev := by
      rw [Finset.sum_eq_single prev]
      · rw [hprev_succ, Pi.single_eq_same, mul_one]
      · intro j _ hjp
        have hne : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ k := fun heq ↦ by
          apply hjp
          have hv : (j.val + 1) % n = k.val := congr_arg Fin.val heq
          ext; dsimp [prev]
          by_cases hlt : j.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv
            rw [← hv, show j.val + 1 + n - 1 = n + j.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
          · have hj : j.val = n - 1 := by omega
            rw [hj, show n - 1 + 1 = n by omega, Nat.mod_self] at hv
            rw [← hv, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            exact hj
        rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ prev)).elim
    rw [hfirst, hsecond] at hk
    exact hk
  have hc_const : ∀ m : ℕ, (hm : m < n) → c ⟨m, hm⟩ = c ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hstep := hcoord ⟨m + 1, hm⟩
      have hprev : (⟨(m + 1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨m, by omega⟩ := by
        ext; dsimp
        rw [show m + 1 + n - 1 = n + m by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hprev, whirlRepWeight_def] at hstep
      simp only [hm, ↓reduceIte, mul_one] at hstep
      exact (sub_eq_zero.mp hstep).trans (ih (by omega))
  have hc0 : c ⟨0, by omega⟩ = 0 := by
    have h0 := hcoord ⟨0, by omega⟩
    have hprev : (⟨(0 + n - 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    rw [hprev, hc_const (n - 1) (by omega), whirlRepWeight_def] at h0
    have hnotlt : ¬ (n - 1 + 1 < n) := by omega
    simp only [hnotlt, ↓reduceIte] at h0
    have hmul : c ⟨0, by omega⟩ * (1 - a) = 0 := by rwa [mul_sub, mul_one]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ha1.symm)
  intro e he
  have hodd : e.val % 2 = 1 := mem_wheelRimSet_iff.mp (ht he)
  let j : Fin n := ⟨e.val / 2, by omega⟩
  have he_eq : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) = e := by
    ext; dsimp [j]; omega
  have hcj : c j = 0 := (hc_const j.val j.isLt).trans hc0
  simpa [c, he_eq, he] using hcj

private lemma whirlRepMatroid_isBase_of_wheel_isBase (n : ℕ) (hn : 3 ≤ n) {K : Type*}
    [DivisionRing K] {a : K} (ha0 : a ≠ 0) {B : Set (Fin (2 * n))} (hBcard : B.ncard = n)
    (hB : (wheelMatroid n hn).IsBase B) :
    (whirlRepMatroid n K a).IsBase B := by
  let G := Matroid.wheelGraph n hn (Function.Embedding.refl _)
  have hreach := (wheelMatroid_isBase_iff_reachable n hn hBcard).mp hB
  let W : Submodule K (Fin n → K) := Submodule.span K (whirlRepVec n a '' B)
  let P : Option (Fin n) → Prop := fun u ↦
    match u with
    | none => True
    | some k => Pi.single k (1 : K) ∈ W
  have hstep : ∀ {u v : Option (Fin n)} {b : Fin (2 * n)},
      (G.restrict B).IsLink b u v → P u → P v := by
    intro u v b hlink hPu
    obtain ⟨hbB, hbG⟩ := (Graph.restrict_isLink _ _ _ _ _).mp hlink
    have hvbW : whirlRepVec n a b ∈ W := Submodule.subset_span ⟨b, hbB, rfl⟩
    rcases hbG with ⟨k, rfl, hcases⟩
    by_cases heven : k.val % 2 = 0
    · let i : Fin n := ⟨k.val / 2, by omega⟩
      have hk_eq : k = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hvec : whirlRepVec n a k = Pi.single i (1 : K) := by
        rw [hk_eq, whirlRepVec_even]
      simp only [heven, ↓reduceIte] at hcases
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Pi.single i (1 : K) ∈ W
        exact hvec ▸ hvbW
      · trivial
    · let j : Fin n := ⟨k.val / 2, by omega⟩
      let j' : Fin n := ⟨(k.val / 2 + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hk_eq : k = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hvec : whirlRepVec n a k =
          Pi.single j (1 : K) - whirlRepWeight n a j • Pi.single j' (1 : K) := by
        rw [hk_eq, whirlRepVec_odd]
      have hγ : whirlRepWeight n a j ≠ 0 := whirlRepWeight_ne_zero ha0 j
      simp only [heven, ↓reduceIte] at hcases
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Pi.single j' (1 : K) ∈ W
        have hdiff : Pi.single j (1 : K) - whirlRepVec n a k ∈ W := W.sub_mem hPu hvbW
        have heq : (whirlRepWeight n a j)⁻¹ • (Pi.single j (1 : K) - whirlRepVec n a k) =
            Pi.single j' (1 : K) := by
          rw [hvec, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hγ, one_smul]
        exact heq ▸ W.smul_mem (whirlRepWeight n a j)⁻¹ hdiff
      · change Pi.single j (1 : K) ∈ W
        have heq : whirlRepVec n a k + whirlRepWeight n a j • Pi.single j' (1 : K) =
            Pi.single j (1 : K) := by
          rw [hvec, sub_add_cancel]
        exact heq ▸ W.add_mem hvbW (W.smul_mem (whirlRepWeight n a j) hPu)
  have hwalk : ∀ {u v : Option (Fin n)}, (G.restrict B).Walk u v → P u → P v := by
    intro u v p
    induction p with
    | nil => exact id
    | cons b hb _ ih => exact fun hPu ↦ ih (hstep hb hPu)
  have hWtop : W = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun K (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [Pi.basisFun_apply]
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hreach k)
    exact hwalk p trivial
  have hrk : (whirlRepMatroid n K a).rk B = n := by
    rw [whirlRepMatroid_def,
      vectorMatroid_rk_eq_finrank K (whirlRepVec n a) Set.univ B, Set.inter_univ]
    change Module.finrank K ↥W = n
    rw [hWtop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have _ : (whirlRepMatroid n K a).Finite :=
    ⟨by rw [whirlRepMatroid_def, vectorMatroid_ground]; exact Set.finite_univ⟩
  exact isBase_of_rk_eq_of_ncard_eq_rank
    (by rw [whirlRepMatroid_def, vectorMatroid_ground]; exact Set.subset_univ _)
    (by rw [hrk, whirlRepMatroid_rank]) (by rw [hBcard, whirlRepMatroid_rank])

private lemma whirlRepMatroid_not_isBase_of_not_wheel_isBase (n : ℕ) (hn : 3 ≤ n) {K : Type*}
    [DivisionRing K] {a : K} (ha0 : a ≠ 0) {B : Set (Fin (2 * n))} (hBcard : B.ncard = n)
    (hBne : B ≠ wheelRimSet n) (hBnot : ¬ (wheelMatroid n hn).IsBase B) :
    ¬ (whirlRepMatroid n K a).IsBase B := by
  classical
  let G := Matroid.wheelGraph n hn (Function.Embedding.refl _)
  let U : Finset (Fin n) :=
    Finset.univ.filter fun k ↦ ¬ (G.restrict B).Reachable none (some k)
  have hUne : U.Nonempty := by
    have hnotall : ¬ ∀ k : Fin n, (G.restrict B).Reachable none (some k) :=
      fun hall ↦ hBnot ((wheelMatroid_isBase_iff_reachable n hn hBcard).mpr hall)
    push Not at hnotall
    obtain ⟨k, hk⟩ := hnotall
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hUnotAll : ∃ jstar : Fin n, jstar ∉ U := by
    by_contra h
    push Not at h
    have hsub : B ⊆ wheelRimSet n := fun e heB ↦ by
      rw [mem_wheelRimSet_iff]
      by_contra hodd
      have heven : e.val % 2 = 0 := by omega
      let i : Fin n := ⟨e.val / 2, by omega⟩
      have he_eq : e = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hlink : (G.restrict B).IsLink e none (some i) :=
        (Graph.restrict_isLink _ _ _ _ _).mpr ⟨heB, he_eq ▸ wheelGraph_isLink_spoke n hn i⟩
      exact (Finset.mem_filter.mp (h i)).2 hlink.reachable
    exact hBne (Set.eq_of_subset_of_ncard_le hsub (by rw [wheelRimSet_ncard, hBcard])
      (Set.toFinite _))
  obtain ⟨jstar, hjstar⟩ := hUnotAll
  let ψ : Fin n → K := fun u ↦ if u.val ≤ jstar.val ∧ jstar.val + 1 < n then a⁻¹ else 1
  have hψ_ne : ∀ u : Fin n, ψ u ≠ 0 := fun u ↦ by
    dsimp [ψ]; split_ifs
    · exact inv_ne_zero ha0
    · exact one_ne_zero
  have hψ_cocycle : ∀ j : Fin n, j ≠ jstar →
      ψ j = whirlRepWeight n a j * ψ ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro j hjne
    dsimp [ψ]
    rw [whirlRepWeight_def]
    by_cases hjstar_lt : jstar.val + 1 < n
    · by_cases hj_lt : j.val + 1 < n
      · have hmod : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt hj_lt
        have hjval_ne : j.val ≠ jstar.val := fun h ↦ hjne (Fin.ext h)
        by_cases hle : j.val ≤ jstar.val
        · have hle' : j.val + 1 ≤ jstar.val := by omega
          simp [hjstar_lt, hj_lt, hmod, hle, hle']
        · have hle' : ¬ j.val + 1 ≤ jstar.val := by omega
          simp [hjstar_lt, hj_lt, hmod, hle, hle']
      · have hjval : j.val = n - 1 := by omega
        have hmod : (j.val + 1) % n = 0 := by rw [hjval, show n - 1 + 1 = n by omega, Nat.mod_self]
        have hnotle : ¬ j.val ≤ jstar.val := by omega
        simp [hjstar_lt, hj_lt, hmod, hnotle, mul_inv_cancel₀ ha0]
    · have hj_lt : j.val + 1 < n := by
        have : j.val ≠ jstar.val := fun h ↦ hjne (Fin.ext h)
        omega
      simp [hjstar_lt, hj_lt]
  let φ : (Fin n → K) →ₗ[K] K :=
    { toFun := fun x ↦ ∑ u ∈ U, x u * ψ u
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_assoc, Finset.mul_sum] }
  have hφ_single : ∀ k : Fin n, φ (Pi.single k (1 : K)) = if k ∈ U then ψ k else 0 := by
    intro k
    change ∑ u ∈ U, (Pi.single k (1 : K) : Fin n → K) u * ψ u = if k ∈ U then ψ k else 0
    by_cases hk : k ∈ U
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro u _ huk; simp [Pi.single_eq_of_ne huk]
      · intro hmem; exact (hmem hk).elim
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huk : u ≠ k := fun h ↦ hk (h ▸ hu)
      simp [Pi.single_eq_of_ne huk]
  have hφ_zero : ∀ b ∈ B, φ (whirlRepVec n a b) = 0 := by
    intro b hbB
    by_cases heven : b.val % 2 = 0
    · let i : Fin n := ⟨b.val / 2, by omega⟩
      have hb_eq : b = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hlink : (G.restrict B).IsLink b none (some i) :=
        (Graph.restrict_isLink _ _ _ _ _).mpr ⟨hbB, hb_eq ▸ wheelGraph_isLink_spoke n hn i⟩
      have hiU : i ∉ U := fun hi ↦ (Finset.mem_filter.mp hi).2 hlink.reachable
      rw [hb_eq, whirlRepVec_even, hφ_single]
      simp [hiU]
    · let j : Fin n := ⟨b.val / 2, by omega⟩
      let j' : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hb_eq : b = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hlink : (G.restrict B).IsLink b (some j) (some j') :=
        (Graph.restrict_isLink _ _ _ _ _).mpr ⟨hbB, hb_eq ▸ wheelGraph_isLink_rim n hn j⟩
      have hiff : j ∈ U ↔ j' ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h hr ↦ h (hr.trans hlink.symm.reachable),
          fun h hr ↦ h (hr.trans hlink.reachable)⟩
      rw [hb_eq, whirlRepVec_odd, map_sub, map_smul, smul_eq_mul, hφ_single, hφ_single]
      change (if j ∈ U then ψ j else 0) -
        whirlRepWeight n a j * (if j' ∈ U then ψ j' else 0) = 0
      by_cases hjU : j ∈ U
      · have hj'U : j' ∈ U := hiff.mp hjU
        have hjne : j ≠ jstar := fun h ↦ hjstar (h ▸ hjU)
        simp only [hjU, hj'U, ↓reduceIte]
        rw [hψ_cocycle j hjne, sub_self]
      · have hj'U : j' ∉ U := fun h ↦ hjU (hiff.mpr h)
        simp [hjU, hj'U]
  intro hBase
  obtain ⟨u₀, hu₀⟩ := hUne
  have hcl : (whirlRepMatroid n K a).closure B = Set.univ := by
    rw [hBase.closure_eq, whirlRepMatroid_def, vectorMatroid_ground]
  have hmem : (⟨2 * u₀.val, by omega⟩ : Fin (2 * n)) ∈ (whirlRepMatroid n K a).closure B := by
    rw [hcl]; exact Set.mem_univ _
  rw [whirlRepMatroid_def, mem_vectorMatroid_closure_iff, Set.inter_univ] at hmem
  have hle : Submodule.span K (whirlRepVec n a '' B) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨b, hbB, rfl⟩
    exact hφ_zero b hbB
  have hzero : φ (whirlRepVec n a ⟨2 * u₀.val, by omega⟩) = 0 := hle hmem.2
  rw [whirlRepVec_even, hφ_single] at hzero
  simp only [hu₀, ↓reduceIte] at hzero
  exact hψ_ne u₀ hzero

/-- **Explicit Linear Representation of All Whirls**: for every `n ≥ 2`, every division ring `K`,
and every element `a : K` with `a ≠ 0` and `a ≠ 1`, the canonical whirl matroid `whirlMatroid n hn`
coincides on the nose with the vector matroid `whirlRepMatroid n K a`. -/
theorem whirlMatroid_eq_whirlRepMatroid (n : ℕ) (hn : 2 ≤ n) (K : Type*) [DivisionRing K]
    {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    whirlMatroid n hn = whirlRepMatroid n K a := by
  have _ : (whirlRepMatroid n K a).Finite :=
    ⟨by rw [whirlRepMatroid_def, vectorMatroid_ground]; exact Set.finite_univ⟩
  refine Matroid.ext_isBase (by simp [whirlRepMatroid_def]) fun B _ ↦ ?_
  by_cases hBcard : B.ncard = n
  · by_cases hn3 : 3 ≤ n
    · rw [whirlMatroid_of_three_le hn3,
        (wheelMatroid_isCircuitHyperplane_rim n hn3).relax_isBase_iff]
      by_cases hBrim : B = wheelRimSet n
      · subst hBrim
        refine iff_of_true (Or.inr rfl) ?_
        have hI : (whirlRepMatroid n K a).Indep (wheelRimSet n) :=
          (vectorMatroid_indep_iff_linearIndepOn).mpr
            ⟨Set.subset_univ _, whirlRepVec_rim_linearIndepOn n hn3 ha1⟩
        exact isBase_of_indep_of_ncard_eq_rank hI (by rw [whirlRepMatroid_rank, wheelRimSet_ncard])
      · rw [or_iff_left hBrim]
        constructor
        · exact whirlRepMatroid_isBase_of_wheel_isBase n hn3 ha0 hBcard
        · intro hRep
          by_contra hnot
          exact whirlRepMatroid_not_isBase_of_not_wheel_isBase n hn3 ha0 hBcard hBrim hnot hRep
    · have hn2 : n = 2 := by omega
      subst hn2
      have hwhirlBase : (whirlMatroid 2 le_rfl).IsBase B := by
        rw [whirlMatroid_two, mapEquiv_isBase_iff, unif_isBase_iff (by omega),
          (finCongr (rfl : 2 * 2 = 4)).symm.injective.encard_image,
          ← (Set.toFinite B).cast_ncard_eq, hBcard]
      obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hBcard
      have hI : (whirlRepMatroid 2 K a).Indep ({x, y} : Set (Fin 4)) :=
        (vectorMatroid_indep_iff_linearIndepOn).mpr
          ⟨Set.subset_univ _, whirlRepVec_two_pair_indep ha0 ha1 hxy⟩
      exact iff_of_true hwhirlBase
        (isBase_of_indep_of_ncard_eq_rank hI (by rw [whirlRepMatroid_rank, Set.ncard_pair hxy]))
  · constructor
    · intro hBase
      exact (hBcard (by rw [hBase.ncard_eq_rank, whirlMatroid_rank])).elim
    · intro hBase
      exact (hBcard (by rw [hBase.ncard_eq_rank, whirlRepMatroid_rank])).elim

private lemma exists_ne_zero_ne_one_iff_three_le_card (K : Type*) [DivisionRing K] :
    (∃ a : K, a ≠ 0 ∧ a ≠ 1) ↔ 3 ≤ ENat.card K := by
  constructor
  · rintro ⟨a, ha0, ha1⟩
    have hcard : ({(0 : K), 1, a} : Set K).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp [ha0.symm]), Set.encard_pair ha1.symm]
      rfl
    rw [← Set.encard_univ]
    exact hcard ▸ Set.encard_le_encard (Set.subset_univ _)
  · intro h3
    by_contra h
    push Not at h
    have huniv : (Set.univ : Set K) ⊆ ({0, 1} : Set K) := fun x _ ↦ by
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr (h x hx)
    have hle : ENat.card K ≤ 2 := by
      rw [← Set.encard_univ]
      calc (Set.univ : Set K).encard ≤ ({(0 : K), 1} : Set K).encard := Set.encard_le_encard huniv
        _ = 2 := Set.encard_pair zero_ne_one
    exact absurd (le_trans h3 hle) (by decide)

private lemma isBinary_of_isRepresentableOver_two_elem {α K : Type*} [DivisionRing K]
    {M : Matroid α} (hM : M.IsRepresentableOver K) (h2 : ∀ a : K, a = 0 ∨ a = 1) :
    M.IsBinary := by
  classical
  have h11 : (1 : K) + 1 = 0 := by
    rcases h2 (1 + 1) with h | h
    · exact h
    · exfalso
      have : (1 : K) = 0 := by simpa using congr_arg (fun x : K ↦ x - 1) h
      exact one_ne_zero this
  let θ : ZMod 2 ≃+* K :=
    { toFun := fun x ↦ if x = 0 then 0 else 1
      invFun := fun a ↦ if a = 0 then 0 else 1
      left_inv := fun x ↦ by
        fin_cases x
        · change (if (if (0 : ZMod 2) = 0 then (0 : K) else 1) = 0 then (0 : ZMod 2) else 1) = 0
          simp
        · change (if (if (1 : ZMod 2) = 0 then (0 : K) else 1) = 0 then (0 : ZMod 2) else 1) = 1
          simp
      right_inv := fun a ↦ by rcases h2 a with rfl | rfl <;> simp
      map_mul' := fun x y ↦ by
        fin_cases x <;> fin_cases y
        · change (if (0 : ZMod 2) * 0 = 0 then (0 : K) else 1) =
            (if (0 : ZMod 2) = 0 then 0 else 1) * (if (0 : ZMod 2) = 0 then 0 else 1)
          simp
        · change (if (0 : ZMod 2) * 1 = 0 then (0 : K) else 1) =
            (if (0 : ZMod 2) = 0 then 0 else 1) * (if (1 : ZMod 2) = 0 then 0 else 1)
          simp
        · change (if (1 : ZMod 2) * 0 = 0 then (0 : K) else 1) =
            (if (1 : ZMod 2) = 0 then 0 else 1) * (if (0 : ZMod 2) = 0 then 0 else 1)
          simp
        · change (if (1 : ZMod 2) * 1 = 0 then (0 : K) else 1) =
            (if (1 : ZMod 2) = 0 then 0 else 1) * (if (1 : ZMod 2) = 0 then 0 else 1)
          simp [show (1 : ZMod 2) ≠ 0 by decide]
      map_add' := fun x y ↦ by
        fin_cases x <;> fin_cases y
        · change (if (0 : ZMod 2) + 0 = 0 then (0 : K) else 1) =
            (if (0 : ZMod 2) = 0 then 0 else 1) + (if (0 : ZMod 2) = 0 then 0 else 1)
          simp
        · change (if (0 : ZMod 2) + 1 = 0 then (0 : K) else 1) =
            (if (0 : ZMod 2) = 0 then 0 else 1) + (if (1 : ZMod 2) = 0 then 0 else 1)
          simp [show (1 : ZMod 2) ≠ 0 by decide]
        · change (if (1 : ZMod 2) + 0 = 0 then (0 : K) else 1) =
            (if (1 : ZMod 2) = 0 then 0 else 1) + (if (0 : ZMod 2) = 0 then 0 else 1)
          simp [show (1 : ZMod 2) ≠ 0 by decide]
        · change (if (1 : ZMod 2) + 1 = 0 then (0 : K) else 1) =
            (if (1 : ZMod 2) = 0 then 0 else 1) + (if (1 : ZMod 2) = 0 then 0 else 1)
          simp [show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide, h11] }
  obtain ⟨v, hv⟩ := (isRepresentableOver_def K M).mp hM
  let _ : Module (ZMod 2) (M.E →₀ K) := Module.compHom (M.E →₀ K) θ.toRingHom
  have heq : vectorMatroid K v M.E = vectorMatroid (ZMod 2) v M.E := by
    refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
    rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff]
    refine and_congr_right fun _ ↦ ?_
    rw [linearIndependent_iff', linearIndependent_iff']
    constructor
    · intro h s g hsum i hi
      have hsum' : ∑ j ∈ s, θ (g j) • v j = 0 := hsum
      exact θ.injective ((h s (fun j ↦ θ (g j)) hsum' i hi).trans (map_zero θ).symm)
    · intro h s g hsum i hi
      have hsum' : ∑ j ∈ s, (θ.symm (g j)) • v j = 0 := by
        have hsmul : ∀ j ∈ s, (θ.symm (g j)) • v j = g j • v j := fun j _ ↦ by
          change (θ (θ.symm (g j))) • v j = g j • v j
          rw [θ.apply_symm_apply]
        rw [Finset.sum_congr rfl hsmul]
        exact hsum
      have h0 := h s (fun j ↦ θ.symm (g j)) hsum' i hi
      simpa using congr_arg θ h0
  rw [hv, heq]
  exact vectorMatroid_isRepresentableOver (ZMod 2) v M.E

/-- **Exact Division-Ring Representability Criterion for Whirls**: for every `n ≥ 2` and every
division ring `K`, `whirlMatroid n hn` is `K`-representable if and only if `K` contains an element
distinct from `0` and `1`. -/
theorem whirlMatroid_isRepresentableOver_iff (n : ℕ) (hn : 2 ≤ n) (K : Type*) [DivisionRing K] :
    (whirlMatroid n hn).IsRepresentableOver K ↔ ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
  constructor
  · intro hrep
    by_contra h
    push Not at h
    have h2 : ∀ a : K, a = 0 ∨ a = 1 := fun a ↦ by
      by_cases ha : a = 0
      · exact Or.inl ha
      · exact Or.inr (h a ha)
    exact whirlMatroid_not_isBinary n hn (isBinary_of_isRepresentableOver_two_elem hrep h2)
  · rintro ⟨a, ha0, ha1⟩
    rw [whirlMatroid_eq_whirlRepMatroid n hn K ha0 ha1, whirlRepMatroid_def]
    exact vectorMatroid_isRepresentableOver K (whirlRepVec n a) Set.univ

/-- **Cardinality Form of the Whirl Representability Criterion**: for every `n ≥ 2` and every
division ring `K`, `whirlMatroid n hn` is `K`-representable if and only if `3 ≤ ENat.card K`. -/
theorem whirlMatroid_isRepresentableOver_iff_three_le_card (n : ℕ) (hn : 2 ≤ n) (K : Type*)
    [DivisionRing K] :
    (whirlMatroid n hn).IsRepresentableOver K ↔ 3 ≤ ENat.card K :=
  (whirlMatroid_isRepresentableOver_iff n hn K).trans (exists_ne_zero_ne_one_iff_three_le_card K)

/-- Every canonical whirl matroid `whirlMatroid n hn` (`n ≥ 2`) is ternary (representable over
`ZMod 3`). -/
theorem whirlMatroid_isTernary (n : ℕ) (hn : 2 ≤ n) : (whirlMatroid n hn).IsTernary :=
  (whirlMatroid_isRepresentableOver_iff n hn (ZMod 3)).mpr ⟨(2 : ZMod 3), by decide, by decide⟩

/-- Every whirl matroid `M` (`M.isWhirl`) is linearly representable over every division ring `K`
containing an element `a ∉ {0, 1}`. -/
theorem isWhirl_isRepresentableOver {α : Type*} {M : Matroid α} (hM : M.isWhirl) (K : Type*)
    [DivisionRing K] {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    M.IsRepresentableOver K := by
  obtain ⟨n, hn, hiso⟩ := isWhirl_iff.mp hM
  exact hiso.isRepresentableOver_iff.mpr
    ((whirlMatroid_isRepresentableOver_iff n hn K).mpr ⟨a, ha0, ha1⟩)

/-- Every whirl matroid `M` (`M.isWhirl`) is ternary. -/
theorem isWhirl_isTernary {α : Type*} {M : Matroid α} (hM : M.isWhirl) : M.IsTernary :=
  isWhirl_isRepresentableOver hM (ZMod 3) (a := (2 : ZMod 3)) (by decide) (by decide)

end WhirlRepresentation

/-! ### 2. Three-Connectivity and Non-Reducibility of Wheels and Whirls -/

section ThreeConnWheelsWhirls

variable {α : Type*} {M : Matroid α}

private lemma rk_le_relax [M.Finite] {H Y : Set α} (hH : M.IsCircuitHyperplane H) :
    M.rk Y ≤ (M.relax H).rk Y := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' Y
  have hIrel : (M.relax H).Indep I := hH.relax_indep_iff.mpr (Or.inl hI.indep)
  have hle : (M.relax H).rk I ≤ (M.relax H).rk Y := (M.relax H).rk_mono hI.subset
  rwa [hIrel.rk_eq_ncard, ← hI.rk_eq_ncard] at hle

/-- **Tutte Connectivity Monotonicity under Relaxation**: relaxing a circuit–hyperplane `H` in a
finite matroid `M` cannot decrease the Tutte connectivity `M.tutteConn X` of any subset `X`. -/
theorem tutteConn_le_relax [M.Finite] {H : Set α} (hH : M.IsCircuitHyperplane H) (X : Set α) :
    M.tutteConn X ≤ (M.relax H).tutteConn X := by
  have h1 := tutteConn_add_rank (M := M) X
  have h2 := tutteConn_add_rank (M := M.relax H) X
  rw [relax_ground, hH.relax_rank] at h2
  have hX : M.rk X ≤ (M.relax H).rk X := rk_le_relax hH
  have hXc : M.rk (M.E \ X) ≤ (M.relax H).rk (M.E \ X) := rk_le_relax hH
  omega

/-- If a finite matroid `M` has no Tutte `k`-separation, then neither does its relaxation
`M.relax H` along any circuit–hyperplane `H`. -/
theorem not_isTutteSeparation_relax [M.Finite] {H : Set α} (hH : M.IsCircuitHyperplane H) {k : ℕ}
    (hsep : ∀ X, ¬ M.IsTutteSeparation k X) :
    ∀ X, ¬ (M.relax H).IsTutteSeparation k X := by
  intro X hX
  rw [isTutteSeparation_iff, relax_ground] at hX
  exact hsep X ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1,
    (tutteConn_le_relax hH X).trans hX.2.2.2.2⟩

/-- Circuit–hyperplane relaxation preserves Tutte `3`-connectivity on finite matroids. -/
theorem threeConnected_relax [M.Finite] {H : Set α} (hH : M.IsCircuitHyperplane H)
    (h3 : M.ThreeConnected) : (M.relax H).ThreeConnected :=
  fun X ↦ ⟨not_isTutteSeparation_relax hH (fun Y ↦ (h3 Y).1) X,
    not_isTutteSeparation_relax hH (fun Y ↦ (h3 Y).2) X⟩

/-- Every canonical wheel matroid `wheelMatroid n hn` (`n ≥ 3`) is Tutte `3`-connected. -/
theorem wheelMatroid_threeConnected (n : ℕ) (hn : 3 ≤ n) :
    (wheelMatroid n hn).ThreeConnected := by
  have hS : (Graph.wheelGraph n hn).Simple := Graph.wheelGraph_simple n hn
  have hV : (Graph.wheelGraph n hn).IsVertexConnected 3 :=
    Graph.wheelGraph_isVertexConnected_three n hn
  have h4 : 4 ≤ V(Graph.wheelGraph n hn).ncard := by
    rw [Graph.vertexSet_wheelGraph, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_fin]
    omega
  have _ : Finite V(Graph.wheelGraph n hn) := Set.finite_univ.to_subtype
  have _ : Finite E(Graph.wheelGraph n hn) := by
    rw [Graph.edgeSet_wheelGraph]; exact Set.finite_univ.to_subtype
  rw [wheelMatroid_def, ← Graph.wheelGraph_def]
  exact Graph.threeConnected_cycleMatroid_of_simple_threeConn hS h4 hV

/-- Every canonical whirl matroid `whirlMatroid n hn` (`n ≥ 2`) is Tutte `3`-connected. -/
theorem whirlMatroid_threeConnected (n : ℕ) (hn : 2 ≤ n) :
    (whirlMatroid n hn).ThreeConnected := by
  by_cases hn3 : 3 ≤ n
  · rw [whirlMatroid_of_three_le hn3]
    exact threeConnected_relax (wheelMatroid_isCircuitHyperplane_rim n hn3)
      (wheelMatroid_threeConnected n hn3)
  · have hn2 : n = 2 := by omega
    subst hn2
    have hiso : (unif 2 4).IsIso (whirlMatroid 2 le_rfl) :=
      ⟨Iso.ofEquiv whirlMatroid_two.symm⟩
    exact hiso.threeConnected_iff.mp unif_two_four_internallyFourConnected.threeConnected

/-- Every wheel matroid (`M.isWheel`) is Tutte `3`-connected. -/
theorem isWheel_threeConnected (hM : M.isWheel) : M.ThreeConnected := by
  obtain ⟨n, hn, hiso⟩ := isWheel_iff.mp hM
  exact hiso.threeConnected_iff.mpr (wheelMatroid_threeConnected n hn)

/-- Every whirl matroid (`M.isWhirl`) is Tutte `3`-connected. -/
theorem isWhirl_threeConnected (hM : M.isWhirl) : M.ThreeConnected := by
  obtain ⟨n, hn, hiso⟩ := isWhirl_iff.mp hM
  exact hiso.threeConnected_iff.mpr (whirlMatroid_threeConnected n hn)

/-- In a finite `3`-connected matroid `M` with `5 ≤ M.E.ncard`, contracting any element `e`
belonging to a triangle `T` destroys `3`-connectivity. -/
theorem not_threeConnected_contract_of_mem_isTriangle [M.Finite] (h3 : M.ThreeConnected)
    (h5 : 5 ≤ M.E.ncard) {T : Set α} {e : α} (hT : isTriangle M T) (he : e ∈ T) :
    ¬ (M ／ {e}).ThreeConnected := by
  intro hcon
  have h4 : 4 ≤ M.E.ncard := by omega
  have heE : e ∈ M.E := hT.1.subset_ground he
  have hnl : M.IsNonloop e := (not_isLoop_iff heE).mp (h3.not_isLoop h4)
  let X : Set α := T \ {e}
  have hXsub : X ⊆ (M ／ {e}).E := by
    rw [contract_ground]; exact Set.sdiff_subset_sdiff_left hT.1.subset_ground
  have hXcard : X.ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem he, hT.2]
  have hEcard : (M ／ {e}).E.ncard = M.E.ncard - 1 := by
    rw [contract_ground, Set.ncard_sdiff_singleton_of_mem heE]
  have hcompl_card : 2 ≤ ((M ／ {e}).E \ X).ncard := by
    have hsum := ncard_add_ncard_compl (M := M ／ {e}) hXsub
    omega
  have hrkX : (M ／ {e}).rk X = 1 := by
    have hcon_rk := contract_rk_add_rk_eq M {e} X
    have hXU : X ∪ {e} = T := by
      ext x; simp only [X, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hx, _⟩ | rfl) <;> assumption
      · intro hx
        by_cases hxe : x = e
        · exact Or.inr hxe
        · exact Or.inl ⟨hx, hxe⟩
    have hrkT : M.rk T = 2 := by
      have hcirc := isCircuit_rk_add_one hT.1
      have hcard := hT.2
      omega
    have hrke : M.rk {e} = 1 := by
      rw [(indep_singleton.mpr hnl).rk_eq_ncard, Set.ncard_singleton]
    rw [hXU, hrkT, hrke] at hcon_rk
    omega
  have hlam : (M ／ {e}).tutteConn X ≤ 1 := by
    have hadd := tutteConn_add_rank (M := M ／ {e}) X
    have hle : (M ／ {e}).rk ((M ／ {e}).E \ X) ≤ (M ／ {e}).rank := (M ／ {e}).rk_le_rank _
    omega
  exact (hcon X).2 ⟨by omega, hXsub, by omega, hcompl_card, hlam⟩

/-- In a finite `3`-connected matroid `M` with `5 ≤ M.E.ncard`, deleting any element `e` belonging
to a triad `D` destroys `3`-connectivity. -/
theorem not_threeConnected_delete_of_mem_isTriad [M.Finite] (h3 : M.ThreeConnected)
    (h5 : 5 ≤ M.E.ncard) {D : Set α} {e : α} (hD : isTriad M D) (he : e ∈ D) :
    ¬ (M ＼ {e}).ThreeConnected := by
  intro hdel
  have hcon : (M✶ ／ {e}).ThreeConnected := by
    rw [← dual_delete]
    exact hdel.dual
  exact not_threeConnected_contract_of_mem_isTriangle h3.dual
    (by simpa only [dual_ground] using h5)
    ((isTriangle_dual_iff M D).mpr hD) he hcon

private lemma wheelMatroid_mem_isTriangle_sector (n : ℕ) (hn : 3 ≤ n) (e : Fin (2 * n)) :
    ∃ T : Set (Fin (2 * n)), isTriangle (wheelMatroid n hn) T ∧ T ≠ wheelRimSet n ∧ e ∈ T := by
  let i : Fin n := ⟨e.val / 2, by omega⟩
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let a : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let b : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
  let c : Fin (2 * n) := ⟨2 * j.val, by omega⟩
  have hij : i.val ≠ j.val := by
    dsimp [j]
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [show i.val + 1 = n by omega, Nat.mod_self]; omega
  have hab : a ≠ b := fun h ↦ by have := congr_arg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := fun h ↦ hij (by have := congr_arg Fin.val h; dsimp [a, c] at this; omega)
  have hbc : b ≠ c := fun h ↦ by have := congr_arg Fin.val h; dsimp [b, c] at this; omega
  have hC : (wheelMatroid n hn).IsCircuit ({a, b, c} : Set (Fin (2 * n))) := by
    simpa [wheelMatroid_def, a, b, c, j] using
      wheelGraph_cycleMatroid_isCircuit_triangle n hn (Function.Embedding.refl _) i
  have hcard : ({a, b, c} : Set (Fin (2 * n))).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
  have hneRim : ({a, b, c} : Set (Fin (2 * n))) ≠ wheelRimSet n := fun hEq ↦ by
    have haRim : a ∈ wheelRimSet n := hEq ▸ Set.mem_insert a _
    rw [mem_wheelRimSet_iff] at haRim
    dsimp [a] at haRim
    omega
  have heMem : e ∈ ({a, b, c} : Set (Fin (2 * n))) := by
    by_cases heven : e.val % 2 = 0
    · left; ext; dsimp [a, i]; omega
    · right; left; ext; dsimp [b, i]; omega
  exact ⟨{a, b, c}, ⟨hC, hcard⟩, hneRim, heMem⟩

private lemma not_threeConnected_delete_of_selfDual [M.Finite]
    (hdual : M✶.IsIso M)
    (hcon : ∀ x ∈ M.E, ¬ (M ／ {x}).ThreeConnected)
    {e : α} (he : e ∈ M.E) :
    ¬ (M ＼ {e}).ThreeConnected := by
  intro hdel
  obtain ⟨φ⟩ := hdual
  have hcon_dual : (M✶ ／ {e}).ThreeConnected := by
    rw [← dual_delete]; exact hdel.dual
  have he' : e ∈ M✶.E := he
  let y : α := (φ.toEquiv ⟨e, he'⟩).val
  have hyE : y ∈ M.E := (φ.toEquiv ⟨e, he'⟩).property
  have himg : φ.image {e} = {y} := by
    ext z
    simp only [Iso.image, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
      have hae : a = ⟨e, he'⟩ := Subtype.ext ha
      rw [hae]
    · rintro rfl
      exact ⟨φ.toEquiv ⟨e, he'⟩, ⟨⟨e, he'⟩, rfl, rfl⟩, rfl⟩
  have hiso := φ.contract (Set.singleton_subset_iff.mpr he')
  rw [himg] at hiso
  exact hcon y hyE (hiso.threeConnected_iff.mp hcon_dual)

/-- For every `n ≥ 3` and every element `e : Fin (2 * n)`, neither `(wheelMatroid n hn) ＼ {e}` nor
`(wheelMatroid n hn) ／ {e}` is Tutte `3`-connected. -/
theorem wheelMatroid_not_threeConnected_delete_and_contract (n : ℕ) (hn : 3 ≤ n)
    (e : Fin (2 * n)) :
    ¬ ((wheelMatroid n hn) ＼ {e}).ThreeConnected ∧
      ¬ ((wheelMatroid n hn) ／ {e}).ThreeConnected := by
  have h3 := wheelMatroid_threeConnected n hn
  have h5 : 5 ≤ (wheelMatroid n hn).E.ncard := by
    rw [wheelMatroid_ground, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hcon : ∀ x : Fin (2 * n), ¬ ((wheelMatroid n hn) ／ {x}).ThreeConnected := fun x ↦ by
    obtain ⟨T, hT, _, hxT⟩ := wheelMatroid_mem_isTriangle_sector n hn x
    exact not_threeConnected_contract_of_mem_isTriangle h3 h5 hT hxT
  exact ⟨not_threeConnected_delete_of_selfDual (wheelMatroid_dual_isIso n hn)
    (fun x _ ↦ hcon x) (by rw [wheelMatroid_ground]; exact Set.mem_univ e), hcon e⟩

/-- For every `n ≥ 3` and every element `e : Fin (2 * n)`, neither `(whirlMatroid n _) ＼ {e}` nor
`(whirlMatroid n _) ／ {e}` is Tutte `3`-connected. -/
theorem whirlMatroid_not_threeConnected_delete_and_contract (n : ℕ) (hn : 3 ≤ n)
    (e : Fin (2 * n)) :
    ¬ ((whirlMatroid n (by omega)) ＼ {e}).ThreeConnected ∧
      ¬ ((whirlMatroid n (by omega)) ／ {e}).ThreeConnected := by
  have h3 := whirlMatroid_threeConnected n (by omega)
  have h5 : 5 ≤ (whirlMatroid n (by omega)).E.ncard := by
    rw [whirlMatroid_ground, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hcon : ∀ x : Fin (2 * n), ¬ ((whirlMatroid n (by omega)) ／ {x}).ThreeConnected := fun x ↦ by
    obtain ⟨T, hT, hneRim, hxT⟩ := wheelMatroid_mem_isTriangle_sector n hn x
    have hTwhirl : isTriangle (whirlMatroid n (by omega)) T := by
      rw [whirlMatroid_of_three_le hn]
      exact ⟨(wheelMatroid_isCircuitHyperplane_rim n hn).relax_isCircuit_of_ne hT.1 hneRim, hT.2⟩
    exact not_threeConnected_contract_of_mem_isTriangle h3 h5 hTwhirl hxT
  exact ⟨not_threeConnected_delete_of_selfDual (whirlMatroid_dual_isIso n (by omega))
    (fun x _ ↦ hcon x) (by rw [whirlMatroid_ground]; exact Set.mem_univ e), hcon e⟩

end ThreeConnWheelsWhirls

end PaperLib.Matroid
