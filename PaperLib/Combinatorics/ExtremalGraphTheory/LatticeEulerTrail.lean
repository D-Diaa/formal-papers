module

public import PaperLib.Combinatorics.ExtremalGraphTheory.InfiniteEulerTrail

import Mathlib.Tactic.Ring

/-!
# Two-Way Infinite Euler Trails on Integer Lattices

We prove that for every dimension `n ≥ 1`, the `n`-dimensional integer lattice graph
`SimpleGraph.intLatticeGraph n` on `Fin n → ℤ` admits a two-way infinite Euler trail.

For `n = 1` this is the identity walk `k ↦ fun _ ↦ k` established in `InfiniteEulerTrail.lean`.
For `n ≥ 2`, we remove the coordinate-`0` axis backbone `b(m) = (m, 0, …, 0)` to obtain the
residual graph `resGraph n hn`. Every vertex of `resGraph n hn` has even degree (by point
reflection `u ↦ 2v - u` preserving the residual neighborhood of `v`), and deleting any finite set
of edges leaves a single infinite exterior component (every point outside an `L∞`-box around the
deleted edges reaches a common exterior basepoint). Given an enumeration of all candidate edges,
we inductively attach pairwise edge-disjoint closed trails `W_s` at strictly increasing backbone
anchors `b(m_s)` covering each residual edge while keeping every remaining non-isolated component
infinite (by splicing closed trails across any finite components created at each step via a parity
return lemma). Finally, `exists_isTwoWayInfiniteEulerTrail_of_backbone_walks` combines the
backbone and the closed trails into a two-way infinite Euler trail of `intLatticeGraph n`.

## Main declarations

- `SimpleGraph.intLatticeGraph_exists_isTwoWayInfiniteEulerTrail`: for every `n ≥ 1`,
  `SimpleGraph.intLatticeGraph n` admits a two-way infinite Euler trail.
- `SimpleGraph.intLatticeGraph_exists_isTwoWayInfiniteEulerTrail_iff`:
  `SimpleGraph.intLatticeGraph n` admits a two-way infinite Euler trail if and only if `1 ≤ n`.
-/

public section

namespace SimpleGraph

/-! ### Residual lattice graph and local finiteness -/

private lemma even_card_of_fpf_involution {α : Type*} (S : Finset α) (σ : α → α)
    (hmem : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x ∈ S, σ (σ x) = x) (hfpf : ∀ x ∈ S, σ x ≠ x) :
    Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hcard]; exact Even.zero
    · let y := σ x
      have hy : y ∈ S := hmem x hx
      have hxy : y ≠ x := hfpf x hx
      let S' := (S.erase x).erase y
      have hy_mem_erase : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
      have hcard_S' : S'.card + 2 = k := by
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hy_mem_erase
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hsub : ∀ z ∈ S', z ∈ S := fun z hz ↦ by
        simp only [S', Finset.mem_erase] at hz
        exact hz.2.2
      have hmem' : ∀ z ∈ S', σ z ∈ S' := by
        intro z hz
        have hzS : z ∈ S := hsub z hz
        simp only [S', Finset.mem_erase] at hz ⊢
        refine ⟨?_, ?_, hmem z hzS⟩
        · intro h
          have : σ (σ z) = σ y := congrArg σ h
          rw [hinv z hzS, hinv x hx] at this
          exact hz.2.1 this
        · intro h
          have : σ (σ z) = σ x := congrArg σ h
          rw [hinv z hzS] at this
          exact hz.1 this
      have hev : Even S'.card :=
        ih S'.card (by omega) S' hmem' (fun z hz ↦ hinv z (hsub z hz))
          (fun z hz ↦ hfpf z (hsub z hz)) rfl
      rw [← hcard_S']
      exact hev.add (by decide)

@[instance_reducible]
private noncomputable def fintypeNeighborSetOfLe {n : ℕ} (H' : SimpleGraph (Fin n → ℤ))
    (hle : H' ≤ intLatticeGraph n) (v : Fin n → ℤ) :
    Fintype (H'.neighborSet v) :=
  Fintype.ofFinset (@Finset.filter _ (fun u ↦ H'.Adj v u) (Classical.decPred _)
      (intLatticeNeighbors v))
    fun u ↦ by
      simp only [Finset.mem_filter, mem_neighborSet, mem_intLatticeNeighbors]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hle h, h⟩⟩

private def bVec (n : ℕ) (hn : n ≥ 2) (m : ℤ) : Fin n → ℤ :=
  fun i ↦ if i = ⟨0, by omega⟩ then m else 0

private def bEdge (n : ℕ) (hn : n ≥ 2) (m : ℤ) : Sym2 (Fin n → ℤ) :=
  s(bVec n hn m, bVec n hn (m + 1))

private lemma bVec_injective {n : ℕ} (hn : n ≥ 2) : Function.Injective (bVec n hn) := by
  intro a b h
  have := congrFun h ⟨0, by omega⟩
  simpa [bVec] using this

private lemma bVec_adj {n : ℕ} (hn : n ≥ 2) (m : ℤ) :
    (intLatticeGraph n).Adj (bVec n hn m) (bVec n hn (m + 1)) := by
  rw [intLatticeGraph_adj, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · simp [bVec]
  · intro i _ hi
    simp [bVec, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private def resGraph (n : ℕ) (hn : n ≥ 2) : SimpleGraph (Fin n → ℤ) :=
  (intLatticeGraph n).deleteEdges (Set.range (bEdge n hn))

private lemma resGraph_adj (n : ℕ) (hn : n ≥ 2) (u v : Fin n → ℤ) :
    (resGraph n hn).Adj u v ↔ (intLatticeGraph n).Adj u v ∧ s(u, v) ∉ Set.range (bEdge n hn) :=
  deleteEdges_adj

private lemma resGraph_le {n : ℕ} (hn : n ≥ 2) : resGraph n hn ≤ intLatticeGraph n :=
  fun _ _ h ↦ (deleteEdges_adj.mp h).1

private def resSubgraph (n : ℕ) (hn : n ≥ 2) (S : Set (Sym2 (Fin n → ℤ))) :
    SimpleGraph (Fin n → ℤ) :=
  (resGraph n hn).deleteEdges S

private lemma resSubgraph_adj (n : ℕ) (hn : n ≥ 2) (S : Set (Sym2 (Fin n → ℤ)))
    (u v : Fin n → ℤ) :
    (resSubgraph n hn S).Adj u v ↔ (resGraph n hn).Adj u v ∧ s(u, v) ∉ S :=
  deleteEdges_adj

private lemma resSubgraph_deleteEdges (n : ℕ) (hn : n ≥ 2) (S T : Set (Sym2 (Fin n → ℤ))) :
    (resSubgraph n hn S).deleteEdges T = resSubgraph n hn (S ∪ T) :=
  deleteEdges_deleteEdges S T

private lemma resSubgraph_le {n : ℕ} (hn : n ≥ 2) (S : Set (Sym2 (Fin n → ℤ))) :
    resSubgraph n hn S ≤ intLatticeGraph n :=
  fun _ _ h ↦ resGraph_le hn (deleteEdges_adj.mp h).1

private noncomputable instance instFintypeResSubgraphNeighborSet {n : ℕ} (hn : n ≥ 2)
    (S : Set (Sym2 (Fin n → ℤ))) (z : Fin n → ℤ) :
    Fintype ((resSubgraph n hn S).neighborSet z) :=
  fintypeNeighborSetOfLe (resSubgraph n hn S) (resSubgraph_le hn S) z

private noncomputable instance instFintypeResGraphNeighborSet {n : ℕ} (hn : n ≥ 2)
    (z : Fin n → ℤ) :
    Fintype ((resGraph n hn).neighborSet z) :=
  fintypeNeighborSetOfLe (resGraph n hn) (resGraph_le hn) z

private lemma adj_two_mul_sub {n : ℕ} (v u : Fin n → ℤ) :
    (intLatticeGraph n).Adj v (2 * v - u) ↔ (intLatticeGraph n).Adj v u := by
  rw [intLatticeGraph_adj, intLatticeGraph_adj]
  have hsum : ∑ i : Fin n, |v i - (2 * v i - u i)| = ∑ i : Fin n, |v i - u i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : v i - (2 * v i - u i) = -(v i - u i) := by ring
    rw [this, abs_neg]
  exact Eq.to_iff (congrArg (· = 1) hsum)

private lemma bEdge_two_mul_sub {n : ℕ} (hn : n ≥ 2) (v u : Fin n → ℤ)
    (h : s(v, 2 * v - u) ∈ Set.range (bEdge n hn)) :
    s(v, u) ∈ Set.range (bEdge n hn) := by
  rcases h with ⟨m, hm⟩
  have hm' : s(v, 2 * v - u) = s(bVec n hn m, bVec n hn (m + 1)) := hm.symm
  rw [Sym2.eq_iff] at hm'
  rcases hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨m - 1, ?_⟩
    symm
    rw [bEdge, Sym2.eq_iff]
    right
    refine ⟨by simpa [sub_add_cancel] using h1, ?_⟩
    ext i
    have hv : v i = bVec n hn m i := congrFun h1 i
    have h2v : 2 * v i - u i = bVec n hn (m + 1) i := congrFun h2 i
    simp only [bVec] at hv h2v ⊢
    split_ifs with hi
    · simp_all; omega
    · simp_all
  · refine ⟨m + 1, ?_⟩
    symm
    rw [bEdge, Sym2.eq_iff]
    left
    refine ⟨h1, ?_⟩
    ext i
    have hv : v i = bVec n hn (m + 1) i := congrFun h1 i
    have h2v : 2 * v i - u i = bVec n hn m i := congrFun h2 i
    simp only [bVec] at hv h2v ⊢
    split_ifs with hi
    · simp_all; omega
    · simp_all

private lemma resGraph_even_degree {n : ℕ} (hn : n ≥ 2) (v : Fin n → ℤ) :
    Even ((resGraph n hn).degree v) := by
  rw [← card_neighborFinset_eq_degree]
  refine even_card_of_fpf_involution ((resGraph n hn).neighborFinset v) (fun u ↦ 2 * v - u)
    ?_ ?_ ?_
  · intro u hu
    rw [mem_neighborFinset, resGraph_adj] at hu ⊢
    exact ⟨(adj_two_mul_sub v u).mpr hu.1, fun hmem ↦ hu.2 (bEdge_two_mul_sub hn v u hmem)⟩
  · intro u _
    ext i
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, sub_sub_cancel]
  · intro u hu heq
    rw [mem_neighborFinset] at hu
    have hv_eq_u : v = u := by
      ext i
      have ci := congrFun heq i
      dsimp at ci
      omega
    exact (resGraph n hn).ne_of_adj hu hv_eq_u

/-! ### Coordinate walks and exterior box connectivity -/

private lemma update_adj_lattice {n : ℕ} (x : Fin n → ℤ) (k : Fin n) (z : ℤ) :
    (intLatticeGraph n).Adj (Function.update x k z) (Function.update x k (z + 1)) := by
  rw [intLatticeGraph_adj, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [Function.update_of_ne hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma update_adj_resGraph {n : ℕ} (hn : n ≥ 2) (x : Fin n → ℤ) (k : Fin n) (z : ℤ)
    (hcond : k ≠ ⟨0, by omega⟩ ∨ x ⟨1, by omega⟩ ≠ 0) :
    (resGraph n hn).Adj (Function.update x k z) (Function.update x k (z + 1)) := by
  rw [resGraph_adj]
  refine ⟨update_adj_lattice x k z, ?_⟩
  rintro ⟨m, hm⟩
  have hm' : s(Function.update x k z, Function.update x k (z + 1)) =
      s(bVec n hn m, bVec n hn (m + 1)) := hm.symm
  rw [Sym2.eq_iff] at hm'
  let i1 : Fin n := ⟨1, by omega⟩
  have hi10 : i1 ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
  rcases hcond with hk | hx1
  · rcases hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have c1 := congrFun h1 k
      have c2 := congrFun h2 k
      simp only [Function.update_self, bVec, hk, ↓reduceIte] at c1 c2
      omega
    · have c1 := congrFun h1 k
      have c2 := congrFun h2 k
      simp only [Function.update_self, bVec, hk, ↓reduceIte] at c1 c2
      omega
  · rcases eq_or_ne i1 k with rfl | hki1
    · rcases hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have c1 := congrFun h1 i1; have c2 := congrFun h2 i1
        simp only [Function.update_self, bVec, hi10, ↓reduceIte] at c1 c2; omega
      · have c1 := congrFun h1 i1; have c2 := congrFun h2 i1
        simp only [Function.update_self, bVec, hi10, ↓reduceIte] at c1 c2; omega
    · rcases hm' with ⟨h1, _⟩ | ⟨h1, _⟩
      · have c1 := congrFun h1 i1
        simp only [Function.update_of_ne hki1, bVec, hi10, ↓reduceIte] at c1
        exact hx1 c1
      · have c1 := congrFun h1 i1
        simp only [Function.update_of_ne hki1, bVec, hi10, ↓reduceIte] at c1
        exact hx1 c1

private def edgeBound {n : ℕ} (e : Sym2 (Fin n → ℤ)) : ℕ :=
  Sym2.lift ⟨fun u v ↦ (∑ i, (u i).natAbs) + (∑ i, (v i).natAbs),
    fun _ _ ↦ by simp only [add_comm]⟩ e

private def finsetBound {n : ℕ} (F : Finset (Sym2 (Fin n → ℤ))) : ℕ :=
  ∑ e ∈ F, edgeBound e

private lemma not_mem_finset_of_outside_bound {n : ℕ} (F : Finset (Sym2 (Fin n → ℤ)))
    (u v : Fin n → ℤ) (h : ∃ j : Fin n, (u j).natAbs > finsetBound F) :
    s(u, v) ∉ F := by
  intro hmem
  rcases h with ⟨j, hj⟩
  have h1 : (u j).natAbs ≤ ∑ i : Fin n, (u i).natAbs :=
    Finset.single_le_sum (f := fun i ↦ (u i).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  have h2 : edgeBound s(u, v) ≤ finsetBound F :=
    Finset.single_le_sum (f := edgeBound) (fun _ _ ↦ Nat.zero_le _) hmem
  dsimp [edgeBound] at h2
  omega

private lemma update_adj_resGraph_delete {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ)))
    (x : Fin n → ℤ) (k : Fin n) (z : ℤ)
    (hcond : k ≠ ⟨0, by omega⟩ ∨ x ⟨1, by omega⟩ ≠ 0)
    (hout : ∃ j : Fin n, j ≠ k ∧ (x j).natAbs > finsetBound F) :
    ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Adj
      (Function.update x k z) (Function.update x k (z + 1)) := by
  rw [deleteEdges_adj]
  refine ⟨update_adj_resGraph hn x k z hcond, ?_⟩
  rcases hout with ⟨j, hjk, hj⟩
  apply not_mem_finset_of_outside_bound F
  exact ⟨j, by rwa [Function.update_of_ne hjk]⟩

private lemma reachable_update_coord {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ)))
    (x : Fin n → ℤ) (k : Fin n)
    (hcond : k ≠ ⟨0, by omega⟩ ∨ x ⟨1, by omega⟩ ≠ 0)
    (hout : ∃ j : Fin n, j ≠ k ∧ (x j).natAbs > finsetBound F)
    (a b : ℤ) :
    ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable
      (Function.update x k a) (Function.update x k b) := by
  have hstep : ∀ (z : ℤ) (d : ℕ),
      ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable
        (Function.update x k z) (Function.update x k (z + d)) := by
    intro z d
    induction d with
    | zero => simp only [CharP.cast_eq_zero, add_zero, Reachable.rfl]
    | succ d ih =>
      refine ih.trans ?_
      have : z + ↑(d + 1) = (z + ↑d) + 1 := by push_cast; ring
      rw [this]
      exact (update_adj_resGraph_delete hn F x k (z + d) hcond hout).reachable
  rcases le_total a b with hab | hba
  · lift (b - a) to ℕ using sub_nonneg.mpr hab with d hd
    have hb : b = a + d := by omega
    rw [hb]
    exact hstep a d
  · lift (a - b) to ℕ using sub_nonneg.mpr hba with d hd
    have ha : a = b + d := by omega
    rw [ha]
    exact (hstep b d).symm

private def extBasePt (n : ℕ) (hn : n ≥ 2) (M : ℕ) : Fin n → ℤ :=
  Function.update (0 : Fin n → ℤ) ⟨1, by omega⟩ ((M : ℤ) + 1)

private lemma reachable_to_extBasePt_of_i1_eq {n : ℕ} (hn : n ≥ 2)
    (F : Finset (Sym2 (Fin n → ℤ))) (x : Fin n → ℤ)
    (hx1 : x ⟨1, by omega⟩ = (finsetBound F : ℤ) + 1) :
    ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable
      x (extBasePt n hn (finsetBound F)) := by
  let i1 : Fin n := ⟨1, by omega⟩
  let G' := (resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))
  let P : Finset (Fin n) → (Fin n → ℤ) → Prop := fun S y ↦
    y i1 = (finsetBound F : ℤ) + 1 ∧ G'.Reachable x y ∧ ∀ i ∈ S, i ≠ i1 → y i = 0
  have hstep : ∀ S : Finset (Fin n), ∃ y, P S y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨x, hx1, Reachable.rfl, fun _ hi ↦
        absurd hi (by simp only [Finset.notMem_empty, not_false_eq_true])⟩
    | insert a s _ ih =>
      rcases ih with ⟨y, hy1, hyreach, hys⟩
      rcases eq_or_ne a i1 with rfl | hai1
      · exact ⟨y, hy1, hyreach, fun i hi hne ↦
          hys i (Finset.mem_of_mem_insert_of_ne hi hne) hne⟩
      · let y' := Function.update y a 0
        have hy'1 : y' i1 = (finsetBound F : ℤ) + 1 := by
          simp only [y', Function.update_of_ne (Ne.symm hai1), hy1]
        have hcond : a ≠ ⟨0, by omega⟩ ∨ y i1 ≠ 0 := Or.inr (by rw [hy1]; omega)
        have hout : ∃ j : Fin n, j ≠ a ∧ (y j).natAbs > finsetBound F :=
          ⟨i1, Ne.symm hai1, by rw [hy1]; omega⟩
        have hreach' : G'.Reachable y y' := by
          simpa [y', Function.update_eq_self] using
            reachable_update_coord hn F y a hcond hout (y a) 0
        refine ⟨y', hy'1, hyreach.trans hreach', fun i hi hne ↦ ?_⟩
        rcases eq_or_ne i a with rfl | hia
        · exact Function.update_self i 0 y
        · dsimp only [y']
          rw [Function.update_of_ne hia]
          exact hys i ((Finset.mem_insert.mp hi).resolve_left hia) hne
  rcases hstep Finset.univ with ⟨y, hy1, hyreach, hyall⟩
  have hy_eq : y = extBasePt n hn (finsetBound F) := by
    ext i
    rcases eq_or_ne i i1 with rfl | hne
    · rw [hy1]; simp only [extBasePt, Function.update_self, i1]
    · rw [hyall i (Finset.mem_univ i) hne, extBasePt, Function.update_of_ne hne]; rfl
  simpa [hy_eq] using hyreach

private lemma reachable_to_extBasePt_of_other_outside {n : ℕ} (hn : n ≥ 2)
    (F : Finset (Sym2 (Fin n → ℤ))) (x : Fin n → ℤ) (j : Fin n) (hj1 : j ≠ ⟨1, by omega⟩)
    (hj : (x j).natAbs > finsetBound F) :
    ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable
      x (extBasePt n hn (finsetBound F)) := by
  let i1 : Fin n := ⟨1, by omega⟩
  have hi10 : i1 ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
  let x' := Function.update x i1 ((finsetBound F : ℤ) + 1)
  have hreach1 : ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable x x' := by
    simpa [x', Function.update_eq_self] using
      reachable_update_coord hn F x i1 (Or.inl hi10) ⟨j, hj1, hj⟩ (x i1) ((finsetBound F : ℤ) + 1)
  exact hreach1.trans (reachable_to_extBasePt_of_i1_eq hn F x' (Function.update_self _ _ _))

private lemma reachable_to_extBasePt {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ)))
    (x : Fin n → ℤ) (hout : ∃ j : Fin n, (x j).natAbs > finsetBound F) :
    ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable
      x (extBasePt n hn (finsetBound F)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  rcases hout with ⟨j, hj⟩
  by_cases hj1 : j = i1
  · have hj_i1 : (x i1).natAbs > finsetBound F := hj1 ▸ hj
    let x' := Function.update x i0 ((finsetBound F : ℤ) + 1)
    have hcond : i0 ≠ ⟨0, by omega⟩ ∨ x (⟨1, by omega⟩ : Fin n) ≠ 0 := Or.inr fun hx1_zero ↦ by
      dsimp only [i1] at hj_i1
      rw [hx1_zero] at hj_i1
      simp only [Int.natAbs_zero, gt_iff_lt, not_lt_zero] at hj_i1
    have hreach1 : ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable x x' := by
      simpa [x', Function.update_eq_self] using
        reachable_update_coord hn F x i0 hcond ⟨i1, hi01.symm, hj_i1⟩ (x i0)
          ((finsetBound F : ℤ) + 1)
    have hx'0 : (x' i0).natAbs > finsetBound F := by
      simp only [x', Function.update_self]; omega
    exact hreach1.trans (reachable_to_extBasePt_of_other_outside hn F x' i0 hi01 hx'0)
  · exact reachable_to_extBasePt_of_other_outside hn F x j hj1 hj

private lemma finite_closed_box {n : ℕ} (M : ℕ) :
    Set.Finite {z : Fin n → ℤ | ∀ i : Fin n, (z i).natAbs ≤ M} := by
  let B : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  refine Set.Finite.subset B.finite_toSet fun z hz ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hi := hz i
  rw [Finset.mem_Icc]
  omega

private lemma infinite_ext_component {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ)))
    (x : Fin n → ℤ) (hout : ∃ j : Fin n, (x j).natAbs > finsetBound F) :
    Set.Infinite {z : Fin n → ℤ |
      ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable x z} := by
  let G' := (resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))
  have hbase : G'.Reachable x (extBasePt n hn (finsetBound F)) :=
    reachable_to_extBasePt hn F x hout
  let f : ℕ → Fin n → ℤ := fun t ↦ extBasePt n hn (finsetBound F + t)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have c := congrFun hab ⟨1, by omega⟩
    simp only [f, extBasePt, Function.update_self] at c
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun t ↦ ?_
  simp only [Set.mem_ofPred_eq]
  have hout_t : ∃ j : Fin n, (f t j).natAbs > finsetBound F :=
    ⟨⟨1, by omega⟩, by simp only [f, extBasePt, Function.update_self]; omega⟩
  exact hbase.trans (reachable_to_extBasePt hn F (f t) hout_t).symm

private lemma reachable_of_both_infinite {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ)))
    (u v : Fin n → ℤ)
    (hu : Set.Infinite {z |
      ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable u z})
    (hv : Set.Infinite {z |
      ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable v z}) :
    ((resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))).Reachable u v := by
  let G' := (resGraph n hn).deleteEdges (F : Set (Sym2 (Fin n → ℤ)))
  have hex : ∀ w : Fin n → ℤ, Set.Infinite {z | G'.Reachable w z} →
      ∃ z, G'.Reachable w z ∧ ∃ j : Fin n, (z j).natAbs > finsetBound F := by
    intro w hw
    have hnot_sub : ¬({z | G'.Reachable w z} ⊆
        {z : Fin n → ℤ | ∀ i, (z i).natAbs ≤ finsetBound F}) :=
      fun hsub ↦ hw (Set.Finite.subset (finite_closed_box (finsetBound F)) hsub)
    rcases Set.not_subset.mp hnot_sub with ⟨z, hreach, hnotin⟩
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hreach hnotin
    exact ⟨z, hreach, hnotin⟩
  rcases hex u hu with ⟨x, hux, hxout⟩
  rcases hex v hv with ⟨y, hvy, hyout⟩
  exact hux.trans ((reachable_to_extBasePt hn F x hxout).trans
    ((reachable_to_extBasePt hn F y hyout).symm.trans hvy.symm))

private lemma resGraph_connected {n : ℕ} (hn : n ≥ 2) (u v : Fin n → ℤ) :
    (resGraph n hn).Reachable u v := by
  let F0 : Finset (Sym2 (Fin n → ℤ)) := ∅
  have heq : (resGraph n hn).deleteEdges (F0 : Set (Sym2 (Fin n → ℤ))) = resGraph n hn := by
    simp only [Finset.coe_empty, Set.empty_subset, deleteEdges_of_subset_diagSet, F0]
  let i1 : Fin n := ⟨1, by omega⟩
  have hi10 : i1 ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
  have hout1 : ∀ w : Fin n → ℤ, ∃ k, (Function.update w i1 1 k).natAbs > finsetBound F0 :=
    fun _ ↦ ⟨i1, by
      simp only [Function.update_self, isUnit_one, Int.natAbs_of_isUnit, finsetBound,
        Finset.sum_empty, gt_iff_lt, Order.lt_one_iff, F0]⟩
  have hstep : ∀ w : Fin n → ℤ, (resGraph n hn).Reachable w (Function.update w i1 1) := by
    intro w
    have hw : (resGraph n hn).Adj w (Function.update w i1 (w i1 + 1)) := by
      simpa [Function.update_eq_self] using update_adj_resGraph hn w i1 (w i1) (Or.inl hi10)
    have hout : ∃ j : Fin n, (Function.update w i1 (w i1 + 1) j).natAbs > finsetBound F0 ∨
        (Function.update w i1 (w i1 - 1) j).natAbs > finsetBound F0 := by
      refine ⟨i1, ?_⟩
      simp only [Function.update_self, finsetBound, F0, Finset.sum_empty]
      omega
    rcases hout with ⟨j, hj1 | hj2⟩
    · have hreachF0 := (reachable_to_extBasePt hn F0 (Function.update w i1 (w i1 + 1))
        ⟨j, hj1⟩).trans (reachable_to_extBasePt hn F0 (Function.update w i1 1) (hout1 w)).symm
      rw [heq] at hreachF0
      exact hw.reachable.trans hreachF0
    · have hw' : (resGraph n hn).Adj (Function.update w i1 (w i1 - 1)) w := by
        simpa [sub_add_cancel, Function.update_eq_self] using
          update_adj_resGraph hn w i1 (w i1 - 1) (Or.inl hi10)
      have hreachF0 := (reachable_to_extBasePt hn F0 (Function.update w i1 (w i1 - 1))
        ⟨j, hj2⟩).trans (reachable_to_extBasePt hn F0 (Function.update w i1 1) (hout1 w)).symm
      rw [heq] at hreachF0
      exact hw'.symm.reachable.trans hreachF0
  have hmid : ((resGraph n hn).deleteEdges (F0 : Set (Sym2 (Fin n → ℤ)))).Reachable
      (Function.update u i1 1) (Function.update v i1 1) :=
    (reachable_to_extBasePt hn F0 _ (hout1 u)).trans (reachable_to_extBasePt hn F0 _ (hout1 v)).symm
  rw [heq] at hmid
  exact (hstep u).trans (hmid.trans (hstep v).symm)

/-! ### Degree parity and closing open trails -/

private lemma even_degree_delete_single_edge {n : ℕ} (hn : n ≥ 2)
    (S : Set (Sym2 (Fin n → ℤ))) (a c : Fin n → ℤ) (hadj : (resSubgraph n hn S).Adj a c)
    (z : Fin n → ℤ) :
    Even ((resSubgraph n hn (S ∪ {s(a, c)})).degree z) ↔
      (Even ((resSubgraph n hn S).degree z) ↔ (z = a ↔ z = c)) := by
  have hac : a ≠ c := (resSubgraph n hn S).ne_of_adj hadj
  by_cases hza : z = a
  · subst hza
    have hfin : (resSubgraph n hn (S ∪ {s(z, c)})).neighborFinset z =
        ((resSubgraph n hn S).neighborFinset z).erase c := by
      ext w
      rw [mem_neighborFinset, resSubgraph_adj, Finset.mem_erase, mem_neighborFinset,
        resSubgraph_adj]
      constructor
      · rintro ⟨hw, hne⟩
        refine ⟨?_, hw, fun hS ↦ hne (Or.inl hS)⟩
        intro hwc; apply hne; right; simp only [hwc, Set.mem_singleton_iff]
      · rintro ⟨hwc, hw, hnotS⟩
        refine ⟨hw, ?_⟩
        rintro (hS | hsing)
        · exact hnotS hS
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hsing
          rcases hsing with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hwc rfl
          · exact hac h1
    have hc_mem : c ∈ (resSubgraph n hn S).neighborFinset z :=
      (mem_neighborFinset _ z c).mpr hadj
    have hcard : (resSubgraph n hn (S ∪ {s(z, c)})).degree z + 1 =
        (resSubgraph n hn S).degree z := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hfin]
      exact Finset.card_erase_add_one hc_mem
    rw [← hcard, Nat.even_add_one]
    simp only [Nat.not_even_iff_odd, hac, iff_false, not_true_eq_false, Nat.not_odd_iff_even]
  · by_cases hzc : z = c
    · subst hzc
      have hfin : (resSubgraph n hn (S ∪ {s(a, z)})).neighborFinset z =
          ((resSubgraph n hn S).neighborFinset z).erase a := by
        ext w
        rw [mem_neighborFinset, resSubgraph_adj, Finset.mem_erase, mem_neighborFinset,
          resSubgraph_adj]
        constructor
        · rintro ⟨hw, hne⟩
          refine ⟨?_, hw, fun hS ↦ hne (Or.inl hS)⟩
          intro hwa; apply hne; right
          simp only [hwa, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk, or_true]
        · rintro ⟨hwa, hw, hnotS⟩
          refine ⟨hw, ?_⟩
          rintro (hS | hsing)
          · exact hnotS hS
          · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hsing
            rcases hsing with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact hac h1.symm
            · exact hwa rfl
      have ha_mem : a ∈ (resSubgraph n hn S).neighborFinset z :=
        (mem_neighborFinset _ z a).mpr hadj.symm
      have hcard : (resSubgraph n hn (S ∪ {s(a, z)})).degree z + 1 =
          (resSubgraph n hn S).degree z := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hfin]
        exact Finset.card_erase_add_one ha_mem
      rw [← hcard, Nat.even_add_one]
      simp only [Nat.not_even_iff_odd, hac.symm, iff_true, iff_false, Nat.not_odd_iff_even]
    · have hfin : (resSubgraph n hn (S ∪ {s(a, c)})).neighborFinset z =
          (resSubgraph n hn S).neighborFinset z := by
        ext w
        rw [mem_neighborFinset, resSubgraph_adj, mem_neighborFinset, resSubgraph_adj]
        constructor
        · rintro ⟨hw, hne⟩
          exact ⟨hw, fun hS ↦ hne (Or.inl hS)⟩
        · rintro ⟨hw, hnotS⟩
          refine ⟨hw, ?_⟩
          rintro (hS | hsing)
          · exact hnotS hS
          · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hsing
            rcases hsing with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hza h1
            · exact hzc h1
      have hcard : (resSubgraph n hn (S ∪ {s(a, c)})).degree z =
          (resSubgraph n hn S).degree z := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hfin]
      rw [hcard]
      simp only [hza, hzc, iff_true]

private lemma iff_chain_helper (E0 E1 E2 A C B : Prop)
    (h1 : E2 ↔ (E1 ↔ (A ↔ C))) (h2 : E1 ↔ (E0 ↔ (C ↔ B))) :
    E2 ↔ (E0 ↔ (A ↔ B)) := by
  by_cases hE0 : E0 <;> by_cases hA : A <;> by_cases hC : C <;> by_cases hB : B <;> simp_all

private lemma even_degree_delete_trail {n : ℕ} (hn : n ≥ 2) (S : Set (Sym2 (Fin n → ℤ)))
    {a b : Fin n → ℤ} (W : (resSubgraph n hn S).Walk a b) (hW : W.IsTrail) (z : Fin n → ℤ) :
    Even ((resSubgraph n hn (S ∪ {e | e ∈ W.edges})).degree z) ↔
      (Even ((resSubgraph n hn S).degree z) ↔ (z = a ↔ z = b)) := by
  induction W with
  | @nil u =>
    have hS : S ∪ {e | e ∈ (Walk.nil : (resSubgraph n hn S).Walk u u).edges} = S := by
      simp only [Walk.edges_nil, List.not_mem_nil, Set.ofPred_false, Set.union_empty]
    rw [hS]
    simp only [iff_true]
  | @cons a c b hadj P ih =>
    have hP_trail : P.IsTrail := hW.of_cons
    have hnot_mem : s(a, c) ∉ P.edges := by
      have hnodup := hW.edges_nodup
      simp only [Walk.edges_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    have hadj1 : (resSubgraph n hn (S ∪ {e | e ∈ P.edges})).Adj a c := by
      rw [resSubgraph_adj] at hadj ⊢
      refine ⟨hadj.1, ?_⟩
      rw [Set.mem_union, Set.mem_ofPred_eq]
      rintro (hS | hP)
      · exact hadj.2 hS
      · exact hnot_mem hP
    have hstep1 := even_degree_delete_single_edge hn (S ∪ {e | e ∈ P.edges}) a c hadj1 z
    have hset_eq : (S ∪ {e | e ∈ P.edges}) ∪ {s(a, c)} =
        S ∪ {e | e ∈ (Walk.cons hadj P).edges} := by
      ext e
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Walk.edges_cons,
        List.mem_cons]
      constructor
      · rintro ((hS | hP) | hac)
        · exact Or.inl hS
        · exact Or.inr (Or.inr hP)
        · exact Or.inr (Or.inl hac)
      · rintro (hS | (hac | hP))
        · exact Or.inl (Or.inl hS)
        · exact Or.inr hac
        · exact Or.inl (Or.inr hP)
    rw [hset_eq] at hstep1
    exact iff_chain_helper _ _ _ _ _ _ hstep1 (ih hP_trail)

private def AllEvenRes {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ))) : Prop :=
  ∀ z : Fin n → ℤ, Even ((resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).degree z)

private lemma magic_return_lemma {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ)))
    (heven : AllEvenRes hn F) {a b : Fin n → ℤ} (hab : a ≠ b)
    (P : (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Walk a b) (hP : P.IsTrail) :
    ((resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).deleteEdges {e | e ∈ P.edges}).Reachable
      b a := by
  let S2 : Set (Sym2 (Fin n → ℤ)) := (F : Set (Sym2 (Fin n → ℤ))) ∪ {e | e ∈ P.edges}
  rw [resSubgraph_deleteEdges]
  let F2 : Finset (Sym2 (Fin n → ℤ)) := F ∪ P.edges.toFinset
  have hS2_eq : S2 = (F2 : Set (Sym2 (Fin n → ℤ))) := by
    ext e
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, Finset.coe_union,
      List.coe_toFinset, S2, F2]
  by_contra hnot_reach
  change ¬(resSubgraph n hn S2).Reachable b a at hnot_reach
  have hparity : ∀ z : Fin n → ℤ,
      Even ((resSubgraph n hn S2).degree z) ↔ (z = a ↔ z = b) := by
    intro z
    have h1 := even_degree_delete_trail hn (F : Set (Sym2 (Fin n → ℤ))) P hP z
    have h2 := heven z
    change Even ((resSubgraph n hn S2).degree z) ↔ _ at h1
    tauto
  have ha_inf : Set.Infinite {z | (resSubgraph n hn S2).Reachable a z} := by
    refine infinite_reachable_of_unique_odd_degree (resSubgraph n hn S2) a ?_ ?_
    · rw [hparity a]
      simp only [hab, iff_false, not_true_eq_false, not_false_eq_true]
    · intro z hreach hza
      have hzb : z ≠ b := fun h ↦ hnot_reach (h ▸ hreach.symm)
      rw [hparity z]
      simp only [hza, hzb]
  have hb_inf : Set.Infinite {z | (resSubgraph n hn S2).Reachable b z} := by
    refine infinite_reachable_of_unique_odd_degree (resSubgraph n hn S2) b ?_ ?_
    · rw [hparity b]
      simp only [Ne.symm hab, iff_true, not_false_eq_true]
    · intro z hreach hzb
      have hza : z ≠ a := fun h ↦ hnot_reach (h ▸ hreach)
      rw [hparity z]
      simp only [hza, hzb]
  rw [hS2_eq] at ha_inf hb_inf hnot_reach
  exact hnot_reach (reachable_of_both_infinite hn F2 b a hb_inf ha_inf)

private lemma complete_open_trail_to_closed {n : ℕ} (hn : n ≥ 2)
    (F : Finset (Sym2 (Fin n → ℤ))) (heven : AllEvenRes hn F) {a b : Fin n → ℤ}
    (P : (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Walk a b) (hP : P.IsTrail) :
    ∃ W : (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Walk a a,
      W.IsTrail ∧ ∀ e ∈ P.edges, e ∈ W.edges := by
  let G1 := resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨P, hP, fun _ h ↦ h⟩
  · have hreach := magic_return_lemma hn F heven hab P hP
    rcases hreach.exists_isPath with ⟨Q, hQpath⟩
    let Q1 : G1.Walk b a := Q.mapLe fun _ _ h ↦ (deleteEdges_adj.mp h).1
    have hQ1_edges : Q1.edges = Q.edges := Walk.edges_mapLe_eq_edges _ Q
    refine ⟨P.append Q1, ?_, ?_⟩
    · rw [Walk.isTrail_def, Walk.edges_append, hQ1_edges]
      refine List.nodup_append.mpr ⟨hP.edges_nodup, hQpath.isTrail.edges_nodup, ?_⟩
      intro e1 he1 e2 he2 heq
      subst heq
      have hmem_sub := Q.edges_subset_edgeSet he2
      rw [edgeSet_deleteEdges, Set.mem_sdiff] at hmem_sub
      exact hmem_sub.2 he1
    · intro e he
      rw [Walk.edges_append, List.mem_append]
      exact Or.inl he

private lemma exists_closed_trail_covering_edge {n : ℕ} (hn : n ≥ 2)
    (F : Finset (Sym2 (Fin n → ℤ))) (heven : AllEvenRes hn F) (v x y : Fin n → ℤ)
    (hadj : (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Adj x y)
    (hreach : (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Reachable v x) :
    ∃ W : (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Walk v v,
      W.IsTrail ∧ s(x, y) ∈ W.edges := by
  let G1 := resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))
  rcases hreach.exists_isPath with ⟨P, hPpath⟩
  by_cases hmem : s(x, y) ∈ P.edges
  · rcases complete_open_trail_to_closed hn F heven P hPpath.isTrail with ⟨W, hWtrail, hsub⟩
    exact ⟨W, hWtrail, hsub _ hmem⟩
  · let P2 : G1.Walk v y := P.append (Walk.cons hadj Walk.nil)
    have hP2_trail : P2.IsTrail := by
      rw [Walk.isTrail_def]
      have : P2.edges = P.edges ++ [s(x, y)] := by
        simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, P2]
      rw [this]
      refine List.nodup_append.mpr ⟨hPpath.isTrail.edges_nodup, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb hab
      exact hmem ha
    rcases complete_open_trail_to_closed hn F heven P2 hP2_trail with ⟨W, hWtrail, hsub⟩
    refine ⟨W, hWtrail, hsub _ ?_⟩
    simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_true, P2]

/-! ### Cleaning finite components and inductive stage construction -/

private def IsGoodFinset {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ))) : Prop :=
  AllEvenRes hn F ∧
    ∀ u v : Fin n → ℤ, (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Adj u v →
      Set.Infinite {z | (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Reachable u z}

private lemma isGoodFinset_empty {n : ℕ} (hn : n ≥ 2) :
    IsGoodFinset hn (∅ : Finset (Sym2 (Fin n → ℤ))) := by
  constructor
  · intro z
    have hfin : (resSubgraph n hn ((∅ : Finset (Sym2 (Fin n → ℤ))) :
        Set (Sym2 (Fin n → ℤ)))).neighborFinset z = (resGraph n hn).neighborFinset z := by
      ext w
      rw [mem_neighborFinset, mem_neighborFinset]
      simp only [resSubgraph, Finset.coe_empty, Set.empty_subset, deleteEdges_of_subset_diagSet]
    have hdeg : (resSubgraph n hn ((∅ : Finset (Sym2 (Fin n → ℤ))) :
        Set (Sym2 (Fin n → ℤ)))).degree z = (resGraph n hn).degree z := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hfin]
    rw [hdeg]
    exact resGraph_even_degree hn z
  · intro u _ _
    have heq : resSubgraph n hn ((∅ : Finset (Sym2 (Fin n → ℤ))) :
        Set (Sym2 (Fin n → ℤ))) = resGraph n hn := by
      simp only [resSubgraph, Finset.coe_empty, Set.empty_subset, deleteEdges_of_subset_diagSet]
    rw [heq]
    exact Set.infinite_of_injective_forall_mem (bVec_injective hn) fun m ↦
      resGraph_connected hn u (bVec n hn m)

private lemma even_union_closed_trail {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ)))
    (heven : AllEvenRes hn F) {v : Fin n → ℤ}
    (W : (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Walk v v) (hW : W.IsTrail) :
    AllEvenRes hn (F ∪ W.edges.toFinset) := by
  intro z
  have h1 := even_degree_delete_trail hn (F : Set (Sym2 (Fin n → ℤ))) W hW z
  have h2 := heven z
  have hS : ((F ∪ W.edges.toFinset : Finset _) : Set (Sym2 (Fin n → ℤ))) =
      (F : Set (Sym2 (Fin n → ℤ))) ∪ {e | e ∈ W.edges} := by
    ext e
    simp only [Finset.coe_union, List.coe_toFinset, Set.mem_union, SetLike.mem_coe,
      Set.mem_ofPred_eq]
  rw [hS]
  tauto

private lemma finite_set_of_finite_comp_edges {n : ℕ} (hn : n ≥ 2)
    (F' : Finset (Sym2 (Fin n → ℤ))) :
    Set.Finite {e : Sym2 (Fin n → ℤ) |
      e ∈ (resSubgraph n hn (F' : Set (Sym2 (Fin n → ℤ)))).edgeSet ∧
      ∃ u v : Fin n → ℤ, e = s(u, v) ∧
        Set.Finite {z | (resSubgraph n hn (F' : Set (Sym2 (Fin n → ℤ)))).Reachable u z}} := by
  let G' := resSubgraph n hn (F' : Set (Sym2 (Fin n → ℤ)))
  let Bset := {z : Fin n → ℤ | ∀ i : Fin n, (z i).natAbs ≤ finsetBound F'}
  have hBfin : Bset.Finite := finite_closed_box (finsetBound F')
  let B : Finset (Fin n → ℤ) := hBfin.toFinset
  let pairs : Finset (Sym2 (Fin n → ℤ)) := (B ×ˢ B).image fun p ↦ s(p.1, p.2)
  refine Set.Finite.subset pairs.finite_toSet ?_
  intro e he
  rcases he with ⟨hedge, u, v, rfl, hufin⟩
  have hadj : G'.Adj u v := hedge
  have hvfin : Set.Finite {z | G'.Reachable v z} :=
    Set.Finite.subset hufin fun _ hz ↦ hadj.reachable.trans hz
  have huB : u ∈ Bset := by
    by_contra hu_out
    simp only [Bset, Set.mem_ofPred_eq, not_forall, not_le] at hu_out
    exact infinite_ext_component hn F' u hu_out hufin
  have hvB : v ∈ Bset := by
    by_contra hv_out
    simp only [Bset, Set.mem_ofPred_eq, not_forall, not_le] at hv_out
    exact infinite_ext_component hn F' v hv_out hvfin
  rw [Finset.mem_coe]
  exact Finset.mem_image.mpr ⟨(u, v),
    Finset.mem_product.mpr ⟨hBfin.mem_toFinset.mpr huB, hBfin.mem_toFinset.mpr hvB⟩, rfl⟩

private lemma exists_mem_support_reachable_of_finite_comp {n : ℕ} (hn : n ≥ 2)
    (F : Finset (Sym2 (Fin n → ℤ))) {v a : Fin n → ℤ}
    (W : (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Walk v v)
    (ha_inf : Set.Infinite {z | (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Reachable a z})
    (ha_fin : Set.Finite
      {z | (resSubgraph n hn ((F ∪ W.edges.toFinset : Finset _) : Set _)).Reachable a z}) :
    ∃ wstar ∈ W.support,
      (resSubgraph n hn ((F ∪ W.edges.toFinset : Finset _) : Set _)).Reachable a wstar := by
  let G1 := resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))
  let F' : Finset (Sym2 (Fin n → ℤ)) := F ∪ W.edges.toFinset
  let G' := resSubgraph n hn (F' : Set (Sym2 (Fin n → ℤ)))
  by_contra hnone
  push Not at hnone
  have hsub : {z | G1.Reachable a z} ⊆ {z | G'.Reachable a z} := by
    intro z hreach1
    rcases hreach1 with ⟨P⟩
    have hlift : ∀ (u z : Fin n → ℤ) (P : G1.Walk u z),
        G'.Reachable a u → G'.Reachable a z := by
      intro u z P hau
      induction P with
      | nil => exact hau
      | @cons u c z had_uc P' ihP =>
        have hu_not_W : u ∉ W.support := fun h ↦ hnone u h hau
        have hnot_in_W : s(u, c) ∉ W.edges := fun hmem ↦
          hu_not_W (W.fst_mem_support_of_mem_edges hmem)
        have had_uc' : G'.Adj u c := by
          dsimp only [G1, G', F'] at had_uc ⊢
          rw [resSubgraph_adj] at had_uc ⊢
          refine ⟨had_uc.1, ?_⟩
          rw [Finset.mem_coe, Finset.mem_union, List.mem_toFinset]
          rintro (hF | hW)
          · exact had_uc.2 hF
          · exact hnot_in_W hW
        exact ihP (hau.trans had_uc'.reachable)
    exact hlift a z P Reachable.rfl
  exact ha_inf (Set.Finite.subset ha_fin hsub)

private lemma finite_reachable_iff_of_union_finite_comp_walk {n : ℕ} (hn : n ≥ 2)
    (F' F_new : Finset (Sym2 (Fin n → ℤ))) {wstar : Fin n → ℤ}
    (WK' : (resSubgraph n hn (F' : Set (Sym2 (Fin n → ℤ)))).Walk wstar wstar)
    (hF_new_eq : F_new = F' ∪ WK'.edges.toFinset)
    (hWK'_comp : ∀ u ∈ WK'.support,
      Set.Finite {z | (resSubgraph n hn (F' : Set (Sym2 (Fin n → ℤ)))).Reachable u z})
    (u : Fin n → ℤ) :
    Set.Finite {z | (resSubgraph n hn (F_new : Set (Sym2 (Fin n → ℤ)))).Reachable u z} ↔
      Set.Finite {z | (resSubgraph n hn (F' : Set (Sym2 (Fin n → ℤ)))).Reachable u z} := by
  let G' := resSubgraph n hn (F' : Set (Sym2 (Fin n → ℤ)))
  let G_new := resSubgraph n hn (F_new : Set (Sym2 (Fin n → ℤ)))
  constructor
  · intro hfin_new
    by_contra hinf'
    have hsub : {z | G'.Reachable u z} ⊆ {z | G_new.Reachable u z} := by
      intro z hreach'
      rcases hreach' with ⟨P⟩
      have hlift : ∀ (x z : Fin n → ℤ) (P : G'.Walk x z),
          G_new.Reachable u x → G_new.Reachable u z := by
        intro x z P hux
        induction P with
        | nil => exact hux
        | @cons x c z had_xc P' ihP =>
          have hx_not_WK' : x ∉ WK'.support := by
            intro hx_supp
            have hx_fin : Set.Finite {w | G'.Reachable x w} := hWK'_comp x hx_supp
            have hu_reach_x : G'.Reachable u x := by
              rcases hux with ⟨Q⟩
              exact ⟨Q.mapLe fun _ _ h ↦ by
                dsimp only [G_new, G'] at h ⊢
                rw [resSubgraph_adj] at h ⊢
                refine ⟨h.1, fun hF' ↦ h.2 ?_⟩
                rw [hF_new_eq]
                exact Finset.mem_union.mpr (Or.inl hF')⟩
            exact hinf' (Set.Finite.subset hx_fin fun _ hw ↦ hu_reach_x.symm.trans hw)
          have hnot_WK' : s(x, c) ∉ WK'.edges := fun hmem ↦
            hx_not_WK' (WK'.fst_mem_support_of_mem_edges hmem)
          have had_xc_new : G_new.Adj x c := by
            dsimp only [G', G_new] at had_xc ⊢
            rw [resSubgraph_adj] at had_xc ⊢
            refine ⟨had_xc.1, ?_⟩
            rw [hF_new_eq, Finset.mem_coe, Finset.mem_union, List.mem_toFinset]
            rintro (hF' | hWK)
            · exact had_xc.2 hF'
            · exact hnot_WK' hWK
          exact ihP (hux.trans had_xc_new.reachable)
      exact hlift u z P Reachable.rfl
    exact hinf' (Set.Finite.subset hfin_new hsub)
  · intro hfin'
    refine Set.Finite.subset hfin' fun _ hz ↦ ?_
    rcases hz with ⟨P⟩
    exact ⟨P.mapLe fun _ _ h ↦ by
      rw [resSubgraph_adj] at h ⊢
      refine ⟨h.1, fun hF' ↦ h.2 ?_⟩
      rw [hF_new_eq]
      exact Finset.mem_union.mpr (Or.inl hF')⟩

private lemma exists_good_closed_trail {n : ℕ} (hn : n ≥ 2) (F : Finset (Sym2 (Fin n → ℤ)))
    (hGood : IsGoodFinset hn F) (v : Fin n → ℤ)
    (hv_inf : Set.Infinite {z | (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Reachable v z})
    (e_star : Sym2 (Fin n → ℤ))
    (he_star : e_star ∈ (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).edgeSet) :
    ∃ W : (resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))).Walk v v,
      W.IsTrail ∧ e_star ∈ W.edges ∧ IsGoodFinset hn (F ∪ W.edges.toFinset) := by
  classical
  let G1 := resSubgraph n hn (F : Set (Sym2 (Fin n → ℤ)))
  have hw0_ex : ∃ W0 : G1.Walk v v, W0.IsTrail ∧ e_star ∈ W0.edges := by
    refine Sym2.ind (fun x y hxy ↦ ?_) e_star he_star
    have hadj : G1.Adj x y := hxy
    have hx_inf : Set.Infinite {z | G1.Reachable x z} := hGood.2 x y hadj
    exact exists_closed_trail_covering_edge hn F hGood.1 v x y hadj
      (reachable_of_both_infinite hn F v x hv_inf hx_inf)
  rcases hw0_ex with ⟨W0, hW0_trail, he_in_W0⟩
  suffices ∀ (k : ℕ) (W : G1.Walk v v), W.IsTrail → e_star ∈ W.edges →
      (finite_set_of_finite_comp_edges hn (F ∪ W.edges.toFinset)).toFinset.card = k →
      ∃ W' : G1.Walk v v, W'.IsTrail ∧ e_star ∈ W'.edges ∧
        IsGoodFinset hn (F ∪ W'.edges.toFinset) by
    exact this _ W0 hW0_trail he_in_W0 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hW_trail he_in_W hcard
    let F' : Finset (Sym2 (Fin n → ℤ)) := F ∪ W.edges.toFinset
    let G' := resSubgraph n hn (F' : Set (Sym2 (Fin n → ℤ)))
    have heven' : AllEvenRes hn F' := even_union_closed_trail hn F hGood.1 W hW_trail
    let Efin := (finite_set_of_finite_comp_edges hn F').toFinset
    rcases Efin.eq_empty_or_nonempty with hemp | ⟨e1, he1_mem⟩
    · refine ⟨W, hW_trail, he_in_W, heven', ?_⟩
      intro u w huw
      by_contra hfin
      have hmem : s(u, w) ∈ Efin := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨huw, u, w, rfl, Set.not_infinite.mp hfin⟩
      rw [hemp] at hmem
      exact absurd hmem (by simp only [Finset.notMem_empty, not_false_eq_true])
    · have he1_pro : e1 ∈ Efin := he1_mem
      rw [Set.Finite.mem_toFinset] at he1_pro
      rcases he1_pro with ⟨he1_edge, a, b, rfl, ha_fin⟩
      have hadj_ab : G'.Adj a b := he1_edge
      have hadj_ab_G1 : G1.Adj a b := by
        dsimp only [G', G1] at hadj_ab ⊢
        rw [resSubgraph_adj] at hadj_ab ⊢
        exact ⟨hadj_ab.1, fun h ↦ hadj_ab.2 (Finset.mem_union.mpr (Or.inl h))⟩
      have ha_inf_G1 : Set.Infinite {z | G1.Reachable a z} := hGood.2 a b hadj_ab_G1
      rcases exists_mem_support_reachable_of_finite_comp hn F W ha_inf_G1 ha_fin with
        ⟨wstar, hwstar_supp, ha_reach_wstar⟩
      rcases exists_closed_trail_covering_edge hn F' heven' wstar a b hadj_ab
        ha_reach_wstar.symm with ⟨WK', hWK'_trail, he1_in_WK'⟩
      let WK : G1.Walk wstar wstar := WK'.mapLe fun _ _ h ↦ by
        dsimp only [G', G1] at h ⊢
        rw [resSubgraph_adj] at h ⊢
        exact ⟨h.1, fun hF ↦ h.2 (Finset.mem_union.mpr (Or.inl hF))⟩
      have hWK_edges : WK.edges = WK'.edges := Walk.edges_mapLe_eq_edges _ WK'
      have hWK_trail : WK.IsTrail := by
        rw [Walk.isTrail_def, hWK_edges]
        exact hWK'_trail.edges_nodup
      have hdisj : ∀ e ∈ W.edges, e ∉ WK.edges := by
        intro e heW heWK
        rw [hWK_edges] at heWK
        have hmem_edgeSet := WK'.edges_subset_edgeSet heWK
        rw [resSubgraph, edgeSet_deleteEdges, Set.mem_sdiff] at hmem_edgeSet
        exact hmem_edgeSet.2 (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr heW)))
      let W_new : G1.Walk v v := W.splice hwstar_supp WK
      have hW_new_trail : W_new.IsTrail := hW_trail.splice hwstar_supp hWK_trail hdisj
      have he_in_W_new : e_star ∈ W_new.edges :=
        (W.mem_edges_splice_iff hwstar_supp WK e_star).mpr (Or.inl he_in_W)
      let F_new : Finset (Sym2 (Fin n → ℤ)) := F ∪ W_new.edges.toFinset
      have hF_new_eq : F_new = F' ∪ WK'.edges.toFinset := by
        ext e
        simp only [F_new, F', Finset.mem_union, List.mem_toFinset]
        rw [W.mem_edges_splice_iff hwstar_supp WK e, hWK_edges]
        tauto
      let G_new := resSubgraph n hn (F_new : Set (Sym2 (Fin n → ℤ)))
      have hWK'_comp : ∀ u ∈ WK'.support, Set.Finite {z | G'.Reachable u z} := by
        intro u hu
        have ha_reach_u : G'.Reachable a u := ha_reach_wstar.trans (WK'.takeUntil u hu).reachable
        exact Set.Finite.subset ha_fin fun _ hz ↦ ha_reach_u.trans hz
      have hfin_iff : ∀ u : Fin n → ℤ,
          Set.Finite {z | G_new.Reachable u z} ↔ Set.Finite {z | G'.Reachable u z} :=
        finite_reachable_iff_of_union_finite_comp_walk hn F' F_new WK' hF_new_eq hWK'_comp
      have hssub : (finite_set_of_finite_comp_edges hn F_new).toFinset ⊂ Efin := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          rw [Set.Finite.mem_toFinset] at he ⊢
          rcases he with ⟨he_edge, x, y, rfl, hx_fin_new⟩
          refine ⟨?_, x, y, rfl, (hfin_iff x).mp hx_fin_new⟩
          have had : G_new.Adj x y := he_edge
          dsimp only [G_new, G'] at had ⊢
          rw [mem_edgeSet]
          rw [resSubgraph_adj] at had ⊢
          exact ⟨had.1, fun hF' ↦ had.2 (by
            rw [hF_new_eq, Finset.mem_coe]
            exact Finset.mem_union.mpr (Or.inl hF'))⟩
        · intro heq_set
          have hmem : s(a, b) ∈ (finite_set_of_finite_comp_edges hn F_new).toFinset := by
            rw [heq_set]
            exact he1_mem
          rw [Set.Finite.mem_toFinset] at hmem
          have had_new : G_new.Adj a b := hmem.1
          dsimp only [G_new] at had_new
          rw [resSubgraph_adj] at had_new
          apply had_new.2
          rw [hF_new_eq, Finset.mem_coe, Finset.mem_union, List.mem_toFinset]
          exact Or.inr he1_in_WK'
      have hcard_lt : (finite_set_of_finite_comp_edges hn F_new).toFinset.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card hssub
      exact ih _ hcard_lt W_new hW_new_trail he_in_W_new rfl

private structure StageState {n : ℕ} (hn : n ≥ 2) where
  targetEdge : Sym2 (Fin n → ℤ)
  prevF : Finset (Sym2 (Fin n → ℤ))
  F : Finset (Sym2 (Fin n → ℤ))
  hGood : IsGoodFinset hn F
  anchor : ℕ
  W : (resGraph n hn).Walk (bVec n hn anchor) (bVec n hn anchor)
  hTrail : W.IsTrail
  hF_eq : F = prevF ∪ W.edges.toFinset
  hDisjPrev : ∀ e ∈ W.edges, e ∉ prevF
  hCoverStep : targetEdge ∈ (resGraph n hn).edgeSet → targetEdge ∈ F

private noncomputable def buildStages {n : ℕ} (hn : n ≥ 2)
    (enumEdge : ℕ → Sym2 (Fin n → ℤ)) : ℕ → StageState hn
  | 0 =>
    let F0 : Finset (Sym2 (Fin n → ℤ)) := ∅
    let e0 := enumEdge 0
    let anchor0 : ℕ := finsetBound F0 + 1
    have hout0 : ∃ j : Fin n, (bVec n hn anchor0 j).natAbs > finsetBound F0 :=
      ⟨⟨0, by omega⟩, by dsimp [bVec, anchor0]; omega⟩
    have hinf0 := infinite_ext_component hn F0 (bVec n hn anchor0) hout0
    @dite _ (e0 ∈ (resSubgraph n hn (F0 : Set (Sym2 (Fin n → ℤ)))).edgeSet)
      (Classical.propDecidable _)
      (fun hmem0 ↦
        let hEx := exists_good_closed_trail hn F0 (isGoodFinset_empty hn) (bVec n hn anchor0)
          hinf0 e0 hmem0
        let W0 := Classical.choose hEx
        have hW0 := Classical.choose_spec hEx
        have hle0 : resSubgraph n hn (F0 : Set (Sym2 (Fin n → ℤ))) ≤ resGraph n hn :=
          fun ⦃_ _⦄ h ↦ (deleteEdges_adj.mp h).1
        let W0_res : (resGraph n hn).Walk (bVec n hn anchor0) (bVec n hn anchor0) :=
          W0.mapLe hle0
        { targetEdge := e0
          prevF := F0
          F := F0 ∪ W0.edges.toFinset
          hGood := hW0.2.2
          anchor := anchor0
          W := W0_res
          hTrail := by
            dsimp only [W0_res]
            rw [Walk.isTrail_def, W0.edges_mapLe_eq_edges]
            exact hW0.1.edges_nodup
          hF_eq := by dsimp only [W0_res]; rw [W0.edges_mapLe_eq_edges]
          hDisjPrev := fun _ _ h ↦ by simp only [Finset.notMem_empty, F0] at h
          hCoverStep := fun _ ↦ Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hW0.2.1)) })
      (fun hmem0 ↦
        { targetEdge := e0
          prevF := F0
          F := F0
          hGood := isGoodFinset_empty hn
          anchor := anchor0
          W := Walk.nil
          hTrail := Walk.IsTrail.nil
          hF_eq := by simp only [Walk.edges_nil, List.toFinset_nil, Finset.union_empty]
          hDisjPrev := fun _ h ↦ absurd h List.not_mem_nil
          hCoverStep := fun he0 ↦ absurd
            (by simp only [resSubgraph, Finset.coe_empty, Set.empty_subset,
              deleteEdges_of_subset_diagSet, he0, F0]) hmem0 })
  | s + 1 =>
    let prev := buildStages hn enumEdge s
    let Fprev := prev.F
    let es := enumEdge (s + 1)
    let anchors : ℕ := max (prev.anchor + 1) (finsetBound Fprev + 1)
    have houts : ∃ j : Fin n, (bVec n hn anchors j).natAbs > finsetBound Fprev :=
      ⟨⟨0, by omega⟩, by simp only [bVec, ↓reduceIte, Int.natAbs_natCast, gt_iff_lt]; omega⟩
    have hinfs := infinite_ext_component hn Fprev (bVec n hn anchors) houts
    @dite _ (es ∈ (resSubgraph n hn (Fprev : Set (Sym2 (Fin n → ℤ)))).edgeSet)
      (Classical.propDecidable _)
      (fun hmems ↦
        let hEx := exists_good_closed_trail hn Fprev prev.hGood (bVec n hn anchors) hinfs es hmems
        let Ws := Classical.choose hEx
        have hWs := Classical.choose_spec hEx
        have hles : resSubgraph n hn (Fprev : Set (Sym2 (Fin n → ℤ))) ≤ resGraph n hn :=
          fun ⦃_ _⦄ h ↦ (deleteEdges_adj.mp h).1
        let Ws_res : (resGraph n hn).Walk (bVec n hn anchors) (bVec n hn anchors) :=
          Ws.mapLe hles
        { targetEdge := es
          prevF := Fprev
          F := Fprev ∪ Ws.edges.toFinset
          hGood := hWs.2.2
          anchor := anchors
          W := Ws_res
          hTrail := by
            dsimp only [Ws_res]
            rw [Walk.isTrail_def, Ws.edges_mapLe_eq_edges]
            exact hWs.1.edges_nodup
          hF_eq := by dsimp only [Ws_res]; rw [Ws.edges_mapLe_eq_edges]
          hDisjPrev := fun e he ↦ by
            dsimp only [Ws_res] at he
            rw [Ws.edges_mapLe_eq_edges] at he
            have hmem_es := Ws.edges_subset_edgeSet he
            rw [resSubgraph, edgeSet_deleteEdges, Set.mem_sdiff] at hmem_es
            exact hmem_es.2
          hCoverStep := fun _ ↦ Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hWs.2.1)) })
      (fun hmems ↦
        { targetEdge := es
          prevF := Fprev
          F := Fprev
          hGood := prev.hGood
          anchor := anchors
          W := Walk.nil
          hTrail := Walk.IsTrail.nil
          hF_eq := by simp only [Walk.edges_nil, List.toFinset_nil, Finset.union_empty]
          hDisjPrev := fun _ h ↦ absurd h List.not_mem_nil
          hCoverStep := fun hes ↦ by
            by_contra hnot
            apply hmems
            rw [resSubgraph, edgeSet_deleteEdges, Set.mem_sdiff]
            exact ⟨hes, hnot⟩ })

private lemma stage_prevF_zero {n : ℕ} (hn : n ≥ 2) (enumEdge : ℕ → Sym2 (Fin n → ℤ)) :
    (buildStages hn enumEdge 0).prevF = ∅ := by
  dsimp only [buildStages]
  split_ifs <;> rfl

private lemma stage_prevF_succ {n : ℕ} (hn : n ≥ 2) (enumEdge : ℕ → Sym2 (Fin n → ℤ)) (s : ℕ) :
    (buildStages hn enumEdge (s + 1)).prevF = (buildStages hn enumEdge s).F := by
  dsimp only [buildStages]
  split_ifs <;> rfl

private lemma stage_anchor_strictMono {n : ℕ} (hn : n ≥ 2) (enumEdge : ℕ → Sym2 (Fin n → ℤ)) :
    StrictMono fun s ↦ (buildStages hn enumEdge s).anchor :=
  strictMono_nat_of_lt_succ fun s ↦ by
    dsimp only [buildStages]
    split_ifs <;> simp only <;> omega

private lemma stage_F_mono {n : ℕ} (hn : n ≥ 2) (enumEdge : ℕ → Sym2 (Fin n → ℤ)) :
    Monotone fun s ↦ (buildStages hn enumEdge s).F :=
  monotone_nat_of_le_succ fun s ↦ by
    rw [(buildStages hn enumEdge (s + 1)).hF_eq, stage_prevF_succ]
    exact Finset.subset_union_left

private lemma stage_edges_disjoint {n : ℕ} (hn : n ≥ 2) (enumEdge : ℕ → Sym2 (Fin n → ℤ))
    (s₁ s₂ : ℕ) (hlt : s₁ < s₂) :
    ∀ e ∈ (buildStages hn enumEdge s₁).W.edges,
      e ∉ (buildStages hn enumEdge s₂).W.edges := by
  intro e he1 he2
  have he_in_F1 : e ∈ (buildStages hn enumEdge s₁).F := by
    rw [(buildStages hn enumEdge s₁).hF_eq, Finset.mem_union, List.mem_toFinset]
    exact Or.inr he1
  cases s₂ with
  | zero => omega
  | succ s₂' =>
    have hF_sub : (buildStages hn enumEdge s₁).F ⊆ (buildStages hn enumEdge s₂').F :=
      stage_F_mono hn enumEdge (Nat.le_of_lt_succ hlt)
    have he_in_prev : e ∈ (buildStages hn enumEdge (s₂' + 1)).prevF := by
      rw [stage_prevF_succ]
      exact hF_sub he_in_F1
    exact (buildStages hn enumEdge (s₂' + 1)).hDisjPrev e he2 he_in_prev

private lemma stage_covers_resGraph {n : ℕ} (hn : n ≥ 2) (enumEdge : ℕ → Sym2 (Fin n → ℤ))
    (hsurj : Function.Surjective enumEdge) (e : Sym2 (Fin n → ℤ))
    (he : e ∈ (resGraph n hn).edgeSet) :
    ∃ s : ℕ, e ∈ (buildStages hn enumEdge s).W.edges := by
  rcases hsurj e with ⟨s, rfl⟩
  suffices hmem : enumEdge s ∈ (buildStages hn enumEdge s).F by
    have hfind : ∀ t : ℕ, ∀ x ∈ (buildStages hn enumEdge t).F,
        ∃ r ≤ t, x ∈ (buildStages hn enumEdge r).W.edges := by
      intro t
      induction t with
      | zero =>
        intro x hx
        rw [(buildStages hn enumEdge 0).hF_eq, stage_prevF_zero,
          Finset.empty_union, List.mem_toFinset] at hx
        exact ⟨0, le_rfl, hx⟩
      | succ t ih =>
        intro x hx
        rw [(buildStages hn enumEdge (t + 1)).hF_eq, stage_prevF_succ,
          Finset.mem_union, List.mem_toFinset] at hx
        rcases hx with hprev | hWt
        · rcases ih x hprev with ⟨r, hr, hmem_r⟩
          exact ⟨r, Nat.le_succ_of_le hr, hmem_r⟩
        · exact ⟨t + 1, le_rfl, hWt⟩
    rcases hfind s (enumEdge s) hmem with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  have hte : (buildStages hn enumEdge s).targetEdge = enumEdge s := by
    cases s <;> (dsimp only [buildStages]; split_ifs <;> rfl)
  rw [← hte]
  exact (buildStages hn enumEdge s).hCoverStep (hte.symm ▸ he)

private noncomputable def walkAtBackbone {n : ℕ} (hn : n ≥ 2)
    (enumEdge : ℕ → Sym2 (Fin n → ℤ)) (m : ℕ) :
    (resGraph n hn).Walk (bVec n hn m) (bVec n hn m) :=
  @dite _ (∃ s : ℕ, (buildStages hn enumEdge s).anchor = m) (Classical.propDecidable _)
    (fun h ↦
      let s := Classical.choose h
      have hs : (buildStages hn enumEdge s).anchor = m := Classical.choose_spec h
      (buildStages hn enumEdge s).W.copy (by rw [hs]) (by rw [hs]))
    (fun _ ↦ Walk.nil)

private lemma walkAtBackbone_isTrail {n : ℕ} (hn : n ≥ 2)
    (enumEdge : ℕ → Sym2 (Fin n → ℤ)) (m : ℕ) :
    (walkAtBackbone hn enumEdge m).IsTrail := by
  unfold walkAtBackbone
  split_ifs with h
  · simp only [Walk.isTrail_def, Walk.edges_copy]
    exact (buildStages hn enumEdge (Classical.choose h)).hTrail.edges_nodup
  · exact Walk.IsTrail.nil

private lemma walkAtBackbone_disjoint {n : ℕ} (hn : n ≥ 2)
    (enumEdge : ℕ → Sym2 (Fin n → ℤ)) (m₁ m₂ : ℕ) (hne : m₁ ≠ m₂) :
    ∀ e ∈ (walkAtBackbone hn enumEdge m₁).edges,
      e ∉ (walkAtBackbone hn enumEdge m₂).edges := by
  unfold walkAtBackbone
  split_ifs with h1 h2
  · simp only [Walk.edges_copy]
    let s1 := Classical.choose h1
    let s2 := Classical.choose h2
    have hs1 : (buildStages hn enumEdge s1).anchor = m₁ := Classical.choose_spec h1
    have hs2 : (buildStages hn enumEdge s2).anchor = m₂ := Classical.choose_spec h2
    have hs_ne : s1 ≠ s2 := fun h ↦ hne (by rw [← hs1, ← hs2, h])
    rcases lt_trichotomy s1 s2 with hlt | heq | hgt
    · exact stage_edges_disjoint hn enumEdge s1 s2 hlt
    · exact absurd heq hs_ne
    · intro e he1 he2
      exact stage_edges_disjoint hn enumEdge s2 s1 hgt e he2 he1
  · intro _ _ h; exact absurd h List.not_mem_nil
  · intro _ h _; exact absurd h List.not_mem_nil
  · intro _ h _; exact absurd h List.not_mem_nil

private lemma walkAtBackbone_covers {n : ℕ} (hn : n ≥ 2)
    (enumEdge : ℕ → Sym2 (Fin n → ℤ)) (hsurj : Function.Surjective enumEdge)
    (e : Sym2 (Fin n → ℤ)) (he : e ∈ (resGraph n hn).edgeSet) :
    ∃ m : ℕ, e ∈ (walkAtBackbone hn enumEdge m).edges := by
  rcases stage_covers_resGraph hn enumEdge hsurj e he with ⟨s, hs⟩
  let m := (buildStages hn enumEdge s).anchor
  refine ⟨m, ?_⟩
  unfold walkAtBackbone
  have hex : ∃ s' : ℕ, (buildStages hn enumEdge s').anchor = m := ⟨s, rfl⟩
  simp only [hex, ↓reduceDIte, Walk.edges_copy]
  have hchoose_eq : Classical.choose hex = s :=
    (stage_anchor_strictMono hn enumEdge).injective (Classical.choose_spec hex)
  rwa [hchoose_eq]

/-! ### Main theorems -/

/-- For every `n ≥ 1`, the `n`-dimensional integer lattice graph `SimpleGraph.intLatticeGraph n`
admits a two-way infinite Euler trail (`SimpleGraph.IsTwoWayInfiniteEulerTrail`). -/
theorem intLatticeGraph_exists_isTwoWayInfiniteEulerTrail {n : ℕ} (hn : 1 ≤ n) :
    ∃ w : ℤ → (Fin n → ℤ), IsTwoWayInfiniteEulerTrail (intLatticeGraph n) w := by
  rcases eq_or_ne n 1 with rfl | hne
  · exact intLatticeGraph_one_exists_isTwoWayInfiniteEulerTrail
  · have hn2 : n ≥ 2 := by omega
    have hcount : Countable (Sym2 (Fin n → ℤ)) :=
      Function.Surjective.countable
        (f := fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦ s(p.1, p.2))
        fun e ↦ Sym2.ind (fun u v ↦ ⟨(u, v), rfl⟩) e
    rcases exists_surjective_nat (Sym2 (Fin n → ℤ)) with ⟨enumEdge, hsurj⟩
    exact exists_isTwoWayInfiniteEulerTrail_of_backbone_walks (intLatticeGraph n) (bVec n hn2)
      (bVec_injective hn2) (bVec_adj hn2) (walkAtBackbone hn2 enumEdge)
      (walkAtBackbone_isTrail hn2 enumEdge)
      (walkAtBackbone_disjoint hn2 enumEdge)
      (walkAtBackbone_covers hn2 enumEdge hsurj)

/-- The `n`-dimensional integer lattice graph `SimpleGraph.intLatticeGraph n` admits a two-way
infinite Euler trail (`SimpleGraph.IsTwoWayInfiniteEulerTrail`) if and only if `1 ≤ n`. -/
theorem intLatticeGraph_exists_isTwoWayInfiniteEulerTrail_iff (n : ℕ) :
    (∃ w : ℤ → (Fin n → ℤ), IsTwoWayInfiniteEulerTrail (intLatticeGraph n) w) ↔ 1 ≤ n := by
  constructor
  · intro h
    by_contra h0
    obtain rfl : n = 0 := by omega
    exact not_exists_isTwoWayInfiniteEulerTrail_intLatticeGraph_zero h
  · exact intLatticeGraph_exists_isTwoWayInfiniteEulerTrail

end SimpleGraph
