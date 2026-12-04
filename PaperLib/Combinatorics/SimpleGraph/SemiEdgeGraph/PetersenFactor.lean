/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.Defs
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Combinatorics.Graph.Matching.Regular
import TauCeti.Combinatorics.Graph.Orientation.Hakimi
import TauCeti.Combinatorics.Graph.Serre.Multigraph

/-!
# Petersen's Two-Factor Theorem and Semi-Edge-Absorbing Odd Factorizations

This module proves Petersen's $2$-factor theorem for finite even-degree generalized graphs without
semi-edges (allowing both self-loops and parallel edges) together with its odd-degree extension to
$(1, (d - 1) / 2)$-factorizations of finite regular generalized graphs possessing a $1$-factor that
absorbs every semi-edge:

1. **Dart-level balanced orientations (`PaperLib.SemiEdgeGraph.exists_dart_balanced_orientation`)**:
   passing from a finite $(2b)$-regular semi-edge-free generalized graph $G$ to the underlying
   multigraph of its associated `TauCeti.SerreGraph` and applying Hakimi's prescribed-indegree
   orientation theorem produces an orientation with indegree and outdegree $b$ at every vertex,
   which lifts to a dart transversal $S \subseteq D$ partitioning $D = S \sqcup \mathrm{mate}(S)$
   with $b$ outgoing and $b$ incoming darts at each vertex.
2. **Petersen's $2$-factor theorem
   (`PaperLib.SemiEdgeGraph.exists_hasABFactorization_zero_of_even`,
   `PaperLib.SemiEdgeGraph.exists_hasABFactorization_of_even`)**: splitting each vertex $v$ into a
   source copy $(v, \mathrm{false})$ and a target copy $(v, \mathrm{true})$ turns $S$ into the edge
   set of a $b$-regular bipartite multigraph; decomposing that bipartite multigraph into $b$
   pairwise disjoint perfect matchings and closing each matching under `mate` yields a
   $(0, b)$-factorization of $G$ into $b$ pairwise disjoint cycle $2$-factors.
3. **Odd-degree semi-edge-absorbing $1$-factorizations
   (`PaperLib.SemiEdgeGraph.exists_cycleTwoFactors_of_isOneFactor`,
   `PaperLib.SemiEdgeGraph.exists_hasABFactorization_one_of_isOneFactor`,
   `PaperLib.SemiEdgeGraph.exists_hasABFactorization_of_odd`)**: deleting a $1$-factor $F_0$
   containing all semi-edges from a finite $(2b + 1)$-regular generalized graph leaves a finite
   $(2b)$-regular semi-edge-free generalized graph, whose $(0, b)$-factorization combines with $F_0$
   to form a $(1, b)$-factorization.
4. **Necessary conditions, equivalences, and sharpness witnesses**: converses showing that
   $(0, b)$-factorizable graphs have no semi-edges and $(1, b)$-factorizable graphs possess a
   semi-edge-absorbing $1$-factor, together with positive dipole factorizations and negative bouquet
   counterexamples demonstrating sharpness of the semi-edge hypotheses.

## Main results

* `PaperLib.SemiEdgeGraph.exists_dart_balanced_orientation`: existence of a dart transversal
  $S \subseteq D$ with $D = S \sqcup \mathrm{mate}(S)$ and $b$ outgoing and $b$ incoming darts at
  each vertex of a finite $(2b)$-regular semi-edge-free generalized graph.
* `PaperLib.SemiEdgeGraph.exists_hasABFactorization_zero_of_even`,
  `PaperLib.SemiEdgeGraph.exists_hasABFactorization_of_even`,
  `PaperLib.SemiEdgeGraph.HasABFactorization.noSemiEdges_of_zero`,
  `PaperLib.SemiEdgeGraph.hasABFactorization_zero_iff_noSemiEdges`: Petersen's $2$-factorization
  theorem and equivalence with absence of semi-edges on finite even-regular generalized graphs.
* `PaperLib.SemiEdgeGraph.exists_cycleTwoFactors_of_isOneFactor`,
  `PaperLib.SemiEdgeGraph.exists_hasABFactorization_one_of_isOneFactor`,
  `PaperLib.SemiEdgeGraph.exists_hasABFactorization_of_odd`,
  `PaperLib.SemiEdgeGraph.HasABFactorization.exists_isOneFactor_semiEdge_subset`,
  `PaperLib.SemiEdgeGraph.hasABFactorization_one_iff_exists_isOneFactor`: odd-degree
  $(1, b)$-factorization given a semi-edge-absorbing $1$-factor and converse characterization.
* `PaperLib.SemiEdgeGraph.hasABFactorization_zero_dipole_two_mul`,
  `PaperLib.SemiEdgeGraph.not_hasABFactorization_zero_one_bouquet_zero_two`,
  `PaperLib.SemiEdgeGraph.not_exists_isOneFactor_semiEdge_subset_bouquet_zero_three`,
  `PaperLib.SemiEdgeGraph.not_hasABFactorization_one_one_bouquet_zero_three`: concrete positive
  witnesses and hypothesis-sharpness counterexamples.

## References

* Petersen, J. (1891). Die Theorie der regulären graphs. *Acta Mathematica*,
  DOI: `10.1007/bf02392606`.
* Hakimi, S. L. (1962). On realizability of a set of integers as degrees of the vertices of a
  linear graph. I. *Journal of the Society for Industrial and Applied Mathematics*, 10(3),
  496–506. DOI: `10.1137/0110037`.
* Malnič, A., Nedela, R., & Škoviera, M. (2000). Lifting Graph Automorphisms by Voltage
  Assignments. *European Journal of Combinatorics*, 21(7), 927–947.
  DOI: `10.1006/eujc.2000.0390`.
* Bondy, J. A., & Murty, U. S. R. (2007). *Graph Theory*. Springer.
  DOI: `10.1007/978-1-84628-970-5`.
* Bollobás, B. (1998). *Modern Graph Theory*. Springer.
  DOI: `10.1007/978-1-4612-0619-4`.
-/

public section

namespace PaperLib

open scoped Function Graph

universe u v

namespace SemiEdgeGraph

/-! ### 1. Balanced orientations of finite even-regular semi-edge-free graphs -/

section BalancedOrientation

private noncomputable def serreLiftDart (Γ : TauCeti.SerreGraph.{u, v})
    (o : Γ.toGraph.Orientation) (e : E(Γ.toGraph)) : Γ.E :=
  (Γ.exists_hom_of_toGraph_isLink (o.isLink e)).choose.1

private lemma serreLiftDart_edge (Γ : TauCeti.SerreGraph.{u, v})
    (o : Γ.toGraph.Orientation) (e : E(Γ.toGraph)) :
    Γ.edge (serreLiftDart Γ o e) = e.1 :=
  (Γ.exists_hom_of_toGraph_isLink (o.isLink e)).choose_spec

private lemma serreLiftDart_src (Γ : TauCeti.SerreGraph.{u, v})
    (o : Γ.toGraph.Orientation) (e : E(Γ.toGraph)) :
    Γ.src (serreLiftDart Γ o e) = (o.tail e).1 :=
  (Γ.exists_hom_of_toGraph_isLink (o.isLink e)).choose.2.1

private lemma serreLiftDart_rev_src (Γ : TauCeti.SerreGraph.{u, v})
    (o : Γ.toGraph.Orientation) (e : E(Γ.toGraph)) :
    Γ.src (Γ.rev (serreLiftDart Γ o e)) = (o.head e).1 := by
  rw [← Γ.tgt_def]
  exact (Γ.exists_hom_of_toGraph_isLink (o.isLink e)).choose.2.2

private noncomputable def serreOrientationDartEquiv (Γ : TauCeti.SerreGraph.{u, v})
    (o : Γ.toGraph.Orientation) : E(Γ.toGraph) ⊕ E(Γ.toGraph) ≃ Γ.E := by
  refine Equiv.ofBijective
    (Sum.elim (serreLiftDart Γ o) (fun e ↦ Γ.rev (serreLiftDart Γ o e))) ⟨?_, ?_⟩
  · rintro (e₁ | e₁) (e₂ | e₂) h
    · dsimp only [Sum.elim_inl] at h
      congr 1
      apply Subtype.ext
      rw [← serreLiftDart_edge Γ o e₁, ← serreLiftDart_edge Γ o e₂, h]
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      exfalso
      have hedge : e₁ = e₂ := by
        apply Subtype.ext
        calc e₁.1 = Γ.edge (serreLiftDart Γ o e₁) := (serreLiftDart_edge Γ o e₁).symm
          _ = Γ.edge (Γ.rev (serreLiftDart Γ o e₂)) := congrArg Γ.edge h
          _ = Γ.edge (serreLiftDart Γ o e₂) := Γ.edge_rev _
          _ = e₂.1 := serreLiftDart_edge Γ o e₂
      subst hedge
      exact Γ.rev_ne (serreLiftDart Γ o e₁) h.symm
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      exfalso
      have hedge : e₁ = e₂ := by
        apply Subtype.ext
        calc e₁.1 = Γ.edge (serreLiftDart Γ o e₁) := (serreLiftDart_edge Γ o e₁).symm
          _ = Γ.edge (Γ.rev (serreLiftDart Γ o e₁)) := (Γ.edge_rev _).symm
          _ = Γ.edge (serreLiftDart Γ o e₂) := congrArg Γ.edge h
          _ = e₂.1 := serreLiftDart_edge Γ o e₂
      subst hedge
      exact Γ.rev_ne (serreLiftDart Γ o e₁) h
    · dsimp only [Sum.elim_inr] at h
      congr 1
      apply Subtype.ext
      rw [← serreLiftDart_edge Γ o e₁, ← serreLiftDart_edge Γ o e₂, Γ.rev_injective h]
  · intro d
    let e : E(Γ.toGraph) := ⟨Γ.edge d, by simp⟩
    rcases (Γ.edge_eq_iff (serreLiftDart Γ o e) d).mp (serreLiftDart_edge Γ o e) with hd | hd
    · exact ⟨Sum.inl e, hd⟩
    · refine ⟨Sum.inr e, ?_⟩
      dsimp only [Sum.elim_inr]
      rw [hd, Γ.rev_rev]

private lemma serre_outdegree_add_indegree_eq (Γ : TauCeti.SerreGraph.{u, v}) [Finite Γ.E]
    (o : Γ.toGraph.Orientation) [Fintype E(Γ.toGraph)] (v : V(Γ.toGraph)) :
    o.outdegree v + o.indegree v = ({d : Γ.E | Γ.src d = v.1} : Set Γ.E).ncard := by
  classical
  have : Fintype Γ.E := Fintype.ofFinite Γ.E
  let eqv := serreOrientationDartEquiv Γ o
  have hbij : Function.Bijective
      (Sum.elim
        (fun e : {e : E(Γ.toGraph) // o.tail e = v} ↦
          (⟨eqv (Sum.inl e.1), (serreLiftDart_src Γ o e.1).trans (congrArg Subtype.val e.2)⟩ :
            {d : Γ.E | Γ.src d = v.1}))
        (fun e : {e : E(Γ.toGraph) // o.head e = v} ↦
          (⟨eqv (Sum.inr e.1), (serreLiftDart_rev_src Γ o e.1).trans (congrArg Subtype.val e.2)⟩ :
            {d : Γ.E | Γ.src d = v.1}))) := by
    refine ⟨?_, ?_⟩
    · rintro (⟨e₁, h₁⟩ | ⟨e₁, h₁⟩) (⟨e₂, h₂⟩ | ⟨e₂, h₂⟩) h
      · dsimp only [Sum.elim_inl] at h
        have hinj := Sum.inl.inj (eqv.injective (Subtype.mk.inj h))
        subst hinj; rfl
      · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        exact False.elim (Sum.inl_ne_inr (eqv.injective (Subtype.mk.inj h)))
      · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        exact False.elim (Sum.inl_ne_inr (eqv.injective (Subtype.mk.inj h)).symm)
      · dsimp only [Sum.elim_inr] at h
        have hinj := Sum.inr.inj (eqv.injective (Subtype.mk.inj h))
        subst hinj; rfl
    · rintro ⟨d, hdv⟩
      rcases eqv.surjective d with ⟨e | e, rfl⟩
      · refine ⟨Sum.inl ⟨e, Subtype.ext ?_⟩, rfl⟩
        exact (serreLiftDart_src Γ o e).symm.trans hdv
      · refine ⟨Sum.inr ⟨e, Subtype.ext ?_⟩, rfl⟩
        exact (serreLiftDart_rev_src Γ o e).symm.trans hdv
  have hcard := Fintype.card_congr (Equiv.ofBijective _ hbij)
  rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype, ← o.outdegree_def v,
    ← o.indegree_def v] at hcard
  rw [hcard, Set.ncard_def, Set.encard, ENat.card_eq_coe_fintype_card, ENat.toNat_natCast]

private lemma exists_serre_balanced_orientation (Γ : TauCeti.SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] {b : ℕ}
    (hreg : ∀ v : Γ.V, ({d : Γ.E | Γ.src d = v} : Set Γ.E).ncard = 2 * b) :
    ∃ S : Set Γ.E, Disjoint S (Γ.rev '' S) ∧ S ∪ Γ.rev '' S = Set.univ ∧
      ∀ v : Γ.V, ({d : Γ.E | Γ.src d = v} ∩ S).encard = b ∧
        ({d ∈ S | Γ.src (Γ.rev d) = v}).encard = b := by
  classical
  let M := Γ.toGraph
  have : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  have : Fintype E(M) := Fintype.ofFinite E(M)
  have : Fintype V(M) := Fintype.ofFinite V(M)
  let o₀ := Graph.Orientation.ofEdgeEnds M
  have hdeg₀ : ∀ v : V(M), o₀.outdegree v + o₀.indegree v = 2 * b := fun v ↦
    (serre_outdegree_add_indegree_eq Γ o₀ v).trans (hreg v.1)
  have hsum : ∑ _ : V(M), b = Fintype.card E(M) := by
    have htot : ∑ v : V(M), (o₀.outdegree v + o₀.indegree v) = 2 * Fintype.card E(M) := by
      rw [Finset.sum_add_distrib, o₀.sum_outdegree, o₀.sum_indegree, Nat.two_mul]
    have hreg_sum : ∑ v : V(M), (o₀.outdegree v + o₀.indegree v) = 2 * ∑ _ : V(M), b := by
      simp_rw [hdeg₀, ← Finset.mul_sum]
    omega
  have hint : ∀ T : Finset V(M), (M.internalEdges T).card ≤ ∑ _ ∈ T, b := fun T ↦ by
    have h₁ := o₀.card_internalEdges_le_sum_indegree T
    have h₂ := o₀.reverse.card_internalEdges_le_sum_indegree T
    simp_rw [o₀.indegree_reverse] at h₂
    have hadd : ∑ v ∈ T, o₀.outdegree v + ∑ v ∈ T, o₀.indegree v = 2 * ∑ _ ∈ T, b := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hdeg₀, ← Finset.mul_sum]
    omega
  obtain ⟨o, ho_in⟩ := (M.exists_orientation_indegree_eq_iff (fun _ ↦ b)).mpr ⟨hsum, hint⟩
  have ho_out : ∀ v : V(M), o.outdegree v = b := fun v ↦ by
    have h := (serre_outdegree_add_indegree_eq Γ o v).trans (hreg v.1)
    have hin := ho_in v
    omega
  let eqv := serreOrientationDartEquiv Γ o
  let φ : E(M) → Γ.E := fun e ↦ eqv (Sum.inl e)
  have hφ_inj : Function.Injective φ := fun e₁ e₂ h ↦ Sum.inl.inj (eqv.injective h)
  refine ⟨Set.range φ, ?_, ?_, fun v ↦ ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨e₁, rfl⟩ ⟨_, ⟨e₂, rfl⟩, h⟩
    have heq : eqv (Sum.inr e₂) = eqv (Sum.inl e₁) := h
    exact Sum.inl_ne_inr (eqv.injective heq).symm
  · refine Set.eq_univ_of_forall fun d ↦ ?_
    rcases eqv.surjective d with ⟨e | e, rfl⟩
    · exact Or.inl ⟨e, rfl⟩
    · exact Or.inr ⟨φ e, ⟨e, rfl⟩, rfl⟩
  · let v' : V(M) := ⟨v, by simp [M]⟩
    constructor
    · have hout_set :
          {d : Γ.E | Γ.src d = v} ∩ Set.range φ = φ '' {e : E(M) | o.tail e = v'} := by
        ext d
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨hdv, e, rfl⟩
          exact ⟨e, Subtype.ext ((serreLiftDart_src Γ o e).symm.trans hdv), rfl⟩
        · rintro ⟨e, htail, rfl⟩
          exact ⟨(serreLiftDart_src Γ o e).trans (congrArg Subtype.val htail), e, rfl⟩
      rw [hout_set, hφ_inj.encard_image, ← ho_out v', o.outdegree_def v']
      simpa using
        (Set.encard_coe_eq_coe_finsetCard (Finset.univ.filter fun e : E(M) ↦ o.tail e = v'))
    · have hin_set :
          {d ∈ Set.range φ | Γ.src (Γ.rev d) = v} = φ '' {e : E(M) | o.head e = v'} := by
        ext d
        simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨e, rfl⟩, hdv⟩
          exact ⟨e, Subtype.ext ((serreLiftDart_rev_src Γ o e).symm.trans hdv), rfl⟩
        · rintro ⟨e, hhead, rfl⟩
          exact ⟨⟨e, rfl⟩, (serreLiftDart_rev_src Γ o e).trans (congrArg Subtype.val hhead)⟩
      rw [hin_set, hφ_inj.encard_image, ← ho_in v', o.indegree_def v']
      simpa using
        (Set.encard_coe_eq_coe_finsetCard (Finset.univ.filter fun e : E(M) ↦ o.head e = v'))

variable {V : Type u} {D : Type v}

/-- Every finite `(2 * b)`-regular generalized graph without semi-edges admits a dart-level balanced
orientation: a dart subset `S ⊆ D` selecting exactly one dart from each `2`-element `mate`-orbit
such that every vertex has `b` outgoing darts in `S` and `b` incoming darts from `S`. -/
theorem exists_dart_balanced_orientation [Finite V] [Finite D]
    {G : SemiEdgeGraph V D} {b : ℕ} (hns : G.NoSemiEdges)
    (hreg : G.IsRegularOfDegree (2 * b)) :
    ∃ S : Set D, Disjoint S (G.mate '' S) ∧ S ∪ G.mate '' S = Set.univ ∧
      ∀ v : V, (G.dartSet v ∩ S).encard = b ∧
        ({d ∈ S | G.inc (G.mate d) = v}).encard = b := by
  let Γ := G.toSerreGraph hns
  have hFV : Finite Γ.V := ‹Finite V›
  have hFE : Finite Γ.E := ‹Finite D›
  have hregΓ : ∀ v : Γ.V, ({d : Γ.E | Γ.src d = v} : Set Γ.E).ncard = 2 * b := fun (v : V) ↦ by
    have hdeg := hreg.degree_eq v
    rw [degree_def] at hdeg
    exact hdeg
  exact exists_serre_balanced_orientation Γ hregΓ

end BalancedOrientation

/-! ### 2. Petersen's two-factor theorem -/

section Petersen

variable {V : Type u} {D : Type v}

private def splitBipartiteGraph (G : SemiEdgeGraph V D) (S : Set D) : Graph (V × Bool) D where
  vertexSet := Set.univ
  edgeSet := S
  IsLink d x y := d ∈ S ∧ s(x, y) = s((G.inc d, false), (G.inc (G.mate d), true))
  isLink_symm _ _ := ⟨fun _ _ ⟨hd, hs⟩ ↦ ⟨hd, Sym2.eq_swap.trans hs⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases Sym2.eq_iff.mp (h₁.2.trans h₂.2.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink d :=
    ⟨fun hd ↦ ⟨(G.inc d, false), (G.inc (G.mate d), true), hd, rfl⟩, fun ⟨_, _, hd, _⟩ ↦ hd⟩
  left_mem_of_isLink _ _ _ _ := trivial

private lemma splitBipartiteGraph_inc_false {G : SemiEdgeGraph V D} {S : Set D} {d : D} {v : V} :
    (splitBipartiteGraph G S).Inc d (v, false) ↔ d ∈ S ∧ G.inc d = v := by
  constructor
  · rintro ⟨y, hd, hs⟩
    rcases Sym2.eq_iff.mp hs with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact ⟨hd, (Prod.mk.inj h₁).1.symm⟩
    · exact Bool.noConfusion (Prod.mk.inj h₁).2
  · rintro ⟨hd, rfl⟩
    exact ⟨(G.inc (G.mate d), true), hd, rfl⟩

private lemma splitBipartiteGraph_inc_true {G : SemiEdgeGraph V D} {S : Set D} {d : D} {v : V} :
    (splitBipartiteGraph G S).Inc d (v, true) ↔ d ∈ S ∧ G.inc (G.mate d) = v := by
  constructor
  · rintro ⟨y, hd, hs⟩
    rcases Sym2.eq_iff.mp hs with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact Bool.noConfusion (Prod.mk.inj h₁).2
    · exact ⟨hd, (Prod.mk.inj h₁).1.symm⟩
  · rintro ⟨hd, rfl⟩
    exact ⟨(G.inc d, false), hd, Sym2.eq_swap⟩

/-- **Petersen's two-factor theorem for finite multigraphs with loops.** Every finite
`(2 * b)`-regular generalized graph without semi-edges admits a `(0, b)`-factorization into `b`
pairwise disjoint cycle `2`-factors. -/
theorem exists_hasABFactorization_zero_of_even [Finite V] [Finite D]
    {G : SemiEdgeGraph V D} {b : ℕ} (hns : G.NoSemiEdges)
    (hreg : G.IsRegularOfDegree (2 * b)) :
    G.HasABFactorization 0 b := by
  classical
  obtain ⟨S, hS_disj, hS_univ, hS_deg⟩ := exists_dart_balanced_orientation hns hreg
  let B := splitBipartiteGraph G S
  have : Finite E(B) := Set.toFinite S
  have : Fintype V(B) := Fintype.ofFinite V(B)
  let L : Finset V(B) := Finset.univ.filter fun x ↦ x.1.2 = false
  let R : Finset V(B) := Finset.univ.filter fun x ↦ x.1.2 = true
  have hLR : B.IsBipartition L R :=
    { disjoint := Finset.disjoint_left.mpr fun x hxL hxR ↦ by
        rw [Finset.mem_filter] at hxL hxR
        exact Bool.false_ne_true (hxL.2.symm.trans hxR.2)
      mem_or_mem := fun x ↦ by
        rcases Bool.dichotomy x.1.2 with hf | ht
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ht⟩)
      isLink := fun {d x y} hlink ↦ by
        rcases Sym2.eq_iff.mp hlink.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, congrArg Prod.snd hx⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, congrArg Prod.snd hy⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, congrArg Prod.snd hx⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, congrArg Prod.snd hy⟩⟩ }
  have hBreg : B.IsRegularOfDegree b := by
    rw [Graph.isRegularOfDegree_def]
    rintro ⟨v, (_ | _)⟩ _
    · have hset : B.incidenceSet (v, false) = G.dartSet v ∩ S := by
        ext d
        exact splitBipartiteGraph_inc_false.trans and_comm
      rw [hset]
      exact (hS_deg v).1
    · have hset : B.incidenceSet (v, true) = {d ∈ S | G.inc (G.mate d) = v} := by
        ext d
        exact splitBipartiteGraph_inc_true
      rw [hset]
      exact (hS_deg v).2
  obtain ⟨P, hPM, hPdisj, hPuniv⟩ := hLR.exists_perfectMatching_decomposition hBreg
  let P_darts : Fin b → Set D := fun j ↦ Subtype.val '' P j
  let C : Fin b → Set D := fun j ↦ P_darts j ∪ G.mate '' P_darts j
  refine hasABFactorization_iff.mpr ⟨Fin.elim0, C, fun i ↦ i.elim0, fun j ↦ ?_,
    fun i ↦ i.elim0, ?_, fun i ↦ i.elim0, ?_⟩
  · refine isCycleTwoFactor_iff.mpr ⟨?_, fun d _ ↦ noSemiEdges_iff.mp hns d, fun v ↦ ?_⟩
    · rw [isMateClosed_def]
      rintro d (hd | ⟨e, he, rfl⟩)
      · exact Or.inr ⟨d, hd, rfl⟩
      · rw [G.mate_mate]
        exact Or.inl he
    · obtain ⟨e_out, ⟨he_outP, he_out_inc⟩, he_out_uniq⟩ :=
        (hPM j).existsUnique_inc ⟨(v, false), trivial⟩
      obtain ⟨e_in, ⟨he_inP, he_in_inc⟩, he_in_uniq⟩ :=
        (hPM j).existsUnique_inc ⟨(v, true), trivial⟩
      have hout_eq : G.dartSet v ∩ P_darts j = {e_out.1} := by
        ext d
        simp only [Set.mem_inter_iff, mem_dartSet, P_darts, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hdv, e, heP, rfl⟩
          exact congrArg Subtype.val
            (he_out_uniq e ⟨heP, splitBipartiteGraph_inc_false.mpr ⟨e.2, hdv⟩⟩)
        · rintro rfl
          exact ⟨(splitBipartiteGraph_inc_false.mp he_out_inc).2, e_out, he_outP, rfl⟩
      have hin_eq : G.dartSet v ∩ (G.mate '' P_darts j) = {G.mate e_in.1} := by
        ext d
        simp only [Set.mem_inter_iff, mem_dartSet, P_darts, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hdv, _, ⟨e, heP, rfl⟩, rfl⟩
          exact congrArg (fun x : E(B) ↦ G.mate x.1)
            (he_in_uniq e ⟨heP, splitBipartiteGraph_inc_true.mpr ⟨e.2, hdv⟩⟩)
        · rintro rfl
          exact ⟨(splitBipartiteGraph_inc_true.mp he_in_inc).2, e_in.1, ⟨e_in, he_inP, rfl⟩, rfl⟩
      have hpair : G.dartSet v ∩ C j = {e_out.1, G.mate e_in.1} := by
        rw [Set.inter_union_distrib_left, hout_eq, hin_eq, Set.singleton_union]
      have hne : e_out.1 ≠ G.mate e_in.1 := fun heq ↦
        Set.disjoint_left.mp hS_disj e_out.2 ⟨e_in.1, e_in.2, heq.symm⟩
      rw [hpair, Set.encard_pair hne]
  · intro i j hij
    rw [Function.onFun_apply]
    have hd_sub : Disjoint (P_darts i) (P_darts j) :=
      (Set.disjoint_image_iff Subtype.val_injective).mpr (hPdisj hij)
    have hd_mate : Disjoint (G.mate '' P_darts i) (G.mate '' P_darts j) :=
      (Set.disjoint_image_iff G.mate_injective).mpr hd_sub
    have hsub : ∀ k, P_darts k ⊆ S := by
      rintro k _ ⟨e, _, rfl⟩
      exact e.2
    have hd_lr : Disjoint (P_darts i) (G.mate '' P_darts j) :=
      hS_disj.mono (hsub i) (Set.image_mono (hsub j))
    have hd_rl : Disjoint (G.mate '' P_darts i) (P_darts j) :=
      hS_disj.symm.mono (Set.image_mono (hsub i)) (hsub j)
    exact (hd_sub.union_right hd_lr).union_left (hd_rl.union_right hd_mate)
  · rw [Set.iUnion_of_empty, Set.empty_union]
    refine Set.eq_univ_of_forall fun d ↦ ?_
    have hdS : d ∈ S ∪ G.mate '' S := hS_univ ▸ Set.mem_univ d
    rcases hdS with hd | ⟨e, he, rfl⟩
    · have hmem : (⟨d, hd⟩ : E(B)) ∈ ⋃ j, P j := hPuniv ▸ Set.mem_univ _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨j, Or.inl ⟨⟨d, hd⟩, hj, rfl⟩⟩
    · have hmem : (⟨e, he⟩ : E(B)) ∈ ⋃ j, P j := hPuniv ▸ Set.mem_univ _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨j, Or.inr ⟨e, ⟨⟨e, he⟩, hj, rfl⟩, rfl⟩⟩

/-- Parity form of Petersen's two-factor theorem: every finite `d`-regular generalized graph with
`Even d` and no semi-edges admits a `(0, d / 2)`-factorization. -/
theorem exists_hasABFactorization_of_even [Finite V] [Finite D]
    {G : SemiEdgeGraph V D} {d : ℕ} (hd : Even d) (hns : G.NoSemiEdges)
    (hreg : G.IsRegularOfDegree d) :
    G.HasABFactorization 0 (d / 2) := by
  obtain ⟨b, rfl⟩ := hd
  rw [← Nat.two_mul] at hreg ⊢
  rw [Nat.mul_div_right b Nat.zero_lt_two]
  exact exists_hasABFactorization_zero_of_even hns hreg

/-- Every generalized graph admitting a `(0, b)`-factorization has no semi-edges. -/
theorem HasABFactorization.noSemiEdges_of_zero {G : SemiEdgeGraph V D} {b : ℕ}
    (h : G.HasABFactorization 0 b) : G.NoSemiEdges := by
  obtain ⟨F, C, _, hC, _, _, _, huniv⟩ := hasABFactorization_iff.mp h
  rw [noSemiEdges_iff]
  intro d hs
  have hd : d ∈ (⋃ i, F i) ∪ (⋃ j, C j) := huniv ▸ Set.mem_univ d
  rcases hd with hdF | hdC
  · obtain ⟨i, _⟩ := Set.mem_iUnion.mp hdF
    exact i.elim0
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hdC
    exact (hC j).not_isSemiEdge hj hs

/-- On a finite `(2 * b)`-regular generalized graph, a `(0, b)`-factorization exists if and only if
the graph has no semi-edges. -/
theorem hasABFactorization_zero_iff_noSemiEdges [Finite V] [Finite D]
    {G : SemiEdgeGraph V D} {b : ℕ} (hreg : G.IsRegularOfDegree (2 * b)) :
    G.HasABFactorization 0 b ↔ G.NoSemiEdges :=
  ⟨HasABFactorization.noSemiEdges_of_zero,
    fun hns ↦ exists_hasABFactorization_zero_of_even hns hreg⟩

end Petersen

/-! ### 3. Odd-degree semi-edge-absorbing one-factorizations -/

section OddFactorization

variable {V : Type u} {D : Type v}

/-- Deleting a semi-edge-absorbing `1`-factor `F₀` from a finite `(2 * b + 1)`-regular generalized
graph `G` decomposes the remaining darts `D \ F₀` into `b` pairwise disjoint cycle `2`-factors of
`G`. -/
theorem exists_cycleTwoFactors_of_isOneFactor [Finite V] [Finite D]
    {G : SemiEdgeGraph V D} {b : ℕ} {F₀ : Set D}
    (hreg : G.IsRegularOfDegree (2 * b + 1)) (hF₀ : G.IsOneFactor F₀)
    (hsemi : ∀ d, G.IsSemiEdge d → d ∈ F₀) :
    ∃ C : Fin b → Set D, (∀ j, G.IsCycleTwoFactor (C j)) ∧
      Pairwise (Disjoint on C) ∧ (∀ j, Disjoint F₀ (C j)) ∧ F₀ ∪ (⋃ j, C j) = Set.univ := by
  let G' := G.deleteDarts F₀ hF₀.isMateClosed
  have hns' : G'.NoSemiEdges := noSemiEdges_deleteDarts_of_subset hF₀.isMateClosed hsemi
  have hreg' : G'.IsRegularOfDegree (2 * b) := isRegularOfDegree_deleteDarts_of_isOneFactor hreg hF₀
  obtain ⟨F', C', _, hC', _, hdC', _, huniv'⟩ :=
    hasABFactorization_iff.mp (exists_hasABFactorization_zero_of_even hns' hreg')
  refine ⟨fun j ↦ Subtype.val '' C' j, fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · refine isCycleTwoFactor_iff.mpr ⟨?_, ?_, fun v ↦ ?_⟩
    · rw [isMateClosed_def]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨G'.mate x, (hC' j).isMateClosed hx, ?_⟩
      exact G.deleteDarts_mate_coe F₀ hF₀.isMateClosed x
    · rintro _ ⟨x, _, rfl⟩ hs
      exact x.2 (hsemi x.1 hs)
    · have hinter :
          G.dartSet v ∩ (Subtype.val '' C' j) = Subtype.val '' (G'.dartSet v ∩ C' j) := by
        ext d
        simp only [Set.mem_inter_iff, mem_dartSet, Set.mem_image, G', deleteDarts_inc]
        constructor
        · rintro ⟨hdv, x, hx, rfl⟩
          exact ⟨x, ⟨hdv, hx⟩, rfl⟩
        · rintro ⟨x, ⟨hxv, hx⟩, rfl⟩
          exact ⟨hxv, x, hx, rfl⟩
      rw [hinter, Subtype.val_injective.encard_image, (hC' j).encard_dartSet_inter v]
  · intro i j hij
    exact (Set.disjoint_image_iff Subtype.val_injective).mpr (hdC' hij)
  · rw [Set.disjoint_left]
    rintro _ hdF ⟨x, _, rfl⟩
    exact x.2 hdF
  · classical
    refine Set.eq_univ_of_forall fun d ↦ ?_
    by_cases hd : d ∈ F₀
    · exact Or.inl hd
    · have hmem : (⟨d, hd⟩ : ↥F₀ᶜ) ∈ (⋃ i, F' i) ∪ (⋃ j, C' j) := huniv' ▸ Set.mem_univ _
      rcases hmem with hF_mem | hC_mem
      · obtain ⟨i, _⟩ := Set.mem_iUnion.mp hF_mem
        exact i.elim0
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hC_mem
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨d, hd⟩, hj, rfl⟩)

/-- Every finite `(2 * b + 1)`-regular generalized graph possessing a `1`-factor that contains all
of its semi-edges admits a `(1, b)`-factorization. -/
theorem exists_hasABFactorization_one_of_isOneFactor [Finite V] [Finite D]
    {G : SemiEdgeGraph V D} {b : ℕ} {F₀ : Set D}
    (hreg : G.IsRegularOfDegree (2 * b + 1)) (hF₀ : G.IsOneFactor F₀)
    (hsemi : ∀ d, G.IsSemiEdge d → d ∈ F₀) :
    G.HasABFactorization 1 b := by
  obtain ⟨C, hC, hdC, hdF₀C, huniv⟩ := exists_cycleTwoFactors_of_isOneFactor hreg hF₀ hsemi
  refine hasABFactorization_iff.mpr ⟨fun _ ↦ F₀, C, fun _ ↦ hF₀, hC,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, hdC, fun _ j ↦ hdF₀C j, ?_⟩
  rwa [Set.iUnion_const]

/-- Odd-degree parity wrapper: every finite `d`-regular generalized graph with `Odd d` possessing a
`1`-factor that contains every semi-edge admits a `(1, (d - 1) / 2)`-factorization. -/
theorem exists_hasABFactorization_of_odd [Finite V] [Finite D]
    {G : SemiEdgeGraph V D} {d : ℕ} {F₀ : Set D} (hd : Odd d)
    (hreg : G.IsRegularOfDegree d) (hF₀ : G.IsOneFactor F₀)
    (hsemi : ∀ d, G.IsSemiEdge d → d ∈ F₀) :
    G.HasABFactorization 1 ((d - 1) / 2) := by
  obtain ⟨b, rfl⟩ := hd
  rw [Nat.add_sub_cancel, Nat.mul_div_right b Nat.zero_lt_two]
  exact exists_hasABFactorization_one_of_isOneFactor hreg hF₀ hsemi

/-- In any generalized graph admitting a `(1, b)`-factorization, the unique `1`-factor of that
factorization necessarily contains every semi-edge of the graph. -/
theorem HasABFactorization.exists_isOneFactor_semiEdge_subset
    {G : SemiEdgeGraph V D} {b : ℕ} (h : G.HasABFactorization 1 b) :
    ∃ F₀ : Set D, G.IsOneFactor F₀ ∧ ∀ d : D, G.IsSemiEdge d → d ∈ F₀ := by
  obtain ⟨F, C, hF, hC, _, _, _, huniv⟩ := hasABFactorization_iff.mp h
  refine ⟨F 0, hF 0, fun d hs ↦ ?_⟩
  have hd : d ∈ (⋃ i, F i) ∪ (⋃ j, C j) := huniv ▸ Set.mem_univ d
  rcases hd with hdF | hdC
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hdF
    rwa [Subsingleton.elim i 0] at hi
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hdC
    exact False.elim ((hC j).not_isSemiEdge hj hs)

/-- On a finite `(2 * b + 1)`-regular generalized graph, a `(1, b)`-factorization exists if and only
if the graph possesses a `1`-factor containing every semi-edge. -/
theorem hasABFactorization_one_iff_exists_isOneFactor [Finite V] [Finite D]
    {G : SemiEdgeGraph V D} {b : ℕ} (hreg : G.IsRegularOfDegree (2 * b + 1)) :
    G.HasABFactorization 1 b ↔
      ∃ F₀ : Set D, G.IsOneFactor F₀ ∧ ∀ d : D, G.IsSemiEdge d → d ∈ F₀ :=
  ⟨HasABFactorization.exists_isOneFactor_semiEdge_subset,
    fun ⟨_, hF₀, hsemi⟩ ↦ exists_hasABFactorization_one_of_isOneFactor hreg hF₀ hsemi⟩

end OddFactorization

/-! ### 4. Concrete witnesses and hypothesis-sharpness checks -/

section Benchmarks

/-- Petersen's two-factor theorem decomposes the `(2 * b)`-regular dipole `dipole (2 * b)` into `b`
pairwise disjoint cycle `2`-factors. -/
theorem hasABFactorization_zero_dipole_two_mul (b : ℕ) :
    (dipole (2 * b)).HasABFactorization 0 b :=
  exists_hasABFactorization_zero_of_even (noSemiEdges_dipole (2 * b))
    (isRegularOfDegree_dipole (2 * b))

/-- Sharpness of `NoSemiEdges` in Petersen's two-factor theorem: `bouquet 0 2` is finite and
`2`-regular (`2 * 1`), but has semi-edges and admits no `(0, 1)`-factorization. -/
theorem not_hasABFactorization_zero_one_bouquet_zero_two :
    ¬ (bouquet 0 2).HasABFactorization 0 1 := by
  intro h
  exact noSemiEdges_iff.mp h.noSemiEdges_of_zero (Sum.inr 0) (isSemiEdge_bouquet_inr 0 2 0)

/-- Sharpness of the semi-edge-absorbing `1`-factor hypothesis for odd regular degree: the single
vertex `3`-regular graph `bouquet 0 3` with three semi-edges has no `1`-factor containing all of its
semi-edges. -/
theorem not_exists_isOneFactor_semiEdge_subset_bouquet_zero_three :
    ¬ ∃ F₀ : Set (Fin 0 × Bool ⊕ Fin 3),
      (bouquet 0 3).IsOneFactor F₀ ∧ ∀ d, (bouquet 0 3).IsSemiEdge d → d ∈ F₀ := by
  rintro ⟨F₀, hF₀, hsemi⟩
  have h₀ : Sum.inr (0 : Fin 3) = hF₀.dartAt () :=
    hF₀.dartAt_unique (hsemi (Sum.inr 0) (isSemiEdge_bouquet_inr 0 3 0)) rfl
  have h₁ : Sum.inr (1 : Fin 3) = hF₀.dartAt () :=
    hF₀.dartAt_unique (hsemi (Sum.inr 1) (isSemiEdge_bouquet_inr 0 3 1)) rfl
  have heq : (0 : Fin 3) = 1 := Sum.inr.inj (h₀.trans h₁.symm)
  omega

/-- Consequently, the finite `3`-regular graph `bouquet 0 3` admits no `(1, 1)`-factorization. -/
theorem not_hasABFactorization_one_one_bouquet_zero_three :
    ¬ (bouquet 0 3).HasABFactorization 1 1 := fun h ↦
  not_exists_isOneFactor_semiEdge_subset_bouquet_zero_three h.exists_isOneFactor_semiEdge_subset

end Benchmarks

end SemiEdgeGraph

end PaperLib
