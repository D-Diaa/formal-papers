/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Descriptive.BorelGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.Perfect

import Mathlib.Logic.Equiv.List
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.CantorSet
import TauCeti.SetTheory.Descriptive.PerfectSet
import TauCeti.Topology.Perfect

/-!
# $F_\sigma$ Simple Graphs, the Kubiś–Vejnar Theorem, and Borel Hypergraph Principles

This module develops $F_\sigma$ simple graphs, a Baire-category obstruction to compact perfect
cliques, Kubiś and Vejnar's construction under standard Lean axioms of an $F_\sigma$ simple graph on
Cantor space with an $\aleph_1$-sized clique and no nonempty perfect clique, and Borel $n$-ary
hypergraphs together with the canonical set-theoretically independent principles of Shelah and
Kubiś–Shelah.

## Main definitions

- `SimpleGraph.IsFSigmaGraph`: $F_\sigma$ simple graphs (`IsBoldfaceSigma0 2 G.adjSet`).
- `Descriptive.IsHypergraph`, `Descriptive.IsHypergraphClique`, `Descriptive.IsBorelHypergraph`:
  $n$-ary symmetric irreflexive hypergraphs, hypergraph cliques, and Borel $n$-ary hypergraphs.
- `Descriptive.ShelahFSigmaCliquePrinciple`: Shelah's $F_\sigma$ clique principle on `ℕ → Bool`.
- `Descriptive.KubisShelahHypergraphPrinciple`,
  `Descriptive.KubisShelahFiniteHypergraphPrinciple`: single-arity and simultaneous multi-arity
  Kubiś–Shelah Borel hypergraph coloring principles.

## Main results

- `SimpleGraph.isFSigmaGraph_iff_exists_isClosed`,
  `SimpleGraph.IsFSigmaGraph.exists_monotone_isClosed_adjSet`,
  `SimpleGraph.IsFSigmaGraph.isBorelGraph`, `SimpleGraph.IsFSigmaGraph.comap`,
  `Homeomorph.isFSigmaGraph_comap_iff`, `Descriptive.isFSigmaGraph_top_cantor`:
  closed-union characterization, monotone closed-graph exhaustion, Borel measurability, continuous
  pullback, and Cantor-space witness for $F_\sigma$ simple graphs.
- `SimpleGraph.not_exists_compact_perfect_isClique_of_countable_continuousOn_cover`:
  Baire-category obstruction ruling out nonempty compact perfect cliques under countable continuous
  covers on closed sets.
- `Descriptive.exists_isFSigmaGraph_aleph_one_isClique_no_perfect`:
  Kubiś–Vejnar's theorem under standard Lean axioms via transfinite recursion on $\omega_1$.
- `Descriptive.isBorelHypergraph_injective`,
  `Descriptive.shelahFSigmaCliquePrinciple_of_continuumHypothesis`,
  `Descriptive.kubisShelahHypergraphPrinciple_of_continuumHypothesis`,
  `Descriptive.KubisShelahFiniteHypergraphPrinciple.kubisShelahHypergraphPrinciple`,
  `Descriptive.kubisShelahFiniteHypergraphPrinciple_of_continuumHypothesis`,
  `Descriptive.exists_isBorelHypergraph_aleph_two_clique_and_perfect_cantor`,
  `Descriptive.exists_finite_borelHypergraph_aleph_two_clique_and_perfect_cantor`:
  Borel hypergraph closure, implications under `Cardinal.ContinuumHypothesis`, and Cantor-space
  non-vacuity witnesses when `Cardinal.aleph 2 ≤ Cardinal.continuum`.

## References

- T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line*,
  A K Peters, Wellesley, MA, 1995, ISBN 1-56881-044-X, DOI 10.1201/9781439863466.
- W. Kubiś and S. Shelah, *Analytic colorings*,
  Ann. Pure Appl. Logic **121** (2003), no. 2–3, 145–161, DOI 10.1016/S0168-0072(02)00110-0.
- W. Kubiś and B. Vejnar, *Covering an uncountable square by countably many continuous functions*,
  Proc. Amer. Math. Soc. **140** (2012), 4359–4368,
  DOI 10.1090/S0002-9939-2012-11292-4, arXiv:0710.1402.
- S. Shelah, *Proper and Improper Forcing*, 2nd ed., Springer-Verlag, Berlin, 1998,
  ISBN 978-3-540-51700-9, DOI 10.1007/978-3-662-12831-2.
- S. Shelah, *Borel sets with large squares*, Fund. Math. **159** (1999), no. 1, 1–50.
-/

public section

open Cardinal Filter Function Set Topology

namespace SimpleGraph

section FSigmaGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A simple graph `G : SimpleGraph X` on a topological space `X` is an **$F_\sigma$ simple
graph** (`G.IsFSigmaGraph`) if its adjacency set `G.adjSet` belongs to the boldface class
$\boldsymbol{\Sigma}^0_2(X \times X)$. -/
@[expose]
def IsFSigmaGraph (G : SimpleGraph X) : Prop :=
  PaperLib.Descriptive.IsBoldfaceSigma0 2 G.adjSet

/-- Definitional unfolding of `SimpleGraph.IsFSigmaGraph`. -/
lemma isFSigmaGraph_def (G : SimpleGraph X) :
    G.IsFSigmaGraph = PaperLib.Descriptive.IsBoldfaceSigma0 2 G.adjSet :=
  rfl

/-- Characterization of `SimpleGraph.IsFSigmaGraph` via `PaperLib.Descriptive.IsBoldfaceSigma0 2`.
-/
@[simp, grind =]
lemma isFSigmaGraph_iff {G : SimpleGraph X} :
    G.IsFSigmaGraph ↔ PaperLib.Descriptive.IsBoldfaceSigma0 2 G.adjSet :=
  Iff.rfl

/-- A simple graph `G` is an $F_\sigma$ simple graph if and only if its adjacency set `G.adjSet`
is a countable union of closed subsets of `X × X`. -/
theorem isFSigmaGraph_iff_exists_isClosed {G : SimpleGraph X} :
    G.IsFSigmaGraph ↔
      ∃ F : ℕ → Set (X × X), (∀ m : ℕ, IsClosed (F m)) ∧ G.adjSet = ⋃ m : ℕ, F m :=
  PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed

/-- The empty graph `⊥ : SimpleGraph X` is an $F_\sigma$ simple graph on every topological space
`X`. -/
@[grind .]
lemma isFSigmaGraph_bot : (⊥ : SimpleGraph X).IsFSigmaGraph := by
  have heq : (⊥ : SimpleGraph X).adjSet = ∅ := by
    ext p
    simp [mem_adjSet]
  rw [isFSigmaGraph_iff, heq]
  exact PaperLib.Descriptive.IsBoldfaceSigma0.empty

/-- Finite union (`G ⊔ H`) of $F_\sigma$ simple graphs is an $F_\sigma$ simple graph. -/
lemma IsFSigmaGraph.sup {G H : SimpleGraph X} (hG : G.IsFSigmaGraph) (hH : H.IsFSigmaGraph) :
    (G ⊔ H).IsFSigmaGraph := by
  have heq : (G ⊔ H).adjSet = G.adjSet ∪ H.adjSet := by
    ext p
    simp [mem_adjSet]
  rw [isFSigmaGraph_iff, heq]
  exact hG.union hH

/-- Every $F_\sigma$ simple graph `G : SimpleGraph X` admits a monotone sequence of simple graphs
`G_seq : ℕ → SimpleGraph X` with closed adjacency sets `(G_seq m).adjSet` exhausting `G.Adj`. -/
theorem IsFSigmaGraph.exists_monotone_isClosed_adjSet {G : SimpleGraph X} (hG : G.IsFSigmaGraph) :
    ∃ G_seq : ℕ → SimpleGraph X,
      Monotone G_seq ∧
      (∀ m : ℕ, IsClosed (G_seq m).adjSet) ∧
      ∀ x y : X, G.Adj x y ↔ ∃ m : ℕ, (G_seq m).Adj x y := by
  obtain ⟨F, hF_closed, hF_union⟩ := isFSigmaGraph_iff_exists_isClosed.mp hG
  let F' : ℕ → Set (X × X) := fun k ↦ F k ∪ Prod.swap ⁻¹' (F k)
  have hF'_closed : ∀ k : ℕ, IsClosed (F' k) := fun k ↦
    (hF_closed k).union ((hF_closed k).preimage continuous_swap)
  have hF'_sub : ∀ k : ℕ, F' k ⊆ G.adjSet := by
    rintro k ⟨x, y⟩ (hxy | hyx)
    · rw [hF_union]
      exact Set.mem_iUnion.mpr ⟨k, hxy⟩
    · have hadj : (y, x) ∈ G.adjSet := by
        rw [hF_union]
        exact Set.mem_iUnion.mpr ⟨k, hyx⟩
      exact mem_adjSet.mpr (mem_adjSet.mp hadj).symm
  let A : ℕ → Set (X × X) := fun m ↦ ⋃ k ∈ Finset.range (m + 1), F' k
  have hA_closed : ∀ m : ℕ, IsClosed (A m) := fun m ↦
    (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦ hF'_closed k
  have hA_symm : ∀ m : ℕ, ∀ x y : X, (x, y) ∈ A m → (y, x) ∈ A m := by
    intro m x y hxy
    simp only [A, Set.mem_iUnion, exists_prop] at hxy ⊢
    obtain ⟨k, hk, hxyk⟩ := hxy
    refine ⟨k, hk, ?_⟩
    rcases hxyk with hxyk | hyxk
    · exact Or.inr hxyk
    · exact Or.inl hyxk
  have hA_irrefl : ∀ m : ℕ, ∀ x : X, (x, x) ∉ A m := by
    intro m x hxx
    simp only [A, Set.mem_iUnion, exists_prop] at hxx
    obtain ⟨k, -, hxxk⟩ := hxx
    exact G.loopless.irrefl x (mem_adjSet.mp (hF'_sub k hxxk))
  let G_seq : ℕ → SimpleGraph X := fun m ↦
    { Adj := fun x y ↦ (x, y) ∈ A m
      symm := ⟨fun x y h ↦ hA_symm m x y h⟩
      loopless := ⟨fun x h ↦ hA_irrefl m x h⟩ }
  refine ⟨G_seq, ?_, ?_, ?_⟩
  · intro m₁ m₂ hm x y hxy
    simp only [G_seq, A, Set.mem_iUnion, exists_prop] at hxy ⊢
    obtain ⟨k, hk, hxyk⟩ := hxy
    exact ⟨k, Finset.range_mono (Nat.add_le_add_right hm 1) hk, hxyk⟩
  · intro m
    have heq : (G_seq m).adjSet = A m := by
      ext ⟨x, y⟩
      simp [G_seq, mem_adjSet]
    rw [heq]
    exact hA_closed m
  · intro x y
    constructor
    · intro hxy
      have hmem : (x, y) ∈ G.adjSet := mem_adjSet.mpr hxy
      rw [hF_union, Set.mem_iUnion] at hmem
      obtain ⟨k, hxk⟩ := hmem
      refine ⟨k, ?_⟩
      change (x, y) ∈ A k
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.self_mem_range_succ k, Or.inl hxk⟩
    · rintro ⟨m, hxy⟩
      change (x, y) ∈ A m at hxy
      simp only [A, Set.mem_iUnion, exists_prop] at hxy
      obtain ⟨k, -, hxyk⟩ := hxy
      exact mem_adjSet.mp (hF'_sub k hxyk)

/-- On a second-countable topological space equipped with an `[OpensMeasurableSpace X]`
σ-algebra, every $F_\sigma$ simple graph is a Borel graph. -/
theorem IsFSigmaGraph.isBorelGraph [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {G : SimpleGraph X} (hG : G.IsFSigmaGraph) : G.IsBorelGraph := by
  rw [isBorelGraph_iff, ← adjSet_def]
  exact (isFSigmaGraph_iff.mp hG).measurableSet

/-- Pullback of an $F_\sigma$ simple graph along any continuous map `f : Y → X` (in particular,
along any continuous injection or topological embedding) is an $F_\sigma$ simple graph. -/
theorem IsFSigmaGraph.comap {G : SimpleGraph X} (hG : G.IsFSigmaGraph) {f : Y → X}
    (hf : Continuous f) : (G.comap f).IsFSigmaGraph := by
  have heq : (G.comap f).adjSet = (Prod.map f f) ⁻¹' G.adjSet := by
    ext ⟨y₁, y₂⟩
    simp [mem_adjSet]
  rw [isFSigmaGraph_iff, heq]
  exact (isFSigmaGraph_iff.mp hG).preimage (hf.prodMap hf)

/-- Pulling back a simple graph along a homeomorphism preserves `SimpleGraph.IsFSigmaGraph`. -/
@[grind =]
theorem _root_.Homeomorph.isFSigmaGraph_comap_iff (e : Y ≃ₜ X) {G : SimpleGraph X} :
    (G.comap e).IsFSigmaGraph ↔ G.IsFSigmaGraph := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap e.continuous⟩
  have h' := h.comap e.symm.continuous
  rwa [comap_comap, e.self_comp_symm, comap_id] at h'

end FSigmaGraph

section BaireObstruction

/-- **Baire category clique obstruction**: if `X` is a Hausdorff topological space and `G` is a
simple graph whose edges are covered symmetrically by countably many graphs of maps `fn k` that
are continuous on closed subsets `F k ⊆ X`, then `G` has no nonempty compact perfect clique. -/
theorem not_exists_compact_perfect_isClique_of_countable_continuousOn_cover
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {F : ℕ → Set X} (hF : ∀ k : ℕ, IsClosed (F k))
    {fn : ℕ → X → X} (hfn : ∀ k : ℕ, ContinuousOn (fn k) (F k))
    {G : SimpleGraph X}
    (hcov : ∀ ⦃x y : X⦄, G.Adj x y →
      ∃ k : ℕ, (x ∈ F k ∧ fn k x = y) ∨ (y ∈ F k ∧ fn k y = x)) :
    ¬ ∃ P : Set X, P.Nonempty ∧ IsCompact P ∧ Perfect P ∧ G.IsClique P := by
  rintro ⟨P, hPne, hPcomp, hPperf, hPclique⟩
  have : CompactSpace P := isCompact_iff_compactSpace.mp hPcomp
  have : Nonempty P := hPne.to_subtype
  have : BaireSpace (P × P) := BaireSpace.of_t2Space_locallyCompactSpace
  have hopen_nontrivial :
      ∀ U : Set P, IsOpen U → U.Nonempty → ∃ a b : P, a ∈ U ∧ b ∈ U ∧ a ≠ b := by
    intro U hU ⟨a, haU⟩
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hU
    have haV : a.1 ∈ V := by
      rw [← hV_eq] at haU
      exact haU
    obtain ⟨y, ⟨hyV, hyP⟩, hya⟩ :=
      preperfect_iff_nhds.mp hPperf.acc a.1 a.2 V (hV_open.mem_nhds haV)
    refine ⟨a, ⟨y, hyP⟩, haU, ?_, fun heq ↦ hya (congrArg Subtype.val heq).symm⟩
    rw [← hV_eq]
    exact hyV
  let π₁ : P × P → X := fun q ↦ q.1.1
  let π₂ : P × P → X := fun q ↦ q.2.1
  have hπ₁_cont : Continuous π₁ := continuous_subtype_val.comp continuous_fst
  have hπ₂_cont : Continuous π₂ := continuous_subtype_val.comp continuous_snd
  let D : Set (P × P) := {q : P × P | q.1 = q.2}
  let C₁ : ℕ → Set (P × P) := fun k ↦ {q : P × P | q.1.1 ∈ F k ∧ fn k q.1.1 = q.2.1}
  let C₂ : ℕ → Set (P × P) := fun k ↦ {q : P × P | q.2.1 ∈ F k ∧ fn k q.2.1 = q.1.1}
  have hD_closed : IsClosed D := isClosed_diagonal
  have hC₁_closed : ∀ k : ℕ, IsClosed (C₁ k) := fun k ↦ by
    have hpre : IsClosed (π₁ ⁻¹' F k) := (hF k).preimage hπ₁_cont
    have hfn_on : ContinuousOn (fun q : P × P ↦ fn k (π₁ q)) (π₁ ⁻¹' F k) :=
      (hfn k).comp hπ₁_cont.continuousOn fun _ h ↦ h
    exact hpre.isClosed_eq hfn_on hπ₂_cont.continuousOn
  have hC₂_closed : ∀ k : ℕ, IsClosed (C₂ k) := fun k ↦
    (hC₁_closed k).preimage continuous_swap
  have h_int_empty_of_right_unique :
      ∀ S : Set (P × P), (∀ x a b : P, (x, a) ∈ S → (x, b) ∈ S → a = b) → interior S = ∅ := by
    intro S huniq
    rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨U, V, -, hV_open, hq1U, hq2V, hUV⟩ :=
      isOpen_prod_iff.mp isOpen_interior q.1 q.2 hq
    obtain ⟨a, b, haV, hbV, hab⟩ := hopen_nontrivial V hV_open ⟨q.2, hq2V⟩
    exact hab (huniq q.1 a b
      (interior_subset (hUV (Set.mk_mem_prod hq1U haV)))
      (interior_subset (hUV (Set.mk_mem_prod hq1U hbV))))
  have hD_int : interior D = ∅ :=
    h_int_empty_of_right_unique D fun _ _ _ ha hb ↦ ha.symm.trans hb
  have hC₁_int : ∀ k : ℕ, interior (C₁ k) = ∅ := fun k ↦
    h_int_empty_of_right_unique (C₁ k) fun _ _ _ ha hb ↦ Subtype.ext (ha.2.symm.trans hb.2)
  have hC₂_int : ∀ k : ℕ, interior (C₂ k) = ∅ := fun k ↦ by
    have hpre : C₂ k = Homeomorph.prodComm P P ⁻¹' C₁ k := rfl
    rw [hpre, ← (Homeomorph.prodComm P P).preimage_interior, hC₁_int k, Set.preimage_empty]
  let S : Option (Bool × ℕ) → Set (P × P)
    | none => D
    | some (false, k) => C₁ k
    | some (true, k) => C₂ k
  have hS_closed : ∀ i : Option (Bool × ℕ), IsClosed (S i) := by
    rintro (_ | ⟨b, k⟩)
    · exact hD_closed
    · cases b
      · exact hC₁_closed k
      · exact hC₂_closed k
  have hS_nwd : ∀ i : Option (Bool × ℕ), IsNowhereDense (S i) := fun i ↦ by
    rw [(hS_closed i).isNowhereDense_iff]
    rcases i with _ | ⟨b, k⟩
    · exact hD_int
    · cases b
      · exact hC₁_int k
      · exact hC₂_int k
  have hS_cov : (⋃ i : Option (Bool × ℕ), S i) = Set.univ := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hq : q.1 = q.2
    · exact ⟨none, hq⟩
    · have hne : q.1.1 ≠ q.2.1 := fun h ↦ hq (Subtype.ext h)
      obtain ⟨k, ⟨hx, hfx⟩ | ⟨hy, hfy⟩⟩ := hcov (hPclique q.1.2 q.2.2 hne)
      · exact ⟨some (false, k), hx, hfx⟩
      · exact ⟨some (true, k), hy, hfy⟩
  have hint_empty : interior (⋃ i : Option (Bool × ℕ), S i) = ∅ :=
    interior_iUnion_of_isClosed hS_closed hS_nwd
  rw [hS_cov, interior_univ] at hint_empty
  exact Set.univ_nonempty.ne_empty hint_empty

end BaireObstruction

end SimpleGraph

namespace Descriptive

open PaperLib.Descriptive

section KubisVejnar

private abbrev CantorList : Type := List ℕ → Bool

private def listShift (k : ℕ) (u : CantorList) : CantorList :=
  fun s ↦ u (k :: s)

private lemma continuous_listShift (k : ℕ) : Continuous (listShift k) :=
  continuous_pi fun s ↦ continuous_apply (k :: s)

private def kvGraph : SimpleGraph CantorList where
  Adj u v := u ≠ v ∧ ∃ k : ℕ, listShift k u = v ∨ listShift k v = u
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (fun _ ↦ Or.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma kvGraph_adj_iff {u v : CantorList} :
    kvGraph.Adj u v ↔ u ≠ v ∧ ∃ k : ℕ, listShift k u = v ∨ listShift k v = u :=
  Iff.rfl

private lemma isClosed_pi_bool_apply_ne_apply {ι : Type*} (i : ι) :
    IsClosed {q : (ι → Bool) × (ι → Bool) | q.1 i ≠ q.2 i} :=
  (isClosed_discrete {b : Bool × Bool | b.1 ≠ b.2}).preimage
    (f := fun q : (ι → Bool) × (ι → Bool) ↦ (q.1 i, q.2 i))
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

private lemma isFSigmaGraph_kvGraph : kvGraph.IsFSigmaGraph := by
  rw [SimpleGraph.isFSigmaGraph_iff]
  let piece : ℕ × List ℕ → Set (CantorList × CantorList) := fun p ↦
    {q : CantorList × CantorList |
      q.1 p.2 ≠ q.2 p.2 ∧ (listShift p.1 q.1 = q.2 ∨ listShift p.1 q.2 = q.1)}
  have hpiece_closed : ∀ p : ℕ × List ℕ, IsClosed (piece p) := fun ⟨k, s⟩ ↦ by
    have hsh₁ : IsClosed {q : CantorList × CantorList | listShift k q.1 = q.2} :=
      isClosed_eq ((continuous_listShift k).comp continuous_fst) continuous_snd
    have hsh₂ : IsClosed {q : CantorList × CantorList | listShift k q.2 = q.1} :=
      isClosed_eq ((continuous_listShift k).comp continuous_snd) continuous_fst
    exact (isClosed_pi_bool_apply_ne_apply s).inter (hsh₁.union hsh₂)
  have heq : kvGraph.adjSet = ⋃ p : ℕ × List ℕ, piece p := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_adjSet, kvGraph_adj_iff, Set.mem_iUnion, Prod.exists, piece,
      Set.mem_ofPred_eq, ne_eq, Function.ne_iff]
    constructor
    · rintro ⟨⟨s, hs⟩, k, hk⟩
      exact ⟨k, s, hs, hk⟩
    · rintro ⟨k, s, hs, hk⟩
      exact ⟨⟨s, hs⟩, k, hk⟩
  rw [heq]
  exact IsBoldfaceSigma0.iUnion fun p ↦
    (isBoldfacePi0_one_iff.mpr (hpiece_closed p)).isBoldfaceSigma0_succ

private lemma not_exists_perfect_isClique_kvGraph :
    ¬ ∃ P : Set CantorList, P.Nonempty ∧ Perfect P ∧ kvGraph.IsClique P := by
  rintro ⟨P, hPne, hPperf, hPclique⟩
  exact SimpleGraph.not_exists_compact_perfect_isClique_of_countable_continuousOn_cover
    (F := fun _ : ℕ ↦ Set.univ) (fun _ ↦ isClosed_univ)
    (fn := listShift) (fun k ↦ (continuous_listShift k).continuousOn)
    (G := kvGraph) (fun _ _ hadj ↦ by
      obtain ⟨k, hk | hk⟩ := hadj.2
      · exact ⟨k, Or.inl ⟨Set.mem_univ _, hk⟩⟩
      · exact ⟨k, Or.inr ⟨Set.mem_univ _, hk⟩⟩)
    ⟨P, hPne, hPperf.closed.isCompact, hPperf, hPclique⟩

private abbrev Omega1 : Type := (Ordinal.omega 1 : Ordinal.{0}).ToType

private noncomputable def omega1Zero : Omega1 :=
  Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩

private lemma omega1Zero_le (α : Omega1) : omega1Zero ≤ α := by
  rw [← Ordinal.ToType.mk.symm.le_iff_le, omega1Zero, OrderIso.symm_apply_apply]
  exact Subtype.mk_le_mk.mpr (OrderBot.bot_le _)

private lemma countable_Iio_omega1 (α : Omega1) : Countable (Set.Iio α) := by
  let e : Omega1 ≃o Set.Iio (Ordinal.omega 1 : Ordinal.{0}) :=
    Ordinal.ToType.mk.symm
  have hcnt : Countable (Set.Iio (e α).1) :=
    (Cardinal.countable_Iio_of_lt_omega_one (e α).2).to_subtype
  let f : Set.Iio α → Set.Iio (e α).1 := fun β ↦ ⟨(e β.1).1, e.lt_iff_lt.mpr β.2⟩
  have hf : Function.Injective f := fun β₁ β₂ h ↦ by
    have h1 : (e β₁.1).1 = (e β₂.1).1 :=
      congrArg (Subtype.val : Set.Iio (e α).1 → Ordinal.{0}) h
    exact Subtype.ext (e.injective (Subtype.ext h1))
  exact hf.countable

private noncomputable def predSurj (α : Omega1) (hα : omega1Zero < α) : ℕ → {β : Omega1 // β < α} :=
  have : Countable {β : Omega1 // β < α} := countable_Iio_omega1 α
  have : Nonempty {β : Omega1 // β < α} := ⟨⟨omega1Zero, hα⟩⟩
  (exists_surjective_nat {β : Omega1 // β < α}).choose

private lemma surjective_predSurj (α : Omega1) (hα : omega1Zero < α) :
    Function.Surjective (predSurj α hα) :=
  have : Countable {β : Omega1 // β < α} := countable_Iio_omega1 α
  have : Nonempty {β : Omega1 // β < α} := ⟨⟨omega1Zero, hα⟩⟩
  (exists_surjective_nat {β : Omega1 // β < α}).choose_spec

private noncomputable def kvPointStep (α : Omega1) (ih : ∀ β < α, CantorList) : CantorList :=
  if hα : omega1Zero < α then
    fun s ↦ match s with
      | [] => false
      | k :: s' => ih (predSurj α hα k).1 (predSurj α hα k).2 s'
  else
    fun _ ↦ true

private noncomputable def kvPoint : Omega1 → CantorList :=
  WellFoundedLT.fix kvPointStep

private lemma kvPoint_eq_step (α : Omega1) :
    kvPoint α = kvPointStep α (fun β _ ↦ kvPoint β) :=
  WellFoundedLT.fix_eq kvPointStep α

private lemma kvPoint_zero : kvPoint omega1Zero = fun _ ↦ true := by
  rw [kvPoint_eq_step, kvPointStep]
  simp

private lemma kvPoint_nil_of_pos {α : Omega1} (hα : omega1Zero < α) : kvPoint α [] = false := by
  rw [kvPoint_eq_step, kvPointStep]
  simp [hα]

private lemma listShift_kvPoint_of_pos {α : Omega1} (hα : omega1Zero < α) (k : ℕ) :
    listShift k (kvPoint α) = kvPoint (predSurj α hα k).1 := by
  funext s
  change kvPoint α (k :: s) = kvPoint (predSurj α hα k).1 s
  rw [kvPoint_eq_step, kvPointStep]
  simp [hα]

private lemma kvPoint_ne_of_lt : ∀ α : Omega1, ∀ β < α, kvPoint β ≠ kvPoint α := fun α ↦
  WellFoundedLT.induction (motive := fun α ↦ ∀ β < α, kvPoint β ≠ kvPoint α) α
    fun α ih β hβα ↦ by
    have hα : omega1Zero < α := (omega1Zero_le β).trans_lt hβα
    rcases eq_or_lt_of_le (omega1Zero_le β) with hβ0 | hβpos
    · rw [← hβ0]
      intro hEq
      have hEval := congrFun hEq []
      rw [kvPoint_zero, kvPoint_nil_of_pos hα] at hEval
      exact Bool.noConfusion hEval
    · obtain ⟨k, hk⟩ := surjective_predSurj α hα ⟨β, hβα⟩
      have hk_val : (predSurj α hα k).1 = β := congrArg Subtype.val hk
      intro hEq
      have hShift : listShift k (kvPoint β) = listShift k (kvPoint α) :=
        congrArg (listShift k) hEq
      rw [listShift_kvPoint_of_pos hβpos k, listShift_kvPoint_of_pos hα k, hk_val] at hShift
      exact ih β hβα (predSurj β hβpos k).1 (predSurj β hβpos k).2 hShift

private lemma injective_kvPoint : Function.Injective kvPoint := by
  intro α β hEq
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact False.elim (kvPoint_ne_of_lt β α hlt hEq)
  · rfl
  · exact False.elim (kvPoint_ne_of_lt α β hgt hEq.symm)

private lemma isClique_range_kvPoint : kvGraph.IsClique (Set.range kvPoint) := by
  rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
  have hαβ : α ≠ β := fun h ↦ hne (congrArg kvPoint h)
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hαβ with hlt | hgt
  · have hβ : omega1Zero < β := (omega1Zero_le α).trans_lt hlt
    obtain ⟨k, hk⟩ := surjective_predSurj β hβ ⟨α, hlt⟩
    refine ⟨k, Or.inr ?_⟩
    rw [listShift_kvPoint_of_pos hβ k, congrArg Subtype.val hk]
  · have hα : omega1Zero < α := (omega1Zero_le β).trans_lt hgt
    obtain ⟨k, hk⟩ := surjective_predSurj α hα ⟨β, hgt⟩
    refine ⟨k, Or.inl ?_⟩
    rw [listShift_kvPoint_of_pos hα k, congrArg Subtype.val hk]

/-- **Kubiś–Vejnar Theorem (2012, Theorem 2.1)** under standard Lean axioms: there exists an
$F_\sigma$ simple graph `G` on Cantor space `ℕ → Bool` admitting a clique `Y` of cardinality
$\aleph_1$ (hence uncountable) while admitting no nonempty perfect clique. -/
theorem exists_isFSigmaGraph_aleph_one_isClique_no_perfect :
    ∃ (G : SimpleGraph (ℕ → Bool)) (Y : Set (ℕ → Bool)),
      G.IsFSigmaGraph ∧
      #Y = Cardinal.aleph 1 ∧
      ¬ Y.Countable ∧
      G.IsClique Y ∧
      ¬ ∃ P : Set (ℕ → Bool), P.Nonempty ∧ Perfect P ∧ G.IsClique P := by
  let e : CantorList ≃ₜ (ℕ → Bool) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) (Denumerable.eqv (List ℕ))
  let G : SimpleGraph (ℕ → Bool) := kvGraph.comap e.symm
  let Y : Set (ℕ → Bool) := e '' Set.range kvPoint
  have hY_card : #Y = Cardinal.aleph 1 := by
    calc
      #Y = #(Set.range kvPoint) := Cardinal.mk_image_eq e.injective
      _ = #Omega1 := by simpa using Cardinal.mk_range_eq_of_injective injective_kvPoint
      _ = Cardinal.aleph 1 := by rw [Cardinal.mk_toType, Ordinal.card_omega]
  refine ⟨G, Y, isFSigmaGraph_kvGraph.comap e.symm.continuous, hY_card, ?_, ?_, ?_⟩
  · intro hYcnt
    have hcard_le : #Y ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hYcnt
    rw [hY_card] at hcard_le
    exact not_lt_of_ge hcard_le Cardinal.aleph0_lt_aleph_one
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv : u ≠ v := fun h ↦ hne (congrArg e h)
    simpa [G] using isClique_range_kvPoint hu hv huv
  · rintro ⟨P, hPne, hPperf, hPclique⟩
    refine not_exists_perfect_isClique_kvGraph ⟨e.symm '' P, hPne.image e.symm,
      e.symm.perfect_image.mpr hPperf, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg e.symm h)
    exact hPclique hx hy hxy

/-- Contrast witness on Cantor space `ℕ → Bool`: the complete graph `⊤` is an $F_\sigma$ simple
graph admitting `Set.univ` as a nonempty perfect clique. -/
theorem isFSigmaGraph_top_cantor :
    (⊤ : SimpleGraph (ℕ → Bool)).IsFSigmaGraph ∧
      (Set.univ : Set (ℕ → Bool)).Nonempty ∧
      Perfect (Set.univ : Set (ℕ → Bool)) ∧
      (⊤ : SimpleGraph (ℕ → Bool)).IsClique Set.univ := by
  refine ⟨?_, Set.univ_nonempty, PerfectSpace.univ_perfect (ℕ → Bool),
    SimpleGraph.IsClique.top Set.univ⟩
  rw [SimpleGraph.isFSigmaGraph_iff]
  have heq : (⊤ : SimpleGraph (ℕ → Bool)).adjSet =
      ⋃ n : ℕ, {q : (ℕ → Bool) × (ℕ → Bool) | q.1 n ≠ q.2 n} := by
    ext ⟨u, v⟩
    simp [SimpleGraph.mem_adjSet, Function.ne_iff]
  rw [heq]
  refine IsBoldfaceSigma0.iUnion fun n ↦
    (isBoldfacePi0_one_iff.mpr (isClosed_pi_bool_apply_ne_apply n)).isBoldfaceSigma0_succ

end KubisVejnar

section Hypergraphs

/-- An **`n`-ary hypergraph** (`Descriptive.IsHypergraph n H`) on a type `X` is a set
`H : Set (Fin n → X)` of `n`-tuples consisting solely of injective tuples and closed under
coordinate permutations `σ : Equiv.Perm (Fin n)`. -/
@[expose]
def IsHypergraph {X : Type*} (n : ℕ) (H : Set (Fin n → X)) : Prop :=
  (∀ ⦃c⦄, c ∈ H → Function.Injective c) ∧
    ∀ ⦃c⦄, c ∈ H → ∀ σ : Equiv.Perm (Fin n), c ∘ σ ∈ H

/-- Definitional unfolding of `Descriptive.IsHypergraph`. -/
lemma isHypergraph_def {X : Type*} (n : ℕ) (H : Set (Fin n → X)) :
    IsHypergraph n H =
      ((∀ ⦃c⦄, c ∈ H → Function.Injective c) ∧
        ∀ ⦃c⦄, c ∈ H → ∀ σ : Equiv.Perm (Fin n), c ∘ σ ∈ H) :=
  rfl

/-- Characterization of `Descriptive.IsHypergraph` via injectivity and permutation invariance. -/
@[simp, grind =]
lemma isHypergraph_iff {X : Type*} {n : ℕ} {H : Set (Fin n → X)} :
    IsHypergraph n H ↔
      (∀ ⦃c⦄, c ∈ H → Function.Injective c) ∧
        ∀ ⦃c⦄, c ∈ H → ∀ σ : Equiv.Perm (Fin n), c ∘ σ ∈ H :=
  Iff.rfl

/-- Every edge `c ∈ H` of an `n`-ary hypergraph `H` is injective. -/
lemma IsHypergraph.injective {X : Type*} {n : ℕ} {H : Set (Fin n → X)} (hH : IsHypergraph n H)
    {c : Fin n → X} (hc : c ∈ H) : Function.Injective c :=
  hH.1 hc

/-- Edges of an `n`-ary hypergraph `H` are closed under coordinate permutations. -/
lemma IsHypergraph.comp_perm {X : Type*} {n : ℕ} {H : Set (Fin n → X)} (hH : IsHypergraph n H)
    {c : Fin n → X} (hc : c ∈ H) (σ : Equiv.Perm (Fin n)) : c ∘ σ ∈ H :=
  hH.2 hc σ

/-- The empty `n`-ary hypergraph `∅` satisfies `IsHypergraph n`. -/
@[grind .]
lemma isHypergraph_empty {X : Type*} (n : ℕ) : IsHypergraph n (∅ : Set (Fin n → X)) :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- The complete `n`-ary hypergraph `{c : Fin n → X | Function.Injective c}` satisfies
`IsHypergraph n`. -/
@[grind .]
lemma isHypergraph_injective (X : Type*) (n : ℕ) :
    IsHypergraph n {c : Fin n → X | Function.Injective c} :=
  ⟨fun _ hc ↦ hc, fun _ hc σ ↦ hc.comp σ.injective⟩

/-- Intersection of two `n`-ary hypergraphs is an `n`-ary hypergraph. -/
lemma IsHypergraph.inter {X : Type*} {n : ℕ} {H₁ H₂ : Set (Fin n → X)}
    (h₁ : IsHypergraph n H₁) (h₂ : IsHypergraph n H₂) : IsHypergraph n (H₁ ∩ H₂) :=
  ⟨fun _ hc ↦ h₁.injective hc.1, fun _ hc σ ↦ ⟨h₁.comp_perm hc.1 σ, h₂.comp_perm hc.2 σ⟩⟩

/-- Union of two `n`-ary hypergraphs is an `n`-ary hypergraph. -/
lemma IsHypergraph.union {X : Type*} {n : ℕ} {H₁ H₂ : Set (Fin n → X)}
    (h₁ : IsHypergraph n H₁) (h₂ : IsHypergraph n H₂) : IsHypergraph n (H₁ ∪ H₂) :=
  ⟨fun _ hc ↦ hc.elim (fun h ↦ h₁.injective h) (fun h ↦ h₂.injective h),
    fun _ hc σ ↦ hc.elim (fun h ↦ Or.inl (h₁.comp_perm h σ))
      (fun h ↦ Or.inr (h₂.comp_perm h σ))⟩

/-- A subset `Y : Set X` is a **hypergraph clique** (`Descriptive.IsHypergraphClique H Y`) for
`H : Set (Fin n → X)` if every injective `n`-tuple taking values in `Y` belongs to `H`. -/
@[expose]
def IsHypergraphClique {X : Type*} {n : ℕ} (H : Set (Fin n → X)) (Y : Set X) : Prop :=
  ∀ c : Fin n → X, Function.Injective c → Set.range c ⊆ Y → c ∈ H

/-- Definitional unfolding of `Descriptive.IsHypergraphClique`. -/
lemma isHypergraphClique_def {X : Type*} {n : ℕ} (H : Set (Fin n → X)) (Y : Set X) :
    IsHypergraphClique H Y =
      (∀ c : Fin n → X, Function.Injective c → Set.range c ⊆ Y → c ∈ H) :=
  rfl

/-- Characterization of `Descriptive.IsHypergraphClique`. -/
@[simp, grind =]
lemma isHypergraphClique_iff {X : Type*} {n : ℕ} {H : Set (Fin n → X)} {Y : Set X} :
    IsHypergraphClique H Y ↔
      ∀ c : Fin n → X, Function.Injective c → Set.range c ⊆ Y → c ∈ H :=
  Iff.rfl

/-- Subset monotonicity for hypergraph cliques: any subset `Y₁ ⊆ Y₂` of a hypergraph clique `Y₂` is
again a hypergraph clique. -/
theorem IsHypergraphClique.mono {X : Type*} {n : ℕ} {H : Set (Fin n → X)} {Y₁ Y₂ : Set X}
    (hY₂ : IsHypergraphClique H Y₂) (hsub : Y₁ ⊆ Y₂) : IsHypergraphClique H Y₁ :=
  fun c hc hr ↦ hY₂ c hc (hr.trans hsub)

/-- Monotonicity of `IsHypergraphClique` with respect to hypergraph inclusion `H₁ ⊆ H₂`. -/
lemma IsHypergraphClique.mono_hypergraph {X : Type*} {n : ℕ} {H₁ H₂ : Set (Fin n → X)}
    {Y : Set X} (hsub : H₁ ⊆ H₂) (hY : IsHypergraphClique H₁ Y) :
    IsHypergraphClique H₂ Y :=
  fun c hc hr ↦ hsub (hY c hc hr)

/-- Every subset `Y : Set X` is a clique for the complete `n`-ary hypergraph
`{c : Fin n → X | Function.Injective c}`. -/
@[grind .]
lemma isHypergraphClique_injective {X : Type*} (n : ℕ) (Y : Set X) :
    IsHypergraphClique {c : Fin n → X | Function.Injective c} Y :=
  fun _ hc _ ↦ hc

/-- Any singleton `{x}` is vacuously a hypergraph clique for every `n`-ary hypergraph with
`2 ≤ n`. -/
lemma isHypergraphClique_singleton {X : Type*} {n : ℕ} (hn : 2 ≤ n) (H : Set (Fin n → X))
    (x : X) : IsHypergraphClique H {x} := by
  intro c hc hr
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have hx0 : c ⟨0, by omega⟩ = x := Set.mem_singleton_iff.mp (hr ⟨_, rfl⟩)
  have hx1 : c ⟨1, by omega⟩ = x := Set.mem_singleton_iff.mp (hr ⟨_, rfl⟩)
  exact False.elim (h01 (hc (hx0.trans hx1.symm)))

/-- An `n`-ary hypergraph `H : Set (Fin n → X)` on a measurable space `X` is a **Borel
hypergraph** (`Descriptive.IsBorelHypergraph n H`) if `IsHypergraph n H` holds and `H` is
measurable in the product σ-algebra on `Fin n → X`. -/
@[expose]
def IsBorelHypergraph {X : Type*} [MeasurableSpace X] (n : ℕ) (H : Set (Fin n → X)) : Prop :=
  IsHypergraph n H ∧ MeasurableSet H

/-- Definitional unfolding of `Descriptive.IsBorelHypergraph`. -/
lemma isBorelHypergraph_def {X : Type*} [MeasurableSpace X] (n : ℕ) (H : Set (Fin n → X)) :
    IsBorelHypergraph n H = (IsHypergraph n H ∧ MeasurableSet H) :=
  rfl

/-- Characterization of `Descriptive.IsBorelHypergraph` via `IsHypergraph` and `MeasurableSet`. -/
@[simp, grind =]
lemma isBorelHypergraph_iff {X : Type*} [MeasurableSpace X] {n : ℕ} {H : Set (Fin n → X)} :
    IsBorelHypergraph n H ↔ IsHypergraph n H ∧ MeasurableSet H :=
  Iff.rfl

/-- Underlying `IsHypergraph` property of a Borel hypergraph. -/
lemma IsBorelHypergraph.isHypergraph {X : Type*} [MeasurableSpace X] {n : ℕ}
    {H : Set (Fin n → X)} (hH : IsBorelHypergraph n H) : IsHypergraph n H :=
  hH.1

/-- Underlying `MeasurableSet` property of a Borel hypergraph. -/
lemma IsBorelHypergraph.measurableSet {X : Type*} [MeasurableSpace X] {n : ℕ}
    {H : Set (Fin n → X)} (hH : IsBorelHypergraph n H) : MeasurableSet H :=
  hH.2

/-- The empty `n`-ary hypergraph `∅` is a Borel hypergraph. -/
@[grind .]
lemma isBorelHypergraph_empty {X : Type*} [MeasurableSpace X] (n : ℕ) :
    IsBorelHypergraph n (∅ : Set (Fin n → X)) :=
  ⟨isHypergraph_empty n, MeasurableSet.empty⟩

/-- In any measurable space with measurable diagonal (`[MeasurableEq X]`), the complete `n`-ary
hypergraph `{c : Fin n → X | Function.Injective c}` is a Borel hypergraph. -/
theorem isBorelHypergraph_injective {X : Type*} [MeasurableSpace X] [MeasurableEq X] (n : ℕ) :
    IsBorelHypergraph n {c : Fin n → X | Function.Injective c} := by
  refine ⟨isHypergraph_injective X n, ?_⟩
  have heq : {c : Fin n → X | Function.Injective c} =
      ⋂ (i : Fin n) (j : Fin n), if i = j then Set.univ else {c : Fin n → X | c i ≠ c j} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hc i j
      split_ifs with hij
      · exact Set.mem_univ _
      · exact fun heq ↦ hij (hc heq)
    · intro hc i j hij
      by_contra hne
      have h := hc i j
      rw [ite_eq_right hne] at h
      exact h hij
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- Intersection of two Borel `n`-ary hypergraphs is a Borel `n`-ary hypergraph. -/
lemma IsBorelHypergraph.inter {X : Type*} [MeasurableSpace X] {n : ℕ} {H₁ H₂ : Set (Fin n → X)}
    (h₁ : IsBorelHypergraph n H₁) (h₂ : IsBorelHypergraph n H₂) :
    IsBorelHypergraph n (H₁ ∩ H₂) :=
  ⟨h₁.isHypergraph.inter h₂.isHypergraph, h₁.measurableSet.inter h₂.measurableSet⟩

/-- Union of two Borel `n`-ary hypergraphs is a Borel `n`-ary hypergraph. -/
lemma IsBorelHypergraph.union {X : Type*} [MeasurableSpace X] {n : ℕ} {H₁ H₂ : Set (Fin n → X)}
    (h₁ : IsBorelHypergraph n H₁) (h₂ : IsBorelHypergraph n H₂) :
    IsBorelHypergraph n (H₁ ∪ H₂) :=
  ⟨h₁.isHypergraph.union h₂.isHypergraph, h₁.measurableSet.union h₂.measurableSet⟩

end Hypergraphs

section IndependentPrinciples

/-- **Shelah's $F_\sigma$ clique principle** (S. Shelah, *Borel sets with large squares*,
Fund. Math. 159(1) (1999), 1–50, Theorem 1.13): there exists an $F_\sigma$ simple graph on Cantor
space `ℕ → Bool` admitting a clique of cardinality continuum `𝔠` while admitting no nonempty
perfect clique.

This set-theoretically independent statement holds under `CH`
(`shelahFSigmaCliquePrinciple_of_continuumHypothesis`), is consistent with `¬ CH` (e.g. `𝔠 = ℵ₂`
in Shelah's forcing model), and fails in the Kubiś–Shelah forcing model. -/
@[expose]
def ShelahFSigmaCliquePrinciple : Prop :=
  ∃ G : SimpleGraph (ℕ → Bool),
    G.IsFSigmaGraph ∧
    (∃ Y : Set (ℕ → Bool), G.IsClique Y ∧ #Y = Cardinal.continuum) ∧
    ¬ ∃ P : Set (ℕ → Bool), P.Nonempty ∧ Perfect P ∧ G.IsClique P

/-- Definitional unfolding of `Descriptive.ShelahFSigmaCliquePrinciple`. -/
lemma shelahFSigmaCliquePrinciple_def :
    ShelahFSigmaCliquePrinciple =
      (∃ G : SimpleGraph (ℕ → Bool),
        G.IsFSigmaGraph ∧
        (∃ Y : Set (ℕ → Bool), G.IsClique Y ∧ #Y = Cardinal.continuum) ∧
        ¬ ∃ P : Set (ℕ → Bool), P.Nonempty ∧ Perfect P ∧ G.IsClique P) :=
  rfl

/-- Characterization of `Descriptive.ShelahFSigmaCliquePrinciple`. -/
@[simp, grind =]
lemma shelahFSigmaCliquePrinciple_iff :
    ShelahFSigmaCliquePrinciple ↔
      ∃ G : SimpleGraph (ℕ → Bool),
        G.IsFSigmaGraph ∧
        (∃ Y : Set (ℕ → Bool), G.IsClique Y ∧ #Y = Cardinal.continuum) ∧
        ¬ ∃ P : Set (ℕ → Bool), P.Nonempty ∧ Perfect P ∧ G.IsClique P :=
  Iff.rfl

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), Shelah's $F_\sigma$ clique
principle follows directly from `exists_isFSigmaGraph_aleph_one_isClique_no_perfect` under
standard Lean axioms. -/
theorem shelahFSigmaCliquePrinciple_of_continuumHypothesis
    (hch : Cardinal.ContinuumHypothesis) : ShelahFSigmaCliquePrinciple := by
  obtain ⟨G, Y, hG_fsigma, hY_card, -, hY_clique, hno_perf⟩ :=
    exists_isFSigmaGraph_aleph_one_isClique_no_perfect
  have hch_eq : Cardinal.continuum.{0} = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff.mp hch
  exact ⟨G, hG_fsigma, ⟨Y, hY_clique, hY_card.trans hch_eq.symm⟩, hno_perf⟩

universe u

/-- **Kubiś–Shelah hypergraph coloring principle** (W. Kubiś and S. Shelah, *Analytic colorings*,
Ann. Pure Appl. Logic 121(2–3) (2003), 145–161, Proposition 3.4): for every `n ≥ 2` and every Borel
`n`-ary hypergraph `H` on a Polish space `X` admitting a clique of cardinality `ℵ₂`, there exists
a nonempty perfect clique `P ⊆ X` for `H`.

This set-theoretically independent principle holds vacuously on `Type 0` under `CH` and is
consistent with `¬ CH` (e.g., via forcing with `ℵ₂ ≤ 𝔠`). -/
@[expose]
def KubisShelahHypergraphPrinciple : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n →
    ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (H : Set (Fin n → X)),
      IsBorelHypergraph n H →
      (∃ Y : Set X, IsHypergraphClique H Y ∧ #Y = Cardinal.aleph 2) →
      ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ IsHypergraphClique H P

/-- Definitional unfolding of `Descriptive.KubisShelahHypergraphPrinciple`. -/
lemma kubisShelahHypergraphPrinciple_def :
    KubisShelahHypergraphPrinciple.{u} =
      (∀ ⦃n : ℕ⦄, 2 ≤ n →
        ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
          (H : Set (Fin n → X)),
          IsBorelHypergraph n H →
          (∃ Y : Set X, IsHypergraphClique H Y ∧ #Y = (Cardinal.aleph 2 : Cardinal.{u})) →
          ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ IsHypergraphClique H P) :=
  rfl

/-- Characterization of `Descriptive.KubisShelahHypergraphPrinciple`. -/
@[simp, grind =]
lemma kubisShelahHypergraphPrinciple_iff :
    KubisShelahHypergraphPrinciple.{u} ↔
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
          (H : Set (Fin n → X)),
          IsBorelHypergraph n H →
          (∃ Y : Set X, IsHypergraphClique H Y ∧ #Y = (Cardinal.aleph 2 : Cardinal.{u})) →
          ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ IsHypergraphClique H P :=
  Iff.rfl

private lemma false_of_polish_subset_aleph_two_of_ch (hch : Cardinal.ContinuumHypothesis)
    (X : Type 0) [TopologicalSpace X] [PolishSpace X] {Y : Set X}
    (hY : #Y = Cardinal.aleph 2) : False := by
  have huniv : MeasureTheory.AnalyticSet (Set.univ : Set X) := by
    simpa [Set.range_id] using
      MeasureTheory.analyticSet_range_of_polishSpace (continuous_id : Continuous (id : X → X))
  have hle_cont : #X ≤ Cardinal.continuum.{0} := by
    simpa [Cardinal.mk_univ] using huniv.mk_le_continuum
  have hle_aleph2 : Cardinal.aleph 2 ≤ Cardinal.aleph 1 := by
    calc
      Cardinal.aleph 2 = #Y := hY.symm
      _ ≤ #X := Cardinal.mk_set_le Y
      _ ≤ Cardinal.continuum.{0} := hle_cont
      _ = Cardinal.aleph 1 := Cardinal.continuumHypothesis_iff.mp hch
  have hlt : (Cardinal.aleph 1 : Cardinal.{0}) < Cardinal.aleph 2 :=
    Cardinal.aleph_lt_aleph.mpr one_lt_two
  exact not_lt_of_ge hle_aleph2 hlt

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), every Polish space `X : Type 0`
has `#X ≤ 𝔠 = ℵ₁ < ℵ₂`, so `KubisShelahHypergraphPrinciple.{0}` holds. -/
theorem kubisShelahHypergraphPrinciple_of_continuumHypothesis
    (hch : Cardinal.ContinuumHypothesis) : KubisShelahHypergraphPrinciple.{0} := by
  intro n _ X _ _ _ _ H _ ⟨Y, _, hY⟩
  exact False.elim (false_of_polish_subset_aleph_two_of_ch hch X hY)

private lemma mk_univ_cantor : #(Set.univ : Set (ℕ → Bool)) = Cardinal.continuum.{0} := by
  rw [Cardinal.mk_univ, Cardinal.mk_arrow, Cardinal.mk_fintype Bool, Cardinal.mk_nat,
    Fintype.card_bool, Nat.cast_ofNat, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.two_power_aleph0]

/-- Non-vacuity witness on Cantor space `ℕ → Bool` whenever `Cardinal.aleph 2 ≤ Cardinal.continuum`:
for every `n : ℕ`, the complete `n`-ary hypergraph `{c : Fin n → (ℕ → Bool) | Function.Injective c}`
is Borel, admits a clique of cardinality `ℵ₂`, and admits `Set.univ` as a nonempty perfect clique.
-/
theorem exists_isBorelHypergraph_aleph_two_clique_and_perfect_cantor
    (hcard : (Cardinal.aleph 2 : Cardinal.{0}) ≤ Cardinal.continuum.{0}) (n : ℕ) :
    ∃ H : Set (Fin n → (ℕ → Bool)),
      IsBorelHypergraph n H ∧
      (∃ Y : Set (ℕ → Bool), IsHypergraphClique H Y ∧ #Y = Cardinal.aleph 2) ∧
      ∃ P : Set (ℕ → Bool), P.Nonempty ∧ Perfect P ∧ IsHypergraphClique H P := by
  obtain ⟨Y, -, hY_card⟩ := Cardinal.le_mk_iff_exists_subset.mp (hcard.trans_eq mk_univ_cantor.symm)
  exact ⟨{c : Fin n → (ℕ → Bool) | Function.Injective c}, isBorelHypergraph_injective n,
    ⟨Y, isHypergraphClique_injective n Y, hY_card⟩,
    ⟨Set.univ, Set.univ_nonempty, PerfectSpace.univ_perfect (ℕ → Bool),
      isHypergraphClique_injective n Set.univ⟩⟩

/-- **Simultaneous Kubiś–Shelah finite hypergraph coloring principle** (W. Kubiś and S. Shelah,
*Analytic colorings*, Ann. Pure Appl. Logic 121(2–3) (2003), 145–161): for every family
`(H n)_{n ≥ 2}` of Borel `n`-ary hypergraphs on a Polish space `X` admitting a common `ℵ₂`-sized
clique `Y`, there exists a single nonempty perfect subset `P ⊆ X` that is a clique for every
`H n` (`2 ≤ n`) simultaneously. -/
@[expose]
def KubisShelahFiniteHypergraphPrinciple : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (H : ∀ n : ℕ, Set (Fin n → X)),
    (∀ n : ℕ, 2 ≤ n → IsBorelHypergraph n (H n)) →
    (∃ Y : Set X, (∀ n : ℕ, 2 ≤ n → IsHypergraphClique (H n) Y) ∧ #Y = Cardinal.aleph 2) →
    ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ ∀ n : ℕ, 2 ≤ n → IsHypergraphClique (H n) P

/-- Definitional unfolding of `Descriptive.KubisShelahFiniteHypergraphPrinciple`. -/
lemma kubisShelahFiniteHypergraphPrinciple_def :
    KubisShelahFiniteHypergraphPrinciple.{u} =
      (∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        (H : ∀ n : ℕ, Set (Fin n → X)),
        (∀ n : ℕ, 2 ≤ n → IsBorelHypergraph n (H n)) →
        (∃ Y : Set X,
          (∀ n : ℕ, 2 ≤ n → IsHypergraphClique (H n) Y) ∧
          #Y = (Cardinal.aleph 2 : Cardinal.{u})) →
        ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ ∀ n : ℕ, 2 ≤ n → IsHypergraphClique (H n) P) :=
  rfl

/-- Characterization of `Descriptive.KubisShelahFiniteHypergraphPrinciple`. -/
@[simp, grind =]
lemma kubisShelahFiniteHypergraphPrinciple_iff :
    KubisShelahFiniteHypergraphPrinciple.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        (H : ∀ n : ℕ, Set (Fin n → X)),
        (∀ n : ℕ, 2 ≤ n → IsBorelHypergraph n (H n)) →
        (∃ Y : Set X,
          (∀ n : ℕ, 2 ≤ n → IsHypergraphClique (H n) Y) ∧
          #Y = (Cardinal.aleph 2 : Cardinal.{u})) →
        ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ ∀ n : ℕ, 2 ≤ n → IsHypergraphClique (H n) P :=
  Iff.rfl

/-- The simultaneous finite hypergraph coloring principle implies the single-arity Kubiś–Shelah
hypergraph coloring principle at every arity `n ≥ 2`. -/
theorem KubisShelahFiniteHypergraphPrinciple.kubisShelahHypergraphPrinciple
    (h : KubisShelahFiniteHypergraphPrinciple.{u}) : KubisShelahHypergraphPrinciple.{u} := by
  intro n hn X _ _ _ _ H hH ⟨Y, hYc, hYcard⟩
  let Hfam : ∀ m : ℕ, Set (Fin m → X) := fun m ↦
    if hm : m = n then hm ▸ H else {c : Fin m → X | Function.Injective c}
  have hHfam : ∀ m : ℕ, 2 ≤ m → IsBorelHypergraph m (Hfam m) := fun m _ ↦ by
    dsimp [Hfam]
    split_ifs with hm
    · subst hm
      exact hH
    · exact isBorelHypergraph_injective m
  have hYfam : ∀ m : ℕ, 2 ≤ m → IsHypergraphClique (Hfam m) Y := fun m _ ↦ by
    dsimp [Hfam]
    split_ifs with hm
    · subst hm
      exact hYc
    · exact isHypergraphClique_injective m Y
  obtain ⟨P, hPne, hPperf, hPclq⟩ := h X Hfam hHfam ⟨Y, hYfam, hYcard⟩
  refine ⟨P, hPne, hPperf, ?_⟩
  have hPn := hPclq n hn
  dsimp [Hfam] at hPn
  simpa using hPn

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`),
`KubisShelahFiniteHypergraphPrinciple.{0}` holds. -/
theorem kubisShelahFiniteHypergraphPrinciple_of_continuumHypothesis
    (hch : Cardinal.ContinuumHypothesis) : KubisShelahFiniteHypergraphPrinciple.{0} := by
  intro X _ _ _ _ H _ ⟨Y, _, hY⟩
  exact False.elim (false_of_polish_subset_aleph_two_of_ch hch X hY)

/-- Non-vacuity witness for the simultaneous finite hypergraph coloring principle on Cantor space
`ℕ → Bool` whenever `Cardinal.aleph 2 ≤ Cardinal.continuum`. -/
theorem exists_finite_borelHypergraph_aleph_two_clique_and_perfect_cantor
    (hcard : (Cardinal.aleph 2 : Cardinal.{0}) ≤ Cardinal.continuum.{0}) :
    ∃ H : ∀ n : ℕ, Set (Fin n → (ℕ → Bool)),
      (∀ n : ℕ, 2 ≤ n → IsBorelHypergraph n (H n)) ∧
      (∃ Y : Set (ℕ → Bool),
        (∀ n : ℕ, 2 ≤ n → IsHypergraphClique (H n) Y) ∧ #Y = Cardinal.aleph 2) ∧
      ∃ P : Set (ℕ → Bool),
        P.Nonempty ∧ Perfect P ∧ ∀ n : ℕ, 2 ≤ n → IsHypergraphClique (H n) P := by
  obtain ⟨Y, -, hY_card⟩ := Cardinal.le_mk_iff_exists_subset.mp (hcard.trans_eq mk_univ_cantor.symm)
  exact ⟨fun n ↦ {c : Fin n → (ℕ → Bool) | Function.Injective c},
    fun n _ ↦ isBorelHypergraph_injective n,
    ⟨Y, fun n _ ↦ isHypergraphClique_injective n Y, hY_card⟩,
    ⟨Set.univ, Set.univ_nonempty, PerfectSpace.univ_perfect (ℕ → Bool),
      fun n _ ↦ isHypergraphClique_injective n Set.univ⟩⟩

end IndependentPrinciples

end Descriptive
