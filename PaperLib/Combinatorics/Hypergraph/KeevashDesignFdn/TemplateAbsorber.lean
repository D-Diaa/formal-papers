module

public import PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.FractionalDesign
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Algebraic Templates and Spill-Over Absorbers for Clique Decompositions

This module develops four foundational components of the template-absorber method
for `K_q^r`-decompositions of `r`-uniform hypergraphs:

1. **Clique packings and divisibility preservation**: edge-disjoint unions, subtractions,
   clique packings, and preservation of `(q, 1)`-divisibility under clique removal.
2. **Bounded-degree greedy clique removal**: existence of maximal clique packings,
   greedy conflict-degree lower bounds on packing size, and packing codegree bounds.
3. **Finite-field algebraic templates**: Vandermonde interpolation on the complete
   `q`-partite `r`-graph `Fin q × F` yielding exact `K_q^r`-decompositions of every
   algebraic sub-template and of the full `q`-partite `r`-graph.
4. **Octahedral switch gadgets and integral absorbers**: parity-partitioned decompositions
   of `q`-octahedra, explicit single-clique absorbers, universal disjoint-union absorber
   banks, and the template-packing-absorber synthesis theorem.
-/

@[expose] public section

namespace PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.TemplateAbsorber

open PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.FractionalDesign

/-! ## Section 1: Hypergraph Operations, Clique Packings, and Divisibility Preservation -/

/-- The edge-union of two `r`-uniform hypergraphs on the same vertex set. -/
def rGraphUnion {V : Type*} [DecidableEq V] {r : ℕ} (H G : RGraph V r) : RGraph V r :=
  ⟨H.edges ∪ G.edges, fun e he => by
    rcases Finset.mem_union.mp he with h | h
    · exact H.2 e h
    · exact G.2 e h⟩

/-- The edge-difference `H \ G` of two `r`-uniform hypergraphs on the same vertex set. -/
def rGraphSub {V : Type*} [DecidableEq V] {r : ℕ} (H G : RGraph V r) : RGraph V r :=
  ⟨H.edges \ G.edges, fun e he => H.2 e (Finset.sdiff_subset he)⟩

/-- The `r`-uniform hypergraph consisting of all `r`-subsets of a vertex set `Q`. -/
def cliqueRGraph {V : Type*} (Q : Finset V) (r : ℕ) : RGraph V r :=
  ⟨Q.powersetCard r, fun _ he => (Finset.mem_powersetCard.mp he).2⟩

/-- The indexed edge-union of a finite family of `r`-uniform hypergraphs. -/
def rGraphBiUnion {α V : Type*} [DecidableEq V] {r : ℕ}
    (s : Finset α) (H : α → RGraph V r) : RGraph V r :=
  ⟨s.biUnion (fun i => (H i).edges), fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
    exact (H i).2 e hi⟩

/-- A `q`-clique packing in `H` is a family `P` of `q`-cliques of `H` whose `r`-edge
sets are pairwise disjoint. -/
def IsCliquePacking {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q : ℕ) (P : Finset (Finset V)) : Prop :=
  (∀ Q ∈ P, Q ∈ H.cliques q) ∧
  (P : Set (Finset V)).Pairwise (fun Q₁ Q₂ => Disjoint (Q₁.powersetCard r) (Q₂.powersetCard r))

/-- Removing all `r`-edges covered by a family `P` of cliques from `H`. -/
def removePacking {V : Type*} [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (P : Finset (Finset V)) : RGraph V r :=
  ⟨H.edges \ P.biUnion (fun Q => Q.powersetCard r),
    fun e he => H.2 e (Finset.sdiff_subset he)⟩

/-- Codegrees are additive over edge-disjoint unions of `r`-graphs. -/
theorem codeg_rGraphUnion_of_disjoint {V : Type*} [DecidableEq V] {r : ℕ}
    (H G : RGraph V r) (hd : Disjoint H.edges G.edges) (I : Finset V) :
    (rGraphUnion H G).codeg I = H.codeg I + G.codeg I := by
  simp only [RGraph.codeg, rGraphUnion, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- Removing a `q`-clique packing `P` from `H` decreases the codegree of every
set `I` of size at most `r` by `C(q - |I|, r - |I|)` times the number of cliques
in `P` containing `I`. -/
theorem codeg_removePacking_add {V : Type*} [Fintype V] [DecidableEq V] {r q : ℕ}
    (H : RGraph V r) (P : Finset (Finset V)) (hP : IsCliquePacking H q P)
    (I : Finset V) (hI : I.card ≤ r) :
    (removePacking H P).codeg I +
      (q - I.card).choose (r - I.card) * (P.filter (I ⊆ ·)).card = H.codeg I := by
  let U : Finset (Finset V) := P.biUnion (fun Q => Q.powersetCard r)
  have hU_sub : U ⊆ H.edges := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨Q, hQ, heQ⟩
    have hQc := hP.1 Q hQ
    simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hQc
    exact hQc.2 heQ
  have hcodeg : H.codeg I = (removePacking H P).codeg I + (U.filter (I ⊆ ·)).card := by
    simp only [RGraph.codeg, removePacking]
    have hunion : (H.edges \ U) ∪ U = H.edges := Finset.sdiff_union_of_subset hU_sub
    have hdisj : Disjoint ((H.edges \ U).filter (I ⊆ ·)) (U.filter (I ⊆ ·)) :=
      Finset.sdiff_disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    conv_lhs => rw [← hunion]
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  rw [hcodeg]
  congr 1
  symm
  have hfilter_eq : U.filter (I ⊆ ·) = P.biUnion (fun Q => (Q.powersetCard r).filter (I ⊆ ·)) := by
    ext e
    simp only [U, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨Q, hQ, heQ⟩, hIe⟩ => ⟨Q, hQ, heQ, hIe⟩,
      fun ⟨Q, hQ, heQ, hIe⟩ => ⟨⟨Q, hQ, heQ⟩, hIe⟩⟩
  rw [hfilter_eq, Finset.card_biUnion]
  · calc
      ∑ Q ∈ P, ((Q.powersetCard r).filter (I ⊆ ·)).card
          = ∑ Q ∈ P, if I ⊆ Q then (q - I.card).choose (r - I.card) else 0 := by
            refine Finset.sum_congr rfl fun Q hQ => ?_
            split_ifs with hIQ
            · have hQcard : Q.card = q := by
                have hQc := hP.1 Q hQ
                simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard,
                    Finset.subset_univ, true_and] at hQc
                exact hQc.1
              have hQI_card : (Q \ I).card = q - I.card := by
                have h := Finset.card_union_of_disjoint (s := I) (t := Q \ I) Finset.disjoint_sdiff
                rw [Finset.union_sdiff_of_subset hIQ, hQcard] at h
                omega
              rw [← hQI_card, ← Finset.card_powersetCard]
              symm
              refine Finset.card_bij (fun s _ => I ∪ s) ?_ ?_ ?_
              · intro s hs
                rw [Finset.mem_powersetCard] at hs
                have hdisj : Disjoint I s :=
                  Finset.disjoint_sdiff.mono_right hs.1
                rw [Finset.mem_filter, Finset.mem_powersetCard]
                refine ⟨⟨Finset.union_subset hIQ (hs.1.trans Finset.sdiff_subset), ?_⟩,
                  Finset.subset_union_left⟩
                rw [Finset.card_union_of_disjoint hdisj, hs.2]
                omega
              · intro s₁ hs₁ s₂ hs₂ heq
                rw [Finset.mem_powersetCard] at hs₁ hs₂
                have hd₁ : Disjoint I s₁ := Finset.disjoint_sdiff.mono_right hs₁.1
                have hd₂ : Disjoint I s₂ := Finset.disjoint_sdiff.mono_right hs₂.1
                ext x
                have hx := Finset.ext_iff.mp heq x
                simp only [Finset.mem_union] at hx
                have hx₁ : x ∈ I → x ∉ s₁ := fun h => Finset.disjoint_left.mp hd₁ h
                have hx₂ : x ∈ I → x ∉ s₂ := fun h => Finset.disjoint_left.mp hd₂ h
                tauto
              · intro e he
                rw [Finset.mem_filter, Finset.mem_powersetCard] at he
                refine ⟨e \ I, ?_, Finset.union_sdiff_of_subset he.2⟩
                rw [Finset.mem_powersetCard]
                refine ⟨Finset.sdiff_subset_sdiff he.1.1 (Finset.Subset.refl I), ?_⟩
                have h := Finset.card_union_of_disjoint (s := I) (t := e \ I) Finset.disjoint_sdiff
                rw [Finset.union_sdiff_of_subset he.2, he.1.2] at h
                omega
            · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hIe
              exact hIQ (hIe.trans (Finset.mem_powersetCard.mp he).1)
      _ = ∑ Q ∈ P.filter (I ⊆ ·), (q - I.card).choose (r - I.card) := by
            rw [Finset.sum_filter]
      _ = (q - I.card).choose (r - I.card) * (P.filter (I ⊆ ·)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    exact (hP.2 hQ₁ hQ₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Removing a `q`-clique packing preserves `(q, 1)`-divisibility. -/
theorem isDivisible_removePacking {V : Type*} [Fintype V] [DecidableEq V] {r q : ℕ}
    (H : RGraph V r) (P : Finset (Finset V))
    (hdiv : H.IsDivisible q 1) (hP : IsCliquePacking H q P) :
    (removePacking H P).IsDivisible q 1 := by
  intro I hI
  have h1 := hdiv I hI
  have h2 := codeg_removePacking_add H P hP I hI
  simp only [one_mul] at h1 ⊢
  rw [← h2] at h1
  exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp h1

/-- Edge-disjoint union of two `K_q^r`-decomposable hypergraphs is `K_q^r`-decomposable. -/
theorem hasCliqueDecomp_rGraphUnion_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {r q lam : ℕ} (H G : RGraph V r) (hd : Disjoint H.edges G.edges)
    (hH : H.HasCliqueDecomp q lam) (hG : G.HasCliqueDecomp q lam) :
    (rGraphUnion H G).HasCliqueDecomp q lam := by
  rcases hH with ⟨wH, hwH⟩
  rcases hG with ⟨wG, hwG⟩
  refine ⟨fun Q => wH Q + wG Q, ?_⟩
  have hH_sub : H.cliques q ⊆ (rGraphUnion H G).cliques q := by
    intro Q hQ
    rw [RGraph.cliques, Finset.mem_filter] at hQ ⊢
    exact ⟨hQ.1, fun e he => Finset.mem_union_left _ (hQ.2 he)⟩
  have hG_sub : G.cliques q ⊆ (rGraphUnion H G).cliques q := by
    intro Q hQ
    rw [RGraph.cliques, Finset.mem_filter] at hQ ⊢
    exact ⟨hQ.1, fun e he => Finset.mem_union_right _ (hQ.2 he)⟩
  dsimp only [RGraph.IsCliqueDecomp] at hwH hwG ⊢
  refine ⟨?_, ?_⟩
  · intro Q hQ
    by_cases h1 : wH Q ≠ 0
    · exact hH_sub (hwH.1 Q h1)
    · push Not at h1
      have h2 : wG Q ≠ 0 := by omega
      exact hG_sub (hwG.1 Q h2)
  · intro e he
    rw [Finset.sum_add_distrib]
    have hsumH :
        ∑ Q ∈ ((rGraphUnion H G).cliques q).filter (e ⊆ ·), wH Q =
        ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), wH Q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset_filter _ hH_sub)
      intro Q hQ hQn
      by_contra hne
      exact hQn (Finset.mem_filter.mpr ⟨hwH.1 Q hne, (Finset.mem_filter.mp hQ).2⟩)
    have hsumG :
        ∑ Q ∈ ((rGraphUnion H G).cliques q).filter (e ⊆ ·), wG Q =
        ∑ Q ∈ (G.cliques q).filter (e ⊆ ·), wG Q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset_filter _ hG_sub)
      intro Q hQ hQn
      by_contra hne
      exact hQn (Finset.mem_filter.mpr ⟨hwG.1 Q hne, (Finset.mem_filter.mp hQ).2⟩)
    rw [hsumH, hsumG]
    rcases Finset.mem_union.mp he with heH | heG
    · have hG_empty : (G.cliques q).filter (e ⊆ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro Q hQ heQ
        rw [RGraph.cliques, Finset.mem_filter] at hQ
        have heG : e ∈ G.edges := hQ.2 (Finset.mem_powersetCard.mpr ⟨heQ, H.2 e heH⟩)
        exact Finset.disjoint_left.mp hd heH heG
      rw [hwH.2 e heH, hG_empty, Finset.sum_empty, add_zero]
    · have hH_empty : (H.cliques q).filter (e ⊆ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro Q hQ heQ
        rw [RGraph.cliques, Finset.mem_filter] at hQ
        have heH : e ∈ H.edges := hQ.2 (Finset.mem_powersetCard.mpr ⟨heQ, G.2 e heG⟩)
        exact Finset.disjoint_left.mp hd heH heG
      rw [hH_empty, Finset.sum_empty, zero_add, hwG.2 e heG]

/-- If removing a `q`-clique packing `P` leaves a `K_q^r`-decomposable hypergraph,
then `H` itself has a `K_q^r`-decomposition. -/
theorem hasCliqueDecomp_of_removePacking {V : Type*} [Fintype V] [DecidableEq V]
    {r q : ℕ} (H : RGraph V r) (P : Finset (Finset V))
    (hP : IsCliquePacking H q P) (hrem : (removePacking H P).HasCliqueDecomp q 1) :
    H.HasCliqueDecomp q 1 := by
  rcases hrem with ⟨w, hw⟩
  have hsub : (removePacking H P).cliques q ⊆ H.cliques q := by
    intro Q hQ
    simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hQ ⊢
    exact ⟨hQ.1, hQ.2.trans Finset.sdiff_subset⟩
  refine ⟨fun Q => w Q + if Q ∈ P then 1 else 0, ?_, ?_⟩
  · intro Q hQ
    by_cases hQP : Q ∈ P
    · exact hP.1 Q hQP
    · simp only [hQP, ↓reduceIte, add_zero] at hQ
      exact hsub (hw.1 Q hQ)
  · intro e he
    by_cases he' : e ∈ (removePacking H P).edges
    · have hnoP : ∀ Q ∈ P, ¬ e ⊆ Q := by
        intro Q hQ heQ
        exact (Finset.mem_sdiff.mp he').2
          (Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_powersetCard.mpr ⟨heQ, H.2 e he⟩⟩)
      have h1 : ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), (w Q + if Q ∈ P then 1 else 0) =
          ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), w Q := by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        have hQP : Q ∉ P := fun h => hnoP Q h (Finset.mem_filter.mp hQ).2
        simp [hQP]
      rw [h1, ← hw.2 e he']
      symm
      refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun Q hQ hQr => ?_
      by_contra hwQ
      exact hQr (Finset.mem_filter.mpr ⟨hw.1 Q hwQ, (Finset.mem_filter.mp hQ).2⟩)
    · have hmem : e ∈ P.biUnion (fun Q => Q.powersetCard r) := by
        by_contra hnot
        exact he' (Finset.mem_sdiff.mpr ⟨he, hnot⟩)
      rcases Finset.mem_biUnion.mp hmem with ⟨Q₀, hQ₀P, heQ₀⟩
      have hQ₀_mem : Q₀ ∈ (H.cliques q).filter (e ⊆ ·) :=
        Finset.mem_filter.mpr ⟨hP.1 Q₀ hQ₀P, (Finset.mem_powersetCard.mp heQ₀).1⟩
      have hsum : ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), (w Q + if Q ∈ P then 1 else 0) =
          ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), if Q = Q₀ then 1 else 0 := by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        have hwQ : w Q = 0 := by
          by_contra hne
          have hQr := hw.1 Q hne
          simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and] at hQr
          exact he' (hQr.2 (Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hQ).2, H.2 e he⟩))
        rw [hwQ, zero_add]
        by_cases hQP : Q ∈ P
        · have hQQ₀ : Q = Q₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hP.2 hQP hQ₀P hne)
              (Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hQ).2, H.2 e he⟩) heQ₀
          simp [hQQ₀, hQ₀P]
        · have hne : Q ≠ Q₀ := fun h => hQP (h ▸ hQ₀P)
          simp [hQP, hne]
      rw [hsum, Finset.sum_ite_eq', ite_eq_left hQ₀_mem]

/-! ## Section 2: Bounded-Degree Greedy Clique Removal -/

/-- A `q`-clique packing `P` in `H` is maximal if no `q`-clique remains after removing `P`. -/
def IsMaximalCliquePacking {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q : ℕ) (P : Finset (Finset V)) : Prop :=
  IsCliquePacking H q P ∧ (removePacking H P).cliques q = ∅

/-- Every `r`-uniform hypergraph admits a maximal `q`-clique packing whenever `r ≤ q`. -/
theorem exists_maximalCliquePacking {V : Type*} [Fintype V] [DecidableEq V] {r q : ℕ}
    (H : RGraph V r) (hrq : r ≤ q) :
    ∃ P : Finset (Finset V), IsMaximalCliquePacking H q P := by
  suffices ∀ n : ℕ, ∀ H : RGraph V r, H.edges.card = n →
      ∃ P : Finset (Finset V), IsMaximalCliquePacking H q P from
    this H.edges.card H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hcard
    by_cases hcl : H.cliques q = ∅
    · refine ⟨∅, ⟨?_, ?_⟩, ?_⟩
      · intro Q hQ
        exact absurd hQ (Finset.notMem_empty Q)
      · simp
      · have hrem : removePacking H ∅ = H := by
          cases H
          simp [removePacking]
        rw [hrem]
        exact hcl
    · obtain ⟨Q, hQ⟩ := Finset.nonempty_iff_ne_empty.mpr hcl
      have hQ_card : Q.card = q := by
        have := hQ
        simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and] at this
        exact this.1
      have hQ_sub : Q.powersetCard r ⊆ H.edges := by
        have := hQ
        simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and] at this
        exact this.2
      set H' := removePacking H {Q} with hH'_def
      have hH'_lt : H'.edges.card < n := by
        rw [← hcard]
        have hne : (Q.powersetCard r).Nonempty := by
          rw [← Finset.card_pos, Finset.card_powersetCard, hQ_card]
          exact Nat.choose_pos hrq
        obtain ⟨e, he⟩ := hne
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        have heH' : e ∈ H'.edges := heq ▸ hQ_sub he
        exact (Finset.mem_sdiff.mp heH').2 (by simpa using he)
      obtain ⟨P', hP'_pack, hP'_max⟩ := ih H'.edges.card hH'_lt H' rfl
      refine ⟨insert Q P', ⟨?_, ?_⟩, ?_⟩
      · intro Q' hQ'
        rcases Finset.mem_insert.mp hQ' with rfl | hQ'P
        · exact hQ
        · have hQ'_in := hP'_pack.1 Q' hQ'P
          simp only [RGraph.cliques, removePacking, Finset.singleton_biUnion, Finset.mem_filter,
              Finset.mem_powersetCard, Finset.subset_univ, true_and, H'] at hQ'_in ⊢
          exact ⟨hQ'_in.1, fun e he => Finset.sdiff_subset (hQ'_in.2 he)⟩
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hP'_pack.2, fun Q' hQ' _ => ?_⟩
        have hQ'_in := hP'_pack.1 Q' hQ'
        simp only [RGraph.cliques, removePacking, Finset.singleton_biUnion, Finset.mem_filter,
            Finset.mem_powersetCard, Finset.subset_univ, true_and, H'] at hQ'_in
        have hdisj : Disjoint (Q'.powersetCard r) (Q.powersetCard r) :=
          Finset.disjoint_left.mpr fun e he1 he2 => (Finset.mem_sdiff.mp (hQ'_in.2 he1)).2 he2
        exact ⟨hdisj.symm, hdisj⟩
      · have hrem : removePacking H (insert Q P') = removePacking H' P' := by
          cases H
          dsimp only [H', removePacking]
          congr 1
          rw [Finset.biUnion_insert, Finset.singleton_biUnion]
          ext e
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
        rw [hrem]
        exact hP'_max

/-- Cliques in a candidate family `C` that conflict with `Q` by sharing at least one `r`-edge. -/
def cliqueConflictSet {V : Type*} [DecidableEq V] (r : ℕ)
    (C : Finset (Finset V)) (Q : Finset V) : Finset (Finset V) :=
  C.filter (fun Q' => Q' ≠ Q ∧ ¬ Disjoint (Q.powersetCard r) (Q'.powersetCard r))

/-- Greedy bounded-conflict clique packing: if every clique in a candidate set `C ⊆ H.cliques q`
conflicts with at most `D` other cliques of `C`, then `C` contains a `q`-clique packing `P`
with `|C| ≤ (D + 1) * |P|`. -/
theorem exists_greedyCliquePacking_card_bound {V : Type*} [Fintype V] [DecidableEq V]
    {r q D : ℕ} (H : RGraph V r) (C : Finset (Finset V))
    (hsub : C ⊆ H.cliques q)
    (hdeg : ∀ Q ∈ C, (cliqueConflictSet r C Q).card ≤ D) :
    ∃ P : Finset (Finset V), P ⊆ C ∧ IsCliquePacking H q P ∧ C.card ≤ (D + 1) * P.card := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    rcases C.eq_empty_or_nonempty with rfl | ⟨Q, hQ⟩
    · refine ⟨∅, Finset.Subset.refl _, ⟨fun _ h => by simp at h, by simp⟩, by rw [← hn]; simp⟩
    · let S := insert Q (cliqueConflictSet r C Q)
      let C' := C \ S
      have hC'sub : C' ⊆ C := Finset.sdiff_subset
      have hQnC' : Q ∉ C' := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
      have hlt : C'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC'sub,
            fun h => hQnC' (h ▸ hQ)⟩)
      have hsub' : C' ⊆ H.cliques q := hC'sub.trans hsub
      have hdeg' : ∀ Q' ∈ C', (cliqueConflictSet r C' Q').card ≤ D := fun Q' hQ' =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hC'sub)).trans (hdeg Q' (hC'sub hQ'))
      obtain ⟨P', hP'sub, hP'pack, hP'card⟩ := ih C'.card hlt C' hsub' hdeg' rfl
      refine ⟨insert Q P', Finset.insert_subset hQ (hP'sub.trans hC'sub), ?_, ?_⟩
      · refine ⟨fun X hX => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hX with rfl | hX'
          · exact hsub hQ
          · exact hP'pack.1 X hX'
        · rw [Finset.coe_insert, Set.pairwise_insert]
          refine ⟨hP'pack.2, fun X hX hQX => ?_⟩
          have hXC' : X ∈ C' := hP'sub hX
          have hXnS : X ∉ S := (Finset.mem_sdiff.mp hXC').2
          have hXnconf : X ∉ cliqueConflictSet r C Q := fun h => hXnS (Finset.mem_insert_of_mem h)
          simp only [cliqueConflictSet, Finset.mem_filter, not_and, not_not] at hXnconf
          have hdisj : Disjoint (Q.powersetCard r) (X.powersetCard r) :=
            hXnconf (hC'sub hXC') (fun h => hQX (by rw [h]))
          exact ⟨hdisj, hdisj.symm⟩
      · have hQnP' : Q ∉ P' := fun h => hQnC' (hP'sub h)
        have hCsub : C ⊆ C' ∪ S := fun x hx => by
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_right _ hxS
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
        have h1 : C.card ≤ C'.card + S.card :=
          (Finset.card_le_card hCsub).trans (Finset.card_union_le C' S)
        have h2 : S.card ≤ D + 1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdeg Q hQ) 1)
        rw [Finset.card_insert_of_notMem hQnP']
        nlinarith

/-- For any `q`-clique packing `P` in `H`, the number of cliques in `P` containing a
set `I` of size at most `r` satisfies `C(q - |I|, r - |I|) * |{Q ∈ P : I ⊆ Q}| ≤ codeg(I)`. -/
theorem card_filter_mul_le_codeg_of_isCliquePacking {V : Type*} [Fintype V] [DecidableEq V]
    {r q : ℕ} (H : RGraph V r) (P : Finset (Finset V)) (hP : IsCliquePacking H q P)
    (I : Finset V) (hI : I.card ≤ r) :
    (q - I.card).choose (r - I.card) * (P.filter (I ⊆ ·)).card ≤ H.codeg I := by
  have h := codeg_removePacking_add H P hP I hI
  omega

/-! ## Section 3: Finite-Field Algebraic Templates -/

/-- The complete `q`-partite `r`-uniform hypergraph on `Fin q × F`, whose edges are all
`r`-element subsets with pairwise distinct first coordinates. -/
def completeMultipartiteRGraph (q : ℕ) (F : Type*) [Fintype F]
    (r : ℕ) : RGraph (Fin q × F) r :=
  ⟨(Finset.univ.powersetCard r).filter (fun e => (e.image Prod.fst).card = r),
    fun _ he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩

/-- The `q`-clique on `Fin q × F` formed by the graph of the degree-`< r` polynomial
with coefficient vector `c : Fin r → F` evaluated at `x : Fin q ↪ F`. -/
def polyGraphClique {q r : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (x : Fin q ↪ F) (c : Fin r → F) : Finset (Fin q × F) :=
  Finset.univ.image (fun i : Fin q => (i, ∑ j : Fin r, c j * (x i) ^ (j : ℕ)))

/-- Every polynomial-graph clique `polyGraphClique x c` is a `q`-clique of the complete
`q`-partite `r`-uniform hypergraph. -/
lemma polyGraphClique_mem_cliques {q r : ℕ} {F : Type*} [Fintype F] [Semiring F] [DecidableEq F]
    (x : Fin q ↪ F) (c : Fin r → F) :
    polyGraphClique x c ∈ (completeMultipartiteRGraph q F r).cliques q := by
  simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  refine ⟨?_, ?_⟩
  · rw [polyGraphClique, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  · intro e he
    rw [Finset.mem_powersetCard] at he
    simp only [completeMultipartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨he.2, ?_⟩
    rw [Finset.card_image_of_injOn, he.2]
    intro u hu v hv huv
    rcases Finset.mem_image.mp (he.1 hu) with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp (he.1 hv) with ⟨i₂, _, rfl⟩
    simp only at huv
    subst huv
    rfl

/-- Vandermonde interpolation uniqueness: over a finite field `F`, every transversal `r`-edge
of `completeMultipartiteRGraph q F r` lies in a unique polynomial-graph clique
`polyGraphClique x c`. -/
theorem existsUnique_polyGraphClique_of_mem_edges {q r : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (x : Fin q ↪ F) {e : Finset (Fin q × F)}
    (he : e ∈ (completeMultipartiteRGraph q F r).edges) :
    ∃! c : Fin r → F, e ⊆ polyGraphClique x c := by
  have he_filt := Finset.mem_filter.mp he
  have he_card : e.card = r := (Finset.mem_powersetCard.mp he_filt.1).2
  have he_fst : (e.image Prod.fst).card = r := he_filt.2
  have hfst_inj : Set.InjOn Prod.fst (e : Set (Fin q × F)) :=
    Finset.card_image_iff.mp (he_fst.trans he_card.symm)
  let σ : e ≃ Fin r := e.equivFinOfCardEq he_card
  let v : Fin r → F := fun k => x (σ.symm k).1.1
  let y : Fin r → F := fun k => (σ.symm k).1.2
  have hv_inj : Function.Injective v := by
    intro k₁ k₂ hk
    have hfst : (σ.symm k₁).1.1 = (σ.symm k₂).1.1 := x.injective hk
    have hval : (σ.symm k₁).1 = (σ.symm k₂).1 :=
      hfst_inj (σ.symm k₁).2 (σ.symm k₂).2 hfst
    exact σ.symm.injective (Subtype.ext hval)
  let M : Matrix (Fin r) (Fin r) F := Matrix.vandermonde v
  have hdet : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj)
  have hiff : ∀ c : Fin r → F, e ⊆ polyGraphClique x c ↔ M.mulVec c = y := by
    intro c
    constructor
    · intro hsub
      ext k
      have hmem := hsub (σ.symm k).2
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      have hi1 : i = (σ.symm k).1.1 := congr_arg Prod.fst hi
      have hi2 : ∑ j : Fin r, c j * (x i) ^ (j : ℕ) = (σ.symm k).1.2 := congr_arg Prod.snd hi
      simp only [M, Matrix.mulVec, dotProduct, Matrix.vandermonde, Matrix.of_apply, v, y]
      rw [← hi2, hi1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ (c j)
    · intro hmul p hp
      have hk := congr_fun hmul (σ ⟨p, hp⟩)
      simp only [M, Matrix.mulVec, dotProduct, Matrix.vandermonde, Matrix.of_apply, v, y,
        Equiv.symm_apply_apply] at hk
      refine Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl ?_⟩
      dsimp only
      rw [← hk]
      exact Finset.sum_congr rfl fun j _ => mul_comm (c j) _
  refine ⟨M⁻¹.mulVec y, (hiff _).mpr ?_, fun c hc => ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · have hmul := (hiff c).mp hc
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- When `r ≤ q`, distinct coefficient vectors `c : Fin r → F` determine distinct
polynomial-graph cliques. -/
lemma polyGraphClique_injective {q r : ℕ} {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hrq : r ≤ q) (x : Fin q ↪ F) :
    Function.Injective (polyGraphClique x : (Fin r → F) → Finset (Fin q × F)) := by
  let : Fintype F := Fintype.ofFinite F
  intro c₁ c₂ h
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset (Fin q)).card by simpa using hrq)
  let f : Fin q → Fin q × F := fun i => (i, ∑ j : Fin r, c₁ j * (x i) ^ (j : ℕ))
  let e : Finset (Fin q × F) := S.image f
  have he_sub₁ : e ⊆ polyGraphClique x c₁ := Finset.image_subset_image (Finset.subset_univ S)
  have he_sub₂ : e ⊆ polyGraphClique x c₂ := h ▸ he_sub₁
  have hf_inj : Function.Injective f := fun _ _ hi => congrArg Prod.fst hi
  have he_card : e.card = r := by
    rw [Finset.card_image_of_injective S hf_inj, hScard]
  have he_fst : (e.image Prod.fst).card = r := by
    rw [Finset.image_image]
    have hcomp : Prod.fst ∘ f = id := rfl
    rw [hcomp, Finset.image_id, hScard]
  have he_mem : e ∈ (completeMultipartiteRGraph q F r).edges := by
    simp only [completeMultipartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨he_card, he_fst⟩
  obtain ⟨c, -, hc_uniq⟩ := existsUnique_polyGraphClique_of_mem_edges x he_mem
  exact (hc_uniq c₁ he_sub₁).trans (hc_uniq c₂ he_sub₂).symm

/-- The algebraic sub-template spanned by a finite family `S` of degree-`< r` polynomials. -/
def algebraicTemplate {q r : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (x : Fin q ↪ F) (S : Finset (Fin r → F)) : RGraph (Fin q × F) r :=
  ⟨S.biUnion (fun c => (polyGraphClique x c).powersetCard r), fun _ he => by
    rcases Finset.mem_biUnion.mp he with ⟨_, _, h⟩
    exact (Finset.mem_powersetCard.mp h).2⟩

/-- Every algebraic sub-template `algebraicTemplate x S` admits an exact `K_q^r`-decomposition
whenever `r ≤ q`. -/
theorem algebraicTemplate_hasCliqueDecomp {q r : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (_hrq : r ≤ q) (x : Fin q ↪ F) (S : Finset (Fin r → F)) :
    (algebraicTemplate x S).HasCliqueDecomp q 1 := by
  let H := algebraicTemplate x S
  let P := S.image (polyGraphClique x)
  have hP : IsCliquePacking H q P := by
    refine ⟨?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨c, hc, rfl⟩
      have hmem := polyGraphClique_mem_cliques x c
      simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hmem ⊢
      exact ⟨hmem.1, Finset.subset_biUnion_of_mem
        (fun c' => (polyGraphClique x c').powersetCard r) hc⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_image.mp hQ₁ with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp hQ₂ with ⟨c₂, _, rfl⟩
      have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
      refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
      have hmem₁ := polyGraphClique_mem_cliques x c₁
      simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hmem₁
      have he : e ∈ (completeMultipartiteRGraph q F r).edges := hmem₁.2 he₁
      obtain ⟨c, _, hcuniq⟩ := existsUnique_polyGraphClique_of_mem_edges x he
      have h1 : c₁ = c := hcuniq c₁ (Finset.mem_powersetCard.mp he₁).1
      have h2 : c₂ = c := hcuniq c₂ (Finset.mem_powersetCard.mp he₂).1
      exact hcne (h1.trans h2.symm)
  have hempty : (removePacking H P).edges = ∅ := by
    refine Finset.sdiff_eq_empty_iff_subset.mpr fun e he => ?_
    rcases Finset.mem_biUnion.mp he with ⟨c, hc, hce⟩
    exact Finset.mem_biUnion.mpr ⟨polyGraphClique x c, Finset.mem_image_of_mem _ hc, hce⟩
  have hrem : (removePacking H P).HasCliqueDecomp q 1 := by
    refine ⟨fun _ => 0, ?_⟩
    simp [RGraph.IsCliqueDecomp, hempty]
  exact hasCliqueDecomp_of_removePacking H P hP hrem

/-- The complete `q`-partite `r`-uniform hypergraph over a finite field `F` admits an exact
`K_q^r`-decomposition whenever `r ≤ q ≤ |F|`. -/
theorem completeMultipartiteRGraph_hasCliqueDecomp (q r : ℕ) (F : Type*)
    [Field F] [Fintype F] [DecidableEq F]
    (hrq : r ≤ q) (hqF : q ≤ Fintype.card F) :
    (completeMultipartiteRGraph q F r).HasCliqueDecomp q 1 := by
  let x : Fin q ↪ F := (Fin.castLEEmb hqF).trans (Fintype.equivFin F).symm.toEmbedding
  let S : Finset (Fin r → F) := Finset.univ
  have hEq : completeMultipartiteRGraph q F r = algebraicTemplate x S := by
    have hedges : (completeMultipartiteRGraph q F r).edges = (algebraicTemplate x S).edges := by
      ext e
      simp only [algebraicTemplate, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_powersetCard]
      constructor
      · intro he
        obtain ⟨c, hc, _⟩ := existsUnique_polyGraphClique_of_mem_edges x he
        exact ⟨c, hc, (completeMultipartiteRGraph q F r).2 e he⟩
      · rintro ⟨c, hsub, hcard⟩
        simp only [completeMultipartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        refine ⟨hcard, ?_⟩
        rw [Finset.card_image_of_injOn, hcard]
        intro a ha b hb hab
        rcases Finset.mem_image.mp (hsub ha) with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp (hsub hb) with ⟨j, _, rfl⟩
        simp only at hab
        subst hab
        rfl
    cases h1 : completeMultipartiteRGraph q F r
    cases h2 : algebraicTemplate x S
    simp only [h1, h2] at hedges
    subst hedges
    rfl
  rw [hEq]
  exact algebraicTemplate_hasCliqueDecomp hrq x S

/-- Consequently, `completeMultipartiteRGraph q F r` is `(q, 1)`-divisible whenever
`r ≤ q ≤ |F|`. -/
theorem completeMultipartiteRGraph_isDivisible (q r : ℕ) (F : Type*)
    [Field F] [Fintype F] [DecidableEq F]
    (hrq : r ≤ q) (hqF : q ≤ Fintype.card F) :
    (completeMultipartiteRGraph q F r).IsDivisible q 1 :=
  (completeMultipartiteRGraph_hasCliqueDecomp q r F hrq hqF).isDivisible

/-! ## Section 4: Octahedral Switch Gadgets and Integral Absorbers -/

/-- The parity `∑ i, b i ∈ ZMod 2` of a binary transversal vector `b : Fin q → ZMod 2`. -/
def octahedronParity {q : ℕ} (b : Fin q → ZMod 2) : ZMod 2 :=
  ∑ i : Fin q, b i

/-- The transversal `q`-clique in the `q`-octahedron `Fin q × ZMod 2` indexed by `b`. -/
def octahedronClique {q : ℕ} (b : Fin q → ZMod 2) : Finset (Fin q × ZMod 2) :=
  Finset.univ.image (fun i : Fin q => (i, b i))

/-- Every `octahedronClique b` is a `q`-clique in `completeMultipartiteRGraph q (ZMod 2) r`,
and `b ↦ octahedronClique b` is injective. -/
lemma octahedronClique_mem_cliques_and_injective (q r : ℕ) :
    (∀ b : Fin q → ZMod 2,
      octahedronClique b ∈ (completeMultipartiteRGraph q (ZMod 2) r).cliques q) ∧
    Function.Injective (octahedronClique : (Fin q → ZMod 2) → Finset (Fin q × ZMod 2)) := by
  constructor
  · intro b
    simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    refine ⟨?_, ?_⟩
    · rw [octahedronClique, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_fin]
    · intro e he
      rw [Finset.mem_powersetCard] at he
      dsimp only [completeMultipartiteRGraph]
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, he.2⟩, ?_⟩
      rw [Finset.card_image_of_injOn, he.2]
      intro u hu v hv huv
      rcases Finset.mem_image.mp (he.1 hu) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (he.1 hv) with ⟨j, _, rfl⟩
      simp only at huv
      subst huv
      rfl
  · intro b₁ b₂ h
    funext i
    have hmem : (i, b₁ i) ∈ octahedronClique b₂ := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rcases Prod.mk.inj hj with ⟨rfl, hval⟩
    exact hval.symm

/-- Parity-balance identity for the `q`-octahedron: when `r < q`, every transversal `r`-edge
is contained in exactly `2 ^ (q - r - 1)` cliques of parity `p` (for each `p : ZMod 2`). -/
theorem octahedron_parity_cover_card {q r : ℕ} (hrq : r < q)
    {e : Finset (Fin q × ZMod 2)}
    (he : e ∈ (completeMultipartiteRGraph q (ZMod 2) r).edges) (p : ZMod 2) :
    (Finset.univ.filter (fun b : Fin q → ZMod 2 =>
      e ⊆ octahedronClique b ∧ octahedronParity b = p)).card = 2 ^ (q - r - 1) := by
  simp only [completeMultipartiteRGraph, Finset.mem_filter, Finset.mem_powersetCard] at he
  have he_card : e.card = r := he.1.2
  let S : Finset (Fin q) := e.image Prod.fst
  have hS_card : S.card = r := he.2
  have hinj : Set.InjOn Prod.fst (e : Set (Fin q × ZMod 2)) :=
    Finset.injOn_of_card_image_eq (by rw [hS_card, he_card])
  let val : Fin q → ZMod 2 := fun i => if h : ∃ y, (i, y) ∈ e then h.choose else 0
  have hval : ∀ v ∈ e, val v.1 = v.2 := by
    intro v hv
    have hex : ∃ y, (v.1, y) ∈ e := ⟨v.2, hv⟩
    simp only [val, dite_eq_left hex]
    exact congrArg Prod.snd (hinj hex.choose_spec hv rfl)
  have hS_val : ∀ i ∈ S, (i, val i) ∈ e := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
    rw [hval v hv]
    exact hv
  have hSc_card : (Finset.univ \ S).card = q - r := by
    have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff : Disjoint S (Finset.univ \ S))
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hS_card] at h
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
  have hi₀_not_S : i₀ ∉ S := (Finset.mem_sdiff.mp hi₀).2
  let T : Finset (Fin q) := (Finset.univ \ S).erase i₀
  have hT_card : T.card = q - r - 1 := by
    rw [Finset.card_erase_of_mem hi₀, hSc_card]
  have hi₀_not_T : i₀ ∉ T := by simp [T]
  have hT_not_S : ∀ i ∈ T, i ∉ S := by
    intro i hi
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).2
  have hsum_split : ∀ b : Fin q → ZMod 2,
      ∑ i : Fin q, b i = (∑ i ∈ S, b i) + b i₀ + ∑ i ∈ T, b i := by
    intro b
    have hunion : S ∪ insert i₀ T = Finset.univ := by
      rw [Finset.insert_erase hi₀, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hdisj : Disjoint S (insert i₀ T) := by
      rw [Finset.insert_erase hi₀]
      exact Finset.disjoint_sdiff
    calc ∑ i : Fin q, b i
        = ∑ i ∈ S ∪ insert i₀ T, b i := by rw [hunion]
      _ = (∑ i ∈ S, b i) + ∑ i ∈ insert i₀ T, b i := Finset.sum_union hdisj
      _ = (∑ i ∈ S, b i) + (b i₀ + ∑ i ∈ T, b i) := by rw [Finset.sum_insert hi₀_not_T]
      _ = (∑ i ∈ S, b i) + b i₀ + ∑ i ∈ T, b i := by ring
  have hmem_S_eq : ∀ (b : Fin q → ZMod 2), e ⊆ octahedronClique b → ∀ i ∈ S, b i = val i := by
    intro b hb i hi
    have hmem := hb (hS_val i hi)
    simp only [octahedronClique, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨j, hj⟩
    have hj1 : j = i := congrArg Prod.fst hj
    have hj2 : b j = val i := congrArg Prod.snd hj
    subst hj1
    exact hj2
  have hcard_rhs : (Finset.univ : Finset (T → ZMod 2)).card = 2 ^ (q - r - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card, hT_card]
  rw [← hcard_rhs]
  refine Finset.card_bij (fun b _ => fun j : T => b j.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro b₁ hb₁ b₂ hb₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    have hS_eq : ∀ i ∈ S, b₁ i = b₂ i := by
      intro i hi
      rw [hmem_S_eq b₁ hb₁.1 i hi, hmem_S_eq b₂ hb₂.1 i hi]
    have hT_eq : ∀ i ∈ T, b₁ i = b₂ i := by
      intro i hi
      exact congrFun heq ⟨i, hi⟩
    have hi₀_eq : b₁ i₀ = b₂ i₀ := by
      have h1 := hb₁.2
      have h2 := hb₂.2
      simp only [octahedronParity, hsum_split] at h1 h2
      have hs1 : ∑ i ∈ S, b₁ i = ∑ i ∈ S, b₂ i := Finset.sum_congr rfl hS_eq
      have hs2 : ∑ i ∈ T, b₁ i = ∑ i ∈ T, b₂ i := Finset.sum_congr rfl hT_eq
      rw [hs1, hs2] at h1
      have h3 : (∑ i ∈ S, b₂ i) + b₁ i₀ + ∑ i ∈ T, b₂ i =
          (∑ i ∈ S, b₂ i) + b₂ i₀ + ∑ i ∈ T, b₂ i := h1.trans h2.symm
      exact add_left_cancel (add_right_cancel h3)
    funext i
    by_cases h1 : i ∈ S
    · exact hS_eq i h1
    · by_cases h2 : i = i₀
      · rw [h2, hi₀_eq]
      · exact hT_eq i (Finset.mem_erase.mpr ⟨h2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h1⟩⟩)
  · intro c _
    let b : Fin q → ZMod 2 := fun i =>
      if i ∈ S then val i
      else if hT : i ∈ T then c ⟨i, hT⟩
      else p - (∑ j ∈ S, val j) - ∑ j : T, c j
    refine ⟨b, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [octahedronClique, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨v.1, ?_⟩
        have hvS : v.1 ∈ S := Finset.mem_image.mpr ⟨v, hv, rfl⟩
        simp only [b, ite_eq_left hvS, hval v hv]
      · simp only [octahedronParity, hsum_split]
        have hsS : ∑ i ∈ S, b i = ∑ i ∈ S, val i :=
          Finset.sum_congr rfl (fun i hi => by simp only [b, ite_eq_left hi])
        have hbi₀ : b i₀ = p - (∑ j ∈ S, val j) - ∑ j : T, c j := by
          simp only [b, ite_eq_right hi₀_not_S, dite_eq_right hi₀_not_T]
        have hsT : ∑ i ∈ T, b i = ∑ j : T, c j := by
          rw [← Finset.sum_coe_sort T b]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [b, ite_eq_right (hT_not_S j.1 j.2), dite_eq_left j.2]
        rw [hsS, hbi₀, hsT]
        ring
    · funext j
      simp only [b, ite_eq_right (hT_not_S j.1 j.2), dite_eq_left j.2]

/-- The `(r + 1)`-octahedron admits two completely disjoint exact `K_{r+1}^r`-decompositions
(formed by the even-parity and odd-parity transversal cliques). -/
theorem octahedron_hasTwoDisjointDecomps (r : ℕ) :
    ∃ w₀ w₁ : Finset (Fin (r + 1) × ZMod 2) → ℕ,
      (completeMultipartiteRGraph (r + 1) (ZMod 2) r).IsCliqueDecomp (r + 1) 1 w₀ ∧
      (completeMultipartiteRGraph (r + 1) (ZMod 2) r).IsCliqueDecomp (r + 1) 1 w₁ ∧
      ∀ Q, w₀ Q = 0 ∨ w₁ Q = 0 := by
  let H := completeMultipartiteRGraph (r + 1) (ZMod 2) r
  have hmem_inj := octahedronClique_mem_cliques_and_injective (r + 1) r
  have hmem := hmem_inj.1
  have hinj := hmem_inj.2
  let S : ZMod 2 → Finset (Finset (Fin (r + 1) × ZMod 2)) := fun p =>
    (Finset.univ.filter (fun b : Fin (r + 1) → ZMod 2 => octahedronParity b = p)).image
      octahedronClique
  let w : ZMod 2 → Finset (Fin (r + 1) × ZMod 2) → ℕ := fun p Q => if Q ∈ S p then 1 else 0
  have hdecomp : ∀ p : ZMod 2, H.IsCliqueDecomp (r + 1) 1 (w p) := by
    intro p
    have hsupp : ∀ Q, w p Q ≠ 0 → Q ∈ H.cliques (r + 1) := by
      intro Q hQ
      have hmemS : Q ∈ S p := by
        by_contra hnot
        exact hQ (ite_eq_right hnot)
      rcases Finset.mem_image.mp hmemS with ⟨b, _, rfl⟩
      exact hmem b
    have hsupp' : ∀ Q, Q ∉ H.cliques (r + 1) → w p Q = 0 := by
      intro Q hQ
      by_contra hne
      exact hQ (hsupp Q hne)
    have hcov : ∀ e ∈ H.edges, ∑ Q ∈ (H.cliques (r + 1)).filter (e ⊆ ·), w p Q = 1 := by
      intro e he
      have hset :
          ((H.cliques (r + 1)).filter (e ⊆ ·)).filter (· ∈ S p) =
            (Finset.univ.filter (fun b : Fin (r + 1) → ZMod 2 =>
              e ⊆ octahedronClique b ∧ octahedronParity b = p)).image octahedronClique := by
        ext Q
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨⟨_, heQ⟩, ⟨b, hb, rfl⟩⟩
          exact ⟨b, ⟨heQ, hb⟩, rfl⟩
        · rintro ⟨b, ⟨heQ, hb⟩, rfl⟩
          exact ⟨⟨hmem b, heQ⟩, ⟨b, hb, rfl⟩⟩
      calc
        ∑ Q ∈ (H.cliques (r + 1)).filter (e ⊆ ·), w p Q
            = (((H.cliques (r + 1)).filter (e ⊆ ·)).filter (· ∈ S p)).card := by
              simp only [w, Finset.sum_boole, Nat.cast_id]
        _ = ((Finset.univ.filter (fun b : Fin (r + 1) → ZMod 2 =>
              e ⊆ octahedronClique b ∧ octahedronParity b = p)).image octahedronClique).card := by
              rw [hset]
        _ = (Finset.univ.filter (fun b : Fin (r + 1) → ZMod 2 =>
              e ⊆ octahedronClique b ∧ octahedronParity b = p)).card :=
              Finset.card_image_of_injective _ hinj
        _ = 2 ^ (r + 1 - r - 1) := octahedron_parity_cover_card (Nat.lt_succ_self r) he p
        _ = 1 := by simp
    exact ⟨hsupp, hcov⟩
  refine ⟨w 0, w 1, hdecomp 0, hdecomp 1, ?_⟩
  intro Q
  by_cases h0 : Q ∈ S 0
  · right
    have h1 : Q ∉ S 1 := by
      intro hmem1
      rcases Finset.mem_image.mp h0 with ⟨b₀, hb₀, rfl⟩
      rcases Finset.mem_image.mp hmem1 with ⟨b₁, hb₁, hEq⟩
      have hb : b₁ = b₀ := hinj hEq
      subst hb
      have hp0 : octahedronParity b₁ = 0 := (Finset.mem_filter.mp hb₀).2
      have hp1 : octahedronParity b₁ = 1 := (Finset.mem_filter.mp hb₁).2
      have h01 : (0 : ZMod 2) = 1 := hp0.symm.trans hp1
      exact absurd h01 (by decide)
    exact ite_eq_right h1
  · left
    exact ite_eq_right h0

/-- An `r`-graph `A` is a `K_q^r`-absorber for an `r`-graph `L` if `A` and `L` are
edge-disjoint and both `A` and `A ∪ L` admit exact `K_q^r`-decompositions. -/
def IsAbsorber {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (q : ℕ) (A L : RGraph V r) : Prop :=
  Disjoint A.edges L.edges ∧ A.HasCliqueDecomp q 1 ∧ (rGraphUnion A L).HasCliqueDecomp q 1

/-- Necessary divisibility condition for absorbability: any `r`-graph `L` admitting a
`K_q^r`-absorber is `(q, 1)`-divisible. -/
theorem IsAbsorber.isDivisible {V : Type*} [Fintype V] [DecidableEq V] {r q : ℕ}
    (A L : RGraph V r) (h : IsAbsorber q A L) : L.IsDivisible q 1 := by
  rcases h with ⟨hd, hA, hAL⟩
  intro I hI
  have h1 := hA.isDivisible I hI
  have h2 := hAL.isDivisible I hI
  rw [codeg_rGraphUnion_of_disjoint A L hd I] at h2
  simp only [one_mul] at h1 h2 ⊢
  exact (Nat.dvd_add_right h1).mp h2

/-- Explicit single-clique octahedral absorber: removing one even-parity clique `Q₀` from
the `(r + 1)`-octahedron produces a `K_{r+1}^r`-absorber for `cliqueRGraph Q₀ r`. -/
theorem octahedron_singleClique_isAbsorber (r : ℕ)
    (b₀ : Fin (r + 1) → ZMod 2) (hb₀ : octahedronParity b₀ = 0) :
    IsAbsorber (r + 1)
      (rGraphSub (completeMultipartiteRGraph (r + 1) (ZMod 2) r)
        (cliqueRGraph (octahedronClique b₀) r))
      (cliqueRGraph (octahedronClique b₀) r) := by
  set H := completeMultipartiteRGraph (r + 1) (ZMod 2) r
  set Q₀ := octahedronClique b₀
  set L := cliqueRGraph Q₀ r
  set A := rGraphSub H L
  have h_mem_inj := octahedronClique_mem_cliques_and_injective (r + 1) r
  have hL_sub : L.edges ⊆ H.edges := by
    have hQ₀ := h_mem_inj.1 b₀
    simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard] at hQ₀
    exact hQ₀.2
  refine ⟨Finset.sdiff_disjoint, ?_, ?_⟩
  · set S0 : Finset (Fin (r + 1) → ZMod 2) :=
      Finset.univ.filter (fun b => octahedronParity b = 0 ∧ b ≠ b₀)
    set S : Finset (Finset (Fin (r + 1) × ZMod 2)) := S0.image octahedronClique
    let w : Finset (Fin (r + 1) × ZMod 2) → ℕ := fun Q => if Q ∈ S then 1 else 0
    have hS_sub : S ⊆ A.cliques (r + 1) := by
      intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hb_par, hb_ne⟩
      have hb_cl := h_mem_inj.1 b
      simp only [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard] at hb_cl ⊢
      refine ⟨hb_cl.1, ?_⟩
      intro e he
      have heH : e ∈ H.edges := hb_cl.2 he
      refine Finset.mem_sdiff.mpr ⟨heH, fun heL => ?_⟩
      have hcard := octahedron_parity_cover_card (Nat.lt_succ_self r) heH 0
      have hcard1 :
          (Finset.univ.filter (fun b' : Fin (r + 1) → ZMod 2 =>
            e ⊆ octahedronClique b' ∧ octahedronParity b' = 0)).card ≤ 1 := by
        rw [hcard]
        have : r + 1 - r - 1 = 0 := by omega
        simp
      have hb_in : b ∈ Finset.univ.filter (fun b' : Fin (r + 1) → ZMod 2 =>
          e ⊆ octahedronClique b' ∧ octahedronParity b' = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp he).1, hb_par⟩
      have hb₀_in : b₀ ∈ Finset.univ.filter (fun b' : Fin (r + 1) → ZMod 2 =>
          e ⊆ octahedronClique b' ∧ octahedronParity b' = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp heL).1, hb₀⟩
      exact hb_ne (Finset.card_le_one.mp hcard1 b hb_in b₀ hb₀_in)
    refine ⟨w, ?_, ?_⟩
    · intro Q
      have hsupp : w Q ≠ 0 → Q ∈ A.cliques (r + 1) := by
        intro h
        simp only [w, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
        exact hS_sub h
      tauto
    · intro e he
      have heH : e ∈ H.edges := (Finset.mem_sdiff.mp he).1
      have heL : e ∉ L.edges := (Finset.mem_sdiff.mp he).2
      have he_not_sub : ¬ e ⊆ Q₀ := fun hsub =>
        heL (Finset.mem_powersetCard.mpr ⟨hsub, H.2 e heH⟩)
      simp only [w, Finset.sum_boole, Nat.cast_id]
      have hfilt :
          ((A.cliques (r + 1)).filter (e ⊆ ·)).filter (· ∈ S) =
          (Finset.univ.filter (fun b : Fin (r + 1) → ZMod 2 =>
            e ⊆ octahedronClique b ∧ octahedronParity b = 0)).image octahedronClique := by
        ext Q
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S, S0]
        constructor
        · rintro ⟨⟨_, heQ⟩, ⟨b, ⟨hb_par, _⟩, rfl⟩⟩
          exact ⟨b, ⟨heQ, hb_par⟩, rfl⟩
        · rintro ⟨b, ⟨heQ, hb_par⟩, rfl⟩
          have hb_ne : b ≠ b₀ := by
            rintro rfl
            exact he_not_sub heQ
          have hmemS : octahedronClique b ∈ S :=
            Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_par, hb_ne⟩, rfl⟩
          exact ⟨⟨hS_sub hmemS, heQ⟩, ⟨b, ⟨hb_par, hb_ne⟩, rfl⟩⟩
      rw [hfilt, Finset.card_image_of_injective _ h_mem_inj.2,
        octahedron_parity_cover_card (Nat.lt_succ_self r) heH 0]
      have : r + 1 - r - 1 = 0 := by omega
      simp
  · have hunion : rGraphUnion A L = H := by
      have heq : (rGraphUnion A L).edges = H.edges := Finset.sdiff_union_of_subset hL_sub
      rcases h1 : rGraphUnion A L with ⟨e1, u1⟩
      rcases h2 : H with ⟨e2, u2⟩
      simp only [h1, h2] at heq
      subst heq
      rfl
    rw [hunion]
    obtain ⟨w₀, _, hw₀, _, _⟩ := octahedron_hasTwoDisjointDecomps r
    exact ⟨w₀, hw₀⟩

/-- Universal absorber bank theorem: given pairwise edge-disjoint absorbers `A i` for
pairwise edge-disjoint leftover pieces `L i` (with every `A i` edge-disjoint from every
`L j`), the union `⋃ i ∈ ι, A i` absorbs `⋃ i ∈ S, L i` for every subset `S ⊆ ι`. -/
theorem disjointUnion_isAbsorber_of_subset {α V : Type*} [Fintype V] [DecidableEq V]
    {r q : ℕ} (ι : Finset α) (A L : α → RGraph V r)
    (habs : ∀ i ∈ ι, IsAbsorber q (A i) (L i))
    (hAA : (ι : Set α).Pairwise (fun i j => Disjoint (A i).edges (A j).edges))
    (hLL : (ι : Set α).Pairwise (fun i j => Disjoint (L i).edges (L j).edges))
    (hAL : ∀ i ∈ ι, ∀ j ∈ ι, Disjoint (A i).edges (L j).edges)
    {S : Finset α} (hS : S ⊆ ι) :
    IsAbsorber q (rGraphBiUnion ι A) (rGraphBiUnion S L) := by
  classical
  induction ι using Finset.induction generalizing S with
  | empty =>
    have hS0 : S = ∅ := Finset.subset_empty.mp hS
    subst hS0
    refine ⟨?_, ?_, ?_⟩
    · simp [rGraphBiUnion]
    · exact ⟨fun _ => 0, by simp [RGraph.IsCliqueDecomp, rGraphBiUnion]⟩
    · exact ⟨fun _ => 0, by simp [RGraph.IsCliqueDecomp, rGraphUnion, rGraphBiUnion]⟩
  | @insert i s hi ih =>
    have habs_s : ∀ j ∈ s, IsAbsorber q (A j) (L j) :=
      fun j hj => habs j (Finset.mem_insert_of_mem hj)
    have hAA_s : (s : Set α).Pairwise (fun j k => Disjoint (A j).edges (A k).edges) :=
      hAA.mono (by intro j hj; exact Finset.mem_insert_of_mem hj)
    have hLL_s : (s : Set α).Pairwise (fun j k => Disjoint (L j).edges (L k).edges) :=
      hLL.mono (by intro j hj; exact Finset.mem_insert_of_mem hj)
    have hAL_s : ∀ j ∈ s, ∀ k ∈ s, Disjoint (A j).edges (L k).edges :=
      fun j hj k hk => hAL j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have hi_abs : IsAbsorber q (A i) (L i) := habs i (Finset.mem_insert_self i s)
    have hdisjAiAs : Disjoint (A i).edges (rGraphBiUnion s A).edges := by
      simp only [rGraphBiUnion, Finset.disjoint_biUnion_right]
      intro j hj
      exact hAA (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hEqA : rGraphBiUnion (insert i s) A = rGraphUnion (A i) (rGraphBiUnion s A) := by
      simp only [rGraphBiUnion, rGraphUnion, Finset.biUnion_insert]
    have hdisjAL : Disjoint (rGraphBiUnion (insert i s) A).edges (rGraphBiUnion S L).edges := by
      simp only [rGraphBiUnion]
      rw [Finset.disjoint_biUnion_left]
      intro j hj
      rw [Finset.disjoint_biUnion_right]
      intro k hk
      exact hAL j hj k (hS hk)
    by_cases hiS : i ∈ S
    · have hS' : S.erase i ⊆ s := by
        intro x hx
        rcases Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hx)) with rfl | h
        · exact ((Finset.mem_erase.mp hx).1 rfl).elim
        · exact h
      have hIH := ih habs_s hAA_s hLL_s hAL_s hS'
      refine ⟨hdisjAL, ?_, ?_⟩
      · rw [hEqA]
        exact hasCliqueDecomp_rGraphUnion_of_disjoint _ _ hdisjAiAs hi_abs.2.1 hIH.2.1
      · have hEqUL : rGraphUnion (rGraphBiUnion (insert i s) A) (rGraphBiUnion S L) =
            rGraphUnion (rGraphUnion (A i) (L i))
              (rGraphUnion (rGraphBiUnion s A) (rGraphBiUnion (S.erase i) L)) := by
          have hSL : S.biUnion (fun j => (L j).edges) =
              (L i).edges ∪ (S.erase i).biUnion (fun j => (L j).edges) := by
            conv_lhs => rw [← Finset.insert_erase hiS]
            rw [Finset.biUnion_insert]
          simp only [rGraphUnion, rGraphBiUnion]
          congr 1
          rw [Finset.biUnion_insert, hSL]
          ext e
          simp only [Finset.mem_union]
          tauto
        rw [hEqUL]
        have hdisjAiLS' : Disjoint (A i).edges (rGraphBiUnion (S.erase i) L).edges := by
          simp only [rGraphBiUnion, Finset.disjoint_biUnion_right]
          intro j hj
          exact hAL i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem (hS' hj))
        have hdisjLiAs : Disjoint (L i).edges (rGraphBiUnion s A).edges := by
          simp only [rGraphBiUnion, Finset.disjoint_biUnion_right]
          intro j hj
          exact (hAL j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i s)).symm
        have hdisjLiLS' : Disjoint (L i).edges (rGraphBiUnion (S.erase i) L).edges := by
          simp only [rGraphBiUnion, Finset.disjoint_biUnion_right]
          intro j hj
          exact hLL (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem (hS' hj))
            (fun h => hi (h ▸ hS' hj))
        have hdisjUL : Disjoint (rGraphUnion (A i) (L i)).edges
            (rGraphUnion (rGraphBiUnion s A) (rGraphBiUnion (S.erase i) L)).edges := by
          simp only [rGraphUnion, Finset.disjoint_union_left, Finset.disjoint_union_right]
          exact ⟨⟨hdisjAiAs, hdisjLiAs⟩, ⟨hdisjAiLS', hdisjLiLS'⟩⟩
        exact hasCliqueDecomp_rGraphUnion_of_disjoint _ _ hdisjUL hi_abs.2.2 hIH.2.2
    · have hS' : S ⊆ s := by
        intro x hx
        rcases Finset.mem_insert.mp (hS hx) with rfl | h
        · exact (hiS hx).elim
        · exact h
      have hIH := ih habs_s hAA_s hLL_s hAL_s hS'
      refine ⟨hdisjAL, ?_, ?_⟩
      · rw [hEqA]
        exact hasCliqueDecomp_rGraphUnion_of_disjoint _ _ hdisjAiAs hi_abs.2.1 hIH.2.1
      · have hEqUL : rGraphUnion (rGraphBiUnion (insert i s) A) (rGraphBiUnion S L) =
            rGraphUnion (A i) (rGraphUnion (rGraphBiUnion s A) (rGraphBiUnion S L)) := by
          simp only [rGraphUnion, rGraphBiUnion]
          congr 1
          rw [Finset.biUnion_insert, Finset.union_assoc]
        rw [hEqUL]
        have hdisjAiLS : Disjoint (A i).edges (rGraphBiUnion S L).edges := by
          simp only [rGraphBiUnion, Finset.disjoint_biUnion_right]
          intro j hj
          exact hAL i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem (hS' hj))
        have hdisjUL : Disjoint (A i).edges
            (rGraphUnion (rGraphBiUnion s A) (rGraphBiUnion S L)).edges := by
          simp only [rGraphUnion, Finset.disjoint_union_right]
          exact ⟨hdisjAiAs, hdisjAiLS⟩
        exact hasCliqueDecomp_rGraphUnion_of_disjoint _ _ hdisjUL hi_abs.2.1 hIH.2.2

/-- Template-packing-absorber synthesis: if `A` is a subgraph of `H`, `P` is a `q`-clique
packing in `H \ A`, and `A` absorbs the leftover `(H \ A) \ P`, then `H` admits an exact
`K_q^r`-decomposition. -/
theorem hasCliqueDecomp_of_absorber_and_packing {V : Type*} [Fintype V] [DecidableEq V]
    {r q : ℕ} (H A : RGraph V r) (P : Finset (Finset V))
    (hsub : A.edges ⊆ H.edges)
    (hP : IsCliquePacking (rGraphSub H A) q P)
    (habs : IsAbsorber q A (removePacking (rGraphSub H A) P)) :
    H.HasCliqueDecomp q 1 := by
  have hPH : IsCliquePacking H q P := by
    refine ⟨fun Q hQ => ?_, hP.2⟩
    have hQ' := hP.1 Q hQ
    simp only [RGraph.cliques, rGraphSub, Finset.mem_filter, Finset.subset_iff,
      Finset.mem_sdiff] at hQ' ⊢
    aesop
  have hdisj : ∀ e ∈ P.biUnion (fun Q => Q.powersetCard r), e ∉ A.edges := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨Q, hQ, heQ⟩
    have hQ' := hP.1 Q hQ
    simp only [RGraph.cliques, rGraphSub, Finset.mem_filter, Finset.subset_iff,
      Finset.mem_sdiff] at hQ'
    aesop
  have heq : removePacking H P = rGraphUnion A (removePacking (rGraphSub H A) P) := by
    dsimp only [removePacking, rGraphUnion, rGraphSub]
    congr 1
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨heH, heP⟩
      by_cases heA : e ∈ A.edges
      · exact Or.inl heA
      · exact Or.inr ⟨⟨heH, heA⟩, heP⟩
    · rintro (heA | ⟨⟨heH, _⟩, heP⟩)
      · exact ⟨hsub heA, fun heP => hdisj e heP heA⟩
      · exact ⟨heH, heP⟩
  apply hasCliqueDecomp_of_removePacking H P hPH
  rw [heq]
  exact habs.2.2

end PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.TemplateAbsorber
