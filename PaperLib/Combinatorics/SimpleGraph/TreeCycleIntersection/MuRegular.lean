module

public import PaperLib.Combinatorics.SimpleGraph.TreeCycleIntersection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.TreeCycleIntersection.StarOptimality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mu$-Regular Universal-Vertex Graphs and the Dubinsky–Massri–Taubin Conjecture

This module develops degree-balanced universal-vertex graphs ($\mu$-regular graphs), their
vertex-count characterization and closed intersection-number formula, existence and strict
optimality among universal-vertex graphs via local degree-balancing edge switches, the canonical
open Dubinsky–Massri–Taubin $\mu$-regularity conjecture, its conditional tight $\bar{l}_{n,m}$ lower
bound across all connected graphs, and concrete $5$-vertex benchmark witnesses:

* **Arithmetic bar bound and $\mu$-regular graphs**: defines `PaperLib.SimpleGraph.muQuotient`,
  `PaperLib.SimpleGraph.muRemainder`, `PaperLib.SimpleGraph.mstciBarBoundNat`, and
  `PaperLib.SimpleGraph.IsMuRegular` (with zero decidability or edge-finiteness binders), proves
  independence of the universal-vertex witness
  (`PaperLib.SimpleGraph.IsMuRegular.forall_of_isUniversal`), equivalence with exact vertex counts
  of degrees `q + 1` and `q + 2` (`PaperLib.SimpleGraph.isMuRegular_iff_card_degree_eq`), and the
  closed formula `mstciNumber G = mstciBarBoundNat (Fintype.card V) G.cyclomaticNumber`
  (`PaperLib.SimpleGraph.IsMuRegular.mstciNumber_eq`).
* **Existence and strict optimality**: proves existence of `m`-edge $\mu$-regular graphs on any
  finite vertex type of cardinality `n ≥ 2` for all `n - 1 ≤ m ≤ n.choose 2`
  (`PaperLib.SimpleGraph.exists_isMuRegular_on`, `PaperLib.SimpleGraph.exists_isMuRegular`), and
  proves via an explicit degree-balancing edge switch that every $\mu$-regular graph strictly beats
  every non-$\mu$-regular universal-vertex graph of the same order and size
  (`PaperLib.SimpleGraph.mstciNumber_lt_of_isMuRegular_of_not_isMuRegular`).
* **Open $\mu$-regularity conjecture and conditional lower bound**: defines
  `PaperLib.SimpleGraph.MSTCIMuRegularConjecture`, proves its universe-polymorphic transport across
  arbitrary finite vertex types (`PaperLib.SimpleGraph.MSTCIMuRegularConjecture.mstciNumber_le`),
  and deduces the conditional tight lower bound
  `mstciBarBoundNat (Fintype.card V) H.cyclomaticNumber ≤ mstciNumber H`
  (`PaperLib.SimpleGraph.MSTCIMuRegularConjecture.mstciBarBoundNat_le_mstciNumber`).
* **Concrete `Fin 5` benchmark witnesses**: constructs on `Fin 5` (`m = 6`, `μ = 2`) the
  $\mu$-regular bowtie/windmill graph `PaperLib.SimpleGraph.muRegularFin5Graph`
  (`mstciNumber = 0`) and the non-$\mu$-regular universal-vertex graph
  `PaperLib.SimpleGraph.nonMuRegularFin5Graph` (`mstciNumber = 1 > 0`).

## Main definitions

* `PaperLib.SimpleGraph.muQuotient`, `PaperLib.SimpleGraph.muRemainder`,
  `PaperLib.SimpleGraph.mstciBarBoundNat`, `PaperLib.SimpleGraph.IsMuRegular`,
  `PaperLib.SimpleGraph.MSTCIMuRegularConjecture`, `PaperLib.SimpleGraph.muRegularFin5Graph`,
  `PaperLib.SimpleGraph.nonMuRegularFin5Graph`

## Main results

* `PaperLib.SimpleGraph.muQuotient_def`, `PaperLib.SimpleGraph.muRemainder_def`,
  `PaperLib.SimpleGraph.mstciBarBoundNat_def`,
  `PaperLib.SimpleGraph.mstciBarBoundNat_eq_weighted_sum`
* `PaperLib.SimpleGraph.isMuRegular_def`, `PaperLib.SimpleGraph.isMuRegular_iff`,
  `PaperLib.SimpleGraph.isMuRegular_iff_degree`, `PaperLib.SimpleGraph.Iso.isMuRegular_iff`,
  `PaperLib.SimpleGraph.IsMuRegular.forall_of_isUniversal`,
  `PaperLib.SimpleGraph.isMuRegular_iff_card_degree_eq`,
  `PaperLib.SimpleGraph.IsMuRegular.mstciNumber_eq`,
  `PaperLib.SimpleGraph.IsMuRegular.mstciNumber_eq_of_card`
* `PaperLib.SimpleGraph.exists_isMuRegular_on`, `PaperLib.SimpleGraph.exists_isMuRegular`,
  `PaperLib.SimpleGraph.mstciNumber_lt_of_isMuRegular_of_not_isMuRegular`
* `PaperLib.SimpleGraph.mstciMuRegularConjecture_def`,
  `PaperLib.SimpleGraph.mstciMuRegularConjecture_iff`,
  `PaperLib.SimpleGraph.MSTCIMuRegularConjecture.mstciNumber_le`,
  `PaperLib.SimpleGraph.MSTCIMuRegularConjecture.mstciBarBoundNat_le_mstciNumber`
* `PaperLib.SimpleGraph.isMuRegular_muRegularFin5Graph`,
  `PaperLib.SimpleGraph.mstciNumber_muRegularFin5Graph`,
  `PaperLib.SimpleGraph.not_isMuRegular_nonMuRegularFin5Graph`,
  `PaperLib.SimpleGraph.mstciNumber_nonMuRegularFin5Graph`

## References

* M. Dubinsky, C. Massri, and G. Taubin, *Minimum Spanning Tree Cycle Intersection problem*,
  Discrete Applied Mathematics (2021), DOI `10.1016/j.dam.2021.01.031`.
* M.-J. Chen and K.-M. Chao, *Proof of a Conjecture About Minimum Spanning Tree Cycle
  Intersection*, Discrete Applied Mathematics (2022), DOI `10.1016/j.dam.2022.06.030`.
* N. Deo, G. Prabhu, and M. S. Krishnamoorthy, *Algorithms for Generating Fundamental Cycles in a
  Graph*, ACM Transactions on Mathematical Software (1982), DOI `10.1145/355984.355988`.
* R. Diestel, *Graph Theory*, Springer (2025), DOI `10.1007/978-3-662-70107-2`.
* J. Oxley, *Matroid Theory*, Oxford University Press (2011),
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.

## Tags

graph theory, spanning tree, universal vertex, mu-regular graph, degree balance,
cycle intersection, MSTCI
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Arithmetic Bar Bound and $\mu$-Regular Universal-Vertex Graphs -/

section MuRegularDefs

variable {V W : Type*}

/-- Euclidean quotient $q = \lfloor 2\mu / (n - 1) \rfloor$ in the $\mu$-regularity parameters. -/
@[expose] def muQuotient (n μ : ℕ) : ℕ := (2 * μ) / (n - 1)

/-- Definitional characterization of `PaperLib.SimpleGraph.muQuotient`. -/
theorem muQuotient_def (n μ : ℕ) : muQuotient n μ = (2 * μ) / (n - 1) := rfl

/-- Euclidean remainder $r = (2\mu) \bmod (n - 1)$ in the $\mu$-regularity parameters. -/
@[expose] def muRemainder (n μ : ℕ) : ℕ := (2 * μ) % (n - 1)

/-- Definitional characterization of `PaperLib.SimpleGraph.muRemainder`. -/
theorem muRemainder_def (n μ : ℕ) : muRemainder n μ = (2 * μ) % (n - 1) := rfl

/-- The *bar lower-bound formula* $\bar{l}(n, \mu) = (n - 1)\binom{q}{2} + qr$, where
$q = \lfloor 2\mu / (n - 1) \rfloor$ and $r = (2\mu) \bmod (n - 1)$. -/
@[expose] def mstciBarBoundNat (n μ : ℕ) : ℕ :=
  (n - 1) * (muQuotient n μ).choose 2 + muQuotient n μ * muRemainder n μ

/-- Definitional characterization of `PaperLib.SimpleGraph.mstciBarBoundNat`. -/
theorem mstciBarBoundNat_def (n μ : ℕ) :
    mstciBarBoundNat n μ =
      (n - 1) * (muQuotient n μ).choose 2 + muQuotient n μ * muRemainder n μ := rfl

/-- Pascal-identity equivalence $(n - 1 - r)\binom{q}{2} + r\binom{q + 1}{2} =
(n - 1)\binom{q}{2} + qr$ whenever $1 < n$. -/
theorem mstciBarBoundNat_eq_weighted_sum {n μ : ℕ} (hn : 1 < n) :
    (n - 1 - muRemainder n μ) * (muQuotient n μ).choose 2 +
        muRemainder n μ * (muQuotient n μ + 1).choose 2 =
      mstciBarBoundNat n μ := by
  have hr_lt : muRemainder n μ < n - 1 := Nat.mod_lt (2 * μ) (by omega)
  have hchoose : (muQuotient n μ + 1).choose 2 = (muQuotient n μ).choose 2 + muQuotient n μ := by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ (muQuotient n μ) 1
  rw [mstciBarBoundNat_def, hchoose, mul_add, ← add_assoc, ← add_mul,
    Nat.sub_add_cancel (Nat.le_of_lt hr_lt), mul_comm (muRemainder n μ)]

/-- A finite simple graph `G` is *$\mu$-regular* if it possesses a universal vertex `u` such that
every vertex `v ≠ u` has degree in `{q + 1, q + 2}`, where
`q = (2 * (G.edgeSet.ncard + 1 - Fintype.card V)) / (Fintype.card V - 1)`. -/
@[expose] def IsMuRegular [Fintype V] (G : SimpleGraph V) : Prop :=
  let μ := G.edgeSet.ncard + 1 - Fintype.card V
  let q := muQuotient (Fintype.card V) μ
  ∃ u : V, G.IsUniversal u ∧
    ∀ v : V, v ≠ u → (G.neighborSet v).ncard = q + 1 ∨ (G.neighborSet v).ncard = q + 2

/-- Definitional characterization of `PaperLib.SimpleGraph.IsMuRegular`. -/
theorem isMuRegular_def [Fintype V] (G : SimpleGraph V) :
    IsMuRegular G ↔
      let μ := G.edgeSet.ncard + 1 - Fintype.card V
      let q := muQuotient (Fintype.card V) μ
      ∃ u : V, G.IsUniversal u ∧
        ∀ v : V, v ≠ u → (G.neighborSet v).ncard = q + 1 ∨ (G.neighborSet v).ncard = q + 2 :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsMuRegular`. -/
@[grind =]
theorem isMuRegular_iff [Fintype V] {G : SimpleGraph V} :
    IsMuRegular G ↔
      ∃ u : V, G.IsUniversal u ∧
        ∀ v : V, v ≠ u →
          (G.neighborSet v).ncard =
              muQuotient (Fintype.card V) (G.edgeSet.ncard + 1 - Fintype.card V) + 1 ∨
            (G.neighborSet v).ncard =
              muQuotient (Fintype.card V) (G.edgeSet.ncard + 1 - Fintype.card V) + 2 := Iff.rfl

private lemma ncard_neighborSet_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (G.neighborSet v).ncard = G.degree v := by
  classical
  exact (congrArg Set.ncard (G.coe_neighborFinset v).symm).trans
    ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree v))

private lemma ncard_edgeSet_sub_eq_cyclomaticNumber [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {u : V} (hu : G.IsUniversal u) :
    G.edgeSet.ncard + 1 - Fintype.card V = G.cyclomaticNumber := by
  rw [(_root_.SimpleGraph.Connected.of_isUniversal hu).cyclomaticNumber_eq, ← G.coe_edgeFinset,
    Set.ncard_coe_finset]

/-- Characterization of `PaperLib.SimpleGraph.IsMuRegular` in terms of `G.degree` and
`G.cyclomaticNumber` when `[DecidableRel G.Adj]` and `[Fintype G.edgeSet]` are present. -/
theorem isMuRegular_iff_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype G.edgeSet] :
    IsMuRegular G ↔
      ∃ u : V, G.IsUniversal u ∧
        ∀ v : V, v ≠ u →
          G.degree v = muQuotient (Fintype.card V) G.cyclomaticNumber + 1 ∨
            G.degree v = muQuotient (Fintype.card V) G.cyclomaticNumber + 2 := by
  rw [isMuRegular_iff]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦
    forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [ncard_neighborSet_eq_degree, ncard_edgeSet_sub_eq_cyclomaticNumber hu]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsMuRegular`. -/
theorem Iso.isMuRegular_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMuRegular G ↔ IsMuRegular H := by
  classical
  rw [isMuRegular_iff_degree, isMuRegular_iff_degree, e.cyclomaticNumber_eq,
    Fintype.card_congr e.toEquiv]
  constructor
  · rintro ⟨u, hu, hdeg⟩
    refine ⟨e u, fun w hwu ↦ ?_, fun w hwu ↦ ?_⟩
    · have hne : u ≠ e.symm w := fun h ↦ hwu (by rw [h, e.apply_symm_apply])
      simpa using e.map_adj_iff.mpr (hu hne)
    · have hne : e.symm w ≠ u := fun h ↦ hwu (by rw [← h, e.apply_symm_apply])
      exact (e.symm.degree_eq w) ▸ hdeg (e.symm w) hne
  · rintro ⟨u, hu, hdeg⟩
    refine ⟨e.symm u, fun v hvu ↦ ?_, fun v hvu ↦ ?_⟩
    · have hne : u ≠ e v := fun h ↦ hvu (by rw [h, e.symm_apply_apply])
      simpa using e.symm.map_adj_iff.mpr (hu hne)
    · have hne : e v ≠ u := fun h ↦ hvu (by rw [← h, e.symm_apply_apply])
      exact (e.degree_eq v).symm ▸ hdeg (e v) hne

private lemma sum_degree_sub_one_erase_eq_two_mul_cyclomaticNumber [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {u : V}
    (hu : G.IsUniversal u) :
    ∑ v ∈ Finset.univ.erase u, (G.degree v - 1) = 2 * G.cyclomaticNumber := by
  have hdeg_u : G.degree u = Fintype.card V - 1 := (G.degree_eq_card_sub_one u).mpr hu
  have hge1 : ∀ v ∈ Finset.univ.erase u, 1 ≤ G.degree v := fun v hv ↦ by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr
      ⟨u, (G.mem_neighborFinset v u).mpr (hu (Finset.mem_erase.mp hv).1.symm).symm⟩
  have hsum1 : ∑ v ∈ Finset.univ.erase u, (G.degree v - 1) + (Fintype.card V - 1) =
      ∑ v ∈ Finset.univ.erase u, G.degree v := by
    have hcard : ∑ _v ∈ Finset.univ.erase u, (1 : ℕ) = Fintype.card V - 1 := by simp
    rw [← hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv ↦ Nat.sub_add_cancel (hge1 v hv)
  have hhand := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdeg_u] at hhand
  have hcyc := (_root_.SimpleGraph.Connected.of_isUniversal hu).cyclomaticNumber_add_card_verts
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hcard_eq : ∀ (inst₁ inst₂ : Fintype G.edgeSet),
      (@edgeFinset _ G inst₁).card = (@edgeFinset _ G inst₂).card := fun inst₁ inst₂ ↦ by
    rw [← Set.ncard_coe_finset (@edgeFinset _ G inst₁), @coe_edgeFinset _ G inst₁,
      ← Set.ncard_coe_finset (@edgeFinset _ G inst₂), @coe_edgeFinset _ G inst₂]
  rw [hcard_eq _ ‹_›] at hhand
  omega

/-- **Independence of Universal Vertex**: in a $\mu$-regular graph `G`, *every* universal vertex
`u'` of `G` satisfies the degree-balance condition on `V \ {u'}`. -/
theorem IsMuRegular.forall_of_isUniversal [Fintype V] {G : SimpleGraph V} (hG : IsMuRegular G)
    {u' : V} (hu' : G.IsUniversal u') :
    let μ := G.edgeSet.ncard + 1 - Fintype.card V
    let q := muQuotient (Fintype.card V) μ
    ∀ v : V, v ≠ u' → (G.neighborSet v).ncard = q + 1 ∨ (G.neighborSet v).ncard = q + 2 := by
  classical
  dsimp only
  rw [ncard_edgeSet_sub_eq_cyclomaticNumber hu']
  obtain ⟨u, hu, hdeg⟩ := isMuRegular_iff_degree.mp hG
  intro v hvu'
  rw [ncard_neighborSet_eq_degree]
  by_cases huu' : u = u'
  · exact hdeg v (huu' ▸ hvu')
  · by_cases hvu : v = u
    · rw [hvu, (G.degree_eq_card_sub_one u).mpr hu, ← (G.degree_eq_card_sub_one u').mpr hu']
      exact hdeg u' (Ne.symm huu')
    · exact hdeg v hvu

/-- **Vertex-Count Equivalence for $\mu$-Regular Graphs**: on a nontrivial finite vertex set `V`
(`n ≥ 2`), `G` is $\mu$-regular iff `G` has a universal vertex `u` such that `V \ {u}` contains
`n - 1 - r` vertices of degree `q + 1` and `r` vertices of degree `q + 2`. -/
theorem isMuRegular_iff_card_degree_eq [Fintype V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] :
    let n := Fintype.card V
    let q := muQuotient n G.cyclomaticNumber
    let r := muRemainder n G.cyclomaticNumber
    IsMuRegular G ↔
      ∃ u : V, G.IsUniversal u ∧
        ((Finset.univ.erase u).filter (fun v ↦ G.degree v = q + 1)).card = n - 1 - r ∧
        ((Finset.univ.erase u).filter (fun v ↦ G.degree v = q + 2)).card = r := by
  dsimp only
  set n := Fintype.card V
  set q := muQuotient n G.cyclomaticNumber
  set r := muRemainder n G.cyclomaticNumber
  have hn : 1 < n := Fintype.one_lt_card
  have hr_lt : r < n - 1 := Nat.mod_lt _ (by omega)
  have hdiv : (n - 1) * q + r = 2 * G.cyclomaticNumber :=
    Nat.div_add_mod (2 * G.cyclomaticNumber) (n - 1)
  rw [isMuRegular_iff_degree]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  let U := Finset.univ.erase u
  let A := U.filter (fun v ↦ G.degree v = q + 1)
  let B := U.filter (fun v ↦ G.degree v = q + 2)
  have hU_card : U.card = n - 1 := by simp [U, n]
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  constructor
  · intro hdeg
    have hU_eq : A ∪ B = U := by
      ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦
        (hdeg v (Finset.mem_erase.mp hv).1).imp (fun h1 ↦ ⟨hv, h1⟩) (fun h2 ↦ ⟨hv, h2⟩)⟩
    have hcard_sum : A.card + B.card = n - 1 := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hU_eq, hU_card]
    have hsum_deg := sum_degree_sub_one_erase_eq_two_mul_cyclomaticNumber hu
    change ∑ v ∈ U, (G.degree v - 1) = 2 * G.cyclomaticNumber at hsum_deg
    rw [← hU_eq, Finset.sum_union hAB_disj] at hsum_deg
    have hsumA : ∑ v ∈ A, (G.degree v - 1) = A.card * q := by
      have hcongr : ∑ v ∈ A, (G.degree v - 1) = ∑ _v ∈ A, q :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]; omega
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    have hsumB : ∑ v ∈ B, (G.degree v - 1) = B.card * (q + 1) := by
      have hcongr : ∑ v ∈ B, (G.degree v - 1) = ∑ _v ∈ B, (q + 1) :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]; omega
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    rw [hsumA, hsumB, ← hdiv] at hsum_deg
    have hlin : A.card * q + B.card * (q + 1) = (A.card + B.card) * q + B.card := by ring
    rw [hlin, hcard_sum] at hsum_deg
    have hB : B.card = r := by omega
    have hA : A.card = n - 1 - r := by omega
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    have hU_eq : A ∪ B = U := Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (by rw [Finset.card_union_of_disjoint hAB_disj, hA, hB, hU_card]; omega)
    intro v hvu
    have hvAB : v ∈ A ∪ B := hU_eq.symm ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
    rcases Finset.mem_union.mp hvAB with hvA | hvB
    · exact Or.inl (Finset.mem_filter.mp hvA).2
    · exact Or.inr (Finset.mem_filter.mp hvB).2

/-- **Closed MSTCI Formula for $\mu$-Regular Graphs**: every $\mu$-regular graph `G` on a nontrivial
finite vertex set `V` satisfies
`mstciNumber G = mstciBarBoundNat (Fintype.card V) G.cyclomaticNumber`. -/
theorem IsMuRegular.mstciNumber_eq [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : IsMuRegular G) :
    mstciNumber G = mstciBarBoundNat (Fintype.card V) G.cyclomaticNumber := by
  classical
  obtain ⟨u, hu, hA, hB⟩ := isMuRegular_iff_card_degree_eq.mp hG
  set n := Fintype.card V
  set q := muQuotient n G.cyclomaticNumber
  set r := muRemainder n G.cyclomaticNumber
  let U := Finset.univ.erase u
  let A := U.filter (fun v ↦ G.degree v = q + 1)
  let B := U.filter (fun v ↦ G.degree v = q + 2)
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hU_eq : A ∪ B = U := Finset.eq_of_subset_of_card_le
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (by rw [Finset.card_union_of_disjoint hAB_disj, hA, hB]; simp [U, n]; omega)
  rw [IsUniversal.mstciNumber_eq_sum_choose hu]
  change ∑ w ∈ U, (G.degree w - 1).choose 2 = mstciBarBoundNat n G.cyclomaticNumber
  rw [← hU_eq, Finset.sum_union hAB_disj]
  have hsA : ∑ w ∈ A, (G.degree w - 1).choose 2 = (n - 1 - r) * q.choose 2 := by
    have hc : ∑ w ∈ A, (G.degree w - 1).choose 2 = ∑ _w ∈ A, q.choose 2 :=
      Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]; rfl
    rw [hc, Finset.sum_const, smul_eq_mul, hA]
  have hsB : ∑ w ∈ B, (G.degree w - 1).choose 2 = r * (q + 1).choose 2 := by
    have hc : ∑ w ∈ B, (G.degree w - 1).choose 2 = ∑ _w ∈ B, (q + 1).choose 2 :=
      Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]; rfl
    rw [hc, Finset.sum_const, smul_eq_mul, hB]
  rw [hsA, hsB, mstciBarBoundNat_eq_weighted_sum Fintype.one_lt_card]

/-- Decidable-free closed formula for `mstciNumber G` on a $\mu$-regular graph in terms of
`Fintype.card V` and `G.edgeSet.ncard`. -/
theorem IsMuRegular.mstciNumber_eq_of_card [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : IsMuRegular G) :
    mstciNumber G =
      mstciBarBoundNat (Fintype.card V) (G.edgeSet.ncard + 1 - Fintype.card V) := by
  classical
  rcases hG with ⟨u, hu, hdeg⟩
  have hmu : IsMuRegular G := ⟨u, hu, hdeg⟩
  rw [ncard_edgeSet_sub_eq_cyclomaticNumber hu, hmu.mstciNumber_eq]

end MuRegularDefs

/-! ### 2. Existence and Strict Optimality via Degree-Balancing Switches -/

section ExistenceAndOptimality

variable {V W : Type*}

private lemma choose_two_strict_convex {k t : ℕ} (ht : 2 ≤ t) :
    (k + t - 1).choose 2 + (k + 1).choose 2 < (k + t).choose 2 + k.choose 2 := by
  have h1 : (k + t).choose 2 = (k + t - 1).choose 2 + (k + t - 1) := by
    have hk : k + t = (k + t - 1) + 1 := by omega
    rw [hk]
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ (k + t - 1) 1
  have h2 : (k + 1).choose 2 = k.choose 2 + k := by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ k 1
  omega

/-- Local degree-balancing switch: if `H` has a universal vertex `u` on `n ≥ 2` vertices and is not
$\mu$-regular, there exists a graph `H'` on `V` with `u` universal, the same edge count, and
strictly smaller MSTCI number. -/
private lemma exists_switch_mstciNumber_lt [Fintype V] [Nontrivial V] {H : SimpleGraph V}
    {u : V} (hu : H.IsUniversal u) (hnot : ¬IsMuRegular H) :
    ∃ H' : SimpleGraph V, H'.IsUniversal u ∧ H'.edgeSet.ncard = H.edgeSet.ncard ∧
      mstciNumber H' < mstciNumber H := by
  classical
  set n := Fintype.card V
  let U := Finset.univ.erase u
  have hU_nonempty : U.Nonempty := by
    obtain ⟨v, hvu⟩ := exists_ne u
    exact ⟨v, Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩⟩
  -- Step 1: find `x, y ∈ U` with `H.degree y + 2 ≤ H.degree x`
  have hex_pair : ∃ x ∈ U, ∃ y ∈ U, H.degree y + 2 ≤ H.degree x := by
    by_contra hbal
    push Not at hbal
    obtain ⟨v_min, hv_min, hmin_le⟩ := U.exists_min_image (fun v ↦ H.degree v) hU_nonempty
    have hge1 : 1 ≤ H.degree v_min := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset v_min u).mpr
        (hu (Finset.mem_erase.mp hv_min).1.symm).symm⟩
    set a := H.degree v_min - 1
    have hdeg_in : ∀ v ∈ U, H.degree v - 1 = a ∨ H.degree v - 1 = a + 1 := fun v hv ↦ by
      have hlo : H.degree v_min ≤ H.degree v := hmin_le v hv
      have hhi := hbal v hv v_min hv_min
      omega
    let B := U.filter (fun v ↦ H.degree v - 1 = a + 1)
    let A := U.filter (fun v ↦ H.degree v - 1 = a)
    have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hU_eq : A ∪ B = U := by
      ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦
        (hdeg_in v hv).imp (fun h1 ↦ ⟨hv, h1⟩) (fun h2 ↦ ⟨hv, h2⟩)⟩
    have hU_card : U.card = n - 1 := by simp [U, n]
    have hAB_card : A.card + B.card = n - 1 := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hU_eq, hU_card]
    have hsum := sum_degree_sub_one_erase_eq_two_mul_cyclomaticNumber hu
    change ∑ v ∈ U, (H.degree v - 1) = 2 * H.cyclomaticNumber at hsum
    rw [← hU_eq, Finset.sum_union hAB_disj] at hsum
    have hsA : ∑ v ∈ A, (H.degree v - 1) = A.card * a := by
      rw [Finset.sum_congr rfl (fun _ hv ↦ (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul]
    have hsB : ∑ v ∈ B, (H.degree v - 1) = B.card * (a + 1) := by
      rw [Finset.sum_congr rfl (fun _ hv ↦ (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul]
    rw [hsA, hsB] at hsum
    have hlin : (n - 1) * a + B.card = 2 * H.cyclomaticNumber := by
      have halg : A.card * a + B.card * (a + 1) = (A.card + B.card) * a + B.card := by ring
      rw [halg, hAB_card] at hsum
      exact hsum
    have hn_gt : 1 < n := Fintype.one_lt_card
    have hmu : IsMuRegular H := by
      rw [isMuRegular_iff_degree]
      refine ⟨u, hu, fun v hvu ↦ ?_⟩
      have hvU : v ∈ U := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
      have hgv : 1 ≤ H.degree v := hge1.trans (hmin_le v hvU)
      by_cases hB_eq : B.card = n - 1
      · have hq_eq : muQuotient n H.cyclomaticNumber = a + 1 := by
          have hmul : 2 * H.cyclomaticNumber = (a + 1) * (n - 1) := by linarith
          rw [muQuotient_def, hmul, Nat.mul_div_cancel _ (by omega)]
        have hA_zero : A.card = 0 := by omega
        have hvB : v ∈ B := by
          have hvAB : v ∈ A ∪ B := hU_eq.symm ▸ hvU
          exact (Finset.mem_union.mp hvAB).resolve_left
            (Finset.card_eq_zero.mp hA_zero ▸ Finset.notMem_empty v)
        have hdv : H.degree v - 1 = a + 1 := (Finset.mem_filter.mp hvB).2
        rw [hq_eq]
        exact Or.inl (by omega)
      · have hB_lt : B.card < n - 1 := by omega
        have hq_eq : muQuotient n H.cyclomaticNumber = a := by
          rw [muQuotient_def, ← hlin,
            Nat.mul_add_div (by omega : 0 < n - 1),
            Nat.div_eq_zero_iff.mpr (Or.inr hB_lt), add_zero]
        rw [hq_eq]
        rcases hdeg_in v hvU with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    exact hnot hmu
  obtain ⟨x, hxU, y, hyU, hxy_deg⟩ := hex_pair
  have hxu : x ≠ u := (Finset.mem_erase.mp hxU).1
  have hyu : y ≠ u := (Finset.mem_erase.mp hyU).1
  have hxy : x ≠ y := fun h ↦ by subst h; omega
  -- Step 2: find `w ∈ H.neighborFinset x \ insert y (H.neighborFinset y)`
  have hcard_gt : (insert y (H.neighborFinset y)).card < (H.neighborFinset x).card := by
    have hc1 := Finset.card_insert_le y (H.neighborFinset y)
    rw [card_neighborFinset_eq_degree] at hc1 ⊢
    omega
  obtain ⟨w, hwx_mem, hwy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_gt
  have hwx : H.Adj x w := (H.mem_neighborFinset x w).mp hwx_mem
  have hwy_ne : w ≠ y := fun h ↦ hwy_not (by rw [h]; exact Finset.mem_insert_self y _)
  have hnwy : ¬H.Adj y w := fun h ↦ hwy_not
    (Finset.mem_insert_of_mem ((H.mem_neighborFinset y w).mpr h))
  have hwu : w ≠ u := fun h ↦ hnwy (h ▸ (hu hyu.symm).symm)
  have hwx_ne : w ≠ x := hwx.ne.symm
  -- Step 3: construct switched graph `H'` deleting `s(x, w)` and inserting `s(y, w)`
  let H' : SimpleGraph V :=
    (H.deleteEdges {s(x, w)}) ⊔ fromEdgeSet {s(y, w)}
  have hH'_adj : ∀ a b : V, H'.Adj a b ↔
      (H.Adj a b ∧ s(a, b) ≠ s(x, w)) ∨ s(a, b) = s(y, w) := by
    intro a b
    rw [sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Set.mem_singleton_iff]
    refine or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    intro hab; subst hab
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hwy_ne rfl
  have hu' : H'.IsUniversal u := fun v huv ↦ (hH'_adj u v).mpr (Or.inl ⟨hu huv, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [hxu h1.symm, hwu h1.symm]⟩)
  have hH'_edges : H'.edgeFinset = insert s(y, w) (H.edgeFinset.erase s(x, w)) := by
    ext e; induction e using Sym2.inductionOn with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, hH'_adj, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hxw_in : s(x, w) ∈ H.edgeFinset := mem_edgeFinset.mpr (H.mem_edgeSet.mpr hwx)
  have hyw_not : s(y, w) ∉ H.edgeFinset.erase s(x, w) := fun h ↦
    hnwy (H.mem_edgeSet.mp (mem_edgeFinset.mp (Finset.mem_of_mem_erase h)))
  have hcard_eq : H'.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← H'.coe_edgeFinset, Set.ncard_coe_finset, ← H.coe_edgeFinset, Set.ncard_coe_finset,
      hH'_edges, Finset.card_insert_of_notMem hyw_not, Finset.card_erase_of_mem hxw_in,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hxw_in⟩)]
  -- Step 4: degree changes and strict decrease of `mstciNumber`
  have hdeg_x : H'.degree x = H.degree x - 1 := by
    have hnb : H'.neighborFinset x = (H.neighborFinset x).erase w := by
      ext z; simp only [mem_neighborFinset, hH'_adj, ne_eq, Finset.mem_erase, Sym2.eq_iff]
      refine ⟨?_, fun ⟨hzw, hxz⟩ ↦ Or.inl ⟨hxz, ?_⟩⟩
      · rintro (⟨hxz, hne⟩ | ⟨hxy', -⟩ | ⟨hxw', -⟩)
        exacts [⟨fun hzw ↦ hne (Or.inl ⟨trivial, hzw⟩), hxz⟩, absurd hxy' hxy,
          absurd hxw'.symm hwx_ne]
      · rintro (⟨-, hzw'⟩ | ⟨hxw', -⟩)
        exacts [hzw hzw', hwx_ne hxw'.symm]
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hwx_mem,
      card_neighborFinset_eq_degree]
  have hdeg_y : H'.degree y = H.degree y + 1 := by
    have hnb : H'.neighborFinset y = insert w (H.neighborFinset y) := by
      ext z; simp only [mem_neighborFinset, hH'_adj, ne_eq, Finset.mem_insert, Sym2.eq_iff]
      refine ⟨?_, ?_⟩
      · rintro (⟨hyz, _⟩ | ⟨-, hzw⟩ | ⟨hyw, -⟩)
        exacts [Or.inr hyz, Or.inl hzw, absurd hyw.symm hwy_ne]
      · rintro (rfl | hyz)
        · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
        · refine Or.inl ⟨hyz, ?_⟩
          rintro (⟨hyx, -⟩ | ⟨hyw, -⟩)
          exacts [hxy hyx.symm, hwy_ne hyw.symm]
    rw [← card_neighborFinset_eq_degree, hnb,
      Finset.card_insert_of_notMem (fun h ↦ hnwy ((H.mem_neighborFinset y w).mp h)),
      card_neighborFinset_eq_degree]
  have hdeg_other : ∀ z, z ≠ x → z ≠ y → H'.degree z = H.degree z := by
    intro z hzx hzy
    have hnb : H'.neighborFinset z =
        if z = w then insert y ((H.neighborFinset w).erase x) else H.neighborFinset z := by
      split_ifs with hzw
      · subst hzw
        ext a; simp only [mem_neighborFinset, hH'_adj, ne_eq, Finset.mem_insert, Finset.mem_erase,
          Sym2.eq_iff]
        refine ⟨?_, ?_⟩
        · rintro (⟨hwa, hne⟩ | ⟨hzy', -⟩ | ⟨-, hay⟩)
          · exact Or.inr ⟨fun hax ↦ hne (Or.inr ⟨trivial, hax⟩), hwa⟩
          · exact absurd hzy' hzy
          · exact Or.inl hay
        · rintro (rfl | ⟨hax, hwa⟩)
          · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
          · refine Or.inl ⟨hwa, ?_⟩
            rintro (⟨hzx', -⟩ | ⟨-, hax'⟩)
            exacts [hzx hzx', hax hax']
      · ext a; simp only [mem_neighborFinset, hH'_adj, ne_eq, Sym2.eq_iff]
        refine ⟨?_, fun hza ↦ Or.inl ⟨hza, ?_⟩⟩
        · rintro (⟨hza, _⟩ | ⟨hzy', -⟩ | ⟨hzw', -⟩)
          exacts [hza, absurd hzy' hzy, absurd hzw' hzw]
        · rintro (⟨hzx', -⟩ | ⟨hzw', -⟩)
          exacts [hzx hzx', hzw hzw']
    rw [← card_neighborFinset_eq_degree, hnb]
    split_ifs with hzw
    · have hx_in : x ∈ H.neighborFinset w := (H.mem_neighborFinset w x).mpr hwx.symm
      have hy_notin : y ∉ (H.neighborFinset w).erase x := fun h ↦
        hnwy ((H.mem_neighborFinset w y).mp (Finset.mem_of_mem_erase h)).symm
      rw [Finset.card_insert_of_notMem hy_notin, Finset.card_erase_of_mem hx_in,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx_in⟩), hzw, card_neighborFinset_eq_degree]
    · rw [card_neighborFinset_eq_degree]
  have hdy_ge1 : 1 ≤ H.degree y := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset y u).mpr (hu hyu.symm).symm⟩
  set k := H.degree y - 1
  set t := H.degree x - H.degree y
  have hdy_sub : H.degree y - 1 = k := rfl
  have hdx_sub : H.degree x - 1 = k + t := by omega
  have hdx'_sub : H'.degree x - 1 = k + t - 1 := by omega
  have hdy'_sub : H'.degree y - 1 = k + 1 := by omega
  have hsplit : ∀ f : V → ℕ,
      ∑ z ∈ U, f z = f x + f y + ∑ z ∈ (U.erase x).erase y, f z := by
    intro f
    have hy_in : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
    rw [← Finset.add_sum_erase _ _ hxU, ← Finset.add_sum_erase _ _ hy_in, add_assoc]
  have hlt : mstciNumber H' < mstciNumber H := by
    rw [IsUniversal.mstciNumber_eq_sum_choose hu', IsUniversal.mstciNumber_eq_sum_choose hu]
    change ∑ z ∈ U, (H'.degree z - 1).choose 2 < ∑ z ∈ U, (H.degree z - 1).choose 2
    rw [hsplit (fun z ↦ (H'.degree z - 1).choose 2), hsplit (fun z ↦ (H.degree z - 1).choose 2),
      hdx_sub, hdx'_sub, hdy'_sub, hdy_sub]
    have hrest : ∑ z ∈ (U.erase x).erase y, (H'.degree z - 1).choose 2 =
        ∑ z ∈ (U.erase x).erase y, (H.degree z - 1).choose 2 := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hzy, hzUx⟩ := Finset.mem_erase.mp hz
      rw [hdeg_other z (Finset.mem_erase.mp hzUx).1 hzy]
    have hconv := choose_two_strict_convex (k := k) (t := t) (by omega)
    omega
  exact ⟨H', hu', hcard_eq, hlt⟩

/-- **Existence of $\mu$-Regular Graphs on Arbitrary Finite Vertex Types**: for any finite vertex
type `V` with `n = Fintype.card V ≥ 2` and any integer `m` with `n - 1 ≤ m ≤ n.choose 2`, there
exists a $\mu$-regular simple graph `G` on `V` with `G.edgeSet.ncard = m`. -/
theorem exists_isMuRegular_on [Fintype V] [Nontrivial V] {m : ℕ}
    (hlo : Fintype.card V - 1 ≤ m) (hhi : m ≤ (Fintype.card V).choose 2) :
    ∃ G : SimpleGraph V, G.edgeSet.ncard = m ∧ IsMuRegular G := by
  classical
  obtain ⟨u⟩ : Nonempty V := inferInstance
  let S := starGraph u
  have hS_card : S.edgeFinset.card = Fintype.card V - 1 := by
    have h := (isTree_starGraph u).card_edgeFinset
    change S.edgeFinset.card + 1 = Fintype.card V at h; omega
  have htop_card : (⊤ : SimpleGraph V).edgeFinset.card = (Fintype.card V).choose 2 :=
    card_edgeFinset_top_eq_card_choose_two
  have hS_le_top : S.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
    Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr le_top)
  have hdiff_card : ((⊤ : SimpleGraph V).edgeFinset \ S.edgeFinset).card =
      (Fintype.card V).choose 2 - (Fintype.card V - 1) := by
    rw [Finset.card_sdiff_of_subset (edgeFinset_subset_edgeFinset.mpr le_top), htop_card, hS_card]
  obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq
    (s := (⊤ : SimpleGraph V).edgeFinset \ S.edgeFinset) (n := m - (Fintype.card V - 1))
    (by rw [htop_card, hS_card] at hS_le_top; rw [hdiff_card]; omega)
  let G₀ : SimpleGraph V := S ⊔ fromEdgeSet (E₀ : Set (Sym2 V))
  have hu₀ : G₀.IsUniversal u := starGraph_le_iff.mp le_sup_left
  have hG₀_edges : G₀.edgeFinset = S.edgeFinset ∪ E₀ := by
    ext e; induction e using Sym2.inductionOn with | _ a b =>
    simp only [G₀, mem_edgeFinset, mem_edgeSet, sup_adj, fromEdgeSet_adj, Finset.mem_coe,
      Finset.mem_union]
    refine or_congr_right ⟨fun h ↦ h.1, fun heE ↦ ⟨heE, ?_⟩⟩
    have heTop : s(a, b) ∈ (⊤ : SimpleGraph V).edgeFinset :=
      (Finset.mem_sdiff.mp (hE₀_sub heE)).1
    exact (⊤ : SimpleGraph V).mem_edgeSet.mp (mem_edgeFinset.mp heTop)
  have hdisj_E₀ : Disjoint S.edgeFinset E₀ :=
    Disjoint.mono_right hE₀_sub Finset.disjoint_sdiff
  have hG₀_ncard : G₀.edgeSet.ncard = m := by
    rw [← G₀.coe_edgeFinset, Set.ncard_coe_finset, hG₀_edges,
      Finset.card_union_of_disjoint hdisj_E₀, hS_card, hE₀_card]
    omega
  -- Minimize `mstciNumber` over `{G | G.IsUniversal u ∧ G.edgeSet.ncard = m}`
  let P : Set ℕ :=
    {k : ℕ | ∃ G : SimpleGraph V, G.IsUniversal u ∧ G.edgeSet.ncard = m ∧ mstciNumber G = k}
  obtain ⟨G, huG, hmG, hminG⟩ := Nat.sInf_mem (s := P) ⟨mstciNumber G₀, G₀, hu₀, hG₀_ncard, rfl⟩
  refine ⟨G, hmG, by_contra fun hnot ↦ ?_⟩
  obtain ⟨G', huG', hmG', hlt⟩ := exists_switch_mstciNumber_lt huG hnot
  have hle : sInf P ≤ mstciNumber G' := Nat.sInf_le ⟨G', huG', hmG'.trans hmG, rfl⟩
  omega

/-- **Existence of $\mu$-Regular Graphs on `Fin n`**: for `2 ≤ n` and `n - 1 ≤ m ≤ n.choose 2`,
there exists a $\mu$-regular simple graph on `Fin n` with `m` edges. -/
theorem exists_isMuRegular {n m : ℕ} (hn : 2 ≤ n) (hlo : n - 1 ≤ m) (hhi : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ IsMuRegular G := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact exists_isMuRegular_on (by simpa using hlo) (by simpa using hhi)

/-- **Strict Optimality of $\mu$-Regular Graphs Among Universal-Vertex Graphs**: if `G` is
$\mu$-regular, `H` has a universal vertex and is not $\mu$-regular, `Fintype.card V =
Fintype.card W`, and `G.edgeSet.ncard = H.edgeSet.ncard`, then `mstciNumber G < mstciNumber H`. -/
theorem mstciNumber_lt_of_isMuRegular_of_not_isMuRegular [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {u : W}
    (hG : IsMuRegular G) (huH : H.IsUniversal u) (hnotH : ¬IsMuRegular H)
    (hcardV : Fintype.card V = Fintype.card W) (hcardE : G.edgeSet.ncard = H.edgeSet.ncard) :
    mstciNumber G < mstciNumber H := by
  classical
  -- Note: if `Fintype.card W ≤ 1`, then `H` with universal vertex `u` is vacuously `IsMuRegular`
  have hntW : Nontrivial W := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    by_contra hle1
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hnotH ⟨u, huH, fun v hvu ↦ absurd (Subsingleton.elim v u) hvu⟩
  have hntV : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hcardV]
    exact Fintype.one_lt_card
  -- Repeatedly apply `exists_switch_mstciNumber_lt` on `W` via well-foundedness of `<` on `ℕ`
  obtain ⟨H', huH', hmH', hlt⟩ := exists_switch_mstciNumber_lt huH hnotH
  -- Induct on `mstciNumber H'` to find a `μ`-regular `G₀` with `mstciNumber G₀ ≤ mstciNumber H'`
  have hex_le : ∀ (k : ℕ) (J : SimpleGraph W), J.IsUniversal u →
      J.edgeSet.ncard = H.edgeSet.ncard → mstciNumber J ≤ k →
      ∃ G₀ : SimpleGraph W, IsMuRegular G₀ ∧ G₀.edgeSet.ncard = H.edgeSet.ncard ∧
        mstciNumber G₀ ≤ mstciNumber J := by
    intro k
    induction k with
    | zero =>
      intro J huJ hmJ hk0
      by_cases hmuJ : IsMuRegular J
      · exact ⟨J, hmuJ, hmJ, le_rfl⟩
      · obtain ⟨J', -, -, hltJ⟩ := exists_switch_mstciNumber_lt huJ hmuJ
        omega
    | succ k ih =>
      intro J huJ hmJ hkle
      by_cases hmuJ : IsMuRegular J
      · exact ⟨J, hmuJ, hmJ, le_rfl⟩
      · obtain ⟨J', huJ', hmJ', hltJ⟩ := exists_switch_mstciNumber_lt huJ hmuJ
        obtain ⟨G₀, hmu₀, hm₀, hle₀⟩ := ih J' huJ' (hmJ'.trans hmJ) (by omega)
        exact ⟨G₀, hmu₀, hm₀, hle₀.trans (Nat.le_of_lt hltJ)⟩
  obtain ⟨G₀, hmu₀, hm₀, hle₀⟩ := hex_le (mstciNumber H') H' huH' hmH' le_rfl
  have heqG : mstciNumber G = mstciNumber G₀ := by
    rw [hG.mstciNumber_eq_of_card, hmu₀.mstciNumber_eq_of_card, hcardV, hcardE, hm₀]
  omega

end ExistenceAndOptimality

/-! ### 3. The Dubinsky–Massri–Taubin $\mu$-Regularity Conjecture and Conditional Lower Bound -/

section ConjectureAndBound

/-- **Dubinsky–Massri–Taubin $\mu$-Regularity Conjecture** (Dubinsky, Massri, and Taubin,
"Three aspects of the MSTCI problem", 2023): among all connected simple graphs of a given order
`n` and size `m`, $\mu$-regular universal-vertex graphs achieve the minimum spanning-tree
cycle-intersection number. -/
@[expose] def MSTCIMuRegularConjecture : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    IsMuRegular G → H.Connected → G.edgeSet.ncard = H.edgeSet.ncard →
      mstciNumber G ≤ mstciNumber H

/-- Definitional characterization of `PaperLib.SimpleGraph.MSTCIMuRegularConjecture`. -/
theorem mstciMuRegularConjecture_def :
    MSTCIMuRegularConjecture ↔
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
        IsMuRegular G → H.Connected → G.edgeSet.ncard = H.edgeSet.ncard →
          mstciNumber G ≤ mstciNumber H := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.MSTCIMuRegularConjecture`. -/
@[grind =]
theorem mstciMuRegularConjecture_iff :
    MSTCIMuRegularConjecture ↔
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
        IsMuRegular G → H.Connected → G.edgeSet.ncard = H.edgeSet.ncard →
          mstciNumber G ≤ mstciNumber H := Iff.rfl

private lemma ncard_edgeSet_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁
  have : Fintype V₂ := Fintype.ofFinite V₂
  rw [← G₁.coe_edgeFinset, Set.ncard_coe_finset, ← G₂.coe_edgeFinset, Set.ncard_coe_finset,
    e.card_edgeFinset_eq]

/-- Universe-polymorphic transport of `PaperLib.SimpleGraph.MSTCIMuRegularConjecture` to arbitrary
finite vertex types `V` and `W` of equal cardinality. -/
theorem MSTCIMuRegularConjecture.mstciNumber_le {V W : Type*} [Fintype V] [Fintype W]
    (hConj : MSTCIMuRegularConjecture) {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsMuRegular G) (hH : H.Connected) (hcardV : Fintype.card V = Fintype.card W)
    (hcardE : G.edgeSet.ncard = H.edgeSet.ncard) :
    mstciNumber G ≤ mstciNumber H := by
  set n := Fintype.card V
  let φV : V ≃ Fin n := Fintype.equivFin V
  let φW : W ≃ Fin n := Fintype.equivFinOfCardEq hcardV.symm
  let G' : SimpleGraph (Fin n) := G.map φV.toEmbedding
  let H' : SimpleGraph (Fin n) := H.map φW.toEmbedding
  let isoG : G ≃g G' := _root_.SimpleGraph.Iso.map φV G
  let isoH : H ≃g H' := _root_.SimpleGraph.Iso.map φW H
  rw [Iso.mstciNumber_eq isoG, Iso.mstciNumber_eq isoH]
  refine hConj n G' H' ((Iso.isMuRegular_iff isoG).mp hG) (isoH.symm.connected_iff.mpr hH) ?_
  rw [← ncard_edgeSet_iso isoG, ← ncard_edgeSet_iso isoH, hcardE]

/-- **Conditional $\bar{l}_{n,m}$ Lower Bound**: assuming
`PaperLib.SimpleGraph.MSTCIMuRegularConjecture`, every connected simple graph `H` on a nontrivial
finite vertex set `V` satisfies
`mstciBarBoundNat (Fintype.card V) H.cyclomaticNumber ≤ mstciNumber H`. -/
theorem MSTCIMuRegularConjecture.mstciBarBoundNat_le_mstciNumber {V : Type*} [Fintype V]
    [Nontrivial V] (hConj : MSTCIMuRegularConjecture) {H : SimpleGraph V} [Fintype H.edgeSet]
    (hH : H.Connected) :
    mstciBarBoundNat (Fintype.card V) H.cyclomaticNumber ≤ mstciNumber H := by
  classical
  have hlo : Fintype.card V - 1 ≤ H.edgeSet.ncard := by
    obtain ⟨T, hTH, hT⟩ := hH.exists_spanning_tree
    have hT_card : T.edgeSet.ncard = Fintype.card V - 1 := by
      rw [← T.coe_edgeFinset, Set.ncard_coe_finset]
      have h := hT.card_edgeFinset; omega
    exact hT_card ▸ Set.ncard_le_ncard (edgeSet_mono hTH) (Set.toFinite _)
  have hhi : H.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
    have htop : (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
      rw [← (⊤ : SimpleGraph V).coe_edgeFinset, Set.ncard_coe_finset]
      exact card_edgeFinset_top_eq_card_choose_two
    exact htop ▸ Set.ncard_le_ncard (edgeSet_mono (le_top : H ≤ ⊤)) (Set.toFinite _)
  obtain ⟨G, hmG, hmuG⟩ := exists_isMuRegular_on (V := V) hlo hhi
  have hcyc : H.edgeSet.ncard + 1 - Fintype.card V = H.cyclomaticNumber := by
    rw [hH.cyclomaticNumber_eq, ← Set.ncard_coe_finset H.edgeFinset, H.coe_edgeFinset]
  rw [← hcyc, ← hmG, ← hmuG.mstciNumber_eq_of_card]
  exact hConj.mstciNumber_le hmuG hH rfl hmG

end ConjectureAndBound

/-! ### 4. Concrete `Fin 5` Benchmark Witnesses ($m = 6$, $\mu = 2$) -/

section Witnesses

/-- Concrete $\mu$-regular graph on `Fin 5` with `6` edges (`μ = 2`, bowtie/windmill graph):
universal vertex `0` plus disjoint chords `s(1, 2)` and `s(3, 4)`, giving non-root degrees
`(2, 2, 2, 2)` and `mstciNumber = 0`. -/
@[expose] def muRegularFin5Graph : SimpleGraph (Fin 5) :=
  starGraph 0 ⊔ fromEdgeSet ({s(1, 2), s(3, 4)} : Set (Sym2 (Fin 5)))

/-- Decidability of adjacency for `PaperLib.SimpleGraph.muRegularFin5Graph`. -/
instance instDecidableRelMuRegularFin5Graph : DecidableRel muRegularFin5Graph.Adj := fun a b ↦
  decidable_of_iff ((starGraph (0 : Fin 5)).Adj a b ∨
      s(a, b) ∈ ({s(1, 2), s(3, 4)} : Set (Sym2 (Fin 5))) ∧ a ≠ b)
    (by rw [muRegularFin5Graph, sup_adj, fromEdgeSet_adj])

/-- `muRegularFin5Graph` is $\mu$-regular on `Fin 5` with `6` edges. -/
theorem isMuRegular_muRegularFin5Graph :
    muRegularFin5Graph.edgeSet.ncard = 6 ∧ IsMuRegular muRegularFin5Graph := by
  have hcard : muRegularFin5Graph.edgeFinset.card = 6 := by decide
  have hncard : muRegularFin5Graph.edgeSet.ncard = 6 := by
    rw [← muRegularFin5Graph.coe_edgeFinset, Set.ncard_coe_finset, hcard]
  refine ⟨hncard, isMuRegular_iff_degree.mpr ⟨0, ?_, ?_⟩⟩
  · intro v hv; fin_cases v <;> simp_all [muRegularFin5Graph]
  · have hcyc : muRegularFin5Graph.cyclomaticNumber = 2 := by
      have hu0 : muRegularFin5Graph.IsUniversal 0 := by
        intro v hv; fin_cases v <;> simp_all [muRegularFin5Graph]
      rw [(_root_.SimpleGraph.Connected.of_isUniversal hu0).cyclomaticNumber_eq, hcard,
        Fintype.card_fin]
    rw [hcyc, Fintype.card_fin]
    intro v hv
    fin_cases v
    · exact absurd rfl hv
    · left; decide
    · left; decide
    · left; decide
    · left; decide

/-- `muRegularFin5Graph` achieves `mstciNumber = 0`. -/
theorem mstciNumber_muRegularFin5Graph : mstciNumber muRegularFin5Graph = 0 := by
  have hu0 : muRegularFin5Graph.IsUniversal 0 := by
    intro v hv; fin_cases v <;> simp_all [muRegularFin5Graph]
  rw [IsUniversal.mstciNumber_eq_sum_choose hu0]
  decide

/-- Concrete non-$\mu$-regular universal-vertex graph on `Fin 5` with `6` edges (`μ = 2`):
universal vertex `0` plus chords `s(1, 2)` and `s(1, 3)`, giving non-root degrees `(3, 2, 2, 1)`
and `mstciNumber = 1`. -/
@[expose] def nonMuRegularFin5Graph : SimpleGraph (Fin 5) :=
  starGraph 0 ⊔ fromEdgeSet ({s(1, 2), s(1, 3)} : Set (Sym2 (Fin 5)))

/-- Decidability of adjacency for `PaperLib.SimpleGraph.nonMuRegularFin5Graph`. -/
instance instDecidableRelNonMuRegularFin5Graph :
    DecidableRel nonMuRegularFin5Graph.Adj := fun a b ↦
  decidable_of_iff ((starGraph (0 : Fin 5)).Adj a b ∨
      s(a, b) ∈ ({s(1, 2), s(1, 3)} : Set (Sym2 (Fin 5))) ∧ a ≠ b)
    (by rw [nonMuRegularFin5Graph, sup_adj, fromEdgeSet_adj])

/-- `nonMuRegularFin5Graph` has `6` edges and universal vertex `0`, but is not $\mu$-regular. -/
theorem not_isMuRegular_nonMuRegularFin5Graph :
    nonMuRegularFin5Graph.edgeSet.ncard = 6 ∧ nonMuRegularFin5Graph.IsUniversal 0 ∧
      ¬IsMuRegular nonMuRegularFin5Graph := by
  have hcard : nonMuRegularFin5Graph.edgeFinset.card = 6 := by decide
  have hncard : nonMuRegularFin5Graph.edgeSet.ncard = 6 := by
    rw [← nonMuRegularFin5Graph.coe_edgeFinset, Set.ncard_coe_finset, hcard]
  have hu0 : nonMuRegularFin5Graph.IsUniversal 0 := by
    intro v hv; fin_cases v <;> simp_all [nonMuRegularFin5Graph]
  refine ⟨hncard, hu0, fun hmu ↦ ?_⟩
  have h4 := hmu.forall_of_isUniversal hu0 4 (by decide)
  rw [ncard_neighborSet_eq_degree, hncard, Fintype.card_fin] at h4
  have hd4 : nonMuRegularFin5Graph.degree 4 = 1 := by decide
  rw [hd4] at h4
  change 1 = muQuotient 5 2 + 1 ∨ 1 = muQuotient 5 2 + 2 at h4
  have hq : muQuotient 5 2 = 1 := by decide
  omega

/-- `nonMuRegularFin5Graph` has `mstciNumber = 1` (strictly greater than
`mstciNumber muRegularFin5Graph = 0`). -/
theorem mstciNumber_nonMuRegularFin5Graph : mstciNumber nonMuRegularFin5Graph = 1 := by
  have hu0 : nonMuRegularFin5Graph.IsUniversal 0 :=
    not_isMuRegular_nonMuRegularFin5Graph.2.1
  rw [IsUniversal.mstciNumber_eq_sum_choose hu0]
  decide

end Witnesses

end PaperLib.SimpleGraph

end
