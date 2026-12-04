module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import PaperLib.Computability.ParameterizedComplexity.EncodedTwoCSP
public import PaperLib.Computability.ParameterizedComplexity.PromiseFPT
public import PaperLib.Computability.ParameterizedComplexity.TwoCSP

import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multicolored Clique, Exact Set Cover, Hypercube Partitions, and Universal Splitters

Combinatorial carriers, gap promise problems, and explicit derandomization gadgets for
parameterized complexity and hardness of approximation:

1. **Multicolored $k$-clique** (`MulticoloredCliqueInstance`): `k`-partite simple graphs with
   polynomial-time fpt-reductions to and from `FinTwoCSP` (`W[1]`-completeness).
2. **Exact set cover and gap problems** (`SetSystem.IsExactCover`, `GapExactCover`,
   `GapSetCoverParam`): exact partition covering predicates and `r`-gap promise problems built
   directly on `Cslib.Complexity.SetSystem`.
3. **$(\kappa, \rho)$-hypercube partition family** (`HypercubeUniverse`, `hypercubeSlice`): exact
   covering characterization showing that a collection of slices covers `Fin ρ → Fin κ` iff it
   contains a complete coordinate row.
4. **FKS and Bertrand–FKS universal binary splitters** (`IsUniversalBinarySplitter`,
   `fksPrimeFamily`, `nextPrimeGt`, `primeLinearHash`): explicit polynomial-time prime-finding and
   prime-linear disjoint-subset separation (`exists_primeLinear_disjoint_separator`).

## Main definitions

* `PaperLib.Computability.MulticoloredCliqueInstance`,
  `PaperLib.Computability.encMulticoloredClique`,
  `PaperLib.Computability.MulticoloredCliqueInstance.toSimpleGraph`,
  `PaperLib.Computability.MulticoloredCliqueInstance.HasMulticoloredClique`,
  `PaperLib.Computability.MulticoloredCliqueInstance.HasCliqueOfCard`.
* `PaperLib.Computability.SetSystem.IsExactCover`,
  `PaperLib.Computability.SetSystem.HasExactCover`,
  `PaperLib.Computability.GapExactCover`,
  `PaperLib.Computability.GapSetCoverParam`.
* `PaperLib.Computability.HypercubeUniverse`, `PaperLib.Computability.hypercubeSlice`.
* `PaperLib.Computability.IsUniversalBinarySplitter`, `PaperLib.Computability.modIndicator`,
  `PaperLib.Computability.fksPrimeFamily`, `PaperLib.Computability.nextPrimeGt`,
  `PaperLib.Computability.primeLinearHash`.

## Main results

* `PaperLib.Computability.MulticoloredCliqueInstance.hasMulticoloredClique_iff_hasCliqueOfCard`,
  `PaperLib.Computability.MulticoloredCliqueInstance.not_hasCliqueOfCard_iff_cliqueNum_lt`,
  `PaperLib.Computability.fptReducible_multicoloredClique_finTwoCSP`,
  `PaperLib.Computability.fptReducible_finTwoCSP_multicoloredClique`,
  `PaperLib.Computability.multicoloredClique_wHard`: multicolored $k$-clique characterization and
  `W[1]`-completeness.
* `PaperLib.Computability.biUnion_hypercubeSlice_eq_univ_iff`,
  `PaperLib.Computability.biUnion_hypercubeSlice_ne_univ_of_card_lt`: exact covering
  characterization of $(\kappa, \rho)$-hypercube partition slices.
* `PaperLib.Computability.exists_prime_mod_injOn_of_prod_gt`,
  `PaperLib.Computability.isUniversalBinarySplitter_fksPrimeFamily`: FKS prime-modulus splitter
  soundness.
* `PaperLib.Computability.prime_nextPrimeGt`, `PaperLib.Computability.lt_nextPrimeGt`,
  `PaperLib.Computability.nextPrimeGt_le`,
  `PaperLib.Computability.computableInPolyTime_nextPrimeGt`,
  `PaperLib.Computability.exists_primeLinearHash_injOn`,
  `PaperLib.Computability.exists_primeLinear_disjoint_separator`: constructive Bertrand prime
  finder and prime-linear disjoint-subset separator.

## References

* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015, Chapter 13.
* M. L. Fredman, J. Komlós, E. Szemerédi, *Storing a sparse table with $O(1)$ worst case access
  time*, Journal of the ACM 31(3) (1984), 538–544.
* M. Naor, L. J. Schulman, A. Srinivasan, *Splitters and near-optimal derandomization*,
  FOCS 1995, 182–191.
-/

public section

namespace PaperLib.Computability

open Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Section 1: Multicolored $k$-Clique -/

/-- Canonical encoded carrier for multicolored `k`-clique instances: a `k`-partite graph with color
classes of cardinalities `partSizes`, and inter-color edge list `edges` where each entry
`((i, u), (j, v))` connects vertex `u` in color `i` to vertex `v` in color `j`. -/
@[ext]
structure MulticoloredCliqueInstance where
  /-- Cardinalities of the color classes `0, …, partSizes.length - 1`. -/
  partSizes : List ℕ
  /-- Inter-color edges `((i, u), (j, v))`. -/
  edges : List ((ℕ × ℕ) × (ℕ × ℕ))
deriving DecidableEq, Repr

/-- Framed unary encoding of `MulticoloredCliqueInstance`. -/
enc_structure encMulticoloredClique : MulticoloredCliqueInstance where
  partSizes : (encList encUnary),
  edges : (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))

attribute [fun_prop] encMulticoloredClique_partSizes_polyTime
  encMulticoloredClique_edges_polyTime encMulticoloredClique_mk_polyTime

namespace MulticoloredCliqueInstance

/-- Number of color classes `k = G.partSizes.length`. -/
@[expose]
def numColors (G : MulticoloredCliqueInstance) : ℕ := G.partSizes.length

/-- Disjoint-union vertex type `Σ i : Fin G.numColors, Fin G.partSizes[i]` of `G`. -/
abbrev Vertex (G : MulticoloredCliqueInstance) : Type :=
  Σ i : Fin G.numColors, Fin G.partSizes[i.1]

/-- Total number of vertices `G.partSizes.sum`. -/
@[expose]
def totalVertices (G : MulticoloredCliqueInstance) : ℕ := G.partSizes.sum

/-- Underlying `k`-partite `SimpleGraph G.Vertex`: two vertices from distinct color classes are
adjacent iff an edge between them appears in `G.edges` in either orientation. -/
@[expose]
def toSimpleGraph (G : MulticoloredCliqueInstance) : SimpleGraph G.Vertex where
  Adj x y := x.1 ≠ y.1 ∧
    ((((x.1 : ℕ), (x.2 : ℕ)), ((y.1 : ℕ), (y.2 : ℕ))) ∈ G.edges ∨
      (((y.1 : ℕ), (y.2 : ℕ)), ((x.1 : ℕ), (x.2 : ℕ))) ∈ G.edges)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Decidable adjacency on `G.toSimpleGraph`. -/
instance instDecidableRelToSimpleGraphAdj (G : MulticoloredCliqueInstance) :
    DecidableRel G.toSimpleGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 ≠ y.1 ∧
    ((((x.1 : ℕ), (x.2 : ℕ)), ((y.1 : ℕ), (y.2 : ℕ))) ∈ G.edges ∨
      (((y.1 : ℕ), (y.2 : ℕ)), ((x.1 : ℕ), (x.2 : ℕ))) ∈ G.edges)))

/-- Every color class `{v : G.Vertex | v.1 = i}` is an independent set in `G.toSimpleGraph`. -/
theorem isIndepSet_colorClass (G : MulticoloredCliqueInstance) (i : Fin G.numColors) :
    G.toSimpleGraph.IsIndepSet {v : G.Vertex | v.1 = i} := by
  intro x hx y hy _ hadj
  rw [Set.mem_ofPred_eq] at hx hy
  exact hadj.1 (hx.trans hy.symm)

/-- A choice tuple `c : ∀ i, Fin G.partSizes[i]` is a multicolored `k`-clique if every pair of
strictly ordered color classes `i < j` is adjacent in `G.toSimpleGraph`. -/
@[expose]
def IsMulticoloredClique (G : MulticoloredCliqueInstance)
    (c : ∀ i : Fin G.numColors, Fin G.partSizes[i.1]) : Prop :=
  ∀ (i j : Fin G.numColors), i < j → G.toSimpleGraph.Adj ⟨i, c i⟩ ⟨j, c j⟩

/-- Existence of a multicolored `k`-clique in `G`. -/
@[expose]
def HasMulticoloredClique (G : MulticoloredCliqueInstance) : Prop :=
  ∃ c : ∀ i : Fin G.numColors, Fin G.partSizes[i.1], G.IsMulticoloredClique c

/-- Decision problem of multicolored `k`-clique instances admitting a multicolored `k`-clique. -/
@[expose]
def Language : Set MulticoloredCliqueInstance := {G | G.HasMulticoloredClique}

/-- Existence of a clique of exact cardinality `s` in `G.toSimpleGraph`. -/
@[expose]
def HasCliqueOfCard (G : MulticoloredCliqueInstance) (s : ℕ) : Prop :=
  ∃ S : Finset G.Vertex, G.toSimpleGraph.IsNClique s S

private lemma injOn_fst_of_isClique {G : MulticoloredCliqueInstance} {S : Finset G.Vertex}
    (hS : G.toSimpleGraph.IsClique (S : Set G.Vertex)) :
    Set.InjOn Sigma.fst (S : Set G.Vertex) :=
  fun x hx y hy hcol => by
    by_contra hne
    exact G.isIndepSet_colorClass x.1 rfl hcol.symm hne (hS hx hy hne)

/-- Every clique `S` in `G.toSimpleGraph` contains at most one vertex per color class, so
`S.card ≤ G.numColors`. -/
theorem card_le_numColors_of_isClique (G : MulticoloredCliqueInstance) {S : Finset G.Vertex}
    (hS : G.toSimpleGraph.IsClique (S : Set G.Vertex)) : S.card ≤ G.numColors :=
  (Finset.card_image_of_injOn (injOn_fst_of_isClique hS)).symm.le.trans
    ((Finset.card_le_univ _).trans (Fintype.card_fin G.numColors).le)

/-- The clique number of `G.toSimpleGraph` is at most `G.numColors`. -/
theorem cliqueNum_le_numColors (G : MulticoloredCliqueInstance) :
    G.toSimpleGraph.cliqueNum ≤ G.numColors := by
  rcases G.toSimpleGraph.exists_isNClique_cliqueNum with ⟨S, hS⟩
  exact hS.card_eq ▸ G.card_le_numColors_of_isClique hS.isClique

/-- Downward monotonicity of `HasCliqueOfCard`. -/
theorem hasCliqueOfCard_mono (G : MulticoloredCliqueInstance) {s₁ s₂ : ℕ}
    (h : G.HasCliqueOfCard s₂) (hs : s₁ ≤ s₂) : G.HasCliqueOfCard s₁ := by
  rcases h with ⟨S, hS⟩
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq (hS.card_eq ▸ hs)
  exact ⟨T, hS.isClique.subset (Finset.coe_subset.mpr hTS), hcard⟩

/-- A `k`-partite graph `G` has a multicolored `k`-clique iff `G.toSimpleGraph` has a clique of
cardinality `G.numColors`. -/
theorem hasMulticoloredClique_iff_hasCliqueOfCard (G : MulticoloredCliqueInstance) :
    G.HasMulticoloredClique ↔ G.HasCliqueOfCard G.numColors := by
  constructor
  · rintro ⟨c, hc⟩
    let emb : Fin G.numColors ↪ G.Vertex := ⟨fun i => ⟨i, c i⟩, fun _ _ h => (Sigma.mk.inj h).1⟩
    refine ⟨Finset.univ.map emb, fun x hx y hy hne => ?_, by simp⟩
    rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, -, rfl⟩
    rcases lt_or_gt_of_ne (fun h : i = j => hne (congrArg emb h)) with hij | hji
    · exact hc i j hij
    · exact (hc j i hji).symm
  · rintro ⟨S, hS⟩
    have himg : S.image Sigma.fst = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_image_of_injOn (injOn_fst_of_isClique hS.isClique),
              hS.card_eq, Fintype.card_fin])
    have hex : ∀ i : Fin G.numColors, ∃ u, (⟨i, u⟩ : G.Vertex) ∈ S := fun i => by
      rcases Finset.mem_image.mp (himg ▸ Finset.mem_univ i) with ⟨⟨j, u⟩, hmem, hjeq⟩
      dsimp only at hjeq; subst hjeq; exact ⟨u, hmem⟩
    exact ⟨fun i => (hex i).choose, fun i j hij =>
      hS.isClique (hex i).choose_spec (hex j).choose_spec fun h => hij.ne (Sigma.mk.inj h).1⟩

/-- For `1 ≤ s`, `G` has no clique of size `s` iff `G.toSimpleGraph.cliqueNum < s`. -/
theorem not_hasCliqueOfCard_iff_cliqueNum_lt (G : MulticoloredCliqueInstance) {s : ℕ}
    (hs : 1 ≤ s) : ¬ G.HasCliqueOfCard s ↔ G.toSimpleGraph.cliqueNum < s := by
  rw [Nat.lt_iff_le_pred hs]
  refine ⟨fun hno => ?_, fun hle ⟨T, hT⟩ => ?_⟩
  · rcases G.toSimpleGraph.exists_isNClique_cliqueNum with ⟨T, hT⟩
    by_contra! hgt
    exact hno (G.hasCliqueOfCard_mono ⟨T, hT⟩ (by omega))
  · have := hT.isClique.card_le_cliqueNum
    have := hT.card_eq
    omega

/-- Polynomial-time conversion from `MulticoloredCliqueInstance` to `FinTwoCSP` preserving
`numColors` identically. -/
@[expose]
def toFinTwoCSP (G : MulticoloredCliqueInstance) : FinTwoCSP :=
  let k := G.numColors
  let edgeRel (i j : ℕ) : List (ℕ × ℕ) :=
    (List.range (G.partSizes.getD i 0)).flatMap fun u =>
      ((List.range (G.partSizes.getD j 0)).filter fun v =>
        G.edges.any fun e =>
          (e.1.1 == i && e.1.2 == u && e.2.1 == j && e.2.2 == v) ||
            (e.1.1 == j && e.1.2 == v && e.2.1 == i && e.2.2 == u)).map fun v => (u, v)
  let constraints : List FinTwoCSPConstraint :=
    (List.range k).flatMap fun i =>
      ((List.range k).filter fun j => decide (i < j)).map fun j => ⟨i, j, edgeRel i j⟩
  ⟨G.partSizes, constraints⟩

theorem toFinTwoCSP_numVars (G : MulticoloredCliqueInstance) :
    G.toFinTwoCSP.numVars = G.numColors := rfl

theorem toFinTwoCSP_isSatisfiable_iff (G : MulticoloredCliqueInstance) :
    G.toFinTwoCSP.IsSatisfiable ↔ G.HasMulticoloredClique := by
  have hmem : ∀ (i j : Fin G.numColors) (u : Fin G.partSizes[i.1]) (v : Fin G.partSizes[j.1]),
      i < j →
      (((u.1, v.1) ∈ (List.range (G.partSizes.getD i.1 0)).flatMap fun u' =>
        ((List.range (G.partSizes.getD j.1 0)).filter fun v' =>
          G.edges.any fun e =>
            (e.1.1 == i.1 && e.1.2 == u' && e.2.1 == j.1 && e.2.2 == v') ||
              (e.1.1 == j.1 && e.1.2 == v' && e.2.1 == i.1 && e.2.2 == u')).map
          fun v' => (u', v'))
        ↔ G.toSimpleGraph.Adj ⟨i, u⟩ ⟨j, v⟩) := by
    intro i j u v hij
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, List.any_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, toSimpleGraph]
    constructor
    · rintro ⟨u', -, v', ⟨-, ⟨e, he, h⟩⟩, rfl, rfl⟩
      refine ⟨hij.ne, ?_⟩
      rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · left; exact (show e = ((i.1, u.1), (j.1, v.1)) from by
          rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp_all) ▸ he
      · right; exact (show e = ((j.1, v.1), (i.1, u.1)) from by
          rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp_all) ▸ he
    · rintro ⟨-, h⟩
      refine ⟨u.1, by rw [List.getD_eq_getElem _ _ i.2]; exact u.2,
        v.1, ⟨by rw [List.getD_eq_getElem _ _ j.2]; exact v.2, ?_⟩, rfl, rfl⟩
      rcases h with h | h
      · exact ⟨_, h, Or.inl ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
      · exact ⟨_, h, Or.inr ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
  constructor
  · rintro ⟨σ, hσ⟩
    have hsat := FinTwoCSP.satisfies_toTwoCSP_iff.mp hσ
    refine ⟨σ, fun i j hij => ?_⟩
    have hc : ⟨i.1, j.1,
        (List.range (G.partSizes.getD i.1 0)).flatMap fun u' =>
          ((List.range (G.partSizes.getD j.1 0)).filter fun v' =>
            G.edges.any fun e =>
              (e.1.1 == i.1 && e.1.2 == u' && e.2.1 == j.1 && e.2.2 == v') ||
                (e.1.1 == j.1 && e.1.2 == v' && e.2.1 == i.1 && e.2.2 == u')).map
            fun v' => (u', v')⟩ ∈ G.toFinTwoCSP.constraints := by
      simp only [toFinTwoCSP, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      exact ⟨i.1, i.2, j.1, ⟨j.2, hij⟩, rfl⟩
    exact (hmem i j (σ i) (σ j) hij).mp (hsat _ hc i.2 j.2)
  · rintro ⟨c, hc⟩
    refine ⟨c, FinTwoCSP.satisfies_toTwoCSP_iff.mpr fun con hcon h1 h2 => ?_⟩
    simp only [toFinTwoCSP, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hcon
    rcases hcon with ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
    exact (hmem ⟨i, hi⟩ ⟨j, hj⟩ (c ⟨i, hi⟩) (c ⟨j, hj⟩) hij).mpr (hc ⟨i, hi⟩ ⟨j, hj⟩ hij)

/-- `MulticoloredCliqueInstance.toFinTwoCSP` is computable in polynomial time. -/
theorem computableInPolyTime_toFinTwoCSP :
    ComputableInPolyTime toFinTwoCSP encMulticoloredClique encFinTwoCSP := by
  unfold toFinTwoCSP numColors
  dsimp only
  fun_prop

/-- Polynomial-time conversion from `FinTwoCSP` to `MulticoloredCliqueInstance`, preserving
`numVars` identically. -/
@[expose]
def ofFinTwoCSP (I : FinTwoCSP) : MulticoloredCliqueInstance :=
  let k := I.numVars
  let selfOk (x a : ℕ) : Bool :=
    I.constraints.all fun c =>
      !(c.fst == x && c.snd == x) || c.rel.any fun p => p.1 == a && p.2 == a
  let pairOk (x a y b : ℕ) : Bool :=
    I.constraints.all fun c =>
      (!(c.fst == x && c.snd == y) || c.rel.any fun p => p.1 == a && p.2 == b) &&
        (!(c.fst == y && c.snd == x) || c.rel.any fun p => p.1 == b && p.2 == a)
  if k == 1 then
    if (List.range (I.domSizes.getD 0 0)).any (selfOk 0) then ⟨[1], []⟩ else ⟨[0], []⟩
  else
    let partSizes := (List.range k).map fun x => I.domSizes.getD x 0
    let edges := (List.range k).flatMap fun x =>
      ((List.range k).filter fun y => decide (x < y)).flatMap fun y =>
        ((List.range (I.domSizes.getD x 0)).filter fun a => selfOk x a).flatMap fun a =>
          ((List.range (I.domSizes.getD y 0)).filter fun b => selfOk y b && pairOk x a y b).map
            fun b => ((x, a), (y, b))
    ⟨partSizes, edges⟩

theorem ofFinTwoCSP_numColors (I : FinTwoCSP) : (ofFinTwoCSP I).numColors = I.numVars := by
  unfold ofFinTwoCSP numColors
  dsimp only
  split_ifs with h1 h2
  · simp [beq_iff_eq.mp h1]
  · simp [beq_iff_eq.mp h1]
  · simp

theorem ofFinTwoCSP_hasMulticoloredClique_iff (I : FinTwoCSP) :
    (ofFinTwoCSP I).HasMulticoloredClique ↔ I.IsSatisfiable := by
  by_cases hk1 : I.numVars = 1
  · unfold ofFinTwoCSP
    have hk1' : I.domSizes.length = 1 := hk1
    simp only [hk1, beq_self_eq_true, ↓reduceIte]
    have hdom0 : I.domSizes.getD 0 0 = I.domSizes[0]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    have hself : ((List.range (I.domSizes.getD 0 0)).any fun a =>
        I.constraints.all fun c => !(c.fst == 0 && c.snd == 0) ||
          c.rel.any fun p => p.1 == a && p.2 == a) = true ↔ I.IsSatisfiable := by
      simp only [List.any_eq_true, List.mem_range, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true, beq_eq_false_iff_ne,
        beq_iff_eq, hdom0]
      constructor
      · rintro ⟨a, ha, hall⟩
        refine ⟨fun x => ⟨a, by
            have hx : x = ⟨0, by omega⟩ := Fin.ext (by have := x.2; omega)
            rw [hx]; exact ha⟩,
          FinTwoCSP.satisfies_toTwoCSP_iff.mpr fun c hc h1 h2 => ?_⟩
        have h10 : c.fst = 0 := by omega
        have h20 : c.snd = 0 := by omega
        rcases hall c hc with hne | ⟨⟨p1, p2⟩, hmem, hp1, hp2⟩
        · rcases hne with hne | hne <;> [exact absurd h10 hne; exact absurd h20 hne]
        · dsimp only at hp1 hp2; subst hp1; subst hp2; exact hmem
      · rintro ⟨σ, hσ⟩
        have hsat := FinTwoCSP.satisfies_toTwoCSP_iff.mp hσ
        refine ⟨(σ ⟨0, by omega⟩).1, (σ ⟨0, by omega⟩).2, fun c hc => ?_⟩
        by_cases h1 : c.fst = 0
        · by_cases h2 : c.snd = 0
          · right
            refine ⟨((σ ⟨0, by omega⟩).1, (σ ⟨0, by omega⟩).1), ?_, rfl, rfl⟩
            have h := hsat c hc (by omega) (by omega)
            rwa [show (⟨c.fst, _⟩ : Fin I.numVars) = ⟨0, by omega⟩ from Fin.ext h1,
              show (⟨c.snd, _⟩ : Fin I.numVars) = ⟨0, by omega⟩ from Fin.ext h2] at h
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
    split_ifs with h
    · refine iff_of_true ?_ (hself.mp h)
      exact ⟨fun _ => ⟨0, by simp⟩, fun i j hij => by
        exfalso; have hi := i.2; have hj := j.2; simp [numColors] at hi hj; omega⟩
    · refine iff_of_false ?_ (mt hself.mpr h)
      rintro ⟨c, -⟩
      exact Fin.elim0 (c ⟨0, by decide⟩)
  · have hbeq : (I.numVars == 1) = false := beq_false_of_ne hk1
    have hnum : (ofFinTwoCSP I).numColors = I.numVars := ofFinTwoCSP_numColors I
    have hpart_eq : (ofFinTwoCSP I).partSizes =
        (List.range I.numVars).map fun x => I.domSizes.getD x 0 := by
      unfold ofFinTwoCSP; dsimp only; rw [hbeq]; rfl
    have hpart : ∀ x : Fin (ofFinTwoCSP I).numColors,
        (ofFinTwoCSP I).partSizes[x.1] =
          I.domSizes[x.1]'(by simpa [hnum] using x.2) := by
      intro x
      have hx : x.1 < I.numVars := by simpa [hnum] using x.2
      simp only [hpart_eq, List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem _ _ hx
    have hedge : ∀ (x y : Fin I.numVars) (a : Fin I.domSizes[x.1]) (b : Fin I.domSizes[y.1]),
        x < y →
        ((((x.1, a.1), (y.1, b.1)) ∈ (ofFinTwoCSP I).edges ∨
          ((y.1, b.1), (x.1, a.1)) ∈ (ofFinTwoCSP I).edges) ↔
        (∀ c ∈ I.constraints, c.fst = x.1 → c.snd = x.1 → (a.1, a.1) ∈ c.rel) ∧
        (∀ c ∈ I.constraints, c.fst = y.1 → c.snd = y.1 → (b.1, b.1) ∈ c.rel) ∧
        (∀ c ∈ I.constraints, c.fst = x.1 → c.snd = y.1 → (a.1, b.1) ∈ c.rel) ∧
        (∀ c ∈ I.constraints, c.fst = y.1 → c.snd = x.1 → (b.1, a.1) ∈ c.rel)) := by
      intro x y a b hxy
      have hmem_one : ∀ (u v : Fin I.numVars) (p : Fin I.domSizes[u.1]) (q : Fin I.domSizes[v.1]),
          (((u.1, p.1), (v.1, q.1)) ∈ (ofFinTwoCSP I).edges ↔
            u < v ∧
            (∀ c ∈ I.constraints, c.fst = u.1 → c.snd = u.1 → (p.1, p.1) ∈ c.rel) ∧
            (∀ c ∈ I.constraints, c.fst = v.1 → c.snd = v.1 → (q.1, q.1) ∈ c.rel) ∧
            (∀ c ∈ I.constraints, c.fst = u.1 → c.snd = v.1 → (p.1, q.1) ∈ c.rel) ∧
            (∀ c ∈ I.constraints, c.fst = v.1 → c.snd = u.1 → (q.1, p.1) ∈ c.rel)) := by
        intro u v p q
        simp only [ofFinTwoCSP, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_map, List.mem_filter, List.mem_range, List.all_eq_true, List.any_eq_true,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨x', hx', y', ⟨hy', hlt⟩, a', ⟨ha', hself1⟩, b', ⟨hb', hself2, hpair⟩,
            ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          refine ⟨hlt, fun c hc h1 h2 => ?_, fun c hc h1 h2 => ?_, fun c hc h1 h2 => ?_,
            fun c hc h1 h2 => ?_⟩
          · rcases hself1 c hc with hne | ⟨⟨p1, p2⟩, hm, hp1, hp2⟩
            · rcases hne with h | h <;> [exact absurd h1 h; exact absurd h2 h]
            · dsimp only at hp1 hp2; subst hp1; subst hp2; exact hm
          · rcases hself2 c hc with hne | ⟨⟨p1, p2⟩, hm, hp1, hp2⟩
            · rcases hne with h | h <;> [exact absurd h1 h; exact absurd h2 h]
            · dsimp only at hp1 hp2; subst hp1; subst hp2; exact hm
          · rcases (hpair c hc).1 with hne | ⟨⟨p1, p2⟩, hm, hp1, hp2⟩
            · rcases hne with h | h <;> [exact absurd h1 h; exact absurd h2 h]
            · dsimp only at hp1 hp2; subst hp1; subst hp2; exact hm
          · rcases (hpair c hc).2 with hne | ⟨⟨p1, p2⟩, hm, hp1, hp2⟩
            · rcases hne with h | h <;> [exact absurd h1 h; exact absurd h2 h]
            · dsimp only at hp1 hp2; subst hp1; subst hp2; exact hm
        · rintro ⟨hlt, hs1, hs2, hp1, hp2⟩
          refine ⟨u.1, u.2, v.1, ⟨v.2, hlt⟩,
            p.1, ⟨by rw [List.getD_eq_getElem _ _ u.2]; exact p.2, fun c hc => ?_⟩,
            q.1, ⟨by rw [List.getD_eq_getElem _ _ v.2]; exact q.2, fun c hc => ?_, fun c hc => ?_⟩,
            ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          · by_cases h1 : c.fst = u.1
            · by_cases h2 : c.snd = u.1
              · exact Or.inr ⟨(p.1, p.1), hs1 c hc h1 h2, rfl, rfl⟩
              · exact Or.inl (Or.inr h2)
            · exact Or.inl (Or.inl h1)
          · by_cases h1 : c.fst = v.1
            · by_cases h2 : c.snd = v.1
              · exact Or.inr ⟨(q.1, q.1), hs2 c hc h1 h2, rfl, rfl⟩
              · exact Or.inl (Or.inr h2)
            · exact Or.inl (Or.inl h1)
          · refine ⟨?_, ?_⟩
            · by_cases h1 : c.fst = u.1
              · by_cases h2 : c.snd = v.1
                · exact Or.inr ⟨(p.1, q.1), hp1 c hc h1 h2, rfl, rfl⟩
                · exact Or.inl (Or.inr h2)
              · exact Or.inl (Or.inl h1)
            · by_cases h1 : c.fst = v.1
              · by_cases h2 : c.snd = u.1
                · exact Or.inr ⟨(q.1, p.1), hp2 c hc h1 h2, rfl, rfl⟩
                · exact Or.inl (Or.inr h2)
              · exact Or.inl (Or.inl h1)
      rw [hmem_one x y a b, hmem_one y x b a]
      exact ⟨fun h => h.elim (fun h => h.2) (fun h => absurd h.1 hxy.asymm),
        fun h => Or.inl ⟨hxy, h⟩⟩
    constructor
    · rintro ⟨c, hc⟩
      let σ : ∀ x : Fin I.numVars, Fin I.domSizes[x.1] := fun x =>
        let i : Fin (ofFinTwoCSP I).numColors := ⟨x.1, hnum.symm ▸ x.2⟩
        ⟨(c i).1, by rw [← hpart i]; exact (c i).2⟩
      refine ⟨σ, FinTwoCSP.satisfies_toTwoCSP_iff.mpr fun con hcon h1 h2 => ?_⟩
      by_cases h12 : con.fst = con.snd
      · have hk2 : 2 ≤ I.numVars := by omega
        have ⟨y, hy⟩ : ∃ y : Fin I.numVars, y ≠ ⟨con.fst, h1⟩ := by
          by_cases h0 : (⟨con.fst, h1⟩ : Fin I.numVars) = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0); simp at this⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
        have hfst_eq : (⟨con.fst, h1⟩ : Fin I.numVars) = ⟨con.snd, h2⟩ := Fin.ext h12
        rcases lt_or_gt_of_ne hy with hlt | hgt
        · have hadj := hc ⟨y.1, hnum.symm ▸ y.2⟩ ⟨con.fst, hnum.symm ▸ h1⟩ hlt
          have h := (hedge y ⟨con.fst, h1⟩ (σ y) (σ ⟨con.fst, h1⟩) hlt).mp hadj.2
          rw [← hfst_eq]
          exact h.2.1 con hcon rfl h12.symm
        · have hadj := hc ⟨con.fst, hnum.symm ▸ h1⟩ ⟨y.1, hnum.symm ▸ y.2⟩ hgt
          have h := (hedge ⟨con.fst, h1⟩ y (σ ⟨con.fst, h1⟩) (σ y) hgt).mp hadj.2
          rw [← hfst_eq]
          exact h.1 con hcon rfl h12.symm
      · rcases lt_or_gt_of_ne h12 with hlt | hgt
        · have hlt' : (⟨con.fst, h1⟩ : Fin I.numVars) < ⟨con.snd, h2⟩ := hlt
          have hadj := hc ⟨con.fst, hnum.symm ▸ h1⟩ ⟨con.snd, hnum.symm ▸ h2⟩ hlt'
          exact ((hedge ⟨con.fst, h1⟩ ⟨con.snd, h2⟩ (σ ⟨con.fst, h1⟩) (σ ⟨con.snd, h2⟩) hlt').mp
            hadj.2).2.2.1 con hcon rfl rfl
        · have hgt' : (⟨con.snd, h2⟩ : Fin I.numVars) < ⟨con.fst, h1⟩ := hgt
          have hadj := hc ⟨con.snd, hnum.symm ▸ h2⟩ ⟨con.fst, hnum.symm ▸ h1⟩ hgt'
          exact ((hedge ⟨con.snd, h2⟩ ⟨con.fst, h1⟩ (σ ⟨con.snd, h2⟩) (σ ⟨con.fst, h1⟩) hgt').mp
            hadj.2).2.2.2 con hcon rfl rfl
    · rintro ⟨σ, hσ⟩
      have hsat := FinTwoCSP.satisfies_toTwoCSP_iff.mp hσ
      let c : ∀ i : Fin (ofFinTwoCSP I).numColors, Fin (ofFinTwoCSP I).partSizes[i.1] := fun i =>
        ⟨(σ ⟨i.1, hnum ▸ i.2⟩).1, by rw [hpart i]; exact (σ ⟨i.1, hnum ▸ i.2⟩).2⟩
      refine ⟨c, fun i j hij => ⟨hij.ne, ?_⟩⟩
      have hi : i.1 < I.numVars := hnum ▸ i.2
      have hj : j.1 < I.numVars := hnum ▸ j.2
      exact (hedge ⟨i.1, hi⟩ ⟨j.1, hj⟩ (σ ⟨i.1, hi⟩) (σ ⟨j.1, hj⟩) hij).mpr
        ⟨fun con hcon h1 h2 => by
            have h := hsat con hcon (h1.symm ▸ hi) (h2.symm ▸ hi)
            rwa [show (⟨con.fst, _⟩ : Fin I.numVars) = ⟨i.1, hi⟩ from Fin.ext h1,
              show (⟨con.snd, _⟩ : Fin I.numVars) = ⟨i.1, hi⟩ from Fin.ext h2] at h,
          fun con hcon h1 h2 => by
            have h := hsat con hcon (h1.symm ▸ hj) (h2.symm ▸ hj)
            rwa [show (⟨con.fst, _⟩ : Fin I.numVars) = ⟨j.1, hj⟩ from Fin.ext h1,
              show (⟨con.snd, _⟩ : Fin I.numVars) = ⟨j.1, hj⟩ from Fin.ext h2] at h,
          fun con hcon h1 h2 => by
            have h := hsat con hcon (h1.symm ▸ hi) (h2.symm ▸ hj)
            rwa [show (⟨con.fst, _⟩ : Fin I.numVars) = ⟨i.1, hi⟩ from Fin.ext h1,
              show (⟨con.snd, _⟩ : Fin I.numVars) = ⟨j.1, hj⟩ from Fin.ext h2] at h,
          fun con hcon h1 h2 => by
            have h := hsat con hcon (h1.symm ▸ hj) (h2.symm ▸ hi)
            rwa [show (⟨con.fst, _⟩ : Fin I.numVars) = ⟨j.1, hj⟩ from Fin.ext h1,
              show (⟨con.snd, _⟩ : Fin I.numVars) = ⟨i.1, hi⟩ from Fin.ext h2] at h⟩

/-- `MulticoloredCliqueInstance.ofFinTwoCSP` is computable in polynomial time. -/
theorem computableInPolyTime_ofFinTwoCSP :
    ComputableInPolyTime ofFinTwoCSP encFinTwoCSP encMulticoloredClique := by
  unfold ofFinTwoCSP
  dsimp only
  fun_prop

end MulticoloredCliqueInstance

/-- `MulticoloredCliqueInstance.Language` fpt-reduces to `FinTwoCSP.SatisfiableSet`. -/
theorem fptReducible_multicoloredClique_finTwoCSP :
    FPTReducible encMulticoloredClique encFinTwoCSP
      MulticoloredCliqueInstance.numColors FinTwoCSP.numVars
      MulticoloredCliqueInstance.Language FinTwoCSP.SatisfiableSet :=
  FPTReducible.of_computableInPolyTime MulticoloredCliqueInstance.computableInPolyTime_toFinTwoCSP
    (h := id) (fun _ => le_rfl) fun G =>
      (MulticoloredCliqueInstance.toFinTwoCSP_isSatisfiable_iff G).symm

/-- `FinTwoCSP.SatisfiableSet` fpt-reduces to `MulticoloredCliqueInstance.Language`. -/
theorem fptReducible_finTwoCSP_multicoloredClique :
    FPTReducible encFinTwoCSP encMulticoloredClique
      FinTwoCSP.numVars MulticoloredCliqueInstance.numColors
      FinTwoCSP.SatisfiableSet MulticoloredCliqueInstance.Language :=
  FPTReducible.of_computableInPolyTime MulticoloredCliqueInstance.computableInPolyTime_ofFinTwoCSP
    (h := id) (fun I => (MulticoloredCliqueInstance.ofFinTwoCSP_numColors I).le) fun I =>
      (MulticoloredCliqueInstance.ofFinTwoCSP_hasMulticoloredClique_iff I).symm

/-- **`MulticoloredCliqueInstance.Language` is `W[1]`-hard.** -/
theorem multicoloredClique_wHard :
    WHard 1 encMulticoloredClique MulticoloredCliqueInstance.numColors
      MulticoloredCliqueInstance.Language :=
  FinTwoCSP.finTwoCSP_wHard.trans fptReducible_finTwoCSP_multicoloredClique

/-- **`W[1] = FPT` iff `MulticoloredCliqueInstance.Language ∈ FPT`.** -/
theorem W_one_eq_FPT_iff_multicoloredClique :
    (∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ), W 1 enc κ = FPT enc κ) ↔
      MulticoloredCliqueInstance.Language ∈
        FPT encMulticoloredClique MulticoloredCliqueInstance.numColors :=
  FinTwoCSP.W_one_eq_FPT_iff_finTwoCSP.trans
    ⟨fptReducible_multicoloredClique_finTwoCSP.mem_FPT,
      fptReducible_finTwoCSP_multicoloredClique.mem_FPT⟩

/-! ### Section 2: Exact Set Cover and Parameterized Gap Problems on `SetSystem` -/

namespace SetSystem

/-- A selection of indices `C` is an **exact cover** of `S` when `C` covers `S.ground` and distinct
selected sets in `C` are pairwise disjoint. -/
@[expose]
def IsExactCover (S : SetSystem) (C : Finset (Fin S.sets.length)) : Prop :=
  S.IsCover C ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ u, u ∈ S.sets[i] → u ∉ S.sets[j]

/-- Every exact cover is a set cover. -/
theorem IsExactCover.isCover {S : SetSystem} {C : Finset (Fin S.sets.length)}
    (h : SetSystem.IsExactCover S C) : S.IsCover C := h.1

/-- `S` admits an exact cover of exact cardinality `k`. -/
@[expose]
def HasExactCover (S : SetSystem) (k : ℕ) : Prop :=
  ∃ C : Finset (Fin S.sets.length), SetSystem.IsExactCover S C ∧ C.card = k

end SetSystem

/-- **Parameterized `r`-gap `k`-SetCover** (`r ≥ 1`):
- Yes: `S` admits a set cover of size at most `k`;
- No: every set cover of `S` has size strictly greater than `r * k`. -/
@[expose]
def GapSetCoverParam (r : ℝ) (hr : 1 ≤ r) : PromiseProblem (SetSystem × ℕ) where
  yes := {p | ∃ C : Finset (Fin p.1.sets.length), p.1.IsCover C ∧ C.card ≤ p.2}
  no := {p | ∀ C : Finset (Fin p.1.sets.length), p.1.IsCover C → r * (p.2 : ℝ) < (C.card : ℝ)}
  disjoint := Set.disjoint_left.mpr fun p ⟨C, hC, hle⟩ hno => by
    have h1 : (C.card : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hle
    have h2 : (p.2 : ℝ) ≤ r * (p.2 : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hr
    linarith [hno C hC]

/-- **Parameterized `r`-gap `k`-ExactCover** (`r ≥ 1`):
- Yes: `S` admits an exact cover (partition) of `S.ground` consisting of `k` sets;
- No: every set cover of `S` has size strictly greater than `r * k`. -/
@[expose]
def GapExactCover (r : ℝ) (hr : 1 ≤ r) : PromiseProblem (SetSystem × ℕ) where
  yes := {p | SetSystem.HasExactCover p.1 p.2}
  no := {p | ∀ C : Finset (Fin p.1.sets.length), p.1.IsCover C → r * (p.2 : ℝ) < (C.card : ℝ)}
  disjoint := Set.disjoint_left.mpr fun p ⟨C, hC, hcard⟩ hno => by
    have h1 : (C.card : ℝ) = (p.2 : ℝ) := by exact_mod_cast hcard
    have h2 : (p.2 : ℝ) ≤ r * (p.2 : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hr
    linarith [hno C hC.isCover]

/-- Monotonicity of `GapExactCover` in the gap factor: larger `r` makes the problem easier, so
`GapExactCover r₂` fpt-promise reduces to `GapExactCover r₁` when `1 ≤ r₁ ≤ r₂`. -/
theorem fptPromiseReducible_gapExactCover_mono {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (h : r₁ ≤ r₂) :
    FPTPromiseReducible encSetCover encSetCover Prod.snd Prod.snd
      (GapExactCover r₂ (hr₁.trans h)) (GapExactCover r₁ hr₁) :=
  FPTPromiseReducible.of_subset subset_rfl fun p hno C hC =>
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg p.2)).trans_lt (hno C hC)

/-- `GapExactCover r` fpt-promise reduces to `GapSetCoverParam r`. -/
theorem fptPromiseReducible_gapExactCover_gapSetCover {r : ℝ} (hr : 1 ≤ r) :
    FPTPromiseReducible encSetCover encSetCover Prod.snd Prod.snd
      (GapExactCover r hr) (GapSetCoverParam r hr) :=
  FPTPromiseReducible.of_subset (fun _ ⟨C, hC, hcard⟩ => ⟨C, hC.isCover, hcard.le⟩) subset_rfl

/-! ### Section 3: $(\kappa, \rho)$-Hypercube Partition Family -/

/-- Ground universe `Fin ρ → Fin κ` of the `(κ, ρ)`-hypercube partition family. -/
abbrev HypercubeUniverse (κ ρ : ℕ) : Type := Fin ρ → Fin κ

/-- Cardinality of `HypercubeUniverse κ ρ` equals `κ ^ ρ`. -/
theorem card_hypercubeUniverse (κ ρ : ℕ) :
    Fintype.card (HypercubeUniverse κ ρ) = κ ^ ρ := by
  simp [HypercubeUniverse]

/-- Coordinate slice `P_{x, y} = {z : Fin ρ → Fin κ | z x = y}` of `HypercubeUniverse κ ρ`. -/
def hypercubeSlice {κ ρ : ℕ} (x : Fin ρ) (y : Fin κ) : Finset (HypercubeUniverse κ ρ) :=
  Finset.univ.filter fun z => z x = y

@[simp]
theorem mem_hypercubeSlice_iff {κ ρ : ℕ} {x : Fin ρ} {y : Fin κ}
    {z : HypercubeUniverse κ ρ} : z ∈ hypercubeSlice x y ↔ z x = y := by
  simp [hypercubeSlice]

/-- Distinct values `y₁ ≠ y₂` along the same coordinate `x` yield disjoint hypercube slices. -/
theorem disjoint_hypercubeSlice_of_ne {κ ρ : ℕ} (x : Fin ρ) {y₁ y₂ : Fin κ} (hne : y₁ ≠ y₂) :
    Disjoint (hypercubeSlice x y₁) (hypercubeSlice x y₂) :=
  Finset.disjoint_left.mpr fun _ hz₁ hz₂ =>
    hne ((mem_hypercubeSlice_iff.mp hz₁).symm.trans (mem_hypercubeSlice_iff.mp hz₂))

/-- For any fixed coordinate `x : Fin ρ`, the slices `hypercubeSlice x y` (`y : Fin κ`) are
pairwise disjoint. -/
theorem pairwiseDisjoint_hypercubeSlice_row {κ ρ : ℕ} (x : Fin ρ) :
    (Set.univ : Set (Fin κ)).PairwiseDisjoint (hypercubeSlice (κ := κ) x) :=
  fun _ _ _ _ hne => disjoint_hypercubeSlice_of_ne x hne

/-- For any fixed coordinate `x : Fin ρ`, the slices `hypercubeSlice x y` (`y : Fin κ`) cover the
entire hypercube `HypercubeUniverse κ ρ`. -/
@[simp]
theorem biUnion_hypercubeSlice_row_eq_univ {κ ρ : ℕ} (x : Fin ρ) :
    (Finset.univ : Finset (Fin κ)).biUnion (hypercubeSlice x) = Finset.univ := by
  ext; simp

/-- **Exact Covering Characterization of Hypercube Slices**: a union of coordinate slices indexed
by `I : Finset (Fin ρ × Fin κ)` covers `HypercubeUniverse κ ρ` if and only if `I` contains a full
coordinate row `{x} × Fin κ` for some `x : Fin ρ`. -/
theorem biUnion_hypercubeSlice_eq_univ_iff {κ ρ : ℕ} (I : Finset (Fin ρ × Fin κ)) :
    I.biUnion (fun p => hypercubeSlice p.1 p.2) = Finset.univ ↔
      ∃ x : Fin ρ, ∀ y : Fin κ, (x, y) ∈ I := by
  constructor
  · intro hcov; by_contra! hno
    let z : HypercubeUniverse κ ρ := fun x => (hno x).choose
    rcases Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ z) with ⟨⟨x, y⟩, hmem, hzx⟩
    rw [mem_hypercubeSlice_iff] at hzx; dsimp only [z] at hzx
    exact (hno x).choose_spec (hzx ▸ hmem)
  · rintro ⟨x, hx⟩
    ext z
    simp only [Finset.mem_biUnion, mem_hypercubeSlice_iff, Finset.mem_univ, iff_true]
    exact ⟨(x, z x), hx (z x), rfl⟩

/-- If `1 ≤ κ` and every coordinate row `x : Fin ρ` contributes strictly fewer than `κ` pairs to
`I`, the indexed slices cannot cover `HypercubeUniverse κ ρ`. -/
theorem biUnion_hypercubeSlice_ne_univ_of_card_lt {κ ρ : ℕ} {I : Finset (Fin ρ × Fin κ)}
    (hκ : 1 ≤ κ) (hrow : ∀ x : Fin ρ, (I.filter fun p => p.1 = x).card < κ) :
    I.biUnion (fun p => hypercubeSlice p.1 p.2) ≠ Finset.univ := by
  intro heq
  rcases (biUnion_hypercubeSlice_eq_univ_iff I).mp heq with ⟨x, hx⟩
  have _ : Nonempty (Fin κ) := ⟨⟨0, hκ⟩⟩
  have hsub : (Finset.univ : Finset (Fin κ)).map ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ ⊆
      I.filter (fun p => p.1 = x) := fun p hp => by
    rcases Finset.mem_map.mp hp with ⟨y, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨hx y, rfl⟩
  exact (hrow x).not_ge (by simpa using Finset.card_le_card hsub)

/-! ### Section 4: FKS Prime-Modulus Splitter and Bertrand–FKS Prime-Linear Separator -/

/-- A finite family `H` of Boolean functions `Fin N → Bool` is an `(N, L)`-universal binary
splitter if for every subset `S : Finset (Fin N)` with `S.card ≤ L` and every `u ∈ S`, some
`h ∈ H` evaluates to `true` at `u` and to `false` at all `v ∈ S` with `v ≠ u`. -/
@[expose]
def IsUniversalBinarySplitter (N L : ℕ) (H : Finset (Fin N → Bool)) : Prop :=
  ∀ S : Finset (Fin N), S.card ≤ L → ∀ u ∈ S,
    ∃ h ∈ H, h u = true ∧ ∀ v ∈ S, v ≠ u → h v = false

/-- Decidability of `IsUniversalBinarySplitter`. -/
instance instDecidableIsUniversalBinarySplitter (N L : ℕ) (H : Finset (Fin N → Bool)) :
    Decidable (IsUniversalBinarySplitter N L H) :=
  inferInstanceAs (Decidable (∀ S : Finset (Fin N), S.card ≤ L → ∀ u ∈ S,
    ∃ h ∈ H, h u = true ∧ ∀ v ∈ S, v ≠ u → h v = false))

/-- Modular residue indicator function `x ↦ decide (x.1 % p = r)` on `Fin N`. -/
@[expose]
def modIndicator (N p r : ℕ) : Fin N → Bool := fun x => decide (x.1 % p = r)

/-- The Fredman–Komlós–Szemerédi prime-modulus binary family on `Fin N` associated with a finite
set `P : Finset ℕ` of moduli. -/
def fksPrimeFamily (N : ℕ) (P : Finset ℕ) : Finset (Fin N → Bool) :=
  P.biUnion fun p => (Finset.range p).image (modIndicator N p)

theorem mem_fksPrimeFamily_iff {N : ℕ} {P : Finset ℕ} {h : Fin N → Bool} :
    h ∈ fksPrimeFamily N P ↔ ∃ p ∈ P, ∃ r < p, modIndicator N p r = h := by
  simp [fksPrimeFamily]

/-- The cardinality of `fksPrimeFamily N P` is at most `∑ p ∈ P, p`. -/
theorem card_fksPrimeFamily_le (N : ℕ) (P : Finset ℕ) :
    (fksPrimeFamily N P).card ≤ ∑ p ∈ P, p :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp))

private lemma dvd_sub_of_mod_eq {x y m : ℕ} (hle : x ≤ y) (hmod : x % m = y % m) :
    m ∣ y - x := by
  refine ⟨y / m - x / m, ?_⟩
  have := Nat.div_add_mod x m
  have := Nat.div_add_mod y m
  rw [Nat.mul_sub]
  omega

private lemma prod_primes_dvd {P : Finset ℕ} {D : ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hdvd : ∀ p ∈ P, p ∣ D) : (∏ p ∈ P, p) ∣ D := by
  induction P using Finset.cons_induction with
  | empty => simp
  | cons q Q hq ih =>
    rw [Finset.prod_cons]
    have hq_pr : Nat.Prime q := hP q (Finset.mem_cons_self q Q)
    have hQ_pr : ∀ p ∈ Q, Nat.Prime p := fun p hp => hP p (Finset.mem_cons_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ Q, p) := Nat.Coprime.prod_right fun p hp =>
      hq_pr.coprime_iff_not_dvd.mpr fun hqp =>
        hq (((hQ_pr p hp).dvd_iff_eq hq_pr.ne_one).mp hqp ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_cons_self q Q))
      (ih hQ_pr fun p hp => hdvd p (Finset.mem_cons_of_mem hp))

private lemma card_lt_pairs_eq_choose_two {N : ℕ} (S : Finset (Fin N)) :
    ((S ×ˢ S).filter (fun uv : Fin N × Fin N => uv.1 < uv.2)).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun uv _ => {uv.1, uv.2}) (fun uv huv => ?_) (fun a ha b hb heq => ?_)
    (fun T hT => ?_)
  · rcases Finset.mem_filter.mp huv with ⟨hmem, hlt⟩
    rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩,
        Finset.card_pair hlt.ne⟩
  · have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have h1 : a.1 ∈ ({b.1, b.2} : Finset (Fin N)) := heq ▸ Finset.mem_insert_self a.1 {a.2}
    have h2 : a.2 ∈ ({b.1, b.2} : Finset (Fin N)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a.2)
    have h3 : b.1 ∈ ({a.1, a.2} : Finset (Fin N)) := heq.symm ▸ Finset.mem_insert_self b.1 {b.2}
    have h4 : b.2 ∈ ({a.1, a.2} : Finset (Fin N)) :=
      heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
    ext <;> omega
  · rcases Finset.mem_powersetCard.mp hT with ⟨hsub, hcard⟩
    rcases Finset.card_eq_two.mp hcard with ⟨x, y, hne, rfl⟩
    have hxS : x ∈ S := hsub (Finset.mem_insert_self x {y})
    have hyS : y ∈ S := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, hyS⟩, hlt⟩, rfl⟩
    · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyS, hxS⟩, hgt⟩,
        Finset.pair_comm y x⟩

/-- **FKS Prime-Modulus Injection**: if `1 ≤ N` and `P` is a finite set of primes whose product
strictly exceeds `N ^ L.choose 2`, then for every subset `S : Finset (Fin N)` of cardinality at
most `L`, some prime `p ∈ P` makes `x ↦ x.1 % p` injective on `S`. -/
theorem exists_prime_mod_injOn_of_prod_gt {N L : ℕ} (hN : 1 ≤ N) {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hprod : N ^ L.choose 2 < ∏ p ∈ P, p)
    {S : Finset (Fin N)} (hS : S.card ≤ L) :
    ∃ p ∈ P, Set.InjOn (fun x : Fin N => x.1 % p) (S : Set (Fin N)) := by
  have hPne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.prod_empty] at hprod
    exact (Nat.not_lt.mpr (Nat.one_le_pow _ _ hN)) hprod
  by_cases hcard1 : S.card ≤ 1
  · rcases hPne with ⟨p, hp⟩
    exact ⟨p, hp, fun x hx y hy _ => Finset.card_le_one_iff.mp hcard1 hx hy⟩
  · push Not at hcard1
    let pairs := (S ×ˢ S).filter (fun uv : Fin N × Fin N => uv.1 < uv.2)
    have hpairs_card : pairs.card ≤ L.choose 2 :=
      card_lt_pairs_eq_choose_two S ▸ Nat.choose_le_choose 2 hS
    have hpairs_pos : 0 < pairs.card :=
      card_lt_pairs_eq_choose_two S ▸ Nat.choose_pos (by omega)
    let D : ℕ := ∏ uv ∈ pairs, (uv.2.1 - uv.1.1)
    have hD_pos : 1 ≤ D := Finset.one_le_prod fun uv huv => by
      have hlt := (Finset.mem_filter.mp huv).2; omega
    have hD_lt : D < N ^ L.choose 2 := by
      have hle1 : D ≤ ∏ _uv ∈ pairs, (N - 1) := Finset.prod_le_prod fun uv huv => by
        have hlt := (Finset.mem_filter.mp huv).2; have hv := uv.2.2; omega
      rw [Finset.prod_const] at hle1
      exact (hle1.trans_lt (Nat.pow_lt_pow_left (by omega) hpairs_pos.ne')).trans_le
        (Nat.pow_le_pow_right hN hpairs_card)
    by_contra! hbad
    have hdvd_all : ∀ p ∈ P, p ∣ D := fun p hp => by
      have hnotinj := hbad p hp
      rw [Set.InjOn] at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨x, hx, y, hy, hmod, hne⟩
      rcases lt_or_gt_of_ne hne with hxy | hyx
      · have hm : (x, y) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
        exact (dvd_sub_of_mod_eq (show x.1 ≤ y.1 from hxy.le) hmod).trans
          (Finset.dvd_prod_of_mem (fun uv : Fin N × Fin N => uv.2.1 - uv.1.1) hm)
      · have hm : (y, x) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hyx⟩
        exact (dvd_sub_of_mod_eq (show y.1 ≤ x.1 from hyx.le) hmod.symm).trans
          (Finset.dvd_prod_of_mem (fun uv : Fin N × Fin N => uv.2.1 - uv.1.1) hm)
    have := Nat.le_of_dvd (by omega) (prod_primes_dvd hP hdvd_all)
    omega

/-- **FKS Universal Binary Splitter Soundness**: whenever `P` is a finite set of primes satisfying
`N ^ L.choose 2 < ∏ p ∈ P, p`, `fksPrimeFamily N P` is an `(N, L)`-universal binary splitter. -/
theorem isUniversalBinarySplitter_fksPrimeFamily {N L : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hprod : N ^ L.choose 2 < ∏ p ∈ P, p) :
    IsUniversalBinarySplitter N L (fksPrimeFamily N P) := by
  intro S hS u hu
  rcases exists_prime_mod_injOn_of_prod_gt (by have := u.2; omega) hP hprod hS with
    ⟨p, hpP, hinj⟩
  refine ⟨modIndicator N p (u.1 % p),
    mem_fksPrimeFamily_iff.mpr ⟨p, hpP, u.1 % p, Nat.mod_lt _ (hP p hpP).pos, rfl⟩,
    by simp [modIndicator], fun v hv hne => ?_⟩
  simp only [modIndicator, decide_eq_false_iff_not]
  exact fun hmod => hne (hinj hv hu hmod)

/-- Constructive Bertrand prime finder: returns the least prime `p` strictly greater than
`max n 1` (guaranteed in `[max n 1 + 1, 2 * max n 1]` by Bertrand's postulate). -/
@[expose]
def nextPrimeGt (n : ℕ) : ℕ :=
  ((List.range (2 * max n 1 + 1)).find? fun p => decide (max n 1 < p) && decide p.Prime).getD 2

private lemma find_nextPrimeGt_spec (n : ℕ) :
    max n 1 < nextPrimeGt n ∧ Nat.Prime (nextPrimeGt n) ∧ nextPrimeGt n ≤ 2 * max n 1 := by
  let P : ℕ → Bool := fun p => decide (max n 1 < p) && decide p.Prime
  let B : ℕ := 2 * max n 1 + 1
  rcases Nat.exists_prime_lt_and_le_two_mul (max n 1) (by omega) with ⟨q, hq_prime, hq_gt, hq_le⟩
  have hex : ∃ p ∈ List.range B, P p = true :=
    ⟨q, List.mem_range.mpr (by omega), by simp [P, max_lt_iff.mp hq_gt, hq_prime]⟩
  rcases Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex) with ⟨p₀, hp₀⟩
  have hnp : nextPrimeGt n = p₀ := by
    change ((List.range B).find? P).getD 2 = p₀
    simp [hp₀]
  rw [hnp]
  rcases List.find?_eq_some_iff_append.mp hp₀ with ⟨hPp₀, as, bs, hrange, -⟩
  have hp₀_lt : p₀ < B := List.mem_range.mp (by rw [hrange]; simp)
  simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hPp₀
  exact ⟨hPp₀.1, hPp₀.2, by omega⟩

/-- `nextPrimeGt n` is always prime. -/
theorem prime_nextPrimeGt (n : ℕ) : Nat.Prime (nextPrimeGt n) :=
  (find_nextPrimeGt_spec n).2.1

/-- `nextPrimeGt n` is strictly greater than `max n 1`. -/
theorem lt_nextPrimeGt (n : ℕ) : max n 1 < nextPrimeGt n :=
  (find_nextPrimeGt_spec n).1

/-- `nextPrimeGt n` is at most `2 * max n 1` (by Bertrand's postulate). -/
theorem nextPrimeGt_le (n : ℕ) : nextPrimeGt n ≤ 2 * max n 1 :=
  (find_nextPrimeGt_spec n).2.2

/-- Computing `nextPrimeGt` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nextPrimeGt :
    ComputableInPolyTime nextPrimeGt encUnary encUnary := by
  have hmax : ComputableInPolyTime (fun n : ℕ => max n 1) encUnary encUnary :=
    ComputableInPolyTime.unary_max.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
  have hB : ComputableInPolyTime (fun n : ℕ => 2 * max n 1 + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hmax)
      (ComputableInPolyTime.const 1)
  have hfind : ComputableInPolyTime
      (fun n : ℕ =>
        (List.range (2 * max n 1 + 1)).find? fun p => decide (max n 1 < p) && decide p.Prime)
      encUnary (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hB) ?_
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt.comp
        ((hmax.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.unary_decide_prime.comp (ComputableInPolyTime.snd _ _))
  have hget : ComputableInPolyTime (fun o : Option ℕ => o.getD 2) (encOption encUnary) encUnary :=
    by fun_prop
  exact hget.comp hfind

/-- Prime-linear two-stage modular hash `((a * x) % q) % m`. -/
@[expose]
def primeLinearHash (q m a x : ℕ) : ℕ := ((a * x) % q) % m

/-- Computing `primeLinearHash` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_primeLinearHash {γ : Type} {encIn : γ ↪ List Bool}
    {q m a v : γ → ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => primeLinearHash (q x) (m x) (a x) (v x)) encIn encUnary := by
  unfold primeLinearHash
  exact ComputableInPolyTime.unary_mod'
    (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_mul' ha hv) hq) hm

private lemma mul_mod_inj_of_prime {q d : ℕ} (hq : Nat.Prime q) (hd0 : 1 ≤ d) (hdq : d < q) :
    Set.InjOn (fun a : ℕ => (a * d) % q) (Finset.Icc 1 (q - 1) : Set ℕ) := by
  intro a₁ ha₁ a₂ ha₂ hmod
  rw [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
  have not_dvd_sub : ∀ {x y : ℕ}, x < y → y < q → (x * d) % q = (y * d) % q → False := by
    intro x y hxy _ hm
    have hdvd : q ∣ y * d - x * d := dvd_sub_of_mod_eq (Nat.mul_le_mul_right d hxy.le) hm
    rw [← Nat.sub_mul] at hdvd
    exact (hq.dvd_mul.mp hdvd).elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      (Nat.not_dvd_of_pos_of_lt hd0 hdq)
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact (not_dvd_sub hlt (by omega) hmod).elim
  · rfl
  · exact (not_dvd_sub hgt (by omega) hmod.symm).elim

private lemma bad_multipliers_card_le {q m u v : ℕ} (hq : Nat.Prime q) (hm : 1 ≤ m)
    (huv : u < v) (hvq : v < q) :
    ((Finset.Icc 1 (q - 1)).filter fun a =>
        primeLinearHash q m a u = primeLinearHash q m a v).card ≤ 2 * ((q - 1) / m) := by
  set I := Finset.Icc 1 (q - 1)
  set d := v - u
  have hd1 : 1 ≤ d := by omega
  have hdq : d < q := by omega
  let bad := I.filter fun a => primeLinearHash q m a u = primeLinearHash q m a v
  let K := Finset.Icc 1 ((q - 1) / m)
  let W := K.image (· * m) ∪ K.image (fun k => q - k * m)
  have hinj : Set.InjOn (fun a : ℕ => (a * d) % q) (bad : Set ℕ) :=
    (mul_mod_inj_of_prime hq hd1 hdq).mono (Finset.coe_subset.mpr (Finset.filter_subset _ I))
  have hsub : bad.image (fun a => (a * d) % q) ⊆ W := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    rcases Finset.mem_filter.mp ha with ⟨haI, hhash⟩
    rcases Finset.mem_Icc.mp haI with ⟨ha1, haq⟩
    simp only [primeLinearHash] at hhash
    set ru := (a * u) % q
    set rv := (a * v) % q
    set rem := (a * d) % q
    have hru_lt : ru < q := Nat.mod_lt _ hq.pos
    have hrv_lt : rv < q := Nat.mod_lt _ hq.pos
    have hrem_lt : rem < q := Nat.mod_lt _ hq.pos
    have hrem_pos : 1 ≤ rem := by
      by_contra h0
      exact (hq.dvd_mul.mp (Nat.dvd_of_mod_eq_zero (by omega))).elim
        (Nat.not_dvd_of_pos_of_lt ha1 (by omega)) (Nat.not_dvd_of_pos_of_lt hd1 hdq)
    have hrv_eq : rv = (ru + rem) % q := by
      have hv_eq : a * v = a * u + a * d := by rw [← Nat.mul_add]; congr 1; omega
      rw [show rv = (a * v) % q from rfl, hv_eq, Nat.add_mod]
    by_cases hsum : ru + rem < q
    · rw [Nat.mod_eq_of_lt hsum] at hrv_eq
      rcases (show rv - ru = rem by omega) ▸
          dvd_sub_of_mod_eq (show ru ≤ rv by omega) hhash with ⟨k, hk⟩
      rw [mul_comm] at hk
      have hk1 : 1 ≤ k := by rcases k with _ | _ <;> [(simp at hk; omega); omega]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨hk1, (Nat.le_div_iff_mul_le hm).mpr (by omega)⟩, hk.symm⟩)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hrv_eq
      rcases (show ru - rv = q - rem by omega) ▸
          dvd_sub_of_mod_eq (show rv ≤ ru by omega) hhash.symm with ⟨k, hk⟩
      rw [mul_comm] at hk
      have hk1 : 1 ≤ k := by rcases k with _ | _ <;> [(simp at hk; omega); omega]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨hk1, (Nat.le_div_iff_mul_le hm).mpr (by omega)⟩, by omega⟩)
  calc
    bad.card = (bad.image (fun a => (a * d) % q)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ W.card := Finset.card_le_card hsub
    _ ≤ (K.image (· * m)).card + (K.image (fun k => q - k * m)).card := Finset.card_union_le _ _
    _ ≤ K.card + K.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * ((q - 1) / m) := by simp [K]; omega

/-- **Bertrand–FKS Prime-Linear Injection**: for every prime `q > max N 2` and every subset
`S : Finset (Fin N)` of cardinality at most `L`, some multiplier `a ∈ Finset.Icc 1 (q - 1)` makes
`x ↦ primeLinearHash q (max (L * L) 1) a x.1` injective on `S`. -/
theorem exists_primeLinearHash_injOn {N L q : ℕ} (hq : Nat.Prime q) (hNq : max N 2 < q)
    {S : Finset (Fin N)} (hS : S.card ≤ L) :
    ∃ a ∈ Finset.Icc 1 (q - 1),
      Set.InjOn (fun x : Fin N => primeLinearHash q (max (L * L) 1) a x.1) (S : Set (Fin N)) := by
  set m := max (L * L) 1
  set I := Finset.Icc 1 (q - 1)
  have hq3 : 3 ≤ q := by have := le_max_right N 2; omega
  by_cases hcard1 : S.card ≤ 1
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      fun x hx y hy _ => Finset.card_le_one_iff.mp hcard1 hx hy⟩
  · push Not at hcard1
    have hL2 : 2 ≤ L := by omega
    have hm_eq : m = L * L := max_eq_left (by nlinarith)
    have hm_pos : 1 ≤ m := le_max_right _ _
    let pairs := (S ×ˢ S).filter (fun uv : Fin N × Fin N => uv.1 < uv.2)
    let badUnion := pairs.biUnion fun uv =>
      I.filter fun a => primeLinearHash q m a uv.1.1 = primeLinearHash q m a uv.2.1
    have htwo_choose : 2 * pairs.card ≤ L * (L - 1) := by
      rw [card_lt_pairs_eq_choose_two]
      have hch : S.card.choose 2 ≤ L.choose 2 := Nat.choose_le_choose 2 hS
      have hmul : 2 * L.choose 2 = L * (L - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self L).two_dvd]
      omega
    have hbad_card : badUnion.card < I.card := by
      have hle1 : badUnion.card ≤ ∑ uv ∈ pairs, 2 * ((q - 1) / m) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun uv huv =>
          bad_multipliers_card_le hq hm_pos (Finset.mem_filter.mp huv).2
            (lt_of_lt_of_le uv.2.2 ((le_max_left N 2).trans hNq.le)))
      rw [Finset.sum_const, smul_eq_mul] at hle1
      have hle2 : pairs.card * (2 * ((q - 1) / m)) ≤ L * (L - 1) * ((q - 1) / m) := by
        rw [show pairs.card * (2 * ((q - 1) / m)) = (2 * pairs.card) * ((q - 1) / m) by ring]
        exact Nat.mul_le_mul_right _ htwo_choose
      have hstrict : L * (L - 1) * ((q - 1) / m) < q - 1 := by
        by_cases hqm : (q - 1) / m = 0
        · rw [hqm]; omega
        · have hdiv_pos : 1 ≤ (q - 1) / m := Nat.pos_of_ne_zero hqm
          have hLL : L * (L - 1) < m := by
            rw [hm_eq]
            cases L with
            | zero => omega
            | succ L' => simp
          exact (Nat.mul_lt_mul_of_pos_right hLL hdiv_pos).trans_le (Nat.mul_div_le (q - 1) m)
      have hIcard : I.card = q - 1 := by simp [I]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hbad_card with ⟨a, haI, hanot⟩
    refine ⟨a, haI, fun x hx y hy hcoll => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact hanot (Finset.mem_biUnion.mpr
        ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩,
          Finset.mem_filter.mpr ⟨haI, hcoll⟩⟩)
    · exact hanot (Finset.mem_biUnion.mpr
        ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hyx⟩,
          Finset.mem_filter.mpr ⟨haI, hcoll.symm⟩⟩)

private def packBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | m + 1, f => 2 * packBits m (fun i => f (i + 1)) + if f 0 then 1 else 0

private lemma packBits_lt_two_pow : ∀ (m : ℕ) (f : ℕ → Bool), packBits m f < 2 ^ m
  | 0, _ => by simp [packBits]
  | m + 1, f => by
    have := packBits_lt_two_pow m (fun i => f (i + 1))
    rw [packBits, Nat.pow_succ]
    cases f 0 <;> simp <;> omega

private lemma testBit_packBits : ∀ {m : ℕ} (f : ℕ → Bool) {i : ℕ}, i < m →
    Nat.testBit (packBits m f) i = f i
  | 0, _, _, hi => by omega
  | m + 1, f, 0, _ => by rw [packBits]; cases f 0 <;> simp [Nat.testBit_zero]
  | m + 1, f, i + 1, hi => by
    rw [packBits, Nat.testBit_succ, show (2 * packBits m (fun j => f (j + 1)) +
        if f 0 then 1 else 0) / 2 = packBits m (fun j => f (j + 1)) by
        cases f 0 <;> [simp; simp [Nat.mul_add_div]]]
    exact testBit_packBits (fun j => f (j + 1)) (by omega)

/-- **Bertrand–FKS Prime-Linear Disjoint-Subset Separator**: for all disjoint subsets
`A, B : Finset (Fin N)` with `(A ∪ B).card ≤ L`, setting `q = nextPrimeGt (max N 2)` and
`m = max (L * L) 1`, there exist a multiplier `a ∈ Finset.Icc 1 (q - 1)` and a bitmask
`mask < 2 ^ m` whose bit lookup separates `A` (`true`) from `B` (`false`). -/
theorem exists_primeLinear_disjoint_separator {N L : ℕ} {A B : Finset (Fin N)}
    (hdisj : Disjoint A B) (hcard : (A ∪ B).card ≤ L) :
    ∃ a ∈ Finset.Icc 1 (nextPrimeGt (max N 2) - 1),
      ∃ mask < 2 ^ max (L * L) 1,
        (∀ u ∈ A,
          Nat.testBit mask (primeLinearHash (nextPrimeGt (max N 2)) (max (L * L) 1) a u.1) =
            true) ∧
        (∀ v ∈ B,
          Nat.testBit mask (primeLinearHash (nextPrimeGt (max N 2)) (max (L * L) 1) a v.1) =
            false) := by
  set q := nextPrimeGt (max N 2)
  set m := max (L * L) 1
  have hq : Nat.Prime q := prime_nextPrimeGt (max N 2)
  have hNq : max N 2 < q := by
    have h := lt_nextPrimeGt (max N 2)
    rwa [max_eq_left (show 1 ≤ max N 2 by have := le_max_right N 2; omega)] at h
  rcases exists_primeLinearHash_injOn hq hNq hcard with ⟨a, haI, hinj⟩
  let hfun : Fin N → ℕ := fun x => primeLinearHash q m a x.1
  let imgA : Finset ℕ := A.image hfun
  have hm_pos : 0 < m := by have := le_max_right (L * L) 1; omega
  refine ⟨a, haI, packBits m (fun t => decide (t ∈ imgA)), packBits_lt_two_pow m _,
    fun u hu => ?_, fun v hv => ?_⟩
  · have hlt : primeLinearHash q m a u.1 < m := Nat.mod_lt _ hm_pos
    rw [testBit_packBits _ hlt]
    exact decide_eq_true (Finset.mem_image_of_mem hfun hu)
  · have hlt : primeLinearHash q m a v.1 < m := Nat.mod_lt _ hm_pos
    rw [testBit_packBits _ hlt, decide_eq_false_iff_not]
    rintro hmem
    rcases Finset.mem_image.mp hmem with ⟨u, huA, huv⟩
    have heq : u = v := hinj (Finset.mem_coe.mpr (Finset.mem_union_left B huA))
      (Finset.mem_coe.mpr (Finset.mem_union_right A hv)) huv
    exact Finset.disjoint_left.mp hdisj huA (heq ▸ hv)

/-! ### Sanity Examples -/

example : (⟨[2, 2, 2], [((0, 0), (1, 0)), ((0, 0), (2, 0)), ((1, 0), (2, 0))]⟩ :
    MulticoloredCliqueInstance).HasMulticoloredClique := by
  refine ⟨fun x => ⟨0, by fin_cases x <;> decide⟩, fun i j hij => ⟨hij.ne, ?_⟩⟩
  fin_cases i <;> fin_cases j <;> simp_all

example : SetSystem.HasExactCover ⟨[0, 1, 2, 3], [[0, 1], [2, 3], [1, 2]]⟩ 2 := by
  let S : SetSystem := ⟨[0, 1, 2, 3], [[0, 1], [2, 3], [1, 2]]⟩
  refine ⟨({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin S.sets.length)), ⟨?_, ?_⟩,
    Finset.card_pair (by intro h; cases h)⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨1, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨1, by decide⟩, by decide, by decide⟩
  · intro i hi j hj hne u hui huj
    fin_cases i <;> fin_cases j <;> simp_all [S] <;> omega

end PaperLib.Computability
