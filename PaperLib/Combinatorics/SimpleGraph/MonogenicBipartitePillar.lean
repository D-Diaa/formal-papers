module

public import PaperLib.Combinatorics.SimpleGraph.ColoredBipartite
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth
import PaperLib.Combinatorics.SimpleGraph.MonogenicBipartiteClassification
import PaperLib.Combinatorics.SimpleGraph.MonogenicBipartiteBipartition
import PaperLib.Combinatorics.SimpleGraph.P7FreeDecomp
import PaperLib.Combinatorics.SimpleGraph.S123FreeCliquewidth

/-!
# Monogenic Factorial Bipartite Structure and Twin-Width Theorems

This module establishes under standard Lean axioms the structural theorems governing monogenic
factorial families of colored bipartite graphs — the Allen (2009) and Lozin–Zamaraev (2017)
classification into $S_{1,2,3}$-free, $P_7$-free, and $F^*_{p,q}$-free bipartite graphs, Allen's
$F^*_{p,p}$-free bipartition into one-sided $F_{p,p}$-free parts, the Lozin–Zamaraev $k$-chain
decomposition of connected and co-connected $P_7$-free bipartite graphs, and the Lozin–Volz (2008)
/ Bonnet–Kim–Thomassé–Watrigant (2022) bounded twin-width of $S_{1,2,3}$-free bipartite graphs —
together with base cases and sharpness witnesses.

## Main results

* `PaperLib.SimpleGraph.allen_lozin_zamaraev_monogenic_factorial`: if the `H`-free colored
  bipartite graphs have at most factorial speed, then `H` embeds as an induced colored bipartite
  subgraph into `subdividedClawS123`, `bipartitePath7`, or `doubleStarFStar p q` for some
  `p, q ≥ 1`.
* `PaperLib.SimpleGraph.allen_fStar_free_bipartition`: every finite `doubleStarFStar p p`-free
  colored bipartite graph (`p ≥ 1`) admits partitions `X = X₁ ∪ X₁ᶜ` and `Y = Y₁ ∪ Y₁ᶜ` with
  `|Y₁ᶜ| ≤ 1` such that `G[X₁, Y₁]` and `bipCompl(G[X₁ᶜ, Y₁])` are one-sided `doubleStarF p p`-free.
* `PaperLib.SimpleGraph.lozin_zamaraev_p7_free_chain_decomposition`: every finite
  `bipartitePath7`-free colored bipartite graph with nonempty parts such that both `G` and
  `G.bipCompl` are connected admits a $k$-chain decomposition (`k ≥ 2`) in `G` or `G.bipCompl`.
* `PaperLib.SimpleGraph.lozin_volz_s123_free_bounded_twinWidth`: there exists a universal constant
  `d` such that every finite `subdividedClawS123`-free colored bipartite graph has twin-width at
  most `d`.
* `PaperLib.SimpleGraph.not_hasKChainDecomposition_unit_empty`,
  `PaperLib.SimpleGraph.edgeless_bipartite_fStar_free_partition`: base cases and non-emptiness
  sharpness witnesses proved under standard Lean axioms.

## References

* P. Allen, "Forbidden Induced Bipartite Subgraphs and Factorial Properties",
  *J. Graph Theory* **60**:3 (2009), 219–241, Theorem 2 & Corollary 9, `doi:10.1002/jgt.20355`.
* V. V. Lozin and V. Zamaraev, "The Structure and the Number of $P_7$-Free Bipartite Graphs",
  *European J. Combin.* **65** (2017), 143–153, Theorem 1 & Lemma 5,
  `doi:10.1016/j.ejc.2017.05.008`.
* V. V. Lozin and J. Volz, "The Clique-Width of Bipartite Graphs in Monogenic Classes",
  *Int. J. Found. Comput. Sci.* **19**:2 (2008), 477–489, Theorem 3,
  `doi:10.1142/S0129054108005772`.
* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Theorem 4.2, `doi:10.1145/3486655`.
-/

public section

namespace PaperLib.SimpleGraph

/-- **Allen–Lozin–Zamaraev classification of monogenic factorial bipartite classes**
(P. Allen, "Forbidden Induced Bipartite Subgraphs and Factorial Properties", *J. Graph Theory*
**60**:3 (2009), 219–241, Theorem 2; V. V. Lozin and V. Zamaraev, "The Structure and the Number of
$P_7$-Free Bipartite Graphs", *European J. Combin.* **65** (2017), 143–153, Theorem 1): if `H` is a
finite colored bipartite graph such that `(hFreeBipartiteFamily H).HasAtMostFactorialSpeed`, then
`H` embeds as an induced colored bipartite subgraph into $S_{1,2,3}$, $P_7$, or $F^*_{p,q}$ for some
`p, q ≥ 1`. -/
theorem allen_lozin_zamaraev_monogenic_factorial {a b : ℕ}
    (H : ColoredBipartiteGraph (Fin a) (Fin b))
    (hfac : (hFreeBipartiteFamily H).HasAtMostFactorialSpeed) :
    HasInducedBipartiteSubgraph H subdividedClawS123 ∨
      HasInducedBipartiteSubgraph H bipartitePath7 ∨
      ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ HasInducedBipartiteSubgraph H (doubleStarFStar p q) :=
  allen_lozin_zamaraev_monogenic_factorial_proof H hfac

/-- **Allen's $F^*_{p,p}$-free bipartition into one-sided $F_{p,p}$-free subgraphs**
(P. Allen, "Forbidden Induced Bipartite Subgraphs and Factorial Properties", *J. Graph Theory*
**60**:3 (2009), 219–241, Corollary 9): for every `p ≥ 1` and every
`doubleStarFStar p p`-free colored bipartite graph `G : ColoredBipartiteGraph X Y`, there exist
subsets `X₁ : Set X` and `Y₁ : Set Y` with `Y₁ᶜ.ncard ≤ 1` such that `G.induce X₁ Y₁` and
`(G.induce X₁ᶜ Y₁).bipCompl` are both one-sided `doubleStarF p p`-free. -/
theorem allen_fStar_free_bipartition {X Y : Type*}
    (G : ColoredBipartiteGraph X Y) {p : ℕ} (hp : 1 ≤ p)
    (hfree : ¬HasInducedBipartiteSubgraph (doubleStarFStar p p) G) :
    ∃ (X₁ : Set X) (Y₁ : Set Y), Y₁ᶜ.ncard ≤ 1 ∧
      IsEmpty (LeftInducedEmb (doubleStarF p p) (G.induce X₁ Y₁)) ∧
      IsEmpty (LeftInducedEmb (doubleStarF p p) (G.induce X₁ᶜ Y₁).bipCompl) :=
  allen_fStar_free_bipartition_proof G hp hfree

/-- **Lozin–Zamaraev $k$-chain decomposition of 2-connected $P_7$-free bipartite graphs**
(V. V. Lozin and V. Zamaraev, "The Structure and the Number of $P_7$-Free Bipartite Graphs",
*European J. Combin.* **65** (2017), 143–153, Lemma 5): every finite `bipartitePath7`-free colored
bipartite graph `G` on nonempty parts `X` and `Y` such that both `G.toSimpleGraph` and
`G.bipCompl.toSimpleGraph` are connected admits a $k$-chain decomposition (`k ≥ 2`) in `G` or in
`G.bipCompl`. -/
theorem lozin_zamaraev_p7_free_chain_decomposition {X Y : Type*} [Finite X] [Finite Y]
    [Nonempty X] [Nonempty Y] (G : ColoredBipartiteGraph X Y)
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G)
    (hconn : G.toSimpleGraph.Connected) (hcoconn : G.bipCompl.toSimpleGraph.Connected) :
    ∃ k : ℕ, 2 ≤ k ∧ (G.HasKChainDecomposition k ∨ G.bipCompl.HasKChainDecomposition k) :=
  lozin_zamaraev_p7_free_chain_decomposition_proof G hfree hconn hcoconn

/-- **Lozin–Volz / Bonnet–Kim–Thomassé–Watrigant bounded twin-width of $S_{1,2,3}$-free bipartite
graphs**
(V. V. Lozin and J. Volz, "The Clique-Width of Bipartite Graphs in Monogenic Classes",
*Int. J. Found. Comput. Sci.* **19**:2 (2008), 477–489, Theorem 3; É. Bonnet, E. J. Kim,
S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking", *J. ACM* **69**:1
(2022), Article 3, Theorem 4.2): there exists `d : ℕ` such that every finite
`subdividedClawS123`-free colored bipartite graph has twin-width at most `d`. -/
theorem lozin_volz_s123_free_bounded_twinWidth :
    ∃ d : ℕ, ∀ {X Y : Type*} [Fintype X] [Fintype Y] (G : ColoredBipartiteGraph X Y),
      ¬HasInducedBipartiteSubgraph subdividedClawS123 G →
        _root_.SimpleGraph.HasTwinWidthLe G.toSimpleGraph d :=
  lozin_volz_s123_free_bounded_twinWidth_proof

/-! ### Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

/-- Non-emptiness sharpness witness for `lozin_zamaraev_p7_free_chain_decomposition`: on
`X = Fin 1` and `Y = Fin 0`, both `G.toSimpleGraph` and `G.bipCompl.toSimpleGraph` are connected
(1-vertex graph), yet neither admits a $k$-chain decomposition for any `k ≥ 2`. -/
theorem not_hasKChainDecomposition_unit_empty
    (G : ColoredBipartiteGraph (Fin 1) (Fin 0)) {k : ℕ} (hk : 2 ≤ k) :
    ¬G.HasKChainDecomposition k := by
  rintro (⟨A, C, B, D, _, _, _, _, _, _, _, _, hne, _⟩ |
          ⟨A, C, B, D, _, _, _, _, _, _, _, _, hne, _⟩)
  · obtain ⟨_, ⟨y, _⟩, _, _⟩ := hne ⟨0, by omega⟩ (by dsimp; omega)
    exact y.elim0
  · obtain ⟨⟨y, _⟩, _, _, _⟩ := hne ⟨0, by omega⟩ (by dsimp; omega)
    exact y.elim0

/-- Base case for `allen_fStar_free_bipartition`: every edgeless colored bipartite graph `⟨∅⟩`
admits the trivial partition `(X₁ = Set.univ, Y₁ = Set.univ)` into one-sided `doubleStarF p p`-free
parts for all `p ≥ 1`. -/
theorem edgeless_bipartite_fStar_free_partition (X Y : Type*) {p : ℕ} (_hp : 1 ≤ p) :
    let G : ColoredBipartiteGraph X Y := ⟨∅⟩
    (Set.univ : Set Y)ᶜ.ncard ≤ 1 ∧
      IsEmpty (LeftInducedEmb (doubleStarF p p) (G.induce Set.univ Set.univ)) ∧
      IsEmpty (LeftInducedEmb (doubleStarF p p) (G.induce (Set.univ : Set X)ᶜ Set.univ).bipCompl) :=
  by
  refine ⟨by simp, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · -- In `doubleStarF p p`, left vertex `0` is adjacent to the bridge vertex `⟨p + p, _⟩`
    have hadj : (doubleStarF p p).Adj 0 ⟨p + p, by omega⟩ := Or.inl ⟨rfl, Or.inr rfl⟩
    exact (f.map_adj_iff 0 ⟨p + p, by omega⟩).mp hadj
  · -- `(Set.univ : Set X)ᶜ` is empty, so `f.mapLeft 0` cannot exist
    exact (f.mapLeft 0).2 (Set.mem_univ _)

end PaperLib.SimpleGraph
