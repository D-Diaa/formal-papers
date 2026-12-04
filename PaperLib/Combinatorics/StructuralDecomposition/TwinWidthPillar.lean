module

public import PaperLib.Combinatorics.SimpleGraph.BipartiteQuasiChain
public import PaperLib.Combinatorics.StructuralDecomposition.FirstOrderTransduction
public import PaperLib.Combinatorics.StructuralDecomposition.ConvexTwinWidth
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.StructuralDecomposition.BipartiteFlipForest
import PaperLib.Combinatorics.StructuralDecomposition.FOTransductionStability
import PaperLib.Combinatorics.StructuralDecomposition.FOTransductionTww
import PaperLib.Combinatorics.StructuralDecomposition.PlanarLayeredTreewidth

/-!
# Stable Twin-Width Transductions, Planar Twin-Width, and Bipartite Flip Decompositions

This module proves under standard Lean axioms three foundational theorems of twin-width theory:

1. **Preservation of stable bounded twin-width under first-order transductions** (É. Bonnet,
   E. J. Kim, S. Thomassé, and R. Watrigant, *J. ACM* 2022, Theorem 8.1; J. Nešetřil,
   P. Ossona de Mendez, M. Pilipczuk, R. Rabinovich, and S. Siebertz, *SODA 2021*).
2. **Bounded twin-width of planar graphs** (É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant,
   *J. ACM* 2022, Theorem 6.3).
3. **Quotient flip-and-star-forest decomposition of stable ordered bipartite graphs of bounded
   convex twin-width** (J. Gajarský, M. Pilipczuk, and S. Toruńczyk, *LICS 2022*, Article 29, Main
   Lemma).

It also proves under standard Lean axioms that every Wagner-planar graph has chain number at most
`4` (via $K_{3,3}$ minor exclusion on chains of length `5`) together with base cases of the
quotient flip-and-star-forest decomposition on edgeless and complete bipartite graphs.

## Main results

* `PaperLib.SimpleGraph.bonnet_nesetril_foTransduction_preserves_stable_bounded_twinWidth`: if a
  graph family `𝒞` has bounded chain number and bounded twin-width and `𝒟` is a first-order
  transduction of `𝒞`, then `𝒟` also has bounded chain number and bounded twin-width.
* `PaperLib.SimpleGraph.bonnet_planar_bounded_twinWidth`: there exists a universal constant `d`
  such that every finite Wagner-planar graph has twin-width at most `d`.
* `PaperLib.SimpleGraph.gajarsky_pilipczuk_torunczyk_bipartite_flip_starForest_decomposition`: for
  every `k ≥ 2` and `d : ℕ`, there exist `r, q : ℕ` such that every finite ordered bipartite graph
  of quasi-chain number at most `k` and convex twin-width at most `d` admits a convex division `D`,
  a `q`-flip `G'`, and `r` star forests covering the quotient graph `G' / D` such that every star
  induces a subgraph of `G` of quasi-chain number at most `k - 1`.
* `PaperLib.SimpleGraph.not_isWagnerPlanar_of_hasChainOfLength_five`,
  `PaperLib.SimpleGraph.chainNumber_le_four_of_isWagnerPlanar`: every graph with a chain of length
  `5` contains $K_{3,3}$ as a minor, so every finite Wagner-planar graph has chain number at most
  `4` (proved under standard Lean axioms).
* `PaperLib.SimpleGraph.edgeless_bipartite_zero_flip_starForest`,
  `PaperLib.SimpleGraph.complete_bipartite_one_flip_starForest`: base cases of the quotient
  flip-and-star-forest decomposition proved under standard Lean axioms.

## References

* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Theorems 6.3 & 8.1, `doi:10.1145/3486655`.
* J. Nešetřil, P. Ossona de Mendez, M. Pilipczuk, R. Rabinovich, and S. Siebertz, "Rankwidth Meets
  Stability", in *Proc. 32nd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2021)*, SIAM,
  2021, pp. 2014–2033, `doi:10.1137/1.9781611976465.120`.
* J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width",
  in *Proc. 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29,
  2022, pp. 1–12, Main Lemma, `doi:10.1145/3531130.3533345`.
-/

public section

namespace PaperLib.SimpleGraph

/-- **Bonnet–Kim–Thomassé–Watrigant / Nešetřil–Ossona de Mendez–Pilipczuk–Rabinovich–Siebertz
preservation of stable bounded twin-width under first-order transductions**
(É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
*J. ACM* **69**:1 (2022), Article 3, Theorem 8.1, `doi:10.1145/3486655`; J. Nešetřil,
P. Ossona de Mendez, M. Pilipczuk, R. Rabinovich, and S. Siebertz, "Rankwidth Meets Stability", in
*Proc. SODA 2021*, SIAM, 2021, pp. 2014–2033, `doi:10.1137/1.9781611976465.120`): if `𝒞` is a
graph family of bounded chain number and bounded twin-width and `𝒟` is a first-order transduction
of `𝒞`, then `𝒟` also has bounded chain number and bounded twin-width. -/
theorem bonnet_nesetril_foTransduction_preserves_stable_bounded_twinWidth
    {𝒞 𝒟 : GraphFamily} (htrans : IsFOTransductionOf 𝒟 𝒞)
    (hstable : ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G ∈ 𝒞.slice n → chainNumber G ≤ c)
    (htww : ∃ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G ∈ 𝒞.slice n → _root_.SimpleGraph.HasTwinWidthLe G d) :
    (∃ c' : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      H ∈ 𝒟.slice n → chainNumber H ≤ c') ∧
    (∃ d' : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      H ∈ 𝒟.slice n → _root_.SimpleGraph.HasTwinWidthLe H d') :=
  ⟨foTransduction_preserves_stable_of_bounded_twinWidth htrans hstable htww,
    foTransduction_preserves_bounded_twinWidth htrans htww⟩

/-- **Bonnet–Kim–Thomassé–Watrigant bounded twin-width of planar graphs**
(É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
*J. ACM* **69**:1 (2022), Article 3, Theorem 6.3, `doi:10.1145/3486655`): there exists a universal
constant `d : ℕ` such that every finite Wagner-planar simple graph has twin-width at most `d`. -/
theorem bonnet_planar_bounded_twinWidth :
    ∃ d : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      _root_.SimpleGraph.IsWagnerPlanar G → _root_.SimpleGraph.HasTwinWidthLe G d :=
  exists_twinWidth_bound_of_isWagnerPlanar

/-- **Gajarský–Pilipczuk–Toruńczyk quotient flip-and-star-forest decomposition of stable ordered
bipartite graphs of bounded convex twin-width**
(J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width", in *Proc. 37th
Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29, 2022, pp. 1–12,
Main Lemma, `doi:10.1145/3531130.3533345`): for all `k, d : ℕ` with `2 ≤ k`, there exist `r, q : ℕ`
such that every finite ordered bipartite graph `G : ColoredBipartiteGraph X Y` with
`G.quasiChainNumber ≤ k` and `G.HasConvexTwinWidthLe d` admits a convex division `D = (DX, DY)`,
sets `UX : Fin r → Set DX` and `UY : Fin r → Set DY`, and a `q`-flip `G'` of `G` such that in the
quotient graph `H := G'.quotientGraph DX DY`:
1. Every edge `(A, B)` of `H` belongs to `(UX i, UY i)` for some `i : Fin r`;
2. Each `H.induce (UX i) (UY i)` is a bipartite star forest; and
3. For every `i : Fin r` and every connected component (star) `S` of
   `(H.induce (UX i) (UY i)).toSimpleGraph`, the subgraph of `G` induced on the union of parts in
   `S` has quasi-chain number at most `k - 1`. -/
theorem gajarsky_pilipczuk_torunczyk_bipartite_flip_starForest_decomposition
    {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∃ r q : ℕ, ∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [LinearOrder X] [LinearOrder Y] (G : ColoredBipartiteGraph X Y),
      G.quasiChainNumber ≤ k → G.HasConvexTwinWidthLe d →
      ∃ (D : Finset (Finset X) × Finset (Finset Y))
        (UX : Fin r → Set D.1) (UY : Fin r → Set D.2)
        (G' : ColoredBipartiteGraph X Y),
        ColoredBipartiteGraph.IsConvexDivision D ∧
        ColoredBipartiteGraph.IsBipartiteQFlip q G G' ∧
        let H := G'.quotientGraph D.1 D.2
        (∀ (A : D.1) (B : D.2), H.Adj A B → ∃ i : Fin r, A ∈ UX i ∧ B ∈ UY i) ∧
        (∀ i : Fin r, (H.induce (UX i) (UY i)).IsBipartiteStarForest) ∧
        (∀ (i : Fin r) (S : (H.induce (UX i) (UY i)).toSimpleGraph.ConnectedComponent),
          (G.induce
            {x : X | ∃ A : UX i, Sum.inl A ∈ S.supp ∧ x ∈ A.1.1}
            {y : Y | ∃ B : UY i, Sum.inr B ∈ S.supp ∧ y ∈ B.1.1}).quasiChainNumber ≤ k - 1) :=
  bipartite_flip_starForest_decomposition hk d

/-! ### Stability of Planar Graphs and Flip-Decomposition Base Cases Under Standard Lean Axioms -/

/-- Any simple graph containing a chain of length `5` contains $K_{3,3}$ as a subgraph (and hence
as a minor), so it cannot be Wagner-planar. -/
theorem not_isWagnerPlanar_of_hasChainOfLength_five {V : Type*} {G : SimpleGraph V}
    (h : HasChainOfLength G 5) : ¬_root_.SimpleGraph.IsWagnerPlanar G := by
  intro hplan
  obtain ⟨a, b, hdisj, hadj⟩ := h
  let f : Fin 3 ⊕ Fin 3 → V := fun u ↦
    match u with
    | Sum.inl i => a ⟨i.1, by omega⟩
    | Sum.inr j => b ⟨j.1 + 2, by omega⟩
  have hf_inj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · have := a.injective heq
      exact congrArg Sum.inl (Fin.ext (Fin.mk.inj this))
    · exfalso
      exact Set.disjoint_left.mp hdisj ⟨⟨i₁.1, by omega⟩, rfl⟩ ⟨⟨j₂.1 + 2, by omega⟩, heq.symm⟩
    · exfalso
      exact Set.disjoint_left.mp hdisj ⟨⟨i₂.1, by omega⟩, rfl⟩ ⟨⟨j₁.1 + 2, by omega⟩, heq⟩
    · have := b.injective heq
      exact congrArg Sum.inr (Fin.ext (by have := Fin.mk.inj this; omega))
  have hminor : _root_.SimpleGraph.IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
    refine _root_.SimpleGraph.IsMinor.of_injective_of_adj hf_inj ?_
    rintro (i | j) (i' | j') hK
    · simp at hK
    · exact (hadj ⟨i.1, by omega⟩ ⟨j'.1 + 2, by omega⟩).mpr
        (by simp only [Fin.le_def]; omega)
    · exact ((hadj ⟨i'.1, by omega⟩ ⟨j.1 + 2, by omega⟩).mpr
        (by simp only [Fin.le_def]; omega)).symm
    · simp at hK
  exact hplan.not_isMinor_completeBipartiteGraph_fin3 hminor

/-- Every finite Wagner-planar simple graph has chain number at most `4`. -/
theorem chainNumber_le_four_of_isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hplan : _root_.SimpleGraph.IsWagnerPlanar G) : chainNumber G ≤ 4 := by
  by_contra hgt
  have h5 : HasChainOfLength G 5 :=
    (hasChainOfLength_chainNumber G).anti (by omega)
  exact not_isWagnerPlanar_of_hasChainOfLength_five h5 hplan

/-- Base case (`q = 0, r = 0`) of the quotient flip-and-star-forest decomposition on edgeless
bipartite graphs: zero flips leave the quotient edgeless, requiring zero star forests. -/
theorem edgeless_bipartite_zero_flip_starForest (X Y : Type*) (DX : Finset (Finset X))
    (DY : Finset (Finset Y)) :
    ∃ (G' : ColoredBipartiteGraph X Y) (UX : Fin 0 → Set DX) (UY : Fin 0 → Set DY),
      ColoredBipartiteGraph.IsBipartiteQFlip 0 ⟨∅⟩ G' ∧
      let H := G'.quotientGraph DX DY
      (∀ (A : DX) (B : DY), H.Adj A B → ∃ i : Fin 0, A ∈ UX i ∧ B ∈ UY i) ∧
      (∀ i : Fin 0, (H.induce (UX i) (UY i)).IsBipartiteStarForest) :=
  ⟨⟨∅⟩, Fin.elim0, Fin.elim0, rfl,
    fun _ _ ⟨_, _, _, _, h⟩ ↦ False.elim h, fun i ↦ i.elim0⟩

/-- Base case (`q = 1, r = 0`) of the quotient flip-and-star-forest decomposition on complete
bipartite graphs $K_{X, Y}$: one bipartite flip produces the edgeless quotient. -/
theorem complete_bipartite_one_flip_starForest (X Y : Type*) (DX : Finset (Finset X))
    (DY : Finset (Finset Y)) :
    ∃ (G' : ColoredBipartiteGraph X Y) (UX : Fin 0 → Set DX) (UY : Fin 0 → Set DY),
      ColoredBipartiteGraph.IsBipartiteQFlip 1 ⟨Set.univ⟩ G' ∧
      let H := G'.quotientGraph DX DY
      (∀ (A : DX) (B : DY), H.Adj A B → ∃ i : Fin 0, A ∈ UX i ∧ B ∈ UY i) ∧
      (∀ i : Fin 0, (H.induce (UX i) (UY i)).IsBipartiteStarForest) :=
  ⟨⟨∅⟩, Fin.elim0, Fin.elim0,
    ⟨⟨Set.univ⟩, rfl, ⟨Set.univ, Set.univ, fun _ _ ↦ by simp⟩⟩,
    fun _ _ ⟨_, _, _, _, h⟩ ↦ False.elim h, fun i ↦ i.elim0⟩

end PaperLib.SimpleGraph
