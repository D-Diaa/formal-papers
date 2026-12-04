module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.SimpleGraph.HereditarySpeed
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Colored Bipartite Graphs, Canonical Obstructions, and Chain Decompositions

This module develops *colored bipartite graphs* (`PaperLib.SimpleGraph.ColoredBipartiteGraph`) —
bipartite graphs equipped with an explicit bipartition `(X, Y)` — together with bipartite
complementation, one-sided and two-sided induced embeddings, colored bipartite graph families, the
canonical monogenic obstructions $S_{1,2,3}$, $P_7$, $F^*_{p,q}$, $F_{p,q}$, $T_p$, and $Z_{q,s}$,
and the $k$-chain decomposition of Lozin and Zamaraev (2017) under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.ColoredBipartiteGraph`: bipartite graphs with explicit parts `X` and `Y`
  and edge set `edges : Set (X × Y)`, together with `Adj`, `toSimpleGraph`, `bipCompl`, `swap`, and
  `induce`.
* `PaperLib.SimpleGraph.LeftInducedEmb`, `PaperLib.SimpleGraph.HasInducedBipartiteSubgraph`:
  part-fixing and part-preserving induced embeddings of colored bipartite graphs.
* `PaperLib.SimpleGraph.BipartiteGraphFamily`,
  `PaperLib.SimpleGraph.BipartiteGraphFamily.HasAtMostFactorialSpeed`: isomorphism-closed families
  of finite colored bipartite graphs and their factorial speed bound.
* `PaperLib.SimpleGraph.subdividedClawS123`, `PaperLib.SimpleGraph.bipartitePath7`,
  `PaperLib.SimpleGraph.doubleStarF`, `PaperLib.SimpleGraph.doubleStarFStar`,
  `PaperLib.SimpleGraph.twoStarsT`, `PaperLib.SimpleGraph.staircaseZ`: canonical colored bipartite
  obstruction graphs.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.HasSideChainDecomposition`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.HasKChainDecomposition`: $k$-chain decompositions of
  colored bipartite graphs.

## Main results

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.bipCompl_bipCompl`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.chainNumber_bipCompl_le_succ`: involution and chain
  stability of bipartite complementation.
* `PaperLib.SimpleGraph.hasChainOfLength_staircaseZ`: `staircaseZ q s` ($s \ge 1$) contains a chain
  of length `q`.
* `PaperLib.SimpleGraph.bipCompl_bipartitePath7_hasInduced`: the bipartite complement of $P_7$ is
  isomorphic as a colored bipartite graph to $P_7$.

## References

* V. E. Alekseev and V. V. Lozin, "Independent Sets in Hereditary Classes of Graphs",
  *Discrete Math.* (survey background).
* P. Allen, "Forbidden Induced Bipartite Subgraphs and Factorial Properties",
  *J. Graph Theory* **60**:3 (2009), 219–241, `doi:10.1002/jgt.20355`.
* V. V. Lozin and V. Zamaraev, "The Structure and the Number of $P_7$-Free Bipartite Graphs",
  *European J. Combin.* **65** (2017), 143–153, `doi:10.1016/j.ejc.2017.05.008`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

/-! ### 1. Colored Bipartite Graphs and Induced Subgraphs -/

/-- A *colored bipartite graph* with explicit vertex parts `X` and `Y` and edge set
`edges ⊆ X × Y`. -/
@[ext]
structure ColoredBipartiteGraph (X Y : Type*) where
  /-- Set of edges `(x, y) ∈ X × Y` between the left part `X` and right part `Y`. -/
  edges : Set (X × Y)

namespace ColoredBipartiteGraph

variable {X Y X' Y' : Type*}

/-- Adjacency between `x : X` and `y : Y` in a colored bipartite graph. -/
@[expose]
def Adj (G : ColoredBipartiteGraph X Y) (x : X) (y : Y) : Prop :=
  (x, y) ∈ G.edges

/-- Underlying uncolored `SimpleGraph (X ⊕ Y)` of a colored bipartite graph `G`. -/
@[expose]
def toSimpleGraph (G : ColoredBipartiteGraph X Y) : SimpleGraph (X ⊕ Y) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr y => G.Adj x y
    | Sum.inr y, Sum.inl x => G.Adj x y
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with x | y <;> rcases v with x' | y' <;> exact h⟩
  loopless := ⟨fun u ↦ by rcases u with x | y <;> simp⟩

/-- The *bipartite complement* $\overline{G}^{\mathrm{bip}}$ complementing edges across `X × Y`
while keeping both parts independent. -/
@[expose]
def bipCompl (G : ColoredBipartiteGraph X Y) : ColoredBipartiteGraph X Y where
  edges := G.edgesᶜ

/-- Bipartite complementation is an involution. -/
@[simp]
theorem bipCompl_bipCompl (G : ColoredBipartiteGraph X Y) : G.bipCompl.bipCompl = G := by
  ext p
  simp [bipCompl]

/-- Swap the left and right vertex parts of a colored bipartite graph. -/
@[expose]
def swap (G : ColoredBipartiteGraph X Y) : ColoredBipartiteGraph Y X where
  edges := Prod.swap ⁻¹' G.edges

/-- Induced colored bipartite subgraph on `A : Set X` and `B : Set Y`. -/
@[expose]
def induce (G : ColoredBipartiteGraph X Y) (A : Set X) (B : Set Y) :
    ColoredBipartiteGraph A B where
  edges := {p | (p.1.1, p.2.1) ∈ G.edges}

@[simp]
theorem adj_mk (E : Set (X × Y)) (x : X) (y : Y) :
    (ColoredBipartiteGraph.mk E).Adj x y ↔ (x, y) ∈ E := Iff.rfl

@[simp]
theorem toSimpleGraph_adj_inl_inl (G : ColoredBipartiteGraph X Y) (x x' : X) :
    ¬G.toSimpleGraph.Adj (Sum.inl x) (Sum.inl x') := not_false

@[simp]
theorem toSimpleGraph_adj_inl_inr (G : ColoredBipartiteGraph X Y) (x : X) (y : Y) :
    G.toSimpleGraph.Adj (Sum.inl x) (Sum.inr y) ↔ G.Adj x y := Iff.rfl

@[simp]
theorem toSimpleGraph_adj_inr_inl (G : ColoredBipartiteGraph X Y) (y : Y) (x : X) :
    G.toSimpleGraph.Adj (Sum.inr y) (Sum.inl x) ↔ G.Adj x y := Iff.rfl

@[simp]
theorem toSimpleGraph_adj_inr_inr (G : ColoredBipartiteGraph X Y) (y y' : Y) :
    ¬G.toSimpleGraph.Adj (Sum.inr y) (Sum.inr y') := not_false

@[simp]
theorem bipCompl_adj_iff (G : ColoredBipartiteGraph X Y) (x : X) (y : Y) :
    G.bipCompl.Adj x y ↔ ¬G.Adj x y := Iff.rfl

@[simp]
theorem swap_adj_iff (G : ColoredBipartiteGraph X Y) (y : Y) (x : X) :
    G.swap.Adj y x ↔ G.Adj x y := Iff.rfl

@[simp]
theorem induce_adj_iff (G : ColoredBipartiteGraph X Y) (A : Set X) (B : Set Y) (x : A) (y : B) :
    (G.induce A B).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Canonical induced `SimpleGraph` embedding of `(G.induce A B).toSimpleGraph` into
`G.toSimpleGraph`. -/
@[expose]
def induceToSimpleGraphEmb (G : ColoredBipartiteGraph X Y) (A : Set X) (B : Set Y) :
    (G.induce A B).toSimpleGraph ↪g G.toSimpleGraph where
  toFun := Sum.map Subtype.val Subtype.val
  inj' := by
    rintro (⟨x₁, _⟩ | ⟨y₁, _⟩) (⟨x₂, _⟩ | ⟨y₂, _⟩) heq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj heq))
    · cases heq
    · cases heq
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj heq))
  map_rel_iff' := by
    rintro (⟨x, _⟩ | ⟨y, _⟩) (⟨x', _⟩ | ⟨y', _⟩) <;> rfl

/-- `G` is a *biclique* if every `x : X` is adjacent to every `y : Y`. -/
@[expose]
def IsBiclique (G : ColoredBipartiteGraph X Y) : Prop :=
  ∀ (x : X) (y : Y), G.Adj x y

/-- `G` is a *co-biclique* if it has no edges. -/
@[expose]
def IsCoBiclique (G : ColoredBipartiteGraph X Y) : Prop :=
  ∀ (x : X) (y : Y), ¬G.Adj x y

/-- Left-to-right chain of length `k` in a colored bipartite graph `G`. -/
@[expose]
def HasBipChain (G : ColoredBipartiteGraph X Y) (k : ℕ) : Prop :=
  ∃ (a : Fin k ↪ X) (b : Fin k ↪ Y), ∀ i j : Fin k, G.Adj (a i) (b j) ↔ i ≤ j

/-- A colored bipartite graph has a chain of length `k` in `G.toSimpleGraph` if and only if it has
a left-to-right chain of length `k` in `G`! -/
theorem hasChainOfLength_toSimpleGraph_iff (G : ColoredBipartiteGraph X Y) (k : ℕ) :
    HasChainOfLength G.toSimpleGraph k ↔ G.HasBipChain k := by
  refine ⟨?_, fun ⟨a, b, hadj⟩ ↦ ?_⟩
  · rintro ⟨a, b, _, hadj⟩
    rcases eq_or_ne k 0 with rfl | hk_pos
    · exact ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, ⟨Fin.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩
    have hk0 : 0 < k := Nat.pos_of_ne_zero hk_pos
    have h0 : G.toSimpleGraph.Adj (a ⟨0, hk0⟩) (b ⟨0, hk0⟩) := (hadj _ _).mpr le_rfl
    cases ha0 : a ⟨0, hk0⟩ with
    | inl x₀ =>
      have hb_right : ∀ j : Fin k, ∃ y : Y, b j = Sum.inr y := by
        intro j
        have hj : G.toSimpleGraph.Adj (a ⟨0, hk0⟩) (b j) :=
          (hadj ⟨0, hk0⟩ j).mpr (Fin.mk_le_of_le_val (Nat.zero_le j.1))
        rw [ha0] at hj
        cases hbj : b j with
        | inl _ => rw [hbj] at hj; exact False.elim hj
        | inr y => exact ⟨y, rfl⟩
      have ha_left : ∀ i : Fin k, ∃ x : X, a i = Sum.inl x := by
        intro i
        obtain ⟨yi, hyi⟩ := hb_right i
        have hi : G.toSimpleGraph.Adj (a i) (b i) := (hadj i i).mpr le_rfl
        rw [hyi] at hi
        cases hai : a i with
        | inl x => exact ⟨x, rfl⟩
        | inr _ => rw [hai] at hi; exact False.elim hi
      choose axF haxF using ha_left
      choose byF hbyF using hb_right
      let ax : Fin k ↪ X :=
        { toFun := axF
          inj' := fun i j hij ↦ a.injective (by rw [haxF i, haxF j, hij]) }
      let by_ : Fin k ↪ Y :=
        { toFun := byF
          inj' := fun i j hij ↦ b.injective (by rw [hbyF i, hbyF j, hij]) }
      refine ⟨ax, by_, fun i j ↦ ?_⟩
      have h1 := hadj i j
      rw [haxF i, hbyF j] at h1
      exact h1
    | inr y₀ =>
      have hb_left : ∀ j : Fin k, ∃ x : X, b j = Sum.inl x := by
        intro j
        have hj : G.toSimpleGraph.Adj (a ⟨0, hk0⟩) (b j) :=
          (hadj ⟨0, hk0⟩ j).mpr (Fin.mk_le_of_le_val (Nat.zero_le j.1))
        rw [ha0] at hj
        cases hbj : b j with
        | inl x => exact ⟨x, rfl⟩
        | inr _ => rw [hbj] at hj; exact False.elim hj
      have ha_right : ∀ i : Fin k, ∃ y : Y, a i = Sum.inr y := by
        intro i
        obtain ⟨xi, hxi⟩ := hb_left i
        have hi : G.toSimpleGraph.Adj (a i) (b i) := (hadj i i).mpr le_rfl
        rw [hxi] at hi
        cases hai : a i with
        | inl _ => rw [hai] at hi; exact False.elim hi
        | inr y => exact ⟨y, rfl⟩
      let rev : Fin k ↪ Fin k :=
        { toFun := fun i ↦ ⟨k - 1 - i.1, by omega⟩
          inj' := fun i j hij ↦ Fin.ext (by
            have hval : k - 1 - i.1 = k - 1 - j.1 := congrArg Fin.val hij
            have := i.2; have := j.2; omega) }
      choose bxF hbxF using hb_left
      choose ayF hayF using ha_right
      let ax : Fin k ↪ X :=
        { toFun := fun i ↦ bxF (rev i)
          inj' := fun i j hij ↦ rev.injective (b.injective (by
            rw [hbxF (rev i), hbxF (rev j)]
            exact congrArg Sum.inl hij)) }
      let by_ : Fin k ↪ Y :=
        { toFun := fun j ↦ ayF (rev j)
          inj' := fun i j hij ↦ rev.injective (a.injective (by
            rw [hayF (rev i), hayF (rev j)]
            exact congrArg Sum.inr hij)) }
      refine ⟨ax, by_, fun i j ↦ ?_⟩
      have h1 := hadj (rev j) (rev i)
      rw [hayF (rev j), hbxF (rev i)] at h1
      change G.Adj (ax i) (by_ j) ↔ rev j ≤ rev i at h1
      rw [h1]
      change k - 1 - j.1 ≤ k - 1 - i.1 ↔ i.1 ≤ j.1
      have := i.2; have := j.2; omega
  · refine ⟨a.trans Function.Embedding.inl, b.trans Function.Embedding.inr, ?_, fun i j ↦ hadj i j⟩
    exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)

/-- Bipartite complementation changes `chainNumber G.toSimpleGraph` by at most `1`. -/
theorem chainNumber_bipCompl_le_succ [Finite X] [Finite Y] (G : ColoredBipartiteGraph X Y) :
    chainNumber G.bipCompl.toSimpleGraph ≤ chainNumber G.toSimpleGraph + 1 := by
  classical
  rw [chainNumber_le_iff]
  intro l hl
  rcases l with _ | k
  · exact Nat.zero_le _
  suffices HasChainOfLength G.toSimpleGraph k by
    exact Nat.succ_le_succ (le_chainNumber_iff.mpr this)
  rcases eq_or_ne k 0 with rfl | hk_pos
  · exact hasChainOfLength_zero _
  rw [hasChainOfLength_toSimpleGraph_iff] at hl ⊢
  obtain ⟨a, b, hadj⟩ := hl
  let rev : Fin k ↪ Fin k :=
    { toFun := fun i ↦ ⟨k - 1 - i.1, by omega⟩
      inj' := fun i j hij ↦ Fin.ext (by
        have hval : k - 1 - i.1 = k - 1 - j.1 := congrArg Fin.val hij
        have := i.2; have := j.2; omega) }
  refine ⟨rev.trans ((Fin.succEmb k).trans a), rev.trans (Fin.castSuccEmb.trans b),
    fun i j ↦ ?_⟩
  have h1 := hadj (Fin.succ (rev i)) (Fin.castSucc (rev j))
  change ¬G.Adj _ _ ↔ _ at h1
  have hrev_val : ∀ x : Fin k, (rev x).1 = k - 1 - x.1 := fun _ ↦ rfl
  have hle_iff : ¬(Fin.succ (rev i) ≤ Fin.castSucc (rev j)) ↔ i ≤ j := by
    simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, hrev_val]
    have := i.2; have := j.2; omega
  exact (not_iff_comm.mp h1).symm.trans hle_iff

end ColoredBipartiteGraph

/-- A *left-aligned (one-sided) induced embedding* from `H : ColoredBipartiteGraph X' Y'` to
`G : ColoredBipartiteGraph X Y` preserving the ordered bipartition `(X' → X, Y' → Y)`. -/
structure LeftInducedEmb {X' Y' X Y : Type*} (H : ColoredBipartiteGraph X' Y')
    (G : ColoredBipartiteGraph X Y) where
  /-- Injective map on left vertices. -/
  mapLeft : X' ↪ X
  /-- Injective map on right vertices. -/
  mapRight : Y' ↪ Y
  /-- Exact preservation of cross-part adjacency. -/
  map_adj_iff : ∀ (x : X') (y : Y'), H.Adj x y ↔ G.Adj (mapLeft x) (mapRight y)

/-- Two-sided *induced colored bipartite subgraph* relation $H \sqsubset G$: `H` embeds into `G`
either preserving parts or swapping parts. -/
@[expose]
def HasInducedBipartiteSubgraph {X' Y' X Y : Type*} (H : ColoredBipartiteGraph X' Y')
    (G : ColoredBipartiteGraph X Y) : Prop :=
  Nonempty (LeftInducedEmb H G) ∨ Nonempty (LeftInducedEmb H G.swap)

/-- Every `LeftInducedEmb H G` induces a `SimpleGraph` embedding
`H.toSimpleGraph ↪g G.toSimpleGraph`. -/
@[expose]
def LeftInducedEmb.toSimpleGraphEmb {X' Y' X Y : Type*} {H : ColoredBipartiteGraph X' Y'}
    {G : ColoredBipartiteGraph X Y} (f : LeftInducedEmb H G) :
    H.toSimpleGraph ↪g G.toSimpleGraph where
  toFun := Sum.map f.mapLeft f.mapRight
  inj' := Sum.map_injective.mpr ⟨f.mapLeft.injective, f.mapRight.injective⟩
  map_rel_iff' := by
    rintro (x | y) (x' | y')
    · simp [ColoredBipartiteGraph.toSimpleGraph]
    · exact (f.map_adj_iff x y').symm
    · exact (f.map_adj_iff x' y).symm
    · simp [ColoredBipartiteGraph.toSimpleGraph]

/-- Isomorphism of colored bipartite graphs (allowing part swap). -/
@[expose]
def IsColoredBipartiteIso {X' Y' X Y : Type*} (H : ColoredBipartiteGraph X' Y')
    (G : ColoredBipartiteGraph X Y) : Prop :=
  (∃ (ex : X' ≃ X) (ey : Y' ≃ Y), ∀ x y, H.Adj x y ↔ G.Adj (ex x) (ey y)) ∨
  (∃ (ex : X' ≃ Y) (ey : Y' ≃ X), ∀ x y, H.Adj x y ↔ G.Adj (ey y) (ex x))

/-- An isomorphism-closed family of finite colored bipartite graphs. -/
@[ext]
structure BipartiteGraphFamily where
  /-- Slice of colored bipartite graphs on `Fin m` and `Fin n`. -/
  slice : ∀ m n : ℕ, Set (ColoredBipartiteGraph (Fin m) (Fin n))
  /-- Closure under colored bipartite isomorphism (including part swap). -/
  iso_closed : ∀ ⦃m₁ n₁ m₂ n₂ : ℕ⦄ {H : ColoredBipartiteGraph (Fin m₁) (Fin n₁)}
    {G : ColoredBipartiteGraph (Fin m₂) (Fin n₂)},
    IsColoredBipartiteIso H G → (H ∈ slice m₁ n₁ ↔ G ∈ slice m₂ n₂)

namespace BipartiteGraphFamily

/-- Universe-polymorphic membership of `G : ColoredBipartiteGraph X Y` in `ℱ`. -/
@[expose]
def Mem (ℱ : BipartiteGraphFamily) {X Y : Type*} (G : ColoredBipartiteGraph X Y) : Prop :=
  ∃ (m n : ℕ) (H : ColoredBipartiteGraph (Fin m) (Fin n)),
    H ∈ ℱ.slice m n ∧ IsColoredBipartiteIso G H

/-- `ℱ` is *hereditary* if it is closed under induced colored bipartite subgraphs. -/
@[expose]
def IsHereditary (ℱ : BipartiteGraphFamily) : Prop :=
  ∀ ⦃m' n' m n : ℕ⦄ {H : ColoredBipartiteGraph (Fin m') (Fin n')}
    {G : ColoredBipartiteGraph (Fin m) (Fin n)},
    HasInducedBipartiteSubgraph H G → G ∈ ℱ.slice m n → H ∈ ℱ.slice m' n'

/-- Total count of labeled colored bipartite graphs in `ℱ` on `m` left and `n` right vertices. -/
@[expose]
noncomputable def sliceCard (ℱ : BipartiteGraphFamily) (m n : ℕ) : ℕ :=
  Nat.card (ℱ.slice m n)

/-- Two bipartite graph families with equivalent `(m, n)`-slices have equal `sliceCard m n`. -/
theorem sliceCard_eq_of_equiv {ℱ₁ ℱ₂ : BipartiteGraphFamily} {m n : ℕ}
    (e : ℱ₁.slice m n ≃ ℱ₂.slice m n) :
    ℱ₁.sliceCard m n = ℱ₂.sliceCard m n :=
  Nat.card_congr e

/-- `ℱ` has *at most factorial speed* if the number of colored bipartite graphs on `(m, n)`
vertices is at most `2 ^ (C * (m + n) * log₂(m + n + 2) + C)` for some constant `C`. -/
@[expose]
def HasAtMostFactorialSpeed (ℱ : BipartiteGraphFamily) : Prop :=
  ∃ C : ℕ, ∀ m n : ℕ, ℱ.sliceCard m n ≤ 2 ^ (C * (m + n) * Nat.log 2 (m + n + 2) + C)

end BipartiteGraphFamily

/-- The hereditary family of all finite `H`-free colored bipartite graphs. -/
@[expose]
def hFreeBipartiteFamily {A B : Type*} (H : ColoredBipartiteGraph A B) : BipartiteGraphFamily where
  slice _ _ := {G | ¬HasInducedBipartiteSubgraph H G}
  iso_closed := by
    intro m₁ n₁ m₂ n₂ G₁ G₂ hiso
    let tr {U₁ V₁ U₂ V₂ : Type} {K₁ : ColoredBipartiteGraph U₁ V₁}
        {K₂ : ColoredBipartiteGraph U₂ V₂} (hi : IsColoredBipartiteIso K₁ K₂)
        (hemb : HasInducedBipartiteSubgraph H K₁) : HasInducedBipartiteSubgraph H K₂ := by
      rcases hi with ⟨ex, ey, hiff⟩ | ⟨ex, ey, hiff⟩
      · rcases hemb with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        · exact Or.inl ⟨⟨f.mapLeft.trans ex.toEmbedding, f.mapRight.trans ey.toEmbedding,
            fun a b ↦ (f.map_adj_iff a b).trans (hiff _ _)⟩⟩
        · exact Or.inr ⟨⟨f.mapLeft.trans ey.toEmbedding, f.mapRight.trans ex.toEmbedding,
            fun a b ↦ (f.map_adj_iff a b).trans (hiff _ _)⟩⟩
      · rcases hemb with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        · exact Or.inr ⟨⟨f.mapLeft.trans ex.toEmbedding, f.mapRight.trans ey.toEmbedding,
            fun a b ↦ (f.map_adj_iff a b).trans (hiff _ _)⟩⟩
        · exact Or.inl ⟨⟨f.mapLeft.trans ey.toEmbedding, f.mapRight.trans ex.toEmbedding,
            fun a b ↦ (f.map_adj_iff a b).trans (hiff _ _)⟩⟩
    have hiso_symm : IsColoredBipartiteIso G₂ G₁ := by
      rcases hiso with ⟨ex, ey, hiff⟩ | ⟨ex, ey, hiff⟩
      · exact Or.inl ⟨ex.symm, ey.symm, fun x y ↦ by
          simpa using (hiff (ex.symm x) (ey.symm y)).symm⟩
      · exact Or.inr ⟨ey.symm, ex.symm, fun x y ↦ by
          simpa using (hiff (ex.symm y) (ey.symm x)).symm⟩
    exact ⟨fun (h1 : ¬HasInducedBipartiteSubgraph H G₁) h2 ↦
        h1 (tr (K₁ := G₂) (K₂ := G₁) hiso_symm h2),
      fun (h2 : ¬HasInducedBipartiteSubgraph H G₂) h1 ↦
        h2 (tr (K₁ := G₁) (K₂ := G₂) hiso h1)⟩

/-! ### 2. Canonical Monogenic Obstructions and Staircase Graphs -/

/-- The subdivided claw $S_{1,2,3}$ as a colored bipartite graph on `Fin 3` and `Fin 4`. -/
@[expose]
def subdividedClawS123 : ColoredBipartiteGraph (Fin 3) (Fin 4) where
  edges := {(0, 0), (0, 1), (1, 1), (0, 2), (2, 2), (2, 3)}

/-- Adjacency characterization for `subdividedClawS123`. -/
theorem subdividedClawS123_adj_iff (x : Fin 3) (y : Fin 4) :
    subdividedClawS123.Adj x y ↔
      (x, y) ∈ ({(0, 0), (0, 1), (1, 1), (0, 2), (2, 2), (2, 3)} : Set (Fin 3 × Fin 4)) :=
  Iff.rfl

/-- The 7-vertex path $P_7$ as a colored bipartite graph on `Fin 4` and `Fin 3`. -/
@[expose]
def bipartitePath7 : ColoredBipartiteGraph (Fin 4) (Fin 3) where
  edges := {p | p.1.1 = p.2.1 ∨ p.1.1 = p.2.1 + 1}

/-- Adjacency characterization for `bipartitePath7`. -/
theorem bipartitePath7_adj_iff (x : Fin 4) (y : Fin 3) :
    bipartitePath7.Adj x y ↔ x.1 = y.1 ∨ x.1 = y.1 + 1 :=
  Iff.rfl

/-- The double-star-with-bridge $F_{p,q}$ on `Fin 2` and `Fin (p + q + 1)`. -/
@[expose]
def doubleStarF (p q : ℕ) : ColoredBipartiteGraph (Fin 2) (Fin (p + q + 1)) where
  edges := {uv |
    (uv.1 = 0 ∧ (uv.2.1 < p ∨ uv.2.1 = p + q)) ∨
    (uv.1 = 1 ∧ (p ≤ uv.2.1 ∧ uv.2.1 < p + q ∨ uv.2.1 = p + q))}

/-- The augmented double-star $F^*_{p,q}$ ($F_{p,q}$ plus one isolated right vertex) on `Fin 2` and
`Fin (p + q + 2)`. -/
@[expose]
def doubleStarFStar (p q : ℕ) : ColoredBipartiteGraph (Fin 2) (Fin (p + q + 2)) where
  edges := {uv |
    (uv.1 = 0 ∧ (uv.2.1 < p ∨ uv.2.1 = p + q)) ∨
    (uv.1 = 1 ∧ (p ≤ uv.2.1 ∧ uv.2.1 < p + q ∨ uv.2.1 = p + q))}

/-- Disjoint union of two stars $T_p = 2 K_{1,p}$ on `Fin 2` and `Fin (2 * p)`. -/
@[expose]
def twoStarsT (p : ℕ) : ColoredBipartiteGraph (Fin 2) (Fin (2 * p)) where
  edges := {uv | (uv.1 = 0 ∧ uv.2.1 < p) ∨ (uv.1 = 1 ∧ p ≤ uv.2.1)}

/-- Adjacency characterization of `doubleStarF p q`. -/
theorem doubleStarF_adj_iff (p q : ℕ) (u : Fin 2) (v : Fin (p + q + 1)) :
    (doubleStarF p q).Adj u v ↔
      (u = 0 ∧ (v.1 < p ∨ v.1 = p + q)) ∨
      (u = 1 ∧ (p ≤ v.1 ∧ v.1 < p + q ∨ v.1 = p + q)) := Iff.rfl

/-- Adjacency characterization of `doubleStarFStar p q`. -/
theorem doubleStarFStar_adj_iff (p q : ℕ) (u : Fin 2) (v : Fin (p + q + 2)) :
    (doubleStarFStar p q).Adj u v ↔
      (u = 0 ∧ (v.1 < p ∨ v.1 = p + q)) ∨
      (u = 1 ∧ (p ≤ v.1 ∧ v.1 < p + q ∨ v.1 = p + q)) := Iff.rfl

/-- Adjacency characterization of `twoStarsT p`. -/
theorem twoStarsT_adj_iff (p : ℕ) (u : Fin 2) (v : Fin (2 * p)) :
    (twoStarsT p).Adj u v ↔ (u = 0 ∧ v.1 < p) ∨ (u = 1 ∧ p ≤ v.1) := Iff.rfl

/-- The staircase bipartite graph $Z_{q,s}$ obtained by blowing up each right vertex of
$H^{\circ\circ}_q$ into `s` twins. -/
@[expose]
def staircaseZ (q s : ℕ) : ColoredBipartiteGraph (Fin q) (Fin q × Fin s) where
  edges := {uv | uv.2.1 ≤ uv.1}

/-- When `1 ≤ s`, `staircaseZ q s` contains a chain of length `q`. -/
theorem hasChainOfLength_staircaseZ (q : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    HasChainOfLength (staircaseZ q s).toSimpleGraph q := by
  rw [ColoredBipartiteGraph.hasChainOfLength_toSimpleGraph_iff]
  let rev : Fin q ↪ Fin q :=
    { toFun := fun i ↦ ⟨q - 1 - i.1, by omega⟩
      inj' := fun i j hij ↦ Fin.ext (by
        have hval : q - 1 - i.1 = q - 1 - j.1 := congrArg Fin.val hij
        have := i.2; have := j.2; omega) }
  refine ⟨rev, { toFun := fun j ↦ (rev j, ⟨0, hs⟩)
                 inj' := fun i j hij ↦ rev.injective (congrArg Prod.fst hij) }, fun i j ↦ ?_⟩
  change q - 1 - j.1 ≤ q - 1 - i.1 ↔ i.1 ≤ j.1
  have := i.2; have := j.2; omega

/-- The bipartite complement of `bipartitePath7` embeds `bipartitePath7` (in fact is isomorphic to
`bipartitePath7`). -/
theorem bipCompl_bipartitePath7_iso :
    IsColoredBipartiteIso bipartitePath7 bipartitePath7.bipCompl := by
  -- Explicit permutation on `Fin 4` and `Fin 3` sending `P_7` (`x0-y0-x1-y1-x2-y2-x3`) to a `P_7`
  -- inside `bipCompl(P_7)`: `x2 - y0 - x3 - y1 - x0 - y2 - x1`!
  let ex : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 3, 0, 1]
      invFun := ![2, 3, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let ey : Fin 3 ≃ Fin 3 := Equiv.refl (Fin 3)
  refine Or.inl ⟨ex, ey, fun x y ↦ ?_⟩
  change (x.1 = y.1 ∨ x.1 = y.1 + 1) ↔ ¬((ex x).1 = (ey y).1 ∨ (ex x).1 = (ey y).1 + 1)
  fin_cases x <;> fin_cases y <;> decide

/-! ### 3. Lozin–Zamaraev $k$-Chain Decompositions -/

namespace ColoredBipartiteGraph

/-- Left-oriented $k$-chain decomposition of `G : ColoredBipartiteGraph X Y` (`k ≥ 1`), partitioning
`X` into `A 0 .. A (k-1), C 0 .. C (k-1)` and `Y` into `B 0 .. B (k-1), D 0 .. D (k-1)`. -/
@[expose]
def HasSideChainDecomposition {X Y : Type*} (G : ColoredBipartiteGraph X Y) (k : ℕ) : Prop :=
  ∃ (A C : Fin k → Set X) (B D : Fin k → Set Y),
    -- Partition of `X` into pairwise disjoint sets `A i` and `C i`
    (∀ x : X, (∃ i, x ∈ A i) ∨ (∃ i, x ∈ C i)) ∧
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
    (∀ i j, Disjoint (A i) (C j)) ∧
    -- Partition of `Y` into pairwise disjoint sets `B i` and `D i`
    (∀ y : Y, (∃ i, y ∈ B i) ∨ (∃ i, y ∈ D i)) ∧
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
    (∀ i j, Disjoint (B i) (D j)) ∧
    -- Bullet 1: non-emptiness
    (∀ i : Fin k, i.1 + 1 < k → (A i).Nonempty ∧ (B i).Nonempty ∧ (C i).Nonempty ∧
      (D i).Nonempty) ∧
    (∀ i : Fin k, i.1 + 1 = k → (A i).Nonempty ∨ (B i).Nonempty ∨ (C i).Nonempty ∨
      (D i).Nonempty) ∧
    -- Bullet 2: every vertex in `B i` / `D i` has a neighbor in `A i` / `C i`
    (∀ (i : Fin k) (y : Y), y ∈ B i → ∃ x ∈ A i, G.Adj x y) ∧
    (∀ (i : Fin k) (y : Y), y ∈ D i → ∃ x ∈ C i, G.Adj x y) ∧
    -- Bullet 3: for `1 ≤ i < k - 1` (0-indexed: `0 < i.1` and `i.1 + 1 < k`), non-neighbor in `i-1`
    (∀ (i prev : Fin k), prev.1 + 1 = i.1 → i.1 + 1 < k →
      (∀ x ∈ A i, ∃ y ∈ B prev, ¬G.Adj x y) ∧
      (∀ x ∈ C i, ∃ y ∈ D prev, ¬G.Adj x y)) ∧
    -- Bullet 4: `A i` vs `B j` and `C i` vs `D j`
    (∀ (i j : Fin k), i < j → (∀ x ∈ A i, ∀ y ∈ B j, ¬G.Adj x y) ∧
      (∀ x ∈ C i, ∀ y ∈ D j, ¬G.Adj x y)) ∧
    (∀ (i j : Fin k), j.1 + 1 < i.1 → (∀ x ∈ A i, ∀ y ∈ B j, G.Adj x y) ∧
      (∀ x ∈ C i, ∀ y ∈ D j, G.Adj x y)) ∧
    -- Bullet 5: cross-chains `A i` vs `D j` and `C i` vs `B j`
    (∀ (i j : Fin k), j < i → (∀ x ∈ A i, ∀ y ∈ D j, G.Adj x y) ∧
      (∀ x ∈ C i, ∀ y ∈ B j, G.Adj x y)) ∧
    (∀ (i j : Fin k), i ≤ j → (∀ x ∈ A i, ∀ y ∈ D j, ¬G.Adj x y) ∧
      (∀ x ∈ C i, ∀ y ∈ B j, ¬G.Adj x y))

/-- Two-sided $k$-chain decomposition of `G`: either `G` or `G.swap` admits a side chain
decomposition. -/
@[expose]
def HasKChainDecomposition {X Y : Type*} (G : ColoredBipartiteGraph X Y) (k : ℕ) : Prop :=
  G.HasSideChainDecomposition k ∨ G.swap.HasSideChainDecomposition k

end ColoredBipartiteGraph

end PaperLib.SimpleGraph
