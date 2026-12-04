module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.GraphMinor.NearEmbedding
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.BlockDecomp
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Menger Set-to-Set Duality and Block-Cut Tree Decompositions

This module develops two foundational structural tools on canonical `SimpleGraph` carriers:

1. **Menger's set-to-set separation and linkage duality (`SimpleGraph.IsXYSeparation`,
   `SimpleGraph.HasXYLinkage`, `SimpleGraph.minXYSepOrder`, `SimpleGraph.maxXYLinkageSize`,
   `SimpleGraph.menger_minXYSepOrder_eq_maxXYLinkageSize`)**: vertex separations between two sets
   `X, Y ⊆ V`, pairwise vertex-disjoint `X`-`Y` paths internally disjoint from `X ∪ Y`, weak and
   strong set-to-set Menger duality on finite graphs, attainment of equal separator order and
   linkage size, and concrete witnesses on `cycleGraph 4` and `pathGraph 3`.
2. **Block-cut tree decompositions (`SimpleGraph.blockCutBag`,
   `SimpleGraph.isTreeDecomposition_blockCutGraph_of_finite`, `SimpleGraph.rootedBlockCutGraph`,
   `SimpleGraph.rootedBlockCutBag`, `SimpleGraph.isTreeDecomposition_rootedBlockCutGraph`,
   `SimpleGraph.hasAdhesionLe_one_rootedBlockCutGraph`,
   `SimpleGraph.existsUnique_rootedBlockCutBag_eq_block`,
   `SimpleGraph.blockIntersectionGraph`)**: adhesion-`≤ 1` tree decompositions on `G.blockCutGraph`
   for connected finite graphs, root-adjoined adhesion-`≤ 1` tree decompositions for arbitrary
   (possibly disconnected) finite graphs containing every block as a unique bag, and a triangle
   obstruction showing that the naive block-intersection graph on $K_{1,3}$ is not acyclic.

## Main declarations

* `SimpleGraph.IsXYSeparation`, `SimpleGraph.isXYSeparation_def`,
  `SimpleGraph.isXYSeparation_iff`, `SimpleGraph.IsXYSeparation.symm`,
  `SimpleGraph.IsXYSeparation.exists_mem_inter_of_walk`,
  `SimpleGraph.exists_isXYSeparation_of_forall_walk`.
* `SimpleGraph.HasXYLinkage`, `SimpleGraph.hasXYLinkage_def`, `SimpleGraph.hasXYLinkage_iff`,
  `SimpleGraph.HasXYLinkage.zero`, `SimpleGraph.HasXYLinkage.mono`,
  `SimpleGraph.HasXYLinkage.symm`, `SimpleGraph.HasXYLinkage.card_le_inter_ncard`.
* `SimpleGraph.minXYSepOrder`, `SimpleGraph.minXYSepOrder_def`,
  `SimpleGraph.exists_isXYSeparation_minXYSepOrder`, `SimpleGraph.minXYSepOrder_le_iff`,
  `SimpleGraph.maxXYLinkageSize`, `SimpleGraph.maxXYLinkageSize_def`,
  `SimpleGraph.hasXYLinkage_maxXYLinkageSize`, `SimpleGraph.le_maxXYLinkageSize_iff`,
  `SimpleGraph.menger_minXYSepOrder_eq_maxXYLinkageSize`,
  `SimpleGraph.exists_isXYSeparation_and_hasXYLinkage_eq`.
* `SimpleGraph.blockCutBag_def`, `SimpleGraph.blockCutBag_apply`,
  `SimpleGraph.isTreeDecomposition_blockCutGraph_of_finite`,
  `SimpleGraph.hasAdhesionLe_blockCutGraph`.
* `SimpleGraph.componentBlockCutRep`, `SimpleGraph.rootedBlockCutGraph`,
  `SimpleGraph.rootedBlockCutBag`, `SimpleGraph.isTree_rootedBlockCutGraph`,
  `SimpleGraph.isTreeDecomposition_rootedBlockCutGraph`,
  `SimpleGraph.hasAdhesionLe_one_rootedBlockCutGraph`,
  `SimpleGraph.existsUnique_rootedBlockCutBag_eq_block`,
  `SimpleGraph.exists_isTreeDecomposition_hasAdhesionLe_one_blockVertex`.
* `SimpleGraph.blockIntersectionGraph`, `SimpleGraph.blockIntersectionGraph_def`,
  `SimpleGraph.blockIntersectionGraph_adj`,
  `SimpleGraph.exists_isCycle_blockIntersectionGraph_star3`,
  `SimpleGraph.not_isAcyclic_blockIntersectionGraph_star3`,
  `SimpleGraph.not_isTree_blockIntersectionGraph_star3`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Part A: Menger's Set-to-Set Separation and Linkage Duality -/

section MengerSetToSet

universe u
variable {V : Type u}

/-- `(A, B)` is an *`X`-`Y`-separation* of `G` if `(A, B)` is a separation of `G` with `X ⊆ A`
and `Y ⊆ B`. -/
def IsXYSeparation (G : SimpleGraph V) (X Y A B : Set V) : Prop :=
  G.IsSeparation A B ∧ X ⊆ A ∧ Y ⊆ B

/-- Definitional expansion of `SimpleGraph.IsXYSeparation`. -/
lemma isXYSeparation_def (G : SimpleGraph V) (X Y A B : Set V) :
    G.IsXYSeparation X Y A B = (G.IsSeparation A B ∧ X ⊆ A ∧ Y ⊆ B) :=
  rfl

/-- Unfolding characterization of `SimpleGraph.IsXYSeparation`. -/
@[simp, grind =]
lemma isXYSeparation_iff {G : SimpleGraph V} {X Y A B : Set V} :
    G.IsXYSeparation X Y A B ↔ G.IsSeparation A B ∧ X ⊆ A ∧ Y ⊆ B :=
  Iff.rfl

/-- Underlying graph separation of an `X`-`Y`-separation. -/
theorem IsXYSeparation.isSeparation {G : SimpleGraph V} {X Y A B : Set V}
    (h : G.IsXYSeparation X Y A B) : G.IsSeparation A B :=
  h.1

/-- Left side containment `X ⊆ A` of an `X`-`Y`-separation. -/
theorem IsXYSeparation.subset_left {G : SimpleGraph V} {X Y A B : Set V}
    (h : G.IsXYSeparation X Y A B) : X ⊆ A :=
  h.2.1

/-- Right side containment `Y ⊆ B` of an `X`-`Y`-separation. -/
theorem IsXYSeparation.subset_right {G : SimpleGraph V} {X Y A B : Set V}
    (h : G.IsXYSeparation X Y A B) : Y ⊆ B :=
  h.2.2

/-- Symmetry of `SimpleGraph.IsXYSeparation`: swapping `(X, Y)` and `(A, B)`. -/
theorem IsXYSeparation.symm {G : SimpleGraph V} {X Y A B : Set V}
    (h : G.IsXYSeparation X Y A B) : G.IsXYSeparation Y X B A :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Every walk from `X` to `Y` meets the separator `A ∩ B` of any `X`-`Y`-separation `(A, B)`. -/
theorem IsXYSeparation.exists_mem_inter_of_walk {G : SimpleGraph V} {X Y A B : Set V}
    (h : G.IsXYSeparation X Y A B) {x y : V} (hx : x ∈ X) (hy : y ∈ Y) (p : G.Walk x y) :
    ∃ z ∈ p.support, z ∈ A ∩ B :=
  h.1.exists_mem_inter_of_walk (h.2.1 hx) (h.2.2 hy) p

/-- The trivial `X`-`Y`-separation `(Set.univ, Y)` with separator `Y`. -/
theorem isXYSeparation_univ_left (G : SimpleGraph V) (X Y : Set V) :
    G.IsXYSeparation X Y Set.univ Y :=
  ⟨⟨Set.univ_union Y, fun _ _ _ hv ↦ (hv.2 trivial).elim⟩, Set.subset_univ X, Set.Subset.rfl⟩

/-- The trivial `X`-`Y`-separation `(X, Set.univ)` with separator `X`. -/
theorem isXYSeparation_univ_right (G : SimpleGraph V) (X Y : Set V) :
    G.IsXYSeparation X Y X Set.univ :=
  ⟨⟨Set.union_univ X, fun _ hu _ _ ↦ (hu.2 trivial).elim⟩, Set.Subset.rfl, Set.subset_univ Y⟩

/-- Every vertex cut `S` meeting all walks from `X` to `Y` induces an `X`-`Y`-separation `(A, B)`
whose separator `A ∩ B` equals `S`. -/
theorem exists_isXYSeparation_of_forall_walk (G : SimpleGraph V) (X Y S : Set V)
    (hS : ∀ x ∈ X, ∀ y ∈ Y, ∀ p : G.Walk x y, ∃ z ∈ p.support, z ∈ S) :
    ∃ A B : Set V, G.IsXYSeparation X Y A B ∧ A ∩ B = S := by
  let R : Set V := {v : V | ∃ x ∈ X, ∃ p : G.Walk x v, ∀ z ∈ p.support, z ∉ S}
  refine ⟨R ∪ S, Rᶜ, ⟨⟨?_, fun u hu v hv hadj ↦ ?_⟩, fun x hx ↦ ?_, fun y hy hyR ↦ ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hvR : v ∈ R
    · exact Or.inl (Or.inl hvR)
    · exact Or.inr hvR
  · have huR : u ∈ R := not_not.mp hu.2
    have hvR : v ∉ R := hv.1
    have hvS : v ∉ S := fun hvs ↦ hv.2 (Or.inr hvs)
    rcases huR with ⟨x, hxX, p, hp⟩
    refine hvR ⟨x, hxX, p.concat hadj, fun z hz ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hp z hz
    · exact hvS
  · by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · exact Or.inl ⟨x, hx, .nil, fun z hz ↦ (Walk.mem_support_nil_iff.mp hz) ▸ hxS⟩
  · rcases hyR with ⟨x, hxX, p, hp⟩
    obtain ⟨z, hzp, hzS⟩ := hS x hxX y hy p
    exact hp z hzp hzS
  · ext v
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    refine ⟨fun ⟨hvRS, hvR⟩ ↦ hvRS.resolve_left hvR, fun hvS ↦ ⟨Or.inr hvS, ?_⟩⟩
    rintro ⟨x, _, p, hp⟩
    exact hp v p.end_mem_support hvS

/-- `G` *admits an `X`-`Y`-linkage of size `k`* (`G.HasXYLinkage X Y k`) if there exist `k`
pairwise vertex-disjoint simple paths in `G` from `X` to `Y` whose internal vertices lie outside
`X ∪ Y`. -/
def HasXYLinkage (G : SimpleGraph V) (X Y : Set V) (k : ℕ) : Prop :=
  ∃ (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)),
    (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (P i).IsPath) ∧
    (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) ∧
    Pairwise fun i j ↦ (P i).support.Disjoint (P j).support

/-- Definitional expansion of `SimpleGraph.HasXYLinkage`. -/
lemma hasXYLinkage_def (G : SimpleGraph V) (X Y : Set V) (k : ℕ) :
    G.HasXYLinkage X Y k =
      ∃ (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)),
        (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) ∧
        Pairwise fun i j ↦ (P i).support.Disjoint (P j).support :=
  rfl

/-- Unfolding characterization of `SimpleGraph.HasXYLinkage`. -/
@[simp, grind =]
lemma hasXYLinkage_iff {G : SimpleGraph V} {X Y : Set V} {k : ℕ} :
    G.HasXYLinkage X Y k ↔
      ∃ (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)),
        (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ X ∧ v ∉ Y) ∧
        Pairwise fun i j ↦ (P i).support.Disjoint (P j).support :=
  Iff.rfl

/-- Every graph admits an empty `X`-`Y`-linkage of size `0`. -/
theorem HasXYLinkage.zero (G : SimpleGraph V) (X Y : Set V) : G.HasXYLinkage X Y 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Downward monotonicity of `SimpleGraph.HasXYLinkage` in the linkage size. -/
theorem HasXYLinkage.mono {G : SimpleGraph V} {X Y : Set V} {k m : ℕ} (hkm : k ≤ m)
    (h : G.HasXYLinkage X Y m) : G.HasXYLinkage X Y k := by
  rcases h with ⟨a, b, P, ha, hb, hP, hint, hdisj⟩
  let ι : Fin k → Fin m := Fin.castLE hkm
  have hι : Function.Injective ι := Fin.castLE_injective hkm
  exact ⟨a ∘ ι, b ∘ ι, fun i ↦ P (ι i), fun i ↦ ha (ι i), fun i ↦ hb (ι i),
    fun i ↦ hP (ι i), fun i ↦ hint (ι i), fun _ _ hij ↦ hdisj (hι.ne hij)⟩

/-- Reversing paths gives symmetry `G.HasXYLinkage X Y k → G.HasXYLinkage Y X k`. -/
theorem HasXYLinkage.symm {G : SimpleGraph V} {X Y : Set V} {k : ℕ}
    (h : G.HasXYLinkage X Y k) : G.HasXYLinkage Y X k := by
  rcases h with ⟨a, b, P, ha, hb, hP, hint, hdisj⟩
  refine ⟨b, a, fun i ↦ (P i).reverse, hb, ha, fun i ↦ (hP i).reverse, fun i v hv hvb hva ↦ ?_,
    fun i j hij ↦ ?_⟩
  · rw [Walk.support_reverse, List.mem_reverse] at hv
    exact (hint i v hv hva hvb).symm
  · intro v hvi hvj
    rw [Walk.support_reverse, List.mem_reverse] at hvi hvj
    exact hdisj hij hvi hvj

/-- Weak duality: the size `k` of any `X`-`Y`-linkage is at most `(A ∩ B).ncard` for any
`X`-`Y`-separation `(A, B)` with finite separator. -/
theorem HasXYLinkage.card_le_inter_ncard {G : SimpleGraph V} {X Y A B : Set V} {k : ℕ}
    (hsep : G.IsXYSeparation X Y A B) (hfin : (A ∩ B).Finite)
    (hlink : G.HasXYLinkage X Y k) : k ≤ (A ∩ B).ncard := by
  classical
  rcases hlink with ⟨a, b, P, ha, hb, _, _, hdisj⟩
  have hex : ∀ i : Fin k, ∃ z : V, z ∈ (P i).support ∧ z ∈ A ∩ B :=
    fun i ↦ hsep.exists_mem_inter_of_walk (ha i) (hb i) (P i)
  let pick : Fin k → V := fun i ↦ (hex i).choose
  have hinj : Function.Injective pick := by
    intro i j hij
    by_contra hne
    have hi : pick j ∈ (P i).support := hij ▸ (hex i).choose_spec.1
    exact List.disjoint_left.mp (hdisj hne) hi (hex j).choose_spec.1
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)), pick i ∈ hfin.toFinset :=
    fun i _ ↦ hfin.mem_toFinset.mpr (hex i).choose_spec.2
  have hcard : (Finset.univ : Finset (Fin k)).card ≤ hfin.toFinset.card :=
    Finset.card_le_card_of_injOn pick hmaps (fun i _ j _ h ↦ hinj h)
  simpa [Set.ncard_eq_toFinset_card _ hfin] using hcard

/-- The minimum order `(A ∩ B).ncard` of an `X`-`Y`-separation `(A, B)` in a finite graph `G`. -/
noncomputable def minXYSepOrder [Finite V] (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  let _ := ‹Finite V›
  sInf {k : ℕ | ∃ A B : Set V, G.IsXYSeparation X Y A B ∧ (A ∩ B).ncard = k}

/-- Definitional expansion of `SimpleGraph.minXYSepOrder`. -/
lemma minXYSepOrder_def [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    G.minXYSepOrder X Y =
      sInf {k : ℕ | ∃ A B : Set V, G.IsXYSeparation X Y A B ∧ (A ∩ B).ncard = k} :=
  rfl

/-- Every finite graph admits an `X`-`Y`-separation attaining `G.minXYSepOrder X Y`. -/
theorem exists_isXYSeparation_minXYSepOrder [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    ∃ A B : Set V, G.IsXYSeparation X Y A B ∧ (A ∩ B).ncard = G.minXYSepOrder X Y :=
  Nat.sInf_mem (s := {k : ℕ | ∃ A B : Set V, G.IsXYSeparation X Y A B ∧ (A ∩ B).ncard = k})
    ⟨(Set.univ ∩ Y).ncard, Set.univ, Y, G.isXYSeparation_univ_left X Y, rfl⟩

/-- Any `X`-`Y`-separation `(A, B)` bounds `G.minXYSepOrder X Y ≤ (A ∩ B).ncard`. -/
theorem minXYSepOrder_le_of_isXYSeparation [Finite V] {G : SimpleGraph V} {X Y A B : Set V}
    (h : G.IsXYSeparation X Y A B) : G.minXYSepOrder X Y ≤ (A ∩ B).ncard :=
  Nat.sInf_le ⟨A, B, h, rfl⟩

/-- Upper bound characterization of `SimpleGraph.minXYSepOrder`. -/
@[simp, grind =]
theorem minXYSepOrder_le_iff [Finite V] {G : SimpleGraph V} {X Y : Set V} {k : ℕ} :
    G.minXYSepOrder X Y ≤ k ↔
      ∃ A B : Set V, G.IsXYSeparation X Y A B ∧ (A ∩ B).ncard ≤ k := by
  refine ⟨fun hk ↦ ?_, fun ⟨A, B, hsep, hle⟩ ↦ (minXYSepOrder_le_of_isXYSeparation hsep).trans hle⟩
  obtain ⟨A, B, hsep, heq⟩ := G.exists_isXYSeparation_minXYSepOrder X Y
  exact ⟨A, B, hsep, heq ▸ hk⟩

/-- Symmetry of `SimpleGraph.minXYSepOrder`. -/
theorem minXYSepOrder_symm [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    G.minXYSepOrder X Y = G.minXYSepOrder Y X := by
  refine le_antisymm ?_ ?_ <;>
  · rw [minXYSepOrder_le_iff]
    obtain ⟨A, B, hsep, heq⟩ := G.exists_isXYSeparation_minXYSepOrder _ _
    exact ⟨B, A, hsep.symm, by rw [Set.inter_comm, heq]⟩

/-- The maximum size of an `X`-`Y`-linkage in a finite graph `G`. -/
noncomputable def maxXYLinkageSize [Finite V] (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  let _ := ‹Finite V›
  sSup {k : ℕ | G.HasXYLinkage X Y k}

/-- Definitional expansion of `SimpleGraph.maxXYLinkageSize`. -/
lemma maxXYLinkageSize_def [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    G.maxXYLinkageSize X Y = sSup {k : ℕ | G.HasXYLinkage X Y k} :=
  rfl

/-- On a finite vertex type, the set of achievable `X`-`Y`-linkage sizes is bounded above. -/
theorem bddAbove_hasXYLinkage [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    BddAbove {k : ℕ | G.HasXYLinkage X Y k} := by
  refine ⟨(Set.univ ∩ Y).ncard, fun k hk ↦ ?_⟩
  exact hk.card_le_inter_ncard (G.isXYSeparation_univ_left X Y) (Set.toFinite _)

/-- Every finite graph attains an `X`-`Y`-linkage of size `G.maxXYLinkageSize X Y`. -/
theorem hasXYLinkage_maxXYLinkageSize [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    G.HasXYLinkage X Y (G.maxXYLinkageSize X Y) :=
  Nat.sSup_mem ⟨0, HasXYLinkage.zero G X Y⟩ (G.bddAbove_hasXYLinkage X Y)

/-- Any `X`-`Y`-linkage of size `k` witnesses `k ≤ G.maxXYLinkageSize X Y`. -/
theorem le_maxXYLinkageSize [Finite V] {G : SimpleGraph V} {X Y : Set V} {k : ℕ}
    (h : G.HasXYLinkage X Y k) : k ≤ G.maxXYLinkageSize X Y :=
  le_csSup (G.bddAbove_hasXYLinkage X Y) h

/-- Upper bound criterion for `SimpleGraph.maxXYLinkageSize`. -/
theorem maxXYLinkageSize_le [Finite V] {G : SimpleGraph V} {X Y : Set V} {n : ℕ}
    (h : ∀ k, G.HasXYLinkage X Y k → k ≤ n) : G.maxXYLinkageSize X Y ≤ n :=
  csSup_le ⟨0, HasXYLinkage.zero G X Y⟩ h

/-- Characterization of `k ≤ G.maxXYLinkageSize X Y` via `HasXYLinkage`. -/
@[simp, grind =]
theorem le_maxXYLinkageSize_iff [Finite V] (G : SimpleGraph V) (X Y : Set V) (k : ℕ) :
    k ≤ G.maxXYLinkageSize X Y ↔ G.HasXYLinkage X Y k :=
  ⟨fun hk ↦ (G.hasXYLinkage_maxXYLinkageSize X Y).mono hk, fun h ↦ G.le_maxXYLinkageSize h⟩

/-- Symmetry of `SimpleGraph.maxXYLinkageSize`. -/
theorem maxXYLinkageSize_symm [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    G.maxXYLinkageSize X Y = G.maxXYLinkageSize Y X := by
  refine le_antisymm ?_ ?_ <;>
  · rw [le_maxXYLinkageSize_iff]
    exact (G.hasXYLinkage_maxXYLinkageSize _ _).symm

/-- **Menger's Set-to-Set Theorem**: on any finite simple graph `G` and vertex subsets `X, Y`,
the minimum order of an `X`-`Y`-separation equals the maximum size of an `X`-`Y`-linkage. -/
theorem menger_minXYSepOrder_eq_maxXYLinkageSize [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    G.minXYSepOrder X Y = G.maxXYLinkageSize X Y := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨k, a, b, P, S, ha, hb, hP, hint, hdisj, hS, hk⟩ :=
      G.exists_paths_setSeparator_card_eq X.toFinset Y.toFinset
    have hlink : G.HasXYLinkage X Y k := by
      refine ⟨a, b, P, fun i ↦ Set.mem_toFinset.mp (ha i), fun i ↦ Set.mem_toFinset.mp (hb i),
        hP, fun i v hv hva hvb ↦ ?_, hdisj⟩
      simpa only [Set.mem_toFinset] using hint i v hv hva hvb
    have hcut : ∀ x ∈ X, ∀ y ∈ Y, ∀ p : G.Walk x y, ∃ z ∈ p.support, z ∈ (S : Set V) := by
      intro x hx y hy p
      obtain ⟨z, hzp, hzS⟩ := hS x (Set.mem_toFinset.mpr hx) y (Set.mem_toFinset.mpr hy) p
      exact ⟨z, hzp, Finset.mem_coe.mpr hzS⟩
    obtain ⟨A, B, hsep, hAB⟩ := G.exists_isXYSeparation_of_forall_walk X Y (S : Set V) hcut
    have hcard_eq : (A ∩ B).ncard = k := by
      rw [hAB, Set.ncard_coe_finset, hk]
    calc
      G.minXYSepOrder X Y ≤ (A ∩ B).ncard := minXYSepOrder_le_of_isXYSeparation hsep
      _ = k := hcard_eq
      _ ≤ G.maxXYLinkageSize X Y := G.le_maxXYLinkageSize hlink
  · obtain ⟨A, B, hsep, hAB⟩ := G.exists_isXYSeparation_minXYSepOrder X Y
    have hlink := G.hasXYLinkage_maxXYLinkageSize X Y
    rcases hlink with ⟨a, b, P, ha, hb, _, _, hdisj⟩
    let S : Finset V := (A ∩ B).toFinset
    have hS : ∀ u ∈ X.toFinset, ∀ v ∈ Y.toFinset, ∀ p : G.Walk u v, ∃ z ∈ p.support, z ∈ S := by
      intro u hu v hv p
      obtain ⟨z, hzp, hzAB⟩ :=
        hsep.exists_mem_inter_of_walk (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv) p
      exact ⟨z, hzp, Set.mem_toFinset.mpr hzAB⟩
    have hle := card_le_card_of_forall_exists_mem_support (G := G)
      (A := X.toFinset) (B := Y.toFinset)
      (fun i ↦ Set.mem_toFinset.mpr (ha i)) (fun i ↦ Set.mem_toFinset.mpr (hb i)) hdisj hS
    have hcard : S.card = G.minXYSepOrder X Y := by
      dsimp only [S]
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, hAB]
    rw [Fintype.card_fin] at hle
    exact hle.trans_eq hcard

/-- Attainment of Menger's set-to-set duality: there exists an `X`-`Y`-separation `(A, B)` and
an `X`-`Y`-linkage of size `(A ∩ B).ncard`. -/
theorem exists_isXYSeparation_and_hasXYLinkage_eq [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    ∃ A B : Set V, G.IsXYSeparation X Y A B ∧ G.HasXYLinkage X Y (A ∩ B).ncard := by
  obtain ⟨A, B, hsep, hAB⟩ := G.exists_isXYSeparation_minXYSepOrder X Y
  refine ⟨A, B, hsep, ?_⟩
  rw [hAB, G.menger_minXYSepOrder_eq_maxXYLinkageSize]
  exact G.hasXYLinkage_maxXYLinkageSize X Y

end MengerSetToSet

section MengerWitnesses

/-- Positive Menger linkage witness on `cycleGraph 4`: `{0, 1}` and `{2, 3}` are joined by `2`
disjoint paths (`1 → 2` and `0 → 3`). -/
theorem hasXYLinkage_cycleGraph_four_two :
    (cycleGraph 4).HasXYLinkage ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) 2 := by
  have h12 : (cycleGraph 4).Adj 1 2 := (cycleGraph_adj (n := 2)).mpr (by decide)
  have h03 : (cycleGraph 4).Adj 0 3 := (cycleGraph_adj (n := 2)).mpr (by decide)
  let a : Fin 2 → Fin 4 := ![1, 0]
  let b : Fin 2 → Fin 4 := ![2, 3]
  let P : ∀ i : Fin 2, (cycleGraph 4).Walk (a i) (b i)
    | 0 => Walk.cons h12 .nil
    | 1 => Walk.cons h03 .nil
  refine ⟨a, b, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [a]
  · intro i
    fin_cases i <;> simp [b]
  · intro i
    fin_cases i
    · exact Walk.IsPath.cons .nil (by decide)
    · exact Walk.IsPath.cons .nil (by decide)
  · intro i v hv hva hvb
    fin_cases i
    · change v ∈ (Walk.cons h12 .nil).support at hv
      rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact absurd rfl hva
      · exact absurd rfl hvb
    · change v ∈ (Walk.cons h03 .nil).support at hv
      rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact absurd rfl hva
      · exact absurd rfl hvb
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · intro x hx hy
      change x ∈ (Walk.cons h12 .nil).support at hx
      change x ∈ (Walk.cons h03 .nil).support at hy
      rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact absurd h (by decide)
    · intro x hx hy
      change x ∈ (Walk.cons h03 .nil).support at hx
      change x ∈ (Walk.cons h12 .nil).support at hy
      rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact absurd h (by decide)
    · exact absurd rfl hij

/-- Negative Menger linkage witness on `cycleGraph 4`: there is no `{0, 1}`-`{2, 3}`-linkage of
size `3`. -/
theorem not_hasXYLinkage_cycleGraph_four_three :
    ¬ (cycleGraph 4).HasXYLinkage ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) 3 := by
  intro hlink
  have hsep := (cycleGraph 4).isXYSeparation_univ_left
    ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4))
  have hle := hlink.card_le_inter_ncard hsep (Set.toFinite _)
  have hcard : (Set.univ ∩ ({2, 3} : Set (Fin 4))).ncard = 2 := by
    rw [Set.univ_inter]
    simp
  omega

/-- Exact Menger separation order on `cycleGraph 4` between `{0, 1}` and `{2, 3}`. -/
theorem minXYSepOrder_cycleGraph_four :
    (cycleGraph 4).minXYSepOrder ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) = 2 := by
  rw [menger_minXYSepOrder_eq_maxXYLinkageSize]
  have h2 : 2 ≤ (cycleGraph 4).maxXYLinkageSize ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) :=
    le_maxXYLinkageSize hasXYLinkage_cycleGraph_four_two
  have h3 : ¬ 3 ≤ (cycleGraph 4).maxXYLinkageSize ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) :=
    fun h ↦ not_hasXYLinkage_cycleGraph_four_three ((le_maxXYLinkageSize_iff _ _ _ _).mp h)
  omega

/-- Exact Menger linkage size on `cycleGraph 4` between `{0, 1}` and `{2, 3}`. -/
theorem maxXYLinkageSize_cycleGraph_four :
    (cycleGraph 4).maxXYLinkageSize ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) = 2 :=
  (menger_minXYSepOrder_eq_maxXYLinkageSize _ _ _).symm.trans
    minXYSepOrder_cycleGraph_four

/-- Positive Menger separation witness on `pathGraph 3`: `({0, 1}, {1, 2})` separates `{0}` from
`{2}` with separator `{1}`. -/
theorem isXYSeparation_pathGraph_three :
    (pathGraph 3).IsXYSeparation ({0} : Set (Fin 3)) ({2} : Set (Fin 3))
      ({0, 1} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) := by
  refine ⟨⟨?_, fun u hu v hv hadj ↦ ?_⟩, ?_, ?_⟩
  · ext x
    fin_cases x <;> simp
  · have hu0 : u = 0 := by
      rcases hu with ⟨huA, huB⟩
      fin_cases u <;> simp_all
    have hv2 : v = 2 := by
      rcases hv with ⟨hvA, hvB⟩
      fin_cases v <;> simp_all
    subst hu0 hv2
    rw [pathGraph_adj] at hadj
    omega
  · exact Set.singleton_subset_iff.mpr (by simp)
  · exact Set.singleton_subset_iff.mpr (by simp)

/-- Positive Menger linkage witness on `pathGraph 3`: path `0 → 1 → 2` links `{0}` to `{2}`. -/
theorem hasXYLinkage_pathGraph_three_one :
    (pathGraph 3).HasXYLinkage ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) 1 := by
  have h01 : (pathGraph 3).Adj 0 1 := (pathGraph_adj (n := 3) (u := 0) (v := 1)).mpr (by decide)
  have h12 : (pathGraph 3).Adj 1 2 := (pathGraph_adj (n := 3) (u := 1) (v := 2)).mpr (by decide)
  let p : (pathGraph 3).Walk 0 2 := Walk.cons h01 (Walk.cons h12 .nil)
  have hp : p.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp)) (by simp)
  refine ⟨fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ p, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ hp,
    fun _ v hv hv0 hv2 ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact absurd rfl hv0
  · decide
  · exact absurd rfl hv2

/-- Negative Menger linkage witness on `pathGraph 3`: there is no `{0}`-`{2}`-linkage of size `2`.
-/
theorem not_hasXYLinkage_pathGraph_three_two :
    ¬ (pathGraph 3).HasXYLinkage ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) 2 := by
  intro hlink
  have hle := hlink.card_le_inter_ncard isXYSeparation_pathGraph_three (Set.toFinite _)
  have hinter : ({0, 1} : Set (Fin 3)) ∩ ({1, 2} : Set (Fin 3)) = {1} := by
    ext x
    fin_cases x <;> simp
  rw [hinter, Set.ncard_singleton] at hle
  omega

/-- Exact Menger separation order on `pathGraph 3` between `{0}` and `{2}`. -/
theorem minXYSepOrder_pathGraph_three :
    (pathGraph 3).minXYSepOrder ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) = 1 := by
  rw [menger_minXYSepOrder_eq_maxXYLinkageSize]
  have h1 : 1 ≤ (pathGraph 3).maxXYLinkageSize ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) :=
    le_maxXYLinkageSize hasXYLinkage_pathGraph_three_one
  have h2 : ¬ 2 ≤ (pathGraph 3).maxXYLinkageSize ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) :=
    fun h ↦ not_hasXYLinkage_pathGraph_three_two ((le_maxXYLinkageSize_iff _ _ _ _).mp h)
  omega

/-- Exact Menger linkage size on `pathGraph 3` between `{0}` and `{2}`. -/
theorem maxXYLinkageSize_pathGraph_three :
    (pathGraph 3).maxXYLinkageSize ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) = 1 :=
  (menger_minXYSepOrder_eq_maxXYLinkageSize _ _ _).symm.trans
    minXYSepOrder_pathGraph_three

end MengerWitnesses

/-! ### Part B: Block-Cut Tree Decompositions and Block-Intersection Obstruction -/

section BlockCutTreeDecomposition

universe u
variable {V : Type u}

/-- Definitional expansion of `SimpleGraph.blockCutBag`. -/
lemma blockCutBag_def (G : SimpleGraph V) :
    G.blockCutBag = fun x : G.BlockCutVertex ↦
      match x with
      | .inl B => (B : Set V)
      | .inr v => {(v : V)} := by
  ext x
  cases x <;> rfl

/-- Evaluation of `SimpleGraph.blockCutBag` on any vertex of `G.blockCutGraph`. -/
@[simp, grind =]
lemma blockCutBag_apply (G : SimpleGraph V) (x : G.BlockCutVertex) :
    G.blockCutBag x =
      match x with
      | .inl B => (B : Set V)
      | .inr v => {(v : V)} := by
  cases x <;> rfl

private lemma preconnected_blockCutGraph_fiber (G : SimpleGraph V) (v : V) :
    (G.blockCutGraph.induce {z : G.BlockCutVertex | v ∈ G.blockCutBag z}).Preconnected := by
  intro a b
  by_cases hv : G.IsCutVertex v
  · let c : G.CutVertex := ⟨v, hv⟩
    let vc : {z : G.BlockCutVertex // v ∈ G.blockCutBag z} := ⟨.inr c, Set.mem_singleton v⟩
    have hto : ∀ z : {z : G.BlockCutVertex // v ∈ G.blockCutBag z},
        (G.blockCutGraph.induce {z | v ∈ G.blockCutBag z}).Reachable z vc := by
      rintro ⟨B | w, hz⟩
      · exact Adj.reachable ((G.blockCutGraph_adj_block_cutVertex B c).2 hz)
      · have hw : w = c := Subtype.ext (Set.mem_singleton_iff.mp hz).symm
        have hzeq : (⟨.inr w, hz⟩ : {z : G.BlockCutVertex // v ∈ G.blockCutBag z}) = vc :=
          Subtype.ext (congrArg Sum.inr hw)
        rw [hzeq]
    exact (hto a).trans (hto b).symm
  · have huniq : a = b := by
      rcases a with ⟨B | w, ha⟩ <;> rcases b with ⟨C | z, hb⟩
      · by_cases hBC : (B : Set V) = C
        · exact Subtype.ext (congrArg Sum.inl (Subtype.ext hBC))
        · exact (hv (B.2.isCutVertex_of_ne C.2 hBC ha hb)).elim
      · exact (hv ((Set.mem_singleton_iff.mp hb).symm ▸ z.2)).elim
      · exact (hv ((Set.mem_singleton_iff.mp ha).symm ▸ w.2)).elim
      · exact (hv ((Set.mem_singleton_iff.mp ha).symm ▸ w.2)).elim
    rw [huniq]

/-- On a finite connected simple graph `G`, `(G.blockCutGraph, G.blockCutBag)` is a tree
decomposition of `G` (proved via `TauCeti`'s `blockCutGraph_isTree_iff`). -/
theorem isTreeDecomposition_blockCutGraph_of_finite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.IsTreeDecomposition G.blockCutGraph G.blockCutBag := by
  refine ⟨G.blockCutGraph_isTree_iff.mpr hconn, ?_, ?_,
    fun v ↦ preconnected_blockCutGraph_fiber G v⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨B, hB, hvB⟩ := G.exists_isBlock_mem v
    exact ⟨.inl ⟨B, hB⟩, hvB⟩
  · intro u v hadj
    obtain ⟨B, hB, huvB⟩ := hadj.exists_isBlock_superset_pair
    exact ⟨.inl ⟨B, hB⟩, huvB (by simp), huvB (by simp)⟩

/-- On any finite simple graph `G`, `(G.blockCutGraph, G.blockCutBag)` has adhesion at most `1`. -/
theorem hasAdhesionLe_blockCutGraph (G : SimpleGraph V) :
    HasAdhesionLe G.blockCutGraph G.blockCutBag 1 :=
  G.hasAdhesionLe_one_blockCutGraph

/-- Canonical choice of one block-cut vertex per connected component of a finite graph `G`. -/
noncomputable def componentBlockCutRep [Finite V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) : G.BlockCutVertex :=
  (G.blockCutComponentEquiv.symm C).out

/-- `G.componentBlockCutRep C` belongs to the component `C`. -/
theorem blockCutVertexComponent_componentBlockCutRep [Finite V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    G.blockCutVertexComponent (G.componentBlockCutRep C) = C := by
  rw [← G.blockCutComponentEquiv_connectedComponentMk, componentBlockCutRep]
  exact congrArg G.blockCutComponentEquiv (Quot.out_eq (G.blockCutComponentEquiv.symm C)) |>.trans
    (Equiv.apply_symm_apply G.blockCutComponentEquiv C)

/-- The *rooted block-cut graph* `G.rootedBlockCutGraph` of a finite graph `G`, obtained from
`G.blockCutGraph` by adjoining a root vertex `.inl ()` adjacent to one representative block-cut
vertex `G.componentBlockCutRep C` per connected component `C` of `G`. -/
noncomputable def rootedBlockCutGraph [Finite V] (G : SimpleGraph V) :
    SimpleGraph (Unit ⊕ G.BlockCutVertex) where
  Adj u v :=
    match u, v with
    | .inl (), .inr x => ∃ C : G.ConnectedComponent, G.componentBlockCutRep C = x
    | .inr x, .inl () => ∃ C : G.ConnectedComponent, G.componentBlockCutRep C = x
    | .inr x, .inr y => G.blockCutGraph.Adj x y
    | .inl (), .inl () => False
  symm := ⟨by rintro (_ | x) (_ | y) <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by rintro (_ | x) <;> simp⟩

/-- Definitional expansion of `SimpleGraph.rootedBlockCutGraph`. -/
lemma rootedBlockCutGraph_def [Finite V] (G : SimpleGraph V) :
    G.rootedBlockCutGraph =
      { Adj := fun u v ↦
          match u, v with
          | .inl (), .inr x => ∃ C : G.ConnectedComponent, G.componentBlockCutRep C = x
          | .inr x, .inl () => ∃ C : G.ConnectedComponent, G.componentBlockCutRep C = x
          | .inr x, .inr y => G.blockCutGraph.Adj x y
          | .inl (), .inl () => False
        symm := G.rootedBlockCutGraph.symm
        loopless := G.rootedBlockCutGraph.loopless } :=
  rfl

/-- Adjacency between the root `.inl ()` and `.inr x` in `G.rootedBlockCutGraph`. -/
@[simp, grind =]
lemma rootedBlockCutGraph_adj_inl_inr [Finite V] (G : SimpleGraph V) (x : G.BlockCutVertex) :
    G.rootedBlockCutGraph.Adj (.inl ()) (.inr x) ↔
      ∃ C : G.ConnectedComponent, G.componentBlockCutRep C = x :=
  Iff.rfl

/-- Adjacency between `.inr x` and the root `.inl ()` in `G.rootedBlockCutGraph`. -/
@[simp, grind =]
lemma rootedBlockCutGraph_adj_inr_inl [Finite V] (G : SimpleGraph V) (x : G.BlockCutVertex) :
    G.rootedBlockCutGraph.Adj (.inr x) (.inl ()) ↔
      ∃ C : G.ConnectedComponent, G.componentBlockCutRep C = x :=
  Iff.rfl

/-- Adjacency between two block-cut vertices in `G.rootedBlockCutGraph`. -/
@[simp, grind =]
lemma rootedBlockCutGraph_adj_inr_inr [Finite V] (G : SimpleGraph V) (x y : G.BlockCutVertex) :
    G.rootedBlockCutGraph.Adj (.inr x) (.inr y) ↔ G.blockCutGraph.Adj x y :=
  Iff.rfl

/-- The root `.inl ()` is not adjacent to itself in `G.rootedBlockCutGraph`. -/
lemma not_rootedBlockCutGraph_adj_inl_inl [Finite V] (G : SimpleGraph V) :
    ¬ G.rootedBlockCutGraph.Adj (.inl ()) (.inl ()) :=
  id

/-- The bag family `G.rootedBlockCutBag` assigns `∅` to the root `.inl ()` and `G.blockCutBag x`
to each block-cut vertex `.inr x`. -/
def rootedBlockCutBag (G : SimpleGraph V) : Unit ⊕ G.BlockCutVertex → Set V
  | .inl () => ∅
  | .inr x => G.blockCutBag x

/-- Definitional expansion of `SimpleGraph.rootedBlockCutBag`. -/
lemma rootedBlockCutBag_def (G : SimpleGraph V) :
    G.rootedBlockCutBag = fun t : Unit ⊕ G.BlockCutVertex ↦
      match t with
      | .inl () => ∅
      | .inr x => G.blockCutBag x := by
  ext t
  rcases t with _ | x <;> rfl

/-- The root bag of `G.rootedBlockCutBag` is `∅`. -/
@[simp, grind =]
lemma rootedBlockCutBag_inl (G : SimpleGraph V) :
    G.rootedBlockCutBag (.inl ()) = ∅ :=
  rfl

/-- On block-cut vertices, `G.rootedBlockCutBag` coincides with `G.blockCutBag`. -/
@[simp, grind =]
lemma rootedBlockCutBag_inr (G : SimpleGraph V) (x : G.BlockCutVertex) :
    G.rootedBlockCutBag (.inr x) = G.blockCutBag x :=
  rfl

private lemma exists_walk_blockCutGraph_of_notMem_support [Finite V] (G : SimpleGraph V)
    {u v : Unit ⊕ G.BlockCutVertex} (r : G.rootedBlockCutGraph.Walk u v) :
    ∀ {a b : G.BlockCutVertex}, u = .inr a → v = .inr b →
      (.inl () : Unit ⊕ G.BlockCutVertex) ∉ r.support → G.blockCutGraph.Reachable a b := by
  induction r with
  | nil =>
    intro a b ha hb _
    cases ha.symm.trans hb
    exact .refl a
  | @cons u z v hadj r' ih =>
    intro a b ha hb hmem
    subst ha
    rcases z with _ | c
    · exact (hmem (List.mem_cons_of_mem _ r'.start_mem_support)).elim
    · have hadj' : G.blockCutGraph.Adj a c := hadj
      exact hadj'.reachable.trans (ih rfl hb fun h ↦ hmem (List.mem_cons_of_mem _ h))

private lemma reachable_deleteEdges_blockCutGraph_of_notMem [Finite V] (G : SimpleGraph V)
    (x y : G.BlockCutVertex) {u v : Unit ⊕ G.BlockCutVertex} (r : G.rootedBlockCutGraph.Walk u v) :
    ∀ {a b : G.BlockCutVertex}, u = .inr a → v = .inr b →
      (.inl () : Unit ⊕ G.BlockCutVertex) ∉ r.support →
      s((.inr x : Unit ⊕ G.BlockCutVertex), .inr y) ∉ r.edges →
      (G.blockCutGraph.deleteEdges {s(x, y)}).Reachable a b := by
  induction r with
  | nil =>
    intro a b ha hb _ _
    cases ha.symm.trans hb
    exact .refl a
  | @cons u z v hadj r' ih =>
    intro a b ha hb hmem hedge
    subst ha
    rcases z with _ | c
    · exact (hmem (List.mem_cons_of_mem _ r'.start_mem_support)).elim
    · have hmem' : (.inl () : Unit ⊕ G.BlockCutVertex) ∉ r'.support :=
        fun h ↦ hmem (List.mem_cons_of_mem _ h)
      have hedge' : s((.inr x : Unit ⊕ G.BlockCutVertex), .inr y) ∉ r'.edges :=
        fun h ↦ hedge (List.mem_cons_of_mem _ h)
      have hadj_del : (G.blockCutGraph.deleteEdges {s(x, y)}).Adj a c := by
        rw [deleteEdges_adj]
        refine ⟨hadj, fun h ↦ hedge ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact hadj_del.reachable.trans (ih rfl hb hmem' hedge')

private lemma exists_reachable_deleteEdges_rep_of_mem [Finite V] (G : SimpleGraph V)
    (x y : G.BlockCutVertex) {u v : Unit ⊕ G.BlockCutVertex} (r : G.rootedBlockCutGraph.Walk u v) :
    ∀ {a b : G.BlockCutVertex}, u = .inr a → v = .inr b →
      (.inl () : Unit ⊕ G.BlockCutVertex) ∈ r.support →
      s((.inr x : Unit ⊕ G.BlockCutVertex), .inr y) ∉ r.edges →
      ∃ C : G.ConnectedComponent,
        (G.blockCutGraph.deleteEdges {s(x, y)}).Reachable a (G.componentBlockCutRep C) := by
  induction r with
  | nil =>
    intro a b ha hb hmem _
    subst ha
    simp at hmem
  | @cons u z v hadj r' ih =>
    intro a b ha hb hmem hedge
    subst ha
    rcases z with _ | c
    · obtain ⟨C, rfl⟩ := hadj
      exact ⟨C, .refl _⟩
    · have hmem' : (.inl () : Unit ⊕ G.BlockCutVertex) ∈ r'.support := by
        simpa using hmem
      have hedge' : s((.inr x : Unit ⊕ G.BlockCutVertex), .inr y) ∉ r'.edges :=
        fun h ↦ hedge (List.mem_cons_of_mem _ h)
      obtain ⟨C, hreach⟩ := ih rfl hb hmem' hedge'
      have hadj_del : (G.blockCutGraph.deleteEdges {s(x, y)}).Adj a c := by
        rw [deleteEdges_adj]
        refine ⟨hadj, fun h ↦ hedge ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact ⟨C, hadj_del.reachable.trans hreach⟩

/-- For every finite simple graph `G` (possibly disconnected or empty), `G.rootedBlockCutGraph`
is a tree. -/
theorem isTree_rootedBlockCutGraph [Finite V] (G : SimpleGraph V) :
    G.rootedBlockCutGraph.IsTree := by
  classical
  refine ⟨(connected_iff _).mpr ⟨?_, ⟨.inl ()⟩⟩, ?_⟩
  · suffices hroot : ∀ z : Unit ⊕ G.BlockCutVertex, G.rootedBlockCutGraph.Reachable (.inl ()) z from
      fun u v ↦ (hroot u).symm.trans (hroot v)
    rintro (_ | x)
    · exact .refl _
    · let C : G.ConnectedComponent := G.blockCutVertexComponent x
      have hreach : G.blockCutGraph.Reachable (G.componentBlockCutRep C) x :=
        G.blockCutGraph_reachable_iff.mpr (G.blockCutVertexComponent_componentBlockCutRep C)
      let φ : G.blockCutGraph →g G.rootedBlockCutGraph :=
        { toFun := Sum.inr, map_rel' := fun h ↦ h }
      have hadj : G.rootedBlockCutGraph.Adj (.inl ()) (.inr (G.componentBlockCutRep C)) :=
        ⟨C, rfl⟩
      exact hadj.reachable.trans (hreach.map φ)
  · rw [isAcyclic_iff_forall_adj_isBridge]
    intro u v hadj
    rw [isBridge_iff_forall_walk_mem_edges]
    intro p
    by_contra hp
    have hq_edges : s(u, v) ∉ p.bypass.edges := fun h ↦ hp (p.edges_bypass_subset_edges h)
    have hq_path : p.bypass.IsPath := p.bypass_isPath
    rcases u with ⟨⟩ | x <;> rcases v with ⟨⟩ | y
    · exact hadj
    · obtain ⟨C, hCx⟩ := hadj
      obtain ⟨q, _, hq_p, hq_e⟩ :
          ∃ q : G.rootedBlockCutGraph.Walk (.inl ()) (.inr y),
            p.bypass = q ∧ q.IsPath ∧ s((.inl () : Unit ⊕ G.BlockCutVertex), .inr y) ∉ q.edges :=
        ⟨p.bypass, rfl, hq_path, hq_edges⟩
      cases q with
      | @cons _ z _ hadj1 q' =>
        rcases z with ⟨⟩ | w
        · exact hadj1
        · obtain ⟨C', rfl⟩ := hadj1
          have hnot : (.inl () : Unit ⊕ G.BlockCutVertex) ∉ q'.support :=
            (List.nodup_cons.mp hq_p.support_nodup).1
          have hwy : G.componentBlockCutRep C' ≠ y :=
            fun heq ↦ hq_e (by subst heq; exact List.mem_cons_self)
          have hreach : G.blockCutGraph.Reachable (G.componentBlockCutRep C') y :=
            exists_walk_blockCutGraph_of_notMem_support G q' rfl rfl hnot
          have hcomp : G.blockCutVertexComponent (G.componentBlockCutRep C') =
              G.blockCutVertexComponent y := hreach.blockCutVertexComponent_eq
          rw [G.blockCutVertexComponent_componentBlockCutRep, ← hCx,
            G.blockCutVertexComponent_componentBlockCutRep] at hcomp
          exact hwy (hcomp ▸ hCx)
    · obtain ⟨C, hCx⟩ := hadj
      have hrev_edges : s((.inl () : Unit ⊕ G.BlockCutVertex), .inr x) ∉
          p.bypass.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
        exact hq_edges
      obtain ⟨q, _, hq_p, hq_e⟩ :
          ∃ q : G.rootedBlockCutGraph.Walk (.inl ()) (.inr x),
            p.bypass.reverse = q ∧ q.IsPath ∧
              s((.inl () : Unit ⊕ G.BlockCutVertex), .inr x) ∉ q.edges :=
        ⟨p.bypass.reverse, rfl, hq_path.reverse, hrev_edges⟩
      cases q with
      | @cons _ z _ hadj1 q' =>
        rcases z with ⟨⟩ | w
        · exact hadj1
        · obtain ⟨C', rfl⟩ := hadj1
          have hnot : (.inl () : Unit ⊕ G.BlockCutVertex) ∉ q'.support :=
            (List.nodup_cons.mp hq_p.support_nodup).1
          have hwx : G.componentBlockCutRep C' ≠ x :=
            fun heq ↦ hq_e (by subst heq; exact List.mem_cons_self)
          have hreach : G.blockCutGraph.Reachable (G.componentBlockCutRep C') x :=
            exists_walk_blockCutGraph_of_notMem_support G q' rfl rfl hnot
          have hcomp : G.blockCutVertexComponent (G.componentBlockCutRep C') =
              G.blockCutVertexComponent x := hreach.blockCutVertexComponent_eq
          rw [G.blockCutVertexComponent_componentBlockCutRep, ← hCx,
            G.blockCutVertexComponent_componentBlockCutRep] at hcomp
          exact hwx (hcomp ▸ hCx)
    · have hbridge := isAcyclic_iff_forall_adj_isBridge.mp G.blockCutGraph_isAcyclic hadj
      rw [isBridge_iff_forall_walk_mem_edges] at hbridge
      have hdel : (G.blockCutGraph.deleteEdges {s(x, y)}).Reachable x y := by
        by_cases hmem : (.inl () : Unit ⊕ G.BlockCutVertex) ∈ p.bypass.support
        · obtain ⟨C₁, h1⟩ :=
            exists_reachable_deleteEdges_rep_of_mem G x y p.bypass rfl rfl hmem hq_edges
          have hmem_rev : (.inl () : Unit ⊕ G.BlockCutVertex) ∈ p.bypass.reverse.support := by
            rw [Walk.support_reverse, List.mem_reverse]
            exact hmem
          have hedge_rev : s((.inr x : Unit ⊕ G.BlockCutVertex), .inr y) ∉
              p.bypass.reverse.edges := by
            rw [Walk.edges_reverse, List.mem_reverse]
            exact hq_edges
          obtain ⟨C₂, h2⟩ := exists_reachable_deleteEdges_rep_of_mem
            G x y p.bypass.reverse rfl rfl hmem_rev hedge_rev
          have hc1 : G.blockCutVertexComponent x = C₁ := by
            have hr := h1.map (Hom.ofLE (deleteEdges_le _))
            exact hr.blockCutVertexComponent_eq.trans
              (G.blockCutVertexComponent_componentBlockCutRep C₁)
          have hc2 : G.blockCutVertexComponent y = C₂ := by
            have hr := h2.map (Hom.ofLE (deleteEdges_le _))
            exact hr.blockCutVertexComponent_eq.trans
              (G.blockCutVertexComponent_componentBlockCutRep C₂)
          have hceq : C₁ = C₂ :=
            hc1.symm.trans ((G.blockCutVertexComponent_eq_of_adj hadj).trans hc2)
          subst hceq
          exact h1.trans h2.symm
        · exact reachable_deleteEdges_blockCutGraph_of_notMem G x y p.bypass rfl rfl hmem hq_edges
      obtain ⟨r, hr⟩ := reachable_deleteEdges_iff_exists_walk.mp hdel
      exact hr (hbridge r)

/-- For any finite simple graph `G` (possibly disconnected or empty),
`(G.rootedBlockCutGraph, G.rootedBlockCutBag)` is a tree decomposition of `G`. -/
theorem isTreeDecomposition_rootedBlockCutGraph [Finite V] (G : SimpleGraph V) :
    G.IsTreeDecomposition G.rootedBlockCutGraph G.rootedBlockCutBag := by
  refine ⟨G.isTree_rootedBlockCutGraph, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨B, hB, hvB⟩ := G.exists_isBlock_mem v
    exact ⟨.inr (.inl ⟨B, hB⟩), hvB⟩
  · intro u v hadj
    obtain ⟨B, hB, huvB⟩ := hadj.exists_isBlock_superset_pair
    exact ⟨.inr (.inl ⟨B, hB⟩), huvB (by simp), huvB (by simp)⟩
  · intro v x y
    rcases x with ⟨_ | x, hx⟩
    · exact False.elim hx
    rcases y with ⟨_ | y, hy⟩
    · exact False.elim hy
    let φ : G.blockCutGraph.induce {z : G.BlockCutVertex | v ∈ G.blockCutBag z} →g
        G.rootedBlockCutGraph.induce
          {t : Unit ⊕ G.BlockCutVertex | v ∈ G.rootedBlockCutBag t} :=
      { toFun := fun z ↦ ⟨.inr z.1, z.2⟩, map_rel' := fun h ↦ h }
    exact (preconnected_blockCutGraph_fiber G v ⟨x, hx⟩ ⟨y, hy⟩).map φ

/-- For any finite simple graph `G`, `(G.rootedBlockCutGraph, G.rootedBlockCutBag)` has adhesion
at most `1`. -/
theorem hasAdhesionLe_one_rootedBlockCutGraph [Finite V] (G : SimpleGraph V) :
    HasAdhesionLe G.rootedBlockCutGraph G.rootedBlockCutBag 1 := by
  rintro (_ | x) (_ | y) hadj
  · exact False.elim hadj
  · change (∅ ∩ G.blockCutBag y).Finite ∧ (∅ ∩ G.blockCutBag y).ncard ≤ 1
    rw [Set.empty_inter]
    exact ⟨Set.finite_empty, by simp⟩
  · change (G.blockCutBag x ∩ ∅).Finite ∧ (G.blockCutBag x ∩ ∅).ncard ≤ 1
    rw [Set.inter_empty]
    exact ⟨Set.finite_empty, by simp⟩
  · exact G.hasAdhesionLe_one_blockCutGraph hadj

/-- Every block `B : G.BlockVertex` appears as a unique bag of `G.rootedBlockCutBag`. -/
theorem existsUnique_rootedBlockCutBag_eq_block [Finite V] (G : SimpleGraph V)
    (B : G.BlockVertex) :
    ∃! t : Unit ⊕ G.BlockCutVertex, G.rootedBlockCutBag t = (B : Set V) := by
  refine ⟨.inr (.inl B), rfl, ?_⟩
  rintro (_ | (C | c)) ht
  · change (∅ : Set V) = (B : Set V) at ht
    obtain ⟨v, hv⟩ := B.2.nonempty
    rw [← ht] at hv
    exact False.elim hv
  · change (C : Set V) = (B : Set V) at ht
    exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext ht))
  · change ({(c : V)} : Set V) = (B : Set V) at ht
    obtain ⟨B₁, B₂, hB₁, hB₂, hne, hc₁, hc₂⟩ := c.2.exists_isBlock_ne
    have hsub₁ : (B : Set V) ⊆ B₁ := fun x hx ↦ by
      rw [← ht, Set.mem_singleton_iff] at hx
      exact hx ▸ hc₁
    have hsub₂ : (B : Set V) ⊆ B₂ := fun x hx ↦ by
      rw [← ht, Set.mem_singleton_iff] at hx
      exact hx ▸ hc₂
    have heq₁ : (B : Set V) = B₁ := B.2.eq_of_subset hB₁.connected hB₁.not_isCutVertex hsub₁
    have heq₂ : (B : Set V) = B₂ := B.2.eq_of_subset hB₂.connected hB₂.not_isCutVertex hsub₂
    exact (hne (heq₁.symm.trans heq₂)).elim

/-- Every finite simple graph `G` (possibly disconnected or empty) admits a finite-tree
decomposition of adhesion at most `1` containing every block `B : G.BlockVertex` as a unique bag. -/
theorem exists_isTreeDecomposition_hasAdhesionLe_one_blockVertex [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsTreeDecomposition T X ∧ HasAdhesionLe T X 1 ∧
        ∀ B : G.BlockVertex, ∃! t : Fin n, X t = (B : Set V) := by
  let _ : Fintype (Unit ⊕ G.BlockCutVertex) := Fintype.ofFinite _
  let e : Fin (Fintype.card (Unit ⊕ G.BlockCutVertex)) ≃ Unit ⊕ G.BlockCutVertex :=
    (Fintype.equivFin _).symm
  let iso : G.rootedBlockCutGraph.comap e ≃g G.rootedBlockCutGraph :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨Fintype.card (Unit ⊕ G.BlockCutVertex), G.rootedBlockCutGraph.comap e,
    G.rootedBlockCutBag ∘ e, G.isTreeDecomposition_rootedBlockCutGraph.comap_treeIso iso,
    fun _ _ hadj ↦ G.hasAdhesionLe_one_rootedBlockCutGraph hadj, fun B ↦ ?_⟩
  obtain ⟨t, ht, huniq⟩ := G.existsUnique_rootedBlockCutBag_eq_block B
  refine ⟨e.symm t, by simpa using ht, fun s hs ↦ ?_⟩
  exact (e.symm_apply_eq.mpr (huniq (e s) hs).symm).symm

end BlockCutTreeDecomposition

section BlockIntersectionObstruction

universe u
variable {V : Type u}

/-- The *block intersection graph* `G.blockIntersectionGraph` on `G.BlockVertex`, where two
distinct blocks are adjacent if and only if they meet in a single vertex. -/
def blockIntersectionGraph (G : SimpleGraph V) : SimpleGraph G.BlockVertex where
  Adj B₁ B₂ := B₁ ≠ B₂ ∧ ((B₁ : Set V) ∩ (B₂ : Set V)).ncard = 1
  symm := ⟨fun _ _ ⟨hne, hcard⟩ ↦ ⟨hne.symm, by rw [Set.inter_comm]; exact hcard⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.blockIntersectionGraph`. -/
lemma blockIntersectionGraph_def (G : SimpleGraph V) :
    G.blockIntersectionGraph =
      { Adj := fun B₁ B₂ : G.BlockVertex ↦
          B₁ ≠ B₂ ∧ ((B₁ : Set V) ∩ (B₂ : Set V)).ncard = 1
        symm := G.blockIntersectionGraph.symm
        loopless := G.blockIntersectionGraph.loopless } :=
  rfl

/-- Adjacency characterization for `SimpleGraph.blockIntersectionGraph`. -/
@[simp, grind =]
lemma blockIntersectionGraph_adj {G : SimpleGraph V} {B₁ B₂ : G.BlockVertex} :
    G.blockIntersectionGraph.Adj B₁ B₂ ↔
      B₁ ≠ B₂ ∧ ((B₁ : Set V) ∩ (B₂ : Set V)).ncard = 1 :=
  Iff.rfl

private lemma isAcyclic_completeBipartiteGraph_fin1_fin3 :
    (completeBipartiteGraph (Fin 1) (Fin 3)).IsAcyclic := by
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hadj01 : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (c.getVert 0) (c.getVert 1) :=
    c.adj_getVert_succ (by omega)
  have hadj12 : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (c.getVert 1) (c.getVert 2) :=
    c.adj_getVert_succ (by omega)
  have hadj23 : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (c.getVert 2) (c.getVert 3) :=
    c.adj_getVert_succ (by omega)
  rcases h0 : c.getVert 0 with a₀ | b₀
  · rw [h0] at hadj01
    rcases h1 : c.getVert 1 with a₁ | b₁
    · rw [h1] at hadj01
      simp at hadj01
    · rw [h1] at hadj12
      rcases h2 : c.getVert 2 with a₂ | b₂
      · rw [h2] at hadj12 hadj23
        by_cases h3len : c.length = 3
        · have h30 : c.getVert 3 = c.getVert 0 :=
            (congrArg c.getVert h3len.symm).trans
              ((Walk.getVert_length c).trans (Walk.getVert_zero c).symm)
          rw [h30, h0] at hadj23
          simp at hadj23
        · have hadj34 : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (c.getVert 3) (c.getVert 4) :=
            c.adj_getVert_succ (by omega)
          rcases h3 : c.getVert 3 with a₃ | b₃
          · rw [h3] at hadj23
            simp at hadj23
          · rw [h3] at hadj34
            rcases h4 : c.getVert 4 with a₄ | b₄
            · have ha : a₂ = a₄ := Subsingleton.elim a₂ a₄
              have h24 : (2 : ℕ) = 4 := hc.getVert_injOn ⟨by omega, by omega⟩
                ⟨by omega, by omega⟩ (h2.trans (ha ▸ h4.symm))
              omega
            · rw [h4] at hadj34
              simp at hadj34
      · rw [h2] at hadj12
        simp at hadj12
  · rw [h0] at hadj01
    rcases h1 : c.getVert 1 with a₁ | b₁
    · rw [h1] at hadj01 hadj12
      rcases h2 : c.getVert 2 with a₂ | b₂
      · rw [h2] at hadj12
        simp at hadj12
      · rw [h2] at hadj23
        rcases h3 : c.getVert 3 with a₃ | b₃
        · have ha : a₁ = a₃ := Subsingleton.elim a₁ a₃
          have heq13 : c.getVert 1 = c.getVert 3 := h1.trans (ha ▸ h3.symm)
          have h13 : (1 : ℕ) = 3 := hc.getVert_injOn ⟨by omega, by omega⟩
            ⟨by omega, by omega⟩ heq13
          omega
        · rw [h3] at hadj23
          simp at hadj23
    · rw [h1] at hadj01
      simp at hadj01

private lemma star3_block_adj {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂)
    (hacyc : (completeBipartiteGraph (Fin 1) (Fin 3)).IsAcyclic) :
    (completeBipartiteGraph (Fin 1) (Fin 3)).blockIntersectionGraph.Adj
      ⟨{Sum.inl 0, Sum.inr j₁}, hacyc.isBlock_pair (by simp)⟩
      ⟨{Sum.inl 0, Sum.inr j₂}, hacyc.isBlock_pair (by simp)⟩ := by
  rw [blockIntersectionGraph_adj]
  refine ⟨fun heq ↦ hne ?_, ?_⟩
  · have hset : ({Sum.inl 0, Sum.inr j₁} : Set (Fin 1 ⊕ Fin 3)) = {Sum.inl 0, Sum.inr j₂} :=
      congrArg Subtype.val heq
    have hmem : (Sum.inr j₁ : Fin 1 ⊕ Fin 3) ∈ ({Sum.inl 0, Sum.inr j₂} : Set (Fin 1 ⊕ Fin 3)) :=
      hset ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases hmem with h | h
    · cases h
    · exact Sum.inr.inj (Set.mem_singleton_iff.mp h)
  · have hinter : ({Sum.inl 0, Sum.inr j₁} : Set (Fin 1 ⊕ Fin 3)) ∩
        {Sum.inl 0, Sum.inr j₂} = {Sum.inl 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
      rcases h1 with rfl | rfl
      · rfl
      · rcases h2 with h | h
        · cases h
        · exact (hne (Sum.inr.inj h)).elim
    rw [hinter, Set.ncard_singleton]

/-- Negative witness on $K_{1,3} = \mathrm{completeBipartiteGraph}\ (\mathrm{Fin}\ 1)\
(\mathrm{Fin}\ 3)$: its block-intersection graph contains a `3`-cycle (triangle). -/
theorem exists_isCycle_blockIntersectionGraph_star3 :
    ∃ (B : (completeBipartiteGraph (Fin 1) (Fin 3)).BlockVertex)
      (c : (completeBipartiteGraph (Fin 1) (Fin 3)).blockIntersectionGraph.Walk B B),
      c.IsCycle ∧ c.length = 3 := by
  have hacyc := isAcyclic_completeBipartiteGraph_fin1_fin3
  let B : Fin 3 → (completeBipartiteGraph (Fin 1) (Fin 3)).BlockVertex :=
    fun j ↦ ⟨{Sum.inl 0, Sum.inr j}, hacyc.isBlock_pair (by simp)⟩
  have hB_inj : Function.Injective B := fun i j hij ↦ by
    by_contra hne
    exact (star3_block_adj hne hacyc).ne hij
  have h01 := star3_block_adj (by decide : (0 : Fin 3) ≠ 1) hacyc
  have h12 := star3_block_adj (by decide : (1 : Fin 3) ≠ 2) hacyc
  have h20 := star3_block_adj (by decide : (2 : Fin 3) ≠ 0) hacyc
  have he01 : s(B 0, B 1) ≠ s(B 1, B 2) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (hB_inj h) (by decide)
  have he02 : s(B 0, B 1) ≠ s(B 2, B 0) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd (hB_inj h) (by decide)
  have he12 : s(B 1, B 2) ≠ s(B 2, B 0) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (hB_inj h) (by decide)
  have h12' : B 1 ≠ B 2 := fun h ↦ absurd (hB_inj h) (by decide)
  have h10' : B 1 ≠ B 0 := fun h ↦ absurd (hB_inj h) (by decide)
  have h20' : B 2 ≠ B 0 := fun h ↦ absurd (hB_inj h) (by decide)
  let c : (completeBipartiteGraph (Fin 1) (Fin 3)).blockIntersectionGraph.Walk (B 0) (B 0) :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 .nil))
  refine ⟨B 0, c, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp [c], ?_⟩
  · change ([s(B 0, B 1), s(B 1, B 2), s(B 2, B 0)] :
      List (Sym2 (completeBipartiteGraph (Fin 1) (Fin 3)).BlockVertex)).Nodup
    simp [he01, he02, he12]
  · change ([B 1, B 2, B 0] : List (completeBipartiteGraph (Fin 1) (Fin 3)).BlockVertex).Nodup
    simp [h12', h10', h20']

/-- Negative witness on $K_{1,3} = \mathrm{completeBipartiteGraph}\ (\mathrm{Fin}\ 1)\
(\mathrm{Fin}\ 3)$: its block-intersection graph is not acyclic. -/
theorem not_isAcyclic_blockIntersectionGraph_star3 :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).blockIntersectionGraph.IsAcyclic := by
  intro hacyc
  obtain ⟨B, c, hc, _⟩ := exists_isCycle_blockIntersectionGraph_star3
  exact hacyc c hc

/-- Negative witness on $K_{1,3} = \mathrm{completeBipartiteGraph}\ (\mathrm{Fin}\ 1)\
(\mathrm{Fin}\ 3)$: its block-intersection graph is not a tree. -/
theorem not_isTree_blockIntersectionGraph_star3 :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).blockIntersectionGraph.IsTree :=
  fun htree ↦ not_isAcyclic_blockIntersectionGraph_star3 htree.isAcyclic

end BlockIntersectionObstruction

end SimpleGraph
