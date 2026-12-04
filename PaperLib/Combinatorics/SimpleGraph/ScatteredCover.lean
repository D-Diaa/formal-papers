module

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Data.Fintype.Sort

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases

/-!
# Maximal Scattered Covers, Vitali Coarsening, and Cluster Partitions

Reusable graph combinatorics for inclusion-wise maximal $r$-scattered ($r$-distance independent)
subsets in an arbitrary target set $X \subseteq V$, greedy constructions on finite ordered graphs,
extended-cardinality maximal scattered sizes, Vitali-type coarsening, and cluster decompositions
for finite center tuples:

1. **Inclusion-wise maximal $r$-scattered subsets in $X$**:
   `SimpleGraph.IsMaximalDistIndepSetIn`, covering of $X$ by $r$-balls centered at $S$,
   empty characterization, Zorn-lemma extension of any $r$-scattered subset of $X$, and
   unconditional existence in arbitrary graphs.
2. **Greedy maximal $r$-scattered sets**: `SimpleGraph.greedyDistIndepSet` on finite ordered
   graphs via sorted vertex folding, with proof of maximality.
3. **Maximum $r$-scattered cardinality and maximal scattered sizes**:
   `SimpleGraph.maxDistIndepEncard`, embedding characterization of finite lower bounds, and
   `SimpleGraph.IsMaximalScatteredSize` accommodating both finite/infinite attained sizes and
   `⊤` approached by arbitrarily large finite maximal scattered sets.
4. **Vitali-type scattered-subset covering lemma** (van Bergerem–Grohe–Ritzert):
   `SimpleGraph.exists_vitali_distIndepSet` extracting from any finite $K \subseteq V$ a
   $(c \cdot R)$-scattered subset $K' \subseteq K$ covering $K$ within radius
   $R \le r(c + 1)^{|K|-1}$.
5. **Cluster partitions and the far-element dichotomy**:
   `SimpleGraph.IsClusterAssignment`, `SimpleGraph.clusterSet`, pairwise disjointness and
   $4R$-separation between clusters, ball containment, and the exact equivalence
   `SimpleGraph.exists_far_mem_iff_annulus_or_lt_clusters` between the existence of a point in $X$
   beyond distance $r$ from all centers and the disjunction of an annulus witness or strictly fewer
   nonempty clusters in $X$ than a maximal $(4R)$-scattered size.
6. **Concrete evaluations**: explicit examples on `SimpleGraph.pathGraph` and on the infinite
   edgeless graph `⊥ : SimpleGraph ℕ`.

## Main declarations

* **Maximal $r$-scattered sets in $X$**: `SimpleGraph.IsMaximalDistIndepSetIn`,
  `SimpleGraph.isMaximalDistIndepSetIn_def`, `SimpleGraph.isMaximalDistIndepSetIn_iff`,
  `SimpleGraph.IsMaximalDistIndepSetIn.subset`,
  `SimpleGraph.IsMaximalDistIndepSetIn.isDistIndepSet`,
  `SimpleGraph.IsMaximalDistIndepSetIn.subset_biUnion_metricBall`,
  `SimpleGraph.IsMaximalDistIndepSetIn.empty_iff`,
  `SimpleGraph.IsDistIndepSet.exists_maximal_subset`,
  `SimpleGraph.exists_isMaximalDistIndepSetIn`.
* **Greedy maximal $r$-scattered sets**: `SimpleGraph.greedyDistIndepSet`,
  `SimpleGraph.greedyDistIndepSet_def`, `SimpleGraph.isMaximalDistIndepSetIn_greedyDistIndepSet`.
* **Maximum scattered cardinality and maximal scattered sizes**:
  `SimpleGraph.maxDistIndepEncard`, `SimpleGraph.maxDistIndepEncard_def`,
  `SimpleGraph.encard_le_maxDistIndepEncard`, `SimpleGraph.natCast_le_maxDistIndepEncard_iff`,
  `SimpleGraph.IsMaximalScatteredSize`, `SimpleGraph.isMaximalScatteredSize_def`,
  `SimpleGraph.IsMaximalDistIndepSetIn.isMaximalScatteredSize`,
  `SimpleGraph.isMaximalScatteredSize_greedyDistIndepSet`,
  `SimpleGraph.isMaximalScatteredSize_maxDistIndepEncard`.
* **Vitali coarsening**: `SimpleGraph.exists_vitali_distIndepSet`.
* **Cluster partitions and far-element dichotomy**:
  `SimpleGraph.IsClusterAssignment`, `SimpleGraph.isClusterAssignment_def`,
  `SimpleGraph.exists_isClusterAssignment`, `SimpleGraph.clusterSet`,
  `SimpleGraph.clusterSet_def`, `SimpleGraph.mem_clusterSet_iff`,
  `SimpleGraph.biUnion_clusterSet_eq`, `SimpleGraph.clusterSet_subset_metricBall`,
  `SimpleGraph.edist_gt_of_mem_clusterSet`, `SimpleGraph.pairwiseDisjoint_clusterSet`,
  `SimpleGraph.exists_far_mem_iff_annulus_or_lt_clusters`.
* **Concrete evaluations**: explicit examples on `pathGraph 4`, `pathGraph 5`, and
  `⊥ : SimpleGraph ℕ`.
-/

namespace SimpleGraph

/-! ### 1. Inclusion-Wise Maximal `r`-Scattered Subsets in `X` -/

section MaximalScattered

variable {V : Type*}

/-- A subset `S ⊆ V` is an **inclusion-wise maximal `r`-scattered subset in `X`** if it is
maximal under `⊆` among all `r`-distance independent subsets contained in `X`. -/
@[expose] public def IsMaximalDistIndepSetIn (G : SimpleGraph V) (r : ℕ) (X S : Set V) : Prop :=
  Maximal (fun T : Set V ↦ T ⊆ X ∧ G.IsDistIndepSet r T) S

/-- Definitional expansion of `SimpleGraph.IsMaximalDistIndepSetIn`. -/
public theorem isMaximalDistIndepSetIn_def (G : SimpleGraph V) (r : ℕ) (X S : Set V) :
    G.IsMaximalDistIndepSetIn r X S =
      Maximal (fun T : Set V ↦ T ⊆ X ∧ G.IsDistIndepSet r T) S := rfl

/-- Characterization of inclusion-wise maximal `r`-scattered subsets in `X`: `S ⊆ X` is
`r`-distance independent and every vertex of `X` at distance strictly greater than `r` from all
elements of `S` already belongs to `S`. -/
public theorem isMaximalDistIndepSetIn_iff {G : SimpleGraph V} {r : ℕ} {X S : Set V} :
    G.IsMaximalDistIndepSetIn r X S ↔
      S ⊆ X ∧ G.IsDistIndepSet r S ∧
        ∀ x ∈ X, (∀ s ∈ S, (r : ℕ∞) < G.edist s x) → x ∈ S := by
  constructor
  · rintro ⟨⟨hSX, hSind⟩, hmax⟩
    refine ⟨hSX, hSind, fun x hxX hfar ↦ ?_⟩
    have hinsX : insert x S ⊆ X := Set.insert_subset_iff.mpr ⟨hxX, hSX⟩
    have hinsInd : G.IsDistIndepSet r (insert x S) := by
      rw [isDistIndepSet_iff]
      intro u hu v hv huv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact False.elim (huv rfl)
      · rw [edist_comm]; exact hfar v hv
      · exact hfar u hu
      · exact isDistIndepSet_iff.mp hSind hu hv huv
    exact hmax ⟨hinsX, hinsInd⟩ (Set.subset_insert x S) (Set.mem_insert x S)
  · rintro ⟨hSX, hSind, hcov⟩
    refine ⟨⟨hSX, hSind⟩, fun T ⟨hTX, hTind⟩ hST x hxT ↦ ?_⟩
    by_cases hxS : x ∈ S
    · exact hxS
    · refine hcov x (hTX hxT) fun s hs ↦ ?_
      have hsx : s ≠ x := fun h ↦ hxS (h ▸ hs)
      exact isDistIndepSet_iff.mp hTind (hST hs) hxT hsx

/-- An inclusion-wise maximal `r`-scattered subset in `X` is contained in `X`. -/
public theorem IsMaximalDistIndepSetIn.subset {G : SimpleGraph V} {r : ℕ} {X S : Set V}
    (h : G.IsMaximalDistIndepSetIn r X S) : S ⊆ X :=
  h.prop.1

/-- An inclusion-wise maximal `r`-scattered subset in `X` is `r`-distance independent. -/
public theorem IsMaximalDistIndepSetIn.isDistIndepSet {G : SimpleGraph V} {r : ℕ} {X S : Set V}
    (h : G.IsMaximalDistIndepSetIn r X S) : G.IsDistIndepSet r S :=
  h.prop.2

/-- Every inclusion-wise maximal `r`-scattered subset `S` in `X` covers `X` by closed `r`-balls
centered at vertices of `S`. -/
public theorem IsMaximalDistIndepSetIn.subset_biUnion_metricBall {G : SimpleGraph V} {r : ℕ}
    {X S : Set V} (h : G.IsMaximalDistIndepSetIn r X S) :
    X ⊆ ⋃ s ∈ S, G.metricBall s r := by
  rw [isMaximalDistIndepSetIn_iff] at h
  intro x hxX
  by_cases hfar : ∀ s ∈ S, (r : ℕ∞) < G.edist s x
  · exact Set.mem_biUnion (h.2.2 x hxX hfar) (G.self_mem_metricBall x r)
  · push Not at hfar
    obtain ⟨s, hsS, hsx⟩ := hfar
    exact Set.mem_biUnion hsS hsx

/-- The empty set is maximal `r`-scattered in `X` if and only if `X = ∅`. -/
public theorem IsMaximalDistIndepSetIn.empty_iff {G : SimpleGraph V} {r : ℕ} {X : Set V} :
    G.IsMaximalDistIndepSetIn r X ∅ ↔ X = ∅ := by
  rw [isMaximalDistIndepSetIn_iff]
  constructor
  · rintro ⟨_, _, hcov⟩
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxX
    exact hcov x hxX (fun _ hs ↦ False.elim hs)
  · rintro rfl
    simp

/-- By Zorn's lemma, every `r`-scattered subset `S₀ ⊆ X` in an arbitrary graph `G` extends to an
inclusion-wise maximal `r`-scattered subset `S` in `X`. -/
public theorem IsDistIndepSet.exists_maximal_subset {G : SimpleGraph V} {r : ℕ} {X S₀ : Set V}
    (hS₀ : G.IsDistIndepSet r S₀) (hsub : S₀ ⊆ X) :
    ∃ S : Set V, S₀ ⊆ S ∧ G.IsMaximalDistIndepSetIn r X S := by
  let C : Set (Set V) := {T : Set V | T ⊆ X ∧ G.IsDistIndepSet r T}
  have hchain : ∀ c ⊆ C, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ C, ∀ T ∈ c, T ⊆ ub := by
    intro c hcC hch _
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun T hTc ↦ (hcC hTc).1, ?_⟩,
      fun T hTc ↦ Set.subset_sUnion_of_mem hTc⟩
    rw [isDistIndepSet_iff]
    rintro u ⟨T₁, hT₁c, hu⟩ v ⟨T₂, hT₂c, hv⟩ huv
    rcases hch.total hT₁c hT₂c with h12 | h21
    · exact isDistIndepSet_iff.mp (hcC hT₂c).2 (h12 hu) hv huv
    · exact isDistIndepSet_iff.mp (hcC hT₁c).2 hu (h21 hv) huv
  exact zorn_subset_nonempty C hchain S₀ ⟨hsub, hS₀⟩

/-- Every simple graph `G`, radius `r`, and vertex subset `X` admit an inclusion-wise maximal
`r`-scattered subset `S` in `X`. -/
public theorem exists_isMaximalDistIndepSetIn (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    ∃ S : Set V, G.IsMaximalDistIndepSetIn r X S :=
  let ⟨S, _, hS⟩ := (G.isDistIndepSet_empty r).exists_maximal_subset (Set.empty_subset X)
  ⟨S, hS⟩

end MaximalScattered

/-! ### 2. Greedy Maximal `r`-Scattered Sets on Finite Ordered Graphs -/

section GreedyScattered

variable {V : Type*}

/-- Greedy `r`-scattered subset of `X` obtained by scanning `V` in ascending linear-order sequence
and inserting each vertex `v ∈ X` lying at distance strictly greater than `r` from all
previously selected vertices. -/
@[expose] public noncomputable def greedyDistIndepSet [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (r : ℕ) (X : Set V) : Finset V := by
  classical
  exact (Finset.univ.sort (· ≤ ·)).foldl
    (fun S v ↦ if v ∈ X ∧ ∀ s ∈ S, (r : ℕ∞) < G.edist s v then insert v S else S) ∅

/-- Definitional expansion of `SimpleGraph.greedyDistIndepSet`. -/
public theorem greedyDistIndepSet_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) (r : ℕ)
    (X : Set V) :
    G.greedyDistIndepSet r X = by
      classical
      exact (Finset.univ.sort (· ≤ ·)).foldl
        (fun S v ↦ if v ∈ X ∧ ∀ s ∈ S, (r : ℕ∞) < G.edist s v then insert v S else S)
        ∅ := rfl

private lemma foldl_greedyDistIndep_spec [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (X : Set V)
    [∀ (S : Finset V) (v : V), Decidable (v ∈ X ∧ ∀ s ∈ S, (r : ℕ∞) < G.edist s v)]
    (l : List V) (S₀ : Finset V) (hsub : (S₀ : Set V) ⊆ X)
    (hind : G.IsDistIndepSet r (S₀ : Set V)) :
    let R := l.foldl
      (fun S v ↦ if v ∈ X ∧ ∀ s ∈ S, (r : ℕ∞) < G.edist s v then insert v S else S) S₀
    (R : Set V) ⊆ X ∧ G.IsDistIndepSet r (R : Set V) ∧ (∀ v ∈ S₀, v ∈ R) ∧
      (∀ v ∈ l, v ∈ X → (∀ s ∈ R, (r : ℕ∞) < G.edist s v) → v ∈ R) := by
  induction l generalizing S₀ with
  | nil =>
    exact ⟨hsub, hind, fun _ hv ↦ hv, fun _ hv ↦ False.elim (List.not_mem_nil hv)⟩
  | cons u rest ih =>
    simp only [List.foldl_cons]
    set S₁ : Finset V :=
      if u ∈ X ∧ ∀ s ∈ S₀, (r : ℕ∞) < G.edist s u then insert u S₀ else S₀
    have hsub₁ : (S₁ : Set V) ⊆ X := by
      dsimp [S₁]
      split_ifs with hu
      · simpa only [Finset.coe_insert] using Set.insert_subset_iff.mpr ⟨hu.1, hsub⟩
      · exact hsub
    have hind₁ : G.IsDistIndepSet r (S₁ : Set V) := by
      dsimp [S₁]
      split_ifs with hu
      · rw [Finset.coe_insert, isDistIndepSet_iff]
        intro a ha b hb hab
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact False.elim (hab rfl)
        · rw [edist_comm]; exact hu.2 b (Finset.mem_coe.mp hb)
        · exact hu.2 a (Finset.mem_coe.mp ha)
        · exact isDistIndepSet_iff.mp hind ha hb hab
      · exact hind
    have hmono : ∀ v ∈ S₀, v ∈ S₁ := by
      intro v hv
      dsimp [S₁]
      split_ifs
      · exact Finset.mem_insert_of_mem hv
      · exact hv
    obtain ⟨hRsub, hRind, hRS₁, hRrest⟩ := ih S₁ hsub₁ hind₁
    refine ⟨hRsub, hRind, fun v hv ↦ hRS₁ v (hmono v hv), fun v hv hvX hfar ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hvrest
    · have hu_S₁ : v ∈ S₁ := by
        dsimp [S₁]
        split_ifs with hcond
        · exact Finset.mem_insert_self v S₀
        · exact absurd ⟨hvX, fun s hs ↦ hfar s (hRS₁ s (hmono s hs))⟩ hcond
      exact hRS₁ v hu_S₁
    · exact hRrest v hvrest hvX hfar

/-- The greedy `r`-scattered set `G.greedyDistIndepSet r X` is inclusion-wise maximal
`r`-scattered in `X`. -/
public theorem isMaximalDistIndepSetIn_greedyDistIndepSet [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    G.IsMaximalDistIndepSetIn r X (G.greedyDistIndepSet r X : Set V) := by
  classical
  rw [greedyDistIndepSet_def, isMaximalDistIndepSetIn_iff]
  have hspec := foldl_greedyDistIndep_spec G r X (Finset.univ.sort (· ≤ ·)) ∅
    (by simp) (by simp)
  refine ⟨hspec.1, hspec.2.1, fun x hxX hfar ↦ ?_⟩
  have hxlist : x ∈ Finset.univ.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ x)
  exact hspec.2.2.2 x hxlist hxX fun s hs ↦ hfar s (Finset.mem_coe.mpr hs)

end GreedyScattered

/-! ### 3. Maximum `r`-Scattered Cardinality and Valid Maximal Scattered Sizes -/

section MaxScatteredSize

variable {V : Type*}

/-- The maximum extended cardinality of an `r`-scattered subset contained in `X`. -/
noncomputable def maxDistIndepEncard (G : SimpleGraph V) (r : ℕ) (X : Set V) : ℕ∞ :=
  ⨆ (S : {S : Set V // S ⊆ X ∧ G.IsDistIndepSet r S}), S.1.encard

/-- Definitional expansion of `SimpleGraph.maxDistIndepEncard`. -/
theorem maxDistIndepEncard_def (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    G.maxDistIndepEncard r X =
      ⨆ (S : {S : Set V // S ⊆ X ∧ G.IsDistIndepSet r S}), S.1.encard := rfl

/-- Any `r`-scattered subset `S ⊆ X` has extended cardinality at most
`G.maxDistIndepEncard r X`. -/
theorem encard_le_maxDistIndepEncard {G : SimpleGraph V} {r : ℕ} {X S : Set V}
    (hsub : S ⊆ X) (hS : G.IsDistIndepSet r S) : S.encard ≤ G.maxDistIndepEncard r X :=
  le_iSup (fun T : {T : Set V // T ⊆ X ∧ G.IsDistIndepSet r T} ↦ T.1.encard) ⟨S, hsub, hS⟩

private lemma encard_range_emb {t : ℕ} (f : Fin t ↪ V) : (Set.range f).encard = (t : ℕ∞) := by
  rw [← Set.image_univ, f.injective.encard_image, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- A finite lower bound `(t : ℕ∞) ≤ G.maxDistIndepEncard r X` holds if and only if there is an
embedding `f : Fin t ↪ V` whose range lies in `X` and is `r`-scattered. -/
theorem natCast_le_maxDistIndepEncard_iff {G : SimpleGraph V} {r t : ℕ} {X : Set V} :
    (t : ℕ∞) ≤ G.maxDistIndepEncard r X ↔
      ∃ f : Fin t ↪ V, Set.range f ⊆ X ∧ G.IsDistIndepSet r (Set.range f) := by
  constructor
  · intro ht
    cases t with
    | zero =>
      exact ⟨Function.Embedding.ofIsEmpty, by simp, by simp⟩
    | succ n =>
      have hex : ∃ S : Set V, S ⊆ X ∧ G.IsDistIndepSet r S ∧ ((n + 1 : ℕ) : ℕ∞) ≤ S.encard := by
        by_contra hno
        push Not at hno
        have hle : G.maxDistIndepEncard r X ≤ (n : ℕ∞) := by
          refine iSup_le fun S ↦ ?_
          have hlt : S.1.encard < ((n + 1 : ℕ) : ℕ∞) := hno S.1 S.2.1 S.2.2
          cases hS : S.1.encard with
          | top => rw [hS] at hlt; exact False.elim (not_top_lt hlt)
          | coe m => exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hS ▸ hlt)))
        have hlt : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self n)
        exact not_lt_of_ge ht (hle.trans_lt hlt)
      obtain ⟨S, hSX, hSind, hcard⟩ := hex
      obtain ⟨f, hfS, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective S (n + 1)).mp hcard
      refine ⟨⟨f, hfinj⟩, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩; exact hSX (hfS i)
      · exact hSind.subset (by rintro _ ⟨i, rfl⟩; exact hfS i)
  · rintro ⟨f, hfX, hfind⟩
    exact encard_range_emb f ▸ encard_le_maxDistIndepEncard hfX hfind

/-- `s : ℕ∞` is a **valid maximal `r`-scattered size** in `X` if either some inclusion-wise
maximal `r`-scattered subset in `X` has extended cardinality `s`, or `s = ⊤` and `X` admits
inclusion-wise maximal `r`-scattered subsets of arbitrarily large finite extended cardinality. -/
def IsMaximalScatteredSize (G : SimpleGraph V) (r : ℕ) (X : Set V) (s : ℕ∞) : Prop :=
  (∃ S : Set V, G.IsMaximalDistIndepSetIn r X S ∧ S.encard = s) ∨
    (s = ⊤ ∧ ∀ n : ℕ, ∃ S : Set V, G.IsMaximalDistIndepSetIn r X S ∧ (n : ℕ∞) ≤ S.encard)

/-- Definitional expansion of `SimpleGraph.IsMaximalScatteredSize`. -/
theorem isMaximalScatteredSize_def (G : SimpleGraph V) (r : ℕ) (X : Set V) (s : ℕ∞) :
    G.IsMaximalScatteredSize r X s =
      ((∃ S : Set V, G.IsMaximalDistIndepSetIn r X S ∧ S.encard = s) ∨
        (s = ⊤ ∧
          ∀ n : ℕ, ∃ S : Set V, G.IsMaximalDistIndepSetIn r X S ∧ (n : ℕ∞) ≤ S.encard)) := rfl

/-- The extended cardinality of any inclusion-wise maximal `r`-scattered subset in `X` is a
valid maximal `r`-scattered size. -/
theorem IsMaximalDistIndepSetIn.isMaximalScatteredSize {G : SimpleGraph V} {r : ℕ}
    {X S : Set V} (h : G.IsMaximalDistIndepSetIn r X S) :
    G.IsMaximalScatteredSize r X S.encard :=
  Or.inl ⟨S, h, rfl⟩

/-- The cardinality of the greedy `r`-scattered set is a valid maximal `r`-scattered size in `X`. -/
theorem isMaximalScatteredSize_greedyDistIndepSet [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    G.IsMaximalScatteredSize r X (G.greedyDistIndepSet r X).card := by
  have h := (G.isMaximalDistIndepSetIn_greedyDistIndepSet r X).isMaximalScatteredSize
  rwa [Set.encard_coe_eq_coe_finsetCard] at h

/-- The supremum `G.maxDistIndepEncard r X` is always a valid maximal `r`-scattered size
in `X`. -/
theorem isMaximalScatteredSize_maxDistIndepEncard (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    G.IsMaximalScatteredSize r X (G.maxDistIndepEncard r X) := by
  by_cases htop : G.maxDistIndepEncard r X = ⊤
  · refine Or.inr ⟨htop, fun n ↦ ?_⟩
    have hn : (n : ℕ∞) ≤ G.maxDistIndepEncard r X := htop ▸ le_top
    obtain ⟨f, hfX, hfind⟩ := natCast_le_maxDistIndepEncard_iff.mp hn
    obtain ⟨S, hsub, hSmax⟩ := hfind.exists_maximal_subset hfX
    exact ⟨S, hSmax, encard_range_emb f ▸ Set.encard_le_encard hsub⟩
  · set n := (G.maxDistIndepEncard r X).toNat
    have hcoe : (n : ℕ∞) = G.maxDistIndepEncard r X := ENat.natCast_toNat htop
    obtain ⟨f, hfX, hfind⟩ := natCast_le_maxDistIndepEncard_iff.mp hcoe.le
    obtain ⟨S, hsub, hSmax⟩ := hfind.exists_maximal_subset hfX
    refine Or.inl ⟨S, hSmax, le_antisymm
      (encard_le_maxDistIndepEncard hSmax.subset hSmax.isDistIndepSet) ?_⟩
    exact hcoe ▸ encard_range_emb f ▸ Set.encard_le_encard hsub

end MaxScatteredSize

/-! ### 4. Vitali-Type Scattered-Subset Covering Lemma -/

section Vitali

variable {V : Type*}

private lemma exists_vitali_aux (G : SimpleGraph V) (r c : ℕ) (K : Finset V) :
    ∀ (n : ℕ) (K₁ : Finset V) (R₁ : ℕ),
      K₁ ⊆ K → K₁.Nonempty → K₁.card = n → r ≤ R₁ →
      R₁ ≤ r * (c + 1) ^ (K.card - K₁.card) →
      (∀ u ∈ K, ∃ v ∈ K₁, G.edist u v ≤ R₁) →
      ∃ (R : ℕ) (K' : Finset V),
        K' ⊆ K ∧ r ≤ R ∧ R ≤ r * (c + 1) ^ (K.card - 1) ∧
          G.IsDistIndepSet (c * R) (K' : Set V) ∧ ∀ u ∈ K, ∃ v ∈ K', G.edist u v ≤ R := by
  classical
  intro n
  induction n with
  | zero =>
    intro K₁ _ _ hne hcard
    exact False.elim (Nat.ne_of_gt (Finset.card_pos.mpr hne) hcard)
  | succ n ih =>
    intro K₁ R₁ hsub hne hcard hrR₁ hR₁bound hcov
    by_cases hind : G.IsDistIndepSet (c * R₁) (K₁ : Set V)
    · have hexp : K.card - K₁.card ≤ K.card - 1 :=
        Nat.sub_le_sub_left (Finset.card_pos.mpr hne) K.card
      have hpow : (c + 1) ^ (K.card - K₁.card) ≤ (c + 1) ^ (K.card - 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos c) hexp
      exact ⟨R₁, K₁, hsub, hrR₁, hR₁bound.trans (Nat.mul_le_mul_left r hpow), hind, hcov⟩
    · rw [isDistIndepSet_iff] at hind
      push Not at hind
      obtain ⟨x, hx, y, hy, hxy, hdist⟩ := hind
      let K₂ : Finset V := K₁.erase x
      let R₂ : ℕ := (c + 1) * R₁
      have hxK₁ : x ∈ K₁ := Finset.mem_coe.mp hx
      have hyK₁ : y ∈ K₁ := Finset.mem_coe.mp hy
      have hK₂sub : K₂ ⊆ K := (Finset.erase_subset x K₁).trans hsub
      have hyK₂ : y ∈ K₂ := Finset.mem_erase.mpr ⟨hxy.symm, hyK₁⟩
      have hK₂ne : K₂.Nonempty := ⟨y, hyK₂⟩
      have hK₂card : K₂.card = n := by
        rw [Finset.card_erase_of_mem hxK₁, hcard]
        omega
      have hrR₂ : r ≤ R₂ :=
        hrR₁.trans (Nat.le_mul_of_pos_left R₁ (Nat.succ_pos c))
      have hK₁le : K₁.card ≤ K.card := Finset.card_le_card hsub
      have hK₁pos : 1 ≤ K₁.card := Finset.card_pos.mpr hne
      have hexp₂ : K.card - K₂.card = (K.card - K₁.card) + 1 := by
        rw [Finset.card_erase_of_mem hxK₁]
        omega
      have hR₂bound : R₂ ≤ r * (c + 1) ^ (K.card - K₂.card) := by
        rw [hexp₂, pow_succ, ← mul_assoc]
        calc
          (c + 1) * R₁ ≤ (c + 1) * (r * (c + 1) ^ (K.card - K₁.card)) :=
            Nat.mul_le_mul_left (c + 1) hR₁bound
          _ = r * (c + 1) ^ (K.card - K₁.card) * (c + 1) := by ring
      have hcov₂ : ∀ u ∈ K, ∃ v ∈ K₂, G.edist u v ≤ R₂ := by
        intro u hu
        obtain ⟨v, hvK₁, huv⟩ := hcov u hu
        by_cases hvx : v = x
        · refine ⟨y, hyK₂, ?_⟩
          calc
            G.edist u y ≤ G.edist u v + G.edist v y := G.edist_triangle
            _ ≤ (R₁ : ℕ∞) + ((c * R₁ : ℕ) : ℕ∞) := add_le_add huv (hvx ▸ hdist)
            _ = (R₂ : ℕ∞) := by
              push_cast [R₂]
              rw [add_mul, one_mul, add_comm]
        · refine ⟨v, Finset.mem_erase.mpr ⟨hvx, hvK₁⟩, huv.trans ?_⟩
          exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left R₁ (Nat.succ_pos c))
      exact ih K₂ R₂ hK₂sub hK₂ne hK₂card hrR₂ hR₂bound hcov₂

/-- **Vitali-type scattered-subset covering lemma** (van Bergerem–Grohe–Ritzert): for any
simple graph `G`, `r c : ℕ`, and finite set `K : Finset V`, there exist a coarsened radius
`R` with `r ≤ R ≤ r * (c + 1) ^ (K.card - 1)` and a `(c * R)`-scattered subset `K' ⊆ K`
such that every vertex in `K` lies within distance `R` of some vertex in `K'`. -/
theorem exists_vitali_distIndepSet (G : SimpleGraph V) (r c : ℕ) (K : Finset V) :
    ∃ (R : ℕ) (K' : Finset V),
      K' ⊆ K ∧ r ≤ R ∧ R ≤ r * (c + 1) ^ (K.card - 1) ∧
        G.IsDistIndepSet (c * R) (K' : Set V) ∧ ∀ u ∈ K, ∃ v ∈ K', G.edist u v ≤ R := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨r, ∅, Finset.Subset.rfl, le_rfl, by simp, by simp, by simp⟩
  · exact exists_vitali_aux G r c K K.card K r Finset.Subset.rfl hKne rfl le_rfl (by simp)
      fun u hu ↦ ⟨u, hu, by simp⟩

end Vitali

/-! ### 5. Cluster Partitions and the Far-Element Dichotomy -/

section ClusterPartition

variable {V : Type*}

/-- A `(R, I, m)` **cluster assignment** for centers `a : Fin k → V` at radius `r`:
`r ≤ R ≤ 9 ^ (k - 1) * r`, `m` maps every index to a representative in `I`, distinct
representatives in `I` are `(8 * R)`-scattered, and each `a j` lies within distance `R` of
its representative `a (m j)`. -/
def IsClusterAssignment (G : SimpleGraph V) (r : ℕ) {k : ℕ} (a : Fin k → V) (R : ℕ)
    (I : Finset (Fin k)) (m : Fin k → Fin k) : Prop :=
  r ≤ R ∧ R ≤ 9 ^ (k - 1) * r ∧ (∀ j, m j ∈ I) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (8 * R : ℕ∞) < G.edist (a i) (a j)) ∧
    ∀ j, G.edist (a j) (a (m j)) ≤ R

/-- Definitional expansion of `SimpleGraph.IsClusterAssignment`. -/
theorem isClusterAssignment_def (G : SimpleGraph V) (r : ℕ) {k : ℕ} (a : Fin k → V) (R : ℕ)
    (I : Finset (Fin k)) (m : Fin k → Fin k) :
    G.IsClusterAssignment r a R I m =
      (r ≤ R ∧ R ≤ 9 ^ (k - 1) * r ∧ (∀ j, m j ∈ I) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (8 * R : ℕ∞) < G.edist (a i) (a j)) ∧
        ∀ j, G.edist (a j) (a (m j)) ≤ R) := rfl

/-- Every finite center tuple `a : Fin k → V` and radius `r : ℕ` admit a cluster assignment. -/
theorem exists_isClusterAssignment (G : SimpleGraph V) (r : ℕ) {k : ℕ} (a : Fin k → V) :
    ∃ (R : ℕ) (I : Finset (Fin k)) (m : Fin k → Fin k), G.IsClusterAssignment r a R I m := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨r, ∅, Fin.elim0, le_rfl, by simp, fun j ↦ Fin.elim0 j, ?_, fun j ↦ Fin.elim0 j⟩
    intro i hi
    exact False.elim (Finset.notMem_empty i hi)
  · let K : Finset V := Finset.univ.image a
    obtain ⟨R, K', hK'K, hrR, hRbound, hK'ind, hK'cov⟩ := G.exists_vitali_distIndepSet r 8 K
    have hKcard : K.card ≤ k := by
      simpa [K] using Finset.card_image_le (f := a) (s := Finset.univ)
    have hRbound' : R ≤ 9 ^ (k - 1) * r := by
      have hpow : (8 + 1) ^ (K.card - 1) ≤ 9 ^ (k - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 9) (Nat.sub_le_sub_right hKcard 1)
      exact hRbound.trans ((Nat.mul_le_mul_left r hpow).trans_eq (mul_comm _ _))
    let rep : {v : V // v ∈ K'} → Fin k := fun v ↦
      (Finset.mem_image.mp (hK'K v.2)).choose
    have hrep : ∀ v : {v : V // v ∈ K'}, a (rep v) = v.1 := fun v ↦
      (Finset.mem_image.mp (hK'K v.2)).choose_spec.2
    let I : Finset (Fin k) := K'.attach.image rep
    have hI_mem : ∀ i ∈ I, ∃ v : {v : V // v ∈ K'}, rep v = i ∧ a i = v.1 := by
      intro i hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨v, rfl, hrep v⟩
    have hm_ex : ∀ j : Fin k, ∃ i ∈ I, G.edist (a j) (a i) ≤ R := by
      intro j
      obtain ⟨v, hvK', hdist⟩ := hK'cov (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j))
      refine ⟨rep ⟨v, hvK'⟩, Finset.mem_image_of_mem rep (Finset.mem_attach K' ⟨v, hvK'⟩), ?_⟩
      simpa only [hrep ⟨v, hvK'⟩] using hdist
    let m : Fin k → Fin k := fun j ↦ (hm_ex j).choose
    refine ⟨R, I, m, hrR, hRbound', fun j ↦ (hm_ex j).choose_spec.1, ?_,
      fun j ↦ (hm_ex j).choose_spec.2⟩
    intro i hi j hj hij
    obtain ⟨vi, rfl, hai⟩ := hI_mem i hi
    obtain ⟨vj, rfl, haj⟩ := hI_mem j hj
    have hane : a (rep vi) ≠ a (rep vj) := by
      intro heq
      apply hij
      have hveq : vi = vj := Subtype.ext (hai.symm.trans (heq.trans haj))
      rw [hveq]
    have hlt := isDistIndepSet_iff.mp hK'ind
      (Finset.mem_coe.mpr (hai ▸ vi.2)) (Finset.mem_coe.mpr (haj ▸ vj.2)) hane
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlt

/-- The **cluster** assigned to representative index `i : Fin k`: the union of all closed
`r`-balls `G.metricBall (a j) r` for centers `j` mapped to `i` by `m`. -/
def clusterSet (G : SimpleGraph V) (r : ℕ) {k : ℕ} (a : Fin k → V) (m : Fin k → Fin k)
    (i : Fin k) : Set V :=
  ⋃ j ∈ Finset.univ.filter (fun j ↦ m j = i), G.metricBall (a j) r

/-- Definitional expansion of `SimpleGraph.clusterSet`. -/
theorem clusterSet_def (G : SimpleGraph V) (r : ℕ) {k : ℕ} (a : Fin k → V) (m : Fin k → Fin k)
    (i : Fin k) :
    G.clusterSet r a m i =
      ⋃ j ∈ Finset.univ.filter (fun j ↦ m j = i), G.metricBall (a j) r := rfl

/-- Membership characterization of `SimpleGraph.clusterSet`. -/
@[simp, grind =]
theorem mem_clusterSet_iff {G : SimpleGraph V} {r k : ℕ} {a : Fin k → V} {m : Fin k → Fin k}
    {i : Fin k} {v : V} :
    v ∈ G.clusterSet r a m i ↔ ∃ j : Fin k, m j = i ∧ G.edist (a j) v ≤ r := by
  simp [clusterSet]

/-- The clusters over `i ∈ I` partition the union of all closed `r`-balls around `a j`. -/
theorem biUnion_clusterSet_eq {G : SimpleGraph V} {r k : ℕ} {a : Fin k → V}
    {I : Finset (Fin k)} {m : Fin k → Fin k} (hm : ∀ j, m j ∈ I) :
    (⋃ i ∈ I, G.clusterSet r a m i) = ⋃ j : Fin k, G.metricBall (a j) r := by
  ext v
  simp only [Set.mem_iUnion, mem_clusterSet_iff, mem_metricBall_iff, exists_prop]
  exact ⟨fun ⟨_, _, j, _, hdist⟩ ↦ ⟨j, hdist⟩, fun ⟨j, hdist⟩ ↦ ⟨m j, hm j, j, rfl, hdist⟩⟩

/-- Every cluster `G.clusterSet r a m i` is contained in `G.metricBall (a i) (2 * R)`. -/
theorem clusterSet_subset_metricBall {G : SimpleGraph V} {r k R : ℕ} {a : Fin k → V}
    {I : Finset (Fin k)} {m : Fin k → Fin k} (hC : G.IsClusterAssignment r a R I m)
    (i : Fin k) :
    G.clusterSet r a m i ⊆ G.metricBall (a i) (2 * R) := by
  intro v hv
  obtain ⟨j, rfl, hjv⟩ := mem_clusterSet_iff.mp hv
  rw [mem_metricBall_iff]
  calc
    G.edist (a (m j)) v ≤ G.edist (a (m j)) (a j) + G.edist (a j) v := G.edist_triangle
    _ ≤ (R : ℕ∞) + (r : ℕ∞) := by
      rw [edist_comm (u := a (m j)) (v := a j)]
      exact add_le_add (hC.2.2.2.2 j) hjv
    _ ≤ (R : ℕ∞) + (R : ℕ∞) := add_le_add le_rfl (Nat.cast_le.mpr hC.1)
    _ = (2 * R : ℕ∞) := by ring

/-- Vertices lying in distinct `I`-clusters are at extended distance strictly greater than
`4 * R`. -/
theorem edist_gt_of_mem_clusterSet {G : SimpleGraph V} {r k R : ℕ} {a : Fin k → V}
    {I : Finset (Fin k)} {m : Fin k → Fin k} (hC : G.IsClusterAssignment r a R I m)
    {i₁ i₂ : Fin k} (hi₁ : i₁ ∈ I) (hi₂ : i₂ ∈ I) (hne : i₁ ≠ i₂)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ G.clusterSet r a m i₁) (hv₂ : v₂ ∈ G.clusterSet r a m i₂) :
    (4 * R : ℕ∞) < G.edist v₁ v₂ := by
  by_contra hle
  push Not at hle
  have h1 : G.edist (a i₁) v₁ ≤ (2 * R : ℕ∞) :=
    mem_metricBall_iff.mp (clusterSet_subset_metricBall hC i₁ hv₁)
  have h2 : G.edist (a i₂) v₂ ≤ (2 * R : ℕ∞) :=
    mem_metricBall_iff.mp (clusterSet_subset_metricBall hC i₂ hv₂)
  have htri : G.edist (a i₁) (a i₂) ≤ (8 * R : ℕ∞) := by
    calc
      G.edist (a i₁) (a i₂) ≤ G.edist (a i₁) v₁ + G.edist v₁ (a i₂) := G.edist_triangle
      _ ≤ G.edist (a i₁) v₁ + (G.edist v₁ v₂ + G.edist v₂ (a i₂)) :=
        add_le_add le_rfl G.edist_triangle
      _ ≤ (2 * R : ℕ∞) + ((4 * R : ℕ∞) + (2 * R : ℕ∞)) := by
        rw [edist_comm (u := v₂) (v := a i₂)]
        exact add_le_add h1 (add_le_add hle h2)
      _ = (8 * R : ℕ∞) := by ring
  exact not_lt_of_ge htri (hC.2.2.2.1 i₁ hi₁ i₂ hi₂ hne)

/-- Distinct `I`-clusters are pairwise disjoint. -/
theorem pairwiseDisjoint_clusterSet {G : SimpleGraph V} {r k R : ℕ} {a : Fin k → V}
    {I : Finset (Fin k)} {m : Fin k → Fin k} (hC : G.IsClusterAssignment r a R I m) :
    (I : Set (Fin k)).PairwiseDisjoint (G.clusterSet r a m) := by
  intro i₁ hi₁ i₂ hi₂ hne
  refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  have hlt := edist_gt_of_mem_clusterSet hC hi₁ hi₂ hne hv₁ hv₂
  simp at hlt

/-- **Far-element dichotomy** for cluster decompositions: given a cluster assignment `(R, I, m)`
for centers `a : Fin k → V` (`1 ≤ k`), a valid maximal `(4 * R)`-scattered size `s` in `X`,
and an annulus threshold `H ≥ 4 * R + r`, there exists a vertex `x ∈ X` strictly beyond distance
`r` from every `a i` if and only if either some such vertex lies in the annulus `≤ H`, or
strictly fewer than `s` clusters of `I` intersect `X`. -/
theorem exists_far_mem_iff_annulus_or_lt_clusters
    {r k R H : ℕ} {G : SimpleGraph V} {a : Fin k → V} {I : Finset (Fin k)}
    {m : Fin k → Fin k} {X : Set V} {s : ℕ∞}
    (hk : 1 ≤ k) (hC : G.IsClusterAssignment r a R I m)
    (hs : G.IsMaximalScatteredSize (4 * R) X s) (hH : 4 * R + r ≤ H) :
    (∃ x ∈ X, ∀ i : Fin k, (r : ℕ∞) < G.edist x (a i)) ↔
      (∃ x ∈ X, (∀ i : Fin k, (r : ℕ∞) < G.edist x (a i)) ∧ ∃ i : Fin k, G.edist x (a i) ≤ H) ∨
        ({i : Fin k | i ∈ I ∧ (G.clusterSet r a m i ∩ X).Nonempty}.encard < s) := by
  classical
  let J : Finset (Fin k) := I.filter fun i ↦ (G.clusterSet r a m i ∩ X).Nonempty
  have hJ_encard :
      {i : Fin k | i ∈ I ∧ (G.clusterSet r a m i ∩ X).Nonempty}.encard = (J.card : ℕ∞) := by
    have hset : {i : Fin k | i ∈ I ∧ (G.clusterSet r a m i ∩ X).Nonempty} = (J : Set (Fin k)) := by
      ext i; simp [J]
    rw [hset, Set.encard_coe_eq_coe_finsetCard]
  rw [hJ_encard]
  have hJI : ∀ {i}, i ∈ J → i ∈ I := fun hi ↦ (Finset.mem_filter.mp hi).1
  have hJX : ∀ {i}, i ∈ J → (G.clusterSet r a m i ∩ X).Nonempty :=
    fun hi ↦ (Finset.mem_filter.mp hi).2
  constructor
  · rintro ⟨x₀, hx₀X, hx₀far⟩
    by_cases hann :
        ∃ x ∈ X, (∀ i : Fin k, (r : ℕ∞) < G.edist x (a i)) ∧ ∃ i : Fin k, G.edist x (a i) ≤ H
    · exact Or.inl hann
    · refine Or.inr ?_
      have hno_ann : ∀ x ∈ X,
          (∀ i : Fin k, (r : ℕ∞) < G.edist x (a i)) → ∀ i : Fin k, (H : ℕ∞) < G.edist x (a i) := by
        intro x hxX hxfar i
        by_contra hle
        push Not at hle
        exact hann ⟨x, hxX, hxfar, i, hle⟩
      rcases hs with ⟨S, hSmax, rfl⟩ | ⟨rfl, _⟩
      · have hx₀H : ∀ i : Fin k, (H : ℕ∞) < G.edist x₀ (a i) := hno_ann x₀ hx₀X hx₀far
        obtain ⟨s₀, hs₀S, hs₀x₀⟩ :=
          Set.mem_iUnion₂.mp (hSmax.subset_biUnion_metricBall hx₀X)
        rw [mem_metricBall_iff] at hs₀x₀
        have hs₀_not_cl : ∀ i : Fin k, s₀ ∉ G.clusterSet r a m i := by
          intro i hs₀i
          obtain ⟨j, _, hjs₀⟩ := mem_clusterSet_iff.mp hs₀i
          have htri : G.edist x₀ (a j) ≤ (H : ℕ∞) := by
            calc
              G.edist x₀ (a j) ≤ G.edist x₀ s₀ + G.edist s₀ (a j) := G.edist_triangle
              _ ≤ (4 * R : ℕ∞) + (r : ℕ∞) := by
                rw [edist_comm (u := x₀) (v := s₀), edist_comm (u := s₀) (v := a j)]
                exact add_le_add hs₀x₀ hjs₀
              _ ≤ (H : ℕ∞) := by exact_mod_cast hH
          exact not_lt_of_ge htri (hx₀H j)
        have hS_hit : ∀ i : J, ∃ s ∈ S, s ∈ G.clusterSet r a m i.1 := by
          rintro ⟨i, hiJ⟩
          obtain ⟨y, hycl, hyX⟩ := hJX hiJ
          obtain ⟨si, hsiS, hsiy⟩ := Set.mem_iUnion₂.mp (hSmax.subset_biUnion_metricBall hyX)
          rw [mem_metricBall_iff] at hsiy
          obtain ⟨j₀, hj₀eq, hj₀y⟩ := mem_clusterSet_iff.mp hycl
          have hsi_near : ¬ ∀ j : Fin k, (r : ℕ∞) < G.edist si (a j) := by
            intro hfar
            have hHlt := hno_ann si (hSmax.subset hsiS) hfar j₀
            have htri : G.edist si (a j₀) ≤ (H : ℕ∞) := by
              calc
                G.edist si (a j₀) ≤ G.edist si y + G.edist y (a j₀) := G.edist_triangle
                _ ≤ (4 * R : ℕ∞) + (r : ℕ∞) := by
                  rw [edist_comm (u := y) (v := a j₀)]
                  exact add_le_add hsiy hj₀y
                _ ≤ (H : ℕ∞) := by exact_mod_cast hH
            exact not_lt_of_ge htri hHlt
          push Not at hsi_near
          obtain ⟨j, hj⟩ := hsi_near
          have hsi_cl : si ∈ G.clusterSet r a m (m j) :=
            mem_clusterSet_iff.mpr ⟨j, rfl, by rwa [edist_comm]⟩
          have hmji : m j = i := by
            by_contra hne
            have h1 : G.edist (a (m j)) si ≤ (2 * R : ℕ∞) :=
              mem_metricBall_iff.mp (clusterSet_subset_metricBall hC (m j) hsi_cl)
            have h2 : G.edist (a i) y ≤ (2 * R : ℕ∞) :=
              mem_metricBall_iff.mp (clusterSet_subset_metricBall hC i hycl)
            have htri : G.edist (a (m j)) (a i) ≤ (8 * R : ℕ∞) := by
              calc
                G.edist (a (m j)) (a i) ≤ G.edist (a (m j)) si + G.edist si (a i) :=
                  G.edist_triangle
                _ ≤ G.edist (a (m j)) si + (G.edist si y + G.edist y (a i)) :=
                  add_le_add le_rfl G.edist_triangle
                _ ≤ (2 * R : ℕ∞) + ((4 * R : ℕ∞) + (2 * R : ℕ∞)) := by
                  rw [edist_comm (u := y) (v := a i)]
                  exact add_le_add h1 (add_le_add hsiy h2)
                _ = (8 * R : ℕ∞) := by ring
            exact not_lt_of_ge htri (hC.2.2.2.1 (m j) (hC.2.2.1 j) i (hJI hiJ) hne)
          exact ⟨si, hsiS, hmji ▸ hsi_cl⟩
        let f : J → V := fun i ↦ (hS_hit i).choose
        have hf_inj : Function.Injective f := by
          intro i₁ i₂ heq
          by_contra hne
          have hne' : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
          have hdisj := pairwiseDisjoint_clusterSet hC (hJI i₁.2) (hJI i₂.2) hne'
          have hm₁ : f i₁ ∈ G.clusterSet r a m i₁.1 := (hS_hit i₁).choose_spec.2
          have hm₂ : f i₁ ∈ G.clusterSet r a m i₂.1 := heq ▸ (hS_hit i₂).choose_spec.2
          exact Set.disjoint_left.mp hdisj hm₁ hm₂
        let S_J : Finset V := Finset.univ.image f
        have hS_J_card : S_J.card = J.card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
        have hs₀_not_SJ : s₀ ∉ S_J := by
          intro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          exact hs₀_not_cl i.1 (hi ▸ (hS_hit i).choose_spec.2)
        have hsub : ((insert s₀ S_J : Finset V) : Set V) ⊆ S := by
          intro v hv
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvSJ
          · exact hs₀S
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvSJ
            exact (hS_hit i).choose_spec.1
        have hcard_le : ((J.card + 1 : ℕ) : ℕ∞) ≤ S.encard := by
          have hcard_ins : (insert s₀ S_J).card = J.card + 1 := by
            rw [Finset.card_insert_of_notMem hs₀_not_SJ, hS_J_card]
          rw [← hcard_ins, ← Set.encard_coe_eq_coe_finsetCard]
          exact Set.encard_le_encard hsub
        exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self J.card)) hcard_le
      · exact ENat.natCast_lt_top J.card
  · rintro (⟨x, hxX, hxfar, _⟩ | hlt)
    · exact ⟨x, hxX, hxfar⟩
    · by_contra hnone
      push Not at hnone
      have hcov_X : X ⊆ ⋃ i ∈ I, G.clusterSet r a m i := by
        rw [biUnion_clusterSet_eq hC.2.2.1]
        intro x hxX
        obtain ⟨i, hi⟩ := hnone x hxX
        exact Set.mem_iUnion.mpr ⟨i, by rwa [mem_metricBall_iff, edist_comm]⟩
      have hle_J : ∀ S : Set V, S ⊆ X → G.IsDistIndepSet (4 * R) S → S.encard ≤ (J.card : ℕ∞) := by
        intro S hSX hSind
        have hex : ∀ x ∈ S, ∃ i ∈ J, x ∈ G.clusterSet r a m i := by
          intro x hxS
          obtain ⟨i, hiI, hxi⟩ := Set.mem_iUnion₂.mp (hcov_X (hSX hxS))
          exact ⟨i, Finset.mem_filter.mpr ⟨hiI, ⟨x, hxi, hSX hxS⟩⟩, hxi⟩
        let g : V → Fin k := fun x ↦ if hx : x ∈ S then (hex x hx).choose else ⟨0, hk⟩
        have hg_maps : Set.MapsTo g S (J : Set (Fin k)) := by
          intro x hx
          dsimp [g]
          split_ifs
          exact Finset.mem_coe.mpr (hex x hx).choose_spec.1
        have hg_inj : Set.InjOn g S := by
          intro x₁ hx₁ x₂ hx₂ heq
          by_contra hne
          have hgi : g x₁ = g x₂ := heq
          have hm₁ : x₁ ∈ G.clusterSet r a m (g x₁) := by
            dsimp [g]; split_ifs; exact (hex x₁ hx₁).choose_spec.2
          have hm₂ : x₂ ∈ G.clusterSet r a m (g x₁) := by
            rw [hgi]; dsimp [g]; split_ifs; exact (hex x₂ hx₂).choose_spec.2
          have h1 : G.edist (a (g x₁)) x₁ ≤ (2 * R : ℕ∞) :=
            mem_metricBall_iff.mp (clusterSet_subset_metricBall hC _ hm₁)
          have h2 : G.edist (a (g x₁)) x₂ ≤ (2 * R : ℕ∞) :=
            mem_metricBall_iff.mp (clusterSet_subset_metricBall hC _ hm₂)
          have htri : G.edist x₁ x₂ ≤ (4 * R : ℕ∞) := by
            calc
              G.edist x₁ x₂ ≤ G.edist x₁ (a (g x₁)) + G.edist (a (g x₁)) x₂ :=
                G.edist_triangle
              _ ≤ (2 * R : ℕ∞) + (2 * R : ℕ∞) := by
                rw [edist_comm (u := x₁)]
                exact add_le_add h1 h2
              _ = (4 * R : ℕ∞) := by ring
          have hlt_ed := isDistIndepSet_iff.mp hSind hx₁ hx₂ hne
          exact not_lt_of_ge htri (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlt_ed)
        exact (Set.encard_le_encard_of_injOn hg_maps hg_inj).trans_eq
          (Set.encard_coe_eq_coe_finsetCard J)
      rcases hs with ⟨S, hSmax, rfl⟩ | ⟨rfl, hforall⟩
      · exact not_lt_of_ge (hle_J S hSmax.subset hSmax.isDistIndepSet) hlt
      · obtain ⟨S, hSmax, hSn⟩ := hforall (J.card + 1)
        have hle := hle_J S hSmax.subset hSmax.isDistIndepSet
        have hcontra := hSn.trans hle
        exact absurd (Nat.cast_le.mp hcontra) (by omega)

end ClusterPartition

/-! ### 6. Concrete Nontrivial Witnesses on `pathGraph` and `⊥ : SimpleGraph ℕ` -/

section Witnesses

private lemma edist_pathGraph_four_one_le_two (v : Fin 4) : (pathGraph 4).edist 1 v ≤ 2 := by
  fin_cases v
  · exact (edist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inr rfl))).le.trans (by norm_num)
  · simp
  · exact (edist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl rfl))).le.trans (by norm_num)
  · rw [edist_pathGraph]; norm_num

/-- In `P₄`, `{1}` is an inclusion-wise maximal `2`-scattered subset of `Set.univ` of size `1`. -/
theorem isMaximalDistIndepSetIn_pathGraph_four_two_singleton :
    (pathGraph 4).IsMaximalDistIndepSetIn 2 Set.univ ({1} : Set (Fin 4)) := by
  rw [isMaximalDistIndepSetIn_iff]
  refine ⟨Set.subset_univ _, isDistIndepSet_singleton _ _ _, fun x _ hx ↦ ?_⟩
  exfalso
  exact not_lt_of_ge (edist_pathGraph_four_one_le_two x) (hx 1 rfl)

/-- In `P₄`, `{0, 3}` is maximal `2`-scattered in `Set.univ` of size `2`. -/
theorem isMaximalDistIndepSetIn_pathGraph_four_two_endpoints :
    (pathGraph 4).IsMaximalDistIndepSetIn 2 Set.univ ({(0 : Fin 4), 3} : Set (Fin 4)) := by
  rw [isMaximalDistIndepSetIn_iff]
  refine ⟨Set.subset_univ _, isDistIndepSet_two_pathGraph_four_endpoints, fun x _ hx ↦ ?_⟩
  fin_cases x
  · exact Set.mem_insert _ _
  · exfalso
    have h01 := hx 0 (Set.mem_insert _ _)
    rw [edist_pathGraph] at h01; norm_num at h01
  · exfalso
    have h32 := hx 3 (Set.mem_insert_of_mem _ rfl)
    rw [edist_pathGraph] at h32; norm_num at h32
  · exact Set.mem_insert_of_mem _ rfl

/-- `P₄` exhibits multiple distinct valid maximal `2`-scattered sizes (`1` and `2`), while its
maximum `2`-scattered cardinality is `2`. -/
theorem isMaximalScatteredSize_pathGraph_four_two_one_and_two :
    (pathGraph 4).IsMaximalScatteredSize 2 Set.univ 1 ∧
      (pathGraph 4).IsMaximalScatteredSize 2 Set.univ 2 ∧
      (pathGraph 4).maxDistIndepEncard 2 Set.univ = 2 := by
  have h1 : (pathGraph 4).IsMaximalScatteredSize 2 Set.univ 1 := by
    simpa using isMaximalDistIndepSetIn_pathGraph_four_two_singleton.isMaximalScatteredSize
  have h2 : (pathGraph 4).IsMaximalScatteredSize 2 Set.univ 2 := by
    have hs := isMaximalDistIndepSetIn_pathGraph_four_two_endpoints.isMaximalScatteredSize
    simpa [Set.encard_pair (by decide : (0 : Fin 4) ≠ 3)] using hs
  have hmax : (pathGraph 4).maxDistIndepEncard 2 Set.univ = 2 := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun S ↦ ?_
      have hfin : (S.1 : Set (Fin 4)).Finite := Set.toFinite _
      have hcard : hfin.toFinset.card ≤ 2 := by
        have hind : (pathGraph 4).IsDistIndepSet 2 (hfin.toFinset : Set (Fin 4)) := by
          simpa using S.2.2
        exact hind.card_le_distIndepNum.trans_eq distIndepNum_pathGraph_four_two
      rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_le.mpr hcard
    · have hle := encard_le_maxDistIndepEncard (Set.subset_univ {(0 : Fin 4), 3})
        isDistIndepSet_two_pathGraph_four_endpoints
      simpa [Set.encard_pair (by decide : (0 : Fin 4) ≠ 3)] using hle
  exact ⟨h1, h2, hmax⟩

/-- In `P₅`, `{0, 4}` is `1`-scattered in `Set.univ` yet is NOT inclusion-wise maximal (since `2`
is at distance `2 > 1` from both `0` and `4`). -/
theorem not_isMaximalDistIndepSetIn_pathGraph_five_one_endpoints :
    ¬ (pathGraph 5).IsMaximalDistIndepSetIn 1 Set.univ ({(0 : Fin 5), 4} : Set (Fin 5)) := by
  rw [isMaximalDistIndepSetIn_iff]
  rintro ⟨_, _, hcov⟩
  have hmem : (2 : Fin 5) ∈ ({(0 : Fin 5), 4} : Set (Fin 5)) := by
    refine hcov 2 (Set.mem_univ _) fun s hs ↦ ?_
    rcases hs with rfl | rfl
    · rw [edist_pathGraph]; norm_num
    · rw [edist_pathGraph]; norm_num
  simp at hmem

/-- Concrete cluster-partition and far-element dichotomy witness on `P₁₅`: centers `a = ![1, 13]`
at radius `r = 1` admit the trivial cluster assignment `(R = 1, I = {0, 1}, m = id)`, and
for `X = {0, 1, 2, 7, 12, 13, 14}` and `H = 5`, vertex `7 ∈ X` lies outside both `1`-balls
and outside the `H`-annulus, matching the strictly larger maximal `4`-scattered size `3 > 2`. -/
theorem exists_far_mem_pathGraph_fifteen_witness :
    let G := pathGraph 15
    let a : Fin 2 → Fin 15 := ![1, 13]
    let X : Set (Fin 15) := {0, 1, 2, 7, 12, 13, 14}
    G.IsClusterAssignment 1 a 1 Finset.univ id ∧
      (∃ x ∈ X, ∀ i : Fin 2, (1 : ℕ∞) < G.edist x (a i)) ∧
      (¬ ∃ x ∈ X, (∀ i : Fin 2, (1 : ℕ∞) < G.edist x (a i)) ∧
        ∃ i : Fin 2, G.edist x (a i) ≤ 5) ∧
      {i : Fin 2 | (G.clusterSet 1 a id i ∩ X).Nonempty}.encard = 2 ∧
      G.IsMaximalScatteredSize 4 X 3 := by
  intro G a X
  have hC : G.IsClusterAssignment 1 a 1 Finset.univ id := by
    refine ⟨le_rfl, by simp, fun j ↦ Finset.mem_univ j, fun i _ j _ hij ↦ ?_, fun j ↦ by simp⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simp [a, G]; norm_num
    · simp [a, G]; norm_num
    · exact False.elim (hij rfl)
  have hfar : ∃ x ∈ X, ∀ i : Fin 2, (1 : ℕ∞) < G.edist x (a i) := by
    refine ⟨7, by simp [X], fun i ↦ ?_⟩
    fin_cases i <;> simp [a, G, edist_pathGraph]
  have hno_ann : ¬ ∃ x ∈ X, (∀ i : Fin 2, (1 : ℕ∞) < G.edist x (a i)) ∧
      ∃ i : Fin 2, G.edist x (a i) ≤ 5 := by
    rintro ⟨x, hxX, hxfar, i, hxi⟩
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hxX
    rcases hxX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := hxfar 0; simp [a, G, edist_pathGraph] at h0
    · have h0 := hxfar 0; simp [a, G] at h0
    · have h0 := hxfar 0; simp [a, G, edist_pathGraph] at h0
    · fin_cases i <;> (simp [a, G] at hxi; norm_num at hxi)
    · have h1 := hxfar 1; simp [a, G, edist_pathGraph] at h1
    · have h1 := hxfar 1; simp [a, G] at h1
    · have h1 := hxfar 1; simp [a, G, edist_pathGraph] at h1
  have hcl_card : {i : Fin 2 | (G.clusterSet 1 a id i ∩ X).Nonempty}.encard = 2 := by
    have hall : {i : Fin 2 | (G.clusterSet 1 a id i ∩ X).Nonempty} = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      fin_cases i
      · refine ⟨1, mem_clusterSet_iff.mpr ⟨0, rfl, by simp [a]⟩, by simp [X]⟩
      · refine ⟨13, mem_clusterSet_iff.mpr ⟨1, rfl, by simp [a]⟩, by simp [X]⟩
    rw [hall, Set.encard_univ]
    simp
  have hS : G.IsMaximalDistIndepSetIn 4 X ({(0 : Fin 15), 7, 14} : Set (Fin 15)) := by
    rw [isMaximalDistIndepSetIn_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [X]
    · rw [isDistIndepSet_iff]
      intro u hu v hv huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact False.elim (huv rfl) | (simp [G]; norm_num)
    · intro x hxX hx
      simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hxX
      rcases hxX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exfalso; have h := hx 0 (by simp); simp [G, edist_pathGraph] at h
      · exfalso; have h := hx 0 (by simp); simp [G, edist_pathGraph] at h
      · simp
      · exfalso; have h := hx 14 (by simp); simp [G, edist_pathGraph] at h
      · exfalso; have h := hx 14 (by simp); simp [G, edist_pathGraph] at h
      · simp
  have hSsize : G.IsMaximalScatteredSize 4 X 3 := by
    have hs := hS.isMaximalScatteredSize
    have hcard : ({(0 : Fin 15), 7, 14} : Set (Fin 15)).encard = 3 := by
      have hfin : ({(0 : Fin 15), 7, 14} : Finset (Fin 15)).card = 3 := by decide
      simpa using (Set.encard_coe_eq_coe_finsetCard {(0 : Fin 15), 7, 14}).trans
        (congrArg Nat.cast hfin)
    exact hcard ▸ hs
  exact ⟨hC, hfar, hno_ann, hcl_card, hSsize⟩

/-- On the infinite edgeless graph `⊥ : SimpleGraph ℕ`, the unique inclusion-wise maximal
`r`-scattered subset in `X` is `X` itself. -/
theorem isMaximalDistIndepSetIn_bot_nat_iff (r : ℕ) (X S : Set ℕ) :
    (⊥ : SimpleGraph ℕ).IsMaximalDistIndepSetIn r X S ↔ S = X := by
  rw [isMaximalDistIndepSetIn_iff]
  constructor
  · rintro ⟨hSX, _, hcov⟩
    refine Set.Subset.antisymm hSX fun x hxX ↦ ?_
    by_cases hxS : x ∈ S
    · exact hxS
    · refine hcov x hxX fun s hsS ↦ ?_
      rw [edist_bot_of_ne (fun h : s = x ↦ hxS (h ▸ hsS))]
      exact ENat.natCast_lt_top r
  · rintro rfl
    refine ⟨Set.Subset.rfl, isDistIndepSet_bot r S, fun _ hxS _ ↦ hxS⟩

/-- On `⊥ : SimpleGraph ℕ`, `maxDistIndepEncard r Set.univ = ⊤`, `IsMaximalScatteredSize r
Set.univ ⊤` holds, and `{0, 1}` admits a cluster assignment with far vertex `2 ∈ Set.univ`. -/
theorem bot_nat_scattered_witness (r : ℕ) :
    (⊥ : SimpleGraph ℕ).maxDistIndepEncard r Set.univ = ⊤ ∧
      (⊥ : SimpleGraph ℕ).IsMaximalScatteredSize r Set.univ ⊤ ∧
      (⊥ : SimpleGraph ℕ).IsClusterAssignment r ![0, 1] r Finset.univ id := by
  have hmax : (⊥ : SimpleGraph ℕ).maxDistIndepEncard r Set.univ = ⊤ := by
    have hle := encard_le_maxDistIndepEncard (G := (⊥ : SimpleGraph ℕ)) (r := r)
      (Set.subset_univ Set.univ) (isDistIndepSet_bot r Set.univ)
    rw [Set.encard_univ, ENat.card_eq_top_of_infinite] at hle
    exact top_le_iff.mp hle
  have hsize : (⊥ : SimpleGraph ℕ).IsMaximalScatteredSize r Set.univ ⊤ := by
    refine Or.inl ⟨Set.univ, (isMaximalDistIndepSetIn_bot_nat_iff r Set.univ Set.univ).mpr rfl, ?_⟩
    rw [Set.encard_univ, ENat.card_eq_top_of_infinite]
  have hC : (⊥ : SimpleGraph ℕ).IsClusterAssignment r ![0, 1] r Finset.univ id := by
    refine ⟨le_rfl, Nat.le_mul_of_pos_left r (Nat.pow_pos (by decide : 0 < 9)),
      fun j ↦ Finset.mem_univ j, fun i _ j _ hij ↦ ?_, fun j ↦ by simp⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · dsimp
      rw [edist_bot_of_ne (by decide : (0 : ℕ) ≠ 1)]
      exact ENat.natCast_lt_top _
    · dsimp
      rw [edist_bot_of_ne (by decide : (1 : ℕ) ≠ 0)]
      exact ENat.natCast_lt_top _
    · exact False.elim (hij rfl)
  exact ⟨hmax, hsize, hC⟩

end Witnesses

end SimpleGraph
