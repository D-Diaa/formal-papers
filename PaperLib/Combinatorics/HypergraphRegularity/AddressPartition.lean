module

public import PaperLib.Combinatorics.HypergraphRegularity.AddressSpace
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicPartition
public import TauCeti.Combinatorics.Hypergraph.Complex.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Address-Indexed Polyadic Partition Families

Indexed polyadic partition families (`PartitePartitionFamily k a V`), `a`-labellings, polyads,
cells, complexes, bijections, and the inductive construction criterion (`ofAddressIndexed`).
-/

public section

open Finset

namespace TauCeti

private lemma exists_subset_between {α : Type*} {s t : Finset α} (hst : s ⊆ t) {n : ℕ}
    (h1 : #s ≤ n) (h2 : n ≤ #t) : ∃ u, s ⊆ u ∧ u ⊆ t ∧ #u = n := by
  classical
  obtain ⟨w, hw, hwc⟩ := exists_subset_card_eq (s := t \ s) (n := n - #s)
    (by rw [card_sdiff_of_subset hst]; omega)
  exact ⟨s ∪ w, subset_union_left, union_subset hst (hw.trans sdiff_subset),
    by rw [card_union_of_disjoint (disjoint_sdiff.mono_right hw), hwc]; omega⟩

private lemma down_closed_of_step {V : Type*} {r : ℕ} (F : (i : ℕ) → i ≤ r → Finset (Finset V))
    (hcard : ∀ i (hi : i ≤ r), ∀ s ∈ F i hi, #s = i)
    (hstep : ∀ i (hi : i ≤ r), 1 ≤ i → ∀ s ∈ F i hi, ∀ u ⊆ s, #u = i - 1 →
      u ∈ F (i - 1) (by omega)) :
    ∀ i (hi : i ≤ r), ∀ s ∈ F i hi, ∀ t ⊆ s, ∀ htr : #t ≤ r, t ∈ F #t htr := by
  intro i hi s hs t hts htr; have hsc := hcard i hi s hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hsc ▸ card_le_card hts)
  induction d generalizing i s with
  | zero => obtain rfl : t = s := eq_of_subset_of_card_le hts (by omega); simpa [hsc] using hs
  | succ d ihd =>
    obtain ⟨u, htu, hus, huc⟩ := exists_subset_between (n := i - 1) hts (by omega) (by omega)
    exact ihd (i - 1) (by omega) u (hstep i hi (by omega) s hs u hus huc) htu huc (by omega)

/-! ### Crossing edges, clusters, and polyadic families of partitions -/

/-- Set of cluster indices met by `e`. -/
def clusterSetOf {V : Type*} [DecidableEq V] {m : ℕ} (cluster : Fin m → Finset V) (e : Finset V) :
    Finset (Fin m) := univ.filter fun i ↦ (e ∩ cluster i).Nonempty

@[simp, grind =] lemma mem_clusterSetOf {V : Type*} [DecidableEq V] {m : ℕ}
    {cluster : Fin m → Finset V} {e : Finset V} {i : Fin m} :
    i ∈ clusterSetOf cluster e ↔ (e ∩ cluster i).Nonempty := by simp [clusterSetOf]

lemma clusterSetOf_mono {V : Type*} [DecidableEq V] {m : ℕ} {cluster : Fin m → Finset V}
    {e₁ e₂ : Finset V} (h : e₁ ⊆ e₂) : clusterSetOf cluster e₁ ⊆ clusterSetOf cluster e₂ :=
  fun _ hs ↦ mem_clusterSetOf.mpr ((mem_clusterSetOf.mp hs).mono (inter_subset_inter_right h))

section CrossingAndPartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Crossing `j`-subsets of `V` meeting each indexed cluster `cluster i` in at most one vertex. -/
def crossEdgesOf {m : ℕ} (cluster : Fin m → Finset V) (j : ℕ) : Finset (Finset V) :=
  (univ.powersetCard j).filter fun e ↦ ∀ i : Fin m, #(e ∩ cluster i) ≤ 1

@[simp] lemma mem_crossEdgesOf {m : ℕ} {cluster : Fin m → Finset V} {j : ℕ}
    {e : Finset V} : e ∈ crossEdgesOf cluster j ↔ #e = j ∧ ∀ i : Fin m, #(e ∩ cluster i) ≤ 1 := by
  simp [crossEdgesOf]

/-- Crossing `ℓ`-cliques supported by a `j`-graph `G` relative to `cluster`. -/
def crossCliquesOf {m : ℕ} (cluster : Fin m → Finset V) (j ℓ : ℕ) (G : Finset (Finset V)) :
    Finset (Finset V) := supportedCliques univ j ℓ G ∩ crossEdgesOf cluster ℓ

@[simp, grind =] lemma mem_crossCliquesOf {m : ℕ} {cluster : Fin m → Finset V} {j ℓ : ℕ}
    {G : Finset (Finset V)} {M : Finset V} :
    M ∈ crossCliquesOf cluster j ℓ G ↔ M ∈ crossEdgesOf cluster ℓ ∧ M.powersetCard j ⊆ G := by
  simp only [crossCliquesOf, mem_inter, mem_supportedCliques, mem_powersetCard, subset_univ,
    true_and, mem_crossEdgesOf]; tauto

/-- `Finpartition (univ : Finset V)` associated to a pairwise-disjoint nonempty cover `cluster`. -/
def finpartitionOfCluster {m : ℕ} (cluster : Fin m → Finset V)
    (hdisj : Pairwise fun s t ↦ Disjoint (cluster s) (cluster t))
    (hne : ∀ s, (cluster s).Nonempty) (hcov : univ.biUnion cluster = univ) :
    Finpartition (univ : Finset V) where
  parts := univ.image cluster
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hneAB ↦ by
    rcases mem_image.mp hA with ⟨s, _, rfl⟩; rcases mem_image.mp hB with ⟨t, _, rfl⟩
    exact hdisj fun h ↦ hneAB (congrArg cluster h)
  sup_parts := by
    ext v; simp only [mem_sup, id_eq, mem_image, mem_univ, true_and, iff_true]
    rcases mem_biUnion.mp (hcov.symm ▸ mem_univ v) with ⟨s, _, hs⟩; exact ⟨cluster s, ⟨s, rfl⟩, hs⟩
  bot_notMem := fun h ↦ let ⟨s, _, hs⟩ := mem_image.mp h; (hne s).ne_empty (hs.trans bot_eq_empty)

/-- Bridge between `crossEdgesOf cluster j` and `PolyadicPartition.crossEdges`. -/
lemma crossEdgesOf_eq_crossEdges {m : ℕ} (cluster : Fin m → Finset V)
    (hdisj : Pairwise fun s t ↦ Disjoint (cluster s) (cluster t))
    (hne : ∀ s, (cluster s).Nonempty) (hcov : univ.biUnion cluster = univ) (j : ℕ) :
    crossEdgesOf cluster j = crossEdges (finpartitionOfCluster cluster hdisj hne hcov) j := by
  ext e; simp [mem_crossEdges, finpartitionOfCluster]

/-- Bridge between `crossCliquesOf cluster (j - 1) j` and `polyadSupportedCliques`. -/
lemma crossCliquesOf_eq_polyadSupportedCliques {m : ℕ} (cluster : Fin m → Finset V)
    (hdisj : Pairwise fun s t ↦ Disjoint (cluster s) (cluster t))
    (hne : ∀ s, (cluster s).Nonempty) (hcov : univ.biUnion cluster = univ) (j : ℕ)
    (G : Finset (Finset V)) :
    crossCliquesOf cluster (j - 1) j G =
      polyadSupportedCliques (finpartitionOfCluster cluster hdisj hne hcov) j G := by
  ext M; simp only [crossCliquesOf, mem_inter, mem_polyadSupportedCliques,
    crossEdgesOf_eq_crossEdges cluster hdisj hne hcov]

/-- For `2 ≤ j ≤ ℓ` and `G ⊆ crossEdgesOf cluster j`, `crossCliquesOf` equals `supportedCliques`. -/
lemma crossCliquesOf_eq_supportedCliques {m : ℕ} {cluster : Fin m → Finset V} {j ℓ : ℕ}
    (hj : 2 ≤ j) (hjℓ : j ≤ ℓ) {G : Finset (Finset V)} (hG : G ⊆ crossEdgesOf cluster j) :
    crossCliquesOf cluster j ℓ G = supportedCliques univ j ℓ G := by
  ext M; simp only [mem_crossCliquesOf, mem_supportedCliques, mem_powersetCard, subset_univ,
    true_and, mem_crossEdgesOf]
  refine ⟨fun ⟨⟨hc, _⟩, hs⟩ ↦ ⟨hc, hs⟩, fun ⟨hc, hs⟩ ↦ ⟨⟨hc, fun i ↦ ?_⟩, hs⟩⟩
  by_contra hgt; push Not at hgt; obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
  have hsub2 : {u, v} ⊆ M := fun w hw ↦ (mem_insert.mp hw).elim
    (fun h ↦ h ▸ (mem_inter.mp hu).1) (fun h ↦ (mem_singleton.mp h) ▸ (mem_inter.mp hv).1)
  obtain ⟨e, he2, heM, hec⟩ := exists_subset_between (n := j) hsub2
    (by rw [card_pair huv]; exact hj) (by omega)
  have hle := (mem_crossEdgesOf.mp (hG (hs (mem_powersetCard.mpr ⟨heM, hec⟩)))).2 i
  have h2le : 2 ≤ #(e ∩ cluster i) := by
    rw [← card_pair huv]; exact card_le_card fun w hw ↦ mem_inter.mpr ⟨he2 hw,
      (mem_insert.mp hw).elim (fun h ↦ h ▸ (mem_inter.mp hu).2)
        (fun h ↦ (mem_singleton.mp h) ▸ (mem_inter.mp hv).2)⟩
  omega

/-- Auxiliary `i`-polyad of `J` defined directly from `cluster` and `parts`. -/
def polyadOfSetAux {m : ℕ} (cluster : Fin m → Finset V)
    (parts : ℕ → Finset (Finset (Finset V))) (i : ℕ) (J : Finset V) : Finset (Finset V) :=
  if i = 1 then (clusterSetOf cluster J).biUnion fun s ↦ (cluster s).powersetCard 1
  else ((parts i).filter fun C ↦ (C ∩ J.powersetCard i).Nonempty).biUnion id

/-- Auxiliary family of all `j`-polyads generated by crossing `(j + 1)`-sets. -/
def polyadsAux {m : ℕ} (cluster : Fin m → Finset V)
    (parts : ℕ → Finset (Finset (Finset V))) (j : ℕ) : Finset (Finset (Finset V)) :=
  (crossEdgesOf cluster (j + 1)).image (polyadOfSetAux cluster parts j)

end CrossingAndPartitions

/-- A `(k - 1)`-family of partitions `P(k - 1, a)` on `V` with `a 1 ≥ k` indexed vertex clusters
and partitions `parts j` (`2 ≤ j ≤ k - 1`) refining supported cliques of `(j - 1)`-polyads into
`a j` nonempty cells each. -/
structure PartitePartitionFamily (k : ℕ) (a : ℕ → ℕ) (V : Type*) [Fintype V] [DecidableEq V] where
  two_le_k : 2 ≤ k
  k_le_a1 : k ≤ a 1
  /-- The indexed vertex clusters `V_1, ..., V_{a 1}` partitioning `V`. -/
  cluster : Fin (a 1) → Finset V
  cluster_disjoint : Pairwise fun s t ↦ Disjoint (cluster s) (cluster t)
  cluster_nonempty : ∀ s, (cluster s).Nonempty
  cluster_cover : univ.biUnion cluster = univ
  /-- The level-`j` partition cells `P^{(j)}` for `2 ≤ j ≤ k - 1`. -/
  parts : ℕ → Finset (Finset (Finset V))
  parts_nonempty : ∀ j ∈ Icc 2 (k - 1), ∀ C ∈ parts j, C.Nonempty
  parts_disjoint : ∀ j ∈ Icc 2 (k - 1), (parts j : Set (Finset (Finset V))).PairwiseDisjoint id
  parts_cover : ∀ j ∈ Icc 2 (k - 1), (parts j).biUnion id = crossEdgesOf cluster j
  parts_refines : ∀ j ∈ Icc 2 (k - 1), ∀ C ∈ parts j,
    ∃ Phat ∈ polyadsAux cluster parts (j - 1), C ⊆ crossCliquesOf cluster (j - 1) j Phat
  parts_card_in_polyad : ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyadsAux cluster parts (j - 1),
    #((parts j).filter fun C ↦ C ⊆ crossCliquesOf cluster (j - 1) j Phat) = a j
namespace PartitePartitionFamily

/-- `P` is `T`-bounded if `a i ≤ T` for all `i ∈ Icc 1 (k - 1)`. -/
def IsBounded {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {a : ℕ → ℕ}
    (_P : PartitePartitionFamily k a V) (T : ℕ) : Prop := ∀ i ∈ Icc 1 (k - 1), a i ≤ T

lemma isBounded_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {a : ℕ → ℕ}
    {P : PartitePartitionFamily k a V} {T : ℕ} :
    P.IsBounded T ↔ ∀ i ∈ Icc 1 (k - 1), a i ≤ T := by rfl

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {a : ℕ → ℕ}
  (P : PartitePartitionFamily k a V)

/-- The `i`-polyad `\hat{P}^{(i)}(J)` of a vertex set `J`. -/
def polyadOfSet (i : ℕ) (J : Finset V) : Finset (Finset V) := polyadOfSetAux P.cluster P.parts i J

/-- The family `\hat{𝒫}^{(j)}` of all `j`-polyads. -/
def polyads (j : ℕ) : Finset (Finset (Finset V)) := polyadsAux P.cluster P.parts j

/-- The cell `P^{(j)}(e)` containing a crossing `j`-set `e` (or cluster 1-graph for `j = 1`). -/
def cellOfEdge (j : ℕ) (e : Finset V) : Finset (Finset V) :=
  if j = 1 then (clusterSetOf P.cluster e).biUnion fun s ↦ (P.cluster s).powersetCard 1
  else ((P.parts j).filter (e ∈ ·)).biUnion id

private lemma polyadOfSet_def (i : ℕ) (J : Finset V) :
    P.polyadOfSet i J = polyadOfSetAux P.cluster P.parts i J := rfl

lemma existsUnique_cluster_mem (v : V) : ∃! s : Fin (a 1), v ∈ P.cluster s := by
  rcases mem_biUnion.mp (P.cluster_cover.symm ▸ mem_univ v) with ⟨s, _, hvs⟩
  exact ⟨s, hvs, fun t hvt ↦ by_contra fun hne ↦ disjoint_left.mp (P.cluster_disjoint hne) hvt hvs⟩

lemma card_clusterSetOf {j : ℕ} {e : Finset V} (he : e ∈ crossEdgesOf P.cluster j) :
    #(clusterSetOf P.cluster e) = j := by
  rcases mem_crossEdgesOf.mp he with ⟨hec, hle⟩
  have hbi : (clusterSetOf P.cluster e).biUnion (fun s ↦ e ∩ P.cluster s) = e := by
    ext v; simp only [mem_biUnion, mem_clusterSetOf, mem_inter]
    exact ⟨fun ⟨_, _, hv, _⟩ ↦ hv, fun hv ↦ let ⟨s, hvs, _⟩ := P.existsUnique_cluster_mem v
      ⟨s, ⟨v, mem_inter.mpr ⟨hv, hvs⟩⟩, hv, hvs⟩⟩
  calc #(clusterSetOf P.cluster e) = ∑ s ∈ clusterSetOf P.cluster e, #(e ∩ P.cluster s) := by
        rw [card_eq_sum_ones]; exact sum_congr rfl fun s hs ↦
          (le_antisymm (hle s) (card_pos.mpr (mem_clusterSetOf.mp hs))).symm
    _ = #((clusterSetOf P.cluster e).biUnion fun s ↦ e ∩ P.cluster s) :=
        (card_biUnion fun _ _ _ _ h ↦
          (P.cluster_disjoint h).mono inter_subset_right inter_subset_right).symm
    _ = j := by rw [hbi, hec]

lemma subset_mem_crossEdgesOf {j : ℕ} {e e' : Finset V} (he : e ∈ crossEdgesOf P.cluster j)
    (hsub : e' ⊆ e) : e' ∈ crossEdgesOf P.cluster #e' :=
  mem_crossEdgesOf.mpr ⟨rfl, fun i ↦
    (card_le_card (inter_subset_inter_right hsub)).trans ((mem_crossEdgesOf.mp he).2 i)⟩

private lemma mem_crossEdgesOf_sub {i j : ℕ} {J I : Finset V}
    (hJ : J ∈ crossEdgesOf P.cluster j) (hI : I ∈ J.powersetCard i) :
    I ∈ crossEdgesOf P.cluster i :=
  (mem_powersetCard.mp hI).2 ▸ P.subset_mem_crossEdgesOf hJ (mem_powersetCard.mp hI).1

private lemma exists_insert_crossEdge {i ℓ : ℕ} (hiℓ : i + 1 ≤ ℓ) {L I : Finset V}
    (hL : L ∈ crossEdgesOf P.cluster ℓ) (hIL : I ∈ L.powersetCard i) :
    ∃ K ∈ crossEdgesOf P.cluster (i + 1), I ⊆ K ∧ K ⊆ L := by
  obtain ⟨v, hv⟩ : (L \ I).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (mem_powersetCard.mp hIL).1,
      (mem_crossEdgesOf.mp hL).1, (mem_powersetCard.mp hIL).2]; omega
  have hKL : insert v I ⊆ L := insert_subset (mem_sdiff.mp hv).1 (mem_powersetCard.mp hIL).1
  refine ⟨insert v I, ?_, subset_insert v I, hKL⟩
  have h := P.subset_mem_crossEdgesOf hL hKL
  rwa [card_insert_of_notMem (mem_sdiff.mp hv).2, (mem_powersetCard.mp hIL).2] at h

/-- Vertices of `e` lying in clusters `S`. -/
def subEdgeOfClusters (e : Finset V) (S : Finset (Fin (a 1))) : Finset V :=
  e.filter fun v ↦ ∃ s ∈ S, v ∈ P.cluster s

lemma subEdgeOfClusters_spec {j : ℕ} {e : Finset V} (he : e ∈ crossEdgesOf P.cluster j)
    {S : Finset (Fin (a 1))} (hS : S ⊆ clusterSetOf P.cluster e) :
    P.subEdgeOfClusters e S ⊆ e ∧ clusterSetOf P.cluster (P.subEdgeOfClusters e S) = S ∧
      #(P.subEdgeOfClusters e S) = #S := by
  have hsub : P.subEdgeOfClusters e S ⊆ e := filter_subset _ _
  have hcl : clusterSetOf P.cluster (P.subEdgeOfClusters e S) = S := by
    ext s; simp only [mem_clusterSetOf]
    exact ⟨fun ⟨v, hv⟩ ↦ let ⟨t, htS, hvt⟩ := (mem_filter.mp (mem_inter.mp hv).1).2
      (P.existsUnique_cluster_mem v).unique (mem_inter.mp hv).2 hvt ▸ htS,
      fun hsS ↦ let ⟨v, hv⟩ := mem_clusterSetOf.mp (hS hsS)
      ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hv).1, ⟨s, hsS, (mem_inter.mp hv).2⟩⟩,
        (mem_inter.mp hv).2⟩⟩⟩
  exact ⟨hsub, hcl, (P.card_clusterSetOf (P.subset_mem_crossEdgesOf he hsub)).symm.trans
    (congrArg card hcl)⟩

lemma eq_of_subset_of_clusterSetOf_eq {j : ℕ} {e e₁ e₂ : Finset V}
    (he : e ∈ crossEdgesOf P.cluster j) (h₁ : e₁ ⊆ e) (h₂ : e₂ ⊆ e)
    (hcl : clusterSetOf P.cluster e₁ = clusterSetOf P.cluster e₂) : e₁ = e₂ := by
  have hdir : ∀ {a b : Finset V}, a ⊆ e → b ⊆ e →
      clusterSetOf P.cluster a ⊆ clusterSetOf P.cluster b → a ⊆ b := fun ha hb hsub v hv ↦ by
    obtain ⟨s, hvs, _⟩ := P.existsUnique_cluster_mem v
    obtain ⟨w, hw⟩ := mem_clusterSetOf.mp (hsub (mem_clusterSetOf.mpr ⟨v, mem_inter.mpr ⟨hv, hvs⟩⟩))
    exact (card_le_one.mp ((mem_crossEdgesOf.mp he).2 s) v (mem_inter.mpr ⟨ha hv, hvs⟩) w
      (mem_inter.mpr ⟨hb (mem_inter.mp hw).1, (mem_inter.mp hw).2⟩)) ▸ (mem_inter.mp hw).1
  exact Subset.antisymm (hdir h₁ h₂ hcl.subset) (hdir h₂ h₁ hcl.symm.subset)

lemma exists_crossEdge_clusterSetOf (S : Finset (Fin (a 1))) :
    ∃ e ∈ crossEdgesOf P.cluster #S, clusterSetOf P.cluster e = S := by
  let f : Fin (a 1) → V := fun s ↦ (P.cluster_nonempty s).choose
  have hf : ∀ s, f s ∈ P.cluster s := fun s ↦ (P.cluster_nonempty s).choose_spec
  have hinj : Function.Injective f := fun s t h ↦
    (P.existsUnique_cluster_mem (f s)).unique (hf s) (h ▸ hf t)
  refine ⟨S.image f, mem_crossEdgesOf.mpr ⟨card_image_of_injective S hinj, fun i ↦
    card_le_one.mpr fun u hu v hv ↦ ?_⟩, ?_⟩
  · rcases mem_image.mp (mem_inter.mp hu).1 with ⟨s, _, rfl⟩
    rcases mem_image.mp (mem_inter.mp hv).1 with ⟨t, _, rfl⟩
    exact congrArg f (((P.existsUnique_cluster_mem (f s)).unique (hf s) (mem_inter.mp hu).2).trans
      ((P.existsUnique_cluster_mem (f t)).unique (hf t) (mem_inter.mp hv).2).symm)
  · ext s; simp only [mem_clusterSetOf]
    exact ⟨fun ⟨v, hv⟩ ↦ let ⟨t, htS, htv⟩ := mem_image.mp (mem_inter.mp hv).1
      (P.existsUnique_cluster_mem (f t)).unique (htv ▸ (mem_inter.mp hv).2) (hf t) ▸ htS,
      fun hsS ↦ ⟨f s, mem_inter.mpr ⟨mem_image_of_mem f hsS, hf s⟩⟩⟩

lemma cellOfEdge_eq_of_mem {j : ℕ} (hj : j ∈ Icc 2 (k - 1)) {C : Finset (Finset V)}
    (hC : C ∈ P.parts j) {e : Finset V} (he : e ∈ C) : P.cellOfEdge j e = C := by
  have hfilt : (P.parts j).filter (e ∈ ·) = {C} := by
    ext D; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hD, heD⟩ ↦ by_contra fun hne ↦
      disjoint_left.mp (P.parts_disjoint j hj hD hC hne) heD he, fun h ↦ h ▸ ⟨hC, he⟩⟩
  simp [cellOfEdge, show j ≠ 1 by have := (mem_Icc.mp hj).1; omega, hfilt]

lemma cellOfEdge_mem {j : ℕ} (hj : j ∈ Icc 2 (k - 1)) {e : Finset V}
    (he : e ∈ crossEdgesOf P.cluster j) : P.cellOfEdge j e ∈ P.parts j ∧ e ∈ P.cellOfEdge j e := by
  rw [← P.parts_cover j hj] at he; rcases mem_biUnion.mp he with ⟨C, hC, heC⟩
  rw [P.cellOfEdge_eq_of_mem hj hC heC]; exact ⟨hC, heC⟩

lemma polyadOfSet_eq_biUnion_cellOfEdge {i j : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k - 1)
    {J : Finset V} (hJ : J ∈ crossEdgesOf P.cluster j) :
    P.polyadOfSet i J = (J.powersetCard i).biUnion (P.cellOfEdge i) := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · ext e; simp only [polyadOfSet, polyadOfSetAux, cellOfEdge, ↓reduceIte, mem_biUnion,
      mem_clusterSetOf, mem_powersetCard]
    exact ⟨fun ⟨s, ⟨v, hv⟩, hes⟩ ↦ ⟨{v}, ⟨singleton_subset_iff.mpr (mem_inter.mp hv).1, rfl⟩,
        s, ⟨v, mem_inter.mpr ⟨mem_singleton_self v, (mem_inter.mp hv).2⟩⟩, hes⟩,
      fun ⟨_, ⟨hIJ, _⟩, s, ⟨v, hv⟩, hes⟩ ↦
        ⟨s, ⟨v, mem_inter.mpr ⟨hIJ (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩⟩, hes⟩⟩
  · have hiIcc : i ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by omega, hik⟩
    simp only [polyadOfSet, polyadOfSetAux, show i ≠ 1 by omega, ↓reduceIte]
    ext e; simp only [mem_biUnion, mem_filter, id_eq]
    exact ⟨fun ⟨C, ⟨hC, ⟨I, hI⟩⟩, heC⟩ ↦ ⟨I, (mem_inter.mp hI).2,
        (P.cellOfEdge_eq_of_mem hiIcc hC (mem_inter.mp hI).1).symm ▸ heC⟩,
      fun ⟨I, hI, heI⟩ ↦ let hC := P.cellOfEdge_mem hiIcc (P.mem_crossEdgesOf_sub hJ hI)
        ⟨P.cellOfEdge i I, ⟨hC.1, ⟨I, mem_inter.mpr ⟨hC.2, hI⟩⟩⟩, heI⟩⟩

lemma mem_crossCliquesOf_polyadOfSet {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k - 1)
    {J : Finset V} (hJ : J ∈ crossEdgesOf P.cluster (i + 1)) :
    J ∈ crossCliquesOf P.cluster i (i + 1) (P.polyadOfSet i J) := by
  refine mem_crossCliquesOf.mpr ⟨hJ, fun I hI ↦ ?_⟩
  rw [P.polyadOfSet_eq_biUnion_cellOfEdge hi1 hik hJ]; refine mem_biUnion.mpr ⟨I, hI, ?_⟩
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hI).2
    obtain ⟨s, hvs, _⟩ := P.existsUnique_cluster_mem v
    simp only [cellOfEdge, ↓reduceIte, mem_biUnion, mem_clusterSetOf, mem_powersetCard]
    exact ⟨s, ⟨v, mem_inter.mpr ⟨mem_singleton_self v, hvs⟩⟩, singleton_subset_iff.mpr hvs, rfl⟩
  · exact (P.cellOfEdge_mem (mem_Icc.mpr ⟨by omega, hik⟩) (P.mem_crossEdgesOf_sub hJ hI)).2

private lemma card_of_mem_polyadOfSet {i j : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k - 1)
    {J s : Finset V} (hJ : J ∈ crossEdgesOf P.cluster j) (hs : s ∈ P.polyadOfSet i J) : #s = i := by
  rw [P.polyadOfSet_eq_biUnion_cellOfEdge hi1 hik hJ] at hs
  rcases mem_biUnion.mp hs with ⟨I, hI, hsI⟩
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simp only [cellOfEdge, ↓reduceIte, mem_biUnion, mem_powersetCard] at hsI
    exact hsI.choose_spec.2.2
  · have hIcc : i ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by omega, hik⟩
    exact (mem_crossEdgesOf.mp (P.parts_cover i hIcc ▸ mem_biUnion.mpr
      ⟨_, (P.cellOfEdge_mem hIcc (P.mem_crossEdgesOf_sub hJ hI)).1, hsI⟩)).1

private lemma clusterSetOf_subset_of_powersetCard {m : ℕ} {e : Finset V} {Λ : Finset (Fin (a 1))}
    (hm1 : 1 ≤ m) (hme : m ≤ #e) (h : ∀ f ∈ e.powersetCard m, clusterSetOf P.cluster f ⊆ Λ) :
    clusterSetOf P.cluster e ⊆ Λ := fun _ hs ↦ by
  rcases mem_clusterSetOf.mp hs with ⟨v, hv⟩
  obtain ⟨f, hf1, hfe, hfc⟩ := exists_subset_between (n := m)
    (singleton_subset_iff.mpr (mem_inter.mp hv).1) (by rw [card_singleton]; exact hm1) hme
  exact h f (mem_powersetCard.mpr ⟨hfe, hfc⟩)
    (mem_clusterSetOf.mpr ⟨v, mem_inter.mpr ⟨hf1 (mem_singleton_self v), (mem_inter.mp hv).2⟩⟩)

private lemma structure_ind : ∀ i, 1 ≤ i → i ≤ k - 1 →
    (2 ≤ i → ∀ C ∈ P.parts i, ∃ Λ ∈ (univ : Finset (Fin (a 1))).powersetCard i,
      ∀ e ∈ C, clusterSetOf P.cluster e = Λ) ∧
    (∀ Phat ∈ P.polyads i,
      (∃ Λ ∈ (univ : Finset (Fin (a 1))).powersetCard (i + 1),
        ∀ e ∈ Phat, #e = i ∧ clusterSetOf P.cluster e ⊆ Λ) ∧
      ∀ J ∈ crossCliquesOf P.cluster i (i + 1) Phat, P.polyadOfSet i J = Phat) := by
  intro i hi1; induction i, hi1 using Nat.le_induction with
  | base =>
    intro _; refine ⟨fun h ↦ by omega, fun Phat hPhat ↦ ?_⟩
    rcases mem_image.mp hPhat with ⟨K, hK, rfl⟩
    refine ⟨⟨clusterSetOf P.cluster K,
      mem_powersetCard.mpr ⟨subset_univ _, P.card_clusterSetOf hK⟩, fun e he ↦ ?_⟩, fun J hJ ↦ ?_⟩
    · simp only [polyadOfSetAux, ↓reduceIte, mem_biUnion, mem_powersetCard] at he
      rcases he with ⟨s, hs, hes, he1⟩
      exact ⟨he1, fun _ ht ↦ let ⟨v, hv⟩ := mem_clusterSetOf.mp ht
        (P.existsUnique_cluster_mem v).unique (mem_inter.mp hv).2 (hes (mem_inter.mp hv).1) ▸ hs⟩
    · rcases mem_crossCliquesOf.mp hJ with ⟨hJc, hJsub⟩
      have hsub : clusterSetOf P.cluster J ⊆ clusterSetOf P.cluster K := fun _ hs ↦ by
        rcases mem_clusterSetOf.mp hs with ⟨v, hv⟩
        have hv1 := hJsub (mem_powersetCard.mpr ⟨singleton_subset_iff.mpr (mem_inter.mp hv).1, rfl⟩)
        simp only [polyadOfSetAux, ↓reduceIte, mem_biUnion, mem_powersetCard] at hv1
        rcases hv1 with ⟨_, htK, hvt, _⟩
        exact (P.existsUnique_cluster_mem v).unique (mem_inter.mp hv).2
          (hvt (mem_singleton_self v)) ▸ htK
      simp only [polyadOfSet, polyadOfSetAux, ↓reduceIte,
        eq_of_subset_of_card_le hsub (by rw [P.card_clusterSetOf hJc, P.card_clusterSetOf hK])]
  | succ m hm1 ih =>
    intro hmk
    have hIcc : m + 1 ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by omega, hmk⟩
    obtain ⟨_, ihP⟩ := ih (by omega)
    have hpart : ∀ C ∈ P.parts (m + 1), ∃ Λ ∈ (univ : Finset (Fin (a 1))).powersetCard (m + 1),
        ∀ e ∈ C, clusterSetOf P.cluster e = Λ := fun C hC ↦ by
      rcases P.parts_refines (m + 1) hIcc C hC with ⟨Phat, hPhat, hCPhat⟩
      obtain ⟨⟨Λ, hΛ, hPhatΛ⟩, _⟩ := ihP Phat hPhat
      exact ⟨Λ, hΛ, fun e he ↦ let ⟨hec, hesub⟩ := mem_crossCliquesOf.mp (hCPhat he)
        eq_of_subset_of_card_le (P.clusterSetOf_subset_of_powersetCard hm1
            (by rw [(mem_crossEdgesOf.mp hec).1]; omega) fun f hf ↦ (hPhatΛ f (hesub hf)).2)
          (by rw [(mem_powersetCard.mp hΛ).2, P.card_clusterSetOf hec])⟩
    refine ⟨fun _ ↦ hpart, fun Phat hPhat ↦ ?_⟩
    rcases mem_image.mp hPhat with ⟨K, hK, rfl⟩
    have hmemP : ∀ e ∈ polyadOfSetAux P.cluster P.parts (m + 1) K,
        #e = m + 1 ∧ clusterSetOf P.cluster e ⊆ clusterSetOf P.cluster K := fun e he ↦ by
      refine ⟨P.card_of_mem_polyadOfSet (by omega) hmk hK he, ?_⟩
      rw [← P.polyadOfSet_def, P.polyadOfSet_eq_biUnion_cellOfEdge (by omega) hmk hK] at he
      rcases mem_biUnion.mp he with ⟨K', hK', heK'⟩
      have hC := P.cellOfEdge_mem hIcc (P.mem_crossEdgesOf_sub hK hK')
      obtain ⟨Λ, _, hΛ⟩ := hpart _ hC.1
      rw [hΛ e heK', ← hΛ K' hC.2]; exact clusterSetOf_mono (mem_powersetCard.mp hK').1
    refine ⟨⟨clusterSetOf P.cluster K,
      mem_powersetCard.mpr ⟨subset_univ _, P.card_clusterSetOf hK⟩, hmemP⟩, fun J hJ ↦ ?_⟩
    rcases mem_crossCliquesOf.mp hJ with ⟨hJc, hJsub⟩
    have hclJK : clusterSetOf P.cluster J = clusterSetOf P.cluster K :=
      eq_of_subset_of_card_le (P.clusterSetOf_subset_of_powersetCard (by omega)
        (by rw [(mem_crossEdgesOf.mp hJc).1]; omega) fun e he ↦ (hmemP e (hJsub he)).2)
        (by rw [P.card_clusterSetOf hJc, P.card_clusterSetOf hK])
    rw [P.polyadOfSet_eq_biUnion_cellOfEdge (by omega) hmk hJc,
      ← P.polyadOfSet_def, P.polyadOfSet_eq_biUnion_cellOfEdge (by omega) hmk hK]
    have hcell : ∀ e ∈ J.powersetCard (m + 1),
        ∃ K' ∈ K.powersetCard (m + 1), P.cellOfEdge (m + 1) e = P.cellOfEdge (m + 1) K' := by
      intro e he; have heP := hJsub he
      rw [← P.polyadOfSet_def, P.polyadOfSet_eq_biUnion_cellOfEdge (by omega) hmk hK] at heP
      rcases mem_biUnion.mp heP with ⟨K', hK', heK'⟩
      exact ⟨K', hK', P.cellOfEdge_eq_of_mem hIcc
        (P.cellOfEdge_mem hIcc (P.mem_crossEdgesOf_sub hK hK')).1 heK'⟩
    ext f; simp only [mem_biUnion]
    refine ⟨fun ⟨e, he, hfe⟩ ↦ let ⟨K', hK', hceq⟩ := hcell e he; ⟨K', hK', hceq ▸ hfe⟩,
      fun ⟨K', hK', hfK'⟩ ↦ ?_⟩
    obtain ⟨heJ, hcle, hec⟩ :=
      P.subEdgeOfClusters_spec hJc (hclJK.symm ▸ clusterSetOf_mono (mem_powersetCard.mp hK').1)
    have hemem : P.subEdgeOfClusters J (clusterSetOf P.cluster K') ∈ J.powersetCard (m + 1) :=
      mem_powersetCard.mpr ⟨heJ, hec.trans (P.card_clusterSetOf (P.mem_crossEdgesOf_sub hK hK'))⟩
    rcases hcell _ hemem with ⟨K'', hK'', hceq⟩
    have hK''c := P.mem_crossEdgesOf_sub hK hK''
    have hCe := P.cellOfEdge_mem hIcc (P.mem_crossEdgesOf_sub hJc hemem)
    obtain ⟨Λ, _, hΛ⟩ := hpart _ (P.cellOfEdge_mem hIcc hK''c).1
    have hKK := P.eq_of_subset_of_clusterSetOf_eq hK (mem_powersetCard.mp hK'').1
      (mem_powersetCard.mp hK').1 (by
        rw [← hcle, hΛ _ (P.cellOfEdge_mem hIcc hK''c).2, ← hΛ _ (hceq ▸ hCe.2)])
    exact ⟨_, hemem, hceq ▸ hKK ▸ hfK'⟩

/-- Every cell `C ∈ P.parts i` (`2 ≤ i ≤ k - 1`) is an `(i, i, *)`-graph. -/
theorem parts_const_clusterSet {i : ℕ} (hi : i ∈ Icc 2 (k - 1)) {C : Finset (Finset V)}
    (hC : C ∈ P.parts i) :
    ∃ Λ ∈ (univ : Finset (Fin (a 1))).powersetCard i, ∀ e ∈ C, clusterSetOf P.cluster e = Λ :=
  (P.structure_ind i (by have := (mem_Icc.mp hi).1; omega) (mem_Icc.mp hi).2).1
    (mem_Icc.mp hi).1 C hC

/-- Every `Phat ∈ P.polyads i` (`1 ≤ i ≤ k - 1`) is an `(i + 1, i, *)`-graph. -/
theorem polyads_partite {i : ℕ} (hi : i ∈ Icc 1 (k - 1)) {Phat : Finset (Finset V)}
    (hPhat : Phat ∈ P.polyads i) :
    ∃ Λ ∈ (univ : Finset (Fin (a 1))).powersetCard (i + 1),
      ∀ e ∈ Phat, #e = i ∧ clusterSetOf P.cluster e ⊆ Λ :=
  ((P.structure_ind i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).2 Phat hPhat).1

lemma polyadOfSet_eq_of_mem_crossCliques {i : ℕ} (hi : i ∈ Icc 1 (k - 1))
    {Phat : Finset (Finset V)} (hPhat : Phat ∈ P.polyads i)
    {J : Finset V} (hJ : J ∈ crossCliquesOf P.cluster i (i + 1) Phat) : P.polyadOfSet i J = Phat :=
  ((P.structure_ind i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).2 Phat hPhat).2 J hJ

/-- Hypergraph complex `\hat{\mathcal{P}}(J)` of rank `min j (k - 1)` for a crossing `j`-set `J`. -/
def complexOfSet {j : ℕ} (J : Finset V) (hJ : J ∈ crossEdgesOf P.cluster j) :
    HypergraphComplex (min j (k - 1)) V :=
  let F : (i : ℕ) → i ≤ min j (k - 1) → Finset (Finset V) :=
    fun i _ ↦ if i = 0 then {∅} else P.polyadOfSet i J
  have hfc : ∀ i (hi : i ≤ min j (k - 1)), ∀ s ∈ F i hi, #s = i := fun i hi s hs ↦ by
    by_cases hi0 : i = 0; · subst hi0; simpa [F] using hs
    simp only [F, hi0, ↓reduceIte] at hs
    exact P.card_of_mem_polyadOfSet (by omega) (hi.trans (min_le_right _ _)) hJ hs
  { faces := F, face_card := hfc, empty_mem := by simp [F]
    down_closed := down_closed_of_step F hfc fun m hm hm1 u hu v hvu hvc ↦ by
      simp only [F, show m ≠ 0 by omega, ↓reduceIte] at hu
      rcases eq_or_lt_of_le hm1 with rfl | hm2; · simp [F, card_eq_zero.mp hvc]
      simp only [F, show m - 1 ≠ 0 by omega, ↓reduceIte]
      have hmIcc : m ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by omega, hm.trans (min_le_right _ _)⟩
      rw [P.polyadOfSet_eq_biUnion_cellOfEdge hm1 (hm.trans (min_le_right _ _)) hJ] at hu
      rcases mem_biUnion.mp hu with ⟨J', hJ', huJ'⟩
      have hJ'c := P.mem_crossEdgesOf_sub hJ hJ'; have hC := P.cellOfEdge_mem hmIcc hJ'c
      rcases P.parts_refines m hmIcc _ hC.1 with ⟨Phat, hPhat, hCPhat⟩
      have hPhat_eq : Phat = P.polyadOfSet (m - 1) J' :=
        (P.polyadOfSet_eq_of_mem_crossCliques (mem_Icc.mpr ⟨by omega, by omega⟩) hPhat
          (by rw [show m - 1 + 1 = m by omega]; exact hCPhat hC.2)).symm
      have hvPhat : v ∈ Phat :=
        (mem_crossCliquesOf.mp (hCPhat huJ')).2 (mem_powersetCard.mpr ⟨hvu, hvc⟩)
      rw [hPhat_eq, P.polyadOfSet_eq_biUnion_cellOfEdge (by omega) (by omega) hJ'c] at hvPhat
      rw [P.polyadOfSet_eq_biUnion_cellOfEdge (by omega) (by omega) hJ]
      rcases mem_biUnion.mp hvPhat with ⟨J'', hJ'', hvJ''⟩
      exact mem_biUnion.mpr ⟨J'', powersetCard_mono (mem_powersetCard.mp hJ').1 hJ'', hvJ''⟩ }

/-- Family refinement `P ≺ Q`. -/
def Refines {aQ : ℕ → ℕ} (Q : PartitePartitionFamily k aQ V) : Prop :=
  PartRefines univ univ (univ.image P.cluster) (univ.image Q.cluster) ∧
    ∀ j ∈ Icc 2 (k - 1),
      PartRefines (crossEdgesOf P.cluster j) (crossEdgesOf Q.cluster j) (P.parts j) (Q.parts j)

lemma refines_iff {aQ : ℕ → ℕ} {Q : PartitePartitionFamily k aQ V} :
    P.Refines Q ↔ PartRefines univ univ (univ.image P.cluster) (univ.image Q.cluster) ∧
      ∀ j ∈ Icc 2 (k - 1), PartRefines (crossEdgesOf P.cluster j) (crossEdgesOf Q.cluster j)
        (P.parts j) (Q.parts j) := by rfl

/-- An `a`-labelling of `P` assigning labels in `range (a j)` injectively per `(j - 1)`-polyad. -/
structure Labelling where
  /-- The label assigned to a level-`j` cell `C ∈ P.parts j`. -/
  toFun : ℕ → Finset (Finset V) → ℕ
  lt_a : ∀ j ∈ Icc 2 (k - 1), ∀ C ∈ P.parts j, toFun j C < a j
  injOn_polyad : ∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ P.polyads (j - 1),
    Set.InjOn (toFun j) ((P.parts j).filter fun C ↦ C ⊆ crossCliquesOf P.cluster (j - 1) j Phat)

private lemma unique_polyad_of_part {j : ℕ} (hj : j ∈ Icc 2 (k - 1)) {C : Finset (Finset V)}
    (hC : C ∈ P.parts j) {Phat₁ Phat₂ : Finset (Finset V)} (h1 : Phat₁ ∈ P.polyads (j - 1))
    (h2 : Phat₂ ∈ P.polyads (j - 1)) (hs1 : C ⊆ crossCliquesOf P.cluster (j - 1) j Phat₁)
    (hs2 : C ⊆ crossCliquesOf P.cluster (j - 1) j Phat₂) : Phat₁ = Phat₂ := by
  obtain ⟨e, heC⟩ := P.parts_nonempty j hj C hC
  have hj1 : j - 1 ∈ Icc 1 (k - 1) :=
    mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, by have := (mem_Icc.mp hj).2; omega⟩
  have hadd : j - 1 + 1 = j := by have := (mem_Icc.mp hj).1; omega
  exact (P.polyadOfSet_eq_of_mem_crossCliques hj1 h1 (by rw [hadd]; exact hs1 heC)).symm.trans
    (P.polyadOfSet_eq_of_mem_crossCliques hj1 h2 (by rw [hadd]; exact hs2 heC))

private noncomputable def idxInPolyad (j : ℕ) (hj : j ∈ Icc 2 (k - 1))
    (Phat : Finset (Finset V)) (hPhat : Phat ∈ P.polyads (j - 1)) (C : Finset (Finset V)) : ℕ :=
  if h : C ∈ (P.parts j).filter fun D ↦ D ⊆ crossCliquesOf P.cluster (j - 1) j Phat then
    ((Finset.equivFinOfCardEq (P.parts_card_in_polyad j hj Phat hPhat)) ⟨C, h⟩).val
  else 0

/-- Every `PartitePartitionFamily` admits an `a`-labelling. -/
theorem exists_labelling : Nonempty P.Labelling := by
  classical
  let f : ℕ → Finset (Finset V) → ℕ := fun j C ↦
    if h : j ∈ Icc 2 (k - 1) ∧ C ∈ P.parts j then
      P.idxInPolyad j h.1 (P.parts_refines j h.1 C h.2).choose
        (P.parts_refines j h.1 C h.2).choose_spec.1 C
    else 0
  have hf_eq : ∀ {j} (hj : j ∈ Icc 2 (k - 1)) {Phat} (hPhat : Phat ∈ P.polyads (j - 1))
      {C} (hC : C ∈ P.parts j) (hsub : C ⊆ crossCliquesOf P.cluster (j - 1) j Phat),
      f j C = P.idxInPolyad j hj Phat hPhat C := by
    intro j hj Phat hPhat C hC hsub; simp only [f, hj, hC, and_self, ↓reduceDIte]
    have hp := P.unique_polyad_of_part hj hC (P.parts_refines j hj C hC).choose_spec.1 hPhat
      (P.parts_refines j hj C hC).choose_spec.2 hsub
    exact (show ∀ {Q₁ Q₂} (h₁ : Q₁ ∈ P.polyads (j - 1)) (h₂ : Q₂ ∈ P.polyads (j - 1)), Q₁ = Q₂ →
      P.idxInPolyad j hj Q₁ h₁ C = P.idxInPolyad j hj Q₂ h₂ C by rintro _ _ _ _ rfl; rfl) _ _ hp
  refine ⟨⟨f, fun j hj C hC ↦ ?_, fun j hj Phat hPhat C₁ hC₁ C₂ hC₂ heq ↦ ?_⟩⟩
  · rcases P.parts_refines j hj C hC with ⟨Phat, hPhat, hsub⟩
    rw [hf_eq hj hPhat hC hsub]; dsimp only [idxInPolyad]
    have hm : C ∈ (P.parts j).filter fun D ↦ D ⊆ crossCliquesOf P.cluster (j - 1) j Phat :=
      mem_filter.mpr ⟨hC, hsub⟩
    simp only [hm, ↓reduceDIte]; exact ((Finset.equivFinOfCardEq _).toFun ⟨C, hm⟩).isLt
  · have h1 := mem_coe.mp hC₁; have h2 := mem_coe.mp hC₂
    rw [hf_eq hj hPhat (mem_filter.mp h1).1 (mem_filter.mp h1).2,
      hf_eq hj hPhat (mem_filter.mp h2).1 (mem_filter.mp h2).2] at heq
    dsimp only [idxInPolyad] at heq; simp only [h1, h2, ↓reduceDIte] at heq
    exact congrArg Subtype.val
      ((Finset.equivFinOfCardEq (P.parts_card_in_polyad j hj Phat hPhat)).injective (Fin.ext heq))

namespace Labelling

variable {P} (φ : P.Labelling)

/-- Address `\hat{x}(L) ∈ AddressSpace a ℓ r` of a crossing `ℓ`-set `L` (`r ≤ k - 1`). -/
def addressOfSet (r : ℕ) (hr : r ≤ k - 1) {ℓ : ℕ} (L : Finset V)
    (hL : L ∈ crossEdgesOf P.cluster ℓ) : AddressSpace a ℓ r where
  clusters := clusterSetOf P.cluster L
  card_clusters := P.card_clusterSetOf hL
  label i Λ :=
    if i ∈ Icc 2 r ∧ Λ ∈ (clusterSetOf P.cluster L).powersetCard i then
      φ.toFun i (P.cellOfEdge i (P.subEdgeOfClusters L Λ))
    else 0
  label_lt i hi Λ hΛ := by
    simp only [hi, hΛ, and_self, ↓reduceIte]
    have hsp := P.subEdgeOfClusters_spec hL (mem_powersetCard.mp hΛ).1
    have hic : P.subEdgeOfClusters L Λ ∈ crossEdgesOf P.cluster i := by
      have h := P.subset_mem_crossEdgesOf hL hsp.1; rwa [hsp.2.2, (mem_powersetCard.mp hΛ).2] at h
    have hi' := Icc_subset_Icc_right hr hi
    exact φ.lt_a i hi' _ (P.cellOfEdge_mem hi' hic).1
  label_eq_zero i Λ h := by simp only [h, ↓reduceIte]

@[simp, grind =] lemma addressOfSet_clusters (r : ℕ) (hr : r ≤ k - 1) {ℓ : ℕ} (L : Finset V)
    (hL : L ∈ crossEdgesOf P.cluster ℓ) :
    (φ.addressOfSet r hr L hL).clusters = clusterSetOf P.cluster L := by rfl

@[simp, grind =] lemma addressOfSet_label (r : ℕ) (hr : r ≤ k - 1) {ℓ : ℕ} (L : Finset V)
    (hL : L ∈ crossEdgesOf P.cluster ℓ) {i : ℕ} (hi : i ∈ Icc 2 r) {Λ : Finset (Fin (a 1))}
    (hΛ : Λ ∈ (clusterSetOf P.cluster L).powersetCard i) :
    (φ.addressOfSet r hr L hL).label i Λ =
      φ.toFun i (P.cellOfEdge i (P.subEdgeOfClusters L Λ)) := by
  change (if i ∈ Icc 2 r ∧ Λ ∈ (clusterSetOf P.cluster L).powersetCard i then _ else 0) = _
  simp only [hi, hΛ, and_self, ↓reduceIte]

/-- Inclusion of crossing sets induces the sub-address relation. -/
theorem addressOfSet_isSubAddress {r₁ r₂ ℓ₁ ℓ₂ : ℕ} (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ k - 1)
    {I J : Finset V} (hI : I ∈ crossEdgesOf P.cluster ℓ₁) (hJ : J ∈ crossEdgesOf P.cluster ℓ₂)
    (hIJ : I ⊆ J) :
    (φ.addressOfSet r₁ (hr₁₂.trans hr₂) I hI).IsSubAddress (φ.addressOfSet r₂ hr₂ J hJ) := by
  refine ⟨hr₁₂, clusterSetOf_mono hIJ, fun i hi Λ hΛ ↦ ?_⟩
  rw [φ.addressOfSet_label r₁ (hr₁₂.trans hr₂) I hI hi hΛ,
    φ.addressOfSet_label r₂ hr₂ J hJ (Icc_subset_Icc_right hr₁₂ hi)
      (powersetCard_mono (clusterSetOf_mono hIJ) hΛ)]
  have hsI := P.subEdgeOfClusters_spec hI (mem_powersetCard.mp hΛ).1
  have hsJ := P.subEdgeOfClusters_spec hJ ((mem_powersetCard.mp hΛ).1.trans (clusterSetOf_mono hIJ))
  rw [P.eq_of_subset_of_clusterSetOf_eq hJ (hsI.1.trans hIJ) hsJ.1 (hsI.2.1.trans hsJ.2.1.symm)]

/-- Every sub-address of `φ.addressOfSet r₂ hr₂ J hJ` corresponds to a unique
`I ∈ J.powersetCard ℓ₁`. -/
theorem existsUnique_subset_of_isSubAddress {r₁ r₂ ℓ₁ ℓ₂ : ℕ} (hr₂ : r₂ ≤ k - 1)
    {J : Finset V} (hJ : J ∈ crossEdgesOf P.cluster ℓ₂) {y : AddressSpace a ℓ₁ r₁}
    (hy : y.IsSubAddress (φ.addressOfSet r₂ hr₂ J hJ)) :
    ∃! I ∈ J.powersetCard ℓ₁, ∃ hI : I ∈ crossEdgesOf P.cluster ℓ₁,
      y = φ.addressOfSet r₁ ((AddressSpace.isSubAddress_iff.mp hy).1.trans hr₂) I hI := by
  have hy' := AddressSpace.isSubAddress_iff.mp hy
  have hsp := P.subEdgeOfClusters_spec hJ hy'.2.1
  have hI₀card : #(P.subEdgeOfClusters J y.clusters) = ℓ₁ := hsp.2.2.trans y.card_clusters
  have hI₀c : P.subEdgeOfClusters J y.clusters ∈ crossEdgesOf P.cluster ℓ₁ := by
    have h := P.subset_mem_crossEdgesOf hJ hsp.1; rwa [hI₀card] at h
  refine ⟨P.subEdgeOfClusters J y.clusters, ⟨mem_powersetCard.mpr ⟨hsp.1, hI₀card⟩, hI₀c,
    AddressSpace.eq_of_isSubAddress_of_clusters_eq hy
      (φ.addressOfSet_isSubAddress hy'.1 hr₂ hI₀c hJ hsp.1) hsp.2.1.symm⟩,
    fun I ⟨hIJ, _, hyI⟩ ↦ P.eq_of_subset_of_clusterSetOf_eq hJ (mem_powersetCard.mp hIJ).1 hsp.1
      ((congrArg AddressSpace.clusters hyI).symm.trans hsp.2.1.symm)⟩

/-- Nonempty addresses `\hat{A}(j + 1, j, a)_{\neq \emptyset}` realized by crossing
`(j + 1)`-sets. -/
def nonemptyAddresses (j : ℕ) (hj : j ≤ k - 1) : Finset (AddressSpace a (j + 1) j) :=
  (crossEdgesOf P.cluster (j + 1)).attach.image fun ⟨J, hJ⟩ ↦ φ.addressOfSet j hj J hJ

@[simp] lemma mem_nonemptyAddresses {j : ℕ} (hj : j ≤ k - 1)
    {x : AddressSpace a (j + 1) j} :
    x ∈ φ.nonemptyAddresses j hj ↔
      ∃ J, ∃ hJ : J ∈ crossEdgesOf P.cluster (j + 1), x = φ.addressOfSet j hj J hJ := by
  simp only [nonemptyAddresses, mem_image, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨J, hJ, hx⟩ ↦ ⟨J, hJ, hx.symm⟩, fun ⟨J, hJ, hx⟩ ↦ ⟨J, hJ, hx.symm⟩⟩

/-- Polyad `\hat{P}^{(j)}(\hat{x})` indexed by `x : AddressSpace a (j + 1) j`. -/
def polyadOfAddress : (j : ℕ) → AddressSpace a (j + 1) j → Finset (Finset V)
  | 0, _ => ∅
  | 1, x => (x.clusters.biUnion P.cluster).powersetCard 1
  | j + 2, x =>
    (univ.filter fun y : AddressSpace a (j + 2) (j + 1) ↦ y.IsSubAddress x).biUnion fun y ↦
      ((P.parts (j + 2)).filter fun C ↦
        C ⊆ crossCliquesOf P.cluster (j + 1) (j + 2) (polyadOfAddress (j + 1) y) ∧
          φ.toFun (j + 2) C = x.label (j + 2) y.clusters).biUnion id

/-- Cell `P^{(j + 1)}(\hat{x}, b)` of uniformity `j + 1` refining `φ.polyadOfAddress j x`. -/
def cellOfAddress (j : ℕ) (x : AddressSpace a (j + 1) j) (b : ℕ) : Finset (Finset V) :=
  if j = 0 then (x.clusters.biUnion P.cluster).powersetCard 1
  else ((P.parts (j + 1)).filter fun C ↦
    C ⊆ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x) ∧ φ.toFun (j + 1) C = b).biUnion
      id

lemma polyadOfAddress_one (x : AddressSpace a 2 1) :
    φ.polyadOfAddress 1 x = (x.clusters.biUnion P.cluster).powersetCard 1 := by rfl

/-- Decomposition of `φ.polyadOfAddress (j + 1) x` (`1 ≤ j`) into address-indexed cells. -/
theorem polyadOfAddress_eq_biUnion_cellOfAddress {j : ℕ} (hj1 : 1 ≤ j)
    (x : AddressSpace a (j + 2) (j + 1)) :
    φ.polyadOfAddress (j + 1) x =
      (univ.filter fun y : AddressSpace a (j + 1) j ↦ y.IsSubAddress x).biUnion fun y ↦
        φ.cellOfAddress j y (x.label (j + 1) y.clusters) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [cellOfAddress, Nat.succ_ne_zero, ↓reduceIte]; rfl

private lemma cellOfAddress_unique_spec {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ k - 1)
    {x : AddressSpace a (j + 1) j} {b : ℕ} (hb : b < a (j + 1))
    (hPhat : φ.polyadOfAddress j x ∈ P.polyads j) :
    φ.cellOfAddress j x b ∈ P.parts (j + 1) ∧
      φ.cellOfAddress j x b ⊆ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x) ∧
      φ.toFun (j + 1) (φ.cellOfAddress j x b) = b ∧
      ∀ C ∈ P.parts (j + 1), C ⊆ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x) →
        φ.toFun (j + 1) C = b → C = φ.cellOfAddress j x b := by
  have hjIcc : j + 1 ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by omega, hj⟩
  let S := (P.parts (j + 1)).filter fun C ↦
    C ⊆ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)
  have hinj : Set.InjOn (φ.toFun (j + 1)) S := φ.injOn_polyad (j + 1) hjIcc _ hPhat
  have hcardS : #S = a (j + 1) := by
    simpa only [Nat.add_sub_cancel] using P.parts_card_in_polyad (j + 1) hjIcc _ hPhat
  have himg : S.image (φ.toFun (j + 1)) = range (a (j + 1)) :=
    eq_of_subset_of_card_le (fun _ hc ↦ let ⟨C, hCS, he⟩ := mem_image.mp hc
        he ▸ mem_range.mpr (φ.lt_a (j + 1) hjIcc C (mem_filter.mp hCS).1))
      (by rw [card_range, card_image_of_injOn hinj, hcardS])
  obtain ⟨C₀, hC₀S, hC₀b⟩ := mem_image.mp (himg.symm ▸ mem_range.mpr hb)
  have hfilt : ((P.parts (j + 1)).filter fun C ↦
      C ⊆ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x) ∧
        φ.toFun (j + 1) C = b) = {C₀} := by
    ext C; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hC, hsub, hfb⟩ ↦ hinj (mem_coe.mpr (mem_filter.mpr ⟨hC, hsub⟩))
        (mem_coe.mpr hC₀S) (hfb.trans hC₀b.symm),
      fun h ↦ h ▸ ⟨(mem_filter.mp hC₀S).1, (mem_filter.mp hC₀S).2, hC₀b⟩⟩
  have hval : φ.cellOfAddress j x b = C₀ := by
    simp only [cellOfAddress, show j ≠ 0 by omega, ↓reduceIte, hfilt, singleton_biUnion, id_eq]
  rw [hval]
  exact ⟨(mem_filter.mp hC₀S).1, (mem_filter.mp hC₀S).2, hC₀b,
    fun C hC hsub hfb ↦ hinj (mem_coe.mpr (mem_filter.mpr ⟨hC, hsub⟩))
      (mem_coe.mpr hC₀S) (hfb.trans hC₀b.symm)⟩

private lemma cellOfAddress_eq_empty_of_empty {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ k - 1)
    {x : AddressSpace a (j + 1) j} (b : ℕ)
    (hemp : crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x) = ∅) :
    φ.cellOfAddress j x b = ∅ := by
  simp only [cellOfAddress, show j ≠ 0 by omega, ↓reduceIte]
  ext e; simp only [mem_biUnion, mem_filter, id_eq, notMem_empty, iff_false]
  rintro ⟨C, ⟨hCp, hsub, _⟩, _⟩; rw [hemp, subset_empty] at hsub
  exact (P.parts_nonempty (j + 1) (mem_Icc.mpr ⟨by omega, hj⟩) C hCp).ne_empty hsub

private lemma address_eq_of_step {m ℓ : ℕ} (hmk : m + 2 ≤ k - 1) (hℓ : m + 2 ≤ ℓ)
    {x : AddressSpace a ℓ (m + 2)} {L : Finset V} (hL : L ∈ crossEdgesOf P.cluster ℓ)
    (hstep : ∀ I ∈ L.powersetCard (m + 2), ∃ hIc : I ∈ crossEdgesOf P.cluster (m + 2),
      (φ.addressOfSet (m + 1) (by omega) I hIc).IsSubAddress x ∧
      x.label (m + 2) (clusterSetOf P.cluster I) = φ.toFun (m + 2) (P.cellOfEdge (m + 2) I)) :
    x = φ.addressOfSet (m + 2) hmk L hL := by
  have hcl : x.clusters = clusterSetOf P.cluster L :=
    (eq_of_subset_of_card_le (P.clusterSetOf_subset_of_powersetCard (by omega)
      (by rw [(mem_crossEdgesOf.mp hL).1]; omega) fun I hIL ↦
        (AddressSpace.isSubAddress_iff.mp (hstep I hIL).choose_spec.1).2.1)
      (by rw [P.card_clusterSetOf hL, x.card_clusters])).symm
  refine AddressSpace.ext hcl (funext fun r ↦ funext fun Λ ↦ ?_)
  by_cases hdom : r ∈ Icc 2 (m + 2) ∧ Λ ∈ x.clusters.powersetCard r
  · rcases hdom with ⟨hr, hΛ⟩; have hrIcc := mem_Icc.mp hr
    rw [φ.addressOfSet_label (m + 2) hmk L hL hr (hcl ▸ hΛ)]
    obtain ⟨Λ', hΛΛ', hΛ'sub, hΛ'c⟩ := exists_subset_between (n := m + 2)
      (mem_powersetCard.mp hΛ).1 (by rw [(mem_powersetCard.mp hΛ).2]; exact hrIcc.2)
      (by rw [x.card_clusters]; omega)
    have hsp := P.subEdgeOfClusters_spec hL (hcl ▸ hΛ'sub)
    rcases hstep _ (mem_powersetCard.mpr ⟨hsp.1, hsp.2.2.trans hΛ'c⟩) with ⟨hIc, hzx, hlab⟩
    rcases eq_or_lt_of_le hrIcc.2 with rfl | hrlt
    · obtain rfl : Λ = Λ' := eq_of_subset_of_card_le hΛΛ' (by rw [(mem_powersetCard.mp hΛ).2, hΛ'c])
      rwa [hsp.2.1] at hlab
    · have hr' : r ∈ Icc 2 (m + 1) := mem_Icc.mpr ⟨hrIcc.1, by omega⟩
      have hΛsub : Λ ⊆ clusterSetOf P.cluster (P.subEdgeOfClusters L Λ') := hsp.2.1.symm ▸ hΛΛ'
      have hΛI : Λ ∈ (φ.addressOfSet (m + 1) (by omega) _ hIc).clusters.powersetCard r :=
        mem_powersetCard.mpr ⟨hΛsub, (mem_powersetCard.mp hΛ).2⟩
      rw [← (AddressSpace.isSubAddress_iff.mp hzx).2.2 r hr' Λ hΛI,
        φ.addressOfSet_label (m + 1) (by omega) _ hIc hr' hΛI]
      have hs1 := P.subEdgeOfClusters_spec hIc hΛsub
      have hs2 := P.subEdgeOfClusters_spec hL (hcl ▸ (mem_powersetCard.mp hΛ).1)
      rw [P.eq_of_subset_of_clusterSetOf_eq hL (hs1.1.trans hsp.1) hs2.1
        (hs1.2.1.trans hs2.2.1.symm)]
  · rw [x.label_eq_zero r Λ hdom,
      (φ.addressOfSet (m + 2) hmk L hL).label_eq_zero r Λ (by simpa [hcl] using hdom)]

private lemma address_ind : ∀ j, 1 ≤ j → ∀ hj : j ≤ k - 1,
    (∀ J (hJ : J ∈ crossEdgesOf P.cluster (j + 1)),
      φ.polyadOfAddress j (φ.addressOfSet j hj J hJ) = P.polyadOfSet j J) ∧
    (∀ x : AddressSpace a (j + 1) j,
      ∀ J ∈ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x),
        ∃ hJ : J ∈ crossEdgesOf P.cluster (j + 1), x = φ.addressOfSet j hj J hJ) := by
  intro j hj1; induction j, hj1 using Nat.le_induction with
  | base =>
    intro hmk; refine ⟨fun J hJ ↦ ?_, fun x J hJ ↦ ?_⟩
    · ext e; change e ∈ ((clusterSetOf P.cluster J).biUnion P.cluster).powersetCard 1 ↔ _
      simp only [polyadOfSet, polyadOfSetAux, ↓reduceIte, mem_powersetCard, mem_biUnion]
      exact ⟨fun ⟨hesub, he1⟩ ↦ let ⟨v, hv⟩ := card_eq_one.mp he1
          let ⟨s, hs, hvs⟩ := mem_biUnion.mp (hesub (hv ▸ mem_singleton_self v))
          ⟨s, hs, hv ▸ singleton_subset_iff.mpr hvs, he1⟩,
        fun ⟨s, hs, hes, he1⟩ ↦ ⟨hes.trans (subset_biUnion_of_mem P.cluster hs), he1⟩⟩
    · rcases mem_crossCliquesOf.mp hJ with ⟨hJc, hJsub⟩
      have hsub : clusterSetOf P.cluster J ⊆ x.clusters := fun _ hs ↦ by
        rcases mem_clusterSetOf.mp hs with ⟨v, hv⟩
        have hv1 := hJsub (mem_powersetCard.mpr ⟨singleton_subset_iff.mpr (mem_inter.mp hv).1, rfl⟩)
        obtain ⟨_, htx, hvt⟩ := mem_biUnion.mp ((mem_powersetCard.mp hv1).1 (mem_singleton_self v))
        exact (P.existsUnique_cluster_mem v).unique (mem_inter.mp hv).2 hvt ▸ htx
      have hcl : x.clusters = clusterSetOf P.cluster J :=
        (eq_of_subset_of_card_le hsub (by rw [P.card_clusterSetOf hJc, x.card_clusters])).symm
      exact ⟨hJc, AddressSpace.ext hcl (funext fun r ↦ funext fun Λ ↦ by
        rw [x.label_eq_zero r Λ (by simp),
          (φ.addressOfSet 1 hmk J hJc).label_eq_zero r Λ (by simp)])⟩
  | succ m hm1 ih =>
    intro hmk
    have hIcc : m + 1 ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by omega, hmk⟩
    obtain ⟨ihA, ihB⟩ := ih (by omega)
    have hcell_eq : ∀ I (hI : I ∈ crossEdgesOf P.cluster (m + 1)),
        φ.cellOfAddress m (φ.addressOfSet m (by omega) I hI)
          (φ.toFun (m + 1) (P.cellOfEdge (m + 1) I)) = P.cellOfEdge (m + 1) I := fun I hI ↦ by
      have hPhat : φ.polyadOfAddress m (φ.addressOfSet m (by omega) I hI) ∈ P.polyads m := by
        rw [ihA I hI]; exact mem_image_of_mem _ hI
      have hC := P.cellOfEdge_mem hIcc hI
      rcases P.parts_refines (m + 1) hIcc _ hC.1 with ⟨Phat, hPhat', hCP⟩
      have heqP : Phat = φ.polyadOfAddress m (φ.addressOfSet m (by omega) I hI) := by
        rw [ihA I hI]; exact (P.polyadOfSet_eq_of_mem_crossCliques
          (mem_Icc.mpr ⟨hm1, by omega⟩) hPhat' (hCP hC.2)).symm
      exact ((φ.cellOfAddress_unique_spec hm1 hmk (φ.lt_a (m + 1) hIcc _ hC.1) hPhat).2.2.2
        _ hC.1 (heqP ▸ hCP) rfl).symm
    refine ⟨fun J hJ ↦ ?_, fun x J hJ ↦ ?_⟩
    · have hlab : ∀ I (hIJ : I ∈ J.powersetCard (m + 1))
          (hIc : I ∈ crossEdgesOf P.cluster (m + 1)),
          (φ.addressOfSet (m + 1) hmk J hJ).label (m + 1)
            (φ.addressOfSet m (by omega) I hIc).clusters =
            φ.toFun (m + 1) (P.cellOfEdge (m + 1) I) := fun I hIJ hIc ↦ by
        rw [addressOfSet_clusters, φ.addressOfSet_label (m + 1) hmk J hJ
          (mem_Icc.mpr ⟨by omega, le_rfl⟩)
          (mem_powersetCard.mpr ⟨clusterSetOf_mono (mem_powersetCard.mp hIJ).1,
            P.card_clusterSetOf hIc⟩)]
        have hsJ := P.subEdgeOfClusters_spec hJ (clusterSetOf_mono (mem_powersetCard.mp hIJ).1)
        rw [P.eq_of_subset_of_clusterSetOf_eq hJ hsJ.1 (mem_powersetCard.mp hIJ).1 hsJ.2.1]
      rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress hm1,
        P.polyadOfSet_eq_biUnion_cellOfEdge (by omega) hmk hJ]
      ext e; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨y, hyx, hey⟩ ↦ ?_, fun ⟨I, hIJ, heI⟩ ↦ ?_⟩
      · obtain ⟨I, ⟨hIJ, hIc, hyI⟩, _⟩ := φ.existsUnique_subset_of_isSubAddress hmk hJ hyx
        rw [hyI, hlab I hIJ hIc, hcell_eq I hIc] at hey; exact ⟨I, hIJ, hey⟩
      · have hIc := P.mem_crossEdgesOf_sub hJ hIJ
        refine ⟨φ.addressOfSet m (by omega) I hIc,
          φ.addressOfSet_isSubAddress (Nat.le_succ _) hmk hIc hJ (mem_powersetCard.mp hIJ).1, ?_⟩
        rwa [hlab I hIJ hIc, hcell_eq I hIc]
    · rcases mem_crossCliquesOf.mp hJ with ⟨hJc, hJsub⟩
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      refine ⟨hJc, φ.address_eq_of_step hmk (Nat.le_succ _) hJc fun I hIJ ↦ ?_⟩
      have hIc := P.mem_crossEdgesOf_sub hJc hIJ
      have hImem := hJsub hIJ; rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress hm1] at hImem
      rcases mem_biUnion.mp hImem with ⟨y, hy, hIy⟩
      have hyx := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hy).2
      by_cases hemp : crossCliquesOf P.cluster (r + 1) (r + 2) (φ.polyadOfAddress (r + 1) y) = ∅
      · exact absurd hIy (by rw [φ.cellOfAddress_eq_empty_of_empty hm1 hmk _ hemp]; simp)
      · obtain ⟨K, hK⟩ := nonempty_iff_ne_empty.mpr hemp; obtain ⟨hKc, hyK⟩ := ihB y K hK
        have hPhat : φ.polyadOfAddress (r + 1) y ∈ P.polyads (r + 1) := by
          rw [hyK, ihA K hKc]; exact mem_image_of_mem _ hKc
        have hsp := φ.cellOfAddress_unique_spec hm1 hmk
          (x.label_lt (r + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩) y.clusters
            (mem_powersetCard.mpr ⟨hyx.2.1, y.card_clusters⟩)) hPhat
        have hyI : y = φ.addressOfSet (r + 1) (by omega) I hIc := (ihB y I (hsp.2.1 hIy)).2
        refine ⟨hIc, hyI ▸ (mem_filter.mp hy).2, ?_⟩
        rw [← addressOfSet_clusters φ (r + 1) (by omega) I hIc, ← hyI,
          P.cellOfEdge_eq_of_mem hIcc hsp.1 hIy, hsp.2.2.1]

/-- Evaluation of `polyadOfAddress` on `addressOfSet`. -/
lemma polyadOfAddress_addressOfSet {j : ℕ} (hj : j ∈ Icc 1 (k - 1)) {J : Finset V}
    (hJ : J ∈ crossEdgesOf P.cluster (j + 1)) :
    φ.polyadOfAddress j (φ.addressOfSet j (mem_Icc.mp hj).2 J hJ) = P.polyadOfSet j J :=
  (φ.address_ind j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).1 J hJ

private lemma cellOfAddress_mem_spec {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ k - 1)
    {z : AddressSpace a (j + 1) j} {b : ℕ} (hb : b < a (j + 1)) {e : Finset V}
    (he : e ∈ φ.cellOfAddress j z b) :
    φ.cellOfAddress j z b ∈ P.parts (j + 1) ∧
      e ∈ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j z) ∧
      φ.toFun (j + 1) (φ.cellOfAddress j z b) = b := by
  by_cases hemp : crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j z) = ∅
  · exact absurd he (by rw [φ.cellOfAddress_eq_empty_of_empty hj1 hj b hemp]; simp)
  · obtain ⟨K, hK⟩ := nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hKc, hzK⟩ := (φ.address_ind j hj1 (by omega)).2 z K hK
    have hPhat : φ.polyadOfAddress j z ∈ P.polyads j := by
      rw [hzK, φ.polyadOfAddress_addressOfSet (mem_Icc.mpr ⟨hj1, by omega⟩) hKc]
      exact mem_image_of_mem _ hKc
    have hs := φ.cellOfAddress_unique_spec hj1 hj hb hPhat; exact ⟨hs.1, hs.2.1 he, hs.2.2.1⟩

/-- `x ∈ φ.nonemptyAddresses j hj` iff `crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)`
is nonempty. -/
theorem mem_nonemptyAddresses_iff_crossCliques_nonempty {j : ℕ} (hj : j ∈ Icc 1 (k - 1))
    {x : AddressSpace a (j + 1) j} :
    x ∈ φ.nonemptyAddresses j (mem_Icc.mp hj).2 ↔
      (crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)).Nonempty := by
  rw [φ.mem_nonemptyAddresses]
  exact ⟨fun ⟨J, hJ, hx⟩ ↦ ⟨J, hx ▸ (φ.polyadOfAddress_addressOfSet hj hJ).symm ▸
      P.mem_crossCliquesOf_polyadOfSet (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hJ⟩,
    fun ⟨J, hJ⟩ ↦ ⟨J, (φ.address_ind j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2 x J hJ⟩⟩

/-- `φ.polyadOfAddress j` restricts to a bijection `φ.nonemptyAddresses j hj → P.polyads j`. -/
theorem polyadOfAddress_bijOn {j : ℕ} (hj : j ∈ Icc 1 (k - 1)) :
    Set.BijOn (φ.polyadOfAddress j)
      (φ.nonemptyAddresses j (mem_Icc.mp hj).2 : Set (AddressSpace a (j + 1) j))
      (P.polyads j : Set (Finset (Finset V))) := by
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ _ heq ↦ ?_, fun Phat hPhat ↦ ?_⟩
  · rcases (φ.mem_nonemptyAddresses _).mp (mem_coe.mp hx) with ⟨J, hJ, rfl⟩
    rw [mem_coe, φ.polyadOfAddress_addressOfSet hj hJ]; exact mem_image_of_mem _ hJ
  · obtain ⟨J, hJ⟩ := (φ.mem_nonemptyAddresses_iff_crossCliques_nonempty hj).mp (mem_coe.mp hx₁)
    exact ((φ.address_ind j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2 x₁ J hJ).2.trans
      ((φ.address_ind j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2 x₂ J (heq ▸ hJ)).2.symm
  · rcases mem_image.mp (mem_coe.mp hPhat) with ⟨J, hJ, rfl⟩
    exact ⟨φ.addressOfSet j (mem_Icc.mp hj).2 J hJ,
      mem_coe.mpr ((φ.mem_nonemptyAddresses _).mpr ⟨J, hJ, rfl⟩),
      φ.polyadOfAddress_addressOfSet hj hJ⟩

/-- `φ.cellOfAddress j` restricts to a bijection
`φ.nonemptyAddresses j × range (a (j + 1)) → P.parts (j + 1)`. -/
theorem cellOfAddress_bijOn {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ k - 1) :
    Set.BijOn (fun p : AddressSpace a (j + 1) j × ℕ ↦ φ.cellOfAddress j p.1 p.2)
      ((φ.nonemptyAddresses j (by omega) : Set _) ×ˢ (range (a (j + 1)) : Set ℕ))
      (P.parts (j + 1) : Set (Finset (Finset V))) := by
  have hjIcc : j ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨hj1, by omega⟩
  have hj2 : j + 1 ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by omega, hj⟩
  have hbijP := φ.polyadOfAddress_bijOn hjIcc
  refine ⟨fun ⟨x, b⟩ ⟨hx, hb⟩ ↦ mem_coe.mpr (φ.cellOfAddress_unique_spec hj1 hj
      (mem_range.mp (mem_coe.mp hb)) (mem_coe.mp (hbijP.mapsTo hx))).1,
    fun ⟨x₁, b₁⟩ ⟨hx₁, hb₁⟩ ⟨x₂, b₂⟩ ⟨hx₂, hb₂⟩ heq ↦ ?_, fun C hC ↦ ?_⟩
  · dsimp only at heq
    have hP1 : φ.polyadOfAddress j x₁ ∈ P.polyads j := mem_coe.mp (hbijP.mapsTo hx₁)
    have hP2 : φ.polyadOfAddress j x₂ ∈ P.polyads j := mem_coe.mp (hbijP.mapsTo hx₂)
    have hs1 := φ.cellOfAddress_unique_spec hj1 hj (mem_range.mp (mem_coe.mp hb₁)) hP1
    have hs2 := φ.cellOfAddress_unique_spec hj1 hj (mem_range.mp (mem_coe.mp hb₂)) hP2
    have hPhat_eq := P.unique_polyad_of_part hj2 hs1.1 hP1 hP2 hs1.2.1 (heq.symm ▸ hs2.2.1)
    exact Prod.ext (hbijP.injOn hx₁ hx₂ hPhat_eq)
      (hs1.2.2.1.symm.trans ((congrArg (φ.toFun (j + 1)) heq).trans hs2.2.2.1))
  · rcases P.parts_refines (j + 1) hj2 C (mem_coe.mp hC) with ⟨Phat, hPhat, hCPhat⟩
    obtain ⟨x, hx, rfl⟩ := hbijP.surjOn (mem_coe.mpr hPhat)
    have hlt := φ.lt_a (j + 1) hj2 C (mem_coe.mp hC)
    exact ⟨(x, φ.toFun (j + 1) C), ⟨hx, mem_coe.mpr (mem_range.mpr hlt)⟩,
      ((φ.cellOfAddress_unique_spec hj1 hj hlt hPhat).2.2.2 C (mem_coe.mp hC) hCPhat rfl).symm⟩

/-- Address-indexed `(j + 1)`-cells partition `crossEdgesOf P.cluster (j + 1)`. -/
theorem cellOfAddress_partition {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ k - 1) :
    ((univ : Finset (AddressSpace a (j + 1) j)).biUnion fun x ↦
        (range (a (j + 1))).biUnion fun b ↦ φ.cellOfAddress j x b) =
      crossEdgesOf P.cluster (j + 1) ∧
      ∀ x₁ x₂ : AddressSpace a (j + 1) j, ∀ b₁ < a (j + 1), ∀ b₂ < a (j + 1),
        (x₁, b₁) ≠ (x₂, b₂) → Disjoint (φ.cellOfAddress j x₁ b₁) (φ.cellOfAddress j x₂ b₂) := by
  have hjIcc : j ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨hj1, by omega⟩
  have hj2 : j + 1 ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨by omega, hj⟩
  constructor
  · rw [← P.parts_cover (j + 1) hj2]; ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_range, id_eq]
    refine ⟨fun ⟨x, b, hb, he⟩ ↦ ⟨_, (φ.cellOfAddress_mem_spec hj1 hj hb he).1, he⟩,
      fun ⟨C, hC, heC⟩ ↦ ?_⟩
    rcases P.parts_refines (j + 1) hj2 C hC with ⟨Phat, hPhat, hCPhat⟩
    obtain ⟨x, _, rfl⟩ := (φ.polyadOfAddress_bijOn hjIcc).surjOn (mem_coe.mpr hPhat)
    have hlt := φ.lt_a (j + 1) hj2 C hC
    have hCeq := (φ.cellOfAddress_unique_spec hj1 hj hlt hPhat).2.2.2 C hC hCPhat rfl
    exact ⟨x, φ.toFun (j + 1) C, hlt, by rwa [← hCeq]⟩
  · refine fun x₁ x₂ b₁ hb₁ b₂ hb₂ hne ↦ disjoint_left.mpr fun e h1 h2 ↦ hne ?_
    have hs1 := φ.cellOfAddress_mem_spec hj1 hj hb₁ h1
    have hs2 := φ.cellOfAddress_mem_spec hj1 hj hb₂ h2
    have hCeq : φ.cellOfAddress j x₁ b₁ = φ.cellOfAddress j x₂ b₂ := by_contra fun hneC ↦
      disjoint_left.mp (P.parts_disjoint (j + 1) hj2 (mem_coe.mpr hs1.1) (mem_coe.mpr hs2.1) hneC)
        h1 h2
    exact Prod.ext (((φ.address_ind j hj1 (by omega)).2 x₁ e hs1.2.1).2.trans
        ((φ.address_ind j hj1 (by omega)).2 x₂ e hs2.2.1).2.symm)
      (hs1.2.2.symm.trans ((congrArg (φ.toFun (j + 1)) hCeq).trans hs2.2.2))

/-- `{crossCliquesOf (polyadOfAddress j x)}` partitions `crossEdgesOf P.cluster (j + 1)`. -/
theorem polyadOfAddress_crossCliques_partition {j : ℕ} (hj : j ∈ Icc 1 (k - 1)) :
    ((univ : Finset (AddressSpace a (j + 1) j)).biUnion fun x ↦
        crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)) =
      crossEdgesOf P.cluster (j + 1) ∧
      Pairwise fun x₁ x₂ : AddressSpace a (j + 1) j ↦
        Disjoint (crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x₁))
          (crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x₂)) := by
  refine ⟨?_, fun x₁ x₂ hne ↦ disjoint_left.mpr fun J h1 h2 ↦ hne <|
    ((φ.address_ind j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2 x₁ J h1).2.trans
      ((φ.address_ind j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2 x₂ J h2).2.symm⟩
  ext J; simp only [mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨_, hJ⟩ ↦ (mem_crossCliquesOf.mp hJ).1, fun hJ ↦
    ⟨φ.addressOfSet j (mem_Icc.mp hj).2 J hJ, by
      rw [φ.polyadOfAddress_addressOfSet hj hJ]
      exact P.mem_crossCliquesOf_polyadOfSet (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hJ⟩⟩

/-- For each `x : AddressSpace a (j + 1) j`, `{φ.cellOfAddress j x b | b < a (j + 1)}`
partitions `crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)`. -/
theorem cellOfAddress_refines_polyadOfAddress {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ k - 1)
    (x : AddressSpace a (j + 1) j) :
    (range (a (j + 1))).biUnion (φ.cellOfAddress j x) =
      crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x) := by
  have hjIcc : j ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨hj1, by omega⟩
  have hpart := (φ.cellOfAddress_partition hj1 hj).1
  have hcl := (φ.polyadOfAddress_crossCliques_partition hjIcc).2
  ext e; simp only [mem_biUnion, mem_range]
  refine ⟨fun ⟨b, hb, heb⟩ ↦ (φ.cellOfAddress_mem_spec hj1 hj hb heb).2.1, fun he ↦ ?_⟩
  have hec := (mem_crossCliquesOf.mp he).1
  rcases mem_biUnion.mp (hpart.symm ▸ hec) with ⟨y, _, hy⟩
  rcases mem_biUnion.mp hy with ⟨b, hb, heb⟩
  have hyx : y = x := by_contra fun hne ↦
    disjoint_left.mp (hcl hne) (φ.cellOfAddress_mem_spec hj1 hj (mem_range.mp hb) heb).2.1 he
  exact ⟨b, mem_range.mp hb, hyx ▸ heb⟩

/-- If every `φ.polyadOfAddress j x` supports a crossing `(j + 1)`-clique, then
`φ.polyadOfAddress j` and `φ.cellOfAddress j` are bijections on the full address spaces. -/
theorem polyadOfAddress_bijective_of_all_nonempty {j : ℕ} (hj : j ∈ Icc 1 (k - 1))
    (hne : ∀ x : AddressSpace a (j + 1) j,
      (crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)).Nonempty) :
    Set.BijOn (φ.polyadOfAddress j) Set.univ (P.polyads j : Set (Finset (Finset V))) ∧
      (j + 1 ≤ k - 1 →
        Set.BijOn (fun p : AddressSpace a (j + 1) j × ℕ ↦ φ.cellOfAddress j p.1 p.2)
          (Set.univ ×ˢ (range (a (j + 1)) : Set ℕ))
          (P.parts (j + 1) : Set (Finset (Finset V)))) := by
  have huniv : φ.nonemptyAddresses j (mem_Icc.mp hj).2 = univ := eq_univ_iff_forall.mpr fun x ↦
    (φ.mem_nonemptyAddresses_iff_crossCliques_nonempty hj).mpr (hne x)
  exact ⟨by simpa [huniv] using φ.polyadOfAddress_bijOn hj,
    fun hjk ↦ by simpa [huniv] using φ.cellOfAddress_bijOn (mem_Icc.mp hj).1 hjk⟩

/-- For `j ≤ 1`, every address in `AddressSpace a (j + 1) j` is nonempty. -/
theorem nonemptyAddresses_eq_univ_of_le_one {j : ℕ} (hj1 : j ≤ 1) (hjk : j ≤ k - 1) :
    φ.nonemptyAddresses j hjk = univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ (φ.mem_nonemptyAddresses hjk).mpr ?_
  obtain ⟨J, hJ, hclJ⟩ := P.exists_crossEdge_clusterSetOf x.clusters
  rw [x.card_clusters] at hJ
  refine ⟨J, hJ, AddressSpace.ext hclJ.symm (funext fun r ↦ funext fun Λ ↦ ?_)⟩
  have hnot : ¬ (r ∈ Icc 2 j ∧ Λ ∈ x.clusters.powersetCard r) := fun h ↦ by
    have := (mem_Icc.mp h.1).1; have := (mem_Icc.mp h.1).2; omega
  rw [x.label_eq_zero r Λ hnot,
    (φ.addressOfSet j hjk J hJ).label_eq_zero r Λ (by simpa [hclJ] using hnot)]

/-- Extended polyad `\hat{P}^{(j)}(\hat{x})` for `x : AddressSpace a ℓ j` (`ℓ ≥ j + 1`). -/
def extendedPolyad (j ℓ : ℕ) (x : AddressSpace a ℓ j) : Finset (Finset V) :=
  (univ.filter fun y : AddressSpace a (j + 1) j ↦ y.IsSubAddress x).biUnion (φ.polyadOfAddress j)

/-- Extended polyad decomposition into `(j + 1)`-cells for `1 ≤ j` and `j + 2 ≤ ℓ`. -/
theorem extendedPolyad_eq_biUnion_cellOfAddress {j ℓ : ℕ} (hj1 : 1 ≤ j) (hℓ : j + 2 ≤ ℓ)
    (x : AddressSpace a ℓ (j + 1)) :
    φ.extendedPolyad (j + 1) ℓ x =
      (univ.filter fun z : AddressSpace a (j + 1) j ↦ z.IsSubAddress x).biUnion fun z ↦
        φ.cellOfAddress j z (x.label (j + 1) z.clusters) := by
  ext e; simp only [extendedPolyad, mem_biUnion, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨y, hyx, hey⟩ ↦ ?_, fun ⟨z, hzx, hez⟩ ↦ ?_⟩
  · rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress hj1 y] at hey
    rcases mem_biUnion.mp hey with ⟨z, hz, hez⟩
    have hzy := (mem_filter.mp hz).2
    refine ⟨z, hzy.trans hyx, ?_⟩
    rwa [hyx.2.2 (j + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩) z.clusters
      (mem_powersetCard.mpr ⟨hzy.2.1, z.card_clusters⟩)] at hez
  · obtain ⟨S, hzs, hSx, hSc⟩ := exists_subset_between (n := j + 2) hzx.2.1
      (by rw [z.card_clusters]; omega) (by rw [x.card_clusters]; omega)
    let y := x.restrict le_rfl S hSx hSc
    have hzy : z.IsSubAddress y :=
      ⟨Nat.le_succ j, by simpa only [y, AddressSpace.restrict_clusters] using hzs,
        fun r hr Λ hΛ ↦ by
          rw [AddressSpace.restrict_label x le_rfl S hSx hSc
            (Icc_subset_Icc_right (Nat.le_succ j) hr) (powersetCard_mono hzs hΛ)]
          exact hzx.2.2 r hr Λ hΛ⟩
    refine ⟨y, x.restrict_isSubAddress le_rfl S hSx hSc, ?_⟩
    rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress hj1 y]
    refine mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hzy⟩, ?_⟩
    rwa [AddressSpace.restrict_label x le_rfl S hSx hSc (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      (mem_powersetCard.mpr ⟨hzs, z.card_clusters⟩)]

/-- For every crossing `ℓ`-set `L` (`j + 1 ≤ ℓ`, `1 ≤ j ≤ k - 1`), there is a unique
`x : AddressSpace a ℓ j` with `L ∈ crossCliquesOf P.cluster j ℓ (φ.extendedPolyad j ℓ x)`,
namely `φ.addressOfSet j hj L hL`. -/
theorem existsUnique_extendedPolyad {j ℓ : ℕ} (hj : j ∈ Icc 1 (k - 1)) (hℓ : j + 1 ≤ ℓ)
    {L : Finset V} (hL : L ∈ crossEdgesOf P.cluster ℓ) :
    ∃! x : AddressSpace a ℓ j,
      L ∈ crossCliquesOf P.cluster j ℓ (φ.extendedPolyad j ℓ x) := by
  have hj1 := (mem_Icc.mp hj).1; have hjk := (mem_Icc.mp hj).2
  refine ⟨φ.addressOfSet j hjk L hL, mem_crossCliquesOf.mpr ⟨hL, fun I hIL ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨K, hKc, hIK, hKL⟩ := P.exists_insert_crossEdge hℓ hL hIL
    refine mem_biUnion.mpr ⟨φ.addressOfSet j hjk K hKc,
      mem_filter.mpr ⟨mem_univ _, φ.addressOfSet_isSubAddress le_rfl hjk hKc hL hKL⟩, ?_⟩
    rw [φ.polyadOfAddress_addressOfSet hj hKc]
    exact (mem_crossCliquesOf.mp (P.mem_crossCliquesOf_polyadOfSet hj1 hjk hKc)).2
      (mem_powersetCard.mpr ⟨hIK, (mem_powersetCard.mp hIL).2⟩)
  · rcases mem_crossCliquesOf.mp hx with ⟨_, hLsub⟩
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · have hsub : clusterSetOf P.cluster L ⊆ x.clusters := fun _ hs ↦ by
        rcases mem_clusterSetOf.mp hs with ⟨v, hv⟩
        rcases mem_biUnion.mp (hLsub (mem_powersetCard.mpr
          ⟨singleton_subset_iff.mpr (mem_inter.mp hv).1, rfl⟩)) with ⟨y, hy, hvy⟩
        obtain ⟨t, hty, hvt⟩ := mem_biUnion.mp ((mem_powersetCard.mp hvy).1 (mem_singleton_self v))
        exact (AddressSpace.isSubAddress_iff.mp (mem_filter.mp hy).2).2.1
          ((P.existsUnique_cluster_mem v).unique (mem_inter.mp hv).2 hvt ▸ hty)
      have hcl : x.clusters = clusterSetOf P.cluster L :=
        (eq_of_subset_of_card_le hsub (by rw [P.card_clusterSetOf hL, x.card_clusters])).symm
      exact AddressSpace.ext hcl (funext fun r ↦ funext fun Λ ↦ by
        rw [x.label_eq_zero r Λ (by simp), (φ.addressOfSet 1 hjk L hL).label_eq_zero r Λ (by simp)])
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      refine φ.address_eq_of_step hjk (by omega) hL fun I hIL ↦ ?_
      have hIc := P.mem_crossEdgesOf_sub hL hIL; have hIext := hLsub hIL
      rw [φ.extendedPolyad_eq_biUnion_cellOfAddress (by omega) (by omega) x] at hIext
      rcases mem_biUnion.mp hIext with ⟨z, hz, hIz⟩
      have hzx := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hz).2
      have hsp := φ.cellOfAddress_mem_spec (by omega) hjk (x.label_lt (m + 2)
        (mem_Icc.mpr ⟨by omega, le_rfl⟩) z.clusters
        (mem_powersetCard.mpr ⟨hzx.2.1, z.card_clusters⟩)) hIz
      have hzI : z = φ.addressOfSet (m + 1) (by omega) I hIc :=
        ((φ.address_ind (m + 1) (by omega) (by omega)).2 z I hsp.2.1).2
      refine ⟨hIc, hzI ▸ (mem_filter.mp hz).2, ?_⟩
      rw [← addressOfSet_clusters φ (m + 1) (by omega) I hIc, ← hzI,
        P.cellOfEdge_eq_of_mem (mem_Icc.mpr ⟨by omega, hjk⟩) hsp.1 hIz, hsp.2.2]

/-- Address-indexed hypergraph complex `\hat{\mathcal{P}}(\hat{x})` of rank `j`. -/
def complexOfAddress (j : ℕ) (hj : j ∈ Icc 1 (k - 1)) (x : AddressSpace a (j + 1) j) :
    HypergraphComplex j V :=
  let F : (i : ℕ) → i ≤ j → Finset (Finset V) := fun i hi ↦
    if i = 0 then {∅}
    else φ.extendedPolyad i (j + 1) (x.restrict hi x.clusters Subset.rfl x.card_clusters)
  have hfc : ∀ i (hi : i ≤ j), ∀ s ∈ F i hi, #s = i := fun i hi s hs ↦ by
    by_cases hi0 : i = 0; · subst hi0; simpa [F] using hs
    simp only [F, hi0, ↓reduceIte, extendedPolyad, mem_biUnion, mem_filter, mem_univ,
      true_and] at hs
    rcases hs with ⟨y, _, hsy⟩
    have hiIcc : i ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, hi.trans (mem_Icc.mp hj).2⟩
    rcases eq_or_lt_of_le (mem_Icc.mp hiIcc).1 with rfl | hi2
    · exact (mem_powersetCard.mp hsy).2
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      rw [φ.polyadOfAddress_eq_biUnion_cellOfAddress (by omega) y] at hsy
      rcases mem_biUnion.mp hsy with ⟨z, hz, hsz⟩
      have hzy := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hz).2
      have hsp := φ.cellOfAddress_mem_spec (by omega) (mem_Icc.mp hiIcc).2 (y.label_lt (m + 2)
        (mem_Icc.mpr ⟨by omega, le_rfl⟩) z.clusters
        (mem_powersetCard.mpr ⟨hzy.2.1, z.card_clusters⟩)) hsz
      exact (mem_crossEdgesOf.mp (mem_crossCliquesOf.mp hsp.2.1).1).1
  { faces := F, face_card := hfc, empty_mem := by simp [F]
    down_closed := down_closed_of_step F hfc fun m hm hm1 u hu v hvu hvc ↦ by
      simp only [F, show m ≠ 0 by omega, ↓reduceIte] at hu
      rcases eq_or_lt_of_le hm1 with rfl | hm2; · simp [F, card_eq_zero.mp hvc]
      simp only [F, show m - 1 ≠ 0 by omega, ↓reduceIte]
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
      rw [φ.extendedPolyad_eq_biUnion_cellOfAddress (by omega) (by omega)] at hu
      rcases mem_biUnion.mp hu with ⟨z, hz, huz⟩
      have hzx := AddressSpace.isSubAddress_iff.mp (mem_filter.mp hz).2
      have hzsub : z.clusters ⊆ x.clusters := by
        simpa only [AddressSpace.restrict_clusters] using hzx.2.1
      have hsp := φ.cellOfAddress_mem_spec (by omega) (hm.trans (mem_Icc.mp hj).2)
        ((x.restrict hm _ _ _).label_lt (r + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩) z.clusters
          (mem_powersetCard.mpr ⟨hzx.2.1, z.card_clusters⟩)) huz
      refine mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,
        ⟨le_rfl, by simpa only [AddressSpace.restrict_clusters] using hzsub, fun i hi Λ hΛ ↦ by
          rw [hzx.2.2 i hi Λ hΛ,
            AddressSpace.restrict_label x hm _ _ _ (Icc_subset_Icc_right (Nat.le_succ _) hi)
              (powersetCard_mono hzsub hΛ),
            AddressSpace.restrict_label x (by omega) _ _ _ hi (powersetCard_mono hzsub hΛ)]⟩⟩,
        (mem_crossCliquesOf.mp hsp.2.1).2 (mem_powersetCard.mpr ⟨hvu, hvc⟩)⟩ }

/-- Whenever `J ∈ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)`, the complex
`φ.complexOfAddress j hj x` agrees level-by-level with `P.complexOfSet J hJ`. -/
theorem complexOfAddress_faces_eq_of_mem_crossCliques {j : ℕ} (hj : j ∈ Icc 1 (k - 1))
    {x : AddressSpace a (j + 1) j} {J : Finset V}
    (hJ : J ∈ crossCliquesOf P.cluster j (j + 1) (φ.polyadOfAddress j x)) :
    ∀ i (hi : i ≤ j), (φ.complexOfAddress j hj x).faces i hi =
      (P.complexOfSet J (mem_crossCliquesOf.mp hJ).1).faces i
        (le_min (by omega) (hi.trans (mem_Icc.mp hj).2)) := by
  have hJc := (mem_crossCliquesOf.mp hJ).1
  have hxJ := ((φ.address_ind j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2 x J hJ).2
  intro i hi; by_cases hi0 : i = 0
  · subst hi0; simp [complexOfAddress, complexOfSet]
  · simp only [complexOfAddress, complexOfSet, hi0, ↓reduceIte]
    have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hik : i ≤ k - 1 := hi.trans (mem_Icc.mp hj).2
    have hres : x.restrict hi x.clusters Subset.rfl x.card_clusters = φ.addressOfSet i hik J hJc :=
      AddressSpace.eq_of_isSubAddress_of_clusters_eq (x.restrict_isSubAddress hi _ _ _)
        (hxJ ▸ φ.addressOfSet_isSubAddress hi (mem_Icc.mp hj).2 hJc hJc Subset.rfl)
        (by rw [AddressSpace.restrict_clusters, hxJ, addressOfSet_clusters, addressOfSet_clusters])
    rw [hres, extendedPolyad, P.polyadOfSet_eq_biUnion_cellOfEdge hi1 hik hJc]
    ext e; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨y, hy, hey⟩ ↦ ?_, fun ⟨I, hIJ, heI⟩ ↦ ?_⟩
    · obtain ⟨K, ⟨hKJ, hKc, hyK⟩, _⟩ := φ.existsUnique_subset_of_isSubAddress hik hJc hy
      rw [hyK, φ.polyadOfAddress_addressOfSet (mem_Icc.mpr ⟨hi1, hik⟩) hKc,
        P.polyadOfSet_eq_biUnion_cellOfEdge hi1 hik hKc] at hey
      rcases mem_biUnion.mp hey with ⟨I, hIK, heI⟩
      exact ⟨I, powersetCard_mono (mem_powersetCard.mp hKJ).1 hIK, heI⟩
    · obtain ⟨K, hKc, hIK, hKJ⟩ := P.exists_insert_crossEdge (by omega) hJc hIJ
      refine ⟨φ.addressOfSet i hik K hKc, φ.addressOfSet_isSubAddress le_rfl hik hKc hJc hKJ, ?_⟩
      rw [φ.polyadOfAddress_addressOfSet (mem_Icc.mpr ⟨hi1, hik⟩) hKc,
        P.polyadOfSet_eq_biUnion_cellOfEdge hi1 hik hKc]
      exact mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨hIK, (mem_powersetCard.mp hIJ).2⟩, heI⟩

end Labelling

/-- For a `T`-bounded family `P` and `j ∈ Icc 1 (k - 1)`,
`#(P.polyads j) ≤ Fintype.card (AddressSpace a (j + 1) j) ≤ T ^ (2 ^ (j + 1) - 1)`. -/
theorem card_polyads_le_of_bounded {T : ℕ} (hT : P.IsBounded T) {j : ℕ} (hj : j ∈ Icc 1 (k - 1)) :
    #(P.polyads j) ≤ Fintype.card (AddressSpace a (j + 1) j) ∧
      Fintype.card (AddressSpace a (j + 1) j) ≤ T ^ (2 ^ (j + 1) - 1) := by
  obtain ⟨φ⟩ := P.exists_labelling
  have hj1 := (mem_Icc.mp hj).1; have hjk := (mem_Icc.mp hj).2
  have hbij := φ.polyadOfAddress_bijOn hj
  refine ⟨?_, ?_⟩
  · rw [← card_univ, ← card_bij (fun x _ ↦ φ.polyadOfAddress j x)
      (fun _ hx ↦ mem_coe.mp (hbij.mapsTo (mem_coe.mpr hx)))
      (fun _ h1 _ h2 ↦ hbij.injOn (mem_coe.mpr h1) (mem_coe.mpr h2))
      (fun _ hP ↦ let ⟨x, hx, he⟩ := hbij.surjOn (mem_coe.mpr hP); ⟨x, mem_coe.mp hx, he⟩)]
    exact card_le_univ _
  · have ha1 : a 1 ≤ T := hT 1 (mem_Icc.mpr ⟨le_rfl, by have := P.two_le_k; omega⟩)
    have hTpos : 1 ≤ T := le_trans (by have := P.two_le_k; have := P.k_le_a1; omega) ha1
    have h1 : (a 1).choose (j + 1) ≤ T ^ ((j + 1).choose 1) := by
      rw [Nat.choose_one_right]
      exact (nat_choose_le_pow (a 1) (j + 1)).trans (Nat.pow_le_pow_left ha1 _)
    have h2 : (∏ i ∈ Icc 2 j, (a i) ^ ((j + 1).choose i)) ≤ ∏ i ∈ Icc 2 j, T ^ ((j + 1).choose i) :=
      prod_le_prod fun i hi ↦ Nat.pow_le_pow_left
        (hT i (mem_Icc.mpr ⟨by have := (mem_Icc.mp hi).1; omega, (mem_Icc.mp hi).2.trans hjk⟩)) _
    have hsum_le : ∑ i ∈ Icc 1 j, (j + 1).choose i ≤ 2 ^ (j + 1) - 1 := by
      have htot := sum_erase_add (range (j + 2)) (fun i ↦ (j + 1).choose i) (a := 0) (by simp)
      rw [Nat.sum_range_choose, Nat.choose_zero_right] at htot
      exact (sum_le_sum_of_subset (s := Icc 1 j) (t := (range (j + 2)).erase 0) fun i hi ↦
        mem_erase.mpr ⟨by have := (mem_Icc.mp hi).1; omega,
          mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)⟩).trans (by omega)
    rw [card_addressSpace]
    calc (a 1).choose (j + 1) * ∏ i ∈ Icc 2 j, (a i) ^ ((j + 1).choose i)
        ≤ T ^ ((j + 1).choose 1) * ∏ i ∈ Icc 2 j, T ^ ((j + 1).choose i) := Nat.mul_le_mul h1 h2
      _ = T ^ (∑ i ∈ Icc 1 j, (j + 1).choose i) := by
          rw [← prod_pow_eq_pow_sum, show Icc 1 j = insert 1 (Icc 2 j) by ext i; simp; omega,
            prod_insert (by simp)]
      _ ≤ T ^ (2 ^ (j + 1) - 1) := Nat.pow_le_pow_right hTpos hsum_le

/-- For a `T`-bounded family `P` and `j ∈ Icc 2 (k - 1)`, `#(P.parts j) ≤ T ^ (2 ^ j)`. -/
theorem card_parts_le_of_bounded {T : ℕ} (hT : P.IsBounded T) {j : ℕ} (hj : j ∈ Icc 2 (k - 1)) :
    #(P.parts j) ≤ T ^ (2 ^ j) := by
  obtain ⟨φ⟩ := P.exists_labelling
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := (mem_Icc.mp hj).1; omega⟩
  have hm1 : 1 ≤ m := by have := (mem_Icc.mp hj).1; omega
  have hmk : m ≤ k - 1 := by have := (mem_Icc.mp hj).2; omega
  have hbij := φ.cellOfAddress_bijOn hm1 (mem_Icc.mp hj).2
  have hmem : ∀ {p : AddressSpace a (m + 1) m × ℕ},
      p ∈ φ.nonemptyAddresses m hmk ×ˢ range (a (m + 1)) →
      p ∈ (φ.nonemptyAddresses m hmk : Set _) ×ˢ (range (a (m + 1)) : Set ℕ) :=
    fun hp ↦ Set.mk_mem_prod (mem_coe.mpr (mem_product.mp hp).1) (mem_coe.mpr (mem_product.mp hp).2)
  have hcard : #(P.parts (m + 1)) = #(φ.nonemptyAddresses m hmk) * a (m + 1) := by
    have heq := card_bij (s := φ.nonemptyAddresses m hmk ×ˢ range (a (m + 1)))
      (t := P.parts (m + 1)) (fun p _ ↦ φ.cellOfAddress m p.1 p.2)
      (fun _ hp ↦ mem_coe.mp (hbij.mapsTo (hmem hp)))
      (fun _ h1 _ h2 ↦ hbij.injOn (hmem h1) (hmem h2))
      (fun _ hC ↦ let ⟨p, ⟨h1, h2⟩, he⟩ := hbij.surjOn (mem_coe.mpr hC)
        ⟨p, mem_product.mpr ⟨mem_coe.mp h1, mem_coe.mp h2⟩, he⟩)
    rw [← heq, card_product, card_range]
  calc #(P.parts (m + 1))
      ≤ Fintype.card (AddressSpace a (m + 1) m) * T := hcard ▸
        Nat.mul_le_mul (card_le_univ _) (hT (m + 1) (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hj).2⟩))
    _ ≤ T ^ (2 ^ (m + 1) - 1) * T := Nat.mul_le_mul_right T
        (P.card_polyads_le_of_bounded hT (mem_Icc.mpr ⟨hm1, hmk⟩)).2
    _ = T ^ (2 ^ (m + 1)) := by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by omega))]

/-- If `P.Refines Q`, then the polyad-clique partition of `P` at level `j` refines that of `Q`. -/
theorem Refines.polyad_crossCliques_refines {aQ : ℕ → ℕ} {Q : PartitePartitionFamily k aQ V}
    (href : P.Refines Q) (φP : P.Labelling) (φQ : Q.Labelling) {j : ℕ} (hj : j ∈ Icc 1 (k - 1)) :
    PartRefines (crossEdgesOf P.cluster (j + 1)) (crossEdgesOf Q.cluster (j + 1))
      ((univ : Finset (AddressSpace a (j + 1) j)).image fun x ↦
        crossCliquesOf P.cluster j (j + 1) (φP.polyadOfAddress j x))
      ((univ : Finset (AddressSpace aQ (j + 1) j)).image fun y ↦
        crossCliquesOf Q.cluster j (j + 1) (φQ.polyadOfAddress j y)) := by
  have hj1 := (mem_Icc.mp hj).1; have hjk := (mem_Icc.mp hj).2
  have hcl_sub : ∀ v s, v ∈ P.cluster s → ∀ t, v ∈ Q.cluster t → P.cluster s ⊆ Q.cluster t :=
    fun v s hvs t hvt ↦ by
      rcases href.1 (P.cluster s) (mem_image_of_mem _ (mem_univ s)) with ⟨C, hC, hsubC⟩ | hsubC
      · rcases mem_image.mp hC with ⟨_, _, rfl⟩
        rwa [(Q.existsUnique_cluster_mem v).unique hvt (hsubC hvs)]
      · rw [sdiff_self] at hsubC; exact absurd (hsubC hvs) (by simp)
  intro S hS; rcases mem_image.mp hS with ⟨x, _, rfl⟩
  by_cases hsub : crossCliquesOf P.cluster j (j + 1) (φP.polyadOfAddress j x) ⊆
      crossEdgesOf P.cluster (j + 1) \ crossEdgesOf Q.cluster (j + 1)
  · exact Or.inr hsub
  · rcases not_subset.mp hsub with ⟨J, hJcl, hJnot⟩
    have hJP := (mem_crossCliquesOf.mp hJcl).1
    have hJQ : J ∈ crossEdgesOf Q.cluster (j + 1) :=
      by_contra fun hn ↦ hJnot (mem_sdiff.mpr ⟨hJP, hn⟩)
    let y := φQ.addressOfSet j hjk J hJQ
    refine Or.inl ⟨crossCliquesOf Q.cluster j (j + 1) (φQ.polyadOfAddress j y),
      mem_image_of_mem _ (mem_univ y), ?_⟩
    rw [((φP.address_ind j hj1 hjk).2 x J hJcl).2, φP.polyadOfAddress_addressOfSet hj hJP,
      φQ.polyadOfAddress_addressOfSet hj hJQ]
    have hPsubQ : P.polyadOfSet j J ⊆ Q.polyadOfSet j J := by
      rw [P.polyadOfSet_eq_biUnion_cellOfEdge hj1 hjk hJP,
        Q.polyadOfSet_eq_biUnion_cellOfEdge hj1 hjk hJQ]
      refine biUnion_mono fun I hIJ ↦ ?_
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hIJ).2
        obtain ⟨s, hvs, _⟩ := P.existsUnique_cluster_mem v
        obtain ⟨t, hvt, _⟩ := Q.existsUnique_cluster_mem v
        intro e he
        simp only [cellOfEdge, ↓reduceIte, mem_biUnion, mem_clusterSetOf, mem_powersetCard] at he ⊢
        rcases he with ⟨s', ⟨w, hw⟩, hes', he1⟩
        have hss : s' = s := (P.existsUnique_cluster_mem v).unique
          (mem_singleton.mp (mem_inter.mp hw).1 ▸ (mem_inter.mp hw).2) hvs
        exact ⟨t, ⟨v, mem_inter.mpr ⟨mem_singleton_self v, hvt⟩⟩,
          (hss ▸ hes').trans (hcl_sub v s hvs t hvt), he1⟩
      · have hjIcc : j ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨hj2, hjk⟩
        have hIP := P.mem_crossEdgesOf_sub hJP hIJ; have hIQ := Q.mem_crossEdgesOf_sub hJQ hIJ
        rcases href.2 j hjIcc _ (P.cellOfEdge_mem hjIcc hIP).1 with ⟨D, hD, hsubD⟩ | hsubD
        · rwa [Q.cellOfEdge_eq_of_mem hjIcc hD (hsubD (P.cellOfEdge_mem hjIcc hIP).2)]
        · exact absurd (mem_sdiff.mp (hsubD (P.cellOfEdge_mem hjIcc hIP).2)).2 (not_not.mpr hIQ)
    obtain ⟨Λ, hΛ, hΛP⟩ := P.polyads_partite hj (mem_image_of_mem _ hJP)
    have hΛeq : Λ = clusterSetOf P.cluster J :=
      (eq_of_subset_of_card_le (P.clusterSetOf_subset_of_powersetCard hj1
        (by rw [(mem_crossEdgesOf.mp hJP).1]; omega) fun e he ↦
          (hΛP e ((mem_crossCliquesOf.mp (P.mem_crossCliquesOf_polyadOfSet hj1 hjk hJP)).2 he)).2)
        (by rw [(mem_powersetCard.mp hΛ).2, P.card_clusterSetOf hJP])).symm
    intro J' hJ'; rcases mem_crossCliquesOf.mp hJ' with ⟨hJ'P, hJ'sub⟩
    have hJ'cl : clusterSetOf P.cluster J' ⊆ clusterSetOf P.cluster J := hΛeq ▸
      P.clusterSetOf_subset_of_powersetCard hj1 (by rw [(mem_crossEdgesOf.mp hJ'P).1]; omega)
        fun e he ↦ (hΛP e (hJ'sub he)).2
    refine mem_crossCliquesOf.mpr ⟨mem_crossEdgesOf.mpr ⟨(mem_crossEdgesOf.mp hJ'P).1, fun t ↦
      card_le_one.mpr fun u hu v hv ↦ by_contra fun huv ↦ ?_⟩, hJ'sub.trans hPsubQ⟩
    rcases mem_inter.mp hu with ⟨huJ, hut⟩; rcases mem_inter.mp hv with ⟨hvJ, hvt⟩
    obtain ⟨su, husu, _⟩ := P.existsUnique_cluster_mem u
    obtain ⟨sv, hvsv, _⟩ := P.existsUnique_cluster_mem v
    have hne_s : su ≠ sv := fun heq ↦ huv <| card_le_one.mp ((mem_crossEdgesOf.mp hJ'P).2 su) u
      (mem_inter.mpr ⟨huJ, husu⟩) v (mem_inter.mpr ⟨hvJ, heq ▸ hvsv⟩)
    have hlift : ∀ {w s}, w ∈ J' → w ∈ P.cluster s → ∃ w₀, w₀ ∈ J ∧ w₀ ∈ P.cluster s := by
      intro w s hwJ hws
      have hmem : s ∈ clusterSetOf P.cluster J :=
        hJ'cl (mem_clusterSetOf.mpr ⟨w, mem_inter.mpr ⟨hwJ, hws⟩⟩)
      obtain ⟨w₀, hw₀⟩ := mem_clusterSetOf.mp hmem; exact ⟨w₀, mem_inter.mp hw₀⟩
    obtain ⟨u₀, hu₀J, hu₀s⟩ := hlift huJ husu; obtain ⟨v₀, hv₀J, hv₀s⟩ := hlift hvJ hvsv
    have hu₀v₀ : u₀ ≠ v₀ := fun h ↦ hne_s <| (P.existsUnique_cluster_mem u₀).unique hu₀s (h ▸ hv₀s)
    exact hu₀v₀ (card_le_one.mp ((mem_crossEdgesOf.mp hJQ).2 t) u₀
      (mem_inter.mpr ⟨hu₀J, hcl_sub u su husu t hut hu₀s⟩) v₀
      (mem_inter.mpr ⟨hv₀J, hcl_sub v sv hvsv t hvt hv₀s⟩))

end Core

private lemma polyadOfAddress_eq_of_data_eq {V : Type*} [Fintype V] [DecidableEq V]
    {k₁ k₂ : ℕ} {a : ℕ → ℕ} {P₁ : PartitePartitionFamily k₁ a V}
    {P₂ : PartitePartitionFamily k₂ a V} (φ₁ : P₁.Labelling) (φ₂ : P₂.Labelling)
    (hcl : P₁.cluster = P₂.cluster) (hp : P₁.parts = P₂.parts) (hf : φ₁.toFun = φ₂.toFun) :
    ∀ j (x : AddressSpace a (j + 1) j), φ₁.polyadOfAddress j x = φ₂.polyadOfAddress j x
  | 0, _ => rfl
  | 1, _ => by simp only [Labelling.polyadOfAddress, hcl]
  | j + 2, _ => by simp only [Labelling.polyadOfAddress, hcl, hp, hf,
      polyadOfAddress_eq_of_data_eq φ₁ φ₂ hcl hp hf (j + 1)]

/-- Constructs a `PartitePartitionFamily k a V` and matching `a`-labelling from address-indexed
cells `P' j` (uniformity `j + 1`) and polyads `Phat' j` satisfying `(FP1)–(FP3)`. -/
theorem ofAddressIndexed {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {a : ℕ → ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a 1) (cluster : Fin (a 1) → Finset V)
    (hdisj : Pairwise fun s t ↦ Disjoint (cluster s) (cluster t))
    (hne : ∀ s, (cluster s).Nonempty) (hcov : univ.biUnion cluster = univ)
    (P' : (j : ℕ) → AddressSpace a (j + 1) j → ℕ → Finset (Finset V))
    (Phat' : (j : ℕ) → AddressSpace a (j + 1) j → Finset (Finset V))
    (hFP1 : ∀ j, 1 ≤ j → j + 1 ≤ k - 1 → ∀ x : AddressSpace a (j + 1) j, ∀ b < a (j + 1),
      (P' j x b).Nonempty)
    (hFP2 : ∀ j, 1 ≤ j → j + 1 ≤ k - 1 → ∀ x : AddressSpace a (j + 1) j,
      (∀ b₁ < a (j + 1), ∀ b₂ < a (j + 1), b₁ ≠ b₂ → Disjoint (P' j x b₁) (P' j x b₂)) ∧
      (range (a (j + 1))).biUnion (P' j x) = crossCliquesOf cluster j (j + 1) (Phat' j x))
    (hFP3_one : ∀ x : AddressSpace a 2 1,
      Phat' 1 x = (x.clusters.biUnion cluster).powersetCard 1)
    (hFP3 : ∀ j, 1 ≤ j → j + 1 ≤ k - 1 → ∀ x : AddressSpace a (j + 2) (j + 1),
      Phat' (j + 1) x =
        (univ.filter fun y : AddressSpace a (j + 1) j ↦ y.IsSubAddress x).biUnion
          fun y ↦ P' j y (x.label (j + 1) y.clusters)) :
    ∃ (P : PartitePartitionFamily k a V) (φ : P.Labelling),
      P.cluster = cluster ∧
      (∀ j, 1 ≤ j → j + 1 ≤ k - 1 → ∀ x : AddressSpace a (j + 1) j, ∀ b < a (j + 1),
        φ.toFun (j + 1) (P' j x b) = b ∧ φ.cellOfAddress j x b = P' j x b) ∧
      (∀ j ∈ Icc 1 (k - 1), ∀ x : AddressSpace a (j + 1) j, φ.polyadOfAddress j x = Phat' j x) := by
  classical
  let parts : ℕ → Finset (Finset (Finset V))
    | 0 => ∅
    | j + 1 => (univ : Finset (AddressSpace a (j + 1) j)).biUnion fun x ↦
        (range (a (j + 1))).image (P' j x)
  let labelFn : ℕ → Finset (Finset V) → ℕ
    | 0, _ => 0
    | j + 1, C =>
      if h : ∃ p : AddressSpace a (j + 1) j × ℕ, p.2 < a (j + 1) ∧ P' j p.1 p.2 = C
      then h.choose.2 else 0
  suffices hmain : ∀ d (hdk : d + 2 ≤ k),
      ∃ (h1 : ∀ j ∈ Icc 2 (d + 1), ∀ C ∈ parts j, C.Nonempty)
        (h2 : ∀ j ∈ Icc 2 (d + 1), (parts j : Set (Finset (Finset V))).PairwiseDisjoint id)
        (h3 : ∀ j ∈ Icc 2 (d + 1), (parts j).biUnion id = crossEdgesOf cluster j)
        (h4 : ∀ j ∈ Icc 2 (d + 1), ∀ C ∈ parts j,
          ∃ Phat ∈ polyadsAux cluster parts (j - 1), C ⊆ crossCliquesOf cluster (j - 1) j Phat)
        (h5 : ∀ j ∈ Icc 2 (d + 1), ∀ Phat ∈ polyadsAux cluster parts (j - 1),
          #((parts j).filter fun C ↦ C ⊆ crossCliquesOf cluster (j - 1) j Phat) = a j)
        (h6 : ∀ j ∈ Icc 2 (d + 1), ∀ C ∈ parts j, labelFn j C < a j)
        (h7 : ∀ j ∈ Icc 2 (d + 1), ∀ Phat ∈ polyadsAux cluster parts (j - 1),
          Set.InjOn (labelFn j)
            ((parts j).filter fun C ↦ C ⊆ crossCliquesOf cluster (j - 1) j Phat)),
      let Pm : PartitePartitionFamily (d + 2) a V :=
        ⟨by omega, hdk.trans hka, cluster, hdisj, hne, hcov, parts, h1, h2, h3, h4, h5⟩
      let φm : Pm.Labelling := ⟨labelFn, h6, h7⟩
      (∀ j, 1 ≤ j → j + 1 ≤ d + 1 → ∀ x : AddressSpace a (j + 1) j, ∀ b < a (j + 1),
        φm.toFun (j + 1) (P' j x b) = b ∧ φm.cellOfAddress j x b = P' j x b) ∧
      (∀ j ∈ Icc 1 (d + 1), ∀ x : AddressSpace a (j + 1) j, φm.polyadOfAddress j x = Phat' j x) by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    obtain rfl : k = d + 2 := by omega
    rcases hmain d le_rfl with ⟨h1, h2, h3, h4, h5, h6, h7, hcell, hpoly⟩
    exact ⟨⟨hk, hka, cluster, hdisj, hne, hcov, parts, h1, h2, h3, h4, h5⟩,
      ⟨labelFn, h6, h7⟩, rfl, hcell, hpoly⟩
  intro d; induction d with
  | zero =>
    intro _
    refine ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ _ h ↦ by omega, fun j hj x ↦ ?_⟩
    obtain rfl : j = 1 := by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
    exact (hFP3_one x).symm
  | succ r ih =>
    intro hrk0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hcellm, hpolym⟩ := ih (by omega)
    let Pm : PartitePartitionFamily (r + 2) a V :=
      ⟨by omega, by omega, cluster, hdisj, hne, hcov, parts, h1, h2, h3, h4, h5⟩
    let φm : Pm.Labelling := ⟨labelFn, h6, h7⟩
    have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
    have hrk : r + 1 + 1 ≤ k - 1 := by omega
    have hr1Icc : r + 1 ∈ Icc 1 (r + 1) := mem_Icc.mpr ⟨hr1, le_rfl⟩
    have hFP1' := hFP1 (r + 1) hr1 hrk; have hFP2' := hFP2 (r + 1) hr1 hrk
    have hpolym' : ∀ j ∈ Icc 1 (r + 1), ∀ x : AddressSpace a (j + 1) j,
        φm.polyadOfAddress j x = Phat' j x := hpolym
    have hcellm' : ∀ j, 1 ≤ j → j + 1 ≤ r + 1 → ∀ x : AddressSpace a (j + 1) j, ∀ b < a (j + 1),
        φm.toFun (j + 1) (P' j x b) = b ∧ φm.cellOfAddress j x b = P' j x b := hcellm
    have hpart_cl := φm.polyadOfAddress_crossCliques_partition hr1Icc
    have hdisj_cl : Pairwise fun x₁ x₂ : AddressSpace a (r + 2) (r + 1) ↦
        Disjoint (crossCliquesOf cluster (r + 1) (r + 2) (Phat' (r + 1) x₁))
          (crossCliquesOf cluster (r + 1) (r + 2) (Phat' (r + 1) x₂)) := fun x₁ x₂ hne ↦ by
      have hd := hpart_cl.2 hne; dsimp only at hd
      rwa [hpolym' (r + 1) hr1Icc x₁, hpolym' (r + 1) hr1Icc x₂] at hd
    have hcov_cl : ((univ : Finset (AddressSpace a (r + 2) (r + 1))).biUnion fun x ↦
        crossCliquesOf cluster (r + 1) (r + 2) (Phat' (r + 1) x)) =
        crossEdgesOf cluster (r + 2) := by
      have hc := hpart_cl.1; simp_rw [hpolym' (r + 1) hr1Icc] at hc; exact hc
    have har_pos : 0 < a (r + 2) := by
      by_contra h0; push Not at h0
      obtain ⟨S, _, hSc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (a 1)))) (n := r + 2)
        (by rw [card_univ, Fintype.card_fin]; omega)
      obtain ⟨e, he, _⟩ := Pm.exists_crossEdge_clusterSetOf S
      rw [hSc, ← hcov_cl] at he; rcases mem_biUnion.mp he with ⟨x, _, hex⟩
      rw [← (hFP2' x).2, Nat.eq_zero_of_le_zero h0] at hex; simp at hex
    have hall_ne : ∀ x : AddressSpace a (r + 2) (r + 1),
        (crossCliquesOf cluster (r + 1) (r + 2) (φm.polyadOfAddress (r + 1) x)).Nonempty :=
      fun x ↦ by
        rw [hpolym' (r + 1) hr1Icc x, ← (hFP2' x).2]
        obtain ⟨e, he⟩ := hFP1' x 0 har_pos
        exact ⟨e, mem_biUnion.mpr ⟨0, mem_range.mpr har_pos, he⟩⟩
    have hbij_prev := (φm.polyadOfAddress_bijective_of_all_nonempty hr1Icc hall_ne).1
    have hP'_sub : ∀ x : AddressSpace a (r + 2) (r + 1), ∀ b < a (r + 2),
        P' (r + 1) x b ⊆ crossCliquesOf cluster (r + 1) (r + 2) (Phat' (r + 1) x) := fun x b hb ↦
      (subset_biUnion_of_mem (P' (r + 1) x) (mem_range.mpr hb)).trans (hFP2' x).2.subset
    have huniq_x : ∀ {x x₀ : AddressSpace a (r + 2) (r + 1)} {b}, b < a (r + 2) →
        P' (r + 1) x b ⊆ crossCliquesOf cluster (r + 1) (r + 2) (Phat' (r + 1) x₀) → x = x₀ :=
      fun hb hsub ↦ by_contra fun hne ↦ by
        have hd := (hdisj_cl hne).mono (hP'_sub _ _ hb) hsub
        rw [disjoint_self] at hd; exact (hFP1' _ _ hb).ne_empty (bot_eq_empty ▸ hd)
    have hdisj_pair : ∀ x₁ x₂ : AddressSpace a (r + 2) (r + 1), ∀ b₁ < a (r + 2), ∀ b₂ < a (r + 2),
        (x₁, b₁) ≠ (x₂, b₂) → Disjoint (P' (r + 1) x₁ b₁) (P' (r + 1) x₂ b₂) :=
      fun x₁ x₂ b₁ hb₁ b₂ hb₂ hne ↦ by
        by_cases hx : x₁ = x₂
        · subst hx; exact (hFP2' x₁).1 b₁ hb₁ b₂ hb₂ fun hb ↦ hne (Prod.ext rfl hb)
        · exact (hdisj_cl hx).mono (hP'_sub x₁ b₁ hb₁) (hP'_sub x₂ b₂ hb₂)
    have hinj_pair : ∀ x₁ x₂ : AddressSpace a (r + 2) (r + 1), ∀ b₁ < a (r + 2), ∀ b₂ < a (r + 2),
        P' (r + 1) x₁ b₁ = P' (r + 1) x₂ b₂ → x₁ = x₂ ∧ b₁ = b₂ := fun x₁ x₂ b₁ hb₁ b₂ hb₂ heq ↦
      by_contra fun hne ↦ by
        have hd := hdisj_pair x₁ x₂ b₁ hb₁ b₂ hb₂ (mt Prod.mk.inj hne)
        rw [heq, disjoint_self] at hd; exact (hFP1' x₂ b₂ hb₂).ne_empty (bot_eq_empty ▸ hd)
    have hmem_top : ∀ C, C ∈ parts (r + 2) ↔
        ∃ x : AddressSpace a (r + 2) (r + 1), ∃ b < a (r + 2), P' (r + 1) x b = C := by
      intro; simp [parts]
    have hlabel_eq : ∀ x : AddressSpace a (r + 2) (r + 1), ∀ b < a (r + 2),
        labelFn (r + 2) (P' (r + 1) x b) = b := fun x b hb ↦ by
      have hex : ∃ p : AddressSpace a (r + 2) (r + 1) × ℕ,
          p.2 < a (r + 2) ∧ P' (r + 1) p.1 p.2 = P' (r + 1) x b := ⟨(x, b), hb, rfl⟩
      dsimp only [labelFn]; simp only [hex, ↓reduceDIte]
      exact (hinj_pair hex.choose.1 x hex.choose.2 hex.choose_spec.1 b hb hex.choose_spec.2).2
    have hstep : ∀ {Q : ℕ → Prop}, (∀ j ∈ Icc 2 (r + 1), Q j) → Q (r + 2) →
        ∀ j ∈ Icc 2 (r + 2), Q j := fun hprev htop j hj ↦
      (eq_or_lt_of_le (mem_Icc.mp hj).2).elim (· ▸ htop)
        fun _ ↦ hprev j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩)
    have h1' := hstep h1 fun C hC ↦ let ⟨x, b, hb, hE⟩ := (hmem_top C).mp hC; hE ▸ hFP1' x b hb
    have h2' := hstep h2 fun C₁ hC₁ C₂ hC₂ hne ↦ by
      obtain ⟨x₁, b₁, hb₁, rfl⟩ := (hmem_top C₁).mp hC₁
      obtain ⟨x₂, b₂, hb₂, rfl⟩ := (hmem_top C₂).mp hC₂
      exact hdisj_pair x₁ x₂ b₁ hb₁ b₂ hb₂ fun h ↦ hne (by cases h; rfl)
    have h3' := hstep h3 <| by
      rw [← hcov_cl]; ext e; simp only [mem_biUnion, mem_univ, true_and, id_eq]
      exact ⟨fun ⟨C, hC, he⟩ ↦ let ⟨x, b, hb, hE⟩ := (hmem_top C).mp hC
          ⟨x, hP'_sub x b hb (hE ▸ he)⟩,
        fun ⟨x, he⟩ ↦ let ⟨b, hb, heb⟩ := mem_biUnion.mp ((hFP2' x).2 ▸ he)
          ⟨P' (r + 1) x b, (hmem_top _).mpr ⟨x, b, mem_range.mp hb, rfl⟩, heb⟩⟩
    have h4' := hstep h4 fun C hC ↦ let ⟨x, b, hb, hE⟩ := (hmem_top C).mp hC
      ⟨Phat' (r + 1) x, hpolym' (r + 1) hr1Icc x ▸ mem_coe.mp (hbij_prev.mapsTo (Set.mem_univ _)),
        hE ▸ hP'_sub x b hb⟩
    have h5' := hstep h5 fun Phat hPhat ↦ by
      obtain ⟨x₀, _, rfl⟩ := hbij_prev.surjOn (mem_coe.mpr hPhat)
      have hfilt : ((parts (r + 2)).filter fun C ↦
          C ⊆ crossCliquesOf cluster (r + 1) (r + 2) (φm.polyadOfAddress (r + 1) x₀)) =
          (range (a (r + 2))).image (P' (r + 1) x₀) := by
        ext C; simp only [mem_filter, hmem_top, mem_image, mem_range, hpolym' (r + 1) hr1Icc x₀]
        exact ⟨fun ⟨⟨x, b, hb, hE⟩, hsub⟩ ↦ ⟨b, hb, huniq_x hb (hE ▸ hsub) ▸ hE⟩,
          fun ⟨b, hb, hE⟩ ↦ ⟨⟨x₀, b, hb, hE⟩, hE ▸ hP'_sub x₀ b hb⟩⟩
      rw [show r + 2 - 1 = r + 1 by omega, hfilt, card_image_of_injOn (fun b₁ hb₁ b₂ hb₂ h ↦
        (hinj_pair _ _ b₁ (mem_range.mp hb₁) b₂ (mem_range.mp hb₂) h).2), card_range]
    have h6' := hstep h6 fun C hC ↦ let ⟨x, b, hb, hE⟩ := (hmem_top C).mp hC
      hE ▸ (hlabel_eq x b hb).symm ▸ hb
    have h7' := hstep h7 fun Phat hPhat C₁ hC₁ C₂ hC₂ heq ↦ by
      obtain ⟨x₁, b₁, hb₁, rfl⟩ := (hmem_top C₁).mp (mem_filter.mp (mem_coe.mp hC₁)).1
      obtain ⟨x₂, b₂, hb₂, rfl⟩ := (hmem_top C₂).mp (mem_filter.mp (mem_coe.mp hC₂)).1
      rw [hlabel_eq x₁ b₁ hb₁, hlabel_eq x₂ b₂ hb₂] at heq; subst heq
      obtain ⟨x₀, _, rfl⟩ := hbij_prev.surjOn (mem_coe.mpr hPhat)
      have hs1 := (mem_filter.mp (mem_coe.mp hC₁)).2; have hs2 := (mem_filter.mp (mem_coe.mp hC₂)).2
      rw [hpolym' (r + 1) hr1Icc x₀] at hs1 hs2; rw [huniq_x hb₁ hs1, huniq_x hb₂ hs2]
    let Pm1 : PartitePartitionFamily (r + 3) a V :=
      ⟨by omega, by omega, cluster, hdisj, hne, hcov, parts, h1', h2', h3', h4', h5'⟩
    let φm1 : Pm1.Labelling := ⟨labelFn, h6', h7'⟩
    have hpoly_eq := polyadOfAddress_eq_of_data_eq φm1 φm rfl rfl rfl
    have hcell_eq : ∀ j x b, φm1.cellOfAddress j x b = φm.cellOfAddress j x b := fun j x b ↦ by
      simp only [Labelling.cellOfAddress, hpoly_eq j x]; rfl
    have hcell_top : ∀ x : AddressSpace a (r + 2) (r + 1), ∀ b < a (r + 2),
        φm1.cellOfAddress (r + 1) x b = P' (r + 1) x b := fun x b hb ↦
      ((φm1.cellOfAddress_unique_spec hr1 (le_rfl : r + 2 ≤ r + 3 - 1) hb
        (by rw [hpoly_eq]; exact mem_coe.mp (hbij_prev.mapsTo (Set.mem_univ x)))).2.2.2
        _ ((hmem_top _).mpr ⟨x, b, hb, rfl⟩)
        (by rw [hpoly_eq, hpolym' (r + 1) hr1Icc x]; exact hP'_sub x b hb)
        (hlabel_eq x b hb)).symm
    refine ⟨h1', h2', h3', h4', h5', h6', h7', fun j hj1 hj x b hb ↦ ?_, fun j hj x ↦ ?_⟩
    · change φm1.toFun (j + 1) (P' j x b) = b ∧ φm1.cellOfAddress j x b = P' j x b
      rcases eq_or_lt_of_le hj with hj_eq | hjlt
      · obtain rfl : j = r + 1 := (by omega); exact ⟨hlabel_eq x b hb, hcell_top x b hb⟩
      · rw [hcell_eq]; exact hcellm' j hj1 (by omega) x b hb
    · change φm1.polyadOfAddress j x = Phat' j x
      rcases eq_or_lt_of_le (mem_Icc.mp hj).2 with hj_eq | hjlt
      · obtain rfl : j = r + 2 := by omega
        rw [φm1.polyadOfAddress_eq_biUnion_cellOfAddress hr1, hFP3 (r + 1) hr1 hrk x]
        exact biUnion_congr rfl fun y hy ↦ hcell_top y _ (x.label_lt (r + 2)
          (mem_Icc.mpr ⟨by omega, le_rfl⟩) y.clusters
          (mem_powersetCard.mpr ⟨(AddressSpace.isSubAddress_iff.mp (mem_filter.mp hy).2).2.1,
            y.card_clusters⟩))
      · rw [hpoly_eq]; exact hpolym' j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩) x

/-- Nontrivial positive and negative witnesses for `PartitePartitionFamily`. -/
lemma exists_partitePartitionFamily_witnesses :
    Nonempty (PartitePartitionFamily 2 (fun _ ↦ 2) (Fin 2)) ∧
    IsEmpty (PartitePartitionFamily 2 (fun _ ↦ 3) (Fin 2)) := by
  refine ⟨⟨⟨le_rfl, le_rfl, fun s ↦ {s}, fun _ _ h ↦ by simp [h], fun s ↦ singleton_nonempty s,
      by ext v; simp, fun _ ↦ ∅, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩⟩, ⟨fun P ↦ ?_⟩⟩
  have hcard : 3 ≤ Fintype.card (Fin 2) := calc
    3 = ∑ _s : Fin 3, 1 := by simp
    _ ≤ ∑ s : Fin 3, #(P.cluster s) := sum_le_sum fun s _ ↦ card_pos.mpr (P.cluster_nonempty s)
    _ = #(univ.biUnion P.cluster) := (card_biUnion fun _ _ _ _ h ↦ P.cluster_disjoint h).symm
    _ = Fintype.card (Fin 2) := by rw [P.cluster_cover, card_univ]
  simp at hcard

end PartitePartitionFamily

end TauCeti
