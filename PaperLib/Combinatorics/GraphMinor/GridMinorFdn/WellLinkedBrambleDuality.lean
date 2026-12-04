module

public import Mathlib.Tactic
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.GraphMinor.Bramble
public import PaperLib.Combinatorics.GraphMinor.SeymourThomasDuality
public import PaperLib.Combinatorics.Digraph.InternalSetMenger

@[expose] public section

namespace PaperLib.Combinatorics.GraphMinor.GridMinorFdn.WellLinkedBrambleDuality

open _root_.SimpleGraph
open PaperLib.SimpleGraph.Bramble

variable {V : Type*}

/-! ### Vertex Separators, Linkages, and Menger's Theorem -/

/-- A vertex set `S` is an `A`-`B` vertex separator in `G` if every walk from `A` to `B`
contains a vertex in `S`. -/
def IsVertexSeparator (G : SimpleGraph V) (A B S : Set V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ S

/-- A graph `G` has a vertex-disjoint linkage of size `k` between `A` and `B` if there are `k`
pairwise vertex-disjoint paths starting in `A` and ending in `B`. -/
def HasVertexLinkage (G : SimpleGraph V) (A B : Set V) (k : ℕ) : Prop :=
  ∃ (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)),
    (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
    Pairwise fun i j => (P i).support.Disjoint (P j).support

/-- Every graph trivially admits a vertex-disjoint linkage of size `0`. -/
lemma hasVertexLinkage_zero (G : SimpleGraph V) (A B : Set V) :
    HasVertexLinkage G A B 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩

/-- Vertex-disjoint linkages are downward closed in the number of paths. -/
lemma HasVertexLinkage.anti {G : SimpleGraph V} {A B : Set V} {k l : ℕ}
    (hkl : k ≤ l) (h : HasVertexLinkage G A B l) : HasVertexLinkage G A B k := by
  rcases h with ⟨a, b, P, ha, hb, hpath, hdisj⟩
  refine ⟨fun i => a (Fin.castLE hkl i), fun i => b (Fin.castLE hkl i),
    fun i => P (Fin.castLE hkl i), fun i => ha _, fun i => hb _, fun i => hpath _, ?_⟩
  intro i j hij
  exact hdisj (fun h' => hij (Fin.castLE_injective hkl h'))

/-- Weak duality: the size of any vertex-disjoint `A`-`B` linkage is at most the cardinality of
any `A`-`B` vertex separator. -/
lemma hasVertexLinkage_le_ncard_of_isVertexSeparator [Finite V] {G : SimpleGraph V}
    {A B S : Set V} {k : ℕ} (hlink : HasVertexLinkage G A B k)
    (hsep : IsVertexSeparator G A B S) : k ≤ S.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases hlink with ⟨a, b, P, ha, hb, _, hdisj⟩
  choose f hf_supp hf_S using fun i => hsep (ha i) (hb i) (P i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact List.disjoint_left.mp (hdisj hne) (hf_supp i) (hij ▸ hf_supp j)
  have hsub : Finset.univ.image f ⊆ S.toFinset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    exact Set.mem_toFinset.mpr (hf_S i)
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ S.toFinset.card := Finset.card_le_card hsub
    _ = S.ncard := (Set.ncard_eq_toFinset_card' S).symm

/-- Vertex-disjoint Menger's theorem for finite simple graphs: for any vertex subsets `A` and `B`,
the maximum size of a vertex-disjoint `A`-`B` linkage equals the minimum cardinality of an
`A`-`B` vertex separator. -/
theorem exists_vertexLinkage_and_isVertexSeparator_eq [Finite V] (G : SimpleGraph V)
    (A B : Set V) :
    ∃ (k : ℕ) (S : Set V),
      HasVertexLinkage G A B k ∧ IsVertexSeparator G A B S ∧ S.ncard = k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E := {e : V × V // G.Adj e.1 e.2}
  let D : DirectedMultigraph V E := ⟨fun e => e.1.1, fun e => e.1.2⟩
  let toWalk : ∀ {u v : V}, D.DirectedWalk Finset.univ u v → G.Walk u v :=
    fun q => q.rec (fun _ => .nil) (fun e _ hs ht _ ih => .cons (hs ▸ ht ▸ e.2) ih)
  have toWalk_support : ∀ {u v : V} (q : D.DirectedWalk Finset.univ u v),
      (toWalk q).support = q.vertices := by
    intro u v q
    induction q with
    | nil u => simp [toWalk]
    | cons e he hs ht q ih => simp [toWalk, ih]
  let ofWalk : ∀ {u v : V}, G.Walk u v → D.DirectedWalk Finset.univ u v :=
    fun p => p.rec (.nil _) (fun h _ ih => .cons ⟨(_, _), h⟩ (Finset.mem_univ _) rfl rfl ih)
  have ofWalk_vertices : ∀ {u v : V} (p : G.Walk u v),
      (ofWalk p).vertices = p.support := by
    intro u v p
    induction p with
    | nil => simp [ofWalk]
    | cons h p ih => simp [ofWalk, ← ih]
  obtain ⟨k, a, b, p, W, ha, hb, _, _, hdisj, hsep, hcard⟩ :=
    D.exists_paths_setVertexSeparator_card_eq A.toFinset B.toFinset
  refine ⟨k, (W : Set V), ?_, ?_, ?_⟩
  · refine ⟨a, b, fun i => (toWalk (p i)).toPath.1,
      fun i => Set.mem_toFinset.mp (ha i),
      fun i => Set.mem_toFinset.mp (hb i),
      fun i => (toWalk (p i)).toPath.2, ?_⟩
    intro i j hij v hvi hvj
    exact hdisj hij (toWalk_support (p i) ▸ Walk.support_toPath_subset_support _ hvi)
      (toWalk_support (p j) ▸ Walk.support_toPath_subset_support _ hvj)
  · intro x y hx hy q
    by_contra hnone
    push Not at hnone
    have hnot := (D.isSetVertexSeparator_def _ _ _).mp hsep x
      (Set.mem_toFinset.mpr hx) y (Set.mem_toFinset.mpr hy)
    apply hnot
    rw [TauCeti.reachableAvoiding_def]
    refine ⟨(ofWalk q).toArrowWalk, ?_⟩
    intro v hv
    have hv' : v ∈ (ofWalk q).vertices := by simpa using hv
    rw [ofWalk_vertices] at hv'
    exact hnone v hv'
  · rw [Set.ncard_coe_finset, hcard.1]

/-- Menger's criterion: `G` has a vertex-disjoint `A`-`B` linkage of size `k` if and only if
every `A`-`B` vertex separator has cardinality at least `k`. -/
theorem hasVertexLinkage_iff_forall_isVertexSeparator [Finite V] {G : SimpleGraph V}
    {A B : Set V} {k : ℕ} :
    HasVertexLinkage G A B k ↔ ∀ S : Set V, IsVertexSeparator G A B S → k ≤ S.ncard := by
  refine ⟨fun h S hS => hasVertexLinkage_le_ncard_of_isVertexSeparator h hS, fun h => ?_⟩
  obtain ⟨m, S, hlink, hsep, hcard⟩ := exists_vertexLinkage_and_isVertexSeparator_eq G A B
  exact hlink.anti (hcard ▸ h S hsep)

/-! ### Vertex Well-Linked Sets -/

/-- A vertex subset `X` of `G` is well-linked if for all subsets `A, B ⊆ X`, there exist
`min |A| |B|` pairwise vertex-disjoint paths in `G` from `A` to `B`. -/
def IsWellLinked (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ A B : Set V, A ⊆ X → B ⊆ X → HasVertexLinkage G A B (min A.ncard B.ncard)

/-- The empty vertex set is always well-linked. -/
lemma isWellLinked_empty (G : SimpleGraph V) : IsWellLinked G ∅ := by
  intro A B hA hB
  rw [Set.subset_empty_iff.mp hA, Set.subset_empty_iff.mp hB, Set.ncard_empty, min_self]
  exact hasVertexLinkage_zero G ∅ ∅

/-- Separator characterization of well-linked sets via Menger's theorem. -/
lemma isWellLinked_iff_forall_isVertexSeparator [Finite V] {G : SimpleGraph V} {X : Set V} :
    IsWellLinked G X ↔
      ∀ A B S : Set V, A ⊆ X → B ⊆ X → IsVertexSeparator G A B S →
        min A.ncard B.ncard ≤ S.ncard := by
  constructor
  · intro h A B S hA hB hS
    exact (hasVertexLinkage_iff_forall_isVertexSeparator.mp (h A B hA hB)) S hS
  · intro h A B hA hB
    exact hasVertexLinkage_iff_forall_isVertexSeparator.mpr fun S hS => h A B S hA hB hS

/-- The maximum cardinality of a vertex well-linked set in a finite simple graph `G`. -/
@[nolint unusedArguments]
noncomputable def wellLinkedNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ X : Set V, IsWellLinked G X ∧ X.ncard = k}

/-- Every well-linked set has cardinality at most `wellLinkedNumber G`. -/
lemma IsWellLinked.ncard_le_wellLinkedNumber [Finite V] {G : SimpleGraph V} {X : Set V}
    (hX : IsWellLinked G X) : X.ncard ≤ wellLinkedNumber G := by
  apply le_csSup
  · refine ⟨(Set.univ : Set V).ncard, ?_⟩
    rintro k ⟨Y, -, rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ Y) (Set.toFinite _)
  · exact ⟨X, hX, rfl⟩

/-- Every finite simple graph contains a well-linked set achieving `wellLinkedNumber G`. -/
lemma exists_isWellLinked_ncard_eq_wellLinkedNumber [Finite V] (G : SimpleGraph V) :
    ∃ X : Set V, IsWellLinked G X ∧ X.ncard = wellLinkedNumber G := by
  have hne : {k : ℕ | ∃ X : Set V, IsWellLinked G X ∧ X.ncard = k}.Nonempty :=
    ⟨0, ∅, isWellLinked_empty G, Set.ncard_empty V⟩
  have hbdd : BddAbove {k : ℕ | ∃ X : Set V, IsWellLinked G X ∧ X.ncard = k} := by
    refine ⟨Nat.card V, ?_⟩
    rintro k ⟨X, -, rfl⟩
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ X)
  exact Nat.sSup_mem hne hbdd

/-! ### Seymour-Thomas Bramble Duality and Well-Linked Sets from Brambles -/

/-- Seymour-Thomas duality: for every finite nonempty simple graph `G`, `treewidth G + 1` equals
its bramble number. -/
theorem treewidth_bramble_duality [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treewidth + 1 = brambleNumber G :=
  SimpleGraph.treewidth_add_one_eq_brambleNumber G

/-- Two members of a bramble that are both disjoint from `S` admit a walk avoiding `S` between
any pair of their vertices. -/
lemma exists_walk_avoiding_of_isBramble_disjoint {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) {B₁ B₂ S : Set V} (hB₁ : B₁ ∈ ℬ) (hB₂ : B₂ ∈ ℬ)
    (hdisj₁ : Disjoint B₁ S) (hdisj₂ : Disjoint B₂ S) {a b : V} (ha : a ∈ B₁) (hb : b ∈ B₂) :
    ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∉ S := by
  have hmem : ∀ {B : Set V} {u v : B} (q : (G.induce B).Walk u v) {w : V},
      w ∈ (q.map (SimpleGraph.Embedding.induce B).toHom).support → w ∈ B := by
    intro B u v q w hw
    rw [SimpleGraph.Walk.support_map] at hw
    rcases List.mem_map.mp hw with ⟨⟨y, hy⟩, -, rfl⟩
    exact hy
  have hconn₁ : (G.induce B₁).Connected :=
    (PaperLib.SimpleGraph.Bramble.isBramble_iff.mp hℬ).1 B₁ hB₁
  have hconn₂ : (G.induce B₂).Connected :=
    (PaperLib.SimpleGraph.Bramble.isBramble_iff.mp hℬ).1 B₂ hB₂
  rcases hℬ.touches hB₁ hB₂ with ⟨x, hx₁, hx₂⟩ | ⟨u, hu, v, hv, huv⟩
  · obtain ⟨p₁⟩ := hconn₁.preconnected ⟨a, ha⟩ ⟨x, hx₁⟩
    obtain ⟨p₂⟩ := hconn₂.preconnected ⟨x, hx₂⟩ ⟨b, hb⟩
    refine ⟨(p₁.map (SimpleGraph.Embedding.induce B₁).toHom).append
      (p₂.map (SimpleGraph.Embedding.induce B₂).toHom), ?_⟩
    intro w hw
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hw with hw | hw
    · exact Set.disjoint_left.mp hdisj₁ (hmem p₁ hw)
    · exact Set.disjoint_left.mp hdisj₂ (hmem p₂ hw)
  · obtain ⟨p₁⟩ := hconn₁.preconnected ⟨a, ha⟩ ⟨u, hu⟩
    obtain ⟨p₂⟩ := hconn₂.preconnected ⟨v, hv⟩ ⟨b, hb⟩
    refine ⟨(p₁.map (SimpleGraph.Embedding.induce B₁).toHom).append
      (.cons huv (p₂.map (SimpleGraph.Embedding.induce B₂).toHom)), ?_⟩
    intro w hw
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hw with hw | hw
    · exact Set.disjoint_left.mp hdisj₁ (hmem p₁ hw)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Set.disjoint_left.mp hdisj₁ hu
      · exact Set.disjoint_left.mp hdisj₂ (hmem p₂ hw)

/-- Every minimum hitting set (bramble cover) of a bramble is vertex well-linked. -/
lemma isWellLinked_of_min_isBrambleCover [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) {X : Set V} (hcov : IsBrambleCover ℬ X)
    (hcard : X.ncard = brambleOrder ℬ) : IsWellLinked G X := by
  rw [isWellLinked_iff_forall_isVertexSeparator]
  intro A B S hA hB hsep
  by_contra hlt
  push Not at hlt
  have hSA : S.ncard < A.ncard := (lt_min_iff.mp hlt).1
  have hSB : S.ncard < B.ncard := (lt_min_iff.mp hlt).2
  have hfind : ∀ Y : Set V, Y ⊆ X → S.ncard < Y.ncard →
      ∃ B' ∈ ℬ, Disjoint B' S ∧ ∃ y ∈ Y, y ∈ B' := by
    intro Y hY hSY
    have hnotcov : ¬ IsBrambleCover ℬ ((X \ Y) ∪ S) := by
      intro hcov'
      have hle : brambleOrder ℬ ≤ ((X \ Y) ∪ S).ncard :=
        hcov'.brambleOrder_le_ncard
      have hunion : ((X \ Y) ∪ S).ncard ≤ (X \ Y).ncard + S.ncard :=
        Set.ncard_union_le (X \ Y) S
      have hdiff : (X \ Y).ncard + Y.ncard = X.ncard :=
        Set.ncard_sdiff_add_ncard_of_subset hY
      omega
    rw [isBrambleCover_iff] at hnotcov
    push Not at hnotcov
    rcases hnotcov with ⟨B', hB', hempty⟩
    have hdisj : Disjoint B' ((X \ Y) ∪ S) :=
      (Set.disjoint_iff_inter_eq_empty.mpr hempty).symm
    rcases hcov B' hB' with ⟨y, hyX, hyB'⟩
    refine ⟨B', hB', (Set.disjoint_union_right.mp hdisj).2, y, ?_, hyB'⟩
    by_contra hyY
    exact Set.disjoint_left.mp (Set.disjoint_union_right.mp hdisj).1 hyB' ⟨hyX, hyY⟩
  rcases hfind A hA hSA with ⟨B₁, hB₁, hdisj₁, a, haA, haB₁⟩
  rcases hfind B hB hSB with ⟨B₂, hB₂, hdisj₂, b, hbB, hbB₂⟩
  rcases exists_walk_avoiding_of_isBramble_disjoint hℬ hB₁ hB₂ hdisj₁ hdisj₂ haB₁ hbB₂ with
    ⟨p, hp⟩
  rcases hsep haA hbB p with ⟨v, hv_supp, hv_S⟩
  exact hp v hv_supp hv_S

/-- Every bramble `ℬ` yields a vertex well-linked set of cardinality `brambleOrder ℬ`. -/
theorem exists_isWellLinked_of_isBramble [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) : ∃ X : Set V, IsWellLinked G X ∧ X.ncard = brambleOrder ℬ := by
  obtain ⟨X, hcov, hcard⟩ := hℬ.exists_isBrambleCover_ncard_eq
  exact ⟨X, isWellLinked_of_min_isBrambleCover hℬ hcov hcard, hcard⟩

/-- Lower bound: for every finite nonempty simple graph `G`, `G.treewidth + 1` is at most
`wellLinkedNumber G`. -/
theorem treewidth_add_one_le_wellLinkedNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treewidth + 1 ≤ wellLinkedNumber G := by
  obtain ⟨ℬ, hℬ, hord⟩ := SimpleGraph.exists_isBramble_brambleOrder_eq_treewidth_add_one G
  obtain ⟨X, hX, hcard⟩ := exists_isWellLinked_of_isBramble hℬ
  have hle := hX.ncard_le_wellLinkedNumber
  omega

/-! ### Balanced Separators from Tree Decompositions and Linkage Extraction -/

/-- A triple `(A, S, B)` is a separation triple of `G` if `A, S, B` partition the vertex set
and there are no edges between `A` and `B`. -/
def IsSeparationTriple (G : SimpleGraph V) (A S B : Set V) : Prop :=
  Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧
  A ∪ S ∪ B = Set.univ ∧ ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → ¬ G.Adj u v

/-- A separation triple `(A, S, B)` is `(2/3)`-balanced for a vertex set `W` if both `A ∩ W`
and `B ∩ W` contain at most `2/3` of the vertices of `W`. -/
def IsBalancedFor (A B W : Set V) : Prop :=
  3 * (A ∩ W).ncard ≤ 2 * W.ncard ∧ 3 * (B ∩ W).ncard ≤ 2 * W.ncard

/-- The trivial partition `(∅, Set.univ, ∅)` is a separation triple balanced for every set. -/
lemma isSeparationTriple_and_balanced_trivial (G : SimpleGraph V) (W : Set V) :
    IsSeparationTriple G ∅ Set.univ ∅ ∧ IsBalancedFor ∅ ∅ W := by
  refine ⟨⟨by simp, by simp, by simp, by simp, fun _ _ h => h.elim⟩, ?_⟩
  simp [IsBalancedFor]

/-- In a separation triple `(A, S, B)`, the separator `S` separates `A ∪ S` from `B ∪ S`. -/
lemma IsSeparationTriple.isVertexSeparator {G : SimpleGraph V} {A S B : Set V}
    (hsep : IsSeparationTriple G A S B) : IsVertexSeparator G (A ∪ S) (B ∪ S) S := by
  rcases hsep with ⟨_, hAB, _, hunion, hnoedge⟩
  intro a b ha hb p
  induction p with
  | nil =>
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact (Set.disjoint_left.mp hAB ha hb).elim
      · exact ⟨_, by simp, hb⟩
    · exact ⟨_, by simp, ha⟩
  | @cons u v w hadj q ih =>
    rcases ha with huA | huS
    · have hv : v ∈ A ∪ S ∪ B := by rw [hunion]; exact Set.mem_univ v
      rcases hv with hvAS | hvB
      · rcases ih hvAS hb with ⟨x, hx, hxS⟩
        exact ⟨x, by simp [hx], hxS⟩
      · exact (hnoedge huA hvB hadj).elim
    · exact ⟨u, by simp, huS⟩

/-- Any asymmetric orientation of a subset of edges of a finite tree has a sink. -/
lemma exists_sink_of_asymmetric_on_tree {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (R : Fin n → Fin n → Prop) (hsub : ∀ u v, R u v → T.Adj u v)
    (hasym : ∀ u v, R u v → ¬ R v u) : ∃ t : Fin n, ∀ v : Fin n, ¬ R t v := by
  by_contra h
  push Not at h
  choose f hf using h
  obtain ⟨u₀⟩ := hT.1.nonempty
  let g : ℕ → Fin n := fun k => f^[k] u₀
  have hg : ∀ k, R (g k) (g (k + 1)) := fun k => by
    simpa [g, Function.iterate_succ_apply'] using hf (f^[k] u₀)
  have hex : ∃ j, ∃ i < j, g i = g j := by
    obtain ⟨a, b, hab, hgab⟩ := Finite.exists_ne_map_eq_of_infinite g
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨b, a, hlt, hgab⟩
    · exact ⟨a, b, hlt, hgab.symm⟩
  classical
  let j := Nat.find hex
  obtain ⟨i, hij, hgi⟩ := Nat.find_spec hex
  have hmin : ∀ a b, a < b → b < j → g a ≠ g b := fun a b hab hbj hgab =>
    Nat.find_min hex hbj ⟨a, hab, hgab⟩
  let walkFrom : ∀ k d : ℕ, T.Walk (g k) (g (k + d)) := fun k d =>
    Nat.recOn d SimpleGraph.Walk.nil (fun d w => w.concat (hsub _ _ (hg (k + d))))
  have hlen : ∀ k d, (walkFrom k d).length = d := by
    intro k d
    induction d with
    | zero => rfl
    | succ d ih => simp [walkFrom, SimpleGraph.Walk.length_concat, ih]
  have hsupp : ∀ k d, (walkFrom k d).support = (List.range (d + 1)).map (fun m => g (k + m)) := by
    intro k d
    induction d with
    | zero => simp [walkFrom]
    | succ d ih =>
      simp [walkFrom, SimpleGraph.Walk.support_concat, List.range_succ, ih]
  let d := j - (i + 1)
  have hd : i + 1 + d = j := by omega
  let p₁ : T.Walk (g i) (g (i + 1)) := SimpleGraph.Walk.cons (hsub _ _ (hg i)) SimpleGraph.Walk.nil
  have hp₁ : p₁.IsPath := by
    simp [p₁, SimpleGraph.Walk.isPath_def, (hsub _ _ (hg i)).ne]
  let p₂' : T.Walk (g (i + 1)) (g (i + 1 + d)) := walkFrom (i + 1) d
  have hp₂' : p₂'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hsupp]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro m₁ hm₁ m₂ hm₂ heq
    rw [List.mem_range] at hm₁ hm₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · by_cases hm₂d : m₂ = d
      · subst hm₂d
        have : g (i + 1 + m₁) = g i := by simpa [hd, hgi] using heq
        exact hmin i (i + 1 + m₁) (by omega) (by omega) this.symm
      · exact hmin (i + 1 + m₁) (i + 1 + m₂) (by omega) (by omega) heq
    · by_cases hm₁d : m₁ = d
      · subst hm₁d
        have : g i = g (i + 1 + m₂) := by simpa [hd, hgi] using heq
        exact hmin i (i + 1 + m₂) (by omega) (by omega) this
      · exact hmin (i + 1 + m₂) (i + 1 + m₁) (by omega) (by omega) heq.symm
  let p₂ : T.Walk (g (i + 1)) (g i) := p₂'.copy rfl (by rw [hd, hgi])
  have hp₂ : p₂.IsPath := by
    simpa [p₂, SimpleGraph.Walk.isPath_def] using hp₂'
  have hp_eq : p₁ = p₂.reverse :=
    (hT.existsUnique_path (g i) (g (i + 1))).unique hp₁ hp₂.reverse
  have hlen_eq : p₁.length = p₂.reverse.length := congrArg SimpleGraph.Walk.length hp_eq
  simp only [p₁, p₂, p₂', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
    SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, hlen] at hlen_eq
  have hback : R (g (i + 1)) (g i) := by
    have := hg (i + 1)
    rwa [show i + 1 + 1 = j by omega, ← hgi] at this
  exact hasym (g i) (g (i + 1)) (hg i) hback

/-- In a tree decomposition `(T, X)`, vertex sets whose bag fibers lie on opposite sides of an
edge `u ~ v` of `T` are vertex-disjoint. -/
lemma disjoint_of_opposite_tree_sides {I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {u v : I} (huv : T.Adj u v)
    {C₁ C₂ : Set V}
    (hside₁ : ∀ t ∈ bagFiber X C₁, ¬ (T.deleteEdges {s(u, v)}).Reachable u t)
    (hside₂ : ∀ t ∈ bagFiber X C₂, ¬ (T.deleteEdges {s(u, v)}).Reachable v t) :
    Disjoint C₁ C₂ := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases (SimpleGraph.isTreeDecomposition_iff.mp hTD) with ⟨hT, hcov, -, -⟩
  have hx_univ : x ∈ ⋃ t, X t := hcov.symm ▸ Set.mem_univ x
  rcases Set.mem_iUnion.mp hx_univ with ⟨t, hxt⟩
  have ht₁ : t ∈ bagFiber X C₁ := ⟨x, by assumption, by assumption⟩
  have ht₂ : t ∈ bagFiber X C₂ := ⟨x, by assumption, by assumption⟩
  have hreach : ∀ {a b : I} (q : T.Walk a b),
      ((T.deleteEdges {s(u, v)}).Reachable u a ∨ (T.deleteEdges {s(u, v)}).Reachable v a) →
      ((T.deleteEdges {s(u, v)}).Reachable u b ∨ (T.deleteEdges {s(u, v)}).Reachable v b) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      apply ih
      by_cases he : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (SimpleGraph.Reachable.refl _)
        · exact Or.inl (SimpleGraph.Reachable.refl _)
      · have hab' : (T.deleteEdges {s(u, v)}).Adj a b := by
          simp [SimpleGraph.deleteEdges_adj, hab, he]
        rcases ha with ha | ha
        · exact Or.inl (ha.trans hab'.reachable)
        · exact Or.inr (ha.trans hab'.reachable)
  obtain ⟨⟨hpre, _⟩, _⟩ := hT
  obtain ⟨p⟩ := hpre u t
  rcases hreach p (Or.inl (SimpleGraph.Reachable.refl _)) with hu | hv
  · exact hside₁ t ht₁ hu
  · exact hside₂ t ht₂ hv

/-- Every finite tree decomposition of width `≤ k` contains a bag `S` of size `≤ k + 1` such
that every connected component of `G - S` contains at most half the vertices of `W`. -/
lemma exists_half_balanced_bag_of_treeDecomposition [Finite V] {n : ℕ} {G : SimpleGraph V}
    {T : SimpleGraph (Fin n)} {X : Fin n → Set V} {k : ℕ}
    (hTD : G.IsTreeDecompositionOfWidthLe T X k) (W : Set V) :
    ∃ t : Fin n, (X t).ncard ≤ k + 1 ∧
      ∀ C : (G.induce (X t)ᶜ).ConnectedComponent,
        2 * (Subtype.val '' C.supp ∩ W).ncard ≤ W.ncard := by
  classical
  have ⟨hTD', hcard⟩ := SimpleGraph.isTreeDecompositionOfWidthLe_iff.mp hTD
  let μ : V → ℝ := fun v => if v ∈ W then 1 else 0
  have hμ : ∀ v, 0 ≤ μ v := fun v => by simp only [μ]; split_ifs <;> norm_num
  obtain ⟨t, ht⟩ := IsTreeDecomposition.exists_bag_weighted_balanced hTD' hμ
  refine ⟨t, (hcard t).2, fun C => ?_⟩
  have hC := ht C
  have hsum : ∀ S : Set V, vertexWeightSum μ S = ((S ∩ W).ncard : ℝ) := by
    intro S
    rw [vertexWeightSum_def]
    simp only [μ, Finset.sum_boole]
    rw [Set.ncard_eq_toFinset_card (S ∩ W) (Set.toFinite _)]
    congr 1
    congr 1
    ext v
    simp
  rw [hsum, hsum, Set.univ_inter] at hC
  have hC' : (2 : ℝ) * ((Subtype.val '' C.supp ∩ W).ncard : ℝ) ≤ (W.ncard : ℝ) := by linarith
  exact_mod_cast hC'

/-- Grouping the connected components of `G - S` when every component holds at most half of `W`
produces a `(2/3)`-balanced separation triple `(A, S, B)` for `W`. -/
lemma exists_balanced_separationTriple_of_half_balanced [Finite V] {G : SimpleGraph V}
    {S W : Set V}
    (hcomp : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      2 * (Subtype.val '' C.supp ∩ W).ncard ≤ W.ncard) :
    ∃ A B : Set V, IsSeparationTriple G A S B ∧ IsBalancedFor A B W := by
  classical
  by_cases hSc : 3 * (Sᶜ ∩ W).ncard ≤ 2 * W.ncard
  · refine ⟨Sᶜ, ∅, ?_, ?_⟩
    · refine ⟨disjoint_compl_left, by simp, by simp, ?_, fun _ _ _ h => h.elim⟩
      ext v
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_empty_iff_false, or_false,
        Set.mem_univ, iff_true]
      tauto
    · exact ⟨hSc, by simp⟩
  have hSc_gt : 2 * W.ncard < 3 * (Sᶜ ∩ W).ncard := by omega
  have : Finite (G.induce Sᶜ).ConnectedComponent := Quot.finite _
  have : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
  let A : Finset (G.induce Sᶜ).ConnectedComponent → Set V :=
    fun F => ⋃ C ∈ F, Subtype.val '' C.supp
  have hA_univ : A Finset.univ = Sᶜ := by
    ext v
    simp only [A, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, _, rfl⟩⟩
      exact x.2
    · intro hv
      exact ⟨(G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl, rfl⟩⟩
  have hex : ∃ n : ℕ, ∃ F : Finset (G.induce Sᶜ).ConnectedComponent,
      F.card = n ∧ W.ncard ≤ 3 * (A F ∩ W).ncard := by
    refine ⟨(Finset.univ : Finset (G.induce Sᶜ).ConnectedComponent).card, Finset.univ, rfl, ?_⟩
    rw [hA_univ]
    omega
  obtain ⟨F, hFcard, hFle⟩ := Nat.find_spec hex
  have hmin : ∀ F' : Finset (G.induce Sᶜ).ConnectedComponent,
      F'.card < F.card → 3 * (A F' ∩ W).ncard < W.ncard := by
    intro F' hlt
    by_contra h
    push Not at h
    exact Nat.find_min hex (hFcard ▸ hlt) ⟨F', rfl, h⟩
  have hFne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have hA0 : A ∅ = ∅ := by simp [A]
    rw [hA0, Set.empty_inter, Set.ncard_empty] at hFle
    have hle : (Sᶜ ∩ W).ncard ≤ W.ncard := Set.ncard_le_ncard Set.inter_subset_right
    omega
  obtain ⟨C₀, hC₀⟩ := hFne
  have hA_upper : 3 * (A F ∩ W).ncard ≤ 2 * W.ncard := by
    by_cases hcard1 : F.card = 1
    · obtain ⟨C₁, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hAC₁ : A {C₁} = Subtype.val '' C₁.supp := by simp [A]
      rw [hAC₁]
      have h1 := hcomp C₁
      omega
    · have hgt1 : 1 < F.card := by
        have := Finset.card_pos.mpr ⟨C₀, hC₀⟩
        omega
      have h1 : 3 * (A {C₀} ∩ W).ncard < W.ncard := hmin {C₀} (by simpa using hgt1)
      have h2 : 3 * (A (F.erase C₀) ∩ W).ncard < W.ncard :=
        hmin (F.erase C₀) (Finset.card_erase_lt_of_mem hC₀)
      have hAF_eq : A F = A (F.erase C₀) ∪ A {C₀} := by
        ext v
        simp only [A, Set.mem_iUnion, Set.mem_union, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨C, hC, hv⟩
          by_cases hCC₀ : C = C₀
          · exact Or.inr ⟨C, hCC₀, hv⟩
          · exact Or.inl ⟨C, ⟨hCC₀, hC⟩, hv⟩
        · rintro (⟨C, ⟨_, hC⟩, hv⟩ | ⟨C, hEq, hv⟩)
          · exact ⟨C, hC, hv⟩
          · rw [hEq] at hv
            exact ⟨C₀, hC₀, hv⟩
      have hunion : (A F ∩ W).ncard ≤ (A (F.erase C₀) ∩ W).ncard + (A {C₀} ∩ W).ncard := by
        rw [hAF_eq, Set.union_inter_distrib_right]
        exact Set.ncard_union_le _ _
      omega
  refine ⟨A F, Sᶜ \ A F, ?_, ?_⟩
  · have hA_sub : A F ⊆ Sᶜ := by
      intro v hv
      simp only [A, Set.mem_iUnion, Set.mem_image] at hv
      rcases hv with ⟨_, _, ⟨x, _, rfl⟩⟩
      exact x.2
    refine ⟨Set.disjoint_left.mpr fun v hv hvS => hA_sub hv hvS,
      disjoint_sdiff_self_right,
      Set.disjoint_left.mpr fun v hvS hvB => hvB.1 hvS, ?_, ?_⟩
    · ext v
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hvS : v ∈ S
      · exact Or.inl (Or.inr hvS)
      · by_cases hvA : v ∈ A F
        · exact Or.inl (Or.inl hvA)
        · exact Or.inr ⟨hvS, hvA⟩
    · intro u v hu hv huv
      simp only [A, Set.mem_iUnion, Set.mem_image] at hu
      rcases hu with ⟨C, hCF, x, hxC, rfl⟩
      have hadj : (G.induce Sᶜ).Adj x ⟨v, hv.1⟩ := huv
      have hmk : (G.induce Sᶜ).connectedComponentMk x =
          (G.induce Sᶜ).connectedComponentMk ⟨v, hv.1⟩ :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      have hyC : (⟨v, hv.1⟩ : ↥Sᶜ) ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hxC ⊢
        exact hmk.symm.trans hxC
      exact hv.2 (Set.mem_iUnion₂.mpr ⟨C, hCF, ⟨⟨v, hv.1⟩, hyC, rfl⟩⟩)
  · refine ⟨hA_upper, ?_⟩
    have hdisj : Disjoint (A F ∩ W) ((Sᶜ \ A F) ∩ W) :=
      disjoint_sdiff_self_right.mono Set.inter_subset_left Set.inter_subset_left
    have hsum : (A F ∩ W).ncard + ((Sᶜ \ A F) ∩ W).ncard ≤ W.ncard := by
      rw [← Set.ncard_union_eq hdisj]
      exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
    omega

/-- Every finite simple graph `G` and vertex set `W` admit a `(2/3)`-balanced separation triple
`(A, S, B)` for `W` whose separator `S` has cardinality at most `G.treewidth + 1`. -/
theorem exists_balanced_separationTriple_of_subset [Finite V] (G : SimpleGraph V) (W : Set V) :
    ∃ A S B : Set V,
      IsSeparationTriple G A S B ∧ IsBalancedFor A B W ∧ S.ncard ≤ G.treewidth + 1 := by
  rcases SimpleGraph.hasTreewidthLe_iff.mp G.hasTreewidthLe_treewidth with ⟨n, T, X, hTD⟩
  rcases exists_half_balanced_bag_of_treeDecomposition hTD W with ⟨t, hcard, hcomp⟩
  rcases exists_balanced_separationTriple_of_half_balanced hcomp with ⟨A, B, hsep, hbal⟩
  exact ⟨A, X t, B, hsep, hbal, hcard⟩

/-- Across any `(2/3)`-balanced separation triple `(A, S, B)` for a well-linked set `W`, there
exists a vertex-disjoint linkage of size `k` between `(A ∪ S) ∩ W` and `(B ∪ S) ∩ W` satisfying
`W.ncard ≤ 3 * k` and `k ≤ S.ncard`. -/
lemma exists_vertexLinkage_of_balanced_separationTriple [Finite V] {G : SimpleGraph V}
    {A S B W : Set V} (hW : IsWellLinked G W) (hsep : IsSeparationTriple G A S B)
    (hbal : IsBalancedFor A B W) :
    ∃ k : ℕ,
      HasVertexLinkage G ((A ∪ S) ∩ W) ((B ∪ S) ∩ W) k ∧
      W.ncard ≤ 3 * k ∧ k ≤ S.ncard := by
  refine ⟨min ((A ∪ S) ∩ W).ncard ((B ∪ S) ∩ W).ncard, ?_, ?_, ?_⟩
  · exact hW ((A ∪ S) ∩ W) ((B ∪ S) ∩ W) Set.inter_subset_right Set.inter_subset_right
  · rcases hsep with ⟨hAS, hAB, hSB, huniv, _⟩
    have hW1 : W = ((A ∪ S) ∩ W) ∪ (B ∩ W) := by
      rw [← Set.union_inter_distrib_right, huniv, Set.univ_inter]
    have hd1 : Disjoint ((A ∪ S) ∩ W) (B ∩ W) :=
      Disjoint.mono Set.inter_subset_left Set.inter_subset_left (Disjoint.union_left hAB hSB)
    have hcard1 : W.ncard = ((A ∪ S) ∩ W).ncard + (B ∩ W).ncard := by
      conv_lhs => rw [hW1]
      exact Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)
    have hW2 : W = (A ∩ W) ∪ ((B ∪ S) ∩ W) := by
      rw [← Set.union_inter_distrib_right]
      have huniv' : A ∪ (B ∪ S) = Set.univ := by
        rw [← huniv]
        ext x
        simp [or_comm, or_assoc]
      rw [huniv', Set.univ_inter]
    have hd2 : Disjoint (A ∩ W) ((B ∪ S) ∩ W) :=
      Disjoint.mono Set.inter_subset_left Set.inter_subset_left (Disjoint.union_right hAB hAS)
    have hcard2 : W.ncard = (A ∩ W).ncard + ((B ∪ S) ∩ W).ncard := by
      conv_lhs => rw [hW2]
      exact Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)
    rcases hbal with ⟨hbalA, hbalB⟩
    omega
  · have hlink := hW ((A ∪ S) ∩ W) ((B ∪ S) ∩ W) Set.inter_subset_right Set.inter_subset_right
    have hsep' : IsVertexSeparator G ((A ∪ S) ∩ W) ((B ∪ S) ∩ W) S :=
      fun _ _ ha hb p => hsep.isVertexSeparator ha.1 hb.1 p
    exact hasVertexLinkage_le_ncard_of_isVertexSeparator hlink hsep'

/-- Menger linkage extraction across a balanced separator: for every well-linked set `W` in a
finite simple graph `G`, there exists a `(2/3)`-balanced separation triple `(A, S, B)` for `W`
with `S.ncard ≤ G.treewidth + 1` and a vertex-disjoint linkage of size `k` between
`(A ∪ S) ∩ W` and `(B ∪ S) ∩ W` satisfying `W.ncard ≤ 3 * k` and `k ≤ S.ncard`. -/
theorem exists_balanced_separator_and_vertexLinkage [Finite V] (G : SimpleGraph V) {W : Set V}
    (hW : IsWellLinked G W) :
    ∃ (A S B : Set V) (k : ℕ),
      IsSeparationTriple G A S B ∧ IsBalancedFor A B W ∧ S.ncard ≤ G.treewidth + 1 ∧
      HasVertexLinkage G ((A ∪ S) ∩ W) ((B ∪ S) ∩ W) k ∧
      W.ncard ≤ 3 * k ∧ k ≤ S.ncard := by
  obtain ⟨A, S, B, hsep, hbal, hS⟩ := exists_balanced_separationTriple_of_subset G W
  obtain ⟨k, hlink, hWle, hkle⟩ := exists_vertexLinkage_of_balanced_separationTriple hW hsep hbal
  exact ⟨A, S, B, k, hsep, hbal, hS, hlink, hWle, hkle⟩

/-- Upper bound: the maximum cardinality of a vertex well-linked set is at most
`3 * (G.treewidth + 1)`. -/
theorem wellLinkedNumber_le_three_mul_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    wellLinkedNumber G ≤ 3 * (G.treewidth + 1) := by
  obtain ⟨W, hW, hcard⟩ := exists_isWellLinked_ncard_eq_wellLinkedNumber G
  obtain ⟨A, S, B, k, -, -, hS, -, hWk, hkS⟩ := exists_balanced_separator_and_vertexLinkage G hW
  omega

/-- Linear equivalence between treewidth and maximum vertex well-linked set cardinality in finite
nonempty simple graphs: `G.treewidth + 1 ≤ wellLinkedNumber G ≤ 3 * (G.treewidth + 1)`. -/
theorem treewidth_wellLinkedNumber_linear_equiv [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treewidth + 1 ≤ wellLinkedNumber G ∧ wellLinkedNumber G ≤ 3 * (G.treewidth + 1) :=
  ⟨treewidth_add_one_le_wellLinkedNumber G, wellLinkedNumber_le_three_mul_treewidth_add_one G⟩

end PaperLib.Combinatorics.GraphMinor.GridMinorFdn.WellLinkedBrambleDuality
