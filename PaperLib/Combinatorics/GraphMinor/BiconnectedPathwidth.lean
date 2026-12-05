module

public import PaperLib.Combinatorics.GraphMinor.ApexForest
public import PaperLib.Combinatorics.GraphMinor.CompleteTernaryTree
public import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Biconnected Pathwidth and Apex Complete Ternary Trees

This module develops the theory of **biconnected pathwidth** (`SimpleGraph.biconnectedPathwidth`)
and the **apex complete ternary tree** sequence (`SimpleGraph.apexCompleteTernaryTree`) under
standard Lean axioms:

1. **Biconnected pathwidth (`SimpleGraph.HasBiconnectedPathwidthLe`,
   `SimpleGraph.biconnectedPathwidth`)**: maximum pathwidth over biconnected induced subgraphs,
   monotonicity, isomorphism invariance, exact maximum law across $1$-vertex separations,
   `G.treewidth ≤ G.biconnectedPathwidth` by tree-decomposition gluing, minor monotonicity via
   separation confinement of biconnected minors, and `biconnectedPathwidth ≤ 1` for forests.
2. **Apex complete ternary trees (`SimpleGraph.apexCompleteTernaryTree`)**: universal apex joined
   to all leaves of $T_k$, proving biconnectedness, apex-forest membership, minor monotonicity in
   $k$, unbounded biconnected pathwidth, and the minor omnivore characterization
   `G.IsApexForest ↔ ∃ k, IsMinor G (apexCompleteTernaryTree k)`.
3. **Concrete witnesses**: isomorphism `apexCompleteTernaryTree 1 ≃g K_{2,3}` and strict separation
   `biconnectedPathwidth < pathwidth` on `completeTernaryTree 3`.

## Main declarations

* `SimpleGraph.HasBiconnectedPathwidthLe`, `SimpleGraph.hasBiconnectedPathwidthLe_def`,
  `SimpleGraph.hasBiconnectedPathwidthLe_iff`, `SimpleGraph.HasBiconnectedPathwidthLe.mono`,
  `SimpleGraph.HasBiconnectedPathwidthLe.anti`, `SimpleGraph.HasBiconnectedPathwidthLe.induce`,
  `SimpleGraph.Iso.hasBiconnectedPathwidthLe_iff`, `SimpleGraph.biconnectedPathwidth`,
  `SimpleGraph.biconnectedPathwidth_def`, `SimpleGraph.biconnectedPathwidth_le_iff`,
  `SimpleGraph.biconnectedPathwidth_le_pathwidth`,
  `SimpleGraph.IsBiconnected.biconnectedPathwidth_eq_pathwidth`,
  `SimpleGraph.biconnectedPathwidth_bot`, `SimpleGraph.Iso.biconnectedPathwidth_eq`.
* `SimpleGraph.IsBiconnected.subset_left_or_right_of_inter_subset_singleton`,
  `SimpleGraph.biconnectedPathwidth_eq_max_of_separation`,
  `SimpleGraph.HasBiconnectedPathwidthLe.hasTreewidthLe`,
  `SimpleGraph.treewidth_le_biconnectedPathwidth`,
  `SimpleGraph.IsBiconnected.isMinor_induce_left_or_right_of_inter_subset_singleton`,
  `SimpleGraph.IsMinor.biconnectedPathwidth_le`,
  `SimpleGraph.IsAcyclic.biconnectedPathwidth_le_one`.
* `SimpleGraph.apexCompleteTernaryTree`, `SimpleGraph.isBiconnected_apexCompleteTernaryTree`,
  `SimpleGraph.isApexForest_apexCompleteTernaryTree`,
  `SimpleGraph.isMinor_apexCompleteTernaryTree_of_le`,
  `SimpleGraph.le_biconnectedPathwidth_apexCompleteTernaryTree`,
  `SimpleGraph.exists_le_biconnectedPathwidth_apexCompleteTernaryTree`,
  `SimpleGraph.isApexForest_iff_exists_isMinor_apexCompleteTernaryTree`.
* `SimpleGraph.apexCompleteTernaryTreeOneIso`,
  `SimpleGraph.biconnectedPathwidth_lt_pathwidth_completeTernaryTree_three`.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Biconnected Pathwidth and Separation Theorems -/

section BiconnectedPathwidth

variable {V W : Type*}

private lemma isBiconnected_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (h : G₁.IsBiconnected) : G₂.IsBiconnected := by
  have hconn₂ : G₂.Connected :=
    (connected_iff _).mpr ⟨h.connected.preconnected.mono hle, h.connected.nonempty⟩
  refine ⟨hconn₂, fun v hv ↦ ?_⟩
  rw [hconn₂.isCutVertex_iff_not_preconnected] at hv
  exact hv ((h.preconnected_induce_compl_singleton v).mono
    (fun _ _ hadj ↦ hle hadj))

private def induceCongrIso {G : SimpleGraph V} {A B : Set V} (h : A = B) :
    G.induce A ≃g G.induce B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceSubtypeIso {G : SimpleGraph V} {S U : Set V} (hSU : S ⊆ U) :
    (G.induce U).induce (Subtype.val ⁻¹' S) ≃g G.induce S where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, hSU x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceIsoImage {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    G.induce S ≃g H.induce (e '' S) where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, e.symm_apply_apply]; exact hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := @fun x y ↦ e.map_rel_iff

/-- A simple graph `G` has *biconnected pathwidth at most `k`* (`G.HasBiconnectedPathwidthLe k`)
if every biconnected induced subgraph `G.induce S` has pathwidth at most `k`. -/
def HasBiconnectedPathwidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Set V, (G.induce S).IsBiconnected → (G.induce S).HasPathwidthLe k

/-- Definitional expansion of `SimpleGraph.HasBiconnectedPathwidthLe`. -/
lemma hasBiconnectedPathwidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasBiconnectedPathwidthLe k =
      (∀ S : Set V, (G.induce S).IsBiconnected → (G.induce S).HasPathwidthLe k) := by rfl

/-- Characterization of `SimpleGraph.HasBiconnectedPathwidthLe`. -/
@[simp, grind =]
lemma hasBiconnectedPathwidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasBiconnectedPathwidthLe k ↔
      ∀ S : Set V, (G.induce S).IsBiconnected → (G.induce S).HasPathwidthLe k := by rfl

/-- Width monotonicity of `SimpleGraph.HasBiconnectedPathwidthLe`. -/
theorem HasBiconnectedPathwidthLe.mono {G : SimpleGraph V} {k l : ℕ}
    (h : G.HasBiconnectedPathwidthLe k) (hkl : k ≤ l) :
    G.HasBiconnectedPathwidthLe l := fun S hS ↦ (h S hS).mono hkl

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasBiconnectedPathwidthLe`. -/
theorem HasBiconnectedPathwidthLe.anti {G₁ G₂ : SimpleGraph V} {k : ℕ} (hle : G₁ ≤ G₂)
    (h : G₂.HasBiconnectedPathwidthLe k) : G₁.HasBiconnectedPathwidthLe k := by
  intro S hS
  have hleS : G₁.induce S ≤ G₂.induce S := fun _ _ hadj ↦ hle hadj
  exact (h S (isBiconnected_mono hleS hS)).anti hleS

/-- Induced-subgraph heredity of `SimpleGraph.HasBiconnectedPathwidthLe`. -/
theorem HasBiconnectedPathwidthLe.induce {G : SimpleGraph V} {k : ℕ}
    (h : G.HasBiconnectedPathwidthLe k) (U : Set V) :
    (G.induce U).HasBiconnectedPathwidthLe k := by
  intro S hS
  let e : (G.induce U).induce S ≃g G.induce (Subtype.val '' S) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨⟨y.1, by obtain ⟨x, _, hxy⟩ := y.2; exact hxy ▸ x.2⟩,
        by obtain ⟨x, hx, hxy⟩ := y.2; exact (Subtype.ext hxy : x = ⟨y.1, _⟩) ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e.hasPathwidthLe_iff.mpr (h _ (e.isBiconnected_iff.mpr hS))

/-- Graph isomorphism invariance of `SimpleGraph.HasBiconnectedPathwidthLe`. -/
theorem Iso.hasBiconnectedPathwidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : G.HasBiconnectedPathwidthLe k ↔ H.HasBiconnectedPathwidthLe k := by
  refine ⟨fun hG S hS ↦ ?_, fun hH S hS ↦ ?_⟩
  · have eS := induceIsoImage e.symm S
    exact eS.hasPathwidthLe_iff.mpr (hG _ (eS.isBiconnected_iff.mpr hS))
  · have eS := induceIsoImage e S
    exact eS.hasPathwidthLe_iff.mpr (hH _ (eS.isBiconnected_iff.mpr hS))

/-- The **biconnected pathwidth** of a finite simple graph `G` is the supremum of pathwidths over
all biconnected induced subgraphs `G.induce S` (defaulting to `0` on an empty vertex type). -/
noncomputable def biconnectedPathwidth [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, (G.induce S).IsBiconnected ∧ (G.induce S).pathwidth = k}

/-- Definitional expansion of `SimpleGraph.biconnectedPathwidth`. -/
lemma biconnectedPathwidth_def [Finite V] (G : SimpleGraph V) :
    G.biconnectedPathwidth =
      sSup {k : ℕ | ∃ S : Set V, (G.induce S).IsBiconnected ∧ (G.induce S).pathwidth = k} := by
  rfl

private lemma bddAbove_biconnectedPathwidth_set [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Set V, (G.induce S).IsBiconnected ∧ (G.induce S).pathwidth = k} := by
  refine ⟨G.pathwidth, ?_⟩
  rintro k ⟨S, _, rfl⟩
  exact G.pathwidth_induce_le S

/-- On a finite vertex type, `G.biconnectedPathwidth ≤ k` iff `G.HasBiconnectedPathwidthLe k`. -/
theorem biconnectedPathwidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.biconnectedPathwidth ≤ k ↔ G.HasBiconnectedPathwidthLe k := by
  rw [biconnectedPathwidth_def, hasBiconnectedPathwidthLe_iff]
  let A : Set ℕ := {m : ℕ | ∃ S : Set V, (G.induce S).IsBiconnected ∧ (G.induce S).pathwidth = m}
  refine ⟨fun hsSup S hS ↦ ?_, fun hle ↦ ?_⟩
  · rw [← pathwidth_le_iff]
    exact (le_csSup (bddAbove_biconnectedPathwidth_set G) ⟨S, hS, rfl⟩).trans hsSup
  · rcases A.eq_empty_or_nonempty with hmt | hne
    · change sSup A ≤ k; rw [hmt, csSup_empty]; exact Nat.zero_le k
    · refine csSup_le hne ?_
      rintro m ⟨S, hS, rfl⟩
      exact pathwidth_le_iff.mpr (hle S hS)

/-- Every finite simple graph has `G.biconnectedPathwidth ≤ G.pathwidth`. -/
theorem biconnectedPathwidth_le_pathwidth [Finite V] (G : SimpleGraph V) :
    G.biconnectedPathwidth ≤ G.pathwidth :=
  biconnectedPathwidth_le_iff.mpr fun S _ ↦ pathwidth_le_iff.mp (G.pathwidth_induce_le S)

/-- For a finite biconnected graph `G`, `G.biconnectedPathwidth = G.pathwidth`. -/
theorem IsBiconnected.biconnectedPathwidth_eq_pathwidth [Finite V] {G : SimpleGraph V}
    (hG : G.IsBiconnected) : G.biconnectedPathwidth = G.pathwidth := by
  refine le_antisymm G.biconnectedPathwidth_le_pathwidth ?_
  have hbi : (G.induce Set.univ).IsBiconnected := (induceUnivIso G).isBiconnected_iff.mp hG
  have hmem : G.pathwidth ∈
      {k : ℕ | ∃ S : Set V, (G.induce S).IsBiconnected ∧ (G.induce S).pathwidth = k} :=
    ⟨Set.univ, hbi, ((induceUnivIso G).symm.pathwidth_eq).symm⟩
  exact le_csSup (bddAbove_biconnectedPathwidth_set G) hmem

/-- The edgeless graph `⊥` on any finite vertex type has biconnected pathwidth `0`. -/
@[simp]
theorem biconnectedPathwidth_bot [Finite V] : (⊥ : SimpleGraph V).biconnectedPathwidth = 0 :=
  Nat.le_zero.mp ((⊥ : SimpleGraph V).biconnectedPathwidth_le_pathwidth.trans_eq pathwidth_bot)

/-- Spanning-subgraph monotonicity of `SimpleGraph.biconnectedPathwidth`. -/
theorem biconnectedPathwidth_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    G₁.biconnectedPathwidth ≤ G₂.biconnectedPathwidth :=
  biconnectedPathwidth_le_iff.mpr
    ((biconnectedPathwidth_le_iff.mp le_rfl).anti hle)

/-- Induced-subgraph monotonicity of `SimpleGraph.biconnectedPathwidth`. -/
theorem biconnectedPathwidth_induce_le [Finite V] (G : SimpleGraph V) (U : Set V) :
    (G.induce U).biconnectedPathwidth ≤ G.biconnectedPathwidth :=
  biconnectedPathwidth_le_iff.mpr ((biconnectedPathwidth_le_iff.mp le_rfl).induce U)

/-- Graph isomorphism invariance of `SimpleGraph.biconnectedPathwidth`. -/
theorem Iso.biconnectedPathwidth_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.biconnectedPathwidth = H.biconnectedPathwidth := by
  refine le_antisymm ?_ ?_
  · rw [biconnectedPathwidth_le_iff, e.hasBiconnectedPathwidthLe_iff, ← biconnectedPathwidth_le_iff]
  · rw [biconnectedPathwidth_le_iff, ← e.hasBiconnectedPathwidthLe_iff,
      ← biconnectedPathwidth_le_iff]

/-- Separation confinement for biconnected induced subgraphs: across any separation `(U₁, U₂)` with
`U₁ ∩ U₂ ⊆ {v}` and no edges between `U₁ \ U₂` and `U₂ \ U₁`, every biconnected `G.induce S` with
`S ⊆ U₁ ∪ U₂` lies entirely inside `U₁` or entirely inside `U₂`. -/
theorem IsBiconnected.subset_left_or_right_of_inter_subset_singleton {G : SimpleGraph V}
    {U₁ U₂ S : Set V} {v : V} (hS : (G.induce S).IsBiconnected) (hcov : S ⊆ U₁ ∪ U₂)
    (hinter : U₁ ∩ U₂ ⊆ {v}) (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) :
    S ⊆ U₁ ∨ S ⊆ U₂ := by
  classical
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨h1, h2⟩ := hnot
  rw [Set.not_subset] at h1 h2
  obtain ⟨y, hyS, hyU₁⟩ := h1
  obtain ⟨x, hxS, hxU₂⟩ := h2
  have hdisj : Disjoint (U₁ \ U₂) (U₂ \ U₁) :=
    Set.disjoint_sdiff_right.mono_left Set.sdiff_subset
  by_cases hv : v ∈ S ∧ v ∈ U₁ ∧ v ∈ U₂
  · rcases hv with ⟨hvS, hvU₁, hvU₂⟩
    have hxv : x ≠ v := fun h ↦ hxU₂ (h ▸ hvU₂)
    have hyv : y ≠ v := fun h ↦ hyU₁ (h ▸ hvU₁)
    have hpre := hS.preconnected_induce_compl_singleton ⟨v, hvS⟩
    let e : (G.induce S).induce ({⟨v, hvS⟩}ᶜ : Set S) ≃g G.induce (S \ {v}) :=
      { toFun := fun z ↦ ⟨z.1.1, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
        invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, fun h ↦ z.2.2 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hconn' : (G.induce (S \ {v})).Connected :=
      (connected_iff _).mpr ⟨e.preconnected_iff.mp hpre, ⟨⟨x, hxS, hxv⟩⟩⟩
    have hsub : S \ {v} ⊆ (U₁ \ U₂) ∪ (U₂ \ U₁) := by
      intro z ⟨hzS, hzv⟩
      rcases hcov hzS with hz₁ | hz₂
      · exact if hz₂' : z ∈ U₂ then absurd (hinter ⟨hz₁, hz₂'⟩) hzv else .inl ⟨hz₁, hz₂'⟩
      · exact if hz₁' : z ∈ U₁ then absurd (hinter ⟨hz₁', hz₂⟩) hzv else .inr ⟨hz₂, hz₁'⟩
    rcases hconn'.subset_left_or_subset_right_of_no_edges hsub hdisj hno with hL | hR
    · exact hyU₁ (hL ⟨hyS, hyv⟩).1
    · exact hxU₂ (hR ⟨hxS, hxv⟩).1
  · have hsub : S ⊆ (U₁ \ U₂) ∪ (U₂ \ U₁) := by
      intro z hzS
      rcases hcov hzS with hz₁ | hz₂
      · exact if hz₂' : z ∈ U₂ then
          absurd ⟨hzS, hinter ⟨hz₁, hz₂'⟩ ▸ hz₁, hinter ⟨hz₁, hz₂'⟩ ▸ hz₂'⟩
            (hinter ⟨hz₁, hz₂'⟩ ▸ hv)
        else .inl ⟨hz₁, hz₂'⟩
      · exact if hz₁' : z ∈ U₁ then
          absurd ⟨hzS, hinter ⟨hz₁', hz₂⟩ ▸ hz₁', hinter ⟨hz₁', hz₂⟩ ▸ hz₂⟩
            (hinter ⟨hz₁', hz₂⟩ ▸ hv)
        else .inr ⟨hz₂, hz₁'⟩
    rcases hS.connected.subset_left_or_subset_right_of_no_edges hsub hdisj hno with hL | hR
    · exact hyU₁ (hL hyS).1
    · exact hxU₂ (hR hxS).1

/-- Exact separation formula for biconnected pathwidth across a `≤ 1`-vertex separation. -/
theorem biconnectedPathwidth_eq_max_of_separation [Finite V] (G : SimpleGraph V)
    {U₁ U₂ : Set V} {v : V} (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) :
    G.biconnectedPathwidth =
      max (G.induce U₁).biconnectedPathwidth (G.induce U₂).biconnectedPathwidth := by
  refine le_antisymm ?_ (max_le (G.biconnectedPathwidth_induce_le U₁)
    (G.biconnectedPathwidth_induce_le U₂))
  rw [biconnectedPathwidth_le_iff, hasBiconnectedPathwidthLe_iff]
  intro S hS
  have hcovS : S ⊆ U₁ ∪ U₂ := hcov.symm ▸ Set.subset_univ S
  rcases hS.subset_left_or_right_of_inter_subset_singleton hcovS hinter hno with hU₁ | hU₂
  · let e := induceSubtypeIso (G := G) hU₁
    have hbi : ((G.induce U₁).induce (Subtype.val ⁻¹' S)).IsBiconnected :=
      e.isBiconnected_iff.mp hS
    have hle : ((G.induce U₁).induce (Subtype.val ⁻¹' S)).pathwidth ≤
        max (G.induce U₁).biconnectedPathwidth (G.induce U₂).biconnectedPathwidth :=
      (le_csSup (bddAbove_biconnectedPathwidth_set (G.induce U₁)) ⟨_, hbi, rfl⟩).trans
        (le_max_left _ _)
    exact e.hasPathwidthLe_iff.mp (pathwidth_le_iff.mp hle)
  · let e := induceSubtypeIso (G := G) hU₂
    have hbi : ((G.induce U₂).induce (Subtype.val ⁻¹' S)).IsBiconnected :=
      e.isBiconnected_iff.mp hS
    have hle : ((G.induce U₂).induce (Subtype.val ⁻¹' S)).pathwidth ≤
        max (G.induce U₁).biconnectedPathwidth (G.induce U₂).biconnectedPathwidth :=
      (le_csSup (bddAbove_biconnectedPathwidth_set (G.induce U₂)) ⟨_, hbi, rfl⟩).trans
        (le_max_right _ _)
    exact e.hasPathwidthLe_iff.mp (pathwidth_le_iff.mp hle)

private lemma hasTreewidthLe_glue_of_separation {G : SimpleGraph V} {U₁ U₂ : Set V} {v : V} {k : ℕ}
    (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y)
    (h₁ : (G.induce U₁).HasTreewidthLe k) (h₂ : (G.induce U₂).HasTreewidthLe k) :
    G.HasTreewidthLe k := by
  classical
  rcases h₁ with ⟨n₁, T₁, X₁, hTD₁, hbags₁⟩
  rcases h₂ with ⟨n₂, T₂, X₂, hTD₂, hbags₂⟩
  have hne₁ : Nonempty (Fin n₁) := hTD₁.isTree.connected.nonempty
  have hne₂ : Nonempty (Fin n₂) := hTD₂.isTree.connected.nonempty
  let t₁ : Fin n₁ := if hv₁ : v ∈ U₁ then (hTD₁.exists_mem_of_vertex ⟨v, hv₁⟩).choose
    else Classical.arbitrary (Fin n₁)
  let t₂ : Fin n₂ := if hv₂ : v ∈ U₂ then (hTD₂.exists_mem_of_vertex ⟨v, hv₂⟩).choose
    else Classical.arbitrary (Fin n₂)
  have ht₁ : ∀ hv₁ : v ∈ U₁, ⟨v, hv₁⟩ ∈ X₁ t₁ := fun hv₁ ↦ by
    simp only [t₁, hv₁, ↓reduceDIte]
    exact (hTD₁.exists_mem_of_vertex ⟨v, hv₁⟩).choose_spec
  have ht₂ : ∀ hv₂ : v ∈ U₂, ⟨v, hv₂⟩ ∈ X₂ t₂ := fun hv₂ ↦ by
    simp only [t₂, hv₂, ↓reduceDIte]
    exact (hTD₂.exists_mem_of_vertex ⟨v, hv₂⟩).choose_spec
  let T := attachTree T₁ T₂ t₁ t₂
  let Y : Fin n₁ ⊕ Fin n₂ → Set V :=
    Sum.elim (fun i ↦ Subtype.val '' X₁ i) (fun j ↦ Subtype.val '' X₂ j)
  refine HasTreewidthLe.of_finite (T := T) (X := Y) ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact isTree_attachTree hTD₁.isTree hTD₂.isTree t₁ t₂
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hcov.symm ▸ Set.mem_univ x with hx₁ | hx₂
    · obtain ⟨i, hi⟩ := hTD₁.exists_mem_of_vertex ⟨x, hx₁⟩
      exact ⟨.inl i, ⟨x, hx₁⟩, hi, rfl⟩
    · obtain ⟨j, hj⟩ := hTD₂.exists_mem_of_vertex ⟨x, hx₂⟩
      exact ⟨.inr j, ⟨x, hx₂⟩, hj, rfl⟩
  · intro x y hadj
    by_cases hx₁ : x ∈ U₁ <;> by_cases hy₁ : y ∈ U₁
    · obtain ⟨i, hxi, hyi⟩ := hTD₁.exists_bag_of_adj (u := ⟨x, hx₁⟩) (v := ⟨y, hy₁⟩) hadj
      exact ⟨.inl i, ⟨⟨x, hx₁⟩, hxi, rfl⟩, ⟨⟨y, hy₁⟩, hyi, rfl⟩⟩
    · have hy₂ : y ∈ U₂ := (hcov.symm ▸ Set.mem_univ y).resolve_left hy₁
      have hx₂ : x ∈ U₂ := by
        by_contra hx₂
        exact hno x ⟨hx₁, hx₂⟩ y ⟨hy₂, hy₁⟩ hadj
      obtain ⟨j, hxj, hyj⟩ := hTD₂.exists_bag_of_adj (u := ⟨x, hx₂⟩) (v := ⟨y, hy₂⟩) hadj
      exact ⟨.inr j, ⟨⟨x, hx₂⟩, hxj, rfl⟩, ⟨⟨y, hy₂⟩, hyj, rfl⟩⟩
    · have hx₂ : x ∈ U₂ := (hcov.symm ▸ Set.mem_univ x).resolve_left hx₁
      have hy₂ : y ∈ U₂ := by
        by_contra hy₂
        exact hno y ⟨hy₁, hy₂⟩ x ⟨hx₂, hx₁⟩ hadj.symm
      obtain ⟨j, hxj, hyj⟩ := hTD₂.exists_bag_of_adj (u := ⟨x, hx₂⟩) (v := ⟨y, hy₂⟩) hadj
      exact ⟨.inr j, ⟨⟨x, hx₂⟩, hxj, rfl⟩, ⟨⟨y, hy₂⟩, hyj, rfl⟩⟩
    · have hx₂ : x ∈ U₂ := (hcov.symm ▸ Set.mem_univ x).resolve_left hx₁
      have hy₂ : y ∈ U₂ := (hcov.symm ▸ Set.mem_univ y).resolve_left hy₁
      obtain ⟨j, hxj, hyj⟩ := hTD₂.exists_bag_of_adj (u := ⟨x, hx₂⟩) (v := ⟨y, hy₂⟩) hadj
      exact ⟨.inr j, ⟨⟨x, hx₂⟩, hxj, rfl⟩, ⟨⟨y, hy₂⟩, hyj, rfl⟩⟩
  · intro z
    rw [preconnected_induce_attachTree_iff]
    have hL_pre : (T₁.induce (Sum.inl ⁻¹' {t | z ∈ Y t})).Preconnected := by
      by_cases hz₁ : z ∈ U₁
      · have hset : (Sum.inl ⁻¹' {t : Fin n₁ ⊕ Fin n₂ | z ∈ Y t}) =
            {i : Fin n₁ | ⟨z, hz₁⟩ ∈ X₁ i} := by
          ext i; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, Sum.elim_inl, Set.mem_image]
          exact ⟨fun ⟨a, ha, haz⟩ ↦ (Subtype.ext haz : a = ⟨z, hz₁⟩) ▸ ha,
            fun h ↦ ⟨⟨z, hz₁⟩, h, rfl⟩⟩
        rw [hset]; exact hTD₁.preconnected_fiber ⟨z, hz₁⟩
      · have hset : (Sum.inl ⁻¹' {t : Fin n₁ ⊕ Fin n₂ | z ∈ Y t}) = ∅ := by
          ext i; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, Sum.elim_inl, Set.mem_image,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨a, -, rfl⟩; exact hz₁ a.2
        rw [hset]; rintro ⟨_, h⟩; exact False.elim h
    have hR_pre : (T₂.induce (Sum.inr ⁻¹' {t | z ∈ Y t})).Preconnected := by
      by_cases hz₂ : z ∈ U₂
      · have hset : (Sum.inr ⁻¹' {t : Fin n₁ ⊕ Fin n₂ | z ∈ Y t}) =
            {j : Fin n₂ | ⟨z, hz₂⟩ ∈ X₂ j} := by
          ext j; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, Sum.elim_inr, Set.mem_image]
          exact ⟨fun ⟨a, ha, haz⟩ ↦ (Subtype.ext haz : a = ⟨z, hz₂⟩) ▸ ha,
            fun h ↦ ⟨⟨z, hz₂⟩, h, rfl⟩⟩
        rw [hset]; exact hTD₂.preconnected_fiber ⟨z, hz₂⟩
      · have hset : (Sum.inr ⁻¹' {t : Fin n₁ ⊕ Fin n₂ | z ∈ Y t}) = ∅ := by
          ext j; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, Sum.elim_inr, Set.mem_image,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨a, -, rfl⟩; exact hz₂ a.2
        rw [hset]; rintro ⟨_, h⟩; exact False.elim h
    refine ⟨hL_pre, hR_pre, ?_⟩
    rintro ⟨i, a, ha, rfl⟩ ⟨j, b, hb, hba⟩
    have hz₁ : a.1 ∈ U₁ := a.2
    have hz₂ : a.1 ∈ U₂ := hba ▸ b.2
    obtain rfl : a.1 = v := hinter ⟨hz₁, hz₂⟩
    exact ⟨⟨⟨a.1, hz₁⟩, ht₁ hz₁, rfl⟩, ⟨⟨a.1, hz₂⟩, ht₂ hz₂, rfl⟩⟩
  · rintro (i | j)
    · refine ⟨(hbags₁ i).1.image Subtype.val, ?_⟩
      change (Subtype.val '' X₁ i).ncard ≤ k + 1
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective]; exact (hbags₁ i).2
    · refine ⟨(hbags₂ j).1.image Subtype.val, ?_⟩
      change (Subtype.val '' X₂ j).ncard ≤ k + 1
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective]; exact (hbags₂ j).2

private lemma hasTreewidthLe_of_hasBiconnectedPathwidthLe_aux :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ},
      Nat.card V = n → G.HasBiconnectedPathwidthLe k → G.HasTreewidthLe k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G k hcard hG
    by_cases hne : Nonempty V
    · by_cases hbi : G.IsBiconnected
      · have hpw : G.HasPathwidthLe k :=
          (induceUnivIso G).hasPathwidthLe_iff.mp
            (hG Set.univ ((induceUnivIso G).isBiconnected_iff.mp hbi))
        exact hpw.hasTreewidthLe
      · obtain ⟨U₁, U₂, v, hcov, hinter, hno, hc₁, hc₂⟩ :=
          exists_separation_of_not_isBiconnected hbi
        rw [hcard] at hc₁ hc₂
        exact hasTreewidthLe_glue_of_separation hcov hinter hno
          (ih _ hc₁ rfl (hG.induce U₁)) (ih _ hc₂ rfl (hG.induce U₂))
    · have : IsEmpty V := not_nonempty_iff.mp hne
      exact G.hasTreewidthLe_natCard_sub_one.mono (by simp)

/-- Every finite graph with biconnected pathwidth at most `k` has treewidth at most `k`. -/
theorem HasBiconnectedPathwidthLe.hasTreewidthLe [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasBiconnectedPathwidthLe k) : G.HasTreewidthLe k :=
  hasTreewidthLe_of_hasBiconnectedPathwidthLe_aux (Nat.card V) rfl h

/-- On a finite vertex type, `G.treewidth ≤ G.biconnectedPathwidth`. -/
theorem treewidth_le_biconnectedPathwidth [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ G.biconnectedPathwidth :=
  treewidth_le_iff.mpr (HasBiconnectedPathwidthLe.hasTreewidthLe
    (biconnectedPathwidth_le_iff.mp le_rfl))

private lemma isMinor_induce_of_all_subset {K : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel K G B) {U : Set V} (hsub : ∀ w : W, B w ⊆ U) :
    IsMinor K (G.induce U) := by
  refine ⟨fun w ↦ Subtype.val ⁻¹' B w, ⟨fun w ↦ ?_, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hB.nonempty w; exact ⟨⟨x, hsub w hx⟩, hx⟩
  · let e : G.induce (B w) ≃g (G.induce U).induce (Subtype.val ⁻¹' B w) :=
      { toFun := fun x ↦ ⟨⟨x.1, hsub w x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mp (hB.connected w)
  · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
  · intro w₁ w₂ hadj
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    exact ⟨⟨x, hsub w₁ hx⟩, hx, ⟨y, hsub w₂ hy⟩, hy, hxy⟩

private lemma isMinor_induce_of_notMem_pivot {K : SimpleGraph W} {G : SimpleGraph V}
    (hconn : K.Connected) {B : W → Set V} (hB : IsMinorModel K G B)
    {U₁ U₂ : Set V}
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y)
    (havoid : ∀ w : W, B w ⊆ (U₁ \ U₂) ∪ (U₂ \ U₁)) :
    IsMinor K (G.induce U₁) ∨ IsMinor K (G.induce U₂) := by
  have hdisj : Disjoint (U₁ \ U₂) (U₂ \ U₁) :=
    Set.disjoint_sdiff_right.mono_left Set.sdiff_subset
  have hsplit : ∀ w : W, B w ⊆ U₁ \ U₂ ∨ B w ⊆ U₂ \ U₁ := fun w ↦
    (hB.connected w).subset_left_or_subset_right_of_no_edges (havoid w) hdisj hno
  have hwalk : ∀ {a b : W}, K.Walk a b → B a ⊆ U₁ \ U₂ → B b ⊆ U₁ \ U₂ := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      apply ih
      rcases hsplit y with hy₁ | hy₂
      · exact hy₁
      · obtain ⟨x', hx', y', hy', hadj⟩ := hB.exists_adj hxy
        exact (hno x' (ha hx') y' (hy₂ hy') hadj).elim
  obtain ⟨w₀⟩ := hconn.nonempty
  rcases hsplit w₀ with h0₁ | h0₂
  · refine Or.inl (isMinor_induce_of_all_subset hB fun w ↦ ?_)
    obtain ⟨p⟩ := hconn.preconnected w₀ w
    exact (hwalk p h0₁).trans Set.sdiff_subset
  · refine Or.inr (isMinor_induce_of_all_subset hB fun w ↦ ?_)
    have hno' : ∀ x ∈ U₂ \ U₁, ∀ y ∈ U₁ \ U₂, ¬ G.Adj x y :=
      fun x hx y hy hadj ↦ hno y hy x hx hadj.symm
    have hwalk' : ∀ {a b : W}, K.Walk a b → B a ⊆ U₂ \ U₁ → B b ⊆ U₂ \ U₁ := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons x y _ hxy _ ih =>
        apply ih
        rcases hsplit y with hy₁ | hy₂
        · obtain ⟨x', hx', y', hy', hadj⟩ := hB.exists_adj hxy
          exact (hno' x' (ha hx') y' (hy₁ hy') hadj).elim
        · exact hy₂
    obtain ⟨p⟩ := hconn.preconnected w₀ w
    exact (hwalk' p h0₂).trans Set.sdiff_subset

private lemma isMinor_induce_with_pivot_left {K : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel K G B) {U₁ U₂ : Set V} {v : V}
    (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y)
    {w₀ : W} (hvU₁ : v ∈ U₁) (hvB : v ∈ B w₀)
    (hrest : ∀ w : W, w ≠ w₀ → B w ⊆ U₁ \ U₂) :
    IsMinor K (G.induce U₁) := by
  classical
  let B' : W → Set U₁ := fun w ↦
    if w = w₀ then Subtype.val ⁻¹' (B w₀ ∩ U₁) else Subtype.val ⁻¹' B w
  have hsubB : ∀ w : W, Subtype.val '' B' w ⊆ B w := fun w ↦ by
    dsimp only [B']
    split_ifs with h
    · subst h; rintro _ ⟨x, hx, rfl⟩; exact hx.1
    · rintro _ ⟨x, hx, rfl⟩; exact hx
  refine ⟨B', ⟨fun w ↦ ?_, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, fun {w₁ w₂} hadj ↦ ?_⟩⟩
  · by_cases hw : w = w₀
    · subst hw; exact ⟨⟨v, hvU₁⟩, by simp [B', hvB]⟩
    · obtain ⟨x, hx⟩ := hB.nonempty w
      exact ⟨⟨x, (hrest w hw hx).1⟩, by simp [B', hw, hx]⟩
  · by_cases hw : w = w₀
    · subst hw
      have hconn_int : (G.induce (B w ∩ U₁)).Connected :=
        (hB.connected w).induce_inter_of_nonempty_of_inter_subset_singleton hinter hno
          (hcov.symm ▸ Set.subset_univ _) ⟨v, hvB, hvU₁⟩
      let e : G.induce (B w ∩ U₁) ≃g (G.induce U₁).induce (B' w) :=
        { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, by simp [B', x.2.1]⟩
          invFun := fun x ↦ ⟨x.1.1, by
            have hx := x.2; simp only [B', ↓reduceIte, Set.mem_preimage] at hx; exact hx⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact e.connected_iff.mp hconn_int
    · let e : G.induce (B w) ≃g (G.induce U₁).induce (B' w) :=
        { toFun := fun x ↦ ⟨⟨x.1, (hrest w hw x.2).1⟩, by simp [B', hw, x.2]⟩
          invFun := fun x ↦ ⟨x.1.1, by
            have hx := x.2; simp only [B', hw, ↓reduceIte, Set.mem_preimage] at hx; exact hx⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact e.connected_iff.mp (hB.connected w)
  · dsimp only
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (hB.disjoint hne)
      (hsubB w₁ ⟨x, hx₁, rfl⟩) (hsubB w₂ ⟨x, hx₂, rfl⟩)
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    by_cases h1 : w₁ = w₀
    · subst h1
      have hy_sdiff : y ∈ U₁ \ U₂ := hrest w₂ hadj.ne.symm hy
      have hx₁ : x ∈ U₁ := by
        rcases hcov.symm ▸ Set.mem_univ x with h | h
        · exact h
        · by_contra hx₁
          exact (hno y hy_sdiff x ⟨h, hx₁⟩ hxy.symm).elim
      exact ⟨⟨x, hx₁⟩, by simp [B', hx], ⟨y, hy_sdiff.1⟩,
        by simp [B', hadj.ne.symm, hy], hxy⟩
    · by_cases h2 : w₂ = w₀
      · subst h2
        have hx_sdiff : x ∈ U₁ \ U₂ := hrest w₁ h1 hx
        have hy₁ : y ∈ U₁ := by
          rcases hcov.symm ▸ Set.mem_univ y with h | h
          · exact h
          · by_contra hy₁
            exact (hno x hx_sdiff y ⟨h, hy₁⟩ hxy).elim
        exact ⟨⟨x, hx_sdiff.1⟩, by simp [B', h1, hx], ⟨y, hy₁⟩, by simp [B', hy], hxy⟩
      · exact ⟨⟨x, (hrest w₁ h1 hx).1⟩, by simp [B', h1, hx],
          ⟨y, (hrest w₂ h2 hy).1⟩, by simp [B', h2, hy], hxy⟩

/-- Confinement of biconnected minors across a `≤ 1`-vertex separation: if `K` is biconnected on a
nontrivial vertex type and `IsMinor K G`, then across any `≤ 1`-vertex separation `(U₁, U₂)` of `G`,
`K` is a minor of `G.induce U₁` or `G.induce U₂`. -/
theorem IsBiconnected.isMinor_induce_left_or_right_of_inter_subset_singleton [Nontrivial W]
    {K : SimpleGraph W} {G : SimpleGraph V} (hK : K.IsBiconnected) (hmin : IsMinor K G)
    {U₁ U₂ : Set V} {v : V} (hcov : U₁ ∪ U₂ = Set.univ) (hinter : U₁ ∩ U₂ ⊆ {v})
    (hno : ∀ x ∈ U₁ \ U₂, ∀ y ∈ U₂ \ U₁, ¬ G.Adj x y) :
    IsMinor K (G.induce U₁) ∨ IsMinor K (G.induce U₂) := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  by_cases hv : v ∈ U₁ ∧ v ∈ U₂
  · rcases hv with ⟨hv₁, hv₂⟩
    by_cases hex : ∃ w₀ : W, v ∈ B w₀
    · obtain ⟨w₀, hw₀⟩ := hex
      have hdisj : Disjoint (U₁ \ U₂) (U₂ \ U₁) :=
        Set.disjoint_sdiff_right.mono_left Set.sdiff_subset
      have hsplit : ∀ w : W, w ≠ w₀ → B w ⊆ U₁ \ U₂ ∨ B w ⊆ U₂ \ U₁ := fun w hne ↦ by
        have hv_not : v ∉ B w := fun hv' ↦
          Set.disjoint_left.mp (hB.disjoint hne) hv' hw₀
        refine (hB.connected w).subset_left_or_subset_right_of_no_edges (fun x hx ↦ ?_) hdisj hno
        rcases hcov.symm ▸ Set.mem_univ x with hx₁ | hx₂
        · exact if hx₂' : x ∈ U₂ then absurd (hinter ⟨hx₁, hx₂'⟩ ▸ hx) hv_not
          else .inl ⟨hx₁, hx₂'⟩
        · exact if hx₁' : x ∈ U₁ then absurd (hinter ⟨hx₁', hx₂⟩ ▸ hx) hv_not
          else .inr ⟨hx₂, hx₁'⟩
      have hconn' := hK.connected_induce_compl_singleton_of_nontrivial w₀
      obtain ⟨w₁, hw₁⟩ := exists_ne w₀
      have hwalk₁ : ∀ {a b : ({w₀}ᶜ : Set W)},
          (K.induce ({w₀}ᶜ : Set W)).Walk a b → B a.1 ⊆ U₁ \ U₂ → B b.1 ⊆ U₁ \ U₂ := by
        intro a b p ha
        induction p with
        | nil => exact ha
        | @cons x y _ hxy _ ih =>
          apply ih
          rcases hsplit y.1 y.2 with hy₁ | hy₂
          · exact hy₁
          · obtain ⟨x', hx', y', hy', hadj⟩ := hB.exists_adj hxy
            exact (hno x' (ha hx') y' (hy₂ hy') hadj).elim
      have hno' : ∀ x ∈ U₂ \ U₁, ∀ y ∈ U₁ \ U₂, ¬ G.Adj x y :=
        fun x hx y hy hadj ↦ hno y hy x hx hadj.symm
      have hwalk₂ : ∀ {a b : ({w₀}ᶜ : Set W)},
          (K.induce ({w₀}ᶜ : Set W)).Walk a b → B a.1 ⊆ U₂ \ U₁ → B b.1 ⊆ U₂ \ U₁ := by
        intro a b p ha
        induction p with
        | nil => exact ha
        | @cons x y _ hxy _ ih =>
          apply ih
          rcases hsplit y.1 y.2 with hy₁ | hy₂
          · obtain ⟨x', hx', y', hy', hadj⟩ := hB.exists_adj hxy
            exact (hno' x' (ha hx') y' (hy₁ hy') hadj).elim
          · exact hy₂
      rcases hsplit w₁ hw₁ with h1 | h2
      · refine Or.inl (isMinor_induce_with_pivot_left hB hcov hinter hno hv₁ hw₀ fun w hw ↦ ?_)
        obtain ⟨p⟩ := hconn'.preconnected ⟨w₁, hw₁⟩ ⟨w, hw⟩
        exact hwalk₁ p h1
      · refine Or.inr (isMinor_induce_with_pivot_left hB (Set.union_comm U₁ U₂ ▸ hcov)
          (Set.inter_comm U₂ U₁ ▸ hinter) hno' hv₂ hw₀ fun w hw ↦ ?_)
        obtain ⟨p⟩ := hconn'.preconnected ⟨w₁, hw₁⟩ ⟨w, hw⟩
        exact hwalk₂ p h2
    · push Not at hex
      refine isMinor_induce_of_notMem_pivot hK.connected hB hno fun w x hx ↦ ?_
      rcases hcov.symm ▸ Set.mem_univ x with hx₁ | hx₂
      · exact if hx₂' : x ∈ U₂ then absurd (hinter ⟨hx₁, hx₂'⟩ ▸ hx) (hex w)
        else .inl ⟨hx₁, hx₂'⟩
      · exact if hx₁' : x ∈ U₁ then absurd (hinter ⟨hx₁', hx₂⟩ ▸ hx) (hex w)
        else .inr ⟨hx₂, hx₁'⟩
  · refine isMinor_induce_of_notMem_pivot hK.connected hB hno fun w x _ ↦ ?_
    rcases hcov.symm ▸ Set.mem_univ x with hx₁ | hx₂
    · exact if hx₂' : x ∈ U₂ then
        absurd ⟨hinter ⟨hx₁, hx₂'⟩ ▸ hx₁, hinter ⟨hx₁, hx₂'⟩ ▸ hx₂'⟩ hv
      else .inl ⟨hx₁, hx₂'⟩
    · exact if hx₁' : x ∈ U₁ then
        absurd ⟨hinter ⟨hx₁', hx₂⟩ ▸ hx₁', hinter ⟨hx₁', hx₂⟩ ▸ hx₂⟩ hv
      else .inr ⟨hx₂, hx₁'⟩

private lemma hasPathwidthLe_of_isMinor_of_hasBiconnectedPathwidthLe :
    ∀ (n : ℕ) {W : Type*} {V : Type u} [Finite V] {K : SimpleGraph W} {G : SimpleGraph V} {k : ℕ},
      [Nontrivial W] → Nat.card V = n → K.IsBiconnected → IsMinor K G →
      G.HasBiconnectedPathwidthLe k → K.HasPathwidthLe k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W V _ K G k hnt hcard hK hmin hG
    by_cases hne : Nonempty V
    · by_cases hbi : G.IsBiconnected
      · have hpw : G.HasPathwidthLe k :=
          (induceUnivIso G).hasPathwidthLe_iff.mp
            (hG Set.univ ((induceUnivIso G).isBiconnected_iff.mp hbi))
        exact hpw.of_isMinor hmin
      · obtain ⟨U₁, U₂, v, hcov, hinter, hno, hc₁, hc₂⟩ :=
          exists_separation_of_not_isBiconnected hbi
        rw [hcard] at hc₁ hc₂
        rcases hK.isMinor_induce_left_or_right_of_inter_subset_singleton hmin hcov hinter hno with
          h₁ | h₂
        · exact ih _ hc₁ rfl hK h₁ (hG.induce U₁)
        · exact ih _ hc₂ rfl hK h₂ (hG.induce U₂)
    · have : IsEmpty V := not_nonempty_iff.mp hne
      have _ : Nonempty W := hnt.to_nonempty
      exfalso
      exact not_nonempty_iff.mpr ‹IsEmpty V› (hmin.nonempty)

/-- Minor heredity of `SimpleGraph.HasBiconnectedPathwidthLe` when the host graph is finite. -/
theorem HasBiconnectedPathwidthLe.of_isMinor [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    {k : ℕ} (hmin : IsMinor H G) (hG : G.HasBiconnectedPathwidthLe k) :
    H.HasBiconnectedPathwidthLe k := by
  intro S hS
  by_cases hnt : Nontrivial S
  · exact hasPathwidthLe_of_isMinor_of_hasBiconnectedPathwidthLe (Nat.card V) rfl hS
      ((isMinor_induce H S).trans hmin) hG
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have _ : Finite S := Finite.of_subsingleton
    have hle1 : Nat.card S ≤ 1 := by
      let _ : Fintype S := Fintype.ofFinite S
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hnt
    exact (H.induce S).hasPathwidthLe_natCard_sub_one.mono (by omega)

/-- Minor monotonicity of `SimpleGraph.biconnectedPathwidth`. -/
theorem IsMinor.biconnectedPathwidth_le [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (hmin : IsMinor H G) :
    H.biconnectedPathwidth ≤ G.biconnectedPathwidth :=
  biconnectedPathwidth_le_iff.mpr
    ((biconnectedPathwidth_le_iff.mp le_rfl).of_isMinor hmin)

/-- Every finite acyclic biconnected graph has at most `2` vertices. -/
theorem IsAcyclic.natCard_le_two_of_isBiconnected [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (hbi : G.IsBiconnected) : Nat.card V ≤ 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  by_contra! hgt
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx⟩ := hacyc.exists_degree_le_one
  have hx1 : G.degree x = 1 := by
    by_contra hne
    have hx0 : G.degree x = 0 := by omega
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    obtain ⟨p⟩ := hbi.connected x y
    cases p with
    | nil => exact hy rfl
    | @cons _ w _ hadj _ =>
      have hmem : w ∈ G.neighborFinset x := (G.mem_neighborFinset x w).mpr hadj
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at hx0
      rw [hx0] at hmem; exact Finset.notMem_empty _ hmem
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hx1
  have hxy_adj : G.Adj x y := (G.mem_neighborFinset x y).mp (hy ▸ Finset.mem_singleton_self y)
  have hcut : G.IsCutVertex y := by
    rw [hbi.connected.isCutVertex_iff_not_preconnected]
    intro hpre
    have hsub_lt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
      have := Finset.card_pair hxy_adj.ne
      rw [Finset.card_univ]; omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    obtain ⟨p⟩ := hpre ⟨x, hxy_adj.ne⟩ ⟨z, hz.2⟩
    cases p with
    | nil => exact hz.1 rfl
    | @cons _ w _ hadj _ =>
      have hmem : w.1 ∈ G.neighborFinset x := (G.mem_neighborFinset x w.1).mpr hadj
      rw [hy, Finset.mem_singleton] at hmem
      exact w.2 hmem
  exact hbi.not_isCutVertex y hcut

/-- Every finite acyclic graph has biconnected pathwidth at most `1`. -/
theorem IsAcyclic.biconnectedPathwidth_le_one [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) : G.biconnectedPathwidth ≤ 1 := by
  rw [biconnectedPathwidth_le_iff, hasBiconnectedPathwidthLe_iff]
  intro S hS
  have hcard := (hacyc.induce S).natCard_le_two_of_isBiconnected hS
  exact (G.induce S).hasPathwidthLe_natCard_sub_one.mono (by omega)

/-- Every complete ternary tree `completeTernaryTree k` has biconnected pathwidth at most `1`. -/
theorem biconnectedPathwidth_completeTernaryTree_le_one (k : ℕ) :
    (completeTernaryTree k).biconnectedPathwidth ≤ 1 :=
  (isAcyclic_completeTernaryTree k).biconnectedPathwidth_le_one

end BiconnectedPathwidth

/-! ### 2. Apex Complete Ternary Trees and the Apex-Forest Minor Omnivore -/

section ApexCompleteTernaryTree

private noncomputable def embeddingInduceIso {U V : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} (f : H ↪g G) (S : Set U) :
    H.induce S ≃g G.induce (f '' S) where
  toFun x := ⟨f x.1, x.1, x.2, rfl⟩
  invFun y := ⟨y.2.choose, y.2.choose_spec.1⟩
  left_inv x := Subtype.ext (f.injective
    (Exists.choose_spec (p := fun a ↦ a ∈ S ∧ f a = f x.1) ⟨x.1, x.2, rfl⟩).2)
  right_inv y := Subtype.ext y.2.choose_spec.2
  map_rel_iff' := @fun _ _ ↦ by simp only [induce_adj]; exact f.map_rel_iff

private lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (a : V) :
    (G.induce ({a} : Set V)).Connected :=
  @Connected.mk _ _ (fun x y ↦ Subsingleton.elim x y ▸ .rfl) ⟨⟨a, rfl⟩⟩

/-- The **apex complete ternary tree** $\mathscr{T}^a_k$ on `Option (CompleteTernaryTreeVert k)`:
`none` is the apex vertex joined to every leaf (`IsTernaryLeaf`) of `completeTernaryTree k`, while
`some` embeds `completeTernaryTree k` as an induced subgraph. -/
@[expose] def apexCompleteTernaryTree (k : ℕ) :
    SimpleGraph (Option (CompleteTernaryTreeVert k)) where
  Adj
    | none, none => False
    | none, some v => IsTernaryLeaf v
    | some u, none => IsTernaryLeaf u
    | some u, some v => (completeTernaryTree k).Adj u v
  symm := ⟨fun u v huv ↦ by
    cases u <;> cases v
    exacts [huv, huv, huv, (completeTernaryTree k).symm.symm _ _ huv]⟩
  loopless := ⟨fun u hu ↦ by
    cases u with
    | none => exact hu
    | some u => exact (completeTernaryTree k).loopless.irrefl u hu⟩

/-- Computable decidability of adjacency in `apexCompleteTernaryTree k`. -/
instance instDecidableRelApexCompleteTernaryTreeAdj (k : ℕ) :
    DecidableRel (apexCompleteTernaryTree k).Adj
  | none, none => isFalse id
  | none, some v => inferInstanceAs (Decidable (IsTernaryLeaf v))
  | some u, none => inferInstanceAs (Decidable (IsTernaryLeaf u))
  | some u, some v => inferInstanceAs (Decidable ((completeTernaryTree k).Adj u v))

theorem apexCompleteTernaryTree_adj_none_none {k : ℕ} :
    ¬ (apexCompleteTernaryTree k).Adj none none := id

@[simp] theorem apexCompleteTernaryTree_adj_none_some {k : ℕ} {v : CompleteTernaryTreeVert k} :
    (apexCompleteTernaryTree k).Adj none (some v) ↔ IsTernaryLeaf v := Iff.rfl

@[simp] theorem apexCompleteTernaryTree_adj_some_none {k : ℕ} {u : CompleteTernaryTreeVert k} :
    (apexCompleteTernaryTree k).Adj (some u) none ↔ IsTernaryLeaf u := Iff.rfl

@[simp] theorem apexCompleteTernaryTree_adj_some_some {k : ℕ}
    {u v : CompleteTernaryTreeVert k} :
    (apexCompleteTernaryTree k).Adj (some u) (some v) ↔ (completeTernaryTree k).Adj u v := Iff.rfl

/-- Canonical induced-subgraph embedding of `completeTernaryTree k` into
`apexCompleteTernaryTree k`. -/
@[expose] def completeTernaryTreeEmbApex (k : ℕ) :
    completeTernaryTree k ↪g apexCompleteTernaryTree k :=
  ⟨⟨some, Option.some_injective _⟩, Iff.rfl⟩

@[simp] theorem completeTernaryTreeEmbApex_apply (k : ℕ) (v : CompleteTernaryTreeVert k) :
    completeTernaryTreeEmbApex k v = some v := rfl

/-- Every `apexCompleteTernaryTree k` is an apex forest (deleting `none` yields
`completeTernaryTree k`). -/
theorem isApexForest_apexCompleteTernaryTree (k : ℕ) :
    (apexCompleteTernaryTree k).IsApexForest := by
  refine IsApexForest.of_induce_compl_singleton none ?_
  let e : completeTernaryTree k ≃g
      (apexCompleteTernaryTree k).induce ({none}ᶜ : Set (Option (CompleteTernaryTreeVert k))) :=
    { toFun := fun v ↦ ⟨some v, Option.some_ne_none v⟩
      invFun := fun x ↦ Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Option.some_get _)
      map_rel_iff' := @fun _ _ ↦ by simp }
  exact e.isAcyclic_iff.mp (isAcyclic_completeTernaryTree k)

private def binaryLeafBelow : {d : ℕ} → PerfectBinaryTreeVertex d → PerfectBinaryTreeVertex d
  | 0, u => u
  | _ + 1, .root => .left (binaryLeafBelow .root)
  | _ + 1, .left u => .left (binaryLeafBelow u)
  | _ + 1, .right u => .right (binaryLeafBelow u)

private lemma depth_binaryLeafBelow :
    ∀ {d : ℕ} (u : PerfectBinaryTreeVertex d), (binaryLeafBelow u).depth = d
  | 0, .root => rfl
  | d + 1, .root => congrArg Nat.succ (depth_binaryLeafBelow (.root : PerfectBinaryTreeVertex d))
  | _ + 1, .left u => congrArg Nat.succ (depth_binaryLeafBelow u)
  | _ + 1, .right u => congrArg Nat.succ (depth_binaryLeafBelow u)

private lemma reachable_binaryLeafBelow :
    ∀ {d : ℕ} (u : PerfectBinaryTreeVertex d),
      (perfectBinaryTree d).Reachable u (binaryLeafBelow u)
  | 0, _ => .rfl
  | d + 1, .root =>
    (Adj.reachable (v := .left .root) (by simp)).trans
      ((reachable_binaryLeafBelow (.root : PerfectBinaryTreeVertex d)).map
        (perfectBinaryTreeLeftEmb d).toHom)
  | d + 1, .left u => (reachable_binaryLeafBelow u).map (perfectBinaryTreeLeftEmb d).toHom
  | d + 1, .right u => (reachable_binaryLeafBelow u).map (perfectBinaryTreeRightEmb d).toHom

private lemma binaryAvoidsDeleted :
    ∀ {d : ℕ} (u w : PerfectBinaryTreeVertex d) (huw : u ≠ w),
      (∃ hw : .root ≠ w,
        ((perfectBinaryTree d).induce ({w}ᶜ : Set (PerfectBinaryTreeVertex d))).Reachable
          ⟨u, huw⟩ ⟨.root, hw⟩) ∨
      ∃ (ℓ : PerfectBinaryTreeVertex d) (hℓw : ℓ ≠ w), ℓ.depth = d ∧
        ((perfectBinaryTree d).induce ({w}ᶜ : Set (PerfectBinaryTreeVertex d))).Reachable
          ⟨u, huw⟩ ⟨ℓ, hℓw⟩
  | 0, u, w, huw => False.elim (huw (Subsingleton.elim u w))
  | _ + 1, .root, _, huw => Or.inl ⟨huw, .rfl⟩
  | d + 1, .left u, w, huw => by
    let embL : ∀ (hw : ∀ x, PerfectBinaryTreeVertex.left x ≠ w),
        perfectBinaryTree d →g (perfectBinaryTree (d + 1)).induce ({w}ᶜ) :=
      fun hw ↦ ⟨fun x ↦ ⟨.left x, hw x⟩, fun hadj ↦ by simp [hadj]⟩
    cases w with
    | root | right _ =>
      exact Or.inr ⟨.left (binaryLeafBelow u), by simp,
        congrArg Nat.succ (depth_binaryLeafBelow u),
        (reachable_binaryLeafBelow u).map (embL fun _ ↦ by simp)⟩
    | left w' =>
      let liftL : (perfectBinaryTree d).induce ({w'}ᶜ) →g
          (perfectBinaryTree (d + 1)).induce ({.left w'}ᶜ) :=
        ⟨fun x ↦ ⟨.left x.1, fun h ↦ x.2 (PerfectBinaryTreeVertex.left.inj h)⟩,
          fun hadj ↦ by simpa [induce_adj] using hadj⟩
      rcases binaryAvoidsDeleted u w' (fun h ↦ huw (congrArg _ h)) with
        ⟨_, hreach⟩ | ⟨ℓ, hℓ, hdep, hreach⟩
      · exact Or.inl ⟨by simp, (hreach.map liftL).trans (Adj.reachable (by simp [liftL]))⟩
      · exact Or.inr ⟨.left ℓ, fun h ↦ hℓ (PerfectBinaryTreeVertex.left.inj h),
          congrArg Nat.succ hdep, hreach.map liftL⟩
  | d + 1, .right u, w, huw => by
    let embR : ∀ (hw : ∀ x, PerfectBinaryTreeVertex.right x ≠ w),
        perfectBinaryTree d →g (perfectBinaryTree (d + 1)).induce ({w}ᶜ) :=
      fun hw ↦ ⟨fun x ↦ ⟨.right x, hw x⟩, fun hadj ↦ by simp [hadj]⟩
    cases w with
    | root | left _ =>
      exact Or.inr ⟨.right (binaryLeafBelow u), by simp,
        congrArg Nat.succ (depth_binaryLeafBelow u),
        (reachable_binaryLeafBelow u).map (embR fun _ ↦ by simp)⟩
    | right w' =>
      let liftR : (perfectBinaryTree d).induce ({w'}ᶜ) →g
          (perfectBinaryTree (d + 1)).induce ({.right w'}ᶜ) :=
        ⟨fun x ↦ ⟨.right x.1, fun h ↦ x.2 (PerfectBinaryTreeVertex.right.inj h)⟩,
          fun hadj ↦ by simpa [induce_adj] using hadj⟩
      rcases binaryAvoidsDeleted u w' (fun h ↦ huw (congrArg _ h)) with
        ⟨_, hreach⟩ | ⟨ℓ, hℓ, hdep, hreach⟩
      · exact Or.inl ⟨by simp, (hreach.map liftR).trans (Adj.reachable (by simp [liftR]))⟩
      · exact Or.inr ⟨.right ℓ, fun h ↦ hℓ (PerfectBinaryTreeVertex.right.inj h),
          congrArg Nat.succ hdep, hreach.map liftR⟩

/-- Every `apexCompleteTernaryTree k` is biconnected. -/
theorem isBiconnected_apexCompleteTernaryTree (k : ℕ) :
    (apexCompleteTernaryTree k).IsBiconnected := by
  have hconn : (apexCompleteTernaryTree k).Connected := by
    refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨none⟩
    have hnone : ∀ z : Option (CompleteTernaryTreeVert k),
        (apexCompleteTernaryTree k).Reachable none z := by
      rintro (_ | v)
      · exact .rfl
      · cases k with
        | zero => cases v; exact Adj.reachable (show IsTernaryLeaf .root from rfl)
        | succ d =>
          let ℓ : CompleteTernaryTreeVert (d + 1) := .branch 0 (binaryLeafBelow .root)
          have hℓ : (apexCompleteTernaryTree (d + 1)).Adj none (some ℓ) := by
            simp [ℓ, isTernaryLeaf_iff, depth_binaryLeafBelow]
          exact (Adj.reachable hℓ).trans
            (((connected_completeTernaryTree (d + 1)).preconnected ℓ v).map
              (completeTernaryTreeEmbApex (d + 1)).toHom)
    exact (hnone x).symm.trans (hnone y)
  refine ⟨hconn, fun z hz ↦ ?_⟩
  rw [hconn.isCutVertex_iff_not_preconnected] at hz
  apply hz
  rcases z with _ | w
  · intro ⟨x, hx⟩ ⟨y, hy⟩
    rcases x with _ | u; · exact (hx rfl).elim
    rcases y with _ | v; · exact (hy rfl).elim
    let f : completeTernaryTree k →g (apexCompleteTernaryTree k).induce ({none}ᶜ) :=
      ⟨fun a ↦ ⟨some a, Option.some_ne_none a⟩, fun h ↦ by simpa [induce_adj] using h⟩
    exact ((connected_completeTernaryTree k).preconnected u v).map f
  · cases k with
    | zero =>
      intro ⟨x, hx⟩ ⟨y, hy⟩; cases w
      rcases x with _ | u
      · rcases y with _ | v; · exact .rfl
        cases v; exact (hy rfl).elim
      · cases u; exact (hx rfl).elim
    | succ d =>
      have hnw : ∀ v : CompleteTernaryTreeVert (d + 1),
          (none : Option _) ∈ ({some v}ᶜ : Set _) := fun v ↦ (Option.some_ne_none v).symm
      have hreach_none : ∀ (x : ({some w}ᶜ : Set (Option (CompleteTernaryTreeVert (d + 1))))),
          ((apexCompleteTernaryTree (d + 1)).induce ({some w}ᶜ)).Reachable ⟨none, hnw w⟩ x := by
        have hbranch_free : ∀ (b : Fin 3) (hb : ∀ u, CompleteTernaryTreeVert.branch b u ≠ w)
            (u : PerfectBinaryTreeVertex d),
            ((apexCompleteTernaryTree (d + 1)).induce ({some w}ᶜ)).Reachable
              ⟨none, hnw w⟩ ⟨some (.branch b u), fun h ↦ hb u (Option.some.inj h)⟩ := by
          intro b hb u
          let f : perfectBinaryTree d →g (apexCompleteTernaryTree (d + 1)).induce ({some w}ᶜ) :=
            ⟨fun x ↦ ⟨some (.branch b x), fun h ↦ hb x (Option.some.inj h)⟩,
              fun hadj ↦ by simp [hadj]⟩
          have hadj_leaf : ((apexCompleteTernaryTree (d + 1)).induce ({some w}ᶜ)).Adj
              ⟨none, hnw w⟩ (f (binaryLeafBelow u)) := by
            simp [f, isTernaryLeaf_iff, depth_binaryLeafBelow]
          exact (Adj.reachable hadj_leaf).trans ((reachable_binaryLeafBelow u).symm.map f)
        have hroot_reach : ∀ (hrw : CompleteTernaryTreeVert.root ≠ w),
            ((apexCompleteTernaryTree (d + 1)).induce ({some w}ᶜ)).Reachable
              ⟨none, hnw w⟩ ⟨some .root, fun h ↦ hrw (Option.some.inj h)⟩ := by
          intro hrw; cases w with
          | root => exact (hrw rfl).elim
          | branch b₀ w₀ =>
            let b₁ : Fin 3 := b₀ + 1
            have hb₁ : b₁ ≠ b₀ := by fin_cases b₀ <;> decide
            have hbr : ∀ u, CompleteTernaryTreeVert.branch b₁ u ≠ .branch b₀ w₀ :=
              fun _ h ↦ hb₁ (CompleteTernaryTreeVert.branch.inj h).1
            exact (hbranch_free b₁ hbr .root).trans (Adj.reachable (by simp))
        rintro ⟨_ | v, hv⟩
        · exact .rfl
        · have hvw : v ≠ w := fun h ↦ hv (congrArg some h)
          cases v with
          | root => exact hroot_reach hvw
          | branch b u =>
            cases w with
            | root => exact hbranch_free b (fun _ h ↦ by cases h) u
            | branch b₀ w₀ =>
              by_cases hbb : b = b₀
              · subst hbb
                let liftB : (perfectBinaryTree d).induce ({w₀}ᶜ) →g
                    (apexCompleteTernaryTree (d + 1)).induce ({some (.branch b w₀)}ᶜ) :=
                  ⟨fun x ↦ ⟨some (.branch b x.1),
                      fun h ↦ x.2 (CompleteTernaryTreeVert.branch.inj (Option.some.inj h)).2⟩,
                    fun hadj ↦ by simpa [induce_adj] using hadj⟩
                rcases binaryAvoidsDeleted u w₀ (fun h ↦ hvw (congrArg _ h)) with
                  ⟨_, hreach⟩ | ⟨ℓ, hℓ, hdep, hreach⟩
                · exact (hroot_reach (by simp)).trans
                    ((Adj.reachable (by simp [liftB])).trans (hreach.symm.map liftB))
                · have hadj_ℓ : ((apexCompleteTernaryTree (d + 1)).induce
                      ({some (.branch b w₀)}ᶜ)).Adj ⟨none, hnw _⟩ (liftB ⟨ℓ, hℓ⟩) := by
                    simp [liftB, isTernaryLeaf_iff, hdep]
                  exact (Adj.reachable hadj_ℓ).trans (hreach.symm.map liftB)
              · exact hbranch_free b (fun _ h ↦ hbb (CompleteTernaryTreeVert.branch.inj h).1) u
      exact fun x y ↦ (hreach_none x).symm.trans (hreach_none y)

/-- Induced-subgraph lower bound
`(k + 1) / 2 ≤ (apexCompleteTernaryTree k).biconnectedPathwidth`. -/
theorem le_biconnectedPathwidth_apexCompleteTernaryTree (k : ℕ) :
    (k + 1) / 2 ≤ (apexCompleteTernaryTree k).biconnectedPathwidth := by
  rw [(isBiconnected_apexCompleteTernaryTree k).biconnectedPathwidth_eq_pathwidth]
  exact (div_two_le_pathwidth_completeTernaryTree k).trans
    (Embedding.isMinor (completeTernaryTreeEmbApex k)).pathwidth_le

/-- `apexCompleteTernaryTree` has unbounded biconnected pathwidth across `k : ℕ`. -/
theorem exists_le_biconnectedPathwidth_apexCompleteTernaryTree (M : ℕ) :
    ∃ k : ℕ, M ≤ (apexCompleteTernaryTree k).biconnectedPathwidth :=
  ⟨2 * M, by have := le_biconnectedPathwidth_apexCompleteTernaryTree (2 * M); omega⟩

private def binaryTopBranch : {d : ℕ} → PerfectBinaryTreeVertex d →
    Set (PerfectBinaryTreeVertex (d + 1))
  | 0, .root => Set.univ
  | _ + 1, .root => {.root}
  | _ + 1, .left u => PerfectBinaryTreeVertex.left '' binaryTopBranch u
  | _ + 1, .right u => PerfectBinaryTreeVertex.right '' binaryTopBranch u

private lemma root_mem_binaryTopBranch_iff :
    ∀ {d : ℕ} {u : PerfectBinaryTreeVertex d}, .root ∈ binaryTopBranch u ↔ u = .root
  | 0, .root | _ + 1, .root | _ + 1, .left _ | _ + 1, .right _ => by simp [binaryTopBranch]

private lemma binaryTopBranch_exists_leaf :
    ∀ {d : ℕ} {u : PerfectBinaryTreeVertex d}, u.depth = d →
      ∃ x ∈ binaryTopBranch u, x.depth = d + 1
  | 0, .root, _ => ⟨.left .root, Set.mem_univ _, rfl⟩
  | _ + 1, .root, h => by simp at h
  | _ + 1, .left _, h => by
    obtain ⟨x, hx, hdx⟩ := binaryTopBranch_exists_leaf (Nat.succ.inj h)
    exact ⟨.left x, ⟨x, hx, rfl⟩, congrArg Nat.succ hdx⟩
  | _ + 1, .right _, h => by
    obtain ⟨x, hx, hdx⟩ := binaryTopBranch_exists_leaf (Nat.succ.inj h)
    exact ⟨.right x, ⟨x, hx, rfl⟩, congrArg Nat.succ hdx⟩

private lemma binaryTopBranch_isMinorModel (d : ℕ) :
    IsMinorModel (perfectBinaryTree d) (perfectBinaryTree (d + 1)) (@binaryTopBranch d) := by
  induction d with
  | zero =>
    refine ⟨fun u ↦ ⟨.root, by cases u; simp [binaryTopBranch]⟩, fun u ↦ ?_,
      fun u₁ u₂ hne ↦ False.elim (hne (Subsingleton.elim u₁ u₂)),
      fun u₁ u₂ hadj ↦ False.elim ((perfectBinaryTree 0).loopless.irrefl _
        (Subsingleton.elim u₁ u₂ ▸ hadj))⟩
    cases u
    exact (induceUnivIso (perfectBinaryTree 1)).connected_iff.mpr (connected_perfectBinaryTree 1)
  | succ m ih =>
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u₁ u₂ hne ↦ ?_, fun {u₁ u₂} hadj ↦ ?_⟩
    · cases u with
      | root => exact ⟨.root, rfl⟩
      | left u => obtain ⟨x, hx⟩ := ih.nonempty u; exact ⟨.left x, x, hx, rfl⟩
      | right u => obtain ⟨x, hx⟩ := ih.nonempty u; exact ⟨.right x, x, hx, rfl⟩
    · cases u with
      | root => exact connected_induce_singleton (perfectBinaryTree (m + 2)) .root
      | left u =>
        exact (embeddingInduceIso (perfectBinaryTreeLeftEmb (m + 1))
          (binaryTopBranch u)).connected_iff.mp (ih.connected u)
      | right u =>
        exact (embeddingInduceIso (perfectBinaryTreeRightEmb (m + 1))
          (binaryTopBranch u)).connected_iff.mp (ih.connected u)
    · dsimp only; rw [Set.disjoint_left]; intro z hz₁ hz₂
      rcases u₁ with _ | u₁ | u₁ <;> rcases u₂ with _ | u₂ | u₂
      · exact hne rfl
      · subst hz₁; rcases hz₂ with ⟨_, _, h⟩; cases h
      · subst hz₁; rcases hz₂ with ⟨_, _, h⟩; cases h
      · subst hz₂; rcases hz₁ with ⟨_, _, h⟩; cases h
      · rcases hz₁ with ⟨a, ha, rfl⟩; rcases hz₂ with ⟨b, hb, heq⟩
        obtain rfl := PerfectBinaryTreeVertex.left.inj heq
        exact Set.disjoint_left.mp (ih.disjoint fun h ↦ hne (congrArg _ h)) ha hb
      · rcases hz₁ with ⟨_, _, rfl⟩; rcases hz₂ with ⟨_, _, h⟩; cases h
      · subst hz₂; rcases hz₁ with ⟨_, _, h⟩; cases h
      · rcases hz₁ with ⟨_, _, rfl⟩; rcases hz₂ with ⟨_, _, h⟩; cases h
      · rcases hz₁ with ⟨a, ha, rfl⟩; rcases hz₂ with ⟨b, hb, heq⟩
        obtain rfl := PerfectBinaryTreeVertex.right.inj heq
        exact Set.disjoint_left.mp (ih.disjoint fun h ↦ hne (congrArg _ h)) ha hb
    · rcases u₁ with _ | u₁ | u₁ <;> rcases u₂ with _ | u₂ | u₂
      · exact False.elim ((perfectBinaryTree (m + 1)).loopless.irrefl _ hadj)
      · obtain rfl : u₂ = .root := by simpa using hadj
        exact ⟨.root, rfl, .left .root, ⟨.root, root_mem_binaryTopBranch_iff.mpr rfl, rfl⟩,
          by simp⟩
      · obtain rfl : u₂ = .root := by simpa using hadj
        exact ⟨.root, rfl, .right .root, ⟨.root, root_mem_binaryTopBranch_iff.mpr rfl, rfl⟩,
          by simp⟩
      · obtain rfl : u₁ = .root := by simpa using hadj
        exact ⟨.left .root, ⟨.root, root_mem_binaryTopBranch_iff.mpr rfl, rfl⟩, .root, rfl,
          by simp⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := ih.exists_adj (by simpa using hadj)
        exact ⟨.left x, ⟨x, hx, rfl⟩, .left y, ⟨y, hy, rfl⟩, by simp [hxy]⟩
      · simp at hadj
      · obtain rfl : u₁ = .root := by simpa using hadj
        exact ⟨.right .root, ⟨.root, root_mem_binaryTopBranch_iff.mpr rfl, rfl⟩, .root, rfl,
          by simp⟩
      · simp at hadj
      · obtain ⟨x, hx, y, hy, hxy⟩ := ih.exists_adj (by simpa using hadj)
        exact ⟨.right x, ⟨x, hx, rfl⟩, .right y, ⟨y, hy, rfl⟩, by simp [hxy]⟩

private lemma isMinor_apexCompleteTernaryTree_succ (k : ℕ) :
    IsMinor (apexCompleteTernaryTree k) (apexCompleteTernaryTree (k + 1)) := by
  cases k with
  | zero =>
    let B : Option (CompleteTernaryTreeVert 0) → Set (Option (CompleteTernaryTreeVert 1))
      | none => {none}
      | some _ => some '' Set.univ
    refine ⟨B, ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (_ | _); exacts [⟨none, rfl⟩, ⟨some .root, .root, trivial, rfl⟩]
    · rintro (_ | _)
      · exact connected_induce_singleton _ none
      · exact (embeddingInduceIso (completeTernaryTreeEmbApex 1) Set.univ).connected_iff.mp
          ((induceUnivIso (completeTernaryTree 1)).connected_iff.mpr
            (connected_completeTernaryTree 1))
    · rintro (_ | _) (_ | _) hne
      · exact False.elim (hne rfl)
      · rw [Set.disjoint_left]; rintro _ rfl ⟨_, _, h⟩; cases h
      · rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ h; cases h
      · exact False.elim (hne (congrArg some (Subsingleton.elim _ _)))
    · rintro (_ | u) (_ | v) hadj
      · cases hadj
      · exact ⟨none, rfl, some (.branch 0 .root), ⟨.branch 0 .root, trivial, rfl⟩,
          by simp [isTernaryLeaf_iff]⟩
      · exact ⟨some (.branch 0 .root), ⟨.branch 0 .root, trivial, rfl⟩, none, rfl,
          by simp [isTernaryLeaf_iff]⟩
      · exact False.elim ((apexCompleteTernaryTree 0).loopless.irrefl _
          (congrArg some (Subsingleton.elim u v) ▸ hadj))
  | succ d =>
    have hBM := binaryTopBranch_isMinorModel d
    let embB : Fin 3 → perfectBinaryTree (d + 1) ↪g apexCompleteTernaryTree (d + 2) :=
      fun b ↦ (completeTernaryTreeBranchEmb (d + 1) b).trans (completeTernaryTreeEmbApex (d + 2))
    let B : Option (CompleteTernaryTreeVert (d + 1)) →
        Set (Option (CompleteTernaryTreeVert (d + 2)))
      | none => {none}
      | some .root => {some .root}
      | some (.branch b u) => embB b '' binaryTopBranch u
    refine ⟨B, ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (_ | _ | ⟨b, u⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some .root, rfl⟩
      · obtain ⟨x, hx⟩ := hBM.nonempty u; exact ⟨embB b x, x, hx, rfl⟩
    · rintro (_ | _ | ⟨b, u⟩)
      · exact connected_induce_singleton _ none
      · exact connected_induce_singleton (apexCompleteTernaryTree (d + 2)) (some .root)
      · exact (embeddingInduceIso (embB b) (binaryTopBranch u)).connected_iff.mp (hBM.connected u)
    · rintro (_ | _ | ⟨b₁, u₁⟩) (_ | _ | ⟨b₂, u₂⟩) hne <;> rw [Set.disjoint_left]
      · exact fun _ _ _ ↦ hne rfl
      · rintro _ rfl h; cases h
      · rintro _ rfl ⟨_, _, h⟩; cases h
      · rintro _ rfl h; cases h
      · exact fun _ _ _ ↦ hne rfl
      · rintro _ rfl ⟨_, _, h⟩; cases Option.some.inj h
      · rintro _ ⟨_, _, rfl⟩ h; cases h
      · rintro _ ⟨_, _, rfl⟩ h; cases Option.some.inj h
      · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
        obtain ⟨rfl, rfl⟩ := CompleteTernaryTreeVert.branch.inj (Option.some.inj heq)
        exact Set.disjoint_left.mp (hBM.disjoint fun h ↦ hne (congrArg _ (congrArg _ h))) hx hy
    · rintro (_ | u) (_ | v) hadj
      · cases hadj
      · cases v with
        | root => simp [isTernaryLeaf_iff] at hadj
        | branch b u =>
          obtain ⟨x, hx, hdx⟩ := binaryTopBranch_exists_leaf (Nat.succ.inj hadj)
          exact ⟨none, rfl, embB b x, ⟨x, hx, rfl⟩, by simp [embB, isTernaryLeaf_iff, hdx]⟩
      · cases u with
        | root => simp [isTernaryLeaf_iff] at hadj
        | branch b u =>
          obtain ⟨x, hx, hdx⟩ := binaryTopBranch_exists_leaf (Nat.succ.inj hadj)
          exact ⟨embB b x, ⟨x, hx, rfl⟩, none, rfl, by simp [embB, isTernaryLeaf_iff, hdx]⟩
      · rcases u with _ | ⟨b₁, u₁⟩ <;> rcases v with _ | ⟨b₂, u₂⟩
        · exact False.elim ((apexCompleteTernaryTree (d + 1)).loopless.irrefl _ hadj)
        · obtain rfl : u₂ = .root := hadj
          exact ⟨some .root, rfl, embB b₂ .root,
            ⟨.root, root_mem_binaryTopBranch_iff.mpr rfl, rfl⟩, by simp [embB]⟩
        · obtain rfl : u₁ = .root := hadj
          exact ⟨embB b₁ .root,
            ⟨.root, root_mem_binaryTopBranch_iff.mpr rfl, rfl⟩, some .root, rfl, by simp [embB]⟩
        · rcases hadj with ⟨rfl, hadj'⟩
          obtain ⟨x, hx, y, hy, hxy⟩ := hBM.exists_adj hadj'
          exact ⟨embB b₁ x, ⟨x, hx, rfl⟩, embB b₁ y, ⟨y, hy, rfl⟩, ⟨rfl, hxy⟩⟩

/-- Minor monotonicity of `apexCompleteTernaryTree` in the height parameter `k ≤ l`. -/
theorem isMinor_apexCompleteTernaryTree_of_le {k l : ℕ} (hkl : k ≤ l) :
    IsMinor (apexCompleteTernaryTree k) (apexCompleteTernaryTree l) := by
  induction hkl with
  | refl => exact IsMinor.refl _
  | @step m _ ih => exact ih.trans (isMinor_apexCompleteTernaryTree_succ m)

@[reducible] private def combDepth : ℕ → ℕ
  | 0 => 1
  | m + 1 => combDepth m + 2

private def combLift : (d : ℕ) → PerfectBinaryTreeVertex d →
    Set (PerfectBinaryTreeVertex (combDepth d))
  | 0, .root => Set.univ
  | m + 1, .root =>
    {.root, .right .root} ∪
      (fun x : PerfectBinaryTreeVertex (combDepth m) ↦ .right (.right x)) '' Set.univ
  | m + 1, .left u =>
    (if u = .root then ({.left .root} : Set _) else ∅) ∪
      (fun x : PerfectBinaryTreeVertex (combDepth m) ↦ .left (.left x)) '' combLift m u
  | m + 1, .right u =>
    (fun x : PerfectBinaryTreeVertex (combDepth m) ↦ .right (.left x)) '' combLift m u

private lemma root_mem_combLift_iff :
    ∀ {d : ℕ} {u : PerfectBinaryTreeVertex d}, .root ∈ combLift d u ↔ u = .root
  | 0, .root => by simp [combLift]
  | _ + 1, .root => by simp [combLift]
  | _ + 1, .left _ => by
    rw [combLift]; split_ifs <;> simp [*]
  | _ + 1, .right _ => by
    simp only [combLift, Set.mem_image, reduceCtorEq, and_false, exists_false]

private lemma combLift_exists_leaf :
    ∀ (d : ℕ) (u : PerfectBinaryTreeVertex d),
      ∃ x ∈ combLift d u, x.depth = combDepth d
  | 0, .root => ⟨.left .root, Set.mem_univ _, rfl⟩
  | m + 1, .root => by
    obtain ⟨x, _, hdx⟩ := combLift_exists_leaf m .root
    exact ⟨.right (.right x), Or.inr ⟨x, Set.mem_univ x, rfl⟩, congrArg (· + 2) hdx⟩
  | m + 1, .left u => by
    obtain ⟨x, hx, hdx⟩ := combLift_exists_leaf m u
    exact ⟨.left (.left x), Or.inr ⟨x, hx, rfl⟩, congrArg (· + 2) hdx⟩
  | m + 1, .right u => by
    obtain ⟨x, hx, hdx⟩ := combLift_exists_leaf m u
    exact ⟨.right (.left x), ⟨x, hx, rfl⟩, congrArg (· + 2) hdx⟩

private lemma connected_insert_of_adj {V : Type*} {G : SimpleGraph V} {S : Set V} {a b : V}
    (hS : (G.induce S).Connected) (hb : b ∈ S) (hab : G.Adj a b) :
    (G.induce (insert a S)).Connected := by
  let f : G.induce S →g G.induce (insert a S) :=
    ⟨fun x ↦ ⟨x.1, Or.inr x.2⟩, fun h ↦ by simpa [induce_adj] using h⟩
  have hreach_b : ∀ z : ↥(insert a S),
      (G.induce (insert a S)).Reachable ⟨b, Or.inr hb⟩ z := by
    rintro ⟨z, rfl | hz⟩
    · exact Adj.reachable (by simp [hab.symm])
    · exact (hS.preconnected ⟨b, hb⟩ ⟨z, hz⟩).map f
  exact @Connected.mk _ _ (fun x y ↦ (hreach_b x).symm.trans (hreach_b y)) ⟨⟨a, Or.inl rfl⟩⟩

private lemma combLift_isMinorModel (d : ℕ) :
    IsMinorModel (perfectBinaryTree d) (perfectBinaryTree (combDepth d)) (combLift d) := by
  induction d with
  | zero =>
    refine ⟨fun u ↦ ⟨.root, by cases u; simp [combLift]⟩, fun u ↦ ?_,
      fun u₁ u₂ hne ↦ False.elim (hne (Subsingleton.elim u₁ u₂)),
      fun u₁ u₂ hadj ↦ False.elim ((perfectBinaryTree 0).loopless.irrefl _
        (Subsingleton.elim u₁ u₂ ▸ hadj))⟩
    cases u
    exact (induceUnivIso (perfectBinaryTree 1)).connected_iff.mpr (connected_perfectBinaryTree 1)
  | succ m ih =>
    let embLL := (perfectBinaryTreeLeftEmb (combDepth m)).trans
      (perfectBinaryTreeLeftEmb (combDepth m + 1))
    let embRL := (perfectBinaryTreeLeftEmb (combDepth m)).trans
      (perfectBinaryTreeRightEmb (combDepth m + 1))
    let embRR := (perfectBinaryTreeRightEmb (combDepth m)).trans
      (perfectBinaryTreeRightEmb (combDepth m + 1))
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u₁ u₂ hne ↦ ?_, fun {u₁ u₂} hadj ↦ ?_⟩
    · cases u with
      | root => exact ⟨.root, Or.inl (Or.inl rfl)⟩
      | left u => obtain ⟨x, hx⟩ := ih.nonempty u; exact ⟨.left (.left x), Or.inr ⟨x, hx, rfl⟩⟩
      | right u => obtain ⟨x, hx⟩ := ih.nonempty u; exact ⟨.right (.left x), ⟨x, hx, rfl⟩⟩
    · cases u with
      | root =>
        have hRR : ((perfectBinaryTree (combDepth (m + 1))).induce
            (embRR '' Set.univ)).Connected :=
          (embeddingInduceIso embRR Set.univ).connected_iff.mp
            ((induceUnivIso _).connected_iff.mpr (connected_perfectBinaryTree (combDepth m)))
        have h1 : ((perfectBinaryTree (combDepth (m + 1))).induce
            (insert (.right .root) (embRR '' Set.univ))).Connected :=
          connected_insert_of_adj hRR ⟨.root, trivial, rfl⟩
            (by change (perfectBinaryTree _).Adj (.right .root) (.right (.right .root)); simp)
        have h2 : ((perfectBinaryTree (combDepth (m + 1))).induce
            (insert .root (insert (.right .root) (embRR '' Set.univ)))).Connected :=
          connected_insert_of_adj h1 (Or.inl rfl) (by simp)
        have hset : insert .root (insert (.right .root) (embRR '' Set.univ)) =
            combLift (m + 1) .root := by
          ext z; simp [combLift, embRR]; tauto
        exact (induceCongrIso hset).connected_iff.mp h2
      | left u =>
        have hLL : ((perfectBinaryTree (combDepth (m + 1))).induce
            (embLL '' combLift m u)).Connected :=
          (embeddingInduceIso embLL (combLift m u)).connected_iff.mp (ih.connected u)
        by_cases hu : u = .root
        · subst hu
          have h1 : ((perfectBinaryTree (combDepth (m + 1))).induce
              (insert (.left .root) (embLL '' combLift m .root))).Connected :=
            connected_insert_of_adj hLL ⟨.root, root_mem_combLift_iff.mpr rfl, rfl⟩
              (by change (perfectBinaryTree _).Adj (.left .root) (.left (.left .root)); simp)
          have hset : insert (.left .root) (embLL '' combLift m .root) =
              combLift (m + 1) (.left .root) := by
            ext z; simp [combLift, embLL]
          exact (induceCongrIso hset).connected_iff.mp h1
        · have hset : embLL '' combLift m u = combLift (m + 1) (.left u) := by
            ext z; simp [combLift, hu, embLL]
          exact (induceCongrIso hset).connected_iff.mp hLL
      | right u =>
        exact (embeddingInduceIso embRL (combLift m u)).connected_iff.mp (ih.connected u)
    · dsimp only; rw [Set.disjoint_left]; intro z hz₁ hz₂
      rcases u₁ with _ | u₁ | u₁ <;> rcases u₂ with _ | u₂ | u₂
      · exact hne rfl
      · rcases hz₁ with (rfl | rfl) | ⟨_, _, rfl⟩ <;>
          rcases hz₂ with h | ⟨_, _, h⟩ <;> (try split_ifs at h) <;> cases h
      · rcases hz₁ with (rfl | rfl) | ⟨_, _, rfl⟩ <;> rcases hz₂ with ⟨_, _, h⟩ <;> cases h
      · rcases hz₂ with (rfl | rfl) | ⟨_, _, rfl⟩ <;>
          rcases hz₁ with h | ⟨_, _, h⟩ <;> (try split_ifs at h) <;> cases h
      · have hne' : u₁ ≠ u₂ := fun h ↦ hne (congrArg _ h)
        rcases hz₁ with h₁ | ⟨a, ha, rfl⟩ <;> rcases hz₂ with h₂ | ⟨b, hb, heq⟩
        · by_cases hr₁ : u₁ = .root <;> by_cases hr₂ : u₂ = .root <;>
            simp [hr₁, hr₂] at h₁ h₂
          exact hne' (hr₁.trans hr₂.symm)
        · by_cases hr₁ : u₁ = .root <;>
            simp only [hr₁, ↓reduceIte, Set.mem_singleton_iff, Set.mem_empty_iff_false] at h₁
          subst h₁; cases heq
        · by_cases hr₂ : u₂ = .root <;> simp [hr₂] at h₂
        · obtain rfl := PerfectBinaryTreeVertex.left.inj (PerfectBinaryTreeVertex.left.inj heq)
          exact Set.disjoint_left.mp (ih.disjoint hne') ha hb
      · rcases hz₁ with h | ⟨_, _, rfl⟩ <;> rcases hz₂ with ⟨_, _, h₂⟩
        · by_cases hr : u₁ = .root <;>
            simp only [hr, ↓reduceIte, Set.mem_singleton_iff, Set.mem_empty_iff_false] at h
          subst h; cases h₂
        · cases h₂
      · rcases hz₂ with (rfl | rfl) | ⟨_, _, rfl⟩ <;> rcases hz₁ with ⟨_, _, h⟩ <;> cases h
      · rcases hz₂ with h | ⟨_, _, rfl⟩ <;> rcases hz₁ with ⟨_, _, h₁⟩
        · by_cases hr : u₂ = .root <;>
            simp only [hr, ↓reduceIte, Set.mem_singleton_iff, Set.mem_empty_iff_false] at h
          subst h; cases h₁
        · cases h₁
      · rcases hz₁ with ⟨a, ha, rfl⟩; rcases hz₂ with ⟨b, hb, heq⟩
        obtain rfl := PerfectBinaryTreeVertex.left.inj (PerfectBinaryTreeVertex.right.inj heq)
        exact Set.disjoint_left.mp (ih.disjoint fun h ↦ hne (congrArg _ h)) ha hb
    · rcases u₁ with _ | u₁ | u₁ <;> rcases u₂ with _ | u₂ | u₂
      · exact False.elim ((perfectBinaryTree (m + 1)).loopless.irrefl _ hadj)
      · obtain rfl : u₂ = .root := by simpa using hadj
        exact ⟨.root, Or.inl (Or.inl rfl), .left .root, Or.inl (by simp), by simp⟩
      · obtain rfl : u₂ = .root := by simpa using hadj
        exact ⟨.right .root, Or.inl (Or.inr rfl), .right (.left .root),
          ⟨.root, root_mem_combLift_iff.mpr rfl, rfl⟩, by simp⟩
      · obtain rfl : u₁ = .root := by simpa using hadj
        exact ⟨.left .root, Or.inl (by simp), .root, Or.inl (Or.inl rfl), by simp⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := ih.exists_adj (by simpa using hadj)
        exact ⟨.left (.left x), Or.inr ⟨x, hx, rfl⟩, .left (.left y), Or.inr ⟨y, hy, rfl⟩,
          by simp [hxy]⟩
      · simp at hadj
      · obtain rfl : u₁ = .root := by simpa using hadj
        exact ⟨.right (.left .root), ⟨.root, root_mem_combLift_iff.mpr rfl, rfl⟩,
          .right .root, Or.inl (Or.inr rfl), by simp⟩
      · simp at hadj
      · obtain ⟨x, hx, y, hy, hxy⟩ := ih.exists_adj (by simpa using hadj)
        exact ⟨.right (.left x), ⟨x, hx, rfl⟩, .right (.left y), ⟨y, hy, rfl⟩, by simp [hxy]⟩

/-- **Apex-forest minor omnivore**: a finite simple graph `G` is an apex forest if and only if it
is a minor of `apexCompleteTernaryTree k` for some `k : ℕ`. -/
theorem isApexForest_iff_exists_isMinor_apexCompleteTernaryTree {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsApexForest ↔ ∃ k : ℕ, IsMinor G (apexCompleteTernaryTree k) := by
  classical
  refine ⟨fun hG ↦ ?_, fun ⟨k, hmin⟩ ↦
    IsApexForest.of_isMinor hmin (isApexForest_apexCompleteTernaryTree k)⟩
  by_cases hne : Nonempty V
  · obtain ⟨v₀, hv₀⟩ := isApexForest_iff_exists.mp hG
    let m := Nat.card ({v₀}ᶜ : Set V)
    obtain ⟨B₀, hB₀⟩ := (isMinor_iff _ _).mp (isMinor_perfectBinaryTree_of_isAcyclic hv₀)
    have hCM := combLift_isMinorModel m
    let k := combDepth m + 1
    let emb0 : perfectBinaryTree (combDepth m) ↪g apexCompleteTernaryTree k :=
      (completeTernaryTreeBranchEmb (combDepth m) 0).trans (completeTernaryTreeEmbApex k)
    let B : V → Set (Option (CompleteTernaryTreeVert k)) := fun v ↦
      if hv : v = v₀ then {none}
      else emb0 '' (⋃ u ∈ B₀ ⟨v, hv⟩, combLift m u)
    refine ⟨k, B, ⟨fun v ↦ ?_, fun v ↦ ?_, fun v₁ v₂ hne' ↦ ?_, fun {v₁ v₂} hadj ↦ ?_⟩⟩
    · by_cases hv : v = v₀ <;> simp only [B, hv, ↓reduceDIte]
      · exact ⟨none, rfl⟩
      · obtain ⟨u, hu⟩ := hB₀.nonempty ⟨v, hv⟩
        obtain ⟨x, hx⟩ := hCM.nonempty u
        exact ⟨emb0 x, x, Set.mem_biUnion hu hx, rfl⟩
    · by_cases hv : v = v₀
      · exact (induceCongrIso (by simp [B, hv])).connected_iff.mpr
          (connected_induce_singleton _ none)
      · exact (induceCongrIso (by simp only [B, hv, ↓reduceDIte]; rfl)).connected_iff.mpr
          ((embeddingInduceIso emb0 _).connected_iff.mp
            (hCM.connected_biUnion (hB₀.connected ⟨v, hv⟩)))
    · dsimp only [B]; rw [Set.disjoint_left]; intro z hz₁ hz₂
      by_cases h₁ : v₁ = v₀ <;> by_cases h₂ : v₂ = v₀ <;>
        simp only [h₁, h₂, ↓reduceDIte] at hz₁ hz₂
      · exact hne' (h₁.trans h₂.symm)
      · subst hz₁; rcases hz₂ with ⟨_, _, h⟩; cases h
      · subst hz₂; rcases hz₁ with ⟨_, _, h⟩; cases h
      · rcases hz₁ with ⟨x, hx, rfl⟩; rcases hz₂ with ⟨y, hy, heq⟩
        obtain rfl := emb0.injective heq
        rcases Set.mem_iUnion₂.mp hx with ⟨u₁, hu₁, hxu₁⟩
        rcases Set.mem_iUnion₂.mp hy with ⟨u₂, hu₂, hxu₂⟩
        obtain rfl : u₁ = u₂ := by
          by_contra hune; exact Set.disjoint_left.mp (hCM.disjoint hune) hxu₁ hxu₂
        exact Set.disjoint_left.mp (hB₀.disjoint (Subtype.coe_ne_coe.mp hne')) hu₁ hu₂
    · by_cases h₁ : v₁ = v₀
      · subst h₁; have h₂ : v₂ ≠ v₁ := hadj.ne.symm
        obtain ⟨u, hu⟩ := hB₀.nonempty ⟨v₂, h₂⟩
        obtain ⟨x, hx, hdx⟩ := combLift_exists_leaf m u
        exact ⟨none, by simp [B], emb0 x, by simp only [B, h₂, ↓reduceDIte]; exact
          ⟨x, Set.mem_biUnion hu hx, rfl⟩, by simp [emb0, isTernaryLeaf_iff, hdx, k]⟩
      · by_cases h₂ : v₂ = v₀
        · subst h₂
          obtain ⟨u, hu⟩ := hB₀.nonempty ⟨v₁, h₁⟩
          obtain ⟨x, hx, hdx⟩ := combLift_exists_leaf m u
          exact ⟨emb0 x, by simp only [B, h₁, ↓reduceDIte]; exact
            ⟨x, Set.mem_biUnion hu hx, rfl⟩, none, by simp [B],
            by simp [emb0, isTernaryLeaf_iff, hdx, k]⟩
        · obtain ⟨u₁, hu₁, u₂, hu₂, hu_adj⟩ :=
            hB₀.exists_adj (show (G.induce ({v₀}ᶜ)).Adj ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ from hadj)
          obtain ⟨x, hx, y, hy, hxy⟩ := hCM.exists_adj hu_adj
          exact ⟨emb0 x, by simp only [B, h₁, ↓reduceDIte]; exact
            ⟨x, Set.mem_biUnion hu₁ hx, rfl⟩, emb0 y,
            by simp only [B, h₂, ↓reduceDIte]; exact ⟨y, Set.mem_biUnion hu₂ hy, rfl⟩,
            emb0.map_rel_iff.mpr hxy⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    exact ⟨0, isEmptyElim, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u,
      fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩

end ApexCompleteTernaryTree

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- At height `1`, `apexCompleteTernaryTree 1` is isomorphic to $K_{2,3}$
(`completeBipartiteGraph (Fin 2) (Fin 3)`). -/
def apexCompleteTernaryTreeOneIso :
    apexCompleteTernaryTree 1 ≃g completeBipartiteGraph (Fin 2) (Fin 3) where
  toFun
    | none => .inl 1
    | some .root => .inl 0
    | some (.branch b .root) => .inr b
  invFun
    | .inl 0 => some .root
    | .inl 1 => none
    | .inr b => some (.branch b .root)
  left_inv
    | none => rfl
    | some .root => rfl
    | some (.branch _ .root) => rfl
  right_inv
    | .inl 0 => rfl
    | .inl 1 => rfl
    | .inr _ => rfl
  map_rel_iff' := @fun x y ↦ by
    rcases x with _ | _ | ⟨b₁, ⟨⟩⟩ <;> rcases y with _ | _ | ⟨b₂, ⟨⟩⟩ <;>
      simp [isTernaryLeaf_iff, completeBipartiteGraph]

/-- Strict separation `biconnectedPathwidth < pathwidth` on `completeTernaryTree 3`:
`(completeTernaryTree 3).biconnectedPathwidth ≤ 1 < 2 ≤ (completeTernaryTree 3).pathwidth`. -/
theorem biconnectedPathwidth_lt_pathwidth_completeTernaryTree_three :
    (completeTernaryTree 3).biconnectedPathwidth < (completeTernaryTree 3).pathwidth := by
  have h1 := biconnectedPathwidth_completeTernaryTree_le_one 3
  have h2 := div_two_le_pathwidth_completeTernaryTree 3
  omega

end Witnesses

end SimpleGraph

