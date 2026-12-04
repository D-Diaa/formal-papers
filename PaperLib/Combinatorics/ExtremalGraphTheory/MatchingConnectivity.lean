/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Matching Extension and Vertex Connectivity

We prove Plummer's matching-extension connectivity theorem unconditionally under standard Lean
axioms: if `G` is a finite connected graph on at least `2 * k` vertices such that every edge lies
in a `1`-factor (perfect matching) and every matching of size `k - 1` extends to a `1`-factor, then
`G` is `k`-vertex-connected (`G.IsVertexConnected k`). In particular, every connected graph on at
least `4` vertices in which every edge lies in a `1`-factor is `2`-vertex-connected.

The proof examines a minimum vertex cut `S` of size `< k` splitting `Sᶜ` into nonempty disjoint
parts `C` and `R` with no edges between them. Picking an edge from `C` to `S` and a `1`-factor `F`
containing it, alternating reachability via `F`-alternating chains from `C` into `R` is ruled out
by a parity argument: any near-perfect matching uncovering one vertex in `C` and one in `R`
induces a matching of size `k - 1` covering all of `S`, whose extension to a `1`-factor would
violate the parity of `|C|`. A minimum-cut neighborhood argument then forces `F` to match every
vertex of `R` (and symmetrically every vertex of `C`) into `S`, yielding `|Sᶜ| ≤ |S|` and
contradicting `|V| ≥ 2 * k > 2 * |S|`.

## Main results

- `PaperLib.SimpleGraph.isVertexConnected_of_matching_extends_isPerfectMatching`: if `G` is
  connected on a finite vertex type with `2 * k ≤ Fintype.card V`, every edge lies in a perfect
  matching, and every matching of `k - 1` edges extends to a perfect matching, then
  `G.IsVertexConnected k`.
- `PaperLib.SimpleGraph.isVertexConnected_two_of_forall_edge_mem_isPerfectMatching`: specialization
  to `k = 2`: a connected finite graph on at least `4` vertices in which every edge lies in a
  perfect matching is `2`-vertex-connected.

## References

- M. D. Plummer, *On $n$-extendable graphs*, Discrete Math. **31** (1980), no. 2, 201–210.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  Chapter III, ISBN 978-0-387-98488-9.

## Tags

matching extension, perfect matching, vertex connectivity, Plummer theorem
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Matching mates and subgraph cardinality helpers -/

private noncomputable def matchingMate {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (v : V) : V :=
  @dite _ (v ∈ M.verts) (Classical.propDecidable _)
    (fun hv ↦ Classical.choose (hM hv)) (fun _ ↦ v)

private lemma matchingMate_spec {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    M.Adj v (matchingMate hM v) ∧ ∀ w, M.Adj v w → w = matchingMate hM v := by
  simp only [matchingMate, hv, ↓reduceDIte]
  exact Classical.choose_spec (hM hv)

private lemma matchingMate_adj {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    M.Adj v (matchingMate hM v) :=
  (matchingMate_spec hM hv).1

private lemma matchingMate_eq_of_adj {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v w : V} (h : M.Adj v w) : w = matchingMate hM v :=
  (matchingMate_spec hM (M.edge_vert h)).2 w h

private lemma matchingMate_mem {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) : matchingMate hM v ∈ M.verts :=
  M.edge_vert (matchingMate_adj hM hv).symm

private lemma matchingMate_ne {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) : matchingMate hM v ≠ v := by
  intro h
  have hadj : M.Adj v (matchingMate hM v) := matchingMate_adj hM hv
  rw [h] at hadj
  exact M.loopless.irrefl v hadj

private lemma matchingMate_involutive {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    matchingMate hM (matchingMate hM v) = v :=
  (matchingMate_eq_of_adj hM (matchingMate_adj hM hv).symm).symm

private lemma matching_two_mul_edgeSet_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.edgeSet.ncard = M.verts.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype M.verts := Fintype.ofFinite M.verts
  have hdeg (v : M.verts) [Fintype (M.coe.neighborSet v)] : M.coe.degree v = 1 := by
    refine degree_eq_one_iff_existsUnique_adj.mpr ?_
    obtain ⟨w, hw, huniq⟩ := hM v.2
    exact ⟨⟨w, M.edge_vert hw.symm⟩, hw, fun y hy ↦ Subtype.ext (huniq y.1 hy)⟩
  have hsum : Fintype.card M.verts = 2 * M.coe.edgeFinset.card := by
    have h := M.coe.sum_degrees_eq_twice_card_edges
    have h_sum_deg :
        (∑ v : M.verts, @SimpleGraph.degree _ M.coe v (Subtype.fintype _)) =
          Fintype.card M.verts := by
      calc (∑ v : M.verts, @SimpleGraph.degree _ M.coe v (Subtype.fintype _))
          = ∑ _v : M.verts, 1 := Finset.sum_congr rfl fun v _ ↦ @hdeg v (Subtype.fintype _)
        _ = Fintype.card M.verts := by simp
    exact h_sum_deg.symm.trans h
  have h_edge : M.edgeSet.ncard = M.coe.edgeFinset.card := by
    rw [← M.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← M.coe.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h_edge, ← hsum, Set.ncard_eq_toFinset_card' M.verts, Set.toFinset_card]

private lemma even_ncard_of_closed_matchingMate {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {U : Set V} (hUM : U ⊆ M.verts)
    (hclosed : ∀ u ∈ U, matchingMate hM u ∈ U) : Even U.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (M.induce U).verts := Fintype.ofFinite _
  have hind : (M.induce U).IsMatching := by
    intro u hu
    refine ⟨matchingMate hM u, ⟨hu, hclosed u hu, matchingMate_adj hM (hUM hu)⟩, ?_⟩
    intro w hw
    exact matchingMate_eq_of_adj hM hw.2.2
  simpa [Set.ncard_eq_toFinset_card'] using hind.even_card

/-! ### Cut-neighborhood lemma and near-perfect matching parity obstruction -/

private lemma walk_exists_step_out {W : Type*} {H : SimpleGraph W} (P : Set W) {u v : W}
    (w : H.Walk u v) (hu : u ∈ P) (hv : v ∉ P) :
    ∃ a ∈ P, ∃ b ∉ P, H.Adj a b := by
  induction w with
  | nil => exact absurd hu hv
  | @cons x y z hxy rest ih =>
    by_cases hy : y ∈ P
    · exact ih hy hv
    · exact ⟨x, hu, y, hy, hxy⟩

private lemma min_cut_nhd {V : Type*} [Finite V] {G : SimpleGraph V} {S X Y' : Set V}
    (hmin : ∀ S' : Set V, S'.ncard < S.ncard → (G.induce S'ᶜ).Connected)
    (h_part : Sᶜ = X ∪ Y') (h_disj : Disjoint X Y') (hY'_ne : Y'.Nonempty)
    (h_no_edge : ∀ x ∈ X, ∀ y ∈ Y', ¬G.Adj x y)
    {A : Set V} (hA : A ⊆ S)
    (h_lt : {x ∈ X | ∃ a ∈ A, G.Adj a x}.ncard < A.ncard) :
    {x ∈ X | ∃ a ∈ A, G.Adj a x} = X := by
  set N := {x ∈ X | ∃ a ∈ A, G.Adj a x}
  have hN_sub : N ⊆ X := fun _ hx ↦ hx.1
  have hX_sub : X ⊆ Sᶜ := fun _ hx ↦ by rw [h_part]; exact Or.inl hx
  have hN_disj_S : Disjoint (S \ A) N := by
    rw [Set.disjoint_iff]
    rintro v ⟨⟨hvS, _⟩, hvN⟩
    exact hX_sub (hN_sub hvN) hvS
  -- Step 1: Replacing `A ⊆ S` with its `X`-neighborhood `N` strictly shrinks the cut `S`.
  set S' := (S \ A) ∪ N
  have hS'_ncard : S'.ncard < S.ncard := by
    have h_union : S'.ncard = (S \ A).ncard + N.ncard :=
      Set.ncard_union_eq hN_disj_S (Set.toFinite _) (Set.toFinite _)
    have h_sdiff : (S \ A).ncard + A.ncard = S.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hA (Set.toFinite S)
    omega
  have hconn : (G.induce S'ᶜ).Connected := hmin S' hS'_ncard
  -- Step 2: By minimality of `S`, a path from any `x₁ ∈ X \ N` to `y₁ ∈ Y'` must leave `X \ N`
  -- through an edge impossible under the cut decomposition.
  refine Set.Subset.antisymm hN_sub fun x₁ hx₁ ↦ ?_
  by_contra hx₁_not_N
  obtain ⟨y₁, hy₁⟩ := hY'_ne
  have hx₁_S'c : x₁ ∈ S'ᶜ := by
    rintro (⟨hx₁S, _⟩ | hx₁N)
    · exact hX_sub hx₁ hx₁S
    · exact hx₁_not_N hx₁N
  have hy₁_S'c : y₁ ∈ S'ᶜ := by
    rintro (⟨hy₁S, _⟩ | hy₁N)
    · have : y₁ ∈ Sᶜ := by rw [h_part]; exact Or.inr hy₁
      exact this hy₁S
    · exact Set.disjoint_left.mp h_disj (hN_sub hy₁N) hy₁
  obtain ⟨w⟩ := hconn.preconnected ⟨x₁, hx₁_S'c⟩ ⟨y₁, hy₁_S'c⟩
  let P : Set (S'ᶜ : Set V) := {z | (z : V) ∈ X \ N}
  have huP : (⟨x₁, hx₁_S'c⟩ : (S'ᶜ : Set V)) ∈ P := ⟨hx₁, hx₁_not_N⟩
  have hvP : (⟨y₁, hy₁_S'c⟩ : (S'ᶜ : Set V)) ∉ P := fun h ↦
    Set.disjoint_left.mp h_disj h.1 hy₁
  obtain ⟨a, haP, b, hbP, hab⟩ := walk_exists_step_out P w huP hvP
  have habG : G.Adj a.1 b.1 := hab
  have haX : a.1 ∈ X := haP.1
  have ha_not_N : a.1 ∉ N := haP.2
  by_cases hbS : b.1 ∈ S
  · have hbA : b.1 ∈ A := by
      by_contra hb_not_A
      exact b.2 (Or.inl ⟨hbS, hb_not_A⟩)
    exact ha_not_N ⟨haX, b.1, hbA, habG.symm⟩
  · have hbSc : b.1 ∈ Sᶜ := hbS
    rw [h_part] at hbSc
    rcases hbSc with hbX | hbY'
    · have hbN : b.1 ∈ N := by
        by_contra hb_not_N
        exact hbP ⟨hbX, hb_not_N⟩
      exact b.2 (Or.inr hbN)
    · exact h_no_edge a.1 haX b.1 hbY' habG

private lemma matching_parity_contradiction {V : Type*} [Finite V] {G : SimpleGraph V}
    {S X Y' : Set V} (h_part : Sᶜ = X ∪ Y') (h_disj : Disjoint X Y')
    (h_no_edge : ∀ x ∈ X, ∀ y ∈ Y', ¬G.Adj x y)
    {M_star F : G.Subgraph} (hM_star : M_star.IsMatching) (hF : F.IsPerfectMatching)
    {x_star y_star : V} (hx_star : x_star ∈ X) (hy_star : y_star ∈ Y')
    (h_verts : M_star.verts = {x_star, y_star}ᶜ) (hS_sub_verts : S ⊆ M_star.verts)
    (h_agree : ∀ s ∈ S, matchingMate hM_star s = matchingMate hF.1 s) : False := by
  let μ := matchingMate hM_star
  let ϕ := matchingMate hF.1
  have h_agree' : ∀ s ∈ S, μ s = ϕ s := h_agree
  have hμ_inv : ∀ v ∈ M_star.verts, μ (μ v) = v := fun v hv ↦ matchingMate_involutive hM_star hv
  have hF_mem : ∀ v : V, v ∈ F.verts := fun v ↦ hF.2 v
  have hϕ_inv : ∀ v : V, ϕ (ϕ v) = v := fun v ↦ matchingMate_involutive hF.1 (hF_mem v)
  -- Step 1: Partition the internal matched vertices of `X` under `F` (`X_F`) and `M_star` (`X_M`),
  -- both of which have even cardinality.
  let X_F : Set V := {x ∈ X | ϕ x ∈ X}
  let X_M : Set V := {x ∈ X \ {x_star} | μ x ∈ X \ {x_star}}
  let B : Set V := {x ∈ X | ϕ x ∈ S}
  have hEvenF : Even X_F.ncard :=
    even_ncard_of_closed_matchingMate hF.1 (fun _ _ ↦ hF_mem _) fun x hx ↦
      ⟨hx.2, by rw [hϕ_inv x]; exact hx.1⟩
  have hX_diff_sub : X \ {x_star} ⊆ M_star.verts := by
    intro x ⟨hxX, hxne⟩
    rw [h_verts]
    rintro (h | h)
    · exact hxne h
    · exact Set.disjoint_left.mp h_disj hxX (h ▸ hy_star)
  have hEvenM : Even X_M.ncard :=
    even_ncard_of_closed_matchingMate hM_star (fun _ hx ↦ hX_diff_sub hx.1) fun x hx ↦
      ⟨hx.2, by rw [hμ_inv x (hX_diff_sub hx.1)]; exact hx.1⟩
  -- Step 2: Since `F` and `M_star` share all edges incident to `S`, both leave the exact same
  -- subset `B ⊆ X` matched into `S`.
  have hXF_union : X_F ∪ B = X := by
    ext x
    simp only [X_F, B, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hxX
      by_cases hϕS : ϕ x ∈ S
      · exact Or.inr ⟨hxX, hϕS⟩
      · have hϕSc : ϕ x ∈ Sᶜ := hϕS
        rw [h_part] at hϕSc
        rcases hϕSc with hϕX | hϕY'
        · exact Or.inl ⟨hxX, hϕX⟩
        · exact absurd (F.adj_sub (matchingMate_adj hF.1 (hF_mem x)))
            (h_no_edge x hxX (ϕ x) hϕY')
  have hXF_disj : Disjoint X_F B := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨_, hϕX⟩, ⟨_, hϕS⟩⟩
    have : ϕ x ∈ Sᶜ := by rw [h_part]; exact Or.inl hϕX
    exact this hϕS
  have hx_star_not_B : x_star ∉ B := by
    rintro ⟨_, hs⟩
    set s := ϕ x_star
    have hx_eq : x_star = μ s := by
      have : ϕ s = x_star := hϕ_inv x_star
      rw [h_agree' s hs, this]
    have hμ_mem : μ s ∈ M_star.verts := matchingMate_mem hM_star (hS_sub_verts hs)
    rw [← hx_eq, h_verts] at hμ_mem
    exact hμ_mem (Or.inl rfl)
  have hXM_union : X_M ∪ B = X \ {x_star} := by
    ext x
    simp only [X_M, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hxX, hϕS⟩)
      · exact hx
      · refine ⟨hxX, fun h ↦ ?_⟩
        rw [h] at hxX hϕS
        exact hx_star_not_B ⟨hxX, hϕS⟩
    · rintro ⟨hxX, hxne⟩
      have hx_mem : x ∈ M_star.verts := hX_diff_sub ⟨hxX, hxne⟩
      by_cases hμS : μ x ∈ S
      · have hϕ_eq : ϕ (μ x) = x := by
          rw [← h_agree' (μ x) hμS]
          exact hμ_inv x hx_mem
        have hϕμ : ϕ x = μ x := by
          have h1 := congrArg ϕ hϕ_eq
          rw [hϕ_inv (μ x)] at h1
          exact h1.symm
        rw [← hϕμ] at hμS
        exact Or.inr ⟨hxX, hμS⟩
      · have hμSc : μ x ∈ Sᶜ := hμS
        rw [h_part] at hμSc
        rcases hμSc with hμX | hμY'
        · have hμ_mem : μ x ∈ M_star.verts := matchingMate_mem hM_star hx_mem
          rw [h_verts] at hμ_mem
          have hμ_ne_xstar : μ x ≠ x_star := fun h ↦ hμ_mem (Or.inl h)
          exact Or.inl ⟨⟨hxX, hxne⟩, ⟨hμX, hμ_ne_xstar⟩⟩
        · exact absurd (M_star.adj_sub (matchingMate_adj hM_star hx_mem))
            (h_no_edge x hxX (μ x) hμY')
  have hXM_disj : Disjoint X_M B := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨_, hμX, _⟩, ⟨_, hϕS⟩⟩
    have hμ_inv_eq : μ (ϕ x) = x := by
      rw [h_agree' (ϕ x) hϕS]
      exact hϕ_inv x
    have hμx_eq : μ x = ϕ x := by
      have h1 := congrArg μ hμ_inv_eq
      rw [hμ_inv (ϕ x) (hS_sub_verts hϕS)] at h1
      exact h1.symm
    have : μ x ∈ Sᶜ := by rw [h_part]; exact Or.inl hμX
    rw [hμx_eq] at this
    exact this hϕS
  -- Step 3: Comparing `|X| = |X_F| + |B|` and `|X| - 1 = |X_M| + |B|` yields a parity
  -- contradiction.
  have h_ncard_X : X.ncard = X_F.ncard + B.ncard := by
    rw [← hXF_union]
    exact Set.ncard_union_eq hXF_disj (Set.toFinite _) (Set.toFinite _)
  have h_ncard_Xdiff : (X \ {x_star}).ncard = X_M.ncard + B.ncard := by
    rw [← hXM_union]
    exact Set.ncard_union_eq hXM_disj (Set.toFinite _) (Set.toFinite _)
  have h_diff_one : (X \ {x_star}).ncard + 1 = X.ncard :=
    Set.ncard_sdiff_singleton_add_one hx_star (Set.toFinite X)
  obtain ⟨a, ha⟩ := hEvenF
  obtain ⟨b, hb⟩ := hEvenM
  omega

private lemma no_near_perfect_matching {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h_card : 2 * k ≤ Fintype.card V)
    (h_match_ext : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard = k - 1 →
      ∃ F : G.Subgraph, F.IsPerfectMatching ∧ M ≤ F)
    {S X Y' : Set V}
    (h_part : Sᶜ = X ∪ Y') (h_disj : Disjoint X Y') (hS_le : S.ncard ≤ k - 1)
    (h_no_edge : ∀ x ∈ X, ∀ y ∈ Y', ¬G.Adj x y)
    {M_star : G.Subgraph} (hM_star : M_star.IsMatching)
    {x_star y_star : V} (hx_star : x_star ∈ X) (hy_star : y_star ∈ Y')
    (h_verts : M_star.verts = {x_star, y_star}ᶜ) : False := by
  -- Step 1: Count the edges of `M_star` to verify `k - 1 ≤ M_star.edgeSet.ncard`.
  have hxy_ne : x_star ≠ y_star := fun h ↦
    Set.disjoint_left.mp h_disj hx_star (h ▸ hy_star)
  have hpair_ncard : ({x_star, y_star} : Set V).ncard = 2 := Set.ncard_pair hxy_ne
  have hverts_ncard : M_star.verts.ncard + 2 = Fintype.card V := by
    have h_univ : (Set.univ \ ({x_star, y_star} : Set V)).ncard +
        ({x_star, y_star} : Set V).ncard = Set.univ.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ _) Set.finite_univ
    have h_compl : (Set.univ \ ({x_star, y_star} : Set V)) = ({x_star, y_star}ᶜ : Set V) := by
      ext v
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
        true_and, Set.mem_compl_iff]
    rw [h_compl, hpair_ncard, Set.ncard_univ, Nat.card_eq_fintype_card] at h_univ
    rw [h_verts]
    exact h_univ
  have h_two_mul : 2 * M_star.edgeSet.ncard = M_star.verts.ncard :=
    matching_two_mul_edgeSet_ncard hM_star
  have h_edge_ge : k - 1 ≤ M_star.edgeSet.ncard := by omega
  -- Step 2: Extract the edges `E_S` of `M_star` incident to `S`, pad to `E_M` of size `k - 1`,
  -- and extend the resulting `(k - 1)`-edge matching `M` to a perfect matching `F`.
  let μ := matchingMate hM_star
  have hS_sub_verts : S ⊆ M_star.verts := by
    intro s hs
    rw [h_verts]
    rintro (h | h)
    · rw [h] at hs
      exact (by rw [h_part]; exact Or.inl hx_star : x_star ∈ Sᶜ) hs
    · rw [h] at hs
      exact (by rw [h_part]; exact Or.inr hy_star : y_star ∈ Sᶜ) hs
  let E_S : Set (Sym2 V) := (fun s ↦ s(s, μ s)) '' S
  have hES_sub : E_S ⊆ M_star.edgeSet := by
    rintro _ ⟨s, hs, rfl⟩
    exact matchingMate_adj hM_star (hS_sub_verts hs)
  have hES_ncard : E_S.ncard ≤ S.ncard := Set.ncard_image_le (Set.toFinite S)
  obtain ⟨E_M, hES_EM, hEM_sub, hEM_ncard⟩ :=
    Set.exists_subsuperset_card_eq hES_sub (by omega) h_edge_ge
  let M : G.Subgraph :=
    { verts := {v | ∃ w, s(v, w) ∈ E_M}
      Adj := fun u v ↦ s(u, v) ∈ E_M
      adj_sub := fun {u v} h ↦ M_star.adj_sub (hEM_sub h)
      edge_vert := fun {u v} h ↦ ⟨v, h⟩
      symm := ⟨fun {u v} h ↦ by rw [Sym2.eq_swap]; exact h⟩ }
  have hM_match : M.IsMatching := by
    rintro v ⟨w, hw⟩
    have hadj : M_star.Adj v w := hEM_sub hw
    refine ⟨w, hw, fun w' hw' ↦ ?_⟩
    have hadj' : M_star.Adj v w' := hEM_sub hw'
    rw [matchingMate_eq_of_adj hM_star hadj, matchingMate_eq_of_adj hM_star hadj']
  have hM_edgeSet : M.edgeSet = E_M := by
    ext e
    exact Sym2.ind (fun _ _ ↦ Iff.rfl) e
  have hM_ncard : M.edgeSet.ncard = k - 1 := by rw [hM_edgeSet]; exact hEM_ncard
  obtain ⟨F, hF, hMF⟩ := h_match_ext M hM_match hM_ncard
  -- Step 3: Derive a parity contradiction since `F` agrees with `M_star` on all vertices of `S`.
  have h_agree : ∀ s ∈ S, μ s = matchingMate hF.1 s := by
    intro s hs
    have hmem : s(s, μ s) ∈ E_M := hES_EM ⟨s, hs, rfl⟩
    have hFadj : F.Adj s (μ s) := hMF.2 hmem
    exact matchingMate_eq_of_adj hF.1 hFadj
  exact matching_parity_contradiction h_part h_disj h_no_edge hM_star hF
    hx_star hy_star h_verts hS_sub_verts h_agree

/-! ### Alternating chains and reachability into the vertex cut -/

private inductive AltChain {V : Type*} (G : SimpleGraph V) (ϕ : V → V) (x₀ : V) :
    List V → V → Prop
  | base : AltChain G ϕ x₀ [x₀] x₀
  | step {L : List V} {last v : V} :
      AltChain G ϕ x₀ L last →
      G.Adj (ϕ last) v →
      (∀ z ∈ L, v ≠ z ∧ v ≠ ϕ z) →
      AltChain G ϕ x₀ (L ++ [v]) v

private lemma altChain_props {V : Type*} {G : SimpleGraph V} {ϕ : V → V} (hϕ_ne : ∀ u, ϕ u ≠ u)
    {x₀ : V} {L : List V} {last : V} (h : AltChain G ϕ x₀ L last) :
    x₀ ∈ L ∧ last ∈ L ∧ ∀ z ∈ L, z ≠ ϕ x₀ := by
  induction h with
  | base =>
    refine ⟨List.mem_singleton_self x₀, List.mem_singleton_self x₀, ?_⟩
    intro z hz
    rw [List.mem_singleton] at hz
    rw [hz]
    exact (hϕ_ne x₀).symm
  | @step L last v _ _ hv ih =>
    obtain ⟨hx0, _, hne⟩ := ih
    refine ⟨List.mem_append_left _ hx0, List.mem_append_right _ (List.mem_singleton_self v), ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hzL | hzv
    · exact hne z hzL
    · rw [List.mem_singleton] at hzv
      rw [hzv]
      exact (hv x₀ hx0).2

private lemma altChain_prefix {V : Type*} {G : SimpleGraph V} {ϕ : V → V} {x₀ : V}
    {L : List V} {last : V} (h : AltChain G ϕ x₀ L last) :
    ∀ w ∈ L, ∃ L', AltChain G ϕ x₀ L' w := by
  induction h with
  | base =>
    intro w hw
    rw [List.mem_singleton] at hw
    rw [hw]
    exact ⟨[x₀], AltChain.base⟩
  | @step L last v hprev hadj hv ih =>
    intro w hw
    rcases List.mem_append.mp hw with hwL | hwv
    · exact ih w hwL
    · rw [List.mem_singleton] at hwv
      rw [hwv]
      exact ⟨L ++ [v], AltChain.step hprev hadj hv⟩

private lemma altChain_matching {V : Type*} {G : SimpleGraph V} {F : G.Subgraph}
    (hF : F.IsPerfectMatching) {x₀ : V} {L : List V} {last : V}
    (h : AltChain G (matchingMate hF.1) x₀ L last) :
    ∃ M : G.Subgraph,
      M.IsMatching ∧
      M.verts = {x₀, matchingMate hF.1 last}ᶜ ∧
      ∀ u, (∀ z ∈ L, u ≠ z ∧ u ≠ matchingMate hF.1 z) → M.Adj u (matchingMate hF.1 u) := by
  let ϕ := matchingMate hF.1
  have hF_mem : ∀ v, v ∈ F.verts := fun v ↦ hF.2 v
  have hϕ_inv : ∀ v, ϕ (ϕ v) = v := fun v ↦ matchingMate_involutive hF.1 (hF_mem v)
  have hϕ_ne : ∀ v, ϕ v ≠ v := fun v ↦ matchingMate_ne hF.1 (hF_mem v)
  induction h with
  | base =>
    -- Step 1 (Base): deleting `{x₀, ϕ x₀}` from `F` leaves a matching on `{x₀, ϕ x₀}ᶜ`.
    let M : G.Subgraph := F.induce {x₀, ϕ x₀}ᶜ
    refine ⟨M, ?_, rfl, ?_⟩
    · intro a ha
      have hϕa : ϕ a ∈ ({x₀, ϕ x₀}ᶜ : Set V) := by
        rintro (h1 | h2)
        · exact ha (Or.inr (show a = ϕ x₀ by rw [← h1, hϕ_inv]))
        · exact ha (Or.inl (by simpa [hϕ_inv] using congrArg ϕ h2))
      exact ⟨ϕ a, ⟨ha, hϕa, matchingMate_adj hF.1 (hF_mem a)⟩,
        fun b hb ↦ matchingMate_eq_of_adj hF.1 hb.2.2⟩
    · intro u hu
      obtain ⟨hu1, hu2⟩ := hu x₀ (List.mem_singleton_self x₀)
      have ha : u ∈ ({x₀, ϕ x₀}ᶜ : Set V) := fun h ↦ h.elim hu1 hu2
      have hb : ϕ u ∈ ({x₀, ϕ x₀}ᶜ : Set V) := by
        rintro (h1 | h2)
        · exact hu2 (show u = ϕ x₀ by rw [← h1, hϕ_inv])
        · exact hu1 (by simpa [hϕ_inv] using congrArg ϕ h2)
      exact ⟨ha, hb, matchingMate_adj hF.1 (hF_mem u)⟩
  | @step L last v hprev hadj_step hv ih =>
    -- Step 2 (Augmenting step): replace `{v, ϕ v}` with `{ϕ last, v}` so `{x₀, ϕ v}` are exposed.
    obtain ⟨M, hM_match, hM_verts, hM_keep⟩ := ih
    obtain ⟨hx0_L, hlast_L, hne_ϕx0⟩ := altChain_props hϕ_ne hprev
    have hv_x0 : v ≠ x₀ := (hv x₀ hx0_L).1
    have hv_last : v ≠ last := (hv last hlast_L).1
    have hv_ϕlast : v ≠ ϕ last := (hv last hlast_L).2
    have hϕv_ϕlast : ϕ v ≠ ϕ last := fun h ↦ hv_last (by simpa [hϕ_inv] using congrArg ϕ h)
    have hϕlast_x0 : ϕ last ≠ x₀ := fun h ↦ hne_ϕx0 last hlast_L (by rw [← h, hϕ_inv])
    have hM_vϕv : M.Adj v (ϕ v) := hM_keep v hv
    let M' : G.Subgraph :=
      { verts := {x₀, ϕ v}ᶜ
        Adj := fun a b ↦
          (M.Adj a b ∧ a ∉ ({v, ϕ v} : Set V) ∧ b ∉ ({v, ϕ v} : Set V)) ∨
          (a = ϕ last ∧ b = v) ∨
          (a = v ∧ b = ϕ last)
        adj_sub := by
          rintro a b (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact M.adj_sub h.1
          · rw [h1, h2]; exact hadj_step
          · rw [h1, h2]; exact hadj_step.symm
        edge_vert := by
          rintro a b (⟨hab, ha_not, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
          · have haM : a ∈ M.verts := M.edge_vert hab
            rw [hM_verts] at haM
            rintro (h | h)
            · exact haM (Or.inl h)
            · exact ha_not (Or.inr h)
          · rw [h1]
            rintro (h | h)
            · exact hϕlast_x0 h
            · exact hϕv_ϕlast h.symm
          · rw [h1]
            rintro (h | h)
            · exact hv_x0 h
            · exact hϕ_ne v h.symm
        symm := ⟨by
          rintro a b (⟨hab, ha, hb⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨hab.symm, hb, ha⟩
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩ }
    refine ⟨M', ?_, rfl, ?_⟩
    · intro a ha
      by_cases ha1 : a = ϕ last
      · rw [ha1]
        refine ⟨v, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
        rintro b (⟨hab, _, _⟩ | ⟨_, hb_eq⟩ | ⟨h_eq, _⟩)
        · have : ϕ last ∈ M.verts := M.edge_vert hab
          rw [hM_verts] at this
          exact False.elim (this (Or.inr rfl))
        · exact hb_eq
        · exact False.elim (hv_ϕlast h_eq.symm)
      · by_cases ha2 : a = v
        · refine ⟨ϕ last, Or.inr (Or.inr ⟨ha2, rfl⟩), ?_⟩
          rintro b (⟨_, hv_not, _⟩ | ⟨h_eq, _⟩ | ⟨_, hb_eq⟩)
          · exact False.elim (hv_not (Or.inl ha2))
          · exact False.elim (hv_ϕlast (ha2 ▸ h_eq))
          · exact hb_eq
        · have haM : a ∈ M.verts := by
            rw [hM_verts]
            rintro (h | h)
            · exact ha (Or.inl h)
            · exact ha1 h
          have ha_not_pair : a ∉ ({v, ϕ v} : Set V) := by
            rintro (h | h)
            · exact ha2 h
            · exact ha (Or.inr h)
          let w := matchingMate hM_match a
          have haw : M.Adj a w := matchingMate_adj hM_match haM
          have hw_not_pair : w ∉ ({v, ϕ v} : Set V) := by
            rintro (h | h)
            · rw [h] at haw
              have : a = ϕ v := by
                rw [matchingMate_eq_of_adj hM_match haw.symm]
                exact (matchingMate_eq_of_adj hM_match hM_vϕv).symm
              exact ha (Or.inr this)
            · rw [h] at haw
              have : a = v := by
                rw [matchingMate_eq_of_adj hM_match haw.symm]
                exact (matchingMate_eq_of_adj hM_match hM_vϕv.symm).symm
              exact ha2 this
          refine ⟨w, Or.inl ⟨haw, ha_not_pair, hw_not_pair⟩, ?_⟩
          rintro b (⟨hab, _, _⟩ | ⟨h_eq, _⟩ | ⟨h_eq, _⟩)
          · exact matchingMate_eq_of_adj hM_match hab
          · exact False.elim (ha1 h_eq)
          · exact False.elim (ha2 h_eq)
    · intro u hu
      have huL : ∀ z ∈ L, u ≠ z ∧ u ≠ ϕ z := fun z hz ↦ hu z (List.mem_append_left _ hz)
      have huv : u ≠ v ∧ u ≠ ϕ v :=
        hu v (List.mem_append_right _ (List.mem_singleton_self v))
      have hu_not : u ∉ ({v, ϕ v} : Set V) := by
        rintro (h | h)
        · exact huv.1 h
        · exact huv.2 h
      have hϕu_not : ϕ u ∉ ({v, ϕ v} : Set V) := by
        rintro (h | h)
        · exact huv.2 (by rw [← h, hϕ_inv])
        · exact huv.1 (by
            have h_eq := congrArg ϕ h
            rw [hϕ_inv, hϕ_inv] at h_eq
            exact h_eq)
      exact Or.inl ⟨hM_keep u huL, hu_not, hϕu_not⟩

private lemma alt_reach_maps_to_cut {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h_card : 2 * k ≤ Fintype.card V)
    (h_match_ext : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard = k - 1 →
      ∃ F : G.Subgraph, F.IsPerfectMatching ∧ M ≤ F)
    {S X Y' : Set V}
    (hmin : ∀ S' : Set V, S'.ncard < S.ncard → (G.induce S'ᶜ).Connected)
    (h_part : Sᶜ = X ∪ Y') (h_disj : Disjoint X Y') (hS_le : S.ncard ≤ k - 1)
    (h_no_edge : ∀ x ∈ X, ∀ y ∈ Y', ¬G.Adj x y)
    {F : G.Subgraph} (hF : F.IsPerfectMatching)
    {x₀ : V} (hx₀ : x₀ ∈ X) (hs₀ : matchingMate hF.1 x₀ ∈ S) :
    ∀ y ∈ Y', matchingMate hF.1 y ∈ S := by
  let ϕ := matchingMate hF.1
  have hF_mem : ∀ v : V, v ∈ F.verts := fun v ↦ hF.2 v
  have hϕ_inv : ∀ v : V, ϕ (ϕ v) = v := fun v ↦ matchingMate_involutive hF.1 (hF_mem v)
  have hϕ_inj : Function.Injective ϕ := Function.LeftInverse.injective hϕ_inv
  -- Step 1: Collect ends `W` and mates `Y = ϕ '' W` of `F`-alternating chains from `x₀`.
  -- By the parity obstruction, `Y` is disjoint from `Y'`, and neighbors of `Y` stay in `W ∪ Y`.
  let W : Set V := {w | ∃ L, AltChain G ϕ x₀ L w}
  let Y : Set V := ϕ '' W
  have hY_disj_Y' : ∀ y ∈ Y, y ∉ Y' := by
    rintro _ ⟨w, ⟨L, hL⟩, rfl⟩ hyY'
    obtain ⟨M_star, hM_star, h_verts, _⟩ := altChain_matching hF hL
    exact no_near_perfect_matching h_card h_match_ext h_part h_disj hS_le h_no_edge
      hM_star hx₀ hyY' h_verts
  have hNY_sub : ∀ y ∈ Y, ∀ v : V, G.Adj y v → v ∈ W ∪ Y := by
    rintro _ ⟨w, ⟨L, hL⟩, rfl⟩ v hadj
    by_cases h_in : ∃ z ∈ L, v = z ∨ v = ϕ z
    · obtain ⟨z, hzL, rfl | rfl⟩ := h_in
      · exact Or.inl (altChain_prefix hL v hzL)
      · exact Or.inr ⟨z, altChain_prefix hL z hzL, rfl⟩
    · have hv : ∀ z ∈ L, v ≠ z ∧ v ≠ ϕ z := fun z hz ↦
        ⟨fun h ↦ h_in ⟨z, hz, Or.inl h⟩, fun h ↦ h_in ⟨z, hz, Or.inr h⟩⟩
      exact Or.inl ⟨L ++ [v], AltChain.step hL hadj hv⟩
  -- Step 2: Set `A = Y ∩ S` and its neighborhood `N_Y'` in `Y'`. Every `u ∈ N_Y'` maps into
  -- `A \ {ϕ x₀}`, giving `|N_Y'| < |A|`.
  let A : Set V := Y ∩ S
  have hA_sub : A ⊆ S := Set.inter_subset_right
  let N_Y' : Set V := {u ∈ Y' | ∃ a ∈ A, G.Adj a u}
  have hNY'_maps : ∀ u ∈ N_Y', ϕ u ∈ A \ {ϕ x₀} := by
    rintro u ⟨huY', a, ⟨haY, haS⟩, hau⟩
    have huWY : u ∈ W ∪ Y := hNY_sub a haY u hau
    have huW : u ∈ W := by
      rcases huWY with huW | huY
      · exact huW
      · exact False.elim (hY_disj_Y' u huY huY')
    have hϕu_Y : ϕ u ∈ Y := ⟨u, huW, rfl⟩
    have hϕu_S : ϕ u ∈ S := by
      by_contra hϕu_not_S
      have hϕu_Sc : ϕ u ∈ Sᶜ := hϕu_not_S
      rw [h_part] at hϕu_Sc
      rcases hϕu_Sc with hϕu_X | hϕu_Y'
      · exact h_no_edge (ϕ u) hϕu_X u huY' (F.adj_sub (matchingMate_adj hF.1 (hF_mem u))).symm
      · exact hY_disj_Y' (ϕ u) hϕu_Y hϕu_Y'
    have hϕu_ne : ϕ u ≠ ϕ x₀ := fun h ↦
      Set.disjoint_left.mp h_disj hx₀ (hϕ_inj h ▸ huY')
    exact ⟨⟨hϕu_Y, hϕu_S⟩, hϕu_ne⟩
  have hs₀_A : ϕ x₀ ∈ A := ⟨⟨x₀, ⟨[x₀], AltChain.base⟩, rfl⟩, hs₀⟩
  have hNY'_lt : N_Y'.ncard < A.ncard := by
    have h_img_ncard : N_Y'.ncard = (ϕ '' N_Y').ncard :=
      (Set.ncard_image_of_injective N_Y' hϕ_inj).symm
    have h_img_sub : ϕ '' N_Y' ⊆ A \ {ϕ x₀} := by
      rintro _ ⟨u, hu, rfl⟩
      exact hNY'_maps u hu
    have h_sub_ncard : (ϕ '' N_Y').ncard ≤ (A \ {ϕ x₀}).ncard :=
      Set.ncard_le_ncard h_img_sub (Set.toFinite _)
    have h_sdiff_one : (A \ {ϕ x₀}).ncard + 1 = A.ncard :=
      Set.ncard_sdiff_singleton_add_one hs₀_A (Set.toFinite A)
    omega
  -- Step 3: Cut-minimality forces `N_Y' = Y'`, so `ϕ` maps every vertex of `Y'` into `S`.
  have hNY'_eq : N_Y' = Y' :=
    min_cut_nhd hmin (by rw [Set.union_comm]; exact h_part) h_disj.symm ⟨x₀, hx₀⟩
      (fun y hy x hx h ↦ h_no_edge x hx y hy h.symm) hA_sub hNY'_lt
  intro y hy
  have hyN : y ∈ N_Y' := by rw [hNY'_eq]; exact hy
  exact (hNY'_maps y hyN).1.2

private lemma connected_induce_of_matching_extends {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected)
    (h_edge : ∀ e ∈ G.edgeSet, ∃ F : G.Subgraph, F.IsPerfectMatching ∧ e ∈ F.edgeSet)
    {k : ℕ} (hk : 2 ≤ k) (h_card : 2 * k ≤ Fintype.card V)
    (h_match_ext : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard = k - 1 →
      ∃ F : G.Subgraph, F.IsPerfectMatching ∧ M ≤ F)
    {s₀ : Set V} (hs₀_lt : s₀.ncard < k) :
    (G.induce s₀ᶜ).Connected := by
  -- Step 1: Choose a minimum-cardinality disconnecting vertex cut `S` with `S.ncard < k`.
  by_contra h_not_conn
  let P : ℕ → Prop := fun n ↦ ∃ S : Set V, S.ncard = n ∧ ¬(G.induce Sᶜ).Connected
  have hP_ex : ∃ n, P n := ⟨s₀.ncard, s₀, rfl, h_not_conn⟩
  classical
  let n_min := Nat.find hP_ex
  obtain ⟨S, hS_card, hS_not_conn⟩ := Nat.find_spec hP_ex
  have hS_lt_k : S.ncard < k := by
    have : n_min ≤ s₀.ncard := Nat.find_min' hP_ex ⟨s₀, rfl, h_not_conn⟩
    omega
  have hS_le : S.ncard ≤ k - 1 := by omega
  have hmin : ∀ S' : Set V, S'.ncard < S.ncard → (G.induce S'ᶜ).Connected := by
    intro S' hlt
    by_contra hnc
    have : n_min ≤ S'.ncard := Nat.find_min' hP_ex ⟨S', rfl, hnc⟩
    omega
  have hSc_ncard : Sᶜ.ncard + S.ncard = Fintype.card V := by
    have h_univ : (Set.univ \ S).ncard + S.ncard = Set.univ.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ S) Set.finite_univ
    have h_compl : Set.univ \ S = Sᶜ := by
      ext v
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_compl_iff]
    rw [h_compl, Set.ncard_univ, Nat.card_eq_fintype_card] at h_univ
    exact h_univ
  have hSc_ne : Sᶜ.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite Sᶜ)]
    omega
  have hSc_type_ne : Nonempty (Sᶜ : Set V) := hSc_ne.to_subtype
  have h_not_pre : ¬(G.induce Sᶜ).Preconnected := fun hpre ↦
    hS_not_conn { preconnected := hpre, nonempty := hSc_type_ne }
  simp only [SimpleGraph.Preconnected, not_forall] at h_not_pre
  obtain ⟨u₀, v₀, h_unreach⟩ := h_not_pre
  -- Step 2: Partition `Sᶜ` into `C` (component of `u₀`) and `R = Sᶜ \ C` (containing `v₀`),
  -- and pick an edge `{c₀, s₁}` from `C` into `S`, extended to a perfect matching `F`.
  let C : Set V := {v : V | ∃ hv : v ∈ Sᶜ, (G.induce Sᶜ).Reachable u₀ ⟨v, hv⟩}
  let R : Set V := Sᶜ \ C
  have hC_sub : C ⊆ Sᶜ := fun _ ⟨hv, _⟩ ↦ hv
  have h_part : Sᶜ = C ∪ R := by
    ext v
    by_cases hv : v ∈ C
    · exact ⟨fun _ ↦ Or.inl hv, fun _ ↦ hC_sub hv⟩
    · simp only [R, Set.mem_union, hv, false_or, Set.mem_sdiff, not_false_eq_true, and_true]
  have h_disj : Disjoint C R := disjoint_sdiff_self_right
  have hC_ne : C.Nonempty := ⟨u₀.1, u₀.2, SimpleGraph.Reachable.refl u₀⟩
  have hv₀_R : v₀.1 ∈ R := ⟨v₀.2, fun ⟨_, hr⟩ ↦ h_unreach hr⟩
  have hR_ne : R.Nonempty := ⟨v₀.1, hv₀_R⟩
  have h_no_edge : ∀ c ∈ C, ∀ r ∈ R, ¬G.Adj c r := by
    rintro c ⟨hcSc, hr_c⟩ r ⟨hrSc, hnotC⟩ hadj
    exact hnotC ⟨hrSc, hr_c.trans (SimpleGraph.Adj.reachable hadj)⟩
  obtain ⟨w_global⟩ := hG.preconnected u₀.1 v₀.1
  obtain ⟨c₀, hc₀_C, s₁, hs₁_not_C, hadj_cs⟩ :=
    walk_exists_step_out C w_global ⟨u₀.2, SimpleGraph.Reachable.refl u₀⟩ hv₀_R.2
  have hs₁_S : s₁ ∈ S := by
    by_contra hs₁_not_S
    exact h_no_edge c₀ hc₀_C s₁ ⟨hs₁_not_S, hs₁_not_C⟩ hadj_cs
  obtain ⟨F, hF, he_F⟩ := h_edge s(c₀, s₁) hadj_cs
  let ϕ := matchingMate hF.1
  have hF_mem : ∀ v : V, v ∈ F.verts := fun v ↦ hF.2 v
  have hϕ_inv : ∀ v : V, ϕ (ϕ v) = v := fun v ↦ matchingMate_involutive hF.1 (hF_mem v)
  have hϕ_inj : Function.Injective ϕ := Function.LeftInverse.injective hϕ_inv
  have hϕ_c0 : matchingMate hF.1 c₀ ∈ S := by
    have : matchingMate hF.1 c₀ = s₁ := (matchingMate_eq_of_adj hF.1 he_F).symm
    rw [this]
    exact hs₁_S
  -- Step 3: Apply `alt_reach_maps_to_cut` to `(C, R)` and `(R, C)` to send all of `Sᶜ` into `S`,
  -- contradicting `2 * k ≤ |V|`.
  have hR_to_S : ∀ r ∈ R, ϕ r ∈ S :=
    alt_reach_maps_to_cut h_card h_match_ext hmin h_part h_disj hS_le h_no_edge hF hc₀_C hϕ_c0
  obtain ⟨r₀, hr₀_R⟩ := hR_ne
  have hC_to_S : ∀ c ∈ C, ϕ c ∈ S :=
    alt_reach_maps_to_cut h_card h_match_ext hmin (by rw [Set.union_comm]; exact h_part)
      h_disj.symm hS_le (fun r hr c hc h ↦ h_no_edge c hc r hr h.symm)
      hF hr₀_R (hR_to_S r₀ hr₀_R)
  have hSc_maps : ϕ '' Sᶜ ⊆ S := by
    rintro _ ⟨v, hvSc, rfl⟩
    rw [h_part] at hvSc
    rcases hvSc with hvC | hvR
    · exact hC_to_S v hvC
    · exact hR_to_S v hvR
  have h_img_eq : (ϕ '' Sᶜ).ncard = Sᶜ.ncard := Set.ncard_image_of_injective Sᶜ hϕ_inj
  have h_le_S : (ϕ '' Sᶜ).ncard ≤ S.ncard := Set.ncard_le_ncard hSc_maps (Set.toFinite S)
  omega

/-! ### Main theorems -/

/-- **Matching-extension connectivity theorem** (Plummer 1980): if `G` is a connected finite graph
on at least `2 * k` vertices in which every edge lies in a perfect matching (`1`-factor) and every
matching of `k - 1` edges extends to a perfect matching, then `G` is `k`-vertex-connected. -/
theorem isVertexConnected_of_matching_extends_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected)
    (h_edge : ∀ e ∈ G.edgeSet, ∃ F : G.Subgraph, F.IsPerfectMatching ∧ e ∈ F.edgeSet)
    {k : ℕ} (h_card : 2 * k ≤ Fintype.card V)
    (h_ext : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard = k - 1 →
      ∃ F : G.Subgraph, F.IsPerfectMatching ∧ M ≤ F) :
    G.IsVertexConnected k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Nat.cast_zero, isVertexConnected_zero]
    exact hG.nonempty
  rcases eq_or_ne k 1 with rfl | hk1
  · rw [Nat.cast_one, isVertexConnected_one]
    exact ⟨hG, Fintype.one_lt_card_iff_nontrivial.mp (by omega)⟩
  have hk2 : 2 ≤ k := by omega
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]
    exact_mod_cast (show k + 1 ≤ Fintype.card V by omega)
  · have hs_lt : s.ncard < k := by
      rw [← (Set.toFinite s).cast_ncard_eq] at hs
      exact_mod_cast hs
    exact (connected_induce_of_matching_extends G hG h_edge hk2 h_card h_ext hs_lt).preconnected

/-- Every connected finite graph on at least `4` vertices in which every edge lies in a perfect
matching (`1`-factor) is `2`-vertex-connected. -/
theorem isVertexConnected_two_of_forall_edge_mem_isPerfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (h_card : 4 ≤ Fintype.card V)
    (h_edge : ∀ e ∈ G.edgeSet, ∃ F : G.Subgraph, F.IsPerfectMatching ∧ e ∈ F.edgeSet) :
    G.IsVertexConnected 2 := by
  simpa using isVertexConnected_of_matching_extends_isPerfectMatching G hG h_edge (k := 2)
    (by omega) fun M _ hM_card ↦ by
      obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp hM_card
      have he_M : e ∈ M.edgeSet := by rw [he_eq]; exact Set.mem_singleton e
      obtain ⟨F, hF, he_F⟩ := h_edge e (M.edgeSet_subset he_M)
      refine ⟨F, hF, fun v _ ↦ hF.2 v, fun u w huw ↦ ?_⟩
      have h_mem : s(u, w) ∈ M.edgeSet := huw
      rw [he_eq, Set.mem_singleton_iff] at h_mem
      exact F.mem_edgeSet.mp (h_mem ▸ he_F)

example : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 := by
  refine isVertexConnected_two_of_forall_edge_mem_isPerfectMatching _ (by decide) (by decide)
    fun e he ↦ ?_
  let mkCase (σ : Equiv.Perm (Fin 4)) (hinv : Function.Involutive σ) (hne : ∀ v, σ v ≠ v)
      {u v : Fin 4} (hadj : σ u = v) :
      ∃ F : (⊤ : SimpleGraph (Fin 4)).Subgraph, F.IsPerfectMatching ∧ s(u, v) ∈ F.edgeSet :=
    ⟨{ verts := Set.univ
       Adj := fun x y ↦ σ x = y
       adj_sub := fun {x y} h ↦ by simp [← h, (hne x).symm]
       edge_vert := fun _ ↦ trivial
       symm := ⟨fun {x y} h ↦ by rw [← h, hinv x]⟩ },
      Subgraph.isPerfectMatching_iff.mpr fun w ↦ ⟨σ w, rfl, fun _ hw ↦ Eq.symm hw⟩, hadj⟩
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let σ₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mp he
    have hcov : σ₁ u = v ∨ σ₂ u = v ∨ σ₃ u = v := by revert u v huv; decide
    rcases hcov with h | h | h
    · exact mkCase σ₁ (fun w ↦ by revert w; decide) (fun w ↦ by revert w; decide) h
    · exact mkCase σ₂ (fun w ↦ by revert w; decide) (fun w ↦ by revert w; decide) h
    · exact mkCase σ₃ (fun w ↦ by revert w; decide) (fun w ↦ by revert w; decide) h

example : (⊤ : SimpleGraph (Fin 2)).IsVertexConnected 1 := by
  have hpm : (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).IsPerfectMatching :=
    Subgraph.isPerfectMatching_iff.mpr fun v ↦
      ⟨1 - v, by fin_cases v <;> simp, fun w hw ↦ by fin_cases v <;> fin_cases w <;> simp_all⟩
  exact isVertexConnected_of_matching_extends_isPerfectMatching _ (by decide)
    (fun e he ↦ ⟨⊤, hpm, he⟩) (k := 1) (by decide)
    fun M _ _ ↦ ⟨⊤, hpm, fun _ _ ↦ trivial, fun _ _ h ↦ M.adj_sub h⟩

end PaperLib.SimpleGraph
