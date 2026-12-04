module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite Uniform Hypergraphs: Supersaturation, Embeddings, Edit Distance, and Alteration

This module extends `TauCeti.UniformHypergraph` (`TauCeti.Combinatorics.Hypergraph.Basic`) with
degrees, extremal degrees, codegrees, pair links, vertex-induced subhypergraphs, injective and
induced embeddings, bundled hypergraph isomorphisms and equivalence relabellings, edit distance and
`s`-closeness, strong independent sets, averaging supersaturation, and Alon–Spencer alteration:

1. **Degrees, codegrees, pair links, and induced subhypergraphs**: `incEdges`, `degree`,
   `minDegree`, `maxDegree`, `codegree`, `pairLink`, `induce`, handshaking
   (`sum_degree_eq_mul_card_edges`), pair-link codegree bounds (`card_pairLink_eq_codegree`,
   `codegree_pair_le_choose`), and subset-averaging supersaturation
   (`sum_card_edges_induce_powersetCard`, `choose_mul_le_sum_card_edges_induce`,
   `choose_mul_le_card_edges_induce_mul_choose`).
2. **Embeddings, bundled isomorphisms, and edit-distance metric**: `IsEmbed`, `Embeds`,
   `IsInducedEmbed`, `mapEquiv`, `Iso`, `IsIso`, `editDist`, `IsClose`, isomorphism invariance,
   metric axioms, the rational density Lipschitz bound
   (`abs_edgeDensity_sub_mul_choose_le_editDist`), `isClose_zero_iff_isIso`, and `IsClose.trans`.
3. **Strong independent sets and Alon–Spencer alteration**: `IsStrongIndep`, `bernoulliWeight`,
   superset marginals and first-moment identities (`sum_bernoulliWeight_superset`,
   `sum_bernoulliWeight_eq_one`, `sum_bernoulliWeight_mul_card`,
   `sum_bernoulliWeight_mul_card_edges_induce`), and `exists_isStrongIndep_card_ge`.
4. **Non-vacuity and separation witnesses**: positive and negative witnesses on `Fin 3` and `Fin 4`
   for `IsEmbed`, `IsInducedEmbed`, `IsIso`, and `IsStrongIndep`.

## Main declarations

- `TauCeti.UniformHypergraph.incEdges`, `degree`, `minDegree`, `maxDegree`, `codegree`, `pairLink`,
  `induce`, `IsEmbed`, `Embeds`, `IsInducedEmbed`, `mapEquiv`, `Iso`, `IsIso`, `isoMapEquiv`,
  `editDist`, `IsClose`, `IsStrongIndep`, `bernoulliWeight`
- `TauCeti.UniformHypergraph.sum_degree_eq_mul_card_edges`, `card_pairLink_eq_codegree`,
  `codegree_pair_le_choose`, `sum_card_edges_induce_powersetCard`,
  `choose_mul_le_sum_card_edges_induce`, `choose_mul_le_card_edges_induce_mul_choose`
- `TauCeti.UniformHypergraph.isIso_equivalence`, `abs_edgeDensity_sub_mul_choose_le_editDist`,
  `isClose_zero_iff_isIso`, `IsClose.trans`
- `TauCeti.UniformHypergraph.sum_bernoulliWeight_superset`, `sum_bernoulliWeight_eq_one`,
  `sum_bernoulliWeight_mul_card`, `sum_bernoulliWeight_mul_card_edges_induce`,
  `exists_isStrongIndep_card_ge`
-/

public section

open Finset
open scoped symmDiff

namespace TauCeti.UniformHypergraph

/-! ### Degrees, codegrees, pair links, and induced subhypergraphs -/

section DegreesAndLinks

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The finite set `{e ∈ H.edges | v ∈ e}` of hyperedges of `H` incident to `v`. -/
def incEdges (H : UniformHypergraph r V) (v : V) : Finset (Finset V) := H.edges.filter (v ∈ ·)

/-- Definitional unfolding of `H.incEdges v`. -/
lemma incEdges_def (H : UniformHypergraph r V) (v : V) :
    H.incEdges v = H.edges.filter (v ∈ ·) := by rfl

/-- Membership characterization of `H.incEdges v`. -/
@[simp, grind =] lemma mem_incEdges_iff {H : UniformHypergraph r V} {v : V} {e : Finset V} :
    e ∈ H.incEdges v ↔ e ∈ H.edges ∧ v ∈ e := by rw [incEdges_def, mem_filter]

/-- The degree `d_H(v) = #(H.incEdges v)` of a vertex `v` in `H`. -/
def degree (H : UniformHypergraph r V) (v : V) : ℕ := #(H.incEdges v)

/-- Definitional unfolding of `H.degree v`. -/
lemma degree_def (H : UniformHypergraph r V) (v : V) : H.degree v = #(H.incEdges v) := by rfl

/-- Every vertex has degree `0` in the empty `r`-uniform hypergraph. -/
@[simp] lemma degree_empty (v : V) : (empty r V).degree v = 0 := by simp [degree_def, incEdges_def]

/-- The minimum vertex degree `δ(H) = min_{v ∈ V} d_H(v)` on a nonempty finite vertex type `V`. -/
def minDegree [Fintype V] [Nonempty V] (H : UniformHypergraph r V) : ℕ :=
  (univ.image H.degree).min' (univ_nonempty.image H.degree)

/-- Definitional unfolding of `H.minDegree`. -/
lemma minDegree_def [Fintype V] [Nonempty V] (H : UniformHypergraph r V) :
    H.minDegree = (univ.image H.degree).min' (univ_nonempty.image H.degree) := by rfl

/-- The maximum vertex degree `Δ(H) = max_{v ∈ V} d_H(v)` on a nonempty finite vertex type `V`. -/
def maxDegree [Fintype V] [Nonempty V] (H : UniformHypergraph r V) : ℕ :=
  (univ.image H.degree).max' (univ_nonempty.image H.degree)

/-- Definitional unfolding of `H.maxDegree`. -/
lemma maxDegree_def [Fintype V] [Nonempty V] (H : UniformHypergraph r V) :
    H.maxDegree = (univ.image H.degree).max' (univ_nonempty.image H.degree) := by rfl

/-- Every vertex has degree at least `H.minDegree`. -/
@[simp] lemma minDegree_le_degree [Fintype V] [Nonempty V] (H : UniformHypergraph r V) (v : V) :
    H.minDegree ≤ H.degree v := by
  rw [minDegree_def]; exact min'_le _ _ (mem_image_of_mem H.degree (mem_univ v))

/-- Every vertex has degree at most `H.maxDegree`. -/
@[simp] lemma degree_le_maxDegree [Fintype V] [Nonempty V] (H : UniformHypergraph r V) (v : V) :
    H.degree v ≤ H.maxDegree := by
  rw [maxDegree_def]; exact le_max' _ _ (mem_image_of_mem H.degree (mem_univ v))

/-- On a nonempty finite vertex type, the minimum degree does not exceed the maximum degree. -/
lemma minDegree_le_maxDegree [Fintype V] [Nonempty V] (H : UniformHypergraph r V) :
    H.minDegree ≤ H.maxDegree :=
  let ⟨v⟩ := ‹Nonempty V›; (H.minDegree_le_degree v).trans (H.degree_le_maxDegree v)

/-- If `k ≤ H.degree v` for every vertex `v`, then `k ≤ H.minDegree`. -/
lemma le_minDegree_of_forall_le_degree [Fintype V] [Nonempty V] {H : UniformHypergraph r V}
    {k : ℕ} (h : ∀ v : V, k ≤ H.degree v) : k ≤ H.minDegree := by
  rw [minDegree_def]
  refine le_min' (univ.image H.degree) (univ_nonempty.image H.degree) k fun d hd ↦ ?_
  rcases mem_image.mp hd with ⟨v, _, rfl⟩; exact h v

/-- If `H.degree v ≤ k` for every vertex `v`, then `H.maxDegree ≤ k`. -/
lemma maxDegree_le_of_forall_degree_le [Fintype V] [Nonempty V] {H : UniformHypergraph r V}
    {k : ℕ} (h : ∀ v : V, H.degree v ≤ k) : H.maxDegree ≤ k := by
  rw [maxDegree_def]
  refine max'_le (univ.image H.degree) (univ_nonempty.image H.degree) k fun d hd ↦ ?_
  rcases mem_image.mp hd with ⟨v, _, rfl⟩; exact h v

/-- The codegree `d_H(A) = #{e ∈ H.edges | A ⊆ e}` of a finite vertex subset `A ⊆ V`. -/
def codegree (H : UniformHypergraph r V) (A : Finset V) : ℕ := #(H.edges.filter (A ⊆ ·))

/-- Definitional unfolding of `H.codegree A`. -/
lemma codegree_def (H : UniformHypergraph r V) (A : Finset V) :
    H.codegree A = #(H.edges.filter (A ⊆ ·)) := by rfl

/-- The codegree of `∅` equals the total hyperedge count `#H.edges`. -/
@[simp, grind =] lemma codegree_empty (H : UniformHypergraph r V) : H.codegree ∅ = #H.edges := by
  simp [codegree_def]

/-- The codegree of a singleton `{v}` equals `H.degree v`. -/
@[simp, grind =] lemma codegree_singleton (H : UniformHypergraph r V) (v : V) :
    H.codegree {v} = H.degree v := by simp [codegree_def, degree_def, incEdges_def]

/-- The pair link `H_{x, y} = {e \ {x, y} | e ∈ H.edges, {x, y} ⊆ e}` of two vertices `x, y : V`. -/
def pairLink (H : UniformHypergraph r V) (x y : V) : Finset (Finset V) :=
  (H.edges.filter ({x, y} ⊆ ·)).image (· \ {x, y})

/-- Definitional unfolding of `H.pairLink x y`. -/
lemma pairLink_def (H : UniformHypergraph r V) (x y : V) :
    H.pairLink x y = (H.edges.filter ({x, y} ⊆ ·)).image (· \ {x, y}) := by rfl

/-- Membership characterization of `H.pairLink x y`. -/
@[simp, grind =] lemma mem_pairLink_iff {H : UniformHypergraph r V} {x y : V} {f : Finset V} :
    f ∈ H.pairLink x y ↔ ∃ e ∈ H.edges, {x, y} ⊆ e ∧ e \ {x, y} = f := by
  simp [pairLink_def, and_assoc]

/-- The induced `r`-uniform subhypergraph `H[S]` on `S : Finset V`, retaining all hyperedges of `H`
contained in `S`. -/
def induce (H : UniformHypergraph r V) (S : Finset V) : UniformHypergraph r V where
  edges := H.edges.filter (· ⊆ S)
  edge_card e he := H.edge_card e (mem_filter.mp he).1

/-- Definitional unfolding of `H.induce S`. -/
lemma induce_def (H : UniformHypergraph r V) (S : Finset V) :
    H.induce S = ⟨H.edges.filter (· ⊆ S), fun e he ↦ H.edge_card e (mem_filter.mp he).1⟩ := by rfl

/-- The hyperedge finset of `H.induce S` is `H.edges.filter (· ⊆ S)`. -/
lemma edges_induce (H : UniformHypergraph r V) (S : Finset V) :
    (H.induce S).edges = H.edges.filter (· ⊆ S) := by rfl

/-- Membership characterization of `(H.induce S).edges`. -/
@[simp, grind =] lemma mem_induce_edges_iff {H : UniformHypergraph r V} {S e : Finset V} :
    e ∈ (H.induce S).edges ↔ e ∈ H.edges ∧ e ⊆ S := by rw [edges_induce, mem_filter]

/-- Inducing on the whole finite vertex set recovers `H`. -/
@[simp, grind =] lemma induce_univ [Fintype V] (H : UniformHypergraph r V) :
    H.induce univ = H := by ext e; simp

/-- Iterated vertex induction corresponds to inducing on the intersection of vertex subsets. -/
@[simp, grind =] lemma induce_induce (H : UniformHypergraph r V) (S T : Finset V) :
    (H.induce S).induce T = H.induce (S ∩ T) := by ext e; simp [subset_inter_iff, and_assoc]

/-! ### Handshaking, pair-link bound, and averaging supersaturation -/

/-- **Handshaking identity** for `r`-uniform hypergraphs on a finite vertex type:
`∑ v : V, H.degree v = r * #H.edges`. -/
theorem sum_degree_eq_mul_card_edges [Fintype V] (H : UniformHypergraph r V) :
    ∑ v : V, H.degree v = r * #H.edges := by
  have hdeg : ∀ v : V, H.degree v = ∑ e ∈ H.edges, if v ∈ e then 1 else 0 := fun v ↦ by
    rw [degree_def, incEdges_def, card_eq_sum_ones, sum_filter]
  simp_rw [hdeg]; rw [sum_comm]
  have he : ∀ e ∈ H.edges, (∑ v : V, if v ∈ e then 1 else 0) = r := fun e heH ↦ by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, H.edge_card e heH]
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]

/-- Lower bound on `r * #H.edges` in terms of the minimum vertex degree:
`|V| * δ(H) ≤ r * #H.edges`. -/
theorem card_mul_minDegree_le [Fintype V] [Nonempty V] (H : UniformHypergraph r V) :
    Fintype.card V * H.minDegree ≤ r * #H.edges := by
  rw [← H.sum_degree_eq_mul_card_edges]
  calc Fintype.card V * H.minDegree
      = ∑ _v : V, H.minDegree := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ ∑ v : V, H.degree v := sum_le_sum fun v _ ↦ H.minDegree_le_degree v

/-- Upper bound on `r * #H.edges` in terms of the maximum vertex degree:
`r * #H.edges ≤ |V| * Δ(H)`. -/
theorem mul_card_edges_le_card_mul_maxDegree [Fintype V] [Nonempty V]
    (H : UniformHypergraph r V) : r * #H.edges ≤ Fintype.card V * H.maxDegree := by
  rw [← H.sum_degree_eq_mul_card_edges]
  calc ∑ v : V, H.degree v
      ≤ ∑ _v : V, H.maxDegree := sum_le_sum fun v _ ↦ H.degree_le_maxDegree v
    _ = Fintype.card V * H.maxDegree := by rw [sum_const, card_univ, smul_eq_mul]

/-- Removing `{x, y}` bijects the hyperedges containing `{x, y}` onto `H.pairLink x y`, so the
pair-link cardinality equals the pair codegree `H.codegree {x, y}`. -/
theorem card_pairLink_eq_codegree (H : UniformHypergraph r V) (x y : V) :
    #(H.pairLink x y) = H.codegree {x, y} := by
  rw [pairLink_def, codegree_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  rw [← sdiff_union_of_subset (mem_filter.mp he₁).2,
    ← sdiff_union_of_subset (mem_filter.mp he₂).2, hEq]

/-- For `2 ≤ r` and distinct vertices `x ≠ y` in a finite vertex type `V`, the pair codegree
`H.codegree {x, y}` is at most `(|V| - 2).choose (r - 2)`. -/
theorem codegree_pair_le_choose [Fintype V] (H : UniformHypergraph r V) (hr : 2 ≤ r)
    {x y : V} (hxy : x ≠ y) :
    H.codegree {x, y} ≤ (Fintype.card V - 2).choose (r - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, ← H.card_pairLink_eq_codegree]
  have hsub : H.pairLink x y ⊆ (univ \ {x, y}).powersetCard k := fun f hf ↦ by
    rcases mem_pairLink_iff.mp hf with ⟨e, heH, hsub_xy, rfl⟩
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ e) Subset.rfl, by
      rw [card_sdiff_of_subset hsub_xy, H.edge_card e heH, card_pair hxy, Nat.add_sub_cancel]⟩
  calc #(H.pairLink x y) ≤ #((univ \ {x, y}).powersetCard k) := card_le_card hsub
    _ = (#(univ \ ({x, y} : Finset V))).choose k := card_powersetCard _ _
    _ = (Fintype.card V - 2).choose k := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hxy]

/-- **Subset-averaging identity** for induced edge counts: for every finite subset `S : Finset V`
and `r ≤ m ≤ #S`, summing `#(H.induce U).edges` over all `m`-element subsets `U ⊆ S` gives
`#(H.induce S).edges * (#S - r).choose (m - r)`. -/
theorem sum_card_edges_induce_powersetCard (H : UniformHypergraph r V) (S : Finset V)
    {m : ℕ} (hrm : r ≤ m) (hmS : m ≤ #S) :
    ∑ U ∈ S.powersetCard m, #(H.induce U).edges =
      #(H.induce S).edges * (#S - r).choose (m - r) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmS
  have h1 : ∀ U ∈ S.powersetCard m,
      #(H.induce U).edges = ∑ e ∈ (H.induce S).edges, if e ⊆ U then 1 else 0 := fun U hU ↦ by
    have hUS : U ⊆ S := (mem_powersetCard.mp hU).1
    rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext e
    simp only [mem_induce_edges_iff, mem_filter]
    exact ⟨fun ⟨he, heU⟩ ↦ ⟨⟨he, heU.trans hUS⟩, heU⟩, fun ⟨⟨he, _⟩, heU⟩ ↦ ⟨he, heU⟩⟩
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ e ∈ (H.induce S).edges,
      (∑ U ∈ S.powersetCard m, if e ⊆ U then 1 else 0) = (#S - r).choose (m - r) := fun e he ↦ by
    rcases mem_induce_edges_iff.mp he with ⟨heH, heS⟩
    have her : #e = r := H.edge_card e heH
    rw [← sum_filter, ← card_eq_sum_ones]
    have hbij : #{U ∈ S.powersetCard m | e ⊆ U} = #((S \ e).powersetCard (m - r)) := by
      refine card_bij (fun U _ ↦ U \ e) ?_ ?_ ?_
      · intro U hU
        rcases mem_filter.mp hU with ⟨hUm, heU⟩
        rcases mem_powersetCard.mp hUm with ⟨hUS, hUcard⟩
        exact mem_powersetCard.mpr
          ⟨sdiff_subset_sdiff hUS Subset.rfl, by rw [card_sdiff_of_subset heU, hUcard, her]⟩
      · intro U₁ hU₁ U₂ hU₂ hEq
        rw [← union_sdiff_of_subset (mem_filter.mp hU₁).2,
          ← union_sdiff_of_subset (mem_filter.mp hU₂).2, hEq]
      · intro W hW
        rcases mem_powersetCard.mp hW with ⟨hWsub, hWcard⟩
        have hdisj : Disjoint e W := Disjoint.mono_right hWsub disjoint_sdiff_self_right
        refine ⟨e ∪ W, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨union_subset heS (hWsub.trans sdiff_subset), ?_⟩, subset_union_left⟩,
          union_sdiff_cancel_left hdisj⟩
        rw [card_union_of_disjoint hdisj, her, hWcard, Nat.add_sub_of_le hrm]
    rw [hbij, card_powersetCard, card_sdiff_of_subset heS, her, hd]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, hd]

/-- **Averaging supersaturation lower bound**: if every `U ∈ S.powersetCard m` induces at least
`t` hyperedges of `H`, then `(#S).choose m * t ≤ ∑ U ∈ S.powersetCard m, #(H.induce U).edges`. -/
theorem choose_mul_le_sum_card_edges_induce (H : UniformHypergraph r V) (S : Finset V)
    {m t : ℕ} (ht : ∀ U ∈ S.powersetCard m, t ≤ #(H.induce U).edges) :
    (#S).choose m * t ≤ ∑ U ∈ S.powersetCard m, #(H.induce U).edges := by
  calc (#S).choose m * t
      = ∑ _U ∈ S.powersetCard m, t := by rw [sum_const, card_powersetCard, smul_eq_mul]
    _ ≤ ∑ U ∈ S.powersetCard m, #(H.induce U).edges := sum_le_sum ht

/-- **Erdős–Simonovits averaging supersaturation corollary**: if `r ≤ m ≤ #S` and every
`m`-element subset `U` of `S` induces at least `t` hyperedges of `H`, then
`(#S).choose m * t ≤ #(H.induce S).edges * (#S - r).choose (m - r)`. -/
theorem choose_mul_le_card_edges_induce_mul_choose (H : UniformHypergraph r V) (S : Finset V)
    {m t : ℕ} (hrm : r ≤ m) (hmS : m ≤ #S)
    (ht : ∀ U ∈ S.powersetCard m, t ≤ #(H.induce U).edges) :
    (#S).choose m * t ≤ #(H.induce S).edges * (#S - r).choose (m - r) := by
  rw [← H.sum_card_edges_induce_powersetCard S hrm hmS]
  exact H.choose_mul_le_sum_card_edges_induce S ht

end DegreesAndLinks

/-! ### Embeddings -/

section Embeddings

variable {r : ℕ} {U V W : Type*} [DecidableEq V]

/-- A vertex map `f : U → V` is an **embedding** of `F` into `H` if `f` is injective and a
hypergraph homomorphism (`F.IsHom H f`). -/
def IsEmbed (F : UniformHypergraph r U) (H : UniformHypergraph r V) (f : U → V) : Prop :=
  Function.Injective f ∧ F.IsHom H f

/-- Definitional unfolding of `F.IsEmbed H f`. -/
lemma isEmbed_def (F : UniformHypergraph r U) (H : UniformHypergraph r V) (f : U → V) :
    F.IsEmbed H f = (Function.Injective f ∧ F.IsHom H f) := by rfl

/-- Characterization of `F.IsEmbed H f` as injectivity together with `F.IsHom H f`. -/
@[simp, grind =] lemma isEmbed_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {f : U → V} : F.IsEmbed H f ↔ Function.Injective f ∧ F.IsHom H f := Iff.rfl

/-- `F` **embeds** into `H` if there exists an injective homomorphism `f : U → V`. -/
def Embeds (F : UniformHypergraph r U) (H : UniformHypergraph r V) : Prop :=
  ∃ f : U → V, F.IsEmbed H f

/-- Definitional unfolding of `F.Embeds H`. -/
lemma embeds_def (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    F.Embeds H = ∃ f : U → V, F.IsEmbed H f := by rfl

/-- Characterization of `F.Embeds H` as existence of an embedding `f : U → V`. -/
@[simp, grind =] lemma embeds_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    F.Embeds H ↔ ∃ f : U → V, F.IsEmbed H f := Iff.rfl

/-- A vertex map `f : U → V` is an **induced embedding** of `F` into `H` if `f` is injective and
for every `r`-element subset `e ⊆ U`, `e ∈ F.edges ↔ e.image f ∈ H.edges`. -/
def IsInducedEmbed (F : UniformHypergraph r U) (H : UniformHypergraph r V) (f : U → V) : Prop :=
  Function.Injective f ∧ ∀ ⦃e : Finset U⦄, #e = r → (e ∈ F.edges ↔ e.image f ∈ H.edges)

/-- Definitional unfolding of `F.IsInducedEmbed H f`. -/
lemma isInducedEmbed_def (F : UniformHypergraph r U) (H : UniformHypergraph r V) (f : U → V) :
    F.IsInducedEmbed H f =
      (Function.Injective f ∧ ∀ ⦃e : Finset U⦄, #e = r → (e ∈ F.edges ↔ e.image f ∈ H.edges)) := by
  rfl

/-- Characterization of `F.IsInducedEmbed H f`. -/
@[simp, grind =] lemma isInducedEmbed_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {f : U → V} : F.IsInducedEmbed H f ↔
      Function.Injective f ∧ ∀ ⦃e : Finset U⦄, #e = r → (e ∈ F.edges ↔ e.image f ∈ H.edges) :=
  Iff.rfl

/-- Every induced embedding is an embedding. -/
lemma IsInducedEmbed.isEmbed {F : UniformHypergraph r U} {H : UniformHypergraph r V} {f : U → V}
    (hf : F.IsInducedEmbed H f) : F.IsEmbed H f := by
  rcases isInducedEmbed_iff.mp hf with ⟨hinj, hiff⟩
  exact isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ (hiff (F.edge_card e he)).mp he⟩

/-- Every embedding witnesses `F.Embeds H`. -/
lemma IsEmbed.embeds {F : UniformHypergraph r U} {H : UniformHypergraph r V} {f : U → V}
    (hf : F.IsEmbed H f) : F.Embeds H := ⟨f, hf⟩

/-- Embeddings compose under function composition. -/
lemma IsEmbed.comp [DecidableEq W] {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {K : UniformHypergraph r W} {f : U → V} {g : V → W}
    (hg : H.IsEmbed K g) (hf : F.IsEmbed H f) : F.IsEmbed K (g ∘ f) :=
  isEmbed_iff.mpr ⟨(isEmbed_iff.mp hg).1.comp (isEmbed_iff.mp hf).1,
    (isEmbed_iff.mp hg).2.comp (isEmbed_iff.mp hf).2⟩

/-- Induced embeddings compose under function composition. -/
lemma IsInducedEmbed.comp [DecidableEq W] {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {K : UniformHypergraph r W} {f : U → V} {g : V → W}
    (hg : H.IsInducedEmbed K g) (hf : F.IsInducedEmbed H f) : F.IsInducedEmbed K (g ∘ f) := by
  rcases isInducedEmbed_iff.mp hg with ⟨hginj, hgiff⟩
  rcases isInducedEmbed_iff.mp hf with ⟨hfinj, hfiff⟩
  refine isInducedEmbed_iff.mpr ⟨hginj.comp hfinj, fun e he ↦ ?_⟩
  have he' : #(e.image f) = r := by rwa [card_image_of_injective e hfinj]
  rw [hfiff he, hgiff he', image_image]

end Embeddings

/-! ### Equivalence pushforward and bundled isomorphisms -/

section Isomorphism

variable {r : ℕ} {U V W : Type*}

/-- Pushforward `φ_*(F)` of an `r`-uniform hypergraph `F` along a bijection `φ : U ≃ V`, mapping
each hyperedge `e ∈ F.edges` to `e.map φ.toEmbedding`. -/
def mapEquiv (φ : U ≃ V) (F : UniformHypergraph r U) : UniformHypergraph r V where
  edges := F.edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  edge_card e he := by rcases mem_map.mp he with ⟨f, hf, rfl⟩; simpa using F.edge_card f hf

/-- Definitional unfolding of `F.mapEquiv φ`. -/
lemma mapEquiv_def (φ : U ≃ V) (F : UniformHypergraph r U) :
    F.mapEquiv φ = ⟨F.edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding,
      fun e he ↦ by rcases mem_map.mp he with ⟨f, hf, rfl⟩; simpa using F.edge_card f hf⟩ := by rfl

/-- The hyperedge finset of `F.mapEquiv φ` is the `Finset.map` pushforward of `F.edges`. -/
lemma edges_mapEquiv (φ : U ≃ V) (F : UniformHypergraph r U) :
    (F.mapEquiv φ).edges = F.edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding := by rfl

/-- Membership in `(F.mapEquiv φ).edges` via pullback along `φ.symm`. -/
@[simp, grind =] lemma mem_mapEquiv_edges_iff {φ : U ≃ V} {F : UniformHypergraph r U}
    {e : Finset V} : e ∈ (F.mapEquiv φ).edges ↔ e.map φ.symm.toEmbedding ∈ F.edges := by
  rw [edges_mapEquiv, mem_map]
  refine ⟨?_, fun h ↦ ⟨e.map φ.symm.toEmbedding, h, by ext y; simp⟩⟩
  rintro ⟨f, hf, rfl⟩
  have hmap : (f.map φ.toEmbedding).map φ.symm.toEmbedding = f := by ext x; simp
  change (f.map φ.toEmbedding).map φ.symm.toEmbedding ∈ F.edges; rwa [hmap]

/-- A subset `e ⊆ U` maps into `(F.mapEquiv φ).edges` under `φ` iff `e ∈ F.edges`. -/
@[grind =] lemma map_mem_mapEquiv_edges_iff {φ : U ≃ V} {F : UniformHypergraph r U}
    {e : Finset U} : e.map φ.toEmbedding ∈ (F.mapEquiv φ).edges ↔ e ∈ F.edges := by
  rw [mem_mapEquiv_edges_iff]
  have hmap : (e.map φ.toEmbedding).map φ.symm.toEmbedding = e := by ext x; simp
  rw [hmap]

/-- Image formulation of `map_mem_mapEquiv_edges_iff` under `[DecidableEq V]`. -/
lemma image_mem_mapEquiv_edges_iff [DecidableEq V] {φ : U ≃ V} {F : UniformHypergraph r U}
    {e : Finset U} : e.image φ ∈ (F.mapEquiv φ).edges ↔ e ∈ F.edges := by
  have himg : e.image φ = e.map φ.toEmbedding := (map_eq_image φ.toEmbedding e).symm
  rw [himg, map_mem_mapEquiv_edges_iff]

/-- Pushing forward along the identity equivalence leaves `F` unchanged. -/
@[simp, grind =] lemma mapEquiv_id (F : UniformHypergraph r U) :
    F.mapEquiv (Equiv.refl U) = F := by ext e; simp

/-- Pushing forward along `φ` and then `ψ` agrees with pushing forward along `φ.trans ψ`. -/
@[simp, grind =] lemma mapEquiv_trans (φ : U ≃ V) (ψ : V ≃ W) (F : UniformHypergraph r U) :
    (F.mapEquiv φ).mapEquiv ψ = F.mapEquiv (φ.trans ψ) := by
  ext e; rw [mem_mapEquiv_edges_iff, mem_mapEquiv_edges_iff, mem_mapEquiv_edges_iff]
  have hmap : (e.map ψ.symm.toEmbedding).map φ.symm.toEmbedding =
      e.map (φ.trans ψ).symm.toEmbedding := by
    ext x; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.symm_trans_apply]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨ψ.symm w, ⟨w, hw, rfl⟩, rfl⟩
  rw [hmap]

/-- Pushing forward along a bijection preserves the number of hyperedges. -/
@[simp, grind =] lemma card_edges_mapEquiv (φ : U ≃ V) (F : UniformHypergraph r U) :
    #(F.mapEquiv φ).edges = #F.edges := by rw [edges_mapEquiv, card_map]

/-- An **isomorphism** `φ : F.Iso H` between `r`-uniform hypergraphs `F` on `U` and `H` on `V`:
a bijection `U ≃ V` preserving and reflecting membership on all `r`-element vertex subsets. -/
@[ext] structure Iso (F : UniformHypergraph r U) (H : UniformHypergraph r V) extends U ≃ V where
  /-- An `r`-element subset `e ⊆ U` is an edge of `F` iff `e.map toEquiv.toEmbedding` is an edge of
  `H`. -/
  mem_edges_iff :
    ∀ ⦃e : Finset U⦄, #e = r → (e ∈ F.edges ↔ e.map toEquiv.toEmbedding ∈ H.edges)

/-- Hypergraph isomorphisms coerce to vertex functions `U → V`. -/
instance instFunLikeIso (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    FunLike (F.Iso H) U V where
  coe φ := φ.toEquiv
  coe_injective := by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h; obtain rfl : e₁ = e₂ := DFunLike.coe_injective h; rfl

/-- Hypergraph isomorphisms form an `EquivLike` family of bijections `U ≃ V`. -/
instance instEquivLikeIso (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    EquivLike (F.Iso H) U V :=
  ⟨fun φ ↦ φ.toEquiv, fun φ ↦ φ.toEquiv.symm, fun φ ↦ φ.toEquiv.left_inv,
   fun φ ↦ φ.toEquiv.right_inv, fun _ _ h _ ↦ DFunLike.coe_injective h⟩

/-- Coercion of `φ.toEquiv` as a function agrees with coercion of `φ : F.Iso H`. -/
@[simp] lemma Iso.coe_toEquiv {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) : (φ.toEquiv : U → V) = φ := by rfl

/-- Image formulation of `Iso.mem_edges_iff` when `[DecidableEq V]` is available. -/
lemma Iso.mem_edges_image_iff [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) {e : Finset U} (he : #e = r) :
    e ∈ F.edges ↔ e.image φ ∈ H.edges := by
  have himg : e.image φ = e.map φ.toEquiv.toEmbedding := by
    rw [← Iso.coe_toEquiv]; exact (map_eq_image φ.toEquiv.toEmbedding e).symm
  rw [himg]; exact φ.mem_edges_iff he

/-- Unconditional edge-preservation equivalence for `φ : F.Iso H` on arbitrary finsets `e ⊆ U`. -/
@[simp, grind =] lemma Iso.map_mem_edges_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) {e : Finset U} :
    e.map φ.toEquiv.toEmbedding ∈ H.edges ↔ e ∈ F.edges := by
  by_cases her : #e = r
  · exact (φ.mem_edges_iff her).symm
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd (F.edge_card e h) her⟩
    have hcard := H.edge_card _ h; rw [card_map] at hcard; exact absurd hcard her

/-- The identity isomorphism of an `r`-uniform hypergraph `F`. -/
def Iso.refl (F : UniformHypergraph r U) : F.Iso F := ⟨Equiv.refl U, fun _ _ ↦ by simp⟩

/-- The underlying equivalence of `Iso.refl F` is `Equiv.refl U`. -/
@[simp, grind =] lemma Iso.refl_toEquiv (F : UniformHypergraph r U) :
    (Iso.refl F).toEquiv = Equiv.refl U := by rfl

/-- Applying `Iso.refl F` fixes every vertex `u : U`. -/
@[simp, grind =] lemma Iso.refl_apply (F : UniformHypergraph r U) (u : U) :
    Iso.refl F u = u := by rfl

/-- The inverse isomorphism `φ.symm : H.Iso F` of `φ : F.Iso H`. -/
def Iso.symm {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) : H.Iso F where
  toEquiv := φ.toEquiv.symm
  mem_edges_iff e he := by
    have he' : #(e.map φ.toEquiv.symm.toEmbedding) = r := by simpa using he
    rw [φ.mem_edges_iff he']
    have hmap : (e.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = e := by ext v; simp
    rw [hmap]

/-- The underlying equivalence of `φ.symm` is `φ.toEquiv.symm`. -/
@[simp, grind =] lemma Iso.symm_toEquiv {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) : φ.symm.toEquiv = φ.toEquiv.symm := by rfl

/-- Taking the inverse isomorphism twice recovers `φ`. -/
@[simp, grind =] lemma Iso.symm_symm {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) : φ.symm.symm = φ := by rfl

/-- Composition `φ.trans ψ : F.Iso H` of isomorphisms `φ : F.Iso G` and `ψ : G.Iso H`. -/
def Iso.trans {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (φ : F.Iso G) (ψ : G.Iso H) : F.Iso H where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  mem_edges_iff e he := by
    have he' : #(e.map φ.toEquiv.toEmbedding) = r := by simpa using he
    rw [φ.mem_edges_iff he, ψ.mem_edges_iff he']
    have hmap : (e.map φ.toEquiv.toEmbedding).map ψ.toEquiv.toEmbedding =
        e.map (φ.toEquiv.trans ψ.toEquiv).toEmbedding := by
      ext w; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨φ.toEquiv u, ⟨u, hu, rfl⟩, rfl⟩
    rw [hmap]

/-- The underlying equivalence of `φ.trans ψ` is `φ.toEquiv.trans ψ.toEquiv`. -/
@[simp, grind =] lemma Iso.trans_toEquiv {F : UniformHypergraph r U} {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} (φ : F.Iso G) (ψ : G.Iso H) :
    (φ.trans ψ).toEquiv = φ.toEquiv.trans ψ.toEquiv := by rfl

/-- Applying `φ.trans ψ` evaluates `ψ (φ u)`. -/
@[simp, grind =] lemma Iso.trans_apply {F : UniformHypergraph r U} {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} (φ : F.Iso G) (ψ : G.Iso H) (u : U) :
    (φ.trans ψ) u = ψ (φ u) := by rfl

/-- The canonical isomorphism `F.Iso (F.mapEquiv φ)` induced by any bijection `φ : U ≃ V`. -/
def isoMapEquiv (φ : U ≃ V) (F : UniformHypergraph r U) : F.Iso (F.mapEquiv φ) :=
  ⟨φ, fun _ _ ↦ map_mem_mapEquiv_edges_iff.symm⟩

/-- The underlying equivalence of `F.isoMapEquiv φ` is `φ`. -/
@[simp, grind =] lemma isoMapEquiv_toEquiv (φ : U ≃ V) (F : UniformHypergraph r U) :
    (F.isoMapEquiv φ).toEquiv = φ := by rfl

/-- Applying `F.isoMapEquiv φ` evaluates `φ u`. -/
@[simp, grind =] lemma isoMapEquiv_apply (φ : U ≃ V) (F : UniformHypergraph r U) (u : U) :
    F.isoMapEquiv φ u = φ u := by rfl

/-- Pushing `F` forward along `φ.toEquiv` for an isomorphism `φ : F.Iso H` yields `H`. -/
lemma Iso.mapEquiv_eq {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.mapEquiv φ.toEquiv = H := by
  ext e; rw [mem_mapEquiv_edges_iff, ← φ.symm.map_mem_edges_iff, Iso.symm_toEquiv]

/-- Two `r`-uniform hypergraphs `F` and `H` are **isomorphic** (`F.IsIso H`) if `F.Iso H` is
nonempty. -/
def IsIso (F : UniformHypergraph r U) (H : UniformHypergraph r V) : Prop := Nonempty (F.Iso H)

/-- Definitional unfolding of `F.IsIso H`. -/
lemma isIso_def (F : UniformHypergraph r U) (H : UniformHypergraph r V) :
    F.IsIso H = Nonempty (F.Iso H) := by rfl

/-- Characterization of `F.IsIso H` as nonemptiness of `F.Iso H`. -/
@[simp, grind =] lemma isIso_iff {F : UniformHypergraph r U} {H : UniformHypergraph r V} :
    F.IsIso H ↔ Nonempty (F.Iso H) := Iff.rfl

/-- Hypergraph isomorphism is reflexive. -/
lemma isIso_refl (F : UniformHypergraph r U) : F.IsIso F := ⟨Iso.refl F⟩

/-- Hypergraph isomorphism is symmetric. -/
lemma IsIso.symm {F : UniformHypergraph r U} {H : UniformHypergraph r V} (h : F.IsIso H) :
    H.IsIso F := let ⟨φ⟩ := h; ⟨φ.symm⟩

/-- Hypergraph isomorphism is transitive. -/
lemma IsIso.trans {F : UniformHypergraph r U} {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} (h₁ : F.IsIso G) (h₂ : G.IsIso H) :
    F.IsIso H := let ⟨φ⟩ := h₁; let ⟨ψ⟩ := h₂; ⟨φ.trans ψ⟩

/-- On a fixed vertex type `V`, `UniformHypergraph.IsIso` is an equivalence relation. -/
theorem isIso_equivalence : Equivalence (@IsIso r V V) :=
  ⟨isIso_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Every isomorphism `φ : F.Iso H` is an induced embedding of `F` into `H`. -/
theorem Iso.isInducedEmbed [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) : F.IsInducedEmbed H φ :=
  isInducedEmbed_iff.mpr ⟨EquivLike.injective φ, fun _ he ↦ φ.mem_edges_image_iff he⟩

/-- Isomorphic `r`-uniform hypergraphs have the same number of hyperedges. -/
theorem Iso.card_edges_eq {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    #F.edges = #H.edges := by rw [← φ.mapEquiv_eq, card_edges_mapEquiv]

/-- Isomorphic `r`-uniform hypergraphs on finite vertex types have equal rational edge density. -/
theorem Iso.edgeDensity_eq [Fintype U] [Fintype V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) : F.edgeDensity = H.edgeDensity := by
  rw [edgeDensity_def, edgeDensity_def, φ.card_edges_eq, Fintype.card_congr φ.toEquiv]

/-- An isomorphism `φ : F.Iso H` preserves vertex degrees: `H.degree (φ u) = F.degree u`. -/
theorem Iso.degree_eq [DecidableEq U] [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) (u : U) : H.degree (φ u) = F.degree u := by
  rw [degree_def, degree_def]
  refine card_bij (fun e _ ↦ e.map φ.toEquiv.symm.toEmbedding) ?_
    (fun _ _ _ _ hEq ↦ (Finset.mapEmbedding φ.toEquiv.symm.toEmbedding).injective hEq) ?_
  · intro e he
    rcases mem_incEdges_iff.mp he with ⟨heH, hφu⟩
    exact mem_incEdges_iff.mpr ⟨(φ.symm.map_mem_edges_iff (e := e)).mpr heH,
      mem_map.mpr ⟨φ u, hφu, φ.toEquiv.symm_apply_apply u⟩⟩
  · intro f hf
    rcases mem_incEdges_iff.mp hf with ⟨hfF, hu⟩
    refine ⟨f.map φ.toEquiv.toEmbedding,
      mem_incEdges_iff.mpr ⟨φ.map_mem_edges_iff.mpr hfF, mem_map.mpr ⟨u, hu, rfl⟩⟩, ?_⟩
    ext x; simp only [mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hvy⟩ ↦ (φ.toEquiv.symm_apply_apply y).symm.trans hvy ▸ hy,
      fun hx ↦ ⟨φ.toEquiv x, ⟨x, hx, rfl⟩, φ.toEquiv.symm_apply_apply x⟩⟩

private lemma Iso.image_degree_eq [DecidableEq U] [Fintype U] [DecidableEq V] [Fintype V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    univ.image F.degree = univ.image H.degree := by
  ext d; simp only [mem_image, mem_univ, true_and]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨φ u, (φ.degree_eq u).trans hu⟩, fun ⟨v, hv⟩ ↦ ⟨φ.toEquiv.symm v, ?_⟩⟩
  have h := φ.degree_eq (φ.toEquiv.symm v)
  rw [← Iso.coe_toEquiv, φ.toEquiv.apply_symm_apply] at h; exact h.symm.trans hv

/-- Isomorphic `r`-uniform hypergraphs on nonempty finite vertex types have equal minimum vertex
degrees. -/
theorem Iso.minDegree_eq [DecidableEq U] [Fintype U] [Nonempty U]
    [DecidableEq V] [Fintype V] [Nonempty V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.minDegree = H.minDegree := by simp only [minDegree_def, φ.image_degree_eq]

/-- Isomorphic `r`-uniform hypergraphs on nonempty finite vertex types have equal maximum vertex
degrees. -/
theorem Iso.maxDegree_eq [DecidableEq U] [Fintype U] [Nonempty U]
    [DecidableEq V] [Fintype V] [Nonempty V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H) :
    F.maxDegree = H.maxDegree := by simp only [maxDegree_def, φ.image_degree_eq]

end Isomorphism

/-! ### Edit distance and `s`-closeness -/

section EditDistance

variable {r : ℕ}

/-- The **edit distance** `d_∆(G, H) = #(G.edges ∆ H.edges)` between two `r`-uniform hypergraphs on
the same vertex type `V`. -/
def editDist {V : Type*} [DecidableEq V] (G H : UniformHypergraph r V) : ℕ := #(G.edges ∆ H.edges)

/-- Definitional unfolding of `G.editDist H`. -/
lemma editDist_def {V : Type*} [DecidableEq V] (G H : UniformHypergraph r V) :
    G.editDist H = #(G.edges ∆ H.edges) := by rfl

/-- The edit distance from any `r`-uniform hypergraph to itself is `0`. -/
@[simp, grind =] lemma editDist_self {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) :
    H.editDist H = 0 := by simp [editDist_def]

/-- Two `r`-uniform hypergraphs on `V` have edit distance `0` if and only if they are equal. -/
@[simp, grind =] theorem editDist_eq_zero_iff {V : Type*} [DecidableEq V]
    {G H : UniformHypergraph r V} : G.editDist H = 0 ↔ G = H := by
  rw [editDist_def, card_eq_zero, symmDiff_eq_empty]
  exact ⟨UniformHypergraph.ext, fun h ↦ congrArg edges h⟩

/-- Symmetry of hypergraph edit distance: `G.editDist H = H.editDist G`. -/
theorem editDist_comm {V : Type*} [DecidableEq V] (G H : UniformHypergraph r V) :
    G.editDist H = H.editDist G := by rw [editDist_def, editDist_def, symmDiff_comm]

/-- Triangle inequality for hypergraph edit distance:
`F.editDist H ≤ F.editDist G + G.editDist H`. -/
theorem editDist_triangle {V : Type*} [DecidableEq V] (F G H : UniformHypergraph r V) :
    F.editDist H ≤ F.editDist G + G.editDist H := by
  rw [editDist_def, editDist_def, editDist_def]
  exact (card_le_card (symmDiff_triangle F.edges G.edges H.edges)).trans (card_union_le _ _)

/-- Pushing two `r`-uniform hypergraphs forward along a bijection `φ : U ≃ V` preserves their edit
distance. -/
theorem editDist_mapEquiv {U V : Type*} [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (F G : UniformHypergraph r U) :
    (F.mapEquiv φ).editDist (G.mapEquiv φ) = F.editDist G := by
  rw [editDist_def, editDist_def, edges_mapEquiv, edges_mapEquiv]
  have hmap : (F.edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding) ∆
      (G.edges.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding) =
      (F.edges ∆ G.edges).map (Finset.mapEmbedding φ.toEmbedding).toEmbedding := by
    ext e; simp only [mem_symmDiff, mem_map]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨f, hf, rfl⟩, hnot⟩ | ⟨⟨f, hf, rfl⟩, hnot⟩)
      · exact ⟨f, Or.inl ⟨hf, fun hfG ↦ hnot ⟨f, hfG, rfl⟩⟩, rfl⟩
      · exact ⟨f, Or.inr ⟨hf, fun hfF ↦ hnot ⟨f, hfF, rfl⟩⟩, rfl⟩
    · rintro ⟨f, hf | hf, rfl⟩
      · exact Or.inl ⟨⟨f, hf.1, rfl⟩, fun ⟨f', hf', hEq⟩ ↦
          hf.2 ((Finset.mapEmbedding φ.toEmbedding).injective hEq ▸ hf')⟩
      · exact Or.inr ⟨⟨f, hf.1, rfl⟩, fun ⟨f', hf', hEq⟩ ↦
          hf.2 ((Finset.mapEmbedding φ.toEmbedding).injective hEq ▸ hf')⟩
  rw [hmap, card_map]

/-- **Rational edge-density Lipschitz bound**: on any finite vertex type `V`,
`|G.edgeDensity - H.edgeDensity| * (|V|.choose r : ℚ) ≤ (G.editDist H : ℚ)`. -/
theorem abs_edgeDensity_sub_mul_choose_le_editDist {V : Type*} [DecidableEq V] [Fintype V]
    (G H : UniformHypergraph r V) :
    |G.edgeDensity - H.edgeDensity| * ((Fintype.card V).choose r : ℚ) ≤ (G.editDist H : ℚ) := by
  by_cases hr : Fintype.card V < r
  · rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
  · have hpos : (0 : ℚ) < ((Fintype.card V).choose r : ℚ) :=
      by exact_mod_cast Nat.choose_pos (not_lt.mp hr)
    rw [edgeDensity_def, edgeDensity_def, ← sub_div, abs_div, abs_of_pos hpos,
      div_mul_cancel₀ _ hpos.ne']
    have hsdiff {A B : Finset (Finset V)} : #A ≤ #B + #(A \ B) :=
      (card_le_card fun e he ↦ if heB : e ∈ B then mem_union_left _ heB
        else mem_union_right _ (mem_sdiff.mpr ⟨he, heB⟩)).trans (card_union_le _ _)
    have hsymm : G.editDist H = #(G.edges \ H.edges) + #(H.edges \ G.edges) := by
      rw [editDist_def, Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    have hq1 : (#G.edges : ℚ) ≤ (#H.edges : ℚ) + (#(G.edges \ H.edges) : ℚ) :=
      by exact_mod_cast hsdiff
    have hq2 : (#H.edges : ℚ) ≤ (#G.edges : ℚ) + (#(H.edges \ G.edges) : ℚ) :=
      by exact_mod_cast hsdiff
    have hqsymm : (G.editDist H : ℚ) =
        (#(G.edges \ H.edges) : ℚ) + (#(H.edges \ G.edges) : ℚ) := by exact_mod_cast hsymm
    rw [abs_le]; constructor <;> linarith

/-- Two `r`-uniform hypergraphs `F` (on `U`) and `H` (on `V`) are **`s`-close** (`F.IsClose s H`) if
there exists a bijection `φ : U ≃ V` such that `(F.mapEquiv φ).editDist H ≤ s`. -/
def IsClose {U V : Type*} [DecidableEq V] (s : ℕ) (F : UniformHypergraph r U)
    (H : UniformHypergraph r V) : Prop := ∃ φ : U ≃ V, (F.mapEquiv φ).editDist H ≤ s

/-- Definitional unfolding of `F.IsClose s H`. -/
lemma isClose_def {U V : Type*} [DecidableEq V] (s : ℕ) (F : UniformHypergraph r U)
    (H : UniformHypergraph r V) : F.IsClose s H = ∃ φ : U ≃ V, (F.mapEquiv φ).editDist H ≤ s := by
  rfl

/-- Two `r`-uniform hypergraphs `F` and `H` are `0`-close if and only if they are isomorphic. -/
theorem isClose_zero_iff_isIso {U V : Type*} [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} : F.IsClose 0 H ↔ F.IsIso H := by
  rw [isClose_def, isIso_iff]
  refine ⟨fun ⟨φ, hle⟩ ↦ ⟨editDist_eq_zero_iff.mp (Nat.le_zero.mp hle) ▸ F.isoMapEquiv φ⟩, ?_⟩
  rintro ⟨φ⟩; exact ⟨φ.toEquiv, by simp [φ.mapEquiv_eq]⟩

/-- Triangle additivity of `s`-closeness: if `F` is `s₁`-close to `G` and `G` is `s₂`-close to `H`,
then `F` is `(s₁ + s₂)`-close to `H`. -/
theorem IsClose.trans {U V W : Type*} [DecidableEq V] [DecidableEq W] {s₁ s₂ : ℕ}
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h₁ : F.IsClose s₁ G) (h₂ : G.IsClose s₂ H) : F.IsClose (s₁ + s₂) H := by
  rcases h₁ with ⟨φ, hφ⟩; rcases h₂ with ⟨ψ, hψ⟩
  refine ⟨φ.trans ψ, ?_⟩
  rw [← mapEquiv_trans]
  have htri := editDist_triangle ((F.mapEquiv φ).mapEquiv ψ) (G.mapEquiv ψ) H
  rw [editDist_mapEquiv] at htri; exact htri.trans (Nat.add_le_add hφ hψ)

end EditDistance

/-! ### Strong independent sets and Alon–Spencer probabilistic alteration -/

section StrongIndep

variable {r : ℕ} {V : Type*}

/-- A finite vertex subset `I : Finset V` is a **strong independent set** of `H` if no hyperedge
`e ∈ H.edges` satisfies `e ⊆ I`. -/
def IsStrongIndep (H : UniformHypergraph r V) (I : Finset V) : Prop := ∀ e ∈ H.edges, ¬ e ⊆ I

/-- Definitional unfolding of `H.IsStrongIndep I`. -/
lemma isStrongIndep_def (H : UniformHypergraph r V) (I : Finset V) :
    H.IsStrongIndep I = ∀ e ∈ H.edges, ¬ e ⊆ I := by rfl

/-- Characterization of `H.IsStrongIndep I`. -/
@[simp, grind =] lemma isStrongIndep_iff {H : UniformHypergraph r V} {I : Finset V} :
    H.IsStrongIndep I ↔ ∀ e ∈ H.edges, ¬ e ⊆ I := Iff.rfl

/-- When `1 ≤ r`, `∅` is a strong independent set of every `r`-uniform hypergraph. -/
lemma isStrongIndep_empty (H : UniformHypergraph r V) (hr : 1 ≤ r) : H.IsStrongIndep ∅ := by
  intro e he hsub
  have hcard : #e = r := H.edge_card e he
  rw [subset_empty.mp hsub, card_empty] at hcard; omega

/-- Strong independent sets are closed downwards under subset inclusion. -/
lemma IsStrongIndep.subset {H : UniformHypergraph r V} {I J : Finset V}
    (hJ : H.IsStrongIndep J) (hIJ : I ⊆ J) : H.IsStrongIndep I :=
  fun e he heI ↦ hJ e he (heI.trans hIJ)

/-- The induced subhypergraph `H.induce I` has no hyperedges iff `I` is strongly independent. -/
@[simp] lemma isStrongIndep_induce_edges_eq_empty_iff [DecidableEq V] {H : UniformHypergraph r V}
    {I : Finset V} : (H.induce I).edges = ∅ ↔ H.IsStrongIndep I := by
  simp [eq_empty_iff_forall_notMem, IsStrongIndep]

end StrongIndep

section Alteration

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The product **Bernoulli subset weight** `w_q(Q) = q ^ #Q * (1 - q) ^ #(univ \ Q)` on subsets
`Q : Finset V` of a finite ground type `V` with retention parameter `q : ℝ`. -/
def bernoulliWeight (q : ℝ) (Q : Finset V) : ℝ := q ^ #Q * (1 - q) ^ #(univ \ Q)

/-- Definitional unfolding of `bernoulliWeight q Q`. -/
lemma bernoulliWeight_def (q : ℝ) (Q : Finset V) :
    bernoulliWeight q Q = q ^ #Q * (1 - q) ^ #(univ \ Q) := by rfl

/-- For `0 ≤ q ≤ 1`, every Bernoulli subset weight `bernoulliWeight q Q` is nonnegative. -/
lemma bernoulliWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (Q : Finset V) :
    0 ≤ bernoulliWeight q Q := by
  rw [bernoulliWeight_def]; exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)

/-- **Superset marginal identity**: for any fixed subset `A : Finset V` and any `q : ℝ`, summing
`bernoulliWeight q Q` over all `Q : Finset V` containing `A` equals `q ^ #A`. -/
theorem sum_bernoulliWeight_superset (A : Finset V) (q : ℝ) :
    (∑ Q : Finset V with A ⊆ Q, bernoulliWeight q Q) = q ^ #A := by
  have hbij : (∑ Q : Finset V with A ⊆ Q, bernoulliWeight q Q) =
      ∑ R ∈ (univ \ A).powerset, bernoulliWeight q (A ∪ R) := by
    refine sum_bij (fun Q _ ↦ Q \ A)
      (fun Q _ ↦ mem_powerset.mpr (sdiff_subset_sdiff (subset_univ Q) Subset.rfl)) ?_ ?_
      fun Q hQ ↦ by rw [union_sdiff_of_subset (mem_filter.mp hQ).2]
    · intro Q₁ hQ₁ Q₂ hQ₂ hEq
      rw [← union_sdiff_of_subset (mem_filter.mp hQ₁).2,
        ← union_sdiff_of_subset (mem_filter.mp hQ₂).2, hEq]
    · intro R hR
      have hdisj : Disjoint A R :=
        Disjoint.mono_right (mem_powerset.mp hR) disjoint_sdiff_self_right
      exact ⟨A ∪ R, mem_filter.mpr ⟨mem_univ _, subset_union_left⟩, union_sdiff_cancel_left hdisj⟩
  have hterm : ∀ R ∈ (univ \ A).powerset,
      bernoulliWeight q (A ∪ R) = q ^ #A * (q ^ #R * (1 - q) ^ (#(univ \ A) - #R)) := fun R hR ↦ by
    have hsub : R ⊆ univ \ A := mem_powerset.mp hR
    have hdisj : Disjoint A R := Disjoint.mono_right hsub disjoint_sdiff_self_right
    have hsdiff : univ \ (A ∪ R) = (univ \ A) \ R := by rw [← sdiff_sdiff_left]
    rw [bernoulliWeight_def, card_union_of_disjoint hdisj, pow_add, hsdiff,
      card_sdiff_of_subset hsub, mul_assoc]
  have hbinom : ∑ k ∈ range (#(univ \ A) + 1),
      (#(univ \ A)).choose k • (q ^ k * (1 - q) ^ (#(univ \ A) - k)) = 1 := by
    calc ∑ k ∈ range (#(univ \ A) + 1),
          (#(univ \ A)).choose k • (q ^ k * (1 - q) ^ (#(univ \ A) - k))
        = (q + (1 - q)) ^ #(univ \ A) := by
          rw [add_pow]; exact sum_congr rfl fun k _ ↦ by rw [nsmul_eq_mul, mul_comm]
      _ = 1 := by rw [add_sub_cancel, one_pow]
  rw [hbij, sum_congr rfl hterm, ← mul_sum,
    sum_powerset_apply_card (fun k ↦ q ^ k * (1 - q) ^ (#(univ \ A) - k)), hbinom, mul_one]

/-- **Total-mass normalization**: `∑ Q : Finset V, bernoulliWeight q Q = 1`. -/
@[simp, grind =] theorem sum_bernoulliWeight_eq_one (q : ℝ) :
    (∑ Q : Finset V, bernoulliWeight q Q) = 1 := by
  simpa using sum_bernoulliWeight_superset (∅ : Finset V) q

/-- **First-moment vertex count**: the Bernoulli-weighted expectation of `#Q` is `q * |V|`. -/
theorem sum_bernoulliWeight_mul_card (q : ℝ) :
    (∑ Q : Finset V, bernoulliWeight q Q * (#Q : ℝ)) = q * (Fintype.card V : ℝ) := by
  have hcard (Q : Finset V) :
      (#Q : ℝ) = ∑ v : V, if ({v} : Finset V) ⊆ Q then (1 : ℝ) else 0 := by
    simp [singleton_subset_iff]
  simp_rw [hcard, mul_sum, mul_ite, mul_one, mul_zero]; rw [sum_comm]
  have hv (v : V) :
      (∑ Q : Finset V, if ({v} : Finset V) ⊆ Q then bernoulliWeight q Q else 0) = q := by
    rw [← sum_filter, sum_bernoulliWeight_superset]; simp
  simp_rw [hv, sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- **First-moment induced hyperedge count**: for an `r`-uniform hypergraph `H` on `V`, the
Bernoulli-weighted expectation of `#(H.induce Q).edges` is `q ^ r * #H.edges`. -/
theorem sum_bernoulliWeight_mul_card_edges_induce {r : ℕ} (H : UniformHypergraph r V) (q : ℝ) :
    (∑ Q : Finset V, bernoulliWeight q Q * (#(H.induce Q).edges : ℝ)) =
      q ^ r * (#H.edges : ℝ) := by
  have hcard (Q : Finset V) :
      (#(H.induce Q).edges : ℝ) = ∑ e ∈ H.edges, if e ⊆ Q then (1 : ℝ) else 0 := by
    rw [edges_induce, card_eq_sum_ones, sum_filter]; push_cast; rfl
  simp_rw [hcard, mul_sum, mul_ite, mul_one, mul_zero]; rw [sum_comm]
  have he : ∀ e ∈ H.edges,
      (∑ Q : Finset V, if e ⊆ Q then bernoulliWeight q Q else 0) = q ^ r := fun e heH ↦ by
    rw [← sum_filter, sum_bernoulliWeight_superset, H.edge_card e heH]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_comm]

end Alteration

/-- **Alon–Spencer probabilistic hypergraph alteration**: for every `r`-uniform hypergraph `H` on a
finite vertex type `V` with `1 ≤ r` and every parameter `q ∈ [0, 1]`, there exists a strong
independent set `I : Finset V` of `H` satisfying `q * |V| - q ^ r * #H.edges ≤ #I`. -/
theorem exists_isStrongIndep_card_ge {r : ℕ} {V : Type*} [Fintype V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ I : Finset V, H.IsStrongIndep I ∧
      q * (Fintype.card V : ℝ) - q ^ r * (#H.edges : ℝ) ≤ (#I : ℝ) := by
  classical
  have hexp : (∑ Q : Finset V, bernoulliWeight q Q * ((#Q : ℝ) - (#(H.induce Q).edges : ℝ))) =
      q * (Fintype.card V : ℝ) - q ^ r * (#H.edges : ℝ) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, sum_bernoulliWeight_mul_card, sum_bernoulliWeight_mul_card_edges_induce]
  have hQ0 : ∃ Q₀ : Finset V,
      q * (Fintype.card V : ℝ) - q ^ r * (#H.edges : ℝ) ≤
        (#Q₀ : ℝ) - (#(H.induce Q₀).edges : ℝ) := by
    by_contra! hlt
    have hex_pos : ∃ Q ∈ (univ : Finset (Finset V)), 0 < bernoulliWeight q Q := by
      by_contra! hnonpos
      have h1 : (∑ Q : Finset V, bernoulliWeight q Q) = 0 := sum_eq_zero fun Q _ ↦
        le_antisymm (hnonpos Q (mem_univ Q)) (bernoulliWeight_nonneg hq0 hq1 Q)
      rw [sum_bernoulliWeight_eq_one] at h1; linarith
    rcases hex_pos with ⟨Q₁, hQ₁, hpos⟩
    have hstrict := calc
      (∑ Q : Finset V, bernoulliWeight q Q * ((#Q : ℝ) - (#(H.induce Q).edges : ℝ)))
          < ∑ Q : Finset V,
              bernoulliWeight q Q * (q * (Fintype.card V : ℝ) - q ^ r * (#H.edges : ℝ)) :=
            sum_lt_sum (fun Q _ ↦ mul_le_mul_of_nonneg_left (hlt Q).le
              (bernoulliWeight_nonneg hq0 hq1 Q)) ⟨Q₁, hQ₁, mul_lt_mul_of_pos_left (hlt Q₁) hpos⟩
      _ = q * (Fintype.card V : ℝ) - q ^ r * (#H.edges : ℝ) := by
            rw [← sum_mul, sum_bernoulliWeight_eq_one, one_mul]
    linarith
  rcases hQ0 with ⟨Q₀, hQ₀⟩
  have hne_edge : ∀ e ∈ (H.induce Q₀).edges, e.Nonempty := fun e he ↦ by
    rw [← card_pos, H.edge_card e (mem_induce_edges_iff.mp he).1]; omega
  let pick : (e : Finset V) → e ∈ (H.induce Q₀).edges → V := fun e he ↦ (hne_edge e he).choose
  have hpick_mem : ∀ e (he : e ∈ (H.induce Q₀).edges), pick e he ∈ e :=
    fun e he ↦ (hne_edge e he).choose_spec
  let D : Finset V := (H.induce Q₀).edges.attach.image fun x ↦ pick x.1 x.2
  have hDQ₀ : D ⊆ Q₀ := fun v hv ↦ by
    rcases mem_image.mp hv with ⟨⟨e, he⟩, _, rfl⟩
    exact (mem_induce_edges_iff.mp he).2 (hpick_mem e he)
  refine ⟨Q₀ \ D, fun e heH heSub ↦ ?_, ?_⟩
  · have heQ₀ : e ∈ (H.induce Q₀).edges := mem_induce_edges_iff.mpr ⟨heH, heSub.trans sdiff_subset⟩
    exact (mem_sdiff.mp (heSub (hpick_mem e heQ₀))).2
      (mem_image.mpr ⟨⟨e, heQ₀⟩, mem_attach _ _, rfl⟩)
  · have hcardD : (#D : ℝ) ≤ (#(H.induce Q₀).edges : ℝ) :=
      by exact_mod_cast card_image_le.trans_eq card_attach
    have hle_nat : (#Q₀ : ℝ) - (#(H.induce Q₀).edges : ℝ) ≤ (#(Q₀ \ D) : ℝ) := by
      rw [card_sdiff_of_subset hDQ₀, Nat.cast_sub (card_le_card hDQ₀)]; linarith
    exact hQ₀.trans hle_nat

/-! ### Non-vacuity and separation witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- The single-edge `2`-uniform hypergraph `{{0, 1}}` on `Fin 3`. -/
def singleEdgeFin3 : UniformHypergraph 2 (Fin 3) :=
  ⟨{{0, 1}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩

/-- The hyperedge finset of `singleEdgeFin3` is `{{0, 1}}`. -/
@[simp] lemma edges_singleEdgeFin3 : singleEdgeFin3.edges = {{0, 1}} := by rfl

/-- The single-edge `2`-uniform hypergraph `{{1, 2}}` on `Fin 3`. -/
def shiftedEdgeFin3 : UniformHypergraph 2 (Fin 3) :=
  ⟨{{1, 2}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩

/-- The hyperedge finset of `shiftedEdgeFin3` is `{{1, 2}}`. -/
@[simp] lemma edges_shiftedEdgeFin3 : shiftedEdgeFin3.edges = {{1, 2}} := by rfl

/-- Positive and negative witnesses on `Fin 3` and `Fin 4` separating `IsEmbed` and
`IsInducedEmbed`. -/
theorem exists_nontrivial_isEmbed_and_isInducedEmbed_witnesses :
    singleEdgeFin3.IsEmbed (complete 2 (Fin 4)) Fin.castSucc ∧
      ¬ singleEdgeFin3.IsInducedEmbed (complete 2 (Fin 4)) Fin.castSucc ∧
      (complete 2 (Fin 3)).IsInducedEmbed (complete 2 (Fin 4)) Fin.castSucc ∧
      ¬ singleEdgeFin3.Embeds (empty 2 (Fin 4)) := by
  refine ⟨isEmbed_iff.mpr
    ⟨Fin.castSucc_injective 3, isHom_complete_right_of_injective (Fin.castSucc_injective 3)⟩,
    fun h ↦ ?_, isInducedEmbed_iff.mpr ⟨Fin.castSucc_injective 3, fun e _ ↦ by
      rw [mem_edges_complete, mem_edges_complete,
        card_image_of_injective e (Fin.castSucc_injective 3)]⟩, ?_⟩
  · have hcard : #({0, 2} : Finset (Fin 3)) = 2 := by decide
    have hmem_rhs : ({0, 2} : Finset (Fin 3)).image Fin.castSucc ∈ (complete 2 (Fin 4)).edges := by
      rw [mem_edges_complete, card_image_of_injective _ (Fin.castSucc_injective 3)]; exact hcard
    have hmem_lhs := ((isInducedEmbed_iff.mp h).2 hcard).mpr hmem_rhs
    rw [edges_singleEdgeFin3, mem_singleton] at hmem_lhs
    exact (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1}) hmem_lhs
  · rintro ⟨f, hf⟩
    have himg := (isEmbed_iff.mp hf).2.image_mem (by simp : ({0, 1} : Finset (Fin 3)) ∈ _)
    rw [edges_empty] at himg; exact notMem_empty _ himg

/-- Positive and negative witnesses on `Fin 3` for `IsIso`. -/
theorem exists_nontrivial_isIso_and_not_isIso :
    singleEdgeFin3 ≠ shiftedEdgeFin3 ∧
      singleEdgeFin3.IsIso shiftedEdgeFin3 ∧
      ¬ singleEdgeFin3.IsIso (empty 2 (Fin 3)) := by
  refine ⟨fun hEq ↦ ?_, ⟨⟨Equiv.addRight 1, fun e _ ↦ ?_⟩⟩, fun ⟨φ⟩ ↦ ?_⟩
  · have hmem : ({0, 1} : Finset (Fin 3)) ∈ shiftedEdgeFin3.edges := by rw [← hEq]; simp
    rw [edges_shiftedEdgeFin3, mem_singleton] at hmem
    exact (by decide : ({0, 1} : Finset (Fin 3)) ≠ {1, 2}) hmem
  · rw [edges_singleEdgeFin3, edges_shiftedEdgeFin3, mem_singleton, mem_singleton]
    refine ⟨fun h ↦ h ▸ by decide, fun h ↦ ?_⟩
    have h' := congrArg (Finset.map (Equiv.addRight (1 : Fin 3)).symm.toEmbedding) h
    have hlhs : (e.map (Equiv.addRight (1 : Fin 3)).toEmbedding).map
        (Equiv.addRight (1 : Fin 3)).symm.toEmbedding = e := by ext x; simp
    rw [hlhs] at h'; exact h'.trans (by decide)
  · have hcard := φ.card_edges_eq
    have h1 : #singleEdgeFin3.edges = 1 := by simp
    have h0 : #(empty 2 (Fin 3)).edges = 0 := by simp
    omega

/-- Positive and negative witnesses on `Fin 3` and `Fin 4` separating `IsClose` thresholds and
refuting `IsEmbed` into the empty hypergraph. -/
theorem exists_nontrivial_isClose_and_isEmbed_witnesses :
    singleEdgeFin3.IsClose 0 shiftedEdgeFin3 ∧
      singleEdgeFin3.IsClose 1 (empty 2 (Fin 3)) ∧
      ¬ singleEdgeFin3.IsClose 0 (empty 2 (Fin 3)) ∧
      singleEdgeFin3.IsClose 2 (complete 2 (Fin 3)) ∧
      ¬ singleEdgeFin3.IsClose 1 (complete 2 (Fin 3)) ∧
      ¬ singleEdgeFin3.IsEmbed (empty 2 (Fin 4)) Fin.castSucc := by
  refine ⟨isClose_zero_iff_isIso.mpr exists_nontrivial_isIso_and_not_isIso.2.1,
    ⟨Equiv.refl _, ?_⟩, fun h ↦ exists_nontrivial_isIso_and_not_isIso.2.2
      (isClose_zero_iff_isIso.mp h),
    ⟨Equiv.refl _, ?_⟩, ?_, fun h ↦
      exists_nontrivial_isEmbed_and_isInducedEmbed_witnesses.2.2.2 h.embeds⟩
  · rw [mapEquiv_id, editDist_def, edges_singleEdgeFin3, edges_empty]; decide
  · rw [mapEquiv_id, editDist_def, edges_singleEdgeFin3]
    have hcomp : (complete 2 (Fin 3)).edges = {{0, 1}, {0, 2}, {1, 2}} := by
      ext e; rw [mem_edges_complete]; revert e; decide
    rw [hcomp]; decide
  · rintro ⟨φ, hle⟩
    have hle_diff : #(complete 2 (Fin 3)).edges ≤
        #(singleEdgeFin3.mapEquiv φ).edges +
          (singleEdgeFin3.mapEquiv φ).editDist (complete 2 (Fin 3)) := by
      rw [editDist_def]
      refine (card_le_card fun e he ↦ ?_).trans (card_union_le _ _)
      by_cases hm : e ∈ (singleEdgeFin3.mapEquiv φ).edges
      · exact mem_union_left _ hm
      · exact mem_union_right _ (mem_symmDiff.mpr (Or.inr ⟨he, hm⟩))
    have hcard1 : #(singleEdgeFin3.mapEquiv φ).edges = 1 := by
      rw [card_edges_mapEquiv, edges_singleEdgeFin3]; decide
    have hcard3 : #(complete 2 (Fin 3)).edges = 3 := by
      rw [card_edges_complete]; decide
    omega

/-- Positive and negative witnesses on `Fin 3` for `IsStrongIndep`. -/
theorem exists_nontrivial_isStrongIndep_and_not_isStrongIndep :
    singleEdgeFin3.IsStrongIndep {0, 2} ∧ ¬ singleEdgeFin3.IsStrongIndep {0, 1} := by
  refine ⟨fun e he hsub ↦ ?_, fun h ↦ h {0, 1} (by simp) Subset.rfl⟩
  rw [edges_singleEdgeFin3, mem_singleton] at he; rw [he] at hsub
  have h1 : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := hsub (by decide)
  revert h1; decide

end Witnesses

end TauCeti.UniformHypergraph
