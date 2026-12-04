module

public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Fintype.Perm

/-!
# Brown–Erdős–Sós Configurations, Linear Extraction, and Rainbow Bipartite Subgraphs

This module develops `(v, e)`-configurations, the Brown–Erdős–Sós extremal function
`f_r(n, v, e)`, embedding and copy counts, linear subhypergraph extraction, the canonical open
Gowers–Long conjecture, and the Keevash–Mubayi–Sudakov–Verstraëte rainbow bipartite lemma:

1. **`(v, e)`-configurations and extremal numbers**:
   `Hypergraph.UniformHypergraph.ContainsConfiguration`, `brownErdosSosNumber`, monotonicity
   in `n` and `e`, antitonicity in `v`, embedding transfer, and isomorphism invariance.
2. **Embedding and copy counts**: `Hypergraph.UniformHypergraph.embedCount` and
   `copyCount`, with the factorial comparison
   `copyCount F H ≤ embedCount F H ≤ (Fintype.card U)! * copyCount F H` when `F` has no isolated
   vertices.
3. **Linear subhypergraph extraction**: any `3`-uniform hypergraph avoiding
   `(e + 2, e)`-configurations (`e ≥ 2`) has pair codegrees at most `e - 1` and contains a linear
   subhypergraph retaining at least a `1 / (3 * e - 5)` fraction of its edges.
4. **Canonical open Gowers–Long conjecture (`Prop`)**:
   `Hypergraph.UniformHypergraph.GowersLongConjecture` (`f_3(n, e + 4, e) = O(n^(2 - ε))`),
   together with the monotonicity bound `f_3(n, e + 4, e) ≤ f_3(n, e + 3, e)`.
5. **Keevash–Mubayi–Sudakov–Verstraëte rainbow bipartite lemma**:
   `Finset.exists_rainbow_bipartite_of_proper`.
6. **Non-vacuity and separation witnesses**: explicit witnesses on `Fin 3`, `Fin 4`, and
   `Fin 2 × Fin 3`.

## Main declarations

- `Hypergraph.UniformHypergraph.ContainsConfiguration`, `containsConfiguration_def`,
  `containsConfiguration_iff`, `ContainsConfiguration.mono_left`,
  `ContainsConfiguration.anti_right`, `ContainsConfiguration.of_edges_subset`,
  `ContainsConfiguration.of_isEmbed`, `Iso.containsConfiguration_iff`
- `Hypergraph.UniformHypergraph.brownErdosSosNumber`, `brownErdosSosNumber_def`,
  `brownErdosSosNumber_le_choose`, `card_edges_le_brownErdosSosNumber`,
  `card_edges_le_brownErdosSosNumber_of_fintype`,
  `exists_not_containsConfiguration_card_edges_eq`, `brownErdosSosNumber_mono_n`,
  `brownErdosSosNumber_anti_v`, `brownErdosSosNumber_mono_e`
- `Hypergraph.UniformHypergraph.embedCount`, `embedCount_def`, `embedCount_pos_iff_embeds`,
  `embeds_of_one_le_embedCount`, `copyCount`, `copyCount_def`, `copyCount_le_embedCount`,
  `embedCount_le_factorial_mul_copyCount`
- `Hypergraph.UniformHypergraph.codegree_pair_le_of_not_containsConfiguration`,
  `exists_isLinear_subhypergraph_of_not_containsConfiguration`
- `Hypergraph.UniformHypergraph.GowersLongConjecture`, `gowersLongConjecture_def`,
  `gowersLongConjecture_iff`, `brownErdosSosNumber_add_four_le_add_three`
- `Finset.exists_rainbow_bipartite_of_proper`
- `Hypergraph.UniformHypergraph.containsConfiguration_singleEdgeThreeFin3_witness`,
  `Finset.exists_rainbow_bipartite_witness`
-/

@[expose] public section

open Finset Filter

namespace Hypergraph.UniformHypergraph

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### 1. `(v, e)`-Configurations and Extremal Numbers -/

section Configurations

variable {r : ℕ} {U V : Type*}

/-- A finite `r`-uniform hypergraph `H` **contains a `(v, e)`-configuration** if there exists a
finite subset `S : Finset V` of cardinality `#S ≤ v` whose induced subhypergraph `H.induce S` has
at least `e` edges. -/
def ContainsConfiguration [DecidableEq V] (H : UniformHypergraph r V) (v e : ℕ) : Prop :=
  ∃ S : Finset V, #S ≤ v ∧ e ≤ #(H.induce S).edges

/-- Definitional unfolding of `Hypergraph.UniformHypergraph.ContainsConfiguration`. -/
lemma containsConfiguration_def [DecidableEq V] (H : UniformHypergraph r V) (v e : ℕ) :
    ContainsConfiguration H v e = ∃ S : Finset V, #S ≤ v ∧ e ≤ #(H.induce S).edges := by
  rfl

/-- Characterization of `Hypergraph.UniformHypergraph.ContainsConfiguration`. -/
@[grind =]
theorem containsConfiguration_iff [DecidableEq V] {H : UniformHypergraph r V} {v e : ℕ} :
    ContainsConfiguration H v e ↔ ∃ S : Finset V, #S ≤ v ∧ e ≤ #(H.induce S).edges :=
  Iff.rfl

/-- Every hypergraph trivially contains a `(v, 0)`-configuration (witnessed by `∅`). -/
@[simp]
theorem containsConfiguration_zero_right [DecidableEq V] (H : UniformHypergraph r V) (v : ℕ) :
    ContainsConfiguration H v 0 :=
  ⟨∅, by simp, Nat.zero_le _⟩

/-- The empty hypergraph contains no `(v, e)`-configuration when `1 ≤ e`. -/
theorem not_containsConfiguration_empty [DecidableEq V] (r v : ℕ) {e : ℕ} (he : 1 ≤ e) :
    ¬ ContainsConfiguration (empty r V) v e := by
  rintro ⟨S, _, hle⟩
  have hemp : ((empty r V).induce S).edges = ∅ := by ext f; simp
  rw [hemp, card_empty] at hle
  omega

/-- Monotonicity of `ContainsConfiguration` in the vertex bound `v`. -/
theorem ContainsConfiguration.mono_left [DecidableEq V] {H : UniformHypergraph r V}
    {v₁ v₂ e : ℕ} (hv : v₁ ≤ v₂) (h : ContainsConfiguration H v₁ e) :
    ContainsConfiguration H v₂ e := by
  rcases h with ⟨S, hSv, hSe⟩
  exact ⟨S, hSv.trans hv, hSe⟩

/-- Antitonicity of `ContainsConfiguration` in the edge bound `e`. -/
theorem ContainsConfiguration.anti_right [DecidableEq V] {H : UniformHypergraph r V}
    {v e₁ e₂ : ℕ} (he : e₂ ≤ e₁) (h : ContainsConfiguration H v e₁) :
    ContainsConfiguration H v e₂ := by
  rcases h with ⟨S, hSv, hSe⟩
  exact ⟨S, hSv, he.trans hSe⟩

/-- Configuration containment is preserved under taking spanning superhypergraphs. -/
theorem ContainsConfiguration.of_edges_subset [DecidableEq V] {H₁ H₂ : UniformHypergraph r V}
    (hsub : H₁.edges ⊆ H₂.edges) {v e : ℕ} (h : ContainsConfiguration H₁ v e) :
    ContainsConfiguration H₂ v e := by
  rcases h with ⟨S, hSv, hSe⟩
  refine ⟨S, hSv, hSe.trans (card_le_card fun f hf ↦ ?_)⟩
  rw [mem_induce_edges_iff] at hf ⊢
  exact ⟨hsub hf.1, hf.2⟩

/-- Configuration containment transfers forward along hypergraph embeddings. -/
theorem ContainsConfiguration.of_isEmbed [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} {φ : U → V}
    (hφ : F.IsEmbed H φ) {v e : ℕ} (h : ContainsConfiguration F v e) :
    ContainsConfiguration H v e := by
  rcases h with ⟨S, hSv, hSe⟩
  rcases isEmbed_iff.mp hφ with ⟨hinj, hhom⟩
  refine ⟨S.image φ, card_image_le.trans hSv, hSe.trans ?_⟩
  have himg_sub :
      (F.induce S).edges.image (Finset.image φ) ⊆ (H.induce (S.image φ)).edges := by
    intro f' hf'
    rcases mem_image.mp hf' with ⟨f, hf, rfl⟩
    rw [mem_induce_edges_iff] at hf ⊢
    exact ⟨hhom.image_mem hf.1, image_subset_image hf.2⟩
  rw [← card_image_of_injOn (fun f₁ _ f₂ _ hEq ↦ image_injective hinj hEq)]
  exact card_le_card himg_sub

/-- Hypergraph isomorphisms preserve `(v, e)`-configuration containment. -/
theorem Iso.containsConfiguration_iff [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (eIso : F.Iso H) {v e : ℕ} :
    ContainsConfiguration F v e ↔ ContainsConfiguration H v e :=
  ⟨fun h ↦ h.of_isEmbed eIso.isInducedEmbed.isEmbed,
   fun h ↦ h.of_isEmbed eIso.symm.isInducedEmbed.isEmbed⟩

/-- The **Brown–Erdős–Sós extremal number** `f_r(n, v, e)`: the maximum number of edges in an
`r`-uniform hypergraph on `Fin n` containing no `(v, e)`-configuration (and `0` if none exists). -/
noncomputable def brownErdosSosNumber (r n v e : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun m ↦ ∃ H : UniformHypergraph r (Fin n), ¬ ContainsConfiguration H v e ∧ #H.edges = m)
    (n.choose r)

/-- Definitional unfolding of `Hypergraph.UniformHypergraph.brownErdosSosNumber`. -/
lemma brownErdosSosNumber_def (r n v e : ℕ) :
    brownErdosSosNumber r n v e =
      @Nat.findGreatest
        (fun m ↦
          ∃ H : UniformHypergraph r (Fin n), ¬ ContainsConfiguration H v e ∧ #H.edges = m)
        (Classical.decPred _) (n.choose r) := by
  classical
  rfl

/-- `brownErdosSosNumber r n v e` is bounded above by `n.choose r`. -/
theorem brownErdosSosNumber_le_choose (r n v e : ℕ) :
    brownErdosSosNumber r n v e ≤ n.choose r := by
  classical
  rw [brownErdosSosNumber_def]
  exact Nat.findGreatest_le _

/-- Any `r`-uniform hypergraph on `Fin n` avoiding `(v, e)`-configurations has at most
`brownErdosSosNumber r n v e` edges. -/
theorem card_edges_le_brownErdosSosNumber {n v e : ℕ} {H : UniformHypergraph r (Fin n)}
    (hfree : ¬ ContainsConfiguration H v e) :
    #H.edges ≤ brownErdosSosNumber r n v e := by
  classical
  rw [brownErdosSosNumber_def]
  have hle : #H.edges ≤ n.choose r := by simpa using H.card_edges_le
  exact Nat.le_findGreatest hle ⟨H, hfree, rfl⟩

/-- Any `r`-uniform hypergraph on a finite type `V` of cardinality `n` avoiding
`(v, e)`-configurations has at most `brownErdosSosNumber r n v e` edges. -/
theorem card_edges_le_brownErdosSosNumber_of_fintype [Fintype V] [DecidableEq V]
    {n v e : ℕ} (hn : Fintype.card V = n) {H : UniformHypergraph r V}
    (hfree : ¬ ContainsConfiguration H v e) :
    #H.edges ≤ brownErdosSosNumber r n v e := by
  let φ : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  let eIso : H.Iso (H.mapEquiv φ) := isoMapEquiv φ H
  have hfree' : ¬ ContainsConfiguration (H.mapEquiv φ) v e := by
    rwa [← Iso.containsConfiguration_iff eIso]
  simpa using card_edges_le_brownErdosSosNumber hfree'

/-- For `1 ≤ e`, `brownErdosSosNumber r n v e` is attained by a concrete `(v, e)`-free
`r`-uniform hypergraph on `Fin n`. -/
theorem exists_not_containsConfiguration_card_edges_eq (r n v : ℕ) {e : ℕ} (he : 1 ≤ e) :
    ∃ H : UniformHypergraph r (Fin n),
      ¬ ContainsConfiguration H v e ∧ #H.edges = brownErdosSosNumber r n v e := by
  classical
  rw [brownErdosSosNumber_def]
  exact Nat.findGreatest_spec
    (P := fun m ↦
      ∃ H : UniformHypergraph r (Fin n), ¬ ContainsConfiguration H v e ∧ #H.edges = m)
    (Nat.zero_le _)
    ⟨empty r (Fin n), not_containsConfiguration_empty r v he, by rw [edges_empty, card_empty]⟩

private lemma findGreatest_eq_zero_of_forall_not {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ k, ¬ P k) : ∀ b, Nat.findGreatest P b = 0
  | 0 => rfl
  | b + 1 => by
      simp [Nat.findGreatest, h (b + 1), findGreatest_eq_zero_of_forall_not h b]

/-- Monotonicity of `brownErdosSosNumber` in the vertex count `n`. -/
theorem brownErdosSosNumber_mono_n (r v e : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    brownErdosSosNumber r m v e ≤ brownErdosSosNumber r n v e := by
  by_cases he : e = 0
  · subst he
    have h0 : brownErdosSosNumber r m v 0 = 0 := by
      classical
      rw [brownErdosSosNumber_def]
      exact findGreatest_eq_zero_of_forall_not
        (fun k ⟨H, hfree, _⟩ ↦ hfree (containsConfiguration_zero_right H v)) _
    rw [h0]
    exact Nat.zero_le _
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he
    obtain ⟨H, hfree, hcard⟩ := exists_not_containsConfiguration_card_edges_eq r m v he1
    let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
    let H' : UniformHypergraph r (Fin n) := H.mapEmb emb
    have hfree' : ¬ ContainsConfiguration H' v e := by
      rintro ⟨S, hSv, hSe⟩
      let S₀ : Finset (Fin m) := S.preimage emb emb.injective.injOn
      have hS₀_sub : S₀.image emb ⊆ S := fun y hy ↦ by
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_preimage.mp hx
      have hS₀_card : #S₀ ≤ v := by
        rw [← card_image_of_injective S₀ emb.injective]
        exact (card_le_card hS₀_sub).trans hSv
      have himg_sub :
          (H'.induce S).edges ⊆ (H.induce S₀).edges.image (Finset.image emb) := by
        intro f' hf'
        rw [mem_induce_edges_iff] at hf'
        rcases hf' with ⟨hf'H', hf'S⟩
        rcases mem_mapEmb_edges_iff.mp hf'H' with ⟨f, hfH, rfl⟩
        refine mem_image.mpr ⟨f, mem_induce_edges_iff.mpr ⟨hfH, fun x hx ↦ ?_⟩, ?_⟩
        · exact Finset.mem_preimage.mpr (hf'S (Finset.mem_map_of_mem emb hx))
        · ext y; simp
      have hSe₀ : e ≤ #(H.induce S₀).edges :=
        hSe.trans ((card_le_card himg_sub).trans card_image_le)
      exact hfree ⟨S₀, hS₀_card, hSe₀⟩
    have hcard' : #H'.edges = #H.edges := card_edges_mapEmb emb H
    rw [← hcard, ← hcard']
    exact card_edges_le_brownErdosSosNumber hfree'

/-- Antitonicity of `brownErdosSosNumber` in the configuration vertex bound `v`: a larger vertex
bound `v₁ ≤ v₂` makes `(v₂, e)`-configurations easier to form and therefore harder to avoid. -/
theorem brownErdosSosNumber_anti_v (r n e : ℕ) {v₁ v₂ : ℕ} (hv : v₁ ≤ v₂) :
    brownErdosSosNumber r n v₂ e ≤ brownErdosSosNumber r n v₁ e := by
  classical
  rw [brownErdosSosNumber_def, brownErdosSosNumber_def]
  exact Nat.findGreatest_mono
    (fun m ⟨H, hfree, hcard⟩ ↦ ⟨H, fun h ↦ hfree (h.mono_left hv), hcard⟩) le_rfl

/-- Monotonicity of `brownErdosSosNumber` in the configuration edge bound `e`: a larger edge
threshold `e₁ ≤ e₂` makes `(v, e₂)`-configurations harder to form and therefore easier to avoid. -/
theorem brownErdosSosNumber_mono_e (r n v : ℕ) {e₁ e₂ : ℕ} (he : e₁ ≤ e₂) :
    brownErdosSosNumber r n v e₁ ≤ brownErdosSosNumber r n v e₂ := by
  classical
  rw [brownErdosSosNumber_def, brownErdosSosNumber_def]
  exact Nat.findGreatest_mono
    (fun m ⟨H, hfree, hcard⟩ ↦ ⟨H, fun h ↦ hfree (h.anti_right he), hcard⟩) le_rfl

end Configurations

/-! ### 2. Embedding and Copy Counts -/

section Counts

variable {r : ℕ} {U V : Type*}

/-- The number of injective hypergraph homomorphisms (embeddings) from `F` into `H`. -/
noncomputable def embedCount (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] : ℕ :=
  @Finset.card (U → V)
    (@Finset.filter (U → V) (fun f : U → V ↦ F.IsEmbed H f)
      (Classical.decPred _) Finset.univ)

/-- Definitional unfolding of `Hypergraph.UniformHypergraph.embedCount`. -/
lemma embedCount_def (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    embedCount F H =
      @Finset.card (U → V)
        (@Finset.filter (U → V) (fun f : U → V ↦ F.IsEmbed H f)
          (Classical.decPred _) Finset.univ) :=
  rfl

/-- `0 < embedCount F H` if and only if `F` embeds into `H`. -/
theorem embedCount_pos_iff_embeds (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    0 < embedCount F H ↔ F.Embeds H := by
  rw [embedCount_def, card_pos, embeds_iff]
  simp [Finset.Nonempty]

/-- If `1 ≤ embedCount F H`, then `F` embeds into `H`. -/
theorem embeds_of_one_le_embedCount {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (h : 1 ≤ embedCount F H) : F.Embeds H :=
  (embedCount_pos_iff_embeds F H).mp h

/-- The number of subhypergraphs of `H` realized as the edge image of an embedding of `F`. -/
noncomputable def copyCount (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [DecidableEq V] : ℕ :=
  @Finset.card (Finset (Finset V))
    (@Finset.filter (Finset (Finset V))
      (fun E ↦ ∃ f : U → V, F.IsEmbed H f ∧ F.edges.image (Finset.image f) = E)
      (Classical.decPred _) (H.edges.powersetCard (#F.edges)))

/-- Definitional unfolding of `Hypergraph.UniformHypergraph.copyCount`. -/
lemma copyCount_def (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [DecidableEq V] :
    copyCount F H =
      @Finset.card (Finset (Finset V))
        (@Finset.filter (Finset (Finset V))
          (fun E ↦ ∃ f : U → V, F.IsEmbed H f ∧ F.edges.image (Finset.image f) = E)
          (Classical.decPred _) (H.edges.powersetCard (#F.edges))) :=
  rfl

private def edgeImgMap [DecidableEq V] (F : UniformHypergraph r U) (f : U → V) :
    Finset (Finset V) :=
  F.edges.image (Finset.image f)

private lemma edgeImgMap_mem_powersetCard [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    {f : U → V} (hf : F.IsEmbed H f) :
    edgeImgMap F f ∈
      @Finset.filter (Finset (Finset V))
        (fun E ↦ ∃ g : U → V, F.IsEmbed H g ∧ edgeImgMap F g = E)
        (Classical.decPred _) (H.edges.powersetCard (#F.edges)) := by
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  rw [@mem_filter _ _ (Classical.decPred _), mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, f, hf, rfl⟩
  · intro e' he'
    rcases mem_image.mp he' with ⟨e, he, rfl⟩
    exact hhom.image_mem he
  · exact card_image_of_injOn fun e₁ _ e₂ _ hEq ↦ image_injective hinj hEq

/-- Every embedded copy has at least one witnessing embedding, so
`copyCount F H ≤ embedCount F H`. -/
theorem copyCount_le_embedCount (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    copyCount F H ≤ embedCount F H := by
  rw [copyCount_def, embedCount_def]
  refine card_le_card_of_surjOn (edgeImgMap F) ?_
  intro E hE
  simp only [mem_coe, mem_filter] at hE
  rcases hE with ⟨_, f, hf, rfl⟩
  exact ⟨f, (@mem_filter _ _ (Classical.decPred _)).mpr ⟨mem_univ f, hf⟩, rfl⟩

/-- When `F` has no isolated vertices, at most `(Fintype.card U)!` embeddings share the same edge
image, yielding `embedCount F H ≤ (Fintype.card U)! * copyCount F H`. -/
theorem embedCount_le_factorial_mul_copyCount (F : UniformHypergraph r U)
    (H : UniformHypergraph r V) [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (hnoiso : ∀ u : U, ∃ e ∈ F.edges, u ∈ e) :
    embedCount F H ≤ (Fintype.card U).factorial * copyCount F H := by
  classical
  rw [embedCount_def, copyCount_def]
  set ℱ :=
    @Finset.filter (U → V) (fun f : U → V ↦ F.IsEmbed H f) (Classical.decPred _) Finset.univ
  set 𝒞 :=
    @Finset.filter (Finset (Finset V))
      (fun E ↦ ∃ f : U → V, F.IsEmbed H f ∧ F.edges.image (Finset.image f) = E)
      (Classical.decPred _) (H.edges.powersetCard (#F.edges))
  have hmaps : ∀ f ∈ ℱ, edgeImgMap F f ∈ 𝒞 := fun f hf ↦
    edgeImgMap_mem_powersetCard ((@mem_filter _ _ (Classical.decPred _)).mp hf).2
  have hfib :
      ∀ E ∈ 𝒞, #(ℱ.filter fun f ↦ edgeImgMap F f = E) ≤ (Fintype.card U).factorial := by
    intro E hE
    rw [@mem_filter _ _ (Classical.decPred _)] at hE
    rcases hE with ⟨_, f₀, hf₀, rfl⟩
    have himg_eq : ∀ f ∈ ℱ.filter (fun g ↦ edgeImgMap F g = edgeImgMap F f₀),
        ∀ u : U, ∃ u' : U, f u = f₀ u' := by
      intro f hf u
      have hEq_img : edgeImgMap F f = edgeImgMap F f₀ := (mem_filter.mp hf).2
      obtain ⟨e, heF, hue⟩ := hnoiso u
      have hmem : e.image f ∈ edgeImgMap F f₀ :=
        hEq_img ▸ mem_image_of_mem (Finset.image f) heF
      rcases mem_image.mp hmem with ⟨e₀, _, he₀_eq⟩
      have hmem_v : f u ∈ e₀.image f₀ := he₀_eq ▸ mem_image_of_mem f hue
      rcases mem_image.mp hmem_v with ⟨u', _, hu'⟩
      exact ⟨u', hu'.symm⟩
    let toPerm : (ℱ.filter fun g ↦ edgeImgMap F g = edgeImgMap F f₀) → Equiv.Perm U :=
      fun ⟨f, hf⟩ ↦
        have hsurj :
            Function.Surjective (fun u : U ↦ Classical.choose (himg_eq f hf u)) := by
          refine Finite.injective_iff_surjective.mp fun u₁ u₂ hEq ↦ ?_
          have h1 : f u₁ = f₀ (Classical.choose (himg_eq f hf u₁)) :=
            Classical.choose_spec (himg_eq f hf u₁)
          have h2 : f u₂ = f₀ (Classical.choose (himg_eq f hf u₂)) :=
            Classical.choose_spec (himg_eq f hf u₂)
          have hf_inj : Function.Injective f :=
            (isEmbed_iff.mp
              ((@mem_filter _ _ (Classical.decPred _)).mp (mem_filter.mp hf).1).2).1
          exact hf_inj (h1.trans (hEq ▸ h2.symm))
        Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have htoPerm_inj : Function.Injective toPerm := by
      rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
      ext u
      have h1 : f₁ u = f₀ ((toPerm ⟨f₁, hf₁⟩) u) := Classical.choose_spec (himg_eq f₁ hf₁ u)
      have h2 : f₂ u = f₀ ((toPerm ⟨f₂, hf₂⟩) u) := Classical.choose_spec (himg_eq f₂ hf₂ u)
      change f₁ u = f₂ u
      rw [h1, h2, hEq]
    calc #(ℱ.filter fun g ↦ edgeImgMap F g = edgeImgMap F f₀)
        = Fintype.card (ℱ.filter fun g ↦ edgeImgMap F g = edgeImgMap F f₀) :=
            (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Equiv.Perm U) := Fintype.card_le_of_injective toPerm htoPerm_inj
      _ = (Fintype.card U).factorial := Fintype.card_perm
  change #ℱ ≤ (Fintype.card U).factorial * #𝒞
  calc #ℱ = ∑ E ∈ 𝒞, #(ℱ.filter fun f ↦ edgeImgMap F f = E) :=
        card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _E ∈ 𝒞, (Fintype.card U).factorial := sum_le_sum hfib
    _ = #𝒞 * (Fintype.card U).factorial := by rw [sum_const, smul_eq_mul]
    _ = (Fintype.card U).factorial * #𝒞 := mul_comm _ _

end Counts

/-! ### 3. Linear Subhypergraph Extraction -/

section LinearExtraction

/-- In a `3`-uniform hypergraph containing no `(e + 2, e)`-configuration, every pair of distinct
vertices has codegree at most `e - 1`. -/
theorem codegree_pair_le_of_not_containsConfiguration {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {e : ℕ} (hfree : ¬ ContainsConfiguration H (e + 2) e)
    {x y : V} (hxy : x ≠ y) :
    H.codegree {x, y} ≤ e - 1 := by
  by_contra! hlt
  have hle_card : e ≤ #(H.edges.filter ({x, y} ⊆ ·)) := by
    rw [← codegree_def]; omega
  obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := exists_subset_card_eq hle_card
  let S : Finset V := {x, y} ∪ E₀.biUnion (· \ {x, y})
  have hS_card : #S ≤ e + 2 := by
    have hbi : #(E₀.biUnion (· \ {x, y})) ≤ e := by
      calc #(E₀.biUnion (· \ {x, y}))
          ≤ ∑ f ∈ E₀, #(f \ {x, y}) := card_biUnion_le
        _ = ∑ f ∈ E₀, 1 := by
            refine sum_congr rfl fun f hf ↦ ?_
            have hfH : f ∈ H.edges := (mem_filter.mp (hE₀_sub hf)).1
            have hfxy : {x, y} ⊆ f := (mem_filter.mp (hE₀_sub hf)).2
            rw [card_sdiff_of_subset hfxy, H.edge_card f hfH, card_pair hxy]
        _ = e := by rw [sum_const, hE₀_card, smul_eq_mul, mul_one]
    calc #S ≤ #{x, y} + #(E₀.biUnion (· \ {x, y})) := card_union_le _ _
      _ ≤ 2 + e := add_le_add card_le_two hbi
      _ = e + 2 := Nat.add_comm 2 e
  have hE₀_ind : E₀ ⊆ (H.induce S).edges := by
    intro f hf
    have hfH : f ∈ H.edges := (mem_filter.mp (hE₀_sub hf)).1
    rw [mem_induce_edges_iff]
    refine ⟨hfH, fun v hv ↦ ?_⟩
    by_cases hvxy : v ∈ ({x, y} : Finset V)
    · exact mem_union_left _ hvxy
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f, hf, mem_sdiff.mpr ⟨hv, hvxy⟩⟩)
  exact hfree ⟨S, hS_card, hE₀_card ▸ card_le_card hE₀_ind⟩

/-- Every `3`-uniform hypergraph avoiding `(e + 2, e)`-configurations (`e ≥ 2`) contains a linear
subhypergraph retaining at least a `1 / (3 * e - 5)` fraction of its edges. -/
theorem exists_isLinear_subhypergraph_of_not_containsConfiguration {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {e : ℕ} (he : 2 ≤ e)
    (hfree : ¬ ContainsConfiguration H (e + 2) e) :
    ∃ H' : UniformHypergraph 3 V,
      H'.edges ⊆ H.edges ∧ H'.IsLinear ∧ #H.edges ≤ (3 * e - 5) * #H'.edges := by
  let isLinSet : Finset (Finset V) → Prop :=
    fun E ↦ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1
  classical
  let 𝒮 : Finset (Finset (Finset V)) := H.edges.powerset.filter isLinSet
  have hemp_mem : ∅ ∈ 𝒮 :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ h ↦ absurd h (notMem_empty _)⟩
  obtain ⟨E', hE'_mem, hE'_max⟩ := exists_max_image 𝒮 Finset.card ⟨∅, hemp_mem⟩
  rw [mem_filter, mem_powerset] at hE'_mem
  rcases hE'_mem with ⟨hE'_sub, hE'_lin⟩
  let H' : UniformHypergraph 3 V := ⟨E', fun f hf ↦ H.edge_card f (hE'_sub hf)⟩
  refine ⟨H', hE'_sub, isLinear_iff_card_inter_le_one.mpr hE'_lin, ?_⟩
  let conflict : Finset V → Finset (Finset V) :=
    fun f' ↦ H.edges.filter fun f ↦ 2 ≤ #(f ∩ f')
  have hcover : H.edges ⊆ E'.biUnion conflict := by
    intro f hfH
    by_cases hfE' : f ∈ E'
    · refine mem_biUnion.mpr ⟨f, hfE', mem_filter.mpr ⟨hfH, ?_⟩⟩
      rw [inter_self, H.edge_card f hfH]
      omega
    · have hins_not_mem : insert f E' ∉ 𝒮 := by
        intro hins_mem
        have hlt : #E' < #(insert f E') := by rw [card_insert_of_notMem hfE']; omega
        exact Nat.not_lt.mpr (hE'_max (insert f E') hins_mem) hlt
      rw [mem_filter, mem_powerset, not_and] at hins_not_mem
      have hins_not_lin : ¬ isLinSet (insert f E') :=
        hins_not_mem (insert_subset_iff.mpr ⟨hfH, hE'_sub⟩)
      unfold isLinSet at hins_not_lin
      push Not at hins_not_lin
      rcases hins_not_lin with ⟨e₁, he₁, e₂, he₂, hne, hcard⟩
      rcases mem_insert.mp he₁ with rfl | he₁E' <;> rcases mem_insert.mp he₂ with rfl | he₂E'
      · exact absurd rfl hne
      · exact mem_biUnion.mpr ⟨e₂, he₂E', mem_filter.mpr ⟨hfH, hcard⟩⟩
      · rw [inter_comm] at hcard
        exact mem_biUnion.mpr ⟨e₁, he₁E', mem_filter.mpr ⟨hfH, hcard⟩⟩
      · exact absurd (hE'_lin e₁ he₁E' e₂ he₂E' hne) (Nat.not_le.mpr hcard)
  have hconflict_le : ∀ f' ∈ E', #(conflict f') ≤ 3 * e - 5 := by
    intro f' hf'E'
    have hf'H : f' ∈ H.edges := hE'_sub hf'E'
    let pairBucket : Finset V → Finset (Finset V) :=
      fun p ↦ (H.edges.filter (p ⊆ ·)).erase f'
    have hbucket_sub : conflict f' ⊆ insert f' ((f'.powersetCard 2).biUnion pairBucket) := by
      intro f hf
      rw [mem_filter] at hf
      rcases hf with ⟨hfH, hinter⟩
      by_cases hff' : f = f'
      · subst hff'; exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_biUnion.mpr ?_)
        obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp (by omega : 1 < #(f ∩ f'))
        rw [mem_inter] at hx hy
        refine ⟨{x, y}, mem_powersetCard.mpr ⟨?_, card_pair hxy⟩,
          mem_erase.mpr ⟨hff', mem_filter.mpr ⟨hfH, ?_⟩⟩⟩
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact hx.2
          · rw [mem_singleton.mp hz']; exact hy.2
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact hx.1
          · rw [mem_singleton.mp hz']; exact hy.1
    have hbucket_card : ∀ p ∈ f'.powersetCard 2, #(pairBucket p) ≤ e - 2 := by
      intro p hp
      rcases mem_powersetCard.mp hp with ⟨hpf', hpcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hpcard
      have hf'mem : f' ∈ H.edges.filter ({x, y} ⊆ ·) := mem_filter.mpr ⟨hf'H, hpf'⟩
      have hcd : H.codegree {x, y} ≤ e - 1 :=
        codegree_pair_le_of_not_containsConfiguration hfree hxy
      rw [codegree_def] at hcd
      have herase : #(pairBucket {x, y}) = #(H.edges.filter ({x, y} ⊆ ·)) - 1 :=
        card_erase_of_mem hf'mem
      omega
    calc #(conflict f')
        ≤ #(insert f' ((f'.powersetCard 2).biUnion pairBucket)) := card_le_card hbucket_sub
      _ ≤ 1 + #((f'.powersetCard 2).biUnion pairBucket) :=
          (card_insert_le _ _).trans_eq (Nat.add_comm _ 1)
      _ ≤ 1 + ∑ p ∈ f'.powersetCard 2, #(pairBucket p) :=
          Nat.add_le_add_left card_biUnion_le 1
      _ ≤ 1 + ∑ _p ∈ f'.powersetCard 2, (e - 2) :=
          Nat.add_le_add_left (sum_le_sum hbucket_card) 1
      _ = 1 + 3 * (e - 2) := by
          rw [sum_const, card_powersetCard, H.edge_card f' hf'H, smul_eq_mul]
          have h32 : (3 : ℕ).choose 2 = 3 := by decide
          rw [h32]
      _ = 3 * e - 5 := by omega
  calc #H.edges
      ≤ #(E'.biUnion conflict) := card_le_card hcover
    _ ≤ ∑ f' ∈ E', #(conflict f') := card_biUnion_le
    _ ≤ ∑ _f' ∈ E', (3 * e - 5) := sum_le_sum hconflict_le
    _ = #E' * (3 * e - 5) := by rw [sum_const, smul_eq_mul]
    _ = (3 * e - 5) * #H'.edges := mul_comm _ _

end LinearExtraction

/-! ### 4. Canonical Open Gowers–Long Conjecture (`Prop`) -/

section OpenConjectures

/-- **The Gowers–Long Conjecture** (Gowers and Long, 2021):
For every integer `e ≥ 3`, there exists `ε > 0` such that `f_3(n, e + 4, e) = O(n^(2 - ε))` as
`n → ∞`. -/
def GowersLongConjecture : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    ∃ ε : ℝ, 0 < ε ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ ↦ (brownErdosSosNumber 3 n (e + 4) e : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - ε))

/-- Definitional unfolding of `Hypergraph.UniformHypergraph.GowersLongConjecture`. -/
lemma gowersLongConjecture_def :
    GowersLongConjecture =
      (∀ e : ℕ, 3 ≤ e →
        ∃ ε : ℝ, 0 < ε ∧
          Asymptotics.IsBigO Filter.atTop
            (fun n : ℕ ↦ (brownErdosSosNumber 3 n (e + 4) e : ℝ))
            (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - ε))) := by
  rfl

/-- Characterization of `Hypergraph.UniformHypergraph.GowersLongConjecture`. -/
@[grind =]
theorem gowersLongConjecture_iff :
    GowersLongConjecture ↔
      ∀ e : ℕ, 3 ≤ e →
        ∃ ε : ℝ, 0 < ε ∧
          Asymptotics.IsBigO Filter.atTop
            (fun n : ℕ ↦ (brownErdosSosNumber 3 n (e + 4) e : ℝ))
            (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - ε)) :=
  Iff.rfl

/-- Direct monotonicity comparison between the Gowers–Long parameter `(e + 4, e)` and the
Brown–Erdős–Sós parameter `(e + 3, e)`: `f_3(n, e + 4, e) ≤ f_3(n, e + 3, e)`. -/
theorem brownErdosSosNumber_add_four_le_add_three (n e : ℕ) :
    brownErdosSosNumber 3 n (e + 4) e ≤ brownErdosSosNumber 3 n (e + 3) e :=
  brownErdosSosNumber_anti_v 3 n e (by omega)

end OpenConjectures

end Hypergraph.UniformHypergraph

/-! ### 5. Keevash–Mubayi–Sudakov–Verstraëte Rainbow Bipartite Lemma -/

section RainbowBipartite

/-- **Keevash–Mubayi–Sudakov–Verstraëte Rainbow Bipartite Lemma** (2007, Lemma 2.3):
In any properly edge-colored complete bipartite graph on parts `A` and `B` with
`(#A * (#A - 1) + 1) * (t - 1) < #B`, there exists a `t`-element subset `T ⊆ B` such that all
edges between `A` and `T` receive distinct colors. -/
theorem Finset.exists_rainbow_bipartite_of_proper
    {α β γ : Type*}
    (A : Finset α) (B : Finset β) (c : α → β → γ) (t : ℕ)
    (hA : ∀ b ∈ B, Set.InjOn (fun a ↦ c a b) A)
    (hB : ∀ a ∈ A, Set.InjOn (c a) B)
    (hcard : (#A * (#A - 1) + 1) * (t - 1) < #B) :
    ∃ T ⊆ B, #T = t ∧ Set.InjOn (fun p : α × β ↦ c p.1 p.2) ((A : Set α) ×ˢ (T : Set β)) := by
  classical
  have hind : ∀ m ≤ t, ∃ T ⊆ B, #T = m ∧
      Set.InjOn (fun p : α × β ↦ c p.1 p.2) ((A : Set α) ×ˢ (T : Set β)) := by
    intro m hm
    induction m with
    | zero =>
        refine ⟨∅, empty_subset _, card_empty, ?_⟩
        simp
    | succ m ih =>
        obtain ⟨T, hTB, hTcard, hTinj⟩ := ih (Nat.le_of_succ_le hm)
        let offPairs : Finset (α × α) := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2
        let clash : β × (α × α) → Finset β :=
          fun q ↦ B.filter fun b ↦ c q.2.1 b = c q.2.2 q.1
        let bad : Finset β := T ∪ (T ×ˢ offPairs).biUnion clash
        have hclash_le : ∀ q ∈ T ×ˢ offPairs, #(clash q) ≤ 1 := by
          intro q hq
          rw [mem_product, mem_filter, mem_product] at hq
          refine card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_
          rw [mem_filter] at hb₁ hb₂
          exact hB q.2.1 hq.2.1.1 hb₁.1 hb₂.1 (hb₁.2.trans hb₂.2.symm)
        have hoff_le : #offPairs ≤ #A * (#A - 1) := by
          have hsub : offPairs ⊆ A.offDiag := by
            intro p hp
            rw [mem_filter, mem_product] at hp
            exact mem_offDiag.mpr ⟨hp.1.1, hp.1.2, hp.2⟩
          calc #offPairs ≤ #A.offDiag := card_le_card hsub
            _ = #A * #A - #A := offDiag_card A
            _ = #A * (#A - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        have hbad_lt : #bad < #B := by
          have h1 : #bad ≤ #T + #((T ×ˢ offPairs).biUnion clash) := card_union_le _ _
          have h2 : #((T ×ˢ offPairs).biUnion clash) ≤ ∑ q ∈ T ×ˢ offPairs, #(clash q) :=
            card_biUnion_le
          have h3 : ∑ q ∈ T ×ˢ offPairs, #(clash q) ≤ #(T ×ˢ offPairs) := by
            simpa using sum_le_sum hclash_le
          have h4 : #(T ×ˢ offPairs) = #T * #offPairs := card_product _ _
          have h5 : #T * #offPairs ≤ m * (#A * (#A - 1)) := by
            rw [hTcard]; exact Nat.mul_le_mul_left m hoff_le
          have hm1 : m ≤ t - 1 := Nat.le_pred_of_lt hm
          calc #bad ≤ m + m * (#A * (#A - 1)) := by omega
            _ = (#A * (#A - 1) + 1) * m := by ring
            _ ≤ (#A * (#A - 1) + 1) * (t - 1) := Nat.mul_le_mul_left _ hm1
            _ < #B := hcard
        obtain ⟨b, hb⟩ := nonempty_of_ne_empty (fun hemp ↦ by
          have hsub : B ⊆ bad := sdiff_eq_empty_iff_subset.mp hemp
          exact Nat.not_lt.mpr (card_le_card hsub) hbad_lt)
        rcases Finset.mem_sdiff.mp hb with ⟨hbB, hbNotBad⟩
        have hbNotT : b ∉ T := fun h ↦ hbNotBad (mem_union_left _ h)
        refine ⟨insert b T, insert_subset_iff.mpr ⟨hbB, hTB⟩, ?_, ?_⟩
        · rw [card_insert_of_notMem hbNotT, hTcard]
        · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
          simp only [Set.mem_prod, mem_coe, mem_insert] at h₁ h₂
          rcases h₁ with ⟨ha₁A, hb₁ | hb₁T⟩ <;> rcases h₂ with ⟨ha₂A, hb₂ | hb₂T⟩
          · rw [hb₁, hb₂] at hEq ⊢
            exact Prod.ext (hA b hbB ha₁A ha₂A hEq) rfl
          · rw [hb₁] at hEq ⊢
            by_cases ha : a₁ = a₂
            · subst ha
              exact absurd ((hB a₁ ha₁A hbB (hTB hb₂T) hEq) ▸ hb₂T) hbNotT
            · have hmem : b ∈ bad := mem_union_right _ (mem_biUnion.mpr
                ⟨(b₂, (a₁, a₂)), mem_product.mpr ⟨hb₂T, mem_filter.mpr
                  ⟨mem_product.mpr ⟨ha₁A, ha₂A⟩, ha⟩⟩, mem_filter.mpr ⟨hbB, hEq⟩⟩)
              exact absurd hmem hbNotBad
          · rw [hb₂] at hEq ⊢
            by_cases ha : a₁ = a₂
            · subst ha
              exact absurd ((hB a₁ ha₁A (hTB hb₁T) hbB hEq).symm ▸ hb₁T) hbNotT
            · have hmem : b ∈ bad := mem_union_right _ (mem_biUnion.mpr
                ⟨(b₁, (a₂, a₁)), mem_product.mpr ⟨hb₁T, mem_filter.mpr
                  ⟨mem_product.mpr ⟨ha₂A, ha₁A⟩, Ne.symm ha⟩⟩,
                  mem_filter.mpr ⟨hbB, hEq.symm⟩⟩)
              exact absurd hmem hbNotBad
          · exact hTinj (Set.mk_mem_prod ha₁A hb₁T) (Set.mk_mem_prod ha₂A hb₂T) hEq
  exact hind t le_rfl

end RainbowBipartite

/-! ### 6. Non-Vacuity and Separation Witnesses -/

section Witnesses

namespace Hypergraph.UniformHypergraph

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-- Positive and negative configuration witnesses on `singleEdgeThreeFin3`: it contains a
`(3, 1)`-configuration and no `(3, 2)`-configuration, giving `brownErdosSosNumber 3 3 3 2 = 1`. -/
theorem containsConfiguration_singleEdgeThreeFin3_witness :
    ContainsConfiguration singleEdgeThreeFin3 3 1 ∧
      ¬ ContainsConfiguration singleEdgeThreeFin3 3 2 ∧
      brownErdosSosNumber 3 3 3 2 = 1 := by
  have hcard : #singleEdgeThreeFin3.edges = 1 := by
    rw [edges_singleEdgeThreeFin3, card_singleton]
  have h31 : ContainsConfiguration singleEdgeThreeFin3 3 1 := by
    refine ⟨univ, by simp, ?_⟩
    rw [induce_univ, hcard]
  have h32 : ¬ ContainsConfiguration singleEdgeThreeFin3 3 2 := by
    rintro ⟨S, _, hle⟩
    have hsub : (singleEdgeThreeFin3.induce S).edges ⊆ singleEdgeThreeFin3.edges := by
      rw [edges_induce]
      exact filter_subset _ _
    have h1 : #(singleEdgeThreeFin3.induce S).edges ≤ 1 := (card_le_card hsub).trans_eq hcard
    omega
  have hbes : brownErdosSosNumber 3 3 3 2 = 1 := by
    refine le_antisymm ?_ ?_
    · calc brownErdosSosNumber 3 3 3 2 ≤ (3 : ℕ).choose 3 := brownErdosSosNumber_le_choose 3 3 3 2
        _ = 1 := by decide
    · have hle : #singleEdgeThreeFin3.edges ≤ brownErdosSosNumber 3 3 3 2 :=
        card_edges_le_brownErdosSosNumber h32
      omega
  exact ⟨h31, h32, hbes⟩

end Hypergraph.UniformHypergraph

/-- Positive witness for `Finset.exists_rainbow_bipartite_of_proper`: on `Fin 2 × Fin 3`
with proper coloring `(a, b) ↦ a.1 + 2 * b.1`, a rainbow `K_{2, 1}` exists. -/
theorem Finset.exists_rainbow_bipartite_witness :
    ∃ T ⊆ (Finset.univ : Finset (Fin 3)), #T = 1 ∧
      Set.InjOn (fun p : Fin 2 × Fin 3 ↦ p.1.1 + 2 * p.2.1)
        (((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) ×ˢ (T : Set (Fin 3))) := by
  refine Finset.exists_rainbow_bipartite_of_proper
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
    (fun a b ↦ a.1 + 2 * b.1) 1 ?_ ?_ (by decide)
  · intro b _ a₁ _ a₂ _ hEq
    have ha1 : a₁.1 < 2 := a₁.isLt
    have ha2 : a₂.1 < 2 := a₂.isLt
    simp only at hEq
    omega
  · intro a _ b₁ _ b₂ _ hEq
    have hb1 : b₁.1 < 3 := b₁.isLt
    have hb2 : b₂.1 < 3 := b₂.isLt
    simp only at hEq
    omega

end Witnesses

section CompatShims

namespace TauCeti.UniformHypergraph

section

variable {r : ℕ} {U V : Type*}

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.ContainsConfiguration`. -/
abbrev ContainsConfiguration [DecidableEq V] (H : UniformHypergraph r V) (v e : ℕ) : Prop :=
  Hypergraph.UniformHypergraph.ContainsConfiguration H v e

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.containsConfiguration_def`. -/
lemma containsConfiguration_def [DecidableEq V] (H : UniformHypergraph r V) (v e : ℕ) :
    H.ContainsConfiguration v e = ∃ S : Finset V, #S ≤ v ∧ e ≤ #(H.induce S).edges :=
  Hypergraph.UniformHypergraph.containsConfiguration_def H v e

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.containsConfiguration_iff`. -/
theorem containsConfiguration_iff [DecidableEq V] {H : UniformHypergraph r V} {v e : ℕ} :
    H.ContainsConfiguration v e ↔ ∃ S : Finset V, #S ≤ v ∧ e ≤ #(H.induce S).edges :=
  Hypergraph.UniformHypergraph.containsConfiguration_iff

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.containsConfiguration_zero_right`. -/
theorem containsConfiguration_zero_right [DecidableEq V] (H : UniformHypergraph r V) (v : ℕ) :
    H.ContainsConfiguration v 0 :=
  Hypergraph.UniformHypergraph.containsConfiguration_zero_right H v

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.not_containsConfiguration_empty`. -/
theorem not_containsConfiguration_empty [DecidableEq V] (r v : ℕ) {e : ℕ} (he : 1 ≤ e) :
    ¬ (empty r V).ContainsConfiguration v e :=
  Hypergraph.UniformHypergraph.not_containsConfiguration_empty r v he

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.ContainsConfiguration.mono_left`. -/
theorem ContainsConfiguration.mono_left [DecidableEq V] {H : UniformHypergraph r V}
    {v₁ v₂ e : ℕ} (hv : v₁ ≤ v₂) (h : H.ContainsConfiguration v₁ e) :
    H.ContainsConfiguration v₂ e :=
  Hypergraph.UniformHypergraph.ContainsConfiguration.mono_left hv h

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.ContainsConfiguration.anti_right`. -/
theorem ContainsConfiguration.anti_right [DecidableEq V] {H : UniformHypergraph r V}
    {v e₁ e₂ : ℕ} (he : e₂ ≤ e₁) (h : H.ContainsConfiguration v e₁) :
    H.ContainsConfiguration v e₂ :=
  Hypergraph.UniformHypergraph.ContainsConfiguration.anti_right he h

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Hypergraph.UniformHypergraph.ContainsConfiguration.of_edges_subset`. -/
theorem ContainsConfiguration.of_edges_subset [DecidableEq V] {H₁ H₂ : UniformHypergraph r V}
    (hsub : H₁.edges ⊆ H₂.edges) {v e : ℕ} (h : H₁.ContainsConfiguration v e) :
    H₂.ContainsConfiguration v e :=
  Hypergraph.UniformHypergraph.ContainsConfiguration.of_edges_subset hsub h

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.ContainsConfiguration.of_isEmbed`. -/
theorem ContainsConfiguration.of_isEmbed [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} {φ : U → V}
    (hφ : F.IsEmbed H φ) {v e : ℕ} (h : F.ContainsConfiguration v e) :
    H.ContainsConfiguration v e :=
  Hypergraph.UniformHypergraph.ContainsConfiguration.of_isEmbed hφ h

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.Iso.containsConfiguration_iff`. -/
theorem Iso.containsConfiguration_iff [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (eIso : F.Iso H) {v e : ℕ} :
    F.ContainsConfiguration v e ↔ H.ContainsConfiguration v e :=
  Hypergraph.UniformHypergraph.Iso.containsConfiguration_iff eIso

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.brownErdosSosNumber`. -/
noncomputable abbrev brownErdosSosNumber (r n v e : ℕ) : ℕ :=
  Hypergraph.UniformHypergraph.brownErdosSosNumber r n v e

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.brownErdosSosNumber_def`. -/
lemma brownErdosSosNumber_def (r n v e : ℕ) :
    brownErdosSosNumber r n v e =
      @Nat.findGreatest
        (fun m ↦
          ∃ H : UniformHypergraph r (Fin n), ¬ H.ContainsConfiguration v e ∧ #H.edges = m)
        (Classical.decPred _) (n.choose r) :=
  Hypergraph.UniformHypergraph.brownErdosSosNumber_def r n v e

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.brownErdosSosNumber_le_choose`. -/
theorem brownErdosSosNumber_le_choose (r n v e : ℕ) :
    brownErdosSosNumber r n v e ≤ n.choose r :=
  Hypergraph.UniformHypergraph.brownErdosSosNumber_le_choose r n v e

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.card_edges_le_brownErdosSosNumber`. -/
theorem card_edges_le_brownErdosSosNumber {n v e : ℕ} {H : UniformHypergraph r (Fin n)}
    (hfree : ¬ H.ContainsConfiguration v e) :
    #H.edges ≤ brownErdosSosNumber r n v e :=
  Hypergraph.UniformHypergraph.card_edges_le_brownErdosSosNumber hfree

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Hypergraph.UniformHypergraph.card_edges_le_brownErdosSosNumber_of_fintype`. -/
theorem card_edges_le_brownErdosSosNumber_of_fintype [Fintype V] [DecidableEq V]
    {n v e : ℕ} (hn : Fintype.card V = n) {H : UniformHypergraph r V}
    (hfree : ¬ H.ContainsConfiguration v e) :
    #H.edges ≤ brownErdosSosNumber r n v e :=
  Hypergraph.UniformHypergraph.card_edges_le_brownErdosSosNumber_of_fintype hn hfree

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Hypergraph.UniformHypergraph.exists_not_containsConfiguration_card_edges_eq`. -/
theorem exists_not_containsConfiguration_card_edges_eq (r n v : ℕ) {e : ℕ} (he : 1 ≤ e) :
    ∃ H : UniformHypergraph r (Fin n),
      ¬ H.ContainsConfiguration v e ∧ #H.edges = brownErdosSosNumber r n v e :=
  Hypergraph.UniformHypergraph.exists_not_containsConfiguration_card_edges_eq r n v he

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.brownErdosSosNumber_mono_n`. -/
theorem brownErdosSosNumber_mono_n (r v e : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    brownErdosSosNumber r m v e ≤ brownErdosSosNumber r n v e :=
  Hypergraph.UniformHypergraph.brownErdosSosNumber_mono_n r v e hmn

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.brownErdosSosNumber_anti_v`. -/
theorem brownErdosSosNumber_anti_v (r n e : ℕ) {v₁ v₂ : ℕ} (hv : v₁ ≤ v₂) :
    brownErdosSosNumber r n v₂ e ≤ brownErdosSosNumber r n v₁ e :=
  Hypergraph.UniformHypergraph.brownErdosSosNumber_anti_v r n e hv

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.brownErdosSosNumber_mono_e`. -/
theorem brownErdosSosNumber_mono_e (r n v : ℕ) {e₁ e₂ : ℕ} (he : e₁ ≤ e₂) :
    brownErdosSosNumber r n v e₁ ≤ brownErdosSosNumber r n v e₂ :=
  Hypergraph.UniformHypergraph.brownErdosSosNumber_mono_e r n v he

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.embedCount`. -/
noncomputable abbrev embedCount (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] : ℕ :=
  Hypergraph.UniformHypergraph.embedCount F H

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.embedCount_def`. -/
lemma embedCount_def (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    embedCount F H =
      @Finset.card (U → V)
        (@Finset.filter (U → V) (fun f : U → V ↦ F.IsEmbed H f)
          (Classical.decPred _) Finset.univ) :=
  Hypergraph.UniformHypergraph.embedCount_def F H

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.embedCount_pos_iff_embeds`. -/
theorem embedCount_pos_iff_embeds (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    0 < embedCount F H ↔ F.Embeds H :=
  Hypergraph.UniformHypergraph.embedCount_pos_iff_embeds F H

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.embeds_of_one_le_embedCount`. -/
theorem embeds_of_one_le_embedCount {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (h : 1 ≤ embedCount F H) : F.Embeds H :=
  Hypergraph.UniformHypergraph.embeds_of_one_le_embedCount h

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.copyCount`. -/
noncomputable abbrev copyCount (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [DecidableEq V] : ℕ :=
  Hypergraph.UniformHypergraph.copyCount F H

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.copyCount_def`. -/
lemma copyCount_def (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [DecidableEq V] :
    copyCount F H =
      @Finset.card (Finset (Finset V))
        (@Finset.filter (Finset (Finset V))
          (fun E ↦ ∃ f : U → V, F.IsEmbed H f ∧ F.edges.image (Finset.image f) = E)
          (Classical.decPred _) (H.edges.powersetCard (#F.edges))) :=
  Hypergraph.UniformHypergraph.copyCount_def F H

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.copyCount_le_embedCount`. -/
theorem copyCount_le_embedCount (F : UniformHypergraph r U) (H : UniformHypergraph r V)
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] :
    copyCount F H ≤ embedCount F H :=
  Hypergraph.UniformHypergraph.copyCount_le_embedCount F H

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Hypergraph.UniformHypergraph.embedCount_le_factorial_mul_copyCount`. -/
theorem embedCount_le_factorial_mul_copyCount (F : UniformHypergraph r U)
    (H : UniformHypergraph r V) [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (hnoiso : ∀ u : U, ∃ e ∈ F.edges, u ∈ e) :
    embedCount F H ≤ (Fintype.card U).factorial * copyCount F H :=
  Hypergraph.UniformHypergraph.embedCount_le_factorial_mul_copyCount F H hnoiso

end

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Hypergraph.UniformHypergraph.codegree_pair_le_of_not_containsConfiguration`. -/
theorem codegree_pair_le_of_not_containsConfiguration {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {e : ℕ} (hfree : ¬ H.ContainsConfiguration (e + 2) e)
    {x y : V} (hxy : x ≠ y) :
    H.codegree {x, y} ≤ e - 1 :=
  Hypergraph.UniformHypergraph.codegree_pair_le_of_not_containsConfiguration hfree hxy

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Hypergraph.UniformHypergraph.exists_isLinear_subhypergraph_of_not_containsConfiguration`. -/
theorem exists_isLinear_subhypergraph_of_not_containsConfiguration {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {e : ℕ} (he : 2 ≤ e)
    (hfree : ¬ H.ContainsConfiguration (e + 2) e) :
    ∃ H' : UniformHypergraph 3 V,
      H'.edges ⊆ H.edges ∧ H'.IsLinear ∧ #H.edges ≤ (3 * e - 5) * #H'.edges :=
  Hypergraph.UniformHypergraph.exists_isLinear_subhypergraph_of_not_containsConfiguration
    he hfree

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.GowersLongConjecture`. -/
abbrev GowersLongConjecture : Prop :=
  Hypergraph.UniformHypergraph.GowersLongConjecture

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.gowersLongConjecture_def`. -/
lemma gowersLongConjecture_def :
    GowersLongConjecture =
      (∀ e : ℕ, 3 ≤ e →
        ∃ ε : ℝ, 0 < ε ∧
          Asymptotics.IsBigO Filter.atTop
            (fun n : ℕ ↦ (brownErdosSosNumber 3 n (e + 4) e : ℝ))
            (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - ε))) :=
  Hypergraph.UniformHypergraph.gowersLongConjecture_def

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Hypergraph.UniformHypergraph.gowersLongConjecture_iff`. -/
theorem gowersLongConjecture_iff :
    GowersLongConjecture ↔
      ∀ e : ℕ, 3 ≤ e →
        ∃ ε : ℝ, 0 < ε ∧
          Asymptotics.IsBigO Filter.atTop
            (fun n : ℕ ↦ (brownErdosSosNumber 3 n (e + 4) e : ℝ))
            (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - ε)) :=
  Hypergraph.UniformHypergraph.gowersLongConjecture_iff

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Hypergraph.UniformHypergraph.brownErdosSosNumber_add_four_le_add_three`. -/
theorem brownErdosSosNumber_add_four_le_add_three (n e : ℕ) :
    brownErdosSosNumber 3 n (e + 4) e ≤ brownErdosSosNumber 3 n (e + 3) e :=
  Hypergraph.UniformHypergraph.brownErdosSosNumber_add_four_le_add_three n e

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Hypergraph.UniformHypergraph.containsConfiguration_singleEdgeThreeFin3_witness`. -/
theorem containsConfiguration_singleEdgeThreeFin3_witness :
    singleEdgeThreeFin3.ContainsConfiguration 3 1 ∧
      ¬ singleEdgeThreeFin3.ContainsConfiguration 3 2 ∧
      brownErdosSosNumber 3 3 3 2 = 1 :=
  Hypergraph.UniformHypergraph.containsConfiguration_singleEdgeThreeFin3_witness

end TauCeti.UniformHypergraph

end CompatShims
