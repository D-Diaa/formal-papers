module

public import PaperLib.Combinatorics.Hypergraph.Expansion
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.SimpleGraph.Crosscut

import Mathlib.Tactic.Linarith

/-!
# Three-Uniform Expansion Embeddings: Greedy Completion and Crosscut Tree Bounds

Foundational embedding theorems for $3$-uniform hypergraph expansions `F.uniformExpansion 3`:

1. **Degree-edge bound (`SimpleGraph.card_le_two_mul_edgeFinset_of_no_isolated`)**:
   if a finite simple graph `F` has no isolated vertices, then `|U| ≤ 2 * |E(F)|`.
2. **Partial greedy embedding (`exists_uniformExpansion_three_embeds_of_partial`)**: extending a
   partial embedding of `F.uniformExpansion 3` into `H` when unextended edges have pair codegree
   at least `3 * #F.edgeFinset`.
3. **Two-`t`-set tree embedding
   (`SimpleGraph.IsTree.exists_uniformExpansion_three_embeds_of_two_t_sets`)**:
   embedding `T.uniformExpansion 3` into `H` from two distinct `t`-sets `S₁ ≠ S₂` (`t = σ(T) - 1`)
   and high-degree link graphs `G₁`, `G₂` on `V₁`, `V₂` with `(V₁ ∩ V₂).Nonempty`.

## Main declarations

- `SimpleGraph.card_le_two_mul_edgeFinset_of_no_isolated`
- `TauCeti.UniformHypergraph.exists_uniformExpansion_three_embeds_of_partial`
- `SimpleGraph.IsTree.exists_uniformExpansion_three_embeds_of_two_t_sets`
-/

@[expose] public section

open Finset

/-! ### 1. Degree bound for graphs without isolated vertices -/

namespace SimpleGraph

/-- If a finite simple graph `F` has no isolated vertices, then `|U| ≤ 2 * |E(F)|`. -/
theorem card_le_two_mul_edgeFinset_of_no_isolated {U : Type*} [Fintype U]
    {F : SimpleGraph U} [DecidableRel F.Adj] (h : ∀ u : U, ∃ v : U, F.Adj u v) :
    Fintype.card U ≤ 2 * #F.edgeFinset := by
  rw [← F.sum_degrees_eq_twice_card_edges]
  calc Fintype.card U = ∑ _u : U, 1 := by simp
    _ ≤ ∑ u : U, F.degree u := Finset.sum_le_sum fun u _ ↦ by
        obtain ⟨v, hv⟩ := h u
        rw [← F.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (F.mem_neighborFinset u v).mpr hv⟩

end SimpleGraph

/-! ### 2. Partial greedy expansion embedding -/

namespace TauCeti.UniformHypergraph

section PartialEmbedding

private lemma exists_greedy_completion {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {F : SimpleGraph U} [DecidableRel F.Adj]
    {H : UniformHypergraph 3 V} (hcard : Fintype.card U ≤ 2 * #F.edgeFinset)
    (φ : U ↪ V) (E₀ : Finset ↥F.edgeFinset) (w₀ : ↥F.edgeFinset → V)
    (hw_inj : Set.InjOn w₀ E₀) (hw_disj : ∀ e ∈ E₀, ∀ u : U, w₀ e ≠ φ u)
    (hw_edge : ∀ e ∈ E₀, e.1.toFinset.image φ ∪ {w₀ e} ∈ H.edges)
    (hdeg : ∀ e : ↥F.edgeFinset, e ∉ E₀ → 3 * #F.edgeFinset ≤ H.codegree (e.1.toFinset.image φ)) :
    ∀ E : Finset ↥F.edgeFinset, E₀ ⊆ E →
      ∃ w : ↥F.edgeFinset → V,
        Set.InjOn w E ∧ (∀ e ∈ E, ∀ u : U, w e ≠ φ u) ∧
          (∀ e ∈ E, e.1.toFinset.image φ ∪ {w e} ∈ H.edges) := by
  classical
  have hstep : ∀ n : ℕ, ∀ E : Finset ↥F.edgeFinset, E₀ ⊆ E → (E \ E₀).card = n →
      ∃ w : ↥F.edgeFinset → V,
        Set.InjOn w E ∧ (∀ e ∈ E, ∀ u : U, w e ≠ φ u) ∧
          (∀ e ∈ E, e.1.toFinset.image φ ∪ {w e} ∈ H.edges) := by
    intro n
    induction n with
    | zero =>
      intro E hsub hcard0
      have hEq : E = E₀ := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp hcard0)) hsub
      subst hEq
      exact ⟨w₀, hw_inj, hw_disj, hw_edge⟩
    | succ n ih =>
      intro E hsub hcard_succ
      have hdiff_ne : (E \ E₀).Nonempty := Finset.card_pos.mp (by omega)
      rcases hdiff_ne with ⟨e, he_diff⟩
      have heE : e ∈ E := (Finset.mem_sdiff.mp he_diff).1
      have he_not_E₀ : e ∉ E₀ := (Finset.mem_sdiff.mp he_diff).2
      have hsub' : E₀ ⊆ E.erase e := Finset.subset_erase.mpr ⟨hsub, he_not_E₀⟩
      have hdiff_eq : E.erase e \ E₀ = (E \ E₀).erase e := by ext x; simp [and_comm, and_left_comm]
      have hcard' : (E.erase e \ E₀).card = n := by
        rw [hdiff_eq, Finset.card_erase_of_mem he_diff, hcard_succ]; omega
      obtain ⟨w, hw_inj', hw_disj', hw_edge'⟩ := ih (E.erase e) hsub' hcard'
      let P : Finset V := e.1.toFinset.image φ
      have hP_card : #P = 2 := by
        rw [Finset.card_image_of_injective _ φ.injective, F.card_toFinset_mem_edgeFinset e]
      let used : Finset V := Finset.univ.image φ ∪ (E.erase e).image w
      have hE'_lt : #(E.erase e) < #F.edgeFinset := by
        calc #(E.erase e) < #E := Finset.card_erase_lt_of_mem heE
          _ ≤ #(Finset.univ : Finset ↥F.edgeFinset) := Finset.card_le_univ E
          _ = #F.edgeFinset := by simp
      have hused_lt : #used < 3 * #F.edgeFinset := by
        calc #used ≤ #(Finset.univ.image φ) + #((E.erase e).image w) := Finset.card_union_le _ _
          _ ≤ Fintype.card U + #(E.erase e) :=
              Nat.add_le_add (Finset.card_image_le.trans (by simp)) Finset.card_image_le
          _ < 2 * #F.edgeFinset + #F.edgeFinset := Nat.add_lt_add_of_le_of_lt hcard hE'_lt
          _ = 3 * #F.edgeFinset := by omega
      let cand : Finset (Finset V) := H.edges.filter (P ⊆ ·)
      have hcand_ge : 3 * #F.edgeFinset ≤ #cand := by
        dsimp only [cand]
        rw [← H.codegree_def]
        exact hdeg e he_not_E₀
      let extVerts : Finset V := cand.biUnion (fun h ↦ h \ P)
      have hcand_le_ext : #cand ≤ #extVerts := by
        have hmem_sdiff : ∀ h ∈ cand, (h \ P).Nonempty := fun h hh ↦ by
          have hh' := Finset.mem_filter.mp hh
          exact Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hh'.2,
            H.edge_card h hh'.1, hP_card]; omega)
        obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < #P)
        refine Finset.card_le_card_of_injOn
          (fun h ↦ if hh : h ∈ cand then (hmem_sdiff h hh).choose else v₀) ?_ ?_
        · intro h hh
          have hh' : h ∈ cand := Finset.mem_coe.mp hh
          simp only [hh', ↓reduceDIte]
          exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨h, hh', (hmem_sdiff h hh').choose_spec⟩)
        · intro h₁ hh₁ h₂ hh₂ hEq
          have hh₁' : h₁ ∈ cand := Finset.mem_coe.mp hh₁
          have hh₂' : h₂ ∈ cand := Finset.mem_coe.mp hh₂
          simp only [hh₁', hh₂', ↓reduceDIte] at hEq
          have hz₁ : (hmem_sdiff h₁ hh₁').choose ∈ h₁ \ P := (hmem_sdiff h₁ hh₁').choose_spec
          have hz₂ : (hmem_sdiff h₂ hh₂').choose ∈ h₂ \ P := (hmem_sdiff h₂ hh₂').choose_spec
          have hcard₁ : #(h₁ \ P) = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hh₁').2,
              H.edge_card h₁ (Finset.mem_filter.mp hh₁').1, hP_card]
          have hcard₂ : #(h₂ \ P) = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hh₂').2,
              H.edge_card h₂ (Finset.mem_filter.mp hh₂').1, hP_card]
          obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hcard₁
          obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp hcard₂
          have ha₁_eq : (hmem_sdiff h₁ hh₁').choose = a₁ :=
            Finset.mem_singleton.mp (ha₁ ▸ hz₁)
          have ha₂_eq : (hmem_sdiff h₂ hh₂').choose = a₂ :=
            Finset.mem_singleton.mp (ha₂ ▸ hz₂)
          have hdiff_eq : h₁ \ P = h₂ \ P := by rw [ha₁, ha₂, ← ha₁_eq, ← ha₂_eq, hEq]
          rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hh₁').2,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hh₂').2, hdiff_eq]
      have hext_ne : (extVerts \ used).Nonempty := Finset.card_pos.mp (by
        have h1 := Finset.card_sdiff_add_card_inter extVerts used
        have h2 := Finset.card_le_card (Finset.inter_subset_right : extVerts ∩ used ⊆ used)
        omega)
      rcases hext_ne with ⟨z, hz⟩
      rcases Finset.mem_sdiff.mp hz with ⟨hz_ext, hz_unused⟩
      rcases Finset.mem_biUnion.mp hz_ext with ⟨h, hh_cand, hz_sdiff⟩
      rcases Finset.mem_filter.mp hh_cand with ⟨hh_edges, hPh⟩
      rcases Finset.mem_sdiff.mp hz_sdiff with ⟨hzh, hzP⟩
      have hinsert_eq : P ∪ {z} = h := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_union.mp hx with hxP | hxz
          · exact hPh hxP
          · rw [Finset.mem_singleton.mp hxz]; exact hzh
        · rw [Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem hzP,
            hP_card, H.edge_card h hh_edges]
      let w' : ↥F.edgeFinset → V := Function.update w e z
      have hw'_e : w' e = z := Function.update_self e z w
      have hw'_ne : ∀ {e'}, e' ≠ e → w' e' = w e' := fun hne ↦ Function.update_of_ne hne z w
      refine ⟨w', ?_, ?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ hEq
        by_cases h1 : e₁ = e <;> by_cases h2 : e₂ = e
        · exact h1.trans h2.symm
        · have he₂' : e₂ ∈ E.erase e := Finset.mem_erase.mpr ⟨h2, he₂⟩
          rw [h1, hw'_e, hw'_ne h2] at hEq
          exact absurd (hEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem w he₂'))
            hz_unused
        · have he₁' : e₁ ∈ E.erase e := Finset.mem_erase.mpr ⟨h1, he₁⟩
          rw [h2, hw'_e, hw'_ne h1] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem w he₁'))
            hz_unused
        · have he₁' : e₁ ∈ E.erase e := Finset.mem_erase.mpr ⟨h1, he₁⟩
          have he₂' : e₂ ∈ E.erase e := Finset.mem_erase.mpr ⟨h2, he₂⟩
          rw [hw'_ne h1, hw'_ne h2] at hEq
          exact hw_inj' he₁' he₂' hEq
      · intro e' he' u
        by_cases heq : e' = e
        · rw [heq, hw'_e]
          intro hEq
          exact hz_unused (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hEq.symm⟩))
        · rw [hw'_ne heq]
          exact hw_disj' e' (Finset.mem_erase.mpr ⟨heq, he'⟩) u
      · intro e' he'
        by_cases heq : e' = e
        · rw [heq, hw'_e, hinsert_eq]; exact hh_edges
        · rw [hw'_ne heq]
          exact hw_edge' e' (Finset.mem_erase.mpr ⟨heq, he'⟩)
  intro E hsub
  exact hstep (E \ E₀).card E hsub rfl

/-- **Partial greedy expansion embedding**: if `F` has `1 ≤ #F.edgeFinset` and
`|U| ≤ 2 * #F.edgeFinset`, `φ : U ↪ V` embeds the vertices of `F` into `V`, a subset `E₀` of
edges of `F` already have pairwise-distinct third vertices `w e` disjoint from `Set.range φ`
completing `e.image φ ∪ {w e}` to edges of `H`, and every remaining edge `e ∉ E₀` has pair
codegree at least `3 * #F.edgeFinset` in `H`, then `(F.uniformExpansion 3).Embeds H`. -/
theorem exists_uniformExpansion_three_embeds_of_partial {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {F : SimpleGraph U} [DecidableRel F.Adj]
    {H : UniformHypergraph 3 V} (_hm : 1 ≤ #F.edgeFinset)
    (hcard : Fintype.card U ≤ 2 * #F.edgeFinset) (φ : U ↪ V) (E₀ : Finset ↥F.edgeFinset)
    (w : ↥E₀ → V) (hw_inj : Function.Injective w) (hw_disj : ∀ (e : ↥E₀) (u : U), w e ≠ φ u)
    (hw_edge : ∀ e : ↥E₀, e.1.1.toFinset.image φ ∪ {w e} ∈ H.edges)
    (hdeg : ∀ e : ↥F.edgeFinset, e ∉ E₀ → 3 * #F.edgeFinset ≤ H.codegree (e.1.toFinset.image φ)) :
    (F.uniformExpansion 3).Embeds H := by
  classical
  have hne_e : ∀ e : ↥F.edgeFinset, e.1.toFinset.Nonempty := fun e ↦
    Finset.card_pos.mp (by rw [F.card_toFinset_mem_edgeFinset e]; omega)
  let w₀ : ↥F.edgeFinset → V := fun e ↦
    if he : e ∈ E₀ then w ⟨e, he⟩ else φ (hne_e e).choose
  have hw₀_inj : Set.InjOn w₀ E₀ := fun e₁ he₁ e₂ he₂ hEq ↦ by
    have he₁' : e₁ ∈ E₀ := Finset.mem_coe.mp he₁
    have he₂' : e₂ ∈ E₀ := Finset.mem_coe.mp he₂
    simp only [w₀, he₁', he₂', ↓reduceDIte] at hEq
    exact congrArg Subtype.val (hw_inj hEq)
  have hw₀_disj : ∀ e ∈ E₀, ∀ u : U, w₀ e ≠ φ u := fun e he u ↦ by
    simp only [w₀, he, ↓reduceDIte]; exact hw_disj ⟨e, he⟩ u
  have hw₀_edge : ∀ e ∈ E₀, e.1.toFinset.image φ ∪ {w₀ e} ∈ H.edges := fun e he ↦ by
    simp only [w₀, he, ↓reduceDIte]; exact hw_edge ⟨e, he⟩
  obtain ⟨w_full, hw_inj_full, hw_disj_full, hw_edge_full⟩ :=
    exists_greedy_completion hcard φ E₀ w₀ hw₀_inj hw₀_disj hw₀_edge hdeg Finset.univ
      (Finset.subset_univ E₀)
  let f : U ⊕ (↥F.edgeFinset × Fin (3 - 2)) → V := Sum.elim φ (fun p ↦ w_full p.1)
  have hf_inj : Function.Injective f := by
    rintro (u₁ | ⟨e₁, i₁⟩) (u₂ | ⟨e₂, i₂⟩) hEq
    · exact congrArg Sum.inl (φ.injective hEq)
    · exact absurd hEq.symm (hw_disj_full e₂ (Finset.mem_univ e₂) u₁)
    · exact absurd hEq (hw_disj_full e₁ (Finset.mem_univ e₁) u₂)
    · have he : e₁ = e₂ :=
        hw_inj_full (Finset.mem_coe.mpr (Finset.mem_univ e₁))
          (Finset.mem_coe.mpr (Finset.mem_univ e₂)) hEq
      have hi : i₁ = i₂ := Fin.ext (by omega)
      subst he; subst hi; rfl
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hf_inj, isHom_iff.mpr fun g hg ↦ ?_⟩⟩
  rcases (SimpleGraph.mem_edges_uniformExpansion_iff.mp hg).2 with ⟨e, rfl⟩
  have himg₁ : (e.1.toFinset.image (Sum.inl : U → U ⊕ (↥F.edgeFinset × Fin (3 - 2)))).image f =
      e.1.toFinset.image φ := by
    rw [Finset.image_image]; rfl
  have himg₂ : ((Finset.univ : Finset (Fin (3 - 2))).image
      (fun i ↦ (Sum.inr (e, i) : U ⊕ (↥F.edgeFinset × Fin (3 - 2))))).image f =
      {w_full e} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; rfl
    · rintro rfl; exact ⟨Sum.inr (e, ⟨0, by omega⟩), ⟨⟨0, by omega⟩, rfl⟩, rfl⟩
  rw [Finset.image_union, himg₁, himg₂]
  exact hw_edge_full e (Finset.mem_univ e)

end PartialEmbedding

end TauCeti.UniformHypergraph

/-! ### 3. Two-`t`-set tree expansion embedding -/

namespace SimpleGraph

section TwoTSets

private lemma alloc_two_sets {V : Type*} {S₁ S₂ : Finset V} {t n₁ n₂ : ℕ}
    (hS₁ : S₁.card = t) (hS₂ : S₂.card = t) (hne : S₁ ≠ S₂)
    (hn₁ : n₁ ≤ t) (hn₂ : n₂ ≤ t) (hsum : n₁ + n₂ ≤ t + 1) :
    ∃ B₁ B₂ : Finset V, B₁ ⊆ S₁ ∧ B₂ ⊆ S₂ ∧ Disjoint B₁ B₂ ∧ B₁.card = n₁ ∧ B₂.card = n₂ := by
  classical
  let M : Finset V := S₁ ∩ S₂
  let D₁ : Finset V := S₁ \ S₂
  let D₂ : Finset V := S₂ \ S₁
  have hM_lt : M.card < t := by
    by_contra hge
    have hM_eq : M.card = t := Nat.le_antisymm
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq hS₁) (by omega)
    have h1 : M = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : M = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  have hD₁_card : D₁.card = t - M.card := by
    have := Finset.card_sdiff_add_card_inter S₁ S₂
    change D₁.card + M.card = S₁.card at this; omega
  have hD₂_card : D₂.card = t - M.card := by
    have := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm] at this
    change D₂.card + M.card = S₂.card at this; omega
  let k₁ := min n₁ (t - M.card)
  let k₂ := min n₂ (t - M.card)
  let r₁ := n₁ - k₁
  let r₂ := n₂ - k₂
  have hr_sum : r₁ + r₂ ≤ M.card := by omega
  obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq (by omega : k₁ ≤ D₁.card)
  obtain ⟨A₂, hA₂_sub, hA₂_card⟩ := Finset.exists_subset_card_eq (by omega : k₂ ≤ D₂.card)
  obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hr_sum
  obtain ⟨C₁, hC₁_sub, hC₁_card⟩ := Finset.exists_subset_card_eq (by omega : r₁ ≤ C.card)
  let C₂ := C \ C₁
  have hC₂_card : C₂.card = r₂ := by
    have := Finset.card_sdiff_add_card_inter C C₁
    rw [Finset.inter_eq_right.mpr hC₁_sub] at this
    change C₂.card + C₁.card = C.card at this; omega
  have hdisj_D₁M : Disjoint D₁ M := Finset.disjoint_left.mpr fun x hx₁ hxM ↦
    (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mp hxM).2
  have hdisj_D₂M : Disjoint D₂ M := Finset.disjoint_left.mpr fun x hx₂ hxM ↦
    (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_inter.mp hxM).1
  have hdisj_D₁D₂ : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_sdiff.mp hx₂).1
  refine ⟨A₁ ∪ C₁, A₂ ∪ C₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset (hA₁_sub.trans Finset.sdiff_subset)
      ((hC₁_sub.trans hC_sub).trans Finset.inter_subset_left)
  · exact Finset.union_subset (hA₂_sub.trans Finset.sdiff_subset)
      ((Finset.sdiff_subset.trans hC_sub).trans Finset.inter_subset_right)
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨hdisj_D₁D₂.mono hA₁_sub hA₂_sub,
          hdisj_D₁M.mono hA₁_sub (Finset.sdiff_subset.trans hC_sub)⟩,
       Finset.disjoint_union_right.mpr
        ⟨hdisj_D₂M.symm.mono (hC₁_sub.trans hC_sub) hA₂_sub, disjoint_sdiff_self_right⟩⟩
  · rw [Finset.card_union_of_disjoint (hdisj_D₁M.mono hA₁_sub (hC₁_sub.trans hC_sub)),
      hA₁_card, hC₁_card]; omega
  · rw [Finset.card_union_of_disjoint
      (hdisj_D₂M.mono hA₂_sub (Finset.sdiff_subset.trans hC_sub)), hA₂_card, hC₂_card]; omega

private lemma exists_cut_vertex_not_mem_indep {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [DecidableRel T.Adj] (hT : T.IsTree)
    {I : Finset U} {R : Finset (Sym2 U)} (hIR : T.IsCrosscutPair I R)
    (hc : 2 ≤ T.crosscutNumber) :
    ∃ u₀ : U, u₀ ∉ I ∧ 2 ≤ T.degree u₀ := by
  classical
  rcases hIR with ⟨hI_ind, hR_eq, hcard_sum⟩
  by_cases hI0 : I.card = 0
  · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI0
    have hR_card : R.card = #T.edgeFinset := by simp [hR_eq, hI_empty]
    have hedge : 2 ≤ #T.edgeFinset := by omega
    have hcard_U : #T.edgeFinset + 1 = Fintype.card U := hT.card_edgeFinset
    have hsum_gt : Fintype.card U < ∑ u : U, T.degree u := by
      rw [T.sum_degrees_eq_twice_card_edges]; omega
    by_contra hno
    push Not at hno
    have hle : ∑ u : U, T.degree u ≤ ∑ _u : U, 1 := Finset.sum_le_sum fun u _ ↦ by
      have := hno u (by simp [hI_empty]); omega
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hle
    omega
  · by_cases hI1 : I.card = 1
    · obtain ⟨v, hvI⟩ := Finset.card_eq_one.mp hI1
      have hR_pos : 1 ≤ R.card := by omega
      obtain ⟨e, heR⟩ := Finset.card_pos.mp hR_pos
      induction e using Sym2.ind with | _ x y =>
      have he_mem := Finset.mem_filter.mp (hR_eq ▸ heR)
      have hadj : T.Adj x y := T.mem_edgeFinset.mp he_mem.1
      have hxI : x ∉ I := he_mem.2 x (Sym2.mem_mk_left x y)
      have hyI : y ∉ I := he_mem.2 y (Sym2.mem_mk_right x y)
      have hxv : x ≠ v := fun h ↦ hxI (by simp [hvI, h])
      have hyv : y ≠ v := fun h ↦ hyI (by simp [hvI, h])
      obtain ⟨p⟩ := hT.connected v x
      let q := p.toPath
      by_cases hy_mem : y ∈ q.1.support
      · have hy_ne_x : y ≠ x := hadj.ne.symm
        let i := q.1.support.idxOf y
        have hi_lt : i < q.1.support.length := List.idxOf_lt_length_of_mem hy_mem
        have hi_le : i ≤ q.1.length := by have := q.1.length_support; omega
        have hget_i : q.1.getVert i = y := q.1.getVert_support_idxOf hy_mem
        have hi_ne0 : i ≠ 0 := fun h0 ↦ hyv (by rw [← hget_i, h0, q.1.getVert_zero])
        have hi_ne_len : i ≠ q.1.length := fun hl ↦
          hy_ne_x (by rw [← hget_i, hl, q.1.getVert_length])
        have h₁ : T.Adj y (q.1.getVert (i - 1)) := by
          rw [← hget_i, show i = (i - 1) + 1 by omega]
          exact (q.1.adj_getVert_succ (by omega)).symm
        have h₂ : T.Adj y (q.1.getVert (i + 1)) := by
          rw [← hget_i]; exact q.1.adj_getVert_succ (by omega)
        have hne : q.1.getVert (i - 1) ≠ q.1.getVert (i + 1) := fun hEq ↦ by
          have := q.property.getVert_injOn (by simp; omega) (by simp; omega) hEq
          omega
        exact ⟨y, hyI, by
          rw [← T.card_neighborFinset_eq_degree]
          exact Finset.one_lt_card.mpr ⟨_, (T.mem_neighborFinset y _).mpr h₁,
            _, (T.mem_neighborFinset y _).mpr h₂, hne⟩⟩
      · have hq_not_nil : ¬ q.1.Nil := SimpleGraph.Walk.not_nil_of_ne hxv.symm
        let u_prev := q.1.penultimate
        have hprev_adj : T.Adj u_prev x := q.1.adj_penultimate hq_not_nil
        have hprev_mem : u_prev ∈ q.1.support := q.1.getVert_mem_support _
        have hne_prev : u_prev ≠ y := fun h ↦ hy_mem (h ▸ hprev_mem)
        exact ⟨x, hxI, by
          rw [← T.card_neighborFinset_eq_degree]
          exact Finset.one_lt_card.mpr ⟨u_prev, (T.mem_neighborFinset x u_prev).mpr hprev_adj.symm,
            y, (T.mem_neighborFinset x y).mpr hadj, hne_prev⟩⟩
    · have hI2 : 2 ≤ I.card := by omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp hI2
      obtain ⟨p⟩ := hT.connected u₁ u₂
      let q := p.toPath
      have hnot_adj : ¬ T.Adj u₁ u₂ := fun hadj ↦ hI_ind hu₁ hu₂ hu_ne hadj
      cases hq : q.1 with
      | nil => exact absurd rfl hu_ne
      | @cons _ w _ hadj₁ r =>
        cases hr : r with
        | nil => exact absurd (by simpa [hq, hr] using hadj₁) hnot_adj
        | @cons _ u₃ _ hadj₂ r' =>
          have hnodup : q.1.support.Nodup := q.2.support_nodup
          rw [hq, hr] at hnodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
            not_or] at hnodup
          have hne_u₁_u₃ : u₁ ≠ u₃ := fun h ↦ hnodup.1.2 (h ▸ r'.start_mem_support)
          have hw_not_I : w ∉ I := fun hwI ↦ hI_ind hu₁ hwI hadj₁.ne hadj₁
          exact ⟨w, hw_not_I, by
            rw [← T.card_neighborFinset_eq_degree]
            exact Finset.one_lt_card.mpr ⟨u₁, (T.mem_neighborFinset w u₁).mpr hadj₁.symm,
              u₃, (T.mem_neighborFinset w u₃).mpr hadj₂, hne_u₁_u₃⟩⟩

private lemma split_tree_at_vertex {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [DecidableRel T.Adj] (hT : T.IsTree) {u₀ : U} (hdeg : 2 ≤ T.degree u₀) :
    ∃ (U₁ U₂ : Finset U) (w₁ w₂ : U),
      u₀ ∉ U₁ ∧ u₀ ∉ U₂ ∧ Disjoint U₁ U₂ ∧ insert u₀ (U₁ ∪ U₂) = Finset.univ ∧
        w₁ ∈ U₁ ∧ w₂ ∈ U₂ ∧ T.Adj u₀ w₁ ∧ T.Adj u₀ w₂ ∧
        ∀ a ∈ U₁, ∀ b ∈ U₂, ¬ T.Adj a b := by
  classical
  have hcard_nbr : 2 ≤ (T.neighborFinset u₀).card := by
    rwa [T.card_neighborFinset_eq_degree]
  obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ := Finset.one_lt_card.mp hcard_nbr
  have hadj₁ : T.Adj u₀ w₁ := (T.mem_neighborFinset u₀ w₁).mp hw₁
  have hadj₂ : T.Adj u₀ w₂ := (T.mem_neighborFinset u₀ w₂).mp hw₂
  let Gdel : SimpleGraph {u : U // u ≠ u₀} := T.induce {u : U | u ≠ u₀}
  have hw₁_ne : w₁ ≠ u₀ := hadj₁.ne.symm
  have hw₂_ne : w₂ ≠ u₀ := hadj₂.ne.symm
  let U₁ : Finset U := Finset.univ.filter fun v : U ↦
    ∃ hv : v ≠ u₀, Gdel.Reachable ⟨w₁, hw₁_ne⟩ ⟨v, hv⟩
  let U₂ : Finset U := (Finset.univ.erase u₀) \ U₁
  have hu₀₁ : u₀ ∉ U₁ := fun h ↦ by
    rcases (Finset.mem_filter.mp h).2 with ⟨hne, _⟩; exact hne rfl
  have hu₀₂ : u₀ ∉ U₂ := fun h ↦ Finset.notMem_erase u₀ Finset.univ (Finset.mem_sdiff.mp h).1
  have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    (Finset.mem_sdiff.mp hx₂).2 hx₁
  have huniv : insert u₀ (U₁ ∪ U₂) = Finset.univ := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hv : v = u₀
    · exact Or.inl hv
    · by_cases hv1 : v ∈ U₁
      · exact Or.inr (Or.inl hv1)
      · exact Or.inr (Or.inr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, hv1⟩))
  have hw₁_U₁ : w₁ ∈ U₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw₁_ne, SimpleGraph.Reachable.refl _⟩
  have hw₂_not_U₁ : w₂ ∉ U₁ := by
    intro h
    rcases (Finset.mem_filter.mp h).2 with ⟨hw₂_ne', hreach⟩
    obtain ⟨p⟩ := hreach
    let q := p.toPath
    let fInd : Gdel →g T := (Embedding.induce {u : U | u ≠ u₀}).toHom
    let qT : T.Walk (fInd ⟨w₁, hw₁_ne⟩) (fInd ⟨w₂, hw₂_ne'⟩) := q.1.map fInd
    have hqT_nodup : qT.support.Nodup :=
      (q.2.map (f := fInd) Subtype.val_injective).support_nodup
    have hu₀_not_qT : u₀ ∉ qT.support := by
      intro hu₀
      dsimp only [qT] at hu₀
      rw [SimpleGraph.Walk.support_map] at hu₀
      rcases List.mem_map.mp hu₀ with ⟨x, _, hx⟩
      exact x.2 hx
    have hadj₁' : T.Adj u₀ (fInd ⟨w₁, hw₁_ne⟩) := hadj₁
    have hadj₂' : T.Adj u₀ (fInd ⟨w₂, hw₂_ne'⟩) := hadj₂
    let p₁ : T.Path u₀ (fInd ⟨w₂, hw₂_ne'⟩) :=
      ⟨SimpleGraph.Walk.cons hadj₁' qT, by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
        exact ⟨hu₀_not_qT, hqT_nodup⟩⟩
    let p₂ : T.Path u₀ (fInd ⟨w₂, hw₂_ne'⟩) :=
      ⟨SimpleGraph.Walk.cons hadj₂' SimpleGraph.Walk.nil, by simp [hadj₂'.ne]⟩
    have hp_eq : p₁ = p₂ := (hT.isAcyclic.subsingleton_path u₀ _).elim p₁ p₂
    have hcons_eq : SimpleGraph.Walk.cons hadj₁' qT =
        SimpleGraph.Walk.cons hadj₂' SimpleGraph.Walk.nil := congrArg Subtype.val hp_eq
    have hpen := congrArg SimpleGraph.Walk.snd hcons_eq
    simp only [SimpleGraph.Walk.snd_cons] at hpen
    exact hw_ne hpen
  have hw₂_U₂ : w₂ ∈ U₂ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw₂_ne, Finset.mem_univ w₂⟩, hw₂_not_U₁⟩
  refine ⟨U₁, U₂, w₁, w₂, hu₀₁, hu₀₂, hdisj, huniv, hw₁_U₁, hw₂_U₂, hadj₁, hadj₂, ?_⟩
  intro a ha b hb hadj_ab
  rcases (Finset.mem_filter.mp ha).2 with ⟨ha_ne, hreach_a⟩
  have hb_ne : b ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1
  have hreach_ab : Gdel.Reachable ⟨a, ha_ne⟩ ⟨b, hb_ne⟩ :=
    SimpleGraph.Adj.reachable hadj_ab
  exact (Finset.mem_sdiff.mp hb).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_ne, hreach_a.trans hreach_ab⟩)

private lemma card_edgeFinset_le_of_isAcyclic_induce {V : Type*} [Fintype V]
    (H : SimpleGraph V) [Fintype H.edgeSet] [Nonempty V] (hH : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card V := by
  have h := hH.ncard_edgeSet_add_one_le_card
  rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h

private lemma exists_leaf_ne_in_acyclic_finset {U : Type*}
    {T : SimpleGraph U} (hacyc : T.IsAcyclic)
    (S : Finset U) (u₀ : U) (hu₀ : u₀ ∈ S) (hcard : 2 ≤ S.card) :
    ∃ x ∈ S, x ≠ u₀ ∧ ∀ y ∈ S, ∀ z ∈ S, T.Adj x y → T.Adj x z → y = z := by
  classical
  let TS : SimpleGraph ↥S := T.induce (S : Set U)
  have hS_ne : Nonempty ↥S := ⟨⟨u₀, hu₀⟩⟩
  have hdeg_eq : ∀ x : ↥S, TS.degree x = (S.filter (T.Adj x.1)).card := fun x ↦ by
    rw [← TS.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_filter.mpr ⟨y.2, (TS.mem_neighborFinset x y).mp hy⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hadj⟩
      exact ⟨⟨v, hvS⟩, (TS.mem_neighborFinset x ⟨v, hvS⟩).mpr hadj, rfl⟩
  have huniq : ∀ x : U, (S.filter (T.Adj x)).card ≤ 1 →
      ∀ y ∈ S, ∀ z ∈ S, T.Adj x y → T.Adj x z → y = z := fun x hle y hy z hz hxy hxz ↦
    Finset.card_le_one.mp hle y (Finset.mem_filter.mpr ⟨hy, hxy⟩)
      z (Finset.mem_filter.mpr ⟨hz, hxz⟩)
  by_cases hdeg0 : TS.degree ⟨u₀, hu₀⟩ = 0
  · let S' := S.erase u₀
    have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hu₀
    have hS'_pos : 1 ≤ S'.card := by omega
    have hS'_ne : Nonempty ↥S' := Finset.card_pos.mp hS'_pos |>.to_subtype
    let TS' : SimpleGraph ↥S' := T.induce (S' : Set U)
    have hedge' : TS'.edgeFinset.card + 1 ≤ S'.card := by
      have h1 := card_edgeFinset_le_of_isAcyclic_induce TS' (hacyc.induce _)
      rwa [Fintype.card_coe] at h1
    have hsum' : ∑ y : ↥S', TS'.degree y < 2 * S'.card := by
      rw [TS'.sum_degrees_eq_twice_card_edges]; omega
    obtain ⟨y, hy_deg⟩ : ∃ y : ↥S', TS'.degree y ≤ 1 := by
      by_contra hall; push Not at hall
      have hle : ∑ _y : ↥S', 2 ≤ ∑ y : ↥S', TS'.degree y := Finset.sum_le_sum fun y _ ↦ hall y
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hle; omega
    have hyS : y.1 ∈ S := Finset.mem_of_mem_erase y.2
    have hy_ne : y.1 ≠ u₀ := (Finset.mem_erase.mp y.2).1
    have hnot_adj : ¬ T.Adj y.1 u₀ := fun hadj ↦ by
      have hadj' : TS.Adj ⟨u₀, hu₀⟩ ⟨y.1, hyS⟩ := hadj.symm
      rw [← TS.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hdeg0
      have hmem : (⟨y.1, hyS⟩ : ↥S) ∈ TS.neighborFinset ⟨u₀, hu₀⟩ :=
        (TS.mem_neighborFinset _ _).mpr hadj'
      rw [hdeg0] at hmem; exact Finset.notMem_empty _ hmem
    have hsub : S.filter (T.Adj y.1) = S'.filter (T.Adj y.1) := by
      ext z; simp only [S', Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hzS, hadj⟩ ↦ ⟨⟨fun hzu ↦ hnot_adj (hzu ▸ hadj), hzS⟩, hadj⟩,
        fun ⟨⟨_, hzS⟩, hadj⟩ ↦ ⟨hzS, hadj⟩⟩
    have hdeg_y' : TS'.degree y = (S'.filter (T.Adj y.1)).card := by
      rw [← TS'.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z _ ↦ z.1) ?_ ?_ ?_
      · intro z hz; exact Finset.mem_filter.mpr ⟨z.2, (TS'.mem_neighborFinset y z).mp hz⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, hadj⟩
        exact ⟨⟨v, hvS⟩, (TS'.mem_neighborFinset y ⟨v, hvS⟩).mpr hadj, rfl⟩
    exact ⟨y.1, hyS, hy_ne, huniq y.1 (by rw [hsub, ← hdeg_y']; exact hy_deg)⟩
  · have hedge : TS.edgeFinset.card + 1 ≤ S.card := by
      have h1 := card_edgeFinset_le_of_isAcyclic_induce TS (hacyc.induce _)
      rwa [Fintype.card_coe] at h1
    have hsum : ∑ x : ↥S, TS.degree x ≤ 2 * (S.card - 1) := by
      rw [TS.sum_degrees_eq_twice_card_edges]; omega
    have hsum_erase : ∑ x ∈ Finset.univ.erase (⟨u₀, hu₀⟩ : ↥S), TS.degree x <
        2 * (S.card - 1) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun x : ↥S ↦ TS.degree x)
        (Finset.mem_univ (⟨u₀, hu₀⟩ : ↥S))
      omega
    obtain ⟨x, hx_mem, hx_deg⟩ : ∃ x ∈ Finset.univ.erase (⟨u₀, hu₀⟩ : ↥S), TS.degree x ≤ 1 := by
      by_contra hall; push Not at hall
      have hle : ∑ _x ∈ Finset.univ.erase (⟨u₀, hu₀⟩ : ↥S), 2 ≤
          ∑ x ∈ Finset.univ.erase (⟨u₀, hu₀⟩ : ↥S), TS.degree x :=
        Finset.sum_le_sum fun x hx ↦ hall x hx
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_coe, smul_eq_mul] at hle
      omega
    have hx_ne : x.1 ≠ u₀ := fun h ↦ (Finset.mem_erase.mp hx_mem).1 (Subtype.ext h)
    exact ⟨x.1, x.2, hx_ne, huniq x.1 (by rw [← hdeg_eq x]; exact hx_deg)⟩

private lemma embed_acyclic_subset {U W : Type*}
    [Fintype W] {T : SimpleGraph U} (hacyc : T.IsAcyclic)
    {G : SimpleGraph W} [DecidableRel G.Adj] {B : ℕ} (hdeg : ∀ v : W, B ≤ G.degree v)
    (n : ℕ) :
    ∀ (S : Finset U) (u₀ : U), S.card = n → u₀ ∈ S → ∀ (r₀ : W) (avoid : Finset W),
      r₀ ∉ avoid → #S + #avoid ≤ B →
      ∃ φ : U → W, φ u₀ = r₀ ∧ Set.InjOn φ S ∧ (∀ u ∈ S, φ u ∉ avoid) ∧
        (∀ u ∈ S, ∀ v ∈ S, T.Adj u v → G.Adj (φ u) (φ v)) := by
  classical
  induction n with
  | zero =>
    intro S u₀ hcard hu₀
    rw [Finset.card_eq_zero] at hcard; subst hcard
    exact absurd hu₀ (Finset.notMem_empty _)
  | succ n ih =>
    intro S u₀ hcard hu₀ r₀ avoid hr₀ hB
    by_cases hn : n = 0
    · subst hn
      have hS_eq : S = {u₀} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        have : u₀ = a := Finset.mem_singleton.mp (ha ▸ hu₀)
        rw [ha, this]
      refine ⟨fun _ ↦ r₀, rfl, ?_, ?_, ?_⟩
      · intro a ha b hb _; rw [hS_eq] at ha hb
        exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
      · intro a _; exact hr₀
      · intro a ha b hb hadj; rw [hS_eq] at ha hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hadj
        exact absurd hadj (T.loopless.irrefl _)
    · have hS2 : 2 ≤ S.card := by omega
      obtain ⟨x, hxS, hx_ne, hx_uniq⟩ := exists_leaf_ne_in_acyclic_finset hacyc S u₀ hu₀ hS2
      let S' := S.erase x
      have hS'_card : S'.card = n := by rw [Finset.card_erase_of_mem hxS, hcard]; omega
      have hu₀' : u₀ ∈ S' := Finset.mem_erase.mpr ⟨hx_ne.symm, hu₀⟩
      obtain ⟨φ, hφ_u₀, hφ_inj, hφ_avoid, hφ_adj⟩ :=
        ih S' u₀ hS'_card hu₀' r₀ avoid hr₀ (by omega)
      let used : Finset W := S'.image φ ∪ avoid
      have hused_lt : #used < B := by
        calc #used ≤ #(S'.image φ) + #avoid := Finset.card_union_le _ _
          _ ≤ #S' + #avoid := Nat.add_le_add_right Finset.card_image_le _
          _ < #S + #avoid := by omega
          _ ≤ B := hB
      have hz_ex : ∃ z : W, z ∉ used ∧ ∀ y ∈ S', T.Adj x y → G.Adj z (φ y) := by
        by_cases hnbr : (S.filter (T.Adj x)).Nonempty
        · rcases hnbr with ⟨y, hy⟩
          rcases Finset.mem_filter.mp hy with ⟨hyS, hadj_xy⟩
          have hy_ne : y ≠ x := hadj_xy.ne.symm
          have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hy_ne, hyS⟩
          have hy_uniq : ∀ y' ∈ S', T.Adj x y' → y' = y := fun y' hy' hadj_xy' ↦
            hx_uniq y' (Finset.mem_of_mem_erase hy') y hyS hadj_xy' hadj_xy
          have hdeg_y : B ≤ (G.neighborFinset (φ y)).card := by
            rw [G.card_neighborFinset_eq_degree]; exact hdeg (φ y)
          have hdiff_ne : (G.neighborFinset (φ y) \ used).Nonempty := Finset.card_pos.mp (by
            have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset (φ y)) used
            have h2 := Finset.card_le_card
              (Finset.inter_subset_right : G.neighborFinset (φ y) ∩ used ⊆ used)
            omega)
          rcases hdiff_ne with ⟨z, hz⟩
          rcases Finset.mem_sdiff.mp hz with ⟨hz_nbr, hz_unused⟩
          refine ⟨z, hz_unused, fun y' hy' hadj_xy' ↦ ?_⟩
          rw [hy_uniq y' hy' hadj_xy']
          exact ((G.mem_neighborFinset (φ y) z).mp hz_nbr).symm
        · have hW_gt : B < Fintype.card W := by
            have hr0_deg := hdeg r₀
            rw [← G.card_neighborFinset_eq_degree] at hr0_deg
            have hsub : G.neighborFinset r₀ ⊆ Finset.univ.erase r₀ := fun w hw ↦
              Finset.mem_erase.mpr ⟨((G.mem_neighborFinset r₀ w).mp hw).ne.symm, Finset.mem_univ w⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ] at hle
            omega
          have hdiff_ne : (Finset.univ \ used).Nonempty := Finset.card_pos.mp (by
            have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset W) used
            have h2 := Finset.card_le_card (Finset.inter_subset_right : Finset.univ ∩ used ⊆ used)
            rw [Finset.card_univ] at h1
            omega)
          rcases hdiff_ne with ⟨z, hz⟩
          refine ⟨z, (Finset.mem_sdiff.mp hz).2, fun y hyS' hadj_xy ↦ ?_⟩
          exact absurd ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hyS', hadj_xy⟩⟩ hnbr
      rcases hz_ex with ⟨z, hz_unused, hz_adj⟩
      let φ' := Function.update φ x z
      refine ⟨φ', ?_, ?_, ?_, ?_⟩
      · dsimp only [φ']; rw [Function.update_of_ne hx_ne.symm, hφ_u₀]
      · intro a ha b hb hEq
        by_cases ha_x : a = x <;> by_cases hb_x : b = x
        · exact ha_x.trans hb_x.symm
        · have hbS' : b ∈ S' := Finset.mem_erase.mpr ⟨hb_x, hb⟩
          dsimp only [φ'] at hEq
          rw [ha_x, Function.update_self, Function.update_of_ne hb_x] at hEq
          exact absurd (hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem φ hbS')) hz_unused
        · have haS' : a ∈ S' := Finset.mem_erase.mpr ⟨ha_x, ha⟩
          dsimp only [φ'] at hEq
          rw [hb_x, Function.update_self, Function.update_of_ne ha_x] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem φ haS'))
            hz_unused
        · dsimp only [φ'] at hEq
          rw [Function.update_of_ne ha_x, Function.update_of_ne hb_x] at hEq
          exact hφ_inj (Finset.mem_erase.mpr ⟨ha_x, ha⟩) (Finset.mem_erase.mpr ⟨hb_x, hb⟩) hEq
      · intro a ha
        by_cases ha_x : a = x
        · dsimp only [φ']; rw [ha_x, Function.update_self]
          exact fun hmem ↦ hz_unused (Finset.mem_union_right _ hmem)
        · dsimp only [φ']; rw [Function.update_of_ne ha_x]
          exact hφ_avoid a (Finset.mem_erase.mpr ⟨ha_x, ha⟩)
      · intro a ha b hb hadj
        by_cases ha_x : a = x <;> by_cases hb_x : b = x
        · rw [ha_x, hb_x] at hadj; exact absurd hadj (T.loopless.irrefl _)
        · dsimp only [φ']; rw [ha_x, Function.update_self, Function.update_of_ne hb_x]
          exact hz_adj b (Finset.mem_erase.mpr ⟨hb_x, hb⟩) (ha_x ▸ hadj)
        · dsimp only [φ']; rw [hb_x, Function.update_self, Function.update_of_ne ha_x]
          exact (hz_adj a (Finset.mem_erase.mpr ⟨ha_x, ha⟩) (hb_x ▸ hadj).symm).symm
        · dsimp only [φ']; rw [Function.update_of_ne ha_x, Function.update_of_ne hb_x]
          exact hφ_adj a (Finset.mem_erase.mpr ⟨ha_x, ha⟩) b (Finset.mem_erase.mpr ⟨hb_x, hb⟩) hadj

private lemma split_crosscut_pair {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [DecidableRel T.Adj]
    {I : Finset U} {R : Finset (Sym2 U)} (_hI_ind : T.IsIndepSet (I : Set U))
    (hR_eq : R = T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I)
    {u₀ : U} (hu₀_not_I : u₀ ∉ I) {U₁ U₂ : Finset U} {w₁ w₂ : U}
    (hU_disj : Disjoint U₁ U₂) (hU_univ : insert u₀ (U₁ ∪ U₂) = Finset.univ)
    (hw₁ : w₁ ∈ U₁) (hw₂ : w₂ ∈ U₂) (hadj₁ : T.Adj u₀ w₁) (hadj₂ : T.Adj u₀ w₂)
    (hno_cross : ∀ a ∈ U₁, ∀ b ∈ U₂, ¬ T.Adj a b) :
    let I₁ := I ∩ U₁
    let I₂ := I ∩ U₂
    let R₁ := R.filter fun e ↦ ∀ v ∈ e, v ∈ insert u₀ U₁
    let R₂ := R.filter fun e ↦ ∀ v ∈ e, v ∈ insert u₀ U₂
    (I₁ ∪ I₂ = I ∧ Disjoint I₁ I₂) ∧ (R₁ ∪ R₂ = R ∧ Disjoint R₁ R₂) ∧
      1 ≤ I₁.card + R₁.card ∧ 1 ≤ I₂.card + R₂.card := by
  classical
  intro I₁ I₂ R₁ R₂
  have hI_split : I₁ ∪ I₂ = I ∧ Disjoint I₁ I₂ := by
    refine ⟨?_, Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Finset.disjoint_left.mp hU_disj (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2⟩
    ext x
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hx_ne : x ≠ u₀ := fun h ↦ hu₀_not_I (h ▸ hx)
      have hx_mem : x ∈ insert u₀ (U₁ ∪ U₂) := hU_univ ▸ Finset.mem_univ x
      rcases Finset.mem_insert.mp hx_mem with rfl | hx12
      · exact absurd rfl hx_ne
      · rcases Finset.mem_union.mp hx12 with h1 | h2
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, h2⟩
  have hR_split : R₁ ∪ R₂ = R ∧ Disjoint R₁ R₂ := by
    refine ⟨?_, Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_⟩
    · ext e
      simp only [R₁, R₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro heR
        induction e using Sym2.ind with | _ a b =>
        have heE := (Finset.mem_filter.mp (hR_eq ▸ heR)).1
        have hadj_ab : T.Adj a b := T.mem_edgeFinset.mp heE
        have hmem_a : a ∈ insert u₀ (U₁ ∪ U₂) := hU_univ ▸ Finset.mem_univ a
        have hmem_b : b ∈ insert u₀ (U₁ ∪ U₂) := hU_univ ▸ Finset.mem_univ b
        have hcase : (a ∈ insert u₀ U₁ ∧ b ∈ insert u₀ U₁) ∨
            (a ∈ insert u₀ U₂ ∧ b ∈ insert u₀ U₂) := by
          rcases Finset.mem_insert.mp hmem_a with rfl | ha12 <;>
            rcases Finset.mem_insert.mp hmem_b with rfl | hb12
          · exact absurd hadj_ab (T.loopless.irrefl _)
          · rcases Finset.mem_union.mp hb12 with hb1 | hb2
            · exact Or.inl ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb1⟩
            · exact Or.inr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb2⟩
          · rcases Finset.mem_union.mp ha12 with ha1 | ha2
            · exact Or.inl ⟨Finset.mem_insert_of_mem ha1, Finset.mem_insert_self _ _⟩
            · exact Or.inr ⟨Finset.mem_insert_of_mem ha2, Finset.mem_insert_self _ _⟩
          · rcases Finset.mem_union.mp ha12 with ha1 | ha2 <;>
              rcases Finset.mem_union.mp hb12 with hb1 | hb2
            · exact Or.inl ⟨Finset.mem_insert_of_mem ha1, Finset.mem_insert_of_mem hb1⟩
            · exact absurd hadj_ab (hno_cross a ha1 b hb2)
            · exact absurd hadj_ab.symm (hno_cross b hb1 a ha2)
            · exact Or.inr ⟨Finset.mem_insert_of_mem ha2, Finset.mem_insert_of_mem hb2⟩
        rcases hcase with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩
        · exact Or.inl ⟨heR, fun v hv ↦ by
            rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption⟩
        · exact Or.inr ⟨heR, fun v hv ↦ by
            rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption⟩
    · have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      have heE := (Finset.mem_filter.mp (hR_eq ▸ (Finset.mem_filter.mp he₁).1)).1
      induction e using Sym2.ind with | _ a b =>
      have hadj_ab : T.Adj a b := T.mem_edgeFinset.mp heE
      have ha1 := h1 a (Sym2.mem_mk_left a b)
      have ha2 := h2 a (Sym2.mem_mk_left a b)
      have hb1 := h1 b (Sym2.mem_mk_right a b)
      have hb2 := h2 b (Sym2.mem_mk_right a b)
      have hsub1 : ∀ x ∈ insert u₀ U₁, x ∈ insert u₀ U₂ → x = u₀ := fun x hx1 hx2 ↦ by
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · rfl
        · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
          · rfl
          · exact absurd hx2' (Finset.disjoint_left.mp hU_disj hx1')
      have ha0 := hsub1 a ha1 ha2
      have hb0 := hsub1 b hb1 hb2
      rw [ha0, hb0] at hadj_ab
      exact T.loopless.irrefl u₀ hadj_ab
  have hn₁_pos : 1 ≤ I₁.card + R₁.card := by
    by_cases hw₁I : w₁ ∈ I
    · exact Nat.le_add_right_of_le (Finset.card_pos.mpr ⟨w₁, Finset.mem_inter.mpr ⟨hw₁I, hw₁⟩⟩)
    · have hsR : s(u₀, w₁) ∈ R := by
        rw [hR_eq]
        exact Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr hadj₁, fun v hv ↦ by
          rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption⟩
      have hsR₁ : s(u₀, w₁) ∈ R₁ := Finset.mem_filter.mpr ⟨hsR, fun v hv ↦ by
        rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hw₁⟩
      exact Nat.le_add_left_of_le (Finset.card_pos.mpr ⟨s(u₀, w₁), hsR₁⟩)
  have hn₂_pos : 1 ≤ I₂.card + R₂.card := by
    by_cases hw₂I : w₂ ∈ I
    · exact Nat.le_add_right_of_le (Finset.card_pos.mpr ⟨w₂, Finset.mem_inter.mpr ⟨hw₂I, hw₂⟩⟩)
    · have hsR : s(u₀, w₂) ∈ R := by
        rw [hR_eq]
        exact Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr hadj₂, fun v hv ↦ by
          rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption⟩
      have hsR₂ : s(u₀, w₂) ∈ R₂ := Finset.mem_filter.mpr ⟨hsR, fun v hv ↦ by
        rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hw₂⟩
      exact Nat.le_add_left_of_le (Finset.card_pos.mpr ⟨s(u₀, w₂), hsR₂⟩)
  exact ⟨hI_split, hR_split, hn₁_pos, hn₂_pos⟩

private lemma combine_tree_branches {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {u₀ : U} {U₁ U₂ I₁ I₂ : Finset U} {B₁ B₂ V₁ V₂ : Finset V}
    (hu₀_not_I : u₀ ∉ I₁ ∪ I₂) (hU_disj : Disjoint U₁ U₂)
    (hU_univ : insert u₀ (U₁ ∪ U₂) = Finset.univ)
    (hI₁_sub : I₁ ⊆ U₁) (hI₂_sub : I₂ ⊆ U₂) (hB_disj : Disjoint B₁ B₂)
    (hBV_disj : ∀ b ∈ B₁ ∪ B₂, ∀ v ∈ V₁ ∪ V₂, b ≠ v)
    (e₁ : U → ↥B₁) (he₁_inj : Set.InjOn e₁ I₁)
    (e₂ : U → ↥B₂) (he₂_inj : Set.InjOn e₂ I₂)
    (φ₁ : U → ↥V₁) (φ₂ : U → ↥V₂) (hφ₁_u₀ : (φ₁ u₀).1 = (φ₂ u₀).1)
    (hφ₁_inj : Set.InjOn φ₁ (((insert u₀ U₁) \ I₁ : Finset U) : Set U))
    (hφ₂_inj : Set.InjOn φ₂ (((insert u₀ U₂) \ I₂ : Finset U) : Set U))
    (hdisj_W : ∀ a ∈ (insert u₀ U₁) \ I₁, a ≠ u₀ → ∀ b ∈ (insert u₀ U₂) \ I₂,
      (φ₁ a).1 ≠ (φ₂ b).1) :
    ∃ φ : U ↪ V,
      (∀ u ∈ I₁, φ u = (e₁ u).1) ∧
      (∀ u ∈ I₂, φ u = (e₂ u).1) ∧
      (∀ u ∈ (insert u₀ U₁) \ I₁, φ u = (φ₁ u).1) ∧
      (∀ u ∈ (insert u₀ U₂) \ I₂, φ u = (φ₂ u).1) := by
  classical
  let W₁ := (insert u₀ U₁) \ I₁
  let W₂ := (insert u₀ U₂) \ I₂
  have hI₁₂_disj : Disjoint I₁ I₂ := hU_disj.mono hI₁_sub hI₂_sub
  have hu₀_W₁ : u₀ ∈ W₁ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_self _ _, fun h ↦ hu₀_not_I (Finset.mem_union_left _ h)⟩
  let φ_fun : U → V := fun u ↦
    if hu₁ : u ∈ I₁ then (e₁ u).1
    else if hu₂ : u ∈ I₂ then (e₂ u).1
    else if huW₁ : u ∈ W₁ then (φ₁ u).1
    else (φ₂ u).1
  have hφ_I₁ : ∀ u ∈ I₁, φ_fun u = (e₁ u).1 := fun u hu ↦ by
    dsimp only [φ_fun]; exact dite_eq_left hu
  have hφ_I₂ : ∀ u ∈ I₂, φ_fun u = (e₂ u).1 := fun u hu ↦ by
    have hnot : u ∉ I₁ := fun h ↦ Finset.disjoint_left.mp hI₁₂_disj h hu
    dsimp only [φ_fun]
    rw [dite_eq_right hnot, dite_eq_left hu]
  have hφ_W₁ : ∀ u ∈ W₁, φ_fun u = (φ₁ u).1 := fun u hu ↦ by
    have hnot1 : u ∉ I₁ := (Finset.mem_sdiff.mp hu).2
    have hnot2 : u ∉ I₂ := fun h ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hu).1 with rfl | huU₁
      · exact hu₀_not_I (Finset.mem_union_right _ h)
      · exact Finset.disjoint_left.mp hU_disj huU₁ (hI₂_sub h)
    dsimp only [φ_fun]
    rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left hu]
  have hφ_W₂ : ∀ u ∈ W₂, φ_fun u = (φ₂ u).1 := fun u hu ↦ by
    by_cases hu0 : u = u₀
    · rw [hu0, hφ_W₁ u₀ hu₀_W₁, hφ₁_u₀]
    · have hnot1 : u ∉ I₁ := fun h ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hu).1 with rfl | huU₂
        · exact hu0 rfl
        · exact Finset.disjoint_left.mp hU_disj (hI₁_sub h) huU₂
      have hnot2 : u ∉ I₂ := (Finset.mem_sdiff.mp hu).2
      have hnotW₁ : u ∉ W₁ := fun h ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp h).1 with rfl | huU₁
        · exact hu0 rfl
        · rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hu).1 with rfl | huU₂
          · exact hu0 rfl
          · exact Finset.disjoint_left.mp hU_disj huU₁ huU₂
      dsimp only [φ_fun]
      rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_right hnotW₁]
  have hpart : ∀ u : U, u ∈ I₁ ∨ u ∈ I₂ ∨ u ∈ W₁ ∨ u ∈ W₂ := fun u ↦ by
    by_cases h1 : u ∈ I₁
    · exact Or.inl h1
    · by_cases h2 : u ∈ I₂
      · exact Or.inr (Or.inl h2)
      · have hu_mem := hU_univ ▸ Finset.mem_univ u
        rcases Finset.mem_insert.mp hu_mem with rfl | hu12
        · exact Or.inr (Or.inr (Or.inl hu₀_W₁))
        · rcases Finset.mem_union.mp hu12 with hu1 | hu2
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hu1, h1⟩)))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hu2, h2⟩)))
  have hφ_inj : Function.Injective φ_fun := by
    intro a b hEq
    rcases hpart a with haI1 | haI2 | haW1 | haW2 <;>
      rcases hpart b with hbI1 | hbI2 | hbW1 | hbW2
    · rw [hφ_I₁ a haI1, hφ_I₁ b hbI1] at hEq
      exact he₁_inj haI1 hbI1 (Subtype.ext hEq)
    · rw [hφ_I₁ a haI1, hφ_I₂ b hbI2] at hEq
      exact absurd hEq (fun h ↦ Finset.disjoint_left.mp hB_disj (e₁ a).2 (h ▸ (e₂ b).2))
    · rw [hφ_I₁ a haI1, hφ_W₁ b hbW1] at hEq
      exact absurd hEq (hBV_disj _ (Finset.mem_union_left _ (e₁ a).2) _
        (Finset.mem_union_left _ (φ₁ b).2))
    · rw [hφ_I₁ a haI1, hφ_W₂ b hbW2] at hEq
      exact absurd hEq (hBV_disj _ (Finset.mem_union_left _ (e₁ a).2) _
        (Finset.mem_union_right _ (φ₂ b).2))
    · rw [hφ_I₂ a haI2, hφ_I₁ b hbI1] at hEq
      exact absurd hEq.symm (fun h ↦ Finset.disjoint_left.mp hB_disj (e₁ b).2 (h ▸ (e₂ a).2))
    · rw [hφ_I₂ a haI2, hφ_I₂ b hbI2] at hEq
      exact he₂_inj haI2 hbI2 (Subtype.ext hEq)
    · rw [hφ_I₂ a haI2, hφ_W₁ b hbW1] at hEq
      exact absurd hEq (hBV_disj _ (Finset.mem_union_right _ (e₂ a).2) _
        (Finset.mem_union_left _ (φ₁ b).2))
    · rw [hφ_I₂ a haI2, hφ_W₂ b hbW2] at hEq
      exact absurd hEq (hBV_disj _ (Finset.mem_union_right _ (e₂ a).2) _
        (Finset.mem_union_right _ (φ₂ b).2))
    · rw [hφ_W₁ a haW1, hφ_I₁ b hbI1] at hEq
      exact absurd hEq.symm (hBV_disj _ (Finset.mem_union_left _ (e₁ b).2) _
        (Finset.mem_union_left _ (φ₁ a).2))
    · rw [hφ_W₁ a haW1, hφ_I₂ b hbI2] at hEq
      exact absurd hEq.symm (hBV_disj _ (Finset.mem_union_right _ (e₂ b).2) _
        (Finset.mem_union_left _ (φ₁ a).2))
    · rw [hφ_W₁ a haW1, hφ_W₁ b hbW1] at hEq
      exact hφ₁_inj (Finset.mem_coe.mpr haW1) (Finset.mem_coe.mpr hbW1) (Subtype.ext hEq)
    · have hu₀_W₂ : u₀ ∈ W₂ := Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_self _ _, fun h ↦ hu₀_not_I (Finset.mem_union_right _ h)⟩
      by_cases ha0 : a = u₀
      · rw [ha0, hφ_W₂ u₀ hu₀_W₂, hφ_W₂ b hbW2] at hEq
        exact ha0.trans (hφ₂_inj (Finset.mem_coe.mpr hu₀_W₂) (Finset.mem_coe.mpr hbW2)
          (Subtype.ext hEq))
      · rw [hφ_W₁ a haW1, hφ_W₂ b hbW2] at hEq
        exact absurd hEq (hdisj_W a haW1 ha0 b hbW2)
    · rw [hφ_W₂ a haW2, hφ_I₁ b hbI1] at hEq
      exact absurd hEq.symm (hBV_disj _ (Finset.mem_union_left _ (e₁ b).2) _
        (Finset.mem_union_right _ (φ₂ a).2))
    · rw [hφ_W₂ a haW2, hφ_I₂ b hbI2] at hEq
      exact absurd hEq.symm (hBV_disj _ (Finset.mem_union_right _ (e₂ b).2) _
        (Finset.mem_union_right _ (φ₂ a).2))
    · have hu₀_W₂ : u₀ ∈ W₂ := Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_self _ _, fun h ↦ hu₀_not_I (Finset.mem_union_right _ h)⟩
      by_cases hb0 : b = u₀
      · rw [hb0, hφ_W₂ a haW2, hφ_W₂ u₀ hu₀_W₂] at hEq
        exact (hφ₂_inj (Finset.mem_coe.mpr haW2) (Finset.mem_coe.mpr hu₀_W₂)
          (Subtype.ext hEq)).trans hb0.symm
      · rw [hφ_W₁ b hbW1, hφ_W₂ a haW2] at hEq
        exact absurd hEq.symm (hdisj_W b hbW1 hb0 a haW2)
    · rw [hφ_W₂ a haW2, hφ_W₂ b hbW2] at hEq
      exact hφ₂_inj (Finset.mem_coe.mpr haW2) (Finset.mem_coe.mpr hbW2) (Subtype.ext hEq)
  exact ⟨⟨φ_fun, hφ_inj⟩, hφ_I₁, hφ_I₂, hφ_W₁, hφ_W₂⟩

private lemma branch_codegree_ge {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {T : SimpleGraph U} [DecidableRel T.Adj] (hT : T.IsTree)
    {H : TauCeti.UniformHypergraph 3 V} {S Vb : Finset V}
    {Gb : SimpleGraph ↥Vb} [DecidableRel Gb.Adj]
    (hdeg : ∀ v : ↥Vb, 3 * Fintype.card U ≤ Gb.degree v)
    (hlink : ∀ v ∈ S, ∀ x y : ↥Vb, Gb.Adj x y → ({v, x.1, y.1} : Finset V) ∈ H.edges)
    (hSV_disj : ∀ s ∈ S, ∀ v ∈ Vb, s ≠ v)
    {φ : U → V} {φb : U → ↥Vb} {Ib Wb : Finset U}
    (hφ_I : ∀ u ∈ Ib, φ u ∈ S) (hφ_W : ∀ v ∈ Wb, φ v = (φb v).1)
    {u v : U} (huI : u ∈ Ib) (hvW : v ∈ Wb) :
    3 * #T.edgeFinset ≤ H.codegree ((s(u, v) : Sym2 U).toFinset.image φ) := by
  classical
  have himg : (s(u, v) : Sym2 U).toFinset.image φ = {φ u, φ v} := by
    ext z; simp [Sym2.mem_iff]; tauto
  rw [himg, TauCeti.UniformHypergraph.codegree_def]
  have hcard_T : #T.edgeFinset ≤ Fintype.card U := by have := hT.card_edgeFinset; omega
  have hdeg_v := hdeg (φb v)
  rw [← Gb.card_neighborFinset_eq_degree] at hdeg_v
  have hle_filt : (Gb.neighborFinset (φb v)).card ≤ #(H.edges.filter ({φ u, φ v} ⊆ ·)) := by
    refine Finset.card_le_card_of_injOn (fun y : ↥Vb ↦ ({φ u, φ v, y.1} : Finset V)) ?_ ?_
    · intro y hy
      have hy_adj : Gb.Adj (φb v) y := (Gb.mem_neighborFinset (φb v) y).mp (Finset.mem_coe.mp hy)
      have hed : ({φ u, φ v, y.1} : Finset V) ∈ H.edges := by
        rw [hφ_W v hvW]
        exact hlink (φ u) (hφ_I u huI) (φb v) y hy_adj
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hed, fun z hz ↦ ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> simp
    · intro y₁ hy₁ y₂ hy₂ hEq
      have h1 : Gb.Adj (φb v) y₁ := (Gb.mem_neighborFinset (φb v) y₁).mp (Finset.mem_coe.mp hy₁)
      have hEq' : ({φ u, φ v, y₁.1} : Finset V) = {φ u, φ v, y₂.1} := hEq
      have hy₁_in : y₁.1 ∈ ({φ u, φ v, y₂.1} : Finset V) := by
        rw [← hEq']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_in
      rcases hy₁_in with h_u | h_v | h_y
      · exact absurd h_u (hSV_disj (φ u) (hφ_I u huI) y₁.1 y₁.2).symm
      · rw [hφ_W v hvW] at h_v
        exact absurd (Subtype.ext h_v.symm) h1.ne
      · exact Subtype.ext h_y
  omega

private lemma sym2_toFinset_image_union_singleton {U V : Type*} [DecidableEq U] [DecidableEq V]
    (φ : U → V) (a b : U) (z : V) :
    (s(a, b) : Sym2 U).toFinset.image φ ∪ {z} = {z, φ a, φ b} := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff,
    Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨y, rfl | rfl, rfl⟩ | rfl) <;> tauto
  · rintro (rfl | rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl ⟨a, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨b, Or.inr rfl, rfl⟩

private lemma two_t_sets_partial_completion {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {T : SimpleGraph U} [DecidableRel T.Adj] (hT : T.IsTree)
    {H : TauCeti.UniformHypergraph 3 V} {S₁ S₂ V₁ V₂ B₁ B₂ : Finset V}
    (hB₁_sub : B₁ ⊆ S₁) (hB₂_sub : B₂ ⊆ S₂) (hB_disj : Disjoint B₁ B₂)
    (hV₁ : Disjoint V₁ (S₁ ∪ S₂)) (hV₂ : Disjoint V₂ (S₁ ∪ S₂))
    (hBV_disj : ∀ b ∈ B₁ ∪ B₂, ∀ v ∈ V₁ ∪ V₂, b ≠ v)
    {G₁ : SimpleGraph ↥V₁} {G₂ : SimpleGraph ↥V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdeg₁ : ∀ v : ↥V₁, 3 * Fintype.card U ≤ G₁.degree v)
    (hdeg₂ : ∀ v : ↥V₂, 3 * Fintype.card U ≤ G₂.degree v)
    (hlink₁ : ∀ v ∈ S₁, ∀ x y : ↥V₁, G₁.Adj x y → ({v, x.1, y.1} : Finset V) ∈ H.edges)
    (hlink₂ : ∀ v ∈ S₂, ∀ x y : ↥V₂, G₂.Adj x y → ({v, x.1, y.1} : Finset V) ∈ H.edges)
    {I : Finset U} {R : Finset (Sym2 U)} (hI_ind : T.IsIndepSet (I : Set U))
    (hR_eq : R = T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∉ I)
    {u₀ : U} (hu₀_not_I : u₀ ∉ I) {U₁ U₂ : Finset U}
    (hU_univ : insert u₀ (U₁ ∪ U₂) = Finset.univ)
    (hno_cross : ∀ a ∈ U₁, ∀ b ∈ U₂, ¬ T.Adj a b)
    {I₁ I₂ : Finset U} (hI₁_eq : I₁ = I ∩ U₁) (hI₂_eq : I₂ = I ∩ U₂)
    (hI_union : I₁ ∪ I₂ = I)
    {R₁ R₂ : Finset (Sym2 U)}
    (hR₁_eq : R₁ = R.filter fun e ↦ ∀ v ∈ e, v ∈ insert u₀ U₁)
    (hR₂_eq : R₂ = R.filter fun e ↦ ∀ v ∈ e, v ∈ insert u₀ U₂)
    (hR_union : R₁ ∪ R₂ = R)
    (eI₁ : (↥I₁ ⊕ ↥R₁) ≃ ↥B₁) (eI₂ : (↥I₂ ⊕ ↥R₂) ≃ ↥B₂)
    (φ : U ↪ V) (φ₁ : U → ↥V₁) (φ₂ : U → ↥V₂)
    (hφ₁_adj : ∀ u ∈ (insert u₀ U₁) \ I₁, ∀ v ∈ (insert u₀ U₁) \ I₁,
      T.Adj u v → G₁.Adj (φ₁ u) (φ₁ v))
    (hφ₂_adj : ∀ u ∈ (insert u₀ U₂) \ I₂, ∀ v ∈ (insert u₀ U₂) \ I₂,
      T.Adj u v → G₂.Adj (φ₂ u) (φ₂ v))
    (hφ_I₁ : ∀ (u : U) (hu : u ∈ I₁), φ u = (eI₁ (.inl ⟨u, hu⟩)).1)
    (hφ_I₂ : ∀ (u : U) (hu : u ∈ I₂), φ u = (eI₂ (.inl ⟨u, hu⟩)).1)
    (hφ_W₁ : ∀ u ∈ (insert u₀ U₁) \ I₁, φ u = (φ₁ u).1)
    (hφ_W₂ : ∀ u ∈ (insert u₀ U₂) \ I₂, φ u = (φ₂ u).1)
    (hm : 1 ≤ #T.edgeFinset) :
    (T.uniformExpansion 3).Embeds H := by
  classical
  let W₁ : Finset U := (insert u₀ U₁) \ I₁
  let W₂ : Finset U := (insert u₀ U₂) \ I₂
  have hu₀_W₁ : u₀ ∈ W₁ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_self _ _, fun h ↦ hu₀_not_I (hI_union ▸ Finset.mem_union_left _ h)⟩
  let E₀ : Finset ↥T.edgeFinset := Finset.univ.filter fun e ↦ e.1 ∈ R
  let w : ↥E₀ → V := fun e ↦
    if he₁ : e.1.1 ∈ R₁ then (eI₁ (.inr ⟨e.1.1, he₁⟩)).1
    else (eI₂ (.inr ⟨e.1.1, by
      have heR : e.1.1 ∈ R := (Finset.mem_filter.mp e.2).2
      rw [← hR_union, Finset.mem_union] at heR
      exact heR.resolve_left he₁⟩)).1
  have hw_left : ∀ (e : ↥E₀) (he₁ : e.1.1 ∈ R₁),
      w e = (eI₁ (.inr ⟨e.1.1, he₁⟩)).1 := fun e he₁ ↦ by
    dsimp only [w]; exact dite_eq_left he₁
  have hw_right : ∀ (e : ↥E₀) (he₁ : e.1.1 ∉ R₁) (he₂ : e.1.1 ∈ R₂),
      w e = (eI₂ (.inr ⟨e.1.1, he₂⟩)).1 := fun e he₁ he₂ ↦ by
    dsimp only [w]; exact dite_eq_right he₁
  have he_R₂ : ∀ (e : ↥E₀), e.1.1 ∉ R₁ → e.1.1 ∈ R₂ := fun e he₁ ↦
    (Finset.mem_union.mp (hR_union ▸ (Finset.mem_filter.mp e.2).2)).resolve_left he₁
  have hw_inj : Function.Injective w := by
    intro e₁ e₂ hEq
    by_cases h1 : e₁.1.1 ∈ R₁ <;> by_cases h2 : e₂.1.1 ∈ R₁
    · rw [hw_left e₁ h1, hw_left e₂ h2] at hEq
      have hsub : (⟨e₁.1.1, h1⟩ : ↥R₁) = ⟨e₂.1.1, h2⟩ :=
        Sum.inr.inj (eI₁.injective (Subtype.ext hEq))
      exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥R₁ ↦ x.1) hsub))
    · have heR₂ := he_R₂ e₂ h2
      rw [hw_left e₁ h1, hw_right e₂ h2 heR₂] at hEq
      exact absurd hEq (fun h ↦ Finset.disjoint_left.mp hB_disj
        (eI₁ (.inr ⟨e₁.1.1, h1⟩)).2 (h ▸ (eI₂ (.inr ⟨e₂.1.1, heR₂⟩)).2))
    · have heR₁ := he_R₂ e₁ h1
      rw [hw_right e₁ h1 heR₁, hw_left e₂ h2] at hEq
      exact absurd hEq.symm (fun h ↦ Finset.disjoint_left.mp hB_disj
        (eI₁ (.inr ⟨e₂.1.1, h2⟩)).2 (h ▸ (eI₂ (.inr ⟨e₁.1.1, heR₁⟩)).2))
    · have heR₁ := he_R₂ e₁ h1
      have heR₂ := he_R₂ e₂ h2
      rw [hw_right e₁ h1 heR₁, hw_right e₂ h2 heR₂] at hEq
      have hsub : (⟨e₁.1.1, heR₁⟩ : ↥R₂) = ⟨e₂.1.1, heR₂⟩ :=
        Sum.inr.inj (eI₂.injective (Subtype.ext hEq))
      exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥R₂ ↦ x.1) hsub))
  have hw_disj : ∀ (e : ↥E₀) (u : U), w e ≠ φ u := by
    intro e u hEq
    have hmem_w : w e ∈ B₁ ∪ B₂ := by
      by_cases he₁ : e.1.1 ∈ R₁
      · rw [hw_left e he₁]; exact Finset.mem_union_left _ (eI₁ (.inr ⟨e.1.1, he₁⟩)).2
      · have he₂ := he_R₂ e he₁
        rw [hw_right e he₁ he₂]; exact Finset.mem_union_right _ (eI₂ (.inr ⟨e.1.1, he₂⟩)).2
    by_cases huI₁ : u ∈ I₁
    · rw [hφ_I₁ u huI₁] at hEq
      by_cases he₁ : e.1.1 ∈ R₁
      · rw [hw_left e he₁] at hEq
        exact Sum.inr_ne_inl (eI₁.injective (Subtype.ext hEq))
      · have he₂ := he_R₂ e he₁
        rw [hw_right e he₁ he₂] at hEq
        exact Finset.disjoint_left.mp hB_disj (eI₁ (.inl ⟨u, huI₁⟩)).2
          (hEq ▸ (eI₂ (.inr ⟨e.1.1, he₂⟩)).2)
    · by_cases huI₂ : u ∈ I₂
      · rw [hφ_I₂ u huI₂] at hEq
        by_cases he₁ : e.1.1 ∈ R₁
        · rw [hw_left e he₁] at hEq
          exact Finset.disjoint_left.mp hB_disj (eI₁ (.inr ⟨e.1.1, he₁⟩)).2
            (hEq ▸ (eI₂ (.inl ⟨u, huI₂⟩)).2)
        · have he₂ := he_R₂ e he₁
          rw [hw_right e he₁ he₂] at hEq
          exact Sum.inr_ne_inl (eI₂.injective (Subtype.ext hEq))
      · have hmem_V : φ u ∈ V₁ ∪ V₂ := by
          have hu_mem : u ∈ insert u₀ (U₁ ∪ U₂) := hU_univ ▸ Finset.mem_univ u
          rcases Finset.mem_insert.mp hu_mem with hu0 | hu12
          · rw [hu0, hφ_W₁ u₀ hu₀_W₁]; exact Finset.mem_union_left _ (φ₁ u₀).2
          · rcases Finset.mem_union.mp hu12 with hu1 | hu2
            · have huW₁ : u ∈ W₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hu1, huI₁⟩
              rw [hφ_W₁ u huW₁]; exact Finset.mem_union_left _ (φ₁ u).2
            · have huW₂ : u ∈ W₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hu2, huI₂⟩
              rw [hφ_W₂ u huW₂]; exact Finset.mem_union_right _ (φ₂ u).2
        exact hBV_disj (w e) hmem_w (φ u) hmem_V hEq
  have hw_edge : ∀ e : ↥E₀, e.1.1.toFinset.image φ ∪ {w e} ∈ H.edges := by
    intro e
    have heR : e.1.1 ∈ R := (Finset.mem_filter.mp e.2).2
    have he_mem := Finset.mem_filter.mp (hR_eq ▸ heR)
    rcases e with ⟨⟨s, hsE⟩, he0⟩
    induction s using Sym2.ind with | _ a b =>
    have hadj_ab : T.Adj a b := T.mem_edgeFinset.mp hsE
    have haI : a ∉ I := he_mem.2 a (Sym2.mem_mk_left a b)
    have hbI : b ∉ I := he_mem.2 b (Sym2.mem_mk_right a b)
    rw [sym2_toFinset_image_union_singleton]
    by_cases h1 : s(a, b) ∈ R₁
    · have h1' : s(a, b) ∈ R.filter fun e ↦ ∀ v ∈ e, v ∈ insert u₀ U₁ := hR₁_eq ▸ h1
      have haW₁ : a ∈ W₁ := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp h1').2 a (Sym2.mem_mk_left a b),
          fun h ↦ haI (hI_union ▸ Finset.mem_union_left _ h)⟩
      have hbW₁ : b ∈ W₁ := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp h1').2 b (Sym2.mem_mk_right a b),
          fun h ↦ hbI (hI_union ▸ Finset.mem_union_left _ h)⟩
      rw [hw_left ⟨⟨s(a, b), hsE⟩, he0⟩ h1, hφ_W₁ a haW₁, hφ_W₁ b hbW₁]
      exact hlink₁ _ (hB₁_sub (eI₁ (.inr ⟨s(a, b), h1⟩)).2) (φ₁ a) (φ₁ b)
        (hφ₁_adj a haW₁ b hbW₁ hadj_ab)
    · have h2 : s(a, b) ∈ R₂ := (Finset.mem_union.mp (hR_union ▸ heR)).resolve_left h1
      have h2' : s(a, b) ∈ R.filter fun e ↦ ∀ v ∈ e, v ∈ insert u₀ U₂ := hR₂_eq ▸ h2
      have haW₂ : a ∈ W₂ := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp h2').2 a (Sym2.mem_mk_left a b),
          fun h ↦ haI (hI_union ▸ Finset.mem_union_right _ h)⟩
      have hbW₂ : b ∈ W₂ := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp h2').2 b (Sym2.mem_mk_right a b),
          fun h ↦ hbI (hI_union ▸ Finset.mem_union_right _ h)⟩
      rw [hw_right ⟨⟨s(a, b), hsE⟩, he0⟩ h1 h2, hφ_W₂ a haW₂, hφ_W₂ b hbW₂]
      exact hlink₂ _ (hB₂_sub (eI₂ (.inr ⟨s(a, b), h2⟩)).2) (φ₂ a) (φ₂ b)
        (hφ₂_adj a haW₂ b hbW₂ hadj_ab)
  have hdeg_rem : ∀ e : ↥T.edgeFinset, e ∉ E₀ →
      3 * #T.edgeFinset ≤ H.codegree (e.1.toFinset.image φ) := by
    intro e he_not
    have he_not_R : e.1 ∉ R := fun hr ↦ he_not (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hr⟩)
    rcases e with ⟨s, hsE⟩
    induction s using Sym2.ind with | _ a b =>
    have hadj_ab : T.Adj a b := T.mem_edgeFinset.mp hsE
    have hex_I : ∃ v ∈ s(a, b), v ∈ I := by
      by_contra hno; push Not at hno
      exact he_not_R (hR_eq ▸ Finset.mem_filter.mpr ⟨hsE, hno⟩)
    have hcodeg_edge : ∀ {u v : U}, T.Adj u v → u ∈ I → v ∉ I →
        3 * #T.edgeFinset ≤ H.codegree ((s(u, v) : Sym2 U).toFinset.image φ) := by
      intro u v hadj_uv huI hvI
      rcases Finset.mem_union.mp (hI_union ▸ huI) with hu₁ | hu₂
      · have hvU₁ : v ∈ insert u₀ U₁ := by
          have huU₁ : u ∈ U₁ := (Finset.mem_inter.mp (hI₁_eq ▸ hu₁)).2
          rcases Finset.mem_insert.mp (hU_univ ▸ Finset.mem_univ v) with rfl | hv12
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_union.mp hv12 with hv1 | hv2
            · exact Finset.mem_insert_of_mem hv1
            · exact absurd hadj_uv (hno_cross u huU₁ v hv2)
        have hvW₁ : v ∈ W₁ := Finset.mem_sdiff.mpr
          ⟨hvU₁, fun h ↦ hvI (hI_union ▸ Finset.mem_union_left _ h)⟩
        exact branch_codegree_ge hT hdeg₁ hlink₁
          (fun s hs x hx hEq ↦ Finset.disjoint_left.mp hV₁ (hEq ▸ hx) (Finset.mem_union_left _ hs))
          (fun x hx ↦ by rw [hφ_I₁ x hx]; exact hB₁_sub (eI₁ (.inl ⟨x, hx⟩)).2)
          hφ_W₁ hu₁ hvW₁
      · have hvU₂ : v ∈ insert u₀ U₂ := by
          have huU₂ : u ∈ U₂ := (Finset.mem_inter.mp (hI₂_eq ▸ hu₂)).2
          rcases Finset.mem_insert.mp (hU_univ ▸ Finset.mem_univ v) with rfl | hv12
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_union.mp hv12 with hv1 | hv2
            · exact absurd hadj_uv.symm (hno_cross v hv1 u huU₂)
            · exact Finset.mem_insert_of_mem hv2
        have hvW₂ : v ∈ W₂ := Finset.mem_sdiff.mpr
          ⟨hvU₂, fun h ↦ hvI (hI_union ▸ Finset.mem_union_right _ h)⟩
        exact branch_codegree_ge hT hdeg₂ hlink₂
          (fun s hs x hx hEq ↦ Finset.disjoint_left.mp hV₂ (hEq ▸ hx) (Finset.mem_union_right _ hs))
          (fun x hx ↦ by rw [hφ_I₂ x hx]; exact hB₂_sub (eI₂ (.inl ⟨x, hx⟩)).2)
          hφ_W₂ hu₂ hvW₂
    rcases hex_I with ⟨v, hv_mem, hvI⟩
    rw [Sym2.mem_iff] at hv_mem
    rcases hv_mem with rfl | rfl
    · exact hcodeg_edge hadj_ab hvI (fun hb ↦ hI_ind hvI hb hadj_ab.ne hadj_ab)
    · simpa only [Sym2.eq_swap] using
        hcodeg_edge hadj_ab.symm hvI (fun ha ↦ hI_ind hvI ha hadj_ab.ne.symm hadj_ab.symm)
  have hcard_T : Fintype.card U ≤ 2 * #T.edgeFinset := by
    have := hT.card_edgeFinset; omega
  exact TauCeti.UniformHypergraph.exists_uniformExpansion_three_embeds_of_partial
    hm hcard_T φ E₀ w hw_inj hw_disj hw_edge hdeg_rem

/-- **Two-`t`-set tree expansion embedding**: let `T` be a finite tree on `k = Fintype.card U`
vertices with `t = T.crosscutNumber - 1`. Suppose `H` is a $3$-uniform hypergraph on `V`,
`S₁ ≠ S₂` are distinct `t`-subsets of `V`, `V₁, V₂ ⊆ V` are disjoint from `S₁ ∪ S₂` with
`(V₁ ∩ V₂).Nonempty`, and `G₁` on `V₁`, `G₂` on `V₂` are graphs of minimum degree at least `3 * k`
whose edges form hyperedges in `H` with every vertex of `S₁`, `S₂` respectively. Then
`(T.uniformExpansion 3).Embeds H`. -/
theorem IsTree.exists_uniformExpansion_three_embeds_of_two_t_sets
    {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {T : SimpleGraph U} [DecidableRel T.Adj] (hT : T.IsTree)
    {H : TauCeti.UniformHypergraph 3 V} {S₁ S₂ V₁ V₂ : Finset V}
    (hS₁ : S₁.card = T.crosscutNumber - 1) (hS₂ : S₂.card = T.crosscutNumber - 1)
    (hne : S₁ ≠ S₂) (hV₁ : Disjoint V₁ (S₁ ∪ S₂)) (hV₂ : Disjoint V₂ (S₁ ∪ S₂))
    (hinter : (V₁ ∩ V₂).Nonempty)
    (G₁ : SimpleGraph ↥V₁) (G₂ : SimpleGraph ↥V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdeg₁ : ∀ v : ↥V₁, 3 * Fintype.card U ≤ G₁.degree v)
    (hdeg₂ : ∀ v : ↥V₂, 3 * Fintype.card U ≤ G₂.degree v)
    (hlink₁ : ∀ v ∈ S₁, ∀ x y : ↥V₁, G₁.Adj x y → ({v, x.1, y.1} : Finset V) ∈ H.edges)
    (hlink₂ : ∀ v ∈ S₂, ∀ x y : ↥V₂, G₂.Adj x y → ({v, x.1, y.1} : Finset V) ∈ H.edges) :
    (T.uniformExpansion 3).Embeds H := by
  classical
  let t := T.crosscutNumber - 1
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    exact hne ((Finset.card_eq_zero.mp (hS₁.trans ht0)).trans
      (Finset.card_eq_zero.mp (hS₂.trans ht0)).symm)
  have hc2 : 2 ≤ T.crosscutNumber := by omega
  have hc_eq : T.crosscutNumber = t + 1 := by dsimp [t]; omega
  obtain ⟨I, R, hI_ind, hR_eq, hIR_card⟩ := T.exists_isCrosscutPair
  obtain ⟨u₀, hu₀_not_I, hu₀_deg⟩ :=
    exists_cut_vertex_not_mem_indep hT ⟨hI_ind, hR_eq, hIR_card⟩ hc2
  obtain ⟨U₁, U₂, w₁, w₂, hu₀₁, hu₀₂, hU_disj, hU_univ, hw₁, hw₂, hadj₁, hadj₂, hno_cross⟩ :=
    split_tree_at_vertex hT hu₀_deg
  obtain ⟨⟨hI_union, hI_disj⟩, ⟨hR_union, hR_disj⟩, hn₁_pos, hn₂_pos⟩ :=
    split_crosscut_pair hI_ind hR_eq hu₀_not_I hU_disj hU_univ hw₁ hw₂ hadj₁ hadj₂ hno_cross
  set I₁ := I ∩ U₁
  set I₂ := I ∩ U₂
  set R₁ := R.filter fun e ↦ ∀ v ∈ e, v ∈ insert u₀ U₁
  set R₂ := R.filter fun e ↦ ∀ v ∈ e, v ∈ insert u₀ U₂
  have hsum_IR : (I₁.card + R₁.card) + (I₂.card + R₂.card) = t + 1 := by
    have h1 : I₁.card + I₂.card = I.card := by
      rw [← Finset.card_union_of_disjoint hI_disj, hI_union]
    have h2 : R₁.card + R₂.card = R.card := by
      rw [← Finset.card_union_of_disjoint hR_disj, hR_union]
    omega
  obtain ⟨B₁, B₂, hB₁_sub, hB₂_sub, hB_disj, hB₁_card, hB₂_card⟩ :=
    alloc_two_sets (n₁ := I₁.card + R₁.card) (n₂ := I₂.card + R₂.card)
      hS₁ hS₂ hne (by omega) (by omega) (by omega)
  have ⟨eI₁⟩ : Nonempty ((↥I₁ ⊕ ↥R₁) ≃ ↥B₁) :=
    ⟨(Equiv.sumCongr (Fintype.equivFin ↥I₁) (Fintype.equivFin ↥R₁)).trans
      (finSumFinEquiv.trans (Finset.equivFinOfCardEq (by
        rw [hB₁_card, Fintype.card_coe, Fintype.card_coe])).symm)⟩
  have ⟨eI₂⟩ : Nonempty ((↥I₂ ⊕ ↥R₂) ≃ ↥B₂) :=
    ⟨(Equiv.sumCongr (Fintype.equivFin ↥I₂) (Fintype.equivFin ↥R₂)).trans
      (finSumFinEquiv.trans (Finset.equivFinOfCardEq (by
        rw [hB₂_card, Fintype.card_coe, Fintype.card_coe])).symm)⟩
  set W₁ : Finset U := (insert u₀ U₁) \ I₁
  set W₂ : Finset U := (insert u₀ U₂) \ I₂
  have hu₀_W₁ : u₀ ∈ W₁ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_self _ _, fun h ↦ hu₀_not_I (Finset.mem_inter.mp h).1⟩
  have hu₀_W₂ : u₀ ∈ W₂ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_insert_self _ _, fun h ↦ hu₀_not_I (Finset.mem_inter.mp h).1⟩
  rcases hinter with ⟨r₀, hr₀_inter⟩
  rcases Finset.mem_inter.mp hr₀_inter with ⟨hr₀₁, hr₀₂⟩
  obtain ⟨φ₁, hφ₁_u₀, hφ₁_inj, _, hφ₁_adj⟩ :=
    embed_acyclic_subset hT.isAcyclic hdeg₁ W₁.card W₁ u₀ rfl hu₀_W₁ ⟨r₀, hr₀₁⟩ ∅
      (Finset.notMem_empty _) (by simp only [Finset.card_empty, add_zero]; exact
        (Finset.card_le_univ W₁).trans (by omega))
  let avoid₂ : Finset ↥V₂ := Finset.univ.filter fun v : ↥V₂ ↦
    ∃ u ∈ W₁.erase u₀, (φ₁ u).1 = v.1
  have havoid₂_card : avoid₂.card ≤ (W₁.erase u₀).card := by
    refine Finset.card_le_card_of_injOn (fun v : ↥V₂ ↦
      if hv : ∃ u ∈ W₁.erase u₀, (φ₁ u).1 = v.1 then hv.choose else u₀) ?_ ?_
    · intro v hv
      have hv' : ∃ u ∈ W₁.erase u₀, (φ₁ u).1 = v.1 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      simp only [hv', ↓reduceDIte]
      exact Finset.mem_coe.mpr hv'.choose_spec.1
    · intro v₁ hv₁ v₂ hv₂ hEq
      have hv₁' : ∃ u ∈ W₁.erase u₀, (φ₁ u).1 = v₁.1 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
      have hv₂' : ∃ u ∈ W₁.erase u₀, (φ₁ u).1 = v₂.1 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
      simp only [hv₁', hv₂', ↓reduceDIte] at hEq
      exact Subtype.ext (hv₁'.choose_spec.2.symm.trans (hEq ▸ hv₂'.choose_spec.2))
  have hr₀_not_avoid₂ : (⟨r₀, hr₀₂⟩ : ↥V₂) ∉ avoid₂ := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨u, hu, hEq⟩
    exact (Finset.mem_erase.mp hu).1 (hφ₁_inj (Finset.mem_of_mem_erase hu) hu₀_W₁
      ((Subtype.ext hEq).trans hφ₁_u₀.symm))
  obtain ⟨φ₂, hφ₂_u₀, hφ₂_inj, hφ₂_avoid, hφ₂_adj⟩ :=
    embed_acyclic_subset hT.isAcyclic hdeg₂ W₂.card W₂ u₀ rfl hu₀_W₂ ⟨r₀, hr₀₂⟩ avoid₂
      hr₀_not_avoid₂ (by
        have h1 : #W₂ ≤ Fintype.card U := Finset.card_le_univ W₂
        have h2 : #avoid₂ ≤ Fintype.card U := havoid₂_card.trans (Finset.card_le_univ _)
        omega)
  have hBV_disj : ∀ b ∈ B₁ ∪ B₂, ∀ v ∈ V₁ ∪ V₂, b ≠ v := fun b hb v hv hEq ↦ by
    subst hEq
    have hbS : b ∈ S₁ ∪ S₂ := by
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact Finset.mem_union_left _ (hB₁_sub hb1)
      · exact Finset.mem_union_right _ (hB₂_sub hb2)
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact Finset.disjoint_left.mp hV₁ hv1 hbS
    · exact Finset.disjoint_left.mp hV₂ hv2 hbS
  obtain ⟨r₁_dummy, hr₁_dummy⟩ := Finset.card_pos.mp (by omega : 0 < B₁.card)
  obtain ⟨r₂_dummy, hr₂_dummy⟩ := Finset.card_pos.mp (by omega : 0 < B₂.card)
  let e₁_map : U → ↥B₁ := fun u ↦ if hu : u ∈ I₁ then eI₁ (.inl ⟨u, hu⟩) else ⟨r₁_dummy, hr₁_dummy⟩
  let e₂_map : U → ↥B₂ := fun u ↦ if hu : u ∈ I₂ then eI₂ (.inl ⟨u, hu⟩) else ⟨r₂_dummy, hr₂_dummy⟩
  obtain ⟨φ, hφ_I₁, hφ_I₂, hφ_W₁, hφ_W₂⟩ := combine_tree_branches
    (fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hu₀_not_I (Finset.mem_inter.mp h1).1
      · exact hu₀_not_I (Finset.mem_inter.mp h2).1)
    hU_disj hU_univ Finset.inter_subset_right Finset.inter_subset_right hB_disj hBV_disj
    e₁_map (fun a ha b hb hEq ↦ by
      have ha' : a ∈ I₁ := Finset.mem_coe.mp ha
      have hb' : b ∈ I₁ := Finset.mem_coe.mp hb
      dsimp only [e₁_map] at hEq
      rw [dite_eq_left ha', dite_eq_left hb'] at hEq
      exact congrArg Subtype.val (Sum.inl.inj (eI₁.injective hEq)))
    e₂_map (fun a ha b hb hEq ↦ by
      have ha' : a ∈ I₂ := Finset.mem_coe.mp ha
      have hb' : b ∈ I₂ := Finset.mem_coe.mp hb
      dsimp only [e₂_map] at hEq
      rw [dite_eq_left ha', dite_eq_left hb'] at hEq
      exact congrArg Subtype.val (Sum.inl.inj (eI₂.injective hEq)))
    φ₁ φ₂ (by rw [hφ₁_u₀, hφ₂_u₀]) hφ₁_inj hφ₂_inj
    (fun a ha ha0 b hb hEq ↦ hφ₂_avoid b hb (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, a, Finset.mem_erase.mpr ⟨ha0, ha⟩, hEq⟩))
  have hm : 1 ≤ #T.edgeFinset := by
    have hnot_bot : T ≠ ⊥ := fun hbot ↦ by
      have hc0 : T.crosscutNumber = 0 := by
        rw [← T.crosscutNum_toNat, hbot, crosscutNum_bot]; rfl
      omega
    exact Finset.card_pos.mpr (T.edgeFinset_nonempty.mpr hnot_bot)
  exact two_t_sets_partial_completion hT hB₁_sub hB₂_sub hB_disj hV₁ hV₂ hBV_disj hdeg₁ hdeg₂
    hlink₁ hlink₂ hI_ind hR_eq hu₀_not_I hU_univ hno_cross rfl rfl hI_union rfl rfl hR_union
    eI₁ eI₂ φ φ₁ φ₂ hφ₁_adj hφ₂_adj
    (fun u hu ↦ by
      have h1 := hφ_I₁ u hu
      dsimp only [e₁_map] at h1
      rwa [dite_eq_left hu] at h1)
    (fun u hu ↦ by
      have h2 := hφ_I₂ u hu
      dsimp only [e₂_map] at h2
      rwa [dite_eq_left hu] at h2)
    hφ_W₁ hφ_W₂ hm

end TwoTSets

end SimpleGraph
