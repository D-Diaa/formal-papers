module

public import PaperLib.AlgebraicTopology.SimplicialComplex.VertexDecomposable
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Order.Interval.ShellablePoset

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Complement-Facet Complexes of Chordal Graphs and Edge Erasure

This module develops the graph-theoretic and complement-complex foundations linking chordal simple
graphs with shellability:

1. **Zero-dimensional shellable & vertex-decomposable base**:
   - `PreAbstractSimplicialComplex.isVertexDecomposable_of_card_le_one`,
     `PreAbstractSimplicialComplex.isShellable_zero_of_isPure_of_finite`.
2. **Complement-facet complexes and Dochtermann's lemma**:
   - `SimpleGraph.complementFacetComplex`, whose faces are the nonempty subsets missing the two
     endpoints of a non-edge of `G`; purity, monotonicity, link identification with induced
     subgraphs on complements, isomorphism transport, representation of pure `d`-complexes on
     `d + 3` vertices, and Dochtermann's equivalence
     `G.IsChordal ↔ G.complementFacetComplex.IsShellable (|V| - 3)`.
3. **Culbertson–Guralnik–Stiller (CDGS) chordal edge-erasure theorem**:
   - `SimpleGraph.IsChordal.deleteEdges_isChordal_of_clique_commonNeighbors` and
     `SimpleGraph.IsChordal.exists_deleteEdge_isChordal_of_lt`, showing that between any two
     chordal graphs `H < G` on a finite vertex type, some edge of `G \ H` can be deleted from `G`
     while preserving chordality.
4. **Concrete chordal-shelling graph witnesses**:
   - `SimpleGraph.isShellable_complementFacetComplex_diamond` (using
     `SimpleGraph.isChordal_diamondGraph`) and
     `SimpleGraph.not_isShellable_complementFacetComplex_cycleGraph_four`.

## Main declarations

- `PreAbstractSimplicialComplex.isVertexDecomposable_of_card_le_one`,
  `PreAbstractSimplicialComplex.isShellable_zero_of_isPure_of_finite`.
- `SimpleGraph.complementFacetComplex`, `SimpleGraph.complementFacetComplex_def`,
  `SimpleGraph.mem_complementFacetComplex_iff`, `SimpleGraph.complementFacetComplex_top`,
  `SimpleGraph.complementFacetComplex_isPure`, `SimpleGraph.complementFacetComplex_mono`,
  `SimpleGraph.complementFacetComplex_induce_compl`, `SimpleGraph.Iso.complementFacetComplex_map`,
  `SimpleGraph.cycleGraph_isClique_iff_of_four_le`,
  `SimpleGraph.isChordal_iff_isShellable_complementFacetComplex`.
- `PreAbstractSimplicialComplex.exists_complementFacetComplex_of_isPure_of_card_eq_add_three`,
  `AbstractSimplicialComplex.isPure_complementFacetComplex_of_card_le_add_three`.
- `SimpleGraph.IsChordal.deleteEdges_isChordal_of_clique_commonNeighbors`,
  `SimpleGraph.IsChordal.exists_deleteEdge_isChordal_of_lt`.
- `SimpleGraph.isShellable_complementFacetComplex_diamond`,
  `SimpleGraph.not_isShellable_complementFacetComplex_cycleGraph_four`.
-/

@[expose] public section

/-! ### 0. General shellability and zero-dimensional helpers -/

namespace PreAbstractSimplicialComplex

/-- Every simplicial precomplex with finitely many faces, all of cardinality at most `1`, is
vertex decomposable. -/
theorem isVertexDecomposable_of_card_le_one {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (hcard : ∀ σ ∈ K, σ.card ≤ 1) : K.IsVertexDecomposable := by
  suffices h : ∀ n : ℕ, ∀ K : PreAbstractSimplicialComplex ι, K.faces.Finite →
      (∀ σ ∈ K, σ.card ≤ 1) → K.vertices.ncard = n → K.IsVertexDecomposable from
    h K.vertices.ncard K hfin hcard rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K hfin hcard hn
    have hVf : K.vertices.Finite := isFinite_iff_faces_finite.mpr hfin
    rcases n with _ | _ | n'
    · have hbot : K = ⊥ := vertices_eq_empty_iff.mp ((Set.ncard_eq_zero hVf).mp hn)
      rw [hbot]; exact isVertexDecomposable_bot
    · obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hn
      have hKsim : K = simplex {v} := SetLike.ext fun σ ↦ by
        rw [mem_simplex]
        constructor
        · intro hσ
          refine ⟨(K.isRelLowerSet_faces hσ).1, fun x hx ↦ ?_⟩
          have hxV : x ∈ K.vertices := mem_vertices_of_mem hσ hx
          rw [hv, Set.mem_singleton_iff] at hxV
          exact Finset.mem_singleton.mpr hxV
        · rintro ⟨hne, hsub⟩
          have hσv : σ = {v} := Finset.Subset.antisymm hsub (by
            obtain ⟨x, hx⟩ := hne
            have := Finset.mem_singleton.mp (hsub hx)
            subst this; exact Finset.singleton_subset_iff.mpr hx)
          have hvK : v ∈ K.vertices := hv ▸ Set.mem_singleton v
          exact hσv ▸ mem_vertices.mp hvK
      rw [hKsim]; exact IsVertexDecomposable.simplex {v}
    · have hne_set : K.vertices.Nonempty := Set.ncard_pos hVf |>.mp (by omega)
      obtain ⟨v, hv⟩ := hne_set
      have hdel_vert : (deletion K {v}).vertices = K.vertices \ {v} := by
        ext w; simp [mem_vertices, mem_deletion, eq_comm]
      have hdel_ncard : (deletion K {v}).vertices.ncard = n' + 1 := by
        rw [hdel_vert, Set.ncard_sdiff_singleton_of_mem hv, hn]; omega
      have hdel_ne : deletion K {v} ≠ ⊥ := by
        rw [← vertices_nonempty_iff]
        exact (Set.ncard_pos (hVf.subset (by rw [hdel_vert]; exact Set.sdiff_subset))).mp (by omega)
      have hshed : K.IsSheddingVertex v := by
        refine isSheddingVertex_iff.mpr ⟨hv, hdel_ne, fun F hF ↦ ?_⟩
        refine ⟨deletion_le hF.prop, fun τ hτ hFτ ↦ ?_⟩
        have hFpos : 0 < F.card := Finset.card_pos.mpr
          ((deletion K {v}).isRelLowerSet_faces hF.prop).1
        have hτle : τ.card ≤ 1 := hcard τ hτ
        exact (Finset.eq_of_subset_of_card_le hFτ (by omega)).symm.le
      have hlk_bot : link K {v} = ⊥ := eq_bot_iff.mpr fun ρ hρ ↦ by
        obtain ⟨hρne, hdis, hρv⟩ := mem_link_nonempty.mp hρ
        have hle := hcard _ hρv
        rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton] at hle
        have := Finset.card_pos.mpr hρne
        omega
      have hdel_vd : (deletion K {v}).IsVertexDecomposable :=
        ih (n' + 1) (by omega) (deletion K {v}) (hfin.subset deletion_le)
          (fun _ hσ ↦ hcard _ (deletion_le hσ)) hdel_ncard
      exact IsVertexDecomposable.step K v hshed hdel_vd (hlk_bot ▸ isVertexDecomposable_bot)

/-- Every finite pure `0`-dimensional simplicial precomplex is shellable of dimension `0`. -/
theorem isShellable_zero_of_isPure_of_finite {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) (hpure : K.IsPure 0) :
    K.IsShellable 0 := by
  classical
  exact (isVertexDecomposable_of_card_le_one hfin fun _ hσ ↦ hpure.card_le hσ).isShellable hpure

end PreAbstractSimplicialComplex

/-! ### 1. Complement-facet complex and Dochtermann's lemma -/

namespace SimpleGraph

section ComplementFacetComplex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **complement-facet complex** `G.complementFacetComplex` of a finite simple graph `G`:
its faces are the nonempty subsets `σ ⊆ V` disjoint from at least one non-edge `{u, v}` of `G`
(`u ≠ v`, `¬ G.Adj u v`). -/
def complementFacetComplex (G : SimpleGraph V) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ σ ⊆ (Finset.univ.erase u).erase v}
  isRelLowerSet_faces := fun _ ⟨hσne, u, v, huv, hnadj, hsub⟩ ↦
    ⟨hσne, fun _ hτσ hτne ↦ ⟨hτne, u, v, huv, hnadj, hτσ.trans hsub⟩⟩

/-- Definitional characterization of `SimpleGraph.complementFacetComplex`. -/
theorem complementFacetComplex_def (G : SimpleGraph V) :
    G.complementFacetComplex =
      { faces := {σ : Finset V | σ.Nonempty ∧
          ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ σ ⊆ (Finset.univ.erase u).erase v}
        isRelLowerSet_faces := fun _ ⟨hσne, u, v, huv, hnadj, hsub⟩ ↦
          ⟨hσne, fun _ hτσ hτne ↦ ⟨hτne, u, v, huv, hnadj, hτσ.trans hsub⟩⟩ } := rfl

/-- Membership characterization for `G.complementFacetComplex`: `σ` is a face iff it is nonempty
and contained in `(Finset.univ.erase u).erase v` for some non-edge `u ≠ v`, `¬ G.Adj u v`. -/
@[simp, grind =]
theorem mem_complementFacetComplex_iff {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ G.complementFacetComplex ↔
      σ.Nonempty ∧ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ σ ⊆ (Finset.univ.erase u).erase v := Iff.rfl

/-- The complement-facet complex of the complete graph `⊤` is void (`⊥`). -/
@[simp]
theorem complementFacetComplex_top : (⊤ : SimpleGraph V).complementFacetComplex = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨_, u, v, huv, hnadj, _⟩ := mem_complementFacetComplex_iff.mp hσ
  exact hnadj ((top_adj u v).mpr huv)

/-- When `3 ≤ Fintype.card V`, `G.complementFacetComplex` is pure of dimension
`Fintype.card V - 3`. -/
theorem complementFacetComplex_isPure {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) :
    G.complementFacetComplex.IsPure (Fintype.card V - 3) := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨_, u, v, huv, hnadj, hsub⟩ := mem_complementFacetComplex_iff.mp hσ
  let F : Finset V := (Finset.univ.erase u).erase v
  have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hFcard : F.card = Fintype.card V - 2 := by
    dsimp only [F]
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
    omega
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨F, mem_complementFacetComplex_iff.mpr ⟨hFne, u, v, huv, hnadj, Finset.Subset.rfl⟩,
    hsub, by omega⟩

/-- The complement-facet complex construction is antitone in the graph `G`. -/
theorem complementFacetComplex_mono {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) :
    G₂.complementFacetComplex ≤ G₁.complementFacetComplex :=
  fun _ ⟨hσne, u, v, huv, hnadj, hsub⟩ ↦
    ⟨hσne, u, v, huv, fun h ↦ hnadj (hG h), hsub⟩

/-- Linking `G.complementFacetComplex` at a finset `S` identifies with the complement-facet complex
of `G.induce (S : Set V)ᶜ` mapped back via `Subtype.val`. -/
theorem complementFacetComplex_induce_compl (G : SimpleGraph V) (S : Finset V) :
    PreAbstractSimplicialComplex.link G.complementFacetComplex S =
      (G.induce ((S : Set V)ᶜ)).complementFacetComplex.map Subtype.val := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_link_nonempty,
    PreAbstractSimplicialComplex.mem_map_iff]
  simp only [mem_complementFacetComplex_iff]
  constructor
  · rintro ⟨hρne, hdis, -, u, v, huv, hnadj, hsub⟩
    have hSsub : S ⊆ (Finset.univ.erase u).erase v := Finset.subset_union_right.trans hsub
    have huS : u ∉ S := fun hu ↦
      Finset.notMem_erase u Finset.univ (Finset.mem_of_mem_erase (hSsub hu))
    have hvS : v ∉ S := fun hv ↦ Finset.notMem_erase v _ (hSsub hv)
    let u' : ↥((S : Set V)ᶜ) := ⟨u, huS⟩
    let v' : ↥((S : Set V)ᶜ) := ⟨v, hvS⟩
    let ρ' : Finset ↥((S : Set V)ᶜ) := ρ.subtype (· ∈ ((S : Set V)ᶜ))
    have hρ'img : ρ'.image Subtype.val = ρ := by
      ext x
      simp only [ρ', Finset.mem_image, Finset.mem_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦
        ⟨⟨x, Finset.disjoint_left.mp hdis hx⟩, hx, rfl⟩⟩
    refine ⟨ρ', ⟨Finset.image_nonempty.mp (hρ'img ▸ hρne), u', v',
      fun h ↦ huv (congrArg Subtype.val h), hnadj, fun x hx ↦ ?_⟩, hρ'img⟩
    have hxρ : x.1 ∈ ρ := Finset.mem_subtype.mp hx
    have hxer := (Finset.subset_union_left.trans hsub) hxρ
    rw [Finset.mem_erase, Finset.mem_erase] at hxer ⊢
    exact ⟨fun h ↦ hxer.1 (congrArg Subtype.val h),
      fun h ↦ hxer.2.1 (congrArg Subtype.val h), Finset.mem_univ x⟩
  · rintro ⟨ρ', ⟨hρ'ne, u', v', huv', hnadj', hsub'⟩, rfl⟩
    refine ⟨hρ'ne.image _, Finset.disjoint_left.mpr fun x hx ↦ ?_,
      (hρ'ne.image _).mono Finset.subset_union_left, u'.1, v'.1,
      fun h ↦ huv' (Subtype.ext h), hnadj', Finset.union_subset ?_ ?_⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hyer := hsub' hy
      rw [Finset.mem_erase, Finset.mem_erase] at hyer ⊢
      exact ⟨fun h ↦ hyer.1 (Subtype.ext h),
        fun h ↦ hyer.2.1 (Subtype.ext h), Finset.mem_univ y.1⟩
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h ↦ v'.2 (h ▸ hx), fun h ↦ u'.2 (h ▸ hx), Finset.mem_univ x⟩

/-- Graph isomorphisms transport complement-facet complexes. -/
theorem Iso.complementFacetComplex_map {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.complementFacetComplex.map e = H.complementFacetComplex := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  simp only [mem_complementFacetComplex_iff]
  constructor
  · rintro ⟨σ, ⟨hσne, u, v, huv, hnadj, hsub⟩, rfl⟩
    refine ⟨hσne.image e, e u, e v, e.injective.ne huv,
      fun h ↦ hnadj (e.map_adj_iff.mp h), fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxer := hsub hx
    rw [Finset.mem_erase, Finset.mem_erase] at hxer ⊢
    exact ⟨e.injective.ne hxer.1, e.injective.ne hxer.2.1, Finset.mem_univ _⟩
  · rintro ⟨hτne, u', v', huv', hnadj', hsub'⟩
    refine ⟨τ.image e.symm, ⟨hτne.image e.symm, e.symm u', e.symm v',
      e.symm.injective.ne huv', fun h ↦ hnadj' (e.symm.map_adj_iff.mp h), fun x hx ↦ ?_⟩, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hyer := hsub' hy
      rw [Finset.mem_erase, Finset.mem_erase] at hyer ⊢
      exact ⟨e.symm.injective.ne hyer.1, e.symm.injective.ne hyer.2.1, Finset.mem_univ _⟩
    · ext y; simp

/-! ### Dochtermann's Lemma -/

private lemma univ_erase_erase_eq_sdiff {u v : V} :
    (Finset.univ.erase u).erase v = Finset.univ \ {u, v} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_univ, and_true, true_and, not_or]
  tauto

private lemma isShellable_complementFacetComplex_of_isChordal {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hG : G.IsChordal) :
    G.complementFacetComplex.IsShellable (Fintype.card V - 3) := by
  rcases eq_or_lt_of_le hcard with h3 | h4
  · rw [show Fintype.card V - 3 = 0 by omega]
    exact PreAbstractSimplicialComplex.isShellable_zero_of_isPure_of_finite
      (Set.toFinite _) (by simpa [← h3] using complementFacetComplex_isPure hcard)
  · classical
    let n : ℕ := Fintype.card V
    have hn4 : 4 ≤ n := h4
    obtain ⟨σ, hσ⟩ := isChordal_iff_exists_isPerfectElimination.mp hG
    change Fin n ≃ V at σ
    let P : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p ↦ p.1 < p.2 ∧ ¬ G.Adj (σ p.1) (σ p.2)
    let code (p : Fin n × Fin n) : ℕ := p.1.val * n + p.2.val
    have hcode_lex : ∀ p q : Fin n × Fin n,
        code p < code q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := fun p q ↦ by
      dsimp only [code]
      constructor
      · intro hlt
        rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
        · exact Or.inl h1
        · have hv : p.1.val = q.1.val := congrArg Fin.val h1
          exact Or.inr ⟨h1, Fin.lt_def.mpr (by rw [hv] at hlt; omega)⟩
        · exfalso
          have h1' : q.1.val + 1 ≤ p.1.val := Fin.lt_def.mp h1
          have hq2 := q.2.isLt
          have hmul : (q.1.val + 1) * n ≤ p.1.val * n := Nat.mul_le_mul_right n h1'
          rw [add_mul, one_mul] at hmul
          omega
      · rintro (h1 | ⟨h1, h2⟩)
        · have h1' : p.1.val + 1 ≤ q.1.val := Fin.lt_def.mp h1
          have hp2 := p.2.isLt
          have hmul : (p.1.val + 1) * n ≤ q.1.val * n := Nat.mul_le_mul_right n h1'
          rw [add_mul, one_mul] at hmul
          omega
        · have hv : p.1.val = q.1.val := congrArg Fin.val h1
          have h2' : p.2.val < q.2.val := Fin.lt_def.mp h2
          rw [hv]; exact Nat.add_lt_add_left h2' _
    have hcode_inj : Function.Injective code := fun p q h ↦ by
      rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
      · exact absurd (h ▸ (hcode_lex p q).mpr (Or.inl h1)) (lt_irrefl _)
      · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
        · exact absurd (h ▸ (hcode_lex p q).mpr (Or.inr ⟨h1, h2⟩)) (lt_irrefl _)
        · exact Prod.ext h1 h2
        · exact absurd (h ▸ (hcode_lex q p).mpr (Or.inr ⟨h1.symm, h2⟩)) (lt_irrefl _)
      · exact absurd (h ▸ (hcode_lex q p).mpr (Or.inl h1)) (lt_irrefl _)
    let T : Finset ℕ := P.image code
    let e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
    let decode (k : ℕ) : Fin n × Fin n :=
      (⟨k / n % n, Nat.mod_lt _ (by omega)⟩, ⟨k % n, Nat.mod_lt k (by omega)⟩)
    have hdecode_code : ∀ p : Fin n × Fin n, decode (code p) = p := fun p ↦ by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only [decode, code]
        rw [mul_comm p.1.val n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.isLt, add_zero,
          Nat.mod_eq_of_lt p.1.isLt]
      · dsimp only [decode, code]
        rw [mul_comm p.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
    have he_mem : ∀ i : Fin T.card, e i ∈ T := fun i ↦ Finset.orderEmbOfFin_mem T rfl i
    let pairOf (i : Fin T.card) : Fin n × Fin n := decode (e i)
    have hcode_pairOf : ∀ i : Fin T.card, code (pairOf i) = e i := fun i ↦ by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (he_mem i)
      dsimp only [pairOf]
      rw [← hp, hdecode_code p]
    have hpairOf_P : ∀ i : Fin T.card, pairOf i ∈ P := fun i ↦ by
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (he_mem i)
      have heq : pairOf i = p := hcode_inj ((hcode_pairOf i).trans hpe.symm)
      rwa [heq]
    let F : Fin T.card → Finset V := fun i ↦
      (Finset.univ.erase (σ (pairOf i).1)).erase (σ (pairOf i).2)
    have hmemF (i : Fin T.card) (y : V) :
        y ∈ F i ↔ y ≠ σ (pairOf i).1 ∧ y ≠ σ (pairOf i).2 := by
      simp only [F, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hshell : PreAbstractSimplicialComplex.IsShellingOrder (Fintype.card V - 3) F := by
      refine PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
        ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · obtain ⟨hlt, -⟩ := (Finset.mem_filter.mp (hpairOf_P i)).2
        have hne : σ (pairOf i).1 ≠ σ (pairOf i).2 := σ.injective.ne hlt.ne
        have hv : σ (pairOf i).2 ∈ Finset.univ.erase (σ (pairOf i).1) :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        dsimp only [F]
        rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ]
        omega
      · have hij' : code (pairOf i) < code (pairOf j) := by
          rw [hcode_pairOf i, hcode_pairOf j]; exact e.lt_iff_lt.mpr hij
        have hlex := (hcode_lex (pairOf i) (pairOf j)).mp hij'
        obtain ⟨hi12, _⟩ := (Finset.mem_filter.mp (hpairOf_P i)).2
        obtain ⟨hj12, hj_nadj⟩ := (Finset.mem_filter.mp (hpairOf_P j)).2
        let a₁ := (pairOf i).1; let b₁ := (pairOf i).2
        let a₂ := (pairOf j).1; let b₂ := (pairOf j).2
        have find_idx : ∀ p ∈ P, code p < e j → ∃ k < j, pairOf k = p := fun p hp hlt ↦ by
          have hpT : code p ∈ T := Finset.mem_image_of_mem code hp
          rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (s := T) rfl] at hpT
          obtain ⟨k, hk⟩ := hpT
          have hkj : k < j := e.lt_iff_lt.mp (hk.symm ▸ hlt)
          exact ⟨k, hkj, hcode_inj ((hcode_pairOf k).trans hk)⟩
        rcases hlex with ha | ⟨haeq, hb⟩
        · by_cases hb1 : b₁ = a₂ ∨ b₁ = b₂
          · refine ⟨i, σ a₁, hij, (hmemF j _).mpr
              ⟨σ.injective.ne ha.ne, σ.injective.ne (ha.trans hj12).ne⟩, Finset.Subset.rfl, ?_⟩
            ext y
            simp only [Finset.mem_inter, Finset.mem_erase, hmemF]
            rcases hb1 with hb1 | hb1
            · exact ⟨fun ⟨⟨hy1, _⟩, hy2, hy3⟩ ↦ ⟨hy1, hy2, hy3⟩, fun ⟨hy1, hy2, hy3⟩ ↦
                ⟨⟨hy1, fun h ↦ hy2 (by dsimp only [b₁, a₂] at hb1; rw [hb1] at h; exact h)⟩,
                  hy2, hy3⟩⟩
            · exact ⟨fun ⟨⟨hy1, _⟩, hy2, hy3⟩ ↦ ⟨hy1, hy2, hy3⟩, fun ⟨hy1, hy2, hy3⟩ ↦
                ⟨⟨hy1, fun h ↦ hy3 (by dsimp only [b₁, b₂] at hb1; rw [hb1] at h; exact h)⟩,
                  hy2, hy3⟩⟩
          · push Not at hb1
            have hnadj_or : ¬ G.Adj (σ a₁) (σ a₂) ∨ ¬ G.Adj (σ a₁) (σ b₂) := by
              by_contra! hboth
              exact hj_nadj (hσ ha (ha.trans hj12) hj12.ne hboth.1 hboth.2)
            rcases hnadj_or with h1a2 | h1b2
            · have hp3 : (a₁, a₂) ∈ P :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h1a2⟩
              have hlt3 : code (a₁, a₂) < e j := by
                rw [← hcode_pairOf j]; exact (hcode_lex (a₁, a₂) (pairOf j)).mpr (Or.inl ha)
              obtain ⟨k, hkj, hkp⟩ := find_idx (a₁, a₂) hp3 hlt3
              refine ⟨k, σ a₁, hkj, (hmemF j _).mpr
                ⟨σ.injective.ne ha.ne, σ.injective.ne (ha.trans hj12).ne⟩, ?_, ?_⟩
              · intro y hy
                simp only [Finset.mem_inter, hmemF, hkp] at hy ⊢
                exact ⟨⟨hy.1.1, hy.2.1⟩, hy.2⟩
              · ext y
                simp only [Finset.mem_inter, Finset.mem_erase, hmemF, hkp]
                exact ⟨fun ⟨⟨hy1, _⟩, hy2, hy3⟩ ↦ ⟨hy1, hy2, hy3⟩,
                  fun ⟨hy1, hy2, hy3⟩ ↦ ⟨⟨hy1, hy2⟩, hy2, hy3⟩⟩
            · have hp3 : (a₁, b₂) ∈ P :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans hj12, h1b2⟩
              have hlt3 : code (a₁, b₂) < e j := by
                rw [← hcode_pairOf j]; exact (hcode_lex (a₁, b₂) (pairOf j)).mpr (Or.inl ha)
              obtain ⟨k, hkj, hkp⟩ := find_idx (a₁, b₂) hp3 hlt3
              refine ⟨k, σ a₁, hkj, (hmemF j _).mpr
                ⟨σ.injective.ne ha.ne, σ.injective.ne (ha.trans hj12).ne⟩, ?_, ?_⟩
              · intro y hy
                simp only [Finset.mem_inter, hmemF, hkp] at hy ⊢
                exact ⟨⟨hy.1.1, hy.2.2⟩, hy.2⟩
              · ext y
                simp only [Finset.mem_inter, Finset.mem_erase, hmemF, hkp]
                exact ⟨fun ⟨⟨hy1, _⟩, hy2, hy3⟩ ↦ ⟨hy1, hy2, hy3⟩,
                  fun ⟨hy1, hy2, hy3⟩ ↦ ⟨⟨hy1, hy3⟩, hy2, hy3⟩⟩
        · have hba2 : b₁ ≠ a₂ := (haeq ▸ hi12).ne'
          refine ⟨i, σ b₁, hij, ?_, Finset.Subset.rfl, ?_⟩
          · exact (hmemF j _).mpr ⟨σ.injective.ne hba2, σ.injective.ne hb.ne⟩
          ext y
          simp only [Finset.mem_inter, Finset.mem_erase, hmemF]
          exact ⟨fun ⟨⟨_, hyb⟩, hy2, hy3⟩ ↦ ⟨hyb, hy2, hy3⟩,
            fun ⟨hyb, hy2, hy3⟩ ↦ ⟨⟨fun h ↦ hy2 (haeq ▸ h), hyb⟩, hy2, hy3⟩⟩
    refine PreAbstractSimplicialComplex.isShellable_iff.mpr
      ⟨T.card, F, hshell, SetLike.ext fun τ ↦ ?_⟩
    rw [mem_complementFacetComplex_iff, PreAbstractSimplicialComplex.mem_ofFacets_iff]
    constructor
    · rintro ⟨hτne, u, v, huv, hnadj, hτsub⟩
      have habne : σ.symm u ≠ σ.symm v := σ.symm.injective.ne huv
      wlog hlt : σ.symm u < σ.symm v generalizing u v
      · have hgt : σ.symm v < σ.symm u := lt_of_le_of_ne (not_lt.mp hlt) habne.symm
        have heq_er : (Finset.univ.erase u).erase v = (Finset.univ.erase v).erase u := by
          ext y; simp only [Finset.mem_erase]; tauto
        exact this v u huv.symm (fun h ↦ hnadj h.symm) (heq_er ▸ hτsub) habne.symm hgt
      have hp : (σ.symm u, σ.symm v) ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
        simpa using hnadj
      have hpT : code (σ.symm u, σ.symm v) ∈ T := Finset.mem_image_of_mem code hp
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (s := T) rfl] at hpT
      obtain ⟨j, hj⟩ := hpT
      have hjp : pairOf j = (σ.symm u, σ.symm v) := hcode_inj ((hcode_pairOf j).trans hj)
      refine ⟨hτne, j, ?_⟩
      simpa [F, hjp] using hτsub
    · rintro ⟨hτne, j, hτj⟩
      obtain ⟨hlt, hnadj⟩ := (Finset.mem_filter.mp (hpairOf_P j)).2
      exact ⟨hτne, σ (pairOf j).1, σ (pairOf j).2, σ.injective.ne hlt.ne, hnadj, hτj⟩

/-- In `cycleGraph m` (`m ≥ 4`), a subset is a clique iff it is empty, a singleton, or
`{x, x + 1}`. -/
theorem cycleGraph_isClique_iff_of_four_le {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (τ : Finset (Fin m)) :
    (cycleGraph m).IsClique (τ : Set (Fin m)) ↔
      τ = ∅ ∨ (∃ x : Fin m, τ = {x}) ∨ (∃ x : Fin m, τ = {x, x + 1}) := by
  constructor
  · intro hcl
    have hle : τ.card ≤ 2 := by
      by_contra! hgt
      obtain ⟨t, htτ, htcard⟩ := Finset.exists_subset_card_eq hgt
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htcard
      have h1m : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      have hval {x y : Fin m} (h : (cycleGraph m).Adj x y) :
          y.val = (x.val + 1) % m ∨ x.val = (y.val + 1) % m :=
        (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h).imp
          (fun h' ↦ by rw [h', Fin.val_add, h1m]) (fun h' ↦ by rw [h', Fin.val_add, h1m])
      have step_mod {x y : Fin m} (h : y.val = (x.val + 1) % m) :
          y.val = x.val + 1 ∨ (x.val = m - 1 ∧ y.val = 0) := by
        by_cases hlast : x.val + 1 = m
        · exact .inr ⟨by omega, by rwa [hlast, Nat.mod_self] at h⟩
        · exact .inl (by rwa [Nat.mod_eq_of_lt (by omega)] at h)
      have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbc
      have := a.isLt; have := b.isLt; have := c.isLt
      have hab' := (hval (hcl (htτ (by simp)) (htτ (by simp)) hab)).imp step_mod step_mod
      have hac' := (hval (hcl (htτ (by simp)) (htτ (by simp)) hac)).imp step_mod step_mod
      have hbc' := (hval (hcl (htτ (by simp)) (htτ (by simp)) hbc)).imp step_mod step_mod
      rcases hab' with _ | _ <;> rcases hac' with _ | _ <;> rcases hbc' with _ | _ <;> omega
    rcases (by omega : τ.card = 0 ∨ τ.card = 1 ∨ τ.card = 2) with h0 | h1 | h2
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      exact Or.inr (Or.inl ⟨x, rfl⟩)
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      have hadj : (cycleGraph m).Adj a b := hcl (by simp) (by simp) hab
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact Or.inr (Or.inr ⟨a, rfl⟩)
      · exact Or.inr (Or.inr ⟨b, Finset.pair_comm (b + 1) b⟩)
  · rintro (rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩)
    · simp
    · simp
    · rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
      exact ⟨isClique_singleton (x + 1), fun y hy _ ↦
        (Set.mem_singleton_iff.mp hy) ▸ TauCeti.cycleGraph_adj_add_one (by omega) x⟩

private lemma not_isShellable_complementFacetComplex_cycleGraph {m : ℕ} (hm : 4 ≤ m) :
    ¬ (cycleGraph m).complementFacetComplex.IsShellable (m - 3) := by
  intro hshell
  let C := (cycleGraph m).complementFacetComplex
  have : NeZero m := ⟨by omega⟩
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, by omega⟩
  let v2 : Fin m := ⟨2, by omega⟩
  have h1m : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h02_ne : v0 ≠ v2 := fun h ↦ by have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
  have h02_nadj : ¬ (cycleGraph m).Adj v0 v2 := by
    intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
    · have := congrArg Fin.val h1; rw [Fin.val_add, h1m] at this
      dsimp [v0, v2] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    · have := congrArg Fin.val h2; rw [Fin.val_add, h1m] at this
      dsimp [v0, v2] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have h1mem : ({v1} : Finset (Fin m)) ∈ C := by
    refine mem_complementFacetComplex_iff.mpr ⟨Finset.singleton_nonempty v1, v0, v2, h02_ne,
      h02_nadj, Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr
        ⟨?_, Finset.mem_univ v1⟩⟩)⟩ <;> intro heq <;> have hval := congrArg Fin.val heq <;>
      dsimp [v0, v1, v2] at hval <;> omega
  have hCne : C ≠ ⊥ := fun hbot ↦ (hbot ▸ h1mem).elim
  have hnonneg : 0 ≤ C.hNumber (m - 2) (m - 2) := by
    have h0 := hshell.hNumber_nonneg hCne (m - 2)
    rwa [show (m - 3) + 1 = m - 2 by omega] at h0
  have hCfin : C.faces.Finite := Set.toFinite _
  have hCbound : ∀ σ ∈ C, σ.card ≤ m - 2 := fun σ hσ ↦ by
    have h := (complementFacetComplex_isPure (G := cycleGraph m)
      (by rw [Fintype.card_fin]; omega)).card_le hσ
    simpa [show m - 3 + 1 = m - 2 by omega] using h
  have hself := PreAbstractSimplicialComplex.hNumber_self hCfin hCbound
  let B : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun σ : Finset (Fin m) ↦
      (cycleGraph m).IsClique ((σᶜ : Finset (Fin m)) : Set (Fin m))
  let A : Finset (Finset (Fin m)) := insert ∅ hCfin.toFinset
  have hmem_C_iff_compl : ∀ σ : Finset (Fin m),
      σ ∈ C ↔ σ.Nonempty ∧ ¬ (cycleGraph m).IsClique ((σᶜ : Finset (Fin m)) : Set (Fin m)) := by
    intro σ
    rw [mem_complementFacetComplex_iff]
    refine and_congr_right fun _ ↦ ?_
    simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe, Finset.mem_compl,
      not_forall, exists_prop, univ_erase_erase_eq_sdiff]
    constructor
    · rintro ⟨u, v, huv, hnadj, hsub⟩
      refine ⟨u, ?_, v, ?_, huv, hnadj⟩ <;> intro hmem
      · exact (Finset.mem_sdiff.mp (hsub hmem)).2 (by simp)
      · exact (Finset.mem_sdiff.mp (hsub hmem)).2 (by simp)
    · rintro ⟨u, hu, v, hv, huv, hnadj⟩
      refine ⟨u, v, huv, hnadj, fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hxu ↦ hu (hxu ▸ hx), fun hxv ↦ hv (hxv ▸ hx)⟩
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun σ hσA hσB ↦ by
    have hcl := (Finset.mem_filter.mp hσB).2
    rcases Finset.mem_insert.mp hσA with rfl | hσC
    · rw [Finset.compl_empty, Finset.coe_univ] at hcl
      exact h02_nadj (hcl (Set.mem_univ v0) (Set.mem_univ v2) h02_ne)
    · exact ((hmem_C_iff_compl σ).mp (hCfin.mem_toFinset.mp hσC)).2 hcl
  have hunionAB : A ∪ B = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_insert,
      Set.Finite.mem_toFinset, Finset.mem_filter, true_and]
    change (σ = ∅ ∨ σ ∈ C) ∨ (cycleGraph m).IsClique ((σᶜ : Finset (Fin m)) : Set (Fin m))
    by_cases hσ0 : σ = ∅
    · exact Or.inl (Or.inl hσ0)
    · rw [hmem_C_iff_compl]
      by_cases hcl : (cycleGraph m).IsClique ((σᶜ : Finset (Fin m)) : Set (Fin m))
      · exact Or.inr hcl
      · exact Or.inl (Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr hσ0, hcl⟩)
  have hsum_univ : ∑ σ : Finset (Fin m), (-1 : ℤ) ^ σ.card = 0 := by
    have hsum := Finset.sum_pow_mul_eq_add_pow (-1 : ℤ) (1 : ℤ) (Finset.univ : Finset (Fin m))
    simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at hsum
    have hm0 : m ≠ 0 := by omega
    have h0m : ((-1 : ℤ) + 1) ^ m = 0 := by simp [hm0]
    rw [h0m] at hsum
    rw [← hsum]
    exact Finset.sum_congr (by ext σ; simp) fun _ _ ↦ rfl
  have heuler_sum : C.reducedEulerChar = - ∑ σ ∈ A, (-1 : ℤ) ^ σ.card := by
    rw [PreAbstractSimplicialComplex.reducedEulerChar_def,
      PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hCfin]
    have hnot : (∅ : Finset (Fin m)) ∉ hCfin.toFinset := fun h ↦ by
      have hmem : (∅ : Finset (Fin m)) ∈ C := hCfin.mem_toFinset.mp h
      exact ((C.isRelLowerSet_faces hmem).1.ne_empty rfl)
    rw [show A = insert ∅ hCfin.toFinset from rfl, Finset.sum_insert hnot, Finset.card_empty,
      pow_zero]
    have hcongr : ∑ σ ∈ hCfin.toFinset, (-1 : ℤ) ^ (σ.card + 1) =
        - ∑ σ ∈ hCfin.toFinset, (-1 : ℤ) ^ σ.card := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [pow_succ]; ring
    rw [hcongr]; ring
  have hred_eq_B : C.reducedEulerChar = ∑ σ ∈ B, (-1 : ℤ) ^ σ.card := by
    have hAB := Finset.sum_union hdisjAB (f := fun σ : Finset (Fin m) ↦ (-1 : ℤ) ^ σ.card)
    rw [hunionAB, hsum_univ] at hAB
    linarith [heuler_sum, hAB]
  let B₀ : Finset (Finset (Fin m)) := {Finset.univ}
  let B₁ : Finset (Finset (Fin m)) := Finset.univ.image fun x : Fin m ↦ Finset.univ.erase x
  let B₂ : Finset (Finset (Fin m)) :=
    Finset.univ.image fun x : Fin m ↦ (Finset.univ.erase x).erase (x + 1)
  have hB_eq : B = B₀ ∪ B₁ ∪ B₂ := by
    ext σ
    simp only [B, B₀, B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image]
    rw [cycleGraph_isClique_iff_of_four_le hm]
    simp only [Finset.compl_eq_univ_sdiff]
    constructor
    · rintro (h0 | ⟨x, hx⟩ | ⟨x, hx⟩)
      · exact Or.inl (Or.inl (by rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ σ), h0,
          Finset.sdiff_empty]))
      · exact Or.inl (Or.inr ⟨x, by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ σ), hx,
            Finset.sdiff_singleton_eq_erase]⟩)
      · exact Or.inr ⟨x, by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ σ), hx,
            ← univ_erase_erase_eq_sdiff]⟩
    · rintro ((rfl | ⟨x, rfl⟩) | ⟨x, rfl⟩)
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl ⟨x, by ext y; simp⟩)
      · exact Or.inr (Or.inr ⟨x, by ext y; simp [Finset.mem_erase]; tauto⟩)
  have hcardB₀ : ∀ σ ∈ B₀, σ.card = m := fun σ h ↦ by
    rw [Finset.mem_singleton.mp h, Finset.card_univ, Fintype.card_fin]
  have hcardB₁ : ∀ σ ∈ B₁, σ.card = m - 1 := fun σ h ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hx_ne_succ : ∀ x : Fin m, x ≠ x + 1 := fun x h ↦ by
    have := congrArg (· - x) h; rw [sub_self, add_sub_cancel_left] at this
    have hval := congrArg Fin.val this.symm
    rw [Fin.val_zero, h1m] at hval; omega
  have hcardB₂ : ∀ σ ∈ B₂, σ.card = m - 2 := fun σ h ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(hx_ne_succ x).symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    omega
  have hdisj01 : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun σ h0 h1 ↦ by
    have := hcardB₀ σ h0; have := hcardB₁ σ h1; omega
  have hdisj012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.mpr fun σ h01 h2 ↦ by
    have := hcardB₂ σ h2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := hcardB₀ σ h0; omega
    · have := hcardB₁ σ h1; omega
  have hinj1 : Function.Injective (fun x : Fin m ↦ Finset.univ.erase x) := fun x y h ↦ by
    by_contra hne
    have hmem : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩
    dsimp only at h
    rw [← h] at hmem
    exact Finset.notMem_erase x Finset.univ hmem
  have hinj2 : Function.Injective (fun x : Fin m ↦ (Finset.univ.erase x).erase (x + 1)) := by
    intro x y h
    have hcomp : ({x, x + 1} : Finset (Fin m)) = {y, y + 1} := by
      have h' := congrArg (fun s : Finset (Fin m) ↦ Finset.univ \ s) h
      simpa only [univ_erase_erase_eq_sdiff, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
        using h'
    have hmem : x ∈ ({y, y + 1} : Finset (Fin m)) := hcomp ▸ Finset.mem_insert_self x {x + 1}
    rcases Finset.mem_insert.mp hmem with rfl | hx1
    · rfl
    · have hxy1 : x = y + 1 := Finset.mem_singleton.mp hx1
      have hmem2 : x + 1 ∈ ({y, y + 1} : Finset (Fin m)) :=
        hcomp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (x + 1))
      rcases Finset.mem_insert.mp hmem2 with h1 | h2
      · exfalso
        have hsum_y : y + 1 + 1 = y := by rw [← hxy1, h1]
        have hval := congrArg (fun z : Fin m ↦ z.val) (congrArg (· - y) hsum_y)
        rw [sub_self, add_assoc, add_sub_cancel_left, Fin.val_add, h1m, Fin.val_zero,
          Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · exact absurd (hxy1.trans (Finset.mem_singleton.mp h2).symm) (hx_ne_succ x)
  have hsumB₀ : ∑ σ ∈ B₀, (-1 : ℤ) ^ σ.card = (-1 : ℤ) ^ m := by
    rw [Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]
  have hsumB₁ : ∑ σ ∈ B₁, (-1 : ℤ) ^ σ.card = (m : ℤ) * (-1 : ℤ) ^ (m - 1) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj1 h)]
    have : ∀ x ∈ (Finset.univ : Finset (Fin m)),
        (-1 : ℤ) ^ (Finset.univ.erase x).card = (-1 : ℤ) ^ (m - 1) := fun x _ ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsumB₂ : ∑ σ ∈ B₂, (-1 : ℤ) ^ σ.card = (m : ℤ) * (-1 : ℤ) ^ (m - 2) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj2 h)]
    have : ∀ x ∈ (Finset.univ : Finset (Fin m)),
        (-1 : ℤ) ^ ((Finset.univ.erase x).erase (x + 1)).card = (-1 : ℤ) ^ (m - 2) := fun x _ ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(hx_ne_succ x).symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
        show m - 1 - 1 = m - 2 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hred_val : C.reducedEulerChar = (-1 : ℤ) ^ m := by
    rw [hred_eq_B, hB_eq, Finset.sum_union hdisj012, Finset.sum_union hdisj01,
      hsumB₀, hsumB₁, hsumB₂]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, pow_succ]
    ring
  rw [hred_val, ← pow_add, show m - 2 + 1 + m = 2 * (m - 1) + 1 by omega, pow_succ,
    pow_mul] at hself
  norm_num at hself
  omega

/-- **Dochtermann's Lemma**: on a finite vertex type `V` with
`3 ≤ Fintype.card V`, a simple graph `G` is chordal if and only if its complement-facet complex
`G.complementFacetComplex` is shellable of dimension `Fintype.card V - 3`. -/
theorem isChordal_iff_isShellable_complementFacetComplex {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) :
    G.IsChordal ↔ G.complementFacetComplex.IsShellable (Fintype.card V - 3) := by
  refine ⟨isShellable_complementFacetComplex_of_isChordal hcard, fun hshell ↦ ?_⟩
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  let S : Finset V := Finset.univ \ Finset.univ.image f
  have hmle : m ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective f f.injective
  have hScard : S.card = Fintype.card V - m := by
    dsimp only [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hL_shell : (PreAbstractSimplicialComplex.link G.complementFacetComplex S).IsShellable
      (m - 3) := by
    have h := hshell.link S
    rwa [hScard, show Fintype.card V - 3 - (Fintype.card V - m) = m - 3 by omega] at h
  rw [complementFacetComplex_induce_compl] at hL_shell
  have hL_shell' : (G.induce ((S : Set V)ᶜ)).complementFacetComplex.IsShellable (m - 3) :=
    (PreAbstractSimplicialComplex.isShellable_map_iff Subtype.val_injective).mp hL_shell
  have hrange : ((S : Set V)ᶜ) = Set.range f := by
    ext x
    simp [S]
  let f' : cycleGraph m ≃g G.induce ((S : Set V)ᶜ) :=
    f.isoInduceRange.trans
      { toFun := fun x ↦ ⟨x.1, hrange.symm ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  have hC_shell : (cycleGraph m).complementFacetComplex.IsShellable (m - 3) := by
    rw [← f'.complementFacetComplex_map] at hL_shell'
    exact (PreAbstractSimplicialComplex.isShellable_map_iff f'.injective).mp hL_shell'
  exact not_isShellable_complementFacetComplex_cycleGraph hm hC_shell

end ComplementFacetComplex

/-! ### 2. Culbertson–Guralnik–Stiller / CDGS Chordal Edge-Erasure Theorem -/

section ChordalEdgeErasure

private def cycleGraphRotateIso (m : ℕ) [NeZero m] (k : Fin m) : cycleGraph m ≃g cycleGraph m where
  toFun x := x + k
  invFun x := x - k
  left_inv x := add_sub_cancel_right x k
  right_inv x := sub_add_cancel x k
  map_rel_iff' {a b} := by
    change (cycleGraph m).Adj (a + k) (b + k) ↔ (cycleGraph m).Adj a b
    rw [cycleGraph_adj', cycleGraph_adj', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

private def cycleGraphReflectIso (m : ℕ) [NeZero m] : cycleGraph m ≃g cycleGraph m where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_rel_iff' {a b} := by
    change (cycleGraph m).Adj (-a) (-b) ↔ (cycleGraph m).Adj a b
    rw [cycleGraph_adj', cycleGraph_adj', neg_sub_neg, neg_sub_neg, or_comm]

private lemma cycleGraph_pred_ne_succ {m : ℕ} [NeZero m] (hm : 4 ≤ m) (i : Fin m) :
    i - 1 ≠ i + 1 := fun h ↦ by
  have h2 : ((i + 1) - (i - 1) : Fin m).val = 0 := by rw [h, sub_self, Fin.val_zero]
  have h1m : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hval : ((i + 1) - (i - 1) : Fin m) = 1 + 1 := by abel
  rw [hval, Fin.val_add, h1m, Nat.mod_eq_of_lt (by omega)] at h2
  omega

private lemma not_cycleGraph_adj_pred_succ {m : ℕ} [NeZero m] (hm : 4 ≤ m) (i : Fin m) :
    ¬ (cycleGraph m).Adj (i - 1) (i + 1) := by
  rw [cycleGraph_adj']
  have h1m : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hsub1 : ((i + 1) - (i - 1) : Fin m) = 1 + 1 := by abel
  have hsub1v : ((i + 1) - (i - 1) : Fin m).val = 2 := by
    rw [hsub1, Fin.val_add, h1m, Nat.mod_eq_of_lt (by omega)]
  have hsub2 : ((i - 1) - (i + 1) : Fin m) = -(1 + 1) := by
    rw [← neg_sub (i + 1) (i - 1), hsub1]
  have h2ne : (1 + 1 : Fin m) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_add, h1m, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hsub2v : ((i - 1) - (i + 1) : Fin m).val = m - 2 := by
    rw [hsub2, Fin.val_neg, ite_eq_right h2ne, Fin.val_add, h1m, Nat.mod_eq_of_lt (by omega)]
  rintro (h1 | h2)
  · rw [hsub2v] at h1; omega
  · rw [hsub1v] at h2; omega

private def arcEmbedding_of_deleteEdges {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {m : ℕ} (hm : 4 ≤ m)
    (f : cycleGraph m ↪g G.deleteEdges {s(u, v)}) {j : Fin m}
    (hf0 : f ⟨0, by omega⟩ = u) (hfj : f j = v)
    (hj3 : 3 ≤ j.val) (hjm : j.val ≤ m - 2) :
    cycleGraph (j.val + 1) ↪g G := by
  let G' := G.deleteEdges {s(u, v)}
  have hle : G' ≤ G := deleteEdges_le {s(u, v)}
  refine
    { toFun := fun k ↦ f ⟨k.val, by omega⟩
      inj' := fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) (f.injective h))
      map_rel_iff' := fun {a b} ↦ ?_ }
  change G.Adj (f ⟨a.val, _⟩) (f ⟨b.val, _⟩) ↔ (cycleGraph (j.val + 1)).Adj a b
  have hadj_arc : ∀ {x y : Fin (j.val + 1)}, (y - x).val = 1 →
      G.Adj (f ⟨x.val, by omega⟩) (f ⟨y.val, by omega⟩) := fun {x y} hyx ↦ by
    have hxlt := x.isLt; have hylt := y.isLt
    rcases Nat.lt_or_ge y.val x.val with hlt | hge
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hyx
      have hx_eq : (⟨x.val, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      have hy_eq : (⟨y.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hx_eq, hy_eq, hfj, hf0]
      exact huv.symm
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hyx
      have hcg : (cycleGraph m).Adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
        rw [cycleGraph_adj']
        refine Or.inr ?_
        have hsub : ((⟨y.val, by omega⟩ : Fin m) - ⟨x.val, by omega⟩).val = y.val - x.val :=
          Fin.sub_val_of_le (Fin.le_def.mpr hge)
        rw [hsub]; exact hyx
      exact hle (f.map_adj_iff.mpr hcg)
  constructor
  · intro hadj
    by_cases hs : s(f ⟨a.val, by omega⟩, f ⟨b.val, by omega⟩) = s(u, v)
    · have hs' : s(f ⟨a.val, by omega⟩, f ⟨b.val, by omega⟩) = s(f ⟨0, by omega⟩, f j) := by
        rwa [hf0, hfj]
      rw [Sym2.eq_iff] at hs'
      have ha := a.isLt; have hb := b.isLt
      rcases hs' with ⟨ha0, hbj⟩ | ⟨haj, hb0⟩
      · have ha0' : a.val = 0 := congrArg (Fin.val : Fin m → ℕ) (f.injective ha0)
        have hbj' : b.val = j.val := congrArg (Fin.val : Fin m → ℕ) (f.injective hbj)
        rw [cycleGraph_adj']
        refine Or.inl ?_
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
      · have haj' : a.val = j.val := congrArg (Fin.val : Fin m → ℕ) (f.injective haj)
        have hb0' : b.val = 0 := congrArg (Fin.val : Fin m → ℕ) (f.injective hb0)
        rw [cycleGraph_adj']
        refine Or.inr ?_
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
    · have hG' : G'.Adj (f ⟨a.val, by omega⟩) (f ⟨b.val, by omega⟩) :=
        deleteEdges_adj.mpr ⟨hadj, hs⟩
      have hcg : (cycleGraph m).Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ :=
        f.map_adj_iff.mp hG'
      have step : ∀ {x' y' : Fin m}, x'.val ≤ j.val → y'.val ≤ j.val →
          (y' - x').val = 1 → x'.val + 1 = y'.val := fun {x' y'} hx hy hyx ↦ by
        rcases Nat.lt_or_ge y'.val x'.val with hlt | hge
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hyx
          omega
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hyx
          omega
      have ha := a.isLt; have hb := b.isLt
      rw [cycleGraph_adj'] at hcg ⊢
      rcases hcg with hab | hba
      · have heq := step (by change b.val ≤ j.val; omega) (by change a.val ≤ j.val; omega) hab
        change b.val + 1 = a.val at heq
        refine Or.inl ?_
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
      · have heq := step (by change a.val ≤ j.val; omega) (by change b.val ≤ j.val; omega) hba
        change a.val + 1 = b.val at heq
        refine Or.inr ?_
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
  · intro hcg
    exact (cycleGraph_adj'.mp hcg).elim (fun h ↦ (hadj_arc h).symm) hadj_arc

private lemma cycleGraph_four_contra {V : Type*} {G : SimpleGraph V} {u v : V}
    (hcl : G.IsClique (G.neighborSet u ∩ G.neighborSet v))
    (f : cycleGraph 4 ↪g G.deleteEdges {s(u, v)})
    (hf0 : f 0 = u) (hf2 : f 2 = v) : False := by
  have h10 : G.Adj u (f 1) := by
    have h := deleteEdges_le {s(u, v)} (f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 0 1))
    rwa [hf0] at h
  have h12 : G.Adj v (f 1) := by
    have h := deleteEdges_le {s(u, v)} (f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 2 1))
    rwa [hf2] at h
  have h30 : G.Adj u (f 3) := by
    have h := deleteEdges_le {s(u, v)} (f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 0 3))
    rwa [hf0] at h
  have h32 : G.Adj v (f 3) := by
    have h := deleteEdges_le {s(u, v)} (f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 2 3))
    rwa [hf2] at h
  have hadj13 : G.Adj (f 1) (f 3) :=
    hcl ⟨h10, h12⟩ ⟨h30, h32⟩ (f.injective.ne (by decide))
  have hne_pair : s(f 1, f 3) ≠ s(u, v) := by
    intro hs
    have hs' : s(f 1, f 3) = s(f 0, f 2) := by rwa [hf0, hf2]
    rw [Sym2.eq_iff] at hs'
    rcases hs' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd (f.injective h1) (by decide)
    · exact absurd (f.injective h1) (by decide)
  have hcg13 : (cycleGraph 4).Adj 1 3 :=
    f.map_adj_iff.mp (deleteEdges_adj.mpr ⟨hadj13, hne_pair⟩)
  revert hcg13; decide

/-- Deleting an edge `s(u, v)` whose common neighborhood `G.neighborSet u ∩ G.neighborSet v` is
a clique in a chordal graph `G` preserves chordality. -/
theorem IsChordal.deleteEdges_isChordal_of_clique_commonNeighbors {V : Type*}
    {G : SimpleGraph V} (hG : G.IsChordal) {u v : V} (huv : G.Adj u v)
    (hcl : G.IsClique (G.neighborSet u ∩ G.neighborSet v)) :
    (G.deleteEdges {s(u, v)}).IsChordal := by
  let G' := G.deleteEdges {s(u, v)}
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun f ↦ ?_⟩
  by_cases hrange : u ∈ Set.range f ∧ v ∈ Set.range f
  · obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hrange
    let f₁ : cycleGraph m ↪g G' := f.comp (cycleGraphRotateIso m i₀).toEmbedding
    let j : Fin m := j₀ - i₀
    have hf₁0 : f₁ 0 = u := by change f (0 + i₀) = u; rwa [zero_add]
    have hf₁j : f₁ j = v := by change f (j₀ - i₀ + i₀) = v; rwa [sub_add_cancel]
    have hnadj_0j : ¬ (cycleGraph m).Adj 0 j := fun h ↦ by
      have hadj' : G'.Adj (f₁ 0) (f₁ j) := f₁.map_adj_iff.mpr h
      rw [hf₁0, hf₁j] at hadj'
      exact (deleteEdges_adj.mp hadj').2 rfl
    have hj_ne0 : j ≠ 0 := fun h ↦ huv.ne (hf₁0 ▸ hf₁j ▸ congrArg f₁ h.symm)
    have hj_ne1 : j.val ≠ 1 := fun h1 ↦ hnadj_0j (by
      rw [cycleGraph_adj']
      refine Or.inr ?_
      rw [Fin.sub_val_of_le (Fin.le_def.mpr (Nat.zero_le j.val)), Fin.val_zero, Nat.sub_zero]
      exact h1)
    have hj_ne_last : j.val ≠ m - 1 := fun hm1 ↦ hnadj_0j (by
      rw [cycleGraph_adj']
      refine Or.inl ?_
      have hpos : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj_ne0)
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hpos), Fin.val_zero]
      omega)
    have hj_ge2 : 2 ≤ j.val := by
      have := Fin.val_ne_of_ne hj_ne0; rw [Fin.val_zero] at this; omega
    have hj_le : j.val ≤ m - 2 := by have := j.isLt; omega
    by_cases hj3 : 3 ≤ j.val
    · exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG (j.val + 1)
        (by omega)).false (arcEmbedding_of_deleteEdges huv hm f₁ hf₁0 hf₁j hj3 hj_le)
    · by_cases hjm3 : j.val ≤ m - 3
      · let f₂ : cycleGraph m ↪g G' := f₁.comp (cycleGraphReflectIso m).toEmbedding
        have hf₂0 : f₂ 0 = u := by change f₁ (-0) = u; simpa using hf₁0
        have hf₂j : f₂ (-j) = v := by change f₁ (-(-j)) = v; rwa [neg_neg]
        have hneg_val : (-j).val = m - j.val := by
          rw [Fin.val_neg, ite_eq_right (by simpa using Fin.val_ne_of_ne hj_ne0)]
        exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG ((-j).val + 1)
          (by omega)).false (arcEmbedding_of_deleteEdges huv hm f₂ hf₂0 hf₂j
            (by omega) (by omega))
      · have hm4 : m = 4 := by omega
        have hj2 : j.val = 2 := by omega
        subst hm4
        have hj_eq : j = ⟨2, by omega⟩ := Fin.ext hj2
        rw [hj_eq] at hf₁j
        exact cycleGraph_four_contra hcl f₁ hf₁0 hf₁j
  · have hfG : cycleGraph m ↪g G :=
      { toEmbedding := f.toEmbedding
        map_rel_iff' := fun {a b} ↦ by
          refine ⟨fun hadj ↦ f.map_adj_iff.mp (deleteEdges_adj.mpr ⟨hadj, fun hs ↦ hrange ?_⟩),
            fun hcg ↦ deleteEdges_le {s(u, v)} (f.map_adj_iff.mpr hcg)⟩
          rw [Set.mem_singleton_iff] at hs
          have hu_mem : u ∈ s(f a, f b) := by rw [hs]; exact Sym2.mem_mk_left u v
          have hv_mem : v ∈ s(f a, f b) := by rw [hs]; exact Sym2.mem_mk_right u v
          rcases Sym2.mem_iff.mp hu_mem with hua | hub <;>
            rcases Sym2.mem_iff.mp hv_mem with hva | hvb
          · exact ⟨⟨a, hua.symm⟩, ⟨a, hva.symm⟩⟩
          · exact ⟨⟨a, hua.symm⟩, ⟨b, hvb.symm⟩⟩
          · exact ⟨⟨b, hub.symm⟩, ⟨a, hva.symm⟩⟩
          · exact ⟨⟨b, hub.symm⟩, ⟨b, hvb.symm⟩⟩ }
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG m hm).false hfG

private lemma isChordal_sup_neighborSet {V : Type*} {H : SimpleGraph V} (hH : H.IsChordal)
    (v : V) :
    ({ Adj := fun a b ↦ H.Adj a b ∨ (a ≠ b ∧ H.Adj v a ∧ H.Adj v b)
       symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
         fun ⟨hne, ha, hb⟩ ↦ Or.inr ⟨hne.symm, hb, ha⟩⟩
       loopless := ⟨fun _ h ↦ h.elim (H.loopless.irrefl _) fun h' ↦ h'.1 rfl⟩ } :
      SimpleGraph V).IsChordal := by
  classical
  let H' : SimpleGraph V :=
    { Adj := fun a b ↦ H.Adj a b ∨ (a ≠ b ∧ H.Adj v a ∧ H.Adj v b)
      symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
        fun ⟨hne, ha, hb⟩ ↦ Or.inr ⟨hne.symm, hb, ha⟩⟩
      loopless := ⟨fun _ h ↦ h.elim (H.loopless.irrefl _) fun h' ↦ h'.1 rfl⟩ }
  change H'.IsChordal
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun f ↦ ?_⟩
  have h1m : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hadj_H : ∀ w, H'.Adj v w → H.Adj v w := fun w hw ↦
    hw.elim id fun ⟨_, hvv, _⟩ ↦ absurd hvv (H.loopless.irrefl v)
  have hv_not_range : v ∉ Set.range f := by
    rintro ⟨i, hi⟩
    have hp_adj : (cycleGraph m).Adj i (i - 1) := by
      have h := (TauCeti.cycleGraph_adj_add_one (by omega) (i - 1)).symm
      rwa [sub_add_cancel] at h
    have hn_adj : (cycleGraph m).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one (by omega) i
    have hp_mem : H.Adj v (f (i - 1)) := hadj_H _ (hi ▸ f.map_adj_iff.mpr hp_adj)
    have hn_mem : H.Adj v (f (i + 1)) := hadj_H _ (hi ▸ f.map_adj_iff.mpr hn_adj)
    exact not_cycleGraph_adj_pred_succ hm i
      (f.map_adj_iff.mp (Or.inr ⟨f.injective.ne (cycleGraph_pred_ne_succ hm i), hp_mem, hn_mem⟩))
  let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ H.Adj v (f i)
  have hAcl : (cycleGraph m).IsClique (A : Set (Fin m)) := fun i hi j hj hij ↦
    f.map_adj_iff.mp (Or.inr ⟨f.injective.ne hij,
      (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩)
  rcases (cycleGraph_isClique_iff_of_four_le hm A).mp hAcl with hA0 | ⟨x, hAx⟩ | ⟨x, hAx⟩
  · have hfH : cycleGraph m ↪g H :=
      { toEmbedding := f.toEmbedding
        map_rel_iff' := fun {a b} ↦ by
          refine ⟨fun h ↦ f.map_adj_iff.mp (Or.inl h), fun hcg ↦ ?_⟩
          rcases f.map_adj_iff.mpr hcg with hH' | ⟨_, ha, _⟩
          · exact hH'
          · exfalso
            have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
            rw [hA0] at haA; exact Finset.notMem_empty a haA }
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hH m hm).false hfH
  · have hfH : cycleGraph m ↪g H :=
      { toEmbedding := f.toEmbedding
        map_rel_iff' := fun {a b} ↦ by
          refine ⟨fun h ↦ f.map_adj_iff.mp (Or.inl h), fun hcg ↦ ?_⟩
          rcases f.map_adj_iff.mpr hcg with hH' | ⟨hab, ha, hb⟩
          · exact hH'
          · exfalso
            have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
            have hbA : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
            rw [hAx, Finset.mem_singleton] at haA hbA
            exact hab (congrArg f (haA.trans hbA.symm)) }
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hH m hm).false hfH
  · let f₁ : cycleGraph m ↪g H' := f.comp (cycleGraphRotateIso m (x + 1)).toEmbedding
    have hv_not_f1 : v ∉ Set.range f₁ := by
      rintro ⟨i, hi⟩; exact hv_not_range ⟨i + (x + 1), hi⟩
    have hmemA_f1 : ∀ i : Fin m, H.Adj v (f₁ i) ↔ i = ⟨0, by omega⟩ ∨ i = ⟨m - 1, by omega⟩ := by
      intro i
      change H.Adj v (f (i + (x + 1))) ↔ _
      have hiA : H.Adj v (f (i + (x + 1))) ↔ i + (x + 1) ∈ A := by simp [A]
      rw [hiA, hAx, Finset.mem_insert, Finset.mem_singleton]
      have h0eq : (i + (x + 1) = x + 1) ↔ i = ⟨0, by omega⟩ := by
        constructor
        · intro h; apply Fin.ext
          have := add_right_cancel (h.trans (zero_add (x + 1)).symm); simpa using this
        · intro h; subst h; simp
      have h1eq : (i + (x + 1) = x) ↔ i = ⟨m - 1, by omega⟩ := by
        have hm1 : (⟨m - 1, by omega⟩ : Fin m) + 1 = 0 := by
          apply Fin.ext; rw [Fin.val_add, h1m]; simp [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        constructor
        · intro h
          have h' : i + 1 + x = 0 + x := by
            calc i + 1 + x = i + (x + 1) := by abel
              _ = x := h
              _ = 0 + x := (zero_add x).symm
          have hi1 : i + 1 = 0 := add_right_cancel h'
          calc i = (i + 1) - 1 := (add_sub_cancel_right i 1).symm
            _ = 0 - 1 := by rw [hi1]
            _ = ⟨m - 1, by omega⟩ := by rw [← hm1, add_sub_cancel_right]
        · intro h; subst h
          calc (⟨m - 1, by omega⟩ : Fin m) + (x + 1)
              = (⟨m - 1, by omega⟩ + 1) + x := by abel
            _ = x := by rw [hm1, zero_add]
      rw [h0eq, h1eq, or_comm]
    by_cases h0_last : H.Adj (f₁ ⟨0, by omega⟩) (f₁ ⟨m - 1, by omega⟩)
    · have hfH : cycleGraph m ↪g H :=
        { toEmbedding := f₁.toEmbedding
          map_rel_iff' := fun {a b} ↦ by
            refine ⟨fun h ↦ f₁.map_adj_iff.mp (Or.inl h), fun hcg ↦ ?_⟩
            rcases f₁.map_adj_iff.mpr hcg with hH' | ⟨hab, ha, hb⟩
            · exact hH'
            · rw [hmemA_f1] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact absurd rfl hab
              · exact h0_last
              · exact h0_last.symm
              · exact absurd rfl hab }
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hH m hm).false hfH
    · let g : Fin (m + 1) → V := fun k ↦ if hk : k.val < m then f₁ ⟨k.val, hk⟩ else v
      have hg_inj : Function.Injective g := fun a b hab ↦ by
        dsimp only [g] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (f₁.injective hab))
        · exact absurd ⟨⟨a.val, ha⟩, hab⟩ hv_not_f1
        · exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ hv_not_f1
        · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      have hlast_iff : ∀ {x y : Fin (m + 1)} (hx : x.val < m), ¬ y.val < m →
          (H.Adj (f₁ ⟨x.val, hx⟩) v ↔ (cycleGraph (m + 1)).Adj x y) := by
        intro x y hx hy
        have hym : y.val = m := by have := y.isLt; omega
        rw [adj_comm, hmemA_f1, cycleGraph_adj']
        have heq_sub : (x.val = 0 ∨ x.val = m - 1) ↔
            ((x - y).val = 1 ∨ (y - x).val = 1) := by
          have hyx_val : (y - x).val = m - x.val := by
            rw [Fin.sub_val_of_le (Fin.le_def.mpr (by rw [hym]; exact Nat.le_of_lt hx)), hym]
          have hxy_val : (x - y).val = x.val + 1 := by
            rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)), hym]; omega
          rw [hyx_val, hxy_val]; omega
        rw [← heq_sub, Fin.ext_iff, Fin.ext_iff]
      have hlt_iff : ∀ {x y : Fin (m + 1)} (hx : x.val < m) (hy : y.val < m),
          ((cycleGraph (m + 1)).Adj x y ↔
            (cycleGraph m).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ ∧
              ¬ ((x.val = 0 ∧ y.val = m - 1) ∨ (x.val = m - 1 ∧ y.val = 0))) := by
        intro x y hx hy
        have step (a b : Fin (m + 1)) (ha : a.val < m) (hb : b.val < m) :
            ((a - b).val = 1 ↔ a.val = b.val + 1) := by
          have ha' := a.isLt; have hb' := b.isLt
          rcases lt_or_ge a.val b.val with hlt | hge
          · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]
            omega
          · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)]; omega
        have step' (a b : Fin m) :
            ((a - b).val = 1 ↔ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = m - 1)) := by
          have ha' := a.isLt; have hb' := b.isLt
          rcases lt_or_ge a.val b.val with hlt | hge
          · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]
            omega
          · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)]
            omega
        rw [cycleGraph_adj', cycleGraph_adj', step x y hx hy, step y x hy hx,
          step' ⟨x.val, hx⟩ ⟨y.val, hy⟩, step' ⟨y.val, hy⟩ ⟨x.val, hx⟩]
        dsimp only
        omega
      have hg : cycleGraph (m + 1) ↪g H :=
        { toFun := g
          inj' := hg_inj
          map_rel_iff' := fun {a b} ↦ by
            change H.Adj (g a) (g b) ↔ (cycleGraph (m + 1)).Adj a b
            dsimp only [g]
            split_ifs with ha hb hb
            · rw [hlt_iff ha hb]
              constructor
              · intro hadj
                refine ⟨f₁.map_adj_iff.mp (Or.inl hadj), ?_⟩
                rintro (⟨ha0, hbm⟩ | ⟨ham, hb0⟩)
                · have ha' : (⟨a.val, ha⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext ha0
                  have hb' : (⟨b.val, hb⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hbm
                  rw [ha', hb'] at hadj; exact h0_last hadj
                · have ha' : (⟨a.val, ha⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext ham
                  have hb' : (⟨b.val, hb⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hb0
                  rw [ha', hb'] at hadj; exact h0_last hadj.symm
              · rintro ⟨hcg, hnot⟩
                rcases f₁.map_adj_iff.mpr hcg with hH | ⟨hne, haA, hbA⟩
                · exact hH
                · rw [hmemA_f1] at haA hbA
                  rcases haA with ha0 | ham <;> rcases hbA with hb0 | hbm
                  · exact absurd (congrArg f₁ (ha0.trans hb0.symm)) hne
                  · exact absurd (Or.inl ⟨congrArg Fin.val ha0, congrArg Fin.val hbm⟩) hnot
                  · exact absurd (Or.inr ⟨congrArg Fin.val ham, congrArg Fin.val hb0⟩) hnot
                  · exact absurd (congrArg f₁ (ham.trans hbm.symm)) hne
            · exact hlast_iff ha hb
            · rw [adj_comm, (cycleGraph (m + 1)).adj_comm]; exact hlast_iff hb ha
            · have heq : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
              subst heq; simp }
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hH (m + 1) (by omega)).false hg

private def cycleGraphFour_embedding_of_square {V : Type*} {H : SimpleGraph V}
    {a b c d : V} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) (hnac : ¬ H.Adj a c) (hnbd : ¬ H.Adj b d) :
    cycleGraph 4 ↪g H where
  toFun := ![a, b, c, d]
  inj' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
    all_goals first
      | exact absurd hij hab.ne
      | exact absurd hij.symm hab.ne
      | exact absurd hij hac
      | exact absurd hij.symm hac
      | exact absurd hij hda.ne.symm
      | exact absurd hij.symm hda.ne.symm
      | exact absurd hij hbc.ne
      | exact absurd hij.symm hbc.ne
      | exact absurd hij hbd
      | exact absurd hij.symm hbd
      | exact absurd hij hcd.ne
      | exact absurd hij.symm hcd.ne
  map_rel_iff' := fun {i j} ↦ by
    have hnca : ¬ H.Adj c a := fun h ↦ hnac h.symm
    have hndb : ¬ H.Adj d b := fun h ↦ hnbd h.symm
    change H.Adj (![a, b, c, d] i) (![a, b, c, d] j) ↔ (cycleGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first
      | exact iff_of_true hab (by decide)
      | exact iff_of_true hab.symm (by decide)
      | exact iff_of_true hbc (by decide)
      | exact iff_of_true hbc.symm (by decide)
      | exact iff_of_true hcd (by decide)
      | exact iff_of_true hcd.symm (by decide)
      | exact iff_of_true hda (by decide)
      | exact iff_of_true hda.symm (by decide)
      | exact iff_of_false hnac (by decide)
      | exact iff_of_false hnca (by decide)
      | exact iff_of_false hnbd (by decide)
      | exact iff_of_false hndb (by decide)
      | exact iff_of_false (H.loopless.irrefl _) (by decide)

private lemma exists_deleteEdge_isChordal_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {H G : SimpleGraph V}, Fintype.card V = n →
      H.IsChordal → G.IsChordal → H < G →
      ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v ∧ (G.deleteEdges {s(u, v)}).IsChordal := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ H G hn hH hG hHG
    classical
    obtain ⟨a₀, b₀, hGab₀, hHab₀⟩ : ∃ a b : V, G.Adj a b ∧ ¬ H.Adj a b := by
      by_contra! hall
      exact hHG.ne (le_antisymm hHG.le fun a b hab ↦ hall a b hab)
    have : Nonempty V := ⟨a₀⟩
    by_cases htop : G = ⊤
    · refine ⟨a₀, b₀, hGab₀, hHab₀, hG.deleteEdges_isChordal_of_clique_commonNeighbors hGab₀ ?_⟩
      subst htop; exact IsClique.top _
    · obtain ⟨v, hv⟩ := hG.exists_isSimplicial
      by_cases hex : ∃ x ∈ G.neighborSet v, ¬ H.Adj v x
      · obtain ⟨x, hxG, hxH⟩ := hex
        refine ⟨v, x, hxG, hxH, hG.deleteEdges_isChordal_of_clique_commonNeighbors hxG ?_⟩
        exact hv.subset Set.inter_subset_left
      · push Not at hex
        let H' : SimpleGraph V :=
          { Adj := fun a b ↦ H.Adj a b ∨ (a ≠ b ∧ H.Adj v a ∧ H.Adj v b)
            symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
              fun ⟨hne, ha, hb⟩ ↦ Or.inr ⟨hne.symm, hb, ha⟩⟩
            loopless := ⟨fun _ h ↦ h.elim (H.loopless.irrefl _) fun h' ↦ h'.1 rfl⟩ }
        have hH_le_H' : H ≤ H' := fun _ _ h ↦ Or.inl h
        have hH'_le_G : H' ≤ G := fun a b h ↦ h.elim (fun h1 ↦ hHG.le h1)
          fun ⟨hab, ha, hb⟩ ↦ hv (hHG.le ha) (hHG.le hb) hab
        have hH'_chordal : H'.IsChordal := isChordal_sup_neighborSet hH v
        by_cases hH'_eq : H' = G
        · have hH_lt_H' : H < H' := hH'_eq.symm ▸ hHG
          obtain ⟨x, y, hH'xy, hHxy⟩ : ∃ x y : V, H'.Adj x y ∧ ¬ H.Adj x y := by
            by_contra! hall
            exact hH_lt_H'.ne (le_antisymm hH_le_H' fun a b hab ↦ hall a b hab)
          obtain ⟨hxy_ne, hvx, hvy⟩ := hH'xy.resolve_left hHxy
          have hGxy : G.Adj x y := hH'_le_G hH'xy
          refine ⟨x, y, hGxy, hHxy, ?_⟩
          by_contra hnot
          have hnot_cl : ¬ G.IsClique (G.neighborSet x ∩ G.neighborSet y) := fun hcl ↦
            hnot (hG.deleteEdges_isChordal_of_clique_commonNeighbors hGxy hcl)
          rw [isClique_iff, Set.Pairwise] at hnot_cl
          push Not at hnot_cl
          obtain ⟨a, ha, b, hb, hab_ne, hnadj⟩ := hnot_cl
          have hcl_vN : G.IsClique (insert v (G.neighborSet v)) := by
            rw [isClique_insert]; exact ⟨hv, fun _ hw _ ↦ hw⟩
          have hnot_both : ¬ (a ∈ insert v (G.neighborSet v) ∧ b ∈ insert v (G.neighborSet v)) :=
            fun ⟨ha', hb'⟩ ↦ hnadj (hcl_vN ha' hb' hab_ne)
          have exists_out : ∃ z : V, z ∈ G.neighborSet x ∩ G.neighborSet y ∧
              z ≠ v ∧ ¬ G.Adj v z := by
            by_cases ha' : a ∈ insert v (G.neighborSet v)
            · exact ⟨b, hb, by simpa [Set.mem_insert_iff, mem_neighborSet, not_or] using
                fun h ↦ hnot_both ⟨ha', h⟩⟩
            · exact ⟨a, ha, by simpa [Set.mem_insert_iff, mem_neighborSet, not_or] using ha'⟩
          obtain ⟨z, ⟨hzx, hzy⟩, hzv, hnvz⟩ := exists_out
          have hHxz : H.Adj x z := by
            have hH'xz : H'.Adj x z := hH'_eq ▸ hzx
            exact hH'xz.resolve_right fun ⟨_, _, hvz⟩ ↦ hnvz (hHG.le hvz)
          have hHyz : H.Adj y z := by
            have hH'yz : H'.Adj y z := hH'_eq ▸ hzy
            exact hH'yz.resolve_right fun ⟨_, _, hvz⟩ ↦ hnvz (hHG.le hvz)
          have hnzv : ¬ H.Adj v z := fun h ↦ hnvz (hHG.le h)
          exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hH 4 le_rfl).false
            (cycleGraphFour_embedding_of_square hvx hHxz hHyz.symm hvy.symm hzv.symm hxy_ne
              hnzv hHxy)
        · have hH'_lt_G : H' < G := lt_of_le_of_ne hH'_le_G hH'_eq
          let U : Set V := {v}ᶜ
          have hcardU : Fintype.card U < n := by
            rw [← hn]
            exact Fintype.card_lt_of_injective_of_notMem (b := v) (Subtype.val : U → V)
              Subtype.coe_injective (by simp [U])
          have hU_lt : H'.induce U < G.induce U := by
            refine lt_of_le_of_ne (fun a b hab ↦ hH'_le_G hab) fun heq ↦ hH'_eq ?_
            ext a b
            refine ⟨fun h ↦ hH'_le_G h, fun hGab ↦ ?_⟩
            by_cases hav : a = v
            · subst hav; exact Or.inl (hex b hGab)
            · by_cases hbv : b = v
              · subst hbv; exact Or.inl (hex a hGab.symm).symm
              · have hadjU : (G.induce U).Adj ⟨a, hav⟩ ⟨b, hbv⟩ := hGab
                rw [← heq] at hadjU
                exact hadjU
          obtain ⟨x, y, hGxy, hH'xy, hdelU⟩ := ih (Fintype.card U) hcardU rfl
            (hH'_chordal.induce U) (hG.induce U) hU_lt
          have hHxy : ¬ H.Adj x.1 y.1 := fun h ↦ hH'xy (hH_le_H' h)
          have hnot_both_N : ¬ (G.Adj v x.1 ∧ G.Adj v y.1) := fun ⟨hvx, hvy⟩ ↦
            hH'xy (Or.inr ⟨Subtype.coe_ne_coe.mpr hGxy.ne, hex x.1 hvx, hex y.1 hvy⟩)
          refine ⟨x.1, y.1, hGxy, hHxy, ?_⟩
          rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
          intro m hm
          have : NeZero m := ⟨by omega⟩
          refine ⟨fun f ↦ ?_⟩
          by_cases hv_range : v ∈ Set.range f
          · obtain ⟨i, hi⟩ := hv_range
            have hp_adj : (cycleGraph m).Adj i (i - 1) := by
              have h := (TauCeti.cycleGraph_adj_add_one (by omega) (i - 1)).symm
              rwa [sub_add_cancel] at h
            have hn_adj : (cycleGraph m).Adj i (i + 1) :=
              TauCeti.cycleGraph_adj_add_one (by omega) i
            have hpG : G.Adj v (f (i - 1)) :=
              deleteEdges_le {s(x.1, y.1)} (hi ▸ f.map_adj_iff.mpr hp_adj)
            have hnG : G.Adj v (f (i + 1)) :=
              deleteEdges_le {s(x.1, y.1)} (hi ▸ f.map_adj_iff.mpr hn_adj)
            have hpnG : G.Adj (f (i - 1)) (f (i + 1)) :=
              hv hpG hnG (f.injective.ne (cycleGraph_pred_ne_succ hm i))
            have hne_s : s(f (i - 1), f (i + 1)) ≠ s(x.1, y.1) := by
              intro hs
              rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hnot_both_N ⟨h1 ▸ hpG, h2 ▸ hnG⟩
              · exact hnot_both_N ⟨h2 ▸ hnG, h1 ▸ hpG⟩
            exact not_cycleGraph_adj_pred_succ hm i
              (f.map_adj_iff.mp (deleteEdges_adj.mpr ⟨hpnG, hne_s⟩))
          · have hfU : ∀ k : Fin m, f k ∈ U := fun k hkv ↦ hv_range ⟨k, hkv⟩
            let embU : cycleGraph m ↪g (G.induce U).deleteEdges {s(x, y)} :=
              { toFun := fun k ↦ ⟨f k, hfU k⟩
                inj' := fun a b hab ↦ f.injective (congrArg Subtype.val hab)
                map_rel_iff' := fun {a b} ↦ by
                  change ((G.induce U).deleteEdges {s(x, y)}).Adj ⟨f a, hfU a⟩ ⟨f b, hfU b⟩ ↔
                    (cycleGraph m).Adj a b
                  rw [deleteEdges_adj, induce_adj, Set.mem_singleton_iff, Sym2.eq_iff]
                  simp only [Subtype.ext_iff]
                  rw [← f.map_adj_iff, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] }
            exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hdelU m hm).false embU

/-- **Culbertson–Guralnik–Stiller (CDGS) Chordal Edge-Erasure Theorem**: if `H < G` are chordal
simple graphs on a finite vertex type `V`, then there exists an edge `s(u, v)` of `G` absent from
`H` such that `G.deleteEdges {s(u, v)}` remains chordal. -/
theorem IsChordal.exists_deleteEdge_isChordal_of_lt {V : Type*} [Finite V]
    {H G : SimpleGraph V} (hH : H.IsChordal) (hG : G.IsChordal) (hHG : H < G) :
    ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v ∧ (G.deleteEdges {s(u, v)}).IsChordal := by
  let _ := Fintype.ofFinite V
  exact exists_deleteEdge_isChordal_aux (Fintype.card V) rfl hH hG hHG

end ChordalEdgeErasure

/-! ### 3. Concrete chordal-shelling graph witnesses -/

section Witnesses

/-- Positive witness on `Fin 4`: `diamondGraph.complementFacetComplex` is shellable of
dimension `1` (from `SimpleGraph.isChordal_diamondGraph` and Dochtermann's lemma). -/
theorem isShellable_complementFacetComplex_diamond :
    diamondGraph.complementFacetComplex.IsShellable 1 :=
  (isChordal_iff_isShellable_complementFacetComplex (by decide)).mp isChordal_diamondGraph

/-- Negative witness on `Fin 4`: `(cycleGraph 4).complementFacetComplex` is not shellable of
dimension `1`. -/
theorem not_isShellable_complementFacetComplex_cycleGraph_four :
    ¬ (cycleGraph 4).complementFacetComplex.IsShellable 1 :=
  fun h ↦ not_isChordal_cycleGraph_four
    ((isChordal_iff_isShellable_complementFacetComplex (by decide)).mpr h)

end Witnesses

end SimpleGraph

namespace PreAbstractSimplicialComplex

/-- Any pure `d`-dimensional simplicial precomplex on `V` with `Fintype.card V = d + 3` is the
complement-facet complex of the graph whose edges are pairs `{u, v}` whose complement
`univ \ {u, v}` is missing from `K`. -/
theorem exists_complementFacetComplex_of_isPure_of_card_eq_add_three {V : Type*} [Fintype V]
    [DecidableEq V] {K : PreAbstractSimplicialComplex V} {d : ℕ}
    (hcard : Fintype.card V = d + 3) (hK : K.IsPure d) :
    ∃ G : SimpleGraph V,
      (∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (Finset.univ \ {u, v}) ∉ K) ∧
      K = G.complementFacetComplex := by
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ (Finset.univ \ {u, v}) ∉ K
      symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  refine ⟨G, fun _ _ ↦ Iff.rfl, SetLike.ext fun σ ↦ ?_⟩
  rw [SimpleGraph.mem_complementFacetComplex_iff]
  constructor
  · intro hσ
    obtain ⟨τ, hτK, hστ, hτcard⟩ := hK.exists_coface hσ
    have hdiff_card : (Finset.univ \ τ).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hτcard]
      omega
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hdiff_card
    have hτ_eq : (Finset.univ.erase u).erase v = τ := by
      calc (Finset.univ.erase u).erase v
          = Finset.univ \ {u, v} := by
            ext x; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
        _ = Finset.univ \ (Finset.univ \ τ) := by rw [huv_eq]
        _ = τ := Finset.sdiff_sdiff_eq_self (Finset.subset_univ τ)
    have hnadj : ¬ G.Adj u v := by
      dsimp only [G]
      push Not
      intro _
      rwa [← huv_eq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ τ)]
    exact ⟨(K.isRelLowerSet_faces hσ).1, u, v, huv, hnadj, hστ.trans hτ_eq.symm.le⟩
  · rintro ⟨hσne, u, v, huv, hnadj, hsub⟩
    have hmem : Finset.univ \ {u, v} ∈ K := by
      dsimp only [G] at hnadj
      push Not at hnadj
      exact hnadj huv
    have hsub' : σ ⊆ Finset.univ \ {u, v} := by
      intro x hx
      have hxer := hsub hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hxer
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or]
      exact ⟨hxer.2, hxer.1⟩
    exact (K.isRelLowerSet_faces hmem).2 hsub' hσne

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Any pure `d`-dimensional abstract simplicial complex `K` on `V` with `Fintype.card V = d + 3`
equals `G.complementFacetComplex` where `G.Adj u v ↔ u ≠ v ∧ (Finset.univ \ {u, v}) ∉ K`. -/
theorem isPure_complementFacetComplex_of_card_le_add_three {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {d : ℕ}
    (hcard : Fintype.card V = d + 3) (hK : K.toPreAbstractSimplicialComplex.IsPure d) :
    ∃ G : SimpleGraph V,
      (∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (Finset.univ \ {u, v}) ∉ K) ∧
      K.toPreAbstractSimplicialComplex = G.complementFacetComplex :=
  PreAbstractSimplicialComplex.exists_complementFacetComplex_of_isPure_of_card_eq_add_three
    hcard hK

end AbstractSimplicialComplex
