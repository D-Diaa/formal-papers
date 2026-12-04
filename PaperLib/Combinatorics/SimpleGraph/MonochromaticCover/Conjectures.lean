module

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import PaperLib.Combinatorics.SimpleGraph.MonochromaticCover.Basic

/-!
# Weakly Partite Hypergraphs, the Ryser–Gyárfás Equivalence, and Monochromatic Cover Conjectures

This module develops weakly `r`-partite hypergraphs, proves the vertex-padding equivalence between
`Hypergraph.RyserConjectureFor` on `r`-uniform `r`-partite hypergraphs and the general transversal
bound `τ(H) ≤ (r - 1) * ν(H)` on weakly `r`-partite hypergraphs with nonempty hyperedges, states
Gyárfás's monochromatic tree cover conjecture (`PaperLib.SimpleGraph.GyarfasTreeCoverConjectureFor`,
`PaperLib.SimpleGraph.GyarfasTreeCoverConjecture`) and proves Gyárfás's bidirectional equivalence
with Ryser's conjecture
(`PaperLib.SimpleGraph.ryserConjectureFor_iff_gyarfasTreeCoverConjectureFor`,
`PaperLib.SimpleGraph.ryserConjecture_iff_gyarfasTreeCoverConjecture`), deduces the unconditional
`2`-color case (`PaperLib.SimpleGraph.gyarfasTreeCoverConjectureFor_two`) and `1`-color sharpness
refutation, and formulates the equipartite diameter-two cover conjecture
(`PaperLib.SimpleGraph.CompleteEquipartiteTwoDiamCoverConjecture`) together with the boundary
evaluations `D_2^2(K_2) = 0`
(`PaperLib.SimpleGraph.diameterCoverNumber_completeEquipartiteGraph_one_two`), `D_2^2(K_{2,2}) = 1`
(`PaperLib.SimpleGraph.diameterCoverNumber_completeEquipartiteGraph_two_two`), and the general
lower bound `2 ≤ D_2^2(K_{2,...,2})` for `3 ≤ k`.

## Main definitions

- `PaperLib.Hypergraph.IsWeaklyPartite`: weakly `r`-partite hypergraphs (`|e ∩ P_i| ≤ 1`).
- `PaperLib.Hypergraph.emptyEdgeHypergraphFinOne`: single-empty-edge sharpness hypergraph on
  `Fin 1`.
- `PaperLib.SimpleGraph.GyarfasTreeCoverConjectureFor`,
  `PaperLib.SimpleGraph.GyarfasTreeCoverConjecture`: Gyárfás's monochromatic tree cover conjecture.
- `PaperLib.SimpleGraph.CompleteEquipartiteTwoDiamCoverConjecture`: equipartite diameter-two cover
  conjecture of English, McCourt, Mattes, and Phillips.

## Main results

- **Weakly `r`-partite hypergraphs and Ryser vertex-padding equivalence**:
  - `PaperLib.Hypergraph.isWeaklyPartite_def`, `PaperLib.Hypergraph.isWeaklyPartite_iff`,
    `PaperLib.Hypergraph.isWeaklyPartite_iff_exists_coloring`,
    `PaperLib.Hypergraph.IsPartite.isWeaklyPartite`,
    `PaperLib.Hypergraph.IsWeaklyPartite.induce`,
    `PaperLib.Hypergraph.IsWeaklyPartite.deleteVertices`,
    `PaperLib.Hypergraph.Iso.isWeaklyPartite_iff`.
  - `PaperLib.Hypergraph.ryserConjectureFor_iff_forall_isWeaklyPartite`,
    `PaperLib.Hypergraph.ryserConjecture_iff_forall_isWeaklyPartite`,
    `PaperLib.Hypergraph.RyserConjectureFor.vertexCoverNum_le_of_isWeaklyPartite`,
    `PaperLib.Hypergraph.isWeaklyPartite_vertexCoverNum_le_matchingNum_of_two`,
    `PaperLib.Hypergraph.emptyEdgeHypergraphFinOne_vertexSet`,
    `PaperLib.Hypergraph.emptyEdgeHypergraphFinOne_edgeSet`,
    `PaperLib.Hypergraph.isWeaklyPartite_emptyEdgeHypergraphFinOne`,
    `PaperLib.Hypergraph.vertexCoverNum_emptyEdgeHypergraphFinOne`,
    `PaperLib.Hypergraph.matchingNum_emptyEdgeHypergraphFinOne`,
    `PaperLib.Hypergraph.not_ryserConjectureFor_zero`.
- **Gyárfás's monochromatic tree cover conjecture and Ryser–Gyárfás equivalence**:
  - `PaperLib.SimpleGraph.gyarfasTreeCoverConjectureFor_def`,
    `PaperLib.SimpleGraph.gyarfasTreeCoverConjectureFor_iff_fin`,
    `PaperLib.SimpleGraph.gyarfasTreeCoverConjectureFor_iff`,
    `PaperLib.SimpleGraph.GyarfasTreeCoverConjectureFor.treeCoverNumber_le`,
    `PaperLib.SimpleGraph.gyarfasTreeCoverConjecture_def`,
    `PaperLib.SimpleGraph.gyarfasTreeCoverConjecture_iff_fin`,
    `PaperLib.SimpleGraph.gyarfasTreeCoverConjecture_iff`.
  - `PaperLib.SimpleGraph.ryserConjectureFor_iff_gyarfasTreeCoverConjectureFor`,
    `PaperLib.SimpleGraph.ryserConjecture_iff_gyarfasTreeCoverConjecture`,
    `PaperLib.SimpleGraph.gyarfasTreeCoverConjectureFor_two`,
    `PaperLib.SimpleGraph.treeCoverNumber_two_le_indepNum`,
    `PaperLib.SimpleGraph.not_gyarfasTreeCoverConjectureFor_one`.
- **Equipartite diameter-two cover conjecture and boundary bounds**:
  - `PaperLib.SimpleGraph.completeEquipartiteTwoDiamCoverConjecture_def`,
    `PaperLib.SimpleGraph.completeEquipartiteTwoDiamCoverConjecture_iff`,
    `PaperLib.SimpleGraph.diameterCoverNumber_completeEquipartiteGraph_one_two`,
    `PaperLib.SimpleGraph.diameterCoverNumber_completeEquipartiteGraph_two_two`,
    `PaperLib.SimpleGraph.two_le_diameterCoverNumber_completeEquipartiteGraph_two`.

## References

- R. Aharoni, *Ryser's conjecture for tripartite 3-graphs*, Combinatorica 21 (2001), 1–4,
  doi:10.1007/s004930170001.
- A. Bretto, *Hypergraph Theory*, Springer, 2013, doi:10.1007/978-3-319-00080-0.
- S. English, G. McCourt, C. Mattes, and M. Phillips, *Low diameter monochromatic covers of
  complete multipartite graphs*, J. Combin. 15 (2024), no. 2, 139–157,
  doi:10.4310/joc.2024.v15.n2.a1.
- P. Erdős, A. Gyárfás, and L. Pyber, *Vertex coverings by monochromatic cycles and trees*,
  J. Combin. Theory Ser. B 51 (1991), no. 1, 90–95, doi:10.1016/0095-8956(91)90007-7.
- Y. Li and Q. Lin, *Elementary Methods of Graph Ramsey Theory*, Springer, 2022,
  doi:10.1007/978-3-031-12762-5.
- T. Mansour, C. Song, and R. Yuster, *A comment on Ryser's conjecture for intersecting
  hypergraphs*, Graphs Combin. 25 (2009), no. 1, 101–109, doi:10.1007/s00373-008-0821-9.
-/

public section

open scoped Finset

namespace PaperLib.Hypergraph

open _root_.Hypergraph

/-! ### Weakly `r`-partite hypergraphs and Ryser's vertex-padding equivalence -/

section WeaklyPartite

variable {U V : Type*}

/-- A hypergraph `H` is *weakly `r`-partite* if `V(H)` admits a partition into `r` pairwise
disjoint parts `P 0, …, P (r - 1)` such that no hyperedge `e ∈ E(H)` contains two or more vertices
from any single part `P i` (equivalently, `(e ∩ P i).Subsingleton` for every `e ∈ E(H)` and
`i : Fin r`). Unlike `Hypergraph.IsPartite`, hyperedges are not required to meet every part. -/
@[expose]
def IsWeaklyPartite (H : Hypergraph V) (r : ℕ) : Prop :=
  ∃ P : Fin r → Set V,
    Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = V(H) ∧
      ∀ e ∈ E(H), ∀ i : Fin r, (e ∩ P i).Subsingleton

lemma isWeaklyPartite_def (H : Hypergraph V) (r : ℕ) :
    IsWeaklyPartite H r =
      ∃ P : Fin r → Set V,
        Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = V(H) ∧
          ∀ e ∈ E(H), ∀ i : Fin r, (e ∩ P i).Subsingleton := rfl

@[grind =]
lemma isWeaklyPartite_iff {H : Hypergraph V} {r : ℕ} :
    IsWeaklyPartite H r ↔
      ∃ P : Fin r → Set V,
        Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = V(H) ∧
          ∀ e ∈ E(H), ∀ i : Fin r, (e ∩ P i).Subsingleton := Iff.rfl

/-- Coloring characterization of `PaperLib.Hypergraph.IsWeaklyPartite`: `H` is weakly `r`-partite
if and only if there exists a vertex coloring `c : V(H) → Fin r` whose restriction to
`{x : V(H) | (x : V) ∈ e}` is injective for every hyperedge `e ∈ E(H)`. -/
theorem isWeaklyPartite_iff_exists_coloring {H : Hypergraph V} {r : ℕ} :
    IsWeaklyPartite H r ↔
      ∃ c : V(H) → Fin r,
        ∀ e ∈ E(H), Set.InjOn c {x : V(H) | (x : V) ∈ e} := by
  constructor
  · rintro ⟨P, _hdisj, hunion, hedges⟩
    choose c hc using fun v : V(H) ↦ Set.mem_iUnion.mp (by rw [hunion]; exact v.2)
    refine ⟨c, fun e he x hx y hy hxy ↦ Subtype.ext ?_⟩
    exact hedges e he (c x) ⟨hx, hc x⟩ ⟨hy, hxy ▸ hc y⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ {x : V | ∃ hx : x ∈ V(H), c ⟨x, hx⟩ = i}, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨_, hci⟩ ⟨_, hcj⟩
      exact hij (hci.symm.trans hcj)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨c ⟨x, hx⟩, hx, rfl⟩⟩
    · rintro e he i x ⟨hxe, hxV, hcx⟩ y ⟨hye, hyV, hcy⟩
      exact congrArg Subtype.val (hc e he hxe hye (hcx.trans hcy.symm))

/-- Every `r`-partite `r`-uniform hypergraph (`Hypergraph.IsPartite`) is weakly `r`-partite. -/
theorem IsPartite.isWeaklyPartite {H : Hypergraph V} {r : ℕ} (hp : H.IsPartite r) :
    IsWeaklyPartite H r := by
  rw [isPartite_def] at hp
  rcases hp with ⟨P, hdisj, hunion, hedges⟩
  refine ⟨P, hdisj, hunion, fun e he i x hx y hy ↦ ?_⟩
  obtain ⟨v, _, hvuniq⟩ := hedges e he i
  exact (hvuniq x hx).trans (hvuniq y hy).symm

/-- Vertex-induced subhypergraphs of weakly `r`-partite hypergraphs are weakly `r`-partite. -/
theorem IsWeaklyPartite.induce {H : Hypergraph V} {r : ℕ} (hw : IsWeaklyPartite H r) (X : Set V) :
    IsWeaklyPartite (H.induce X) r := by
  rcases hw with ⟨P, hdisj, hunion, hedges⟩
  refine ⟨fun i ↦ P i ∩ X,
    fun _ _ hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left, ?_,
    fun e he i ↦ ?_⟩
  · rw [← Set.iUnion_inter, hunion, induce_vertexSet]
  · rw [mem_induce_edgeSet_iff] at he
    exact (hedges e he.1 i).anti fun x hx ↦ ⟨hx.1, hx.2.1⟩

/-- Vertex deletion preserves weak `r`-partiteness. -/
theorem IsWeaklyPartite.deleteVertices {H : Hypergraph V} {r : ℕ} (hw : IsWeaklyPartite H r)
    (S : Set V) : IsWeaklyPartite (H.deleteVertices S) r :=
  hw.induce Sᶜ

private theorem iso_isWeaklyPartite_mp {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (ψ : X.Iso Y) {r : ℕ} (hw : IsWeaklyPartite X r) : IsWeaklyPartite Y r := by
  rw [isWeaklyPartite_iff_exists_coloring] at hw ⊢
  obtain ⟨c, hc⟩ := hw
  refine ⟨c ∘ ψ.toEquiv.symm, fun f hf x hx y hy hxy ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := ψ.map_edgeSet ▸ hf
  have hxe : (ψ.toEquiv.symm x : A) ∈ e := by
    rw [← val_mem_mapSet_iff ψ.toEquiv (ψ.toEquiv.symm x)]; simpa using hx
  have hye : (ψ.toEquiv.symm y : A) ∈ e := by
    rw [← val_mem_mapSet_iff ψ.toEquiv (ψ.toEquiv.symm y)]; simpa using hy
  exact ψ.toEquiv.symm.injective (hc e he hxe hye hxy)

/-- Weak `r`-partiteness is invariant under hypergraph isomorphism. -/
theorem Iso.isWeaklyPartite_iff {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H) {r : ℕ} :
    IsWeaklyPartite G r ↔ IsWeaklyPartite H r :=
  ⟨iso_isWeaklyPartite_mp φ, iso_isWeaklyPartite_mp φ.symm⟩

private def paddedEdge (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) (e : E(H)) :
    Set (V ⊕ (E(H) × Fin r)) :=
  (Sum.inl '' e.1) ∪ {x | ∃ i : Fin r, e.1 ∩ P i = ∅ ∧ x = Sum.inr (e, i)}

private def paddedHypergraph (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) :
    Hypergraph (V ⊕ (E(H) × Fin r)) where
  vertexSet := (Sum.inl '' V(H)) ∪ (Sum.inr '' Set.univ)
  edgeSet := Set.range (paddedEdge H P)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, rfl⟩ x (⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩)
    · exact Or.inl ⟨v, H.mem_vertexSet_of_mem_edgeSet e.2 hv, rfl⟩
    · exact Or.inr ⟨(e, i), Set.mem_univ _, rfl⟩

private lemma paddedHypergraph_finite [Finite V] (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) :
    V(paddedHypergraph H P).Finite := by
  have : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).to_subtype
  exact ((Set.toFinite V(H)).image Sum.inl).union ((Set.toFinite Set.univ).image Sum.inr)

@[simp]
private lemma inl_mem_paddedEdge_iff {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V} {e : E(H)}
    {v : V} : Sum.inl v ∈ paddedEdge H P e ↔ v ∈ e.1 := by
  simp [paddedEdge]

@[simp]
private lemma inr_mem_paddedEdge_iff {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V} {e e' : E(H)}
    {i : Fin r} : Sum.inr (e', i) ∈ paddedEdge H P e ↔ e' = e ∧ e.1 ∩ P i = ∅ := by
  simp only [paddedEdge, Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
    Set.mem_ofPred_eq, Sum.inr.injEq, Prod.mk.injEq, false_or]
  exact ⟨fun ⟨_k, hk, he, hi⟩ ↦ ⟨he, hi ▸ hk⟩, fun ⟨he, hk⟩ ↦ ⟨i, hk, he, rfl⟩⟩

private lemma paddedEdge_injective (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) :
    Function.Injective (paddedEdge H P) := fun _ _ heq ↦
  Subtype.ext <| Set.ext fun v ↦ by simpa using Set.ext_iff.mp heq (Sum.inl v)

private lemma paddedEdge_inter_nonempty_iff (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V)
    (e₁ e₂ : E(H)) (hne : e₁ ≠ e₂) :
    (paddedEdge H P e₁ ∩ paddedEdge H P e₂).Nonempty ↔ (e₁.1 ∩ e₂.1).Nonempty := by
  refine ⟨?_, fun ⟨v, hv₁, hv₂⟩ ↦ ⟨Sum.inl v, by simp [hv₁], by simp [hv₂]⟩⟩
  rintro ⟨v | ⟨e, i⟩, hx₁, hx₂⟩
  · exact ⟨v, inl_mem_paddedEdge_iff.mp hx₁, inl_mem_paddedEdge_iff.mp hx₂⟩
  · exact absurd ((inr_mem_paddedEdge_iff.mp hx₁).1.symm.trans (inr_mem_paddedEdge_iff.mp hx₂).1)
      hne

private lemma paddedHypergraph_isPartite {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hdisj : Pairwise (Function.onFun Disjoint P)) (hunion : (⋃ i, P i) = V(H))
    (hedges : ∀ e ∈ E(H), ∀ i : Fin r, (e ∩ P i).Subsingleton) :
    (paddedHypergraph H P).IsPartite r := by
  rw [isPartite_def]
  let P' : Fin r → Set (V ⊕ (E(H) × Fin r)) :=
    fun i ↦ (Sum.inl '' P i) ∪ (Sum.inr '' {p : E(H) × Fin r | p.2 = i})
  have hP'_inl : ∀ {i : Fin r} {v : V}, Sum.inl v ∈ P' i ↔ v ∈ P i := by simp [P']
  have hP'_inr : ∀ {i j : Fin r} {e : E(H)}, Sum.inr (e, j) ∈ P' i ↔ j = i := by simp [P']
  refine ⟨P', fun i j hij ↦ ?_, ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    rintro (v | ⟨e, k⟩) hi hj
    · exact Set.disjoint_left.mp (hdisj hij) (hP'_inl.mp hi) (hP'_inl.mp hj)
    · exact hij ((hP'_inr.mp hi).symm.trans (hP'_inr.mp hj))
  · ext (v | ⟨e, i⟩)
    · simp [P', paddedHypergraph, ← hunion]
    · simp only [P', paddedHypergraph, Set.mem_iUnion, Set.mem_union, Set.mem_image, reduceCtorEq,
        and_false, exists_false, Set.mem_ofPred_eq, Sum.inr.injEq, false_or, Set.mem_univ, true_and]
      exact ⟨fun _ ↦ ⟨(e, i), rfl⟩, fun _ ↦ ⟨i, (e, i), rfl, rfl⟩⟩
  · rintro _ ⟨e, rfl⟩ i
    by_cases hemp : (e.1 ∩ P i).Nonempty
    · obtain ⟨v, hve, hvP⟩ := hemp
      refine ⟨Sum.inl v, ⟨inl_mem_paddedEdge_iff.mpr hve, hP'_inl.mpr hvP⟩, ?_⟩
      rintro (w | ⟨e', j⟩) ⟨hye, hyP⟩
      · exact congrArg Sum.inl
          (hedges e.1 e.2 i ⟨inl_mem_paddedEdge_iff.mp hye, hP'_inl.mp hyP⟩ ⟨hve, hvP⟩)
      · have h0 := (hP'_inr.mp hyP) ▸ (inr_mem_paddedEdge_iff.mp hye).2
        exact absurd ⟨v, hve, hvP⟩ (Set.not_nonempty_iff_eq_empty.mpr h0)
    · have h0 : e.1 ∩ P i = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
      refine ⟨Sum.inr (e, i), ⟨inr_mem_paddedEdge_iff.mpr ⟨rfl, h0⟩, hP'_inr.mpr rfl⟩, ?_⟩
      rintro (w | ⟨e', j⟩) ⟨hye, hyP⟩
      · exact absurd ⟨w, inl_mem_paddedEdge_iff.mp hye, hP'_inl.mp hyP⟩ hemp
      · rw [(inr_mem_paddedEdge_iff.mp hye).1, hP'_inr.mp hyP]

private lemma paddedHypergraph_matchingNum_le (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V) :
    (paddedHypergraph H P).matchingNum ≤ H.matchingNum := by
  rw [matchingNum_def]
  refine sSup_le ?_
  rintro _ ⟨M', hM', rfl⟩
  let S : Set E(H) := paddedEdge H P ⁻¹' M'
  have hsurj : paddedEdge H P '' S = M' := by
    ext f
    refine ⟨fun ⟨_, he, hf⟩ ↦ hf ▸ he, fun hf ↦ ?_⟩
    obtain ⟨e, rfl⟩ := hM'.1 hf
    exact ⟨e, hf, rfl⟩
  let M : Set (Set V) := Subtype.val '' S
  have hM : H.IsMatching M := by
    refine ⟨fun _ ⟨e, _, he⟩ ↦ he ▸ e.2, ?_⟩
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    have he_ne : e₁ ≠ e₂ := fun h ↦ hne (congrArg Subtype.val h)
    have hdisj' := hM'.2 he₁ he₂ (fun h ↦ he_ne (paddedEdge_injective H P h))
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty] at hdisj' ⊢
    rwa [← paddedEdge_inter_nonempty_iff H P e₁ e₂ he_ne]
  have hcard : M'.encard = M.encard := by
    rw [← hsurj, (paddedEdge_injective H P).encard_image, Subtype.val_injective.encard_image]
  exact hcard ▸ hM.encard_le_matchingNum

private lemma vertexCoverNum_le_paddedHypergraph (H : Hypergraph V) {r : ℕ} (P : Fin r → Set V)
    (hne : H.HasNonemptyEdges) :
    H.vertexCoverNum ≤ (paddedHypergraph H P).vertexCoverNum := by
  rw [vertexCoverNum_def]
  refine le_sInf ?_
  rintro _ ⟨T', hT', rfl⟩
  choose pick hpick using fun e : E(H) ↦ hne e.1 e.2
  let f : V ⊕ (E(H) × Fin r) → V := fun | .inl v => v | .inr (e, _) => pick e
  have hcov : H.IsVertexCover (f '' T') := by
    rw [isVertexCover_iff]
    intro e he
    obtain ⟨v | ⟨e', j⟩, hxe, hxT'⟩ := hT' (paddedEdge H P ⟨e, he⟩) ⟨⟨e, he⟩, rfl⟩
    · exact ⟨v, inl_mem_paddedEdge_iff.mp hxe, Sum.inl v, hxT', rfl⟩
    · obtain ⟨rfl, -⟩ := inr_mem_paddedEdge_iff.mp hxe
      exact ⟨pick ⟨e, he⟩, hpick ⟨e, he⟩, Sum.inr (⟨e, he⟩, j), hxT', rfl⟩
  exact hcov.vertexCoverNum_le_encard.trans (Set.encard_image_le f T')

/-- The single-empty-hyperedge hypergraph on `Fin 1`, witnessing the necessity of
`Hypergraph.HasNonemptyEdges` in the weak-partite Ryser formulation (`τ = ⊤` while `ν = 1`). -/
@[expose]
def emptyEdgeHypergraphFinOne : Hypergraph (Fin 1) where
  vertexSet := Set.univ
  edgeSet := {∅}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp]
lemma emptyEdgeHypergraphFinOne_vertexSet :
    V(emptyEdgeHypergraphFinOne) = Set.univ := rfl

@[simp]
lemma emptyEdgeHypergraphFinOne_edgeSet :
    E(emptyEdgeHypergraphFinOne) = {∅} := rfl

/-- `emptyEdgeHypergraphFinOne` is weakly `r`-partite for every `1 ≤ r`. -/
theorem isWeaklyPartite_emptyEdgeHypergraphFinOne {r : ℕ} (hr : 1 ≤ r) :
    IsWeaklyPartite emptyEdgeHypergraphFinOne r := by
  rw [isWeaklyPartite_iff_exists_coloring]
  exact ⟨fun _ ↦ ⟨0, hr⟩,
    fun _ he _ hx ↦ False.elim (by rw [show _ = ∅ from he] at hx; exact hx)⟩

private lemma vertexCoverNum_eq_top_of_empty_mem {W : Type*} {H : Hypergraph W} (h0 : ∅ ∈ E(H)) :
    H.vertexCoverNum = ⊤ := by
  rw [vertexCoverNum_def]
  have hemp : (Set.encard '' {T : Set W | H.IsVertexCover T}) = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    exact fun T hT _ ↦ let ⟨_, hve, _⟩ := hT ∅ h0; hve
  rw [hemp, sInf_empty]

/-- `emptyEdgeHypergraphFinOne` has extended vertex-cover number `⊤` because no vertex set meets
`∅`. -/
@[simp]
theorem vertexCoverNum_emptyEdgeHypergraphFinOne :
    emptyEdgeHypergraphFinOne.vertexCoverNum = ⊤ :=
  vertexCoverNum_eq_top_of_empty_mem rfl

/-- `emptyEdgeHypergraphFinOne` has extended matching number `1` via the singleton matching
`{∅}`. -/
@[simp]
theorem matchingNum_emptyEdgeHypergraphFinOne :
    emptyEdgeHypergraphFinOne.matchingNum = 1 := by
  refine le_antisymm (sSup_le fun _ ⟨M, hM, hm⟩ ↦ hm ▸ (Set.encard_le_encard hM.1).trans (by simp))
    ?_
  have hM : emptyEdgeHypergraphFinOne.IsMatching {∅} :=
    ⟨Set.singleton_subset_iff.mpr rfl, Set.pairwise_singleton _ _⟩
  simpa using hM.encard_le_matchingNum

/-- Sharpness at `r = 0`: `RyserConjectureFor 0` is false, witnessed by the `0`-partite hypergraph
on `Fin 0` with empty vertex set and single empty hyperedge `{∅}`. -/
theorem not_ryserConjectureFor_zero : ¬ RyserConjectureFor 0 := by
  intro h
  let H₀ : Hypergraph (Fin 0) :=
    ⟨∅, {∅}, fun _ he ↦ by rw [show _ = ∅ from he]⟩
  have hp₀ : H₀.IsPartite 0 := ⟨Fin.elim0, fun i ↦ i.elim0, by simp [H₀], fun _ _ i ↦ i.elim0⟩
  have hle := h 0 H₀ hp₀
  rw [vertexCoverNum_eq_top_of_empty_mem (H := H₀) rfl,
    show (((0 - 1 : ℕ) : ℕ∞) * H₀.matchingNum) = 0 by simp] at hle
  exact absurd (nonpos_iff_eq_zero.mp hle) (by decide)

/-- **Vertex-padding equivalence for Ryser's Conjecture.** For every `1 ≤ r`, `RyserConjectureFor r`
(formulated for finite `r`-uniform `r`-partite hypergraphs) holds if and only if every finite
weakly `r`-partite hypergraph `H` with nonempty hyperedges satisfies
`H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum`. -/
theorem ryserConjectureFor_iff_forall_isWeaklyPartite {r : ℕ} (hr : 1 ≤ r) :
    RyserConjectureFor r ↔
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.HasNonemptyEdges → IsWeaklyPartite H r →
          H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum := by
  constructor
  · intro hryser n H hne ⟨P, hdisj, hunion, hedges⟩
    have hp' : (paddedHypergraph H P).IsPartite r :=
      paddedHypergraph_isPartite hdisj hunion hedges
    have hfin' : V(paddedHypergraph H P).Finite := paddedHypergraph_finite H P
    calc
      H.vertexCoverNum ≤ (paddedHypergraph H P).vertexCoverNum :=
        vertexCoverNum_le_paddedHypergraph H P hne
      _ ≤ ((r - 1 : ℕ) : ℕ∞) * (paddedHypergraph H P).matchingNum :=
        hryser.vertexCoverNum_le hfin' hp'
      _ ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum := by
        gcongr; exact paddedHypergraph_matchingNum_le H P
  · exact fun hweak n H hp ↦ hweak n H (hp.hasNonemptyEdges hr) (IsPartite.isWeaklyPartite hp)

/-- Universe-polymorphic elimination of `RyserConjectureFor` on weakly `r`-partite hypergraphs with
finite vertex set and nonempty hyperedges. -/
theorem RyserConjectureFor.vertexCoverNum_le_of_isWeaklyPartite.{u} {r : ℕ} (hr : 1 ≤ r)
    (h : RyserConjectureFor r) {W : Type u} {H : Hypergraph W}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) (hw : IsWeaklyPartite H r) :
    H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum := by
  let φ := H.transportToUnivIso hV.equivFin
  have hne' : (H.transportToUniv hV.equivFin).HasNonemptyEdges := by
    rw [hasNonemptyEdges_def]
    intro f hf
    obtain ⟨e, he, rfl⟩ := hf
    obtain ⟨v, hve⟩ := hne e he
    let v' : V(H) := ⟨v, H.mem_vertexSet_of_mem_edgeSet he hve⟩
    exact Set.Nonempty.image hV.equivFin ⟨v', hve⟩
  have h' := (ryserConjectureFor_iff_forall_isWeaklyPartite hr).mp h _
    (H.transportToUniv hV.equivFin) hne' ((Iso.isWeaklyPartite_iff φ).mp hw)
  rwa [← φ.vertexCoverNum_eq, ← φ.matchingNum_eq] at h'

/-- Global equivalence between `Hypergraph.RyserConjecture` (`2 ≤ r`) and the transversal bound on
all finite weakly `r`-partite hypergraphs with nonempty hyperedges. -/
theorem ryserConjecture_iff_forall_isWeaklyPartite :
    RyserConjecture ↔
      ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.HasNonemptyEdges → IsWeaklyPartite H r →
          H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum :=
  forall₂_congr fun _ hr ↦ ryserConjectureFor_iff_forall_isWeaklyPartite (by omega)

/-- Unconditional `r = 2` König bound for weakly `2`-partite hypergraphs with finite vertex set and
nonempty hyperedges (`τ(H) ≤ ν(H)`). -/
theorem isWeaklyPartite_vertexCoverNum_le_matchingNum_of_two {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) (hw : IsWeaklyPartite H 2) :
    H.vertexCoverNum ≤ H.matchingNum := by
  simpa using
    RyserConjectureFor.vertexCoverNum_le_of_isWeaklyPartite (by omega)
      ryserConjectureFor_two hV hne hw

end WeaklyPartite

end PaperLib.Hypergraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Gyárfás's monochromatic tree cover conjecture and Ryser–Gyárfás equivalence -/

section GyarfasConjecture

variable {V W : Type*}

/-- **Gyárfás's Monochromatic Tree Cover Conjecture for palette size `r`** (Gyárfás,
*Particiófedések és lefogóhalmazok hipergráfokban*, Tanulmányok—MTA Számítástech. Automat. Kutató
Int. Budapest 71 (1977), 62; equivalent to Henderson/Ryser 1971): for every finite simple graph `G`
and `r`-color palette, `treeCoverNumber G r ≤ ((r - 1 : ℕ) : ℕ∞) * (G.indepNum : ℕ∞)`. -/
@[expose]
def GyarfasTreeCoverConjectureFor (r : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    treeCoverNumber G r ≤ ((r - 1 : ℕ) : ℕ∞) * (G.indepNum : ℕ∞)

lemma gyarfasTreeCoverConjectureFor_def (r : ℕ) :
    GyarfasTreeCoverConjectureFor r =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        treeCoverNumber G r ≤ ((r - 1 : ℕ) : ℕ∞) * (G.indepNum : ℕ∞) := rfl

@[grind =]
lemma gyarfasTreeCoverConjectureFor_iff_fin (r : ℕ) :
    GyarfasTreeCoverConjectureFor r ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        treeCoverNumber G r ≤ ((r - 1 : ℕ) : ℕ∞) * (G.indepNum : ℕ∞) := Iff.rfl

private lemma indepNum_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  rw [← G.cliqueNum_compl, ← H.cliqueNum_compl]
  have heq : {n | ∃ s, Gᶜ.IsNClique n s} = {n | ∃ t, Hᶜ.IsNClique n t} := by
    ext n
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEquiv.toEmbedding, ⟨?_, by simp [hs.card_eq]⟩⟩,
      fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEquiv.toEmbedding, ⟨?_, by simp [ht.card_eq]⟩⟩⟩
    · rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      have hab : a ≠ b := fun h ↦ hne (congrArg e h)
      exact ⟨hne, fun hadj ↦ (hs.isClique ha hb hab).2 (e.map_adj_iff.mp hadj)⟩
    · rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      have hab : a ≠ b := fun h ↦ hne (congrArg e.symm h)
      exact ⟨hne, fun hadj ↦ (ht.isClique ha hb hab).2 (e.symm.map_adj_iff.mp hadj)⟩
  exact congrArg sSup heq

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.GyarfasTreeCoverConjectureFor`
over all finite vertex types. -/
theorem gyarfasTreeCoverConjectureFor_iff.{u} {r : ℕ} :
    GyarfasTreeCoverConjectureFor r ↔
      ∀ (X : Type u) [Fintype X] (G : SimpleGraph X),
        treeCoverNumber G r ≤ ((r - 1 : ℕ) : ℕ∞) * (G.indepNum : ℕ∞) := by
  refine ⟨fun h X _ G ↦ ?_, fun h n G ↦ ?_⟩
  · let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let G' : SimpleGraph (Fin (Fintype.card X)) := G.map e.toEmbedding
    let iso : G ≃g G' := _root_.SimpleGraph.Iso.map e G
    rw [Iso.treeCoverNumber_eq iso r, indepNum_eq_of_iso iso]
    exact h (Fintype.card X) G'
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.map e.toEmbedding
    let iso : G ≃g G' := _root_.SimpleGraph.Iso.map e G
    rw [Iso.treeCoverNumber_eq iso r, indepNum_eq_of_iso iso]
    exact h (ULift.{u} (Fin n)) G'

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.GyarfasTreeCoverConjectureFor` on any
`[Finite]` vertex type. -/
theorem GyarfasTreeCoverConjectureFor.treeCoverNumber_le.{u} {r : ℕ}
    (h : GyarfasTreeCoverConjectureFor r) {X : Type u} [Finite X] (G : SimpleGraph X) :
    treeCoverNumber G r ≤ ((r - 1 : ℕ) : ℕ∞) * (G.indepNum : ℕ∞) := by
  have := Fintype.ofFinite X
  exact gyarfasTreeCoverConjectureFor_iff.{u}.mp h X G

/-- **Gyárfás's Monochromatic Tree Cover Conjecture** (Gyárfás 1977): for every `r ≥ 2`, every
finite simple graph `G` satisfies `treeCoverNumber G r ≤ (r - 1) * G.indepNum`. -/
@[expose]
def GyarfasTreeCoverConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → GyarfasTreeCoverConjectureFor r

lemma gyarfasTreeCoverConjecture_def :
    GyarfasTreeCoverConjecture = ∀ r : ℕ, 2 ≤ r → GyarfasTreeCoverConjectureFor r := rfl

@[grind =]
lemma gyarfasTreeCoverConjecture_iff_fin :
    GyarfasTreeCoverConjecture ↔ ∀ r : ℕ, 2 ≤ r → GyarfasTreeCoverConjectureFor r := Iff.rfl

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.GyarfasTreeCoverConjecture`. -/
theorem gyarfasTreeCoverConjecture_iff.{u} :
    GyarfasTreeCoverConjecture ↔
      ∀ r : ℕ, 2 ≤ r → ∀ (X : Type u) [Fintype X] (G : SimpleGraph X),
        treeCoverNumber G r ≤ ((r - 1 : ℕ) : ℕ∞) * (G.indepNum : ℕ∞) :=
  forall₂_congr fun _ _ ↦ gyarfasTreeCoverConjectureFor_iff.{u}

end GyarfasConjecture

section RyserGyarfasEquivalence

private def compEdge {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (C : G.EdgeLabeling (Fin r)) (v : V) :
    Set (Σ c : Fin r, (C.labelGraph c).ConnectedComponent) :=
  {p | p.2 = (C.labelGraph p.1).connectedComponentMk v}

private def compHypergraph {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (C : G.EdgeLabeling (Fin r)) :
    Hypergraph (Σ c : Fin r, (C.labelGraph c).ConnectedComponent) where
  vertexSet := Set.univ
  edgeSet := Set.range (compEdge C)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma compHypergraph_isPartite {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (C : G.EdgeLabeling (Fin r)) :
    (compHypergraph C).IsPartite r := by
  rw [Hypergraph.isPartite_def]
  refine ⟨fun c ↦ {p | p.1 = c}, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro p hpi hpj
    exact hij (hpi.symm.trans hpj)
  · ext p
    exact ⟨fun _ ↦ Set.mem_univ p, fun _ ↦ Set.mem_iUnion.mpr ⟨p.1, rfl⟩⟩
  · rintro _ ⟨v, rfl⟩ c
    refine ⟨⟨c, (C.labelGraph c).connectedComponentMk v⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨c', K⟩ ⟨hK, hc'⟩
    dsimp only at hc'
    subst hc'
    dsimp only [compEdge, Set.mem_ofPred_eq] at hK
    subst hK
    rfl

private lemma compHypergraph_matchingNum_le_indepNum {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} (C : G.EdgeLabeling (Fin r)) :
    (compHypergraph C).matchingNum ≤ (G.indepNum : ℕ∞) := by
  classical
  have := Fintype.ofFinite V
  rw [Hypergraph.matchingNum_def]
  refine sSup_le ?_
  rintro _ ⟨M, hM, rfl⟩
  choose rep hrep using fun e : M ↦ hM.1 e.2
  have hinj : Function.Injective rep := by
    intro e₁ e₂ heq
    apply Subtype.ext
    rw [← hrep e₁, ← hrep e₂, heq]
  have hind : G.IsIndepSet (Set.range rep) := by
    rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hne hadj
    have he_ne : e₁.1 ≠ e₂.1 := fun h ↦ hne (congrArg rep (Subtype.ext h))
    let c : Fin r := C.get (rep e₁) (rep e₂) hadj
    have hlbl : (C.labelGraph c).Adj (rep e₁) (rep e₂) :=
      (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, rfl⟩
    have hcomp : (C.labelGraph c).connectedComponentMk (rep e₁) =
        (C.labelGraph c).connectedComponentMk (rep e₂) :=
      ConnectedComponent.connectedComponentMk_eq_of_adj hlbl
    let x : Σ i : Fin r, (C.labelGraph i).ConnectedComponent :=
      ⟨c, (C.labelGraph c).connectedComponentMk (rep e₁)⟩
    have hx₁ : x ∈ e₁.1 := by rw [← hrep e₁]; rfl
    have hx₂ : x ∈ e₂.1 := by rw [← hrep e₂]; exact hcomp
    exact Set.disjoint_left.mp (hM.2 e₁.2 e₂.2 he_ne) hx₁ hx₂
  have hMfin : Finite M := by
    have : Finite (Σ c : Fin r, (C.labelGraph c).ConnectedComponent) := inferInstance
    exact Finite.of_injective rep hinj
  let _ : Fintype M := Fintype.ofFinite M
  let S : Finset V := Finset.univ.image rep
  have hScard : S.card = Fintype.card M := Finset.card_image_of_injective _ hinj
  have hSind : G.IsIndepSet (S : Set V) := by
    simpa [S] using hind
  have hle : S.card ≤ G.indepNum := hSind.card_le_indepNum
  have hencard : M.encard = (S.card : ℕ∞) := by
    rw [hScard, ← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card]
  exact hencard ▸ Nat.cast_le.mpr hle

private lemma hasMonoConnectedCover_of_compHypergraph_isVertexCover {V : Type*} {G : SimpleGraph V}
    {r : ℕ} (C : G.EdgeLabeling (Fin r))
    {T : Set (Σ c : Fin r, (C.labelGraph c).ConnectedComponent)}
    (hTfin : T.Finite) (hT : (compHypergraph C).IsVertexCover T) :
    EdgeLabeling.HasMonoConnectedCover C hTfin.toFinset.card := by
  let _ : Fintype T := hTfin.fintype
  have hcard_eq : Fintype.card T = hTfin.toFinset.card := (Set.Finite.card_toFinset hTfin).symm
  let eT : Fin hTfin.toFinset.card ≃ T :=
    (finCongr hcard_eq.symm).trans (Fintype.equivFin T).symm
  refine ⟨hTfin.toFinset.card, le_rfl,
    fun i ↦ (toSubgraph (C.labelGraph (eT i).1.1) C.labelGraph_le).induce (eT i).1.2.supp,
    fun i ↦ (eT i).1.1, fun i ↦ ?_, Set.eq_univ_of_forall fun v ↦ ?_⟩
  · refine ⟨EdgeLabeling.isMonoSubgraphOf_induce_toSubgraph_labelGraph C _ _, ?_⟩
    rw [Subgraph.connected_iff', EdgeLabeling.coe_induce_toSubgraph_labelGraph]
    exact (eT i).1.2.connected_toSimpleGraph
  · obtain ⟨p, hpv, hpT⟩ := hT (compEdge C v) ⟨v, rfl⟩
    refine Set.mem_iUnion.mpr ⟨eT.symm ⟨p, hpT⟩, ?_⟩
    have heq : (eT (eT.symm ⟨p, hpT⟩)).1 = p :=
      congrArg Subtype.val (eT.apply_symm_apply ⟨p, hpT⟩)
    change v ∈ (eT (eT.symm ⟨p, hpT⟩)).1.2.supp
    rw [heq, ConnectedComponent.mem_supp_iff]
    exact hpv.symm

private lemma gyarfas_of_ryser {r : ℕ} (hr : 1 ≤ r) (hryser : Hypergraph.RyserConjectureFor r) :
    GyarfasTreeCoverConjectureFor r := by
  intro n G
  let k : ℕ := (r - 1) * G.indepNum
  have hcast : ((r - 1 : ℕ) : ℕ∞) * (G.indepNum : ℕ∞) = (k : ℕ∞) := by
    simp [k, Nat.cast_mul]
  rw [hcast, treeCoverNumber_le_natCast_iff]
  intro C
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact EdgeLabeling.hasMonoConnectedCover_of_isEmpty C k
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Finite (Σ c : Fin r, (C.labelGraph c).ConnectedComponent) := inferInstance
    have hVfin : (compHypergraph C).vertexSet.Finite := Set.toFinite _
    have hp : (compHypergraph C).IsPartite r := compHypergraph_isPartite C
    have hvc_le : (compHypergraph C).vertexCoverNum ≤ (k : ℕ∞) := by
      calc
        (compHypergraph C).vertexCoverNum ≤
            ((r - 1 : ℕ) : ℕ∞) * (compHypergraph C).matchingNum :=
          hryser.vertexCoverNum_le hVfin hp
        _ ≤ ((r - 1 : ℕ) : ℕ∞) * (G.indepNum : ℕ∞) := by
          gcongr; exact compHypergraph_matchingNum_le_indepNum C
        _ = (k : ℕ∞) := hcast
    have hcov_univ : (compHypergraph C).IsVertexCover Set.univ :=
      (compHypergraph C).isVertexCover_vertexSet_iff_hasNonemptyEdges.mpr (hp.hasNonemptyEdges hr)
    have himg_ne :
        (Set.encard '' {T | (compHypergraph C).IsVertexCover T}).Nonempty :=
      ⟨(Set.univ : Set _).encard, Set.univ, hcov_univ, rfl⟩
    obtain ⟨T, hT, hTcard⟩ := csInf_mem himg_ne
    have hTfin : T.Finite := Set.toFinite T
    have hcard_le : hTfin.toFinset.card ≤ k := by
      have hencard : (hTfin.toFinset.card : ℕ∞) ≤ (k : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hTcard,
          ← Hypergraph.vertexCoverNum_def]
        exact hvc_le
      exact Nat.cast_le.mp hencard
    exact (hasMonoConnectedCover_of_compHypergraph_isVertexCover C hTfin hT).mono hcard_le

private def edgeInterGraph {V : Type*} (H : Hypergraph V) : SimpleGraph H.edgeSet where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁.1 ∩ e₂.1).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private noncomputable def edgeInterColor {V : Type*} {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hunion : (⋃ i, P i) = H.vertexSet) (e₁ e₂ : H.edgeSet)
    (hadj : (edgeInterGraph H).Adj e₁ e₂) : Fin r := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun i ↦ (e₁.1 ∩ e₂.1 ∩ P i).Nonempty
  have hSne : S.Nonempty := by
    obtain ⟨v, hv₁, hv₂⟩ := hadj.2
    have hvV : v ∈ H.vertexSet := H.mem_vertexSet_of_mem_edgeSet e₁.2 hv₁
    obtain ⟨i, hvP⟩ := Set.mem_iUnion.mp (hunion ▸ hvV)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, v, ⟨hv₁, hv₂⟩, hvP⟩⟩
  exact S.min' hSne

private lemma edgeInterColor_mem_nonempty {V : Type*} {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hunion : (⋃ i, P i) = H.vertexSet) {e₁ e₂ : H.edgeSet}
    (hadj : (edgeInterGraph H).Adj e₁ e₂) :
    (e₁.1 ∩ e₂.1 ∩ P (edgeInterColor hunion e₁ e₂ hadj)).Nonempty := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun i ↦ (e₁.1 ∩ e₂.1 ∩ P i).Nonempty
  have hmem : edgeInterColor hunion e₁ e₂ hadj ∈ S := Finset.min'_mem S _
  exact (Finset.mem_filter.mp hmem).2

private lemma edgeInterColor_symm {V : Type*} {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hunion : (⋃ i, P i) = H.vertexSet) (e₁ e₂ : H.edgeSet)
    (hadj : (edgeInterGraph H).Adj e₁ e₂) :
    edgeInterColor hunion e₂ e₁ hadj.symm = edgeInterColor hunion e₁ e₂ hadj := by
  classical
  simp only [edgeInterColor]
  have hfilt : (Finset.univ.filter fun i : Fin r ↦ (e₂.1 ∩ e₁.1 ∩ P i).Nonempty) =
      (Finset.univ.filter fun i : Fin r ↦ (e₁.1 ∩ e₂.1 ∩ P i).Nonempty) := by
    ext i
    simp [Set.inter_comm e₂.1 e₁.1]
  congr 1

private noncomputable def edgeInterLabeling {V : Type*} {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hunion : (⋃ i, P i) = H.vertexSet) :
    (edgeInterGraph H).EdgeLabeling (Fin r) :=
  _root_.SimpleGraph.EdgeLabeling.mk (edgeInterColor hunion) (edgeInterColor_symm hunion)

private lemma indepNum_edgeInterGraph_le_matchingNum {V : Type*} [Finite V] (H : Hypergraph V) :
    ((edgeInterGraph H).indepNum : ℕ∞) ≤ H.matchingNum := by
  have : Finite H.edgeSet := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).to_subtype
  obtain ⟨S, hS⟩ := (edgeInterGraph H).exists_isNIndepSet_indepNum
  let M : Set (Set V) := Subtype.val '' (S : Set H.edgeSet)
  have hM : H.IsMatching M := by
    refine ⟨fun _ ⟨e, _, he⟩ ↦ he ▸ e.2, ?_⟩
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    have he_ne : e₁ ≠ e₂ := fun h ↦ hne (congrArg Subtype.val h)
    have hnot_adj : ¬ (edgeInterGraph H).Adj e₁ e₂ := hS.isIndepSet he₁ he₂ he_ne
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun hne' ↦ hnot_adj ⟨he_ne, hne'⟩
  have hcard : M.encard = ((edgeInterGraph H).indepNum : ℕ∞) := by
    rw [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hS.card_eq]
  exact hcard ▸ hM.encard_le_matchingNum

private lemma partRep_eq_of_mono_walk {V : Type*} {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hunion : (⋃ i, P i) = H.vertexSet)
    {partRep : H.edgeSet → Fin r → V}
    (hrep_uniq : ∀ (e : H.edgeSet) (i : Fin r) (v : V), v ∈ e.1 ∧ v ∈ P i → v = partRep e i)
    {K : (edgeInterGraph H).Subgraph} {c : Fin r}
    (hm : EdgeLabeling.IsMonoSubgraphOf (edgeInterLabeling hunion) K c)
    {x y : K.verts} (p : K.coe.Walk x y) :
    partRep x.1 c = partRep y.1 c := by
  induction p with
  | nil => rfl
  | @cons u z w huz _ ih =>
    refine Eq.trans ?_ ih
    have hadj_lbl : ((edgeInterLabeling hunion).labelGraph c).Adj u.1 z.1 := hm huz
    obtain ⟨hadj, hcol⟩ := (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u.1 z.1).mp hadj_lbl
    have hcol' : edgeInterColor hunion u.1 z.1 hadj = c := hcol
    obtain ⟨v, ⟨hvu, hvz⟩, hvP⟩ := hcol' ▸ edgeInterColor_mem_nonempty hunion hadj
    exact (hrep_uniq u.1 c v ⟨hvu, hvP⟩).symm.trans (hrep_uniq z.1 c v ⟨hvz, hvP⟩)

private lemma ryser_of_gyarfas {r : ℕ} (hgyarfas : GyarfasTreeCoverConjectureFor r) :
    Hypergraph.RyserConjectureFor r := by
  classical
  intro n H hp
  have : Finite H.edgeSet := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).to_subtype
  have htc : treeCoverNumber (edgeInterGraph H) r ≤
      ((r - 1 : ℕ) : ℕ∞) * ((edgeInterGraph H).indepNum : ℕ∞) :=
    hgyarfas.treeCoverNumber_le (edgeInterGraph H)
  let t : ℕ := (r - 1) * (edgeInterGraph H).indepNum
  have ht_eq : ((r - 1 : ℕ) : ℕ∞) * ((edgeInterGraph H).indepNum : ℕ∞) = (t : ℕ∞) := by
    simp [t, Nat.cast_mul]
  rw [Hypergraph.isPartite_def] at hp
  rcases hp with ⟨P, _, hunion, hedges⟩
  choose partRep hrep_mem hrep_uniq using fun (e : H.edgeSet) (i : Fin r) ↦ hedges e.1 e.2 i
  have hhas : EdgeLabeling.HasMonoConnectedCover (edgeInterLabeling hunion) t :=
    (treeCoverNumber_le_natCast_iff.mp (ht_eq ▸ htc)) (edgeInterLabeling hunion)
  rcases hhas with ⟨m, hm_le, K, c, hKc, hcov⟩
  choose e₀ he₀ using fun j : Fin m ↦ (hKc j).2.nonempty
  let T : Set (Fin n) := Set.range fun j : Fin m ↦ partRep (e₀ j) (c j)
  have hvc : H.IsVertexCover T := by
    rw [Hypergraph.isVertexCover_iff]
    intro e he
    let e' : H.edgeSet := ⟨e, he⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ e')
    obtain ⟨p⟩ := (hKc j).2.coe ⟨e₀ j, he₀ j⟩ ⟨e', hj⟩
    have heq := partRep_eq_of_mono_walk hunion hrep_uniq (hKc j).1 p
    refine ⟨partRep (e₀ j) (c j), ?_, j, rfl⟩
    rw [heq]
    exact (hrep_mem e' (c j)).1
  calc
    H.vertexCoverNum ≤ T.encard := hvc.vertexCoverNum_le_encard
    _ ≤ (m : ℕ∞) := by
      have : T.encard ≤ ((Finset.univ.image fun j : Fin m ↦ partRep (e₀ j) (c j)).card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact le_of_eq (by simp [T])
      exact this.trans (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp)))
    _ ≤ (t : ℕ∞) := Nat.cast_le.mpr hm_le
    _ = ((r - 1 : ℕ) : ℕ∞) * ((edgeInterGraph H).indepNum : ℕ∞) := ht_eq.symm
    _ ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum := by
      gcongr; exact indepNum_edgeInterGraph_le_matchingNum H

/-- **Gyárfás's Equivalence Theorem (palette size `r`).** For every `1 ≤ r`, Ryser's hypergraph
transversal conjecture `Hypergraph.RyserConjectureFor r` is equivalent to Gyárfás's monochromatic
tree cover conjecture `PaperLib.SimpleGraph.GyarfasTreeCoverConjectureFor r`. -/
theorem ryserConjectureFor_iff_gyarfasTreeCoverConjectureFor {r : ℕ} (hr : 1 ≤ r) :
    Hypergraph.RyserConjectureFor r ↔ GyarfasTreeCoverConjectureFor r :=
  ⟨gyarfas_of_ryser hr, ryser_of_gyarfas⟩

/-- **Gyárfás's Equivalence Theorem (global form).** `Hypergraph.RyserConjecture` holds for all
`r ≥ 2` if and only if `PaperLib.SimpleGraph.GyarfasTreeCoverConjecture` holds for all `r ≥ 2`. -/
theorem ryserConjecture_iff_gyarfasTreeCoverConjecture :
    Hypergraph.RyserConjecture ↔ GyarfasTreeCoverConjecture :=
  forall₂_congr fun _ hr ↦ ryserConjectureFor_iff_gyarfasTreeCoverConjectureFor (by omega)

/-- **Gyárfás's theorem for `2`-colored graphs (`GyarfasTreeCoverConjectureFor 2`).** Every finite
simple graph `G` satisfies `treeCoverNumber G 2 ≤ G.indepNum`, deduced from König's theorem
(`Hypergraph.ryserConjectureFor_two`) via the Ryser–Gyárfás equivalence. -/
theorem gyarfasTreeCoverConjectureFor_two : GyarfasTreeCoverConjectureFor 2 :=
  (ryserConjectureFor_iff_gyarfasTreeCoverConjectureFor (by omega)).mp
    Hypergraph.ryserConjectureFor_two

/-- Every finite simple graph `G` on `[Finite V]` satisfies
`treeCoverNumber G 2 ≤ G.indepNum`. -/
theorem treeCoverNumber_two_le_indepNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    treeCoverNumber G 2 ≤ (G.indepNum : ℕ∞) := by
  simpa using gyarfasTreeCoverConjectureFor_two.treeCoverNumber_le G

/-- Sharpness at `r = 1`: `GyarfasTreeCoverConjectureFor 1` is false, since a `1`-vertex graph has
`treeCoverNumber 1 = 1` while `(1 - 1) * indepNum = 0`. -/
theorem not_gyarfasTreeCoverConjectureFor_one : ¬ GyarfasTreeCoverConjectureFor 1 :=
  fun h ↦ Hypergraph.not_ryserConjectureFor_one
    ((ryserConjectureFor_iff_gyarfasTreeCoverConjectureFor le_rfl).mpr h)

end RyserGyarfasEquivalence

/-! ### Equipartite diameter-two cover conjecture and boundary bounds -/

section EquipartiteConjecture

/-- **Equipartite Diameter-Two Cover Conjecture** (English, Mattes, McCourt, and Phillips,
*Low Diameter Monochromatic Covers of Complete Multipartite Graphs* (2021), Conjecture 1.6): for
every `k ≥ 3`, the complete `k`-partite graph with parts of size `2` satisfies
`diameterCoverNumber (completeEquipartiteGraph k 2) 2 2 = 2`. -/
@[expose]
def CompleteEquipartiteTwoDiamCoverConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → diameterCoverNumber (completeEquipartiteGraph k 2) 2 2 = 2

lemma completeEquipartiteTwoDiamCoverConjecture_def :
    CompleteEquipartiteTwoDiamCoverConjecture =
      ∀ k : ℕ, 3 ≤ k → diameterCoverNumber (completeEquipartiteGraph k 2) 2 2 = 2 := rfl

@[grind =]
lemma completeEquipartiteTwoDiamCoverConjecture_iff :
    CompleteEquipartiteTwoDiamCoverConjecture ↔
      ∀ k : ℕ, 3 ≤ k → diameterCoverNumber (completeEquipartiteGraph k 2) 2 2 = 2 := Iff.rfl

private lemma ediam_subgraphOfAdj_le_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : (G.subgraphOfAdj huv).coe.ediam ≤ 1 := by
  have : Nonempty (G.subgraphOfAdj huv).verts := ⟨⟨u, by simp⟩⟩
  refine (connected_and_ediam_le_one_iff.mpr ?_).2
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hne : x ≠ y := fun h ↦ hxy (Subtype.ext h)
  simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  change s(u, v) = s(x, y)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

private lemma not_cover_of_two_subsingleton_sets {X : Type*} [Finite X]
    (hcard : 3 ≤ Nat.card X) {S₁ S₂ : Set X}
    (h₁ : S₁.Subsingleton) (h₂ : S₂.Subsingleton) (hcov : S₁ ∪ S₂ = Set.univ) : False := by
  have h1 : S₁.encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr h₁
  have h2 : S₂.encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr h₂
  have huniv : (Set.univ : Set X).encard ≤ 2 := by
    rw [← hcov]
    exact (Set.encard_union_le S₁ S₂).trans ((add_le_add h1 h2).trans_eq (by decide))
  rw [Set.encard_univ, ENat.card_eq_coe_natCard] at huniv
  have hle : Nat.card X ≤ 2 := Nat.cast_le.mp (show (Nat.card X : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) from huniv)
  omega

/-- Boundary evaluation at `k = 1`: `completeEquipartiteGraph 1 2` ($\overline{K_2}$) is covered
by two monochromatic singletons of diameter `0`, so
`diameterCoverNumber (completeEquipartiteGraph 1 2) 2 2 = 0`. -/
theorem diameterCoverNumber_completeEquipartiteGraph_one_two :
    diameterCoverNumber (completeEquipartiteGraph 1 2) 2 2 = 0 := by
  rw [diameterCoverNumber_eq_zero_iff]
  intro C
  rw [EdgeLabeling.hasMonoDiamCover_two_iff]
  let G := completeEquipartiteGraph 1 2
  refine ⟨G.singletonSubgraph (0, 0), G.singletonSubgraph (0, 1), 0, 0,
    EdgeLabeling.isMonoSubgraphOf_singletonSubgraph C _ _, Subgraph.singletonSubgraph_connected,
    by simp [ediam_eq_zero_of_subsingleton],
    EdgeLabeling.isMonoSubgraphOf_singletonSubgraph C _ _, Subgraph.singletonSubgraph_connected,
    by simp [ediam_eq_zero_of_subsingleton], ?_⟩
  ext ⟨i, j⟩
  fin_cases i; fin_cases j <;> simp [G]

/-- Sharpness witness for `3 ≤ k` in `CompleteEquipartiteTwoDiamCoverConjecture`: at `k = 2`,
`completeEquipartiteGraph 2 2` ($K_{2,2} \cong C_4$) is covered in every `2`-edge-labeling by two
vertex-disjoint edges of diameter `1`, so
`diameterCoverNumber (completeEquipartiteGraph 2 2) 2 2` equals `1` rather than `2`. -/
theorem diameterCoverNumber_completeEquipartiteGraph_two_two :
    diameterCoverNumber (completeEquipartiteGraph 2 2) 2 2 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [diameterCoverNumber_le_one_iff]
    intro C
    rw [EdgeLabeling.hasMonoDiamCover_two_iff]
    have he₀ : (completeEquipartiteGraph 2 2).Adj (0, 0) (1, 0) := by decide
    have he₁ : (completeEquipartiteGraph 2 2).Adj (0, 1) (1, 1) := by decide
    refine ⟨(completeEquipartiteGraph 2 2).subgraphOfAdj he₀,
      (completeEquipartiteGraph 2 2).subgraphOfAdj he₁,
      C.get (0, 0) (1, 0) he₀, C.get (0, 1) (1, 1) he₁,
      EdgeLabeling.isMonoSubgraphOf_subgraphOfAdj C he₀, Subgraph.subgraphOfAdj_connected he₀,
      ediam_subgraphOfAdj_le_one he₀,
      EdgeLabeling.isMonoSubgraphOf_subgraphOfAdj C he₁, Subgraph.subgraphOfAdj_connected he₁,
      ediam_subgraphOfAdj_le_one he₁, ?_⟩
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp
  · by_contra! hlt
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    have hd0 : d = 0 := by
      have := Nat.cast_lt.mp (show (d : ℕ∞) < ((1 : ℕ) : ℕ∞) from hd ▸ hlt); omega
    subst hd0
    obtain ⟨S₁, S₂, _, _, hS₁, hS₂, hunion, hc₁, hd₁, hc₂, hd₂⟩ :=
      EdgeLabeling.hasMonoDiamCover_two_iff_exists_set.mp
        ((diameterCoverNumber_le_natCast_iff.mp hd.symm.le) default)
    have := hS₁.to_subtype; have := hS₂.to_subtype
    have hsub₁ : Subsingleton S₁ := connected_and_ediam_le_zero_iff.mp ⟨hc₁, hd₁⟩
    have hsub₂ : Subsingleton S₂ := connected_and_ediam_le_zero_iff.mp ⟨hc₂, hd₂⟩
    exact not_cover_of_two_subsingleton_sets (by simp)
      (fun x hx y hy ↦ congrArg Subtype.val (hsub₁.elim ⟨x, hx⟩ ⟨y, hy⟩))
      (fun x hx y hy ↦ congrArg Subtype.val (hsub₂.elim ⟨x, hx⟩ ⟨y, hy⟩)) hunion

private def partZeroOneColoring (k : ℕ) :
    (completeEquipartiteGraph k 2).EdgeLabeling (Fin 2) :=
  _root_.SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦ if u.1.val = 0 ∨ v.1.val = 0 then 0 else
      if u.1.val = 1 ∨ v.1.val = 1 then 1 else 0)
    (fun u v _ ↦ by simp [or_comm (a := v.1.val = 0), or_comm (a := v.1.val = 1)])

private lemma encard_le_k_of_clique_labelGraph_zero {k : ℕ} {S : Set (Fin k × Fin 2)}
    (hcl : ∀ u v : S, u ≠ v → (((partZeroOneColoring k).labelGraph 0).induce S).Adj u v) :
    S.encard ≤ k := by
  have hinj : Function.Injective (fun x : S ↦ x.1.1) := fun u v heq ↦ by
    by_contra hne
    exact ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u.1 v.1).mp (hcl u v hne)).1 heq
  exact (ENat.card_coe_set_eq S).symm.trans_le
    ((ENat.card_le_card_of_injective hinj).trans_eq (by simp))

private lemma encard_le_two_of_clique_labelGraph_one {k : ℕ} {S : Set (Fin k × Fin 2)}
    (hcl : ∀ u v : S, u ≠ v → (((partZeroOneColoring k).labelGraph 1).induce S).Adj u v) :
    S.encard ≤ 2 := by
  have hinj : Function.Injective (fun x : S ↦ decide (x.val.1.val = 1)) := by
    intro u v heq
    by_contra hne
    obtain ⟨hG, hcol⟩ :=
      (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u.val v.val).mp (hcl u v hne)
    have h1 : u.val.1.val = 1 ∨ v.val.1.val = 1 := by
      change (if u.val.1.val = 0 ∨ v.val.1.val = 0 then (0 : Fin 2) else
        if u.val.1.val = 1 ∨ v.val.1.val = 1 then 1 else 0) = 1 at hcol
      split_ifs at hcol with _ h1'
      · exact absurd hcol (by decide)
      · exact h1'
      · exact absurd hcol (by decide)
    have hsame : (u.val.1.val = 1) ↔ (v.val.1.val = 1) := by simpa [decide_eq_decide] using heq
    rcases h1 with hu1 | hv1
    · exact hG (Fin.ext (hu1.trans (hsame.mp hu1).symm))
    · exact hG (Fin.ext ((hsame.mpr hv1).trans hv1.symm))
  exact (ENat.card_coe_set_eq S).symm.trans_le
    ((ENat.card_le_card_of_injective hinj).trans_eq (by simp))

private lemma encard_le_k_of_clique_partZeroOneColoring {k : ℕ} (hk : 3 ≤ k)
    {S : Set (Fin k × Fin 2)} (c : Fin 2) (hS : S.Nonempty)
    (hc : (((partZeroOneColoring k).labelGraph c).induce S).Connected)
    (hd : (((partZeroOneColoring k).labelGraph c).induce S).ediam ≤ 1) :
    S.encard ≤ (k : ℕ∞) ∧ (c = 1 → S.encard ≤ 2) := by
  have := hS.to_subtype
  have hcl := connected_and_ediam_le_one_iff.mp ⟨hc, hd⟩
  fin_cases c
  · exact ⟨encard_le_k_of_clique_labelGraph_zero hcl, fun h ↦ absurd h (by decide)⟩
  · have h2 := encard_le_two_of_clique_labelGraph_one hcl
    exact ⟨h2.trans (show ((2 : ℕ) : ℕ∞) ≤ (k : ℕ∞) from Nat.cast_le.mpr (by omega)), fun _ ↦ h2⟩

private lemma not_mem_and_mem_of_clique_labelGraph_zero {k : ℕ} {S : Set (Fin k × Fin 2)}
    (hcl : ∀ u v : S, u ≠ v → (((partZeroOneColoring k).labelGraph 0).induce S).Adj u v)
    {a b : Fin k × Fin 2} (ha1 : a.1.val = 1) (hb : 2 ≤ b.1.val)
    (haS : a ∈ S) (hbS : b ∈ S) : False := by
  have hne : (⟨a, haS⟩ : S) ≠ ⟨b, hbS⟩ := fun h ↦ by
    have hab : a.1.val = b.1.val := congrArg (fun p : Fin k × Fin 2 ↦ p.1.val)
      (congrArg Subtype.val h)
    omega
  obtain ⟨_, hcol⟩ :=
    (_root_.SimpleGraph.EdgeLabeling.labelGraph_adj a b).mp (hcl ⟨a, haS⟩ ⟨b, hbS⟩ hne)
  change (if a.1.val = 0 ∨ b.1.val = 0 then (0 : Fin 2) else
    if a.1.val = 1 ∨ b.1.val = 1 then 1 else 0) = 0 at hcol
  simp [ha1] at hcol; omega

/-- Unconditional lower bound toward `CompleteEquipartiteTwoDiamCoverConjecture`: for every `3 ≤ k`,
`2 ≤ diameterCoverNumber (completeEquipartiteGraph k 2) 2 2`. -/
theorem two_le_diameterCoverNumber_completeEquipartiteGraph_two {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ diameterCoverNumber (completeEquipartiteGraph k 2) 2 2 := by
  have : Nonempty (Fin k × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  by_contra! hlt
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  have hd1 : d ≤ 1 := by
    have := Nat.cast_lt.mp (show (d : ℕ∞) < ((2 : ℕ) : ℕ∞) from hd ▸ hlt); omega
  obtain ⟨S₁, S₂, c₁, c₂, hS₁, hS₂, hunion, hc₁, hd₁', hc₂, hd₂'⟩ :=
    EdgeLabeling.hasMonoDiamCover_two_iff_exists_set.mp
      (((diameterCoverNumber_le_natCast_iff.mp hd.symm.le) (partZeroOneColoring k)).mono le_rfl hd1)
  obtain ⟨hS₁_le_k, hS₁_one⟩ := encard_le_k_of_clique_partZeroOneColoring hk c₁ hS₁ hc₁ hd₁'
  obtain ⟨hS₂_le_k, hS₂_one⟩ := encard_le_k_of_clique_partZeroOneColoring hk c₂ hS₂ hc₂ hd₂'
  have hcard_univ : (Set.univ : Set (Fin k × Fin 2)).encard = ((2 * k : ℕ) : ℕ∞) := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_comm]
  by_cases hc : c₁ = 1 ∨ c₂ = 1
  · have hsum_le : S₁.encard + S₂.encard ≤ ((k + 2 : ℕ) : ℕ∞) := by
      rcases hc with rfl | rfl
      · exact (add_le_add (hS₁_one rfl) hS₂_le_k).trans_eq (by rw [Nat.cast_add, add_comm]; rfl)
      · exact (add_le_add hS₁_le_k (hS₂_one rfl)).trans_eq (by rw [Nat.cast_add]; rfl)
    have huniv_le : ((2 * k : ℕ) : ℕ∞) ≤ ((k + 2 : ℕ) : ℕ∞) := by
      rw [← hcard_univ, ← hunion]; exact (Set.encard_union_le S₁ S₂).trans hsum_le
    have := Nat.cast_le.mp huniv_le; omega
  · push Not at hc
    have hc₁0 : c₁ = 0 := by fin_cases c₁ <;> simp_all
    have hc₂0 : c₂ = 0 := by fin_cases c₂ <;> simp_all
    subst hc₁0 hc₂0
    have := hS₁.to_subtype; have := hS₂.to_subtype
    have hcl₁ := connected_and_ediam_le_one_iff.mp ⟨hc₁, hd₁'⟩
    have hcl₂ := connected_and_ediam_le_one_iff.mp ⟨hc₂, hd₂'⟩
    let u₀ : Fin k × Fin 2 := (⟨1, by omega⟩, 0)
    let u₁ : Fin k × Fin 2 := (⟨1, by omega⟩, 1)
    let w₀ : Fin k × Fin 2 := (⟨2, by omega⟩, 0)
    have hu₀ : u₀ ∈ S₁ ∪ S₂ := hunion.symm ▸ Set.mem_univ u₀
    have hu₁ : u₁ ∈ S₁ ∪ S₂ := hunion.symm ▸ Set.mem_univ u₁
    have hw₀ : w₀ ∈ S₁ ∪ S₂ := hunion.symm ▸ Set.mem_univ w₀
    have hnot_both_u : ∀ {S : Set (Fin k × Fin 2)},
        (∀ x y : S, x ≠ y → (((partZeroOneColoring k).labelGraph 0).induce S).Adj x y) →
        u₀ ∈ S → u₁ ∈ S → False := fun {S} hcl h0 h1 ↦
      ((_root_.SimpleGraph.EdgeLabeling.labelGraph_adj u₀ u₁).mp
        (hcl ⟨u₀, h0⟩ ⟨u₁, h1⟩ (by simp [u₀, u₁]))).1 rfl
    rcases hu₀ with hu₀₁ | hu₀₂ <;> rcases hw₀ with hw₀₁ | hw₀₂
    · exact not_mem_and_mem_of_clique_labelGraph_zero hcl₁ rfl (by simp [w₀]) hu₀₁ hw₀₁
    · exact not_mem_and_mem_of_clique_labelGraph_zero hcl₂ rfl (by simp [w₀])
        (hu₁.resolve_left (hnot_both_u hcl₁ hu₀₁)) hw₀₂
    · exact not_mem_and_mem_of_clique_labelGraph_zero hcl₁ rfl (by simp [w₀])
        (hu₁.resolve_right (hnot_both_u hcl₂ hu₀₂)) hw₀₁
    · exact not_mem_and_mem_of_clique_labelGraph_zero hcl₂ rfl (by simp [w₀]) hu₀₂ hw₀₂

end EquipartiteConjecture

end PaperLib.SimpleGraph
