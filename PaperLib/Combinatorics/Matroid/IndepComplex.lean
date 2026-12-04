module

public import PaperLib.AlgebraicTopology.SimplicialComplex.VertexDecomposable
public import PaperLib.Combinatorics.Matroid.Rank

/-!
# Matroid Independence Complexes, Matroid Complexes, and Vertex Decomposability

This module develops the independence complex `Matroid.indepComplex` of a matroid `M : Matroid α`
as a `PreAbstractSimplicialComplex α`, characterizes finite matroid complexes via facet basis
exchange (`PreAbstractSimplicialComplex.IsMatroidComplex`), proves Provan–Billera vertex
decomposability and shellability of finite matroids and matroid complexes, establishes the sharp
single-basis fullness-extension characterization and unconditional vertex-decomposability theorem,
and provides concrete `Fin 4` and `Fin 5` witnesses.

## Main declarations

- **Independence complexes**: `Matroid.indepComplex`, `Matroid.indepComplex_def`,
  `Matroid.mem_indepComplex_iff`, `Matroid.indepComplex_vertices_eq`,
  `Matroid.indepComplex_eq_bot_iff_not_rankPos`, `Matroid.indepComplex_eq_bot_iff`,
  `Matroid.indepComplex_ne_bot`, `Matroid.indepComplex_isPure`,
  `Matroid.indepComplex_le_simplex_ground`, `Matroid.indepComplex_maximal_iff`,
  `Matroid.indepComplex_removeLoops`, `Matroid.indepComplex_deletion_singleton`,
  `Matroid.indepComplex_link_singleton`, `Matroid.indepComplex_mapEmbedding`,
  `Matroid.indepComplex_mapEquiv`, `Matroid.Iso.map_restrictSubtype_indepComplex`,
  `Matroid.indepComplex_restrictSubtype_map_val`.
- **Matroid complexes**: `PreAbstractSimplicialComplex.IsMatroidComplex`,
  `PreAbstractSimplicialComplex.isMatroidComplex_def`,
  `PreAbstractSimplicialComplex.isMatroidComplex_iff`,
  `PreAbstractSimplicialComplex.IsMatroidComplex.isPure`, `Matroid.isMatroidComplex_indepComplex`,
  `PreAbstractSimplicialComplex.isMatroidComplex_iff_exists_matroid`.
- **Provan–Billera vertex decomposability**: `Matroid.IsNonloop.isSheddingVertex_indepComplex`,
  `Matroid.isVertexDecomposable_indepComplex`, `Matroid.IsNonloop.isDecomposingVertex_indepComplex`,
  `Matroid.Iso.isVertexDecomposable_indepComplex_iff`,
  `PreAbstractSimplicialComplex.IsMatroidComplex.isVertexDecomposable`,
  `Matroid.isShellable_indepComplex`, `PreAbstractSimplicialComplex.IsMatroidComplex.isShellable`.
- **Single-basis extension and erratum resolution**:
  `Matroid.isMatroidComplex_sup_simplex_of_forall_delete_isBase`,
  `Matroid.isMatroidComplex_sup_simplex_iff_of_forall_delete_isBase`,
  `Matroid.not_isMatroidComplex_sup_simplex_literal_counterexample`,
  `Matroid.isVertexDecomposable_sup_simplex_of_forall_delete_isBase`.
- **Concrete witnesses**: `Matroid.isVertexDecomposable_indepComplex_unif_two_four`,
  `PreAbstractSimplicialComplex.not_isMatroidComplex_disjointTwoEdges`,
  `Matroid.schweigNonexampleMatroid`, `Matroid.schweigNonexampleMatroid_rank`,
  `Matroid.schweigNonexampleMatroid_isBase_iff`,
  `Matroid.not_isMatroidComplex_schweigNonexampleMatroid_sup_simplex`.
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Matroid Independence Complex -/

section IndepComplex

variable {α : Type*}

/-- The independence complex `M.indepComplex` of a matroid `M : Matroid α`, whose faces are the
nonempty finite independent subsets of `M`. -/
def indepComplex (M : Matroid α) : PreAbstractSimplicialComplex α where
  faces := {σ : Finset α | σ.Nonempty ∧ M.Indep (σ : Set α)}
  isRelLowerSet_faces := fun _ ⟨hσ, hI⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, hI.subset (Finset.coe_subset.mpr hτσ)⟩⟩

/-- Definitional formula for `Matroid.indepComplex`. -/
theorem indepComplex_def (M : Matroid α) :
    M.indepComplex =
      { faces := {σ : Finset α | σ.Nonempty ∧ M.Indep (σ : Set α)}
        isRelLowerSet_faces := fun _ ⟨hσ, hI⟩ ↦
          ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, hI.subset (Finset.coe_subset.mpr hτσ)⟩⟩ } := rfl

/-- Membership characterization for `M.indepComplex`: a finite set `σ` is a face iff it is
nonempty and independent in `M`. -/
@[simp, grind =]
theorem mem_indepComplex_iff {M : Matroid α} {σ : Finset α} :
    σ ∈ M.indepComplex ↔ σ.Nonempty ∧ M.Indep (σ : Set α) := Iff.rfl

/-- The active vertices of `M.indepComplex` are precisely the nonloops of `M`. -/
theorem indepComplex_vertices_eq (M : Matroid α) :
    M.indepComplex.vertices = {e | M.IsNonloop e} := by
  ext e
  rw [PreAbstractSimplicialComplex.mem_vertices, mem_indepComplex_iff]
  simp [indep_singleton]

/-- Unconditionally, `M.indepComplex` is void iff `¬ M.RankPos`. -/
theorem indepComplex_eq_bot_iff_not_rankPos (M : Matroid α) :
    M.indepComplex = ⊥ ↔ ¬ M.RankPos := by
  constructor
  · intro hbot hpos
    obtain ⟨e, he⟩ := M.exists_isNonloop
    have hmem : ({e} : Finset α) ∈ M.indepComplex :=
      mem_indepComplex_iff.mpr ⟨Finset.singleton_nonempty e, by simpa using he.indep⟩
    exact (hbot ▸ hmem).elim
  · intro hnpos
    rw [rankPos_iff, not_not] at hnpos
    refine eq_bot_iff.mpr fun σ hσ ↦ ?_
    obtain ⟨hσne, hσI⟩ := mem_indepComplex_iff.mp hσ
    obtain ⟨B, hB, hσB⟩ := hσI.exists_isBase_superset
    have hBempty : B = ∅ := (hnpos.eq_of_subset_isBase hB (empty_subset B)).symm
    exact hσne.ne_empty (Finset.coe_eq_empty.mp (subset_empty_iff.mp (hBempty ▸ hσB)))

/-- In a finite-rank matroid, `M.indepComplex` is void iff `M.rank = 0`. -/
theorem indepComplex_eq_bot_iff (M : Matroid α) [M.RankFinite] :
    M.indepComplex = ⊥ ↔ M.rank = 0 := by
  rw [indepComplex_eq_bot_iff_not_rankPos, rankPos_iff, not_not]
  refine ⟨fun h0 ↦ by rw [← h0.ncard_eq_rank, ncard_empty], fun hr ↦ ?_⟩
  obtain ⟨B, hB⟩ := M.exists_isBase
  rwa [← (ncard_eq_zero hB.finite).mp (hB.ncard_eq_rank.trans hr)]

/-- The independence complex of any positive-rank matroid is nonvoid. -/
theorem indepComplex_ne_bot (M : Matroid α) [M.RankPos] : M.indepComplex ≠ ⊥ :=
  fun h ↦ ((indepComplex_eq_bot_iff_not_rankPos M).mp h) ‹M.RankPos›

/-- For a finite-rank, positive-rank matroid `M`, `M.indepComplex` is pure of dimension
`M.rank - 1`. -/
theorem indepComplex_isPure (M : Matroid α) [M.RankFinite] [M.RankPos] :
    M.indepComplex.IsPure (M.rank - 1) := by
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  have hrpos : 1 ≤ M.rank := by
    rw [← hB₀.ncard_eq_rank]
    exact Nat.succ_le_of_lt ((ncard_pos hB₀.finite).mpr hB₀.nonempty)
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨⟨x, hx⟩, hσI⟩ := mem_indepComplex_iff.mp hσ
  obtain ⟨B, hB, hσB⟩ := hσI.exists_isBase_superset
  refine ⟨hB.finite.toFinset, mem_indepComplex_iff.mpr
      ⟨⟨x, hB.finite.mem_toFinset.mpr (hσB hx)⟩, by simpa using hB.indep⟩,
    fun z hz ↦ hB.finite.mem_toFinset.mpr (hσB hz), ?_⟩
  rw [← ncard_coe_finset, hB.finite.coe_toFinset, hB.ncard_eq_rank]
  omega

/-- When `M.E` is finite, `M.indepComplex` is a subcomplex of `simplex hfin.toFinset`. -/
theorem indepComplex_le_simplex_ground {M : Matroid α} (hfin : M.E.Finite) :
    M.indepComplex ≤ PreAbstractSimplicialComplex.simplex hfin.toFinset :=
  fun _ hσ ↦ let ⟨hσne, hσI⟩ := mem_indepComplex_iff.mp hσ
  PreAbstractSimplicialComplex.mem_simplex.mpr
    ⟨hσne, fun _ hx ↦ hfin.mem_toFinset.mpr (hσI.subset_ground hx)⟩

/-- For a finite-rank, positive-rank matroid `M`, the maximal faces of `M.indepComplex` are
precisely the bases of `M`. -/
theorem indepComplex_maximal_iff (M : Matroid α) [M.RankFinite] [M.RankPos] {F : Finset α} :
    Maximal (· ∈ M.indepComplex) F ↔ M.IsBase (F : Set α) := by
  constructor
  · rintro ⟨hFmem, hFmax⟩
    obtain ⟨B, hB, hFB⟩ := (mem_indepComplex_iff.mp hFmem).2.exists_isBase_superset
    have hBmem : hB.finite.toFinset ∈ M.indepComplex := mem_indepComplex_iff.mpr
      ⟨Finset.coe_nonempty.mp (by simpa using hB.nonempty), by simpa using hB.indep⟩
    have hFBfin : F ⊆ hB.finite.toFinset := fun _ hx ↦ hB.finite.mem_toFinset.mpr (hFB hx)
    simpa [Finset.Subset.antisymm hFBfin (hFmax hBmem hFBfin)] using hB
  · intro hF
    refine ⟨mem_indepComplex_iff.mpr ⟨Finset.coe_nonempty.mp hF.nonempty, hF.indep⟩,
      fun _ hG hFG ↦ ?_⟩
    have heq : (F : Set α) = _ :=
      hF.eq_of_subset_indep (mem_indepComplex_iff.mp hG).2 (Finset.coe_subset.mpr hFG)
    exact (Finset.coe_inj.mp heq).symm.le

/-- Removing loops does not alter the independence complex. -/
@[simp]
theorem indepComplex_removeLoops (M : Matroid α) :
    M.removeLoops.indepComplex = M.indepComplex :=
  SetLike.ext fun _ ↦ by simp [mem_indepComplex_iff, removeLoops_indep_eq]

/-- Deleting `{e}` from `M.indepComplex` computes `(M ＼ {e}).indepComplex`. -/
@[simp]
theorem indepComplex_deletion_singleton (M : Matroid α) (e : α) :
    PreAbstractSimplicialComplex.deletion M.indepComplex {e} = (M ＼ {e}).indepComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_deletion, mem_indepComplex_iff, mem_indepComplex_iff,
    deleteElem_indep_iff, Finset.singleton_subset_iff]
  tauto

/-- Taking the link of a nonloop `{e}` in `M.indepComplex` computes `(M ／ {e}).indepComplex`. -/
theorem indepComplex_link_singleton {M : Matroid α} [DecidableEq α] {e : α} (he : M.IsNonloop e) :
    PreAbstractSimplicialComplex.link M.indepComplex {e} = (M ／ {e}).indepComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_link_nonempty, mem_indepComplex_iff, mem_indepComplex_iff,
    he.contractElem_indep_iff]
  constructor
  · rintro ⟨hσne, hdis, -, hI⟩
    exact ⟨hσne, Finset.disjoint_singleton_right.mp hdis,
      by simpa [Finset.coe_union, Set.union_singleton] using hI⟩
  · rintro ⟨hσne, heσ, hI⟩
    exact ⟨hσne, Finset.disjoint_singleton_right.mpr heσ,
      Finset.insert_nonempty e σ |>.mono (by simp),
      by simpa [Finset.coe_union, Set.union_singleton] using hI⟩

/-- Pushing `M.indepComplex` forward along an embedding `f : α ↪ β` equals
`(M.mapEmbedding f).indepComplex`. -/
@[simp]
theorem indepComplex_mapEmbedding {β : Type*} [DecidableEq β] (M : Matroid α) (f : α ↪ β) :
    M.indepComplex.map f = (M.mapEmbedding f).indepComplex := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, mem_indepComplex_iff, mapEmbedding_indep_iff]
  constructor
  · rintro ⟨σ, ⟨hσne, hσI⟩, rfl⟩
    exact ⟨hσne.image f, by simpa [Finset.coe_image, preimage_image_eq _ f.injective] using hσI,
      by simp [Finset.coe_image]⟩
  · rintro ⟨hτne, hIpre, hIrange⟩
    let σ := τ.preimage f f.injective.injOn
    have hστ : σ.image f = τ := by
      ext y
      simp only [σ, Finset.mem_image, Finset.mem_preimage]
      exact ⟨fun ⟨_, hx, he⟩ ↦ he ▸ hx, fun hy ↦ let ⟨x, hx⟩ := hIrange hy; ⟨x, hx ▸ hy, hx⟩⟩
    refine ⟨σ, ⟨Finset.image_nonempty.mp (hστ ▸ hτne), ?_⟩, hστ⟩
    have hpre : (σ : Set α) = f ⁻¹' (τ : Set β) := by ext x; simp [σ]
    rwa [hpre]

/-- Pushing `M.indepComplex` forward along an equivalence `f : α ≃ β` equals
`(M.mapEquiv f).indepComplex`. -/
@[simp]
theorem indepComplex_mapEquiv {β : Type*} [DecidableEq β] (M : Matroid α) (f : α ≃ β) :
    M.indepComplex.map f = (M.mapEquiv f).indepComplex :=
  M.indepComplex_mapEmbedding f.toEmbedding

/-- A bundled matroid isomorphism `e : M.Iso N` maps `(M.restrictSubtype M.E).indepComplex` onto
`(N.restrictSubtype N.E).indepComplex`. -/
theorem Iso.map_restrictSubtype_indepComplex {β : Type*} [DecidableEq β]
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    (M.restrictSubtype M.E).indepComplex.map e.toEquiv = (N.restrictSubtype N.E).indepComplex := by
  rw [indepComplex_mapEquiv, e.mapEquiv_restrictSubtype]

/-- Pushing `(M.restrictSubtype M.E).indepComplex` along `Subtype.val` recovers `M.indepComplex`. -/
theorem indepComplex_restrictSubtype_map_val [DecidableEq α] (M : Matroid α) :
    (M.restrictSubtype M.E).indepComplex.map (↑) = M.indepComplex := by
  let emb : M.E ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  change (M.restrictSubtype M.E).indepComplex.map emb = M.indepComplex
  rw [indepComplex_mapEmbedding]
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_indepComplex_iff, mem_indepComplex_iff, mapEmbedding_indep_iff, restrictSubtype_indep_iff]
  have himg : (Subtype.val '' ((emb : M.E → α) ⁻¹' (σ : Set α)) : Set α) =
      (σ : Set α) ∩ M.E := by ext x; simp [emb, and_comm]
  have hrng : Set.range (emb : M.E → α) = M.E := Subtype.range_coe_subtype
  refine and_congr_right fun _ ↦ ⟨fun ⟨hI, hσE⟩ ↦ ?_, fun hI ↦ ?_⟩
  · rw [hrng] at hσE
    change M.Indep (Subtype.val '' ((emb : M.E → α) ⁻¹' (σ : Set α))) at hI
    rwa [himg, inter_eq_self_of_subset_left hσE] at hI
  · refine ⟨?_, by rw [hrng]; exact hI.subset_ground⟩
    change M.Indep (Subtype.val '' ((emb : M.E → α) ⁻¹' (σ : Set α)))
    rwa [himg, inter_eq_self_of_subset_left hI.subset_ground]

end IndepComplex

end Matroid

/-! ### 2. Matroid Complexes -/

namespace PreAbstractSimplicialComplex

section MatroidComplex

variable {ι : Type*}

/-- A simplicial precomplex `K` is a **matroid complex** (`K.IsMatroidComplex`) if it is
nonvoid, finite, pure of some dimension `d : ℕ`, and its maximal faces satisfy the matroid basis
exchange property. -/
def IsMatroidComplex [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) : Prop :=
  K ≠ ⊥ ∧ K.faces.Finite ∧ (∃ d : ℕ, K.IsPure d) ∧
    ∀ ⦃F G : Finset ι⦄, Maximal (· ∈ K) F → Maximal (· ∈ K) G → ∀ ⦃x : ι⦄, x ∈ F \ G →
      ∃ y ∈ G \ F, Maximal (· ∈ K) (insert y (F.erase x))

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsMatroidComplex`. -/
theorem isMatroidComplex_def [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    K.IsMatroidComplex ↔
      K ≠ ⊥ ∧ K.faces.Finite ∧ (∃ d : ℕ, K.IsPure d) ∧
        ∀ ⦃F G : Finset ι⦄, Maximal (· ∈ K) F → Maximal (· ∈ K) G → ∀ ⦃x : ι⦄, x ∈ F \ G →
          ∃ y ∈ G \ F, Maximal (· ∈ K) (insert y (F.erase x)) := by rfl

/-- Characterization of `K.IsMatroidComplex`. -/
@[simp, grind =]
theorem isMatroidComplex_iff [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} :
    K.IsMatroidComplex ↔
      K ≠ ⊥ ∧ K.faces.Finite ∧ (∃ d : ℕ, K.IsPure d) ∧
        ∀ ⦃F G : Finset ι⦄, Maximal (· ∈ K) F → Maximal (· ∈ K) G → ∀ ⦃x : ι⦄, x ∈ F \ G →
          ∃ y ∈ G \ F, Maximal (· ∈ K) (insert y (F.erase x)) := by rfl

/-- Every matroid complex is nonvoid. -/
theorem IsMatroidComplex.ne_bot [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsMatroidComplex) : K ≠ ⊥ := hK.1

/-- Every matroid complex has finitely many faces. -/
theorem IsMatroidComplex.finite_faces [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsMatroidComplex) : K.faces.Finite := hK.2.1

/-- Every matroid complex is pure of some dimension `d : ℕ`. -/
theorem IsMatroidComplex.isPure [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsMatroidComplex) : ∃ d : ℕ, K.IsPure d := hK.2.2.1

/-- Maximal faces of a matroid complex satisfy the basis-exchange property. -/
theorem IsMatroidComplex.exchange [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsMatroidComplex) {F G : Finset ι} (hF : Maximal (· ∈ K) F)
    (hG : Maximal (· ∈ K) G) {x : ι} (hx : x ∈ F \ G) :
    ∃ y ∈ G \ F, Maximal (· ∈ K) (insert y (F.erase x)) := hK.2.2.2 hF hG hx

/-- A matroid complex is pure of dimension `F.card - 1` for any maximal face `F`. -/
theorem IsMatroidComplex.isPure_of_maximal [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsMatroidComplex) {F : Finset ι} (hF : Maximal (· ∈ K) F) :
    K.IsPure (F.card - 1) := by
  obtain ⟨d, hd⟩ := hK.isPure
  have hcard := hd.card_eq_of_maximal hF
  have hpos := Finset.card_pos.mpr (K.isRelLowerSet_faces hF.prop).1
  rwa [show F.card - 1 = d by omega]

end MatroidComplex

end PreAbstractSimplicialComplex

namespace Matroid

variable {α : Type*}

/-- The independence complex of any finite positive-rank matroid is a matroid complex. -/
theorem isMatroidComplex_indepComplex [DecidableEq α] (M : Matroid α) [M.Finite] [M.RankPos] :
    M.indepComplex.IsMatroidComplex := by
  refine PreAbstractSimplicialComplex.isMatroidComplex_iff.mpr
    ⟨indepComplex_ne_bot M,
      (PreAbstractSimplicialComplex.finite_faces_simplex M.ground_finite.toFinset).subset
        (indepComplex_le_simplex_ground M.ground_finite),
      ⟨M.rank - 1, indepComplex_isPure M⟩, ?_⟩
  intro F G hF hG x hx
  obtain ⟨y, hy, hB'⟩ := ((indepComplex_maximal_iff M).mp hF).exchange
    ((indepComplex_maximal_iff M).mp hG) (by simpa using hx)
  exact ⟨y, by simpa using hy,
    (indepComplex_maximal_iff M).mpr (by simpa [Finset.coe_insert, Finset.coe_erase] using hB')⟩

end Matroid

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-- A precomplex `K` is a matroid complex iff it is the independence complex of some finite
positive-rank matroid on `ι` (constructed via `Matroid.ofBase`). -/
theorem isMatroidComplex_iff_exists_matroid [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} :
    K.IsMatroidComplex ↔ ∃ M : Matroid ι, M.Finite ∧ M.RankPos ∧ K = M.indepComplex := by
  constructor
  · intro hK
    have hKfin : K.faces.Finite := hK.finite_faces
    obtain ⟨σ₀, hσ₀, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hK.ne_bot)
    obtain ⟨F₀, -, hF₀max⟩ := hKfin.exists_le_maximal hσ₀
    obtain ⟨d, hd⟩ := hK.isPure
    let IsB : Set ι → Prop := fun B ↦ ∃ F : Finset ι, Maximal (· ∈ K) F ∧ (F : Set ι) = B
    let M : Matroid ι := Matroid.ofBase
      (E := K.vertices) (IsBase := IsB) (exists_isBase := ⟨(F₀ : Set ι), F₀, hF₀max, rfl⟩)
      (isBase_exchange := by
        rintro B₁ B₂ ⟨F₁, hF₁, rfl⟩ ⟨F₂, hF₂, rfl⟩ x hx
        obtain ⟨y, hy, hF'⟩ := hK.exchange hF₁ hF₂ (by simpa using hx)
        exact ⟨y, by simpa using hy, insert y (F₁.erase x), hF',
          by simp [Finset.coe_insert, Finset.coe_erase]⟩)
      (maximality := fun X _ ↦ Matroid.existsMaximalSubsetProperty_of_bdd
        ⟨d + 1, by
          rintro Y ⟨B, ⟨F, hF, rfl⟩, hYB⟩
          calc Y.encard ≤ (F : Set ι).encard := encard_mono hYB
            _ = (F.card : ℕ∞) := by simp
            _ = ((d + 1 : ℕ) : ℕ∞) := congrArg Nat.cast (hd.card_eq_of_maximal hF)⟩ X)
      (subset_ground := fun _ ⟨_, hF, hFeq⟩ _ hx ↦
        mem_vertices_of_mem hF.prop (Finset.mem_coe.mp (hFeq ▸ hx)))
    refine ⟨M, ⟨isFinite_iff_faces_finite.mpr hKfin⟩,
      ⟨fun ⟨F, hF, hFe⟩ ↦ (K.isRelLowerSet_faces hF.prop).1.ne_empty (Finset.coe_eq_empty.mp hFe)⟩,
      SetLike.ext fun σ ↦ ?_⟩
    rw [Matroid.mem_indepComplex_iff]
    exact ⟨fun hσ ↦ let ⟨F, hσF, hFmax⟩ := hKfin.exists_le_maximal hσ
        ⟨(K.isRelLowerSet_faces hσ).1, (F : Set ι), ⟨F, hFmax, rfl⟩, Finset.coe_subset.mpr hσF⟩,
      fun ⟨hσne, _, ⟨F, hFmax, rfl⟩, hσF⟩ ↦
        (K.isRelLowerSet_faces hFmax.prop).2 (Finset.coe_subset.mp hσF) hσne⟩
  · rintro ⟨M, hMfin, hMrp, rfl⟩
    exact M.isMatroidComplex_indepComplex

end PreAbstractSimplicialComplex

/-! ### 3. Provan–Billera Vertex Decomposability -/

namespace Matroid

variable {α : Type*}

/-- In any finite-rank matroid `M`, every nonloop `e` that is not a coloop is a shedding vertex
of `M.indepComplex`. -/
theorem IsNonloop.isSheddingVertex_indepComplex {M : Matroid α} [M.RankFinite] {e : α}
    (he : M.IsNonloop e) (hcol : ¬ M.IsColoop e) :
    M.indepComplex.IsSheddingVertex e := by
  have : M.RankPos := he.rankPos
  rw [PreAbstractSimplicialComplex.isSheddingVertex_iff, indepComplex_deletion_singleton]
  have heV : e ∈ M.indepComplex.vertices := by rw [indepComplex_vertices_eq]; exact he
  obtain ⟨B₀, hB₀, heB₀⟩ : ∃ B₀ : Set α, M.IsBase B₀ ∧ e ∉ B₀ := by
    simpa [isColoop_iff_forall_mem_isBase] using hcol
  have hB₀del : (M ＼ {e}).IsBase B₀ := by
    rw [delete_isBase_iff]
    exact hB₀.indep.isBasis_of_subset_of_subset_closure
      (subset_sdiff.mpr ⟨hB₀.subset_ground, disjoint_singleton_right.mpr heB₀⟩)
      (by rw [hB₀.closure_eq]; exact sdiff_subset)
  have : (M ＼ {e}).RankPos := ⟨fun hempty ↦ M.empty_not_isBase
    ((hempty.eq_of_subset_isBase hB₀del (empty_subset B₀)).symm ▸ hB₀)⟩
  refine ⟨heV, indepComplex_ne_bot (M ＼ {e}), fun F hF ↦ ?_⟩
  have hFdel : (M ＼ {e}).IsBase (F : Set α) := (indepComplex_maximal_iff (M ＼ {e})).mp hF
  obtain ⟨B, hB, hFB⟩ := hFdel.indep.of_delete.exists_isBase_superset
  have hFeq : (F : Set α) = B := hB.finite.eq_of_subset_of_encard_le' hFB
    (by rw [hFdel.encard_eq_eRank, deleteElem_eRank_eq_of_not_isColoop hcol, hB.encard_eq_eRank])
  exact (indepComplex_maximal_iff M).mpr (hFeq ▸ hB)

/-- **Provan–Billera Theorem**: the independence complex of every finite matroid is vertex
decomposable. -/
theorem isVertexDecomposable_indepComplex [DecidableEq α] (M : Matroid α) [M.Finite] :
    M.indepComplex.IsVertexDecomposable := by
  classical
  suffices h : ∀ n : ℕ, ∀ M : Matroid α, M.Finite → M.E.ncard ≤ n →
      M.indepComplex.IsVertexDecomposable from h M.E.ncard M ‹M.Finite› le_rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hMfin hn
    by_cases hex : ∃ e ∈ M.E, ¬ M.IsLoop e ∧ ¬ M.IsColoop e
    · obtain ⟨e, heE, hnl, hcol⟩ := hex
      have he : M.IsNonloop e := isNonloop_of_not_isLoop heE hnl
      have hcard_lt : (M.E \ {e}).ncard < n :=
        (ncard_sdiff_singleton_lt_of_mem heE hMfin.ground_finite).trans_le hn
      exact PreAbstractSimplicialComplex.IsVertexDecomposable.step M.indepComplex e
        (he.isSheddingVertex_indepComplex hcol)
        (by rw [indepComplex_deletion_singleton]; exact ih _ hcard_lt _ inferInstance (by simp))
        (by rw [indepComplex_link_singleton he]; exact ih _ hcard_lt _ inferInstance (by simp))
    · push Not at hex
      let V : Finset α := (hMfin.ground_finite.subset M.coloops_subset_ground).toFinset
      have heq : M.indepComplex = PreAbstractSimplicialComplex.simplex V := by
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_indepComplex_iff, PreAbstractSimplicialComplex.mem_simplex]
        refine and_congr_right fun _ ↦ ⟨fun hI x hx ↦ ?_, fun hσV ↦ M.coloops_indep.subset ?_⟩
        · exact (hMfin.ground_finite.subset M.coloops_subset_ground).mem_toFinset.mpr
            (hex x (hI.subset_ground hx) (hI.isNonloop_of_mem hx).not_isLoop)
        · exact fun x hx ↦ (hMfin.ground_finite.subset M.coloops_subset_ground).mem_toFinset.mp
            (hσV hx)
      exact heq ▸ PreAbstractSimplicialComplex.IsVertexDecomposable.simplex V

/-- In any finite matroid `M`, every nonloop `e` that is not a coloop is a decomposing vertex of
`M.indepComplex`. -/
theorem IsNonloop.isDecomposingVertex_indepComplex [DecidableEq α] {M : Matroid α} [M.Finite]
    {e : α} (he : M.IsNonloop e) (hcol : ¬ M.IsColoop e) :
    M.indepComplex.IsDecomposingVertex e := by
  refine PreAbstractSimplicialComplex.isDecomposingVertex_iff.mpr
    ⟨he.isSheddingVertex_indepComplex hcol, ?_, ?_⟩
  · rw [indepComplex_deletion_singleton]; exact (M ＼ {e}).isVertexDecomposable_indepComplex
  · rw [indepComplex_link_singleton he]; exact (M ／ {e}).isVertexDecomposable_indepComplex

/-- Bundled matroid isomorphisms preserve vertex decomposability of independence complexes. -/
theorem Iso.isVertexDecomposable_indepComplex_iff {β : Type*} [DecidableEq α] [DecidableEq β]
    {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    M.indepComplex.IsVertexDecomposable ↔ N.indepComplex.IsVertexDecomposable := by
  have h1 : (M.restrictSubtype M.E).indepComplex.IsVertexDecomposable ↔
      M.indepComplex.IsVertexDecomposable := by
    rw [← indepComplex_restrictSubtype_map_val M]
    exact (PreAbstractSimplicialComplex.isVertexDecomposable_map_iff
      (Function.Embedding.subtype (· ∈ M.E))).symm
  have h2 : (N.restrictSubtype N.E).indepComplex.IsVertexDecomposable ↔
      N.indepComplex.IsVertexDecomposable := by
    rw [← indepComplex_restrictSubtype_map_val N]
    exact (PreAbstractSimplicialComplex.isVertexDecomposable_map_iff
      (Function.Embedding.subtype (· ∈ N.E))).symm
  have h12 : (M.restrictSubtype M.E).indepComplex.IsVertexDecomposable ↔
      (N.restrictSubtype N.E).indepComplex.IsVertexDecomposable := by
    rw [← e.map_restrictSubtype_indepComplex]
    exact (PreAbstractSimplicialComplex.isVertexDecomposable_map_iff e.toEquiv.toEmbedding).symm
  exact h1.symm.trans (h12.trans h2)

/-- The independence complex of any finite positive-rank matroid is shellable of dimension
`M.rank - 1`. -/
theorem isShellable_indepComplex (M : Matroid α) [M.Finite] [M.RankPos] :
    M.indepComplex.IsShellable (M.rank - 1) := by
  classical
  exact M.isVertexDecomposable_indepComplex.isShellable (indepComplex_isPure M)

end Matroid

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-- Every matroid complex is vertex decomposable. -/
theorem IsMatroidComplex.isVertexDecomposable [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsMatroidComplex) : K.IsVertexDecomposable := by
  obtain ⟨M, hMfin, _, rfl⟩ := isMatroidComplex_iff_exists_matroid.mp hK
  exact M.isVertexDecomposable_indepComplex

/-- Every matroid complex is shellable of dimension `d` for any `d` witnessing purity. -/
theorem IsMatroidComplex.isShellable [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsMatroidComplex) (hd : K.IsPure d) : K.IsShellable d :=
  hK.isVertexDecomposable.isShellable hd

end PreAbstractSimplicialComplex

/-! ### 4. Single-Basis Extension Lemma, Literal Erratum Refutation, and Vertex Decomposability -/

namespace Matroid

section FullnessExtension

variable {α : Type*}

private lemma isBase_of_indep_of_card_eq_rank {M : Matroid α} [M.RankFinite]
    {A : Finset α} (hA : M.Indep (A : Set α)) (hcard : A.card = M.rank) :
    M.IsBase (A : Set α) := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
  have hnc : B.ncard ≤ (A : Set α).ncard := by
    rw [ncard_coe_finset, hcard, hB.ncard_eq_rank]
  rwa [Set.eq_of_subset_of_ncard_le hAB hnc hB.finite]

private lemma one_le_rank_of_rankPos (M : Matroid α) [M.RankFinite] [M.RankPos] : 1 ≤ M.rank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  rw [← hB.ncard_eq_rank]
  exact Nat.succ_le_of_lt ((ncard_pos hB.finite).mpr hB.nonempty)

private lemma two_le_rank_of_isNonloop_of_not_isBase {M : Matroid α}
    [M.RankFinite] [M.RankPos] {v : α} (hv : M.IsNonloop v) {F : Finset α}
    (hFcard : F.card = M.rank) (hvF : v ∈ F) (hFnot : ¬ M.IsBase (F : Set α)) :
    2 ≤ M.rank := by
  have hrpos := one_le_rank_of_rankPos M
  by_contra hlt
  have hr1 : M.rank = 1 := by omega
  have hF1 : F = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hvF, fun z hz ↦ by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hFcard.trans hr1)
    rw [hw, Finset.mem_singleton] at hvF hz
    exact hz.trans hvF.symm⟩
  have hvB : M.IsBase ({v} : Set α) := by
    simpa [Finset.coe_singleton] using isBase_of_indep_of_card_eq_rank (A := {v})
      (by simpa using hv.indep) (by simp [hr1])
  exact hFnot (by simpa [hF1] using hvB)

private lemma rank_add_one_le_card_ground {M : Matroid α}
    {V F : Finset α} (hV : (V : Set α) = M.E) (hFV : F ⊆ V) (hFcard : F.card = M.rank)
    (hFnot : ¬ M.IsBase (F : Set α)) : M.rank + 1 ≤ V.card := by
  have hle : M.rank ≤ V.card := hFcard ▸ Finset.card_le_card hFV
  by_contra hlt
  have hFeq : F = V := Finset.eq_of_subset_of_card_le hFV (by omega)
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBVeq : B = (V : Set α) := Set.eq_of_subset_of_ncard_le (hV ▸ hB.subset_ground)
    (by rw [ncard_coe_finset, hB.ncard_eq_rank]; omega) V.finite_toSet
  exact hFnot (hFeq ▸ hBVeq ▸ hB)

private lemma card_le_rank_of_mem_sup {M : Matroid α} [M.RankFinite] {F τ : Finset α}
    (hFcard : F.card = M.rank)
    (hτ : τ ∈ M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F) : τ.card ≤ M.rank := by
  rcases PreAbstractSimplicialComplex.mem_sup.mp hτ with hM | hF
  · have hI := (mem_indepComplex_iff.mp hM).2
    rw [← ncard_coe_finset, ← hI.rk_eq_ncard]
    exact M.rk_le_rank _
  · exact (Finset.card_le_card (PreAbstractSimplicialComplex.mem_simplex.mp hF).2).trans_eq hFcard

private lemma finset_exchange_of_union_card_le {ι : Type*} [DecidableEq ι] {r : ℕ}
    {F₁ F₂ : Finset ι} (hF₁ : F₁.card = r) (hF₂ : F₂.card = r) (hu : (F₁ ∪ F₂).card ≤ r + 1)
    {x : ι} (hx : x ∈ F₁ \ F₂) :
    ∃ y ∈ F₂ \ F₁, insert y (F₁.erase x) = F₂ := by
  have hsdiff_eq : (F₁ \ F₂).card = (F₂ \ F₁).card := by
    have h1 := Finset.card_sdiff_add_card_inter F₁ F₂
    have h2 := Finset.card_sdiff_add_card_inter F₂ F₁
    rw [Finset.inter_comm] at h2; omega
  have hunion_eq : (F₁ ∪ F₂).card = F₁.card + (F₂ \ F₁).card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
  have hsdiff1 : (F₁ \ F₂).card = 1 := by
    have hpos : 0 < (F₁ \ F₂).card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp hsdiff1
  have hxx' : x = x' := Finset.mem_singleton.mp (hx' ▸ hx)
  subst hxx'
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hsdiff_eq.symm.trans hsdiff1)
  have hyF : y ∈ F₂ \ F₁ := hy ▸ Finset.mem_singleton_self y
  refine ⟨y, hyF, ?_⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hzx, hzF₁⟩)
    · exact (Finset.mem_sdiff.mp hyF).1
    · by_contra hzF₂
      exact hzx (Finset.mem_singleton.mp (hx' ▸ Finset.mem_sdiff.mpr ⟨hzF₁, hzF₂⟩))
  · intro hzF₂
    by_cases hzy : z = y
    · exact Or.inl hzy
    · refine Or.inr ⟨fun hzx ↦ (Finset.mem_sdiff.mp hx).2 (hzx ▸ hzF₂), ?_⟩
      by_contra hzF₁
      exact hzy (Finset.mem_singleton.mp (hy ▸ Finset.mem_sdiff.mpr ⟨hzF₂, hzF₁⟩))

private lemma exchange_of_card_eq_rank_add_one {M : Matroid α}
    [M.Finite] {V F : Finset α} (hV : (V : Set α) = M.E) (hVcard : V.card = M.rank + 1)
    (hFV : F ⊆ V) (hFcard : F.card = M.rank) :
    Matroid.ExchangeProperty (fun B : Set α ↦ M.IsBase B ∨ B = (F : Set α)) := by
  classical
  have to_fin : ∀ {B : Set α}, (M.IsBase B ∨ B = (F : Set α)) →
      ∃ F' : Finset α, F' ⊆ V ∧ F'.card = M.rank ∧ (F' : Set α) = B := by
    rintro B (hB | rfl)
    · have hfin := M.set_finite B hB.subset_ground
      exact ⟨hfin.toFinset, fun _ hz ↦ Finset.mem_coe.mp
          (hV ▸ hB.subset_ground (hfin.mem_toFinset.mp hz)),
        by rw [← ncard_coe_finset, hfin.coe_toFinset, hB.ncard_eq_rank], hfin.coe_toFinset⟩
    · exact ⟨F, hFV, hFcard, rfl⟩
  intro B₁ B₂ hB₁ hB₂ x hx
  obtain ⟨F₁, hF₁V, hF₁c, rfl⟩ := to_fin hB₁
  obtain ⟨F₂, hF₂V, hF₂c, rfl⟩ := to_fin hB₂
  obtain ⟨y, hy, heq⟩ := finset_exchange_of_union_card_le hF₁c hF₂c
    ((Finset.card_le_card (Finset.union_subset hF₁V hF₂V)).trans_eq hVcard) (by simpa using hx)
  refine ⟨y, by simpa using hy, ?_⟩
  rwa [← Finset.coe_erase, ← Finset.coe_insert, heq]

private lemma exchange_of_forall_delete_isBase_of_isCircuit [DecidableEq α]
    {M : Matroid α} [M.Finite] [M.RankPos] {V : Finset α} (hV : (V : Set α) = M.E)
    {v : α} (hv : M.IsNonloop v)
    (hfull : ∀ A : Finset α, A ⊆ V.erase v → A.card = M.rank → M.IsBase (A : Set α))
    {F : Finset α} (hFV : F ⊆ V) (hFcard : F.card = M.rank) (hvF : v ∈ F)
    (hFnot : ¬ M.IsBase (F : Set α)) (hcirc : M.IsCircuit (F : Set α)) :
    Matroid.ExchangeProperty (fun B : Set α ↦ M.IsBase B ∨ B = (F : Set α)) := by
  have hr2 : 2 ≤ M.rank := two_le_rank_of_isNonloop_of_not_isBase hv hFcard hvF hFnot
  rintro B₁ B₂ (hB₁ | rfl) (hB₂ | rfl) x hx
  · obtain ⟨y, hy, hB'⟩ := hB₁.exchange hB₂ hx; exact ⟨y, hy, Or.inl hB'⟩
  · have hGfin := M.set_finite B₁ hB₁.subset_ground
    let G : Finset α := hGfin.toFinset
    have hGV : G ⊆ V := fun _ hz ↦ Finset.mem_coe.mp
      (hV ▸ hB₁.subset_ground (hGfin.mem_toFinset.mp hz))
    have hGcard : G.card = M.rank := by
      rw [← ncard_coe_finset, hGfin.coe_toFinset, hB₁.ncard_eq_rank]
    have hGcoe : (G : Set α) = B₁ := hGfin.coe_toFinset
    have hxG : x ∈ G \ F := by simpa [G] using hx
    have hsdiff_eq : (F \ G).card = (G \ F).card := by
      have h1 := Finset.card_sdiff_add_card_inter F G
      have h2 := Finset.card_sdiff_add_card_inter G F
      rw [Finset.inter_comm] at h2; omega
    have hFGpos : 1 ≤ (F \ G).card := hsdiff_eq ▸ Finset.card_pos.mpr ⟨x, hxG⟩
    rcases Nat.eq_or_lt_of_le hFGpos with h1 | h2
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1.symm
      obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp (hsdiff_eq.symm.trans h1.symm)
      have hxx' : x = x' := Finset.mem_singleton.mp (hx' ▸ hxG)
      subst hxx'
      have hyFG : y ∈ F \ G := hy ▸ Finset.mem_singleton_self y
      have heq : insert y (G.erase x) = F := by
        ext z; simp only [Finset.mem_insert, Finset.mem_erase]
        refine ⟨?_, fun hzF ↦ ?_⟩
        · rintro (rfl | ⟨hzx, hzG⟩)
          · exact (Finset.mem_sdiff.mp hyFG).1
          · by_contra hzF
            exact hzx (Finset.mem_singleton.mp (hx' ▸ Finset.mem_sdiff.mpr ⟨hzG, hzF⟩))
        · by_cases hzy : z = y
          · exact Or.inl hzy
          · refine Or.inr ⟨fun hzx ↦ (Finset.mem_sdiff.mp hxG).2 (hzx ▸ hzF), ?_⟩
            by_contra hzG
            exact hzy (Finset.mem_singleton.mp (hy ▸ Finset.mem_sdiff.mpr ⟨hzF, hzG⟩))
      refine ⟨y, ⟨(Finset.mem_sdiff.mp hyFG).1,
        fun h ↦ (Finset.mem_sdiff.mp hyFG).2 (Finset.mem_coe.mp (hGcoe.symm ▸ h))⟩, Or.inr ?_⟩
      simpa [← hGcoe, Finset.coe_insert, Finset.coe_erase] using
        congrArg (fun S : Finset α ↦ (S : Set α)) heq
    · by_cases hvG : v ∈ G
      · have hxv : x ≠ v := fun h ↦ (Finset.mem_sdiff.mp hxG).2 (h ▸ hvF)
        obtain ⟨S, hSFG, hScard⟩ := Finset.exists_subset_card_eq h2
        let A : Finset α := (G.erase x).erase v ∪ S
        have hdisj : Disjoint ((G.erase x).erase v) S := Finset.disjoint_left.mpr fun _ hz1 hz2 ↦
          (Finset.mem_sdiff.mp (hSFG hz2)).2 (Finset.erase_subset _ _ (Finset.erase_subset _ _ hz1))
        have hAv : A ⊆ V.erase v := Finset.union_subset
          (fun _ hz ↦ Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hz).1,
              hGV (Finset.erase_subset _ _ (Finset.erase_subset _ _ hz))⟩)
          (fun _ hz ↦ Finset.mem_erase.mpr
            ⟨fun hzv ↦ (Finset.mem_sdiff.mp (hSFG hz)).2 (hzv ▸ hvG),
              hFV (Finset.sdiff_subset (hSFG hz))⟩)
        have hAcard : A.card = M.rank := by
          have hv_er : v ∈ G.erase x := Finset.mem_erase.mpr ⟨hxv.symm, hvG⟩
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv_er,
            Finset.card_erase_of_mem (Finset.mem_sdiff.mp hxG).1, hGcard, hScard]; omega
        have hxGA : x ∈ B₁ \ (A : Set α) := ⟨hGcoe ▸ Finset.mem_coe.mpr (Finset.mem_sdiff.mp hxG).1,
          fun hxA ↦ (Finset.mem_union.mp (Finset.mem_coe.mp hxA)).elim
            (fun hx1 ↦ Finset.notMem_erase x G (Finset.erase_subset v _ hx1))
            (fun hx2 ↦ (Finset.mem_sdiff.mp hxG).2 (Finset.sdiff_subset (hSFG hx2)))⟩
        obtain ⟨y, hyAG, hB'⟩ := hB₁.exchange (hfull A hAv hAcard) hxGA
        have hyS : y ∈ S := (Finset.mem_union.mp (Finset.mem_coe.mp hyAG.1)).elim
          (fun hy1 ↦ False.elim (hyAG.2 (hGcoe ▸ Finset.mem_coe.mpr
            (Finset.erase_subset x G (Finset.erase_subset v (G.erase x) hy1))))) id
        exact ⟨y, by simpa [← hGcoe] using hSFG hyS, Or.inl hB'⟩
      · obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hvF, hvG⟩)]; omega)
        have hyFG : y ∈ F \ G := Finset.erase_subset v _ hy
        have hsub : insert y (G.erase x) ⊆ V.erase v := Finset.insert_subset
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hFV (Finset.mem_sdiff.mp hyFG).1⟩)
          (fun _ hz ↦ Finset.mem_erase.mpr
            ⟨fun hzv ↦ hvG (hzv ▸ Finset.erase_subset x G hz), hGV (Finset.erase_subset x G hz)⟩)
        have hcard : (insert y (G.erase x)).card = M.rank := by
          rw [Finset.card_insert_of_notMem
              (fun h ↦ (Finset.mem_sdiff.mp hyFG).2 (Finset.erase_subset x G h)),
            Finset.card_erase_of_mem (Finset.mem_sdiff.mp hxG).1, hGcard]; omega
        refine ⟨y, ⟨(Finset.mem_sdiff.mp hyFG).1,
          fun h ↦ (Finset.mem_sdiff.mp hyFG).2 (Finset.mem_coe.mp (hGcoe.symm ▸ h))⟩, Or.inl ?_⟩
        simpa [← hGcoe, Finset.coe_insert, Finset.coe_erase] using hfull _ hsub hcard
  · have hxF : x ∈ (F : Set α) := hx.1
    have hFer_ind : M.Indep ((F.erase x : Finset α) : Set α) := by
      simpa [Finset.coe_erase] using hcirc.sdiff_singleton_indep hxF
    have hFer_not : ¬ M.IsBase ((F.erase x : Finset α) : Set α) := fun hb ↦ by
      have hnc := hb.ncard_eq_rank
      rw [ncard_coe_finset, Finset.card_erase_of_mem hxF, hFcard] at hnc; omega
    obtain ⟨y, hy, hyind⟩ := hFer_ind.exists_insert_of_not_isBase hFer_not hB₂
    have hyF : y ∉ (F : Set α) := fun h ↦
      hy.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h' ↦ hx.2 (h' ▸ hy.1), h⟩))
    have hcard : (insert y (F.erase x)).card = M.rank := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hyF (Finset.erase_subset x F h)),
        Finset.card_erase_of_mem hxF, hFcard]; omega
    have hyind' : M.Indep ((insert y (F.erase x) : Finset α) : Set α) := by
      simpa [Finset.coe_insert, Finset.coe_erase] using hyind
    exact ⟨y, ⟨hy.1, hyF⟩, Or.inl (by
      simpa [Finset.coe_insert, Finset.coe_erase] using
        isBase_of_indep_of_card_eq_rank hyind' hcard)⟩
  · exact False.elim (hx.2 hx.1)

/-- **Sharp single-basis matroid extension**: if `M` is a finite positive-rank
matroid on `V`, `v` is a nonloop, `M` is full on `V.erase v`, and `F ⊆ V` is a missing
`M.rank`-subset with `v ∈ F` satisfying `V.card = M.rank + 1 ∨ M.IsCircuit (F : Set α)`, then
`M.indepComplex ⊔ simplex F` is a matroid complex and arises as `M'.indepComplex` for a finite
matroid `M'` on `M.E` with bases `M.IsBase ∨ · = (F : Set α)`. -/
theorem isMatroidComplex_sup_simplex_of_forall_delete_isBase [DecidableEq α]
    {M : Matroid α} [M.Finite] [M.RankPos] {V : Finset α} (hV : (V : Set α) = M.E)
    {v : α} (hv : M.IsNonloop v)
    (hfull : ∀ A : Finset α, A ⊆ V.erase v → A.card = M.rank → M.IsBase (A : Set α))
    {F : Finset α} (hFV : F ⊆ V) (hFcard : F.card = M.rank) (hvF : v ∈ F)
    (hFnot : ¬ M.IsBase (F : Set α)) (hrep : V.card = M.rank + 1 ∨ M.IsCircuit (F : Set α)) :
    (M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F).IsMatroidComplex ∧
      ∃ M' : Matroid α, M'.Finite ∧ M'.E = M.E ∧
        (∀ B : Set α, M'.IsBase B ↔ M.IsBase B ∨ B = (F : Set α)) ∧
        M'.indepComplex = M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F := by
  have hexch : Matroid.ExchangeProperty (fun B : Set α ↦ M.IsBase B ∨ B = (F : Set α)) :=
    hrep.elim (fun hVcard ↦ exchange_of_card_eq_rank_add_one hV hVcard hFV hFcard)
      (fun hcirc ↦
        exchange_of_forall_delete_isBase_of_isCircuit hV hv hfull hFV hFcard hvF hFnot hcirc)
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  let M' : Matroid α := Matroid.ofIsBaseOfFinite M.ground_finite
    (fun B : Set α ↦ M.IsBase B ∨ B = (F : Set α)) ⟨B₀, Or.inl hB₀⟩ hexch (by
      rintro B (hB | rfl)
      · exact hB.subset_ground
      · rw [← hV]; exact Finset.coe_subset.mpr hFV)
  have : M'.Finite := inferInstance
  have : M'.RankPos := ⟨by
    rintro (h0 | h0)
    · exact M.empty_not_isBase h0
    · exact Finset.ne_empty_of_mem hvF (Finset.coe_eq_empty.mp h0.symm)⟩
  have hindep : M'.indepComplex = M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_indepComplex_iff, PreAbstractSimplicialComplex.mem_sup, mem_indepComplex_iff,
      PreAbstractSimplicialComplex.mem_simplex]
    have hM'ind : ∀ I : Set α, M'.Indep I ↔ M.Indep I ∨ I ⊆ (F : Set α) := fun I ↦ by
      change (∃ B, (M.IsBase B ∨ B = (F : Set α)) ∧ I ⊆ B) ↔ _
      exact ⟨fun ⟨B, hB, hIB⟩ ↦ hB.elim (fun hb ↦ Or.inl (hb.indep.subset hIB))
          (fun heq ↦ Or.inr (heq ▸ hIB)),
        fun h ↦ h.elim (fun hI ↦ let ⟨B, hB, hIB⟩ := hI.exists_isBase_superset; ⟨B, Or.inl hB, hIB⟩)
          (fun hIF ↦ ⟨(F : Set α), Or.inr rfl, hIF⟩)⟩
    rw [hM'ind, ← Finset.coe_subset]; tauto
  exact ⟨hindep ▸ M'.isMatroidComplex_indepComplex, M', inferInstance, rfl, fun _ ↦ Iff.rfl, hindep⟩

/-- Necessary and sufficient characterization of when adjoining `F` under `(V \ {v})`-fullness
yields a matroid complex. -/
theorem isMatroidComplex_sup_simplex_iff_of_forall_delete_isBase [DecidableEq α]
    {M : Matroid α} [M.Finite] [M.RankPos] {V : Finset α} (hV : (V : Set α) = M.E)
    {v : α} (hv : M.IsNonloop v)
    (hfull : ∀ A : Finset α, A ⊆ V.erase v → A.card = M.rank → M.IsBase (A : Set α))
    {F : Finset α} (hFV : F ⊆ V) (hFcard : F.card = M.rank) (hvF : v ∈ F)
    (hFnot : ¬ M.IsBase (F : Set α)) :
    (M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F).IsMatroidComplex ↔
      V.card = M.rank + 1 ∨ M.IsCircuit (F : Set α) := by
  refine ⟨fun hmat ↦ ?_, fun hrep ↦
    (isMatroidComplex_sup_simplex_of_forall_delete_isBase hV hv hfull hFV hFcard hvF hFnot hrep).1⟩
  by_contra! hneg
  obtain ⟨hVne, hnotcirc⟩ := hneg
  have hVge : M.rank + 2 ≤ V.card := by
    have := rank_add_one_le_card_ground hV hFV hFcard hFnot; omega
  have hFdep : M.Dep (F : Set α) :=
    ⟨fun hI ↦ hFnot (isBase_of_indep_of_card_eq_rank hI hFcard),
      by rw [← hV]; exact Finset.coe_subset.mpr hFV⟩
  obtain ⟨C, hCF, hC⟩ := hFdep.exists_isCircuit_subset
  obtain ⟨x, hxF, hxC⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hCF fun h ↦ hnotcirc (h ▸ hC))
  have hvV : v ∈ V := hFV hvF
  have hFer_ind : M.Indep ((F.erase v : Finset α) : Set α) := by
    have hVercard : M.rank ≤ (V.erase v).card := by rw [Finset.card_erase_of_mem hvV]; omega
    have hFer_card : (F.erase v).card ≤ M.rank := by
      rw [Finset.card_erase_of_mem hvF, hFcard]; omega
    obtain ⟨A, hFA, hAV, hAcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.erase_subset_erase v hFV) hFer_card hVercard
    exact (hfull A hAV hAcard).indep.subset (Finset.coe_subset.mpr hFA)
  have hxv : x ≠ v := by
    rintro rfl
    exact hC.not_indep (hFer_ind.subset fun z hz ↦
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hzv ↦ hxC (hzv ▸ hz), hCF hz⟩))
  have hVerx_card : M.rank ≤ ((V.erase v).erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv, hFV (Finset.mem_coe.mp hxF)⟩),
      Finset.card_erase_of_mem hvV]; omega
  obtain ⟨G, hGV, hGcard⟩ := Finset.exists_subset_card_eq hVerx_card
  have hGbase : M.IsBase (G : Set α) := hfull G (hGV.trans (Finset.erase_subset x _)) hGcard
  let K := M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F
  have hFmax : Maximal (· ∈ K) F :=
    ⟨PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr
        (PreAbstractSimplicialComplex.self_mem_simplex.mpr ⟨v, hvF⟩)),
      fun τ hτK hFτ ↦ (Finset.eq_of_subset_of_card_le hFτ
        (hFcard ▸ card_le_rank_of_mem_sup hFcard hτK)).symm.le⟩
  have hGmax : Maximal (· ∈ K) G :=
    ⟨PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl
        (mem_indepComplex_iff.mpr ⟨Finset.coe_nonempty.mp hGbase.nonempty, hGbase.indep⟩)),
      fun τ hτK hGτ ↦ (Finset.eq_of_subset_of_card_le hGτ
        (hGcard ▸ card_le_rank_of_mem_sup hFcard hτK)).symm.le⟩
  obtain ⟨y, hy, hmax⟩ := hmat.exchange hFmax hGmax
    (Finset.mem_sdiff.mpr ⟨hxF, fun h ↦ Finset.notMem_erase x (V.erase v) (hGV h)⟩)
  rcases PreAbstractSimplicialComplex.mem_sup.mp hmax.prop with hM | hF'
  · exact hC.not_indep ((mem_indepComplex_iff.mp hM).2.subset fun z hz ↦
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun hzx ↦ hxC (hzx ▸ hz), hCF hz⟩)))
  · exact (Finset.mem_sdiff.mp hy).2
      ((PreAbstractSimplicialComplex.mem_simplex.mp hF').2 (Finset.mem_insert_self y _))

/-- Explicit `Fin 5` counterexample showing that adjoining a non-circuit `M.rank`-subset `F` to a
matroid full on `V.erase v` need not yield a matroid complex when `M.rank + 2 ≤ V.card`. -/
theorem not_isMatroidComplex_sup_simplex_literal_counterexample :
    ∃ (M : Matroid (Fin 5)) (V F : Finset (Fin 5)) (v : Fin 5),
      M.Finite ∧ M.RankPos ∧ (V : Set (Fin 5)) = M.E ∧ M.IsNonloop v ∧
      (∀ A : Finset (Fin 5), A ⊆ V.erase v → A.card = M.rank → M.IsBase (A : Set (Fin 5))) ∧
      F ⊆ V ∧ F.card = M.rank ∧ v ∈ F ∧ ¬ M.IsBase (F : Set (Fin 5)) ∧
      ¬ (M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F).IsMatroidComplex := by
  let f : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]
  let M : Matroid (Fin 5) := (unif 3 4).comap f
  have hM_indep : ∀ I : Set (Fin 5), M.Indep I ↔ I.encard ≤ 3 ∧ InjOn f I := fun I ↦ by
    rw [comap_indep_iff, unif_indep_iff]
    exact ⟨fun ⟨hc, hi⟩ ↦ ⟨hi.encard_image ▸ hc, hi⟩,
      fun ⟨hc, hi⟩ ↦ ⟨hi.encard_image.symm ▸ hc, hi⟩⟩
  have hf_inj_erase0 : InjOn f (Finset.univ.erase (0 : Fin 5) : Set (Fin 5)) := by
    intro a ha b hb hab; fin_cases a <;> fin_cases b <;> simp_all [f]
  have hf_inj_034 : InjOn f ({0, 3, 4} : Set (Fin 5)) := by
    intro a ha b hb hab; fin_cases a <;> fin_cases b <;> simp_all [f]
  have h034_card : (({0, 3, 4} : Finset (Fin 5)) : Set (Fin 5)).ncard = 3 := by
    rw [ncard_coe_finset]; decide
  have h034_ind : M.Indep ({0, 3, 4} : Set (Fin 5)) := by
    refine (hM_indep _).mpr ⟨?_, hf_inj_034⟩
    rw [← (Set.toFinite _).cast_ncard_eq, show ({0, 3, 4} : Set (Fin 5)).ncard = 3 from by simp]
    exact le_rfl
  have hr_le : M.rank ≤ 3 := by
    have hle : M.eRank ≤ (3 : ℕ) := by
      rw [eRank_def, eRk_le_iff]
      exact fun I _ hI ↦ (hM_indep I).mp hI |>.1
    rw [rank_def]
    exact ENat.toNat_le_of_le_natCast hle
  have hr_ge : 3 ≤ M.rank := by
    have h034_ind' : M.Indep (({0, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by simp [h034_ind]
    rw [← h034_card, ← h034_ind'.rk_eq_ncard]
    exact M.rk_le_rank _
  have hrank : M.rank = 3 := le_antisymm hr_le hr_ge
  have : M.Finite := inferInstance
  have : M.RankPos := ⟨fun h0 ↦ by have := h0.ncard_eq_rank; simp [hrank] at this⟩
  have h0nl : M.IsNonloop 0 :=
    indep_singleton.mp ((hM_indep {0}).mpr ⟨by simp, injOn_singleton _ _⟩)
  have hfull : ∀ A : Finset (Fin 5), A ⊆ Finset.univ.erase 0 → A.card = M.rank →
      M.IsBase (A : Set (Fin 5)) := fun A hAV hAcard ↦ by
    refine isBase_of_indep_of_card_eq_rank ((hM_indep _).mpr ⟨?_, hf_inj_erase0.mono ?_⟩) hAcard
    · rw [← (Set.toFinite _).cast_ncard_eq, ncard_coe_finset, hAcard, hrank]; exact le_rfl
    · exact Finset.coe_subset.mpr hAV
  have hFnot : ¬ M.IsBase (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := fun hB ↦
    (by decide : (0 : Fin 5) ≠ 1)
      (((hM_indep _).mp hB.indep).2 (by simp) (by simp) (by decide : f 0 = f 1))
  refine ⟨M, Finset.univ, {0, 1, 2}, 0, ‹M.Finite›, ‹M.RankPos›, by simp [M], h0nl, hfull,
    Finset.subset_univ _, by rw [hrank]; decide, by decide, hFnot, fun hmat ↦ ?_⟩
  let K := M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex ({0, 1, 2} : Finset (Fin 5))
  have hKcard : ∀ τ ∈ K, τ.card ≤ 3 := fun τ hτ ↦
    hrank ▸ card_le_rank_of_mem_sup (by rw [hrank]; decide) hτ
  have hFmax : Maximal (· ∈ K) ({0, 1, 2} : Finset (Fin 5)) :=
    ⟨PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr
        (PreAbstractSimplicialComplex.self_mem_simplex.mpr (by decide))),
      fun τ hτK hFτ ↦
        (Finset.eq_of_subset_of_card_le hFτ ((hKcard τ hτK).trans (by decide))).symm.le⟩
  have hGmax : Maximal (· ∈ K) ({0, 3, 4} : Finset (Fin 5)) :=
    ⟨PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl (mem_indepComplex_iff.mpr
        ⟨by decide, by simpa using h034_ind⟩)),
      fun τ hτK hGτ ↦
        (Finset.eq_of_subset_of_card_le hGτ ((hKcard τ hτK).trans (by decide))).symm.le⟩
  obtain ⟨y, hy, hmax⟩ := hmat.exchange hFmax hGmax
    (by decide : (2 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) \ {0, 3, 4})
  have hy_cases : y = 3 ∨ y = 4 := by fin_cases y <;> simp_all
  rcases hy_cases with rfl | rfl <;>
    rcases PreAbstractSimplicialComplex.mem_sup.mp hmax.prop with hM | hF
  · exact (by decide : (0 : Fin 5) ≠ 1)
      (((hM_indep _).mp (mem_indepComplex_iff.mp hM).2).2
        (by simp) (by simp) (by decide : f 0 = f 1))
  · exact (by decide : (3 : Fin 5) ∉ ({0, 1, 2} : Finset (Fin 5)))
      ((PreAbstractSimplicialComplex.mem_simplex.mp hF).2 (by simp))
  · exact (by decide : (0 : Fin 5) ≠ 1)
      (((hM_indep _).mp (mem_indepComplex_iff.mp hM).2).2
        (by simp) (by simp) (by decide : f 0 = f 1))
  · exact (by decide : (4 : Fin 5) ∉ ({0, 1, 2} : Finset (Fin 5)))
      ((PreAbstractSimplicialComplex.mem_simplex.mp hF).2 (by simp))

private lemma deletion_sup_priv {ι : Type*} (K L : PreAbstractSimplicialComplex ι)
    (σ : Finset ι) :
    PreAbstractSimplicialComplex.deletion (K ⊔ L) σ =
      PreAbstractSimplicialComplex.deletion K σ ⊔ PreAbstractSimplicialComplex.deletion L σ := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_deletion, PreAbstractSimplicialComplex.mem_sup]; tauto

private lemma link_sup_priv {ι : Type*} [DecidableEq ι] (K L : PreAbstractSimplicialComplex ι)
    (σ : Finset ι) :
    PreAbstractSimplicialComplex.link (K ⊔ L) σ =
      PreAbstractSimplicialComplex.link K σ ⊔ PreAbstractSimplicialComplex.link L σ := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_link_nonempty, PreAbstractSimplicialComplex.mem_sup]
  tauto

private lemma maximal_card_eq_of_mem_sup {M : Matroid α} [M.RankFinite] [M.RankPos]
    {F' G : Finset α} (hF'card : F'.card = M.rank)
    (hG : Maximal (· ∈ M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F') G) :
    G.card = M.rank := by
  rcases PreAbstractSimplicialComplex.mem_sup.mp hG.prop with hM | hF
  · obtain ⟨τ, hτ, hGτ, hτc⟩ := (indepComplex_isPure M).exists_coface hM
    have hGeq := hG.2 (PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl hτ)) hGτ
    have hrpos := one_le_rank_of_rankPos M
    rw [Finset.Subset.antisymm hGτ hGeq, hτc]; omega
  · have hF'ne : F'.Nonempty := (PreAbstractSimplicialComplex.mem_simplex.mp hF).1.mono
      (PreAbstractSimplicialComplex.mem_simplex.mp hF).2
    have hF'mem : F' ∈ M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F' :=
      PreAbstractSimplicialComplex.mem_sup.mpr
        (Or.inr (PreAbstractSimplicialComplex.self_mem_simplex.mpr hF'ne))
    have hGF' := (PreAbstractSimplicialComplex.mem_simplex.mp hF).2
    rw [Finset.Subset.antisymm hGF' (hG.2 hF'mem hGF'), hF'card]

private lemma isMatroidComplex_sup_simplex_of_card_eq_rank_add_one [DecidableEq α]
    {M : Matroid α} [M.Finite] [M.RankPos] {V F : Finset α} (hV : (V : Set α) = M.E)
    (hVcard : V.card = M.rank + 1) (hFV : F ⊆ V) (hFcard : F.card = M.rank) :
    (M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F).IsMatroidComplex := by
  have hrpos := one_le_rank_of_rankPos M
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  refine PreAbstractSimplicialComplex.isMatroidComplex_iff.mpr ⟨fun hbot ↦ ?_, ?_, ?_, ?_⟩
  · have hmem : F ∈ M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F :=
      PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr
        (PreAbstractSimplicialComplex.self_mem_simplex.mpr hFne))
    exact (hbot ▸ hmem).elim
  · exact ((PreAbstractSimplicialComplex.finite_faces_simplex M.ground_finite.toFinset).subset
      (indepComplex_le_simplex_ground M.ground_finite)).union
      (PreAbstractSimplicialComplex.finite_faces_simplex F)
  · refine ⟨M.rank - 1, PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_⟩
    rcases PreAbstractSimplicialComplex.mem_sup.mp hσ with hM | hF
    · obtain ⟨τ, hτ, hστ, hτc⟩ := (indepComplex_isPure M).exists_coface hM
      exact ⟨τ, PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl hτ), hστ, hτc⟩
    · exact ⟨F, PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr
        (PreAbstractSimplicialComplex.self_mem_simplex.mpr hFne)),
        (PreAbstractSimplicialComplex.mem_simplex.mp hF).2, by rw [hFcard]; omega⟩
  · intro A B hA hB x hx
    have hsub : ∀ τ ∈ M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F, τ ⊆ V := by
      intro τ hτ
      rcases PreAbstractSimplicialComplex.mem_sup.mp hτ with hM | hF
      · exact fun _ hz ↦ Finset.mem_coe.mp (hV ▸ (mem_indepComplex_iff.mp hM).2.subset_ground hz)
      · exact (PreAbstractSimplicialComplex.mem_simplex.mp hF).2.trans hFV
    obtain ⟨y, hyBA, heq⟩ := finset_exchange_of_union_card_le
      (maximal_card_eq_of_mem_sup hFcard hA) (maximal_card_eq_of_mem_sup hFcard hB)
      ((Finset.card_le_card (Finset.union_subset (hsub A hA.prop) (hsub B hB.prop))).trans_eq
        hVcard)
      hx
    exact ⟨y, hyBA, heq ▸ hB⟩

private lemma isVertexDecomposable_restrict_sup_simplex [DecidableEq α]
    {N : Matroid α} [N.Finite] [N.RankPos] {V₀ F' V_r : Finset α}
    (hF'Vr : F' ⊆ V_r) (hF'card : F'.card = N.rank) (hVr_card : V_r.card = N.rank + 1)
    (hN_rk : N.rk (V_r : Set α) = N.rank) :
    ∀ k : ℕ, ∀ U : Finset α, V_r ⊆ U → U ⊆ V₀ → (U \ V_r).card ≤ k →
      ((N ↾ (U : Set α)).indepComplex ⊔
        PreAbstractSimplicialComplex.simplex F').IsVertexDecomposable := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U hVrU hUV₀ hk
    let N_U : Matroid α := N ↾ (U : Set α)
    have hN_U_fin : N_U.Finite := ⟨U.finite_toSet⟩
    have hN_U_rk : N_U.rank = N.rank := by
      have hrkU : N.rk (U : Set α) = N.rank :=
        le_antisymm (N.rk_le_rank _) (hN_rk ▸ N.rk_mono (Finset.coe_subset.mpr hVrU))
      rw [rank_def, eRank_restrict, ← rk_def, hrkU]
    have hN_rp : 1 ≤ N.rank := one_le_rank_of_rankPos N
    have hN_U_rp : N_U.RankPos := ⟨fun h0 ↦ by
      have hr0 : N_U.rank = 0 := by rw [← h0.ncard_eq_rank, ncard_empty]
      omega⟩
    by_cases hUeq : U = V_r
    · subst U
      exact (isMatroidComplex_sup_simplex_of_card_eq_rank_add_one (M := N_U) rfl
        (by rw [hN_U_rk, hVr_card]) hF'Vr (hF'card.trans hN_U_rk.symm)).isVertexDecomposable
    · obtain ⟨u, hu⟩ : (U \ V_r).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun heq ↦
        hUeq (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp heq) hVrU)
      have huF' : u ∉ F' := fun h ↦ (Finset.mem_sdiff.mp hu).2 (hF'Vr h)
      have hVr_er : V_r ⊆ U.erase u := Finset.subset_erase.mpr ⟨hVrU, (Finset.mem_sdiff.mp hu).2⟩
      have hlt : (U.erase u \ V_r).card < k := by
        have hsub : U.erase u \ V_r = (U \ V_r).erase u := by ext z; simp [and_comm, and_left_comm]
        rw [hsub, Finset.card_erase_of_mem hu]
        have := Finset.card_pos.mpr ⟨u, hu⟩; omega
      have hN_er_eq : N_U ＼ {u} = N ↾ ((U.erase u : Finset α) : Set α) := by
        rw [delete_eq_restrict, restrict_restrict_eq _ (by simp [N_U])]
        simp [N_U, Finset.coe_erase]
      have hih := ih (U.erase u \ V_r).card hlt (U.erase u) hVr_er
        ((Finset.erase_subset u U).trans hUV₀) le_rfl
      by_cases hunl : N_U.IsNonloop u
      · have hN_er_rk : (N_U ＼ {u}).rank = N.rank := by
          rw [hN_er_eq, rank_def, eRank_restrict, ← rk_def]
          exact le_antisymm (N.rk_le_rank _) (hN_rk ▸ N.rk_mono (Finset.coe_subset.mpr hVr_er))
        let KU := N_U.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F'
        have hdelKU : PreAbstractSimplicialComplex.deletion KU {u} =
            (N ↾ ((U.erase u : Finset α) : Set α)).indepComplex ⊔
              PreAbstractSimplicialComplex.simplex F' := by
          rw [deletion_sup_priv, indepComplex_deletion_singleton, hN_er_eq]
          congr 1
          refine SetLike.ext fun σ ↦ ?_
          rw [PreAbstractSimplicialComplex.mem_deletion, Finset.singleton_subset_iff,
            PreAbstractSimplicialComplex.mem_simplex]
          exact ⟨And.left, fun hσ ↦ ⟨hσ, fun h ↦ huF' (hσ.2 h)⟩⟩
        have hlkKU : PreAbstractSimplicialComplex.link KU {u} = (N_U ／ {u}).indepComplex := by
          rw [link_sup_priv, indepComplex_link_singleton hunl]
          have hbot : PreAbstractSimplicialComplex.link
              (PreAbstractSimplicialComplex.simplex F') {u} = ⊥ :=
            eq_bot_iff.mpr fun σ hσ ↦ huF' ((PreAbstractSimplicialComplex.mem_simplex.mp
              (PreAbstractSimplicialComplex.mem_link_nonempty.mp hσ).2.2).2
                (Finset.mem_union_right σ (Finset.mem_singleton_self u)))
          rw [hbot, sup_bot_eq]
        have hshed : KU.IsSheddingVertex u := by
          rw [PreAbstractSimplicialComplex.isSheddingVertex_iff]
          refine ⟨PreAbstractSimplicialComplex.mem_vertices.mpr
              (PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl (mem_indepComplex_iff.mpr
                ⟨Finset.singleton_nonempty u, by simpa using hunl.indep⟩))),
            fun hbot ↦ ?_, fun G hG ↦ ?_⟩
          · have hmem : F' ∈ PreAbstractSimplicialComplex.deletion KU {u} := by
              rw [hdelKU]
              exact PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr
                (PreAbstractSimplicialComplex.self_mem_simplex.mpr
                  (Finset.card_pos.mp (by rw [hF'card]; exact hN_rp))))
            exact (hbot ▸ hmem).elim
          · rw [hdelKU, ← hN_er_eq] at hG
            have hN_er_rp : (N_U ＼ {u}).RankPos := ⟨fun h0 ↦ by
              have hr0 := h0.ncard_eq_rank
              rw [ncard_empty, hN_er_rk] at hr0; omega⟩
            have hGcard : G.card = N.rank := by
              simpa [hN_er_rk] using maximal_card_eq_of_mem_sup
                (M := N_U ＼ {u}) (hF'card.trans hN_er_rk.symm) hG
            refine ⟨PreAbstractSimplicialComplex.deletion_le
                (by rw [hdelKU, ← hN_er_eq]; exact hG.prop), fun τ hτK hGτ ↦ ?_⟩
            have hτle := hN_U_rk ▸ card_le_rank_of_mem_sup (hF'card.trans hN_U_rk.symm) hτK
            exact (Finset.eq_of_subset_of_card_le hGτ (hGcard ▸ hτle)).symm.le
        exact PreAbstractSimplicialComplex.IsVertexDecomposable.step KU u hshed
          (hdelKU ▸ hih) (hlkKU ▸ (N_U ／ {u}).isVertexDecomposable_indepComplex)
      · have heq : N_U.indepComplex = (N ↾ ((U.erase u : Finset α) : Set α)).indepComplex := by
          rw [← hN_er_eq, ← indepComplex_deletion_singleton]
          refine SetLike.ext fun σ ↦ ?_
          rw [PreAbstractSimplicialComplex.mem_deletion, mem_indepComplex_iff,
            Finset.singleton_subset_iff]
          exact ⟨fun hσ ↦ ⟨hσ, fun huσ ↦ hunl (hσ.2.isNonloop_of_mem huσ)⟩, And.left⟩
        rw [heq]; exact hih

/-- **Unconditional vertex decomposability under fullness-extension**: without requiring
`V.card = M.rank + 1 ∨ M.IsCircuit (F : Set α)`, the
precomplex `M.indepComplex ⊔ simplex F` is always vertex decomposable. -/
theorem isVertexDecomposable_sup_simplex_of_forall_delete_isBase [DecidableEq α]
    {M : Matroid α} [M.Finite] [M.RankPos] {V : Finset α} (hV : (V : Set α) = M.E)
    {v : α} (hv : M.IsNonloop v)
    (hfull : ∀ A : Finset α, A ⊆ V.erase v → A.card = M.rank → M.IsBase (A : Set α))
    {F : Finset α} (hFV : F ⊆ V) (hFcard : F.card = M.rank) (hvF : v ∈ F)
    (hFnot : ¬ M.IsBase (F : Set α)) :
    (M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F).IsVertexDecomposable := by
  have hr2 : 2 ≤ M.rank := two_le_rank_of_isNonloop_of_not_isBase hv hFcard hvF hFnot
  have hVcard : M.rank + 1 ≤ V.card := rank_add_one_le_card_ground hV hFV hFcard hFnot
  have hVer_card : M.rank ≤ (V.erase v).card := by rw [Finset.card_erase_of_mem (hFV hvF)]; omega
  let F' : Finset α := F.erase v
  have hF'card : F'.card = M.rank - 1 := by rw [Finset.card_erase_of_mem hvF, hFcard]
  have hF'sub : F' ⊆ V.erase v := Finset.erase_subset_erase v hFV
  obtain ⟨w, hw⟩ : ((V.erase v) \ F').Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hF'sub, hF'card]; omega)
  let V_r : Finset α := insert w F'
  have hVr_sub : V_r ⊆ V.erase v := Finset.insert_subset (Finset.mem_sdiff.mp hw).1 hF'sub
  have hVr_card : V_r.card = M.rank := by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw).2, hF'card]; omega
  have hVr_base : M.IsBase (V_r : Set α) := hfull V_r hVr_sub hVr_card
  let K' := M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F
  have hdelK' : PreAbstractSimplicialComplex.deletion K' {v} = (M ＼ {v}).indepComplex := by
    rw [deletion_sup_priv, indepComplex_deletion_singleton]
    refine le_antisymm (sup_le le_rfl fun σ hσ ↦ ?_) le_sup_left
    obtain ⟨hσF, hvσ⟩ := PreAbstractSimplicialComplex.mem_deletion.mp hσ
    obtain ⟨hσne, hσsub⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hσF
    have hσF' : σ ⊆ F' :=
      Finset.subset_erase.mpr ⟨hσsub, fun h ↦ hvσ (Finset.singleton_subset_iff.mpr h)⟩
    exact mem_indepComplex_iff.mpr ⟨hσne, deleteElem_indep_iff.mpr
      ⟨hVr_base.indep.subset (Finset.coe_subset.mpr (hσF'.trans (Finset.subset_insert w F'))),
        fun h ↦ hvσ (Finset.singleton_subset_iff.mpr h)⟩⟩
  have hv_notcol : ¬ M.IsColoop v := fun hcol ↦
    Finset.notMem_erase v V (hVr_sub (hcol.mem_of_isBase hVr_base))
  have hshed : K'.IsSheddingVertex v := by
    rw [PreAbstractSimplicialComplex.isSheddingVertex_iff]
    refine ⟨PreAbstractSimplicialComplex.mem_vertices.mpr
        (PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl (mem_indepComplex_iff.mpr
          ⟨Finset.singleton_nonempty v, by simpa using hv.indep⟩))),
      fun hbot ↦ ?_, fun G hG ↦ ?_⟩
    · have hmem : V_r ∈ PreAbstractSimplicialComplex.deletion K' {v} := by
        rw [hdelK']
        exact mem_indepComplex_iff.mpr ⟨Finset.card_pos.mp (by rw [hVr_card]; omega),
          deleteElem_indep_iff.mpr ⟨hVr_base.indep, fun h ↦ Finset.notMem_erase v V (hVr_sub h)⟩⟩
      exact (hbot ▸ hmem).elim
    · rw [hdelK', ← indepComplex_deletion_singleton] at hG
      have hGbase : M.IsBase (G : Set α) := (indepComplex_maximal_iff M).mp
        ((hv.isSheddingVertex_indepComplex hv_notcol).maximal_of_maximal_deletion hG)
      have hGcard : G.card = M.rank := by rw [← ncard_coe_finset, hGbase.ncard_eq_rank]
      exact ⟨PreAbstractSimplicialComplex.mem_sup.mpr
          (Or.inl (PreAbstractSimplicialComplex.deletion_le hG.prop)),
        fun τ hτK hGτ ↦ (Finset.eq_of_subset_of_card_le hGτ
          (hGcard ▸ card_le_rank_of_mem_sup hFcard hτK)).symm.le⟩
  have hlkK' : PreAbstractSimplicialComplex.link K' {v} =
      (M ／ {v}).indepComplex ⊔ PreAbstractSimplicialComplex.simplex F' := by
    rw [link_sup_priv, indepComplex_link_singleton hv]
    congr 1
    refine SetLike.ext fun σ ↦ ?_
    rw [PreAbstractSimplicialComplex.mem_link_nonempty, PreAbstractSimplicialComplex.mem_simplex,
      PreAbstractSimplicialComplex.mem_simplex]
    exact ⟨fun ⟨hσne, hdis, _, hsub⟩ ↦ ⟨hσne, Finset.subset_erase.mpr
        ⟨Finset.subset_union_left.trans hsub, Finset.disjoint_singleton_right.mp hdis⟩⟩,
      fun ⟨hσne, hσF'⟩ ↦ ⟨hσne, Finset.disjoint_singleton_right.mpr
          (fun h ↦ Finset.notMem_erase v F (hσF' h)),
        hσne.mono Finset.subset_union_left, Finset.union_subset
          (hσF'.trans (Finset.erase_subset v F)) (Finset.singleton_subset_iff.mpr hvF)⟩⟩
  let N : Matroid α := M ／ {v}
  have : N.Finite := inferInstance
  have hN_rank : N.rank = M.rank - 1 := by
    have h := hv.contractElem_rank_add_one_eq; change N.rank + 1 = M.rank at h; omega
  have : N.RankPos := ⟨fun h0 ↦ by have hr0 := h0.ncard_eq_rank; rw [ncard_empty] at hr0; omega⟩
  have hN_rk_Vr : N.rk (V_r : Set α) = N.rank := by
    have h1 := M.contract_rk_add_rk_eq {v} (V_r : Set α)
    have hrk_v : M.rk {v} = 1 := by rw [hv.indep.rk_eq_ncard, ncard_singleton]
    have hrk_ins : M.rk ((V_r : Set α) ∪ {v}) = M.rank := le_antisymm (M.rk_le_rank _) (by
      have hVr_rk : M.rk (V_r : Set α) = M.rank := by
        rw [hVr_base.indep.rk_eq_ncard, hVr_base.ncard_eq_rank]
      exact hVr_rk ▸ M.rk_mono subset_union_left)
    change N.rk (V_r : Set α) + M.rk {v} = M.rk ((V_r : Set α) ∪ {v}) at h1; omega
  have hN_eq : N ↾ ((V.erase v : Finset α) : Set α) = N := by
    rw [restrict_eq_self_iff]; simp [N, Finset.coe_erase, hV]
  have hlk_vd : (PreAbstractSimplicialComplex.link K' {v}).IsVertexDecomposable := by
    rw [hlkK']
    change (N.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F').IsVertexDecomposable
    rw [← hN_eq]
    exact isVertexDecomposable_restrict_sup_simplex (N := N) (V₀ := V.erase v)
      (Finset.subset_insert w F') (hF'card.trans hN_rank.symm)
      (by rw [hVr_card, hN_rank]; omega) hN_rk_Vr
      ((V.erase v \ V_r).card) (V.erase v) hVr_sub Finset.Subset.rfl le_rfl
  exact PreAbstractSimplicialComplex.IsVertexDecomposable.step K' v hshed
    (hdelK' ▸ (M ＼ {v}).isVertexDecomposable_indepComplex) hlk_vd

end FullnessExtension

end Matroid

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Positive witness: `U_{2, 4}` on `Fin 4` has a vertex-decomposable independence complex. -/
theorem Matroid.isVertexDecomposable_indepComplex_unif_two_four :
    (Matroid.unif 2 4).indepComplex.IsVertexDecomposable :=
  (Matroid.unif 2 4).isVertexDecomposable_indepComplex

/-- Negative witness: `disjointTwoEdges` on `Fin 4` is not a matroid complex. -/
theorem PreAbstractSimplicialComplex.not_isMatroidComplex_disjointTwoEdges :
    ¬ disjointTwoEdges.IsMatroidComplex := fun h ↦
  not_isVertexDecomposable_disjointTwoEdges h.isVertexDecomposable

namespace Matroid

/-- Jay Schweig's nonexample on `Fin 5`: the rank-`3` cone with apex `0` over `U_{2, 4}` on
`{1, 2, 3, 4}`, having bases `{012, 013, 014, 023, 024, 034}`. -/
def schweigNonexampleMatroid : Matroid (Fin 5) :=
  (freeOn ({0} : Set (Fin 5))).disjointSum (unifOn ({1, 2, 3, 4} : Set (Fin 5)) 2)
    (by
      rw [freeOn_ground, unifOn_ground, disjoint_singleton_left]
      rintro (h | h | h | h) <;> exact absurd h (by decide))

/-- Definitional formula for `Matroid.schweigNonexampleMatroid`. -/
theorem schweigNonexampleMatroid_def :
    schweigNonexampleMatroid =
      (freeOn ({0} : Set (Fin 5))).disjointSum (unifOn ({1, 2, 3, 4} : Set (Fin 5)) 2)
        (by
          rw [freeOn_ground, unifOn_ground, disjoint_singleton_left]
          rintro (h | h | h | h) <;> exact absurd h (by decide)) := rfl

/-- The ground set of `schweigNonexampleMatroid` is `Set.univ : Set (Fin 5)`. -/
@[simp]
theorem schweigNonexampleMatroid_ground : schweigNonexampleMatroid.E = Set.univ := by
  rw [schweigNonexampleMatroid_def, disjointSum_ground_eq, freeOn_ground, unifOn_ground]
  ext x; fin_cases x <;> decide

/-- Characterization of bases of `schweigNonexampleMatroid`: `B` is a base iff `0 ∈ B` and
`B.encard = 3`. -/
theorem schweigNonexampleMatroid_isBase_iff {B : Set (Fin 5)} :
    schweigNonexampleMatroid.IsBase B ↔ (0 : Fin 5) ∈ B ∧ B.encard = 3 := by
  rw [schweigNonexampleMatroid_def, disjointSum_isBase_iff, freeOn_ground, unifOn_ground,
    freeOn_isBase_iff, unifOn_isBase_iff_of_le (by
      rw [← (Set.toFinite _).cast_ncard_eq,
        show ({1, 2, 3, 4} : Set (Fin 5)).ncard = 4 from by simp]
      decide)]
  have hdis : Disjoint {(0 : Fin 5)} (B ∩ {1, 2, 3, 4}) :=
    disjoint_singleton_left.mpr fun h ↦
      (by decide : (0 : Fin 5) ∉ ({1, 2, 3, 4} : Set (Fin 5))) h.2
  have hBun_sub : B ⊆ {(0 : Fin 5)} ∪ {1, 2, 3, 4} := fun x _ ↦ by fin_cases x <;> simp
  constructor
  · rintro ⟨h0, ⟨_, h2⟩, _⟩
    have h0mem : (0 : Fin 5) ∈ B := (h0 ▸ mem_singleton 0).1
    have hBun : B = {(0 : Fin 5)} ∪ (B ∩ {1, 2, 3, 4}) := by ext x; fin_cases x <;> simp_all
    exact ⟨h0mem, by rw [hBun, encard_union_eq hdis, encard_singleton, h2]; decide⟩
  · rintro ⟨h0mem, h3⟩
    have h0eq : B ∩ {0} = {0} := by ext x; simp [h0mem]
    have hBun : B = {(0 : Fin 5)} ∪ (B ∩ {1, 2, 3, 4}) := by ext x; fin_cases x <;> simp_all
    have h2 : (B ∩ {1, 2, 3, 4}).encard = 2 := by
      have hc := congrArg Set.encard hBun
      rw [h3, encard_union_eq hdis, encard_singleton] at hc
      have hfin : (B ∩ {1, 2, 3, 4}).Finite := Set.toFinite _
      rw [← hfin.cast_ncard_eq] at hc ⊢
      have h1 : 1 + (B ∩ {1, 2, 3, 4}).ncard = 3 := by
        exact_mod_cast hc.symm
      rw [show (B ∩ {1, 2, 3, 4}).ncard = 2 by omega]; rfl
    exact ⟨h0eq, ⟨inter_subset_right, h2⟩, hBun_sub⟩

/-- Explicit six-element list of bases of `schweigNonexampleMatroid`. -/
theorem schweigNonexampleMatroid_isBase_mem_iff {B : Set (Fin 5)} :
    schweigNonexampleMatroid.IsBase B ↔
      B ∈ ({({0, 1, 2} : Set (Fin 5)), {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}} :
        Set (Set (Fin 5))) := by
  rw [schweigNonexampleMatroid_isBase_iff]
  have hfin : B.Finite := Set.toFinite B
  rw [← hfin.cast_ncard_eq]
  constructor
  · rintro ⟨h0, h3⟩
    have h3' : hfin.toFinset.card = 3 := by
      rw [← ncard_coe_finset, hfin.coe_toFinset]; exact Nat.cast_inj.mp h3
    have h0' : (0 : Fin 5) ∈ hfin.toFinset := hfin.mem_toFinset.mpr h0
    have h2 : (hfin.toFinset.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0', h3']
    obtain ⟨a, b, hab, her⟩ := Finset.card_eq_two.mp h2
    have hS : hfin.toFinset = {0, a, b} := by rw [← Finset.insert_erase h0', her]
    have ha0 : a ≠ 0 := fun h ↦
      Finset.notMem_erase 0 hfin.toFinset (by rw [her, h]; simp)
    have hb0 : b ≠ 0 := fun h ↦
      Finset.notMem_erase 0 hfin.toFinset (by rw [her, h]; simp)
    have hin : hfin.toFinset ∈ ({({0, 1, 2} : Finset (Fin 5)), {0, 1, 3}, {0, 1, 4},
        {0, 2, 3}, {0, 2, 4}, {0, 3, 4}} : Finset (Finset (Fin 5))) := by
      rw [hS]
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl ha0
        | exact absurd rfl hb0
        | exact absurd rfl hab
        | decide
    rcases by simpa using hin with h | h | h | h | h | h <;> rw [← hfin.coe_toFinset, h] <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by simp⟩

/-- `schweigNonexampleMatroid` has rank `3`. -/
@[simp]
theorem schweigNonexampleMatroid_rank : schweigNonexampleMatroid.rank = 3 := by
  have hB : schweigNonexampleMatroid.IsBase (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) :=
    schweigNonexampleMatroid_isBase_mem_iff.mpr (Or.inl (by simp))
  rw [← hB.ncard_eq_rank, ncard_coe_finset]; decide

/-- `schweigNonexampleMatroid` has positive rank. -/
instance instRankPosSchweigNonexampleMatroid : schweigNonexampleMatroid.RankPos :=
  ⟨fun h0 ↦ by have := h0.ncard_eq_rank; simp at this⟩

/-- Adding any missing `3`-subset `F` to `schweigNonexampleMatroid.indepComplex` fails
`IsMatroidComplex`. -/
theorem not_isMatroidComplex_schweigNonexampleMatroid_sup_simplex {F : Finset (Fin 5)}
    (hFcard : F.card = 3) (hFnot : ¬ schweigNonexampleMatroid.IsBase (F : Set (Fin 5))) :
    ¬ (schweigNonexampleMatroid.indepComplex ⊔
        PreAbstractSimplicialComplex.simplex F).IsMatroidComplex := by
  intro hmat
  have h0notF : (0 : Fin 5) ∉ F := fun h0 ↦ hFnot (schweigNonexampleMatroid_isBase_iff.mpr
    ⟨h0, by rw [← (Set.toFinite _).cast_ncard_eq, ncard_coe_finset, hFcard]; rfl⟩)
  have hFsub : F ⊆ ({1, 2, 3, 4} : Finset (Fin 5)) := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ h0notF (h ▸ hz); fin_cases z <;> simp_all
  obtain ⟨z, hz⟩ : (({1, 2, 3, 4} : Finset (Fin 5)) \ F).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hFsub, hFcard]; decide)
  have hz_mem : z ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hz).1
  have hznotF : z ∉ F := (Finset.mem_sdiff.mp hz).2
  have hz0 : z ≠ 0 := fun h ↦
    (by decide : (0 : Fin 5) ∉ ({1, 2, 3, 4} : Finset (Fin 5))) (h ▸ hz_mem)
  obtain ⟨w, hwF⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
  have hw0 : (0 : Fin 5) ≠ w := fun h ↦ h0notF (h ▸ hwF)
  have hzw : z ≠ w := fun h ↦ hznotF (h ▸ hwF)
  let G : Finset (Fin 5) := {0, z, w}
  have hGcard : G.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hz0.symm, hw0]), Finset.card_pair hzw]
  have hGbase : schweigNonexampleMatroid.IsBase (G : Set (Fin 5)) :=
    schweigNonexampleMatroid_isBase_iff.mpr ⟨by simp [G], by
      rw [← (Set.toFinite _).cast_ncard_eq, ncard_coe_finset, hGcard]; rfl⟩
  let K := schweigNonexampleMatroid.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F
  have hKcard : ∀ τ ∈ K, τ.card ≤ 3 := fun τ hτ ↦
    schweigNonexampleMatroid_rank ▸ card_le_rank_of_mem_sup (by simp [hFcard]) hτ
  have hGmax : Maximal (· ∈ K) G :=
    ⟨PreAbstractSimplicialComplex.mem_sup.mpr (Or.inl (mem_indepComplex_iff.mpr
        ⟨Finset.coe_nonempty.mp hGbase.nonempty, hGbase.indep⟩)),
      fun τ hτK hGτ ↦ (Finset.eq_of_subset_of_card_le hGτ (hGcard ▸ hKcard τ hτK)).symm.le⟩
  have hFmax : Maximal (· ∈ K) F :=
    ⟨PreAbstractSimplicialComplex.mem_sup.mpr (Or.inr
        (PreAbstractSimplicialComplex.self_mem_simplex.mpr ⟨w, hwF⟩)),
      fun τ hτK hFτ ↦ (Finset.eq_of_subset_of_card_le hFτ (hFcard ▸ hKcard τ hτK)).symm.le⟩
  obtain ⟨y, hy, hmax⟩ := hmat.exchange hGmax hFmax (Finset.mem_sdiff.mpr ⟨by simp [G], h0notF⟩)
  have h0er : (0 : Fin 5) ∉ insert y (G.erase 0) := fun h ↦
    (Finset.mem_insert.mp h).elim (fun h0 ↦ h0notF (h0 ▸ (Finset.mem_sdiff.mp hy).1))
      (Finset.notMem_erase 0 G)
  have hcard3 : (insert y (G.erase 0)).card = 3 := by
    rw [Finset.card_insert_of_notMem
        (fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.erase_subset 0 G h)),
      Finset.card_erase_of_mem (by simp [G]), hGcard]
  rcases PreAbstractSimplicialComplex.mem_sup.mp hmax.prop with hM | hF
  · have hb := isBase_of_indep_of_card_eq_rank (mem_indepComplex_iff.mp hM).2
      (by rw [schweigNonexampleMatroid_rank]; exact hcard3)
    exact h0er ((schweigNonexampleMatroid_isBase_iff.mp hb).1)
  · exact hznotF ((PreAbstractSimplicialComplex.mem_simplex.mp hF).2
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz0, by simp [G]⟩)))

end Matroid

end Witnesses

