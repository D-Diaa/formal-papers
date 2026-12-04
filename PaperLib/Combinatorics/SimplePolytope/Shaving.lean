module

public import PaperLib.Combinatorics.SimplePolytope.Basic
public import Mathlib.Data.Finset.Option

/-!
# Combinatorial Face Shaving, Cut-Off Polytopes, Flagness, and Cube-Shaving Classes

Combinatorial face shaving (`CombPolytope.shaveFace`) on facet-intersection nerves of simple
combinatorial polytopes, the combinatorial cut-off piece (`CombPolytope.shaveCutOff`), face-link
classifications (`face {none}`, `face (insertNone I)`, `face (I.map some)`), preservation of
simplicity via the Eulerian sphere link condition, preservation of flagness under codimension-`2`
shavings with a sharp `3`-cube vertex-shaving counterexample, congruence under combinatorial
equivalences and Cartesian products, and the iterated codimension-`2` cube-shaving classes
`IsObtainedByCodimTwoShavings`, `IsRawCubeShaving`, and `InCubeShavingClass`.

## Main declarations

- `CombPolytope.shaveFace`, `shaveFace_def`, `dim_shaveFace`, `mem_nerve_shaveFace_iff`,
  `mem_nerve_shaveFace_map_some_iff`, `mem_nerve_shaveFace_insert_none_iff`,
  `IsDownwardClosed.shaveFace`, `shaveFace_mapEquiv`, `IsCombEquiv.shaveFace`.
- `CombPolytope.isCutOffFacet`, `CutOffFacet`, `shaveCutOff`, `shaveCutOff_def`,
  `isCombEquiv_shaveCutOff_prod_simplex`.
- `CombPolytope.isCombEquiv_face_insertNone_shaveFace`,
  `isCombEquiv_face_insertNone_shaveFace_of_sdiff_card_eq_one`,
  `isCombEquiv_face_singleton_none_shaveFace`,
  `IsSimpleCombPolytope.isCombEquiv_face_singleton_none_shaveFace`.
- `CombPolytope.IsSimpleCombPolytope.shaveFace`, `IsFlagPolytope.shaveFace`,
  `not_isFlagPolytope_shaveFace_cubeCombPolytope_three_vertex`.
- `CombPolytope.isCombEquiv_shaveFace_prod_left`, `isCombEquiv_shaveFace_prod_right`,
  `isCombEquiv_face_map_some_shaveFace_of_union_notMem`,
  `isCombEquiv_face_map_some_shaveFace_of_sdiff_card_eq_one`,
  `isCombEquiv_face_map_some_shaveFace_of_two_le_sdiff_card`.
- `CombPolytope.IsObtainedByCodimTwoShavings`, `IsRawCubeShaving`, `InCubeShavingClass`,
  `InCubeShavingClass.isSimpleCombPolytope`, `InCubeShavingClass.isFlagPolytope`,
  `InCubeShavingClass.prod`, `InCubeShavingClass.face`, and `[Nontrivial]` separation witnesses.
-/

public section

namespace CombPolytope

/-! ### 1. Combinatorial face shaving and nerve criterion -/

section ShaveFaceDef

variable {F G : Type*}

private theorem isCombEquiv_of_nerve_iff {P : CombPolytope F} {Q : CombPolytope G} (e : F ≃ G)
    (hdim : P.dim = Q.dim)
    (hnerve : ∀ K : Finset G, K.map e.symm.toEmbedding ∈ P.nerve ↔ K ∈ Q.nerve) :
    IsCombEquiv P Q :=
  isCombEquiv_iff.mpr ⟨⟨e, hdim, by ext K; · rw [dim_mapEquiv]; exact hdim
                                    · rw [mem_nerve_mapEquiv_iff]; exact hnerve K⟩⟩

private theorem eq_insertNone_eraseNone_of_mem {K : Finset (Option F)} (h : none ∈ K) :
    K = Finset.insertNone K.eraseNone := by
  classical rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem h]

private theorem eq_map_some_eraseNone_of_notMem {K : Finset (Option F)} (h : none ∉ K) :
    K = K.eraseNone.map Function.Embedding.some := by
  classical rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem h]

private theorem not_eq_univ_iff_card_le {α : Type*} [Fintype α] {n : ℕ}
    (hcard : Fintype.card α = n + 1) (S : Finset α) : ¬ S = Finset.univ ↔ S.card ≤ n := by
  have hle : S.card ≤ n + 1 := hcard ▸ Finset.card_le_univ S
  rw [← Finset.card_eq_iff_eq_univ, hcard]; omega

/-- The combinatorial shaving `P.shaveFace σ` on `Option F` obtained by shaving the face defined
by `σ : Finset F`. The fresh facet is `none` and old facets are `some f`. -/
def shaveFace [DecidableEq F] (P : CombPolytope F) (σ : Finset F) : CombPolytope (Option F) where
  dim := P.dim
  nerve :=
    (P.nerve.filter fun τ ↦ ¬ σ ⊆ τ).map
      (Finset.mapEmbedding Function.Embedding.some).toEmbedding ∪
    ((P.nerve.biUnion Finset.powerset).filter fun τ ↦ ¬ σ ⊆ τ ∧ τ ∪ σ ∈ P.nerve).map
      Finset.insertNone.toEmbedding

/-- Definitional characterization of `CombPolytope.shaveFace`. -/
theorem shaveFace_def [DecidableEq F] (P : CombPolytope F) (σ : Finset F) :
    P.shaveFace σ =
      ⟨P.dim,
        (P.nerve.filter fun τ ↦ ¬ σ ⊆ τ).map
          (Finset.mapEmbedding Function.Embedding.some).toEmbedding ∪
        ((P.nerve.biUnion Finset.powerset).filter fun τ ↦ ¬ σ ⊆ τ ∧ τ ∪ σ ∈ P.nerve).map
          Finset.insertNone.toEmbedding⟩ := by rfl

/-- Shaving a face preserves combinatorial dimension. -/
@[simp, grind =]
theorem dim_shaveFace [DecidableEq F] (P : CombPolytope F) (σ : Finset F) :
    (P.shaveFace σ).dim = P.dim := by rfl

/-- Facet-intersection criterion in `P.shaveFace σ`. -/
@[simp, grind =]
theorem mem_nerve_shaveFace_iff [DecidableEq F] {P : CombPolytope F} {σ : Finset F}
    {K : Finset (Option F)} :
    K ∈ (P.shaveFace σ).nerve ↔
      (none ∉ K ∧ ¬ σ ⊆ K.eraseNone ∧ K.eraseNone ∈ P.nerve) ∨
      (none ∈ K ∧ ¬ σ ⊆ K.eraseNone ∧ K.eraseNone ∪ σ ∈ P.nerve) := by
  simp only [shaveFace, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_powerset, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  refine ⟨?_, ?_⟩
  · rintro (⟨τ, ⟨hτ, hστ⟩, rfl⟩ | ⟨τ, ⟨_, hστ, hτσ⟩, rfl⟩)
    · exact Or.inl ⟨by simp, by simpa using hστ, by simpa using hτ⟩
    · exact Or.inr ⟨Finset.none_mem_insertNone, by simpa using hστ, by simpa using hτσ⟩
  · rintro (⟨hnone, hστ, hτ⟩ | ⟨hnone, hστ, hτσ⟩)
    · exact Or.inl ⟨K.eraseNone, ⟨hτ, hστ⟩, (eq_map_some_eraseNone_of_notMem hnone).symm⟩
    · exact Or.inr ⟨K.eraseNone, ⟨⟨K.eraseNone ∪ σ, hτσ, Finset.subset_union_left⟩, hστ, hτσ⟩,
        (eq_insertNone_eraseNone_of_mem hnone).symm⟩

/-- A subset of old facets `S.map some` lies in `(P.shaveFace σ).nerve` iff `S ∈ P.nerve` and
`¬ σ ⊆ S`. -/
@[grind =]
theorem mem_nerve_shaveFace_map_some_iff [DecidableEq F] {P : CombPolytope F} {σ S : Finset F} :
    S.map Function.Embedding.some ∈ (P.shaveFace σ).nerve ↔ S ∈ P.nerve ∧ ¬ σ ⊆ S := by
  rw [mem_nerve_shaveFace_iff]; simp [and_comm]

/-- A subset `insert none (S.map some)` lies in `(P.shaveFace σ).nerve` iff `¬ σ ⊆ S` and
`S ∪ σ ∈ P.nerve`. -/
@[grind =]
theorem mem_nerve_shaveFace_insert_none_iff [DecidableEq F] {P : CombPolytope F} {σ S : Finset F} :
    insert none (S.map Function.Embedding.some) ∈ (P.shaveFace σ).nerve ↔
      ¬ σ ⊆ S ∧ S ∪ σ ∈ P.nerve := by
  have hins : insert none (S.map Function.Embedding.some) = Finset.insertNone S := by
    ext (_ | x) <;> simp
  rw [hins, mem_nerve_shaveFace_iff]; simp

/-- Equivalently in `Finset.insertNone` form. -/
@[grind =]
theorem mem_nerve_shaveFace_insertNone_iff [DecidableEq F] {P : CombPolytope F} {σ S : Finset F} :
    Finset.insertNone S ∈ (P.shaveFace σ).nerve ↔ ¬ σ ⊆ S ∧ S ∪ σ ∈ P.nerve := by
  rw [mem_nerve_shaveFace_iff]; simp

/-- No face in `(P.shaveFace σ).nerve` contains all old facets of `σ`. -/
theorem not_subset_eraseNone_of_mem_nerve_shaveFace [DecidableEq F] {P : CombPolytope F}
    {σ : Finset F} {K : Finset (Option F)} (hK : K ∈ (P.shaveFace σ).nerve) :
    ¬ σ ⊆ K.eraseNone :=
  (mem_nerve_shaveFace_iff.mp hK).elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)

/-- Removing `none` from a face in `(P.shaveFace σ).nerve` yields a face of `P`. -/
theorem eraseNone_mem_nerve_of_mem_nerve_shaveFace [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsDownwardClosed) {σ : Finset F} {K : Finset (Option F)}
    (hK : K ∈ (P.shaveFace σ).nerve) : K.eraseNone ∈ P.nerve :=
  (mem_nerve_shaveFace_iff.mp hK).elim (fun h ↦ h.2.2) fun h ↦
    isDownwardClosed_iff.mp hP h.2.2 Finset.subset_union_left

/-- Combinatorial face shaving preserves downward closure. -/
theorem IsDownwardClosed.shaveFace [DecidableEq F] {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (σ : Finset F) : (P.shaveFace σ).IsDownwardClosed :=
  isDownwardClosed_iff.mpr fun K₁ K₂ hK₁ hsub ↦ by
    have hesub := Finset.eraseNone.monotone hsub
    have hnot : ¬ σ ⊆ K₂.eraseNone := fun h ↦
      not_subset_eraseNone_of_mem_nerve_shaveFace hK₁ (h.trans hesub)
    rw [mem_nerve_shaveFace_iff] at hK₁ ⊢
    by_cases hnone : none ∈ K₂
    · exact hK₁.elim (fun h ↦ (h.1 (hsub hnone)).elim) fun h ↦ Or.inr ⟨hnone, hnot,
        isDownwardClosed_iff.mp hP h.2.2 (Finset.union_subset_union_left hesub)⟩
    · exact Or.inl ⟨hnone, hnot, hK₁.elim (fun h ↦ isDownwardClosed_iff.mp hP h.2.2 hesub)
        fun h ↦ isDownwardClosed_iff.mp hP h.2.2 (hesub.trans Finset.subset_union_left)⟩

private theorem card_le_dim_shaveFace [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsDownwardClosed) (hcard : ∀ τ ∈ P.nerve, τ.card ≤ P.dim) (σ : Finset F)
    {K : Finset (Option F)} (hK : K ∈ (P.shaveFace σ).nerve) : K.card ≤ P.dim := by
  by_cases hnone : none ∈ K
  · rw [eq_insertNone_eraseNone_of_mem hnone] at hK ⊢
    obtain ⟨hnot, hunion⟩ := mem_nerve_shaveFace_insertNone_iff.mp hK
    have := hcard _ hunion; have := (Finset.sdiff_nonempty.mpr hnot).card_pos
    have : (K.eraseNone ∪ σ).card = K.eraseNone.card + (σ \ K.eraseNone).card := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    rw [Finset.card_insertNone]; omega
  · rw [eq_map_some_eraseNone_of_notMem hnone, Finset.card_map]
    exact hcard _ (eraseNone_mem_nerve_of_mem_nerve_shaveFace hP hK)

/-- Relabeling facets commutes with combinatorial face shaving. -/
theorem shaveFace_mapEquiv [DecidableEq F] [DecidableEq G] (P : CombPolytope F) (e : F ≃ G)
    (σ : Finset F) :
    (P.mapEquiv e).shaveFace (σ.map e.toEmbedding) =
      (P.shaveFace σ).mapEquiv (Equiv.optionCongr e) := by
  ext K; · simp [dim_shaveFace, dim_mapEquiv]
  · rw [mem_nerve_mapEquiv_iff, mem_nerve_shaveFace_iff, mem_nerve_shaveFace_iff]
    have herase : (K.map (Equiv.optionCongr e).symm.toEmbedding).eraseNone =
        K.eraseNone.map e.symm.toEmbedding := by
      ext x; simp only [Finset.mem_eraseNone, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, hyK, hy⟩ ↦ ⟨e x, by
            have hy' : y = some (e x) := (Equiv.symm_apply_eq (Equiv.optionCongr e)).mp hy
            rwa [← hy'], e.symm_apply_apply x⟩,
        fun ⟨y, hyK, hy⟩ ↦ ⟨some y, hyK, by rw [← hy]; rfl⟩⟩
    have hsub : σ.map e.toEmbedding ⊆ K.eraseNone ↔ σ ⊆ K.eraseNone.map e.symm.toEmbedding := by
      simp only [Finset.subset_iff, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h x hx ↦ ⟨e x, h ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩,
        fun h y ⟨x, hx, hxy⟩ ↦ let ⟨z, hz, hzx⟩ := h hx
          (by rw [← hxy, ← hzx, e.apply_symm_apply] : z = y) ▸ hz⟩
    rw [show (none ∈ K.map (Equiv.optionCongr e).symm.toEmbedding ↔ none ∈ K) by simp, herase,
      hsub, mem_nerve_mapEquiv_iff, mem_nerve_mapEquiv_iff,
      show (K.eraseNone ∪ σ.map e.toEmbedding).map e.symm.toEmbedding =
        K.eraseNone.map e.symm.toEmbedding ∪ σ by ext x; simp]

/-- Combinatorial equivalence is congruent under face shaving. -/
theorem IsCombEquiv.shaveFace [DecidableEq F] [DecidableEq G] {P : CombPolytope F}
    {Q : CombPolytope G} (e : CombEquiv P Q) (σ : Finset F) :
    IsCombEquiv (P.shaveFace σ) (Q.shaveFace (σ.map e.facetEquiv.toEmbedding)) :=
  isCombEquiv_iff.mpr ⟨⟨Equiv.optionCongr e.facetEquiv, e.dim_eq,
    by rw [← shaveFace_mapEquiv, e.map_nerve]⟩⟩

end ShaveFaceDef

/-! ### 2. Cut-off polytope and new-facet product equivalences -/

section CutOffAndNewFacet

variable {F : Type*} [DecidableEq F]

/-- Predicate picking out facets of the combinatorial cut-off piece `P'` for `σ` in `P`. -/
def isCutOffFacet (P : CombPolytope F) (σ : Finset F) : Option F → Prop
  | none => True
  | some f => f ∈ σ ∨ insert f σ ∈ P.nerve

/-- Definitional characterization of `CombPolytope.isCutOffFacet`. -/
theorem isCutOffFacet_def (P : CombPolytope F) (σ : Finset F) (w : Option F) :
    P.isCutOffFacet σ w = match w with | none => True | some f => f ∈ σ ∨ insert f σ ∈ P.nerve :=
  by rfl

@[simp]
theorem isCutOffFacet_none (P : CombPolytope F) (σ : Finset F) : P.isCutOffFacet σ none := trivial

@[simp, grind =]
theorem isCutOffFacet_some_iff (P : CombPolytope F) (σ : Finset F) (f : F) :
    P.isCutOffFacet σ (some f) ↔ f ∈ σ ∨ insert f σ ∈ P.nerve := Iff.rfl

/-- Decidability of `CombPolytope.isCutOffFacet`. -/
instance instDecidablePredIsCutOffFacet (P : CombPolytope F) (σ : Finset F) :
    DecidablePred (P.isCutOffFacet σ)
  | none => isTrue (isCutOffFacet_none P σ)
  | some f => decidable_of_iff (f ∈ σ ∨ insert f σ ∈ P.nerve) (isCutOffFacet_some_iff P σ f).symm

/-- Facets of the combinatorial cut-off piece `P'` obtained when shaving `σ` in `P`. -/
abbrev CutOffFacet (P : CombPolytope F) (σ : Finset F) : Type _ :=
  {w : Option F // P.isCutOffFacet σ w}

/-- Combinatorial cut-off polytope `P'` obtained by intersecting `P` with the halfspace containing
the shaved face `G_σ`. -/
def shaveCutOff (P : CombPolytope F) (σ : Finset F) : CombPolytope (CutOffFacet P σ) where
  dim := P.dim
  nerve :=
    ((Finset.insertNone (P.nerve.biUnion id ∪ σ)).powerset.filter fun S ↦
      ¬ Finset.insertNone σ ⊆ S ∧ S.eraseNone ∪ σ ∈ P.nerve).image fun S ↦
        S.subtype (P.isCutOffFacet σ)

/-- Definitional characterization of `CombPolytope.shaveCutOff`. -/
theorem shaveCutOff_def (P : CombPolytope F) (σ : Finset F) :
    P.shaveCutOff σ =
      ⟨P.dim,
        ((Finset.insertNone (P.nerve.biUnion id ∪ σ)).powerset.filter fun S ↦
          ¬ Finset.insertNone σ ⊆ S ∧ S.eraseNone ∪ σ ∈ P.nerve).image fun S ↦
            S.subtype (P.isCutOffFacet σ)⟩ := by rfl

/-- Dimension of `P.shaveCutOff σ`. -/
@[simp, grind =]
theorem dim_shaveCutOff (P : CombPolytope F) (σ : Finset F) :
    (P.shaveCutOff σ).dim = P.dim := by rfl

/-- Membership in `(P.shaveCutOff σ).nerve` for a downward-closed polytope `P`. -/
@[simp, grind =]
theorem mem_nerve_shaveCutOff_iff {P : CombPolytope F} (hP : P.IsDownwardClosed) {σ : Finset F}
    {K : Finset (CutOffFacet P σ)} :
    K ∈ (P.shaveCutOff σ).nerve ↔
      ¬ Finset.insertNone σ ⊆ K.map (Function.Embedding.subtype _) ∧
        (K.map (Function.Embedding.subtype _)).eraseNone ∪ σ ∈ P.nerve := by
  simp only [shaveCutOff, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨S, ⟨_, hnot, hmem⟩, hEq⟩ ↦ ?_, fun ⟨hnot, hmem⟩ ↦ ?_⟩
  · subst hEq
    have hsub : (S.subtype (P.isCutOffFacet σ)).map (Function.Embedding.subtype _) ⊆ S :=
      fun _ hw ↦ let ⟨_, hy, h⟩ := Finset.mem_map.mp hw; h ▸ Finset.mem_subtype.mp hy
    exact ⟨fun h ↦ hnot (h.trans hsub), isDownwardClosed_iff.mp hP hmem
      (Finset.union_subset_union_left (Finset.eraseNone.monotone hsub))⟩
  · refine ⟨K.map (Function.Embedding.subtype _), ⟨fun w hw ↦ ?_, hnot, hmem⟩, by
      ext y; simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype,
        Subtype.coe_inj, exists_eq_right]⟩
    obtain ⟨⟨_ | f, hf⟩, _, rfl⟩ := Finset.mem_map.mp hw
    · exact Finset.none_mem_insertNone
    · exact Finset.some_mem_insertNone.mpr (((isCutOffFacet_some_iff P σ f).mp hf).elim
        (Finset.mem_union_right _) fun hfin ↦ Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨insert f σ, hfin, Finset.mem_insert_self f σ⟩))

private def cutOffFacetEquiv (P : CombPolytope F) (σ : Finset F) :
    FaceFacet P σ ⊕ {w : Option F // w ∈ Finset.insertNone σ} ≃ CutOffFacet P σ where
  toFun
    | Sum.inl u => ⟨some u.1, (isCutOffFacet_some_iff P σ u.1).mpr (Or.inr u.2.2)⟩
    | Sum.inr w => ⟨w.1, match hw : w.1 with
        | none => isCutOffFacet_none P σ
        | some f => (isCutOffFacet_some_iff P σ f).mpr
            (Or.inl (Finset.some_mem_insertNone.mp (hw ▸ w.2)))⟩
  invFun w := match hw : w.1 with
    | none => Sum.inr ⟨none, Finset.none_mem_insertNone⟩
    | some f => if hf : f ∈ σ then Sum.inr ⟨some f, Finset.some_mem_insertNone.mpr hf⟩
      else Sum.inl ⟨f, hf, ((isCutOffFacet_some_iff P σ f).mp (hw ▸ w.2)).resolve_left hf⟩
  left_inv
    | Sum.inl u => by simp [u.2.1]
    | Sum.inr ⟨none, _⟩ => rfl
    | Sum.inr ⟨some _, hw⟩ => by simp [Finset.some_mem_insertNone.mp hw]
  right_inv
    | ⟨none, _⟩ => rfl
    | ⟨some f, _⟩ => by by_cases hf : f ∈ σ <;> simp [hf]

/-- Proposition (cut-off piece): for a downward-closed polytope `P` and nonempty `σ` with
`σ.card ≤ P.dim`, `P.shaveCutOff σ` is combinatorially equivalent to
`(P.face σ).prod (simplexCombPolytope σ.card)`. -/
theorem isCombEquiv_shaveCutOff_prod_simplex {P : CombPolytope F} (hP : P.IsDownwardClosed)
    {σ : Finset F} (hσne : σ.Nonempty) (hσdim : σ.card ≤ P.dim) :
    IsCombEquiv (P.shaveCutOff σ) ((P.face σ).prod (simplexCombPolytope σ.card)) := by
  have hc0 : Fintype.card {w : Option F // w ∈ Finset.insertNone σ} = σ.card + 1 := by
    rw [Fintype.card_coe, Finset.card_insertNone]
  let eσ : {w : Option F // w ∈ Finset.insertNone σ} ≃
      Fin (if σ.card = 0 then 0 else σ.card + 1) :=
    Fintype.equivFinOfCardEq (by rw [hc0, ite_eq_right hσne.card_pos.ne'])
  let e := (cutOffFacetEquiv P σ).symm.trans (Equiv.sumCongr (Equiv.refl _) eσ)
  refine isCombEquiv_of_nerve_iff e (by simp [dim_face, dim_prod]; omega) fun K ↦ ?_
  rw [mem_nerve_shaveCutOff_iff hP, mem_nerve_prod_iff, mem_nerve_face_iff hP,
    mem_nerve_simplexCombPolytope_iff]
  let S₁ := K.toLeft; let S₂ := K.toRight.map eσ.symm.toEmbedding
  have hmap : (K.map e.symm.toEmbedding).map (Function.Embedding.subtype _) =
      (S₁.map (Function.Embedding.subtype _)).map Function.Embedding.some ∪
        S₂.map (Function.Embedding.subtype _) := by
    ext w; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
      Function.Embedding.some_apply, Equiv.coe_toEmbedding]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u₁ | i₂, hzK, rfl⟩, rfl⟩
      · exact Or.inl ⟨u₁.1, ⟨u₁, Finset.mem_toLeft.mpr hzK, rfl⟩, rfl⟩
      · exact Or.inr ⟨eσ.symm i₂, Finset.mem_map.mpr ⟨i₂, Finset.mem_toRight.mpr hzK, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ | ⟨_, hw₂, rfl⟩)
      · exact ⟨e.symm (Sum.inl u₁), ⟨Sum.inl u₁, Finset.mem_toLeft.mp hu₁, rfl⟩, rfl⟩
      · obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_map.mp hw₂
        exact ⟨e.symm (Sum.inr i₂), ⟨Sum.inr i₂, Finset.mem_toRight.mp hi₂, rfl⟩, rfl⟩
  have herase : (((S₁.map (Function.Embedding.subtype _)).map Function.Embedding.some ∪
      S₂.map (Function.Embedding.subtype _)).eraseNone) ∪ σ =
      S₁.map (Function.Embedding.subtype _) ∪ σ := by
    ext v; simp only [Finset.mem_union, Finset.mem_eraseNone, Finset.mem_map,
      Function.Embedding.coe_subtype, Function.Embedding.some_apply, Option.some.injEq,
      exists_eq_right]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl fun ⟨w, _, hw⟩ ↦
        Or.inr (Finset.some_mem_insertNone.mp (hw ▸ w.2))) Or.inr, fun h ↦ h.imp Or.inl id⟩
  have hsub : Finset.insertNone σ ⊆
      (S₁.map (Function.Embedding.subtype _)).map Function.Embedding.some ∪
        S₂.map (Function.Embedding.subtype _) ↔ S₂ = Finset.univ := by
    refine ⟨fun hs ↦ Finset.eq_univ_iff_forall.mpr fun ⟨w, hw⟩ ↦
      (Finset.mem_union.mp (hs hw)).elim
        (fun h1 ↦ by
          rcases Finset.mem_map.mp h1 with ⟨v, hv, hEq⟩
          rcases Finset.mem_map.mp hv with ⟨u, _, hu⟩
          have hu' : u.1 = v := by simpa using hu
          have h1' : some u.1 = w := hu'.symm ▸ (by simpa using hEq)
          exact (u.2.1 (Finset.some_mem_insertNone.mp (h1'.symm ▸ hw))).elim)
        (fun h2 ↦ by
          rcases Finset.mem_map.mp h2 with ⟨w', hw', hEq⟩
          have h2' : w' = ⟨w, hw⟩ := Subtype.ext (by simpa using hEq)
          exact h2' ▸ hw'),
      fun hS₂ w hw ↦ Finset.mem_union_right _
        (hS₂ ▸ Finset.mem_map.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩)⟩
  rw [hmap, herase, hsub, not_eq_univ_iff_card_le hc0, Finset.card_map, and_comm]

private theorem not_subset_insert_of_two_le_sdiff_card {I σ : Finset F}
    (h : 2 ≤ (σ \ I).card) (v : F) : ¬ σ ⊆ insert v I := fun hsub ↦ by
  have hle := Finset.card_le_card (show σ \ I ⊆ {v} from fun x hx ↦
    (Finset.mem_insert.mp (hsub (Finset.mem_sdiff.mp hx).1)).elim
      (fun h ↦ h ▸ Finset.mem_singleton_self x) fun hxI ↦ ((Finset.mem_sdiff.mp hx).2 hxI).elim)
  rw [Finset.card_singleton] at hle; omega

private theorem insert_some_insertNone (I : Finset F) (v : F) :
    insert (some v) (Finset.insertNone I) = Finset.insertNone (insert v I) := by
  ext (_ | u) <;> simp

private theorem mem_faceFacet_insertNone_iff_of_two_le_sdiff_card {P : CombPolytope F}
    {I σ : Finset F} (hIσ : I ∪ σ ∈ P.nerve) (hcard : 2 ≤ (σ \ I).card) {v : F} :
    (some v ∉ Finset.insertNone I ∧
        insert (some v) (Finset.insertNone I) ∈ (P.shaveFace σ).nerve) ↔
      (v ∉ I ∪ σ ∧ insert v (I ∪ σ) ∈ P.nerve) ∨ v ∈ σ \ I := by
  rw [Finset.some_mem_insertNone, insert_some_insertNone, mem_nerve_shaveFace_insertNone_iff]
  simp only [not_subset_insert_of_two_le_sdiff_card hcard v, not_false_eq_true, true_and,
    Finset.insert_union, Finset.mem_union, Finset.mem_sdiff]
  refine ⟨fun ⟨hvI, hins⟩ ↦ (em (v ∈ σ)).elim (fun hvσ ↦ Or.inr ⟨hvσ, hvI⟩)
      fun hvσ ↦ Or.inl ⟨fun h ↦ h.elim hvI hvσ, hins⟩,
    fun h ↦ h.elim (fun ⟨hvIσ, hins⟩ ↦ ⟨fun h ↦ hvIσ (Or.inl h), hins⟩)
      fun ⟨hvσ, hvI⟩ ↦ ⟨hvI, by rwa [Finset.insert_eq_of_mem (Finset.mem_union_right I hvσ)]⟩⟩

private def faceFacetInsertNoneEquiv {P : CombPolytope F} {I σ : Finset F}
    (hIσ : I ∪ σ ∈ P.nerve) (hcard : 2 ≤ (σ \ I).card) :
    FaceFacet P (I ∪ σ) ⊕ {j : F // j ∈ σ \ I} ≃
      FaceFacet (P.shaveFace σ) (Finset.insertNone I) where
  toFun
    | Sum.inl u => ⟨some u.1, (mem_faceFacet_insertNone_iff_of_two_le_sdiff_card hIσ hcard).mpr
        (Or.inl u.2)⟩
    | Sum.inr j => ⟨some j.1, (mem_faceFacet_insertNone_iff_of_two_le_sdiff_card hIσ hcard).mpr
        (Or.inr j.2)⟩
  invFun w := match hw : w.1 with
    | none => (w.2.1 (hw ▸ Finset.none_mem_insertNone)).elim
    | some v => if hv : v ∈ σ \ I then Sum.inr ⟨v, hv⟩
      else Sum.inl ⟨v, ((mem_faceFacet_insertNone_iff_of_two_le_sdiff_card hIσ hcard).mp
        (hw ▸ w.2)).resolve_right hv⟩
  left_inv
    | Sum.inl u => by
        have hu : u.1 ∉ σ \ I := fun h ↦
          u.2.1 (Finset.mem_union_right I (Finset.mem_sdiff.mp h).1)
        simp [hu]
    | Sum.inr j => by simp [j.2]
  right_inv
    | ⟨none, hw⟩ => (hw.1 Finset.none_mem_insertNone).elim
    | ⟨some v, _⟩ => by by_cases hv : v ∈ σ \ I <;> simp [hv]

/-- When `I ∪ σ ∈ P.nerve`, `2 ≤ (σ \ I).card`, and `(I ∪ σ).card ≤ P.dim`, the face link of
`Finset.insertNone I` in `P.shaveFace σ` is combinatorially equivalent to
`(P.face (I ∪ σ)).prod (simplexCombPolytope ((σ \ I).card - 1))`. -/
theorem isCombEquiv_face_insertNone_shaveFace {P : CombPolytope F} (hP : P.IsDownwardClosed)
    {I σ : Finset F} (hIσ : I ∪ σ ∈ P.nerve) (hcard : 2 ≤ (σ \ I).card)
    (hdim : (I ∪ σ).card ≤ P.dim) :
    IsCombEquiv ((P.shaveFace σ).face (Finset.insertNone I))
      ((P.face (I ∪ σ)).prod (simplexCombPolytope ((σ \ I).card - 1))) := by
  have hc0 : Fintype.card {j : F // j ∈ σ \ I} = ((σ \ I).card - 1) + 1 := by
    rw [Fintype.card_coe]; omega
  let eσ : {j : F // j ∈ σ \ I} ≃
      Fin (if (σ \ I).card - 1 = 0 then 0 else ((σ \ I).card - 1) + 1) :=
    Fintype.equivFinOfCardEq (by rw [hc0, ite_eq_right (by omega)])
  let e := (faceFacetInsertNoneEquiv hIσ hcard).symm.trans (Equiv.sumCongr (Equiv.refl _) eσ)
  have hcu : (I ∪ σ).card = I.card + (σ \ I).card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  refine isCombEquiv_of_nerve_iff e (by
    simp only [dim_face, dim_shaveFace, Finset.card_insertNone, dim_prod, dim_simplexCombPolytope]
    omega) fun K ↦ ?_
  rw [mem_nerve_face_iff (hP.shaveFace σ), mem_nerve_prod_iff, mem_nerve_face_iff hP,
    mem_nerve_simplexCombPolytope_iff]
  let S₁ := K.toLeft; let S₂ := K.toRight.map eσ.symm.toEmbedding
  have hmap : (K.map e.symm.toEmbedding).map (Function.Embedding.subtype _) ∪
      Finset.insertNone I = Finset.insertNone (S₁.map (Function.Embedding.subtype _) ∪
        S₂.map (Function.Embedding.subtype _) ∪ I) := by
    ext (_ | v); · simp
    · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
        Finset.some_mem_insertNone, Equiv.coe_toEmbedding]
      refine ⟨?_, ?_⟩
      · rintro (⟨_, ⟨u₁ | i₂, hzK, rfl⟩, hEq⟩ | hvI)
        · exact Or.inl (Or.inl ⟨u₁, Finset.mem_toLeft.mpr hzK, Option.some.inj hEq⟩)
        · exact Or.inl (Or.inr ⟨eσ.symm i₂, Finset.mem_map.mpr
            ⟨i₂, Finset.mem_toRight.mpr hzK, rfl⟩, Option.some.inj hEq⟩)
        · exact Or.inr hvI
      · rintro ((⟨u₁, hu₁, rfl⟩ | ⟨_, hj₂, rfl⟩) | hvI)
        · exact Or.inl ⟨e.symm (Sum.inl u₁), ⟨Sum.inl u₁, Finset.mem_toLeft.mp hu₁, rfl⟩, rfl⟩
        · obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_map.mp hj₂
          exact Or.inl ⟨e.symm (Sum.inr i₂), ⟨Sum.inr i₂, Finset.mem_toRight.mp hi₂, rfl⟩, rfl⟩
        · exact Or.inr hvI
  have hunion : (S₁.map (Function.Embedding.subtype _) ∪ S₂.map (Function.Embedding.subtype _) ∪
      I) ∪ σ = S₁.map (Function.Embedding.subtype _) ∪ (I ∪ σ) := by
    ext v; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun h2 ↦ h2.elim Or.inl fun ⟨j, _, hj⟩ ↦
        Or.inr (Or.inr (hj ▸ (Finset.mem_sdiff.mp j.2).1))) (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl (Or.inl h1))) fun h2 ↦ h2.imp Or.inr id⟩
  have hsub : σ ⊆ S₁.map (Function.Embedding.subtype _) ∪
      S₂.map (Function.Embedding.subtype _) ∪ I ↔ S₂ = Finset.univ := by
    refine ⟨fun hs ↦ Finset.eq_univ_iff_forall.mpr fun ⟨j, hj⟩ ↦
      (Finset.mem_union.mp (hs (Finset.mem_sdiff.mp hj).1)).elim
        (fun h1 ↦ (Finset.mem_union.mp h1).elim
          (fun h1a ↦ by
            rcases Finset.mem_map.mp h1a with ⟨u, _, hEq⟩
            have hu : u.1 = j := by simpa using hEq
            exact (u.2.1 (Finset.mem_union_right I (hu.symm ▸ (Finset.mem_sdiff.mp hj).1))).elim)
          (fun h1b ↦ by
            rcases Finset.mem_map.mp h1b with ⟨j', hj', hEq⟩
            have hj'eq : j' = ⟨j, hj⟩ := Subtype.ext (by simpa using hEq)
            exact hj'eq ▸ hj'))
        (fun hjI ↦ ((Finset.mem_sdiff.mp hj).2 hjI).elim),
      fun hS₂ j hj ↦ (em (j ∈ I)).elim (Finset.mem_union_right _) fun hjI ↦
        Finset.mem_union_left _ (Finset.mem_union_right _
          (hS₂ ▸ Finset.mem_map.mpr ⟨⟨j, Finset.mem_sdiff.mpr ⟨hj, hjI⟩⟩, Finset.mem_univ _, rfl⟩))⟩
  rw [hmap, mem_nerve_shaveFace_insertNone_iff, hunion, hsub, not_eq_univ_iff_card_le hc0,
    Finset.card_map, and_comm]

private theorem not_subset_insert_iff_of_sdiff_card_eq_one {I σ : Finset F}
    (hcard : (σ \ I).card = 1) (v : F) : ¬ σ ⊆ insert v I ↔ v ∉ σ \ I := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
  have hmem : j₀ ∈ σ \ I := hj₀ ▸ Finset.mem_singleton_self j₀
  rw [hj₀, Finset.mem_singleton]
  exact ⟨fun hnot hv ↦ hnot fun j hj ↦ (em (j ∈ I)).elim Finset.mem_insert_of_mem fun hjI ↦
      (Finset.mem_singleton.mp (hj₀ ▸ Finset.mem_sdiff.mpr ⟨hj, hjI⟩)) ▸
        hv ▸ Finset.mem_insert_self v I,
    fun hv hsub ↦ (Finset.mem_insert.mp (hsub (Finset.mem_sdiff.mp hmem).1)).elim
      (fun h ↦ hv h.symm) (Finset.mem_sdiff.mp hmem).2⟩

private theorem mem_faceFacet_insertNone_iff_of_sdiff_card_eq_one {P : CombPolytope F}
    {I σ : Finset F} (hcard : (σ \ I).card = 1) {v : F} :
    (some v ∉ Finset.insertNone I ∧
        insert (some v) (Finset.insertNone I) ∈ (P.shaveFace σ).nerve) ↔
      v ∉ I ∪ σ ∧ insert v (I ∪ σ) ∈ P.nerve := by
  rw [Finset.some_mem_insertNone, insert_some_insertNone, mem_nerve_shaveFace_insertNone_iff,
    not_subset_insert_iff_of_sdiff_card_eq_one hcard, Finset.insert_union, Finset.mem_union,
    Finset.mem_sdiff]; tauto

/-- When `(σ \ I).card = 1`, the face link `(P.shaveFace σ).face (Finset.insertNone I)` is
combinatorially equivalent to `P.face (I ∪ σ)`. -/
theorem isCombEquiv_face_insertNone_shaveFace_of_sdiff_card_eq_one {P : CombPolytope F}
    (hP : P.IsDownwardClosed) {I σ : Finset F} (hcard : (σ \ I).card = 1) :
    IsCombEquiv ((P.shaveFace σ).face (Finset.insertNone I)) (P.face (I ∪ σ)) := by
  let e : FaceFacet (P.shaveFace σ) (Finset.insertNone I) ≃ FaceFacet P (I ∪ σ) :=
    { toFun := fun
        | ⟨none, hw⟩ => (hw.1 Finset.none_mem_insertNone).elim
        | ⟨some v, hw⟩ => ⟨v, (mem_faceFacet_insertNone_iff_of_sdiff_card_eq_one hcard).mp hw⟩
      invFun := fun u ↦ ⟨some u.1,
        (mem_faceFacet_insertNone_iff_of_sdiff_card_eq_one hcard).mpr u.2⟩
      left_inv := fun | ⟨none, hw⟩ => (hw.1 Finset.none_mem_insertNone).elim | ⟨some _, _⟩ => rfl
      right_inv := fun _ ↦ rfl }
  have hcu : (I ∪ σ).card = I.card + 1 := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      hcard]
  refine isCombEquiv_of_nerve_iff e (by simp [dim_face, dim_shaveFace, hcu]) fun K ↦ ?_
  rw [mem_nerve_face_iff (hP.shaveFace σ), mem_nerve_face_iff hP]
  have hmap : (K.map e.symm.toEmbedding).map (Function.Embedding.subtype _) ∪
      Finset.insertNone I = Finset.insertNone (K.map (Function.Embedding.subtype _) ∪ I) := by
    ext (_ | v); · simp
    · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
        Finset.some_mem_insertNone, Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ h.imp (fun ⟨_, ⟨u, hu, rfl⟩, hEq⟩ ↦ ⟨u, hu, Option.some.inj hEq⟩) id,
        fun h ↦ h.imp (fun ⟨u, hu, hv⟩ ↦ ⟨e.symm u, ⟨u, hu, rfl⟩, hv ▸ rfl⟩) id⟩
  rw [hmap, mem_nerve_shaveFace_insertNone_iff, Finset.union_assoc]
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
  have hmem : j₀ ∈ σ \ I := hj₀ ▸ Finset.mem_singleton_self j₀
  exact ⟨And.right, fun h ↦
    ⟨fun hsub ↦ (Finset.mem_union.mp (hsub (Finset.mem_sdiff.mp hmem).1)).elim
      (fun hK ↦ by
        rcases Finset.mem_map.mp hK with ⟨u, _, hu⟩
        have hu' : u.1 = j₀ := by simpa using hu
        have hmem' : u.1 ∈ σ := hu'.symm ▸ (Finset.mem_sdiff.mp hmem).1
        exact u.2.1 (Finset.mem_union_right I hmem'))
      (Finset.mem_sdiff.mp hmem).2, h⟩⟩

/-- Proposition (new facet after shaving): for a downward-closed polytope `P` and `σ ∈ P.nerve`
with `2 ≤ σ.card ≤ P.dim`, `(P.shaveFace σ).face {none}` is combinatorially equivalent to
`(P.face σ).prod (simplexCombPolytope (σ.card - 1))`. -/
theorem isCombEquiv_face_singleton_none_shaveFace {P : CombPolytope F} (hP : P.IsDownwardClosed)
    {σ : Finset F} (hσ : σ ∈ P.nerve) (hcard : 2 ≤ σ.card) (hdim : σ.card ≤ P.dim) :
    IsCombEquiv ((P.shaveFace σ).face {none})
      ((P.face σ).prod (simplexCombPolytope (σ.card - 1))) := by
  have h1 := isCombEquiv_face_insertNone_shaveFace hP (I := ∅) (σ := σ)
    (by simpa using hσ) (by simpa using hcard) (by simpa using hdim)
  rw [show Finset.insertNone (∅ : Finset F) = {none} from rfl] at h1
  exact h1.trans (by rw [Finset.empty_union, Finset.sdiff_empty]; exact IsCombEquiv.refl _)

/-- For a simple combinatorial polytope `P` and `σ ∈ P.nerve` with `2 ≤ σ.card`, the newly created
facet `{none}` of `P.shaveFace σ` is combinatorially equivalent to
`(P.face σ).prod (simplexCombPolytope (σ.card - 1))`. -/
theorem IsSimpleCombPolytope.isCombEquiv_face_singleton_none_shaveFace {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcard : 2 ≤ σ.card) :
    IsCombEquiv ((P.shaveFace σ).face {none})
      ((P.face σ).prod (simplexCombPolytope (σ.card - 1))) :=
  CombPolytope.isCombEquiv_face_singleton_none_shaveFace hP.isDownwardClosed hσ hcard
    (hP.card_le_dim hσ)

end CutOffAndNewFacet

/-! ### 3. Preservation of simplicity and flagness under face shaving -/

section SimpleAndFlagShaveFace

variable {F : Type*} [DecidableEq F]

private theorem toFinset_insert_empty_eq_nerve {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (h0 : ∅ ∈ P.nerve) :
    insert ∅ (finite_faces_toPreAbstractSimplicialComplex hP).toFinset = P.nerve := by
  ext ρ; rw [Finset.mem_insert, Set.Finite.mem_toFinset]
  have hmem : ρ ∈ (P.toPreAbstractSimplicialComplex hP).faces ↔ ρ.Nonempty ∧ ρ ∈ P.nerve :=
    mem_toPreAbstractSimplicialComplex_iff hP
  rw [hmem]
  exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ h0) And.right,
    fun h ↦ ρ.eq_empty_or_nonempty.imp id fun hne ↦ ⟨hne, h⟩⟩

private theorem sum_cofaces_iff_eulerChar_link {P : CombPolytope F} (hP : P.IsDownwardClosed)
    (h0 : ∅ ∈ P.nerve) {τ : Finset F} (hτ : τ ∈ P.nerve) (hτle : τ.card ≤ P.dim) :
    ∑ ρ ∈ P.nerve.filter (τ ⊆ ·), (-1 : ℤ) ^ ρ.card = (-1 : ℤ) ^ P.dim ↔
      1 - (PreAbstractSimplicialComplex.link (P.toPreAbstractSimplicialComplex hP) τ).eulerChar =
        (-1 : ℤ) ^ (P.dim - τ.card) := by
  have hsum := PreAbstractSimplicialComplex.sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link
    (finite_faces_toPreAbstractSimplicialComplex hP)
    (τ.eq_empty_or_nonempty.imp id fun hne ↦
      (mem_toPreAbstractSimplicialComplex_iff hP).mpr ⟨hne, hτ⟩)
  rw [toFinset_insert_empty_eq_nerve hP h0] at hsum
  have hmul : ∑ ρ ∈ P.nerve.filter (τ ⊆ ·), (-1 : ℤ) ^ ρ.card =
      (-1 : ℤ) ^ τ.card *
        (1 - (PreAbstractSimplicialComplex.link
          (P.toPreAbstractSimplicialComplex hP) τ).eulerChar) := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_card (Finset.mem_filter.mp hρ).2)]
  have hsq : (-1 : ℤ) ^ τ.card * (-1 : ℤ) ^ τ.card = 1 := by rw [← mul_pow]; norm_num
  have hp : (-1 : ℤ) ^ P.dim = (-1 : ℤ) ^ τ.card * (-1 : ℤ) ^ (P.dim - τ.card) := by
    rw [← pow_add, Nat.add_sub_of_le hτle]
  rw [hmul, hp]
  exact ⟨fun h ↦ by
      have := congrArg ((-1 : ℤ) ^ τ.card * ·) h
      rwa [← mul_assoc, ← mul_assoc, hsq, one_mul, one_mul] at this,
    fun h ↦ congrArg ((-1 : ℤ) ^ τ.card * ·) h⟩

private theorem sum_cofaces_neg_one_pow_eq {P : CombPolytope F} (hP : P.IsSimpleCombPolytope)
    {τ : Finset F} (hτ : τ ∈ P.nerve) :
    ∑ ρ ∈ P.nerve.filter (τ ⊆ ·), (-1 : ℤ) ^ ρ.card = (-1 : ℤ) ^ P.dim := by
  obtain ⟨_, _, hchi, hlk⟩ := PreAbstractSimplicialComplex.isEulerianSphere_iff.mp hP.eulerianSphere
  exact (sum_cofaces_iff_eulerChar_link hP.isDownwardClosed hP.empty_mem hτ (hP.card_le_dim hτ)).mpr
    (τ.eq_empty_or_nonempty.elim (fun h0 ↦ by simpa [h0] using hchi) fun hne ↦
      hlk τ ((mem_toPreAbstractSimplicialComplex_iff hP.isDownwardClosed).mpr ⟨hne, hτ⟩))

private theorem sum_cofaces_shaveFace_insertNone {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ I : Finset F} (hnot : ¬ σ ⊆ I) (hIσ : I ∪ σ ∈ P.nerve) :
    ∑ ρ ∈ (P.shaveFace σ).nerve.filter (Finset.insertNone I ⊆ ·), (-1 : ℤ) ^ ρ.card =
      (-1 : ℤ) ^ P.dim := by
  have hdown := hP.isDownwardClosed; have hdown' := hdown.shaveFace σ
  have hpos : 1 ≤ (σ \ I).card := (Finset.sdiff_nonempty.mpr hnot).card_pos
  have hface_simple : ((P.shaveFace σ).face (Finset.insertNone I)).IsSimpleCombPolytope :=
    (by omega : (σ \ I).card = 1 ∨ 2 ≤ (σ \ I).card).elim
      (fun h1 ↦ (isCombEquiv_face_insertNone_shaveFace_of_sdiff_card_eq_one hdown
        h1).symm.isSimpleCombPolytope (hP.face hIσ))
      (fun h2 ↦ (isCombEquiv_face_insertNone_shaveFace hdown hIσ h2
        (hP.card_le_dim hIσ)).symm.isSimpleCombPolytope
        ((hP.face hIσ).prod (isSimpleCombPolytope_simplexCombPolytope _)))
  have hes := (PreAbstractSimplicialComplex.isEulerianSphere_map_iff_of_injective
    (f := (Subtype.val : FaceFacet (P.shaveFace σ) (Finset.insertNone I) → Option F))
    Subtype.val_injective).mpr hface_simple.eulerianSphere
  rw [toPreAbstractSimplicialComplex_face_map hdown' (Finset.insertNone I), dim_face,
    dim_shaveFace] at hes
  have hmem0 : (∅ : Finset (Option F)) ∈ (P.shaveFace σ).nerve := by
    rw [show (∅ : Finset (Option F)) = (∅ : Finset F).map Function.Embedding.some by simp,
      mem_nerve_shaveFace_map_some_iff]
    exact ⟨hP.empty_mem, fun h ↦ hnot (h.trans (Finset.empty_subset I))⟩
  have hins : Finset.insertNone I ∈ (P.shaveFace σ).nerve :=
    mem_nerve_shaveFace_insertNone_iff.mpr ⟨hnot, hIσ⟩
  exact (sum_cofaces_iff_eulerChar_link hdown' hmem0 hins
    (card_le_dim_shaveFace hdown (fun _ ↦ hP.card_le_dim) σ hins)).mpr
    (PreAbstractSimplicialComplex.isEulerianSphere_iff.mp hes).2.2.1

private theorem sum_cofaces_shaveFace_map_some {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {σ I : Finset F} (hI : I ∈ P.nerve) (hnot : ¬ σ ⊆ I) :
    ∑ ρ ∈ (P.shaveFace σ).nerve.filter (I.map Function.Embedding.some ⊆ ·), (-1 : ℤ) ^ ρ.card =
      (-1 : ℤ) ^ P.dim := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (none ∈ ·), Finset.filter_filter,
    Finset.filter_filter]
  have h1 : (P.shaveFace σ).nerve.filter (fun ρ ↦ I.map Function.Embedding.some ⊆ ρ ∧ none ∈ ρ) =
      (P.shaveFace σ).nerve.filter (Finset.insertNone I ⊆ ·) := by
    ext ρ; simp only [Finset.mem_filter, and_congr_right_iff]
    refine fun _ ↦ ⟨fun ⟨hsub, hnone⟩ x hx ↦ match x with
        | none => hnone
        | some a => hsub (Finset.mem_map_of_mem _ (Finset.some_mem_insertNone.mp hx)),
      fun hsub ↦ ⟨fun x hx ↦ let ⟨a, ha, h⟩ := Finset.mem_map.mp hx
        h ▸ hsub (Finset.some_mem_insertNone.mpr ha), hsub Finset.none_mem_insertNone⟩⟩
  have h2 : (P.shaveFace σ).nerve.filter (fun ρ ↦ I.map Function.Embedding.some ⊆ ρ ∧ none ∉ ρ) =
      (P.nerve.filter fun τ ↦ I ⊆ τ ∧ ¬ σ ⊆ τ).map
        (Finset.mapEmbedding Function.Embedding.some).toEmbedding := by
    ext ρ; simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    refine ⟨fun ⟨hρ, hsub, hnone⟩ ↦ ⟨ρ.eraseNone, ?_, (eq_map_some_eraseNone_of_notMem hnone).symm⟩,
      fun ⟨τ, ⟨hτ, hIτ, hστ⟩, hEq⟩ ↦ hEq ▸
        ⟨mem_nerve_shaveFace_map_some_iff.mpr ⟨hτ, hστ⟩, Finset.map_subset_map.mpr hIτ, by simp⟩⟩
    rw [eq_map_some_eraseNone_of_notMem hnone] at hρ hsub
    exact ⟨(mem_nerve_shaveFace_map_some_iff.mp hρ).1, Finset.map_subset_map.mp hsub,
      (mem_nerve_shaveFace_map_some_iff.mp hρ).2⟩
  rw [h1, h2, Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map]
  by_cases hIσ : I ∪ σ ∈ P.nerve
  · have hT := Finset.sum_filter_add_sum_filter_not (P.nerve.filter (I ⊆ ·)) (σ ⊆ ·)
      (fun τ ↦ (-1 : ℤ) ^ τ.card)
    rw [Finset.filter_filter, Finset.filter_filter,
      show P.nerve.filter (fun τ ↦ I ⊆ τ ∧ σ ⊆ τ) = P.nerve.filter (I ∪ σ ⊆ ·) by
        ext τ; simp [Finset.union_subset_iff]] at hT
    linarith [sum_cofaces_neg_one_pow_eq hP hI, sum_cofaces_neg_one_pow_eq hP hIσ,
      sum_cofaces_shaveFace_insertNone hP hnot hIσ]
  · have hdown := isDownwardClosed_iff.mp hP.isDownwardClosed
    have hem : (P.shaveFace σ).nerve.filter (Finset.insertNone I ⊆ ·) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun ρ hρ ↦ by
        obtain ⟨hρS, hsub⟩ := Finset.mem_filter.mp hρ
        have hρ' := mem_nerve_shaveFace_insertNone_iff.mp
          (eq_insertNone_eraseNone_of_mem (hsub Finset.none_mem_insertNone) ▸ hρS)
        exact hIσ (hdown hρ'.2 (Finset.union_subset_union_left fun x hx ↦
          Finset.mem_eraseNone.mpr (hsub (Finset.some_mem_insertNone.mpr hx))))
    have hfilt : P.nerve.filter (fun τ ↦ I ⊆ τ ∧ ¬ σ ⊆ τ) = P.nerve.filter (I ⊆ ·) := by
      ext τ; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
        ⟨h1, h2, fun hστ ↦ hIσ (hdown h1 (Finset.union_subset h2 hστ))⟩⟩
    rw [hem, Finset.sum_empty, zero_add, hfilt]; exact sum_cofaces_neg_one_pow_eq hP hI

private theorem exists_vertex_insertNone {P : CombPolytope F} (hdown : P.IsDownwardClosed)
    {σ I V : Finset F} (hVP : V ∈ P.nerve) (hIV : I ⊆ V) (hσV : σ ⊆ V) (hVcard : V.card = P.dim)
    (hnot : ¬ σ ⊆ I) :
    ∃ W ∈ (P.shaveFace σ).nerve, Finset.insertNone I ⊆ W ∧ W.card = P.dim := by
  obtain ⟨j₀, hj₀⟩ := Finset.sdiff_nonempty.mpr hnot
  obtain ⟨hj₀σ, hj₀I⟩ := Finset.mem_sdiff.mp hj₀
  have hj₀V : j₀ ∈ V := hσV hj₀σ
  refine ⟨Finset.insertNone (V.erase j₀), mem_nerve_shaveFace_insertNone_iff.mpr
      ⟨fun h ↦ Finset.notMem_erase j₀ V (h hj₀σ), isDownwardClosed_iff.mp hdown hVP
        (Finset.union_subset (Finset.erase_subset _ _) hσV)⟩,
    Finset.insertNone.monotone fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hj₀I (h ▸ hx), hIV hx⟩, by
    rw [Finset.card_insertNone, Finset.card_erase_of_mem hj₀V]
    have := Finset.card_pos.mpr ⟨j₀, hj₀V⟩; omega⟩

/-- Shaving a simple combinatorial polytope `P` along a face `σ ∈ P.nerve` of codimension
`2 ≤ σ.card` yields a simple combinatorial polytope `P.shaveFace σ`. -/
theorem IsSimpleCombPolytope.shaveFace {P : CombPolytope F} (hP : P.IsSimpleCombPolytope)
    {σ : Finset F} (hσ : σ ∈ P.nerve) (hcard : 2 ≤ σ.card) :
    (P.shaveFace σ).IsSimpleCombPolytope := by
  have hdown := hP.isDownwardClosed; have hdown' := hdown.shaveFace σ
  have hnot_empty : ¬ σ ⊆ ∅ := fun h ↦ by
    have hle := Finset.card_le_card h; rw [Finset.card_empty] at hle; omega
  have hempty : (∅ : Finset (Option F)) ∈ (P.shaveFace σ).nerve := by
    rw [show (∅ : Finset (Option F)) = (∅ : Finset F).map Function.Embedding.some by simp,
      mem_nerve_shaveFace_map_some_iff]
    exact ⟨hP.empty_mem, hnot_empty⟩
  have hsing : ∀ w : Option F, ({w} : Finset (Option F)) ∈ (P.shaveFace σ).nerve := by
    rintro (_ | v)
    · exact mem_nerve_shaveFace_insertNone_iff.mpr ⟨hnot_empty, by simpa using hσ⟩
    · have hs : ({some v} : Finset (Option F)) = ({v} : Finset F).map Function.Embedding.some := by
        simp
      rw [hs, mem_nerve_shaveFace_map_some_iff]
      exact ⟨hP.singleton_mem v, fun h ↦ by
        have hle := Finset.card_le_card h; rw [Finset.card_singleton] at hle; omega⟩
  refine ⟨hempty, hdown', hsing, fun K hK ↦ ?_, ?_⟩
  · rw [dim_shaveFace]
    by_cases hnone : none ∈ K
    · rw [eq_insertNone_eraseNone_of_mem hnone] at hK ⊢
      obtain ⟨hnot, hunion⟩ := mem_nerve_shaveFace_insertNone_iff.mp hK
      obtain ⟨V, hVP, hsubV, hVcard⟩ := hP.pure hunion
      exact exists_vertex_insertNone hdown hVP (Finset.subset_union_left.trans hsubV)
        (Finset.subset_union_right.trans hsubV) hVcard hnot
    · rw [eq_map_some_eraseNone_of_notMem hnone] at hK ⊢
      obtain ⟨hI, hnot⟩ := mem_nerve_shaveFace_map_some_iff.mp hK
      obtain ⟨V, hVP, hIV, hVcard⟩ := hP.pure hI
      by_cases hσV : σ ⊆ V
      · obtain ⟨W, hW, hsub, hWc⟩ := exists_vertex_insertNone hdown hVP hIV hσV hVcard hnot
        exact ⟨W, hW, fun w hw ↦ let ⟨x, hx, h⟩ := Finset.mem_map.mp hw
          h ▸ hsub (Finset.some_mem_insertNone.mpr hx), hWc⟩
      · exact ⟨V.map Function.Embedding.some, mem_nerve_shaveFace_map_some_iff.mpr ⟨hVP, hσV⟩,
          Finset.map_subset_map.mpr hIV, by rw [Finset.card_map, hVcard]⟩
  · have hcard' : ∀ τ ∈ (P.shaveFace σ).nerve, τ.card ≤ P.dim := fun _ h ↦
      card_le_dim_shaveFace hdown (fun _ ↦ hP.card_le_dim) σ h
    have heuler_at : ∀ τ ∈ (P.shaveFace σ).nerve,
        1 - (PreAbstractSimplicialComplex.link
          ((P.shaveFace σ).toPreAbstractSimplicialComplex hdown') τ).eulerChar =
          (-1 : ℤ) ^ (P.dim - τ.card) := fun τ hτ ↦
      (sum_cofaces_iff_eulerChar_link hdown' hempty hτ (hcard' τ hτ)).mp <| by
        by_cases hnone : none ∈ τ
        · rw [eq_insertNone_eraseNone_of_mem hnone] at hτ ⊢
          have h := mem_nerve_shaveFace_insertNone_iff.mp hτ
          exact sum_cofaces_shaveFace_insertNone hP h.1 h.2
        · rw [eq_map_some_eraseNone_of_notMem hnone] at hτ ⊢
          have h := mem_nerve_shaveFace_map_some_iff.mp hτ
          exact sum_cofaces_shaveFace_map_some hP h.1 h.2
    rw [dim_shaveFace, PreAbstractSimplicialComplex.isEulerianSphere_iff]
    exact ⟨finite_faces_toPreAbstractSimplicialComplex hdown',
      fun τ hτ ↦ hcard' τ ((mem_toPreAbstractSimplicialComplex_iff hdown').mp hτ).2,
      by simpa using heuler_at ∅ hempty,
      fun τ hτ ↦ heuler_at τ ((mem_toPreAbstractSimplicialComplex_iff hdown').mp hτ).2⟩

/-- Lemma (codimension-`2` shaving preserves flagness): shaving a codimension-`2` face
(`σ ∈ P.nerve`, `σ.card = 2`) of a downward-closed flag polytope `P` yields a flag polytope. -/
theorem IsFlagPolytope.shaveFace {P : CombPolytope F} (hdown : P.IsDownwardClosed)
    (hflag : P.IsFlagPolytope) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcard : σ.card = 2) :
    (P.shaveFace σ).IsFlagPolytope :=
  isFlagPolytope_iff.mpr fun S hSne hpairs ↦ by
    have hnot : ¬ σ ⊆ S.eraseNone := by
      obtain ⟨j₁, j₂, _, rfl⟩ := Finset.card_eq_two.mp hcard
      intro hsub
      have hpair := hpairs (Finset.mem_eraseNone.mp (hsub (Finset.mem_insert_self j₁ {j₂})))
        (Finset.mem_eraseNone.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))))
      rw [show ({some j₁, some j₂} : Finset (Option F)) =
        ({j₁, j₂} : Finset F).map Function.Embedding.some by simp,
        mem_nerve_shaveFace_map_some_iff] at hpair
      exact hpair.2 Finset.Subset.rfl
    have hpairs_old : ∀ ⦃x y : F⦄, x ∈ S.eraseNone → y ∈ S.eraseNone →
        ({x, y} : Finset F) ∈ P.nerve := fun x y hx hy ↦ by
      have hpair := hpairs (Finset.mem_eraseNone.mp hx) (Finset.mem_eraseNone.mp hy)
      rw [show ({some x, some y} : Finset (Option F)) =
        ({x, y} : Finset F).map Function.Embedding.some by simp,
        mem_nerve_shaveFace_map_some_iff] at hpair
      exact hpair.1
    rw [mem_nerve_shaveFace_iff]
    by_cases hnone : none ∈ S
    · refine Or.inr ⟨hnone, hnot, hflag.mem_of_pairwise
        ((Finset.card_pos.mp (by omega : 0 < σ.card)).mono Finset.subset_union_right)
        fun x y hx hy ↦ ?_⟩
      rcases Finset.mem_union.mp hx with hxS | hxσ <;> rcases Finset.mem_union.mp hy with hyS | hyσ
      · exact hpairs_old hxS hyS
      · have hnx : Finset.insertNone {x} ∈ (P.shaveFace σ).nerve :=
          hpairs hnone (Finset.mem_eraseNone.mp hxS)
        exact isDownwardClosed_iff.mp hdown (mem_nerve_shaveFace_insertNone_iff.mp hnx).2
          (Finset.insert_subset (Finset.mem_union_left σ (Finset.mem_singleton_self x))
            (Finset.singleton_subset_iff.mpr (Finset.mem_union_right {x} hyσ)))
      · have hny : Finset.insertNone {y} ∈ (P.shaveFace σ).nerve :=
          hpairs hnone (Finset.mem_eraseNone.mp hyS)
        exact isDownwardClosed_iff.mp hdown (mem_nerve_shaveFace_insertNone_iff.mp hny).2
          (Finset.insert_subset (Finset.mem_union_right {y} hxσ)
            (Finset.singleton_subset_iff.mpr (Finset.mem_union_left σ
              (Finset.mem_singleton_self y))))
      · exact isDownwardClosed_iff.mp hdown hσ
          (Finset.insert_subset hxσ (Finset.singleton_subset_iff.mpr hyσ))
    · obtain ⟨_ | x, hw⟩ := hSne
      · exact (hnone hw).elim
      · exact Or.inl ⟨hnone, hnot,
          hflag.mem_of_pairwise ⟨x, Finset.mem_eraseNone.mpr hw⟩ hpairs_old⟩

/-- Sharp counterexample: shaving a vertex (`|σ| = 3`) of the standard `3`-cube `I³` destroys
flagness. -/
theorem not_isFlagPolytope_shaveFace_cubeCombPolytope_three_vertex :
    ¬ ((cubeCombPolytope 3).shaveFace
        ({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2))).IsFlagPolytope := by
  intro hflag
  let σ : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 0), (2, 0)}
  have hmem : σ.map Function.Embedding.some ∈ ((cubeCombPolytope 3).shaveFace σ).nerve := by
    refine hflag.mem_of_pairwise (Finset.Nonempty.map ⟨(0, 0), by simp [σ]⟩) fun u v hu hv ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    have hpeq : ({Function.Embedding.some x, Function.Embedding.some y} :
        Finset (Option (Fin 3 × Fin 2))) = ({x, y} : Finset (Fin 3 × Fin 2)).map
          Function.Embedding.some := by simp
    rw [hpeq, mem_nerve_shaveFace_map_some_iff, mem_nerve_cubeCombPolytope_iff]
    clear hpeq; revert x y hx hy; decide
  exact (mem_nerve_shaveFace_map_some_iff.mp hmem).2 Finset.Subset.rfl

end SimpleAndFlagShaveFace

/-! ### 4. Product compatibility and face links of shaved polytopes -/

section ProductAndFaceLinks

variable {F F₁ F₂ : Type*}

private def optionSumEquiv (F₁ F₂ : Type*) : Option F₁ ⊕ F₂ ≃ Option (F₁ ⊕ F₂) where
  toFun
    | Sum.inl none => none
    | Sum.inl (some x) => some (Sum.inl x)
    | Sum.inr y => some (Sum.inr y)
  invFun
    | none => Sum.inl none
    | some (Sum.inl x) => Sum.inl (some x)
    | some (Sum.inr y) => Sum.inr y
  left_inv := by rintro ((_ | x) | y) <;> rfl
  right_inv := by rintro (_ | (x | y)) <;> rfl

/-- Shaving a face `σ₁` in `P₁` and taking the product with `P₂` is combinatorially equivalent to
shaving `σ₁.disjSum ∅` in `P₁.prod P₂`. -/
theorem isCombEquiv_shaveFace_prod_left [DecidableEq F₁] [DecidableEq F₂]
    (P₁ : CombPolytope F₁) (P₂ : CombPolytope F₂) (σ₁ : Finset F₁) :
    IsCombEquiv ((P₁.shaveFace σ₁).prod P₂)
      ((P₁.prod P₂).shaveFace (σ₁.disjSum (∅ : Finset F₂))) := by
  let e := optionSumEquiv F₁ F₂
  refine isCombEquiv_of_nerve_iff e (by simp [dim_prod, dim_shaveFace]) fun K ↦ ?_
  simp only [mem_nerve_prod_iff, mem_nerve_shaveFace_iff]
  have hsub : σ₁.disjSum (∅ : Finset F₂) ⊆ K.eraseNone ↔ σ₁ ⊆ K.eraseNone.toLeft :=
    ⟨fun h x hx ↦ Finset.mem_toLeft.mpr (h (Finset.inl_mem_disjSum.mpr hx)),
      fun h z hz ↦ match z with
        | Sum.inl x => Finset.mem_toLeft.mp (h (Finset.inl_mem_disjSum.mp hz))
        | Sum.inr y => (Finset.notMem_empty y (Finset.inr_mem_disjSum.mp hz)).elim⟩
  rw [show none ∈ (K.map e.symm.toEmbedding).toLeft ↔ none ∈ K by
        simp [e, optionSumEquiv, Finset.mem_toLeft],
      show (K.map e.symm.toEmbedding).toLeft.eraseNone = K.eraseNone.toLeft by
        ext x; simp [e, optionSumEquiv, Finset.mem_toLeft, Finset.mem_eraseNone],
      show (K.map e.symm.toEmbedding).toRight = K.eraseNone.toRight by
        ext y; simp [e, optionSumEquiv, Finset.mem_toRight, Finset.mem_eraseNone],
      hsub,
      show (K.eraseNone ∪ σ₁.disjSum (∅ : Finset F₂)).toLeft = K.eraseNone.toLeft ∪ σ₁ by
        ext x; simp [Finset.mem_toLeft],
      show (K.eraseNone ∪ σ₁.disjSum (∅ : Finset F₂)).toRight = K.eraseNone.toRight by
        ext y; simp [Finset.mem_toRight]]
  tauto

/-- Shaving a face `σ₂` in `P₂` and taking the product with `P₁` is combinatorially equivalent to
shaving `(∅ : Finset F₁).disjSum σ₂` in `P₁.prod P₂`. -/
theorem isCombEquiv_shaveFace_prod_right [DecidableEq F₁] [DecidableEq F₂]
    (P₁ : CombPolytope F₁) (P₂ : CombPolytope F₂) (σ₂ : Finset F₂) :
    IsCombEquiv (P₁.prod (P₂.shaveFace σ₂))
      ((P₁.prod P₂).shaveFace ((∅ : Finset F₁).disjSum σ₂)) := by
  let ecomm : CombEquiv (P₂.prod P₁) (P₁.prod P₂) :=
    { facetEquiv := Equiv.sumComm F₂ F₁
      dim_eq := by simp [dim_prod, Nat.add_comm]
      map_nerve := by
        ext ω; · simp [dim_mapEquiv, dim_prod, Nat.add_comm]
        · rw [mem_nerve_mapEquiv_iff, mem_nerve_prod_iff, mem_nerve_prod_iff, and_comm,
            show (ω.map (Equiv.sumComm F₂ F₁).symm.toEmbedding).toLeft = ω.toRight by ext a; simp,
            show (ω.map (Equiv.sumComm F₂ F₁).symm.toEmbedding).toRight = ω.toLeft by ext b; simp] }
  have hmap : (σ₂.disjSum (∅ : Finset F₁)).map ecomm.facetEquiv.toEmbedding =
      (∅ : Finset F₁).disjSum σ₂ := by ext (x | y) <;> simp [ecomm]
  exact ((isCombEquiv_prod_comm P₁ (P₂.shaveFace σ₂)).trans
    (isCombEquiv_shaveFace_prod_left P₂ P₁ σ₂)).trans
    (hmap ▸ IsCombEquiv.shaveFace ecomm (σ₂.disjSum (∅ : Finset F₁)))

section FaceLinks

variable [DecidableEq F]

private theorem insert_some_map_some (I : Finset F) (v : F) :
    insert (some v) (I.map Function.Embedding.some) = (insert v I).map Function.Embedding.some := by
  ext (_ | u) <;> simp

private theorem insert_none_map_some (I : Finset F) :
    insert none (I.map Function.Embedding.some) = Finset.insertNone I := by ext (_ | u) <;> simp

/-- When `I ∪ σ ∉ P.nerve`, the face link of `I.map some` in `P.shaveFace σ` is combinatorially
equivalent to `P.face I`. -/
theorem isCombEquiv_face_map_some_shaveFace_of_union_notMem {P : CombPolytope F}
    (hP : P.IsDownwardClosed) {I σ : Finset F} (hIσ : I ∪ σ ∉ P.nerve) :
    IsCombEquiv ((P.shaveFace σ).face (I.map Function.Embedding.some)) (P.face I) := by
  have hnot_none : ¬ (none ∉ I.map Function.Embedding.some ∧
      insert none (I.map Function.Embedding.some) ∈ (P.shaveFace σ).nerve) := fun h ↦ by
    rw [insert_none_map_some, mem_nerve_shaveFace_insertNone_iff] at h; exact hIσ h.2.2
  let e : FaceFacet (P.shaveFace σ) (I.map Function.Embedding.some) ≃ FaceFacet P I :=
    { toFun := fun
        | ⟨none, hw⟩ => (hnot_none hw).elim
        | ⟨some v, hw⟩ => ⟨v, by
            rw [insert_some_map_some, mem_nerve_shaveFace_map_some_iff] at hw
            exact ⟨by simpa using hw.1, hw.2.1⟩⟩
      invFun := fun u ↦ ⟨some u.1, by
        rw [insert_some_map_some, mem_nerve_shaveFace_map_some_iff]
        exact ⟨by simpa using u.2.1, u.2.2, fun hsub ↦
          hIσ (isDownwardClosed_iff.mp hP u.2.2
            (Finset.union_subset (Finset.subset_insert u.1 I) hsub))⟩⟩
      left_inv := fun | ⟨none, hw⟩ => (hnot_none hw).elim | ⟨some _, _⟩ => rfl
      right_inv := fun _ ↦ rfl }
  refine isCombEquiv_of_nerve_iff e (by simp [dim_face, dim_shaveFace]) fun K ↦ ?_
  rw [mem_nerve_face_iff (hP.shaveFace σ), mem_nerve_face_iff hP]
  have hmap : (K.map e.symm.toEmbedding).map (Function.Embedding.subtype _) ∪
      I.map Function.Embedding.some =
      (K.map (Function.Embedding.subtype _) ∪ I).map Function.Embedding.some := by
    ext (_ | v)
    · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
        Function.Embedding.some_apply, reduceCtorEq, and_false, exists_false, or_false,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨u, _, rfl⟩, h⟩ ↦ by simp [e] at h, False.elim⟩
    · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ h.imp (fun ⟨_, ⟨u, hu, rfl⟩, hEq⟩ ↦ ⟨u, hu, Option.some.inj hEq⟩) id,
        fun h ↦ h.imp (fun ⟨u, hu, hv⟩ ↦ ⟨e.symm u, ⟨u, hu, rfl⟩, hv ▸ rfl⟩) id⟩
  rw [hmap, mem_nerve_shaveFace_map_some_iff]
  exact ⟨And.left, fun h ↦ ⟨h, fun hsub ↦
    hIσ (isDownwardClosed_iff.mp hP h (Finset.union_subset Finset.subset_union_right hsub))⟩⟩

/-- When `(σ \ I).card = 1` and `I ∪ σ ∈ P.nerve`, the face link of `I.map some` in `P.shaveFace σ`
is combinatorially equivalent to `P.face I`. -/
theorem isCombEquiv_face_map_some_shaveFace_of_sdiff_card_eq_one {P : CombPolytope F}
    (hP : P.IsDownwardClosed) {I σ : Finset F} (hcard : (σ \ I).card = 1)
    (hIσ : I ∪ σ ∈ P.nerve) :
    IsCombEquiv ((P.shaveFace σ).face (I.map Function.Embedding.some)) (P.face I) := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨hj₀σ, hj₀I⟩ := Finset.mem_sdiff.mp (hj₀ ▸ Finset.mem_singleton_self j₀)
  have hins_eq : insert j₀ I = I ∪ σ := by
    rw [← Finset.union_sdiff_self_eq_union, hj₀, Finset.union_comm, Finset.singleton_union]
  let u₀ : FaceFacet P I := ⟨j₀, hj₀I, hins_eq ▸ hIσ⟩
  let e : FaceFacet (P.shaveFace σ) (I.map Function.Embedding.some) ≃ FaceFacet P I :=
    { toFun := fun
        | ⟨none, _⟩ => u₀
        | ⟨some v, hw⟩ => ⟨v, by
            rw [insert_some_map_some, mem_nerve_shaveFace_map_some_iff] at hw
            exact ⟨by simpa using hw.1, hw.2.1⟩⟩
      invFun := fun u ↦
        if hu : u.1 = j₀ then ⟨none, by
          rw [insert_none_map_some, mem_nerve_shaveFace_insertNone_iff]
          exact ⟨by simp, fun hsub ↦ hj₀I (hsub hj₀σ), hIσ⟩⟩
        else ⟨some u.1, by
          rw [insert_some_map_some, mem_nerve_shaveFace_map_some_iff]
          exact ⟨by simpa using u.2.1, u.2.2,
            (not_subset_insert_iff_of_sdiff_card_eq_one hcard u.1).mpr (by simp [hj₀, hu])⟩⟩
      left_inv := fun
        | ⟨none, _⟩ => by simp [u₀]
        | ⟨some v, hw⟩ => by
            have hv : v ≠ j₀ := by
              rw [insert_some_map_some, mem_nerve_shaveFace_map_some_iff] at hw
              simpa [hj₀] using (not_subset_insert_iff_of_sdiff_card_eq_one hcard v).mp hw.2.2
            ext; simp [hv]
      right_inv := fun u ↦ by by_cases hu : u.1 = j₀ <;> ext <;> simp [hu, u₀] }
  refine isCombEquiv_of_nerve_iff e (by simp [dim_face, dim_shaveFace]) fun K ↦ ?_
  rw [mem_nerve_face_iff (hP.shaveFace σ), mem_nerve_face_iff hP, mem_nerve_shaveFace_iff]
  have hev : ∀ u : FaceFacet P I, (e.symm u).1 = if u.1 = j₀ then none else some u.1 :=
    fun u ↦ by by_cases hu : u.1 = j₀ <;> simp [e, hu]
  have hnone_iff : none ∈ (K.map e.symm.toEmbedding).map (Function.Embedding.subtype _) ∪
      I.map Function.Embedding.some ↔ u₀ ∈ K := by
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
      Function.Embedding.some_apply, reduceCtorEq, and_false, exists_false, or_false,
      Equiv.coe_toEmbedding]
    refine ⟨fun ⟨_, ⟨u, huK, rfl⟩, hnone⟩ ↦ ?_,
      fun hu₀ ↦ ⟨e.symm u₀, ⟨u₀, hu₀, rfl⟩, by simp [e, u₀]⟩⟩
    rw [hev] at hnone; by_cases hu : u.1 = j₀
    · exact (Subtype.ext hu : u = u₀) ▸ huK
    · simp [hu] at hnone
  have herase : ((K.map e.symm.toEmbedding).map (Function.Embedding.subtype _) ∪
      I.map Function.Embedding.some).eraseNone =
      (K.erase u₀).map (Function.Embedding.subtype _) ∪ I := by
    ext v; simp only [Finset.mem_eraseNone, Finset.mem_union, Finset.mem_map, Finset.mem_erase,
      Function.Embedding.coe_subtype, Function.Embedding.some_apply, Option.some.injEq,
      exists_eq_right, Equiv.coe_toEmbedding]
    refine or_congr ⟨fun ⟨_, ⟨u, huK, rfl⟩, hEq⟩ ↦ ?_, fun ⟨u, ⟨hne, huK⟩, hv⟩ ↦
      ⟨e.symm u, ⟨u, huK, rfl⟩, by
        rw [hev, ite_eq_right (fun h ↦ hne (Subtype.ext h)), hv]⟩⟩ Iff.rfl
    rw [hev] at hEq; by_cases hu : u.1 = j₀
    · simp [hu] at hEq
    · rw [ite_eq_right hu] at hEq
      exact ⟨u, ⟨fun h ↦ hu (congrArg Subtype.val h), huK⟩, Option.some.inj hEq⟩
  have hnot : ¬ σ ⊆ (K.erase u₀).map (Function.Embedding.subtype _) ∪ I := fun hsub ↦
    (Finset.mem_union.mp (hsub hj₀σ)).elim
      (fun h1 ↦ let ⟨_, hu, huEq⟩ := Finset.mem_map.mp h1
        (Finset.mem_erase.mp hu).1 (Subtype.ext huEq))
      hj₀I
  rw [hnone_iff, herase]
  by_cases hu₀ : u₀ ∈ K
  · have hunion : ((K.erase u₀).map (Function.Embedding.subtype _) ∪ I) ∪ σ =
        K.map (Function.Embedding.subtype _) ∪ I := by
      ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_erase,
        Function.Embedding.coe_subtype]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.imp (fun ⟨u, ⟨_, huK⟩, hx⟩ ↦ ⟨u, huK, hx⟩) id)
          fun hxσ ↦ (em (x ∈ I)).elim Or.inr fun hxI ↦ Or.inl ⟨u₀, hu₀,
            (Finset.mem_singleton.mp (hj₀ ▸ Finset.mem_sdiff.mpr ⟨hxσ, hxI⟩)).symm⟩,
        fun h ↦ h.elim (fun ⟨u, huK, hx⟩ ↦ (em (u = u₀)).elim (fun hu ↦ Or.inr (hx ▸ hu ▸ hj₀σ))
          fun hu ↦ Or.inl (Or.inl ⟨u, ⟨hu, huK⟩, hx⟩)) (Or.inl ∘ Or.inr)⟩
    rw [hunion]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ (h1.1 hu₀).elim) fun h2 ↦ h2.2.2, fun h ↦ Or.inr ⟨hu₀, hnot, h⟩⟩
  · rw [Finset.erase_eq_of_notMem hu₀] at hnot ⊢
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2.2) fun h2 ↦ (hu₀ h2.1).elim, fun h ↦ Or.inl ⟨hu₀, hnot, h⟩⟩

/-- Lift `σ \ I` into `Finset (FaceFacet P I)` whenever `I ∪ σ ∈ P.nerve` and `P` is downward
closed. -/
def liftToFaceFacet {P : CombPolytope F} (hP : P.IsDownwardClosed) {I σ : Finset F}
    (hIσ : I ∪ σ ∈ P.nerve) : Finset (FaceFacet P I) :=
  (σ \ I).attach.map
    ({ toFun := fun x : {x // x ∈ σ \ I} ↦ (⟨x.1, (Finset.mem_sdiff.mp x.2).2,
        isDownwardClosed_iff.mp hP hIσ
          (Finset.insert_subset (Finset.mem_union_right I (Finset.mem_sdiff.mp x.2).1)
            Finset.subset_union_left)⟩ : FaceFacet P I),
       inj' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : FaceFacet P I → F) h) } :
      {x // x ∈ σ \ I} ↪ FaceFacet P I)

/-- Membership in `liftToFaceFacet hP hIσ`. -/
@[simp, grind =]
theorem mem_liftToFaceFacet_iff {P : CombPolytope F} (hP : P.IsDownwardClosed) {I σ : Finset F}
    (hIσ : I ∪ σ ∈ P.nerve) {u : FaceFacet P I} :
    u ∈ liftToFaceFacet hP hIσ ↔ u.1 ∈ σ := by
  simp only [liftToFaceFacet, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, hx, hEq⟩ ↦ (congrArg Subtype.val hEq) ▸ (Finset.mem_sdiff.mp hx).1,
    fun hu ↦ ⟨u.1, Finset.mem_sdiff.mpr ⟨hu, u.2.1⟩, Subtype.ext rfl⟩⟩

/-- Cardinality of `liftToFaceFacet hP hIσ` equals `(σ \ I).card`. -/
@[simp, grind =]
theorem card_liftToFaceFacet {P : CombPolytope F} (hP : P.IsDownwardClosed) {I σ : Finset F}
    (hIσ : I ∪ σ ∈ P.nerve) : (liftToFaceFacet hP hIσ).card = (σ \ I).card := by
  simp [liftToFaceFacet]

/-- `liftToFaceFacet hP hIσ` belongs to `(P.face I).nerve`. -/
theorem liftToFaceFacet_mem_nerve_face {P : CombPolytope F} (hP : P.IsDownwardClosed)
    {I σ : Finset F} (hIσ : I ∪ σ ∈ P.nerve) :
    liftToFaceFacet hP hIσ ∈ (P.face I).nerve := by
  rw [mem_nerve_face_iff hP]
  have heq : (liftToFaceFacet hP hIσ).map (Function.Embedding.subtype _) ∪ I = I ∪ σ := by
    ext x; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
      mem_liftToFaceFacet_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hu, hEq⟩ ↦ Or.inr (hEq ▸ hu)) Or.inl,
      fun h ↦ h.elim Or.inr fun hxσ ↦ (em (x ∈ I)).elim Or.inr fun hxI ↦
        Or.inl ⟨⟨x, hxI, isDownwardClosed_iff.mp hP hIσ
          (Finset.insert_subset (Finset.mem_union_right I hxσ) Finset.subset_union_left)⟩,
          hxσ, rfl⟩⟩
  rwa [heq]

/-- When `I ∪ σ ∈ P.nerve` and `2 ≤ (σ \ I).card`, the face link of `I.map some` in `P.shaveFace σ`
is combinatorially equivalent to `(P.face I).shaveFace (liftToFaceFacet hP hIσ)`. -/
theorem isCombEquiv_face_map_some_shaveFace_of_two_le_sdiff_card {P : CombPolytope F}
    (hP : P.IsDownwardClosed) {I σ : Finset F} (hIσ : I ∪ σ ∈ P.nerve)
    (hcard : 2 ≤ (σ \ I).card) :
    IsCombEquiv ((P.shaveFace σ).face (I.map Function.Embedding.some))
      ((P.face I).shaveFace (liftToFaceFacet hP hIσ)) := by
  let e : FaceFacet (P.shaveFace σ) (I.map Function.Embedding.some) ≃ Option (FaceFacet P I) :=
    { toFun := fun
        | ⟨none, _⟩ => none
        | ⟨some v, hw⟩ => some ⟨v, by
            rw [insert_some_map_some, mem_nerve_shaveFace_map_some_iff] at hw
            exact ⟨by simpa using hw.1, hw.2.1⟩⟩
      invFun := fun
        | none => ⟨none, by
            rw [insert_none_map_some, mem_nerve_shaveFace_insertNone_iff]
            refine ⟨by simp, fun hsub ↦ ?_, hIσ⟩
            have h0 := Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hsub); omega⟩
        | some u => ⟨some u.1, by
            rw [insert_some_map_some, mem_nerve_shaveFace_map_some_iff]
            exact ⟨by simpa using u.2.1, u.2.2,
              not_subset_insert_of_two_le_sdiff_card hcard u.1⟩⟩
      left_inv := by rintro ⟨_ | v, _⟩ <;> rfl
      right_inv := by rintro (_ | u) <;> rfl }
  refine isCombEquiv_of_nerve_iff e (by simp [dim_face, dim_shaveFace]) fun K ↦ ?_
  simp only [mem_nerve_face_iff (hP.shaveFace σ), mem_nerve_shaveFace_iff, mem_nerve_face_iff hP]
  have hnone_iff : none ∈ (K.map e.symm.toEmbedding).map (Function.Embedding.subtype _) ∪
      I.map Function.Embedding.some ↔ none ∈ K := by
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
      Function.Embedding.some_apply, reduceCtorEq, and_false, exists_false, or_false,
      Equiv.coe_toEmbedding]
    refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ?_, fun h ↦ ⟨e.symm none, ⟨none, h, rfl⟩, rfl⟩⟩
    cases x with | none => exact hx | some _ => simp [e] at h
  have herase : ((K.map e.symm.toEmbedding).map (Function.Embedding.subtype _) ∪
      I.map Function.Embedding.some).eraseNone =
      K.eraseNone.map (Function.Embedding.subtype _) ∪ I := by
    ext v; simp only [Finset.mem_eraseNone, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coe_subtype, Function.Embedding.some_apply, Option.some.injEq,
      exists_eq_right, Equiv.coe_toEmbedding]
    refine or_congr ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ?_,
      fun ⟨u, hu, hv⟩ ↦ ⟨e.symm (some u), ⟨some u, hu, rfl⟩, hv ▸ rfl⟩⟩ Iff.rfl
    cases x with | none => simp [e] at h | some u => exact ⟨u, hx, Option.some.inj h⟩
  have hsub_iff : σ ⊆ K.eraseNone.map (Function.Embedding.subtype _) ∪ I ↔
      liftToFaceFacet hP hIσ ⊆ K.eraseNone := by
    refine ⟨fun hs u hu ↦ ?_, fun hs v hvσ ↦ (em (v ∈ I)).elim (Finset.mem_union_right _) fun hvI ↦
      Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨v, hvI, isDownwardClosed_iff.mp hP hIσ
        (Finset.insert_subset (Finset.mem_union_right I hvσ) Finset.subset_union_left)⟩,
        hs ((mem_liftToFaceFacet_iff hP hIσ).mpr hvσ), rfl⟩)⟩
    rcases Finset.mem_union.mp (hs ((mem_liftToFaceFacet_iff hP hIσ).mp hu)) with h1 | h2
    · obtain ⟨u', hu', hEq⟩ := Finset.mem_map.mp h1; exact (Subtype.ext hEq : u' = u) ▸ hu'
    · exact (u.2.1 h2).elim
  have hunion : (K.eraseNone ∪ liftToFaceFacet hP hIσ).map (Function.Embedding.subtype _) ∪ I =
      (K.eraseNone.map (Function.Embedding.subtype _) ∪ I) ∪ σ := by
    ext v; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
      mem_liftToFaceFacet_iff]
    refine ⟨fun h ↦ h.elim (fun ⟨u, hu, hv⟩ ↦ hu.elim (fun h1 ↦ Or.inl (Or.inl ⟨u, h1, hv⟩))
        fun h2 ↦ Or.inr (hv ▸ h2)) (Or.inl ∘ Or.inr),
      fun h ↦ h.elim (fun h1 ↦ h1.imp (fun ⟨u, hu, hv⟩ ↦ ⟨u, Or.inl hu, hv⟩) id)
        fun hvσ ↦ (em (v ∈ I)).elim Or.inr fun hvI ↦ Or.inl ⟨⟨v, hvI, isDownwardClosed_iff.mp hP hIσ
          (Finset.insert_subset (Finset.mem_union_right I hvσ) Finset.subset_union_left)⟩,
          Or.inr hvσ, rfl⟩⟩
  rw [hnone_iff, herase, hsub_iff, hunion]

end FaceLinks

end ProductAndFaceLinks

/-! ### 5. Iterated codimension-`2` shavings and the cube-shaving class `𝒫^cube` -/

section CubeShavingClass

/-- Inductive relation `IsObtainedByCodimTwoShavings P Q` stating that `Q` is obtained from `P`
(across `Type` facet carriers) by finitely many codimension-`2` face shavings and combinatorial
equivalences. -/
inductive IsObtainedByCodimTwoShavings :
    ∀ {F₁ F₂ : Type}, CombPolytope F₁ → CombPolytope F₂ → Prop
  | of_equiv {F₁ F₂ : Type} {P : CombPolytope F₁} {Q : CombPolytope F₂}
      (he : IsCombEquiv P Q) : IsObtainedByCodimTwoShavings P Q
  | shaveFace {F₁ F₂ : Type} [DecidableEq F₂] {P : CombPolytope F₁} {Q : CombPolytope F₂}
      {σ : Finset F₂} (h : IsObtainedByCodimTwoShavings P Q) (hσ : σ ∈ Q.nerve)
      (hcard : σ.card = 2) : IsObtainedByCodimTwoShavings P (Q.shaveFace σ)
  | trans_equiv {F₁ F₂ F₃ : Type} {P : CombPolytope F₁} {Q : CombPolytope F₂}
      {R : CombPolytope F₃} (h : IsObtainedByCodimTwoShavings P Q) (he : IsCombEquiv Q R) :
      IsObtainedByCodimTwoShavings P R

namespace IsObtainedByCodimTwoShavings

/-- Reflexivity of `IsObtainedByCodimTwoShavings`. -/
theorem refl {F : Type} (P : CombPolytope F) : IsObtainedByCodimTwoShavings P P :=
  .of_equiv (IsCombEquiv.refl P)

/-- Single codimension-`2` shaving step. -/
theorem single_shaveFace {F : Type} [DecidableEq F] {P : CombPolytope F} {σ : Finset F}
    (hσ : σ ∈ P.nerve) (hcard : σ.card = 2) : IsObtainedByCodimTwoShavings P (P.shaveFace σ) :=
  (refl P).shaveFace hσ hcard

/-- Transitivity of `IsObtainedByCodimTwoShavings`. -/
theorem trans {F₁ F₂ F₃ : Type} {P : CombPolytope F₁} {Q : CombPolytope F₂}
    {R : CombPolytope F₃} (h₁ : IsObtainedByCodimTwoShavings P Q)
    (h₂ : IsObtainedByCodimTwoShavings Q R) : IsObtainedByCodimTwoShavings P R := by
  induction h₂ with
  | of_equiv he => exact h₁.trans_equiv he
  | shaveFace _ hσ hcard ih => exact (ih h₁).shaveFace hσ hcard
  | trans_equiv _ he ih => exact (ih h₁).trans_equiv he

/-- Precomposing with a combinatorial equivalence. -/
theorem equiv_left {F₁ F₂ F₃ : Type} {P : CombPolytope F₁} {Q : CombPolytope F₂}
    {R : CombPolytope F₃} (he : IsCombEquiv P Q) (h : IsObtainedByCodimTwoShavings Q R) :
    IsObtainedByCodimTwoShavings P R := (of_equiv he).trans h

/-- Dimension is preserved by codimension-`2` shavings. -/
theorem dim_eq {F₁ F₂ : Type} {P : CombPolytope F₁} {Q : CombPolytope F₂}
    (h : IsObtainedByCodimTwoShavings P Q) : P.dim = Q.dim := by
  induction h with
  | of_equiv he => exact he.dim_eq
  | shaveFace _ _ _ ih => exact ih
  | trans_equiv _ he ih => exact ih.trans he.dim_eq

private theorem isSimpleCombPolytope_aux {F₁ F₂ : Type} {P : CombPolytope F₁}
    {Q : CombPolytope F₂} (h : IsObtainedByCodimTwoShavings P Q) :
    ∀ [DecidableEq F₁] [DecidableEq F₂], P.IsSimpleCombPolytope → Q.IsSimpleCombPolytope := by
  induction h with
  | of_equiv he => intro _ _ hP; exact he.isSimpleCombPolytope hP
  | shaveFace _ hσ hcard ih => intro _ _ hP; convert (ih hP).shaveFace hσ (by omega)
  | trans_equiv _ he ih => intro _ _ hP; classical exact he.isSimpleCombPolytope (ih hP)

/-- Codimension-`2` shavings preserve simplicity. -/
theorem isSimpleCombPolytope {F₁ F₂ : Type} [DecidableEq F₁] [DecidableEq F₂]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} (h : IsObtainedByCodimTwoShavings P Q)
    (hP : P.IsSimpleCombPolytope) : Q.IsSimpleCombPolytope := h.isSimpleCombPolytope_aux hP

private theorem isFlagPolytope_aux {F₁ F₂ : Type} {P : CombPolytope F₁} {Q : CombPolytope F₂}
    (h : IsObtainedByCodimTwoShavings P Q) :
    ∀ [DecidableEq F₁] [DecidableEq F₂],
      P.IsSimpleCombPolytope → P.IsFlagPolytope → Q.IsFlagPolytope := by
  induction h with
  | of_equiv he => intro _ _ _ hPf; exact he.isFlagPolytope hPf
  | shaveFace hprev hσ hcard ih =>
    intro _ _ hPs hPf
    convert (ih hPs hPf).shaveFace (hprev.isSimpleCombPolytope hPs).isDownwardClosed hσ hcard
  | trans_equiv _ he ih => intro _ _ hPs hPf; classical exact he.isFlagPolytope (ih hPs hPf)

/-- Codimension-`2` shavings preserve flagness on simple polytopes. -/
theorem isFlagPolytope {F₁ F₂ : Type} [DecidableEq F₁] [DecidableEq F₂]
    {P : CombPolytope F₁} {Q : CombPolytope F₂} (h : IsObtainedByCodimTwoShavings P Q)
    (hPs : P.IsSimpleCombPolytope) (hPf : P.IsFlagPolytope) : Q.IsFlagPolytope :=
  h.isFlagPolytope_aux hPs hPf

/-- Left Cartesian product preserves `IsObtainedByCodimTwoShavings` when `∅ ∈ R.nerve`. -/
theorem prod_left {F₁ F₂ G : Type} {P : CombPolytope F₁} {Q : CombPolytope F₂}
    (R : CombPolytope G) (hR0 : ∅ ∈ R.nerve) (h : IsObtainedByCodimTwoShavings P Q) :
    IsObtainedByCodimTwoShavings (P.prod R) (Q.prod R) := by
  classical
  induction h with
  | of_equiv he => exact of_equiv (he.prod (IsCombEquiv.refl R))
  | @shaveFace _ _ _ Q' σ _ hσ hcard ih =>
    have hmem : σ.disjSum (∅ : Finset G) ∈ (Q'.prod R).nerve := by
      rw [mem_nerve_prod_iff, Finset.toLeft_disjSum, Finset.toRight_disjSum]; exact ⟨hσ, hR0⟩
    exact (ih.shaveFace hmem (by simp [hcard])).trans_equiv
      (isCombEquiv_shaveFace_prod_left Q' R σ).symm
  | trans_equiv _ he ih => exact ih.trans_equiv (he.prod (IsCombEquiv.refl R))

/-- Cartesian product of two `IsObtainedByCodimTwoShavings` chains. -/
theorem prod {F₁ F₂ G₁ G₂ : Type} {P₁ : CombPolytope F₁} {P₂ : CombPolytope F₂}
    {Q₁ : CombPolytope G₁} {Q₂ : CombPolytope G₂}
    (hQ₁0 : ∅ ∈ Q₁.nerve) (hP₂0 : ∅ ∈ P₂.nerve)
    (hP : IsObtainedByCodimTwoShavings P₁ P₂) (hQ : IsObtainedByCodimTwoShavings Q₁ Q₂) :
    IsObtainedByCodimTwoShavings (P₁.prod Q₁) (P₂.prod Q₂) :=
  (hP.prod_left Q₁ hQ₁0).trans ((of_equiv (isCombEquiv_prod_comm P₂ Q₁)).trans
    ((hQ.prod_left P₂ hP₂0).trans_equiv (isCombEquiv_prod_comm Q₂ P₂)))

end IsObtainedByCodimTwoShavings

/-- Raw cube shavings on `Type` facet carriers: polytopes obtained directly from a standard cube
`cubeCombPolytope n` by finitely many codimension-`2` `shaveFace` steps. -/
inductive IsRawCubeShaving : ∀ {F : Type}, [DecidableEq F] → CombPolytope F → Prop
  | cube (n : ℕ) : IsRawCubeShaving (cubeCombPolytope n)
  | shaveFace {F : Type} [DecidableEq F] {P : CombPolytope F} {σ : Finset F}
      (hP : IsRawCubeShaving P) (hσ : σ ∈ P.nerve) (hcard : σ.card = 2) :
      IsRawCubeShaving (P.shaveFace σ)

/-- The cube-shaving class `\mathcal{P}^{cube}`: combinatorial polytopes (on arbitrary universe
facet types `F : Type*`) combinatorially equivalent to a raw cube shaving. -/
def InCubeShavingClass {F : Type*} (P : CombPolytope F) : Prop :=
  ∃ (F₀ : Type) (_ : DecidableEq F₀) (P₀ : CombPolytope F₀),
    IsRawCubeShaving P₀ ∧ IsCombEquiv P₀ P

/-- Definitional unfolding of `CombPolytope.InCubeShavingClass`. -/
theorem inCubeShavingClass_def {F : Type*} (P : CombPolytope F) :
    P.InCubeShavingClass =
      ∃ (F₀ : Type) (_ : DecidableEq F₀) (P₀ : CombPolytope F₀),
        IsRawCubeShaving P₀ ∧ IsCombEquiv P₀ P := by rfl

/-- Equivalence unfolding `CombPolytope.InCubeShavingClass`. -/
@[simp, grind =]
theorem inCubeShavingClass_iff {F : Type*} {P : CombPolytope F} :
    P.InCubeShavingClass ↔
      ∃ (F₀ : Type) (_ : DecidableEq F₀) (P₀ : CombPolytope F₀),
        IsRawCubeShaving P₀ ∧ IsCombEquiv P₀ P := Iff.rfl

/-- Every raw cube shaving is obtained from `cubeCombPolytope P.dim` by codimension-`2` shavings. -/
theorem IsRawCubeShaving.isObtainedByCodimTwoShavings {F : Type} [DecidableEq F]
    {P : CombPolytope F} (hP : IsRawCubeShaving P) :
    IsObtainedByCodimTwoShavings (cubeCombPolytope P.dim) P := by
  induction hP with
  | cube n => rw [dim_cubeCombPolytope]; exact IsObtainedByCodimTwoShavings.refl _
  | shaveFace _ hσ hcard ih => rw [dim_shaveFace]; exact ih.shaveFace hσ hcard

/-- Every raw cube shaving belongs to `\mathcal{P}^{cube}`. -/
theorem IsRawCubeShaving.inCubeShavingClass {F : Type} [DecidableEq F] {P : CombPolytope F}
    (hP : IsRawCubeShaving P) : P.InCubeShavingClass :=
  ⟨F, inferInstance, P, hP, IsCombEquiv.refl P⟩

/-- Every standard hypercube `cubeCombPolytope n` belongs to `\mathcal{P}^{cube}`. -/
theorem InCubeShavingClass.cube (n : ℕ) : (cubeCombPolytope n).InCubeShavingClass :=
  (IsRawCubeShaving.cube n).inCubeShavingClass

/-- `\mathcal{P}^{cube}` is invariant under combinatorial equivalence. -/
theorem IsCombEquiv.inCubeShavingClass {F₁ F₂ : Type*} {P : CombPolytope F₁}
    {Q : CombPolytope F₂} (he : IsCombEquiv P Q) (hP : P.InCubeShavingClass) :
    Q.InCubeShavingClass :=
  let ⟨F₀, hdec, P₀, hraw, he₀⟩ := hP; ⟨F₀, hdec, P₀, hraw, he₀.trans he⟩

/-- Combinatorially equivalent polytopes belong to `\mathcal{P}^{cube}` simultaneously. -/
theorem IsCombEquiv.inCubeShavingClass_iff {F₁ F₂ : Type*} {P : CombPolytope F₁}
    {Q : CombPolytope F₂} (he : IsCombEquiv P Q) :
    P.InCubeShavingClass ↔ Q.InCubeShavingClass :=
  ⟨he.inCubeShavingClass, he.symm.inCubeShavingClass⟩

/-- The `1`-interval belongs to `\mathcal{P}^{cube}`. -/
theorem InCubeShavingClass.interval : intervalCombPolytope.InCubeShavingClass :=
  isCombEquiv_cubeCombPolytope_one_intervalCombPolytope.inCubeShavingClass
    (InCubeShavingClass.cube 1)

/-- The `1`-simplex `Δ¹` belongs to `\mathcal{P}^{cube}`. -/
theorem InCubeShavingClass.simplex_one : (simplexCombPolytope 1).InCubeShavingClass :=
  isCombEquiv_intervalCombPolytope_simplexCombPolytope_one.inCubeShavingClass
    InCubeShavingClass.interval

/-- `\mathcal{P}^{cube}` is closed under codimension-`2` face shavings. -/
theorem InCubeShavingClass.shaveFace {F : Type*} [DecidableEq F] {P : CombPolytope F}
    (hP : P.InCubeShavingClass) {σ : Finset F} (hσ : σ ∈ P.nerve) (hcard : σ.card = 2) :
    (P.shaveFace σ).InCubeShavingClass := by
  obtain ⟨F₀, _, P₀, hraw, he⟩ := hP; obtain ⟨e⟩ := isCombEquiv_iff.mp he
  let σ₀ : Finset F₀ := σ.map e.facetEquiv.symm.toEmbedding
  have hσeq : σ₀.map e.facetEquiv.toEmbedding = σ := by ext x; simp [σ₀]
  exact ⟨Option F₀, inferInstance, P₀.shaveFace σ₀,
    hraw.shaveFace (e.map_mem_nerve_iff.mp (hσeq.symm ▸ hσ)) (by rw [Finset.card_map, hcard]),
    hσeq ▸ IsCombEquiv.shaveFace e σ₀⟩

private theorem inCubeShavingClass_of_isObtainedByCodimTwoShavings {F₁ F₂ : Type}
    {P : CombPolytope F₁} {Q : CombPolytope F₂} (h : IsObtainedByCodimTwoShavings P Q)
    (hP : P.InCubeShavingClass) : Q.InCubeShavingClass := by
  induction h with
  | of_equiv he => exact he.inCubeShavingClass hP
  | shaveFace _ hσ hcard ih => exact (ih hP).shaveFace hσ hcard
  | trans_equiv _ he ih => exact he.inCubeShavingClass (ih hP)

/-- A `Type`-carrier polytope belongs to `\mathcal{P}^{cube}` iff it is obtained from
`cubeCombPolytope P.dim` by codimension-`2` shavings. -/
theorem inCubeShavingClass_iff_isObtainedByCodimTwoShavings {F : Type} {P : CombPolytope F} :
    P.InCubeShavingClass ↔ IsObtainedByCodimTwoShavings (cubeCombPolytope P.dim) P :=
  ⟨fun ⟨_, _, _, hraw, he⟩ ↦ by
      rw [← he.dim_eq]; exact hraw.isObtainedByCodimTwoShavings.trans_equiv he,
    fun h ↦ inCubeShavingClass_of_isObtainedByCodimTwoShavings h (InCubeShavingClass.cube P.dim)⟩

/-- Every raw cube shaving is a simple combinatorial polytope. -/
theorem IsRawCubeShaving.isSimpleCombPolytope {F : Type} [DecidableEq F] {P : CombPolytope F}
    (hP : IsRawCubeShaving P) : P.IsSimpleCombPolytope :=
  hP.isObtainedByCodimTwoShavings.isSimpleCombPolytope (isSimpleCombPolytope_cubeCombPolytope P.dim)

/-- Every polytope in `\mathcal{P}^{cube}` is a simple combinatorial polytope. -/
theorem InCubeShavingClass.isSimpleCombPolytope {F : Type*} [DecidableEq F] {P : CombPolytope F}
    (hP : P.InCubeShavingClass) : P.IsSimpleCombPolytope :=
  let ⟨_, _, _, hraw, he⟩ := hP; he.isSimpleCombPolytope hraw.isSimpleCombPolytope

/-- Every raw cube shaving is a flag polytope. -/
theorem IsRawCubeShaving.isFlagPolytope {F : Type} [DecidableEq F] {P : CombPolytope F}
    (hP : IsRawCubeShaving P) : P.IsFlagPolytope :=
  hP.isObtainedByCodimTwoShavings.isFlagPolytope
    (isSimpleCombPolytope_cubeCombPolytope P.dim) (isFlagPolytope_cubeCombPolytope P.dim)

/-- Every polytope in `\mathcal{P}^{cube}` is a flag polytope. -/
theorem InCubeShavingClass.isFlagPolytope {F : Type*} [DecidableEq F] {P : CombPolytope F}
    (hP : P.InCubeShavingClass) : P.IsFlagPolytope :=
  let ⟨_, _, _, hraw, he⟩ := hP; he.isFlagPolytope hraw.isFlagPolytope

/-- `\mathcal{P}^{cube}` is closed under Cartesian products. -/
theorem InCubeShavingClass.prod {F₁ F₂ : Type*} {P₁ : CombPolytope F₁} {P₂ : CombPolytope F₂}
    (hP₁ : P₁.InCubeShavingClass) (hP₂ : P₂.InCubeShavingClass) :
    (P₁.prod P₂).InCubeShavingClass := by
  obtain ⟨_, _, P₁₀, hraw₁, he₁⟩ := hP₁; obtain ⟨_, _, P₂₀, hraw₂, he₂⟩ := hP₂
  have hchain : IsObtainedByCodimTwoShavings (cubeCombPolytope (P₁₀.prod P₂₀).dim)
      (P₁₀.prod P₂₀) := by
    rw [dim_prod]
    exact IsObtainedByCodimTwoShavings.equiv_left (isCombEquiv_cubeCombPolytope_add _ _).symm
      (hraw₁.isObtainedByCodimTwoShavings.prod (isSimpleCombPolytope_cubeCombPolytope _).empty_mem
        hraw₁.isSimpleCombPolytope.empty_mem hraw₂.isObtainedByCodimTwoShavings)
  exact (he₁.prod he₂).inCubeShavingClass
    (inCubeShavingClass_iff_isObtainedByCodimTwoShavings.mpr hchain)

private theorem inCubeShavingClass_face_intervalCombPolytope {I : Finset (Fin 2)}
    (hI : I ∈ intervalCombPolytope.nerve) : (intervalCombPolytope.face I).InCubeShavingClass := by
  by_cases hI0 : I = ∅
  · subst hI0
    exact (isCombEquiv_face_empty isSimpleCombPolytope_intervalCombPolytope).symm.inCubeShavingClass
      InCubeShavingClass.interval
  · have hIcard : I.card = 1 := by
      have := mem_nerve_intervalCombPolytope_iff.mp hI
      have := (Finset.nonempty_iff_ne_empty.mpr hI0).card_pos; omega
    have : IsEmpty (FaceFacet intervalCombPolytope I) := ⟨fun u ↦ by
      have hle := mem_nerve_intervalCombPolytope_iff.mp u.2.2
      rw [Finset.card_insert_of_notMem u.2.1, hIcard] at hle; omega⟩
    exact (isCombEquiv_cubeCombPolytope_zero_of_isEmpty (P := intervalCombPolytope.face I)
      (by simp [hIcard]) (by rw [mem_nerve_face_iff
        isSimpleCombPolytope_intervalCombPolytope.isDownwardClosed]; simpa using hI)).symm
      |>.inCubeShavingClass (InCubeShavingClass.cube 0)

private theorem inCubeShavingClass_face_cubeCombPolytope (n : ℕ) :
    ∀ {I : Finset (Fin n × Fin 2)}, I ∈ (cubeCombPolytope n).nerve →
      ((cubeCombPolytope n).face I).InCubeShavingClass := by
  induction n with
  | zero =>
    intro I _; obtain rfl : I = ∅ := Finset.eq_empty_of_isEmpty I
    exact (isCombEquiv_face_empty
      (isSimpleCombPolytope_cubeCombPolytope 0)).symm.inCubeShavingClass (InCubeShavingClass.cube 0)
  | succ n ih =>
    intro I hI
    obtain ⟨e⟩ := isCombEquiv_iff.mp (isCombEquiv_cubeCombPolytope_succ n)
    let K := I.map e.facetEquiv.toEmbedding
    have hK : K ∈ ((cubeCombPolytope n).prod intervalCombPolytope).nerve :=
      e.map_mem_nerve_iff.mpr hI
    obtain ⟨hKL, hKR⟩ := mem_nerve_prod_iff.mp hK
    have he1 : IsCombEquiv ((cubeCombPolytope (n + 1)).face I)
        (((cubeCombPolytope n).prod intervalCombPolytope).face K) := by
      have h := isCombEquiv_face_mapEquiv
        (isSimpleCombPolytope_cubeCombPolytope (n + 1)).isDownwardClosed e.facetEquiv I
      rwa [e.map_nerve] at h
    have he2 := isCombEquiv_face_prod (isSimpleCombPolytope_cubeCombPolytope n).isDownwardClosed
      isSimpleCombPolytope_intervalCombPolytope.isDownwardClosed hK
      ((isSimpleCombPolytope_cubeCombPolytope n).card_le_dim hKL)
      (isSimpleCombPolytope_intervalCombPolytope.card_le_dim hKR)
    exact (he1.trans he2).symm.inCubeShavingClass
      ((ih hKL).prod (inCubeShavingClass_face_intervalCombPolytope hKR))

/-- Every face link of a raw cube shaving belongs to `\mathcal{P}^{cube}`. -/
theorem IsRawCubeShaving.face {F : Type} [DecidableEq F] {P : CombPolytope F}
    (hraw : IsRawCubeShaving P) :
    ∀ {I : Finset F}, I ∈ P.nerve → (P.face I).InCubeShavingClass := by
  induction hraw with
  | cube n => exact fun hI ↦ inCubeShavingClass_face_cubeCombPolytope n hI
  | @shaveFace _ _ P₀ σ hP₀ _ hcard ih =>
    intro K hK
    have hsimple₀ := hP₀.isSimpleCombPolytope; have hdown₀ := hsimple₀.isDownwardClosed
    let I := K.eraseNone
    have hpos : 1 ≤ (σ \ I).card :=
      (Finset.sdiff_nonempty.mpr (not_subset_eraseNone_of_mem_nerve_shaveFace hK)).card_pos
    have hle : (σ \ I).card ≤ 2 := (Finset.card_le_card Finset.sdiff_subset).trans hcard.le
    by_cases hnone : none ∈ K
    · rw [eq_insertNone_eraseNone_of_mem hnone] at hK ⊢
      have hIσ := (mem_nerve_shaveFace_insertNone_iff.mp hK).2
      rcases (by omega : (σ \ I).card = 1 ∨ (σ \ I).card = 2) with h1 | h2
      · exact (isCombEquiv_face_insertNone_shaveFace_of_sdiff_card_eq_one hdown₀
          h1).symm.inCubeShavingClass (ih hIσ)
      · have he := isCombEquiv_face_insertNone_shaveFace hdown₀ hIσ (h2 ▸ le_rfl)
          (hsimple₀.card_le_dim hIσ)
        rw [h2] at he
        exact he.symm.inCubeShavingClass ((ih hIσ).prod InCubeShavingClass.simplex_one)
    · rw [eq_map_some_eraseNone_of_notMem hnone] at hK ⊢
      have hI := (mem_nerve_shaveFace_map_some_iff.mp hK).1
      by_cases hIσ : I ∪ σ ∈ P₀.nerve
      · rcases (by omega : (σ \ I).card = 1 ∨ (σ \ I).card = 2) with h1 | h2
        · exact (isCombEquiv_face_map_some_shaveFace_of_sdiff_card_eq_one hdown₀ h1
            hIσ).symm.inCubeShavingClass (ih hI)
        · exact (isCombEquiv_face_map_some_shaveFace_of_two_le_sdiff_card hdown₀ hIσ
            (h2 ▸ le_rfl)).symm.inCubeShavingClass
            ((ih hI).shaveFace (liftToFaceFacet_mem_nerve_face hdown₀ hIσ)
              (by rw [card_liftToFaceFacet, h2]))
      · exact (isCombEquiv_face_map_some_shaveFace_of_union_notMem hdown₀
          hIσ).symm.inCubeShavingClass (ih hI)

/-- `\mathcal{P}^{cube}` is closed under taking arbitrary face links `P.face I` (`I ∈ P.nerve`). -/
theorem InCubeShavingClass.face {F : Type*} [DecidableEq F] {P : CombPolytope F}
    (hP : P.InCubeShavingClass) {I : Finset F} (hI : I ∈ P.nerve) :
    (P.face I).InCubeShavingClass := by
  obtain ⟨_, _, P₀, hraw, he⟩ := hP; obtain ⟨e⟩ := isCombEquiv_iff.mp he
  let I₀ := I.map e.facetEquiv.symm.toEmbedding
  have hIeq : I₀.map e.facetEquiv.toEmbedding = I := by ext x; simp [I₀]
  have he_face : IsCombEquiv (P₀.face I₀) (P.face I) := by
    have h := isCombEquiv_face_mapEquiv hraw.isSimpleCombPolytope.isDownwardClosed e.facetEquiv I₀
    rwa [e.map_nerve, hIeq] at h
  exact he_face.inCubeShavingClass (hraw.face (e.map_mem_nerve_iff.mp (hIeq.symm ▸ hI)))

/-- Every facet `P.face {f}` of a polytope in `\mathcal{P}^{cube}` belongs to `\mathcal{P}^{cube}`.
-/
theorem InCubeShavingClass.face_singleton {F : Type*} [DecidableEq F] {P : CombPolytope F}
    (hP : P.InCubeShavingClass) (f : F) : (P.face {f}).InCubeShavingClass :=
  hP.face (hP.isSimpleCombPolytope.singleton_mem f)

/-- Positive `[Nontrivial]` witness: the standard `2`-cube `I²` belongs to `\mathcal{P}^{cube}`. -/
theorem inCubeShavingClass_cubeCombPolytope_two : (cubeCombPolytope 2).InCubeShavingClass :=
  InCubeShavingClass.cube 2

/-- Positive `[Nontrivial]` witness: shaving a vertex of `I²` produces a simple flag pentagon in
`\mathcal{P}^{cube}`. -/
theorem exists_nontrivial_inCubeShavingClass :
    ∃ P : CombPolytope (Option (Fin 2 × Fin 2)),
      P.InCubeShavingClass ∧ P.IsSimpleCombPolytope ∧ P.IsFlagPolytope := by
  let σ : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
  have hσ : σ ∈ (cubeCombPolytope 2).nerve := by rw [mem_nerve_cubeCombPolytope_iff]; decide
  have hP : ((cubeCombPolytope 2).shaveFace σ).InCubeShavingClass :=
    (InCubeShavingClass.cube 2).shaveFace hσ (by decide)
  exact ⟨(cubeCombPolytope 2).shaveFace σ, hP, hP.isSimpleCombPolytope, hP.isFlagPolytope⟩

/-- Negative `[Nontrivial]` witness: the `2`-simplex `Δ²` does not belong to `\mathcal{P}^{cube}`,
since every member of `\mathcal{P}^{cube}` is flag whereas `Δ²` is not flag. -/
theorem not_inCubeShavingClass_simplexCombPolytope_two :
    ¬ (simplexCombPolytope 2).InCubeShavingClass := fun h ↦ by
  have := isFlagPolytope_simplexCombPolytope_iff.mp h.isFlagPolytope; omega

end CubeShavingClass

end CombPolytope
