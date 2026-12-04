module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.KruskalKatona
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import PaperLib.Combinatorics.CubicalComplex.Basic
public import PaperLib.Combinatorics.CubicalComplex.VertexLink.Median

/-!
# Simplicial Vertex and Face Links, Purity, and Coface Euler Identities

This module develops simplicial vertex links and face links of combinatorial cubical complexes,
Gromov's flag-link condition, the strict coface order isomorphism, purity of vertex links, and the
alternating coface Euler formula over arbitrary coordinate index types `ι`.

## Main declarations

- `CubicalComplex.vertexLink`, `CubicalComplex.faceLink`: simplicial vertex and face links as
  `PreAbstractSimplicialComplex ι`.
- `CubicalComplex.HasFlagLinks`: Gromov's flag-link condition requiring every vertex link to satisfy
  `PreAbstractSimplicialComplex.IsFlag`.
- `CubicalComplex.faceLinkOrderIsoStrictCofaces`: order isomorphism between `K.faceLink a` and
  strict cofaces `{e ∈ K | a < e}`.
- `CubicalComplex.IsPure.vertexLink_ne_bot`, `CubicalComplex.IsPure.isPure_vertexLink`: nonvoidness
  and purity of vertex links of pure cubical complexes.
- `CubicalComplex.finsum_cofaces_neg_one_pow_dim_sub_eq_one_sub_eulerChar_faceLink`,
  `CubicalComplex.sum_cofaces_neg_one_pow_dim_sub_eq_one_sub_eulerChar_faceLink`: alternating coface
  Euler formulas.
-/

@[expose] public section

namespace CubicalComplex

section VertexAndFaceLinks
variable {ι : Type*}

/-- The simplicial vertex link `K.vertexLink x` of a cubical complex `K` at a hypercube vertex
`x : ι → Bool`, with faces `{σ : Finset ι | σ.Nonempty ∧ Subcube.ofVertexFinset x σ ∈ K}`. -/
def vertexLink (K : CubicalComplex ι) (x : ι → Bool) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ Subcube.ofVertexFinset x σ ∈ K}
  isRelLowerSet_faces := fun {_} ⟨hσne, hσK⟩ ↦
    ⟨hσne, fun _ hτσ hτne ↦
      ⟨hτne, K.mem_of_le hσK (Subcube.ofVertexFinset_le_ofVertexFinset_iff.mpr hτσ)⟩⟩

/-- Definitional expansion of `CubicalComplex.vertexLink`. -/
lemma vertexLink_def (K : CubicalComplex ι) (x : ι → Bool) :
    K.vertexLink x =
      { faces := {σ : Finset ι | σ.Nonempty ∧ Subcube.ofVertexFinset x σ ∈ K}
        isRelLowerSet_faces := fun {_} ⟨hσne, hσK⟩ ↦
          ⟨hσne, fun _ hτσ hτne ↦
            ⟨hτne, K.mem_of_le hσK (Subcube.ofVertexFinset_le_ofVertexFinset_iff.mpr hτσ)⟩⟩ } := rfl

/-- Membership characterization for simplices of the vertex link `K.vertexLink x`. -/
@[simp, grind =] theorem mem_vertexLink_iff {K : CubicalComplex ι} {x : ι → Bool} {σ : Finset ι} :
    σ ∈ K.vertexLink x ↔ σ.Nonempty ∧ Subcube.ofVertexFinset x σ ∈ K := Iff.rfl

/-- Every vertex link of the empty cubical complex `⊥` is `⊥`. -/
@[simp] theorem vertexLink_bot (x : ι → Bool) :
    (⊥ : CubicalComplex ι).vertexLink x = ⊥ :=
  eq_bot_iff.mpr fun _ h ↦ h.2

/-- Every vertex link of the top cubical complex `⊤` is `⊤`. -/
@[simp] theorem vertexLink_top (x : ι → Bool) :
    (⊤ : CubicalComplex ι).vertexLink x = ⊤ :=
  SetLike.ext fun σ ↦
    ⟨fun h ↦ (mem_vertexLink_iff.mp h).1,
      fun h ↦ mem_vertexLink_iff.mpr ⟨h, Subcube.isFiniteDim_ofVertexFinset x σ⟩⟩

/-- At any vertex `x ∉ K.vertexSet`, the vertex link `K.vertexLink x` is the void precomplex `⊥`. -/
theorem vertexLink_eq_bot_of_notMem_vertexSet {K : CubicalComplex ι} {x : ι → Bool}
    (hx : x ∉ K.vertexSet) : K.vertexLink x = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨_, hσK⟩ := mem_vertexLink_iff.mp hσ
  have hx_mem : x ∈ (Subcube.ofVertexFinset x σ).verts := by
    rw [Subcube.mem_verts_ofVertexFinset_iff]
    exact fun _ _ ↦ rfl
  exact hx (K.mem_vertexSet_iff.mpr (K.vertex_mem_of_mem_verts hσK hx_mem))

/-- `vertexLink` is monotone with respect to cubical subcomplex inclusion. -/
theorem vertexLink_mono {K L : CubicalComplex ι} (hKL : K ≤ L) (x : ι → Bool) :
    K.vertexLink x ≤ L.vertexLink x :=
  fun _ ⟨hσne, hσK⟩ ↦ ⟨hσne, hKL hσK⟩

/-- Vertex links commute with binary intersections of cubical complexes. -/
@[simp] theorem vertexLink_inf (K L : CubicalComplex ι) (x : ι → Bool) :
    (K ⊓ L).vertexLink x = K.vertexLink x ⊓ L.vertexLink x := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_vertexLink_iff, mem_inf_iff, PreAbstractSimplicialComplex.mem_inf]
  tauto

/-- The simplicial face link `K.faceLink a` of a cubical complex `K` at an arbitrary subcube
`a : Subcube ι`, consisting of nonempty `σ : Finset ι` disjoint from `a.freeSet` such that
`a.freeExtend σ ∈ K`. -/
def faceLink (K : CubicalComplex ι) (a : Subcube ι) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ Disjoint (σ : Set ι) a.freeSet ∧ a.freeExtend σ ∈ K}
  isRelLowerSet_faces := fun {_} ⟨hσne, hdisj, hσK⟩ ↦
    ⟨hσne, fun _ hτσ hτne ↦
      ⟨hτne, hdisj.mono_left (Finset.coe_subset.mpr hτσ),
        K.mem_of_le hσK (Subcube.freeExtend_mono hτσ)⟩⟩

/-- Definitional expansion of `CubicalComplex.faceLink`. -/
lemma faceLink_def (K : CubicalComplex ι) (a : Subcube ι) :
    K.faceLink a =
      { faces := {σ : Finset ι | σ.Nonempty ∧ Disjoint (σ : Set ι) a.freeSet ∧ a.freeExtend σ ∈ K}
        isRelLowerSet_faces := fun {_} ⟨hσne, hdisj, hσK⟩ ↦
          ⟨hσne, fun _ hτσ hτne ↦
            ⟨hτne, hdisj.mono_left (Finset.coe_subset.mpr hτσ),
              K.mem_of_le hσK (Subcube.freeExtend_mono hτσ)⟩⟩ } := rfl

/-- Membership characterization for simplices of the face link `K.faceLink a`. -/
@[simp, grind =] theorem mem_faceLink_iff {K : CubicalComplex ι} {a : Subcube ι} {σ : Finset ι} :
    σ ∈ K.faceLink a ↔ σ.Nonempty ∧ Disjoint (σ : Set ι) a.freeSet ∧ a.freeExtend σ ∈ K := Iff.rfl

/-- Every face link of the empty cubical complex `⊥` is `⊥`. -/
@[simp] theorem faceLink_bot (a : Subcube ι) :
    (⊥ : CubicalComplex ι).faceLink a = ⊥ :=
  eq_bot_iff.mpr fun _ h ↦ h.2.2

/-- The face link at a `0`-dimensional vertex subcube `Subcube.vertex x` equals `K.vertexLink x`. -/
@[simp] theorem faceLink_vertex_eq_vertexLink (K : CubicalComplex ι) (x : ι → Bool) :
    K.faceLink (Subcube.vertex x) = K.vertexLink x := by
  refine SetLike.ext fun σ ↦ ?_
  simp

/-- Gromov's flag-link condition on a cubical complex `K`: every vertex link `K.vertexLink x` is a
flag simplicial precomplex (`PreAbstractSimplicialComplex.IsFlag`). -/
class HasFlagLinks (K : CubicalComplex ι) : Prop where
  /-- Every vertex link of `K` satisfies `PreAbstractSimplicialComplex.IsFlag`. -/
  isFlag_vertexLink : ∀ x : ι → Bool, (K.vertexLink x).IsFlag

/-- Characterization of `CubicalComplex.HasFlagLinks` in terms of all vertex links being flag. -/
@[simp, grind =] theorem hasFlagLinks_iff {K : CubicalComplex ι} :
    K.HasFlagLinks ↔ ∀ x : ι → Bool, (K.vertexLink x).IsFlag :=
  ⟨fun h ↦ h.isFlag_vertexLink, fun h ↦ ⟨h⟩⟩

private theorem isFlag_bot_precomplex {α : Type*} :
    (⊥ : PreAbstractSimplicialComplex α).IsFlag := by
  rw [PreAbstractSimplicialComplex.isFlag_iff]
  intro σ hσ hsub
  obtain ⟨v, hv⟩ := hσ
  exact @hsub {v} (Finset.singleton_nonempty v)
    (Finset.singleton_subset_iff.mpr hv) (by rw [Finset.card_singleton]; decide)

/-- Gromov's flag-link condition holds on all `x : ι → Bool` iff it holds on active vertices
`x ∈ K.vertexSet`. -/
theorem hasFlagLinks_iff_forall_mem_vertexSet {K : CubicalComplex ι} :
    K.HasFlagLinks ↔ ∀ x ∈ K.vertexSet, (K.vertexLink x).IsFlag := by
  rw [hasFlagLinks_iff]
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  by_cases hx : x ∈ K.vertexSet
  · exact h x hx
  · rw [K.vertexLink_eq_bot_of_notMem_vertexSet hx]
    exact isFlag_bot_precomplex

end VertexAndFaceLinks

section CofaceOrderIsoPurityEuler
variable {ι : Type*}

/-- If `e ∈ K` is a strict coface `a < e`, then `(e.freeSet \ a.freeSet).toFinset` belongs to
`K.faceLink a` and extending `a` by it recovers `e`. -/
theorem strictCoface_sdiff_mem_faceLink {K : CubicalComplex ι} {a e : Subcube ι}
    (heK : e ∈ K) (hae : a < e) :
    ((K.isFiniteDim_of_mem heK).sdiff (t := a.freeSet)).toFinset ∈ K.faceLink a ∧
      a.freeExtend ((K.isFiniteDim_of_mem heK).sdiff (t := a.freeSet)).toFinset = e := by
  set hfin : (e.freeSet \ a.freeSet).Finite := (K.isFiniteDim_of_mem heK).sdiff
  set σ : Finset ι := hfin.toFinset
  have hcoe : (σ : Set ι) = e.freeSet \ a.freeSet := hfin.coe_toFinset
  have hne_set : (e.freeSet \ a.freeSet).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hae.ne (Subcube.eq_of_le_of_freeSet_eq hae.le
      (Set.Subset.antisymm (Subcube.freeSet_mono hae.le) hempty))
  have hσne : σ.Nonempty := Finset.coe_nonempty.mp (hcoe ▸ hne_set)
  have hdisj : Disjoint (σ : Set ι) a.freeSet := by
    rw [hcoe]
    exact Set.disjoint_sdiff_left
  have hext : a.freeExtend σ = e := by
    refine Subcube.ext fun i ↦ ?_
    by_cases hi : i ∈ σ
    · have hie : i ∈ e.freeSet := ((hcoe ▸ Finset.mem_coe.mpr hi) : i ∈ e.freeSet \ a.freeSet).1
      rw [Subcube.freeExtend_apply_of_mem hi, Subcube.mem_freeSet_iff.mp hie]
    · have hnot : i ∉ e.freeSet \ a.freeSet := fun h ↦ hi (hfin.mem_toFinset.mpr h)
      rw [Subcube.freeExtend_apply_of_notMem hi]
      cases hei : e i with
      | none =>
        have hia : i ∈ a.freeSet := by
          by_contra hna
          exact hnot ⟨hei, hna⟩
        exact Subcube.mem_freeSet_iff.mp hia
      | some b =>
        exact hae.le i b hei
  exact ⟨⟨hσne, hdisj, hext.symm ▸ heK⟩, hext⟩

/-- Order isomorphism `(K.faceLink a, ⊆) ≃o ({e ∈ K | a < e}, ≤)` sending `σ` to `a.freeExtend σ`
with inverse sending `e` to `(e.freeSet \ a.freeSet).toFinset`. -/
noncomputable def faceLinkOrderIsoStrictCofaces (K : CubicalComplex ι) (a : Subcube ι) :
    TauCeti.SetLike.Face (K.faceLink a) ≃o {e : Subcube ι // e ∈ K ∧ a < e} where
  toFun σ :=
    ⟨a.freeExtend σ.1, σ.2.2.2,
      Subcube.lt_freeExtend_of_nonempty_of_disjoint σ.2.1 σ.2.2.1⟩
  invFun e :=
    ⟨((K.isFiniteDim_of_mem e.2.1).sdiff (t := a.freeSet)).toFinset,
      (strictCoface_sdiff_mem_faceLink e.2.1 e.2.2).1⟩
  left_inv σ := by
    refine Subtype.ext ?_
    ext i
    simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Subcube.freeSet_freeExtend, Set.mem_union,
      Finset.mem_coe]
    refine ⟨fun h ↦ h.1.resolve_left h.2, fun hi ↦ ⟨Or.inr hi, ?_⟩⟩
    exact Set.disjoint_left.mp σ.2.2.1 hi
  right_inv e := Subtype.ext (strictCoface_sdiff_mem_faceLink e.2.1 e.2.2).2
  map_rel_iff' := by
    intro σ₁ σ₂
    change a.freeExtend σ₁.1 ≤ a.freeExtend σ₂.1 ↔ σ₁ ≤ σ₂
    rw [Subcube.freeExtend_le_freeExtend_iff_of_disjoint σ₁.2.2.1, TauCeti.SetLike.face_le_iff]

/-- Underlying strict coface subcube of `faceLinkOrderIsoStrictCofaces K a σ`. -/
@[simp] theorem coe_faceLinkOrderIsoStrictCofaces_apply (K : CubicalComplex ι) (a : Subcube ι)
    (σ : TauCeti.SetLike.Face (K.faceLink a)) :
    (faceLinkOrderIsoStrictCofaces K a σ : Subcube ι) = a.freeExtend σ.1 := rfl

/-- Underlying coordinate finset of `(faceLinkOrderIsoStrictCofaces K a).symm e`. -/
@[simp] theorem coe_faceLinkOrderIsoStrictCofaces_symm_apply (K : CubicalComplex ι)
    (a : Subcube ι) (e : {e : Subcube ι // e ∈ K ∧ a < e}) :
    ((faceLinkOrderIsoStrictCofaces K a).symm e : Finset ι) =
      ((K.isFiniteDim_of_mem e.2.1).sdiff (t := a.freeSet)).toFinset := rfl

/-- For `a.IsFiniteDim`, the strict coface `faceLinkOrderIsoStrictCofaces K a σ` has dimension
`a.dim + σ.1.card`. -/
theorem dim_faceLinkOrderIsoStrictCofaces {K : CubicalComplex ι} {a : Subcube ι}
    (ha : a.IsFiniteDim) (σ : TauCeti.SetLike.Face (K.faceLink a)) :
    (faceLinkOrderIsoStrictCofaces K a σ).1.dim = a.dim + σ.1.card :=
  ha.dim_freeExtend_of_disjoint σ.2.2.1

/-- For `a.IsFiniteDim`, the relative dimension of `faceLinkOrderIsoStrictCofaces K a σ` over `a`
equals `σ.1.card`. -/
theorem dim_faceLinkOrderIsoStrictCofaces_sub {K : CubicalComplex ι} {a : Subcube ι}
    (ha : a.IsFiniteDim) (σ : TauCeti.SetLike.Face (K.faceLink a)) :
    (faceLinkOrderIsoStrictCofaces K a σ).1.dim - a.dim = σ.1.card := by
  rw [dim_faceLinkOrderIsoStrictCofaces ha σ, Nat.add_sub_cancel_left]

/-- If `K` is pure of dimension `m ≥ 1` and `x ∈ K.vertexSet`, then `K.vertexLink x` is nonvoid
(`K.vertexLink x ≠ ⊥`). -/
theorem IsPure.vertexLink_ne_bot {K : CubicalComplex ι} {m : ℕ} (hK : K.IsPure m) (hm : 1 ≤ m)
    {x : ι → Bool} (hx : x ∈ K.vertexSet) : K.vertexLink x ≠ ⊥ := by
  obtain ⟨e, heK, hxe, hdim⟩ := hK (K.mem_vertexSet_iff.mp hx)
  have hx_verts : x ∈ e.verts := Subcube.vertex_le_iff.mp hxe
  have he_fin : e.IsFiniteDim := K.isFiniteDim_of_mem heK
  let τ : Finset ι := he_fin.freeFinset
  have hτ_card : τ.card = m := he_fin.card_freeFinset.trans hdim
  have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
  have hτ_mem : τ ∈ K.vertexLink x := by
    rw [mem_vertexLink_iff, Subcube.ofVertexFinset_mem_verts_freeFinset hx_verts he_fin]
    exact ⟨hτ_ne, heK⟩
  intro hbot
  rw [hbot] at hτ_mem
  exact hτ_mem

/-- Purity of vertex links: if `K` is pure of dimension `m ≥ 1`, then every vertex link
`K.vertexLink x` (`x : ι → Bool`) is pure of simplicial dimension `m - 1`. -/
theorem IsPure.isPure_vertexLink {K : CubicalComplex ι} {m : ℕ} (hK : K.IsPure m) (hm : 1 ≤ m)
    (x : ι → Bool) : (K.vertexLink x).IsPure (m - 1) := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨_, hσK⟩ := mem_vertexLink_iff.mp hσ
  obtain ⟨e, heK, hce, hdim⟩ := hK hσK
  have hx_c : x ∈ (Subcube.ofVertexFinset x σ).verts := by
    rw [Subcube.mem_verts_ofVertexFinset_iff]
    exact fun _ _ ↦ rfl
  have hx_e : x ∈ e.verts := Subcube.le_iff_verts_subset.mp hce hx_c
  have he_fin : e.IsFiniteDim := K.isFiniteDim_of_mem heK
  let τ : Finset ι := he_fin.freeFinset
  have hτ_card : τ.card = m - 1 + 1 := by
    rw [he_fin.card_freeFinset, hdim]
    omega
  have hστ : σ ⊆ τ := by
    have hle : Subcube.ofVertexFinset x σ ≤ Subcube.ofVertexFinset x τ := by
      rwa [Subcube.ofVertexFinset_mem_verts_freeFinset hx_e he_fin]
    exact Subcube.ofVertexFinset_le_ofVertexFinset_iff.mp hle
  refine ⟨τ, ?_, hστ, hτ_card⟩
  rw [mem_vertexLink_iff, Subcube.ofVertexFinset_mem_verts_freeFinset hx_e he_fin]
  exact ⟨Finset.card_pos.mp (by omega), heK⟩

/-- Every face link of a finite cubical complex has finitely many simplices. -/
theorem Finite.faces_faceLink {K : CubicalComplex ι} (hK : K.cells.Finite) (a : Subcube ι) :
    (K.faceLink a).faces.Finite := by
  have hsub : {e : Subcube ι | e ∈ K ∧ a < e}.Finite := hK.subset fun _ h ↦ h.1
  have : Finite {e : Subcube ι // e ∈ K ∧ a < e} := hsub.to_subtype
  have : Finite (TauCeti.SetLike.Face (K.faceLink a)) :=
    Finite.of_equiv _ (faceLinkOrderIsoStrictCofaces K a).toEquiv.symm
  exact Set.toFinite (K.faceLink a).faces

/-- Alternating coface Euler formula (finitely supported form): for a finite cubical complex `K`
and a cell `a ∈ K`,
`∑ᶠ e : {e // e ∈ K ∧ a ≤ e}, (-1) ^ (e.1.dim - a.dim) = 1 - (K.faceLink a).eulerChar`. -/
theorem finsum_cofaces_neg_one_pow_dim_sub_eq_one_sub_eulerChar_faceLink {K : CubicalComplex ι}
    (hK : K.cells.Finite) {a : Subcube ι} (ha : a ∈ K) :
    (∑ᶠ e : {e : Subcube ι // e ∈ K ∧ a ≤ e}, (-1 : ℤ) ^ (e.1.dim - a.dim)) =
      1 - (K.faceLink a).eulerChar := by
  classical
  let _ : Fintype {e : Subcube ι // e ∈ K ∧ a ≤ e} :=
    (hK.subset (t := {e : Subcube ι | e ∈ K ∧ a ≤ e}) fun _ h ↦ h.1).fintype
  rw [finsum_eq_sum_of_fintype]
  have hbij :
      ∑ e : {e : Subcube ι // e ∈ K ∧ a ≤ e}, (-1 : ℤ) ^ (e.1.dim - a.dim) =
        ∑ e ∈ hK.toFinset.filter (fun e ↦ a ≤ e), (-1 : ℤ) ^ (e.dim - a.dim) :=
    Finset.sum_bij (fun e _ ↦ e.1)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr e.2.1, e.2.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦
        let ⟨heK, hae⟩ := Finset.mem_filter.mp he
        ⟨⟨e, hK.mem_toFinset.mp heK, hae⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  have ha_fin : a.IsFiniteDim := K.isFiniteDim_of_mem ha
  have hlk_fin : (K.faceLink a).faces.Finite := Finite.faces_faceLink hK a
  have ha_mem_filt : a ∈ hK.toFinset.filter (fun e ↦ a ≤ e) :=
    Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr ha, le_rfl⟩
  have herase :
      (hK.toFinset.filter (fun e ↦ a ≤ e)).erase a =
        hK.toFinset.filter (fun e ↦ a < e) := by
    ext e
    simp only [Finset.mem_erase, Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff,
      lt_iff_le_and_ne]
    exact ⟨fun ⟨hne, heK, hle⟩ ↦ ⟨heK, hle, hne.symm⟩,
      fun ⟨heK, hle, hne⟩ ↦ ⟨hne.symm, heK, hle⟩⟩
  rw [← Finset.add_sum_erase _ _ ha_mem_filt, Nat.sub_self, pow_zero, herase,
    PreAbstractSimplicialComplex.eulerChar_eq_sum_toFinset hlk_fin]
  have hbij2 :
      ∑ e ∈ hK.toFinset.filter (fun e ↦ a < e), (-1 : ℤ) ^ (e.dim - a.dim) =
        ∑ σ ∈ hlk_fin.toFinset, (-1 : ℤ) ^ σ.card := by
    refine (Finset.sum_bij
      (fun (σ : Finset ι) (hσ : σ ∈ hlk_fin.toFinset) ↦ a.freeExtend σ)
      (fun σ hσ ↦ ?_)
      (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ ?_)
      (fun e he ↦ ?_)
      (fun σ hσ ↦ ?_)).symm
    · obtain ⟨hσne, hdisj, hσK⟩ := mem_faceLink_iff.mp (hlk_fin.mem_toFinset.mp hσ)
      exact Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hσK,
        Subcube.lt_freeExtend_of_nonempty_of_disjoint hσne hdisj⟩
    · let hf₁ : TauCeti.SetLike.Face (K.faceLink a) := ⟨σ₁, hlk_fin.mem_toFinset.mp hσ₁⟩
      let hf₂ : TauCeti.SetLike.Face (K.faceLink a) := ⟨σ₂, hlk_fin.mem_toFinset.mp hσ₂⟩
      have hiso : faceLinkOrderIsoStrictCofaces K a hf₁ = faceLinkOrderIsoStrictCofaces K a hf₂ :=
        Subtype.ext heq
      exact congrArg Subtype.val ((faceLinkOrderIsoStrictCofaces K a).injective hiso)
    · obtain ⟨heK_fin, hae⟩ := Finset.mem_filter.mp he
      have heK : e ∈ K := hK.mem_toFinset.mp heK_fin
      let σ := (faceLinkOrderIsoStrictCofaces K a).symm ⟨e, heK, hae⟩
      refine ⟨σ.1, hlk_fin.mem_toFinset.mpr σ.2, ?_⟩
      exact congrArg Subtype.val
        ((faceLinkOrderIsoStrictCofaces K a).apply_symm_apply ⟨e, heK, hae⟩)
    · obtain ⟨_, hdisj, _⟩ := mem_faceLink_iff.mp (hlk_fin.mem_toFinset.mp hσ)
      rw [ha_fin.dim_freeExtend_of_disjoint hdisj, Nat.add_sub_cancel_left]
  rw [hbij2]
  have hneg :
      ∑ σ ∈ hlk_fin.toFinset, (-1 : ℤ) ^ (σ.card + 1) =
        -∑ σ ∈ hlk_fin.toFinset, (-1 : ℤ) ^ σ.card := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [pow_succ]; ring
  rw [hneg]
  ring

/-- Alternating coface Euler formula: for a finite cubical complex `K` and a cell `a ∈ K`,
`∑_{e ∈ K, a ≤ e} (-1)^{\dim(e) - \dim(a)} = 1 - \chi(\mathrm{lk}_K(a))`. -/
theorem sum_cofaces_neg_one_pow_dim_sub_eq_one_sub_eulerChar_faceLink {K : CubicalComplex ι}
    (hK : K.cells.Finite) {a : Subcube ι} (ha : a ∈ K)
    [DecidablePred (fun e : Subcube ι ↦ a ≤ e)] :
    ∑ e ∈ hK.toFinset.filter (fun e ↦ a ≤ e), (-1 : ℤ) ^ (e.dim - a.dim) =
      1 - (K.faceLink a).eulerChar := by
  rw [← finsum_cofaces_neg_one_pow_dim_sub_eq_one_sub_eulerChar_faceLink hK ha]
  classical
  let _ : Fintype {e : Subcube ι // e ∈ K ∧ a ≤ e} :=
    (hK.subset (t := {e : Subcube ι | e ∈ K ∧ a ≤ e}) fun _ h ↦ h.1).fintype
  rw [finsum_eq_sum_of_fintype]
  symm
  exact Finset.sum_bij (fun (e : {e : Subcube ι // e ∈ K ∧ a ≤ e}) _ ↦ e.1)
    (fun e _ ↦ Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr e.2.1, e.2.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦
      let ⟨heK, hae⟩ := Finset.mem_filter.mp he
      ⟨⟨e, hK.mem_toFinset.mp heK, hae⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end CofaceOrderIsoPurityEuler

end CubicalComplex
