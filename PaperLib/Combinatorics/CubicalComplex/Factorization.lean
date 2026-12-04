module

public import PaperLib.Combinatorics.Design.TDesignAdmissibility
public import PaperLib.Combinatorics.CubicalComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Cubical and Simplicial Isomorphisms, Dimension, and Skeletal Factorizations

Domain-agnostic theory of face-poset isomorphisms and skeletal factorizations for both
combinatorial cubical complexes (`CubicalComplex`) and simplicial precomplexes
(`PreAbstractSimplicialComplex`):

1. **Cubical Isomorphisms, Dimension, and Factorizations (`CubicalComplex`)**:
   - `CubicalComplex.Iso`: order isomorphisms `K.Cell ≃o L.Cell` of cubical face posets, proving
     automatic dimension preservation (`CubicalComplex.Iso.dim_eq`), face-count equality, and purity
     invariance.
   - `CubicalComplex.HasDim` and `CubicalComplex.Factors L K l`: equality of dimension `l` together
     with a finite family of subcomplexes of `K`, each isomorphic to `L`, covering `K` and
     partitioning the `l`-dimensional cells of `K`.
   - Local $h$-face incidence divisibility
     (`CubicalComplex.Factors.isTDesignAdmissible_of_cubeSkeleton`): if
     `((⊤ : CubicalComplex (Fin (l + 1))).skeleton l).Factors`
     `((⊤ : CubicalComplex (Fin n)).skeleton l) l` (`1 ≤ l`), then
     `PaperLib.BlockDesign.IsTDesignAdmissible l n (l + 1) 1`.
2. **Simplicial Isomorphisms, Vertex Embeddings, and Factorizations
   (`PreAbstractSimplicialComplex`)**:
   - `PreAbstractSimplicialComplex.Iso`, `PreAbstractSimplicialComplex.Iso.card_eq`,
     `PreAbstractSimplicialComplex.Iso.vertexEquiv`, `PreAbstractSimplicialComplex.Iso.map_face_eq`:
     face-poset order isomorphisms automatically preserve simplex cardinalities and act via
     induced vertex bijections.
   - `PreAbstractSimplicialComplex.HasDim` and `PreAbstractSimplicialComplex.Factors`.

## Main declarations

- `CubicalComplex.Iso`, `CubicalComplex.Iso.dim_eq`, `CubicalComplex.Iso.faceCount_eq`,
  `CubicalComplex.Iso.isPure_iff`, `CubicalComplex.HasDim`, `CubicalComplex.Factors`,
  `CubicalComplex.Factors.of_iso`, `CubicalComplex.Factors.faceCount_dvd`,
  `CubicalComplex.Factors.isTDesignAdmissible_of_cubeSkeleton`.
- `PreAbstractSimplicialComplex.Iso`, `PreAbstractSimplicialComplex.Iso.card_eq`,
  `PreAbstractSimplicialComplex.Iso.exists_singleton`,
  `PreAbstractSimplicialComplex.Iso.vertexEquiv`, `PreAbstractSimplicialComplex.Iso.map_face_eq`,
  `PreAbstractSimplicialComplex.HasDim`, `PreAbstractSimplicialComplex.Factors`.
-/

@[expose] public section

open Finset

/-! ### 1. Cubical Complex Isomorphisms, Dimension, and Skeletal Factorizations -/

namespace CubicalComplex

section IsoAndDim

variable {ι κ μ ν : Type*}

/-- Combinatorial isomorphism of cubical complexes `K` and `L`: an order isomorphism
`K.Cell ≃o L.Cell` of their nonempty cell posets. -/
abbrev Iso (K : CubicalComplex ι) (L : CubicalComplex κ) := K.Cell ≃o L.Cell

private lemma Iso.dim_le_aux :
    ∀ (n : ℕ) {α β : Type*} {A : CubicalComplex α} {B : CubicalComplex β}
      (e : A.Iso B) (c : A.Cell), c.1.dim ≤ n → c.1.dim ≤ (e c).1.dim
  | 0, _, _, _, _, _, _, _ => by omega
  | n + 1, α, β, A, B, e, c, hc => by
    classical
    by_cases hc0 : c.1.dim = 0
    · omega
    · have hcpos : 0 < c.1.dim := Nat.pos_of_ne_zero hc0
      have hcfin : c.1.IsFiniteDim := A.isFiniteDim_of_mem c.2
      have hfree_ne : hcfin.freeFinset.Nonempty := by
        rw [← Finset.card_pos, hcfin.card_freeFinset]
        exact hcpos
      obtain ⟨i, hi⟩ := hfree_ne
      have hif : i ∈ c.1.freeSet := (Subcube.mem_freeFinset_iff hcfin).mp hi
      let d : Subcube α := c.1.facet i true
      have hd_lt : d < c.1 := Subcube.facet_lt_of_mem_freeSet hif true
      have hd_mem : d ∈ A := A.mem_of_le c.2 hd_lt.le
      have hd_dim : d.dim + 1 = c.1.dim := hcfin.dim_facet_of_mem_freeSet hif true
      have hd_le : d.dim ≤ n := by omega
      have hih : d.dim ≤ (e ⟨d, hd_mem⟩).1.dim := Iso.dim_le_aux n e ⟨d, hd_mem⟩ hd_le
      have hed_lt : (e ⟨d, hd_mem⟩).1 < (e c).1 :=
        e.strictMono (Subtype.mk_lt_mk.mpr hd_lt)
      have he_dim_lt : (e ⟨d, hd_mem⟩).1.dim < (e c).1.dim :=
        (B.isFiniteDim_of_mem (e c).2).dim_lt_of_lt hed_lt
      omega

/-- Every cubical isomorphism `e : K.Iso L` automatically preserves combinatorial cell dimension. -/
theorem Iso.dim_eq {K : CubicalComplex ι} {L : CubicalComplex κ} (e : K.Iso L) (c : K.Cell) :
    (e c).1.dim = c.1.dim := by
  have h1 : c.1.dim ≤ (e c).1.dim := Iso.dim_le_aux c.1.dim e c le_rfl
  have h2 : (e c).1.dim ≤ (e.symm (e c)).1.dim :=
    Iso.dim_le_aux (e c).1.dim e.symm (e c) le_rfl
  rw [e.symm_apply_apply] at h2
  omega

/-- Cubical isomorphisms preserve all face counts `faceCount k`. -/
theorem Iso.faceCount_eq {K : CubicalComplex ι} {L : CubicalComplex κ} (e : K.Iso L) (k : ℕ) :
    K.faceCount k = L.faceCount k := by
  rw [faceCount_def, faceCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦
        ⟨(e ⟨c, hc.1⟩).1, (e ⟨c, hc.1⟩).2, (Iso.dim_eq e ⟨c, hc.1⟩).trans hc.2⟩
      invFun := fun ⟨d, hd⟩ ↦
        ⟨(e.symm ⟨d, hd.1⟩).1, (e.symm ⟨d, hd.1⟩).2, (Iso.dim_eq e.symm ⟨d, hd.1⟩).trans hd.2⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        simp only [Subtype.mk.injEq]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨c, hc.1⟩)
      right_inv := fun ⟨d, hd⟩ ↦ by
        simp only [Subtype.mk.injEq]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨d, hd.1⟩) }

/-- Cubical isomorphisms preserve and reflect purity of dimension `d`. -/
theorem Iso.isPure_iff {K : CubicalComplex ι} {L : CubicalComplex κ} (e : K.Iso L) (d : ℕ) :
    K.IsPure d ↔ L.IsPure d := by
  constructor
  · intro hK c hc
    obtain ⟨f, hfK, hcf, hdim⟩ := hK (e.symm ⟨c, hc⟩).2
    refine ⟨(e ⟨f, hfK⟩).1, (e ⟨f, hfK⟩).2, ?_, (Iso.dim_eq e ⟨f, hfK⟩).trans hdim⟩
    have hle : e.symm ⟨c, hc⟩ ≤ ⟨f, hfK⟩ := hcf
    change (⟨c, hc⟩ : L.Cell) ≤ e ⟨f, hfK⟩
    rwa [← OrderIso.symm_apply_le]
  · intro hL c hc
    obtain ⟨f, hfL, hcf, hdim⟩ := hL (e ⟨c, hc⟩).2
    refine ⟨(e.symm ⟨f, hfL⟩).1, (e.symm ⟨f, hfL⟩).2, ?_, (Iso.dim_eq e.symm ⟨f, hfL⟩).trans hdim⟩
    have hle : e ⟨c, hc⟩ ≤ ⟨f, hfL⟩ := hcf
    change (⟨c, hc⟩ : K.Cell) ≤ e.symm ⟨f, hfL⟩
    rwa [OrderIso.le_symm_apply]

/-- `K.HasDim l` holds when `K` is nonempty, every cell of `K` has dimension at most `l`, and
some cell of `K` attains dimension `l`. -/
def HasDim (K : CubicalComplex ι) (l : ℕ) : Prop :=
  K ≠ ⊥ ∧ (∀ c ∈ K, c.dim ≤ l) ∧ ∃ c ∈ K, c.dim = l

/-- Definitional unfolding of `CubicalComplex.HasDim`. -/
lemma hasDim_def (K : CubicalComplex ι) (l : ℕ) :
    K.HasDim l = (K ≠ ⊥ ∧ (∀ c ∈ K, c.dim ≤ l) ∧ ∃ c ∈ K, c.dim = l) := rfl

/-- Characterization of `CubicalComplex.HasDim`. -/
@[simp, grind =] theorem hasDim_iff {K : CubicalComplex ι} {l : ℕ} :
    K.HasDim l ↔ K ≠ ⊥ ∧ (∀ c ∈ K, c.dim ≤ l) ∧ ∃ c ∈ K, c.dim = l := Iff.rfl

private lemma ne_bot_iff_exists_mem {α : Type*} {C : CubicalComplex α} : C ≠ ⊥ ↔ ∃ c, c ∈ C := by
  rw [ne_eq, ext_iff]
  simp only [mem_bot_iff, iff_false, not_forall, not_not]

/-- Cubical isomorphisms preserve `HasDim l`. -/
theorem Iso.hasDim_iff {K : CubicalComplex ι} {L : CubicalComplex κ} (e : K.Iso L) {l : ℕ} :
    K.HasDim l ↔ L.HasDim l := by
  rw [CubicalComplex.hasDim_iff, CubicalComplex.hasDim_iff,
    ne_bot_iff_exists_mem, ne_bot_iff_exists_mem]
  refine ⟨fun ⟨⟨c₀, hc₀⟩, hle, ⟨c, hc, hdim⟩⟩ ↦ ⟨⟨(e ⟨c₀, hc₀⟩).1, (e ⟨c₀, hc₀⟩).2⟩, ?_, ?_⟩,
    fun ⟨⟨d₀, hd₀⟩, hle, ⟨d, hd, hdim⟩⟩ ↦ ⟨⟨(e.symm ⟨d₀, hd₀⟩).1, (e.symm ⟨d₀, hd₀⟩).2⟩, ?_, ?_⟩⟩
  · intro d hd
    have he := Iso.dim_eq e.symm ⟨d, hd⟩
    rw [← he]
    exact hle _ (e.symm ⟨d, hd⟩).2
  · exact ⟨(e ⟨c, hc⟩).1, (e ⟨c, hc⟩).2, (Iso.dim_eq e ⟨c, hc⟩).trans hdim⟩
  · intro c hc
    have he := Iso.dim_eq e ⟨c, hc⟩
    rw [← he]
    exact hle _ (e ⟨c, hc⟩).2
  · exact ⟨(e.symm ⟨d, hd⟩).1, (e.symm ⟨d, hd⟩).2, (Iso.dim_eq e.symm ⟨d, hd⟩).trans hdim⟩

/-- For `l ≤ n`, `(⊤ : CubicalComplex (Fin n)).skeleton l` has dimension `l`. -/
theorem hasDim_skeleton_top_fin {n l : ℕ} (hln : l ≤ n) :
    ((⊤ : CubicalComplex (Fin n)).skeleton l).HasDim l := by
  let x : Fin n → Bool := fun _ ↦ false
  let σ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < l
  have hσ_card : σ.card = l := by
    let f : {x // x ∈ Finset.range l} → Fin n := fun i ↦
      ⟨i.1, (Finset.mem_range.mp i.2).trans_le hln⟩
    have hf_inj : Function.Injective f := fun a b h ↦ Subtype.ext (congrArg Fin.val h)
    have hbij : σ = (Finset.range l).attach.map ⟨f, hf_inj⟩ := by
      ext i
      simp only [σ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hi
        exact ⟨i.1, hi, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  let c : Subcube (Fin n) := Subcube.ofVertexFinset x σ
  have hc_dim : c.dim = l := by
    rw [Subcube.dim_ofVertexFinset, hσ_card]
  have hc_mem : c ∈ (⊤ : CubicalComplex (Fin n)).skeleton l := by
    rw [mem_skeleton_iff, mem_top_iff]
    exact ⟨Subcube.isFiniteDim_of_finite c, hc_dim.le⟩
  refine ⟨fun hbot ↦ ?_, fun _ hc ↦ (mem_skeleton_iff.mp hc).2, ⟨c, hc_mem, hc_dim⟩⟩
  rw [hbot] at hc_mem
  exact hc_mem

/-- A cubical complex `L` **factors** a cubical complex `K` at dimension `l` (`L.Factors K l`)
when both `L` and `K` have dimension `l`, and `K` is the union of a finite family `pieces` of
subcomplexes of `K`, each isomorphic to `L`, such that every `l`-dimensional cell of `K` lies in a
unique member of `pieces`. -/
def Factors (L : CubicalComplex κ) (K : CubicalComplex ι) (l : ℕ) : Prop :=
  L.HasDim l ∧ K.HasDim l ∧
    ∃ pieces : Finset (CubicalComplex ι),
      (∀ M ∈ pieces, M ≤ K ∧ Nonempty (L.Iso M)) ∧
      (∀ c ∈ K, ∃ M ∈ pieces, c ∈ M) ∧
      ∀ c ∈ K, c.dim = l → ∃! M ∈ pieces, c ∈ M

/-- Definitional unfolding of `CubicalComplex.Factors`. -/
lemma factors_def (L : CubicalComplex κ) (K : CubicalComplex ι) (l : ℕ) :
    L.Factors K l =
      (L.HasDim l ∧ K.HasDim l ∧
        ∃ pieces : Finset (CubicalComplex ι),
          (∀ M ∈ pieces, M ≤ K ∧ Nonempty (L.Iso M)) ∧
          (∀ c ∈ K, ∃ M ∈ pieces, c ∈ M) ∧
          ∀ c ∈ K, c.dim = l → ∃! M ∈ pieces, c ∈ M) := rfl

/-- Characterization of `CubicalComplex.Factors`. -/
theorem factors_iff {L : CubicalComplex κ} {K : CubicalComplex ι} {l : ℕ} :
    L.Factors K l ↔
      L.HasDim l ∧ K.HasDim l ∧
        ∃ pieces : Finset (CubicalComplex ι),
          (∀ M ∈ pieces, M ≤ K ∧ Nonempty (L.Iso M)) ∧
          (∀ c ∈ K, ∃ M ∈ pieces, c ∈ M) ∧
          ∀ c ∈ K, c.dim = l → ∃! M ∈ pieces, c ∈ M := Iff.rfl

private def pushSubcomplex {K : CubicalComplex ι} {M : CubicalComplex ι} (hMK : M ≤ K)
    {K' : CubicalComplex μ} (e : K.Iso K') : CubicalComplex μ where
  cells := {d : Subcube μ | ∃ c : M.Cell, (e ⟨c.1, hMK c.2⟩).1 = d}
  isFiniteDim_mem' := by
    rintro d ⟨c, rfl⟩
    exact K'.isFiniteDim_of_mem (e ⟨c.1, hMK c.2⟩).2
  down_closed' := by
    rintro d₁ d₂ ⟨c₁, rfl⟩ hd₂
    have hd₂K' : d₂ ∈ K' := K'.mem_of_le (e ⟨c₁.1, hMK c₁.2⟩).2 hd₂
    let c₂ : K.Cell := e.symm ⟨d₂, hd₂K'⟩
    have hc₂_le : c₂ ≤ ⟨c₁.1, hMK c₁.2⟩ := by
      rw [OrderIso.symm_apply_le]
      exact hd₂
    refine ⟨⟨c₂.1, M.mem_of_le c₁.2 hc₂_le⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨d₂, hd₂K'⟩)

private lemma pushSubcomplex_le {K : CubicalComplex ι} {M : CubicalComplex ι} (hMK : M ≤ K)
    {K' : CubicalComplex μ} (e : K.Iso K') : pushSubcomplex hMK e ≤ K' := by
  rintro d ⟨c, rfl⟩
  exact (e ⟨c.1, hMK c.2⟩).2

private def isoPushSubcomplex {K : CubicalComplex ι} {M : CubicalComplex ι} (hMK : M ≤ K)
    {K' : CubicalComplex μ} (e : K.Iso K') : M.Iso (pushSubcomplex hMK e) where
  toFun c := ⟨(e ⟨c.1, hMK c.2⟩).1, ⟨c, rfl⟩⟩
  invFun d :=
    ⟨(e.symm ⟨d.1, pushSubcomplex_le hMK e d.2⟩).1, by
      obtain ⟨c, hce⟩ := d.2
      have hce' : e ⟨c.1, hMK c.2⟩ = ⟨d.1, pushSubcomplex_le hMK e d.2⟩ := Subtype.ext hce
      have hsym := congrArg e.symm hce'
      rw [e.symm_apply_apply] at hsym
      exact (congrArg Subtype.val hsym) ▸ c.2⟩
  left_inv c := Subtype.ext <|
    congrArg (fun x : K.Cell ↦ x.1) (e.symm_apply_apply ⟨c.1, hMK c.2⟩)
  right_inv d := Subtype.ext <|
    congrArg (fun x : K'.Cell ↦ x.1)
      (e.apply_symm_apply ⟨d.1, pushSubcomplex_le hMK e d.2⟩)
  map_rel_iff' := by
    intro c₁ c₂
    change e ⟨c₁.1, hMK c₁.2⟩ ≤ e ⟨c₂.1, hMK c₂.2⟩ ↔ c₁.1 ≤ c₂.1
    rw [e.le_iff_le]
    exact Iff.rfl

/-- Cubical factorization `L.Factors K l` is invariant under cubical isomorphisms of both `L` and
`K`. -/
theorem Factors.of_iso {L₁ : CubicalComplex κ} {K₁ : CubicalComplex ι}
    {L₂ : CubicalComplex ν} {K₂ : CubicalComplex μ} {l : ℕ}
    (eL : L₁.Iso L₂) (eK : K₁.Iso K₂) (h : L₁.Factors K₁ l) : L₂.Factors K₂ l := by
  classical
  obtain ⟨hL₁, hK₁, pieces, hpieces, hcov, huniq⟩ := h
  refine ⟨eL.hasDim_iff.mp hL₁, eK.hasDim_iff.mp hK₁, ?_⟩
  let push : CubicalComplex ι → CubicalComplex μ := fun M ↦
    if hMK : M ≤ K₁ then pushSubcomplex hMK eK else ⊥
  refine ⟨pieces.image push, ?_, ?_, ?_⟩
  · intro M' hM'
    obtain ⟨M, hMp, rfl⟩ := Finset.mem_image.mp hM'
    obtain ⟨hMK, ⟨isoLM⟩⟩ := hpieces M hMp
    simp only [push, hMK, ↓reduceDIte]
    exact ⟨pushSubcomplex_le hMK eK, ⟨(eL.symm.trans isoLM).trans (isoPushSubcomplex hMK eK)⟩⟩
  · intro d hd
    have hcK := (eK.symm ⟨d, hd⟩).2
    obtain ⟨M, hMp, hcM⟩ := hcov _ hcK
    obtain ⟨hMK, -⟩ := hpieces M hMp
    refine ⟨push M, Finset.mem_image_of_mem push hMp, ?_⟩
    simp only [push, hMK, ↓reduceDIte]
    exact ⟨⟨_, hcM⟩, congrArg Subtype.val (eK.apply_symm_apply ⟨d, hd⟩)⟩
  · intro d hd hdim
    let c := eK.symm ⟨d, hd⟩
    have hc_dim : c.1.dim = l := (Iso.dim_eq eK.symm ⟨d, hd⟩).trans hdim
    obtain ⟨M, ⟨hMp, hcM⟩, hMu⟩ := huniq c.1 c.2 hc_dim
    obtain ⟨hMK, -⟩ := hpieces M hMp
    refine ⟨push M, ⟨Finset.mem_image_of_mem push hMp, ?_⟩, ?_⟩
    · simp only [push, hMK, ↓reduceDIte]
      exact ⟨⟨c.1, hcM⟩, congrArg Subtype.val (eK.apply_symm_apply ⟨d, hd⟩)⟩
    · rintro M' ⟨hM'im, hdM'⟩
      obtain ⟨N, hNp, rfl⟩ := Finset.mem_image.mp hM'im
      obtain ⟨hNK, -⟩ := hpieces N hNp
      simp only [push, hNK, ↓reduceDIte] at hdM'
      obtain ⟨c', hc'd⟩ := hdM'
      have hc'eq : c'.1 = c.1 := by
        have hce : eK ⟨c'.1, hNK c'.2⟩ = ⟨d, hd⟩ := Subtype.ext hc'd
        have hsy := congrArg eK.symm hce
        rw [eK.symm_apply_apply] at hsy
        exact congrArg Subtype.val hsy
      rw [hMu N ⟨hNp, hc'eq ▸ c'.2⟩]

/-- Necessary `l`-face divisibility: if `L.Factors K l` and both `K` and `L` are finite, then
`L.faceCount l ∣ K.faceCount l`. -/
theorem Factors.faceCount_dvd {L : CubicalComplex κ} {K : CubicalComplex ι} {l : ℕ}
    (_hLfin : L.cells.Finite) (hKfin : K.cells.Finite) (hfac : L.Factors K l) :
    L.faceCount l ∣ K.faceCount l := by
  classical
  obtain ⟨-, -, pieces, hpieces, -, huniq⟩ := hfac
  let cellsL : CubicalComplex ι → Finset (Subcube ι) := fun M ↦
    hKfin.toFinset.filter fun c ↦ c ∈ M ∧ c.dim = l
  have hpart : hKfin.toFinset.filter (fun c ↦ c.dim = l) = pieces.biUnion cellsL := by
    ext c
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff, Finset.mem_biUnion,
      cellsL]
    constructor
    · rintro ⟨hcK, hdim⟩
      obtain ⟨M, ⟨hMp, hcM⟩, -⟩ := huniq c hcK hdim
      exact ⟨M, hMp, hcK, hcM, hdim⟩
    · rintro ⟨M, -, hcK, -, hdim⟩
      exact ⟨hcK, hdim⟩
  have hdisj : (pieces : Set (CubicalComplex ι)).PairwiseDisjoint cellsL := by
    intro M₁ hM₁ M₂ hM₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [cellsL, Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff] at hc₁ hc₂
    obtain ⟨M, -, hMu⟩ := huniq c hc₁.1 hc₁.2.2
    exact hne ((hMu M₁ ⟨hM₁, hc₁.2.1⟩).trans (hMu M₂ ⟨hM₂, hc₂.2.1⟩).symm)
  have hcard_piece : ∀ M ∈ pieces, #(cellsL M) = L.faceCount l := by
    intro M hMp
    obtain ⟨hMK, ⟨isoLM⟩⟩ := hpieces M hMp
    have hMfin : M.cells.Finite := hKfin.subset hMK
    have hMeq : cellsL M = hMfin.toFinset.filter (fun c ↦ c.dim = l) := by
      ext c
      simp only [cellsL, Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff]
      exact ⟨fun ⟨_, hcM, hdim⟩ ↦ ⟨hcM, hdim⟩, fun ⟨hcM, hdim⟩ ↦ ⟨hMK hcM, hcM, hdim⟩⟩
    rw [hMeq, ← faceCount_eq_card_filter hMfin l, ← isoLM.faceCount_eq l]
  rw [faceCount_eq_card_filter hKfin l, hpart, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl hcard_piece, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left _ _

private noncomputable def lCofaces {α : Type*} (C : CubicalComplex α) (hC : C.cells.Finite)
    (l : ℕ) (c : Subcube α) : Finset (Subcube α) :=
  by classical exact hC.toFinset.filter fun e ↦ c ≤ e ∧ e.dim = l

private lemma mem_lCofaces_iff {α : Type*} {C : CubicalComplex α} {hC : C.cells.Finite}
    {l : ℕ} {c e : Subcube α} :
    e ∈ lCofaces C hC l c ↔ e ∈ C ∧ c ≤ e ∧ e.dim = l := by
  classical
  simp [lCofaces]

private lemma card_lCofaces_skeleton_top_fin {d l h : ℕ} (hhl : h ≤ l) (_hld : l ≤ d)
    {c : Subcube (Fin d)} (_hc : c ∈ (⊤ : CubicalComplex (Fin d)).skeleton l) (hdim : c.dim = h) :
    #(lCofaces ((⊤ : CubicalComplex (Fin d)).skeleton l)
      (Set.toFinite _) l c) = (d - h).choose (l - h) := by
  classical
  let hC : (((⊤ : CubicalComplex (Fin d)).skeleton l).cells).Finite := Set.toFinite _
  let fc : Finset (Fin d) := (Subcube.isFiniteDim_of_finite c).freeFinset
  have hfc_card : fc.card = h := by
    rw [Subcube.IsFiniteDim.card_freeFinset, hdim]
  let x : Fin d → Bool := fun i ↦ match c i with
    | some b => b
    | none => false
  have hx_mem : x ∈ c.verts := by
    intro i b hci
    dsimp [x]
    rw [hci]
  have hceq : c = Subcube.ofVertexFinset x fc :=
    (Subcube.ofVertexFinset_mem_verts_freeFinset hx_mem _).symm
  let mapTau : Finset (Fin d) → Subcube (Fin d) := fun τ ↦ Subcube.ofVertexFinset x (fc ∪ τ)
  have hbij : lCofaces ((⊤ : CubicalComplex (Fin d)).skeleton l) hC l c =
      (fcᶜ.powersetCard (l - h)).image mapTau := by
    ext e
    rw [mem_lCofaces_iff, mem_skeleton_iff, mem_top_iff, Finset.mem_image]
    simp only [Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left, mapTau]
    constructor
    · rintro ⟨⟨_, -⟩, hce, hedim⟩
      let fe : Finset (Fin d) := (Subcube.isFiniteDim_of_finite e).freeFinset
      have hfc_fe : fc ⊆ fe := by
        intro i hi
        rw [Subcube.mem_freeFinset_iff] at hi ⊢
        exact Subcube.freeSet_mono hce hi
      refine ⟨fe \ fc, ⟨Finset.sdiff_disjoint.symm, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hfc_fe, Subcube.IsFiniteDim.card_freeFinset, hedim,
          hfc_card]
      · have hxe : x ∈ e.verts := Subcube.le_iff_verts_subset.mp hce hx_mem
        rw [Finset.union_sdiff_of_subset hfc_fe]
        exact Subcube.ofVertexFinset_mem_verts_freeFinset hxe _
    · rintro ⟨τ, ⟨hdisj, hτcard⟩, rfl⟩
      have hdim_e : (Subcube.ofVertexFinset x (fc ∪ τ)).dim = l := by
        rw [Subcube.dim_ofVertexFinset, Finset.card_union_of_disjoint hdisj, hfc_card, hτcard]
        omega
      refine ⟨⟨Subcube.isFiniteDim_of_finite _, hdim_e.le⟩, ?_, hdim_e⟩
      rw [hceq, Subcube.ofVertexFinset_le_ofVertexFinset_iff]
      exact Finset.subset_union_left
  rw [hbij, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_compl,
    Fintype.card_fin, hfc_card]
  intro τ₁ hτ₁ τ₂ hτ₂ heq
  rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left] at hτ₁ hτ₂
  have hfree : (Subcube.ofVertexFinset x (fc ∪ τ₁)).freeSet =
      (Subcube.ofVertexFinset x (fc ∪ τ₂)).freeSet := congrArg Subcube.freeSet heq
  rw [Subcube.freeSet_ofVertexFinset, Subcube.freeSet_ofVertexFinset] at hfree
  have hfin : fc ∪ τ₁ = fc ∪ τ₂ := Finset.coe_injective hfree
  calc τ₁ = (fc ∪ τ₁) \ fc := by rw [Finset.union_sdiff_cancel_left hτ₁.1]
    _ = (fc ∪ τ₂) \ fc := by rw [hfin]
    _ = τ₂ := by rw [Finset.union_sdiff_cancel_left hτ₂.1]

/-- Local $h$-face incidence divisibility for hypercube skeleton factorizations:
if `((⊤ : CubicalComplex (Fin (l + 1))).skeleton l).Factors`
`((⊤ : CubicalComplex (Fin n)).skeleton l) l` (`1 ≤ l`), then
`PaperLib.BlockDesign.IsTDesignAdmissible l n (l + 1) 1`. -/
theorem Factors.isTDesignAdmissible_of_cubeSkeleton {l n : ℕ} (hl : 1 ≤ l)
    (hfac : ((⊤ : CubicalComplex (Fin (l + 1))).skeleton l).Factors
      ((⊤ : CubicalComplex (Fin n)).skeleton l) l) :
    PaperLib.BlockDesign.IsTDesignAdmissible l n (l + 1) 1 := by
  classical
  let L := (⊤ : CubicalComplex (Fin (l + 1))).skeleton l
  let K := (⊤ : CubicalComplex (Fin n)).skeleton l
  obtain ⟨hLdim, hKdim, pieces, hpieces, -, huniq⟩ := hfac
  have hln_le : l ≤ n := by
    obtain ⟨c, hcK, hcdim⟩ := hKdim.2.2
    have hcard : (Subcube.isFiniteDim_of_finite c).freeFinset.card ≤ n := by
      simpa using Finset.card_le_univ (Subcube.isFiniteDim_of_finite c).freeFinset
    rw [Subcube.IsFiniteDim.card_freeFinset, hcdim] at hcard
    exact hcard
  have hL_two : 2 ≤ L.faceCount l := by
    let x0 : Fin (l + 1) → Bool := fun _ ↦ false
    let x1 : Fin (l + 1) → Bool := fun _ ↦ true
    let σ : Finset (Fin (l + 1)) := Finset.univ.erase 0
    have hσ_card : σ.card = l := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
      omega
    let c0 : Subcube (Fin (l + 1)) := Subcube.ofVertexFinset x0 σ
    let c1 : Subcube (Fin (l + 1)) := Subcube.ofVertexFinset x1 σ
    have hc0_dim : c0.dim = l := by rw [Subcube.dim_ofVertexFinset, hσ_card]
    have hc1_dim : c1.dim = l := by rw [Subcube.dim_ofVertexFinset, hσ_card]
    have hne : c0 ≠ c1 := by
      intro h
      have hv : c0 0 = c1 0 := congrArg (fun c : Subcube (Fin (l + 1)) ↦ c 0) h
      have h0σ : (0 : Fin (l + 1)) ∉ σ := Finset.notMem_erase 0 Finset.univ
      simp [c0, c1, Subcube.ofVertexFinset_apply_of_notMem h0σ, x0, x1] at hv
    have hc0L : c0 ∈ L := by
      rw [mem_skeleton_iff, mem_top_iff]; exact ⟨Subcube.isFiniteDim_of_finite c0, hc0_dim.le⟩
    have hc1L : c1 ∈ L := by
      rw [mem_skeleton_iff, mem_top_iff]; exact ⟨Subcube.isFiniteDim_of_finite c1, hc1_dim.le⟩
    have hLfin : L.cells.Finite := Set.toFinite _
    rw [faceCount_eq_card_filter hLfin l]
    have hpair : ({c0, c1} : Finset (Subcube (Fin (l + 1)))) ⊆
        hLfin.toFinset.filter (fun c ↦ c.dim = l) := by
      intro c hc
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff]
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact ⟨hc0L, hc0_dim⟩
      · rw [Finset.mem_singleton.mp hc']; exact ⟨hc1L, hc1_dim⟩
    simpa [Finset.card_pair hne] using Finset.card_le_card hpair
  have hl1_le : l + 1 ≤ n := by
    by_contra hlt
    have hnl : n = l := by omega
    have hKfin : K.cells.Finite := Set.toFinite _
    have hK_le1 : K.faceCount l ≤ 1 := by
      rw [faceCount_eq_card_filter hKfin l]
      have hsub : hKfin.toFinset.filter (fun c ↦ c.dim = l) ⊆ {⊤} := by
        intro c hc
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff] at hc
        rw [Finset.mem_singleton]
        refine Subcube.eq_of_le_of_freeSet_eq (fun _ _ htop ↦ by simp at htop) ?_
        have hfc_univ : (Subcube.isFiniteDim_of_finite c).freeFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by
            rw [Subcube.IsFiniteDim.card_freeFinset, hc.2, Fintype.card_fin, hnl])
        rw [← Subcube.coe_freeFinset (Subcube.isFiniteDim_of_finite c), hfc_univ,
          Finset.coe_univ, Subcube.freeSet_top]
      simpa using Finset.card_le_card hsub
    obtain ⟨c, hcK, hcdim⟩ := hKdim.2.2
    obtain ⟨M, ⟨hMp, -⟩, -⟩ := huniq c hcK hcdim
    obtain ⟨hMK, ⟨isoLM⟩⟩ := hpieces M hMp
    have hMfin : M.cells.Finite := hKfin.subset hMK
    have hML : L.faceCount l = M.faceCount l := isoLM.faceCount_eq l
    have hMK_le : M.faceCount l ≤ K.faceCount l := by
      rw [faceCount_eq_card_filter hMfin l, faceCount_eq_card_filter hKfin l]
      refine Finset.card_le_card fun e he ↦ ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff] at he ⊢
      exact ⟨hMK he.1, he.2⟩
    omega
  refine ⟨Nat.le_succ l, hl1_le, le_rfl, fun h hh ↦ ?_⟩
  let x : Fin n → Bool := fun _ ↦ false
  let σ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < h
  have hσ_card : σ.card = h := by
    let f : {x // x ∈ Finset.range h} → Fin n := fun i ↦
      ⟨i.1, (Finset.mem_range.mp i.2).trans (hh.trans hl1_le)⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
    have hbij : σ = (Finset.range h).attach.map ⟨f, hf_inj⟩ := by
      ext i
      simp only [σ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hi; exact ⟨i.1, hi, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  let c₀ : Subcube (Fin n) := Subcube.ofVertexFinset x σ
  have hc₀_dim : c₀.dim = h := by rw [Subcube.dim_ofVertexFinset, hσ_card]
  have hc₀K : c₀ ∈ K := by
    rw [mem_skeleton_iff, mem_top_iff]
    exact ⟨Subcube.isFiniteDim_of_finite c₀, hc₀_dim.le.trans hh.le⟩
  have hKfin : K.cells.Finite := Set.toFinite _
  have hLfin : L.cells.Finite := Set.toFinite _
  let P : Finset (CubicalComplex (Fin n)) := pieces.filter fun M ↦ c₀ ∈ M
  let pieceCofaces : CubicalComplex (Fin n) → Finset (Subcube (Fin n)) := fun M ↦
    hKfin.toFinset.filter fun e ↦ e ∈ M ∧ c₀ ≤ e ∧ e.dim = l
  have hpart : lCofaces K hKfin l c₀ = P.biUnion pieceCofaces := by
    ext e
    rw [mem_lCofaces_iff]
    simp only [pieceCofaces, P, Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨heK, hc₀e, hedim⟩
      obtain ⟨M, ⟨hMp, heM⟩, -⟩ := huniq e heK hedim
      exact ⟨M, ⟨hMp, M.mem_of_le heM hc₀e⟩, heK, heM, hc₀e, hedim⟩
    · rintro ⟨M, -, heK, -, hc₀e, hedim⟩
      exact ⟨heK, hc₀e, hedim⟩
  have hdisj : (P : Set (CubicalComplex (Fin n))).PairwiseDisjoint pieceCofaces := by
    intro M₁ hM₁ M₂ hM₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [pieceCofaces, Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff] at he₁ he₂
    simp only [P, Finset.mem_coe, Finset.mem_filter] at hM₁ hM₂
    obtain ⟨M, -, hMu⟩ := huniq e he₁.1 he₁.2.2.2
    exact hne ((hMu M₁ ⟨hM₁.1, he₁.2.1⟩).trans (hMu M₂ ⟨hM₂.1, he₂.2.1⟩).symm)
  have hcard_piece : ∀ M ∈ P, #(pieceCofaces M) = (l + 1 - h).choose (l - h) := by
    intro M hMP
    obtain ⟨hMp, hc₀M⟩ := Finset.mem_filter.mp hMP
    obtain ⟨hMK, ⟨isoLM⟩⟩ := hpieces M hMp
    let c' : L.Cell := isoLM.symm ⟨c₀, hc₀M⟩
    have hc'_dim : c'.1.dim = h := (Iso.dim_eq isoLM.symm ⟨c₀, hc₀M⟩).trans hc₀_dim
    have hLcard := card_lCofaces_skeleton_top_fin hh.le (Nat.le_succ l) c'.2 hc'_dim
    have hbij : #(pieceCofaces M) = #(lCofaces L hLfin l c'.1) := by
      refine Finset.card_bij
        (fun e he ↦ (isoLM.symm ⟨e, (Finset.mem_filter.mp he).2.1⟩).1)
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun f hf ↦ ?_)
      · simp only [pieceCofaces, Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff] at he
        rw [mem_lCofaces_iff]
        have hce : c' ≤ isoLM.symm ⟨e, he.2.1⟩ := isoLM.symm.monotone he.2.2.1
        have hdim' : (isoLM.symm ⟨e, he.2.1⟩).1.dim = l :=
          (Iso.dim_eq isoLM.symm ⟨e, he.2.1⟩).trans he.2.2.2
        exact ⟨(isoLM.symm ⟨e, he.2.1⟩).2, hce, hdim'⟩
      · simp only [pieceCofaces, Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff]
          at he₁ he₂
        have hsub : isoLM.symm ⟨e₁, he₁.2.1⟩ = isoLM.symm ⟨e₂, he₂.2.1⟩ := Subtype.ext heq
        exact congrArg Subtype.val (isoLM.symm.injective hsub)
      · rw [mem_lCofaces_iff] at hf
        let e : M.Cell := isoLM ⟨f, hf.1⟩
        refine ⟨e.1, ?_, ?_⟩
        · simp only [pieceCofaces, Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff]
          have hle : ⟨c₀, hc₀M⟩ ≤ e := by
            have h1 : isoLM c' ≤ isoLM ⟨f, hf.1⟩ := isoLM.monotone hf.2.1
            simpa [c', e] using h1
          exact ⟨hMK e.2, e.2, hle, (Iso.dim_eq isoLM ⟨f, hf.1⟩).trans hf.2.2⟩
        · simp [e]
    rw [hbij]
    exact hLcard
  have hKcard := card_lCofaces_skeleton_top_fin hh.le hln_le hc₀K hc₀_dim
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_piece, Finset.sum_const,
    smul_eq_mul] at hKcard
  rw [one_mul, ← hKcard]
  exact dvd_mul_left _ _

end IsoAndDim

end CubicalComplex

/-! ### 2. Simplicial Complex Isomorphisms, Vertex Embeddings, and Skeletal Factorizations -/

namespace PreAbstractSimplicialComplex

section SimplicialFactors

variable {ι κ μ ν : Type*}

/-- Combinatorial isomorphism of simplicial precomplexes `K` and `L`: an order isomorphism
`TauCeti.SetLike.Face K ≃o TauCeti.SetLike.Face L` of their face posets. -/
abbrev Iso (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex κ) :=
  TauCeti.SetLike.Face K ≃o TauCeti.SetLike.Face L

private lemma Iso.card_le_aux :
    ∀ (n : ℕ) {α β : Type*} {A : PreAbstractSimplicialComplex α}
      {B : PreAbstractSimplicialComplex β} (e : A.Iso B) (σ : TauCeti.SetLike.Face A),
      σ.1.card ≤ n → σ.1.card ≤ (e σ).1.card
  | 0, _, _, _, _, _, _, _ => by omega
  | n + 1, α, β, A, B, e, σ, hσ => by
    classical
    by_cases h1 : σ.1.card ≤ 1
    · have hne : (e σ).1.Nonempty := (B.isRelLowerSet_faces (e σ).2).1
      have hpos : 1 ≤ (e σ).1.card := Finset.card_pos.mpr hne
      omega
    · have hgt : 1 < σ.1.card := by omega
      obtain ⟨a, ha⟩ := (A.isRelLowerSet_faces σ.2).1
      let τ : Finset α := σ.1.erase a
      have hτne : τ.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem ha]; omega)
      have hτmem : τ ∈ A := (A.isRelLowerSet_faces σ.2).2 (Finset.erase_subset a σ.1) hτne
      have hτ_lt : (⟨τ, hτmem⟩ : TauCeti.SetLike.Face A) < σ := by
        change τ ⊂ σ.1
        exact Finset.erase_ssubset ha
      have hτcard : τ.card + 1 = σ.1.card := by
        rw [Finset.card_erase_of_mem ha]; omega
      have hih : τ.card ≤ (e ⟨τ, hτmem⟩).1.card := by
        change (⟨τ, hτmem⟩ : TauCeti.SetLike.Face A).1.card ≤ (e ⟨τ, hτmem⟩).1.card
        exact Iso.card_le_aux n e ⟨τ, hτmem⟩ (by change τ.card ≤ n; omega)
      have he_lt : (e ⟨τ, hτmem⟩).1 ⊂ (e σ).1 := by
        exact e.strictMono hτ_lt
      have he_card_lt := Finset.card_lt_card he_lt
      omega

/-- Every simplicial face-poset isomorphism `e : K.Iso L` preserves face cardinalities. -/
theorem Iso.card_eq {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (e : K.Iso L) (σ : TauCeti.SetLike.Face K) : (e σ).1.card = σ.1.card := by
  have h1 : σ.1.card ≤ (e σ).1.card := Iso.card_le_aux σ.1.card e σ le_rfl
  have h2 : (e σ).1.card ≤ (e.symm (e σ)).1.card :=
    Iso.card_le_aux (e σ).1.card e.symm (e σ) le_rfl
  rw [e.symm_apply_apply] at h2
  omega

/-- Every simplicial isomorphism `e : K.Iso L` maps each vertex singleton `{i} ∈ K` to a unique
vertex singleton `{j} ∈ L`. -/
theorem Iso.exists_singleton {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (e : K.Iso L) {i : ι} (hi : ({i} : Finset ι) ∈ K) :
    ∃ j : κ, (e ⟨{i}, hi⟩).1 = {j} :=
  Finset.card_eq_one.mp ((Iso.card_eq e ⟨{i}, hi⟩).trans (Finset.card_singleton i))

/-- Induced vertex equivalence `{i // {i} ∈ K} ≃ {j // {j} ∈ L}` from a simplicial face-poset
isomorphism `e : K.Iso L`. -/
noncomputable def Iso.vertexEquiv {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (e : K.Iso L) :
    {i : ι // ({i} : Finset ι) ∈ K} ≃ {j : κ // ({j} : Finset κ) ∈ L} where
  toFun i :=
    ⟨(Iso.exists_singleton e i.2).choose,
      (Iso.exists_singleton e i.2).choose_spec ▸ (e ⟨{i.1}, i.2⟩).2⟩
  invFun j :=
    ⟨(Iso.exists_singleton e.symm j.2).choose,
      (Iso.exists_singleton e.symm j.2).choose_spec ▸ (e.symm ⟨{j.1}, j.2⟩).2⟩
  left_inv i := Subtype.ext <| by
    let j := (Iso.exists_singleton e i.2).choose
    have hj : (e ⟨{i.1}, i.2⟩).1 = {j} := (Iso.exists_singleton e i.2).choose_spec
    have hjmem : ({j} : Finset κ) ∈ L := hj ▸ (e ⟨{i.1}, i.2⟩).2
    have hjeq : (e.symm ⟨{j}, hjmem⟩).1 = {i.1} := by
      have hsub : (⟨{j}, hjmem⟩ : TauCeti.SetLike.Face L) = e ⟨{i.1}, i.2⟩ := Subtype.ext hj.symm
      rw [hsub, e.symm_apply_apply]
    have hcho := (Iso.exists_singleton e.symm hjmem).choose_spec
    exact Finset.singleton_injective (hcho.symm.trans hjeq)
  right_inv j := Subtype.ext <| by
    let i := (Iso.exists_singleton e.symm j.2).choose
    have hi : (e.symm ⟨{j.1}, j.2⟩).1 = {i} := (Iso.exists_singleton e.symm j.2).choose_spec
    have himem : ({i} : Finset ι) ∈ K := hi ▸ (e.symm ⟨{j.1}, j.2⟩).2
    have hieq : (e ⟨{i}, himem⟩).1 = {j.1} := by
      have hsub : (⟨{i}, himem⟩ : TauCeti.SetLike.Face K) = e.symm ⟨{j.1}, j.2⟩ :=
        Subtype.ext hi.symm
      rw [hsub, e.apply_symm_apply]
    have hcho := (Iso.exists_singleton e himem).choose_spec
    exact Finset.singleton_injective (hcho.symm.trans hieq)

/-- Membership of a vertex in `(e σ).1` via the induced vertex equivalence `e.vertexEquiv`. -/
theorem Iso.mem_image_vertexEquiv_iff {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (e : K.Iso L) (σ : TauCeti.SetLike.Face K)
    {j : κ} (hj : ({j} : Finset κ) ∈ L) :
    j ∈ (e σ).1 ↔ ∃ i : {i : ι // ({i} : Finset ι) ∈ K}, i.1 ∈ σ.1 ∧ (e.vertexEquiv i).1 = j := by
  constructor
  · intro hjσ
    let i := e.vertexEquiv.symm ⟨j, hj⟩
    have hieq : (e.vertexEquiv i).1 = j := congrArg Subtype.val (e.vertexEquiv.apply_symm_apply _)
    have hsing : (e ⟨{i.1}, i.2⟩).1 = {j} := by
      rw [← hieq]
      exact (Iso.exists_singleton e i.2).choose_spec
    have hleL : e ⟨{i.1}, i.2⟩ ≤ e σ := by
      rw [TauCeti.SetLike.face_le_iff, hsing, Finset.singleton_subset_iff]
      exact hjσ
    have hleK : (⟨{i.1}, i.2⟩ : TauCeti.SetLike.Face K) ≤ σ := (e.le_iff_le).mp hleL
    rw [TauCeti.SetLike.face_le_iff, Finset.singleton_subset_iff] at hleK
    exact ⟨i, hleK, hieq⟩
  · rintro ⟨i, hiσ, rfl⟩
    have hleK : (⟨{i.1}, i.2⟩ : TauCeti.SetLike.Face K) ≤ σ := by
      rw [TauCeti.SetLike.face_le_iff, Finset.singleton_subset_iff]
      exact hiσ
    have hleL : e ⟨{i.1}, i.2⟩ ≤ e σ := e.monotone hleK
    rw [TauCeti.SetLike.face_le_iff] at hleL
    have hmem : (e.vertexEquiv i).1 ∈ (e ⟨{i.1}, i.2⟩).1 := by
      have hspec : (e ⟨{i.1}, i.2⟩).1 = {(e.vertexEquiv i).1} :=
        (Iso.exists_singleton e i.2).choose_spec
      rw [hspec]
      exact Finset.mem_singleton_self _
    exact hleL hmem

/-- `e.symm` acts on vertex singletons via `(e.vertexEquiv).symm`. -/
@[simp] theorem Iso.vertexEquiv_symm {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (e : K.Iso L) :
    Iso.vertexEquiv (e.symm) = e.vertexEquiv.symm := by
  ext j
  rfl

/-- Explicit vertex-image action of `e : K.Iso L` on a face `σ : Finset ι`. -/
theorem Iso.map_face_eq {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (e : K.Iso L) (σ : TauCeti.SetLike.Face K) :
    (e σ).1 = by
      classical
      exact (σ.1.attach).image fun i ↦ (e.vertexEquiv ⟨i.1, K.singleton_mem_of_mem σ.2 i.2⟩).1 := by
  classical
  ext j
  rw [Finset.mem_image]
  constructor
  · intro hjσ
    have hjL : ({j} : Finset κ) ∈ L := L.singleton_mem_of_mem (e σ).2 hjσ
    obtain ⟨i, hiσ, hij⟩ := (e.mem_image_vertexEquiv_iff σ hjL).mp hjσ
    exact ⟨⟨i.1, hiσ⟩, Finset.mem_attach _ _, hij⟩
  · rintro ⟨⟨a, ha⟩, -, rfl⟩
    have hjL : ({(e.vertexEquiv ⟨a, K.singleton_mem_of_mem σ.2 ha⟩).1} : Finset κ) ∈ L :=
      (e.vertexEquiv ⟨a, K.singleton_mem_of_mem σ.2 ha⟩).2
    exact (e.mem_image_vertexEquiv_iff σ hjL).mpr
      ⟨⟨a, K.singleton_mem_of_mem σ.2 ha⟩, ha, rfl⟩

/-- `K.HasDim d` holds when `K ≠ ⊥`, every face has cardinality at most `d + 1`, and some face
has cardinality `d + 1`. -/
def HasDim (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K ≠ ⊥ ∧ (∀ σ ∈ K, σ.card ≤ d + 1) ∧ ∃ σ ∈ K, σ.card = d + 1

/-- Definitional unfolding of `PreAbstractSimplicialComplex.HasDim`. -/
lemma hasDim_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    K.HasDim d = (K ≠ ⊥ ∧ (∀ σ ∈ K, σ.card ≤ d + 1) ∧ ∃ σ ∈ K, σ.card = d + 1) := rfl

/-- Characterization of `PreAbstractSimplicialComplex.HasDim`. -/
@[simp, grind =] theorem hasDim_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    K.HasDim d ↔ K ≠ ⊥ ∧ (∀ σ ∈ K, σ.card ≤ d + 1) ∧ ∃ σ ∈ K, σ.card = d + 1 := Iff.rfl

/-- A simplicial precomplex `L` **factors** `K` at dimension `d` (`L.Factors K d`) when both have
dimension `d` and `K` is covered by finitely many subcomplexes isomorphic to `L` partitioning the
`d`-simplices (cardinality `d + 1`) of `K`. -/
def Factors (L : PreAbstractSimplicialComplex κ) (K : PreAbstractSimplicialComplex ι)
    (d : ℕ) : Prop :=
  L.HasDim d ∧ K.HasDim d ∧
    ∃ pieces : Finset (PreAbstractSimplicialComplex ι),
      (∀ M ∈ pieces, M ≤ K ∧ Nonempty (L.Iso M)) ∧
      (∀ σ ∈ K, ∃ M ∈ pieces, σ ∈ M) ∧
      ∀ σ ∈ K, σ.card = d + 1 → ∃! M ∈ pieces, σ ∈ M

/-- Definitional unfolding of `PreAbstractSimplicialComplex.Factors`. -/
lemma factors_def (L : PreAbstractSimplicialComplex κ) (K : PreAbstractSimplicialComplex ι)
    (d : ℕ) :
    L.Factors K d =
      (L.HasDim d ∧ K.HasDim d ∧
        ∃ pieces : Finset (PreAbstractSimplicialComplex ι),
          (∀ M ∈ pieces, M ≤ K ∧ Nonempty (L.Iso M)) ∧
          (∀ σ ∈ K, ∃ M ∈ pieces, σ ∈ M) ∧
          ∀ σ ∈ K, σ.card = d + 1 → ∃! M ∈ pieces, σ ∈ M) := rfl

/-- Characterization of `PreAbstractSimplicialComplex.Factors`. -/
theorem factors_iff {L : PreAbstractSimplicialComplex κ} {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} :
    L.Factors K d ↔
      L.HasDim d ∧ K.HasDim d ∧
        ∃ pieces : Finset (PreAbstractSimplicialComplex ι),
          (∀ M ∈ pieces, M ≤ K ∧ Nonempty (L.Iso M)) ∧
          (∀ σ ∈ K, ∃ M ∈ pieces, σ ∈ M) ∧
          ∀ σ ∈ K, σ.card = d + 1 → ∃! M ∈ pieces, σ ∈ M := Iff.rfl

end SimplicialFactors

end PreAbstractSimplicialComplex
