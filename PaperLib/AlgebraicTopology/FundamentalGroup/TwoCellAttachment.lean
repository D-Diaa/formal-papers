module

public import TauCeti.AlgebraicTopology.FundamentalGroup.TwoCellAttachment
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

import TauCeti.AlgebraicTopology.FundamentalGroupoid.Glue
import TauCeti.CategoryTheory.Groupoid.SingleObj
import TauCeti.Topology.CWComplex.Abstract.TwoCellAttachment
import TauCeti.Topology.UnitInterval.OpenSquare

/-!
# Fundamental Group of Two-Cell Attachments and Cyclic Two-Cell Complexes

Let `γ : ι → Path x x` be an indexed family of loops based at `x` in a topological space `X`.
Attaching a `2`-cell along each loop `γ i` produces the quotient space
`TauCeti.TwoCellAttachment γ` with canonical closed inclusion
`TauCeti.TwoCellAttachment.incl γ : C(X, TwoCellAttachment γ)`. This module establishes compactness
for finite `2`-cell attachments to compact spaces, the universal descent property and quotient
presentation of `π₁(TwoCellAttachment γ, incl γ x)` when `X` is path-connected, the resulting
simple-connectedness criterion, and the uniform topological and fundamental-group properties of the
cyclic `2`-cell spaces `M_n = S¹ ∪_{ω_n} e²` for every `n : ℕ`.

## Main declarations

- `TauCeti.TwoCellAttachment.instCompactSpace`: compactness of `TwoCellAttachment γ` for compact
  `X` and finite `ι`.
- `TauCeti.TwoCellAttachment.relations`, `TauCeti.TwoCellAttachment.relations_le_ker_iff`,
  `TauCeti.TwoCellAttachment.relations_le_ker_map_incl`: normal closure in `π₁(X, x)` of the
  attaching loop classes and its universal kernel characterization.
- `TauCeti.TwoCellAttachment.descFundamentalGroup`, `TauCeti.TwoCellAttachment.ker_map_incl`,
  `TauCeti.TwoCellAttachment.fundamentalGroupQuotientEquiv`: universal descent of homomorphisms
  killing every attaching loop, identification `ker (map (incl γ) x) = relations γ`, and the
  isomorphism `π₁(X, x) ⧸ relations γ ≃* π₁(TwoCellAttachment γ, incl γ x)`.
- `TauCeti.TwoCellAttachment.subsingleton_fundamentalGroup_iff`,
  `TauCeti.TwoCellAttachment.simplyConnectedSpace_iff`,
  `TauCeti.TwoCellAttachment.simplyConnectedSpace_of_simplyConnectedSpace`: simple-connectedness
  criteria in terms of `relations γ = ⊤` and preservation under `2`-cell attachments.
- `Circle.npowLoop`, `TauCeti.CyclicTwoCellSpace`, `TauCeti.CyclicTwoCellSpace.instCompactSpace`,
  `TauCeti.CyclicTwoCellSpace.circleToZModHom`,
  `TauCeti.CyclicTwoCellSpace.fundamentalGroupMulEquiv`,
  `TauCeti.CyclicTwoCellSpace.instFiniteFundamentalGroup`,
  `TauCeti.CyclicTwoCellSpace.finite_fundamentalGroup`,
  `TauCeti.CyclicTwoCellSpace.card_fundamentalGroup`,
  `TauCeti.CyclicTwoCellSpace.simplyConnectedSpace_iff`: the degree-`n` loop on `Circle`, the
  compact Hausdorff path-connected cyclic `2`-cell complex `S¹ ∪_{ω_n} e²`, the uniform
  isomorphism `π₁(CyclicTwoCellSpace n, basepoint n) ≃* Multiplicative (ZMod n)` for all `n : ℕ`,
  finiteness and exact order `n` for `n ≠ 0`, and simple-connectedness `n = 1` with `[Nontrivial]`
  witnesses `instNontrivialFundamentalGroupZero` and `instNontrivialFundamentalGroupTwo`.
-/

public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TauCeti

section Helpers

private lemma eq_differenceFunctor_of_map_loop_eq_one {C : Type*} [CategoryTheory.Groupoid C]
    {K : Type*} [Group K] (c₀ : C) (hconn : ∀ c : C, Nonempty (c₀ ⟶ c))
    (G : C ⥤ SingleObj K) (h₁ : ∀ l : c₀ ⟶ c₀, G.map l = 1) :
    ∃ τ : C → K, G = SingleObj.differenceFunctor τ := by
  classical
  let p (c : C) : c₀ ⟶ c := if hc : c = c₀ then eqToHom hc.symm else (hconn c).some
  have hp₀ : p c₀ = 𝟙 c₀ := by simp [p]
  refine ⟨fun c ↦ G.map (p c), Groupoid.functor_singleObj_ext_of_map_eq c₀ hconn fun c f ↦ ?_⟩
  have hl : G.map (f ≫ inv (p c)) = 1 := h₁ (f ≫ inv (p c))
  rw [G.map_comp, Functor.map_inv, SingleObj.comp_as_mul, SingleObj.inv_as_inv] at hl
  simp only [SingleObj.differenceFunctor_map, hp₀, G.map_id, SingleObj.id_as_one, inv_one, mul_one,
    (inv_mul_eq_one.1 hl).symm]

private lemma comp_differenceFunctor {C D : Type*} [Category C] [Category D] {K : Type*} [Group K]
    (H : C ⥤ D) (τ : D → K) :
    H ⋙ SingleObj.differenceFunctor τ = SingleObj.differenceFunctor (τ ∘ H.obj) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp [SingleObj.differenceFunctor_map]

private def boundaryToCircle : C(↥(Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1)ᶜ, Circle) := by
  let S₀ : Set ↥(Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1)ᶜ := {q | q.1.1 = 0}
  let S₁ : Set ↥(Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1)ᶜ := {q | q.1.1 = 1 ∨ q.1.2 = 0 ∨ q.1.2 = 1}
  have hS₀ : IsClosed S₀ :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hS₁ : IsClosed S₁ := by
    simp only [S₁, ofPred_or]
    exact (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).union
      ((isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).union
        (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const))
  have hcov : S₀ ∪ S₁ = univ := by
    ext q
    simpa only [S₀, S₁, mem_union, mem_ofPred_eq, mem_univ, iff_true] using
      notMem_Ioo_prod_Ioo_iff.1 q.2
  refine ⟨fun q ↦ if q.1.1 = 0 then unitToCircle q.1.2 else 1, ?_⟩
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₀ hS₁
  · exact (unitToCircle.continuous.comp
      (continuous_snd.comp continuous_subtype_val)).continuousOn.congr fun _ hq ↦ ite_eq_left hq
  · refine (continuousOn_const (c := (1 : Circle))).congr fun q hq ↦ ?_
    dsimp only
    by_cases h0 : q.1.1 = 0
    · rw [ite_eq_left h0]
      rcases hq with h1 | h2 | h3
      · exact absurd (h0.symm.trans h1) zero_ne_one
      all_goals simp [*]
    · exact ite_eq_right h0

end Helpers

namespace TwoCellAttachment

universe u v w

section Compact

variable {X : Type u} [TopologicalSpace X] {x : X} {ι : Type v} {γ : ι → Path x x}

/-- Attaching finitely many `2`-cells to a compact space yields a compact space. -/
instance instCompactSpace [CompactSpace X] [Finite ι] : CompactSpace (TwoCellAttachment γ) :=
  ⟨range_eq_univ.mpr (isQuotientMap_sumElim (γ := γ)).surjective ▸
    isCompact_range (isQuotientMap_sumElim (γ := γ)).continuous⟩

end Compact

/-! ### Normal closure of attaching loops -/

section Relations

variable {X : Type u} [TopologicalSpace X] {x : X} {ι : Type v}

/-- The normal subgroup of `π₁(X, x)` normally generated by the homotopy classes of the attaching
loops `γ i`. -/
def relations (γ : ι → Path x x) : Subgroup (FundamentalGroup X x) :=
  Subgroup.normalClosure
    (range fun i ↦ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i)))

/-- Defining normal-closure formula for `TauCeti.TwoCellAttachment.relations`. -/
theorem relations_def (γ : ι → Path x x) :
    relations γ = Subgroup.normalClosure
      (range fun i ↦ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) :=
  (rfl)

/-- The subgroup of attaching relations is normal in `π₁(X, x)`. -/
instance instNormalRelations (γ : ι → Path x x) : (relations γ).Normal :=
  relations_def γ ▸ inferInstance

/-- The homotopy class of each attaching loop `γ i` belongs to `relations γ`. -/
theorem fromPath_mem_relations (γ : ι → Path x x) (i : ι) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i)) ∈ relations γ :=
  relations_def γ ▸ Subgroup.subset_normalClosure (mem_range_self i)

/-- A group homomorphism out of `π₁(X, x)` vanishes on `relations γ` if and only if it kills the
homotopy class of every attaching loop `γ i`. -/
@[grind =]
theorem relations_le_ker_iff {γ : ι → Path x x} {K : Type*} [Group K]
    (φ : FundamentalGroup X x →* K) :
    relations γ ≤ φ.ker ↔
      ∀ i, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1 := by
  rw [relations_def, ← Subgroup.normalClosure_subset_iff]
  simp [Set.range_subset_iff]

/-- Over an empty index type, the subgroup of attaching relations is trivial. -/
@[simp]
theorem relations_of_isEmpty (γ : ι → Path x x) [IsEmpty ι] : relations γ = ⊥ := by
  rw [relations_def, range_eq_empty, Subgroup.normalClosure_empty]

/-- Every element of `relations γ` lies in the kernel of the homomorphism on fundamental groups
induced by the inclusion `incl γ : C(X, TwoCellAttachment γ)`. -/
theorem relations_le_ker_map_incl (γ : ι → Path x x) :
    relations γ ≤ (FundamentalGroup.map (incl γ) x).ker :=
  (relations_le_ker_iff (FundamentalGroup.map (incl γ) x)).2 map_incl_fromPath

end Relations

/-! ### Universal descent and quotient presentation -/

section Descent

variable {X : Type u} [TopologicalSpace X] {x : X} {ι : Type v}

private abbrev cellCentres (γ : ι → Path x x) : Set (TwoCellAttachment γ) :=
  range fun i ↦ cell γ i squareCentre

private lemma isClosed_cellCentres (γ : ι → Path x x) : IsClosed (cellCentres γ) := by
  rw [← isQuotientMap_sumElim.isClosed_preimage, isClosed_sum_iff, isClosed_sigma_iff]
  refine ⟨?_, fun j ↦ ?_⟩
  · convert isClosed_empty
    ext y
    simpa using fun i ↦ (incl_ne_cell squareCentre_mem_Ioo_prod_Ioo y (i := i)).symm
  · convert isClosed_singleton (x := squareCentre)
    ext q
    simp only [mem_preimage, Sum.elim_inr, mem_range, mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ ((cell_eq_cell_iff squareCentre_mem_Ioo_prod_Ioo).1 h.symm).2,
      fun h ↦ ⟨j, h ▸ rfl⟩⟩

private def sumRetractAux (γ : ι → Path x x) : X ⊕ (Σ _ : ι, I × I) → TwoCellAttachment γ :=
  Sum.elim (incl γ) fun q ↦ cell γ q.1 (radialPush 1 q.2)

private lemma sumRetractAux_factors (γ : ι → Path x x) :
    Function.FactorsThrough (sumRetractAux γ)
      (Sum.elim (incl γ) fun q : Σ _ : ι, I × I ↦ cell γ q.1 q.2) := by
  rintro (y | ⟨i, q⟩) (y' | ⟨j, q'⟩) h
  · exact h
  · dsimp only [Sum.elim_inl, Sum.elim_inr, sumRetractAux] at h ⊢
    have hq' : q' ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 := fun hq' ↦ incl_ne_cell hq' y h
    rwa [radialPush_of_notMem hq']
  · dsimp only [Sum.elim_inl, Sum.elim_inr, sumRetractAux] at h ⊢
    have hq : q ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 := fun hq ↦ incl_ne_cell hq y' h.symm
    rwa [radialPush_of_notMem hq]
  · dsimp only [Sum.elim_inr, sumRetractAux] at h ⊢
    by_cases hq : q ∈ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1
    · obtain ⟨rfl, rfl⟩ := (cell_eq_cell_iff hq).1 h.symm
      rfl
    · have hq' : q' ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 := fun hq' ↦
        hq (((cell_eq_cell_iff hq').1 h).2 ▸ hq')
      rwa [radialPush_of_notMem hq, radialPush_of_notMem hq']

private def quoCentresCompl (γ : ι → Path x x) :
    C(↥((Sum.elim (incl γ) fun q : Σ _ : ι, I × I ↦ cell γ q.1 q.2) ⁻¹' (cellCentres γ)ᶜ),
      ↥(cellCentres γ)ᶜ) :=
  ⟨(cellCentres γ)ᶜ.restrictPreimage (Sum.elim (incl γ) fun q : Σ _ : ι, I × I ↦ cell γ q.1 q.2),
    isQuotientMap_sumElim.continuous.restrictPreimage⟩

private lemma isQuotientMap_quoCentresCompl (γ : ι → Path x x) :
    IsQuotientMap (quoCentresCompl γ) :=
  isQuotientMap_sumElim.restrictPreimage_isOpen (isClosed_cellCentres γ).isOpen_compl

private def sumRetractDom (γ : ι → Path x x) :
    C(↥((Sum.elim (incl γ) fun q : Σ _ : ι, I × I ↦ cell γ q.1 q.2) ⁻¹' (cellCentres γ)ᶜ),
      TwoCellAttachment γ) := by
  have hP : IsOpen ((Sum.elim (incl γ) fun q : Σ _ : ι, I × I ↦ cell γ q.1 q.2) ⁻¹'
      (cellCentres γ)ᶜ) :=
    (isClosed_cellCentres γ).isOpen_compl.preimage isQuotientMap_sumElim.continuous
  have hcont : ContinuousOn (sumRetractAux γ)
      ((Sum.elim (incl γ) fun q : Σ _ : ι, I × I ↦ cell γ q.1 q.2) ⁻¹' (cellCentres γ)ᶜ) := by
    refine hP.continuousOn_iff.2 ?_
    rintro (y | ⟨i, q⟩) ha
    · refine (IsOpenEmbedding.inl :
        IsOpenEmbedding (Sum.inl : X → X ⊕ Σ _ : ι, I × I)).continuousAt_iff.1 ?_
      exact (incl γ).continuous.continuousAt
    · have he : IsOpenEmbedding (Sum.inr ∘ Sigma.mk (β := fun _ : ι ↦ I × I) i :
          I × I → X ⊕ Σ _ : ι, I × I) :=
        IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk
      refine (he.continuousAt_iff (x := q)).1 ?_
      have hq : q ≠ squareCentre := fun h ↦ ha ⟨i, h ▸ rfl⟩
      have hrad : ContinuousAt (radialPush 1) q :=
        (continuousAt_radialPush (t := 1) hq).comp
          (continuous_const.prodMk continuous_id).continuousAt
      exact (cell γ i).continuous.continuousAt.comp hrad
  exact ⟨_, hcont.domRestrict⟩

private lemma sumRetractDom_factors (γ : ι → Path x x) :
    Function.FactorsThrough (sumRetractDom γ) (quoCentresCompl γ) :=
  fun _ _ hab ↦ sumRetractAux_factors γ (congrArg Subtype.val hab)

private def puncturedRetractLift (γ : ι → Path x x) : C(↥(cellCentres γ)ᶜ, TwoCellAttachment γ) :=
  (isQuotientMap_quoCentresCompl γ).lift (sumRetractDom γ) (sumRetractDom_factors γ)

private lemma puncturedRetractLift_incl (γ : ι → Path x x) (y : X)
    (hy : incl γ y ∈ (cellCentres γ)ᶜ) :
    puncturedRetractLift γ ⟨incl γ y, hy⟩ = incl γ y :=
  DFunLike.congr_fun
    ((isQuotientMap_quoCentresCompl γ).lift_comp (sumRetractDom γ) (sumRetractDom_factors γ))
    ⟨.inl y, hy⟩

private lemma puncturedRetractLift_cell (γ : ι → Path x x) (i : ι) (q : I × I)
    (hq : cell γ i q ∈ (cellCentres γ)ᶜ) :
    puncturedRetractLift γ ⟨cell γ i q, hq⟩ = cell γ i (radialPush 1 q) :=
  DFunLike.congr_fun
    ((isQuotientMap_quoCentresCompl γ).lift_comp (sumRetractDom γ) (sumRetractDom_factors γ))
    ⟨.inr ⟨i, q⟩, hq⟩

private lemma puncturedRetractLift_mem_range_incl (γ : ι → Path x x) (z : ↥(cellCentres γ)ᶜ) :
    puncturedRetractLift γ z ∈ range (incl γ) := by
  obtain ⟨z, hz⟩ := z
  induction z using ind with
  | incl y => rw [puncturedRetractLift_incl]; exact ⟨y, rfl⟩
  | cell i q =>
    rw [puncturedRetractLift_cell]
    exact cell_mem_range_incl (radialPush_one_notMem fun h ↦ hz ⟨i, h ▸ rfl⟩)

private def puncturedRetract (γ : ι → Path x x) : C(↥(cellCentres γ)ᶜ, X) :=
  ⟨fun z ↦ isClosedEmbedding_incl.isEmbedding.toHomeomorph.symm
      ⟨puncturedRetractLift γ z, puncturedRetractLift_mem_range_incl γ z⟩,
    isClosedEmbedding_incl.isEmbedding.toHomeomorph.symm.continuous.comp
      ((puncturedRetractLift γ).continuous.subtype_mk _)⟩

private lemma incl_puncturedRetract (γ : ι → Path x x) (z : ↥(cellCentres γ)ᶜ) :
    incl γ (puncturedRetract γ z) = puncturedRetractLift γ z :=
  congrArg Subtype.val (isClosedEmbedding_incl.isEmbedding.toHomeomorph.apply_symm_apply _)

private lemma puncturedRetract_incl (γ : ι → Path x x) (y : X)
    (hy : incl γ y ∈ (cellCentres γ)ᶜ) :
    puncturedRetract γ ⟨incl γ y, hy⟩ = y :=
  incl_injective ((incl_puncturedRetract γ _).trans (puncturedRetractLift_incl γ y hy))

private lemma incl_puncturedRetract_cell (γ : ι → Path x x) (i : ι) (q : I × I)
    (hq : cell γ i q ∈ (cellCentres γ)ᶜ) :
    incl γ (puncturedRetract γ ⟨cell γ i q, hq⟩) = cell γ i (radialPush 1 q) :=
  (incl_puncturedRetract γ _).trans (puncturedRetractLift_cell γ i q hq)

private lemma puncturedRetract_cell_boundary (γ : ι → Path x x) (i : ι)
    (q : ↥(Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1)ᶜ)
    (hq : cell γ i q.1 ∈ (cellCentres γ)ᶜ) :
    puncturedRetract γ ⟨cell γ i q.1, hq⟩ = (γ i).toCircle (boundaryToCircle q) := by
  refine incl_injective (γ := γ) ?_
  rw [incl_puncturedRetract_cell, radialPush_of_notMem q.2]
  obtain ⟨⟨s, t⟩, hq'⟩ := q
  change _ = incl γ ((γ i).toCircle (if s = 0 then unitToCircle t else 1))
  by_cases hs : s = 0 <;> rcases notMem_Ioo_prod_Ioo_iff.1 hq' with rfl | rfl | rfl | rfl <;>
    simp [hs]

private abbrev coverSet (γ : ι → Path x x) (o : Option ι) : Set (TwoCellAttachment γ) :=
  match o with
  | none => (cellCentres γ)ᶜ
  | some i => cell γ i '' (Ioo 0 1 ×ˢ Ioo 0 1)

private lemma mem_nhds_coverSet (γ : ι → Path x x) (z : TwoCellAttachment γ) :
    ∃ o, coverSet γ o ∈ 𝓝 z := by
  by_cases hz : z ∈ (cellCentres γ)ᶜ
  · exact ⟨none, (isClosed_cellCentres γ).isOpen_compl.mem_nhds hz⟩
  · obtain ⟨i, rfl⟩ := not_not.1 hz
    exact ⟨some i, (isOpen_image_cell (isOpen_Ioo.prod isOpen_Ioo) subset_rfl).mem_nhds
      ⟨_, squareCentre_mem_Ioo_prod_Ioo, rfl⟩⟩

private def openCellCoord (γ : ι → Path x x) (i : ι) :
    C(↥(coverSet γ (some i)), ↥(Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1)) := by
  have hemb : IsOpenEmbedding ((Ioo 0 1 ×ˢ Ioo 0 1 : Set (I × I)).domRestrict (cell γ i)) :=
    isOpenEmbedding_restrict_cell
  have hrng : coverSet γ (some i) =
      range ((Ioo 0 1 ×ˢ Ioo 0 1 : Set (I × I)).domRestrict (cell γ i)) :=
    by rw [range_domRestrict]
  exact ⟨fun z ↦ hemb.isEmbedding.toHomeomorph.symm ⟨z.1, hrng ▸ z.2⟩,
    hemb.isEmbedding.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun z ↦ hrng ▸ z.2)⟩

private lemma cell_openCellCoord (γ : ι → Path x x) (i : ι) (z : ↥(coverSet γ (some i))) :
    cell γ i (openCellCoord γ i z).1 = z.1 := by
  have hemb : IsOpenEmbedding ((Ioo 0 1 ×ˢ Ioo 0 1 : Set (I × I)).domRestrict (cell γ i)) :=
    isOpenEmbedding_restrict_cell
  have hrng : coverSet γ (some i) =
      range ((Ioo 0 1 ×ˢ Ioo 0 1 : Set (I × I)).domRestrict (cell γ i)) :=
    by rw [range_domRestrict]
  exact congrArg Subtype.val
    (hemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨z.1, hrng ▸ z.2⟩)

private lemma openCellCoord_ne_centre (γ : ι → Path x x) (i : ι)
    {z : TwoCellAttachment γ} (hz0 : z ∈ coverSet γ none) (hzi : z ∈ coverSet γ (some i)) :
    (openCellCoord γ i ⟨z, hzi⟩).1 ≠ squareCentre :=
  fun h ↦ hz0 ⟨i, h ▸ cell_openCellCoord γ i ⟨z, hzi⟩⟩

private def overlapToBoundary (γ : ι → Path x x) (i : ι) :
    C(↥(coverSet γ none ∩ coverSet γ (some i)), ↥(Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1)ᶜ) :=
  ⟨fun z ↦ ⟨radialPush 1 (openCellCoord γ i ⟨z.1, z.2.2⟩).1,
      radialPush_one_notMem (openCellCoord_ne_centre γ i z.2.1 z.2.2)⟩,
    Continuous.subtype_mk
      (continuous_iff_continuousAt.2 fun z ↦ by
        have h1 : ContinuousAt (fun p : I × (I × I) ↦ radialPush p.1 p.2)
            (1, (openCellCoord γ i ⟨z.1, z.2.2⟩).1) :=
          continuousAt_radialPush (openCellCoord_ne_centre γ i z.2.1 z.2.2)
        have h2 : Continuous (fun w : ↥(coverSet γ none ∩ coverSet γ (some i)) ↦
            ((1 : I), (openCellCoord γ i ⟨w.1, w.2.2⟩).1)) :=
          continuous_const.prodMk
            (continuous_subtype_val.comp
              ((openCellCoord γ i).continuous.comp
                (ContinuousMap.inclusion inter_subset_right).continuous))
        exact ContinuousAt.comp (g := fun p : I × (I × I) ↦ radialPush p.1 p.2)
          (f := fun w : ↥(coverSet γ none ∩ coverSet γ (some i)) ↦
            ((1 : I), (openCellCoord γ i ⟨w.1, w.2.2⟩).1)) h1 h2.continuousAt) _⟩

private lemma puncturedRetract_overlap (γ : ι → Path x x) (i : ι) :
    (puncturedRetract γ).comp (ContinuousMap.inclusion
        (inter_subset_left : coverSet γ none ∩ coverSet γ (some i) ⊆ coverSet γ none)) =
      ((γ i).toCircle.comp boundaryToCircle).comp (overlapToBoundary γ i) := by
  ext z
  simp only [ContinuousMap.comp_apply]
  let q : I × I := (openCellCoord γ i ⟨z.1, z.2.2⟩).1
  have hcell : z.1 = cell γ i q := (cell_openCellCoord γ i ⟨z.1, z.2.2⟩).symm
  have hrad_notMem : radialPush 1 q ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 :=
    (overlapToBoundary γ i z).2
  have hmem : cell γ i (radialPush 1 q) ∈ (cellCentres γ)ᶜ := by
    rintro ⟨j, hj⟩
    exact hrad_notMem (((cell_eq_cell_iff squareCentre_mem_Ioo_prod_Ioo).1 hj.symm).2 ▸
      squareCentre_mem_Ioo_prod_Ioo)
  have h1 : puncturedRetract γ ⟨z.1, z.2.1⟩ =
      puncturedRetract γ ⟨cell γ i (radialPush 1 q), hmem⟩ := by
    refine incl_injective (γ := γ) ?_
    have hz0 : cell γ i q ∈ (cellCentres γ)ᶜ := hcell ▸ z.2.1
    have heq : (⟨z.1, z.2.1⟩ : ↥(cellCentres γ)ᶜ) = ⟨cell γ i q, hz0⟩ := Subtype.ext hcell
    rw [heq, incl_puncturedRetract_cell, incl_puncturedRetract_cell,
      radialPush_of_notMem hrad_notMem]
  exact h1.trans (puncturedRetract_cell_boundary γ i (overlapToBoundary γ i z) hmem)

section PathConn

variable [PathConnectedSpace X] {K : Type w} [Group K]

private def baseFunctor (x : X) (φ : FundamentalGroup X x →* K) :
    FundamentalGroupoid X ⥤ SingleObj K := by
  classical
  let b := FundamentalGroupoid.mk x
  let τ (z : FundamentalGroupoid X) : b ⟶ z :=
    if hz : z = b then eqToHom hz.symm else (FundamentalGroupoid.nonempty_hom _ _).some
  exact Groupoid.functorOfEndHom b τ φ

private lemma baseFunctor_map_asHom (x : X) (φ : FundamentalGroup X x →* K)
    (g : FundamentalGroup X x) :
    (baseFunctor x φ).map g.asHom = φ g := by
  classical
  let b := FundamentalGroupoid.mk x
  let τ (z : FundamentalGroupoid X) : b ⟶ z :=
    if hz : z = b then eqToHom hz.symm else (FundamentalGroupoid.nonempty_hom _ _).some
  have hτ : τ b = 𝟙 b := by simp [τ]
  change (Groupoid.functorOfEndHom b τ φ).map g.asHom = φ g
  rw [Groupoid.functorOfEndHom_map]
  change φ (.of (τ b ≫ g.asHom ≫ inv (τ b))) = φ g
  erw [hτ, IsIso.inv_id, Category.id_comp, Category.comp_id]

private lemma baseFunctor_map_eq_of_eq {x₀ y : X} (hy : x₀ = y)
    (φ₀ : FundamentalGroup X x₀ →* K) (γ₀ : Path x₀ x₀) (p : Path y y)
    (hp : ∀ t, p t = γ₀ t) :
    (baseFunctor x₀ φ₀).map (Path.Homotopic.Quotient.mk p :
      FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y) =
      φ₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀)) := by
  cases hy
  rw [show p = γ₀ from Path.ext (funext hp)]
  exact baseFunctor_map_asHom x₀ φ₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀))

private lemma baseFunctor_map_toCircle_expLoop (γ : Path x x)
    (φ : FundamentalGroup X x →* K) :
    (baseFunctor x φ).map
      ((FundamentalGroupoid.map γ.toCircle).map
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)).asHom) =
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
  baseFunctor_map_eq_of_eq γ.toCircle_one.symm φ γ (Circle.expLoop.map γ.toCircle.continuous)
    fun t ↦ by simpa using γ.toCircle_exp t

private lemma circleFunctor_eq_differenceFunctor (γ : Path x x)
    (φ : FundamentalGroup X x →* K)
    (hφ : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1) :
    ∃ τ : FundamentalGroupoid Circle → K,
      FundamentalGroupoid.map γ.toCircle ⋙ baseFunctor x φ =
        SingleObj.differenceFunctor τ := by
  refine eq_differenceFunctor_of_map_loop_eq_one (FundamentalGroupoid.mk (1 : Circle))
    (FundamentalGroupoid.nonempty_hom _) _ fun l ↦ ?_
  let g : FundamentalGroup Circle 1 := .of l
  have hl : l = g.asHom := rfl
  rw [hl]
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop) ^ m := by
    refine ⟨(Circle.fundamentalGroupMulEquiv 1 g).toAdd,
      (Circle.fundamentalGroupMulEquiv 1).injective ?_⟩
    rw [map_zpow, Circle.fundamentalGroupMulEquiv_expLoop, ← ofAdd_zsmul, zsmul_one, Int.cast_id,
      ofAdd_toAdd]
  let ψ : FundamentalGroup Circle 1 →* K :=
    (SingleObj.mapHom _ _).symm
      (Groupoid.singleObjFunctor (FundamentalGroupoid.mk (1 : Circle)) ⋙
        (FundamentalGroupoid.map γ.toCircle ⋙ baseFunctor x φ))
  have hψ_apply (a : FundamentalGroup Circle 1) :
      (FundamentalGroupoid.map γ.toCircle ⋙ baseFunctor x φ).map a.asHom = ψ a := rfl
  have hψ_exp :
      ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) = 1 :=
    (baseFunctor_map_toCircle_expLoop γ φ).trans hφ
  rw [hψ_apply, hm, map_zpow, hψ_exp, one_zpow]

private def cellPotential (γ : ι → Path x x) (φ : FundamentalGroup X x →* K)
    (hφ : ∀ i, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1)
    (i : ι) (z : FundamentalGroupoid ↥(coverSet γ (some i))) : K := by
  classical
  exact if hz : z.as.1 ∈ coverSet γ none then
    (circleFunctor_eq_differenceFunctor (γ i) φ (hφ i)).choose
      (FundamentalGroupoid.mk (boundaryToCircle (overlapToBoundary γ i ⟨z.as.1, hz, z.as.2⟩)))
  else 1

private def coverFunctor (γ : ι → Path x x) (φ : FundamentalGroup X x →* K)
    (hφ : ∀ i, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1) :
    ∀ o : Option ι, FundamentalGroupoid ↥(coverSet γ o) ⥤ SingleObj K
  | none => FundamentalGroupoid.map (puncturedRetract γ) ⋙ baseFunctor x φ
  | some i => SingleObj.differenceFunctor (cellPotential γ φ hφ i)

private lemma coverFunctor_compatibility (γ : ι → Path x x) (φ : FundamentalGroup X x →* K)
    (hφ : ∀ i, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1)
    (o₁ o₂ : Option ι) :
    FundamentalGroupoid.map (ContinuousMap.inclusion
        (inter_subset_left : coverSet γ o₁ ∩ coverSet γ o₂ ⊆ coverSet γ o₁)) ⋙
        coverFunctor γ φ hφ o₁ =
      FundamentalGroupoid.map (ContinuousMap.inclusion
        (inter_subset_right : coverSet γ o₁ ∩ coverSet γ o₂ ⊆ coverSet γ o₂)) ⋙
        coverFunctor γ φ hφ o₂ := by
  have overlap_none_some (i : ι) :
      FundamentalGroupoid.map (ContinuousMap.inclusion
          (inter_subset_left : coverSet γ none ∩ coverSet γ (some i) ⊆ coverSet γ none)) ⋙
          coverFunctor γ φ hφ none =
        FundamentalGroupoid.map (ContinuousMap.inclusion
          (inter_subset_right : coverSet γ none ∩ coverSet γ (some i) ⊆ coverSet γ (some i))) ⋙
          coverFunctor γ φ hφ (some i) := by
    change FundamentalGroupoid.map (ContinuousMap.inclusion
          (inter_subset_left : coverSet γ none ∩ coverSet γ (some i) ⊆ coverSet γ none)) ⋙
          (FundamentalGroupoid.map (puncturedRetract γ) ⋙ baseFunctor x φ) =
        FundamentalGroupoid.map (ContinuousMap.inclusion
          (inter_subset_right : coverSet γ none ∩ coverSet γ (some i) ⊆ coverSet γ (some i))) ⋙
          SingleObj.differenceFunctor (cellPotential γ φ hφ i)
    rw [← Functor.assoc, ← FundamentalGroupoid.map_comp, puncturedRetract_overlap γ i,
      FundamentalGroupoid.map_comp, FundamentalGroupoid.map_comp, Functor.assoc, Functor.assoc,
      (circleFunctor_eq_differenceFunctor (γ i) φ (hφ i)).choose_spec,
      comp_differenceFunctor, comp_differenceFunctor, comp_differenceFunctor]
    refine congrArg SingleObj.differenceFunctor (funext fun w ↦ ?_)
    dsimp only [Function.comp_apply, cellPotential]
    exact (dite_eq_left (t := fun hz : w.as.1 ∈ coverSet γ none ↦
      (circleFunctor_eq_differenceFunctor (γ i) φ (hφ i)).choose
        (FundamentalGroupoid.mk
          (boundaryToCircle (overlapToBoundary γ i ⟨w.as.1, hz, w.as.2.2⟩)))) w.as.2.1).symm
  match o₁, o₂ with
  | none, none => rfl
  | none, some j => exact overlap_none_some j
  | some i, none =>
    let swap : C(↥(coverSet γ (some i) ∩ coverSet γ none),
        ↥(coverSet γ none ∩ coverSet γ (some i))) :=
      ⟨fun w ↦ ⟨w.1, w.2.2, w.2.1⟩, Continuous.subtype_mk continuous_subtype_val _⟩
    have hL : ContinuousMap.inclusion
        (inter_subset_left : coverSet γ (some i) ∩ coverSet γ none ⊆ coverSet γ (some i)) =
        (ContinuousMap.inclusion inter_subset_right).comp swap := rfl
    have hR : ContinuousMap.inclusion
        (inter_subset_right : coverSet γ (some i) ∩ coverSet γ none ⊆ coverSet γ none) =
        (ContinuousMap.inclusion inter_subset_left).comp swap := rfl
    rw [hL, hR, FundamentalGroupoid.map_comp, FundamentalGroupoid.map_comp,
      Functor.assoc, Functor.assoc, (overlap_none_some i).symm]
  | some i, some j =>
    by_cases hij : i = j
    · subst hij
      rfl
    · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a _ _ ↦ ?_
      obtain ⟨_, ⟨q, hq, rfl⟩, ⟨_, _, hcell⟩⟩ := a.as
      exact absurd ((cell_eq_cell_iff hq).1 hcell).1 (Ne.symm hij)

/-- **Universal descent of homomorphisms across `2`-cell attachments.** Let `X` be path-connected
and `γ : ι → Path x x` a family of based loops. Every group homomorphism
`φ : FundamentalGroup X x →* K` sending the homotopy class of every `γ i` to `1` descends across
`FundamentalGroup.map (incl γ) x` to a homomorphism out of
`FundamentalGroup (TwoCellAttachment γ) (incl γ x)`. -/
def descFundamentalGroup (γ : ι → Path x x) (φ : FundamentalGroup X x →* K)
    (hφ : ∀ i, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1) :
    FundamentalGroup (TwoCellAttachment γ) (incl γ x) →* K :=
  (SingleObj.mapHom _ _).symm
    (Groupoid.singleObjFunctor (FundamentalGroupoid.mk (incl γ x)) ⋙
      TauCeti.FundamentalGroupoid.glue (mem_nhds_coverSet γ)
        (coverFunctor γ φ hφ) (coverFunctor_compatibility γ φ hφ))

/-- Evaluating `descFundamentalGroup` on the image of a loop class in `X` recovers `φ`. -/
@[simp, grind =]
theorem descFundamentalGroup_map_incl (γ : ι → Path x x) (φ : FundamentalGroup X x →* K)
    (hφ : ∀ i, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1)
    (g : FundamentalGroup X x) :
    descFundamentalGroup γ φ hφ (FundamentalGroup.map (incl γ) x g) = φ g := by
  have hmem (y : X) : incl γ y ∈ coverSet γ none := fun ⟨_, hi⟩ ↦
    incl_ne_cell squareCentre_mem_Ioo_prod_Ioo y hi.symm
  let inclNone : C(X, ↥(coverSet γ none)) :=
    ⟨fun y ↦ ⟨incl γ y, hmem y⟩, (incl γ).continuous.subtype_mk hmem⟩
  have hincl : incl γ = (ContinuousMap.subtypeVal (coverSet γ none)).comp inclNone := rfl
  have hret : (puncturedRetract γ).comp inclNone = ContinuousMap.id X :=
    ContinuousMap.ext fun y ↦ puncturedRetract_incl γ y (hmem y)
  have hglue : FundamentalGroupoid.map (ContinuousMap.subtypeVal (coverSet γ none)) ⋙
      TauCeti.FundamentalGroupoid.glue (mem_nhds_coverSet γ)
        (coverFunctor γ φ hφ) (coverFunctor_compatibility γ φ hφ) =
      FundamentalGroupoid.map (puncturedRetract γ) ⋙ baseFunctor x φ :=
    TauCeti.FundamentalGroupoid.map_subtypeVal_comp_glue (mem_nhds_coverSet γ)
      (coverFunctor γ φ hφ) (coverFunctor_compatibility γ φ hφ) none
  have hchain : FundamentalGroupoid.map (incl γ) ⋙
      TauCeti.FundamentalGroupoid.glue (mem_nhds_coverSet γ)
        (coverFunctor γ φ hφ) (coverFunctor_compatibility γ φ hφ) =
      baseFunctor x φ := by
    rw [hincl, FundamentalGroupoid.map_comp, Functor.assoc, hglue,
      ← Functor.assoc, ← FundamentalGroupoid.map_comp, hret, FundamentalGroupoid.map_id,
      Functor.id_comp]
  have hg := CategoryTheory.Functor.congr_hom hchain g.asHom
  simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp] at hg
  exact hg.trans (baseFunctor_map_asHom x φ g)

/-- Composing `descFundamentalGroup` with the inclusion-induced homomorphism recovers `φ`. -/
@[simp]
theorem descFundamentalGroup_comp_map_incl (γ : ι → Path x x) (φ : FundamentalGroup X x →* K)
    (hφ : ∀ i, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1) :
    (descFundamentalGroup γ φ hφ).comp (FundamentalGroup.map (incl γ) x) = φ :=
  MonoidHom.ext (descFundamentalGroup_map_incl γ φ hφ)

end PathConn

section Uniqueness

variable {M : Type w} [Monoid M]

/-- Two monoid homomorphisms out of `π₁(TwoCellAttachment γ, incl γ x)` are equal as soon as they
agree after precomposition with `FundamentalGroup.map (incl γ) x`. -/
theorem fundamentalGroup_hom_ext {γ : ι → Path x x}
    {ψ₁ ψ₂ : FundamentalGroup (TwoCellAttachment γ) (incl γ x) →* M}
    (h : ψ₁.comp (FundamentalGroup.map (incl γ) x) =
      ψ₂.comp (FundamentalGroup.map (incl γ) x)) :
    ψ₁ = ψ₂ := by
  ext g
  obtain ⟨a, rfl⟩ := surjective_map_incl g
  exact DFunLike.congr_fun h a

end Uniqueness

section QuotientPresentation

variable [PathConnectedSpace X]

/-- Every group homomorphism out of `π₁(X, x)` killing all attaching loops `γ i` factors uniquely
through `FundamentalGroup.map (incl γ) x`. -/
theorem existsUnique_descFundamentalGroup (γ : ι → Path x x) {K : Type w} [Group K]
    (φ : FundamentalGroup X x →* K)
    (hφ : ∀ i, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1) :
    ∃! ψ : FundamentalGroup (TwoCellAttachment γ) (incl γ x) →* K,
      ψ.comp (FundamentalGroup.map (incl γ) x) = φ :=
  ⟨descFundamentalGroup γ φ hφ, descFundamentalGroup_comp_map_incl γ φ hφ,
    fun _ hψ ↦ fundamentalGroup_hom_ext
      (hψ.trans (descFundamentalGroup_comp_map_incl γ φ hφ).symm)⟩

/-- For path-connected `X`, the kernel of the homomorphism induced on fundamental groups by the
inclusion `incl γ : C(X, TwoCellAttachment γ)` is the normal closure `relations γ` of the
attaching loops. -/
theorem ker_map_incl (γ : ι → Path x x) :
    (FundamentalGroup.map (incl γ) x).ker = relations γ := by
  refine le_antisymm ?_ (relations_le_ker_map_incl γ)
  let q := QuotientGroup.mk' (relations γ)
  have hq : ∀ i, q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) = 1 :=
    fun i ↦ (QuotientGroup.eq_one_iff _).2 (fromPath_mem_relations γ i)
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  refine (QuotientGroup.eq_one_iff g).1 ?_
  change q g = 1
  rw [← descFundamentalGroup_map_incl γ q hq g, hg, map_one]

/-- **Quotient presentation of `π₁` after attaching `2`-cells.** For a path-connected space `X`
and a family of based loops `γ : ι → Path x x`, the inclusion `incl γ` induces a canonical group
isomorphism from `π₁(X, x) ⧸ relations γ` onto `π₁(TwoCellAttachment γ, incl γ x)`. -/
def fundamentalGroupQuotientEquiv (γ : ι → Path x x) :
    FundamentalGroup X x ⧸ relations γ ≃* FundamentalGroup (TwoCellAttachment γ) (incl γ x) :=
  QuotientGroup.liftEquiv (relations γ) surjective_map_incl (ker_map_incl γ).symm

/-- Defining `QuotientGroup.liftEquiv` formula for `fundamentalGroupQuotientEquiv`. -/
theorem fundamentalGroupQuotientEquiv_def (γ : ι → Path x x) :
    fundamentalGroupQuotientEquiv γ =
      QuotientGroup.liftEquiv (relations γ) surjective_map_incl (ker_map_incl γ).symm :=
  (rfl)

/-- Forward action of `fundamentalGroupQuotientEquiv` on a coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem fundamentalGroupQuotientEquiv_mk (γ : ι → Path x x) (g : FundamentalGroup X x) :
    fundamentalGroupQuotientEquiv γ (QuotientGroup.mk g) =
      FundamentalGroup.map (incl γ) x g :=
  (rfl)

/-- Inverse action of `fundamentalGroupQuotientEquiv` on the image of a loop class from `X`. -/
@[simp, grind =]
theorem fundamentalGroupQuotientEquiv_symm_map_incl (γ : ι → Path x x)
    (g : FundamentalGroup X x) :
    (fundamentalGroupQuotientEquiv γ).symm (FundamentalGroup.map (incl γ) x g) =
      QuotientGroup.mk g :=
  (MulEquiv.symm_apply_eq _).2 (fundamentalGroupQuotientEquiv_mk γ g).symm

/-! ### Simple-connectedness criteria -/

/-- For path-connected `X`, the fundamental group of `TwoCellAttachment γ` at `incl γ x` is trivial
if and only if the attaching loops normally generate `π₁(X, x)`. -/
theorem subsingleton_fundamentalGroup_iff (γ : ι → Path x x) :
    Subsingleton (FundamentalGroup (TwoCellAttachment γ) (incl γ x)) ↔ relations γ = ⊤ := by
  rw [← (fundamentalGroupQuotientEquiv γ).toEquiv.subsingleton_congr,
    QuotientGroup.subsingleton_iff]

/-- For path-connected `X`, the `2`-cell attachment `TwoCellAttachment γ` is simply connected if
and only if the attaching loops normally generate `π₁(X, x)`. -/
theorem simplyConnectedSpace_iff (γ : ι → Path x x) :
    SimplyConnectedSpace (TwoCellAttachment γ) ↔ relations γ = ⊤ := by
  rw [← subsingleton_fundamentalGroup_iff]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦
    simplyConnectedSpace_of_subsingleton_fundamentalGroup (incl γ x)⟩

end QuotientPresentation

/-- Attaching `2`-cells along any family of loops to a simply connected space yields a simply
connected space. -/
theorem simplyConnectedSpace_of_simplyConnectedSpace [SimplyConnectedSpace X] (γ : ι → Path x x) :
    SimplyConnectedSpace (TwoCellAttachment γ) :=
  (simplyConnectedSpace_iff γ).2 (Subsingleton.elim _ _)

end Descent

end TwoCellAttachment

end TauCeti

/-! ### Degree-`n` circle loops and cyclic `2`-cell spaces -/

namespace Circle

/-- The based loop `t ↦ expLoop t ^ n` at `1 : Circle` winding `n` times counterclockwise around
the complex unit circle. -/
def npowLoop (n : ℕ) : Path (1 : Circle) 1 where
  toFun t := expLoop t ^ n
  continuous_toFun := (continuous_pow n).comp expLoop.continuous
  source' := by simp
  target' := by simp

/-- Defining path formula for `Circle.npowLoop`. -/
theorem npowLoop_def (n : ℕ) :
    npowLoop n =
      { toFun := fun t ↦ expLoop t ^ n
        continuous_toFun := (continuous_pow n).comp expLoop.continuous
        source' := by simp
        target' := by simp } :=
  (rfl)

/-- Pointwise formula for `Circle.npowLoop n` at `t : unitInterval`. -/
@[simp, grind =]
theorem npowLoop_apply (n : ℕ) (t : unitInterval) : npowLoop n t = expLoop t ^ n := (rfl)

/-- For `n = 0`, `Circle.npowLoop 0` is the constant loop `Path.refl 1`. -/
@[simp]
theorem npowLoop_zero : npowLoop 0 = Path.refl 1 := by ext; simp

/-- For `n = 1`, `Circle.npowLoop 1` coincides with `Circle.expLoop`. -/
@[simp]
theorem npowLoop_one : npowLoop 1 = expLoop := by ext; simp

/-- Under `Circle.fundamentalGroupMulEquiv 1 : π₁(Circle, 1) ≃* Multiplicative ℤ`, the class of
`Circle.npowLoop n` maps to `Multiplicative.ofAdd (n : ℤ)`. -/
@[simp]
theorem fundamentalGroupMulEquiv_npowLoop (n : ℕ) :
    fundamentalGroupMulEquiv 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (npowLoop n))) =
      Multiplicative.ofAdd (n : ℤ) := by
  rw [fundamentalGroupMulEquiv_fromPath]
  have hdeg : degree (npowLoop n) = degree (expLoop.map (continuous_pow n)) :=
    degree_congr _ _ fun _ ↦ rfl
  rw [hdeg, degree_map_pow, degree_expLoop, mul_one]

end Circle

namespace TauCeti

/-- The cyclic `2`-cell complex `M_n = S¹ ∪_{ω_n} e²` obtained from the unit circle `Circle` by
attaching a single `2`-cell along the degree-`n` loop `Circle.npowLoop n`. -/
abbrev CyclicTwoCellSpace (n : ℕ) : Type :=
  TwoCellAttachment (fun _ : Unit ↦ Circle.npowLoop n)

namespace CyclicTwoCellSpace

/-- Inclusion of the `1`-skeleton circle `Circle` into `CyclicTwoCellSpace n`. -/
abbrev incl (n : ℕ) : C(Circle, CyclicTwoCellSpace n) :=
  TwoCellAttachment.incl (fun _ : Unit ↦ Circle.npowLoop n)

/-- The canonical basepoint of `CyclicTwoCellSpace n`, image of `1 : Circle` under the `1`-skeleton
inclusion. -/
abbrev basepoint (n : ℕ) : CyclicTwoCellSpace n :=
  incl n 1

/-- Defining formula for `CyclicTwoCellSpace.basepoint`. -/
theorem basepoint_def (n : ℕ) : basepoint n = incl n 1 := rfl

/-- Path-connectedness of `CyclicTwoCellSpace n`. -/
scoped instance instPathConnectedSpace (n : ℕ) : PathConnectedSpace (CyclicTwoCellSpace n) :=
  TwoCellAttachment.instPathConnectedSpace

/-- Compactness of `CyclicTwoCellSpace n`. -/
scoped instance instCompactSpace (n : ℕ) : CompactSpace (CyclicTwoCellSpace n) :=
  inferInstanceAs (CompactSpace (TwoCellAttachment _))

/-- Hausdorff (`T₂`) separation on `CyclicTwoCellSpace n`. -/
scoped instance instT2Space (n : ℕ) : T2Space (CyclicTwoCellSpace n) :=
  TwoCellAttachment.instT2Space (fun _ : Unit ↦ Circle.npowLoop n)

/-- Modulo-`n` winding-degree homomorphism from `π₁(Circle, 1)` to `Multiplicative (ZMod n)`. -/
def circleToZModHom (n : ℕ) :
    FundamentalGroup Circle 1 →* Multiplicative (ZMod n) :=
  (Int.castAddHom (ZMod n)).toMultiplicative.comp
    (Circle.fundamentalGroupMulEquiv 1).toMonoidHom

/-- Defining composite formula for `CyclicTwoCellSpace.circleToZModHom`. -/
theorem circleToZModHom_def (n : ℕ) :
    circleToZModHom n =
      (Int.castAddHom (ZMod n)).toMultiplicative.comp
        (Circle.fundamentalGroupMulEquiv 1).toMonoidHom :=
  (rfl)

/-- Pointwise evaluation of `CyclicTwoCellSpace.circleToZModHom` via modulo-`n` winding degree. -/
@[simp, grind =]
theorem circleToZModHom_apply (n : ℕ) (g : FundamentalGroup Circle 1) :
    circleToZModHom n g =
      Multiplicative.ofAdd ((Circle.fundamentalGroupMulEquiv 1 g).toAdd : ZMod n) :=
  (rfl)

/-- Surjectivity of the modulo-`n` winding-degree homomorphism `circleToZModHom n`. -/
theorem surjective_circleToZModHom (n : ℕ) :
    Function.Surjective (circleToZModHom n) := by
  intro y
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective y.toAdd
  refine ⟨(Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd k), ?_⟩
  exact Multiplicative.toAdd.injective (by simpa using hk)

/-- The kernel of `circleToZModHom n` coincides with the normal closure of `Circle.npowLoop n`. -/
theorem ker_circleToZModHom (n : ℕ) :
    (circleToZModHom n).ker =
      TwoCellAttachment.relations (fun _ : Unit ↦ Circle.npowLoop n) := by
  apply le_antisymm
  · intro g hg
    rw [MonoidHom.mem_ker, circleToZModHom_apply] at hg
    obtain ⟨k, hk⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrArg Multiplicative.toAdd hg)
    have hg_eq : g =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.npowLoop n)) ^ k := by
      apply (Circle.fundamentalGroupMulEquiv 1).injective
      rw [map_zpow, Circle.fundamentalGroupMulEquiv_npowLoop, ← ofAdd_zsmul, zsmul_eq_mul,
        Int.cast_id, mul_comm, ← hk, ofAdd_toAdd]
    rw [hg_eq]
    exact Subgroup.zpow_mem _
      (TwoCellAttachment.fromPath_mem_relations (fun _ : Unit ↦ Circle.npowLoop n) ()) k
  · refine (TwoCellAttachment.relations_le_ker_iff (circleToZModHom n)).2 fun _ ↦ ?_
    exact Multiplicative.toAdd.injective (by simp)

/-- **Uniform fundamental group isomorphism for cyclic `2`-cell spaces.** For every `n : ℕ`
(including `n = 0`, where `ZMod 0 = ℤ`, and `n = 1`, where `ZMod 1` is trivial), the fundamental
group of `CyclicTwoCellSpace n` at `basepoint n` is canonically isomorphic to
`Multiplicative (ZMod n)`. -/
def fundamentalGroupMulEquiv (n : ℕ) :
    FundamentalGroup (CyclicTwoCellSpace n) (basepoint n) ≃* Multiplicative (ZMod n) :=
  (TwoCellAttachment.fundamentalGroupQuotientEquiv (fun _ : Unit ↦ Circle.npowLoop n)).symm.trans
    (QuotientGroup.liftEquiv
      (TwoCellAttachment.relations (fun _ : Unit ↦ Circle.npowLoop n))
      (surjective_circleToZModHom n) (ker_circleToZModHom n).symm)

/-- Defining quotient-lift formula for `CyclicTwoCellSpace.fundamentalGroupMulEquiv`. -/
lemma fundamentalGroupMulEquiv_def (n : ℕ) :
    fundamentalGroupMulEquiv n =
      (TwoCellAttachment.fundamentalGroupQuotientEquiv
        (fun _ : Unit ↦ Circle.npowLoop n)).symm.trans
        (QuotientGroup.liftEquiv
          (TwoCellAttachment.relations (fun _ : Unit ↦ Circle.npowLoop n))
          (surjective_circleToZModHom n) (ker_circleToZModHom n).symm) :=
  (rfl)

/-- Action of `CyclicTwoCellSpace.fundamentalGroupMulEquiv` on `1`-skeleton loops. -/
@[simp]
theorem fundamentalGroupMulEquiv_map_incl (n : ℕ) (g : FundamentalGroup Circle 1) :
    fundamentalGroupMulEquiv n (FundamentalGroup.map (incl n) 1 g) =
      Multiplicative.ofAdd ((Circle.fundamentalGroupMulEquiv 1 g).toAdd : ZMod n) := by
  rw [fundamentalGroupMulEquiv_def, MulEquiv.trans_apply,
    TwoCellAttachment.fundamentalGroupQuotientEquiv_symm_map_incl, QuotientGroup.liftEquiv_mk,
    circleToZModHom_apply]

/-- Inverse action of `CyclicTwoCellSpace.fundamentalGroupMulEquiv` on integer residue classes. -/
@[simp]
theorem fundamentalGroupMulEquiv_symm_ofAdd_intCast (n : ℕ) (k : ℤ) :
    (fundamentalGroupMulEquiv n).symm (Multiplicative.ofAdd (k : ZMod n)) =
      FundamentalGroup.map (incl n) 1
        ((Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd k)) := by
  apply (MulEquiv.symm_apply_eq _).2
  rw [fundamentalGroupMulEquiv_map_incl, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- For every nonzero `n : ℕ`, the fundamental group of `CyclicTwoCellSpace n` is finite. -/
scoped instance instFiniteFundamentalGroup (n : ℕ) [NeZero n] :
    Finite (FundamentalGroup (CyclicTwoCellSpace n) (basepoint n)) :=
  (fundamentalGroupMulEquiv n).toEquiv.finite_iff.mpr inferInstance

/-- Explicit `n ≠ 0` form of finiteness for the fundamental group of `CyclicTwoCellSpace n`. -/
theorem finite_fundamentalGroup {n : ℕ} (hn : n ≠ 0) :
    Finite (FundamentalGroup (CyclicTwoCellSpace n) (basepoint n)) := by
  have : NeZero n := ⟨hn⟩
  exact instFiniteFundamentalGroup n

/-- For nonzero `n : ℕ`, the fundamental group of `CyclicTwoCellSpace n` has order `n`. -/
theorem card_fundamentalGroup {n : ℕ} (hn : n ≠ 0) :
    Nat.card (FundamentalGroup (CyclicTwoCellSpace n) (basepoint n)) = n := by
  have : NeZero n := ⟨hn⟩
  rw [Nat.card_congr (fundamentalGroupMulEquiv n).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The cyclic `2`-cell space `CyclicTwoCellSpace n` is simply connected if and only if `n = 1`. -/
theorem simplyConnectedSpace_iff (n : ℕ) :
    SimplyConnectedSpace (CyclicTwoCellSpace n) ↔ n = 1 := by
  rw [TwoCellAttachment.simplyConnectedSpace_iff,
    ← TwoCellAttachment.subsingleton_fundamentalGroup_iff,
    (fundamentalGroupMulEquiv n).toEquiv.subsingleton_congr,
    Multiplicative.toAdd.subsingleton_congr, ZMod.subsingleton_iff]

/-- Non-vacuity witness: `CyclicTwoCellSpace 1` (the closed `2`-disk up to homotopy) is simply
connected. -/
theorem simplyConnectedSpace_one : SimplyConnectedSpace (CyclicTwoCellSpace 1) :=
  (simplyConnectedSpace_iff 1).2 rfl

/-- Non-tautology witness at `n = 0`: `CyclicTwoCellSpace 0` has infinite cyclic fundamental group
`Multiplicative (ZMod 0) = Multiplicative ℤ`. -/
scoped instance instNontrivialFundamentalGroupZero :
    Nontrivial (FundamentalGroup (CyclicTwoCellSpace 0) (basepoint 0)) :=
  (fundamentalGroupMulEquiv 0).toEquiv.nontrivial

/-- Non-tautology witness at `n = 2`: `CyclicTwoCellSpace 2` (the real projective plane model) has
nontrivial fundamental group of order `2`. -/
scoped instance instNontrivialFundamentalGroupTwo :
    Nontrivial (FundamentalGroup (CyclicTwoCellSpace 2) (basepoint 2)) :=
  have : Fact (1 < 2) := ⟨by decide⟩
  (fundamentalGroupMulEquiv 2).toEquiv.nontrivial

/-- Non-tautology witness: `CyclicTwoCellSpace 0` is not simply connected. -/
theorem not_simplyConnectedSpace_zero : ¬ SimplyConnectedSpace (CyclicTwoCellSpace 0) := by
  rw [simplyConnectedSpace_iff]; decide

/-- Non-tautology witness: `CyclicTwoCellSpace 2` is not simply connected. -/
theorem not_simplyConnectedSpace_two : ¬ SimplyConnectedSpace (CyclicTwoCellSpace 2) := by
  rw [simplyConnectedSpace_iff]; decide

end CyclicTwoCellSpace

end TauCeti

end
