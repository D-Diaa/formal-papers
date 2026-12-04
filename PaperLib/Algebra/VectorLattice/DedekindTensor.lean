module

public import PaperLib.Algebra.VectorLattice.FremlinTensor
public import PaperLib.Algebra.VectorLattice.OperatorExtension
public import PaperLib.Algebra.VectorLattice.RelativelyUniform

import PaperLib.Algebra.VectorLattice.Completeness
import PaperLib.Algebra.VectorLattice.Band

/-!
# Dedekind Riesz Tensor Product of Archimedean Vector Lattices

This module constructs the Dedekind Riesz tensor product `VectorLattice.DedekindTensor E F`
($E \overline{\otimes}_\delta F := (E \overline{\otimes} F)^\delta$) for arbitrary Archimedean
real vector lattices `E` and `F` and develops its order-continuous extension theory and
structural properties:

1. **Regularity and order-continuity equivalence, and Dedekind completion functoriality**:
   - Equivalence of `IsOrderContinuous T` and `IsRegularHom T` for any `T : RieszHom ℝ E F`
     (`VectorLattice.isOrderContinuous_iff_isRegularHom_rieszHom`,
     `VectorLattice.IsRegularHom.isOrderContinuous`,
     `VectorLattice.IsOrderContinuous.isRegularHom`).
   - Promotion of the Kantorovich–Kusraev extension of an order-continuous `RieszHom ℝ E F`
     into a Dedekind complete target `F` to a bundled `RieszHom ℝ (DedekindCompletion E) F`
     (`VectorLattice.DedekindCompletion.rieszHomExt`), together with restriction along
     `DedekindCompletion.of`, order continuity, regularity, uniqueness, and injectivity
     (`VectorLattice.DedekindCompletion.rieszHomExt_injective`).
   - Functorial lifting of bundled Riesz isomorphisms to Dedekind completions
     (`VectorLattice.DedekindCompletion.rieszEquiv`).
2. **The Dedekind Riesz tensor product (`VectorLattice.DedekindTensor E F`)**:
   - Explicit Dedekind complete Archimedean real vector lattice instances, canonical embedding
     `VectorLattice.dedekindTensorOf E F : RieszHom ℝ (FremlinTensor E F) (DedekindTensor E F)`
     with order-density, majorizing, LUB/GLB, order-convergence, and positive cut-supremum
     APIs, canonical bi-injective Riesz bimorphism `VectorLattice.dedekindTensorBilin E F`,
     algebraic tensor map `VectorLattice.dedekindTensorAlgebraicMap E F`, and order-continuous
     Riesz extension `VectorLattice.DedekindTensor.rieszHomExt`.
3. **Structural properties**:
   - Algebraic tensor injectivity (`VectorLattice.dedekindTensorAlgebraicMap_injective`) and
     range containment
     (`VectorLattice.range_dedekindTensorAlgebraicMap_le_range_dedekindTensorOf`).
   - Dedekind-complete and `sSup`-closed Riesz subspace generation
     (`VectorLattice.eq_top_of_isDedekindComplete_rieszSubspace_le`,
     `VectorLattice.eq_top_of_sSup_closed_rieszSubspace_le`).
   - Order-ideal density (`VectorLattice.exists_pure_pos_le_of_pos_dedekindTensor`), cofinal
     domination (`VectorLattice.exists_abs_le_pure_dedekindTensor`), and supremum approximation
     by positive pure tensors (`VectorLattice.isLUB_pure_nonneg_le_dedekindTensor`).
   - Scalar identification `E ⊽_δ ℝ ≃ E^δ` (`VectorLattice.dedekindTensorRealEquiv`) and
     regular sublattice tensor extension (`VectorLattice.dedekindTensorSubspaceHom`).
4. **Non-vacuity witness (`VectorLattice.nontrivial_dedekindTensor_realProd`)**:
   nontriviality of `DedekindTensor (ℝ × ℝ) (ℝ × ℝ)` and nonvanishing of `(1, 0) ⊗ (0, 1)`.

All results are proved under standard Lean axioms.

## Main declarations

- `VectorLattice.IsRegularHom.comp`,
  `VectorLattice.isOrderContinuous_iff_isRegularHom_rieszHom`,
  `VectorLattice.IsRegularHom.isOrderContinuous`,
  `VectorLattice.IsOrderContinuous.isRegularHom`
- `VectorLattice.DedekindCompletion.rieszHomExt`,
  `VectorLattice.DedekindCompletion.rieszHomExt_of`,
  `VectorLattice.DedekindCompletion.isOrderContinuous_rieszHomExt`,
  `VectorLattice.DedekindCompletion.isRegularHom_rieszHomExt`,
  `VectorLattice.DedekindCompletion.eq_rieszHomExt_of_comp_of_eq`,
  `VectorLattice.DedekindCompletion.rieszHomExt_injective`,
  `VectorLattice.DedekindCompletion.rieszEquiv`,
  `VectorLattice.DedekindCompletion.rieszEquiv_of`,
  `VectorLattice.DedekindCompletion.rieszEquiv_symm_of`
- `VectorLattice.DedekindTensor`, `VectorLattice.instAddCommGroupDedekindTensor`,
  `VectorLattice.instConditionallyCompleteLatticeDedekindTensor`,
  `VectorLattice.instIsOrderedAddMonoidDedekindTensor`,
  `VectorLattice.instModuleRealDedekindTensor`,
  `VectorLattice.instPosSMulMonoRealDedekindTensor`,
  `VectorLattice.instIsArchimedeanLatticeGroupDedekindTensor`,
  `VectorLattice.instIsDedekindCompleteDedekindTensor`
- `VectorLattice.dedekindTensorOf`, `VectorLattice.dedekindTensorOf_injective`,
  `VectorLattice.dedekindTensorOf_le_iff`, `VectorLattice.dedekindTensorOf_isRegularHom`,
  `VectorLattice.isOrderContinuous_dedekindTensorOf`, `VectorLattice.exists_dedekindTensorOf_ge`,
  `VectorLattice.exists_dedekindTensorOf_le`,
  `VectorLattice.exists_nonneg_dedekindTensorOf_ge`,
  `VectorLattice.isOrderDense_range_dedekindTensorOf`,
  `VectorLattice.dedekindTensorOf_isLUB_iff`, `VectorLattice.dedekindTensorOf_isGLB_iff`,
  `VectorLattice.tendstoDown_dedekindTensorOf_iff`,
  `VectorLattice.orderTendsto_dedekindTensorOf_iff`,
  `VectorLattice.isLUB_dedekindTensorOf_nonneg_le`
- `VectorLattice.dedekindTensorBilin`, `VectorLattice.dedekindTensorBilin_apply`,
  `VectorLattice.isRieszBimorphism_dedekindTensorBilin`,
  `VectorLattice.isBiInjective_dedekindTensorBilin`,
  `VectorLattice.dedekindTensorAlgebraicMap`, `VectorLattice.dedekindTensorAlgebraicMap_tmul`,
  `VectorLattice.dedekindTensorAlgebraicMap_eq_comp`
- `VectorLattice.DedekindTensor.rieszHomExt`, `VectorLattice.DedekindTensor.rieszHomExt_of`,
  `VectorLattice.DedekindTensor.isOrderContinuous_rieszHomExt`,
  `VectorLattice.DedekindTensor.isRegularHom_rieszHomExt`,
  `VectorLattice.DedekindTensor.rieszHomExt_injective`,
  `VectorLattice.DedekindTensor.eq_of_isOrderContinuous_of_comp_of_eq`,
  `VectorLattice.DedekindTensor.eq_rieszHomExt_of_comp_of_eq`
- `VectorLattice.dedekindTensorAlgebraicMap_injective`,
  `VectorLattice.range_dedekindTensorAlgebraicMap_le_range_dedekindTensorOf`,
  `VectorLattice.eq_top_of_isDedekindComplete_rieszSubspace_le`,
  `VectorLattice.eq_top_of_sSup_closed_rieszSubspace_le`,
  `VectorLattice.exists_pure_pos_le_of_pos_dedekindTensor`,
  `VectorLattice.exists_abs_le_pure_dedekindTensor`,
  `VectorLattice.isLUB_pure_nonneg_le_dedekindTensor`,
  `VectorLattice.dedekindTensorRealEquiv`, `VectorLattice.dedekindTensorRealEquiv_bilin`,
  `VectorLattice.dedekindTensorRealEquiv_symm_of`,
  `VectorLattice.dedekindTensorSubspaceHom`, `VectorLattice.dedekindTensorSubspaceHom_injective`,
  `VectorLattice.dedekindTensorSubspaceHom_bilin`,
  `VectorLattice.dedekindTensorSubspaceHom_isOrderContinuous`,
  `VectorLattice.dedekindTensorSubspaceHom_isRegularHom`,
  `VectorLattice.dedekindTensorSubspaceHom_le_iff`
- `VectorLattice.nontrivial_dedekindTensor_realProd`
-/

public section

namespace VectorLattice

open PaperLib (RieszHom)
open PaperLib.VectorLattice

universe u v

/-! ### Section 1: Regularity, Order-Continuity, and Dedekind Completion Functoriality -/

section RegularOrderContinuous

/-- Composition of regular maps between partial orders is regular. -/
theorem IsRegularHom.comp {E F G : Type*} [PartialOrder E] [PartialOrder F] [PartialOrder G]
    {g : F → G} {f : E → F} (hg : IsRegularHom g) (hf : IsRegularHom f) :
    IsRegularHom (g ∘ f) := by
  intro S a hne hS
  rw [Set.image_comp]
  exact hg (hne.image f) (hf hne hS)

private lemma map_finset_inf'_rieszHom {E F : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    (T : RieszHom ℝ E F) (s : Finset E) (hs : s.Nonempty) :
    T (s.inf' hs id) = s.inf' hs fun a ↦ T a := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.inf'_cons hs, Finset.inf'_cons hs, map_inf, id_eq, ih]

/-- For a bundled Riesz homomorphism `T : RieszHom ℝ E F`, order continuity is equivalent to
regularity (`IsRegularHom`). -/
theorem isOrderContinuous_iff_isRegularHom_rieszHom {E F : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    (T : RieszHom ℝ E F) :
    IsOrderContinuous T ↔ IsRegularHom T := by
  have hTlat : PaperLib.VectorLattice.IsLatticeHom T.toLinearMap := T.map_sup'
  constructor
  · intro hoc
    rw [← RieszHom.coe_toLinearMap T, isRegularHom_iff_isGLB_zero hTlat]
    intro S hne hS0 hglb
    let Sfin : Set E :=
      {x : E | ∃ (s : Finset E) (hs : s.Nonempty), (s : Set E) ⊆ S ∧ x = s.inf' hs id}
    have hS_sub : S ⊆ Sfin := fun a ha ↦
      ⟨{a}, Finset.singleton_nonempty a, by simpa using ha, by simp⟩
    have hSfin_ne : Sfin.Nonempty := let ⟨a, ha⟩ := hne; ⟨a, hS_sub ha⟩
    have hSfin_dir : DirectedOn (· ≥ ·) Sfin := by
      classical
      rintro _ ⟨s₁, hs₁, hsub₁, rfl⟩ _ ⟨s₂, hs₂, hsub₂, rfl⟩
      have hs₁₂ : (s₁ ∪ s₂).Nonempty := hs₁.mono Finset.subset_union_left
      refine ⟨(s₁ ∪ s₂).inf' hs₁₂ id,
        ⟨s₁ ∪ s₂, hs₁₂, Finset.coe_union s₁ s₂ ▸ Set.union_subset hsub₁ hsub₂, rfl⟩,
        Finset.le_inf' hs₁ _ fun a ha ↦ Finset.inf'_le id (Finset.mem_union_left s₂ ha),
        Finset.le_inf' hs₂ _ fun b hb ↦ Finset.inf'_le id (Finset.mem_union_right s₁ hb)⟩
    have hSfin_glb : IsGLB Sfin 0 := by
      refine ⟨?_, fun w hw ↦ hglb.2 fun a ha ↦ hw (hS_sub ha)⟩
      rintro _ ⟨s, hs, hsub, rfl⟩
      exact Finset.le_inf' hs id fun a ha ↦ hS0 a (hsub ha)
    have hTfin : IsGLB (T.toPositiveLinearMap '' Sfin) 0 :=
      (isOrderContinuous_positiveLinearMap_iff_isGLB_zero T.toPositiveLinearMap).mp
        hoc hSfin_ne hSfin_dir hSfin_glb
    refine ⟨?_, fun w hw ↦ hTfin.2 ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact T.toPositiveLinearMap.map_nonneg (hS0 a ha)
    · rintro _ ⟨_, ⟨s, hs, hsub, rfl⟩, rfl⟩
      change w ≤ T (s.inf' hs id)
      rw [map_finset_inf'_rieszHom T s hs]
      exact Finset.le_inf' hs (fun a ↦ T a) fun a ha ↦ hw ⟨a, hsub ha, rfl⟩
  · intro hreg
    change IsOrderContinuous T.toPositiveLinearMap
    rw [isOrderContinuous_positiveLinearMap_iff_isGLB_zero]
    intro S hne _ hglb
    exact (isRegularHom_iff_isGLB_zero hTlat).mp hreg hne (fun _ hs ↦ hglb.1 hs) hglb

/-- Any regular `RieszHom ℝ E F` is order continuous. -/
theorem IsRegularHom.isOrderContinuous {E F : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {T : RieszHom ℝ E F} (hT : IsRegularHom T) : IsOrderContinuous T :=
  (isOrderContinuous_iff_isRegularHom_rieszHom T).mpr hT

/-- Any order-continuous `RieszHom ℝ E F` is regular. -/
theorem IsOrderContinuous.isRegularHom {E F : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    {T : RieszHom ℝ E F} (hT : IsOrderContinuous T) : IsRegularHom T :=
  (isOrderContinuous_iff_isRegularHom_rieszHom T).mp hT

end RegularOrderContinuous

namespace DedekindCompletion

section RieszHomExtension

variable {E F : Type*}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
  [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

private lemma dedekindCompletionExt_inf_eq_zero_of_inf_eq_zero
    (T : RieszHom ℝ E F) (hT : IsOrderContinuous T)
    {a b : DedekindCompletion E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0) :
    dedekindCompletionExt T.toPositiveLinearMap hT a ⊓
      dedekindCompletionExt T.toPositiveLinearMap hT b = 0 := by
  let extT := dedekindCompletionExt T.toPositiveLinearMap hT
  have ha_nonneg : 0 ≤ extT a := extT.map_nonneg ha
  have hb_nonneg : 0 ≤ extT b := extT.map_nonneg hb
  have hle0 : extT a ⊓ extT b ≤ 0 := by
    let SA : Set F := {y : F | ∃ x : E, 0 ≤ x ∧ of x ≤ a ∧ T x = y}
    let SB : Set F := {z : F | ∃ y : E, 0 ≤ y ∧ of y ≤ b ∧ T y = z}
    have hSA : IsLUB SA (extT a) :=
      isLUB_dedekindCompletionExt_nonneg T.toPositiveLinearMap hT ha
    have hSB : IsLUB SB (extT b) :=
      isLUB_dedekindCompletionExt_nonneg T.toPositiveLinearMap hT hb
    refine (isLUB_image_inf_right hSA (extT b)).2 ?_
    rintro _ ⟨_, ⟨x, hx0, hxa, rfl⟩, rfl⟩
    refine (isLUB_image_inf_left hSB (T x)).2 ?_
    rintro _ ⟨_, ⟨y, hy0, hyb, rfl⟩, rfl⟩
    have hxy_of : (of : E →ₗ[ℝ] DedekindCompletion E) (x ⊓ y) ≤ of 0 := by
      rw [of_inf, map_zero]
      exact (inf_le_inf hxa hyb).trans_eq hab
    have hxy0 : x ⊓ y = 0 := le_antisymm (of_le_iff.mp hxy_of) (le_inf hx0 hy0)
    dsimp only
    rw [← map_inf T x y, hxy0, map_zero]
  exact le_antisymm hle0 (le_inf ha_nonneg hb_nonneg)

/-- Bundled `RieszHom ℝ (DedekindCompletion E) F` extending an order-continuous
`T : RieszHom ℝ E F` into a Dedekind complete real vector lattice `F`. -/
noncomputable def rieszHomExt (T : RieszHom ℝ E F) (hT : IsOrderContinuous T) :
    RieszHom ℝ (DedekindCompletion E) F where
  toLinearMap := (dedekindCompletionExt T.toPositiveLinearMap hT).toLinearMap
  map_sup' := by
    refine (PaperLib.LinearMap.isRieszHom_iff_inf_posPart_negPart_eq_zero).mpr fun u ↦ ?_
    have hdisj : u⁺ ⊓ u⁻ = 0 :=
      (disjoint_iff_of_nonneg (posPart_nonneg u) (negPart_nonneg u)).mp
        (disjoint_posPart_negPart u)
    exact dedekindCompletionExt_inf_eq_zero_of_inf_eq_zero T hT
      (posPart_nonneg u) (negPart_nonneg u) hdisj

/-- Evaluation of `DedekindCompletion.rieszHomExt T hT` agrees with `dedekindCompletionExt`. -/
@[grind =]
lemma rieszHomExt_apply (T : RieszHom ℝ E F) (hT : IsOrderContinuous T)
    (u : DedekindCompletion E) :
    rieszHomExt T hT u = dedekindCompletionExt T.toPositiveLinearMap hT u := by rfl

/-- `DedekindCompletion.rieszHomExt T hT` extends `T` along `DedekindCompletion.of`. -/
theorem rieszHomExt_of (T : RieszHom ℝ E F) (hT : IsOrderContinuous T) (x : E) :
    rieszHomExt T hT (of x) = T x :=
  dedekindCompletionExt_of T.toPositiveLinearMap hT x

/-- `DedekindCompletion.rieszHomExt T hT` is order continuous. -/
theorem isOrderContinuous_rieszHomExt (T : RieszHom ℝ E F) (hT : IsOrderContinuous T) :
    IsOrderContinuous (rieszHomExt T hT) :=
  isOrderContinuous_dedekindCompletionExt T.toPositiveLinearMap hT

/-- `DedekindCompletion.rieszHomExt T hT` is regular (`IsRegularHom`). -/
theorem isRegularHom_rieszHomExt (T : RieszHom ℝ E F) (hT : IsOrderContinuous T) :
    IsRegularHom (rieszHomExt T hT) :=
  IsOrderContinuous.isRegularHom (isOrderContinuous_rieszHomExt T hT)

/-- Uniqueness of `DedekindCompletion.rieszHomExt T hT` among order-continuous
`RieszHom ℝ (DedekindCompletion E) F` maps extending `T`. -/
theorem eq_rieszHomExt_of_comp_of_eq (T : RieszHom ℝ E F) (hT : IsOrderContinuous T)
    {S : RieszHom ℝ (DedekindCompletion E) F} (hS : IsOrderContinuous S)
    (hcomp : ∀ x : E, S (of x) = T x) :
    S = rieszHomExt T hT :=
  RieszHom.ext <| congrFun <|
    eq_dedekindCompletionExt_of_comp_of_eq T.toPositiveLinearMap hT hS hcomp

/-- If `T : RieszHom ℝ E F` is injective and order continuous, then its extension
`DedekindCompletion.rieszHomExt T hT` is injective. -/
theorem rieszHomExt_injective (T : RieszHom ℝ E F) (hT : IsOrderContinuous T)
    (hinj : Function.Injective T) : Function.Injective (rieszHomExt T hT) := by
  intro u₁ u₂ hu
  rw [← sub_eq_zero]
  set u := u₁ - u₂
  have h0 : rieszHomExt T hT u = 0 := by rw [map_sub, hu, sub_self]
  have habs : rieszHomExt T hT |u| = 0 := by rw [RieszHom.map_abs, h0, abs_zero]
  by_contra hne
  have hpos : (0 : DedekindCompletion E) < |u| := by
    refine lt_of_le_of_ne (abs_nonneg u) fun h ↦ hne ?_
    exact le_antisymm ((le_abs_self u).trans_eq h.symm)
      (neg_nonpos.mp ((neg_le_abs u).trans_eq h.symm))
  obtain ⟨_, ⟨a, rfl⟩, ha0, hau⟩ := isOrderDense_range_of hpos
  have ha_pos : (0 : E) < a := of_lt_of_iff_of_le_iff.mp ha0
  have hTa_pos : (0 : F) < T a := by
    refine lt_of_le_of_ne (T.isRieszHom_toLinearMap.nonneg_of_nonneg ha_pos.le) fun h ↦ ?_
    exact ha_pos.ne' (hinj (h.symm.trans (map_zero T).symm))
  have hTa_le : T a ≤ 0 := by
    calc T a = rieszHomExt T hT (of a) := (rieszHomExt_of T hT a).symm
      _ ≤ rieszHomExt T hT |u| := OrderHomClass.mono (rieszHomExt T hT) hau
      _ = 0 := habs
  exact hTa_pos.not_ge hTa_le
where
  of_lt_of_iff_of_le_iff {x y : E} : (of : E →ₗ[ℝ] DedekindCompletion E) x < of y ↔ x < y :=
    lt_iff_lt_of_le_iff_le' of_le_iff of_le_iff

end RieszHomExtension

section RieszEquivalence

variable {E F : Type*}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
  [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
  [IsArchimedeanLatticeGroup F]

omit [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] in
private lemma isOrderContinuous_ofRieszHom_comp_rieszEquiv (e : RieszEquiv ℝ E F) :
    IsOrderContinuous (ofRieszHom.comp e.toRieszHom) := by
  refine IsRegularHom.isOrderContinuous ?_
  have he : IsRegularHom e.toRieszHom := fun S a _ hS ↦ e.toOrderIso.isLUB_image'.mpr hS
  have hof : IsRegularHom (ofRieszHom : RieszHom ℝ F (DedekindCompletion F)) := by
    have hcoe : ((ofRieszHom : RieszHom ℝ F (DedekindCompletion F)) :
        F → DedekindCompletion F) = (of : F → DedekindCompletion F) :=
      funext ofRieszHom_apply
    rw [hcoe]
    exact of_isRegularHom
  exact IsRegularHom.comp (g := (ofRieszHom : RieszHom ℝ F (DedekindCompletion F)))
    (f := e.toRieszHom) hof he

/-- Functorial lift of a bundled Riesz isomorphism `e : RieszEquiv ℝ E F` to a bundled Riesz
isomorphism `DedekindCompletion E ≃ DedekindCompletion F`. -/
noncomputable def rieszEquiv (e : RieszEquiv ℝ E F) :
    RieszEquiv ℝ (DedekindCompletion E) (DedekindCompletion F) :=
  let fwd := rieszHomExt (ofRieszHom.comp e.toRieszHom)
    (isOrderContinuous_ofRieszHom_comp_rieszEquiv e)
  let bwd := rieszHomExt (ofRieszHom.comp e.symm.toRieszHom)
    (isOrderContinuous_ofRieszHom_comp_rieszEquiv e.symm)
  have hfwd_oc : IsOrderContinuous fwd := isOrderContinuous_rieszHomExt _ _
  have hbwd_oc : IsOrderContinuous bwd := isOrderContinuous_rieszHomExt _ _
  have hleft : ∀ u : DedekindCompletion E, bwd (fwd u) = u := by
    have hfun : (bwd ∘ fwd) = id := eq_of_isOrderContinuous_of_comp_of_eq
      (hbwd_oc.comp hfwd_oc) IsOrderContinuous.id fun x ↦ by
        simp only [Function.comp_apply, id_eq]
        rw [rieszHomExt_of, RieszHom.comp_apply, ofRieszHom_apply, RieszEquiv.toRieszHom_apply,
          rieszHomExt_of, RieszHom.comp_apply, ofRieszHom_apply, RieszEquiv.toRieszHom_apply,
          e.symm_apply_apply]
    exact congrFun hfun
  have hright : ∀ v : DedekindCompletion F, fwd (bwd v) = v := by
    have hfun : (fwd ∘ bwd) = id := eq_of_isOrderContinuous_of_comp_of_eq
      (hfwd_oc.comp hbwd_oc) IsOrderContinuous.id fun y ↦ by
        simp only [Function.comp_apply, id_eq]
        rw [rieszHomExt_of, RieszHom.comp_apply, ofRieszHom_apply, RieszEquiv.toRieszHom_apply,
          rieszHomExt_of, RieszHom.comp_apply, ofRieszHom_apply, RieszEquiv.toRieszHom_apply,
          e.apply_symm_apply]
    exact congrFun hfun
  { toFun := fwd
    invFun := bwd
    left_inv := hleft
    right_inv := hright
    map_add' := fwd.map_add'
    map_smul' := fwd.map_smul'
    map_sup' := fwd.map_sup' }

/-- `DedekindCompletion.rieszEquiv e` extends `e` along `DedekindCompletion.of`. -/
@[grind =]
theorem rieszEquiv_of (e : RieszEquiv ℝ E F) (x : E) :
    rieszEquiv e (of x) = of (e x) := by
  change rieszHomExt (ofRieszHom.comp e.toRieszHom)
    (isOrderContinuous_ofRieszHom_comp_rieszEquiv e) (of x) = of (e x)
  rw [rieszHomExt_of, RieszHom.comp_apply, ofRieszHom_apply, RieszEquiv.toRieszHom_apply]

/-- The inverse of `DedekindCompletion.rieszEquiv e` extends `e.symm` along
`DedekindCompletion.of`. -/
@[grind =]
theorem rieszEquiv_symm_of (e : RieszEquiv ℝ E F) (y : F) :
    (rieszEquiv e).symm (of y) = of (e.symm y) := by
  change rieszHomExt (ofRieszHom.comp e.symm.toRieszHom)
    (isOrderContinuous_ofRieszHom_comp_rieszEquiv e.symm) (of y) = of (e.symm y)
  rw [rieszHomExt_of, RieszHom.comp_apply, ofRieszHom_apply, RieszEquiv.toRieszHom_apply]

/-- `DedekindCompletion.rieszEquiv e` is order continuous. -/
theorem isOrderContinuous_rieszEquiv (e : RieszEquiv ℝ E F) :
    IsOrderContinuous (rieszEquiv e) :=
  isOrderContinuous_rieszHomExt (ofRieszHom.comp e.toRieszHom)
    (isOrderContinuous_ofRieszHom_comp_rieszEquiv e)

/-- The inverse `(DedekindCompletion.rieszEquiv e).symm` is order continuous. -/
theorem isOrderContinuous_rieszEquiv_symm (e : RieszEquiv ℝ E F) :
    IsOrderContinuous (rieszEquiv e).symm :=
  isOrderContinuous_rieszHomExt (ofRieszHom.comp e.symm.toRieszHom)
    (isOrderContinuous_ofRieszHom_comp_rieszEquiv e.symm)

end RieszEquivalence

end DedekindCompletion

/-! ### Section 2: `DedekindTensor E F` and Its Vector Lattice API -/

section DedekindTensorDef

variable (E : Type u) (F : Type v)
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]

/-- The **Dedekind Riesz tensor product** `E ⊽_δ F`, realized as the Dedekind–MacNeille
completion of the Fremlin tensor product `FremlinTensor E F`. -/
noncomputable def DedekindTensor : Type (max u v) :=
  DedekindCompletion (FremlinTensor E F)

/-- Additive commutative group structure on `DedekindTensor E F`. -/
noncomputable instance instAddCommGroupDedekindTensor :
    AddCommGroup (DedekindTensor E F) :=
  inferInstanceAs (AddCommGroup (DedekindCompletion (FremlinTensor E F)))

/-- Conditionally complete lattice structure on `DedekindTensor E F`. -/
noncomputable instance instConditionallyCompleteLatticeDedekindTensor :
    ConditionallyCompleteLattice (DedekindTensor E F) :=
  inferInstanceAs (ConditionallyCompleteLattice (DedekindCompletion (FremlinTensor E F)))

/-- Translation-invariant ordered additive monoid structure on `DedekindTensor E F`. -/
noncomputable instance instIsOrderedAddMonoidDedekindTensor :
    IsOrderedAddMonoid (DedekindTensor E F) :=
  inferInstanceAs (IsOrderedAddMonoid (DedekindCompletion (FremlinTensor E F)))

/-- Real vector space structure on `DedekindTensor E F`. -/
noncomputable instance instModuleRealDedekindTensor :
    Module ℝ (DedekindTensor E F) :=
  inferInstanceAs (Module ℝ (DedekindCompletion (FremlinTensor E F)))

/-- Positive scalar monotonicity on `DedekindTensor E F`. -/
noncomputable instance instPosSMulMonoRealDedekindTensor :
    PosSMulMono ℝ (DedekindTensor E F) :=
  inferInstanceAs (PosSMulMono ℝ (DedekindCompletion (FremlinTensor E F)))

/-- Archimedeanness of `DedekindTensor E F`. -/
noncomputable instance instIsArchimedeanLatticeGroupDedekindTensor :
    IsArchimedeanLatticeGroup (DedekindTensor E F) :=
  inferInstanceAs (IsArchimedeanLatticeGroup (DedekindCompletion (FremlinTensor E F)))

/-- Dedekind completeness of `DedekindTensor E F`. -/
noncomputable instance instIsDedekindCompleteDedekindTensor :
    IsDedekindComplete (DedekindTensor E F) :=
  inferInstanceAs (IsDedekindComplete (DedekindCompletion (FremlinTensor E F)))

/-- Canonical regular Riesz embedding `FremlinTensor E F → DedekindTensor E F`. -/
noncomputable def dedekindTensorOf :
    RieszHom ℝ (FremlinTensor E F) (DedekindTensor E F) :=
  DedekindCompletion.ofRieszHom

/-- Canonical pure-tensor bilinear map `E →ₗ[ℝ] F →ₗ[ℝ] DedekindTensor E F`. -/
noncomputable def dedekindTensorBilin :
    E →ₗ[ℝ] F →ₗ[ℝ] DedekindTensor E F :=
  (fremlinTensorBilin E F).compr₂ (dedekindTensorOf E F).toLinearMap

/-- Definitional unfolding of `VectorLattice.dedekindTensorBilin`. -/
lemma dedekindTensorBilin_def :
    dedekindTensorBilin E F =
      (fremlinTensorBilin E F).compr₂ (dedekindTensorOf E F).toLinearMap := by rfl

/-- Evaluating `dedekindTensorBilin E F` at `(x, y)` equals
`dedekindTensorOf E F (fremlinTensorBilin E F x y)`. -/
@[grind =]
lemma dedekindTensorBilin_apply (x : E) (y : F) :
    dedekindTensorBilin E F x y = dedekindTensorOf E F (fremlinTensorBilin E F x y) := by rfl

/-- Canonical `ℝ`-linear map from the algebraic tensor product `TensorProduct ℝ E F` into
`DedekindTensor E F`. -/
noncomputable def dedekindTensorAlgebraicMap :
    TensorProduct ℝ E F →ₗ[ℝ] DedekindTensor E F :=
  TensorProduct.lift (dedekindTensorBilin E F)

/-- Definitional unfolding of `VectorLattice.dedekindTensorAlgebraicMap`. -/
lemma dedekindTensorAlgebraicMap_def :
    dedekindTensorAlgebraicMap E F = TensorProduct.lift (dedekindTensorBilin E F) := by rfl

/-- On pure tensors `x ⊗ₜ[ℝ] y`, `dedekindTensorAlgebraicMap E F` evaluates to
`dedekindTensorBilin E F x y`. -/
@[simp, grind =]
lemma dedekindTensorAlgebraicMap_tmul (x : E) (y : F) :
    dedekindTensorAlgebraicMap E F (x ⊗ₜ[ℝ] y) = dedekindTensorBilin E F x y :=
  TensorProduct.lift.tmul x y

/-- Factorization of `dedekindTensorAlgebraicMap E F` through `fremlinTensorAlgebraicMap E F`
followed by `dedekindTensorOf E F`. -/
lemma dedekindTensorAlgebraicMap_eq_comp :
    dedekindTensorAlgebraicMap E F =
      (dedekindTensorOf E F).toLinearMap.comp (fremlinTensorAlgebraicMap E F) := by
  apply TensorProduct.ext'
  intro x y
  simp [dedekindTensorBilin_apply]

end DedekindTensorDef

section DedekindTensorEmbeddingAPI

variable {E : Type u} {F : Type v}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]

private lemma dedekindTensorOf_apply (w : FremlinTensor E F) :
    dedekindTensorOf E F w = DedekindCompletion.of w := by
  change (DedekindCompletion.ofRieszHom :
    RieszHom ℝ (FremlinTensor E F) (DedekindCompletion (FremlinTensor E F))) w =
    DedekindCompletion.of w
  exact DedekindCompletion.ofRieszHom_apply w

private lemma coe_dedekindTensorOf :
    (dedekindTensorOf E F : FremlinTensor E F → DedekindTensor E F) =
      (DedekindCompletion.of :
        FremlinTensor E F → DedekindCompletion (FremlinTensor E F)) := by
  ext w
  exact dedekindTensorOf_apply w

private lemma toLinearMap_dedekindTensorOf :
    (dedekindTensorOf E F).toLinearMap =
      (DedekindCompletion.of :
        FremlinTensor E F →ₗ[ℝ] DedekindCompletion (FremlinTensor E F)) := by
  change (DedekindCompletion.ofRieszHom :
    RieszHom ℝ (FremlinTensor E F) (DedekindCompletion (FremlinTensor E F))).toLinearMap =
    DedekindCompletion.of
  exact DedekindCompletion.ofRieszHom_toLinearMap

/-- `dedekindTensorOf E F` is injective. -/
theorem dedekindTensorOf_injective : Function.Injective (dedekindTensorOf E F) := by
  rw [coe_dedekindTensorOf]
  exact DedekindCompletion.of_injective

/-- `dedekindTensorOf E F` preserves and reflects order. -/
theorem dedekindTensorOf_le_iff {w₁ w₂ : FremlinTensor E F} :
    dedekindTensorOf E F w₁ ≤ dedekindTensorOf E F w₂ ↔ w₁ ≤ w₂ := by
  rw [dedekindTensorOf_apply, dedekindTensorOf_apply]
  exact DedekindCompletion.of_le_iff

/-- `dedekindTensorOf E F` is a regular Riesz homomorphism. -/
theorem dedekindTensorOf_isRegularHom : IsRegularHom (dedekindTensorOf E F) := by
  rw [coe_dedekindTensorOf]
  exact DedekindCompletion.of_isRegularHom

/-- `dedekindTensorOf E F` is order continuous. -/
theorem isOrderContinuous_dedekindTensorOf : IsOrderContinuous (dedekindTensorOf E F) :=
  IsRegularHom.isOrderContinuous (dedekindTensorOf_isRegularHom (E := E) (F := F))

/-- `dedekindTensorOf E F` majorizes `DedekindTensor E F`. -/
theorem exists_dedekindTensorOf_ge (u : DedekindTensor E F) :
    ∃ w : FremlinTensor E F, u ≤ dedekindTensorOf E F w := by
  obtain ⟨w, hw⟩ := DedekindCompletion.exists_of_ge (E := FremlinTensor E F) u
  exact ⟨w, by rw [dedekindTensorOf_apply]; exact hw⟩

/-- Every element of `DedekindTensor E F` is bounded below by an element in the image of
`dedekindTensorOf E F`. -/
theorem exists_dedekindTensorOf_le (u : DedekindTensor E F) :
    ∃ w : FremlinTensor E F, dedekindTensorOf E F w ≤ u := by
  obtain ⟨w, hw⟩ := DedekindCompletion.exists_of_le (E := FremlinTensor E F) u
  exact ⟨w, by rw [dedekindTensorOf_apply]; exact hw⟩

/-- Every nonnegative element of `DedekindTensor E F` is bounded above by `dedekindTensorOf E F w`
for some `w ≥ 0` in `FremlinTensor E F`. -/
theorem exists_nonneg_dedekindTensorOf_ge {u : DedekindTensor E F} (hu : 0 ≤ u) :
    ∃ w : FremlinTensor E F, 0 ≤ w ∧ u ≤ dedekindTensorOf E F w := by
  obtain ⟨w, hw0, hw⟩ := DedekindCompletion.exists_nonneg_of_ge (E := FremlinTensor E F) hu
  exact ⟨w, hw0, by rw [dedekindTensorOf_apply]; exact hw⟩

/-- The range of `dedekindTensorOf E F` is order dense in `DedekindTensor E F`. -/
theorem isOrderDense_range_dedekindTensorOf :
    IsOrderDense (RieszSubspace.range (dedekindTensorOf E F)).toSubmodule := by
  rw [RieszSubspace.range_toSubmodule, toLinearMap_dedekindTensorOf]
  exact DedekindCompletion.isOrderDense_range_of

/-- `dedekindTensorOf E F` preserves and reflects all nonempty `IsLUB` relations. -/
theorem dedekindTensorOf_isLUB_iff {S : Set (FremlinTensor E F)} {a : FremlinTensor E F}
    (hne : S.Nonempty) :
    IsLUB (dedekindTensorOf E F '' S) (dedekindTensorOf E F a) ↔ IsLUB S a := by
  rw [coe_dedekindTensorOf]
  exact DedekindCompletion.of_isLUB_iff hne

/-- `dedekindTensorOf E F` preserves and reflects all nonempty `IsGLB` relations. -/
theorem dedekindTensorOf_isGLB_iff {S : Set (FremlinTensor E F)} {a : FremlinTensor E F}
    (hne : S.Nonempty) :
    IsGLB (dedekindTensorOf E F '' S) (dedekindTensorOf E F a) ↔ IsGLB S a := by
  rw [coe_dedekindTensorOf]
  exact DedekindCompletion.of_isGLB_iff hne

/-- Downward infimum convergence to `0` in `FremlinTensor E F` is equivalent to downward infimum
convergence to `0` under `dedekindTensorOf E F`. -/
theorem tendstoDown_dedekindTensorOf_iff {ι : Type*} [Preorder ι] [Nonempty ι]
    {q : ι → FremlinTensor E F} :
    TendstoDown (dedekindTensorOf E F ∘ q) 0 ↔ TendstoDown q 0 := by
  rw [coe_dedekindTensorOf]
  exact DedekindCompletion.tendstoDown_of_iff

/-- Order convergence in `FremlinTensor E F` is equivalent to order convergence under
`dedekindTensorOf E F`. -/
theorem orderTendsto_dedekindTensorOf_iff {Γ : Type*} [Preorder Γ]
    {x : Γ → FremlinTensor E F} {a : FremlinTensor E F} :
    OrderTendsto (dedekindTensorOf E F ∘ x) (dedekindTensorOf E F a) ↔ OrderTendsto x a := by
  rw [coe_dedekindTensorOf]
  exact orderTendsto_dedekindCompletion_of_iff

/-- Every nonnegative `u : DedekindTensor E F` is the least upper bound of nonnegative
`dedekindTensorOf E F w ≤ u`. -/
theorem isLUB_dedekindTensorOf_nonneg_le {u : DedekindTensor E F} (hu : 0 ≤ u) :
    IsLUB {z : DedekindTensor E F |
      ∃ w : FremlinTensor E F, 0 ≤ w ∧ z = dedekindTensorOf E F w ∧ z ≤ u} u := by
  have heq : {z : DedekindTensor E F |
      ∃ w : FremlinTensor E F, 0 ≤ w ∧ z = dedekindTensorOf E F w ∧ z ≤ u} =
      {z : DedekindTensor E F |
        z ∈ (RieszSubspace.range (dedekindTensorOf E F)).toSubmodule ∧ 0 ≤ z ∧ z ≤ u} := by
    ext z
    simp only [Set.mem_ofPred_eq, RieszSubspace.mem_toSubmodule, RieszSubspace.mem_range]
    constructor
    · rintro ⟨w, hw0, rfl, hwu⟩
      refine ⟨⟨w, rfl⟩, ?_, hwu⟩
      rw [← map_zero (dedekindTensorOf E F)]
      exact (dedekindTensorOf_le_iff).mpr hw0
    · rintro ⟨⟨w, rfl⟩, hz0, hzu⟩
      refine ⟨w, ?_, rfl, hzu⟩
      rw [← map_zero (dedekindTensorOf E F)] at hz0
      exact (dedekindTensorOf_le_iff).mp hz0
  rw [heq]
  exact isOrderDense_iff_isLUB_setOf_le.mp isOrderDense_range_dedekindTensorOf u hu

end DedekindTensorEmbeddingAPI

section DedekindTensorBimorphismAPI

variable (E : Type u) (F : Type v)
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]

/-- `dedekindTensorBilin E F` is a Riesz bimorphism. -/
theorem isRieszBimorphism_dedekindTensorBilin :
    (dedekindTensorBilin E F).IsRieszBimorphism :=
  (isRieszBimorphism_fremlinTensorBilin E F).comp_rieszHom (dedekindTensorOf E F)

/-- `dedekindTensorBilin E F` is bi-injective. -/
theorem isBiInjective_dedekindTensorBilin :
    (dedekindTensorBilin E F).IsBiInjective :=
  (isBiInjective_fremlinTensorBilin E F).comp_rieszHom dedekindTensorOf_injective

end DedekindTensorBimorphismAPI

namespace DedekindTensor

section Extension

variable {E : Type u} {F : Type v} {G : Type*}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]

/-- Canonical order-continuous Riesz extension `DedekindTensor E F → G` of any order-continuous
`T : RieszHom ℝ (FremlinTensor E F) G` into a Dedekind complete real vector lattice `G`. -/
noncomputable def rieszHomExt
    [AddCommGroup G] [ConditionallyCompleteLattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G]
    (T : RieszHom ℝ (FremlinTensor E F) G) (hT : IsOrderContinuous T) :
    RieszHom ℝ (DedekindTensor E F) G :=
  DedekindCompletion.rieszHomExt T hT

/-- `DedekindTensor.rieszHomExt T hT` extends `T` along `dedekindTensorOf E F`. -/
@[simp, grind =]
theorem rieszHomExt_of
    [AddCommGroup G] [ConditionallyCompleteLattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G]
    (T : RieszHom ℝ (FremlinTensor E F) G) (hT : IsOrderContinuous T)
    (w : FremlinTensor E F) :
    rieszHomExt T hT (dedekindTensorOf E F w) = T w := by
  rw [dedekindTensorOf_apply]
  exact DedekindCompletion.rieszHomExt_of T hT w

/-- `DedekindTensor.rieszHomExt T hT` is order continuous. -/
theorem isOrderContinuous_rieszHomExt
    [AddCommGroup G] [ConditionallyCompleteLattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G]
    (T : RieszHom ℝ (FremlinTensor E F) G) (hT : IsOrderContinuous T) :
    IsOrderContinuous (rieszHomExt T hT) :=
  DedekindCompletion.isOrderContinuous_rieszHomExt T hT

/-- `DedekindTensor.rieszHomExt T hT` is regular (`IsRegularHom`). -/
theorem isRegularHom_rieszHomExt
    [AddCommGroup G] [ConditionallyCompleteLattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G]
    (T : RieszHom ℝ (FremlinTensor E F) G) (hT : IsOrderContinuous T) :
    IsRegularHom (rieszHomExt T hT) :=
  DedekindCompletion.isRegularHom_rieszHomExt T hT

/-- Injectivity of `DedekindTensor.rieszHomExt T hT` whenever `T` is injective. -/
theorem rieszHomExt_injective
    [AddCommGroup G] [ConditionallyCompleteLattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G]
    (T : RieszHom ℝ (FremlinTensor E F) G) (hT : IsOrderContinuous T)
    (hinj : Function.Injective T) :
    Function.Injective (rieszHomExt T hT) :=
  DedekindCompletion.rieszHomExt_injective T hT hinj

/-- Uniqueness of order-continuous maps `DedekindTensor E F → G` agreeing on the image of
`dedekindTensorOf E F`. -/
theorem eq_of_isOrderContinuous_of_comp_of_eq
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {S₁ S₂ : DedekindTensor E F → G}
    (hS₁ : IsOrderContinuous S₁) (hS₂ : IsOrderContinuous S₂)
    (heq : ∀ w : FremlinTensor E F,
      S₁ (dedekindTensorOf E F w) = S₂ (dedekindTensorOf E F w)) :
    S₁ = S₂ := by
  refine VectorLattice.eq_of_isOrderContinuous_of_comp_of_eq hS₁ hS₂ fun w ↦ ?_
  rw [← dedekindTensorOf_apply]
  exact heq w

/-- Uniqueness of `DedekindTensor.rieszHomExt T hT` among order-continuous
`RieszHom ℝ (DedekindTensor E F) G` maps extending `T`. -/
theorem eq_rieszHomExt_of_comp_of_eq
    [AddCommGroup G] [ConditionallyCompleteLattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G]
    (T : RieszHom ℝ (FremlinTensor E F) G) (hT : IsOrderContinuous T)
    {S : RieszHom ℝ (DedekindTensor E F) G} (hS : IsOrderContinuous S)
    (hcomp : ∀ w : FremlinTensor E F, S (dedekindTensorOf E F w) = T w) :
    S = rieszHomExt T hT := by
  refine DedekindCompletion.eq_rieszHomExt_of_comp_of_eq T hT hS fun w ↦ ?_
  rw [← dedekindTensorOf_apply]
  exact hcomp w

end Extension

end DedekindTensor

/-! ### Section 3: Structural Properties (`D3`, `D4`, `OD`, `B`, Scalar Equiv, Subspace) -/

section StructuralProperties

variable {E : Type u} {F : Type v}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]

/-- **Algebraic tensor injectivity (D3)**: `dedekindTensorAlgebraicMap E F` is injective. -/
theorem dedekindTensorAlgebraicMap_injective :
    Function.Injective (dedekindTensorAlgebraicMap E F) := by
  rw [dedekindTensorAlgebraicMap_eq_comp]
  exact dedekindTensorOf_injective.comp fremlinTensorAlgebraicMap_injective

/-- The range of `dedekindTensorAlgebraicMap E F` is contained in the range of
`dedekindTensorOf E F`. -/
theorem range_dedekindTensorAlgebraicMap_le_range_dedekindTensorOf :
    LinearMap.range (dedekindTensorAlgebraicMap E F) ≤
      (RieszSubspace.range (dedekindTensorOf E F)).toSubmodule := by
  rintro _ ⟨t, rfl⟩
  rw [dedekindTensorAlgebraicMap_eq_comp]
  exact RieszSubspace.mem_range_self _ _

/-- The Riesz subspace of `DedekindTensor E F` generated by the algebraic tensor product coincides
with `RieszSubspace.range (dedekindTensorOf E F)`. -/
theorem rieszSpan_range_dedekindTensorAlgebraicMap_eq_range_dedekindTensorOf :
    RieszSubspace.span (Set.range (dedekindTensorAlgebraicMap E F)) =
      RieszSubspace.range (dedekindTensorOf E F) := by
  have himg : Set.range (dedekindTensorAlgebraicMap E F) =
      dedekindTensorOf E F '' Set.range (fremlinTensorAlgebraicMap E F) := by
    rw [dedekindTensorAlgebraicMap_eq_comp]
    ext z
    simp [Set.mem_range]
  rw [himg, ← RieszSubspace.map_span, span_range_fremlinTensorAlgebraicMap_eq_top,
    RieszSubspace.range_eq_map]

/-- **Dedekind-complete generation (D4)**: any Dedekind complete Riesz subspace `S` of
`DedekindTensor E F` containing the range of `dedekindTensorAlgebraicMap E F` equals `⊤`. -/
theorem eq_top_of_isDedekindComplete_rieszSubspace_le
    {S : RieszSubspace (DedekindTensor E F)}
    (hAlg : LinearMap.range (dedekindTensorAlgebraicMap E F) ≤ S.toSubmodule)
    (hD : IsDedekindComplete S) :
    S = ⊤ := by
  have hOf_le : RieszSubspace.range (dedekindTensorOf E F) ≤ S := by
    rw [← rieszSpan_range_dedekindTensorAlgebraicMap_eq_range_dedekindTensorOf]
    exact RieszSubspace.span_le.mpr hAlg
  have hdense : IsOrderDense S.toSubmodule := by
    intro u hu
    obtain ⟨y, hy, hy0, hyu⟩ := isOrderDense_range_dedekindTensorOf hu
    exact ⟨y, hOf_le hy, hy0, hyu⟩
  have hvec : IsVectorSublattice S.toSubmodule := ⟨fun _ _ hx hy ↦ S.sup_mem hx hy⟩
  have hreg : IsRegularVectorSublattice S.toSubmodule := hdense.isRegularVectorSublattice
  refine eq_top_iff.mpr fun u _ ↦ ?_
  let A : Set S := {s : S | (s : DedekindTensor E F) ≤ u}
  obtain ⟨w₀, hw₀⟩ := exists_dedekindTensorOf_le u
  have hw₀_mem : dedekindTensorOf E F w₀ ∈ S := hOf_le (RieszSubspace.mem_range_self _ w₀)
  have hAne : A.Nonempty := ⟨⟨dedekindTensorOf E F w₀, hw₀_mem⟩, hw₀⟩
  obtain ⟨w₁, hw₁⟩ := exists_dedekindTensorOf_ge u
  have hw₁_mem : dedekindTensorOf E F w₁ ∈ S := hOf_le (RieszSubspace.mem_range_self _ w₁)
  have hAbdd : BddAbove A :=
    ⟨⟨dedekindTensorOf E F w₁, hw₁_mem⟩, fun s hs ↦ Subtype.coe_le_coe.mp (hs.trans hw₁)⟩
  obtain ⟨s₀, hs₀⟩ := hD.exists_isLUB hAne hAbdd
  have hs₀_lub : IsLUB ((Subtype.val : S → DedekindTensor E F) '' A) s₀.1 :=
    hreg.isLUB hAne hs₀
  have hs₀_le : s₀.1 ≤ u := hs₀_lub.2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact hs
  have hu_le : u ≤ s₀.1 := by
    have hnonneg : 0 ≤ u - dedekindTensorOf E F w₀ := sub_nonneg.mpr hw₀
    have hlub := isLUB_dedekindTensorOf_nonneg_le hnonneg
    have hdiff_le : u - dedekindTensorOf E F w₀ ≤ s₀.1 - dedekindTensorOf E F w₀ := by
      refine hlub.2 ?_
      rintro _ ⟨w, _, rfl, hle⟩
      refine le_sub_iff_add_le.mpr (hs₀_lub.1 ?_)
      have hsum_mem : dedekindTensorOf E F w + dedekindTensorOf E F w₀ ∈ S :=
        S.add_mem (hOf_le (RieszSubspace.mem_range_self _ w)) hw₀_mem
      refine ⟨⟨dedekindTensorOf E F w + dedekindTensorOf E F w₀, hsum_mem⟩,
        le_sub_iff_add_le.mp hle, rfl⟩
    exact sub_le_sub_iff_right (dedekindTensorOf E F w₀) |>.mp hdiff_le
  have hsu : s₀.1 = u := le_antisymm hs₀_le hu_le
  exact hsu ▸ s₀.2

/-- **Supremum-closed generation**: any `sSup`-closed Riesz subspace `S` of `DedekindTensor E F`
containing the range of `dedekindTensorAlgebraicMap E F` equals `⊤`. -/
theorem eq_top_of_sSup_closed_rieszSubspace_le
    {S : RieszSubspace (DedekindTensor E F)}
    (hAlg : LinearMap.range (dedekindTensorAlgebraicMap E F) ≤ S.toSubmodule)
    (hsSup : ∀ A : Set (DedekindTensor E F), A.Nonempty → A ⊆ S → BddAbove A → sSup A ∈ S) :
    S = ⊤ := by
  have hD : IsDedekindComplete S := by
    refine ⟨fun A hAne ⟨b, hb⟩ ↦ ?_⟩
    let A' : Set (DedekindTensor E F) := Subtype.val '' A
    have hA'ne : A'.Nonempty := hAne.image Subtype.val
    have hA'sub : A' ⊆ (S : Set (DedekindTensor E F)) := by
      rintro _ ⟨s, _, rfl⟩
      exact s.2
    have hA'bdd : BddAbove A' := ⟨b.1, by rintro _ ⟨s, hs, rfl⟩; exact hb hs⟩
    have hlub := isLUB_csSup hA'ne hA'bdd
    refine ⟨⟨sSup A', hsSup A' hA'ne hA'sub hA'bdd⟩,
      fun s hs ↦ Subtype.coe_le_coe.mp (hlub.1 ⟨s, hs, rfl⟩),
      fun c hc ↦ Subtype.coe_le_coe.mp (hlub.2 ?_)⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Subtype.coe_le_coe.mpr (hc hs)
  exact eq_top_of_isDedekindComplete_rieszSubspace_le hAlg hD

/-- **Order-ideal density (OD)**: every strictly positive `h : DedekindTensor E F` dominates a
strictly positive pure tensor `dedekindTensorBilin E F x y` with `0 ≤ x` and `0 ≤ y`. -/
theorem exists_pure_pos_le_of_pos_dedekindTensor {h : DedekindTensor E F} (hh : 0 < h) :
    ∃ (x : E) (y : F), 0 ≤ x ∧ 0 ≤ y ∧
      0 < dedekindTensorBilin E F x y ∧ dedekindTensorBilin E F x y ≤ h := by
  obtain ⟨z, ⟨w, rfl⟩, hz0, hzh⟩ := isOrderDense_range_dedekindTensorOf hh
  have hw0 : 0 < w := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [← map_zero (dedekindTensorOf E F)] at hz0
      exact dedekindTensorOf_le_iff.mp hz0.le
    · intro h0
      rw [← h0, map_zero] at hz0
      exact hz0.false
  obtain ⟨x, y, hx0, hy0, hxy_pos, hxy_le⟩ := exists_pure_pos_le_of_pos_fremlinTensor hw0
  refine ⟨x, y, hx0, hy0, ?_, ?_⟩
  · rw [dedekindTensorBilin_apply]
    refine lt_of_le_of_ne ?_ ?_
    · rw [← map_zero (dedekindTensorOf E F)]
      exact dedekindTensorOf_le_iff.mpr hxy_pos.le
    · intro h0
      exact hxy_pos.ne' (dedekindTensorOf_injective (h0.symm.trans (map_zero _).symm))
  · rw [dedekindTensorBilin_apply]
    exact (dedekindTensorOf_le_iff.mpr hxy_le).trans hzh

/-- **Cofinal domination (B)**: every element `h : DedekindTensor E F` satisfies
`|h| ≤ dedekindTensorBilin E F x y` for some `0 ≤ x : E` and `0 ≤ y : F`. -/
theorem exists_abs_le_pure_dedekindTensor (h : DedekindTensor E F) :
    ∃ (x : E) (y : F), 0 ≤ x ∧ 0 ≤ y ∧ |h| ≤ dedekindTensorBilin E F x y := by
  obtain ⟨w, hw⟩ := exists_dedekindTensorOf_ge |h|
  obtain ⟨x, y, hx0, hy0, hxy⟩ := exists_abs_le_pure_fremlinTensor w
  refine ⟨x, y, hx0, hy0, hw.trans ?_⟩
  rw [dedekindTensorBilin_apply]
  exact dedekindTensorOf_le_iff.mpr ((le_abs_self w).trans hxy)

/-- **Supremum density of positive pure tensors**: every strictly positive `h` in
`DedekindTensor E F` is the least upper bound of
`{z | ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ z = dedekindTensorBilin E F x y ∧ z ≤ h}`. -/
theorem isLUB_pure_nonneg_le_dedekindTensor {h : DedekindTensor E F} (hh : 0 < h) :
    IsLUB {z : DedekindTensor E F |
      ∃ (x : E) (y : F), 0 ≤ x ∧ 0 ≤ y ∧ z = dedekindTensorBilin E F x y ∧ z ≤ h} h := by
  let P : Set (DedekindTensor E F) :=
    {z : DedekindTensor E F |
      ∃ (x : E) (y : F), 0 ≤ x ∧ 0 ≤ y ∧ z = dedekindTensorBilin E F x y ∧ z ≤ h}
  refine ⟨by rintro _ ⟨_, _, _, _, rfl, hzh⟩; exact hzh, fun d hd ↦ ?_⟩
  refine (isLUB_dedekindTensorOf_nonneg_le hh.le).2 ?_
  rintro _ ⟨w, hw0, rfl, hwh⟩
  rcases eq_or_ne w 0 with rfl | hwne
  · rw [map_zero]
    exact hd ⟨0, 0, le_rfl, le_rfl, (map_zero (dedekindTensorBilin E F 0)).symm, hh.le⟩
  · have hlub_w := isLUB_pure_nonneg_le hw0 hwne
    have hne_w : {v : FremlinTensor E F |
        ∃ (a : E) (b : F), 0 ≤ a ∧ 0 ≤ b ∧ v = fremlinTensorBilin E F a b ∧ v ≤ w}.Nonempty :=
      ⟨0, 0, 0, le_rfl, le_rfl, (map_zero (fremlinTensorBilin E F 0)).symm, hw0⟩
    have hlub_img := dedekindTensorOf_isRegularHom hne_w hlub_w
    refine hlub_img.2 ?_
    rintro _ ⟨_, ⟨a, b, ha0, hb0, rfl, hvw⟩, rfl⟩
    rw [← dedekindTensorBilin_apply]
    exact hd ⟨a, b, ha0, hb0, rfl, (dedekindTensorOf_le_iff.mpr hvw).trans hwh⟩

end StructuralProperties

section ScalarEquiv

variable (E : Type u)
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- Canonical Riesz isomorphism `DedekindTensor E ℝ ≃ DedekindCompletion E`. -/
noncomputable def dedekindTensorRealEquiv :
    RieszEquiv ℝ (DedekindTensor E ℝ) (DedekindCompletion E) :=
  DedekindCompletion.rieszEquiv (fremlinTensorRealEquiv E)

/-- `dedekindTensorRealEquiv E` agrees with `DedekindCompletion.of ∘ fremlinTensorRealEquiv E`
along `dedekindTensorOf E ℝ`. -/
theorem dedekindTensorRealEquiv_of (w : FremlinTensor E ℝ) :
    dedekindTensorRealEquiv E (dedekindTensorOf E ℝ w) =
      DedekindCompletion.of (fremlinTensorRealEquiv E w) := by
  change DedekindCompletion.rieszEquiv (fremlinTensorRealEquiv E)
    (dedekindTensorOf E ℝ w) = DedekindCompletion.of (fremlinTensorRealEquiv E w)
  rw [dedekindTensorOf_apply]
  exact DedekindCompletion.rieszEquiv_of (fremlinTensorRealEquiv E) w

/-- `dedekindTensorRealEquiv E` sends every pure tensor `dedekindTensorBilin E ℝ x r` to
`r • DedekindCompletion.of x`. -/
@[simp, grind =]
theorem dedekindTensorRealEquiv_bilin (x : E) (r : ℝ) :
    dedekindTensorRealEquiv E (dedekindTensorBilin E ℝ x r) = r • DedekindCompletion.of x := by
  rw [dedekindTensorBilin_apply, dedekindTensorRealEquiv_of, fremlinTensorRealEquiv_bilin,
    map_smul]

/-- The inverse of `dedekindTensorRealEquiv E` sends `DedekindCompletion.of x` to
`dedekindTensorBilin E ℝ x 1`. -/
theorem dedekindTensorRealEquiv_symm_of (x : E) :
    (dedekindTensorRealEquiv E).symm (DedekindCompletion.of x) = dedekindTensorBilin E ℝ x 1 := by
  apply EquivLike.injective (dedekindTensorRealEquiv E)
  rw [RieszEquiv.apply_symm_apply, dedekindTensorRealEquiv_bilin, one_smul]

end ScalarEquiv

section SubspaceExtension

variable {E : Type u} {F : Type v}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F] [IsArchimedeanLatticeGroup F]

/-- Canonical order-continuous Riesz embedding `DedekindTensor E₀ F₀ → DedekindTensor E F`
induced by Riesz subspaces `E₀ ≤ E` and `F₀ ≤ F` whenever `fremlinTensorSubspaceMap E₀ F₀`
is regular. -/
noncomputable def dedekindTensorSubspaceHom
    {E₀ : RieszSubspace E} {F₀ : RieszSubspace F}
    (hreg : IsRegularHom (fremlinTensorSubspaceMap E₀ F₀)) :
    RieszHom ℝ (DedekindTensor E₀ F₀) (DedekindTensor E F) :=
  DedekindTensor.rieszHomExt
    ((dedekindTensorOf E F).comp (fremlinTensorSubspaceMap E₀ F₀))
    (IsRegularHom.isOrderContinuous
      (IsRegularHom.comp (g := dedekindTensorOf E F) (f := fremlinTensorSubspaceMap E₀ F₀)
        (dedekindTensorOf_isRegularHom (E := E) (F := F)) hreg))

/-- On embedded Fremlin elements, `dedekindTensorSubspaceHom hreg` evaluates via
`fremlinTensorSubspaceMap E₀ F₀`. -/
theorem dedekindTensorSubspaceHom_of
    {E₀ : RieszSubspace E} {F₀ : RieszSubspace F}
    (hreg : IsRegularHom (fremlinTensorSubspaceMap E₀ F₀))
    (w : FremlinTensor E₀ F₀) :
    dedekindTensorSubspaceHom hreg (dedekindTensorOf E₀ F₀ w) =
      dedekindTensorOf E F (fremlinTensorSubspaceMap E₀ F₀ w) :=
  DedekindTensor.rieszHomExt_of _ _ w

/-- `dedekindTensorSubspaceHom hreg` is injective. -/
theorem dedekindTensorSubspaceHom_injective
    {E₀ : RieszSubspace E} {F₀ : RieszSubspace F}
    (hreg : IsRegularHom (fremlinTensorSubspaceMap E₀ F₀)) :
    Function.Injective (dedekindTensorSubspaceHom hreg) :=
  DedekindTensor.rieszHomExt_injective _ _
    (dedekindTensorOf_injective.comp (fremlinTensorSubspaceMap_injective E₀ F₀))

/-- `dedekindTensorSubspaceHom hreg` sends `dedekindTensorBilin E₀ F₀ x y` to
`dedekindTensorBilin E F x y`. -/
@[simp, grind =]
theorem dedekindTensorSubspaceHom_bilin
    {E₀ : RieszSubspace E} {F₀ : RieszSubspace F}
    (hreg : IsRegularHom (fremlinTensorSubspaceMap E₀ F₀))
    (x : E₀) (y : F₀) :
    dedekindTensorSubspaceHom hreg (dedekindTensorBilin E₀ F₀ x y) =
      dedekindTensorBilin E F x y := by
  rw [dedekindTensorBilin_apply, dedekindTensorSubspaceHom_of, fremlinTensorSubspaceMap_bilin,
    ← dedekindTensorBilin_apply]

/-- `dedekindTensorSubspaceHom hreg` is order continuous. -/
theorem dedekindTensorSubspaceHom_isOrderContinuous
    {E₀ : RieszSubspace E} {F₀ : RieszSubspace F}
    (hreg : IsRegularHom (fremlinTensorSubspaceMap E₀ F₀)) :
    IsOrderContinuous (dedekindTensorSubspaceHom hreg) :=
  DedekindTensor.isOrderContinuous_rieszHomExt _ _

/-- `dedekindTensorSubspaceHom hreg` is regular (`IsRegularHom`). -/
theorem dedekindTensorSubspaceHom_isRegularHom
    {E₀ : RieszSubspace E} {F₀ : RieszSubspace F}
    (hreg : IsRegularHom (fremlinTensorSubspaceMap E₀ F₀)) :
    IsRegularHom (dedekindTensorSubspaceHom hreg) :=
  DedekindTensor.isRegularHom_rieszHomExt _ _

/-- `dedekindTensorSubspaceHom hreg` preserves and reflects order. -/
theorem dedekindTensorSubspaceHom_le_iff
    {E₀ : RieszSubspace E} {F₀ : RieszSubspace F}
    (hreg : IsRegularHom (fremlinTensorSubspaceMap E₀ F₀))
    {A B : DedekindTensor E₀ F₀} :
    A ≤ B ↔ dedekindTensorSubspaceHom hreg A ≤ dedekindTensorSubspaceHom hreg B := by
  have hlat : PaperLib.VectorLattice.IsLatticeHom (dedekindTensorSubspaceHom hreg).toLinearMap :=
    (dedekindTensorSubspaceHom hreg).map_sup'
  exact (hlat.le_iff_of_injective (dedekindTensorSubspaceHom_injective hreg)).symm

end SubspaceExtension

/-! ### Section 4: Joint Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- **Nontriviality and non-vacuity witness**: `DedekindTensor (ℝ × ℝ) (ℝ × ℝ)` is nontrivial
and `dedekindTensorBilin (ℝ × ℝ) (ℝ × ℝ) (1, 0) (0, 1) ≠ 0`. -/
theorem nontrivial_dedekindTensor_realProd :
    Nontrivial (DedekindTensor (ℝ × ℝ) (ℝ × ℝ)) ∧
      dedekindTensorBilin (ℝ × ℝ) (ℝ × ℝ) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
  have hne :
      dedekindTensorBilin (ℝ × ℝ) (ℝ × ℝ) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
    intro h
    rw [dedekindTensorBilin_apply] at h
    exact nontrivial_fremlinTensor_realProd.2
      (dedekindTensorOf_injective (h.trans (map_zero (dedekindTensorOf _ _)).symm))
  exact ⟨⟨dedekindTensorBilin (ℝ × ℝ) (ℝ × ℝ) (1, 0) (0, 1), 0, hne⟩, hne⟩

end Witnesses

end VectorLattice
