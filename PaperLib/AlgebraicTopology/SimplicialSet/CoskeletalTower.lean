module

public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.SingleObj
public import TauCeti.AlgebraicTopology.SimplicialSet.PiZero

import PaperLib.AlgebraicTopology.SimplicialSet.MinimalKan
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Coskeletal Postnikov Towers of Simplicial Sets and Kan Complexes

This module develops the coskeletal tower `{(cosk k).obj X}_{k ∈ ℕ}` of simplicial objects and
simplicial sets, proving that every coskeleton of a Kan complex remains a Kan complex, realizes the
exact Postnikov homotopy truncation in all dimensions, and satisfies a sharp sphere-filling
criterion characterizing when `(coskAdj k).unit.app X : X ⟶ (cosk k).obj X` is a Kan fibration.

## Main declarations

* `CategoryTheory.SimplicialObject.coskTransition`, `coskTransition_def`,
  `coskAdj_unit_coskTransition`, `coskTransition_refl`, `coskTransition_comp`,
  `isIso_truncation_map_coskAdj_unit`, `isIso_coskAdj_unit_app_of_le`,
  `isIso_coskTransition_app_of_le`: coskeletal tower transitions on `SimplicialObject C`, cocycle
  identities, and degreewise invertibility in dimensions `d ≤ k`.
* `SSet.instIsIsoCoskAdjUnitAppOfIsCoskeletal`, `SSet.instIsCoskeletalCoskObj`,
  `SSet.bijective_coskAdj_unit_app_of_le`, `SSet.coskUnitAppEquivOfLE`, `SSet.coskTransition`,
  `SSet.bijective_coskTransition_app_of_le`, `SSet.isIso_truncation_map_boundary_ι`,
  `SSet.existsUnique_boundary_extension_of_isCoskeletal`, `SSet.coskHomStdSimplexEquivBoundaryHom`,
  `SSet.π₀CoskSuccEquiv`, `SSet.bijective_mapπ₀_coskAdj_unit`,
  `SSet.instSubsingletonPiZeroOfIsCoskeletalZero`: `k`-coskeletality, low-dimensional bijections,
  boundary representation `(Δ[k + 1] ⟶ (cosk k).obj X) ≃ (∂Δ[k + 1] ⟶ X)`, and `π₀` behavior.
* `SSet.instKanComplexCoskObj`, `SSet.KanComplex.bijective_π_mapHom_coskAdj_unit`,
  `SSet.KanComplex.πCoskUnitMulEquiv`, `SSet.KanComplex.bijective_π_zero_map_coskAdj_unit`,
  `SSet.KanComplex.πZeroCoskUnitEquiv`, `SSet.subsingleton_π_of_isCoskeletal`,
  `SSet.uniquePiOfIsCoskeletal`, `SSet.KanComplex.πCoskSuccPostnikovMulEquiv`,
  `SSet.subsingleton_π_cosk_succ_of_lt`: Kan permanence and Postnikov homotopy truncation.
* `SSet.fibration_coskAdj_unit_iff`, `SSet.fibration_coskAdj_unit_iff_forall_boundary_extension`,
  `SSet.subsingleton_π_of_fibration_coskAdj_unit`, `SSet.instIsIsoCoskAdjTwoUnitNerveSingleObjInt`,
  `SSet.fibration_coskAdj_two_unit_nerve_singleObj_int`,
  `SSet.πOneCoskTwoNerveSingleObjIntMulEquiv`, `SSet.instNontrivialPiOneNerveSingleObjInt`,
  `SSet.instNontrivialPiOneCoskTwoNerveSingleObjInt`,
  `SSet.subsingleton_π_one_cosk_one_nerve_singleObj_int`,
  `SSet.not_fibration_coskAdj_one_unit_nerve_singleObj_int`: Kan fibration criterion for coskeleton
  units and sharpness witnesses on `nerve (SingleObj (Multiplicative ℤ))`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

section TwoStage

variable {k m : ℕ} (hkm : k ≤ m)
  [∀ (F : (SimplexCategory.Truncated k)ᵒᵖ ⥤ C),
    (SimplexCategory.Truncated.inclusion k).op.HasRightKanExtension F]
  [∀ (F : (SimplexCategory.Truncated m)ᵒᵖ ⥤ C),
    (SimplexCategory.Truncated.inclusion m).op.HasRightKanExtension F]

/-- For stages `k ≤ m` in `ℕ`, the coskeletal transition natural transformation `cosk m ⟶ cosk k`
on `SimplicialObject C` (when right Kan extensions along the truncated inclusions exist), defined
at each `X` as the transpose across `coskAdj k` of the further truncation
`(Truncated.trunc C m k hkm).map ((coskAdj m).counit.app ((truncation m).obj X))`. -/
noncomputable def coskTransition : cosk (C := C) m ⟶ cosk (C := C) k where
  app X := ((coskAdj (C := C) k).homEquiv ((cosk (C := C) m).obj X) ((truncation k).obj X))
    ((truncationCompTrunc hkm).inv.app ((cosk (C := C) m).obj X) ≫
      (Truncated.trunc C m k hkm).map ((coskAdj (C := C) m).counit.app ((truncation m).obj X)) ≫
      (truncationCompTrunc hkm).hom.app X)
  naturality _ _ f := by
    change (cosk m).map f ≫ ((coskAdj k).homEquiv _ _) _ =
      ((coskAdj k).homEquiv _ _) _ ≫ (Truncated.cosk k).map ((truncation k).map f)
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
    congr 1; ext d; dsimp [truncation, Truncated.trunc, truncationCompTrunc]
    rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    exact congr_app ((coskAdj m).counit.naturality ((truncation m).map f))
      ((SimplexCategory.Truncated.incl k m hkm).op.obj d)

/-- Componentwise unfolding of `coskTransition` via `coskAdj k` and `(coskAdj m).counit`. -/
theorem coskTransition_def (X : SimplicialObject C) :
    (coskTransition (C := C) hkm).app X =
      ((coskAdj (C := C) k).homEquiv ((cosk (C := C) m).obj X) ((truncation k).obj X))
        ((truncationCompTrunc hkm).inv.app ((cosk (C := C) m).obj X) ≫
          (Truncated.trunc C m k hkm).map
            ((coskAdj (C := C) m).counit.app ((truncation m).obj X)) ≫
          (truncationCompTrunc hkm).hom.app X) := rfl

/-- Precomposing `(coskTransition hkm).app X` with `(coskAdj m).unit.app X` recovers
`(coskAdj k).unit.app X`. -/
@[reassoc (attr := simp)]
theorem coskAdj_unit_coskTransition (X : SimplicialObject C) :
    (coskAdj (C := C) m).unit.app X ≫ (coskTransition (C := C) hkm).app X =
      (coskAdj (C := C) k).unit.app X := by
  apply ((coskAdj k).homEquiv X ((truncation k).obj X)).symm.injective
  rw [coskTransition_def, Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    Adjunction.homEquiv_counit, Adjunction.left_triangle_components]
  ext d; dsimp [truncation, Truncated.trunc, truncationCompTrunc]
  rw [Category.id_comp, Category.comp_id]
  exact congr_app ((coskAdj m).left_triangle_components X)
    ((SimplexCategory.Truncated.incl k m hkm).op.obj d)

end TwoStage

section OneStage

variable (k : ℕ) [∀ (F : (SimplexCategory.Truncated k)ᵒᵖ ⥤ C),
  (SimplexCategory.Truncated.inclusion k).op.HasRightKanExtension F]

/-- At `m = k`, the coskeletal transition transformation is the identity on `cosk k`. -/
@[simp]
theorem coskTransition_refl :
    coskTransition (C := C) (le_rfl : k ≤ k) = 𝟙 (cosk (C := C) k) := by
  ext X : 2
  apply ((coskAdj k).homEquiv ((cosk k).obj X) ((truncation k).obj X)).symm.injective
  rw [coskTransition_def, Equiv.symm_apply_apply, NatTrans.id_app, Adjunction.homEquiv_counit,
    Functor.map_id, Category.id_comp]
  ext d; dsimp [truncation, Truncated.trunc, truncationCompTrunc]
  rw [Category.id_comp, Category.comp_id]; rfl

end OneStage

section ThreeStage

variable {k m ℓ : ℕ} (hkm : k ≤ m) (hmℓ : m ≤ ℓ)
  [∀ (F : (SimplexCategory.Truncated k)ᵒᵖ ⥤ C),
    (SimplexCategory.Truncated.inclusion k).op.HasRightKanExtension F]
  [∀ (F : (SimplexCategory.Truncated m)ᵒᵖ ⥤ C),
    (SimplexCategory.Truncated.inclusion m).op.HasRightKanExtension F]
  [∀ (F : (SimplexCategory.Truncated ℓ)ᵒᵖ ⥤ C),
    (SimplexCategory.Truncated.inclusion ℓ).op.HasRightKanExtension F]

/-- Cocycle composition law for coskeletal tower transitions across `k ≤ m ≤ ℓ`. -/
@[reassoc (attr := simp)]
theorem coskTransition_comp :
    coskTransition (C := C) hmℓ ≫ coskTransition (C := C) hkm =
      coskTransition (C := C) (hkm.trans hmℓ) := by
  ext X : 2
  apply ((coskAdj k).homEquiv ((cosk ℓ).obj X) ((truncation k).obj X)).symm.injective
  rw [NatTrans.comp_app, coskTransition_def, coskTransition_def, coskTransition_def,
    Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hm := Equiv.symm_apply_apply
    ((coskAdj m).homEquiv ((cosk ℓ).obj X) ((truncation m).obj X))
    ((truncationCompTrunc hmℓ).inv.app ((cosk ℓ).obj X) ≫
      (Truncated.trunc C ℓ m hmℓ).map ((coskAdj ℓ).counit.app ((truncation ℓ).obj X)) ≫
      (truncationCompTrunc hmℓ).hom.app X)
  rw [Adjunction.homEquiv_counit] at hm; ext d
  have hd := congr_app hm ((SimplexCategory.Truncated.incl k m hkm).op.obj d)
  dsimp [truncation, Truncated.trunc, truncationCompTrunc] at hd ⊢
  rw [Category.id_comp, Category.comp_id] at hd
  rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]; exact hd

/-- Componentwise cocycle composition law for coskeletal tower transitions at `X`. -/
@[reassoc (attr := simp)]
theorem coskTransition_comp_app (X : SimplicialObject C) :
    (coskTransition (C := C) hmℓ).app X ≫ (coskTransition (C := C) hkm).app X =
      (coskTransition (C := C) (hkm.trans hmℓ)).app X :=
  congr_app (coskTransition_comp hkm hmℓ) X

end ThreeStage

/-- Under pointwise right Kan extensions along `(SimplexCategory.Truncated.inclusion k).op`,
applying `truncation k` to `(coskAdj k).unit.app X` yields an isomorphism. -/
theorem isIso_truncation_map_coskAdj_unit (k : ℕ)
    [∀ (F : (SimplexCategory.Truncated k)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion k).op.HasPointwiseRightKanExtension F]
    (X : SimplicialObject C) : IsIso ((truncation k).map ((coskAdj (C := C) k).unit.app X)) := by
  have : IsIso (coskAdj (C := C) k).counit := reflective' (SimplexCategory.Truncated.inclusion k).op
  let e : (truncation k).obj ((cosk k).obj X) ≅ (truncation k).obj X :=
    asIso ((coskAdj k).counit.app ((truncation k).obj X))
  rw [(Iso.comp_hom_eq_id e).mp ((coskAdj k).left_triangle_components X)]; infer_instance

/-- Under pointwise right Kan extensions along `(SimplexCategory.Truncated.inclusion k).op`,
every component of `(coskAdj k).unit.app X` in degree `d ≤ k` is an isomorphism. -/
theorem isIso_coskAdj_unit_app_of_le {k d : ℕ} (hd : d ≤ k)
    [∀ (F : (SimplexCategory.Truncated k)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion k).op.HasPointwiseRightKanExtension F]
    (X : SimplicialObject C) : IsIso (((coskAdj (C := C) k).unit.app X).app (op ⦋d⦌)) :=
  (NatTrans.isIso_iff_isIso_app _).mp (isIso_truncation_map_coskAdj_unit k X) (op ⟨⦋d⦌, hd⟩)

/-- Under pointwise right Kan extensions, `(coskTransition hkm).app X` is an isomorphism in all
degrees `d ≤ k`. -/
theorem isIso_coskTransition_app_of_le {k m d : ℕ} (hkm : k ≤ m) (hd : d ≤ k)
    [∀ (F : (SimplexCategory.Truncated k)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion k).op.HasPointwiseRightKanExtension F]
    [∀ (F : (SimplexCategory.Truncated m)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion m).op.HasPointwiseRightKanExtension F]
    (X : SimplicialObject C) : IsIso (((coskTransition (C := C) hkm).app X).app (op ⦋d⦌)) := by
  have : IsIso (((coskAdj (C := C) m).unit.app X).app (op ⦋d⦌)) :=
    isIso_coskAdj_unit_app_of_le (hd.trans hkm) X
  have : IsIso (((coskAdj (C := C) m).unit.app X).app (op ⦋d⦌) ≫
      ((coskTransition (C := C) hkm).app X).app (op ⦋d⦌)) := by
    rw [← NatTrans.comp_app, coskAdj_unit_coskTransition]; exact isIso_coskAdj_unit_app_of_le hd X
  exact IsIso.of_isIso_comp_left (((coskAdj (C := C) m).unit.app X).app (op ⦋d⦌)) _

end CategoryTheory.SimplicialObject

namespace SSet

/-- In `SSet`, `(coskAdj k).unit.app X` is an isomorphism whenever `X` is `k`-coskeletal. -/
instance instIsIsoCoskAdjUnitAppOfIsCoskeletal (k : ℕ) (X : SSet.{u}) [X.IsCoskeletal k] :
    IsIso ((coskAdj k).unit.app X) :=
  inferInstanceAs (IsIso ((SimplicialObject.coskAdj k).unit.app X))

/-- For every `k : ℕ` and simplicial set `X`, `(cosk k).obj X` is `k`-coskeletal. -/
instance instIsCoskeletalCoskObj (k : ℕ) (X : SSet.{u}) : ((cosk k).obj X).IsCoskeletal k := by
  let T := (truncation k).obj X
  let c := (Truncated.cosk k).map ((coskAdj k).counit.app T)
  have tri := (coskAdj k).right_triangle_components T
  rw [SimplicialObject.isCoskeletal_iff_isIso]
  change IsIso ((coskAdj k).unit.app ((Truncated.cosk k).obj T))
  refine ⟨⟨c, tri, ?_⟩⟩
  rw [← cancel_mono c, Category.assoc, tri]; dsimp [c]; rw [Category.comp_id, Category.id_comp]

/-- For every `k : ℕ` and `X : SSet`, `k`-truncation carries `(coskAdj k).unit.app X` to an
isomorphism in `SSet.Truncated k`. -/
theorem isIso_truncation_map_coskAdj_unit (k : ℕ) (X : SSet.{u}) :
    IsIso ((truncation k).map ((coskAdj k).unit.app X)) :=
  SimplicialObject.isIso_truncation_map_coskAdj_unit k X

/-- For every `d ≤ k` and `X : SSet`, `((coskAdj k).unit.app X).app (op ⦋d⦌)` is bijective. -/
theorem bijective_coskAdj_unit_app_of_le {k d : ℕ} (hd : d ≤ k) (X : SSet.{u}) :
    Function.Bijective (((coskAdj k).unit.app X).app (op ⦋d⦌)) :=
  (isIso_iff_bijective _).mp (SimplicialObject.isIso_coskAdj_unit_app_of_le hd X)

/-- Equivalence `X _⦋d⦌ ≃ ((cosk k).obj X) _⦋d⦌` induced by the coskeleton unit for `d ≤ k`. -/
noncomputable def coskUnitAppEquivOfLE {k d : ℕ} (hd : d ≤ k) (X : SSet.{u}) :
    X _⦋d⦌ ≃ ((cosk k).obj X) _⦋d⦌ :=
  Equiv.ofBijective (((coskAdj k).unit.app X).app (op ⦋d⦌)) (bijective_coskAdj_unit_app_of_le hd X)

/-- Forward evaluation of `coskUnitAppEquivOfLE hd X` as the degree-`d` coskeleton unit map. -/
@[simp, grind =]
theorem coskUnitAppEquivOfLE_apply {k d : ℕ} (hd : d ≤ k) (X : SSet.{u}) (x : X _⦋d⦌) :
    dsimp% coskUnitAppEquivOfLE hd X x = ((coskAdj k).unit.app X).app (op ⦋d⦌) x := rfl

/-- Applying the degree-`d` coskeleton unit after `(coskUnitAppEquivOfLE hd X).symm` recovers `y`.
-/
@[simp, grind =]
theorem coskAdj_unit_app_coskUnitAppEquivOfLE_symm {k d : ℕ} (hd : d ≤ k) (X : SSet.{u})
    (y : ((cosk k).obj X) _⦋d⦌) :
    dsimp% ((coskAdj k).unit.app X).app (op ⦋d⦌) ((coskUnitAppEquivOfLE hd X).symm y) = y :=
  (coskUnitAppEquivOfLE hd X).apply_symm_apply y

/-- Applying `(coskUnitAppEquivOfLE hd X).symm` after the degree-`d` coskeleton unit recovers `x`.
-/
@[simp, grind =]
theorem coskUnitAppEquivOfLE_symm_unit_app {k d : ℕ} (hd : d ≤ k) (X : SSet.{u}) (x : X _⦋d⦌) :
    dsimp% (coskUnitAppEquivOfLE hd X).symm (((coskAdj k).unit.app X).app (op ⦋d⦌) x) = x :=
  (coskUnitAppEquivOfLE hd X).left_inv x

/-- Postcomposition with `(coskAdj k).unit.app X` is injective on morphisms out of any simplicial
set `K` of dimension at most `k`. -/
theorem postcomp_coskAdj_unit_injective_of_hasDimensionLE {K X : SSet.{u}} {k : ℕ}
    [K.HasDimensionLE k] {f g : K ⟶ X}
    (h : f ≫ (coskAdj k).unit.app X = g ≫ (coskAdj k).unit.app X) : f = g := by
  ext ⟨d⟩ x; obtain ⟨m, φ, _, y, rfl⟩ := K.exists_nonDegenerate x
  have hy : f.app (op ⦋m⦌) y.1 = g.app (op ⦋m⦌) y.1 :=
    (bijective_coskAdj_unit_app_of_le (K.dim_le_of_nonDegenerate y k) X).1
      congr(($h).app (op ⦋m⦌) y.1)
  have hf := congr($(f.naturality φ.op) y.1); have hg := congr($(g.naturality φ.op) y.1)
  dsimp at hf hg ⊢; rw [hf, hg, hy]

private theorem liftStdSimplex_comp_unit {k d : ℕ} (hd : d ≤ k) (X : SSet.{u})
    (g : Δ[d] ⟶ (cosk k).obj X) :
    yonedaEquiv.symm ((coskUnitAppEquivOfLE hd X).symm (yonedaEquiv g)) ≫
        (coskAdj k).unit.app X = g := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_symm_comp, Equiv.apply_symm_apply, coskAdj_unit_app_coskUnitAppEquivOfLE_symm]

/-- For `k ≤ m` in `ℕ`, the coskeletal tower transition `cosk m ⟶ cosk k` on `SSet`. -/
noncomputable abbrev coskTransition {k m : ℕ} (hkm : k ≤ m) :
    (cosk m : SSet.{u} ⥤ SSet.{u}) ⟶ cosk k := SimplicialObject.coskTransition hkm

/-- Unfolding of `SSet.coskTransition` at a simplicial set `X`. -/
theorem coskTransition_def {k m : ℕ} (hkm : k ≤ m) (X : SSet.{u}) :
    (coskTransition hkm).app X =
      ((coskAdj k).homEquiv ((cosk m).obj X) ((truncation k).obj X))
        ((SimplicialObject.truncationCompTrunc hkm).inv.app ((cosk m).obj X) ≫
          (Truncated.trunc m k hkm).map ((coskAdj m).counit.app ((truncation m).obj X)) ≫
          (SimplicialObject.truncationCompTrunc hkm).hom.app X) := rfl

/-- Compatibility of `SSet.coskTransition` with the coskeleton units. -/
theorem coskAdj_unit_coskTransition {k m : ℕ} (hkm : k ≤ m) (X : SSet.{u}) :
    (coskAdj m).unit.app X ≫ (coskTransition hkm).app X = (coskAdj k).unit.app X :=
  SimplicialObject.coskAdj_unit_coskTransition hkm X

/-- Identity law for `SSet.coskTransition` at `m = k`. -/
theorem coskTransition_refl (k : ℕ) :
    coskTransition (le_rfl : k ≤ k) = 𝟙 (cosk k : SSet.{u} ⥤ SSet.{u}) :=
  SimplicialObject.coskTransition_refl k

/-- Cocycle composition law for `SSet.coskTransition` across `k ≤ m ≤ ℓ`. -/
theorem coskTransition_comp {k m ℓ : ℕ} (hkm : k ≤ m) (hmℓ : m ≤ ℓ) :
    (coskTransition hmℓ : (cosk ℓ : SSet.{u} ⥤ SSet.{u}) ⟶ cosk m) ≫ coskTransition hkm =
      coskTransition (hkm.trans hmℓ) := SimplicialObject.coskTransition_comp hkm hmℓ

/-- For `k ≤ m` and `d ≤ k`, `((coskTransition hkm).app X).app (op ⦋d⦌)` is bijective. -/
theorem bijective_coskTransition_app_of_le {k m d : ℕ} (hkm : k ≤ m) (hd : d ≤ k) (X : SSet.{u}) :
    Function.Bijective (((coskTransition hkm).app X).app (op ⦋d⦌)) :=
  (isIso_iff_bijective _).mp (SimplicialObject.isIso_coskTransition_app_of_le hkm hd X)

/-- For `k < r`, the `k`-truncation of `∂Δ[r].ι : ∂Δ[r] ⟶ Δ[r]` is an isomorphism in
`SSet.Truncated k`. -/
theorem isIso_truncation_map_boundary_ι {k r : ℕ} (hkr : k < r) :
    IsIso ((truncation k).map (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι) := by
  rw [NatTrans.isIso_iff_isIso_app]; rintro ⟨⟨d, hd⟩⟩; rw [isIso_iff_bijective]
  refine ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
  dsimp at hd ⊢; rw [boundary_obj_eq_univ d.len r (Nat.lt_of_le_of_lt hd hkr)]; exact Set.mem_univ x

/-- In a `k`-coskeletal simplicial set `Y`, every boundary morphism `∂Δ[r] ⟶ Y` with `k < r`
extends uniquely to `Δ[r] ⟶ Y`. -/
theorem existsUnique_boundary_extension_of_isCoskeletal {Y : SSet.{u}} {k r : ℕ}
    [Y.IsCoskeletal k] (hkr : k < r) (β : (∂Δ[r] : SSet.{u}) ⟶ Y) :
    ∃! σ : Δ[r] ⟶ Y, ∂Δ[r].ι ≫ σ = β := by
  let L := (SimplexCategory.Truncated.inclusion k).op
  let w := whiskerLeft L (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι
  have : IsIso w := isIso_truncation_map_boundary_ι.{u} hkr
  refine ⟨Y.liftOfIsRightKanExtension (𝟙 (L ⋙ Y)) _ (inv w ≫ whiskerLeft L β), ?_, fun σ hσ ↦ ?_⟩
  · refine Y.hom_ext_of_isRightKanExtension (𝟙 (L ⋙ Y)) _ _ ?_
    rw [Functor.whiskerLeft_comp, Category.assoc, Y.liftOfIsRightKanExtension_fac,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · refine Y.hom_ext_of_isRightKanExtension (𝟙 (L ⋙ Y)) _ _ ?_
    rw [Y.liftOfIsRightKanExtension_fac, Category.comp_id, ← hσ, Functor.whiskerLeft_comp,
      IsIso.inv_hom_id_assoc]

/-- Every morphism `g : ∂Δ[k + 1] ⟶ (cosk k).obj X` lifts uniquely across `(coskAdj k).unit.app X`
to `∂Δ[k + 1] ⟶ X`. -/
theorem existsUnique_boundary_lift_coskAdj_unit (k : ℕ) (X : SSet.{u})
    (g : (∂Δ[k + 1] : SSet.{u}) ⟶ (cosk k).obj X) :
    ∃! β : (∂Δ[k + 1] : SSet.{u}) ⟶ X, β ≫ (coskAdj k).unit.app X = g := by
  let f (j : Fin (k + 2)) : Δ[k] ⟶ X :=
    yonedaEquiv.symm ((coskUnitAppEquivOfLE le_rfl X).symm (yonedaEquiv (boundary.ι j ≫ g)))
  have hfj (j : Fin (k + 2)) : f j ≫ (coskAdj k).unit.app X = boundary.ι j ≫ g :=
    liftStdSimplex_comp_unit le_rfl X (boundary.ι j ≫ g)
  have hf : boundary.IsCompatible f := by
    obtain _ | k' := k
    · simp
    · rw [boundary.isCompatible_iff]; intro j l hjl
      have : (Δ[k'] : SSet.{u}).HasDimensionLE (k' + 1) :=
        (Δ[k'] : SSet.{u}).hasDimensionLT_of_le (k' + 1) (k' + 2) (by omega)
      refine postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k' + 1) ?_
      rw [Category.assoc, Category.assoc, hfj, hfj]
      exact (boundary.IsCompatible.of_hom g).δ_pred_comp j l hjl
  have hdesc : hf.desc ≫ (coskAdj k).unit.app X = g :=
    boundary.hom_ext fun j ↦ by rw [← Category.assoc, hf.ι_desc, hfj]
  exact ⟨hf.desc, hdesc, fun β hβ ↦
    postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k) (hβ.trans hdesc.symm)⟩

/-- Natural bijection `(Δ[k + 1] ⟶ (cosk k).obj X) ≃ (∂Δ[k + 1] ⟶ X)` induced by boundary
restriction and inverse unit identification in degrees `≤ k`. -/
noncomputable def coskHomStdSimplexEquivBoundaryHom (k : ℕ) (X : SSet.{u}) :
    (Δ[k + 1] ⟶ (cosk k).obj X) ≃ ((∂Δ[k + 1] : SSet.{u}) ⟶ X) where
  toFun f := (existsUnique_boundary_lift_coskAdj_unit k X (∂Δ[k + 1].ι ≫ f)).choose
  invFun β := (existsUnique_boundary_extension_of_isCoskeletal
    (r := k + 1) (Nat.lt_succ_self k) (β ≫ (coskAdj k).unit.app X)).choose
  left_inv f := by
    have hβ := (existsUnique_boundary_lift_coskAdj_unit k X (∂Δ[k + 1].ι ≫ f)).choose_spec.1
    have hg := (existsUnique_boundary_extension_of_isCoskeletal (r := k + 1) (Nat.lt_succ_self k)
      ((existsUnique_boundary_lift_coskAdj_unit k X (∂Δ[k + 1].ι ≫ f)).choose ≫
        (coskAdj k).unit.app X)).choose_spec.1
    obtain ⟨_, -, huniq⟩ := existsUnique_boundary_extension_of_isCoskeletal
      (r := k + 1) (Nat.lt_succ_self k) (∂Δ[k + 1].ι ≫ f)
    exact (huniq _ (hg.trans hβ)).trans (huniq f rfl).symm
  right_inv β := by
    have hg := (existsUnique_boundary_extension_of_isCoskeletal
      (r := k + 1) (Nat.lt_succ_self k) (β ≫ (coskAdj k).unit.app X)).choose_spec.1
    have hβ := (existsUnique_boundary_lift_coskAdj_unit k X
      (∂Δ[k + 1].ι ≫ (existsUnique_boundary_extension_of_isCoskeletal
        (r := k + 1) (Nat.lt_succ_self k) (β ≫ (coskAdj k).unit.app X)).choose)).choose_spec.1
    exact postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k) (hβ.trans hg)

/-- Postcomposing `coskHomStdSimplexEquivBoundaryHom k X f` with `(coskAdj k).unit.app X` equals
`∂Δ[k + 1].ι ≫ f`. -/
@[reassoc (attr := simp)]
theorem coskHomStdSimplexEquivBoundaryHom_comp_unit (k : ℕ) (X : SSet.{u})
    (f : Δ[k + 1] ⟶ (cosk k).obj X) :
    dsimp% coskHomStdSimplexEquivBoundaryHom k X f ≫ (coskAdj k).unit.app X = ∂Δ[k + 1].ι ≫ f :=
  (existsUnique_boundary_lift_coskAdj_unit k X (∂Δ[k + 1].ι ≫ f)).choose_spec.1

/-- Precomposing `(coskHomStdSimplexEquivBoundaryHom k X).symm β` with `∂Δ[k + 1].ι` equals
`β ≫ (coskAdj k).unit.app X`. -/
@[reassoc (attr := simp)]
theorem boundary_ι_coskHomStdSimplexEquivBoundaryHom_symm (k : ℕ) (X : SSet.{u})
    (β : (∂Δ[k + 1] : SSet.{u}) ⟶ X) :
    dsimp% ∂Δ[k + 1].ι ≫ (coskHomStdSimplexEquivBoundaryHom k X).symm β =
      β ≫ (coskAdj k).unit.app X :=
  (existsUnique_boundary_extension_of_isCoskeletal
    (r := k + 1) (Nat.lt_succ_self k) (β ≫ (coskAdj k).unit.app X)).choose_spec.1

/-- Explicit equivalence `π₀ X ≃ π₀ ((cosk (n + 1)).obj X)` induced by
`(coskAdj (n + 1)).unit.app X`. -/
noncomputable def π₀CoskSuccEquiv (n : ℕ) (X : SSet.{u}) :
    π₀ X ≃ π₀ ((cosk (n + 1)).obj X) where
  toFun := mapπ₀ ((coskAdj (n + 1)).unit.app X)
  invFun := π₀.lift
    (fun y ↦ π₀.mk ((coskUnitAppEquivOfLE (Nat.zero_le (n + 1)) X).symm y))
    (fun y₀ y₁ edge ↦ by
      have b0 := bijective_coskAdj_unit_app_of_le (Nat.zero_le (n + 1)) X
      let u : X ⟶ (cosk (n + 1)).obj X := (coskAdj (n + 1)).unit.app X
      obtain ⟨s : X _⦋1⦌, hs⟩ :=
        (bijective_coskAdj_unit_app_of_le (Nat.succ_le_succ (Nat.zero_le n)) X).2 edge.edge
      have face_eq (i : Fin 2) :
          u.app (op ⦋0⦌) (X.δ i s) = ((cosk (n + 1)).obj X).δ i edge.edge := by
        rw [δ_naturality_apply u i s]; exact congrArg (((cosk (n + 1)).obj X).δ i) hs
      exact π₀.sound (Edge.mk s
        (b0.1 ((face_eq 1).trans (edge.src_eq.trans
          (coskAdj_unit_app_coskUnitAppEquivOfLE_symm _ X y₀).symm)))
        (b0.1 ((face_eq 0).trans (edge.tgt_eq.trans
          (coskAdj_unit_app_coskUnitAppEquivOfLE_symm _ X y₁).symm)))))
  left_inv c := by
    induction c using π₀.rec with | mk x =>
    rw [mapπ₀_mk, π₀.lift_mk, coskUnitAppEquivOfLE_symm_unit_app]
  right_inv c := by
    induction c using π₀.rec with | mk y =>
    rw [π₀.lift_mk, mapπ₀_mk, coskAdj_unit_app_coskUnitAppEquivOfLE_symm]

/-- Forward evaluation of `π₀CoskSuccEquiv n X` as `mapπ₀ ((coskAdj (n + 1)).unit.app X)`. -/
@[simp, grind =]
theorem π₀CoskSuccEquiv_apply (n : ℕ) (X : SSet.{u}) (c : π₀ X) :
    dsimp% π₀CoskSuccEquiv n X c = mapπ₀ ((coskAdj (n + 1)).unit.app X) c := rfl

/-- Backward evaluation of `(π₀CoskSuccEquiv n X).symm` on a vertex class `π₀.mk y`. -/
@[simp, grind =]
theorem π₀CoskSuccEquiv_symm_mk (n : ℕ) (X : SSet.{u}) (y : ((cosk (n + 1)).obj X) _⦋0⦌) :
    dsimp% (π₀CoskSuccEquiv n X).symm (π₀.mk y) =
      π₀.mk ((coskUnitAppEquivOfLE (Nat.zero_le (n + 1)) X).symm y) := by
  dsimp [π₀CoskSuccEquiv]

/-- For every `n : ℕ` and `X : SSet`, `mapπ₀ ((coskAdj (n + 1)).unit.app X)` is bijective. -/
theorem bijective_mapπ₀_coskAdj_unit (n : ℕ) (X : SSet.{u}) :
    Function.Bijective (mapπ₀ ((coskAdj (n + 1)).unit.app X)) := (π₀CoskSuccEquiv n X).bijective

/-- Every `0`-coskeletal simplicial set has at most one connected component. -/
instance instSubsingletonPiZeroOfIsCoskeletalZero {Y : SSet.{u}} [Y.IsCoskeletal 0] :
    Subsingleton (π₀ Y) := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  induction c₁ using π₀.rec with | mk u =>
  induction c₂ using π₀.rec with | mk v =>
  let f : Fin 2 → (Δ[0] ⟶ Y) := fun j ↦ if j = 0 then const v else const u
  have hf : boundary.IsCompatible f := by simp
  obtain ⟨σ, hσ, -⟩ := existsUnique_boundary_extension_of_isCoskeletal Nat.zero_lt_one hf.desc
  have hface (j : Fin 2) : Y.δ j (yonedaEquiv σ) = yonedaEquiv (f j) := by
    have hj := congrArg yonedaEquiv (boundary.ι j ≫= hσ)
    rwa [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, hf.ι_desc] at hj
  exact π₀.sound (Edge.mk (yonedaEquiv σ)
    (by simpa [f, yonedaEquiv_const] using hface 1)
    (by simpa [f, yonedaEquiv_const] using hface 0))

/-- For any simplicial set `X`, `π₀ ((cosk 0).obj X)` has at most one element. -/
instance instSubsingletonPiZeroCoskZeroObj (X : SSet.{u}) :
    Subsingleton (π₀ ((cosk 0).obj X)) := inferInstance

/-- For every `k : ℕ`, `(cosk k).obj X` of a Kan complex `X` is a Kan complex. -/
instance instKanComplexCoskObj (k : ℕ) (X : SSet.{u}) [KanComplex X] :
    KanComplex ((cosk k).obj X) := by
  rw [KanComplex.iff]; intro d i f hf
  by_cases hdk : d ≤ k
  · let f' (j : Fin (d + 2)) (hj : j ≠ i) : Δ[d] ⟶ X :=
      yonedaEquiv.symm ((coskUnitAppEquivOfLE hdk X).symm (yonedaEquiv (f j hj)))
    have hf'j (j : Fin (d + 2)) (hj : j ≠ i) : f' j hj ≫ (coskAdj k).unit.app X = f j hj :=
      liftStdSimplex_comp_unit hdk X (f j hj)
    have hf' : horn.IsCompatible f' := by
      obtain _ | d' := d
      · simp
      · rw [horn.isCompatible_iff]; intro j l hj hl hjl
        have : (Δ[d'] : SSet.{u}).HasDimensionLE k :=
          (Δ[d'] : SSet.{u}).hasDimensionLT_of_le (d' + 1) (k + 1) (by omega)
        refine postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k) ?_
        rw [Category.assoc, Category.assoc, hf'j, hf'j]; exact hf.δ_pred_comp j l hj hl hjl
    obtain ⟨φ, hφ⟩ := hf'.exists_lift_of_kanComplex
    exact ⟨φ ≫ (coskAdj k).unit.app X, fun j hj ↦ by rw [← Category.assoc, hφ j hj, hf'j j hj]⟩
  · obtain ⟨σ, hσ, -⟩ := existsUnique_horn_extension_of_isCoskeletal (k := k) (by omega) i hf.desc
    exact ⟨σ, fun j hj ↦ by rw [← horn.ι_ι i j hj, Category.assoc, hσ, hf.ι_desc]⟩

/-- Reduced-form instance of `instKanComplexCoskObj` after `dsimp` unfolds `SSet.cosk`. -/
instance instKanComplexTruncatedCoskObj (k : ℕ) (X : SSet.{u}) [KanComplex X] :
    KanComplex ((SimplicialObject.Truncated.cosk k).obj ((SimplicialObject.truncation k).obj X)) :=
  instKanComplexCoskObj k X

/-- Equivalence between pointed `n`-simplices of `X` and pointed `n`-simplices of `(cosk k).obj X`
for `n ≤ k`, induced by postcomposition with `(coskAdj k).unit.app X`. -/
noncomputable def ptSimplexCoskEquivOfLE {k n : ℕ} (hnk : n ≤ k) (X : SSet.{u}) (x : X _⦋0⦌) :
    X.PtSimplex n x ≃ ((cosk k).obj X).PtSimplex n (((coskAdj k).unit.app X).app (op ⦋0⦌) x) where
  toFun p := p.comp (.ofSimplex₀ ((coskAdj k).unit.app X) x _ rfl) (comp_const _ _)
  invFun q :=
    { map := yonedaEquiv.symm ((coskUnitAppEquivOfLE hnk X).symm (yonedaEquiv q.map))
      comm := by
        have : (∂Δ[n] : SSet.{u}).HasDimensionLE k :=
          (∂Δ[n] : SSet.{u}).hasDimensionLT_of_le n (k + 1) (by omega)
        refine postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k) ?_
        rw [Category.assoc, liftStdSimplex_comp_unit hnk X q.map, q.comm]; simp }
  left_inv p := by
    ext : 1; apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, RelativeMorphism.comp_map, RelativeMorphism.ofSimplex₀_map,
      yonedaEquiv_comp, coskUnitAppEquivOfLE_symm_unit_app]
  right_inv q := by ext : 1; exact liftStdSimplex_comp_unit hnk X q.map

/-- The underlying morphism of `ptSimplexCoskEquivOfLE hnk X x p` is `p.map` postcomposed with
`(coskAdj k).unit.app X`. -/
@[simp]
theorem ptSimplexCoskEquivOfLE_apply_map {k n : ℕ} (hnk : n ≤ k) (X : SSet.{u}) (x : X _⦋0⦌)
    (p : X.PtSimplex n x) :
    dsimp% (ptSimplexCoskEquivOfLE hnk X x p).map = p.map ≫ (coskAdj k).unit.app X := rfl

private theorem relStruct₀_cosk_iff {k n : ℕ} (hnk : n + 1 ≤ k) (X : SSet.{u}) (x : X _⦋0⦌)
    (p q : X.PtSimplex n x) :
    Nonempty ((ptSimplexCoskEquivOfLE (Nat.le_of_succ_le hnk) X x p).RelStruct₀
      (ptSimplexCoskEquivOfLE (Nat.le_of_succ_le hnk) X x q)) ↔
      Nonempty (p.RelStruct₀ q) := by
  constructor
  · rintro ⟨r⟩
    let w : Δ[n + 1] ⟶ X :=
      yonedaEquiv.symm ((coskUnitAppEquivOfLE hnk X).symm (yonedaEquiv r.map))
    have hw : w ≫ (coskAdj k).unit.app X = r.map := liftStdSimplex_comp_unit hnk X r.map
    have : (Δ[n] : SSet.{u}).HasDimensionLE k :=
      (Δ[n] : SSet.{u}).hasDimensionLT_of_le (n + 1) (k + 1) (by omega)
    exact ⟨{
      map := w
      δ_castSucc_map := postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k) <| by
        rw [Category.assoc, hw, r.δ_castSucc_map]; rfl
      δ_succ_map := postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k) <| by
        rw [Category.assoc, hw, r.δ_succ_map]; rfl
      δ_map_of_lt := fun j hj ↦ postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k) <| by
        rw [Category.assoc, hw, r.δ_map_of_lt j hj, const_comp]
      δ_map_of_gt := fun j hj ↦ postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k) <| by
        rw [Category.assoc, hw, r.δ_map_of_gt j hj, const_comp] }⟩
  · rintro ⟨r⟩
    exact ⟨{
      map := r.map ≫ (coskAdj k).unit.app X
      δ_castSucc_map := by rw [← Category.assoc, r.δ_castSucc_map]; rfl
      δ_succ_map := by rw [← Category.assoc, r.δ_succ_map]; rfl
      δ_map_of_lt := fun j hj ↦ by rw [← Category.assoc, r.δ_map_of_lt j hj, const_comp]
      δ_map_of_gt := fun j hj ↦ by rw [← Category.assoc, r.δ_map_of_gt j hj, const_comp] }⟩

/-- Canonical equivalence `KanComplex.π 0 X x ≃ π₀ X` identifying homotopy classes of pointed
`0`-simplices (relative to `∂Δ[0] = ⊥`) with connected components of `X`. -/
def πZeroEquivπ₀ (X : SSet.{u}) (x : X _⦋0⦌) : KanComplex.π 0 X x ≃ π₀ X where
  toFun := KanComplex.π.lift (fun p ↦ π₀.mk (PtSimplex.equiv₀ x p)) fun p q H ↦ by
    have eval₀ (r : X.PtSimplex 0 x) :
        r.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = PtSimplex.equiv₀ x r := by
      rw [r.map_eq_const_equiv₀, const_app]; dsimp
      rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, X.map_id]; rfl
    have h := congrFun (Homotopy.mk' H.h H.h₀ H.h₁).mapπ₀_eq (π₀.mk (stdSimplex.obj₀Equiv.symm 0))
    rwa [mapπ₀_mk, mapπ₀_mk, eval₀ p, eval₀ q] at h
  invFun := π₀.lift (fun y ↦ KanComplex.π.mk ((PtSimplex.equiv₀ x).symm y)) fun y₀ y₁ e ↦ by
    let he' : X.Edge (PtSimplex.equiv₀ x ((PtSimplex.equiv₀ x).symm y₀))
        (PtSimplex.equiv₀ x ((PtSimplex.equiv₀ x).symm y₁)) :=
      e.ofEq (Equiv.apply_symm_apply _ _).symm (Equiv.apply_symm_apply _ _).symm
    exact KanComplex.π.mk_eq_mk_of_homotopy (PtSimplex.RelStruct₀.equiv₀.symm he').homotopy
  left_inv a := by
    induction a with | mk p =>
    rw [KanComplex.π.lift_mk, π₀.lift_mk, (PtSimplex.equiv₀ x).symm_apply_apply]
  right_inv c := by
    induction c using π₀.rec with | mk y =>
    rw [π₀.lift_mk, KanComplex.π.lift_mk, (PtSimplex.equiv₀ x).apply_symm_apply]

/-- Evaluation of `πZeroEquivπ₀ X x` on `KanComplex.π.mk p` sends `p` to its vertex class in `π₀`.
-/
@[simp, grind =]
theorem πZeroEquivπ₀_mk (X : SSet.{u}) (x : X _⦋0⦌) (p : X.PtSimplex 0 x) :
    πZeroEquivπ₀ X x (KanComplex.π.mk p) = π₀.mk (PtSimplex.equiv₀ x p) :=
  KanComplex.π.lift_mk _ _ p

/-- Inverse evaluation of `(πZeroEquivπ₀ X x).symm` on `π₀.mk y`. -/
@[simp, grind =]
theorem πZeroEquivπ₀_symm_mk (X : SSet.{u}) (x y : X _⦋0⦌) :
    (πZeroEquivπ₀ X x).symm (π₀.mk y) = KanComplex.π.mk ((PtSimplex.equiv₀ x).symm y) := by
  dsimp [πZeroEquivπ₀]

/-- Naturality of `πZeroEquivπ₀` with respect to pointed morphisms `f : X ⟶ Y`. -/
@[simp]
theorem πZeroEquivπ₀_map {X Y : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (f : X ⟶ Y) (hy : f.app _ x = y) (a : KanComplex.π 0 X x) :
    πZeroEquivπ₀ Y y (KanComplex.π.map f hy a) = mapπ₀ f (πZeroEquivπ₀ X x a) := by
  induction a with | mk p =>
  rw [KanComplex.π.map_mk, πZeroEquivπ₀_mk, πZeroEquivπ₀_mk, mapπ₀_mk]
  exact congrArg π₀.mk (by
    rw [PtSimplex.equiv₀_apply, PtSimplex.equiv₀_apply, RelativeMorphism.comp_map,
      RelativeMorphism.ofSimplex₀_map, yonedaEquiv_comp])

namespace KanComplex

/-- Active homotopy range: for a Kan complex `X` and `m + 2 ≤ k`, `(coskAdj k).unit.app X` induces
a bijective group homomorphism on `π (m + 1)`. -/
theorem bijective_π_mapHom_coskAdj_unit {k m : ℕ} (hmk : m + 2 ≤ k)
    (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) :
    Function.Bijective
      (π.mapHom (X := X) (Y := (cosk k).obj X) ((coskAdj k).unit.app X) rfl :
        π (m + 1) X x →*
          π (m + 1) ((cosk k).obj X) (((coskAdj k).unit.app X).app (op ⦋0⦌) x)) := by
  refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
  · induction a with | mk p =>
    induction b with | mk q =>
    rw [π.mapHom_apply, π.mapHom_apply, π.map_mk, π.map_mk] at hab
    exact π.mk_eq_mk_iff.mpr ((relStruct₀_cosk_iff hmk X x p q).mp (π.mk_eq_mk_iff.mp hab))
  · induction c with | mk q =>
    refine ⟨π.mk ((ptSimplexCoskEquivOfLE (Nat.le_of_succ_le hmk) X x).symm q), ?_⟩
    rw [π.mapHom_apply, π.map_mk]
    exact congrArg π.mk ((ptSimplexCoskEquivOfLE (Nat.le_of_succ_le hmk) X x).right_inv q)

/-- Group isomorphism `π (m + 1) X x ≃* π (m + 1) ((cosk k).obj X) _` induced by the coskeleton
unit when `m + 2 ≤ k`. -/
noncomputable def πCoskUnitMulEquiv {k m : ℕ} (hmk : m + 2 ≤ k)
    (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) :
    π (m + 1) X x ≃*
      π (m + 1) ((cosk k).obj X) (((coskAdj k).unit.app X).app (op ⦋0⦌) x) :=
  MulEquiv.ofBijective (π.mapHom (X := X) (Y := (cosk k).obj X) ((coskAdj k).unit.app X) rfl)
    (bijective_π_mapHom_coskAdj_unit hmk X x)

/-- Forward evaluation of `πCoskUnitMulEquiv hmk X x` as `π.map ((coskAdj k).unit.app X) rfl`. -/
@[simp, grind =]
theorem πCoskUnitMulEquiv_apply {k m : ℕ} (hmk : m + 2 ≤ k)
    (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) (a : π (m + 1) X x) :
    dsimp% πCoskUnitMulEquiv hmk X x a =
      π.map (X := X) (Y := (cosk k).obj X) ((coskAdj k).unit.app X) rfl a := by
  dsimp [πCoskUnitMulEquiv]; rw [MulEquiv.ofBijective_apply, π.mapHom_apply]

/-- At degree `0` for `1 ≤ k`, `(coskAdj k).unit.app X` induces a bijection on pointed homotopy
classes `KanComplex.π 0 X x → KanComplex.π 0 ((cosk k).obj X) _`. -/
theorem bijective_π_zero_map_coskAdj_unit {k : ℕ} (hk : 1 ≤ k) (X : SSet.{u}) (x : X _⦋0⦌) :
    Function.Bijective
      (π.map ((coskAdj k).unit.app X) rfl :
        π 0 X x → π 0 ((cosk k).obj X) (((coskAdj k).unit.app X).app (op ⦋0⦌) x)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcomm : (πZeroEquivπ₀ ((cosk (n + 1)).obj X)
        (((coskAdj (n + 1)).unit.app X).app (op ⦋0⦌) x)) ∘
      π.map ((coskAdj (n + 1)).unit.app X) rfl =
      mapπ₀ ((coskAdj (n + 1)).unit.app X) ∘ πZeroEquivπ₀ X x :=
    funext (πZeroEquivπ₀_map ((coskAdj (n + 1)).unit.app X) rfl)
  exact ((πZeroEquivπ₀ ((cosk (n + 1)).obj X) _).bijective.of_comp_iff' _).mp
    (hcomm ▸ (bijective_mapπ₀_coskAdj_unit n X).comp (πZeroEquivπ₀ X x).bijective)

/-- Equivalence `π 0 X x ≃ π 0 ((cosk k).obj X) _` induced by `(coskAdj k).unit.app X` for
`1 ≤ k`. -/
noncomputable def πZeroCoskUnitEquiv {k : ℕ} (hk : 1 ≤ k) (X : SSet.{u}) (x : X _⦋0⦌) :
    π 0 X x ≃ π 0 ((cosk k).obj X) (((coskAdj k).unit.app X).app (op ⦋0⦌) x) :=
  Equiv.ofBijective (π.map ((coskAdj k).unit.app X) rfl) (bijective_π_zero_map_coskAdj_unit hk X x)

/-- Forward evaluation of `πZeroCoskUnitEquiv hk X x` as `π.map ((coskAdj k).unit.app X) rfl`. -/
@[simp, grind =]
theorem πZeroCoskUnitEquiv_apply {k : ℕ} (hk : 1 ≤ k) (X : SSet.{u}) (x : X _⦋0⦌) (a : π 0 X x) :
    dsimp% πZeroCoskUnitEquiv hk X x a = π.map ((coskAdj k).unit.app X) rfl a := rfl

end KanComplex

/-- Above the coskeleton degree (`k < r`), a `k`-coskeletal simplicial set `Y` has a unique
pointed `r`-simplex at any vertex `y` (namely `.const`). -/
theorem subsingleton_ptSimplex_of_isCoskeletal {Y : SSet.{u}} {k r : ℕ}
    [Y.IsCoskeletal k] (hkr : k < r) (y : Y _⦋0⦌) : Subsingleton (Y.PtSimplex r y) := by
  refine ⟨fun p q ↦ ?_⟩; ext : 1
  obtain ⟨_, -, huniq⟩ := existsUnique_boundary_extension_of_isCoskeletal hkr (∂Δ[r].ι ≫ p.map)
  exact (huniq p.map rfl).trans (huniq q.map (q.comm.trans p.comm.symm)).symm

private theorem mk_ptSimplex_eq_one_of_boundary_extension {Y : SSet.{u}} {m : ℕ} {y : Y _⦋0⦌}
    (hExt : ∀ β : (∂Δ[m + 2] : SSet.{u}) ⟶ Y, ∃ σ : Δ[m + 2] ⟶ Y, ∂Δ[m + 2].ι ≫ σ = β)
    (p : Y.PtSimplex (m + 1) y) : KanComplex.π.mk p = 1 := by
  let f : Fin (m + 3) → (Δ[m + 1] ⟶ Y) := fun j ↦ if j = 0 then p.map else const y
  have hf : boundary.IsCompatible f := by
    rw [boundary.isCompatible_iff]; intro j l hjl; dsimp [f]; split_ifs with hj hl hl
    · exact absurd (hj.trans hl.symm) hjl.ne
    · rw [p.δ_map, comp_const]
    · exact absurd hl (Fin.ne_zero_of_lt hjl)
    · rw [comp_const, comp_const]
  obtain ⟨w, hw⟩ := hExt hf.desc
  have hwj (j : Fin (m + 3)) : stdSimplex.δ j ≫ w = f j := by
    rw [← boundary.ι_ι, Category.assoc, hw, hf.ι_desc]
  have rel : p.RelStruct₀ .const :=
    { map := w, δ_castSucc_map := by simpa [f] using hwj 0,
      δ_succ_map := by simpa [f] using hwj 1,
      δ_map_of_lt := fun _ hj ↦ absurd hj (Fin.not_lt_zero _),
      δ_map_of_gt := fun j hj ↦ by
        have hj0 : j ≠ 0 := by rintro rfl; simp at hj
        simpa [f, hj0] using hwj j }
  exact (KanComplex.π.mk_eq_mk_of_homotopy rel.homotopy).symm

/-- Vanishing homotopy range: for any `k`-coskeletal simplicial set `Y`, `k ≤ r`, and vertex
`y : Y _⦋0⦌`, `KanComplex.π r Y y` is a subsingleton. -/
theorem subsingleton_π_of_isCoskeletal {Y : SSet.{u}} {k r : ℕ} [Y.IsCoskeletal k]
    (hkr : k ≤ r) (y : Y _⦋0⦌) : Subsingleton (KanComplex.π r Y y) := by
  obtain hlt | rfl := hkr.lt_or_eq
  · have : Subsingleton (Y.PtSimplex r y) := subsingleton_ptSimplex_of_isCoskeletal hlt y
    exact KanComplex.π.mk_surjective.subsingleton
  · obtain _ | m := k
    · exact (πZeroEquivπ₀ Y y).injective.subsingleton
    · have h1 (a : KanComplex.π (m + 1) Y y) : a = 1 := by
        induction a with | mk p =>
        exact mk_ptSimplex_eq_one_of_boundary_extension
          (fun β ↦ (existsUnique_boundary_extension_of_isCoskeletal
            (Nat.lt_succ_self (m + 1)) β).exists) p
      exact ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩

/-- In the vanishing range `k ≤ r`, `KanComplex.π r Y y` has `1` as its unique element whenever
`Y` is `k`-coskeletal. -/
@[instance_reducible]
def uniquePiOfIsCoskeletal {Y : SSet.{u}} {k r : ℕ} [Y.IsCoskeletal k]
    (hkr : k ≤ r) (y : Y _⦋0⦌) : Unique (KanComplex.π r Y y) where
  default := 1
  uniq a := (subsingleton_π_of_isCoskeletal hkr y).elim a 1

/-- Vanishing homotopy range for `(cosk k).obj X`: for every `r ≥ k` and vertex
`y : ((cosk k).obj X) _⦋0⦌`, `KanComplex.π r ((cosk k).obj X) y` consists of a single element. -/
theorem subsingleton_π_cosk_obj {k r : ℕ} (hkr : k ≤ r) (X : SSet.{u})
    (y : ((cosk k).obj X) _⦋0⦌) : Subsingleton (KanComplex.π r ((cosk k).obj X) y) :=
  subsingleton_π_of_isCoskeletal hkr y

/-- Postnikov truncation isomorphism in positive active degrees: for a Kan complex `X` and `m < n`
(covering every degree `r = m + 1` with `1 ≤ r ≤ n`), `(coskAdj (n + 1)).unit.app X` induces a
group isomorphism on `π (m + 1)`. -/
noncomputable def KanComplex.πCoskSuccPostnikovMulEquiv {n m : ℕ} (hm : m < n)
    (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) :
    KanComplex.π (m + 1) X x ≃*
      KanComplex.π (m + 1) ((cosk (n + 1)).obj X)
        (((coskAdj (n + 1)).unit.app X).app (op ⦋0⦌) x) :=
  KanComplex.πCoskUnitMulEquiv (Nat.succ_le_succ (Nat.succ_le_of_lt hm)) X x

/-- Forward evaluation of `KanComplex.πCoskSuccPostnikovMulEquiv hm X x` as
`KanComplex.π.map ((coskAdj (n + 1)).unit.app X) rfl`. -/
@[simp, grind =]
theorem KanComplex.πCoskSuccPostnikovMulEquiv_apply {n m : ℕ} (hm : m < n)
    (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) (a : KanComplex.π (m + 1) X x) :
    dsimp% KanComplex.πCoskSuccPostnikovMulEquiv hm X x a =
      KanComplex.π.map (X := X) (Y := (cosk (n + 1)).obj X)
        ((coskAdj (n + 1)).unit.app X) rfl a :=
  KanComplex.πCoskUnitMulEquiv_apply _ X x a

/-- Postnikov truncation vanishing above degree `n`: for every `r ≥ n + 1` and vertex `y`,
`KanComplex.π r ((cosk (n + 1)).obj X) y` is trivial. -/
theorem subsingleton_π_cosk_succ_of_lt {n r : ℕ} (hnr : n < r) (X : SSet.{u})
    (y : ((cosk (n + 1)).obj X) _⦋0⦌) : Subsingleton (KanComplex.π r ((cosk (n + 1)).obj X) y) :=
  subsingleton_π_cosk_obj hnr X y

section UnitFibrationCriterion

open modelCategoryQuillen

/-- Right lifting of `Limits.terminal.from X` against `∂Δ[n].ι` is equivalent to every boundary
morphism `∂Δ[n] ⟶ X` extending to `Δ[n] ⟶ X`. -/
theorem hasLiftingProperty_boundary_terminal_iff (n : ℕ) (X : SSet.{u}) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (Limits.terminal.from X) ↔
      ∀ β : (∂Δ[n] : SSet.{u}) ⟶ X, ∃ σ : Δ[n] ⟶ X, ∂Δ[n].ι ≫ σ = β :=
  ⟨fun _ β ↦
    let sq : CommSq β (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (Limits.terminal.from X) (Limits.terminal.from (Δ[n] : SSet.{u})) := ⟨by subsingleton⟩
    ⟨sq.lift, sq.fac_left⟩,
   fun h ↦ ⟨fun {t b} _ ↦
    let ⟨σ, hσ⟩ := h t
    ⟨⟨{ l := σ, fac_left := hσ, fac_right := Subsingleton.elim _ b }⟩⟩⟩⟩

/-- For a Kan complex `X` and `k : ℕ`, `(coskAdj k).unit.app X` is a Kan fibration if and only if
every boundary morphism `∂Δ[k + 1] ⟶ X` extends to `Δ[k + 1] ⟶ X`. -/
theorem fibration_coskAdj_unit_iff_forall_boundary_extension (k : ℕ) (X : SSet.{u})
    [KanComplex X] :
    HomotopicalAlgebra.Fibration ((coskAdj k).unit.app X) ↔
      ∀ β : (∂Δ[k + 1] : SSet.{u}) ⟶ X, ∃ σ : Δ[k + 1] ⟶ X, ∂Δ[k + 1].ι ≫ σ = β := by
  have hornLE (n : ℕ) (i : Fin (n + 2)) :
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 1] :=
    (stdSimplex.le_boundary_iff _).mpr fun htop ↦
      objEquiv_symm_notMem_horn_of_isIso i (𝟙 ⦋n + 1⦌) (by rw [htop]; trivial)
  constructor
  · intro _ β
    obtain ⟨b, hb, -⟩ := existsUnique_boundary_extension_of_isCoskeletal
      (r := k + 1) (Nat.lt_succ_self k) (β ≫ (coskAdj k).unit.app X)
    let j : (Λ[k + 1, 0] : SSet.{u}) ⟶ ∂Δ[k + 1] := Subcomplex.homOfLE (hornLE k 0)
    have sq : CommSq (j ≫ β) Λ[k + 1, 0].ι ((coskAdj k).unit.app X) b :=
      ⟨by rw [Category.assoc, ← hb, ← Category.assoc]; rfl⟩
    refine ⟨sq.lift, postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k) ?_⟩
    rw [Category.assoc, sq.fac_right, hb]
  · intro hExt; rw [fibration_iff]; intro _ _ _ hJ
    simp only [J, MorphismProperty.iSup_iff] at hJ
    obtain ⟨m, hJ⟩ := hJ; cases hJ with
    | mk i =>
      refine ⟨fun {a b} sq ↦ ?_⟩
      let a' : (Λ[m + 1, i] : SSet.{u}) ⟶ X := a
      let b' : Δ[m + 1] ⟶ (cosk k).obj X := b
      rcases lt_trichotomy (m + 1) (k + 1) with hlt | heq | hgt
      · have hmk : m + 1 ≤ k := Nat.le_of_lt_succ hlt
        let σ : Δ[m + 1] ⟶ X :=
          yonedaEquiv.symm ((coskUnitAppEquivOfLE hmk X).symm (yonedaEquiv b'))
        have hσ : σ ≫ (coskAdj k).unit.app X = b' := liftStdSimplex_comp_unit hmk X b'
        have : (Λ[m + 1, i] : SSet.{u}).HasDimensionLE k :=
          (Λ[m + 1, i] : SSet.{u}).hasDimensionLT_of_le (m + 1) (k + 1) (Nat.le_of_lt hlt)
        have ha : Λ[m + 1, i].ι ≫ σ = a' :=
          postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := k)
            (by rw [Category.assoc, hσ]; exact sq.w.symm)
        exact ⟨⟨{ l := σ, fac_left := ha, fac_right := hσ }⟩⟩
      · have hmk : m = k := Nat.succ.inj heq; subst hmk
        obtain ⟨σ, hσ⟩ := hExt (coskHomStdSimplexEquivBoundaryHom m X b')
        have hβ := coskHomStdSimplexEquivBoundaryHom_comp_unit m X b'
        let j : (Λ[m + 1, i] : SSet.{u}) ⟶ ∂Δ[m + 1] := Subcomplex.homOfLE (hornLE m i)
        have hj : j ≫ ∂Δ[m + 1].ι = Λ[m + 1, i].ι := rfl
        have ha : Λ[m + 1, i].ι ≫ σ = a' :=
          postcomp_coskAdj_unit_injective_of_hasDimensionLE (k := m) (by
            rw [← hj, Category.assoc j, hσ, Category.assoc, hβ, ← Category.assoc, hj]
            exact sq.w.symm)
        obtain ⟨_, -, huniq⟩ := existsUnique_boundary_extension_of_isCoskeletal
          (r := m + 1) (Nat.lt_succ_self m) (∂Δ[m + 1].ι ≫ b')
        exact ⟨⟨{ l := σ, fac_left := ha, fac_right :=
          (huniq _ (by dsimp; rw [← Category.assoc, hσ, hβ])).trans (huniq b' rfl).symm }⟩⟩
      · obtain ⟨σ, hσ⟩ := KanComplex.hornFilling a'
        obtain ⟨_, -, huniq⟩ := existsUnique_horn_extension_of_isCoskeletal (k := k)
          (m := m + 1) (by omega) i (a' ≫ (coskAdj k).unit.app X)
        exact ⟨⟨{ l := σ, fac_left := hσ.symm, fac_right :=
          (huniq _ (by dsimp; rw [← Category.assoc, ← hσ])).trans (huniq b' sq.w.symm).symm }⟩⟩

/-- Kan fibration criterion for coskeleton units: for a Kan complex `X` and `k : ℕ`,
`(coskAdj k).unit.app X` is a Kan fibration if and only if `Limits.terminal.from X` has the right
lifting property with respect to `∂Δ[k + 1].ι : ∂Δ[k + 1] ⟶ Δ[k + 1]`. -/
theorem fibration_coskAdj_unit_iff (k : ℕ) (X : SSet.{u}) [KanComplex X] :
    HomotopicalAlgebra.Fibration ((coskAdj k).unit.app X) ↔
      HasLiftingProperty (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι
        (Limits.terminal.from X) :=
  (fibration_coskAdj_unit_iff_forall_boundary_extension k X).trans
    (hasLiftingProperty_boundary_terminal_iff (k + 1) X).symm

/-- When `1 ≤ k`, `X` is a Kan complex, and `(coskAdj k).unit.app X` is a Kan fibration,
`KanComplex.π k X x` has a single element at every vertex `x : X _⦋0⦌`. -/
theorem subsingleton_π_of_fibration_coskAdj_unit {k : ℕ} (hk : 1 ≤ k) (X : SSet.{u})
    [KanComplex X] [HomotopicalAlgebra.Fibration ((coskAdj k).unit.app X)] (x : X _⦋0⦌) :
    Subsingleton (KanComplex.π k X x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hExt := (fibration_coskAdj_unit_iff_forall_boundary_extension (m + 1) X).mp inferInstance
  have h1 (a : KanComplex.π (m + 1) X x) : a = 1 := by
    induction a with | mk p => exact mk_ptSimplex_eq_one_of_boundary_extension hExt p
  exact ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩

/-- On `nerve (SingleObj (Multiplicative ℤ))`, the stage-`2` coskeleton unit is an isomorphism
because nerves of categories are `2`-coskeletal. -/
instance instIsIsoCoskAdjTwoUnitNerveSingleObjInt :
    IsIso ((coskAdj 2).unit.app (nerve (SingleObj (Multiplicative ℤ)))) := inferInstance

/-- On `nerve (SingleObj (Multiplicative ℤ))`, the stage-`2` coskeleton unit is a Kan fibration. -/
theorem fibration_coskAdj_two_unit_nerve_singleObj_int :
    HomotopicalAlgebra.Fibration ((coskAdj 2).unit.app (nerve (SingleObj (Multiplicative ℤ)))) :=
  inferInstance

/-- Explicit group isomorphism identifying `KanComplex.π 1` of the stage-`2` coskeleton
`((cosk 2).obj (nerve (SingleObj (Multiplicative ℤ))))` with `Multiplicative ℤ`. -/
@[no_expose]
noncomputable def πOneCoskTwoNerveSingleObjIntMulEquiv :
    KanComplex.π 1 ((cosk 2).obj (nerve (SingleObj (Multiplicative ℤ))))
      (((coskAdj 2).unit.app (nerve (SingleObj (Multiplicative ℤ)))).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ)))) ≃*
      Multiplicative ℤ :=
  (KanComplex.π.mulEquivOfIso
    (SimplicialObject.isoCoskOfIsCoskeletal (nerve (SingleObj (Multiplicative ℤ))) 2)
    rfl).symm.trans nerve.singleObjMultiplicativeIntπ₁MulEquiv

/-- Evaluation of `πOneCoskTwoNerveSingleObjIntMulEquiv` on a loop class `KanComplex.π.mk q`. -/
@[simp, grind =]
theorem πOneCoskTwoNerveSingleObjIntMulEquiv_mk
    (q : ((cosk 2).obj (nerve (SingleObj (Multiplicative ℤ)))).PtSimplex 1
      (((coskAdj 2).unit.app (nerve (SingleObj (Multiplicative ℤ)))).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))) :
    dsimp% πOneCoskTwoNerveSingleObjIntMulEquiv (KanComplex.π.mk q) =
      nerve.edgeElem (yonedaEquiv (q.map ≫
        (SimplicialObject.isoCoskOfIsCoskeletal
          (nerve (SingleObj (Multiplicative ℤ))) 2).inv)) := by
  let e := SimplicialObject.isoCoskOfIsCoskeletal (nerve (SingleObj (Multiplicative ℤ))) 2
  have h := (KanComplex.π.mulEquivOfIso_symm_apply
    (x := (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ)) :
      (nerve (SingleObj (Multiplicative ℤ))) _⦋0⦌)) e rfl (KanComplex.π.mk q)).trans
    (KanComplex.π.map_mk e.inv _ q)
  exact (congrArg nerve.singleObjMultiplicativeIntπ₁MulEquiv h).trans
    (nerve.singleObjMultiplicativeIntπ₁MulEquiv_mk _)

/-- `KanComplex.π 1` of `(cosk 2).obj (nerve (SingleObj (Multiplicative ℤ)))` is nontrivial. -/
instance instNontrivialPiOneCoskTwoNerveSingleObjInt :
    Nontrivial (KanComplex.π 1 ((cosk 2).obj (nerve (SingleObj (Multiplicative ℤ))))
      (((coskAdj 2).unit.app (nerve (SingleObj (Multiplicative ℤ)))).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))) :=
  πOneCoskTwoNerveSingleObjIntMulEquiv.toEquiv.nontrivial

/-- `KanComplex.π 1` of `nerve (SingleObj (Multiplicative ℤ))` is nontrivial. -/
instance instNontrivialPiOneNerveSingleObjInt :
    Nontrivial (KanComplex.π 1 (nerve (SingleObj (Multiplicative ℤ)))
      (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ)))) :=
  nerve.singleObjMultiplicativeIntπ₁MulEquiv.toEquiv.nontrivial

/-- At stage `1`, `KanComplex.π 1` of `(cosk 1).obj (nerve (SingleObj (Multiplicative ℤ)))` is
trivial (a subsingleton). -/
theorem subsingleton_π_one_cosk_one_nerve_singleObj_int
    (y : ((cosk 1).obj (nerve (SingleObj (Multiplicative ℤ)))) _⦋0⦌) :
    Subsingleton (KanComplex.π 1 ((cosk 1).obj (nerve (SingleObj (Multiplicative ℤ)))) y) :=
  subsingleton_π_cosk_obj le_rfl _ y

/-- Sharpness of the Kan fibration criterion: on `nerve (SingleObj (Multiplicative ℤ))`, the
stage-`1` coskeleton unit `(coskAdj 1).unit.app _` is not a Kan fibration. -/
theorem not_fibration_coskAdj_one_unit_nerve_singleObj_int :
    ¬ HomotopicalAlgebra.Fibration
      ((coskAdj 1).unit.app (nerve (SingleObj (Multiplicative ℤ)))) := by
  intro hFib
  exact not_subsingleton _ (@subsingleton_π_of_fibration_coskAdj_unit.{0} 1 le_rfl
    (nerve (SingleObj (Multiplicative ℤ))) inferInstance hFib
    (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))))

end UnitFibrationCriterion

end SSet
