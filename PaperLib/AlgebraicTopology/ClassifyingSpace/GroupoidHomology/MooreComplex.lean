module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.GroupoidHomology.Pushforward
public import PaperLib.Topology.CategoryTheory.InducedCategory
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Data.ZMod.Basic

/-!
# Matui Simplicial Object, Moore Complex, and Étale Groupoid Homology

Covariant Matui simplicial abelian groups, alternating face-map (Moore) chain complexes, and Matui
groupoid homology for Hausdorff étale topological categories and groupoids, together with unit
groupoid computations and explicit nontrivial witnesses:

1. **Matui simplicial object, Moore complex, and homology**: for any étale topological category
   `C` with Hausdorff total-arrow space `Quiver.Total C` and any discrete topological abelian
   group `M`, `PaperLib.AlgebraicTopology.matuiSimplicialObj C M` is the covariant simplicial
   object in `AddCommGrpCat` sending `[n]` to `C_c((TauCeti.topologicalNerve C) _⦋n⦌, M)`
   and simplicial operators to `PaperLib.CompactlySupportedContinuousMap.pushforwardHom`. Its
   alternating face-map complex is `PaperLib.AlgebraicTopology.matuiMooreComplex C M`, and its
   `n`-th homology is `PaperLib.AlgebraicTopology.matuiHomology C M n`.
2. **Unit groupoid vanishing and degree-zero computation**: for any Hausdorff space `X`,
   `PaperLib.UnitGroupoid.topologicalNerveIsoConst X` identifies
   `TauCeti.topologicalNerve (Discrete X)` with the constant simplicial space on `X`, inducing
   isomorphisms `PaperLib.AlgebraicTopology.matuiSimplicialObjUnitGroupoidIsoConst` and
   `PaperLib.AlgebraicTopology.matuiMooreComplexUnitGroupoidIsoAlternatingConst`. Consequently,
   `PaperLib.AlgebraicTopology.matuiHomology (Discrete X) M 0` is isomorphic to `C_c(X, M)`
   (and `C(X, M)` when `X` is compact), while
   `PaperLib.AlgebraicTopology.isZero_matuiHomology_unitGroupoid` shows
   `H_n(\mathrm{Discrete}\;X; M) = 0` for all `n ≠ 0`.
3. **Positive and negative witnesses**:
   `PaperLib.AlgebraicTopology.exists_nontrivial_matuiHomology_discrete_bool` certifies
   `Nontrivial (matuiHomology (Discrete Bool) ℤ 0)` alongside higher-degree vanishing, whereas
   `PaperLib.AlgebraicTopology.nontrivial_matuiHomology_one_singleObj_zmod_two` proves that
   `matuiHomology (SingleObj (Multiplicative (ZMod 2))) ℤ 1` is nonzero via the parity
   functional on the indicator `1`-cycle at `1 ∈ ℤ/2ℤ`.

## Main declarations

- `PaperLib.AlgebraicTopology.matuiSimplicialObj`,
  `PaperLib.AlgebraicTopology.matuiSimplicialObj_obj`,
  `PaperLib.AlgebraicTopology.matuiSimplicialObj_map`,
  `PaperLib.AlgebraicTopology.matuiSimplicialObj_map_apply`,
  `PaperLib.AlgebraicTopology.matuiSimplicialObj_δ`.
- `PaperLib.AlgebraicTopology.matuiMooreComplex`,
  `PaperLib.AlgebraicTopology.matuiMooreComplex_def`,
  `PaperLib.AlgebraicTopology.matuiHomology`,
  `PaperLib.AlgebraicTopology.matuiHomology_def`.
- `PaperLib.UnitGroupoid.instT2SpaceTotal`,
  `PaperLib.UnitGroupoid.topologicalNerveIsoConst`,
  `PaperLib.UnitGroupoid.topologicalNerveIsoConst_def`,
  `PaperLib.UnitGroupoid.topologicalNerveIsoConst_hom_app_apply`,
  `PaperLib.UnitGroupoid.topologicalNerveIsoConst_inv_app_apply`.
- `PaperLib.OneObjectGroupoid.instT2SpaceTotal`.
- `PaperLib.AlgebraicTopology.matuiSimplicialObjUnitGroupoidIsoConst`,
  `PaperLib.AlgebraicTopology.matuiSimplicialObjUnitGroupoidIsoConst_hom_app_apply`,
  `PaperLib.AlgebraicTopology.matuiSimplicialObjUnitGroupoidIsoConst_inv_app_apply`,
  `PaperLib.AlgebraicTopology.matuiMooreComplexUnitGroupoidIsoAlternatingConst`,
  `PaperLib.AlgebraicTopology.matuiMooreComplexUnitGroupoidIsoAlternatingConst_def`,
  `PaperLib.AlgebraicTopology.matuiHomologyZeroIsoUnitGroupoid`,
  `PaperLib.AlgebraicTopology.matuiHomologyZeroIsoUnitGroupoid_def`,
  `PaperLib.AlgebraicTopology.matuiHomologyZeroIsoUnitGroupoidCompact`,
  `PaperLib.AlgebraicTopology.matuiHomologyZeroIsoUnitGroupoidCompact_def`,
  `PaperLib.AlgebraicTopology.isZero_matuiHomology_unitGroupoid`.
- `PaperLib.AlgebraicTopology.exists_nontrivial_matuiHomology_discrete_bool`,
  `PaperLib.AlgebraicTopology.nontrivial_matuiHomology_one_singleObj_zmod_two`.

## References

- H. Matui, *Homology and topological full groups of étale groupoids on totally disconnected
  spaces*, Proceedings of the London Mathematical Society (2012), doi:10.1112/plms/pdr029.
- M. Crainic and I. Moerdijk, *A homology theory for étale groupoids*, Journal für die reine und
  angewandte Mathematik (2000), doi:10.1515/crll.2000.029.
- P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, 2009,
  doi:10.1007/978-3-0346-0189-4.
- S. Mac Lane and I. Moerdijk, *Sheaves in geometry and logic: A first introduction to topos
  theory*, Springer, 1992, doi:10.1007/978-1-4612-0927-0.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Topology AlgebraicTopology
open scoped CompactlySupported Simplicial

universe u v w

namespace PaperLib.UnitGroupoid

/-- Total arrows of the unit groupoid `Discrete X` are Hausdorff whenever `X` is Hausdorff. -/
scoped instance instT2SpaceTotal (X : Type u) [TopologicalSpace X] [T2Space X] :
    T2Space (Quiver.Total (Discrete X)) :=
  (TauCeti.UnitGroupoid.arrowHomeomorph X).symm.t2Space

/-- Canonical isomorphism in `SimplicialObject TopCat` between the topological nerve of the unit
groupoid `Discrete X` and the constant simplicial space on `X`. -/
def topologicalNerveIsoConst (X : Type u) [TopologicalSpace X] :
    TauCeti.topologicalNerve (Discrete X) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of X) where
  hom :=
    { app := fun Δ ↦ TopCat.ofHom
        ⟨fun F ↦ (F.obj 0).as,
          ((TauCeti.UnitGroupoid.objectHomeomorph X).continuous.comp
            (ComposableArrows.continuous_obj
              IsTopologicalCategory.continuous_source 0)).congr
            fun F ↦ TauCeti.UnitGroupoid.objectHomeomorph_apply X (F.obj 0)⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun F ↦
        (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le _)))).symm }
  inv :=
    { app := fun Δ ↦ TopCat.ofHom
        ⟨fun x ↦ (Functor.const (Fin (Δ.unop.len + 1))).obj (Discrete.mk x),
          ComposableArrows.continuous_iff.mpr fun _ _ _ ↦
            ((TauCeti.UnitGroupoid.arrowHomeomorph X).symm.continuous).congr fun _ ↦ by
              rw [ComposableArrows.totalArrow_def,
                TauCeti.UnitGroupoid.arrowHomeomorph_symm_apply]
              exact Quiver.Total.ext rfl rfl (by subsingleton)⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }
  hom_inv_id := NatTrans.ext <| funext fun _ ↦ TopCat.ext fun F ↦
    ComposableArrows.ext
      (fun i ↦ Discrete.ext (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le i)))))
      (fun _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := NatTrans.ext (funext fun _ ↦ TopCat.ext fun _ ↦ rfl)

/-- Definitional unfolding of `PaperLib.UnitGroupoid.topologicalNerveIsoConst`. -/
theorem topologicalNerveIsoConst_def (X : Type u) [TopologicalSpace X] :
    topologicalNerveIsoConst X =
      { hom :=
          { app := fun Δ ↦ TopCat.ofHom
              ⟨fun F ↦ (F.obj 0).as,
                ((TauCeti.UnitGroupoid.objectHomeomorph X).continuous.comp
                  (ComposableArrows.continuous_obj
                    IsTopologicalCategory.continuous_source 0)).congr
                  fun F ↦ TauCeti.UnitGroupoid.objectHomeomorph_apply X (F.obj 0)⟩
            naturality := fun _ _ _ ↦ TopCat.ext fun F ↦
              (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le _)))).symm }
        inv :=
          { app := fun Δ ↦ TopCat.ofHom
              ⟨fun x ↦ (Functor.const (Fin (Δ.unop.len + 1))).obj (Discrete.mk x),
                ComposableArrows.continuous_iff.mpr fun _ _ _ ↦
                  ((TauCeti.UnitGroupoid.arrowHomeomorph X).symm.continuous).congr fun _ ↦ by
                    rw [ComposableArrows.totalArrow_def,
                      TauCeti.UnitGroupoid.arrowHomeomorph_symm_apply]
                    exact Quiver.Total.ext rfl rfl (by subsingleton)⟩
            naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }
        hom_inv_id := NatTrans.ext <| funext fun _ ↦ TopCat.ext fun F ↦
          ComposableArrows.ext
            (fun i ↦ Discrete.ext (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le i)))))
            (fun _ _ ↦ Subsingleton.elim _ _)
        inv_hom_id := NatTrans.ext (funext fun _ ↦ TopCat.ext fun _ ↦ rfl) } := by
  rfl

/-- Applying the forward component of `topologicalNerveIsoConst X` reads the initial vertex. -/
@[grind =]
theorem topologicalNerveIsoConst_hom_app_apply {X : Type u} [TopologicalSpace X]
    (Δ : SimplexCategoryᵒᵖ) (F : ComposableArrows (Discrete X) Δ.unop.len) :
    ((topologicalNerveIsoConst X).hom.app Δ) F = (F.obj 0).as := by
  rfl

/-- Applying the inverse component of `topologicalNerveIsoConst X` produces the constant simplex. -/
@[grind =]
theorem topologicalNerveIsoConst_inv_app_apply {X : Type u} [TopologicalSpace X]
    (Δ : SimplexCategoryᵒᵖ) (x : X) :
    ((topologicalNerveIsoConst X).inv.app Δ) x =
      (Functor.const (Fin (Δ.unop.len + 1))).obj (Discrete.mk x) := by
  rfl

end PaperLib.UnitGroupoid

namespace PaperLib.OneObjectGroupoid

/-- Total arrows of the one-object groupoid `SingleObj G` are Hausdorff whenever `G` is
Hausdorff. -/
scoped instance instT2SpaceTotal (G : Type u) [TopologicalSpace G] [T2Space G] :
    T2Space (Quiver.Total (SingleObj G)) :=
  (TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm.t2Space

end PaperLib.OneObjectGroupoid

namespace PaperLib.AlgebraicTopology

open scoped PaperLib.CategoryTheory.ComposableArrows PaperLib.CategoryTheory.SimplicialObject
  PaperLib.UnitGroupoid PaperLib.OneObjectGroupoid

section General

variable (C : Type u) [Category.{v} C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
  [IsTopologicalCategory C] [IsEtaleCategory C] [T2Space (Quiver.Total C)]
  (M : Type w) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]

/-- The covariant Matui simplicial abelian group `C_c(N_•(C), M)` attached to a Hausdorff étale
topological category `C` and discrete topological abelian group `M`, sending simplicial operators
to fiber-sum pushforwards. -/
@[expose] noncomputable def matuiSimplicialObj : SimplicialObject AddCommGrpCat.{max u v w} where
  obj Δ := AddCommGrpCat.of C_c((TauCeti.topologicalNerve C).obj Δ, M)
  map f :=
    AddCommGrpCat.ofHom
      (PaperLib.CompactlySupportedContinuousMap.pushforwardHom
        (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
          C f.unop))
  map_id Δ := by
    rw [← AddCommGrpCat.ofHom_id]
    refine congrArg AddCommGrpCat.ofHom ?_
    refine (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_congr
      (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
        C (𝟙 Δ).unop)
      IsOpenEmbedding.id.isLocalHomeomorph fun x ↦
        ConcreteCategory.congr_hom ((TauCeti.topologicalNerve C).map_id Δ) x).trans
      (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_id
        IsOpenEmbedding.id.isLocalHomeomorph)
  map_comp {Δ Δ' Δ''} f g := by
    rw [← AddCommGrpCat.ofHom_comp]
    refine congrArg AddCommGrpCat.ofHom ?_
    refine (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_congr
      (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
        C (f ≫ g).unop)
      ((PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
          C g.unop).comp
        (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
          C f.unop))
      fun x ↦ ConcreteCategory.congr_hom ((TauCeti.topologicalNerve C).map_comp f g) x).trans ?_
    exact PaperLib.CompactlySupportedContinuousMap.pushforwardHom_comp
      (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map C f.unop)
      (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map C g.unop)

variable {C M}

/-- Object level of `PaperLib.AlgebraicTopology.matuiSimplicialObj`. -/
@[simp, grind =]
theorem matuiSimplicialObj_obj (Δ : SimplexCategoryᵒᵖ) :
    (matuiSimplicialObj C M).obj Δ =
      AddCommGrpCat.of C_c(TopCat.of (ComposableArrows C Δ.unop.len), M) := by
  rfl

/-- Morphism action of `PaperLib.AlgebraicTopology.matuiSimplicialObj` via fiber-sum
pushforward. -/
@[simp, grind =]
theorem matuiSimplicialObj_map {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    (matuiSimplicialObj C M).map f =
      AddCommGrpCat.ofHom
        (PaperLib.CompactlySupportedContinuousMap.pushforwardHom
          (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
            C f.unop)) := by
  rfl

/-- Pointwise action of a simplicial operator in `PaperLib.AlgebraicTopology.matuiSimplicialObj`
on a compactly supported function. -/
theorem matuiSimplicialObj_map_apply {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (φ : C_c((TauCeti.topologicalNerve C).obj Δ, M)) :
    (matuiSimplicialObj C M).map f φ =
      PaperLib.CompactlySupportedContinuousMap.pushforward
        (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
          C f.unop) φ := by
  change PaperLib.CompactlySupportedContinuousMap.pushforwardHom
      (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
        C f.unop) φ = _
  exact PaperLib.CompactlySupportedContinuousMap.pushforwardHom_apply _ φ

/-- Face maps of `PaperLib.AlgebraicTopology.matuiSimplicialObj` as fiber-sum pushforwards along
nerve face maps. -/
theorem matuiSimplicialObj_δ {n : ℕ} (i : Fin (n + 2)) :
    (matuiSimplicialObj C M).δ i =
      AddCommGrpCat.ofHom
        (PaperLib.CompactlySupportedContinuousMap.pushforwardHom
          (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_δ
            C i)) := by
  rfl

variable (C M)

/-- The alternating face-map (Moore) chain complex of
`PaperLib.AlgebraicTopology.matuiSimplicialObj C M`. -/
@[expose] noncomputable def matuiMooreComplex : ChainComplex AddCommGrpCat.{max u v w} ℕ :=
  (alternatingFaceMapComplex AddCommGrpCat).obj (matuiSimplicialObj C M)

variable {C M}

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.matuiMooreComplex`. -/
theorem matuiMooreComplex_def :
    matuiMooreComplex C M =
      (alternatingFaceMapComplex AddCommGrpCat).obj (matuiSimplicialObj C M) := by
  rfl

variable (C M)

/-- The `n`-th Matui groupoid homology of a Hausdorff étale topological category `C` with
coefficients in a discrete topological abelian group `M`. -/
@[expose] noncomputable def matuiHomology (n : ℕ) : AddCommGrpCat.{max u v w} :=
  (matuiMooreComplex C M).homology n

variable {C M}

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.matuiHomology`. -/
theorem matuiHomology_def (n : ℕ) :
    matuiHomology C M n = (matuiMooreComplex C M).homology n := by
  rfl

end General

section UnitGroupoid

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  {M : Type w} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]

/-- Isomorphism between the Matui simplicial abelian group of the unit groupoid `Discrete X` and
the constant simplicial abelian group on `C_c(X, M)`. -/
noncomputable def matuiSimplicialObjUnitGroupoidIsoConst :
    matuiSimplicialObj (Discrete X) M ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of C_c(X, M)) where
  hom :=
    { app := fun Δ ↦
        let e : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ) ≃ₜ X :=
          TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)
        AddCommGrpCat.ofHom
          (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.isLocalHomeomorph)
      naturality := fun {Δ Δ'} f ↦ by
        let e : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ) ≃ₜ X :=
          TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)
        let e' : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ') ≃ₜ X :=
          TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ')
        change AddCommGrpCat.ofHom
              (PaperLib.CompactlySupportedContinuousMap.pushforwardHom
                (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
                  (Discrete X) f.unop)) ≫
            AddCommGrpCat.ofHom
              (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e'.isLocalHomeomorph) =
          AddCommGrpCat.ofHom
            (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.isLocalHomeomorph) ≫
            𝟙 (AddCommGrpCat.of C_c(X, M))
        rw [Category.comp_id, ← AddCommGrpCat.ofHom_comp]
        refine congrArg AddCommGrpCat.ofHom ?_
        refine (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_comp _ _).symm.trans ?_
        refine PaperLib.CompactlySupportedContinuousMap.pushforwardHom_congr _ _ fun F ↦ ?_
        exact ConcreteCategory.congr_hom
          ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).hom.naturality f) F }
  inv :=
    { app := fun Δ ↦
        let e : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ) ≃ₜ X :=
          TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)
        AddCommGrpCat.ofHom
          (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.symm.isLocalHomeomorph)
      naturality := fun {Δ Δ'} f ↦ by
        let e : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ) ≃ₜ X :=
          TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)
        let e' : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ') ≃ₜ X :=
          TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ')
        change 𝟙 (AddCommGrpCat.of C_c(X, M)) ≫
            AddCommGrpCat.ofHom
              (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e'.symm.isLocalHomeomorph) =
          AddCommGrpCat.ofHom
              (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.symm.isLocalHomeomorph) ≫
            AddCommGrpCat.ofHom
              (PaperLib.CompactlySupportedContinuousMap.pushforwardHom
                (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map
                  (Discrete X) f.unop))
        rw [Category.id_comp, ← AddCommGrpCat.ofHom_comp]
        refine congrArg AddCommGrpCat.ofHom ?_
        refine (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_congr
          _ _ fun x ↦ ?_).trans
          (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_comp _ _)
        exact ConcreteCategory.congr_hom
          ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).inv.naturality f) x }
  hom_inv_id := by
    refine NatTrans.ext <| funext fun Δ ↦ ?_
    let e : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ) ≃ₜ X :=
      TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)
    change AddCommGrpCat.ofHom
        (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.isLocalHomeomorph) ≫
      AddCommGrpCat.ofHom
        (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.symm.isLocalHomeomorph) =
      𝟙 (AddCommGrpCat.of C_c((TauCeti.topologicalNerve (Discrete X)).obj Δ, M))
    rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_id]
    refine congrArg AddCommGrpCat.ofHom ?_
    refine (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_comp _ _).symm.trans ?_
    refine (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_congr _
      IsOpenEmbedding.id.isLocalHomeomorph fun x ↦ e.symm_apply_apply x).trans ?_
    exact PaperLib.CompactlySupportedContinuousMap.pushforwardHom_id
      IsOpenEmbedding.id.isLocalHomeomorph
  inv_hom_id := by
    refine NatTrans.ext <| funext fun Δ ↦ ?_
    let e : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ) ≃ₜ X :=
      TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)
    change AddCommGrpCat.ofHom
        (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.symm.isLocalHomeomorph) ≫
      AddCommGrpCat.ofHom
        (PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.isLocalHomeomorph) =
      𝟙 (AddCommGrpCat.of C_c(X, M))
    rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_id]
    refine congrArg AddCommGrpCat.ofHom ?_
    refine (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_comp _ _).symm.trans ?_
    refine (PaperLib.CompactlySupportedContinuousMap.pushforwardHom_congr _
      IsOpenEmbedding.id.isLocalHomeomorph fun x ↦ e.apply_symm_apply x).trans ?_
    exact PaperLib.CompactlySupportedContinuousMap.pushforwardHom_id
      IsOpenEmbedding.id.isLocalHomeomorph

/-- Forward evaluation of `matuiSimplicialObjUnitGroupoidIsoConst` at a simplex `Δ` composes with
the constant-simplex section. -/
theorem matuiSimplicialObjUnitGroupoidIsoConst_hom_app_apply (Δ : SimplexCategoryᵒᵖ)
    (φ : C_c((TauCeti.topologicalNerve (Discrete X)).obj Δ, M)) :
    (matuiSimplicialObjUnitGroupoidIsoConst (X := X) (M := M)).hom.app Δ φ =
      φ.comp
        (TopCat.homeoOfIso
          ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)).symm.toCocompactMap := by
  let e : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ) ≃ₜ X :=
    TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)
  change PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.isLocalHomeomorph φ = _
  rw [PaperLib.CompactlySupportedContinuousMap.pushforwardHom_apply,
    PaperLib.CompactlySupportedContinuousMap.pushforward_homeomorph]

/-- Inverse evaluation of `matuiSimplicialObjUnitGroupoidIsoConst` at a simplex `Δ` composes with
the initial-vertex projection. -/
theorem matuiSimplicialObjUnitGroupoidIsoConst_inv_app_apply (Δ : SimplexCategoryᵒᵖ)
    (ψ : C_c(X, M)) :
    (matuiSimplicialObjUnitGroupoidIsoConst (X := X) (M := M)).inv.app Δ ψ =
      ψ.comp
        (TopCat.homeoOfIso
          ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)).toCocompactMap := by
  let e : ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ) ≃ₜ X :=
    TopCat.homeoOfIso ((PaperLib.UnitGroupoid.topologicalNerveIsoConst X).app Δ)
  change PaperLib.CompactlySupportedContinuousMap.pushforwardHom e.symm.isLocalHomeomorph ψ = _
  rw [PaperLib.CompactlySupportedContinuousMap.pushforwardHom_apply,
    PaperLib.CompactlySupportedContinuousMap.pushforward_homeomorph]
  rfl

/-- Isomorphism between the Matui Moore complex of `Discrete X` and the alternating constant
chain complex on `C_c(X, M)`. -/
noncomputable def matuiMooreComplexUnitGroupoidIsoAlternatingConst :
    matuiMooreComplex (Discrete X) M ≅
      ChainComplex.alternatingConst.obj (AddCommGrpCat.of C_c(X, M)) :=
  (alternatingFaceMapComplex AddCommGrpCat).mapIso matuiSimplicialObjUnitGroupoidIsoConst ≪≫
    alternatingFaceMapComplexConst.app (AddCommGrpCat.of C_c(X, M))

/-- Definitional unfolding of `matuiMooreComplexUnitGroupoidIsoAlternatingConst`. -/
theorem matuiMooreComplexUnitGroupoidIsoAlternatingConst_def :
    matuiMooreComplexUnitGroupoidIsoAlternatingConst (X := X) (M := M) =
      (alternatingFaceMapComplex AddCommGrpCat).mapIso matuiSimplicialObjUnitGroupoidIsoConst ≪≫
        alternatingFaceMapComplexConst.app (AddCommGrpCat.of C_c(X, M)) := by
  rfl

/-- Degree-zero Matui homology of the unit groupoid `Discrete X` is isomorphic to `C_c(X, M)`. -/
noncomputable def matuiHomologyZeroIsoUnitGroupoid :
    matuiHomology (Discrete X) M 0 ≅ AddCommGrpCat.of C_c(X, M) :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.down ℕ) 0).mapIso
      matuiMooreComplexUnitGroupoidIsoAlternatingConst ≪≫
    ChainComplex.alternatingConstHomologyZero (AddCommGrpCat.of C_c(X, M))

/-- Definitional unfolding of `matuiHomologyZeroIsoUnitGroupoid`. -/
theorem matuiHomologyZeroIsoUnitGroupoid_def :
    matuiHomologyZeroIsoUnitGroupoid (X := X) (M := M) =
      (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.down ℕ) 0).mapIso
          matuiMooreComplexUnitGroupoidIsoAlternatingConst ≪≫
        ChainComplex.alternatingConstHomologyZero (AddCommGrpCat.of C_c(X, M)) := by
  rfl

/-- When `X` is compact Hausdorff, degree-zero Matui homology of `Discrete X` is isomorphic to
the group `C(X, M)` of all continuous maps `X → M`. -/
noncomputable def matuiHomologyZeroIsoUnitGroupoidCompact [CompactSpace X] :
    matuiHomology (Discrete X) M 0 ≅ AddCommGrpCat.of C(X, M) :=
  let e : C_c(X, M) ≃+ C(X, M) :=
    { CompactlySupportedContinuousMap.continuousMapEquiv.symm with map_add' := fun _ _ ↦ rfl }
  matuiHomologyZeroIsoUnitGroupoid ≪≫ e.toAddCommGrpIso

/-- Definitional unfolding of `matuiHomologyZeroIsoUnitGroupoidCompact`. -/
theorem matuiHomologyZeroIsoUnitGroupoidCompact_def [CompactSpace X] :
    matuiHomologyZeroIsoUnitGroupoidCompact (X := X) (M := M) =
      matuiHomologyZeroIsoUnitGroupoid ≪≫
        ({ CompactlySupportedContinuousMap.continuousMapEquiv.symm with
            map_add' := fun _ _ ↦ rfl } : C_c(X, M) ≃+ C(X, M)).toAddCommGrpIso := by
  rfl

/-- All positive-degree Matui homology groups of a Hausdorff unit groupoid `Discrete X` vanish. -/
theorem isZero_matuiHomology_unitGroupoid {n : ℕ} (hn : n ≠ 0) :
    IsZero (matuiHomology (Discrete X) M n) :=
  ((ChainComplex.alternatingConst_exactAt (AddCommGrpCat.of C_c(X, M)) n hn).of_iso
    matuiMooreComplexUnitGroupoidIsoAlternatingConst.symm).isZero_homology

end UnitGroupoid

section Witnesses

/-- Finite unit groupoid witness: `matuiHomology (Discrete Bool) ℤ 0` is nontrivial, while
all positive degrees vanish. -/
theorem exists_nontrivial_matuiHomology_discrete_bool :
    Nontrivial (matuiHomology (Discrete Bool) ℤ 0) ∧
      (∀ n : ℕ, n ≠ 0 → IsZero (matuiHomology (Discrete Bool) ℤ n)) := by
  refine ⟨?_, fun n hn ↦ isZero_matuiHomology_unitGroupoid hn⟩
  have : Nontrivial C(Bool, ℤ) :=
    ⟨ContinuousMap.const Bool (0 : ℤ), ContinuousMap.const Bool (1 : ℤ), fun h ↦ by
      have h0 := DFunLike.congr_fun h false
      norm_num at h0⟩
  exact (matuiHomologyZeroIsoUnitGroupoidCompact (X := Bool) (M := ℤ)).addCommGroupIsoToAddEquiv
    |>.toEquiv.nontrivial

/-- Nontrivial degree-one homology witness: the discrete one-object groupoid
`SingleObj (Multiplicative (ZMod 2))` has non-vanishing `H_1(-; ℤ)`, realized by the indicator
`1`-cycle at the nontrivial element `1 ∈ ℤ/2ℤ`. -/
theorem nontrivial_matuiHomology_one_singleObj_zmod_two :
    ¬ IsZero (matuiHomology (SingleObj (Multiplicative (ZMod 2))) ℤ 1) := by
  classical
  let G := Multiplicative (ZMod 2)
  let C := SingleObj G
  let K := matuiMooreComplex C ℤ
  let toHom (x : ZMod 2) : SingleObj.star G ⟶ SingleObj.star G := Multiplicative.ofAdd x
  let mkArrow (x : ZMod 2) : ↑((TauCeti.topologicalNerve C) _⦋1⦌) :=
    (ComposableArrows.mk₁ (toHom x) : ComposableArrows C 1)
  let e₁ : ↑((TauCeti.topologicalNerve C) _⦋1⦌) := mkArrow 1
  have hsub0 : Subsingleton (ComposableArrows C 0) :=
    ⟨fun F₁ F₂ ↦ ComposableArrows.ext₀ (Subsingleton.elim _ _)⟩
  have : Subsingleton ((TauCeti.topologicalNerve C) _⦋0⦌) := hsub0
  have hd10 : K.d 1 0 = 0 := by
    change ((alternatingFaceMapComplex AddCommGrpCat).obj (matuiSimplicialObj C ℤ)).d 1 0 = 0
    rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
    have hδ : (matuiSimplicialObj C ℤ).δ (0 : Fin 2) = (matuiSimplicialObj C ℤ).δ 1 := by
      rw [matuiSimplicialObj_δ, matuiSimplicialObj_δ]
      refine congrArg AddCommGrpCat.ofHom ?_
      exact PaperLib.CompactlySupportedContinuousMap.pushforwardHom_congr _ _ fun _ ↦
        Subsingleton.elim _ _
    rw [hδ, add_neg_cancel]
  let equiv₁ : ↑((TauCeti.topologicalNerve C) _⦋1⦌) ≃ G :=
    { toFun := fun (F : ComposableArrows C 1) ↦ F.map' 0 1
      invFun := fun (g : SingleObj.star G ⟶ SingleObj.star G) ↦
        (ComposableArrows.mk₁ g : ComposableArrows C 1)
      left_inv := fun (F : ComposableArrows C 1) ↦ ComposableArrows.ext₁ rfl rfl (by simp)
      right_inv := fun _ ↦ rfl }
  have hfin₁ : Finite ↑((TauCeti.topologicalNerve C) _⦋1⦌) :=
    Finite.of_equiv (ZMod 2) (Multiplicative.ofAdd.trans equiv₁.symm)
  have hdisc₁ : DiscreteTopology ↑((TauCeti.topologicalNerve C) _⦋1⦌) :=
    Finite.instDiscreteTopology
  have hcomp₁ : CompactSpace ↑((TauCeti.topologicalNerve C) _⦋1⦌) := Finite.compactSpace
  let δ₁ : C_c((TauCeti.topologicalNerve C) _⦋1⦌, ℤ) :=
    ⟨⟨fun F ↦ if F = e₁ then 1 else 0, continuous_of_discreteTopology⟩,
      HasCompactSupport.of_compactSpace _⟩
  let equiv₂ : ↑((TauCeti.topologicalNerve C) _⦋1 + 1⦌) ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun (F : ComposableArrows C 2) ↦
        (Multiplicative.toAdd (F.map' 0 1), Multiplicative.toAdd (F.map' 1 2))
      invFun := fun p ↦
        (ComposableArrows.mk₂ (toHom p.1) (toHom p.2) : ComposableArrows C 2)
      left_inv := fun (F : ComposableArrows C 2) ↦
        ComposableArrows.ext₂ rfl rfl rfl (by simp [toHom]) (by simp [toHom])
      right_inv := fun ⟨a, b⟩ ↦ by rfl }
  let ηFun : C_c((TauCeti.topologicalNerve C) _⦋1⦌, ℤ) →+ ZMod 2 :=
    { toFun := fun f ↦ (f e₁ : ZMod 2)
      map_zero' := Int.cast_zero
      map_add' := fun _ _ ↦ Int.cast_add _ _ }
  let η : K.X 1 ⟶ AddCommGrpCat.of (ZMod 2) := AddCommGrpCat.ofHom ηFun
  let δFun (i : Fin 3) :
      C_c((TauCeti.topologicalNerve C) _⦋1 + 1⦌, ℤ) →+
        C_c((TauCeti.topologicalNerve C) _⦋1⦌, ℤ) :=
    PaperLib.CompactlySupportedContinuousMap.pushforwardHom
      (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_δ C i)
  have hd21 : K.d 2 1 ≫ η = 0 := by
    have hd2 : K.d 2 1 = AddCommGrpCat.ofHom (δFun 0 - δFun 1 + δFun 2) := by
      change ((alternatingFaceMapComplex AddCommGrpCat).obj (matuiSimplicialObj C ℤ)).d 2 1 = _
      rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_three]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
        neg_one_sq]
      rw [matuiSimplicialObj_δ, matuiSimplicialObj_δ, matuiSimplicialObj_δ]
      apply AddCommGrpCat.ext
      intro x
      change δFun 0 x + -δFun 1 x + δFun 2 x = δFun 0 x - δFun 1 x + δFun 2 x
      rw [sub_eq_add_neg]
    rw [hd2]
    ext (f : C_c((TauCeti.topologicalNerve C) _⦋1 + 1⦌, ℤ))
    change ((((δFun 0 f e₁ - δFun 1 f e₁ + δFun 2 f e₁ : ℤ)) : ZMod 2)) = 0
    have hδ_eval (i : Fin 3) :
        δFun i f e₁ =
          ∑ p : ZMod 2 × ZMod 2,
            if ((SimplicialObject.δ (TauCeti.topologicalNerve C) i :
                ComposableArrows C 2 → ComposableArrows C 1) (equiv₂.symm p)) = e₁ then
              f (equiv₂.symm p)
            else 0 := by
      change (PaperLib.CompactlySupportedContinuousMap.pushforwardHom
        (PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_δ C i) f) e₁ =
          _
      rw [PaperLib.CompactlySupportedContinuousMap.pushforwardHom_apply,
        PaperLib.CompactlySupportedContinuousMap.pushforward_apply]
      let S : Finset (ZMod 2 × ZMod 2) :=
        Finset.univ.filter fun p ↦
          ((SimplicialObject.δ (TauCeti.topologicalNerve C) i :
            ComposableArrows C 2 → ComposableArrows C 1) (equiv₂.symm p)) = e₁
      have hpre :
          (SimplicialObject.δ (TauCeti.topologicalNerve C) i) ⁻¹' {e₁} =
            ↑(S.map equiv₂.symm.toEmbedding) := by
        ext F
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_map,
          Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, S]
        exact ⟨fun h ↦ ⟨equiv₂ F, by simpa only [equiv₂.symm_apply_apply] using h,
            equiv₂.symm_apply_apply F⟩,
          fun ⟨_, hp, hpF⟩ ↦ hpF ▸ hp⟩
      rw [hpre, finsum_mem_coe_finset, Finset.sum_map, Finset.sum_filter]
      rfl
    have hmk (x : ZMod 2) : mkArrow x = e₁ ↔ x = 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
      exact Multiplicative.ofAdd.injective
        (congrArg (fun F : ComposableArrows C 1 ↦ F.map' 0 1) h)
    have hsum (g : ZMod 2 → ℤ) : (∑ x : ZMod 2, g x) = g 0 + g 1 := Fin.sum_univ_two g
    have hz0 : ((0 : ZMod 2) = 1) ↔ False := by decide
    have hz11 : ((1 : ZMod 2) + 1 = 1) ↔ False := by decide
    have h0_eq :
        δFun 0 f e₁ =
          f (equiv₂.symm (0, 1)) + f (equiv₂.symm (1, 1)) := by
      rw [hδ_eval 0, Fintype.sum_prod_type]
      have hnerve (a b : ZMod 2) :
          (SimplicialObject.δ (TauCeti.topologicalNerve C) 0) (equiv₂.symm (a, b)) = mkArrow b :=
        nerve.δ₀_mk₂_eq _ _
      simp_rw [hnerve, hmk]
      rw [hsum]
      simp_rw [hsum]
      simp only [hz0, ite_false, ite_true, zero_add]
    have h1_eq :
        δFun 1 f e₁ =
          f (equiv₂.symm (0, 1)) + f (equiv₂.symm (1, 0)) := by
      rw [hδ_eval 1, Fintype.sum_prod_type]
      have hnerve (a b : ZMod 2) :
          (SimplicialObject.δ (TauCeti.topologicalNerve C) 1) (equiv₂.symm (a, b)) =
              mkArrow (a + b) := by
        have hmul : toHom a ≫ toHom b = toHom (a + b) := by
          rw [SingleObj.comp_as_mul]
          change Multiplicative.ofAdd b * Multiplicative.ofAdd a = Multiplicative.ofAdd (a + b)
          rw [← ofAdd_add, add_comm]
        exact (nerve.δ₁_mk₂_eq (toHom a) (toHom b)).trans (by rw [hmul])
      simp_rw [hnerve, hmk]
      rw [hsum]
      simp_rw [hsum]
      simp only [zero_add, add_zero, hz0, hz11, ite_false, ite_true]
    have h2_eq :
        δFun 2 f e₁ =
          f (equiv₂.symm (1, 0)) + f (equiv₂.symm (1, 1)) := by
      rw [hδ_eval 2, Fintype.sum_prod_type]
      have hnerve (a b : ZMod 2) :
          (SimplicialObject.δ (TauCeti.topologicalNerve C) 2) (equiv₂.symm (a, b)) = mkArrow a :=
        nerve.δ₂_mk₂_eq _ _
      simp_rw [hnerve, hmk]
      rw [hsum]
      simp_rw [hsum]
      simp only [hz0, ite_false, ite_true, zero_add]
    rw [h0_eq, h1_eq, h2_eq]
    have htwo :
        ((f (equiv₂.symm (0, 1)) + f (equiv₂.symm (1, 1))) -
          (f (equiv₂.symm (0, 1)) + f (equiv₂.symm (1, 0))) +
          (f (equiv₂.symm (1, 0)) + f (equiv₂.symm (1, 1))) : ℤ) =
          2 * f (equiv₂.symm (1, 1)) := by
      ring
    have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [htwo, Int.cast_mul, h2z, zero_mul]
  intro hzero
  let c₀ : AddCommGrpCat.of ℤ ⟶ K.X 1 := AddCommGrpCat.asHom δ₁
  have hc₀ : c₀ ≫ K.d 1 0 = 0 := by rw [hd10, comp_zero]
  let z : AddCommGrpCat.of ℤ ⟶ K.cycles 1 :=
    K.liftCycles c₀ 0 (by simp) hc₀
  let w : K.opcycles 1 ⟶ AddCommGrpCat.of (ZMod 2) :=
    K.descOpcycles η 2 (by simp) hd21
  have hfac : z ≫ (K.homologyπ 1 ≫ K.homologyι 1) ≫ w = c₀ ≫ η := by
    dsimp only [z, w]
    simp only [Category.assoc, K.homology_π_ι, K.liftCycles_i_assoc, K.p_descOpcycles]
  have hπ : K.homologyπ 1 = 0 := hzero.eq_of_tgt (K.homologyπ 1) 0
  rw [hπ, zero_comp, zero_comp, comp_zero] at hfac
  have h1 : (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 2)) 1 = (c₀ ≫ η) 1 :=
    ConcreteCategory.congr_hom hfac 1
  have hc₀η : (c₀ ≫ η) (1 : ℤ) = (1 : ZMod 2) := by
    change ηFun ((1 : ℤ) • δ₁) = 1
    rw [one_zsmul]
    change (δ₁ e₁ : ZMod 2) = 1
    simp [δ₁]
  rw [hc₀η] at h1
  change (0 : ZMod 2) = 1 at h1
  exact zero_ne_one h1

end Witnesses

end PaperLib.AlgebraicTopology
