module

public import PaperLib.CategoryTheory.Linear.Graded.Basic
public import PaperLib.CategoryTheory.Linear.Prod
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.Prod
public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.CategoryTheory.Graded.Multilinear.Basic
public import TauCeti.CategoryTheory.Graded.TotalHom

/-!
# Graded Endomorphism Algebras, Quiver Bridges, and Formal Shift Closures

Building on `PaperLib.CategoryTheory.Linear.Graded.Basic`, this module develops the algebraic and
categorical constructions on internally `ι`-graded `R`-linear categories:

1. **Graded endomorphism algebras, categorical constructions, and graded quiver bridge**:
   transport of `GradedLinear.homPiece R ι X X` to `endPiece R ι X : ι → Submodule R (End X)`
   carrying `DirectSum.Decomposition`, `SetLike.GradedMonoid`, `GradedRing`, and `GradedAlgebra`;
   `GradedLinear` instances on `Cᵒᵖ`, `InducedCategory C F`, and `C × D` (for `ι = ℤ`); and the
   bridge `GradedLinear.toGradedLinearQuiver` with Keller-ordered binary composition
   `totalCompMultilinear`, `isPathCompatible_totalCompMultilinear`, and `compPathOperation`.
2. **Formal shift closure and non-degenerate `[Nontrivial R]` witnesses**:
   `GradedShiftClosure ι C` with shifted grading `(grading X.obj Y.obj).shift (Y.shift - X.shift)`,
   its fully faithful graded linear inclusion, strict graded linear shift endofunctors, canonical
   degree-`(-n)` shift isomorphisms `toShiftIso`, and concrete witnesses over `[CommRing R]
   [Nontrivial R]`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.endPiece`, `PaperLib.CategoryTheory.instGradedRingEndPiece`,
  `PaperLib.CategoryTheory.instGradedAlgebraEndPiece`,
  `PaperLib.CategoryTheory.endDecomposeAlgEquiv`: graded endomorphism pieces, ring/algebra
  structures, and algebra decomposition equivalence for `End X`.
* `PaperLib.CategoryTheory.instGradedLinearOpposite`,
  `PaperLib.CategoryTheory.instGradedLinearInducedCategory`,
  `PaperLib.CategoryTheory.instGradedLinearProdInt`: induced internal gradings on opposite,
  induced, and `ℤ`-graded product linear categories.
* `PaperLib.CategoryTheory.GradedLinear.toGradedLinearQuiver`,
  `PaperLib.CategoryTheory.totalCompMultilinear`,
  `PaperLib.CategoryTheory.compPathOperation`: graded linear quiver bridge and binary categorical
  composition as a multilinear path operation.
* `PaperLib.CategoryTheory.GradedShiftClosure`,
  `PaperLib.CategoryTheory.GradedShiftClosure.inclusion`,
  `PaperLib.CategoryTheory.GradedShiftClosure.shiftFunctor`,
  `PaperLib.CategoryTheory.GradedShiftClosure.toShiftIso`: formal shift closure category,
  inclusion, shift endofunctors, and canonical nonzero-degree shift isomorphisms.
* `PaperLib.CategoryTheory.GradedLinear.ofTrivialInt`,
  `PaperLib.CategoryTheory.moduleCatTrivialGradedLinear`: trivial `ℤ`-gradings on `R`-linear
  categories and `ModuleCat.{w} R`.

## Main results

* `PaperLib.CategoryTheory.isInternal_endPiece`, `PaperLib.CategoryTheory.mem_endPiece_iff`:
  internal direct-sum decomposition of `End X` into `endPiece R ι X`.
* `PaperLib.CategoryTheory.mem_homPiece_op_iff`,
  `PaperLib.CategoryTheory.mem_homPiece_inducedCategory_iff`,
  `PaperLib.CategoryTheory.mem_homPiece_prod_iff`: homogeneous piece characterizations on
  opposite, induced, and product linear categories.
* `PaperLib.CategoryTheory.isPathCompatible_totalCompMultilinear`,
  `PaperLib.CategoryTheory.pathOperationEquiv_restrictToPath_totalCompMultilinear`: path
  compatibility and path-operation identification for binary categorical composition.
* `PaperLib.CategoryTheory.GradedShiftClosure.toShiftIso_hom_mem`,
  `PaperLib.CategoryTheory.GradedShiftClosure.toShiftIso_inv_mem`: homogeneous degrees `-n` and
  `n` of canonical shift isomorphisms.
* `PaperLib.CategoryTheory.exists_nonzero_deg_iso_gradedShiftClosure`,
  `PaperLib.CategoryTheory.exists_not_isGradedLinear_functor`: concrete `[Nontrivial R]` witnesses
  for nonzero-degree shift isomorphisms and natural-isomorphism degree sharpness.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Homology, Homotopy and Applications
  3 (2001), no. 1, 1–35, doi:10.4310/hha.2001.v3.n1.a1.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics,
  Springer, 2004, doi:10.1007/b94904.
-/

public section

open CategoryTheory
open scoped DirectSum BigOperators

namespace PaperLib.CategoryTheory

universe w uι v v' u u'

/-! ### Part 3: Graded Endomorphism Algebras, Categorical Constructions, and Quiver Bridge -/

section EndPiece

variable (R : Type w) [Semiring R] (ι : Type uι) [DecidableEq ι] [AddMonoid ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- The degree-`p` `R`-submodule of `End X`, transporting `homPiece R ι X X p` along
`(End.linearEquiv : End X ≃ₗ[R] (X ⟶ X)).symm`. -/
@[expose]
def endPiece (X : C) (p : ι) : Submodule R (End X) :=
  (GradedLinear.homPiece R ι X X p).map (End.linearEquiv (R := R) (X := X)).symm.toLinearMap

/-- Structural unfolding of `endPiece`. -/
theorem endPiece_def (X : C) (p : ι) :
    endPiece R ι X p =
      (GradedLinear.homPiece R ι X X p).map
        (End.linearEquiv (R := R) (X := X)).symm.toLinearMap :=
  rfl

variable {R ι}

@[simp, grind =]
theorem mem_endPiece_iff {X : C} {p : ι} {u : End X} :
    u ∈ endPiece R ι X p ↔ u.asHom ∈ GradedLinear.homPiece R ι X X p :=
  Submodule.mem_map_equiv (p := GradedLinear.homPiece R ι X X p)
    (e := (End.linearEquiv (R := R) (X := X)).symm)

/-- The submodules `endPiece R ι X` form an internal direct sum of `End X`. -/
theorem isInternal_endPiece (X : C) : DirectSum.IsInternal (endPiece R ι X) := by
  have heq : endPiece R ι X =
      ((GradedLinear.grading (R := R) (ι := ι) X X).map
        (End.linearEquiv (R := R) (X := X)).symm).piece := by
    funext p; rw [TauCeti.InternalGrading.map_piece]; rfl
  rw [heq]
  exact ((GradedLinear.grading (R := R) (ι := ι) X X).map
    (End.linearEquiv (R := R) (X := X)).symm).isInternal

/-- Internal direct-sum decomposition of `End X` into `endPiece R ι X`. -/
noncomputable instance instDecompositionEndPiece (X : C) :
    DirectSum.Decomposition (endPiece R ι X) :=
  (isInternal_endPiece X).chooseDecomposition

end EndPiece

section EndGradedRing

variable {R : Type w} [Semiring R] {ι : Type uι} [DecidableEq ι] [AddCommMonoid ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- Over an additive commutative monoid `ι`, `endPiece R ι X` forms a `SetLike.GradedMonoid` on
`End X` (`(u * v).asHom = v.asHom ≫ u.asHom` has degree `q + p = p + q`). -/
instance instGradedMonoidEndPiece (X : C) : SetLike.GradedMonoid (endPiece R ι X) where
  one_mem := by rw [mem_endPiece_iff, End.one_asHom]; exact GradedLinear.id_mem_homPiece X
  mul_mem {p q _ _} hu hv := by
    rw [mem_endPiece_iff] at hu hv ⊢
    rw [End.mul_asHom, add_comm p q]
    exact GradedLinear.comp_mem_homPiece hv hu

/-- Over any semiring `R` and additive commutative monoid `ι`, `endPiece R ι X` endows `End X` with
an internally graded ring structure `GradedRing (endPiece R ι X)`. -/
noncomputable instance instGradedRingEndPiece (X : C) : GradedRing (endPiece R ι X) where

end EndGradedRing

section EndGradedAlgebra

variable (R : Type w) [CommSemiring R] (ι : Type uι) [DecidableEq ι] [AddCommMonoid ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- Over a commutative semiring `R` and additive commutative monoid `ι`, `endPiece R ι X` endows
`End X` with `GradedAlgebra (endPiece R ι X)`. -/
noncomputable instance instGradedAlgebraEndPiece (X : C) :
    GradedAlgebra (R := R) (endPiece R ι X) :=
  inferInstance

/-- Over a commutative semiring `R` and additive commutative monoid `ι`, the `R`-algebra equivalence
`End X ≃ₐ[R] ⨁ p : ι, endPiece R ι X p` induced by `endPiece R ι X`. -/
@[expose]
noncomputable def endDecomposeAlgEquiv (X : C) : End X ≃ₐ[R] ⨁ p : ι, endPiece R ι X p :=
  DirectSum.decomposeAlgEquiv (endPiece R ι X)

/-- Structural unfolding of `endDecomposeAlgEquiv`. -/
theorem endDecomposeAlgEquiv_def (X : C) :
    endDecomposeAlgEquiv R ι X = DirectSum.decomposeAlgEquiv (endPiece R ι X) :=
  rfl

variable {R ι} in
@[simp, grind =]
theorem endDecomposeAlgEquiv_apply (X : C) (u : End X) :
    endDecomposeAlgEquiv R ι X u = DirectSum.decompose (endPiece R ι X) u :=
  rfl

end EndGradedAlgebra

section OppositeAndInduced

variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

variable (R) in
/-- The canonical `R`-linear isomorphism `(X ⟶ Y) ≃ₗ[R] (Opposite.unop Y ⟶ Opposite.unop X)` for
`X Y : Cᵒᵖ`. -/
@[expose]
def opHomLinearEquiv (X Y : Cᵒᵖ) : (X ⟶ Y) ≃ₗ[R] (Opposite.unop Y ⟶ Opposite.unop X) where
  toFun f := f.unop
  invFun g := g.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R) in
/-- Structural unfolding of `opHomLinearEquiv`. -/
theorem opHomLinearEquiv_def (X Y : Cᵒᵖ) :
    ⇑(opHomLinearEquiv R X Y) = Opposite.unop :=
  rfl

@[simp, grind =]
theorem opHomLinearEquiv_apply (X Y : Cᵒᵖ) (f : X ⟶ Y) : opHomLinearEquiv R X Y f = f.unop := rfl

@[simp, grind =]
theorem opHomLinearEquiv_symm_apply (X Y : Cᵒᵖ) (g : Opposite.unop Y ⟶ Opposite.unop X) :
    (opHomLinearEquiv R X Y).symm g = g.op :=
  rfl

/-- Over an additive commutative monoid `ι`, the opposite category `Cᵒᵖ` of an internally `ι`-graded
`R`-linear category `C` inherits a canonical `GradedLinear R ι Cᵒᵖ` structure. -/
noncomputable instance instGradedLinearOpposite {ι : Type uι} [DecidableEq ι] [AddCommMonoid ι]
    [GradedLinear R ι C] : GradedLinear R ι Cᵒᵖ where
  grading X Y :=
    (GradedLinear.grading (R := R) (ι := ι) (Opposite.unop Y) (Opposite.unop X)).map
      (opHomLinearEquiv R X Y).symm
  id_mem X := by
    rw [TauCeti.InternalGrading.map_piece, Submodule.mem_map_equiv]
    exact GradedLinear.id_mem (Opposite.unop X)
  comp_mem {_ _ _ p q _ _} hf hg := by
    rw [TauCeti.InternalGrading.map_piece, Submodule.mem_map_equiv] at hf hg ⊢
    exact add_comm q p ▸ GradedLinear.comp_mem hg hf

@[simp, grind =]
theorem mem_homPiece_op_iff {ι : Type uι} [DecidableEq ι] [AddCommMonoid ι] [GradedLinear R ι C]
    {X Y : Cᵒᵖ} {p : ι} {f : X ⟶ Y} :
    f ∈ GradedLinear.homPiece R ι X Y p ↔
      f.unop ∈ GradedLinear.homPiece R ι (Opposite.unop Y) (Opposite.unop X) p := by
  change f ∈ ((GradedLinear.grading (R := R) (ι := ι) (Opposite.unop Y) (Opposite.unop X)).map
    (opHomLinearEquiv R X Y).symm).piece p ↔ _
  rw [TauCeti.InternalGrading.map_piece, Submodule.mem_map_equiv]; rfl

/-- An `R`-linear category induced along an object map `F : D → C` inherits a canonical
`GradedLinear R ι (InducedCategory C F)` structure over any additive monoid `ι`. -/
noncomputable instance instGradedLinearInducedCategory {ι : Type uι} [DecidableEq ι] [AddMonoid ι]
    [GradedLinear R ι C] {D : Type u'} (F : D → C) : GradedLinear R ι (InducedCategory C F) where
  grading X Y :=
    (GradedLinear.grading (R := R) (ι := ι) (F X) (F Y)).map
      (InducedCategory.homLinearEquiv (R := R)).symm
  id_mem X := by
    rw [TauCeti.InternalGrading.map_piece, Submodule.mem_map_equiv]
    exact GradedLinear.id_mem (F X)
  comp_mem hf hg := by
    rw [TauCeti.InternalGrading.map_piece, Submodule.mem_map_equiv] at hf hg ⊢
    exact GradedLinear.comp_mem hf hg

@[simp, grind =]
theorem mem_homPiece_inducedCategory_iff {ι : Type uι} [DecidableEq ι] [AddMonoid ι]
    [GradedLinear R ι C] {D : Type u'} {F : D → C} {X Y : InducedCategory C F} {p : ι}
    {f : X ⟶ Y} :
    f ∈ GradedLinear.homPiece R ι X Y p ↔ f.hom ∈ GradedLinear.homPiece R ι (F X) (F Y) p := by
  change f ∈ ((GradedLinear.grading (R := R) (ι := ι) (F X) (F Y)).map
    (InducedCategory.homLinearEquiv (R := R)).symm).piece p ↔ _
  rw [TauCeti.InternalGrading.map_piece, Submodule.mem_map_equiv]; rfl

/-- The canonical functor `inducedFunctor F : InducedCategory C F ⥤ C` is graded linear. -/
instance instIsGradedLinearInducedFunctor {ι : Type uι} [DecidableEq ι] [AddMonoid ι]
    [GradedLinear R ι C] {D : Type u'} (F : D → C) :
    Functor.IsGradedLinear (inducedFunctor F) R ι where
  map_mem hf := by rwa [mem_homPiece_inducedCategory_iff] at hf

end OppositeAndInduced

section ProdInt

variable {R : Type w} [Semiring R]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ℤ C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [GradedLinear R ℤ D]

/-- The Cartesian product `C × D` of two internally `ℤ`-graded `R`-linear categories inherits the
componentwise `ℤ`-grading via `PaperLib.CategoryTheory.Linear.Prod` and
`TauCeti.InternalGrading.prod`. -/
noncomputable instance instGradedLinearProdInt : GradedLinear R ℤ (C × D) where
  grading X Y :=
    ((GradedLinear.grading (R := R) (ι := ℤ) X.1 Y.1).prod
      (GradedLinear.grading (R := R) (ι := ℤ) X.2 Y.2)).map
      (prodHomLinearEquiv R X Y).symm
  id_mem X := by
    rw [TauCeti.InternalGrading.map_piece, Submodule.mem_map_equiv,
      TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]
    exact ⟨GradedLinear.id_mem X.1, GradedLinear.id_mem X.2⟩
  comp_mem hf hg := by
    rw [TauCeti.InternalGrading.map_piece, Submodule.mem_map_equiv,
      TauCeti.InternalGrading.prod_piece, Submodule.mem_prod] at hf hg ⊢
    exact ⟨GradedLinear.comp_mem hf.1 hg.1, GradedLinear.comp_mem hf.2 hg.2⟩

@[grind =]
theorem mem_homPiece_prod_iff {X Y : C × D} {p : ℤ} {f : X ⟶ Y} :
    f ∈ GradedLinear.homPiece R ℤ X Y p ↔
      f.1 ∈ GradedLinear.homPiece R ℤ X.1 Y.1 p ∧
        f.2 ∈ GradedLinear.homPiece R ℤ X.2 Y.2 p := by
  change f ∈ (((GradedLinear.grading (R := R) (ι := ℤ) X.1 Y.1).prod
    (GradedLinear.grading (R := R) (ι := ℤ) X.2 Y.2)).map
    (prodHomLinearEquiv R X Y).symm).piece p ↔ _
  rw [TauCeti.InternalGrading.map_piece, Submodule.mem_map_equiv,
    TauCeti.InternalGrading.prod_piece, Submodule.mem_prod]; rfl

/-- The first coordinate projection `CategoryTheory.Prod.fst C D` is `ℤ`-graded linear. -/
instance instIsGradedLinearProdFst :
    Functor.IsGradedLinear (CategoryTheory.Prod.fst C D) R ℤ where
  map_mem hf := (mem_homPiece_prod_iff.mp hf).1

/-- The second coordinate projection `CategoryTheory.Prod.snd C D` is `ℤ`-graded linear. -/
instance instIsGradedLinearProdSnd :
    Functor.IsGradedLinear (CategoryTheory.Prod.snd C D) R ℤ where
  map_mem hf := (mem_homPiece_prod_iff.mp hf).2

/-- The factor-swap functor `CategoryTheory.Prod.swap C D` is `ℤ`-graded linear. -/
instance instIsGradedLinearProdSwap :
    Functor.IsGradedLinear (CategoryTheory.Prod.swap C D) R ℤ where
  map_mem hf := by rw [mem_homPiece_prod_iff] at hf ⊢; exact ⟨hf.2, hf.1⟩

end ProdInt

section QuiverBridgeDef

variable (R : Type w) [Ring R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
  [GradedLinear R ℤ C]

/-- Every internally `ℤ`-graded `R`-linear category over a ring `R` carries an underlying
`TauCeti.GradedLinearQuiver` structure forgetting identities and composition. -/
@[expose, instance_reducible]
noncomputable def GradedLinear.toGradedLinearQuiver :
    TauCeti.GradedLinearQuiver.{u, v, w} R C where
  homModule X Y := ModuleCat.of R (X ⟶ Y)
  grading X Y := GradedLinear.grading (R := R) (ι := ℤ) X Y

/-- Morphism module of `GradedLinear.toGradedLinearQuiver R C` between `X` and `Y`. -/
@[grind =]
theorem GradedLinear.toGradedLinearQuiver_homModule (X Y : C) :
    (GradedLinear.toGradedLinearQuiver R C).homModule X Y = ModuleCat.of R (X ⟶ Y) :=
  rfl

@[simp, grind =]
theorem GradedLinear.toGradedLinearQuiver_grading (X Y : C) :
    (GradedLinear.toGradedLinearQuiver R C).grading X Y =
      GradedLinear.grading (R := R) (ι := ℤ) X Y :=
  rfl

end QuiverBridgeDef

section QuiverComp

variable (R : Type w) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
  [GradedLinear R ℤ C]

attribute [local instance] GradedLinear.toGradedLinearQuiver

/-- Keller-ordered binary categorical composition on `TauCeti.GradedLinearQuiver.TotalHom R C`,
sending a composable pair `(g, f)` (`g : Y ⟶ Z` at slot `0`, `f : X ⟶ Y` at slot `1`) to `f ≫ g`
and vanishing on non-composable summand pairs. -/
@[expose]
noncomputable def totalCompMultilinear :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ TauCeti.GradedLinearQuiver.TotalHom R C)
      (TauCeti.GradedLinearQuiver.TotalHom R C) :=
  MultilinearMap.fromDirectSumEquiv fun p ↦ by
    classical
    exact if h : (p 1).2 = (p 0).1 then
      { toFun := fun x ↦
          TauCeti.GradedLinearQuiver.homInclusion (R := R) (p 1).1 (p 0).2
            ((x 1 : (p 1).1 ⟶ (p 1).2) ≫ eqToHom h ≫ (x 0 : (p 0).1 ⟶ (p 0).2))
        map_update_add' := fun {dec} m i u₁ u₂ ↦ by
          have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
          subst hdec; revert u₁ u₂
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · intro u₁ u₂
            simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            change TauCeti.GradedLinearQuiver.homInclusion (R := R) (p 1).1 (p 0).2
                ((m 1 : (p 1).1 ⟶ (p 1).2) ≫ eqToHom h ≫
                  ((u₁ : (p 0).1 ⟶ (p 0).2) + (u₂ : (p 0).1 ⟶ (p 0).2))) = _
            rw [Preadditive.comp_add, Preadditive.comp_add, map_add]
          · obtain rfl : j = 0 := Fin.eq_zero j
            intro u₁ u₂
            simp only [Fin.succ_zero_eq_one, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            change TauCeti.GradedLinearQuiver.homInclusion (R := R) (p 1).1 (p 0).2
                (((u₁ : (p 1).1 ⟶ (p 1).2) + (u₂ : (p 1).1 ⟶ (p 1).2)) ≫
                  eqToHom h ≫ (m 0 : (p 0).1 ⟶ (p 0).2)) = _
            rw [Preadditive.add_comp, map_add]
        map_update_smul' := fun {dec} m i c u ↦ by
          have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
          subst hdec; revert u
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · intro u
            change TauCeti.GradedLinearQuiver.homInclusion (R := R) (p 1).1 (p 0).2
                ((m 1 : (p 1).1 ⟶ (p 1).2) ≫ eqToHom h ≫ (c • (u : (p 0).1 ⟶ (p 0).2))) = _
            rw [Linear.comp_smul, Linear.comp_smul, map_smul]; rfl
          · obtain rfl : j = 0 := Fin.eq_zero j
            intro u
            change TauCeti.GradedLinearQuiver.homInclusion (R := R) (p 1).1 (p 0).2
                ((c • (u : (p 1).1 ⟶ (p 1).2)) ≫ eqToHom h ≫ (m 0 : (p 0).1 ⟶ (p 0).2)) = _
            rw [Linear.smul_comp, map_smul]; rfl }
    else 0

variable {R C}

private lemma finTwo_homInclusion_eq_lof [DecidableEq C] (X₁ Y₁ X₂ Y₂ : C)
    (g : X₂ ⟶ Y₂) (f : X₁ ⟶ Y₁) :
    ![TauCeti.GradedLinearQuiver.homInclusion (R := R) X₂ Y₂ g,
      TauCeti.GradedLinearQuiver.homInclusion (R := R) X₁ Y₁ f] =
    fun i : Fin 2 ↦ DirectSum.lof R (C × C)
      (fun q ↦ TauCeti.GradedLinearQuiver.homModule (R := R) q.1 q.2)
      (Fin.cases (X₂, Y₂) (fun _ ↦ (X₁, Y₁)) i)
      (Fin.cases g (fun j ↦ Fin.cases f (fun k ↦ k.elim0) j) i) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change TauCeti.GradedLinearQuiver.homInclusion (R := R) X₂ Y₂ g = _
    rw [TauCeti.GradedLinearQuiver.homInclusion_eq_lof]
    rfl
  · obtain rfl : j = 0 := Fin.eq_zero j
    change TauCeti.GradedLinearQuiver.homInclusion (R := R) X₁ Y₁ f = _
    rw [TauCeti.GradedLinearQuiver.homInclusion_eq_lof]
    rfl

/-- Evaluating `totalCompMultilinear` on a composable pair `(g, f)` returns `f ≫ g`. -/
@[grind =]
theorem totalCompMultilinear_composable (X Y Z : C) (g : Y ⟶ Z) (f : X ⟶ Y) :
    totalCompMultilinear R C
        ![TauCeti.GradedLinearQuiver.homInclusion (R := R) Y Z g,
          TauCeti.GradedLinearQuiver.homInclusion (R := R) X Y f] =
      TauCeti.GradedLinearQuiver.homInclusion (R := R) X Z (f ≫ g) := by
  classical
  let Xpath : Fin 3 → C := fun k ↦ if k.1 = 0 then X else if k.1 = 1 then Y else Z
  let xpath : ∀ i : Fin 2,
      TauCeti.GradedLinearQuiver.homModule (R := R) (Xpath i.rev.castSucc) (Xpath i.rev.succ) :=
    fun i ↦ Fin.cases g (fun j ↦ Fin.cases f (fun k ↦ k.elim0) j) i
  have hlof :
      ![TauCeti.GradedLinearQuiver.homInclusion (R := R) Y Z g,
        TauCeti.GradedLinearQuiver.homInclusion (R := R) X Y f] =
      fun i : Fin 2 ↦ DirectSum.lof R (C × C)
        (fun q ↦ TauCeti.GradedLinearQuiver.homModule (R := R) q.1 q.2)
        (Xpath i.rev.castSucc, Xpath i.rev.succ) (xpath i) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change TauCeti.GradedLinearQuiver.homInclusion (R := R) Y Z g = _
      rw [TauCeti.GradedLinearQuiver.homInclusion_eq_lof]
      rfl
    · obtain rfl : j = 0 := Fin.eq_zero j
      change TauCeti.GradedLinearQuiver.homInclusion (R := R) X Y f = _
      rw [TauCeti.GradedLinearQuiver.homInclusion_eq_lof]
      rfl
  rw [totalCompMultilinear, hlof, MultilinearMap.fromDirectSumEquiv_lof]
  have heq : Xpath ((1 : Fin 2).rev.succ) = Xpath ((0 : Fin 2).rev.castSucc) := rfl
  rw [dite_eq_left heq]
  have hid : eqToHom heq = 𝟙 Y := eqToHom_refl Y heq
  change TauCeti.GradedLinearQuiver.homInclusion (R := R) X Z (f ≫ eqToHom heq ≫ g) = _
  rw [hid, Category.id_comp]

/-- Evaluating `totalCompMultilinear` on a non-composable pair returns `0`. -/
@[grind =]
theorem totalCompMultilinear_of_ne {X₁ Y₁ X₂ Y₂ : C} (hne : Y₁ ≠ X₂)
    (g : X₂ ⟶ Y₂) (f : X₁ ⟶ Y₁) :
    totalCompMultilinear R C
        ![TauCeti.GradedLinearQuiver.homInclusion (R := R) X₂ Y₂ g,
          TauCeti.GradedLinearQuiver.homInclusion (R := R) X₁ Y₁ f] = 0 := by
  classical
  rw [totalCompMultilinear, finTwo_homInclusion_eq_lof X₁ Y₁ X₂ Y₂ g f,
    MultilinearMap.fromDirectSumEquiv_lof]
  split_ifs with h
  · exact False.elim (hne h)
  · rfl

/-- `totalCompMultilinear R C` is path-compatible along `id : C → C` in the sense of
`TauCeti.GradedLinearQuiver.IsPathCompatible`. -/
theorem isPathCompatible_totalCompMultilinear :
    TauCeti.GradedLinearQuiver.IsPathCompatible id (totalCompMultilinear R C) where
  mem_range_homInclusion X x := by
    classical
    have hlof : (fun i : Fin 2 ↦ TauCeti.GradedLinearQuiver.homInclusion
        (X i.rev.castSucc) (X i.rev.succ) (x i)) =
        fun i : Fin 2 ↦ DirectSum.lof R (C × C)
          (fun p ↦ TauCeti.GradedLinearQuiver.homModule (R := R) p.1 p.2)
          (X i.rev.castSucc, X i.rev.succ) (x i) := by
      funext i
      rw [TauCeti.GradedLinearQuiver.homInclusion_eq_lof]
    rw [totalCompMultilinear, hlof, MultilinearMap.fromDirectSumEquiv_lof]
    have heq : X ((1 : Fin 2).rev.succ) = X ((0 : Fin 2).rev.castSucc) := rfl
    rw [dite_eq_left heq]
    exact ⟨(x 1 : X 0 ⟶ X 1) ≫ eqToHom heq ≫ (x 0 : X 1 ⟶ X 2), rfl⟩
  eq_zero_of_ne s t x i j hij hne := by
    classical
    have hlof : (fun k : Fin 2 ↦ TauCeti.GradedLinearQuiver.homInclusion (s k) (t k) (x k)) =
        fun k : Fin 2 ↦ DirectSum.lof R (C × C)
          (fun p ↦ TauCeti.GradedLinearQuiver.homModule (R := R) p.1 p.2)
          (s k, t k) (x k) := by
      funext k
      rw [TauCeti.GradedLinearQuiver.homInclusion_eq_lof]
    rw [totalCompMultilinear, hlof, MultilinearMap.fromDirectSumEquiv_lof]
    obtain rfl : i = 0 := by ext; omega
    obtain rfl : j = 1 := by ext; omega
    rw [dite_eq_right hne]; rfl

/-- Composing a Keller-ordered pair of homogeneous morphisms `(g, f)` of degrees `(d 0, d 1)` along
`X : Fin 3 → C` yields a homogeneous morphism of degree `(∑ i : Fin 2, d i) + 0`. -/
theorem compPath_mem_homPiece (X : Fin 3 → C) (d : Fin 2 → ℤ)
    (x : ∀ i : Fin 2,
      TauCeti.GradedLinearQuiver.grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    ((x 1).1 ≫ (x 0).1 : X 0 ⟶ X (Fin.last 2)) ∈
      GradedLinear.homPiece R ℤ (X 0) (X (Fin.last 2)) ((∑ i : Fin 2, d i) + 0) := by
  have hmem := GradedLinear.comp_mem (x 1).2 (x 0).2
  have hdeg : d 1 + d 0 = (∑ i : Fin 2, d i) + 0 := by rw [Fin.sum_univ_two]; omega
  rwa [hdeg] at hmem

variable (R) in
/-- The degree-`0` Keller-ordered path operation `TauCeti.GradedLinearQuiver.PathOperation R X 0`
on a composable triple `X : Fin 3 → C`, sending `(g, f)` of degrees `(d 0, d 1)` to `f ≫ g`. -/
@[expose]
def compPathOperation (X : Fin 3 → C) :
    TauCeti.GradedLinearQuiver.PathOperation R X 0 := fun d ↦
  { toFun := fun x ↦ ⟨(x 1).1 ≫ (x 0).1, compPath_mem_homPiece X d x⟩
    map_update_add' := fun {dec} _ i u₁ u₂ ↦ by
      obtain rfl : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
      revert u₁ u₂
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · intro u₁ u₂; ext; exact Preadditive.comp_add _ _ _ _ _ _
      · obtain rfl : j = 0 := Fin.eq_zero j
        intro u₁ u₂; ext; exact Preadditive.add_comp _ _ _ _ _ _
    map_update_smul' := fun {dec} _ i c u ↦ by
      obtain rfl : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
      revert u
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · intro u; ext; exact Linear.comp_smul _ _ _ _ _ _
      · obtain rfl : j = 0 := Fin.eq_zero j
        intro u; ext; exact Linear.smul_comp _ _ _ _ _ _ }

/-- Structural unfolding of `compPathOperation R X d x` in `grHom`. -/
theorem compPathOperation_def (X : Fin 3 → C) (d : Fin 2 → ℤ)
    (x : ∀ i : Fin 2,
      TauCeti.GradedLinearQuiver.grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    compPathOperation R X d x = ⟨(x 1).1 ≫ (x 0).1, compPath_mem_homPiece X d x⟩ :=
  rfl

@[simp, grind =]
theorem coe_compPathOperation_apply (X : Fin 3 → C) (d : Fin 2 → ℤ)
    (x : ∀ i : Fin 2,
      TauCeti.GradedLinearQuiver.grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    ((compPathOperation R X d x :
      TauCeti.GradedLinearQuiver.grHom R (X 0) (X (Fin.last 2)) ((∑ i, d i) + 0)).1 :
      X 0 ⟶ X (Fin.last 2)) = (x 1).1 ≫ (x 0).1 :=
  rfl

/-- Evaluating `totalCompMultilinear R C` along a composable triple `X : Fin 3 → C` composes
`x 1 : X 0 ⟶ X 1` followed by `x 0 : X 1 ⟶ X 2`. -/
@[simp]
theorem totalCompMultilinear_path (X : Fin 3 → C)
    (x : ∀ i : Fin 2,
      TauCeti.GradedLinearQuiver.homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    totalCompMultilinear R C
        (fun i : Fin 2 ↦
          TauCeti.GradedLinearQuiver.homInclusion (X i.rev.castSucc) (X i.rev.succ) (x i)) =
      TauCeti.GradedLinearQuiver.homInclusion (X 0) (X (Fin.last 2))
        ((x 1 : X 0 ⟶ X 1) ≫ (x 0 : X 1 ⟶ X 2)) := by
  have hvec :
      (fun i : Fin 2 ↦
        TauCeti.GradedLinearQuiver.homInclusion (X i.rev.castSucc) (X i.rev.succ) (x i)) =
      ![TauCeti.GradedLinearQuiver.homInclusion (X 1) (X 2) (x 0 : X 1 ⟶ X 2),
        TauCeti.GradedLinearQuiver.homInclusion (X 0) (X 1) (x 1 : X 0 ⟶ X 1)] := by
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    obtain rfl : j = 0 := Fin.eq_zero j
    rfl
  rw [hvec]
  exact totalCompMultilinear_composable (X 0) (X 1) (X 2) (x 0 : X 1 ⟶ X 2) (x 1 : X 0 ⟶ X 1)

/-- Restricting `totalCompMultilinear R C` to a composable object triple `X : Fin 3 → C` yields
categorical composition `(x 1) ≫ (x 0)`. -/
@[simp, grind =]
theorem restrictToPath_totalCompMultilinear_apply (X : Fin 3 → C)
    (x : ∀ i : Fin 2,
      TauCeti.GradedLinearQuiver.homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    (@DFunLike.coe
      (MultilinearMap (RingHom.id R)
        (fun i : Fin 2 ↦
          TauCeti.GradedLinearQuiver.homModule (R := R) (X i.rev.castSucc) (X i.rev.succ))
        (TauCeti.GradedLinearQuiver.homModule (R := R) (X 0) (X (Fin.last 2)))) _ _ _
      ((totalCompMultilinear R C).restrictToPath id X) x : X 0 ⟶ X (Fin.last 2)) =
      (x 1 : X 0 ⟶ X 1) ≫ (x 0 : X 1 ⟶ X 2) := by
  rw [MultilinearMap.restrictToPath_apply, totalCompMultilinear_path]
  exact TauCeti.GradedLinearQuiver.homProjection_homInclusion (X 0) (X (Fin.last 2)) _

/-- On every composable object triple `X : Fin 3 → C`, the path restriction of
`totalCompMultilinear R C` is homogeneous of degree `0`. -/
theorem restrictToPath_totalCompMultilinear_mem_homogeneousPathOperation (X : Fin 3 → C) :
    (totalCompMultilinear R C).restrictToPath id X ∈
      TauCeti.GradedLinearQuiver.HomogeneousPathOperation R X 0 := by
  rw [TauCeti.MultilinearMap.mem_homogeneousSubmodule, TauCeti.MultilinearMap.isHomogeneous_def]
  intro d x hx
  rw [restrictToPath_totalCompMultilinear_apply]
  have hmem := GradedLinear.comp_mem (hx 1) (hx 0)
  have hdeg : d 1 + d 0 = (∑ i : Fin 2, d i) + 0 := by rw [Fin.sum_univ_two]; omega
  rwa [hdeg] at hmem

/-- Restricting `totalCompMultilinear R C` along `X : Fin 3 → C` and passing across
`pathOperationEquiv R X 0` recovers `compPathOperation R X`. -/
@[simp]
theorem pathOperationEquiv_restrictToPath_totalCompMultilinear (X : Fin 3 → C) :
    TauCeti.GradedLinearQuiver.pathOperationEquiv R X 0
        ⟨(totalCompMultilinear R C).restrictToPath id X,
          restrictToPath_totalCompMultilinear_mem_homogeneousPathOperation X⟩ =
      compPathOperation R X := by
  funext d
  ext x
  change (TauCeti.GradedLinearQuiver.pathOperationEquiv R X 0
      ⟨(totalCompMultilinear R C).restrictToPath id X,
        restrictToPath_totalCompMultilinear_mem_homogeneousPathOperation X⟩ d x :
      TauCeti.GradedLinearQuiver.homModule (R := R) (X 0) (X (Fin.last 2))) = _
  rw [TauCeti.GradedLinearQuiver.coe_pathOperationEquiv_apply,
    restrictToPath_totalCompMultilinear_apply, coe_compPathOperation_apply]

end QuiverComp

/-! ### Part 4: Formal Shift Closure and Non-Degenerate `[Nontrivial R]` Witnesses -/

/-- Formal shift closure of a category `C` by a grading index type `ι`, whose objects are formal
shifts `⟨obj, shift⟩` with `obj : C` and `shift : ι`. -/
@[ext]
structure GradedShiftClosure (ι : Type uι) (C : Type u) where
  /-- The underlying object in `C`. -/
  obj : C
  /-- The formal shift parameter in `ι`. -/
  shift : ι

namespace GradedShiftClosure

section CategoryStructure

variable {ι : Type uι} {C : Type u} [Category.{v} C]

/-- Morphisms in `GradedShiftClosure ι C` between `X` and `Y` are morphisms `X.obj ⟶ Y.obj` in `C`,
with composition and identities inherited from `C`. -/
instance instCategory : Category.{v} (GradedShiftClosure ι C) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g

/-- `GradedShiftClosure ι C` inherits the preadditive structure of `C` on morphism spaces. -/
instance instPreadditive [Preadditive C] : Preadditive (GradedShiftClosure ι C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.obj ⟶ Y.obj))
  add_comp X Y Z f f' g := Preadditive.add_comp X.obj Y.obj Z.obj f f' g
  comp_add X Y Z f g g' := Preadditive.comp_add X.obj Y.obj Z.obj f g g'

/-- `GradedShiftClosure ι C` inherits the `R`-linear category structure of `C`. -/
instance instLinear {R : Type w} [Semiring R] [Preadditive C] [Linear R C] :
    Linear R (GradedShiftClosure ι C) where
  homModule X Y := inferInstanceAs (Module R (X.obj ⟶ Y.obj))
  smul_comp X Y Z r f g := Linear.smul_comp X.obj Y.obj Z.obj r f g
  comp_smul X Y Z f r g := Linear.comp_smul X.obj Y.obj Z.obj f r g

end CategoryStructure

section ZeroShift

variable {ι : Type uι} [Zero ι] {C : Type u} [Category.{v} C]

variable (ι C) in
/-- The canonical inclusion functor `C ⥤ GradedShiftClosure ι C` sending `X` to `⟨X, 0⟩`. -/
@[expose]
def inclusion : C ⥤ GradedShiftClosure ι C where
  obj X := ⟨X, 0⟩
  map f := f

/-- Structural unfolding of `GradedShiftClosure.inclusion`. -/
theorem inclusion_def : inclusion ι C = { obj := fun X ↦ ⟨X, 0⟩, map := fun f ↦ f } := rfl

@[simp, grind =]
theorem inclusion_obj (X : C) : (inclusion ι C).obj X = ⟨X, 0⟩ := rfl

@[simp, grind =]
theorem inclusion_map {X Y : C} (f : X ⟶ Y) : ((inclusion ι C).map f : X ⟶ Y) = f := rfl

/-- `GradedShiftClosure.inclusion` is full. -/
instance instFullInclusion : (inclusion ι C).Full where map_surjective f := ⟨f, rfl⟩

/-- `GradedShiftClosure.inclusion` is faithful. -/
instance instFaithfulInclusion : (inclusion ι C).Faithful where map_injective h := h

variable (ι C) in
/-- The shift-forgetting endofunctor `⟨X, r⟩ ↦ ⟨X, 0⟩` on `GradedShiftClosure ι C`. -/
@[expose]
def resetShiftFunctor : GradedShiftClosure ι C ⥤ GradedShiftClosure ι C where
  obj X := ⟨X.obj, 0⟩
  map f := f

/-- Structural unfolding of `GradedShiftClosure.resetShiftFunctor`. -/
theorem resetShiftFunctor_def :
    resetShiftFunctor ι C = { obj := fun X ↦ ⟨X.obj, 0⟩, map := fun f ↦ f } :=
  rfl

@[simp, grind =]
theorem resetShiftFunctor_obj (X : GradedShiftClosure ι C) :
    (resetShiftFunctor ι C).obj X = ⟨X.obj, 0⟩ :=
  rfl

@[simp, grind =]
theorem resetShiftFunctor_map {X Y : GradedShiftClosure ι C} (f : X ⟶ Y) :
    ((resetShiftFunctor ι C).map f : X.obj ⟶ Y.obj) = f :=
  rfl

variable (ι C) in
/-- Natural isomorphism `resetShiftFunctor ι C ≅ 𝟭 (GradedShiftClosure ι C)` whose component at `X`
is the canonical shift isomorphism of degree `-X.shift`. -/
@[expose]
def resetShiftNatIso : resetShiftFunctor ι C ≅ 𝟭 (GradedShiftClosure ι C) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := (𝟙 X.obj : ⟨X.obj, 0⟩ ⟶ X)
        inv := (𝟙 X.obj : X ⟶ ⟨X.obj, 0⟩)
        hom_inv_id := Category.id_comp (𝟙 X.obj)
        inv_hom_id := Category.id_comp (𝟙 X.obj) })
    (fun f ↦ (Category.comp_id f).trans (Category.id_comp f).symm)

/-- Structural unfolding of `GradedShiftClosure.resetShiftNatIso`. -/
theorem resetShiftNatIso_def :
    resetShiftNatIso ι C =
      NatIso.ofComponents
        (fun X ↦
          { hom := (𝟙 X.obj : ⟨X.obj, 0⟩ ⟶ X)
            inv := (𝟙 X.obj : X ⟶ ⟨X.obj, 0⟩)
            hom_inv_id := Category.id_comp (𝟙 X.obj)
            inv_hom_id := Category.id_comp (𝟙 X.obj) })
        (fun f ↦ (Category.comp_id f).trans (Category.id_comp f).symm) :=
  rfl

@[simp, grind =]
theorem resetShiftNatIso_hom_app (X : GradedShiftClosure ι C) :
    ((resetShiftNatIso ι C).hom.app X : X.obj ⟶ X.obj) = 𝟙 X.obj :=
  rfl

@[simp, grind =]
theorem resetShiftNatIso_inv_app (X : GradedShiftClosure ι C) :
    ((resetShiftNatIso ι C).inv.app X : X.obj ⟶ X.obj) = 𝟙 X.obj :=
  rfl

end ZeroShift

section AddShift

variable {ι : Type uι} [Add ι] {C : Type u} [Category.{v} C]

variable (C) in
/-- The strict formal shift endofunctor on `GradedShiftClosure ι C` translating shifts by
`n : ι`. -/
@[expose]
def shiftFunctor (n : ι) : GradedShiftClosure ι C ⥤ GradedShiftClosure ι C where
  obj X := ⟨X.obj, X.shift + n⟩
  map f := f

/-- Structural unfolding of `GradedShiftClosure.shiftFunctor`. -/
theorem shiftFunctor_def (n : ι) :
    shiftFunctor C n = { obj := fun X ↦ ⟨X.obj, X.shift + n⟩, map := fun f ↦ f } :=
  rfl

@[simp, grind =]
theorem shiftFunctor_obj (n : ι) (X : GradedShiftClosure ι C) :
    (shiftFunctor C n).obj X = ⟨X.obj, X.shift + n⟩ :=
  rfl

@[simp, grind =]
theorem shiftFunctor_map (n : ι) {X Y : GradedShiftClosure ι C} (f : X ⟶ Y) :
    ((shiftFunctor C n).map f : X.obj ⟶ Y.obj) = f :=
  rfl

/-- `GradedShiftClosure.shiftFunctor C n` is full. -/
instance instFullShiftFunctor (n : ι) : (shiftFunctor C n).Full where
  map_surjective f := ⟨f, rfl⟩

/-- `GradedShiftClosure.shiftFunctor C n` is faithful. -/
instance instFaithfulShiftFunctor (n : ι) : (shiftFunctor C n).Faithful where
  map_injective h := h

/-- The canonical isomorphism `X ≅ ⟨X.obj, X.shift + n⟩` in `GradedShiftClosure ι C` whose
underlying forward and inverse morphisms are `𝟙 X.obj`. -/
@[expose]
def toShiftIso (X : GradedShiftClosure ι C) (n : ι) : X ≅ ⟨X.obj, X.shift + n⟩ where
  hom := (𝟙 X.obj : X ⟶ ⟨X.obj, X.shift + n⟩)
  inv := (𝟙 X.obj : ⟨X.obj, X.shift + n⟩ ⟶ X)
  hom_inv_id := Category.id_comp (𝟙 X.obj)
  inv_hom_id := Category.id_comp (𝟙 X.obj)

/-- Structural unfolding of `GradedShiftClosure.toShiftIso`. -/
theorem toShiftIso_def (X : GradedShiftClosure ι C) (n : ι) :
    toShiftIso X n =
      { hom := (𝟙 X.obj : X ⟶ ⟨X.obj, X.shift + n⟩)
        inv := (𝟙 X.obj : ⟨X.obj, X.shift + n⟩ ⟶ X)
        hom_inv_id := Category.id_comp (𝟙 X.obj)
        inv_hom_id := Category.id_comp (𝟙 X.obj) } :=
  rfl

@[simp, grind =]
theorem toShiftIso_hom (X : GradedShiftClosure ι C) (n : ι) :
    ((toShiftIso X n).hom : X.obj ⟶ X.obj) = 𝟙 X.obj :=
  rfl

@[simp, grind =]
theorem toShiftIso_inv (X : GradedShiftClosure ι C) (n : ι) :
    ((toShiftIso X n).inv : X.obj ⟶ X.obj) = 𝟙 X.obj :=
  rfl

end AddShift

section LinearFunctors

variable {R : Type w} [Semiring R] {ι : Type uι} {C : Type u} [Category.{v} C] [Preadditive C]

/-- `GradedShiftClosure.inclusion` is additive. -/
instance instAdditiveInclusion [Zero ι] : (inclusion ι C).Additive where map_add := rfl

/-- `GradedShiftClosure.inclusion` is `R`-linear. -/
instance instLinearInclusion [Zero ι] [Linear R C] : (inclusion ι C).Linear R where
  map_smul _ _ := rfl

/-- `GradedShiftClosure.shiftFunctor C n` is additive. -/
instance instAdditiveShiftFunctor [Add ι] (n : ι) : (shiftFunctor C n).Additive where
  map_add := rfl

/-- `GradedShiftClosure.shiftFunctor C n` is `R`-linear. -/
instance instLinearShiftFunctor [Add ι] [Linear R C] (n : ι) : (shiftFunctor C n).Linear R where
  map_smul _ _ := rfl

/-- `GradedShiftClosure.resetShiftFunctor` is additive. -/
instance instAdditiveResetShiftFunctor [Zero ι] : (resetShiftFunctor ι C).Additive where
  map_add := rfl

/-- `GradedShiftClosure.resetShiftFunctor` is `R`-linear. -/
instance instLinearResetShiftFunctor [Zero ι] [Linear R C] :
    (resetShiftFunctor ι C).Linear R where
  map_smul _ _ := rfl

end LinearFunctors

section GradedStructure

variable {R : Type w} [Semiring R] {ι : Type uι} [DecidableEq ι] [AddCommGroup ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- Over an additive commutative group `ι`, `GradedShiftClosure ι C` is internally `ι`-graded with
`grading X Y := (GradedLinear.grading X.obj Y.obj).shift (Y.shift - X.shift)`. -/
instance instGradedLinear : GradedLinear R ι (GradedShiftClosure ι C) where
  grading X Y :=
    (GradedLinear.grading (R := R) (ι := ι) X.obj Y.obj).shift (Y.shift - X.shift)
  id_mem X := by
    rw [TauCeti.InternalGrading.shift_piece, sub_self, add_zero]
    exact GradedLinear.id_mem X.obj
  comp_mem {X Y Z p q _ _} hf hg := by
    rw [TauCeti.InternalGrading.shift_piece] at hf hg ⊢
    have hcomp := GradedLinear.comp_mem hf hg
    have hdeg : (p + (Y.shift - X.shift)) + (q + (Z.shift - Y.shift)) =
        (p + q) + (Z.shift - X.shift) := by abel
    rwa [hdeg] at hcomp

@[simp, grind =]
theorem mem_homPiece_iff {X Y : GradedShiftClosure ι C} {p : ι} {f : X ⟶ Y} :
    f ∈ GradedLinear.homPiece R ι X Y p ↔
      (f : X.obj ⟶ Y.obj) ∈ GradedLinear.homPiece R ι X.obj Y.obj (p + (Y.shift - X.shift)) := by
  change f ∈ ((GradedLinear.grading (R := R) (ι := ι) X.obj Y.obj).shift
    (Y.shift - X.shift)).piece p ↔ _
  rw [TauCeti.InternalGrading.shift_piece]; rfl

/-- `GradedShiftClosure.inclusion` is `ι`-graded linear. -/
instance instIsGradedLinearInclusion : Functor.IsGradedLinear (inclusion ι C) R ι where
  map_mem {X Y p f} hf := by
    rw [mem_homPiece_iff]
    change f ∈ GradedLinear.homPiece R ι X Y (p + ((0 : ι) - 0))
    simpa using hf

/-- `GradedShiftClosure.shiftFunctor C n` is `ι`-graded linear. -/
instance instIsGradedLinearShiftFunctor (n : ι) :
    Functor.IsGradedLinear (shiftFunctor C n) R ι where
  map_mem {X Y p f} hf := by
    rw [mem_homPiece_iff] at hf ⊢
    change (f : X.obj ⟶ Y.obj) ∈
      GradedLinear.homPiece R ι X.obj Y.obj (p + ((Y.shift + n) - (X.shift + n)))
    have hdeg : p + ((Y.shift + n) - (X.shift + n)) = p + (Y.shift - X.shift) := by abel
    rwa [hdeg]

/-- The forward morphism `(toShiftIso X n).hom` has homogeneous degree `-n`. -/
theorem toShiftIso_hom_mem (X : GradedShiftClosure ι C) (n : ι) :
    (toShiftIso X n).hom ∈ GradedLinear.homPiece R ι X ⟨X.obj, X.shift + n⟩ (-n) := by
  rw [mem_homPiece_iff, toShiftIso_hom]
  have hdeg : -n + ((X.shift + n) - X.shift) = 0 := by abel
  rw [hdeg]; exact GradedLinear.id_mem_homPiece X.obj

/-- The inverse morphism `(toShiftIso X n).inv` has homogeneous degree `n`. -/
theorem toShiftIso_inv_mem (X : GradedShiftClosure ι C) (n : ι) :
    (toShiftIso X n).inv ∈ GradedLinear.homPiece R ι ⟨X.obj, X.shift + n⟩ X n := by
  rw [mem_homPiece_iff, toShiftIso_inv]
  have hdeg : n + (X.shift - (X.shift + n)) = 0 := by abel
  rw [hdeg]; exact GradedLinear.id_mem_homPiece X.obj

end GradedStructure

end GradedShiftClosure

section TrivialGradingAndWitnesses

/-- Any `R`-linear preadditive category `C` carries the trivial `ℤ`-grading concentrated in degree
`0` (`TauCeti.trivialGrading`). -/
@[expose, instance_reducible]
noncomputable def GradedLinear.ofTrivialInt (R : Type w) [Semiring R]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] :
    GradedLinear R ℤ C where
  grading X Y := TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (X ⟶ Y))
  id_mem _ := by
    rw [TauCeti.InternalGrading.ofDecomposition_piece, TauCeti.mem_trivialGrading_iff]
    exact Or.inl rfl
  comp_mem hf hg := by
    rw [TauCeti.InternalGrading.ofDecomposition_piece, TauCeti.mem_trivialGrading_iff] at hf hg ⊢
    rcases hf with rfl | rfl
    · rcases hg with rfl | rfl
      · exact Or.inl (add_zero 0)
      · exact Or.inr Limits.comp_zero
    · exact Or.inr Limits.zero_comp

@[simp, grind =]
theorem GradedLinear.ofTrivialInt_grading (R : Type w) [Semiring R]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] (X Y : C) :
    (GradedLinear.ofTrivialInt R C).grading X Y =
      TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (X ⟶ Y)) :=
  rfl

/-- Under `GradedLinear.ofTrivialInt R C`, a morphism `f : X ⟶ Y` lies in homogeneous degree `p`
if and only if `p = 0` or `f = 0`. -/
theorem GradedLinear.mem_homPiece_ofTrivialInt_iff {R : Type w} [Semiring R]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] {X Y : C} {p : ℤ} {f : X ⟶ Y} :
    @Membership.mem _ _ SetLike.instMembership
        (@GradedLinear.homPiece R _ ℤ _ _ C _ _ _ (GradedLinear.ofTrivialInt R C) X Y p) f ↔
      p = 0 ∨ f = 0 := by
  change f ∈ (TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (X ⟶ Y))).piece p ↔
    _
  rw [TauCeti.InternalGrading.ofDecomposition_piece, TauCeti.mem_trivialGrading_iff]

/-- The trivial `ℤ`-grading on `ModuleCat.{v, w} R` over a commutative ring `R`. -/
@[expose, instance_reducible]
noncomputable def moduleCatTrivialGradedLinear (R : Type w) [CommRing R] :
    GradedLinear R ℤ (ModuleCat.{v, w} R) :=
  GradedLinear.ofTrivialInt R (ModuleCat.{v, w} R)

/-- Structural unfolding of `moduleCatTrivialGradedLinear`. -/
theorem moduleCatTrivialGradedLinear_def (R : Type w) [CommRing R] :
    moduleCatTrivialGradedLinear.{w, v} R = GradedLinear.ofTrivialInt R (ModuleCat.{v, w} R) :=
  rfl

@[simp, grind =]
theorem moduleCatTrivialGradedLinear_grading (R : Type w) [CommRing R]
    (M N : ModuleCat.{v, w} R) :
    (moduleCatTrivialGradedLinear.{w, v} R).grading M N =
      TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (M ⟶ N)) :=
  rfl

section ModuleCatWitnesses

variable (R : Type w) [CommRing R]

attribute [local instance] moduleCatTrivialGradedLinear

private lemma mem_homPiece_moduleCatTrivial {M N : ModuleCat.{w} R} {p : ℤ} {f : M ⟶ N} :
    f ∈ GradedLinear.homPiece R ℤ M N p ↔ p = 0 ∨ f = 0 :=
  GradedLinear.mem_homPiece_ofTrivialInt_iff

variable [Nontrivial R]

private lemma id_moduleCat_self_ne_zero : 𝟙 (ModuleCat.of R R) ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ f.hom 1) h)

/-- Over any nontrivial commutative ring `R`, `GradedShiftClosure ℤ (ModuleCat.{w} R)` admits a
nonzero isomorphism `e : X ≅ Y` concentrated in homogeneous degree `-1` (and outside degree `0`),
contrasting with `deg_eq_zero_of_iso_nat` for `ℕ`-gradings. -/
theorem exists_nonzero_deg_iso_gradedShiftClosure :
    ∃ (X Y : GradedShiftClosure ℤ (ModuleCat.{w} R)) (e : X ≅ Y),
      e.hom ≠ 0 ∧ e.hom ∈ GradedLinear.homPiece R ℤ X Y (-1) ∧
        e.hom ∉ GradedLinear.homPiece R ℤ X Y 0 := by
  refine ⟨⟨ModuleCat.of R R, 0⟩, ⟨ModuleCat.of R R, 0 + 1⟩,
    GradedShiftClosure.toShiftIso ⟨ModuleCat.of R R, 0⟩ 1, id_moduleCat_self_ne_zero R,
    GradedShiftClosure.toShiftIso_hom_mem ⟨ModuleCat.of R R, 0⟩ 1, ?_⟩
  rw [GradedShiftClosure.mem_homPiece_iff, mem_homPiece_moduleCatTrivial R]
  rintro (hdeg | hid)
  · simp at hdeg
  · exact id_moduleCat_self_ne_zero R hid

/-- Over any nontrivial commutative ring `R`, `GradedShiftClosure.resetShiftFunctor` on
`GradedShiftClosure ℤ (ModuleCat.{w} R)` is an additive `R`-linear endofunctor naturally isomorphic
to `𝟭 _` (via shift isomorphisms of distinct degrees) that fails to be graded linear, showing the
sharpness of the degree-zero hypothesis in `Functor.isGradedLinear_of_natIso_zero`. -/
theorem exists_not_isGradedLinear_functor :
    ∃ (F : GradedShiftClosure ℤ (ModuleCat.{w} R) ⥤ GradedShiftClosure ℤ (ModuleCat.{w} R)),
      ∃ (hAdd : F.Additive) (hLin : F.Linear R),
        Nonempty (F ≅ 𝟭 (GradedShiftClosure ℤ (ModuleCat.{w} R))) ∧
          ¬ @Functor.IsGradedLinear _ _ _ _ _ _ F R _ ℤ _ _ _ _ _ _ hAdd hLin := by
  refine ⟨GradedShiftClosure.resetShiftFunctor ℤ (ModuleCat.{w} R), inferInstance, inferInstance,
    ⟨GradedShiftClosure.resetShiftNatIso ℤ (ModuleCat.{w} R)⟩, fun hF ↦ ?_⟩
  have hmem := Functor.IsGradedLinear.map_mem
    (F := GradedShiftClosure.resetShiftFunctor ℤ (ModuleCat.{w} R))
    (GradedShiftClosure.toShiftIso_hom_mem (R := R) ⟨ModuleCat.of R R, 0⟩ 1)
  rw [GradedShiftClosure.mem_homPiece_iff, mem_homPiece_moduleCatTrivial R] at hmem
  rcases hmem with hdeg | hid
  · simp at hdeg
  · exact id_moduleCat_self_ne_zero R hid

end ModuleCatWitnesses

end TrivialGradingAndWitnesses

end PaperLib.CategoryTheory
