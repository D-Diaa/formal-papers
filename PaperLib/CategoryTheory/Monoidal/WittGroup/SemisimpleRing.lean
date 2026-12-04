/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.WittGroup.Ring
public import PaperLib.CategoryTheory.Monoidal.WittGroup.Semisimple
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Semisimple
public import TauCeti.CategoryTheory.Semisimple.GrothendieckRing

/-!
# The Witt Ring of a Symmetric Fusion Category via the Grothendieck Ring Modulo 2

For a braided fusion category `C` over an algebraically closed field `k` with `2` invertible,
`WittGroup C` embeds additively into the coordinate space `SimpleClasses C →₀ ZMod 2` (and hence
into `SimpleClasses C → ZMod 2` when `SimpleClasses C` is finite) and into the modulo-2
Grothendieck ring `SplitK0 C ⊗[ℤ] ZMod 2`, with a canonical left-inverse additive projection
killing all simple classes outside `SymmetricSimpleClasses C`.

When the braiding on `C` is symmetric (`SymmetricCategory C`), the multiplication on the Witt ring
`WittGroup C` is computed by embedding into `SplitK0 C ⊗[ℤ] ZMod 2`, multiplying in the
Grothendieck ring modulo 2, and projecting back to `WittGroup C`:
`x * y = splitK0ModTwoProj k (wittEmbedSplitK0ModTwo k x * wittEmbedSplitK0ModTwo k y)`.

## Main declarations

* `CategoryTheory.MonoidalCategory.wittToSplitK0ModTwoFinsupp`,
  `CategoryTheory.MonoidalCategory.splitK0ModTwoFinsuppToWitt`,
  `CategoryTheory.MonoidalCategory.wittToSplitK0ModTwo`,
  `CategoryTheory.MonoidalCategory.splitK0ModTwoToWitt`: coordinate-space embedding and left-inverse
  projection between `WittGroup C` and `SimpleClasses C →₀ ZMod 2` (respectively
  `SimpleClasses C → ZMod 2`).
* `CategoryTheory.MonoidalCategory.splitK0TensorZModTwoEquivFinsupp`,
  `CategoryTheory.MonoidalCategory.splitK0TensorZModTwoEquivFun`: canonical `ℤ`-linear equivalences
  identifying `SplitK0 C ⊗[ℤ] ZMod 2` with `SimpleClasses C →₀ ZMod 2` (respectively
  `SimpleClasses C → ZMod 2`).
* `CategoryTheory.MonoidalCategory.wittEmbedSplitK0ModTwo`,
  `CategoryTheory.MonoidalCategory.splitK0ModTwoProj`: additive embedding
  `WittGroup C →+ (SplitK0 C ⊗[ℤ] ZMod 2)` and its left-inverse projection killing non-symmetric
  simple classes.
* `CategoryTheory.MonoidalCategory.witt_mul_eq_proj_embed_mul`: multiplication in `WittGroup C` for
  a symmetric fusion category equals `p (embed x * embed y)` in `SplitK0 C ⊗[ℤ] ZMod 2`.
* `CategoryTheory.MonoidalCategory.wittGroup_fgModuleCat_algClosureRat_natCard` and
  `CategoryTheory.MonoidalCategory.instNontrivialWittGroupFGModuleCatAlgClosureRat`: concrete
  non-vacuity witnesses for `FGModuleCat.{0} (AlgebraicClosure ℚ)`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped TensorProduct ZeroObject

namespace CategoryTheory.MonoidalCategory

universe w w' v u

/-! ### Coordinate-space embedding and projection -/

section Coordinates

variable (k : Type w) [Field k] [IsAlgClosed k] [Invertible (2 : k)]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]

/-- Additive embedding `WittGroup C →+ (SimpleClasses C →₀ ZMod 2)`, extending the coordinate
isomorphism `wittGroupAddEquivSymmSimpleFinsupp` by `0` outside `SymmetricSimpleClasses C`. -/
noncomputable def wittToSplitK0ModTwoFinsupp :
    WittGroup C →+ (SimpleClasses C →₀ ZMod 2) :=
  (Finsupp.mapDomain.addMonoidHom (Subtype.val : SymmetricSimpleClasses C → SimpleClasses C)).comp
    (wittGroupAddEquivSymmSimpleFinsupp k).toAddMonoidHom

@[simp]
theorem wittToSplitK0ModTwoFinsupp_mk_of_isSymmetric (Q : QuadraticObj C)
    {s : SimpleClasses C} (hs : IsSymmetricSimpleClass s) :
    wittToSplitK0ModTwoFinsupp k (WittGroup.mk Q) s = (simpleMultiplicities Q.obj s : ZMod 2) := by
  change Finsupp.mapDomain Subtype.val
    (wittGroupAddEquivSymmSimpleFinsupp k (WittGroup.mk Q))
    (Subtype.val (⟨s, hs⟩ : SymmetricSimpleClasses C)) = _
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
    wittGroupAddEquivSymmSimpleFinsupp_mk]

@[simp]
theorem wittToSplitK0ModTwoFinsupp_mk_of_not_isSymmetric (Q : QuadraticObj C)
    {s : SimpleClasses C} (hs : ¬ IsSymmetricSimpleClass s) :
    wittToSplitK0ModTwoFinsupp k (WittGroup.mk Q) s = 0 := by
  change Finsupp.mapDomain Subtype.val
    (wittGroupAddEquivSymmSimpleFinsupp k (WittGroup.mk Q)) s = 0
  exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨t, ht⟩ ↦ hs (ht ▸ t.2)

@[simp]
theorem wittToSplitK0ModTwoFinsupp_mk_symmSimple (s : SymmetricSimpleClasses C) :
    wittToSplitK0ModTwoFinsupp k (WittGroup.mk s.quadraticObj) = Finsupp.single s.1 1 := by
  classical
  ext t
  by_cases ht : IsSymmetricSimpleClass t
  · rw [wittToSplitK0ModTwoFinsupp_mk_of_isSymmetric k _ ht,
      SymmetricSimpleClasses.quadraticObj_obj, simpleMultiplicities_simple,
      SimpleClasses.classOf_repr, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hst : s.1 = t <;> simp [hst]
  · rw [wittToSplitK0ModTwoFinsupp_mk_of_not_isSymmetric k _ ht, Finsupp.single_apply]
    have hst : s.1 ≠ t := fun h ↦ ht (h ▸ s.2)
    simp [hst]

/-- `wittToSplitK0ModTwoFinsupp` is injective. -/
theorem wittToSplitK0ModTwoFinsupp_injective :
    Function.Injective (wittToSplitK0ModTwoFinsupp k (C := C)) :=
  (Finsupp.mapDomain_injective Subtype.val_injective).comp
    (wittGroupAddEquivSymmSimpleFinsupp k).injective

/-- Restriction of finitely supported functions on `SimpleClasses C` to
`SymmetricSimpleClasses C`. -/
noncomputable def finsuppRestrictSymmSimple :
    (SimpleClasses C →₀ ZMod 2) →+ (SymmetricSimpleClasses C →₀ ZMod 2) where
  toFun f := Finsupp.comapDomain Subtype.val f Subtype.val_injective.injOn
  map_zero' := by ext s; simp
  map_add' f g := by ext s; simp

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
@[simp]
theorem finsuppRestrictSymmSimple_apply (f : SimpleClasses C →₀ ZMod 2)
    (s : SymmetricSimpleClasses C) :
    finsuppRestrictSymmSimple f s = f s.1 :=
  rfl

/-- Additive projection `(SimpleClasses C →₀ ZMod 2) →+ WittGroup C` that is left-inverse to
`wittToSplitK0ModTwoFinsupp` and kills all simple classes outside `SymmetricSimpleClasses C`. -/
noncomputable def splitK0ModTwoFinsuppToWitt :
    (SimpleClasses C →₀ ZMod 2) →+ WittGroup C :=
  (wittGroupAddEquivSymmSimpleFinsupp k).symm.toAddMonoidHom.comp finsuppRestrictSymmSimple

@[simp]
theorem splitK0ModTwoFinsuppToWitt_single_of_isSymmetric {s : SimpleClasses C}
    (hs : IsSymmetricSimpleClass s) (a : ZMod 2) :
    splitK0ModTwoFinsuppToWitt k (Finsupp.single s a) =
      if a = 0 then 0
      else WittGroup.mk (SymmetricSimpleClasses.quadraticObj ⟨s, hs⟩) := by
  have hcomap : finsuppRestrictSymmSimple (C := C) (Finsupp.single s a) =
      Finsupp.single (⟨s, hs⟩ : SymmetricSimpleClasses C) a := by
    classical
    ext t
    simp only [finsuppRestrictSymmSimple_apply, Finsupp.single_apply]
    by_cases hst : (⟨s, hs⟩ : SymmetricSimpleClasses C) = t
    · subst hst; simp
    · have hst1 : s ≠ t.1 := fun h ↦ hst (Subtype.ext h)
      simp [hst, hst1]
  change (wittGroupAddEquivSymmSimpleFinsupp k).symm
    (finsuppRestrictSymmSimple (Finsupp.single s a)) = _
  rw [hcomap, wittGroupAddEquivSymmSimpleFinsupp_symm_single]

@[simp]
theorem splitK0ModTwoFinsuppToWitt_single_of_not_isSymmetric {s : SimpleClasses C}
    (hs : ¬ IsSymmetricSimpleClass s) (a : ZMod 2) :
    splitK0ModTwoFinsuppToWitt k (Finsupp.single s a) = 0 := by
  have hcomap : finsuppRestrictSymmSimple (C := C) (Finsupp.single s a) = 0 := by
    classical
    ext t
    simp only [finsuppRestrictSymmSimple_apply, Finsupp.single_apply, Finsupp.zero_apply]
    have hst : s ≠ t.1 := fun h ↦ hs (h ▸ t.2)
    simp [hst]
  change (wittGroupAddEquivSymmSimpleFinsupp k).symm
    (finsuppRestrictSymmSimple (Finsupp.single s a)) = 0
  rw [hcomap, map_zero]

@[simp]
theorem splitK0ModTwoFinsuppToWitt_wittToSplitK0ModTwoFinsupp (x : WittGroup C) :
    splitK0ModTwoFinsuppToWitt k (wittToSplitK0ModTwoFinsupp k x) = x := by
  have hcomp : finsuppRestrictSymmSimple
      (Finsupp.mapDomain Subtype.val (wittGroupAddEquivSymmSimpleFinsupp k x)) =
      wittGroupAddEquivSymmSimpleFinsupp k x := by
    ext s
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ s
  change (wittGroupAddEquivSymmSimpleFinsupp k).symm
    (finsuppRestrictSymmSimple
      (Finsupp.mapDomain Subtype.val (wittGroupAddEquivSymmSimpleFinsupp k x))) = x
  rw [hcomp, AddEquiv.symm_apply_apply]

section FiniteCoordinates

variable [Finite (SimpleClasses C)]

/-- Additive embedding `WittGroup C →+ (SimpleClasses C → ZMod 2)` when `SimpleClasses C` is
finite. -/
noncomputable def wittToSplitK0ModTwo :
    WittGroup C →+ (SimpleClasses C → ZMod 2) :=
  (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2)
    (SimpleClasses C)).toAddEquiv.toAddMonoidHom.comp (wittToSplitK0ModTwoFinsupp k)

@[simp]
theorem wittToSplitK0ModTwo_mk_of_isSymmetric (Q : QuadraticObj C)
    {s : SimpleClasses C} (hs : IsSymmetricSimpleClass s) :
    wittToSplitK0ModTwo k (WittGroup.mk Q) s = (simpleMultiplicities Q.obj s : ZMod 2) :=
  wittToSplitK0ModTwoFinsupp_mk_of_isSymmetric k Q hs

@[simp]
theorem wittToSplitK0ModTwo_mk_of_not_isSymmetric (Q : QuadraticObj C)
    {s : SimpleClasses C} (hs : ¬ IsSymmetricSimpleClass s) :
    wittToSplitK0ModTwo k (WittGroup.mk Q) s = 0 :=
  wittToSplitK0ModTwoFinsupp_mk_of_not_isSymmetric k Q hs

/-- `wittToSplitK0ModTwo` is injective. -/
theorem wittToSplitK0ModTwo_injective :
    Function.Injective (wittToSplitK0ModTwo k (C := C)) :=
  (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C)).injective.comp
    (wittToSplitK0ModTwoFinsupp_injective k)

/-- Additive projection `(SimpleClasses C → ZMod 2) →+ WittGroup C` left-inverse to
`wittToSplitK0ModTwo` and killing all simple classes outside `SymmetricSimpleClasses C`. -/
noncomputable def splitK0ModTwoToWitt :
    (SimpleClasses C → ZMod 2) →+ WittGroup C :=
  (splitK0ModTwoFinsuppToWitt k).comp
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2)
      (SimpleClasses C)).symm.toAddEquiv.toAddMonoidHom

@[simp]
theorem splitK0ModTwoToWitt_wittToSplitK0ModTwo (x : WittGroup C) :
    splitK0ModTwoToWitt k (wittToSplitK0ModTwo k x) = x := by
  change splitK0ModTwoFinsuppToWitt k
    ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C)).symm
      ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C))
        (wittToSplitK0ModTwoFinsupp k x))) = x
  rw [LinearEquiv.symm_apply_apply, splitK0ModTwoFinsuppToWitt_wittToSplitK0ModTwoFinsupp]

@[simp]
theorem splitK0ModTwoToWitt_single_of_isSymmetric [DecidableEq (SimpleClasses C)]
    {s : SimpleClasses C} (hs : IsSymmetricSimpleClass s) (a : ZMod 2) :
    splitK0ModTwoToWitt k (Pi.single s a) =
      if a = 0 then 0
      else WittGroup.mk (SymmetricSimpleClasses.quadraticObj ⟨s, hs⟩) := by
  have hsymm : (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C)).symm
      (Pi.single s a) = Finsupp.single s a := by
    apply (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C)).injective
    rw [LinearEquiv.apply_symm_apply]
    ext t
    simp only [Pi.single_apply, Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst, Ne.symm hst]
  change splitK0ModTwoFinsuppToWitt k
    ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C)).symm
      (Pi.single s a)) = _
  rw [hsymm, splitK0ModTwoFinsuppToWitt_single_of_isSymmetric k hs]

@[simp]
theorem splitK0ModTwoToWitt_single_of_not_isSymmetric [DecidableEq (SimpleClasses C)]
    {s : SimpleClasses C} (hs : ¬ IsSymmetricSimpleClass s) (a : ZMod 2) :
    splitK0ModTwoToWitt k (Pi.single s a) = 0 := by
  have hsymm : (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C)).symm
      (Pi.single s a) = Finsupp.single s a := by
    apply (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C)).injective
    rw [LinearEquiv.apply_symm_apply]
    ext t
    simp only [Pi.single_apply, Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst, Ne.symm hst]
  change splitK0ModTwoFinsuppToWitt k
    ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C)).symm
      (Pi.single s a)) = 0
  rw [hsymm, splitK0ModTwoFinsuppToWitt_single_of_not_isSymmetric k hs]

end FiniteCoordinates

end Coordinates

/-! ### Bridge to `SplitK0 C ⊗[ℤ] ZMod 2` and multiplication formula -/

section SplitK0Bridge

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  [EssentiallySmall.{w'} C]

/-- Canonical `ℤ`-linear equivalence `(SplitK0 C ⊗[ℤ] ZMod 2) ≃ₗ[ℤ] (SimpleClasses C →₀ ZMod 2)`
induced by `TauCeti.SplitK0.simpleBasis C`. -/
noncomputable def splitK0TensorZModTwoEquivFinsupp :
    (SplitK0 C ⊗[ℤ] ZMod 2) ≃ₗ[ℤ] (SimpleClasses C →₀ ZMod 2) :=
  let _ := Classical.decEq (SimpleClasses C)
  TensorProduct.equivFinsuppOfBasisLeft (SplitK0.simpleBasis C)

@[simp]
theorem splitK0TensorZModTwoEquivFinsupp_of_tmul (X : C) (a : ZMod 2) (s : SimpleClasses C) :
    splitK0TensorZModTwoEquivFinsupp (SplitK0.of X ⊗ₜ[ℤ] a) s =
      (simpleMultiplicities X s : ZMod 2) * a := by
  let _ := Classical.decEq (SimpleClasses C)
  change TensorProduct.equivFinsuppOfBasisLeft (SplitK0.simpleBasis C) (SplitK0.of X ⊗ₜ[ℤ] a) s = _
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, SplitK0.simpleBasis_repr_of,
    Finsupp.mapRange_apply, zsmul_eq_mul, Int.cast_natCast]

theorem splitK0TensorZModTwoEquivFinsupp_simpleBasis_tmul (s : SimpleClasses C) (a : ZMod 2) :
    splitK0TensorZModTwoEquivFinsupp (SplitK0.simpleBasis C s ⊗ₜ[ℤ] a) = Finsupp.single s a := by
  classical
  ext t
  rw [SplitK0.simpleBasis_apply, splitK0TensorZModTwoEquivFinsupp_of_tmul,
    simpleMultiplicities_simple, SimpleClasses.classOf_repr, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases hst : s = t <;> simp [hst]

@[simp]
theorem splitK0TensorZModTwoEquivFinsupp_symm_single (s : SimpleClasses C) (a : ZMod 2) :
    splitK0TensorZModTwoEquivFinsupp.symm (Finsupp.single s a) =
      SplitK0.simpleBasis C s ⊗ₜ[ℤ] a := by
  apply splitK0TensorZModTwoEquivFinsupp.injective
  rw [LinearEquiv.apply_symm_apply, splitK0TensorZModTwoEquivFinsupp_simpleBasis_tmul]

/-- Canonical `ℤ`-linear equivalence `(SplitK0 C ⊗[ℤ] ZMod 2) ≃ₗ[ℤ] (SimpleClasses C → ZMod 2)`
when `SimpleClasses C` is finite. -/
noncomputable def splitK0TensorZModTwoEquivFun [Finite (SimpleClasses C)] :
    (SplitK0 C ⊗[ℤ] ZMod 2) ≃ₗ[ℤ] (SimpleClasses C → ZMod 2) :=
  splitK0TensorZModTwoEquivFinsupp.trans
    (Finsupp.linearEquivFunOnFinite ℤ (ZMod 2) (SimpleClasses C))

@[simp]
theorem splitK0TensorZModTwoEquivFun_of_tmul [Finite (SimpleClasses C)] (X : C) (a : ZMod 2)
    (s : SimpleClasses C) :
    splitK0TensorZModTwoEquivFun (SplitK0.of X ⊗ₜ[ℤ] a) s =
      (simpleMultiplicities X s : ZMod 2) * a :=
  splitK0TensorZModTwoEquivFinsupp_of_tmul X a s

end SplitK0Bridge

section EmbeddingAndProjection

variable (k : Type w) [Field k] [IsAlgClosed k] [Invertible (2 : k)]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w'} C]

/-- Canonical additive embedding `WittGroup C →+ (SplitK0 C ⊗[ℤ] ZMod 2)`, sending each symmetric
simple basis element `WittGroup.mk s.quadraticObj` to `SplitK0.simpleBasis C s.1 ⊗ₜ[ℤ] 1`. -/
noncomputable def wittEmbedSplitK0ModTwo :
    WittGroup C →+ (SplitK0 C ⊗[ℤ] ZMod 2) :=
  splitK0TensorZModTwoEquivFinsupp.symm.toAddMonoidHom.comp (wittToSplitK0ModTwoFinsupp k)

@[simp]
theorem wittEmbedSplitK0ModTwo_mk_symmSimple (s : SymmetricSimpleClasses C) :
    wittEmbedSplitK0ModTwo k (WittGroup.mk s.quadraticObj) =
      SplitK0.simpleBasis C s.1 ⊗ₜ[ℤ] (1 : ZMod 2) := by
  change splitK0TensorZModTwoEquivFinsupp.symm
    (wittToSplitK0ModTwoFinsupp k (WittGroup.mk s.quadraticObj)) = _
  rw [wittToSplitK0ModTwoFinsupp_mk_symmSimple, splitK0TensorZModTwoEquivFinsupp_symm_single]

/-- `wittEmbedSplitK0ModTwo` is injective. -/
theorem wittEmbedSplitK0ModTwo_injective :
    Function.Injective (wittEmbedSplitK0ModTwo k (C := C)) :=
  splitK0TensorZModTwoEquivFinsupp.symm.injective.comp (wittToSplitK0ModTwoFinsupp_injective k)

@[simp]
theorem splitK0TensorZModTwoEquivFinsupp_wittEmbedSplitK0ModTwo (x : WittGroup C) :
    splitK0TensorZModTwoEquivFinsupp (wittEmbedSplitK0ModTwo k x) =
      wittToSplitK0ModTwoFinsupp k x :=
  LinearEquiv.apply_symm_apply _ _

@[simp]
theorem splitK0TensorZModTwoEquivFun_wittEmbedSplitK0ModTwo [Finite (SimpleClasses C)]
    (x : WittGroup C) :
    splitK0TensorZModTwoEquivFun (wittEmbedSplitK0ModTwo k x) = wittToSplitK0ModTwo k x := by
  ext s
  change splitK0TensorZModTwoEquivFinsupp (wittEmbedSplitK0ModTwo k x) s =
    wittToSplitK0ModTwoFinsupp k x s
  rw [splitK0TensorZModTwoEquivFinsupp_wittEmbedSplitK0ModTwo]

/-- Canonical additive projection `(SplitK0 C ⊗[ℤ] ZMod 2) →+ WittGroup C` whose kernel is
spanned by `SplitK0.simpleBasis C s ⊗ₜ[ℤ] 1` for `¬ IsSymmetricSimpleClass s`, and which is
left-inverse to `wittEmbedSplitK0ModTwo`. -/
noncomputable def splitK0ModTwoProj :
    (SplitK0 C ⊗[ℤ] ZMod 2) →+ WittGroup C :=
  (splitK0ModTwoFinsuppToWitt k).comp splitK0TensorZModTwoEquivFinsupp.toAddMonoidHom

theorem splitK0ModTwoProj_simpleBasis_tmul_of_isSymmetric {s : SimpleClasses C}
    (hs : IsSymmetricSimpleClass s) (a : ZMod 2) :
    splitK0ModTwoProj k (SplitK0.simpleBasis C s ⊗ₜ[ℤ] a) =
      if a = 0 then 0
      else WittGroup.mk (SymmetricSimpleClasses.quadraticObj ⟨s, hs⟩) := by
  change splitK0ModTwoFinsuppToWitt k
    (splitK0TensorZModTwoEquivFinsupp (SplitK0.simpleBasis C s ⊗ₜ[ℤ] a)) = _
  rw [splitK0TensorZModTwoEquivFinsupp_simpleBasis_tmul,
    splitK0ModTwoFinsuppToWitt_single_of_isSymmetric k hs]

theorem splitK0ModTwoProj_simpleBasis_tmul_of_not_isSymmetric {s : SimpleClasses C}
    (hs : ¬ IsSymmetricSimpleClass s) (a : ZMod 2) :
    splitK0ModTwoProj k (SplitK0.simpleBasis C s ⊗ₜ[ℤ] a) = 0 := by
  change splitK0ModTwoFinsuppToWitt k
    (splitK0TensorZModTwoEquivFinsupp (SplitK0.simpleBasis C s ⊗ₜ[ℤ] a)) = 0
  rw [splitK0TensorZModTwoEquivFinsupp_simpleBasis_tmul,
    splitK0ModTwoFinsuppToWitt_single_of_not_isSymmetric k hs]

@[simp]
theorem splitK0ModTwoProj_wittEmbedSplitK0ModTwo (x : WittGroup C) :
    splitK0ModTwoProj k (wittEmbedSplitK0ModTwo k x) = x := by
  change splitK0ModTwoFinsuppToWitt k
    (splitK0TensorZModTwoEquivFinsupp (wittEmbedSplitK0ModTwo k x)) = x
  rw [splitK0TensorZModTwoEquivFinsupp_wittEmbedSplitK0ModTwo,
    splitK0ModTwoFinsuppToWitt_wittToSplitK0ModTwoFinsupp]

/-- For every non-singular quadratic object `Q`, the projection `splitK0ModTwoProj` sends the
Grothendieck class `SplitK0.of Q.obj ⊗ₜ[ℤ] 1` to `WittGroup.mk Q`. -/
@[simp]
theorem splitK0ModTwoProj_of_tmul_one (Q : QuadraticObj C) :
    splitK0ModTwoProj k (SplitK0.of Q.obj ⊗ₜ[ℤ] (1 : ZMod 2)) = WittGroup.mk Q := by
  apply (wittGroupAddEquivSymmSimpleFinsupp k).injective
  ext s
  have hL : wittGroupAddEquivSymmSimpleFinsupp k
      (splitK0ModTwoProj k (SplitK0.of Q.obj ⊗ₜ[ℤ] (1 : ZMod 2))) s =
      finsuppRestrictSymmSimple
        (splitK0TensorZModTwoEquivFinsupp (SplitK0.of Q.obj ⊗ₜ[ℤ] (1 : ZMod 2))) s := by
    exact congrFun (congrArg DFunLike.coe
      ((wittGroupAddEquivSymmSimpleFinsupp k).apply_symm_apply
        (finsuppRestrictSymmSimple
          (splitK0TensorZModTwoEquivFinsupp (SplitK0.of Q.obj ⊗ₜ[ℤ] (1 : ZMod 2)))))) s
  rw [hL, finsuppRestrictSymmSimple_apply, wittGroupAddEquivSymmSimpleFinsupp_mk,
    splitK0TensorZModTwoEquivFinsupp_of_tmul, mul_one]

/-- Compatibility of `splitK0ModTwoProj` with `splitK0ModTwoToWitt` via
`splitK0TensorZModTwoEquivFun`. -/
theorem splitK0ModTwoToWitt_eq_splitK0ModTwoProj [Finite (SimpleClasses C)]
    (f : SimpleClasses C → ZMod 2) :
    splitK0ModTwoToWitt k f = splitK0ModTwoProj k (splitK0TensorZModTwoEquivFun.symm f) := by
  change splitK0ModTwoFinsuppToWitt k
      ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SimpleClasses C)).symm f) =
    splitK0ModTwoFinsuppToWitt k
      (splitK0TensorZModTwoEquivFinsupp
        (splitK0TensorZModTwoEquivFinsupp.symm
          ((Finsupp.linearEquivFunOnFinite ℤ (ZMod 2) (SimpleClasses C)).symm f)))
  rw [LinearEquiv.apply_symm_apply]
  congr 1

end EmbeddingAndProjection

section MultiplicationFormula

variable (k : Type w) [Field k] [IsAlgClosed k] [Invertible (2 : k)]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]

/-- Coordinates of the product of two classes in `WittGroup C` are the mod-2 multiplicities of the
tensor product of underlying objects. -/
@[simp]
theorem wittGroupAddEquivSymmSimpleFinsupp_mul_mk (Q₁ Q₂ : QuadraticObj C)
    (u : SymmetricSimpleClasses C) :
    wittGroupAddEquivSymmSimpleFinsupp k (WittGroup.mk Q₁ * WittGroup.mk Q₂) u =
      (simpleMultiplicities (Q₁.obj ⊗ Q₂.obj) u.1 : ZMod 2) := by
  rw [← WittGroup.mk_tensor, wittGroupAddEquivSymmSimpleFinsupp_mk, QuadraticObj.tensor_obj]

/-- Structure constants of the Witt ring in the basis of symmetric simple classes are the fusion
coefficients modulo `2`. -/
theorem wittGroupAddEquivSymmSimpleFinsupp_mul_symmSimple (s t u : SymmetricSimpleClasses C) :
    wittGroupAddEquivSymmSimpleFinsupp k
        (WittGroup.mk s.quadraticObj * WittGroup.mk t.quadraticObj) u =
      (fusionCoeff k s.1 t.1 u.1 : ZMod 2) := by
  rw [wittGroupAddEquivSymmSimpleFinsupp_mul_mk, SymmetricSimpleClasses.quadraticObj_obj,
    SymmetricSimpleClasses.quadraticObj_obj, fusionCoeff_eq_simpleMultiplicities]

variable [EssentiallySmall.{w'} C]

/-- The additive embedding `wittEmbedSplitK0ModTwo` sends `1 : WittGroup C` to
`1 : SplitK0 C ⊗[ℤ] ZMod 2`. -/
@[simp]
theorem wittEmbedSplitK0ModTwo_one :
    wittEmbedSplitK0ModTwo k (1 : WittGroup C) = (1 : SplitK0 C ⊗[ℤ] ZMod 2) := by
  have hsingle : wittToSplitK0ModTwoFinsupp k (1 : WittGroup C) =
      Finsupp.single (SimpleClasses.classOf (𝟙_ C)) 1 := by
    classical
    ext t
    rw [← WittGroup.mk_one]
    by_cases ht : IsSymmetricSimpleClass t
    · rw [wittToSplitK0ModTwoFinsupp_mk_of_isSymmetric k _ ht, QuadraticObj.one_obj,
        simpleMultiplicities_simple, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hct : SimpleClasses.classOf (𝟙_ C) = t <;> simp [hct]
    · rw [wittToSplitK0ModTwoFinsupp_mk_of_not_isSymmetric k _ ht, Finsupp.single_apply]
      have hct : SimpleClasses.classOf (𝟙_ C) ≠ t :=
        fun h ↦ ht (h ▸ isSymmetricSimpleClass_classOf_unit)
      simp [hct]
  change splitK0TensorZModTwoEquivFinsupp.symm (wittToSplitK0ModTwoFinsupp k 1) =
    (1 : SplitK0 C) ⊗ₜ[ℤ] (1 : ZMod 2)
  rw [hsingle, splitK0TensorZModTwoEquivFinsupp_symm_single, SplitK0.one_eq_simpleBasis]

/-- **Multiplication in the Witt ring of a symmetric fusion category**: the product `x * y` in
`WittGroup C` is computed by embedding `x` and `y` into `SplitK0 C ⊗[ℤ] ZMod 2`, multiplying in
the Grothendieck ring modulo `2`, and applying the projection `splitK0ModTwoProj`. -/
theorem witt_mul_eq_proj_embed_mul (x y : WittGroup C) :
    x * y = splitK0ModTwoProj k (wittEmbedSplitK0ModTwo k x * wittEmbedSplitK0ModTwo k y) := by
  have hbasis : ∀ (s t : SymmetricSimpleClasses C),
      WittGroup.mk s.quadraticObj * WittGroup.mk t.quadraticObj =
        splitK0ModTwoProj k
          (wittEmbedSplitK0ModTwo k (WittGroup.mk s.quadraticObj) *
            wittEmbedSplitK0ModTwo k (WittGroup.mk t.quadraticObj)) := by
    intro s t
    rw [wittEmbedSplitK0ModTwo_mk_symmSimple, wittEmbedSplitK0ModTwo_mk_symmSimple,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, SplitK0.simpleBasis_apply,
      SplitK0.simpleBasis_apply, SplitK0.of_mul_of]
    have hobj : SplitK0.of (s.1.repr ⊗ t.1.repr) =
        SplitK0.of (s.quadraticObj.tensor t.quadraticObj).obj := rfl
    rw [hobj, splitK0ModTwoProj_of_tmul_one, WittGroup.mk_tensor]
  have hleft : ∀ (x : WittGroup C) (t : SymmetricSimpleClasses C),
      x * WittGroup.mk t.quadraticObj =
        splitK0ModTwoProj k
          (wittEmbedSplitK0ModTwo k x *
            wittEmbedSplitK0ModTwo k (WittGroup.mk t.quadraticObj)) := by
    intro x t
    rw [← (wittGroupAddEquivSymmSimpleFinsupp k).symm_apply_apply x]
    refine Finsupp.induction (wittGroupAddEquivSymmSimpleFinsupp k x) ?_ ?_
    · simp
    · intro s a f _ _ ih
      rw [map_add, add_mul, map_add, add_mul, map_add, ← ih]
      congr 1
      rw [wittGroupAddEquivSymmSimpleFinsupp_symm_single]
      split_ifs with ha
      · simp
      · exact hbasis s t
  rw [← (wittGroupAddEquivSymmSimpleFinsupp k).symm_apply_apply y]
  refine Finsupp.induction (wittGroupAddEquivSymmSimpleFinsupp k y) ?_ ?_
  · simp
  · intro t a f _ _ ih
    rw [map_add, mul_add, map_add, mul_add, map_add, ← ih]
    congr 1
    rw [wittGroupAddEquivSymmSimpleFinsupp_symm_single]
    split_ifs with ha
    · simp
    · exact hleft x t

/-- Function-space form of `witt_mul_eq_proj_embed_mul` when `SimpleClasses C` is finite. -/
theorem witt_mul_eq_splitK0ModTwoToWitt_mul [Finite (SimpleClasses C)] (x y : WittGroup C) :
    x * y = splitK0ModTwoToWitt k
      (splitK0TensorZModTwoEquivFun
        (splitK0TensorZModTwoEquivFun.symm (wittToSplitK0ModTwo k x) *
          splitK0TensorZModTwoEquivFun.symm (wittToSplitK0ModTwo k y))) := by
  rw [splitK0ModTwoToWitt_eq_splitK0ModTwoProj, LinearEquiv.symm_apply_apply,
    ← splitK0TensorZModTwoEquivFun_wittEmbedSplitK0ModTwo k x,
    ← splitK0TensorZModTwoEquivFun_wittEmbedSplitK0ModTwo k y,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact witt_mul_eq_proj_embed_mul k x y

end MultiplicationFormula

/-! ### Non-vacuity witnesses for a symmetric fusion category over an algebraically closed field -/

section NonVacuity

/-- Every simple object in `FGModuleCat.{0} K` over a field `K` is isomorphic to `𝟙_ _`. -/
private theorem fgModuleCat_simple_iso_unit (K : Type) [Field K] (X : FGModuleCat.{0} K)
    [Simple X] : Nonempty (X ≅ 𝟙_ (FGModuleCat.{0} K)) := by
  have hne : ¬ IsZero X := Simple.not_isZero X
  have hpos : 0 < Module.finrank K X := by
    by_contra h0
    have hfin : Module.finrank K X = 0 := Nat.eq_zero_of_not_pos h0
    have : Subsingleton X := Module.finrank_zero_iff.mp hfin
    exact hne ((Limits.IsZero.iff_id_eq_zero X).mpr (by ext x; exact Subsingleton.elim _ _))
  obtain ⟨v, hv⟩ : ∃ v : X, v ≠ 0 := by
    have : Nontrivial X := Module.nontrivial_of_finrank_pos hpos
    exact exists_ne 0
  let f : 𝟙_ (FGModuleCat.{0} K) ⟶ X :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton K X v)
  have hf : f ≠ 0 := fun h ↦ hv <| by
    have h1 := LinearMap.congr_fun
      (congrArg (fun g : 𝟙_ (FGModuleCat.{0} K) ⟶ X ↦ g.hom.hom) h) (1 : K)
    change (1 : K) • v = 0 at h1
    rwa [one_smul] at h1
  have : Simple (𝟙_ (FGModuleCat.{0} K)) := by
    let F := forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)
    let _ : Simple (F.obj (𝟙_ (FGModuleCat.{0} K))) :=
      simple_of_isSimpleModule (R := K) (M := K)
    exact F.simple_of_simple_obj (𝟙_ (FGModuleCat.{0} K))
  have : IsIso f := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

/-- The Witt group of `FGModuleCat.{0} (AlgebraicClosure ℚ)` has cardinality `2`. -/
theorem wittGroup_fgModuleCat_algClosureRat_natCard :
    Nat.card (WittGroup (FGModuleCat.{0} (AlgebraicClosure ℚ))) = 2 := by
  let _ : Invertible (2 : AlgebraicClosure ℚ) := invertibleOfNonzero two_ne_zero
  let _ : RigidCategory (FGModuleCat.{0} (AlgebraicClosure ℚ)) :=
    rigidCategoryOfRightRigidCategory
  let _ : Simple (𝟙_ (FGModuleCat.{0} (AlgebraicClosure ℚ))) := by
    let F := forget₂ (FGModuleCat.{0} (AlgebraicClosure ℚ)) (ModuleCat.{0} (AlgebraicClosure ℚ))
    let _ : Simple (F.obj (𝟙_ (FGModuleCat.{0} (AlgebraicClosure ℚ)))) :=
      simple_of_isSimpleModule (R := AlgebraicClosure ℚ) (M := AlgebraicClosure ℚ)
    exact F.simple_of_simple_obj (𝟙_ (FGModuleCat.{0} (AlgebraicClosure ℚ)))
  have : Subsingleton (SimpleClasses (FGModuleCat.{0} (AlgebraicClosure ℚ))) := by
    refine ⟨fun s t ↦ ?_⟩
    obtain ⟨es⟩ := fgModuleCat_simple_iso_unit (AlgebraicClosure ℚ) s.repr
    obtain ⟨et⟩ := fgModuleCat_simple_iso_unit (AlgebraicClosure ℚ) t.repr
    rw [← SimpleClasses.classOf_repr s, ← SimpleClasses.classOf_repr t,
      SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨es ≪≫ et.symm⟩
  have : Finite (SimpleClasses (FGModuleCat.{0} (AlgebraicClosure ℚ))) := inferInstance
  have : Unique (SymmetricSimpleClasses (FGModuleCat.{0} (AlgebraicClosure ℚ))) :=
    { default := SymmetricSimpleClasses.unit
      uniq := fun s ↦ Subtype.ext (Subsingleton.elim _ _) }
  rw [natCard_wittGroup (AlgebraicClosure ℚ), Nat.card_unique, pow_one]

/-- `WittGroup (FGModuleCat.{0} (AlgebraicClosure ℚ))` is nontrivial. -/
instance instNontrivialWittGroupFGModuleCatAlgClosureRat :
    Nontrivial (WittGroup (FGModuleCat.{0} (AlgebraicClosure ℚ))) := by
  have h := wittGroup_fgModuleCat_algClosureRat_natCard
  have : Finite (WittGroup (FGModuleCat.{0} (AlgebraicClosure ℚ))) :=
    Nat.finite_of_card_ne_zero (by omega)
  exact Finite.one_lt_card_iff_nontrivial.mp (by omega)

end NonVacuity

end CategoryTheory.MonoidalCategory
