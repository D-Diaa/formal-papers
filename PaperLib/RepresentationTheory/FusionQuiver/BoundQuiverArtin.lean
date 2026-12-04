module

public import PaperLib.RepresentationTheory.Quiver.BoundQuiver
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Examples.CategoryTheory.Exact.AlmostSplit
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Layer
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional

import PaperLib.RepresentationTheory.ArtinAlgebra.AuslanderReiten
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Ring.ULift
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Algebra.ULift
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.CategoryTheory.AlmostSplit.Equivalence
import TauCeti.CategoryTheory.Linear.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Admissible Bound Quivers, Artin-Algebra Package, and Auslander–Reiten Sequences

This module develops finite-dimensional bound-quiver representation theory over a field `k`:

1. **Finite-dimensional bound representations:** `FdBoundQuiverRep k Q I` and its `k`-linear
   equivalence `fdBoundQuiverRepEquivFGModuleCat` with `FGModuleCat (pathAlgebra k Q ⧸ I)`.
2. **Artin-algebra package and Auslander–Reiten sequences:** finite dimensionality, basicness,
   Artinian/Noetherian structure, nilpotent Jacobson radical, radical layer equivalences
   `J / J^2 ≃ₗ[k] R_Q / R_Q^2 ≃ₗ[k] R_Q / (R_Q^2 + I)`, corner arrow-count formulas
   `finrank (e_b (J/J^2) e_a) = Nat.card (a ⟶ b)`, and Auslander–Reiten existence
   `exists_isAlmostSplit_fdBoundQuiverRep` for non-projective indecomposables.
3. **One-loop witness:** the truncated quotient `k Q_oneLoop / R^2 ≃ₐ[k] DualNumber k` and its
   explicit 1-dimensional non-projective indecomposable simple representation ending an almost
   split sequence.
-/

public section

namespace Quiver

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.PathAlgebra
open TauCeti.QuiverRep (AnnihilatesIdeal)
open scoped ZeroObject ModuleCat.Algebra

universe u v w t x

/-! ### 1. Finite-Dimensional Bound Quiver Representations and `FGModuleCat` Equivalence -/

section FdBoundQuiverRep

variable (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] [Finite Q]

/-- Representations of `Q` over `k` annihilating `I` that are pointwise finite-dimensional. -/
@[expose] def isFdBoundQuiverRep (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fun M ↦ AnnihilatesIdeal k Q I M ∧ IsFinDim k Q M

/-- Definitional unfolding of `Quiver.isFdBoundQuiverRep`. -/
theorem isFdBoundQuiverRep_def (I : Ideal (pathAlgebra k Q)) (M : QuiverRep.{u, v, w, t} k Q) :
    isFdBoundQuiverRep k Q I M = (AnnihilatesIdeal k Q I M ∧ IsFinDim k Q M) := rfl

variable {k Q} in
/-- Characterization of membership in `Quiver.isFdBoundQuiverRep`. -/
@[simp, grind =] theorem isFdBoundQuiverRep_iff {I : Ideal (pathAlgebra k Q)}
    {M : QuiverRep.{u, v, w, t} k Q} :
    isFdBoundQuiverRep k Q I M ↔ AnnihilatesIdeal k Q I M ∧ IsFinDim k Q M := Iff.rfl

/-- Full subcategory of finite-dimensional bound representations of `(Q, I)` over `k`. -/
abbrev FdBoundQuiverRep (I : Ideal (pathAlgebra k Q)) :=
  (isFdBoundQuiverRep.{u, v, w, t} k Q I).FullSubcategory

instance instContainsZeroIsFdBoundQuiverRep (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty.ContainsZero (isFdBoundQuiverRep.{u, v, w, t} k Q I) :=
  ⟨0, Limits.isZero_zero _, QuiverRep.annihilatesIdeal_zero I,
    ObjectProperty.prop_of_isZero (IsFinDim k Q) (Limits.isZero_zero _)⟩

instance instIsClosedUnderSubobjectsIsFdBoundQuiverRep (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty.IsClosedUnderSubobjects (isFdBoundQuiverRep.{u, v, w, t} k Q I) :=
  ⟨fun f _ h ↦ ⟨QuiverRep.annihilatesIdeal_of_mono f h.1, h.2.of_mono f⟩⟩

instance instIsClosedUnderQuotientsIsFdBoundQuiverRep (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty.IsClosedUnderQuotients (isFdBoundQuiverRep.{u, v, w, t} k Q I) :=
  ⟨fun f _ h ↦ ⟨QuiverRep.annihilatesIdeal_of_epi f h.1, h.2.of_epi f⟩⟩

instance instIsClosedUnderIsomorphismsIsFdBoundQuiverRep (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty.IsClosedUnderIsomorphisms (isFdBoundQuiverRep.{u, v, w, t} k Q I) :=
  ⟨fun e h ↦ ⟨QuiverRep.annihilatesIdeal_of_iso e h.1, h.2.of_iso e⟩⟩

instance instIsClosedUnderBinaryProductsIsFdBoundQuiverRep (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty.IsClosedUnderBinaryProducts (isFdBoundQuiverRep.{u, v, w, t} k Q I) :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun A B hA hB ↦
    ⟨(QuiverRep.annihilatesIdeal_biprod_iff A B).mpr ⟨hA.1, hB.1⟩,
      ObjectProperty.prop_biprod_of_isClosedUnderBinaryProducts (IsFinDim k Q) hA.2 hB.2⟩

instance instIsClosedUnderFiniteProductsIsFdBoundQuiverRep (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty.IsClosedUnderFiniteProducts (isFdBoundQuiverRep.{u, v, w, t} k Q I) :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

variable {k Q} in
/-- Forgetful functor from finite-dimensional bound representations to all bound representations. -/
@[expose] def fdBoundToBound (I : Ideal (pathAlgebra k Q)) :
    FdBoundQuiverRep.{u, v, w, t} k Q I ⥤ (AnnihilatesIdeal.{u, v, w, t} k Q I).FullSubcategory :=
  ObjectProperty.lift _ (isFdBoundQuiverRep k Q I).ι (fun M ↦ M.property.1)

instance instFullFdBoundToBound (I : Ideal (pathAlgebra k Q)) :
    (fdBoundToBound.{u, v, w, t} I).Full :=
  ⟨fun f ↦ ⟨ObjectProperty.homMk f.hom, rfl⟩⟩

instance instFaithfulFdBoundToBound (I : Ideal (pathAlgebra k Q)) :
    (fdBoundToBound.{u, v, w, t} I).Faithful :=
  ⟨fun h ↦ ObjectProperty.hom_ext _
    (by simpa [fdBoundToBound] using congrArg InducedCategory.Hom.hom h)⟩

instance instAdditiveFdBoundToBound (I : Ideal (pathAlgebra k Q)) :
    (fdBoundToBound.{u, v, w, t} I).Additive :=
  ⟨fun {_ _} _ _ ↦ ObjectProperty.hom_ext _ rfl⟩

instance instLinearFdBoundToBound (I : Ideal (pathAlgebra k Q)) :
    (fdBoundToBound.{u, v, w, t} I).Linear k :=
  ⟨fun {_ _} _ _ ↦ ObjectProperty.hom_ext _ rfl⟩

variable {k Q} in
/-- A bound representation of `(Q, I)` is pointwise finite-dimensional iff its associated
`(pathAlgebra k Q ⧸ I)`-module is finitely generated (for `I` admissible and `Q` finite). -/
theorem isFinDim_iff_module_finite_boundQuiver [∀ a b : Q, Finite (a ⟶ b)]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I)
    (M : (AnnihilatesIdeal.{u, v, w, t} k Q I).FullSubcategory) :
    IsFinDim k Q M.obj ↔
      Module.Finite (pathAlgebra k Q ⧸ I)
        ((QuiverRep.boundQuiverRepEquivalence.{u, v, w, t} k Q I).functor.obj M) := by
  let E := QuiverRep.boundQuiverRepEquivalence.{u, v, w, t} k Q I
  let X := E.functor.obj M; let Y := (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj X
  let eRes : (X : Type t) ≃ₗ[k] (Y : Type t) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        change algebraMap k (pathAlgebra k Q ⧸ I) c • x =
          Ideal.Quotient.mk I (algebraMap k (pathAlgebra k Q) c) • x
        rw [show Ideal.Quotient.mk I (algebraMap k (pathAlgebra k Q) c) =
          algebraMap k (pathAlgebra k Q ⧸ I) c from (Ideal.Quotient.mkₐ k I).commutes c] }
  have hXY : Module.Finite k X ↔ Module.Finite k Y :=
    ⟨fun _ ↦ Module.Finite.equiv eRes, fun _ ↦ Module.Finite.equiv eRes.symm⟩
  constructor
  · intro hfd
    have hfdInv : IsFinDim k Q ((quiverRepEquivalence.{u, v, w, t} k Q).inverse.obj Y) := by
      have h' : IsFinDim k Q (E.inverse.obj X).obj :=
        hfd.of_iso ((AnnihilatesIdeal k Q I).ι.mapIso (E.unitIso.app M))
      rwa [QuiverRep.boundQuiverRepEquivalence_inverse_obj_obj,
        ← quiverRepEquivalence_inverse] at h'
    have : Module.Finite k (((quiverRepEquivalence.{u, v, w, t} k Q).inverse ⋙
        (quiverRepEquivalence.{u, v, w, t} k Q).functor).obj Y) :=
      module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim k Q _ hfdInv
    have : Module.Finite k X := hXY.mpr (Module.Finite.equiv
      (((quiverRepEquivalence.{u, v, w, t} k Q).counitIso.app Y).toLinearEquiv.restrictScalars k))
    exact Module.Finite.of_restrictScalars_finite k (pathAlgebra k Q ⧸ I) X
  · intro _
    have : Module.Finite k (pathAlgebra k Q ⧸ I) := hI.finiteDimensional_quotient
    have : Module.Finite k X := Module.Finite.trans (pathAlgebra k Q ⧸ I) X
    have hfinInv : IsFinDim k Q (E.inverse.obj X).obj := by
      rw [QuiverRep.boundQuiverRepEquivalence_inverse_obj_obj]
      exact isFinDim_quiverRepFunctor_obj k Q Y (hXY.mp ‹_›)
    exact hfinInv.of_iso ((AnnihilatesIdeal k Q I).ι.mapIso (E.unitIso.symm.app M))

private theorem isFinDim_boundQuiver_inverse_obj [∀ a b : Q, Finite (a ⟶ b)]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I)
    (X : FGModuleCat.{t} (pathAlgebra k Q ⧸ I)) :
    IsFinDim k Q
      ((QuiverRep.boundQuiverRepEquivalence.{u, v, w, t} k Q I).inverse.obj X.obj).obj := by
  let E := QuiverRep.boundQuiverRepEquivalence.{u, v, w, t} k Q I
  have : Module.Finite (pathAlgebra k Q ⧸ I)
      ((𝟭 (ModuleCat (pathAlgebra k Q ⧸ I))).obj X.obj) := X.property
  exact (isFinDim_iff_module_finite_boundQuiver hI (E.inverse.obj X.obj)).mpr
    (Module.Finite.equiv (E.counitIso.app X.obj).toLinearEquiv.symm)

/-- **Equivalence between finite-dimensional bound representations of `(Q, I)` and
`FGModuleCat (pathAlgebra k Q ⧸ I)`** for any admissible ideal `I` over a finite quiver `Q`. -/
noncomputable def fdBoundQuiverRepEquivFGModuleCat [∀ a b : Q, Finite (a ⟶ b)]
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    FdBoundQuiverRep.{u, v, w, t} k Q I ≌ FGModuleCat.{t} (pathAlgebra k Q ⧸ I) where
  functor := (ModuleCat.isFG (pathAlgebra k Q ⧸ I)).lift
    (fdBoundToBound I ⋙ (QuiverRep.boundQuiverRepEquivalence k Q I).functor)
    (fun M ↦ (isFinDim_iff_module_finite_boundQuiver hI ((fdBoundToBound I).obj M)).mp M.property.2)
  inverse := (isFdBoundQuiverRep k Q I).lift
    ((ModuleCat.isFG (pathAlgebra k Q ⧸ I)).ι ⋙
      (QuiverRep.boundQuiverRepEquivalence k Q I).inverse ⋙ (AnnihilatesIdeal k Q I).ι)
    (fun X ↦ ⟨((QuiverRep.boundQuiverRepEquivalence k Q I).inverse.obj X.obj).property,
      isFinDim_boundQuiver_inverse_obj k Q hI X⟩)
  unitIso := NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ ((AnnihilatesIdeal k Q I).ι.mapIso
      ((QuiverRep.boundQuiverRepEquivalence k Q I).unitIso.app ((fdBoundToBound I).obj M))))
    (fun f ↦ ObjectProperty.hom_ext _ (by
      have hn := congrArg InducedCategory.Hom.hom
        ((QuiverRep.boundQuiverRepEquivalence k Q I).unitIso.hom.naturality
          ((fdBoundToBound I).map f))
      exact hn))
  counitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _
      ((QuiverRep.boundQuiverRepEquivalence k Q I).counitIso.app X.obj))
    (fun f ↦ ObjectProperty.hom_ext _
      ((QuiverRep.boundQuiverRepEquivalence k Q I).counitIso.hom.naturality f.hom))
  functor_unitIso_comp M := ObjectProperty.hom_ext _
    ((QuiverRep.boundQuiverRepEquivalence k Q I).functor_unitIso_comp ((fdBoundToBound I).obj M))

variable {k Q} in
/-- Underlying representation of the inverse of `fdBoundQuiverRepEquivFGModuleCat`. -/
@[simp, grind =] theorem fdBoundQuiverRepEquivFGModuleCat_inverse_obj_obj
    [∀ a b : Q, Finite (a ⟶ b)] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    (hI : IsAdmissibleIdeal I) (X : FGModuleCat.{t} (pathAlgebra k Q ⧸ I)) :
    ((fdBoundQuiverRepEquivFGModuleCat.{u, v, w, t} k Q I hI).inverse.obj X).obj =
      (quiverRepFunctor.{u, v, w, t} k Q).obj
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj X.obj) :=
  QuiverRep.boundQuiverRepEquivalence_inverse_obj_obj X.obj

instance instAdditiveFdBoundQuiverRepEquivFGModuleCatFunctor [∀ a b : Q, Finite (a ⟶ b)]
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    (fdBoundQuiverRepEquivFGModuleCat.{u, v, w, t} k Q I hI).functor.Additive :=
  ⟨fun {_ _} f g ↦ ObjectProperty.hom_ext _ (by
    change (QuiverRep.boundQuiverRepEquivalence k Q I).functor.map ((fdBoundToBound I).map (f + g))
      = _
    rw [Functor.map_add, Functor.map_add]; rfl)⟩

instance instAdditiveFdBoundQuiverRepEquivFGModuleCatInverse [∀ a b : Q, Finite (a ⟶ b)]
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    (fdBoundQuiverRepEquivFGModuleCat.{u, v, w, t} k Q I hI).inverse.Additive :=
  ⟨fun {_ _} f g ↦ ObjectProperty.hom_ext _ (by
    change ((QuiverRep.boundQuiverRepEquivalence k Q I).inverse.map (f.hom + g.hom)).hom = _
    rw [Functor.map_add]; rfl)⟩

instance instLinearFdBoundQuiverRepEquivFGModuleCatFunctor [∀ a b : Q, Finite (a ⟶ b)]
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    (fdBoundQuiverRepEquivFGModuleCat.{u, v, w, t} k Q I hI).functor.Linear k :=
  ⟨fun {_ _} f r ↦ ObjectProperty.hom_ext _ (by
    change (QuiverRep.boundQuiverRepEquivalence k Q I).functor.map ((fdBoundToBound I).map (r • f))
      = r • (QuiverRep.boundQuiverRepEquivalence k Q I).functor.map ((fdBoundToBound I).map f)
    rw [show (fdBoundToBound I).map (r • f) = r • (fdBoundToBound I).map f from rfl,
      Functor.map_smul])⟩

instance instLinearFdBoundQuiverRepEquivFGModuleCatInverse [∀ a b : Q, Finite (a ⟶ b)]
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    (fdBoundQuiverRepEquivFGModuleCat.{u, v, w, t} k Q I hI).inverse.Linear k :=
  ⟨fun {_ _} f r ↦ ObjectProperty.hom_ext _ (by
    change ((QuiverRep.boundQuiverRepEquivalence k Q I).inverse.map (r • f).hom).hom = _
    rw [show (r • f).hom = r • f.hom from rfl, Functor.map_smul]; rfl)⟩

end FdBoundQuiverRep

/-! ### 2. Bound-Quiver Artin-Algebra Package, Radical Layer, and Auslander–Reiten Bridge -/

section ArtinPackage

section VertexIdempotents
variable (k : Type u) {Q : Type v} [CommRing k] [_root_.Quiver.{w} Q]

section FiniteVert
variable [Finite Q] (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

/-- Image of the vertex idempotent `e_v` in `pathAlgebra k Q ⧸ I`. -/
@[expose] noncomputable def quotVertexIdempotent (v : Q) : pathAlgebra k Q ⧸ I :=
  Ideal.Quotient.mk I (vertexIdempotent k v)

/-- Definitional unfolding of `Quiver.quotVertexIdempotent`. -/
theorem quotVertexIdempotent_def (v : Q) :
    quotVertexIdempotent k I v = Ideal.Quotient.mk I (vertexIdempotent k v) := rfl

/-- Simp-normal form for `Quiver.quotVertexIdempotent`. -/
@[simp, grind =] theorem quotVertexIdempotent_eq_mk (v : Q) :
    quotVertexIdempotent k I v = Ideal.Quotient.mk I (vertexIdempotent k v) := rfl

variable {k I} in
/-- Vertex idempotents remain nonzero in `pathAlgebra k Q ⧸ I` whenever `I` is admissible. -/
theorem quotVertexIdempotent_ne_zero [Nontrivial k] (hI : IsAdmissibleIdeal I) (v : Q) :
    quotVertexIdempotent k I v ≠ 0 := by
  rw [quotVertexIdempotent_eq_mk, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact hI.vertexIdempotent_notMem v

end FiniteVert

/-- Vertex idempotents form a complete orthogonal family in `pathAlgebra k Q ⧸ I`. -/
theorem completeOrthogonalIdempotents_quotVertexIdempotent [Fintype Q]
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    CompleteOrthogonalIdempotents (quotVertexIdempotent k I) :=
  (completeOrthogonalIdempotents_vertexIdempotent k Q).map (Ideal.Quotient.mkₐ k I).toRingHom

end VertexIdempotents

section RadicalAndLayers
variable (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] [Finite Q]

private theorem map_arrowIdeal_pow_le {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] :
    ∀ n : ℕ, ((arrowIdeal k Q).map (Ideal.Quotient.mk I)) ^ n ≤
      (arrowIdeal k Q ^ n).map (Ideal.Quotient.mk I)
  | 0 => by simp only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.map_top, le_rfl]
  | n + 1 => by
    rw [Submodule.pow_succ, Submodule.pow_succ]; intro x hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun _ _ ↦ Submodule.add_mem _)
    obtain ⟨a', ha', rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (map_arrowIdeal_pow_le n ha)
    obtain ⟨b', hb', rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hb
    rw [← map_mul]; exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul ha' hb')

section RadicalProps
variable {k Q}

/-- For admissible `I`, some power `m ≥ 2` of the Jacobson radical of `pathAlgebra k Q ⧸ I` is 0. -/
theorem pow_jacobson_quotient_eq_bot {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    (hI : IsAdmissibleIdeal I) :
    ∃ m : ℕ, 2 ≤ m ∧ Ring.jacobson (pathAlgebra k Q ⧸ I) ^ m = ⊥ := by
  obtain ⟨N, hN⟩ := hI.exists_arrowIdeal_pow_le
  refine ⟨max N 2, le_max_right N 2, le_antisymm ?_ bot_le⟩
  rw [hI.jacobson_eq_map_arrowIdeal]
  refine (map_arrowIdeal_pow_le k Q (max N 2)).trans (Ideal.map_le_iff_le_comap.mpr fun x hx ↦
    Ideal.mem_comap.mpr ?_)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hN ((Ideal.pow_le_pow_right (le_max_left N 2)) hx))]
  exact zero_mem _

/-- The Jacobson radical of a bound quiver algebra `pathAlgebra k Q ⧸ I` is nilpotent. -/
theorem isNilpotent_jacobson_quotient {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    (hI : IsAdmissibleIdeal I) : IsNilpotent (Ring.jacobson (pathAlgebra k Q ⧸ I)) :=
  have ⟨m, _, hm⟩ := pow_jacobson_quotient_eq_bot hI; ⟨m, hm⟩

/-- Any admissible bound quiver algebra with finitely many arrows is an Artinian ring. -/
theorem isArtinianRing_boundQuiverQuotient [∀ a b : Q, Finite (a ⟶ b)]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    IsArtinianRing (pathAlgebra k Q ⧸ I) :=
  have := hI.finiteDimensional_quotient; IsArtinianRing.of_finite k _

/-- Any admissible bound quiver algebra with finitely many arrows is a Noetherian ring. -/
theorem isNoetherianRing_boundQuiverQuotient [∀ a b : Q, Finite (a ⟶ b)]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    IsNoetherianRing (pathAlgebra k Q ⧸ I) :=
  have := hI.finiteDimensional_quotient; IsNoetherianRing.of_finite k _

end RadicalProps

/-- The `k`-vector space quotient `R_Q / R_Q^2` of the arrow ideal modulo its square. -/
noncomputable abbrev arrowIdealModSq : Type (max u v w) :=
  (arrowIdeal k Q).restrictScalars k ⧸
    ((arrowIdeal k Q ^ 2).restrictScalars k).comap ((arrowIdeal k Q).restrictScalars k).subtype

/-- The `k`-vector space quotient `R_Q / (R_Q^2 + I)` for an ideal `I` of `pathAlgebra k Q`. -/
noncomputable abbrev arrowIdealModSqSup (I : Ideal (pathAlgebra k Q)) : Type (max u v w) :=
  (arrowIdeal k Q).restrictScalars k ⧸
    ((arrowIdeal k Q ^ 2 ⊔ I).restrictScalars k).comap ((arrowIdeal k Q).restrictScalars k).subtype

variable {k Q} in
/-- Canonical quotient isomorphism `R_Q / (R_Q^2 + I) ≃ₗ[k] R_Q / R_Q^2` for admissible `I`. -/
noncomputable def arrowIdealModSqSupEquiv {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    (hI : IsAdmissibleIdeal I) : arrowIdealModSqSup k Q I ≃ₗ[k] arrowIdealModSq k Q :=
  Submodule.quotEquivOfEq _ _ (by simp [sup_of_le_left hI.le_arrowIdeal_sq])

/-- Identification of the degree-one arrow space `grade k Q 1` with `R_Q / R_Q^2`. -/
noncomputable def gradeOneEquivArrowIdealModSq : grade k Q 1 ≃ₗ[k] arrowIdealModSq k Q := by
  let sub :=
    ((arrowIdeal k Q ^ 2).restrictScalars k).comap ((arrowIdeal k Q).restrictScalars k).subtype
  let φ : grade k Q 1 →ₗ[k] arrowIdealModSq k Q := sub.mkQ.comp ((grade k Q 1).inclusion
    fun x hx ↦ by simpa [Submodule.pow_one] using mem_arrowIdeal_pow.2 (grade_le_pathSpan k Q 1 hx))
  refine LinearEquiv.ofBijective φ
    ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_), fun y ↦ ?_⟩
  · have hx2 : x.1 ∈ pathSpan k Q 2 := by simpa [φ, sub, mem_arrowIdeal_pow] using hx
    refine Subtype.ext ((pathAlgebraBasis k Q).repr.injective ?_)
    simp only [ZeroMemClass.coe_zero, map_zero]; refine Finsupp.ext fun p ↦ ?_; by_contra hp
    have h1 := mem_grade_iff.1 x.2 p (Finsupp.mem_support_iff.2 hp)
    have h2 := mem_pathSpan_iff.1 hx2 p hp; omega
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    have hy : y.1 ∈ pathSpan k Q 1 := mem_arrowIdeal_pow.mp
      ((Submodule.pow_one (arrowIdeal k Q)).symm ▸
        (Submodule.restrictScalars_mem k (arrowIdeal k Q) y.1).mp y.2)
    rw [pathSpan_eq_grade_sup_pathSpan_succ k Q 1] at hy
    obtain ⟨g, hg, z, hz, hgz⟩ := Submodule.mem_sup.1 hy; refine ⟨⟨g, hg⟩, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hdiff : g - y.1 = -z := by rw [← hgz, sub_add_eq_sub_sub, sub_self, zero_sub]
    simpa [sub, mem_arrowIdeal_pow, hdiff] using Submodule.neg_mem _ hz

variable {k Q} in
/-- Linear equivalence `J / J^2 ≃ₗ[k] R_Q / R_Q^2` for any admissible ideal `I`. -/
noncomputable def boundQuiverRadicalLayerEquivArrowIdealModSq
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    boundQuiverRadicalLayer k Q I ≃ₗ[k] arrowIdealModSq k Q :=
  hI.radicalLayerEquiv.symm.trans (gradeOneEquivArrowIdealModSq k Q)

/-- The dimension of `R_Q / R_Q^2` equals the number of arrows of `Q`. -/
theorem finrank_arrowIdealModSq_eq_card_arrows :
    Module.finrank k (arrowIdealModSq k Q) = Nat.card (Σ a b : Q, a ⟶ b) := by
  rw [← (gradeOneEquivArrowIdealModSq k Q).finrank_eq]
  exact Module.finrank_eq_nat_card_basis (arrowBasis k Q)

variable {k Q} in
/-- For any admissible ideal `I`, `finrank (R_Q / (R_Q^2 + I))` equals the number of arrows. -/
theorem finrank_arrowIdealModSqSup_eq_card_arrows {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    (hI : IsAdmissibleIdeal I) :
    Module.finrank k (arrowIdealModSqSup k Q I) = Nat.card (Σ a b : Q, a ⟶ b) := by
  rw [(arrowIdealModSqSupEquiv hI).finrank_eq, finrank_arrowIdealModSq_eq_card_arrows]

private noncomputable def radicalLayerCornerMap (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]
    (a b : Q) :
    (Ring.jacobson (pathAlgebra k Q ⧸ I)).restrictScalars k →ₗ[k] boundQuiverRadicalLayer k Q I :=
  (boundQuiverRadicalLayer.mk I).comp
    ({ toFun := fun x ↦ ⟨quotVertexIdempotent k I b * x.1 * quotVertexIdempotent k I a,
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ x.2)⟩
       map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add, add_mul])
       map_smul' := fun c x ↦ Subtype.ext (by
         change quotVertexIdempotent k I b * (c • x.1) * quotVertexIdempotent k I a =
           c • (quotVertexIdempotent k I b * x.1 * quotVertexIdempotent k I a)
         rw [mul_smul_comm, smul_mul_assoc]) } :
      (Ring.jacobson (pathAlgebra k Q ⧸ I)).restrictScalars k →ₗ[k]
        (Ring.jacobson (pathAlgebra k Q ⧸ I)).restrictScalars k)

/-- The `(b, a)`-corner subspace `e_b (J/J^2) e_a` of the first radical layer. -/
noncomputable def radicalLayerCorner (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] (a b : Q) :
    Submodule k (boundQuiverRadicalLayer k Q I) :=
  LinearMap.range (radicalLayerCornerMap k Q I a b)

private theorem radicalLayerCornerMap_ofArrow [DecidableEq Q] (I : Ideal (pathAlgebra k Q))
    [I.IsTwoSided] (hI : IsAdmissibleIdeal I) (a b : Q) (e : Σ u v : Q, u ⟶ v)
    (he : Ideal.Quotient.mk I (ofArrow e.2.2) ∈ Ring.jacobson (pathAlgebra k Q ⧸ I)) :
    radicalLayerCornerMap k Q I a b ⟨Ideal.Quotient.mk I (ofArrow e.2.2), he⟩ =
      if e.1 = a ∧ e.2.1 = b then hI.radicalLayerBasis e else 0 := by
  have hmul : quotVertexIdempotent k I b * Ideal.Quotient.mk I (ofArrow e.2.2) *
      quotVertexIdempotent k I a =
      Ideal.Quotient.mk I (vertexIdempotent k b * ofArrow e.2.2 * vertexIdempotent k a) := by
    simp [quotVertexIdempotent]
  dsimp only [radicalLayerCornerMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : e.1 = a ∧ e.2.1 = b
  · rcases h with ⟨rfl, rfl⟩; simp only [true_and, ite_true, hI.radicalLayerBasis_apply]
    congr 1; apply Subtype.ext; dsimp only; rw [hmul, ofArrow_eq_ofPath,
      vertexIdempotent_mul_ofPath, ofPath_mul_vertexIdempotent, ← ofArrow_eq_ofPath]
  · simp only [h, ite_false]
    have hzero : (vertexIdempotent k b * ofArrow e.2.2 * vertexIdempotent k a : pathAlgebra k Q) =
        0 := by
      rw [ofArrow_eq_ofPath]; by_cases hb : b = e.2.1
      · subst hb; rw [vertexIdempotent_mul_ofPath,
          ofPath_mul_vertexIdempotent_of_ne _ fun h' ↦ h ⟨h'.symm, rfl⟩]
      · rw [vertexIdempotent_mul_ofPath_of_ne _ hb, zero_mul]
    rw [boundQuiverRadicalLayer.mk_eq_zero (I := I)]
    change quotVertexIdempotent k I b * Ideal.Quotient.mk I (ofArrow e.2.2) *
      quotVertexIdempotent k I a ∈ Ring.jacobson (pathAlgebra k Q ⧸ I) ^ 2
    rw [hmul, hzero, map_zero]; exact zero_mem _

variable {k Q} in
/-- The `k`-dimension of `e_b (J/J^2) e_a` equals the number of arrows `a ⟶ b`. -/
theorem finrank_radicalLayerCorner_eq_card_hom {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    (hI : IsAdmissibleIdeal I) (a b : Q) :
    Module.finrank k (radicalLayerCorner k Q I a b) = Nat.card (a ⟶ b) := by
  classical
  let φ : (a ⟶ b) → boundQuiverRadicalLayer k Q I := fun α ↦ hI.radicalLayerBasis ⟨a, b, α⟩
  have hmemJ : ∀ e : Σ u v : Q, u ⟶ v,
      Ideal.Quotient.mk I (ofArrow e.2.2) ∈ Ring.jacobson (pathAlgebra k Q ⧸ I) := fun e ↦
    (hI.mk_mem_jacobson_iff _).2 (by simpa only [Submodule.pow_one] using ofArrow_mem_arrowIdeal _)
  have hspan : radicalLayerCorner k Q I a b = Submodule.span k (Set.range φ) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, rfl⟩
      let r := hI.radicalLayerBasis.repr (boundQuiverRadicalLayer.mk I x)
      let y : (Ring.jacobson (pathAlgebra k Q ⧸ I)).restrictScalars k :=
        ∑ e ∈ r.support, r e • ⟨Ideal.Quotient.mk I (ofArrow e.2.2), hmemJ e⟩
      have hmk : boundQuiverRadicalLayer.mk I y = boundQuiverRadicalLayer.mk I x := by
        simp only [y, map_sum, map_smul, fun e ↦ (hI.radicalLayerBasis_apply e).symm]
        exact hI.radicalLayerBasis.linearCombination_repr _
      have heq : radicalLayerCornerMap k Q I a b x = radicalLayerCornerMap k Q I a b y := by
        dsimp only [radicalLayerCornerMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        refine (boundQuiverRadicalLayer.mk_eq_mk (I := I) _ _).mpr ?_
        rw [show quotVertexIdempotent k I b * x.1 * quotVertexIdempotent k I a -
          quotVertexIdempotent k I b * y.1 * quotVertexIdempotent k I a =
          quotVertexIdempotent k I b * (x.1 - y.1) * quotVertexIdempotent k I a by
            simp only [mul_sub, sub_mul]]
        exact Ideal.mul_mem_right _ _
          (Ideal.mul_mem_left _ _ ((boundQuiverRadicalLayer.mk_eq_mk x y).mp hmk.symm))
      rw [heq]; simp only [y, map_sum, map_smul]
      refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ ?_
      rw [radicalLayerCornerMap_ofArrow k Q I hI a b e (hmemJ e)]; split_ifs with h
      · rcases e with ⟨u, v, α⟩; obtain ⟨rfl, rfl⟩ := h; exact Submodule.subset_span ⟨α, rfl⟩
      · exact zero_mem _
    · rintro _ ⟨α, rfl⟩
      exact ⟨⟨Ideal.Quotient.mk I (ofArrow α), hmemJ ⟨a, b, α⟩⟩, by
        simpa [φ] using radicalLayerCornerMap_ofArrow k Q I hI a b ⟨a, b, α⟩ (hmemJ _)⟩
  have hinj : Function.Injective (fun α : a ⟶ b ↦ (⟨a, b, α⟩ : Σ u v : Q, u ⟶ v)) :=
    fun α β h ↦ by injection h with _ h; exact eq_of_heq (Sigma.ext_iff.mp h).2
  rw [(LinearEquiv.ofEq _ _ hspan).finrank_eq]
  exact Module.finrank_eq_nat_card_basis (Module.Basis.span
    (hI.radicalLayerBasis.linearIndependent.comp _ hinj))

end RadicalAndLayers

section AuslanderReitenBridge

private theorem not_projective_of_equivalence {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {X : C} (hX : ¬ Projective X) : ¬ Projective (E.functor.obj X) := fun _ ↦
  hX ⟨fun f p _ ↦ have ⟨g, hg⟩ := Projective.factors (E.functor.map f) (E.functor.map p)
    ⟨E.functor.preimage g, E.functor.map_injective (by simpa using hg)⟩⟩

private theorem fgModuleCat_ulift_essSurj {k : Type u} [Field k]
    {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A] (hSmall : Small.{t} k) :
    (FGModuleCat.ulift.{t, x} A).EssSurj :=
  ⟨fun Y ↦ by
    have : Small.{t} k := hSmall; have : Module.Finite k Y := Module.Finite.trans A Y
    let _ : Small.{t} Y := small_of_surjective (Module.finBasis k Y).repr.symm.surjective
    exact ⟨FGModuleCat.of A (Shrink.{t} Y), ⟨((ULift.moduleEquiv (R := A)
      (M := Shrink.{t} Y)).trans (Shrink.linearEquiv A Y)).toFGModuleCatIso⟩⟩⟩

private theorem module_finite_restrictScalars_of_ringEquiv {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (M : ModuleCat S) (hfin : Module.Finite S M) :
    Module.Finite R ((ModuleCat.restrictScalars e.toRingHom).obj M) :=
  Module.Finite.of_surjective (σ := e.symm.toRingHom)
    ({ toFun := id, map_add' := fun _ _ ↦ rfl
       map_smul' := fun s x ↦ by
         change s • (x : M) = e (e.symm s) • (x : M); rw [e.apply_symm_apply] } :
      M →ₛₗ[e.symm.toRingHom] ((ModuleCat.restrictScalars e.toRingHom).obj M))
    Function.surjective_id

private theorem not_projective_fgModuleCat_obj {A : Type*} [Ring A]
    (B : FGModuleCat.{t} A) (hB : ¬ Projective B) : ¬ Projective B.obj := fun _ ↦
  hB ⟨fun {X Y} f p _ ↦ by
    let Qmod : FGModuleCat.{t} A := FGModuleCat.of A (Y ⧸ LinearMap.range p.hom.hom)
    let q : Y ⟶ Qmod := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.range p.hom.hom).mkQ)
    have hq0 : q = 0 := (cancel_epi p).mp ((ObjectProperty.hom_ext _
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simp [q, Qmod]))).trans Limits.comp_zero.symm)
    have : Epi p.hom := (ModuleCat.epi_iff_surjective p.hom).mpr fun y ↦ by
      have hy : (LinearMap.range p.hom.hom).mkQ y = 0 := by
        simpa [q, Qmod] using congrArg (fun g : Y ⟶ Qmod ↦ g.hom.hom y) hq0
      exact (Submodule.Quotient.mk_eq_zero _).mp hy
    obtain ⟨g, hg⟩ := Projective.factors (P := B.obj) f.hom p.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩

private theorem isAlmostSplit_fgModuleCat_of_moduleCat {A : Type*} [Ring A] [IsNoetherianRing A]
    {S : ShortComplex (FGModuleCat.{t} A)}
    (hS : (S.map (forget₂ (FGModuleCat.{t} A) (ModuleCat.{t} A))).IsAlmostSplit) :
    S.IsAlmostSplit := by
  let ι := forget₂ (FGModuleCat.{t} A) (ModuleCat.{t} A)
  refine ⟨ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful ι).mp hS.shortExact.exact)
    (ι.mono_of_mono_map (hS.shortExact.mono_f : Mono (ι.map S.f)))
    (ι.epi_of_epi_map (hS.shortExact.epi_g : Epi (ι.map S.g))),
    TauCeti.isLeftAlmostSplit_iff.mpr ⟨fun _ ↦ hS.isLeftAlmostSplit_f.not_isSplitMono
      (IsSplitMono.mk' ⟨ι.map (retraction S.f), by
        rw [ShortComplex.map_f, ← ι.map_comp, IsSplitMono.id, ι.map_id]; rfl⟩), fun Z g hg ↦
      have ⟨h, hh⟩ := hS.isLeftAlmostSplit_f.factors Z.obj (ι.map g) fun _ ↦
        hg (IsSplitMono.mk' ⟨ι.preimage (retraction (ι.map g)), ι.map_injective (by simp)⟩)
      ⟨ι.preimage h, ι.map_injective (by simpa using hh)⟩⟩,
    TauCeti.isRightAlmostSplit_iff.mpr ⟨fun _ ↦ hS.isRightAlmostSplit_g.not_isSplitEpi
      (IsSplitEpi.mk' ⟨ι.map (section_ S.g), by
        rw [ShortComplex.map_g, ← ι.map_comp, IsSplitEpi.id, ι.map_id]; rfl⟩), fun Z g hg ↦
      have ⟨h, hh⟩ := hS.isRightAlmostSplit_g.factors Z.obj (ι.map g) fun _ ↦
        hg (IsSplitEpi.mk' ⟨ι.preimage (section_ (ι.map g)), ι.map_injective (by simp)⟩)
      ⟨ι.preimage h, ι.map_injective (by simpa using hh)⟩⟩⟩

/-- **Auslander–Reiten existence in `FdBoundQuiverRep`:** every non-projective indecomposable
`M : FdBoundQuiverRep k Q I` ends an almost split sequence `0 → T → E → M → 0` (for admissible
`I` over a finite quiver `Q`). -/
theorem exists_isAlmostSplit_fdBoundQuiverRep {k : Type u} {Q : Type v}
    [Field k] [_root_.Quiver.{w} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I)
    (M : FdBoundQuiverRep.{u, v, w, t} k Q I)
    (hiM : Indecomposable M) (hpM : ¬ Projective M) :
    ∃ (T E : FdBoundQuiverRep.{u, v, w, t} k Q I) (i : T ⟶ E) (p : E ⟶ M) (h : i ≫ p = 0),
      (ShortComplex.mk i p h).IsAlmostSplit := by
  let A := pathAlgebra k Q ⧸ I
  have hfinA : FiniteDimensional k A := hI.finiteDimensional_quotient
  have : IsArtinianRing A := isArtinianRing_boundQuiverQuotient hI
  have : IsNoetherianRing A := isNoetherianRing_boundQuiverQuotient hI
  let equivFG := fdBoundQuiverRepEquivFGModuleCat.{u, v, w, t} k Q I hI
  let B : FGModuleCat.{t} A := equivFG.functor.obj M
  have hiB : Indecomposable B := equivFG.functor.indecomposable_obj_of_map_bijective hiM
    (equivFG.fullyFaithfulFunctor.map_bijective M M)
  have hSmallK : Small.{t} k := by
    have hex : ∃ x : B, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hiB.1 ((Limits.IsZero.iff_id_eq_zero B).mpr
        (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simp [hall x]))))
    obtain ⟨x₀, hx₀⟩ := hex; let _ : Module k B := ModuleCat.moduleOfAlgebra k B.obj
    exact small_of_injective (smul_left_injective k hx₀)
  let U : FGModuleCat.{t} A ⥤ FGModuleCat.{max t (max u (max v w))} A :=
    FGModuleCat.ulift.{t, max u (max v w)} A
  have : U.IsEquivalence :=
    { full := inferInstance, faithful := inferInstance,
      essSurj := fgModuleCat_ulift_essSurj hSmallK }
  let eqU := U.asEquivalence; let B' := eqU.functor.obj B
  have hiBobj : Indecomposable B'.obj :=
    (forget₂ _ (ModuleCat A)).indecomposable_obj_of_map_bijective
      (eqU.functor.indecomposable_obj_of_map_bijective hiB
        (eqU.fullyFaithfulFunctor.map_bijective B B))
      ((ModuleCat.isFG A).fullyFaithfulι.map_bijective B' B')
  have hpBobj : ¬ Projective B'.obj := not_projective_fgModuleCat_obj B'
    (not_projective_of_equivalence eqU (not_projective_of_equivalence equivFG hpM))
  let k' := ULift.{max t (max u (max v w)), u} k
  let A' := ULift.{max t (max u (max v w)), max u (max v w)} A
  let _ : Algebra k' A' := @ULift.algebra' k A' _ _ ULift.algebra
  have : Module.Finite k' A' := by
    obtain ⟨s, hs⟩ := hfinA.fg_top
    refine ⟨⟨s.map ⟨ULift.up, ULift.up_injective⟩, eq_top_iff.mpr fun ⟨a⟩ _ ↦ ?_⟩⟩
    have ha : a ∈ Submodule.span k (s : Set A) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ ↦ (⟨y⟩ : A') ∈ Submodule.span k' _)
      (fun x hx ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩)))
      (zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun c _ _ ↦ Submodule.smul_mem _ (ULift.up c)) ha
  let eqRing : ModuleCat.{max t (max u (max v w))} A ≌ ModuleCat.{max t (max u (max v w))} A' :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv : A' ≃+* A)
  let M'' := eqRing.functor.obj B'.obj
  have : Module.Finite A' M'' :=
    module_finite_restrictScalars_of_ringEquiv (ULift.ringEquiv : A' ≃+* A) B'.obj B'.property
  obtain ⟨T'', E'', hfinT'', hfinE'', i'', p'', hw'', hAR''⟩ :=
    ArtinAlgebra.exists_isAlmostSplit_of_not_projective (R := k') M''
      (eqRing.functor.indecomposable_obj_of_map_bijective hiBobj
        (eqRing.fullyFaithfulFunctor.map_bijective _ _))
      (not_projective_of_equivalence eqRing hpBobj)
  let SMod := (ShortComplex.mk i'' p'' hw'').map eqRing.inverse
  let cB' : eqRing.inverse.obj M'' ≅ B'.obj := eqRing.unitIso.symm.app B'.obj
  let Tfg' : FGModuleCat.{max t (max u (max v w))} A := ⟨eqRing.inverse.obj T'',
    (ModuleCat.isFG_iff _).mpr
      (module_finite_restrictScalars_of_ringEquiv (ULift.ringEquiv : A' ≃+* A).symm T'' hfinT'')⟩
  let Efg' : FGModuleCat.{max t (max u (max v w))} A := ⟨eqRing.inverse.obj E'',
    (ModuleCat.isFG_iff _).mpr
      (module_finite_restrictScalars_of_ringEquiv (ULift.ringEquiv : A' ≃+* A).symm E'' hfinE'')⟩
  let Sfg' : ShortComplex (FGModuleCat.{max t (max u (max v w))} A) := ShortComplex.mk (X₁ := Tfg')
    (X₂ := Efg') (X₃ := B') (ObjectProperty.homMk SMod.f) (ObjectProperty.homMk (SMod.g ≫ cB'.hom))
    (ObjectProperty.hom_ext _ (by simp [reassoc_of% SMod.zero]))
  have hSfg' : Sfg'.IsAlmostSplit := isAlmostSplit_fgModuleCat_of_moduleCat
    (ShortComplex.isAlmostSplit_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) cB')
      ((ShortComplex.isAlmostSplit_map_iff _ eqRing.inverse).mpr hAR''))
  let SFd := (Sfg'.map eqU.inverse).map equivFG.inverse
  let cM : SFd.X₃ ≅ M :=
    equivFG.inverse.mapIso (eqU.unitIso.symm.app B) ≪≫ equivFG.unitIso.symm.app M
  have hz : SFd.f ≫ (SFd.g ≫ cM.hom) = 0 := by simp [reassoc_of% SFd.zero]
  exact ⟨SFd.X₁, SFd.X₂, SFd.f, SFd.g ≫ cM.hom, hz, ShortComplex.isAlmostSplit_of_iso (S₁ := SFd)
    (S₂ := ShortComplex.mk SFd.f (SFd.g ≫ cM.hom) hz)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) cM)
    ((ShortComplex.isAlmostSplit_map_iff _ equivFG.inverse).mpr
      ((ShortComplex.isAlmostSplit_map_iff _ eqU.inverse).mpr hSfg'))⟩

/-- **Bound-quiver Artin-algebra package:** for a finite quiver `Q` over a field `k` and an
admissible ideal `I`, `pathAlgebra k Q ⧸ I` is a finite-dimensional basic Artinian algebra with
nilpotent Jacobson radical `(arrowIdeal k Q).map (Ideal.Quotient.mk I)`, and every non-projective
indecomposable in `FdBoundQuiverRep k Q I` ends an Auslander–Reiten sequence. -/
theorem boundQuiver_artinAlgebra_package {k : Type u} {Q : Type v}
    [Field k] [_root_.Quiver.{w} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hI : IsAdmissibleIdeal I) :
    FiniteDimensional k (pathAlgebra k Q ⧸ I) ∧ IsArtinianRing (pathAlgebra k Q ⧸ I) ∧
      IsBasic (pathAlgebra k Q ⧸ I) ∧
      (Ring.jacobson (pathAlgebra k Q ⧸ I) = (arrowIdeal k Q).map (Ideal.Quotient.mk I) ∧
        IsNilpotent (Ring.jacobson (pathAlgebra k Q ⧸ I))) ∧
      (∀ (M : FdBoundQuiverRep.{u, v, w, t} k Q I), Indecomposable M → ¬ Projective M →
        ∃ (T E : FdBoundQuiverRep.{u, v, w, t} k Q I) (i : T ⟶ E) (p : E ⟶ M) (h : i ≫ p = 0),
          (ShortComplex.mk i p h).IsAlmostSplit) :=
  ⟨hI.finiteDimensional_quotient, isArtinianRing_boundQuiverQuotient hI, hI.isBasic,
    ⟨hI.jacobson_eq_map_arrowIdeal, isNilpotent_jacobson_quotient hI⟩,
    fun M hiM hpM ↦ exists_isAlmostSplit_fdBoundQuiverRep hI M hiM hpM⟩

end AuslanderReitenBridge

end ArtinPackage

/-! ### 3. One-Loop Truncated `k[x]/(x^2)` Witness -/

section OneLoopWitness

/-- The admissible ideal `R_Q^2` of the one-loop path algebra `k[x]`. -/
noncomputable def oneLoopAdmissibleIdeal (k : Type u) [Field k] :
    Ideal (pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop) :=
  arrowIdeal k TauCeti.Quiver.OneLoop ^ 2

instance instIsTwoSidedOneLoopAdmissibleIdeal (k : Type u) [Field k] :
    (oneLoopAdmissibleIdeal k).IsTwoSided :=
  inferInstanceAs ((arrowIdeal k TauCeti.Quiver.OneLoop ^ 2).IsTwoSided)

/-- `oneLoopAdmissibleIdeal k` is admissible. -/
theorem isAdmissibleIdeal_oneLoopAdmissibleIdeal (k : Type u) [Field k] :
    IsAdmissibleIdeal (oneLoopAdmissibleIdeal k) :=
  isAdmissibleIdeal_arrowIdeal_pow k TauCeti.Quiver.OneLoop (n := 2) (by norm_num)

private noncomputable def oneLoopToDualNumberPath (k : Type u) [Field k] :
    pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop →ₐ[k] DualNumber k :=
  liftAlgHomOfArrows k (fun _ ↦ (1 : DualNumber k))
    (CompleteOrthogonalIdempotents.unique_iff.mpr rfl)
    (fun _ ↦ DualNumber.eps) (fun _ ↦ one_mul _) (fun _ ↦ mul_one _)

private theorem oneLoopAdmissibleIdeal_le_ker (k : Type u) [Field k] :
    ∀ r ∈ oneLoopAdmissibleIdeal k, oneLoopToDualNumberPath k r = 0 := by
  intro r hr
  rw [oneLoopAdmissibleIdeal, mem_arrowIdeal_pow, pathSpan_eq_span_image_basis] at hr
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hr
  rintro _ ⟨⟨a, b, p⟩, hp, rfl⟩; rw [coe_pathAlgebraBasis]
  rcases p with _ | @⟨c, _, p₁, e₁⟩; · simp at hp
  rcases p₁ with _ | @⟨d, _, p₂, e₂⟩; · simp at hp
  have hcons : ∀ {x y z : TauCeti.Quiver.OneLoop} (q : _root_.Quiver.Path x y) (e : y ⟶ z),
      oneLoopToDualNumberPath k (ofPath ⟨x, z, q.cons e⟩) =
        DualNumber.eps * oneLoopToDualNumberPath k (ofPath ⟨x, y, q⟩) := fun q e ↦
    liftAlgHomOfArrows_ofPath_cons k (fun _ ↦ (1 : DualNumber k))
      (CompleteOrthogonalIdempotents.unique_iff.mpr rfl)
      (fun _ ↦ DualNumber.eps) (fun _ ↦ one_mul _) (fun _ ↦ mul_one _) q e
  rw [hcons, hcons, ← mul_assoc, DualNumber.eps_mul_eps, zero_mul]

private theorem oneLoopToDualNumberPath_vertex (k : Type u) [Field k] :
    oneLoopToDualNumberPath k (vertexIdempotent k TauCeti.Quiver.OneLoop.vertex) = 1 :=
  liftAlgHomOfArrows_vertexIdempotent _ _ _ _ (fun _ ↦ one_mul _) (fun _ ↦ mul_one _) _

private theorem oneLoopToDualNumberPath_loop (k : Type u) [Field k] :
    oneLoopToDualNumberPath k (ofArrow TauCeti.Quiver.OneLoop.loop) = DualNumber.eps := by
  rw [oneLoopToDualNumberPath, ofArrow_eq_ofPath]
  exact liftAlgHomOfArrows_ofPath_toPath _ _ _ _ (fun _ ↦ one_mul _) (fun _ ↦ mul_one _) _

private noncomputable def oneLoopToDualNumber (k : Type u) [Field k] :
    (pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop ⧸ oneLoopAdmissibleIdeal k) →ₐ[k]
      DualNumber k :=
  Ideal.Quotient.liftₐ (oneLoopAdmissibleIdeal k) (oneLoopToDualNumberPath k)
    (oneLoopAdmissibleIdeal_le_ker k)

private noncomputable def dualNumberToOneLoop (k : Type u) [Field k] :
    DualNumber k →ₐ[k]
      (pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop ⧸ oneLoopAdmissibleIdeal k) :=
  let εq : pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop ⧸ oneLoopAdmissibleIdeal k :=
    Ideal.Quotient.mk _ (ofArrow TauCeti.Quiver.OneLoop.loop)
  have hεq : εq * εq = 0 := by
    have hp : (ofArrow TauCeti.Quiver.OneLoop.loop * ofArrow TauCeti.Quiver.OneLoop.loop :
        pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop) = ofPath ⟨.vertex, .vertex,
          TauCeti.Quiver.OneLoop.loop.toPath.comp TauCeti.Quiver.OneLoop.loop.toPath⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    rw [show εq = Ideal.Quotient.mk (oneLoopAdmissibleIdeal k)
      (ofArrow TauCeti.Quiver.OneLoop.loop) from rfl, ← map_mul, hp,
      Ideal.Quotient.eq_zero_iff_mem, oneLoopAdmissibleIdeal, ofPath_mem_arrowIdeal_pow_iff]; simp
  DualNumber.lift ⟨(Algebra.ofId k _, εq), hεq, fun r ↦ (Algebra.commutes r εq).symm⟩

/-- Canonical `k`-algebra isomorphism `k Q_oneLoop / R^2 ≃ₐ[k] DualNumber k`. -/
noncomputable def oneLoopQuotSqEquivDualNumber (k : Type u) [Field k] :
    (pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop ⧸ oneLoopAdmissibleIdeal k) ≃ₐ[k]
      DualNumber k := by
  have hcomp : ∀ x : pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop,
      oneLoopToDualNumber k (Ideal.Quotient.mk (oneLoopAdmissibleIdeal k) x) =
        oneLoopToDualNumberPath k x := fun x ↦
    AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (oneLoopAdmissibleIdeal k)
      (oneLoopToDualNumberPath k) (oneLoopAdmissibleIdeal_le_ker k)) x
  refine AlgEquiv.ofAlgHom (oneLoopToDualNumber k) (dualNumberToOneLoop k) ?_ ?_
  · apply DualNumber.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, dualNumberToOneLoop, DualNumber.lift_apply_eps]
    rw [hcomp, oneLoopToDualNumberPath_loop]
  · refine Ideal.Quotient.algHom_ext _ (algHom_ext_vertexIdempotent_ofArrow k ?_ ?_)
    · intro i; cases i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk, hcomp,
        oneLoopToDualNumberPath_vertex, map_one]
      rw [show (vertexIdempotent k TauCeti.Quiver.OneLoop.vertex :
          pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop) = 1 by
        rw [one_def, Fintype.sum_unique, Subsingleton.elim default TauCeti.Quiver.OneLoop.vertex],
        map_one]
    · intro i j a; cases i; cases j
      obtain rfl : a = TauCeti.Quiver.OneLoop.loop := Subsingleton.elim _ _
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk, hcomp,
        oneLoopToDualNumberPath_loop, dualNumberToOneLoop, DualNumber.lift_apply_eps]

private noncomputable def fgModuleCatRestrictEquivOfAlgEquiv {R A B : Type u} [CommRing R]
    [Ring A] [Ring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    FGModuleCat.{u} B ≌ FGModuleCat.{u} A where
  functor := (ModuleCat.isFG A).lift
    ((ModuleCat.isFG B).ι ⋙ ModuleCat.restrictScalars e.toRingEquiv.toRingHom)
    (fun X ↦ (ModuleCat.isFG_iff _).mpr
      (module_finite_restrictScalars_of_ringEquiv e.toRingEquiv X.obj X.property))
  inverse := (ModuleCat.isFG B).lift
    ((ModuleCat.isFG A).ι ⋙ ModuleCat.restrictScalars e.toRingEquiv.symm.toRingHom)
    (fun X ↦ (ModuleCat.isFG_iff _).mpr
      (module_finite_restrictScalars_of_ringEquiv e.toRingEquiv.symm X.obj X.property))
  unitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _
      ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.toRingEquiv).unitIso.app X.obj))
    (fun f ↦ ObjectProperty.hom_ext _
      ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.toRingEquiv).unitIso.hom.naturality _))
  counitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _
      ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.toRingEquiv).counitIso.app X.obj))
    (fun f ↦ ObjectProperty.hom_ext _
      ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.toRingEquiv).counitIso.hom.naturality _))

/-- Explicit 1-dimensional simple bound representation of `(OneLoop, R^2)` over `k`. -/
noncomputable def oneLoopSimpleFdBoundRep (k : Type u) [Field k] :
    FdBoundQuiverRep.{u, 0, 0, u} k TauCeti.Quiver.OneLoop (oneLoopAdmissibleIdeal k) :=
  (fdBoundQuiverRepEquivFGModuleCat.{u, 0, 0, u} k TauCeti.Quiver.OneLoop
    (oneLoopAdmissibleIdeal k) (isAdmissibleIdeal_oneLoopAdmissibleIdeal k)).inverse.obj
    ((fgModuleCatRestrictEquivOfAlgEquiv (oneLoopQuotSqEquivDualNumber k)).functor.obj
      (residueFG (DualNumber k)))

/-- `oneLoopSimpleFdBoundRep k` has dimension `1` at the unique vertex. -/
theorem oneLoopSimpleFdBoundRep_dimVector (k : Type u) [Field k] :
    dimVector (oneLoopSimpleFdBoundRep k).obj .vertex = 1 := by
  let res := residueFG (DualNumber k); let Imax := IsLocalRing.maximalIdeal (DualNumber k)
  let eField : k ≃ₗ[k] (DualNumber k ⧸ Imax) := LinearEquiv.ofBijective
    ((Ideal.Quotient.mkₐ k Imax).toLinearMap.comp (Algebra.linearMap k (DualNumber k)))
    ⟨fun a b h ↦ by
      have hm := Ideal.Quotient.eq.mp h; dsimp only [Imax] at hm
      rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.mem_span_singleton'] at hm
      obtain ⟨z, hz⟩ := hm; have hfst := congrArg TrivSqZeroExt.fst hz
      simp [Algebra.linearMap_apply, TrivSqZeroExt.algebraMap_eq_inl] at hfst
      exact sub_eq_zero.mp hfst.symm,
    fun q ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨z.fst, Ideal.Quotient.eq.mpr ?_⟩; dsimp only [Imax]
      rw [Algebra.linearMap_apply, TrivSqZeroExt.algebraMap_eq_inl,
        DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.mem_span_singleton']
      exact ⟨TrivSqZeroExt.inl (-z.snd), by ext <;> simp⟩⟩
  let M' := (ModuleCat.restrictScalars (Ideal.Quotient.mk (oneLoopAdmissibleIdeal k))).obj
    ((ModuleCat.restrictScalars (oneLoopQuotSqEquivDualNumber k).toRingEquiv.toRingHom).obj
      res.obj)
  let eM : (M' : Type u) ≃ₗ[k] res.obj :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c v ↦ by
        let v' : res.obj := v
        change ((oneLoopQuotSqEquivDualNumber k).toRingEquiv
          (Ideal.Quotient.mk _ (algebraMap k _ c))) • v' = c • v'
        have hcomm : Ideal.Quotient.mk (oneLoopAdmissibleIdeal k) (algebraMap k _ c) =
            algebraMap k (pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop ⧸
              oneLoopAdmissibleIdeal k) c := (Ideal.Quotient.mkₐ k _).commutes c
        rw [hcomm, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
        exact algebraMap_smul (DualNumber k) c v' }
  have : Module.Finite k M' := Module.Finite.equiv eM.symm
  change dimVector (oneLoopSimpleFdBoundRep k).obj .vertex = 1
  rw [oneLoopSimpleFdBoundRep, fdBoundQuiverRepEquivFGModuleCat_inverse_obj_obj,
    quiverRepFunctor_obj]
  change dimVector (quiverRepOfModule k TauCeti.Quiver.OneLoop M') .vertex = 1
  rw [Subsingleton.elim TauCeti.Quiver.OneLoop.vertex default,
    ← Fintype.sum_unique (fun v ↦ dimVector (quiverRepOfModule k TauCeti.Quiver.OneLoop M') v),
    ← finrank_eq_sum_dimVector_quiverRepOfModule, eM.finrank_eq, ← eField.finrank_eq,
    Module.finrank_self]

/-- `oneLoopSimpleFdBoundRep k` is indecomposable in `FdBoundQuiverRep k OneLoop (R^2)`. -/
theorem indecomposable_oneLoopSimpleFdBoundRep (k : Type u) [Field k] :
    Indecomposable (oneLoopSimpleFdBoundRep k) := by
  have : IsNoetherianRing (pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop ⧸
      oneLoopAdmissibleIdeal k) :=
    isNoetherianRing_boundQuiverQuotient (isAdmissibleIdeal_oneLoopAdmissibleIdeal k)
  have : IsNoetherianRing (DualNumber k) := IsNoetherianRing.of_finite k _
  have : Indecomposable (residueFG (DualNumber k)) := indecomposable_of_isLocalRing_end
  let eqR := fgModuleCatRestrictEquivOfAlgEquiv (oneLoopQuotSqEquivDualNumber k)
  let eqF := fdBoundQuiverRepEquivFGModuleCat.{u, 0, 0, u} k TauCeti.Quiver.OneLoop
    (oneLoopAdmissibleIdeal k) (isAdmissibleIdeal_oneLoopAdmissibleIdeal k)
  exact eqF.inverse.indecomposable_obj_of_map_bijective
    (eqR.functor.indecomposable_obj_of_map_bijective this
      (eqR.fullyFaithfulFunctor.map_bijective _ _))
    (eqF.fullyFaithfulInverse.map_bijective _ _)

/-- `oneLoopSimpleFdBoundRep k` ends an explicit almost split sequence whose left term is also
`oneLoopSimpleFdBoundRep k`. -/
theorem exists_isAlmostSplit_oneLoopSimpleFdBoundRep (k : Type u) [Field k] :
    ∃ (E : FdBoundQuiverRep.{u, 0, 0, u} k TauCeti.Quiver.OneLoop (oneLoopAdmissibleIdeal k))
      (i : oneLoopSimpleFdBoundRep k ⟶ E) (p : E ⟶ oneLoopSimpleFdBoundRep k) (h : i ≫ p = 0),
      (ShortComplex.mk i p h).IsAlmostSplit := by
  have : IsNoetherianRing (pathAlgebra.{0, 0, u} k TauCeti.Quiver.OneLoop ⧸
      oneLoopAdmissibleIdeal k) :=
    isNoetherianRing_boundQuiverQuotient (isAdmissibleIdeal_oneLoopAdmissibleIdeal k)
  have : IsNoetherianRing (DualNumber k) := IsNoetherianRing.of_finite k _
  let eqR := fgModuleCatRestrictEquivOfAlgEquiv (oneLoopQuotSqEquivDualNumber k)
  let eqF := fdBoundQuiverRepEquivFGModuleCat.{u, 0, 0, u} k TauCeti.Quiver.OneLoop
    (oneLoopAdmissibleIdeal k) (isAdmissibleIdeal_oneLoopAdmissibleIdeal k)
  let S := ((residueSequence (R := DualNumber k)
    DualNumber.maximalIdeal_eq_span_singleton_eps DualNumber.eps_mul_eps).map eqR.functor).map
      eqF.inverse
  exact ⟨S.X₂, S.f, S.g, S.zero, (ShortComplex.isAlmostSplit_map_iff _ eqF.inverse).mpr
    ((ShortComplex.isAlmostSplit_map_iff _ eqR.functor).mpr (isAlmostSplit_dualNumber k))⟩

/-- `oneLoopSimpleFdBoundRep k` is non-projective in `FdBoundQuiverRep k OneLoop (R^2)`. -/
theorem not_projective_oneLoopSimpleFdBoundRep (k : Type u) [Field k] :
    ¬ Projective (oneLoopSimpleFdBoundRep k) := by
  intro _; obtain ⟨E, i, p, h, hAR⟩ := exists_isAlmostSplit_oneLoopSimpleFdBoundRep k
  have := hAR.shortExact.epi_g
  exact hAR.isRightAlmostSplit_g.not_isSplitEpi
    (IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 _) p, Projective.factorThru_comp (𝟙 _) p⟩)

end OneLoopWitness

end Quiver
