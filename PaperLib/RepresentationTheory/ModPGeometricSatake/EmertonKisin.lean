module

public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.ModPGeometricSatake.GabberPerverse
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Simple
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.AlgebraicGeometry.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension

import PaperLib.CategoryTheory.Semisimple.Permanence.Opposite
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-! # Emerton–Kisin Mod-`p` Riemann–Hilbert Correspondence and Unit `𝒪_{F,X}`-Modules
Ring-level and scheme-level `𝒪_{F,X}`-modules, abelianness of `Endofunctor.Algebra` for additive
left adjoint endofunctors (yielding `Abelian (FModuleCat X p hX)` and the canonical full subcategory
`D^b_lfgu(𝒪_{F,X}) ⊂ D^b(Mod(𝒪_{F,X}))`), contravariant abelian/heart duality, Emerton–Kisin's
mod-`p` Riemann–Hilbert correspondence (`megatheorem`), its `@[megatheorem_corollary]` consequences,
and (under standard Lean axioms) base-case witnesses and counterexamples. -/

public noncomputable section
universe w v u v₁ u₁ v₂ u₂
open PaperLib.CategoryTheory PaperLib.AlgebraicGeometry.Scheme
open scoped PaperLib

/-! ### 1. standard Lean axioms Ring-Level `F`-Modules and Unit `F`-Modules -/
namespace Module
section RingLevelFModules
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {hR : (p : R) = 0}
  {M : Type v} [AddCommGroup M] [Module R M]
/-- The `ZMod p`-submodule `{m : M | φ m = m}` of Frobenius-fixed elements of `φ`. -/
def frobeniusFixedSubmodule [Algebra (ZMod p) R] [Module (ZMod p) M] [IsScalarTower (ZMod p) R M]
    (φ : M →ₛₗ[TauCeti.powRingHom R p hR] M) : Submodule (ZMod p) M where
  carrier := { m : M | φ m = m }
  zero_mem' := map_zero φ
  add_mem' {a b} ha hb := by change φ (a + b) = a + b; rw [map_add, ha, hb]
  smul_mem' c {m} hm := by
    change φ (c • m) = c • m
    rw [← algebraMap_smul R c m, map_smulₛₗ, TauCeti.powRingHom_apply, ← map_pow, ZMod.pow_card, hm]

@[simp, grind =] lemma mem_frobeniusFixedSubmodule_iff [Algebra (ZMod p) R] [Module (ZMod p) M]
    [IsScalarTower (ZMod p) R M] (φ : M →ₛₗ[TauCeti.powRingHom R p hR] M) (m : M) :
    m ∈ frobeniusFixedSubmodule φ ↔ φ m = m := Iff.rfl

/-- A Frobenius-semilinear endomorphism `φ` is *unit* if its linearization
`R^{(1)} ⊗_R M →ₗ[R] M` is bijective, expressed universally via unique `R`-linear descent. -/
@[expose] def IsUnitFrobeniusEnd (φ : M →ₛₗ[TauCeti.powRingHom R p hR] M) : Prop :=
  ∀ (N : Type v) [AddCommGroup N] [Module R N] (ψ : M →ₛₗ[TauCeti.powRingHom R p hR] N),
    ∃! g : M →ₗ[R] N, ∀ m : M, g (φ m) = ψ m

@[simp, grind =] lemma isUnitFrobeniusEnd_iff (φ : M →ₛₗ[TauCeti.powRingHom R p hR] M) :
    IsUnitFrobeniusEnd φ ↔
      ∀ (N : Type v) [AddCommGroup N] [Module R N] (ψ : M →ₛₗ[TauCeti.powRingHom R p hR] N),
        ∃! g : M →ₗ[R] N, ∀ m : M, g (φ m) = ψ m := Iff.rfl

/-- Over a perfect ring `R` of char `p`, any bijective Frobenius-semilinear map is unit. -/
theorem isUnitFrobeniusEnd_of_bijective [PerfectRing R p]
    {φ : M →ₛₗ[TauCeti.powRingHom R p hR] M} (hφ : Function.Bijective φ) :
    IsUnitFrobeniusEnd φ := fun N _ _ ψ ↦ by
  let e := Equiv.ofBijective φ hφ; have hφe : ∀ z : M, φ (e.symm z) = z := e.apply_symm_apply
  let g : M →ₗ[R] N :=
    { toFun := fun x ↦ ψ (e.symm x)
      map_add' := fun x y ↦ by
        rw [← map_add ψ]; exact congrArg ψ <| e.injective <| by
          change φ (e.symm (x + y)) = φ (e.symm x + e.symm y); rw [hφe, map_add φ, hφe, hφe]
      map_smul' := fun r x ↦ by
        obtain ⟨s, hs⟩ := (PerfectRing.bijective_frobenius (R := R) (p := p)).2 r; dsimp only at hs
        have hsm : e.symm (r • x) = s • e.symm x := e.injective <| by
          change φ (e.symm (r • x)) = φ (s • e.symm x)
          rw [hφe, map_smulₛₗ, TauCeti.powRingHom_apply, hs, hφe]
        change ψ (e.symm (r • x)) = r • ψ (e.symm x)
        rw [hsm, map_smulₛₗ, TauCeti.powRingHom_apply, hs] }
  refine ⟨g, fun m ↦ congrArg ψ (e.symm_apply_apply m), fun g' hg' ↦ LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hφ.2 x; exact (hg' m).trans (congrArg ψ (e.symm_apply_apply m)).symm
end RingLevelFModules
/-- For any commutative ring `R` with `(p : R) = 0`, `TauCeti.powRingHom R p hR` on `R` is unit. -/
theorem isUnitFrobeniusEnd_powRingHom (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    (hR : (p : R) = 0) :
    IsUnitFrobeniusEnd (TauCeti.powRingHom R p hR).toSemilinearMap := fun N _ _ ψ ↦ by
  let g : R →ₗ[R] N :=
    { toFun := fun r ↦ r • ψ 1, map_add' := fun r s ↦ add_smul r s (ψ 1),
      map_smul' := fun r s ↦ by simp [mul_smul] }
  refine ⟨g, fun r ↦ ?_, fun g' hg' ↦ LinearMap.ext fun r ↦ ?_⟩
  · change (TauCeti.powRingHom R p hR r) • ψ 1 = ψ r; rw [← map_smulₛₗ ψ r 1, smul_eq_mul, mul_one]
  · have h1 : g' 1 = ψ 1 := by simpa [one_pow] using hg' 1
    simpa [g, h1] using g'.map_smul r 1
end Module

/-! ### 2. standard Lean axioms Contravariant Abelian & Heart Duality and Additive Endofunctor
Algebras -/
namespace CategoryTheory
open Limits Opposite ZeroObject
private lemma preservesBinaryBiproduct_of_additive {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (X Y : C) : PreservesBinaryBiproduct X Y F where
  preserves {b} hb := ⟨isBinaryBilimitOfTotal (F.mapBinaryBicone b) (by
    have htot : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt :=
      BinaryFan.IsLimit.hom_ext hb.isLimit (by simp) (by simp)
    change F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr = 𝟙 (F.obj b.pt)
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, htot, F.map_id])⟩
section SubobjectAntiEquiv
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
/-- Any equivalence `E : C ≌ D` induces `Subobject X ≃o Subobject (E.functor.obj X)`. -/
def subobjectOrderIsoOfEquivalence (E : C ≌ D) (X : C) :
    Subobject X ≃o Subobject (E.functor.obj X) :=
  let toF : Subobject X → Subobject (E.functor.obj X) :=
    Subobject.lift (fun _ f _ ↦ Subobject.mk (E.functor.map f)) fun _ _ _ _ _ _ i h ↦
      Subobject.mk_eq_mk_of_comm _ _ (E.functor.mapIso i) (by simp [← E.functor.map_comp, h])
  let invF : Subobject (E.functor.obj X) → Subobject X :=
    Subobject.lift (fun _ g _ ↦ Subobject.mk (E.inverse.map g ≫ E.unitIso.inv.app X))
      fun _ _ _ _ _ _ i h ↦ Subobject.mk_eq_mk_of_comm _ _ (E.inverse.mapIso i)
        (by simp [← Category.assoc, ← E.inverse.map_comp, h])
  { toFun := toF, invFun := invF
    left_inv := Subobject.ind _ fun A _ _ ↦ by
      dsimp only [toF, invF, Subobject.lift_mk]
      exact Subobject.mk_eq_mk_of_comm _ _ (E.unitIso.symm.app A) (by simp)
    right_inv := Subobject.ind _ fun A _ _ ↦ by
      dsimp only [toF, invF, Subobject.lift_mk]
      exact Subobject.mk_eq_mk_of_comm _ _ (E.counitIso.app A) (by simp [E.functor.map_comp])
    map_rel_iff' := fun {a b} ↦ Subobject.ind₂ (fun P Q ↦ toF P ≤ toF Q ↔ P ≤ Q)
      (fun A B f g _ _ ↦ by
        dsimp only [toF, Subobject.lift_mk]
        refine ⟨fun h ↦ Subobject.mk_le_mk_of_comm (E.unitIso.hom.app A ≫
            E.inverse.map (Subobject.ofMkLEMk _ _ h) ≫ E.unitIso.inv.app B) ?_, fun h ↦
          Subobject.mk_le_mk_of_comm (E.functor.map (Subobject.ofMkLEMk f g h))
            (by rw [← E.functor.map_comp, Subobject.ofMkLEMk_comp h])⟩
        have hc := congrArg E.inverse.map (Subobject.ofMkLEMk_comp h)
        simp only [E.inverse.map_comp] at hc
        calc (E.unitIso.hom.app A ≫ E.inverse.map (Subobject.ofMkLEMk _ _ h) ≫
                E.unitIso.inv.app B) ≫ g
            = E.unitIso.hom.app A ≫ (E.inverse.map (Subobject.ofMkLEMk _ _ h) ≫
                E.inverse.map (E.functor.map g)) ≫ E.unitIso.inv.app X := by simp [Category.assoc]
          _ = f := by rw [hc]; simp) a b }

/-- Contravariant equivalence induces quotient–subobject order isomorphism. -/
def quotientSubobjectOrderIsoOfAntiEquiv (E : Cᵒᵖ ≌ D) (X : C) :
    Subobject (Opposite.op X) ≃o Subobject (E.functor.obj (Opposite.op X)) :=
  subobjectOrderIsoOfEquivalence E (Opposite.op X)

/-- Contravariant equivalence of abelian categories reverses subobject inclusion. -/
def subobjectOrderIsoDualOfAntiEquiv [Abelian C] (E : Cᵒᵖ ≌ D) (X : C) :
    Subobject X ≃o (Subobject (E.functor.obj (Opposite.op X)))ᵒᵈ :=
  (Abelian.subobjectIsoSubobjectOp X).trans (quotientSubobjectOrderIsoOfAntiEquiv E X).dual

/-- Any contravariant equivalence of abelian categories preserves and reflects simplicity. -/
theorem simple_antiEquiv_iff [Abelian C] [Abelian D] (E : Cᵒᵖ ≌ D) (X : C) :
    Simple (E.functor.obj (Opposite.op X)) ↔ Simple X :=
  (simple_obj_iff E.functor (Opposite.op X)).trans (simple_op_iff X)

/-- Contravariant equivalence of abelian categories preserves and reflects finite length. -/
theorem isArtinianNoetherianObject_antiEquiv_iff [Abelian C] (E : Cᵒᵖ ≌ D) (X : C) :
    IsArtinianNoetherianObject (E.functor.obj (Opposite.op X)) ↔ IsArtinianNoetherianObject X := by
  let e := subobjectOrderIsoDualOfAntiEquiv E X
  exact ⟨fun ⟨hA, hN⟩ ↦ ⟨@OrderEmbedding.wellFoundedLT _ _ _ _ hN e.toOrderEmbedding,
      @OrderEmbedding.wellFoundedLT _ _ _ _ hA e.dual.toOrderEmbedding⟩,
    fun ⟨hA, hN⟩ ↦ ⟨@OrderEmbedding.wellFoundedLT _ _ _ _ hN e.symm.dual.toOrderEmbedding,
      @OrderEmbedding.wellFoundedLT _ _ _ _ hA e.symm.toOrderEmbedding⟩⟩
end SubobjectAntiEquiv
section TriangulatedHeartAntiEquiv
open Triangulated Pretriangulated
open scoped CategoryTheory.Pretriangulated.Opposite
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  (tC : TStructure C) (tD : TStructure D) (E : Cᵒᵖ ≌ D)
  [Functor.CommShift E.functor ℤ] [Functor.IsTriangulated E.functor]
  [Functor.CommShift E.inverse ℤ] [Functor.IsTriangulated E.inverse]
  [Functor.TExact E.functor tC.op tD] [Functor.TExact E.inverse tD tC.op]
/-- A triangulated anti-equivalence `E : Cᵒᵖ ≌ D` exchanging `tC.op` and `tD` induces an
anti-equivalence `(tC.heart.FullSubcategory)ᵒᵖ ≌ tD.heart.FullSubcategory` of abelian hearts. -/
def antiEquivHeartEquivalence : (tC.heart.FullSubcategory)ᵒᵖ ≌ tD.heart.FullSubcategory :=
  tC.heartOpEquivalence.trans
    (Functor.mapHeartEquivalence E.functor E.inverse tC.op tD E.unitIso E.counitIso)

/-- The forward heart functor of `antiEquivHeartEquivalence` preserves short exact sequences. -/
theorem antiEquivHeartEquivalence_shortExact [IsTriangulated C] [IsTriangulated D]
    {S : ShortComplex tC.heart.FullSubcategory} (hS : S.ShortExact) :
    (S.op.map (antiEquivHeartEquivalence tC tD E).functor).ShortExact := by
  have : PreservesFiniteLimits (antiEquivHeartEquivalence tC tD E).functor :=
    comp_preservesFiniteLimits tC.heartOpEquivalence.functor (E.functor.mapHeart tC.op tD)
  have : PreservesFiniteColimits (antiEquivHeartEquivalence tC tD E).functor :=
    comp_preservesFiniteColimits tC.heartOpEquivalence.functor (E.functor.mapHeart tC.op tD)
  exact hS.op.map_of_exact (antiEquivHeartEquivalence tC tD E).functor
end TriangulatedHeartAntiEquiv
namespace Endofunctor.Algebra
variable {C : Type u} [Category.{v} C] [Preadditive C] (F : C ⥤ C) [F.Additive]
/-- Endofunctor algebras of an additive endofunctor `F : C ⥤ C` form a preadditive category. -/
instance instPreadditive : Preadditive (Endofunctor.Algebra F) where
  homGroup A B :=
    let _ : Zero (A ⟶ B) := ⟨⟨0, by rw [F.map_zero, Limits.zero_comp, Limits.comp_zero]⟩⟩
    let _ : Add (A ⟶ B) := ⟨fun α β ↦
      ⟨α.f + β.f, by rw [F.map_add, Preadditive.add_comp, Preadditive.comp_add, α.h, β.h]⟩⟩
    let _ : Neg (A ⟶ B) :=
      ⟨fun α ↦ ⟨-α.f, by rw [F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, α.h]⟩⟩
    let _ : Sub (A ⟶ B) := ⟨fun α β ↦
      ⟨α.f - β.f, by rw [F.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, α.h, β.h]⟩⟩
    { nsmul := nsmulRec, zsmul := zsmulRec, nsmul_zero := fun _ ↦ rfl,
      nsmul_succ := fun _ _ ↦ rfl, zsmul_zero' := fun _ ↦ rfl, zsmul_succ' := fun _ _ ↦ rfl,
      zsmul_neg' := fun _ _ ↦ rfl, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
      zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
      neg_add_cancel := fun _ ↦ ext (neg_add_cancel _), add_comm := fun _ _ ↦ ext (add_comm _ _),
      sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _) }
  add_comp _ _ _ _ _ _ := ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The forgetful functor `Endofunctor.Algebra F ⥤ C` is additive when `F` is additive. -/
instance instAdditiveForget : (Endofunctor.Algebra.forget F).Additive where map_add := rfl

/-- Endofunctor algebras of an additive endofunctor admit a zero object `(0, 0)`. -/
instance instHasZeroObject [HasZeroObject C] : HasZeroObject (Endofunctor.Algebra F) :=
  ⟨⟨(0 : C), 0⟩, fun _ ↦ ⟨⟨⟨⟨0, by simp⟩⟩, fun _ ↦ ext ((isZero_zero C).eq_of_src _ _)⟩⟩,
    fun _ ↦ ⟨⟨⟨⟨0, by simp⟩⟩, fun _ ↦ ext ((isZero_zero C).eq_of_tgt _ _)⟩⟩⟩

/-- Endofunctor algebras of an additive endofunctor have binary biproducts. -/
instance instHasBinaryBiproducts [HasBinaryBiproducts C] :
    HasBinaryBiproducts (Endofunctor.Algebra F) :=
  ⟨fun A B ↦
    let b : BinaryBicone A B :=
      { pt := ⟨A.a ⊞ B.a,
          F.map biprod.fst ≫ A.str ≫ biprod.inl + F.map biprod.snd ≫ B.str ≫ biprod.inr⟩
        fst := ⟨biprod.fst, by simp⟩, snd := ⟨biprod.snd, by simp⟩
        inl := ⟨biprod.inl, by simp [← F.map_comp_assoc]⟩
        inr := ⟨biprod.inr, by simp [← F.map_comp_assoc]⟩
        inl_fst := ext biprod.inl_fst, inl_snd := ext biprod.inl_snd
        inr_fst := ext biprod.inr_fst, inr_snd := ext biprod.inr_snd }
    ⟨⟨b, isBinaryBilimitOfTotal b (ext biprod.total)⟩⟩⟩

private lemma comp_f_eq_zero {A B D : Endofunctor.Algebra F} {g : A ⟶ B} {h : B ⟶ D}
    (hgh : g ≫ h = 0) : g.f ≫ h.f = 0 := by
  rw [← Endofunctor.Algebra.comp_f, hgh]; exact (Endofunctor.Algebra.forget F).map_zero A D

private abbrev kernelObj [HasKernels C] {A B : Endofunctor.Algebra F} (α : A ⟶ B) :
    Endofunctor.Algebra F :=
  ⟨kernel α.f, kernel.lift α.f (F.map (kernel.ι α.f) ≫ A.str)
    (by rw [Category.assoc, ← α.h, ← Category.assoc, ← F.map_comp,
      kernel.condition, F.map_zero, zero_comp])⟩

private abbrev kernelι [HasKernels C] {A B : Endofunctor.Algebra F} (α : A ⟶ B) :
    kernelObj F α ⟶ A := ⟨kernel.ι α.f, (kernel.lift_ι _ _ _).symm⟩

private def kernelIsLimit [HasKernels C] {A B : Endofunctor.Algebra F} (α : A ⟶ B) :
    IsLimit (KernelFork.ofι (kernelι F α) (ext (kernel.condition α.f))) :=
  KernelFork.IsLimit.ofι (kernelι F α) (ext (kernel.condition α.f))
    (fun {Z} γ hγ ↦ ⟨kernel.lift α.f γ.f (comp_f_eq_zero F hγ), (cancel_mono (kernel.ι α.f)).1 (by
      change (F.map (kernel.lift α.f γ.f _) ≫ kernel.lift α.f _ _) ≫ kernel.ι α.f =
        (Z.str ≫ kernel.lift α.f γ.f _) ≫ kernel.ι α.f
      rw [Category.assoc, kernel.lift_ι, ← Category.assoc, ← F.map_comp, kernel.lift_ι,
        γ.h, Category.assoc, kernel.lift_ι])⟩)
    (fun _ _ ↦ ext (kernel.lift_ι _ _ _))
    (fun _ _ m hm ↦ ext ((cancel_mono (kernel.ι α.f)).1 (by
      change m.f ≫ (kernelι F α).f = _
      rw [← Endofunctor.Algebra.comp_f, hm]; exact (kernel.lift_ι _ _ _).symm)))

/-- Endofunctor algebras of an additive endofunctor have all kernels. -/
instance instHasKernels [HasKernels C] : HasKernels (Endofunctor.Algebra F) :=
  ⟨fun α ↦ ⟨⟨_, kernelIsLimit F α⟩⟩⟩

private def cokernelStr [HasCokernels C] [F.IsLeftAdjoint] {A B : Endofunctor.Algebra F}
    (α : A ⟶ B) :=
  CokernelCofork.IsColimit.desc' (isColimitOfHasCokernelOfPreservesColimit F α.f)
    (B.str ≫ cokernel.π α.f)
    (by rw [← Category.assoc, α.h, Category.assoc, cokernel.condition, comp_zero])

private abbrev cokernelObj [HasCokernels C] [F.IsLeftAdjoint] {A B : Endofunctor.Algebra F}
    (α : A ⟶ B) : Endofunctor.Algebra F := ⟨cokernel α.f, (cokernelStr F α).1⟩

private abbrev cokernelπ [HasCokernels C] [F.IsLeftAdjoint] {A B : Endofunctor.Algebra F}
    (α : A ⟶ B) : B ⟶ cokernelObj F α := ⟨cokernel.π α.f, (cokernelStr F α).2⟩

private def cokernelIsColimit [HasCokernels C] [F.IsLeftAdjoint] {A B : Endofunctor.Algebra F}
    (α : A ⟶ B) : IsColimit (CokernelCofork.ofπ (cokernelπ F α) (ext (cokernel.condition α.f))) :=
  CokernelCofork.IsColimit.ofπ (cokernelπ F α) (ext (cokernel.condition α.f))
    (fun {Z} γ hγ ↦ ⟨cokernel.desc α.f γ.f (comp_f_eq_zero F hγ),
      (cancel_epi (F.map (cokernel.π α.f))).1 (by
        rw [← Category.assoc, ← F.map_comp, cokernel.π_desc, γ.h, ← Category.assoc,
          (cokernelπ F α).h, Category.assoc, cokernel.π_desc])⟩)
    (fun _ _ ↦ ext (cokernel.π_desc _ _ _))
    (fun _ _ m hm ↦ ext ((cancel_epi (cokernel.π α.f)).1 (by
      change (cokernelπ F α).f ≫ m.f = _
      rw [← Endofunctor.Algebra.comp_f, hm]; exact (cokernel.π_desc _ _ _).symm)))

/-- Endofunctor algebras of an additive left adjoint endofunctor have all cokernels. -/
instance instHasCokernels [HasCokernels C] [F.IsLeftAdjoint] :
    HasCokernels (Endofunctor.Algebra F) := ⟨fun α ↦ ⟨⟨_, cokernelIsColimit F α⟩⟩⟩

/-- For an abelian category `C` and an additive left adjoint `F : C ⥤ C`, `Endofunctor.Algebra F`
is an abelian category. -/
instance instAbelian {C : Type u} [Category.{v} C] [Abelian C] (F : C ⥤ C)
    [F.Additive] [F.IsLeftAdjoint] : Abelian (Endofunctor.Algebra F) :=
  have : IsNormalMonoCategory (Endofunctor.Algebra F) := ⟨fun α _ ↦ by
    have h0 : kernelι F α = 0 :=
      (cancel_mono α).1 (by rw [zero_comp]; exact ext (kernel.condition α.f))
    have : Mono α.f := Preadditive.mono_of_kernel_zero
      ((congrArg Hom.f h0).trans ((Endofunctor.Algebra.forget F).map_zero _ _))
    let hk := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel α.f)
    have hw : α ≫ cokernelπ F α = 0 := ext (cokernel.condition α.f)
    exact ⟨NormalMono.mk (Z := cokernelObj F α) (g := cokernelπ F α) (w := hw)
      (KernelFork.IsLimit.ofι α hw (fun {W} γ hγ ↦
        let l := KernelFork.IsLimit.lift' hk γ.f (comp_f_eq_zero F hγ)
        have hl : l.1 ≫ α.f = γ.f := l.2
        ⟨l.1, (cancel_mono α.f).1 (by
          rw [Category.assoc, ← α.h, ← Category.assoc, ← F.map_comp, hl, γ.h, Category.assoc, hl])⟩)
        (fun _ _ ↦ ext (KernelFork.IsLimit.lift' hk _ _).2) (fun _ _ m hm ↦ ext
          ((cancel_mono α.f).1 (by
            rw [← Endofunctor.Algebra.comp_f, hm]
            exact (KernelFork.IsLimit.lift' hk _ _).2.symm))))⟩⟩
  have : IsNormalEpiCategory (Endofunctor.Algebra F) := ⟨fun α _ ↦ by
    have h0 : cokernelπ F α = 0 :=
      (cancel_epi α).1 (by rw [comp_zero]; exact ext (cokernel.condition α.f))
    have : Epi α.f := Preadditive.epi_of_cokernel_zero
      ((congrArg Hom.f h0).trans ((Endofunctor.Algebra.forget F).map_zero _ _))
    let hc := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel α.f)
    have hw : kernelι F α ≫ α = 0 := ext (kernel.condition α.f)
    exact ⟨NormalEpi.mk (W := kernelObj F α) (g := kernelι F α) (w := hw)
      (CokernelCofork.IsColimit.ofπ α hw (fun {Z} γ hγ ↦
        let l := CokernelCofork.IsColimit.desc' hc γ.f (comp_f_eq_zero F hγ)
        have hl : α.f ≫ l.1 = γ.f := l.2
        ⟨l.1, (cancel_epi (F.map α.f)).1 (by
          rw [← Category.assoc, ← F.map_comp, hl, γ.h, ← Category.assoc, α.h, Category.assoc, hl])⟩)
        (fun _ _ ↦ ext (CokernelCofork.IsColimit.desc' hc _ _).2) (fun _ _ m hm ↦ ext
          ((cancel_epi α.f).1 (by
            rw [← Endofunctor.Algebra.comp_f, hm]
            exact (CokernelCofork.IsColimit.desc' hc _ _).2.symm))))⟩⟩
  have : HasFiniteProducts (Endofunctor.Algebra F) := hasFiniteProducts_of_has_binary_and_terminal
  Abelian.mk
end Endofunctor.Algebra
end CategoryTheory

/-! ### 3. standard Lean axioms Scheme-Level `𝒪_{F,X}`-Modules and `ConstructiblePerverseHeart`
-/
namespace AlgebraicGeometry.Scheme
open CategoryTheory Limits MonoidalCategory Opposite Triangulated ZeroObject
open PaperLib.AlgebraicGeometry.Scheme.Hom (smallEtalePullbackCompIso)
/-- On any scheme `X` over `Spec (.of k)` for a field `k` of char `p`, `(p : Γ(X, ⊤)) = 0`. -/
theorem natCast_eq_zero_of_over_field {k : Type u} [Field k] (p : ℕ) [CharP k p]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] : (p : Γ(X, ⊤)) = 0 :=
  natCast_eq_zero_of_hom (X ↘ Spec (.of k)) <| by
    rw [← map_natCast (ΓSpecIso (.of k)).inv.hom p, CharP.cast_eq_zero k p, map_zero]

/-- Category of left `𝒪_{F,X}`-modules on a scheme `X` over `𝔽_p`. -/
abbrev FModuleCat (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :=
  Endofunctor.Algebra (Scheme.Modules.pullback (X.frobenius p hX))

/-- For any scheme `X` over `𝔽_p`, `FModuleCat X p hX` is an abelian category. -/
instance instAbelianFModuleCat (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    Abelian (FModuleCat X p hX) :=
  Endofunctor.Algebra.instAbelian (Scheme.Modules.pullback (X.frobenius p hX))
namespace FModuleCat
/-- Canonical pullback `f^* : FModuleCat X p hX ⥤ FModuleCat Y p hY` along `f : Y ⟶ X`. -/
def pullback {Y X : Scheme.{u}} (f : Y ⟶ X) {p : ℕ} [Fact p.Prime]
    {hY : (p : Γ(Y, ⊤)) = 0} {hX : (p : Γ(X, ⊤)) = 0} :
    FModuleCat X p hX ⥤ FModuleCat Y p hY where
  obj M := ⟨(Scheme.Modules.pullback f).obj M.a,
    (Scheme.Modules.pullbackComp (Y.frobenius p hY) f).hom.app M.a ≫
      (Scheme.Modules.pullbackCongr (Scheme.frobenius_naturality hY hX f)).hom.app M.a ≫
      (Scheme.Modules.pullbackComp f (X.frobenius p hX)).inv.app M.a ≫
      (Scheme.Modules.pullback f).map M.str⟩
  map {M N} α := ⟨(Scheme.Modules.pullback f).map α.f, by
    dsimp only
    have h1 := (Scheme.Modules.pullbackComp (Y.frobenius p hY) f).hom.naturality α.f
    have h2 := (Scheme.Modules.pullbackCongr
      (Scheme.frobenius_naturality hY hX f)).hom.naturality α.f
    have h3 := (Scheme.Modules.pullbackComp f (X.frobenius p hX)).inv.naturality α.f
    dsimp only [Functor.comp_map] at h1 h2 h3; simp only [← Category.assoc]
    rw [h1, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc _ ((Scheme.Modules.pullbackCongr _).hom.app N.a), h2, Category.assoc,
      ← Category.assoc _ ((Scheme.Modules.pullbackComp f _).inv.app N.a), h3, Category.assoc,
      ← (Scheme.Modules.pullback f).map_comp, α.h, (Scheme.Modules.pullback f).map_comp]
    simp only [Category.assoc]⟩
  map_id M := Endofunctor.Algebra.ext ((Scheme.Modules.pullback f).map_id M.a)
  map_comp α β := Endofunctor.Algebra.ext ((Scheme.Modules.pullback f).map_comp α.f β.f)

/-- Pullback of `𝒪_{F,X}`-modules is additive. -/
instance instAdditivePullback {Y X : Scheme.{u}} (f : Y ⟶ X) {p : ℕ} [Fact p.Prime]
    {hY : (p : Γ(Y, ⊤)) = 0} {hX : (p : Γ(X, ⊤)) = 0} :
    (pullback (hY := hY) (hX := hX) f).Additive where
  map_add := Endofunctor.Algebra.ext ((Scheme.Modules.pullback f).map_add)
end FModuleCat
section UnitAndLFGU
variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
/-- A left `𝒪_{F,X}`-module `M` is *unit* if `M.a` is quasi-coherent and `IsIso M.str`. -/
@[expose] def IsUnitFModule (M : FModuleCat X p hX) : Prop := M.a.IsQuasicoherent ∧ IsIso M.str

@[simp, grind =] lemma isUnitFModule_iff (M : FModuleCat X p hX) :
    IsUnitFModule M ↔ M.a.IsQuasicoherent ∧ IsIso M.str := Iff.rfl

/-- Being a unit `𝒪_{F,X}`-module is invariant under isomorphism. -/
theorem IsUnitFModule.of_iso {M N : FModuleCat X p hX} (e : M ≅ N) (hM : IsUnitFModule M) :
    IsUnitFModule N := by
  have : IsIso M.str := hM.2
  have : IsIso e.hom.f := ((Endofunctor.Algebra.forget _).mapIso e).isIso_hom
  have : IsIso e.inv.f := ((Endofunctor.Algebra.forget _).mapIso e.symm).isIso_hom
  have hstr : N.str = (Scheme.Modules.pullback (X.frobenius p hX)).map e.inv.f ≫ M.str ≫ e.hom.f :=
    by rw [← Category.assoc, e.inv.h, Category.assoc, ← Endofunctor.Algebra.comp_f, e.inv_hom_id,
      Endofunctor.Algebra.id_f, Category.comp_id]
  exact ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((Endofunctor.Algebra.forget _).mapIso e) hM.1, hstr ▸ inferInstance⟩

/-- Pullback preserves unit `𝒪_{F,X}`-modules. -/
theorem IsUnitFModule.pullback {Y : Scheme.{u}} (f : Y ⟶ X) {hY : (p : Γ(Y, ⊤)) = 0}
    {M : FModuleCat X p hX} (hM : IsUnitFModule M) :
    IsUnitFModule ((FModuleCat.pullback (hY := hY) (hX := hX) f).obj M) := by
  have : M.a.IsQuasicoherent := hM.1; have : IsIso M.str := hM.2
  exact ⟨Scheme.Modules.isQuasicoherent_pullback f M.a,
    by dsimp only [FModuleCat.pullback]; infer_instance⟩

/-- A unit `𝒪_{F,X}`-module `M` is *locally finitely generated unit* (lfgu) if generated over
`𝒪_{F,X}` by a quasi-coherent finite-type `𝒪_X`-module `M₀ ⟶ M` (Emerton–Kisin, Def. 6.1.1). -/
@[expose] def IsLocallyFinitelyGeneratedUnit (M : FModuleCat X p hX) : Prop :=
  IsUnitFModule M ∧ ∃ (M₀ : X.Modules) (i : M₀ ⟶ M.a), M₀.IsQuasicoherent ∧ M₀.IsFiniteType ∧
    ∀ (N : FModuleCat X p hX) (j : N ⟶ M), Mono j.f → (∃ α : M₀ ⟶ N.a, α ≫ j.f = i) → IsIso j

@[simp, grind =] lemma isLocallyFinitelyGeneratedUnit_iff (M : FModuleCat X p hX) :
    IsLocallyFinitelyGeneratedUnit M ↔
      IsUnitFModule M ∧ ∃ (M₀ : X.Modules) (i : M₀ ⟶ M.a), M₀.IsQuasicoherent ∧ M₀.IsFiniteType ∧
        ∀ (N : FModuleCat X p hX) (j : N ⟶ M), Mono j.f →
          (∃ α : M₀ ⟶ N.a, α ≫ j.f = i) → IsIso j := Iff.rfl

/-- `IsLocallyFinitelyGeneratedUnit` is invariant under isomorphism. -/
theorem IsLocallyFinitelyGeneratedUnit.of_iso {M N : FModuleCat X p hX} (e : M ≅ N)
    (hM : IsLocallyFinitelyGeneratedUnit M) : IsLocallyFinitelyGeneratedUnit N := by
  obtain ⟨hu, M₀, i, hqc, hft, hgen⟩ := hM
  refine ⟨hu.of_iso e, M₀, i ≫ e.hom.f, hqc, hft, fun K j _ ⟨α, hα⟩ ↦ ?_⟩
  have : IsIso e.inv.f := ((Endofunctor.Algebra.forget _).mapIso e.symm).isIso_hom
  have : IsIso (j ≫ e.inv) := hgen K (j ≫ e.inv)
    (by rw [Endofunctor.Algebra.comp_f]; infer_instance)
    ⟨α, by rw [Endofunctor.Algebra.comp_f, ← Category.assoc, hα, Category.assoc,
      ← Endofunctor.Algebra.comp_f, e.hom_inv_id, Endofunctor.Algebra.id_f, Category.comp_id]⟩
  rw [show j = (j ≫ e.inv) ≫ e.hom by simp]; infer_instance
end UnitAndLFGU
/-- Object property and full subcategory `Mod_lfgu(𝒪_{F,X})` of lfgu `𝒪_{F,X}`-modules. -/
@[expose] def lfguObjectProperty (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) : ObjectProperty (FModuleCat X p hX) :=
  fun M ↦ IsLocallyFinitelyGeneratedUnit M

/-- Full subcategory `Mod_lfgu(𝒪_{F,X})` of locally finitely generated unit `𝒪_{F,X}`-modules. -/
abbrev LFGUModCat (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :=
  (lfguObjectProperty X p hX).FullSubcategory
section LFGUPredicates
variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
/-- Minimal unit `F`-module extension `N = j_{!+}(M_U)` along `j : U ⟶ X`. -/
@[expose] def IsMinimalExtLFGU {U : Scheme.{u}} (j : U ⟶ X) {hU : (p : Γ(U, ⊤)) = 0}
    (M_U : FModuleCat U p hU) (N : LFGUModCat X p hX) : Prop :=
  Nonempty ((FModuleCat.pullback (hY := hU) (hX := hX) j).obj N.obj ≅ M_U) ∧
    (∀ (S : LFGUModCat X p hX) (m : S ⟶ N), Mono m →
      IsZero ((FModuleCat.pullback (hY := hU) (hX := hX) j).obj S.obj) → IsZero S) ∧
    (∀ (Q : LFGUModCat X p hX) (e : N ⟶ Q), Epi e →
      IsZero ((FModuleCat.pullback (hY := hU) (hX := hX) j).obj Q.obj) → IsZero Q)

@[simp, grind =] lemma isMinimalExtLFGU_iff {U : Scheme.{u}} (j : U ⟶ X)
    {hU : (p : Γ(U, ⊤)) = 0} (M_U : FModuleCat U p hU) (N : LFGUModCat X p hX) :
    IsMinimalExtLFGU j M_U N ↔
      Nonempty ((FModuleCat.pullback (hY := hU) (hX := hX) j).obj N.obj ≅ M_U) ∧
        (∀ (S : LFGUModCat X p hX) (m : S ⟶ N), Mono m →
          IsZero ((FModuleCat.pullback (hY := hU) (hX := hX) j).obj S.obj) → IsZero S) ∧
        (∀ (Q : LFGUModCat X p hX) (e : N ⟶ Q), Epi e →
          IsZero ((FModuleCat.pullback (hY := hU) (hX := hX) j).obj Q.obj) → IsZero Q) := Iff.rfl

/-- An lfgu `𝒪_{F,X}`-module `M` has dense support if nonzero on every nonempty open `U ⊆ X`. -/
@[expose] def HasDenseSupportLFGU (M : LFGUModCat X p hX) : Prop :=
  ∀ (U : Scheme.{u}) (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U],
    ¬ IsZero ((FModuleCat.pullback (hY := natCast_eq_zero_of_hom j hX) (hX := hX) j).obj M.obj)

@[simp, grind =] lemma hasDenseSupportLFGU_iff (M : LFGUModCat X p hX) :
    HasDenseSupportLFGU M ↔
      ∀ (U : Scheme.{u}) (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U], ¬ IsZero
        ((FModuleCat.pullback (hY := natCast_eq_zero_of_hom j hX) (hX := hX) j).obj M.obj) :=
  Iff.rfl
end LFGUPredicates
/-- The structure sheaf `𝟙_ X.Modules` is of finite type on every scheme `X`. -/
theorem isFiniteType_unit (X : Scheme.{u}) : (𝟙_ X.Modules).IsFiniteType :=
  SheafOfModules.IsFiniteType.of_iso.{u, u, u}
    (TauCeti.SheafOfModules.freePUnitIsoUnit.{u} X.ringCatSheaf)

/-- The structure sheaf `𝒪_X` with its canonical unit Frobenius `F_X^* 𝒪_X ≅ 𝒪_X`. -/
def structureSheafFModule (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    FModuleCat X p hX := ⟨𝟙_ X.Modules, (Scheme.Modules.pullbackObjUnitIso (X.frobenius p hX)).hom⟩

/-- The structure sheaf `𝒪_X` is a unit `𝒪_{F,X}`-module. -/
theorem isUnitFModule_structureSheafFModule (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) : IsUnitFModule (structureSheafFModule X p hX) :=
  ⟨TauCeti.AlgebraicGeometry.isQuasicoherent_unit X,
    by dsimp only [structureSheafFModule]; infer_instance⟩

/-- The structure sheaf `𝒪_X` is a locally finitely generated unit `𝒪_{F,X}`-module. -/
theorem isLocallyFinitelyGeneratedUnit_structureSheafFModule (X : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    IsLocallyFinitelyGeneratedUnit (structureSheafFModule X p hX) := by
  refine ⟨isUnitFModule_structureSheafFModule X p hX, 𝟙_ X.Modules, 𝟙 _,
    TauCeti.AlgebraicGeometry.isQuasicoherent_unit X, isFiniteType_unit X, fun N j _ ⟨α, hα⟩ ↦ ?_⟩
  have : IsSplitEpi j.f := ⟨⟨α, hα⟩⟩; have : IsIso j.f := isIso_of_mono_of_epi j.f
  exact Endofunctor.Algebra.iso_of_iso j

/-- Any zero `𝒪_{F,X}`-module is locally finitely generated unit. -/
theorem isLocallyFinitelyGeneratedUnit_of_isZero {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    {hX : (p : Γ(X, ⊤)) = 0} {M : FModuleCat X p hX} (hM : IsZero M) :
    IsLocallyFinitelyGeneratedUnit M := by
  have hMa : IsZero M.a := (Endofunctor.Algebra.forget _).map_isZero hM
  have hsrc : IsZero ((Scheme.Modules.pullback (X.frobenius p hX)).obj M.a) :=
    (Scheme.Modules.pullback (X.frobenius p hX)).map_isZero hMa
  have e : SheafOfModules.free.{u} (R := X.ringCatSheaf) PEmpty.{u + 1} ≅ M.a :=
    (TauCeti.SheafOfModules.isZero_free.{u} (S := X.ringCatSheaf) PEmpty.{u + 1}).iso hMa
  have hqc : M.a.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance
  have hft : M.a.IsFiniteType := SheafOfModules.IsFiniteType.of_iso.{u, u, u} e
  have hiso : IsIso M.str := by
    rw [show M.str = (hsrc.iso hMa).hom from hsrc.eq_of_src _ _]; infer_instance
  refine ⟨⟨hqc, hiso⟩, M.a, 𝟙 M.a, hqc, hft, fun N j _ ⟨α, hα⟩ ↦ ?_⟩
  have : IsSplitEpi j.f := ⟨⟨α, hα⟩⟩; have : IsIso j.f := isIso_of_mono_of_epi j.f
  exact Endofunctor.Algebra.iso_of_iso j

/-- The zero `𝒪_{F,X}`-module is locally finitely generated unit. -/
theorem isLocallyFinitelyGeneratedUnit_zero (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) : IsLocallyFinitelyGeneratedUnit (0 : FModuleCat X p hX) :=
  isLocallyFinitelyGeneratedUnit_of_isZero (isZero_zero _)
section ConstructiblePerverseCategory
variable (X : Scheme.{u}) (p : ℕ)
/-- The zero étale `ZMod p`-sheaf is finite constant. -/
theorem isFiniteConstantEtaleModPSheaf_zero :
    IsFiniteConstantEtaleModPSheaf (0 : EtaleModPSheaf X p) :=
  ⟨ModuleCat.of (ZMod p) PUnit.{u + 1}, inferInstanceAs (Finite PUnit.{u + 1}),
    ⟨((constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).map_isZero
      (ModuleCat.isZero_iff_subsingleton.2 inferInstance)).iso (isZero_zero _) |>.symm⟩⟩

/-- Finite constant étale `ZMod p`-sheaves are closed under binary biproducts. -/
theorem IsFiniteConstantEtaleModPSheaf.biprod {F G : EtaleModPSheaf X p}
    (hF : IsFiniteConstantEtaleModPSheaf F) (hG : IsFiniteConstantEtaleModPSheaf G) :
    IsFiniteConstantEtaleModPSheaf (F ⊞ G) := by
  obtain ⟨M, _, ⟨eM⟩⟩ := hF; obtain ⟨N, _, ⟨eN⟩⟩ := hG
  let C := constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))
  have : PreservesBinaryBiproducts C := preservesBinaryBiproducts_of_preservesBinaryCoproducts C
  exact ⟨M ⊞ N, Finite.of_equiv (M × N) (ModuleCat.biprodIsoProd M N).symm.toLinearEquiv.toEquiv,
    ⟨biprod.mapIso eM eN ≪≫ (C.mapBiprod M N).symm⟩⟩

/-- Étale `ZMod p`-local systems are closed under binary biproducts. -/
theorem IsLocalSystemEtaleModP.biprod {F G : EtaleModPSheaf X p}
    (hF : IsLocalSystemEtaleModP F) (hG : IsLocalSystemEtaleModP G) :
    IsLocalSystemEtaleModP (F ⊞ G) := fun x ↦ by
  obtain ⟨U, u, hu, ⟨y, hy⟩, hFc⟩ := hF x; obtain ⟨V, v, hv, ⟨z, hz⟩, hGc⟩ := hG x
  have : Etale u := hu; have : Etale v := hv
  obtain ⟨w, hwu, _⟩ := exists_preimage_of_isPullback (IsPullback.of_hasPullback u v) y z
    (hy.trans hz.symm)
  let f : Limits.pullback u v ⟶ X := Limits.pullback.fst u v ≫ u; let A := ModuleCat.{u} (ZMod p)
  have h1 : IsFiniteConstantEtaleModPSheaf ((f.smallEtalePullback A).obj F) :=
    (hFc.pullback _).of_iso
      ((smallEtalePullbackCompIso (Limits.pullback.fst u v) u A).app F).symm
  have h2 : IsFiniteConstantEtaleModPSheaf ((f.smallEtalePullback A).obj G) :=
    (hGc.pullback _).of_iso
      (((smallEtalePullbackCompIso (Limits.pullback.snd u v) v A).app G).symm ≪≫
        eqToIso (by simp [f, Limits.pullback.condition]))
  have : PreservesBinaryBiproducts (f.smallEtalePullback A) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact ⟨Limits.pullback u v, f, inferInstance,
    ⟨w, by change u (Limits.pullback.fst u v w) = x; rw [hwu, hy]⟩,
    (IsFiniteConstantEtaleModPSheaf.biprod _ p h1 h2).of_iso
      ((f.smallEtalePullback A).mapBiprod F G).symm⟩

private def stalkConstantSheafIso {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (g : Spec (.of Ω) ⟶ X) (p : ℕ) :
    constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p)) ⋙
        (pointSmallEtale g).sheafFiber ≅ 𝟭 (ModuleCat.{u} (ZMod p)) :=
  let A := ModuleCat.{u} (ZMod p)
  let J := X.smallEtaleTopology
  let K := (Spec (.of Ω)).smallEtaleTopology
  let _ : (g.smallEtaleBaseChange.sheafPushforwardContinuous A J K).IsRightAdjoint :=
    g.instIsRightAdjointSmallEtalePushforward A
  let e1 : constantSheaf J A ⋙ g.smallEtalePullback A ≅ constantSheaf K A :=
    NatIso.ofComponents
      (fun M ↦ g.smallEtaleBaseChange.sheafPullbackConstantSheafIso A J K M) fun f ↦ by
        simp only [Functor.comp_map, Functor.sheafPullbackConstantSheafIso_hom]
        exact g.smallEtaleBaseChange.sheafPullbackConstantSheafHom_naturality A J K f
  let e2 : g.smallEtalePullback A ⋙ (pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber ≅
      (pointSmallEtale g).sheafFiber :=
    g.smallEtalePullbackStalkIso (𝟙 _) A ≪≫ eqToIso (by rw [Category.id_comp])
  let e3 : (pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber (A := A) ≅ Sheaf.Γ K A :=
    pointSmallEtaleIdSheafFiberIso Ω
  let e4 : 𝟭 A ≅ constantSheaf K A ⋙ Sheaf.Γ K A := asIso (constantSheafΓAdj K A).unit
  Functor.isoWhiskerLeft (constantSheaf J A) e2.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e1 _ ≪≫
    Functor.isoWhiskerLeft (constantSheaf K A) e3 ≪≫ e4.symm

private lemma preservesFiniteLimits_constantSheaf_zmod (X : Scheme.{u}) (p : ℕ) :
    PreservesFiniteLimits (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))) := by
  let A := ModuleCat.{u} (ZMod p)
  have := hasSheafCompose_smallEtaleTopology X (CategoryTheory.forget A)
  have hjri := (isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms A
  refine preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} _ fun I _ _ ↦
    ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have : ∀ Φ : (ObjectProperty.ofObj (fun (s : X) ↦ pointSmallEtale
      ((SpecToEquivOfField (SeparableClosure (X.residueField s)) _).2
        ⟨s, CommRingCat.ofHom (algebraMap (X.residueField s) _)⟩))).FullSubcategory,
      PreservesLimit D (constantSheaf X.smallEtaleTopology A ⋙ Φ.obj.sheafFiber) := fun Φ ↦ by
    obtain ⟨s, hs⟩ := (ObjectProperty.ofObj_iff _ Φ.obj).mp Φ.property
    rw [← hs]; exact preservesLimit_of_natIso D (stalkConstantSheafIso _ p).symm
  exact hjri.jointlyReflectsLimit
    (fun Φ ↦ isLimitOfPreserves (constantSheaf X.smallEtaleTopology A ⋙ Φ.obj.sheafFiber) hc)

private lemma exists_etale_pullback_constantSheaf_map {X : Scheme.{u}} {p : ℕ}
    {M N : ModuleCat.{u} (ZMod p)} [Finite M]
    (φ : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M ⟶
      (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj N) (x : X) :
    ∃ (V : Scheme.{u}) (q : V ⟶ X) (ψ : M ⟶ N), Etale q ∧ x ∈ Set.range q ∧
      (q.smallEtalePullback (ModuleCat.{u} (ZMod p))).map φ =
        (q.smallEtalePullback (ModuleCat.{u} (ZMod p))).map
          ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).map ψ) := by
  let A := ModuleCat.{u} (ZMod p); let J := X.smallEtaleTopology
  let Ω := SeparableClosure (X.residueField x)
  let g : Spec (.of Ω) ⟶ X :=
    (SpecToEquivOfField Ω X).symm ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) Ω)⟩
  have hgx : g default = x := by simp [g]
  let e := stalkConstantSheafIso g p
  let ψ : M ⟶ N := e.inv.app M ≫ (pointSmallEtale g).sheafFiber.map φ ≫ e.hom.app N
  let φ₂ : (constantSheaf J A).obj M ⟶ (constantSheaf J A).obj N := (constantSheaf J A).map ψ
  have hstalk : (pointSmallEtale g).sheafFiber.map φ = (pointSmallEtale g).sheafFiber.map φ₂ := by
    rw [← cancel_mono (e.hom.app N)]
    have hnat := e.hom.naturality ψ
    dsimp only [Functor.comp_map, Functor.id_map] at hnat
    rw [hnat]; simp [ψ]
  let T : X.Etale := Etale.mk (𝟙 X)
  let t₀ : (pointSmallEtale g).fiber.obj T := Over.homMk g (Category.comp_id g)
  let sM : (Functor.const X.Etaleᵒᵖ).obj M ⟶ ((constantSheaf J A).obj M).obj :=
    toSheafify J ((Functor.const X.Etaleᵒᵖ).obj M)
  have hpull : ∀ {U₁ U₂ : X.Etale} (f : U₁ ⟶ U₂) (m : M),
      (sM ≫ φ.hom).app (op U₂) m = (sM ≫ φ₂.hom).app (op U₂) m →
      (sM ≫ φ.hom).app (op U₁) m = (sM ≫ φ₂.hom).app (op U₁) m := fun f m hm ↦ by
    have h1 := congrArg (fun k : M ⟶ _ ↦ k m) ((sM ≫ φ.hom).naturality f.op)
    have h2 := congrArg (fun k : M ⟶ _ ↦ k m) ((sM ≫ φ₂.hom).naturality f.op)
    simp only [Functor.const_obj_map, ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
    exact h1.trans ((congrArg _ hm).trans h2.symm)
  have hpt : ∀ m : M, ∃ (U : X.Etale) (u : (pointSmallEtale g).fiber.obj U),
      (sM ≫ φ.hom).app (op U) m = (sM ≫ φ₂.hom).app (op U) m := fun m ↦ by
    have heq : (pointSmallEtale g).toPresheafFiber T t₀ ((constantSheaf J A).obj N).obj
        ((sM ≫ φ.hom).app (op T) m) =
        (pointSmallEtale g).toPresheafFiber T t₀ ((constantSheaf J A).obj N).obj
          ((sM ≫ φ₂.hom).app (op T) m) := by
      have h1 := (pointSmallEtale g).toPresheafFiber_naturality_apply φ.hom T t₀ (sM.app (op T) m)
      have h2 := (pointSmallEtale g).toPresheafFiber_naturality_apply φ₂.hom T t₀ (sM.app (op T) m)
      exact h1.symm.trans ((ConcreteCategory.congr_hom hstalk _).trans h2)
    obtain ⟨U, f, u, -, hfm⟩ := ((pointSmallEtale g).toPresheafFiber_eq_iff' T t₀ _ _).1 heq
    have h1 := congrArg (fun k : M ⟶ _ ↦ k m) ((sM ≫ φ.hom).naturality f.op)
    have h2 := congrArg (fun k : M ⟶ _ ↦ k m) ((sM ≫ φ₂.hom).naturality f.op)
    simp only [Functor.const_obj_map, ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
    exact ⟨U, u, h1.trans (hfm.trans h2.symm)⟩
  have hfin : ∀ S : Finset M, ∃ (V : X.Etale) (v : (pointSmallEtale g).fiber.obj V),
      ∀ m ∈ S, (sM ≫ φ.hom).app (op V) m = (sM ≫ φ₂.hom).app (op V) m := by
    classical
    intro S; refine Finset.induction_on S ⟨T, t₀, fun _ hm ↦ (Finset.notMem_empty _ hm).elim⟩ ?_
    rintro a S _ ⟨V₁, v₁, hV₁⟩; obtain ⟨V₂, v₂, hV₂⟩ := hpt a
    let x₁ : (pointSmallEtale g).fiber.Elements := Functor.elementsMk _ V₁ v₁
    let x₂ : (pointSmallEtale g).fiber.Elements := Functor.elementsMk _ V₂ v₂
    let x₃ := IsCofiltered.min x₁ x₂
    refine ⟨x₃.1, x₃.2, fun m hm ↦ ?_⟩
    rcases Finset.mem_insert.1 hm with rfl | hmS
    · exact hpull (IsCofiltered.minToRight x₁ x₂).1 m hV₂
    · exact hpull (IsCofiltered.minToLeft x₁ x₂).1 m (hV₁ m hmS)
  let _ : Fintype M := Fintype.ofFinite M
  obtain ⟨V, v, hV⟩ := hfin Finset.univ
  have hVeq : (sM ≫ φ.hom).app (op V) = (sM ≫ φ₂.hom).app (op V) :=
    ModuleCat.hom_ext <| LinearMap.ext fun (m : M) ↦ hV m (Finset.mem_univ m)
  let q : V.left ⟶ X := V.hom
  let K := V.left.smallEtaleTopology
  let _ : (q.smallEtaleBaseChange.sheafPushforwardContinuous A J K).IsRightAdjoint :=
    q.instIsRightAdjointSmallEtalePushforward A
  let isoM := q.smallEtaleBaseChange.sheafPullbackConstantSheafIso A J K M
  refine ⟨V.left, q, ψ, V.prop, ⟨v.left (default : Spec (.of Ω)), ?_⟩, ?_⟩
  · change (v.left ≫ ((Etale.forget X).obj V).hom) (default : Spec (.of Ω)) = x
    rw [Over.w v]; exact hgx
  · apply (cancel_epi isoM.inv).1
    apply ((sheafificationAdjunction K A).homEquiv _ _).injective
    refine NatTrans.ext (funext fun ⟨W⟩ ↦ ?_)
    let α0 : (Etale.forget V.left).obj W ⟶ (Over.pullback q).obj ((Etale.forget X).obj V) :=
      Over.homMk (Limits.pullback.lift (f := ((Etale.forget X).obj V).hom) (g := q)
        W.hom W.hom rfl) (Limits.pullback.lift_snd _ _ _)
    let α : W ⟶ q.smallEtaleBaseChange.obj V :=
      (Etale.forgetFullyFaithful V.left).preimage
        (α0 ≫ (q.smallEtaleBaseChangeCompForgetIso.app V).inv)
    have hnat : ∀ (χ : (constantSheaf J A).obj M ⟶ (constantSheaf J A).obj N),
        ((sheafificationAdjunction K A).homEquiv _ _
          (isoM.inv ≫ (q.smallEtalePullback A).map χ)).app (op W) =
        ((sM ≫ χ.hom).app (op V) ≫
          ((q.smallEtaleBaseChange.sheafAdjunctionContinuous A J K).unit.app
            ((constantSheaf J A).obj N)).hom.app (op V)) ≫
          ((q.smallEtalePullback A).obj ((constantSheaf J A).obj N)).obj.map α.op := fun χ ↦ by
      let η : (Functor.const V.left.Etaleᵒᵖ).obj M ⟶
          ((q.smallEtalePullback A).obj ((constantSheaf J A).obj N)).obj :=
        toSheafify K ((Functor.const V.left.Etaleᵒᵖ).obj M) ≫
          (isoM.inv ≫ (q.smallEtalePullback A).map χ).hom
      have h1 : ((sheafificationAdjunction K A).homEquiv _ _
          (isoM.inv ≫ (q.smallEtalePullback A).map χ)).app (op W) = η.app (op W) := by
        rw [Adjunction.homEquiv_unit]; rfl
      have h2 : η.app (op W) = η.app (op (q.smallEtaleBaseChange.obj V)) ≫
          ((q.smallEtalePullback A).obj ((constantSheaf J A).obj N)).obj.map α.op := by
        simpa using η.naturality α.op
      have hw := NatTrans.congr_app
        (q.smallEtaleBaseChange.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv
          A J K M) (op V)
      simp only [Functor.whiskerLeft_app] at hw
      have hun := NatTrans.congr_app (congrArg (sheafToPresheaf J A).map
        ((q.smallEtaleBaseChange.sheafAdjunctionContinuous A J K).unit_naturality χ)) (op V)
      simp only [Functor.map_comp, NatTrans.comp_app] at hun
      exact h1.trans (h2.trans (congrArg (· ≫ _)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hun).trans
            (Category.assoc _ _ _).symm))))))
    exact (hnat φ).trans (by rw [hVeq]; exact (hnat φ₂).symm)

private lemma exists_etale_pullback_hom {X : Scheme.{u}} {p : ℕ} {F G : EtaleModPSheaf X p}
    (hF : IsLocalSystemEtaleModP F) (hG : IsLocalSystemEtaleModP G) (φ : F ⟶ G) (x : X) :
    ∃ (U : Scheme.{u}) (u : U ⟶ X) (M N : ModuleCat.{u} (ZMod p)) (ψ : M ⟶ N)
      (eF : (u.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F ≅
        (constantSheaf U.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M)
      (eG : (u.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj G ≅
        (constantSheaf U.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj N),
      Etale u ∧ x ∈ Set.range u ∧ Finite M ∧ Finite N ∧
      (u.smallEtalePullback (ModuleCat.{u} (ZMod p))).map φ ≫ eG.hom =
        eF.hom ≫ (constantSheaf U.smallEtaleTopology (ModuleCat.{u} (ZMod p))).map ψ := by
  let A := ModuleCat.{u} (ZMod p)
  obtain ⟨U₁, u₁, hu₁, ⟨y, hy⟩, hFc⟩ := hF x; obtain ⟨U₂, u₂, hu₂, ⟨z, hz⟩, hGc⟩ := hG x
  have : Etale u₁ := hu₁; have : Etale u₂ := hu₂
  obtain ⟨w, hwu₁, _⟩ := exists_preimage_of_isPullback (IsPullback.of_hasPullback u₁ u₂) y z
    (hy.trans hz.symm)
  let f : Limits.pullback u₁ u₂ ⟶ X := Limits.pullback.fst u₁ u₂ ≫ u₁
  have hfw : f w = x := by change u₁ (Limits.pullback.fst u₁ u₂ w) = x; rw [hwu₁, hy]
  have h1 : IsFiniteConstantEtaleModPSheaf ((f.smallEtalePullback A).obj F) :=
    (hFc.pullback (Limits.pullback.fst u₁ u₂)).of_iso
      ((smallEtalePullbackCompIso (Limits.pullback.fst u₁ u₂) u₁ A).app F).symm
  have h2 : IsFiniteConstantEtaleModPSheaf ((f.smallEtalePullback A).obj G) :=
    (hGc.pullback (Limits.pullback.snd u₁ u₂)).of_iso
      (((smallEtalePullbackCompIso (Limits.pullback.snd u₁ u₂) u₂ A).app G).symm ≪≫
        eqToIso (by simp [f, Limits.pullback.condition]))
  obtain ⟨M, hM, ⟨e₁⟩⟩ := h1; obtain ⟨N, hN, ⟨e₂⟩⟩ := h2
  let φ' : (constantSheaf (Limits.pullback u₁ u₂).smallEtaleTopology A).obj M ⟶
      (constantSheaf (Limits.pullback u₁ u₂).smallEtaleTopology A).obj N :=
    e₁.inv ≫ (f.smallEtalePullback A).map φ ≫ e₂.hom
  obtain ⟨V, q, ψ, hq, ⟨v, hv⟩, hqφ⟩ := exists_etale_pullback_constantSheaf_map φ' w
  have : Etale q := hq
  let _ : (q.smallEtaleBaseChange.sheafPushforwardContinuous A
      (Limits.pullback u₁ u₂).smallEtaleTopology V.smallEtaleTopology).IsRightAdjoint :=
    q.instIsRightAdjointSmallEtalePushforward A
  let isoM : (q.smallEtalePullback A).obj
      ((constantSheaf (Limits.pullback u₁ u₂).smallEtaleTopology A).obj M) ≅
      (constantSheaf V.smallEtaleTopology A).obj M :=
    q.smallEtaleBaseChange.sheafPullbackConstantSheafIso A
      (Limits.pullback u₁ u₂).smallEtaleTopology V.smallEtaleTopology M
  let isoN : (q.smallEtalePullback A).obj
      ((constantSheaf (Limits.pullback u₁ u₂).smallEtaleTopology A).obj N) ≅
      (constantSheaf V.smallEtaleTopology A).obj N :=
    q.smallEtaleBaseChange.sheafPullbackConstantSheafIso A
      (Limits.pullback u₁ u₂).smallEtaleTopology V.smallEtaleTopology N
  let eF : ((q ≫ f).smallEtalePullback A).obj F ≅ (constantSheaf V.smallEtaleTopology A).obj M :=
    (smallEtalePullbackCompIso q f A).app F ≪≫
      (q.smallEtalePullback A).mapIso e₁ ≪≫ isoM
  let eG : ((q ≫ f).smallEtalePullback A).obj G ≅ (constantSheaf V.smallEtaleTopology A).obj N :=
    (smallEtalePullbackCompIso q f A).app G ≪≫
      (q.smallEtalePullback A).mapIso e₂ ≪≫ isoN
  refine ⟨V, q ≫ f, M, N, ψ, eF, eG, inferInstance, ⟨v, by
    change f (q v) = x; rw [hv, hfw]⟩, hM, hN, ?_⟩
  have hcomp := (smallEtalePullbackCompIso q f A).hom.naturality φ
  dsimp only [Functor.comp_map] at hcomp
  have hφ' : (f.smallEtalePullback A).map φ ≫ e₂.hom = e₁.hom ≫ φ' := by simp [φ']
  have hnat : (q.smallEtalePullback A).map
        ((constantSheaf (Limits.pullback u₁ u₂).smallEtaleTopology A).map ψ) ≫ isoN.hom =
      isoM.hom ≫ (constantSheaf V.smallEtaleTopology A).map ψ := by
    dsimp only [isoM, isoN]
    rw [Functor.sheafPullbackConstantSheafIso_hom, Functor.sheafPullbackConstantSheafIso_hom]
    exact q.smallEtaleBaseChange.sheafPullbackConstantSheafHom_naturality A
      (Limits.pullback u₁ u₂).smallEtaleTopology V.smallEtaleTopology ψ
  calc ((q ≫ f).smallEtalePullback A).map φ ≫ eG.hom
      = (((q ≫ f).smallEtalePullback A).map φ ≫ (smallEtalePullbackCompIso q f A).hom.app G) ≫
          ((q.smallEtalePullback A).map e₂.hom ≫ isoN.hom) := by
            simp only [eG, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]; rfl
    _ = (smallEtalePullbackCompIso q f A).hom.app F ≫
          ((q.smallEtalePullback A).map ((f.smallEtalePullback A).map φ ≫ e₂.hom) ≫ isoN.hom) := by
            rw [hcomp, (q.smallEtalePullback A).map_comp]; simp only [Category.assoc]
    _ = (smallEtalePullbackCompIso q f A).hom.app F ≫
          (q.smallEtalePullback A).map e₁.hom ≫ ((q.smallEtalePullback A).map φ' ≫ isoN.hom) := by
            rw [hφ', (q.smallEtalePullback A).map_comp, Category.assoc]
    _ = eF.hom ≫ (constantSheaf V.smallEtaleTopology A).map ψ := by
            rw [hqφ, hnat]
            simp only [eF, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]; rfl

/-- Étale `ZMod p`-local systems are closed under kernels of morphisms between local systems. -/
theorem IsLocalSystemEtaleModP.kernel {F G : EtaleModPSheaf X p} (φ : F ⟶ G)
    (hF : IsLocalSystemEtaleModP F) (hG : IsLocalSystemEtaleModP G) :
    IsLocalSystemEtaleModP (Limits.kernel φ) := fun x ↦ by
  let A := ModuleCat.{u} (ZMod p)
  obtain ⟨U, u, M, N, ψ, eF, eG, hu, hx, hM, _, hcomm⟩ := exists_etale_pullback_hom hF hG φ x
  have : PreservesFiniteLimits (constantSheaf U.smallEtaleTopology A) :=
    preservesFiniteLimits_constantSheaf_zmod U p
  have : PreservesBinaryBiproducts (constantSheaf U.smallEtaleTopology A) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (constantSheaf U.smallEtaleTopology A).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  refine ⟨U, u, hu, hx, Limits.kernel ψ,
    Finite.of_injective _ ((ModuleCat.mono_iff_injective (kernel.ι ψ)).1 inferInstance),
    ⟨PreservesKernel.iso (u.smallEtalePullback A) φ ≪≫
      kernel.mapIso _ _ eF eG hcomm ≪≫
      (PreservesKernel.iso (constantSheaf U.smallEtaleTopology A) ψ).symm⟩⟩

/-- Étale `ZMod p`-local systems are closed under cokernels of morphisms between local systems. -/
theorem IsLocalSystemEtaleModP.cokernel {F G : EtaleModPSheaf X p} (φ : F ⟶ G)
    (hF : IsLocalSystemEtaleModP F) (hG : IsLocalSystemEtaleModP G) :
    IsLocalSystemEtaleModP (Limits.cokernel φ) := fun x ↦ by
  let A := ModuleCat.{u} (ZMod p)
  obtain ⟨U, u, M, N, ψ, eF, eG, hu, hx, _, hN, hcomm⟩ := exists_etale_pullback_hom hF hG φ x
  have : PreservesColimitsOfSize.{0, 0} (constantSheaf U.smallEtaleTopology A) :=
    (constantSheafAdj U.smallEtaleTopology A (Etale.mkIdTerminal U)).leftAdjoint_preservesColimits
  have : PreservesBinaryBiproducts (constantSheaf U.smallEtaleTopology A) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (constantSheaf U.smallEtaleTopology A).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  refine ⟨U, u, hu, hx, Limits.cokernel ψ,
    Finite.of_surjective _ ((ModuleCat.epi_iff_surjective (cokernel.π ψ)).1 inferInstance),
    ⟨PreservesCokernel.iso (u.smallEtalePullback A) φ ≪≫
      cokernel.mapIso _ _ eF eG hcomm ≪≫
      (PreservesCokernel.iso (constantSheaf U.smallEtaleTopology A) ψ).symm⟩⟩

/-- Object property of étale `ZMod p`-local systems inside `EtaleModPSheaf X p`. -/
@[expose] def localSystemEtaleModPProperty : ObjectProperty (EtaleModPSheaf X p) :=
  fun F ↦ IsLocalSystemEtaleModP F

/-- Abelian full subcategory of étale `ZMod p`-local systems on `X`. -/
abbrev LocalSystemEtaleModPCat := (localSystemEtaleModPProperty X p).FullSubcategory

instance instIsClosedUnderIsomorphismsLocalSystemEtaleModP :
    (localSystemEtaleModPProperty X p).IsClosedUnderIsomorphisms where
  of_iso e hF := hF.of_iso e

instance instContainsZeroLocalSystemEtaleModP :
    (localSystemEtaleModPProperty X p).ContainsZero :=
  ⟨0, isZero_zero _, (isFiniteConstantEtaleModPSheaf_zero X p).isLocalSystem⟩

instance instIsClosedUnderKernelsLocalSystemEtaleModP :
    (localSystemEtaleModPProperty X p).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨φ, k, hk, hF, hG⟩
    exact (IsLocalSystemEtaleModP.kernel X p φ hF hG).of_iso
      (IsLimit.conePointUniqueUpToIso hk (kernelIsKernel φ)).symm

instance instIsClosedUnderCokernelsLocalSystemEtaleModP :
    (localSystemEtaleModPProperty X p).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨φ, c, hc, hF, hG⟩
    exact (IsLocalSystemEtaleModP.cokernel X p φ hF hG).of_iso
      (IsColimit.coconePointUniqueUpToIso hc (cokernelIsCokernel φ)).symm

instance instIsClosedUnderFiniteProductsLocalSystemEtaleModP :
    (localSystemEtaleModPProperty X p).IsClosedUnderFiniteProducts := by
  have : (localSystemEtaleModPProperty X p).IsClosedUnderBinaryProducts := ⟨by
    rintro Z ⟨c⟩; let L := c.diag.obj ⟨WalkingPair.left⟩; let R := c.diag.obj ⟨WalkingPair.right⟩
    have e : Z ≅ L ⊞ R := IsLimit.conePointUniqueUpToIso
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair c.diag) _).2 c.isLimit)
      (BinaryBiproduct.isLimit L R)
    exact (IsLocalSystemEtaleModP.biprod X p (c.prop_diag_obj ⟨WalkingPair.left⟩)
      (c.prop_diag_obj ⟨WalkingPair.right⟩)).of_iso e.symm⟩
  exact .mk'

/-- Simplicity in `LocalSystemEtaleModPCat X p` means nonzero with no proper nonzero sub-local
system in `EtaleModPSheaf X p`. -/
theorem simple_localSystemEtaleModPCat_iff (L : LocalSystemEtaleModPCat X p) :
    Simple L ↔ ¬ IsZero L.obj ∧
      ∀ (L' : EtaleModPSheaf X p) (m : L' ⟶ L.obj),
        IsLocalSystemEtaleModP L' → Mono m → m = 0 ∨ IsIso m := by
  let P := localSystemEtaleModPProperty X p
  have : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  refine ⟨fun _ ↦ ⟨fun h0 ↦ ?_, fun L' m hL' _ ↦ ?_⟩, fun ⟨hne, hsub⟩ ↦ ⟨fun {L'} f _ ↦ ?_⟩⟩
  · have hid : 𝟙 L ≠ (0 : L ⟶ L) := (Simple.mono_isIso_iff_nonzero (𝟙 L)).1 inferInstance
    exact hid (ObjectProperty.hom_ext _ (h0.eq_of_src _ _))
  · by_cases hm : m = 0
    · exact Or.inl hm
    · let m' : (⟨L', hL'⟩ : LocalSystemEtaleModPCat X p) ⟶ L := ObjectProperty.homMk m
      have : Mono m' := P.ι.mono_of_mono_map (by assumption)
      have : IsIso m' := (Simple.mono_isIso_iff_nonzero m').2 (fun h0 ↦ hm (congrArg P.ι.map h0))
      exact Or.inr (show IsIso (P.ι.map m') from inferInstance)
  · refine ⟨fun _ hf0 ↦ hne ((IsZero.iff_id_eq_zero L.obj).2 ?_), fun hf0 ↦ ?_⟩
    · have : IsIso f.hom := show IsIso (P.ι.map f) from inferInstance
      have hf0' : f.hom = 0 := congrArg P.ι.map hf0
      calc 𝟙 L.obj = inv f.hom ≫ f.hom := (IsIso.inv_hom_id f.hom).symm
        _ = inv f.hom ≫ 0 := congrArg (inv f.hom ≫ ·) hf0'
        _ = 0 := comp_zero
    · rcases hsub L'.obj f.hom L'.property (show Mono (P.ι.map f) from inferInstance) with h0 | hi
      · exact (hf0 (ObjectProperty.hom_ext _ h0)).elim
      · have : IsIso (P.ι.map f) := hi; exact isIso_of_reflects_iso f P.ι

/-- Constructible étale `ZMod p`-sheaves are closed under binary biproducts. -/
theorem IsConstructibleEtaleModP.biprod {F G : EtaleModPSheaf X p}
    (hF : IsConstructibleEtaleModP F) (hG : IsConstructibleEtaleModP G) :
    IsConstructibleEtaleModP (F ⊞ G) := by
  obtain ⟨m, Z, ι, hι, hqcZ, hcovZ, hlocF⟩ := hF
  obtain ⟨n, W, κ, hκ, hqcW, hcovW, hlocG⟩ := hG
  let e := finProdFinEquiv (m := m) (n := n)
  let Pp : Fin m × Fin n → Scheme.{u} := fun q ↦ Limits.pullback (ι q.1) (κ q.2)
  let πp : ∀ q, Pp q ⟶ X := fun q ↦ Limits.pullback.fst (ι q.1) (κ q.2) ≫ ι q.1
  refine ⟨m * n, fun k ↦ Pp (e.symm k), fun k ↦ πp (e.symm k), fun k ↦ ?_, fun k ↦ ?_,
    fun x ↦ ?_, fun k ↦ ?_⟩
  · have : IsImmersion (ι (e.symm k).1) := hι _; have : IsImmersion (κ (e.symm k).2) := hκ _
    exact IsImmersion.comp _ _
  · have : QuasiCompact (ι (e.symm k).1) := hqcZ _
    have : QuasiCompact (κ (e.symm k).2) := hqcW _
    exact inferInstance
  · obtain ⟨i, ⟨y, hy⟩⟩ := hcovZ x; obtain ⟨j, ⟨z, hz⟩⟩ := hcovW x
    obtain ⟨w, hwy, -⟩ := exists_preimage_of_isPullback (IsPullback.of_hasPullback (ι i) (κ j))
      y z (hy.trans hz.symm)
    have hmem : ∀ q : Fin m × Fin n, q = (i, j) → x ∈ Set.range (πp q) := by
      rintro q rfl; exact ⟨w, by change ι i (Limits.pullback.fst (ι i) (κ j) w) = x; rw [hwy, hy]⟩
    exact ⟨e (i, j), hmem _ (e.symm_apply_apply (i, j))⟩
  · let A := ModuleCat.{u} (ZMod p); let q := e.symm k
    have h1 : IsLocalSystemEtaleModP (((πp q).smallEtalePullback A).obj F) :=
      ((hlocF q.1).pullback _).of_iso
        ((smallEtalePullbackCompIso (Limits.pullback.fst (ι q.1) (κ q.2)) (ι q.1) A).app F).symm
    have h2 : IsLocalSystemEtaleModP (((πp q).smallEtalePullback A).obj G) :=
      ((hlocG q.2).pullback _).of_iso
        (((smallEtalePullbackCompIso
            (Limits.pullback.snd (ι q.1) (κ q.2)) (κ q.2) A).app G).symm ≪≫
          eqToIso (by simp [πp, Limits.pullback.condition]))
    have : PreservesBinaryBiproducts ((πp q).smallEtalePullback A) :=
      preservesBinaryBiproducts_of_preservesBinaryCoproducts _
    exact (IsLocalSystemEtaleModP.biprod _ p h1 h2).of_iso
      (((πp q).smallEtalePullback A).mapBiprod F G).symm

/-- Object property and full subcategory `D^b_c(X, 𝔽_p)` of bounded constructible complexes. -/
@[expose] def boundedConstructibleObjectProperty [HasDerivedCategory.{w} (EtaleModPSheaf X p)] :
    ObjectProperty (DerivedCategory (EtaleModPSheaf X p)) :=
  fun C ↦ IsBoundedConstructibleEtaleModP X p C

/-- Full subcategory `D^b_c(X, 𝔽_p)` of bounded constructible complexes. -/
abbrev BoundedConstructibleDerived [HasDerivedCategory.{w} (EtaleModPSheaf X p)] :=
  (boundedConstructibleObjectProperty X p).FullSubcategory

/-- Object property and full subcategory `P^b_c(X, 𝔽_p)` of constructible perverse sheaves. -/
@[expose] def constructiblePerverseProperty [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    (t : TStructure (DerivedCategory (EtaleModPSheaf X p))) :
    ObjectProperty t.heart.FullSubcategory := fun A ↦ IsBoundedConstructibleEtaleModP X p A.obj

/-- Full subcategory `P^b_c(X, 𝔽_p)` of constructible perverse sheaves in `t.heart`. -/
abbrev ConstructiblePerverseHeart [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    (t : TStructure (DerivedCategory (EtaleModPSheaf X p))) :=
  (constructiblePerverseProperty X p t).FullSubcategory

/-- The zero complex in `DerivedCategory (EtaleModPSheaf X p)` is bounded constructible. -/
theorem isBoundedConstructibleEtaleModP_zero [HasDerivedCategory.{w} (EtaleModPSheaf X p)] :
    IsBoundedConstructibleEtaleModP X p (0 : DerivedCategory (EtaleModPSheaf X p)) :=
  ⟨0, 0, inferInstance, inferInstance, fun i ↦
    ((isFiniteConstantEtaleModPSheaf_zero X p).isLocalSystem.isConstructible).of_iso
      (((DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i).map_isZero
        (isZero_zero _)).iso (isZero_zero _)).symm⟩

/-- Bounded constructible complexes are closed under cohomological shifts `C⟦n⟧`. -/
theorem IsBoundedConstructibleEtaleModP.shift [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    {C : DerivedCategory (EtaleModPSheaf X p)} (hC : IsBoundedConstructibleEtaleModP X p C)
    (n : ℤ) : IsBoundedConstructibleEtaleModP X p (C⟦n⟧) := by
  obtain ⟨a, b, _, _, hH⟩ := hC
  let ts := DerivedCategory.TStructure.t (C := EtaleModPSheaf X p)
  exact ⟨a - n, b - n, (ts.isGE_shift_iff C a n (a - n)).2 inferInstance,
    (ts.isLE_shift_iff C b n (b - n)).2 inferInstance, fun i ↦
      (hH (n + i)).of_iso
        (((DerivedCategory.homologyFunctor _ 0).shiftIso n i (n + i) rfl).app C).symm⟩

/-- Bounded constructible complexes are closed under binary biproducts. -/
theorem IsBoundedConstructibleEtaleModP.biprod [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    {C D : DerivedCategory (EtaleModPSheaf X p)}
    (hC : IsBoundedConstructibleEtaleModP X p C) (hD : IsBoundedConstructibleEtaleModP X p D) :
    IsBoundedConstructibleEtaleModP X p (C ⊞ D) := by
  obtain ⟨a₁, b₁, _, _, hHC⟩ := hC; obtain ⟨a₂, b₂, _, _, hHD⟩ := hD
  let ts := DerivedCategory.TStructure.t (C := EtaleModPSheaf X p)
  have : C.IsGE (min a₁ a₂) := ts.isGE_of_ge C _ a₁ (min_le_left _ _)
  have : D.IsGE (min a₁ a₂) := ts.isGE_of_ge D _ a₂ (min_le_right _ _)
  have : C.IsLE (max b₁ b₂) := ts.isLE_of_le C b₁ _ (le_max_left _ _)
  have : D.IsLE (max b₁ b₂) := ts.isLE_of_le D b₂ _ (le_max_right _ _)
  refine ⟨min a₁ a₂, max b₁ b₂,
    (ts.ge_iff_isGE _ _).1 ((ts.ge _).prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit C D)
      ((ts.ge_iff_isGE _ _).2 inferInstance) ((ts.ge_iff_isGE _ _).2 inferInstance)),
    (ts.le_iff_isLE _ _).1 ((ts.le _).prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit C D)
      ((ts.le_iff_isLE _ _).2 inferInstance) ((ts.le_iff_isLE _ _).2 inferInstance)), fun i ↦ ?_⟩
  have : PreservesBinaryBiproduct C D (DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i) :=
    preservesBinaryBiproduct_of_additive _ C D
  exact (IsConstructibleEtaleModP.biprod X p (hHC i) (hHD i)).of_iso
    ((DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i).mapBiprod C D).symm

private lemma constructiblePerverseProperty_base [Fact p.Prime]
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    (t : TStructure (DerivedCategory (EtaleModPSheaf X p)))
    (ht : IsGabberPerverseTStructure X p t) :
    (constructiblePerverseProperty X p t).IsClosedUnderIsomorphisms ∧
      (constructiblePerverseProperty X p t).ContainsZero ∧
      (constructiblePerverseProperty X p t).IsClosedUnderSubobjects :=
  ⟨⟨fun e hA ↦ hA.of_iso (t.heart.ι.mapIso e)⟩,
    ⟨⟨0, t.heart_zero⟩, IsZero.of_full_of_faithful_of_isZero t.heart.ι _ (isZero_zero _),
      isBoundedConstructibleEtaleModP_zero X p⟩,
    ⟨fun f _ hB ↦ ht.isBoundedConstructible_subquotient hB (IsSubquotient.of_mono f)⟩⟩

/-- Under a Gabber perverse `t`-structure `t`, `ConstructiblePerverseHeart X p t` is abelian. -/
@[instance_reducible]
def abelianConstructiblePerverseHeart [Fact p.Prime] [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    (t : TStructure (DerivedCategory (EtaleModPSheaf X p)))
    (ht : IsGabberPerverseTStructure X p t) : Abelian (ConstructiblePerverseHeart X p t) := by
  let P := constructiblePerverseProperty X p t
  obtain ⟨_, _, _⟩ := constructiblePerverseProperty_base X p t ht
  have : P.IsClosedUnderQuotients :=
    ⟨fun f _ hA ↦ ht.isBoundedConstructible_subquotient hA (IsSubquotient.of_epi f)⟩
  have : P.IsClosedUnderBinaryProducts := ⟨by
    rintro Z ⟨c⟩; let L := c.diag.obj ⟨WalkingPair.left⟩; let R := c.diag.obj ⟨WalkingPair.right⟩
    have : PreservesBinaryBiproduct L R t.heart.ι := preservesBinaryBiproduct_of_additive _ L R
    have e : Z ≅ L ⊞ R := IsLimit.conePointUniqueUpToIso
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair c.diag) _).2 c.isLimit)
      (BinaryBiproduct.isLimit L R)
    exact P.prop_of_iso e.symm ((IsBoundedConstructibleEtaleModP.biprod X p
      (c.prop_diag_obj ⟨WalkingPair.left⟩) (c.prop_diag_obj ⟨WalkingPair.right⟩)).of_iso
      (t.heart.ι.mapBiprod L R).symm)⟩
  have : P.IsClosedUnderFiniteProducts := .mk'; exact inferInstanceAs (Abelian P.FullSubcategory)

/-- Every object of `ConstructiblePerverseHeart X p t` is Artinian and Noetherian inside it. -/
theorem isArtinianNoetherianObject_constructiblePerverseHeart [Fact p.Prime]
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    (t : TStructure (DerivedCategory (EtaleModPSheaf X p)))
    (ht : IsGabberPerverseTStructure X p t) (A : ConstructiblePerverseHeart X p t) :
    IsArtinianNoetherianObject A := by
  let _ : Abelian (ConstructiblePerverseHeart X p t) := abelianConstructiblePerverseHeart X p t ht
  let P := constructiblePerverseProperty X p t
  obtain ⟨_, _, _⟩ := constructiblePerverseProperty_base X p t ht
  have : P.IsClosedUnderKernels := inferInstance
  have : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let toSub : Subobject A → Subobject A.obj :=
    Subobject.lift (fun _ f _ ↦ Subobject.mk (P.ι.map f)) fun _ _ _ _ _ _ i h ↦
      Subobject.mk_eq_mk_of_comm _ _ (P.ι.mapIso i)
        (by dsimp only [Functor.mapIso_hom]; rw [← P.ι.map_comp, h])
  have hrel : ∀ {a b : Subobject A}, toSub a ≤ toSub b ↔ a ≤ b := fun {a b} ↦
    Subobject.ind₂ (fun U V ↦ toSub U ≤ toSub V ↔ U ≤ V) (fun _ _ f g _ _ ↦ by
      dsimp only [toSub, Subobject.lift_mk]
      refine ⟨fun h ↦ Subobject.mk_le_mk_of_comm
          (P.fullyFaithfulι.preimage (Subobject.ofMkLEMk _ _ h)) (P.fullyFaithfulι.map_injective
            (by rw [P.ι.map_comp, P.fullyFaithfulι.map_preimage]; exact Subobject.ofMkLEMk_comp h)),
        fun h ↦ Subobject.mk_le_mk_of_comm (P.ι.map (Subobject.ofMkLEMk _ _ h))
          (by rw [← P.ι.map_comp, Subobject.ofMkLEMk_comp h])⟩) a b
  let emb : Subobject A ↪o Subobject A.obj :=
    ⟨⟨toSub, fun _ _ h ↦ le_antisymm (hrel.1 h.le) (hrel.1 h.ge)⟩, hrel⟩
  obtain ⟨hA, hN⟩ := ht.isArtinianNoetherian_of_isBoundedConstructible A.property
  exact ⟨@OrderEmbedding.wellFoundedLT _ _ _ _ hA emb,
    @OrderEmbedding.wellFoundedLT _ _ _ _ hN emb.dual⟩

/-- Transfer the abelian structure from `(ConstructiblePerverseHeart X p t)ᵒᵖ` to `LFGUModCat`. -/
@[instance_reducible]
def abelianLFGUOfAntiEquiv [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    (t : TStructure (DerivedCategory (EtaleModPSheaf X p)))
    (ht : IsGabberPerverseTStructure X p t)
    (E : (ConstructiblePerverseHeart X p t)ᵒᵖ ≌ LFGUModCat X p hX) :
    Abelian (LFGUModCat X p hX) := by
  let _ : Abelian (ConstructiblePerverseHeart X p t) := abelianConstructiblePerverseHeart X p t ht
  have hfp : HasFiniteProducts (ConstructiblePerverseHeart X p t)ᵒᵖ := inferInstance
  have : HasFiniteProducts (LFGUModCat X p hX) :=
    ⟨fun n ↦ let _ := hfp.out n; Adjunction.hasLimitsOfShape_of_equivalence E.inverse⟩
  exact CategoryTheory.abelianOfEquivalence E.inverse

/-- Object property `D^b_lfgu(𝒪_{F,X}) ⊂ D^b(Mod(𝒪_{F,X}))` of bounded complexes with lfgu
cohomology sheaves. -/
@[expose] def boundedDerivedLFGUProperty [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    [HasDerivedCategory.{w} (FModuleCat X p hX)] :
    ObjectProperty (DerivedCategory (FModuleCat X p hX)) :=
  fun C ↦ (∃ a b : ℤ, C.IsGE a ∧ C.IsLE b) ∧
    ∀ i : ℤ, IsLocallyFinitelyGeneratedUnit
      ((DerivedCategory.homologyFunctor (FModuleCat X p hX) i).obj C)

/-- Full subcategory `D^b_lfgu(𝒪_{F,X}) ⊂ D^b(Mod(𝒪_{F,X}))` of bounded lfgu complexes. -/
abbrev BoundedDerivedLFGU [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    [HasDerivedCategory.{w} (FModuleCat X p hX)] :=
  (boundedDerivedLFGUProperty X p hX).FullSubcategory

/-- Any lfgu `𝒪_{F,X}`-module placed in degree `0` lies in `boundedDerivedLFGUProperty`. -/
theorem singleFunctor_mem_boundedDerivedLFGU [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    [HasDerivedCategory.{w} (FModuleCat X p hX)] (M : LFGUModCat X p hX) :
    boundedDerivedLFGUProperty X p hX
      ((DerivedCategory.singleFunctor (FModuleCat X p hX) 0).obj M.obj) := by
  refine ⟨⟨0, 0, inferInstance, inferInstance⟩, fun i ↦ ?_⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · exact isLocallyFinitelyGeneratedUnit_of_isZero
      ((DerivedCategory.isGE_iff _ 0).1 inferInstance i hi)
  · exact M.property.of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (FModuleCat X p hX) 0).app M.obj).symm
  · exact isLocallyFinitelyGeneratedUnit_of_isZero
      ((DerivedCategory.isLE_iff _ 0).1 inferInstance i hi)

/-- `boundedDerivedLFGUProperty` is closed under cohomological shifts `C⟦n⟧`. -/
theorem boundedDerivedLFGUProperty_shift [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
    [HasDerivedCategory.{w} (FModuleCat X p hX)] {C : DerivedCategory (FModuleCat X p hX)}
    (hC : boundedDerivedLFGUProperty X p hX C) (n : ℤ) :
    boundedDerivedLFGUProperty X p hX (C⟦n⟧) := by
  obtain ⟨⟨a, b, _, _⟩, hH⟩ := hC
  let ts := DerivedCategory.TStructure.t (C := FModuleCat X p hX)
  exact ⟨⟨a - n, b - n, (ts.isGE_shift_iff C a n (a - n)).2 inferInstance,
    (ts.isLE_shift_iff C b n (b - n)).2 inferInstance⟩, fun i ↦
      (hH (n + i)).of_iso
        (((DerivedCategory.homologyFunctor _ 0).shiftIso n i (n + i) rfl).app C).symm⟩
end ConstructiblePerverseCategory
end AlgebraicGeometry.Scheme

/-! ### 4. `AlgebraicGeometry` Namespace Setup -/
namespace AlgebraicGeometry
open CategoryTheory Limits Opposite Scheme TauCeti.AlgebraicGeometry Triangulated

/-! ### 5. `t`-Structure Context Variables -/
section EmertonKisinCorollaries
variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
  [IsSeparated (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]
section WithTStructure
variable [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
  (t : TStructure (DerivedCategory (EtaleModPSheaf X p)))
end WithTStructure
end EmertonKisinCorollaries
end AlgebraicGeometry

/-! ### 6. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/
namespace Module
section FieldFrobeniusWitnesses
open TauCeti
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] (hk : (p : k) = 0)
/-- **Base Case (under standard Lean axioms) 1**: the Frobenius-fixed `ZMod p`-submodule of `(k, a ↦
a ^ p)` equals `range (Algebra.linearMap (ZMod p) k)`. -/
theorem frobeniusFixedSubmodule_powRingHom_eq_range [Algebra (ZMod p) k] :
    frobeniusFixedSubmodule (powRingHom k p hk).toSemilinearMap =
      LinearMap.range (Algebra.linearMap (ZMod p) k) := by
  classical
  let f : Polynomial k := Polynomial.X ^ p - Polynomial.X
  have hdeg : f.natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (show (Polynomial.X : Polynomial k).natDegree < (Polynomial.X ^ p : Polynomial k).natDegree by
        simp [(Fact.out : p.Prime).one_lt]), Polynomial.natDegree_X_pow]
  have hfne : f ≠ 0 := fun h0 ↦
    (Fact.out : p.Prime).ne_zero (by rw [h0, Polynomial.natDegree_zero] at hdeg; exact hdeg.symm)
  have hEq : Finset.univ.image (algebraMap (ZMod p) k) = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le (fun a ha ↦ by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne, Polynomial.IsRoot.def]
      simp [f, ← map_pow, ZMod.pow_card]) <| by
        rw [Finset.card_image_of_injective _ (RingHom.injective (algebraMap (ZMod p) k)),
          Finset.card_univ, ZMod.card p]
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hdeg.le)
  ext a; rw [mem_frobeniusFixedSubmodule_iff, LinearMap.mem_range,
    show (powRingHom k p hk).toSemilinearMap a = a ^ p from powRingHom_apply hk a]
  simp only [Algebra.linearMap_apply]
  refine ⟨fun ha ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [← hc, ← map_pow, ZMod.pow_card]⟩
  have hmem : a ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne, Polynomial.IsRoot.def]; simp [f, ha]
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (hEq.symm ▸ hmem); exact ⟨c, hc⟩

/-- Explicit `ZMod p`-linear isomorphism between Frobenius-fixed points and `ZMod p`. -/
def frobeniusFixedSubmodulePowRingHomLinearEquiv [Algebra (ZMod p) k] :
    frobeniusFixedSubmodule (powRingHom k p hk).toSemilinearMap ≃ₗ[ZMod p] ZMod p :=
  (LinearEquiv.ofEq _ _ (frobeniusFixedSubmodule_powRingHom_eq_range k p hk)).trans
    (LinearEquiv.ofInjective (Algebra.linearMap (ZMod p) k)
      (RingHom.injective (algebraMap (ZMod p) k))).symm

/-- The Frobenius-fixed `ZMod p`-vector space of `(k, a ↦ a ^ p)` has `finrank = 1`. -/
theorem finrank_frobeniusFixedSubmodule_powRingHom [Algebra (ZMod p) k] :
    Module.finrank (ZMod p) (frobeniusFixedSubmodule (powRingHom k p hk).toSemilinearMap) = 1 := by
  rw [(frobeniusFixedSubmodulePowRingHomLinearEquiv k p hk).finrank_eq, Module.finrank_self]

/-- **Sharpness (under standard Lean axioms) Counterexample 1 (ring level)**: the zero Frobenius
endomorphism on a field `k` of char `p` fails `IsUnitFrobeniusEnd`. -/
theorem not_isUnitFrobeniusEnd_zero_field :
    ¬ IsUnitFrobeniusEnd (0 : k →ₛₗ[powRingHom k p hk] k) := fun hu ↦ by
  obtain ⟨g, hg, _⟩ := hu k (powRingHom k p hk).toSemilinearMap
  have h1 := hg (1 : k); simp [one_pow] at h1

/-- The zero Frobenius endomorphism on `k` has trivial fixed-point space of `finrank = 0`. -/
theorem finrank_frobeniusFixedSubmodule_zero_field [Algebra (ZMod p) k] :
    frobeniusFixedSubmodule (0 : k →ₛₗ[powRingHom k p hk] k) = ⊥ ∧
      Module.finrank (ZMod p) (frobeniusFixedSubmodule (0 : k →ₛₗ[powRingHom k p hk] k)) = 0 := by
  have hbot : frobeniusFixedSubmodule (0 : k →ₛₗ[powRingHom k p hk] k) = ⊥ := by
    ext a; simp [eq_comm]
  exact ⟨hbot, by rw [hbot, finrank_bot]⟩
end FieldFrobeniusWitnesses
end Module
namespace AlgebraicGeometry.Scheme
open CategoryTheory Limits MonoidalCategory ZeroObject
/-- **Base Case (under standard Lean axioms) 2 (scheme level)**: on `Spec (.of k)` for a perfect
field `k` of characteristic `p`, `Spec (.of k)` is perfect and `structureSheafFModule` is lfgu. -/
theorem structureSheafFModule_spec_field_witness (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] :
    let hS : (p : Γ(Spec (.of k), ⊤)) = 0 := by
      rw [← map_natCast (ΓSpecIso (.of k)).inv.hom p, CharP.cast_eq_zero k p, map_zero]
    IsPerfect (Spec (.of k)) p ∧ IsUnitFModule (structureSheafFModule (Spec (.of k)) p hS) ∧
      IsLocallyFinitelyGeneratedUnit (structureSheafFModule (Spec (.of k)) p hS) :=
  ⟨(isPerfect_Spec_iff (p := p) k).2 ⟨CharP.cast_eq_zero k p, inferInstance⟩,
    isUnitFModule_structureSheafFModule (Spec (.of k)) p _,
    isLocallyFinitelyGeneratedUnit_structureSheafFModule (Spec (.of k)) p _⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 1 (scheme level)**: `𝒪_{Spec k}` with
  the
zero Frobenius map fails both `IsUnitFModule` and `IsLocallyFinitelyGeneratedUnit`. -/
theorem not_isUnitFModule_zero_structureSheaf (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    let hS : (p : Γ(Spec (.of k), ⊤)) = 0 := by
      rw [← map_natCast (ΓSpecIso (.of k)).inv.hom p, CharP.cast_eq_zero k p, map_zero]
    let M₀ : FModuleCat (Spec (.of k)) p hS := ⟨𝟙_ (Spec (.of k)).Modules, 0⟩
    ¬ IsUnitFModule M₀ ∧ ¬ IsLocallyFinitelyGeneratedUnit M₀ := by
  intro hS M₀; have hnot : ¬ IsUnitFModule M₀ := fun ⟨_, hiso⟩ ↦ by
    have hinv : (0 : 𝟙_ (Spec (.of k)).Modules ⟶ 𝟙_ (Spec (.of k)).Modules) = 𝟙 _ := by
      rw [← IsIso.inv_hom_id M₀.str]; exact (Limits.comp_zero (f := inv M₀.str)).symm
    have h10 : (0 : Γ(Spec (.of k), ⊤)) = (1 : Γ(Spec (.of k), ⊤)) :=
      congrArg (fun f : 𝟙_ (Spec (.of k)).Modules ⟶ _ ↦
        f.val.app (Opposite.op ⊤) (1 : Γ(Spec (.of k), ⊤))) hinv
    have := congrArg (ΓSpecIso (.of k)).hom h10; simp at this
  exact ⟨hnot, fun h ↦ hnot h.1⟩

/-- **Base Case (under standard Lean axioms) 2b (simple local system)**: on any nonempty
  preconnected
scheme `X`, the rank-1 constant étale `ZMod p`-sheaf is `Simple` in `LocalSystemEtaleModPCat X p`.
-/
theorem simple_constantSheaf_zmod_localSystem (X : Scheme.{u}) [Nonempty X] [PreconnectedSpace X]
    (p : ℕ) [Fact p.Prime] :
    let L₀ : EtaleModPSheaf X p :=
      (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj
        (ModuleCat.of (ZMod p) (ULift.{u} (ZMod p)))
    have hL₀ : IsLocalSystemEtaleModP L₀ :=
      (show IsFiniteConstantEtaleModPSheaf L₀ from ⟨_,
        have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; inferInstance,
        ⟨Iso.refl _⟩⟩).isLocalSystem
    Simple (⟨L₀, hL₀⟩ : LocalSystemEtaleModPCat X p) := by
  intro L₀ hL₀; let A := ModuleCat.{u} (ZMod p)
  let gp : ∀ s : X, Spec (.of (SeparableClosure (X.residueField s))) ⟶ X := fun s ↦
    (SpecToEquivOfField (SeparableClosure (X.residueField s)) _).2
      ⟨s, CommRingCat.ofHom (algebraMap (X.residueField s) _)⟩
  have hgp : ∀ s : X, gp s default = s := fun s ↦ by simp [gp]
  rw [simple_localSystemEtaleModPCat_iff]
  refine ⟨fun h0 ↦ ?_, fun L' m hL' _ ↦ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hz : IsZero (ModuleCat.of (ZMod p) (ULift.{u} (ZMod p))) :=
      (((pointSmallEtale (gp x₀)).sheafFiber.map_isZero h0).of_iso
        ((stalkConstantSheafIso (gp x₀) p).app _).symm)
    have hsub : Subsingleton (ULift.{u} (ZMod p)) := ModuleCat.isZero_iff_subsingleton.1 hz
    exact one_ne_zero (congrArg ULift.down (hsub.elim (ULift.up (1 : ZMod p)) (ULift.up 0)))
  · let S : Set X := { s : X | IsZero ((pointSmallEtale (gp s)).sheafFiber.obj L') }
    have hloc : ∀ s : X, ∃ (U : Scheme.{u}) (u : U ⟶ X), Etale u ∧ s ∈ Set.range u ∧
        ∀ s' ∈ Set.range u, s' ∈ S ↔ s ∈ S := fun s ↦ by
      obtain ⟨U, u, hu, ⟨y, hy⟩, M, _, ⟨e⟩⟩ := hL' s; have : Etale u := hu
      have hstalk : ∀ (s' : X) (y' : U), u y' = s' →
          Nonempty ((pointSmallEtale (gp s')).sheafFiber.obj L' ≅ M) := fun s' y' hy' ↦ by
        obtain ⟨l, hl, _⟩ :=
          exists_fac_of_etale_of_isSepClosed u (gp s') y' (hy'.trans (hgp s').symm)
        exact ⟨eqToIso (by rw [hl]) ≪≫ (u.smallEtalePullbackStalkObjIso l L').symm ≪≫
          (pointSmallEtale l).sheafFiber.mapIso e ≪≫ (stalkConstantSheafIso l p).app M⟩
      obtain ⟨e₀⟩ := hstalk s y hy
      refine ⟨U, u, hu, ⟨y, hy⟩, fun s' ⟨y', hy'⟩ ↦ ?_⟩
      obtain ⟨e₁⟩ := hstalk s' y' hy'
      exact ⟨fun h ↦ h.of_iso (e₀ ≪≫ e₁.symm), fun h ↦ h.of_iso (e₁ ≪≫ e₀.symm)⟩
    have hclopen : IsClopen S := ⟨isOpen_compl_iff.1 <| isOpen_iff_forall_mem_open.2 fun s hs ↦ by
      obtain ⟨U, u, hu, hsU, hiff⟩ := hloc s; have : Etale u := hu
      exact ⟨Set.range u, fun s' h' hm ↦ hs ((hiff s' h').1 hm), u.isOpenMap.isOpen_range, hsU⟩,
      isOpen_iff_forall_mem_open.2 fun s hs ↦ by
        obtain ⟨U, u, hu, hsU, hiff⟩ := hloc s; have : Etale u := hu
        exact ⟨Set.range u, fun s' hs' ↦ (hiff s' hs').2 hs, u.isOpenMap.isOpen_range, hsU⟩⟩
    have := hasSheafCompose_smallEtaleTopology X (CategoryTheory.forget A)
    have hjri := (isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms A
    rcases isClopen_iff.1 hclopen with hEmpty | hUniv
    · right
      have : ∀ Φ : (ObjectProperty.ofObj fun s : X ↦ pointSmallEtale (gp s)).FullSubcategory,
          IsIso (Φ.obj.sheafFiber.map m) := fun Φ ↦ by
        obtain ⟨s, hs⟩ := (ObjectProperty.ofObj_iff _ Φ.obj).mp Φ.property; rw [← hs]
        let V : A := (pointSmallEtale (gp s)).sheafFiber.obj L'
        have hns : ¬ IsZero V := fun hz ↦ Set.notMem_empty s (hEmpty ▸ hz)
        have : Nontrivial V :=
          not_subsingleton_iff_nontrivial.1 fun h ↦ hns (ModuleCat.isZero_iff_subsingleton.2 h)
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        let eL := (stalkConstantSheafIso (gp s) p).app (ModuleCat.of (ZMod p) (ULift.{u} (ZMod p)))
        let φ : V ⟶ ModuleCat.of (ZMod p) (ULift.{u} (ZMod p)) :=
          (pointSmallEtale (gp s)).sheafFiber.map m ≫ eL.hom
        have hinj : Function.Injective φ := (ModuleCat.mono_iff_injective φ).1 (mono_comp _ _)
        have hne : (φ v).down ≠ 0 := fun h0 ↦
          hv (hinj (ULift.ext (by rw [map_zero]; exact h0)))
        have hsurj : Function.Surjective φ := fun w ↦
          ⟨(w.down * (φ v).down⁻¹) • v, ULift.ext <| by
            rw [map_smul]; change (w.down * (φ v).down⁻¹) * (φ v).down = w.down
            rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]⟩
        have : IsIso ((CategoryTheory.forget A).map φ) :=
          (isIso_iff_bijective _).2 ⟨hinj, hsurj⟩
        have : IsIso φ := isIso_of_reflects_iso φ (CategoryTheory.forget A)
        exact IsIso.of_isIso_comp_right _ eL.hom
      exact hjri.isIso m
    · left
      have : ∀ Φ : (ObjectProperty.ofObj fun s : X ↦ pointSmallEtale (gp s)).FullSubcategory,
          IsIso (Φ.obj.sheafFiber.map (0 : L' ⟶ (0 : EtaleModPSheaf X p))) := fun Φ ↦ by
        obtain ⟨s, hs⟩ := (ObjectProperty.ofObj_iff _ Φ.obj).mp Φ.property; rw [← hs]
        have hz : IsZero ((pointSmallEtale (gp s)).sheafFiber.obj L') := by
          change s ∈ S; rw [hUniv]; trivial
        have hz0 : IsZero ((pointSmallEtale (gp s)).sheafFiber.obj (0 : EtaleModPSheaf X p)) :=
          (pointSmallEtale (gp s)).sheafFiber.map_isZero (isZero_zero _)
        rw [show (pointSmallEtale (gp s)).sheafFiber.map (0 : L' ⟶ 0) = (hz.iso hz0).hom from
          hz.eq_of_src _ _]; infer_instance
      have : IsIso (0 : L' ⟶ (0 : EtaleModPSheaf X p)) := hjri.isIso (0 : L' ⟶ 0)
      exact (IsZero.of_iso (isZero_zero _) (asIso (0 : L' ⟶ 0))).eq_of_src m 0
end AlgebraicGeometry.Scheme
namespace CategoryTheory
open Limits Opposite
/-- Object property and full subcategory of finite-dimensional `ZMod p`-vector spaces. -/
@[expose] def finDimZModProperty (p : ℕ) : ObjectProperty (ModuleCat.{u} (ZMod p)) :=
  fun M ↦ Module.Finite (ZMod p) M

/-- Full subcategory of finite-dimensional `ZMod p`-vector spaces. -/
abbrev FinDimZModCat (p : ℕ) := (finDimZModProperty.{u} p).FullSubcategory

/-- **Base Case (under standard Lean axioms) 3**: linear duality `V ↦ (V →ₗ[ZMod p] ZMod p)` defines
an explicit contravariant equivalence `(FinDimZModCat.{u} p)ᵒᵖ ≌ FinDimZModCat.{u} p`. -/
def finDimZModDualEquiv (p : ℕ) [Fact p.Prime] :
    (FinDimZModCat.{u} p)ᵒᵖ ≌ FinDimZModCat.{u} p :=
  let dualFun : (FinDimZModCat.{u} p)ᵒᵖ ⥤ FinDimZModCat.{u} p :=
    { obj := fun V ↦ have : Module.Finite (ZMod p) V.unop.obj := V.unop.property
        ⟨ModuleCat.of (ZMod p) (Module.Dual (ZMod p) V.unop.obj),
          show Module.Finite (ZMod p) (Module.Dual (ZMod p) V.unop.obj) from inferInstance⟩
      map := fun f ↦ ObjectProperty.homMk (ModuleCat.ofHom f.unop.hom.hom.dualMap)
      map_id := fun _ ↦ ObjectProperty.hom_ext _ (by ext; rfl)
      map_comp := fun _ _ ↦ ObjectProperty.hom_ext _ (by ext; rfl) }
  let evalIso : ∀ (V : FinDimZModCat.{u} p), V ≅ dualFun.obj (op (dualFun.obj (op V))) := fun V ↦
    have : Module.Finite (ZMod p) V.obj := V.property
    ObjectProperty.isoMk _ (Module.evalEquiv (ZMod p) V.obj).toModuleIso
  { functor := dualFun, inverse := dualFun.rightOp
    unitIso := (NatIso.ofComponents (fun V ↦ (evalIso V.unop).op) fun _ ↦ Quiver.Hom.unop_inj <|
      ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
        LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl).symm
    counitIso := (NatIso.ofComponents evalIso fun _ ↦ ObjectProperty.hom_ext _ <|
      ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl).symm
    functor_unitIso_comp := fun X ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
      LinearMap.ext fun φ ↦ by
        have : Module.Finite (ZMod p) X.unop.obj := X.unop.property
        have : Module.Finite (ZMod p) (Module.Dual (ZMod p) X.unop.obj) := inferInstance
        refine (Module.evalEquiv (ZMod p) (Module.Dual (ZMod p) X.unop.obj)).symm_apply_eq.2 ?_
        ext ψ; exact congrArg (fun f : Module.Dual (ZMod p) (Module.Dual (ZMod p) X.unop.obj) ↦
          f φ) ((Module.evalEquiv (ZMod p) X.unop.obj).apply_symm_apply ψ) }

/-- Explicit quotient–submodule order isomorphism for finite-dimensional `ZMod p`-vector spaces. -/
def finDimZModQuotientSubmoduleDuality (p : ℕ) [Fact p.Prime] (V : FinDimZModCat.{u} p) :
    Subobject (Opposite.op V) ≃o
      Subobject ((finDimZModDualEquiv.{u} p).functor.obj (Opposite.op V)) :=
  quotientSubobjectOrderIsoOfAntiEquiv (finDimZModDualEquiv.{u} p) V
namespace Triangulated.TStructure
/-- **Sharpness (under standard Lean axioms) Counterexample 2 (relative-dimension shift is sharp)**:
in
`DerivedCategory (ModuleCat.{0} (ZMod p))`, `(ZMod p)[0]` lies in the canonical heart while
`(ZMod p)[0]⟦1⟧` leaves the heart. -/
theorem derivedCategory_zmod_shift_one_leaves_heart (p : ℕ) [Fact p.Prime] :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} (ZMod p)) := HasDerivedCategory.standard _
    let t : TStructure (DerivedCategory (ModuleCat.{0} (ZMod p))) := DerivedCategory.TStructure.t
    let F₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod p)) 0).obj
      (ModuleCat.of (ZMod p) (ZMod p))
    t.heart F₀ ∧ ¬ t.heart (F₀⟦(1 : ℤ)⟧) := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} (ZMod p)) := HasDerivedCategory.standard _
  exact ⟨derivedCategory_singleFunctor_zero_self_mem_heart (ZMod p),
    derivedCategory_singleFunctor_zero_self_shift_one_not_mem_heart (ZMod p)⟩
end Triangulated.TStructure
end CategoryTheory
