module

public import PaperLib.RepresentationTheory.Quiver.EuclideanRegularClosure

import PaperLib.RepresentationTheory.Quiver.StandardResolution
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import TauCeti.RepresentationTheory.Quiver.EulerForm

/-!
# Regular Simple Modules over Euclidean Path Algebras and AR Translation

For a finite-dimensional algebra `Λ` (and specifically `pathAlgebra k Q` over a finite Euclidean
quiver `Q`), this module develops regular simple modules (`isRegularSimple`) in `regularClass k Λ`
and their behavior under Auslander–Reiten translation:

1. **Regular simple modules (`isRegularSimple`)**:
   Simple objects of `regularClass k Λ`, existence of regular simple subobjects and quotients in
   every nonzero regular module (`exists_isRegularSimple_mono_of_regularClass`,
   `exists_isRegularSimple_epi_of_regularClass`), and Schur's lemma
   (`isIso_of_ne_zero_of_isRegularSimple`, `subsingleton_hom_of_isRegularSimple_of_not_iso`,
   `finrank_hom_isRegularSimple_eq_one_of_iso`).
2. **Hereditary Auslander–Reiten shift on regular simples**:
   Vanishing of `Ext²` (`subsingleton_ext_add_two_moduleCat`), closure of `isRegularIndec` under
   `τ⁻¹` (`isRegularIndec_arInvTransObj`), invariance of `isRegularSimple` under both `τ` and `τ⁻¹`
   (`isRegularSimple_arTransObj`, `isRegularSimple_arInvTransObj`), exact `Ext¹`-classification
   (`subsingleton_ext_one_isRegularSimple_of_not_iso`, `finrank_ext_one_isRegularSimple_eq_one`),
   and the module Euler-form identity
   (`eulerForm_intDimVector_eq_finrank_hom_sub_finrank_ext_one`).

## Main definitions

* `PaperLib.RepresentationTheory.Quiver.isRegularSimple`.

## Main results

* `PaperLib.RepresentationTheory.Quiver.exists_isRegularSimple_mono_of_regularClass`,
  `PaperLib.RepresentationTheory.Quiver.exists_isRegularSimple_epi_of_regularClass`,
  `PaperLib.RepresentationTheory.Quiver.isIso_of_ne_zero_of_isRegularSimple`,
  `PaperLib.RepresentationTheory.Quiver.isRegularSimple_arTransObj`,
  `PaperLib.RepresentationTheory.Quiver.isRegularSimple_arInvTransObj`,
  `PaperLib.RepresentationTheory.Quiver.finrank_ext_one_isRegularSimple_eq_one`.

## References

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.1 and §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XI–XII.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open _root_.RepresentationTheory.Quiver
open PaperLib.CategoryTheory.ObjectProperty
  (addClosure le_addClosure addClosure_iff biproduct_mem_addClosure)
open Function (iterate_succ_apply iterate_succ_apply' iterate_zero_apply)
open scoped BigOperators ZeroObject ModuleCat

namespace PaperLib.RepresentationTheory.Quiver

universe u v w

local instance instFinDimFullSubObjRegSimple {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k Λ _).mp M.2

local instance instClosedUnderFiniteProductsFinDimRegSimple (k Λ : Type u) [Field k] [Ring Λ]
    [Algebra k Λ] : (ModuleCat.finDimProp k Λ).IsClosedUnderFiniteProducts := .mk'

local instance instIsKrullSchmidtFinDimPropRegSimple {k Λ : Type u} [Field k] [Ring Λ]
    [Algebra k Λ] : TauCeti.IsKrullSchmidt (ModuleCat.finDimProp k Λ).FullSubcategory := by
  refine (ModuleCat.finDimProp k Λ).isKrullSchmidt_fullSubcategory_of_exists_iso_biproduct
    fun X hX ↦ ?_
  have : FiniteDimensional k X := (ModuleCat.finDimProp_iff k Λ X).mp hX
  have : IsArtinian Λ X := isArtinian_of_tower k inferInstance
  obtain ⟨n, P, hP, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct X
  refine ⟨n, P, fun i ↦ (TauCeti.indecomposable_iff_isLocalRing_end (P i) ?_).mp (hP i), ⟨e⟩⟩
  have : FiniteDimensional k (P i) := (ModuleCat.finDimProp_iff k Λ (P i)).mp
    ((ModuleCat.finDimProp k Λ).prop_of_retract
      ⟨biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i, by simp⟩ hX)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩

/-! ### 1. Regular Simples, Subobjects, Quotients, and Schur's Lemma -/

section RegularSimples

private abbrev fmHom {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} (f : M.obj ⟶ N.obj) : M ⟶ N :=
  (ModuleCat.finDimProp k Λ).homMk f

private lemma fm_ext {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  (ModuleCat.finDimProp k Λ).hom_ext h

private lemma finMod_isZero_iff {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : IsZero M ↔ IsZero M.obj :=
  (IsZero.iff_id_eq_zero M).trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero M.obj).mpr (congrArg (·.hom) h),
     fun h ↦ fm_ext ((IsZero.iff_id_eq_zero M.obj).mp h)⟩

private lemma finMod_indec_iff {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    Indecomposable M ↔ Indecomposable M.obj := by
  simp only [indecomposable_iff_idempotent_eq_zero_or_id, finMod_isZero_iff]
  exact and_congr_right fun _ ↦ ⟨fun h e he ↦ (h (fmHom e) (fm_ext he)).imp
    (congrArg InducedCategory.Hom.hom) (congrArg InducedCategory.Hom.hom),
    fun h e he ↦ (h e.hom (congrArg (·.hom) he)).imp fm_ext fm_ext⟩

private noncomputable def mkFinMod (k : Type u) {Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : ModuleCat.{u} Λ) [FiniteDimensional k M] :
    (ModuleCat.finDimProp k Λ).FullSubcategory :=
  ⟨M, (ModuleCat.finDimProp_iff k Λ M).mpr ‹_›⟩

private noncomputable def fullSubMapIso {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {X Y : (ModuleCat.finDimProp k Λ).FullSubcategory} (e : X ≅ Y) : X.obj ≅ Y.obj :=
  (ModuleCat.finDimProp k Λ).ι.mapIso e

private noncomputable def fullSubIsZeroIso {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {X : (ModuleCat.finDimProp k Λ).FullSubcategory} (hX : IsZero X) : X.obj ≅ 0 :=
  ((ModuleCat.finDimProp k Λ).ι.map_isZero hX).isoZero

private noncomputable def biprodFinDimIso {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (X Y : (ModuleCat.finDimProp k Λ).FullSubcategory) : (X ⊞ Y).obj ≅ X.obj ⊞ Y.obj :=
  let _ : PreservesBinaryBiproducts (ModuleCat.finDimProp k Λ).ι :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  (ModuleCat.finDimProp k Λ).ι.mapBiprod X Y

private lemma indec_addClosure_reg {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {P₀ : ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory)}
    [P₀.IsClosedUnderIsomorphisms]
    (hInd : ∀ ⦃Z : (ModuleCat.finDimProp k Λ).FullSubcategory⦄, P₀ Z → Indecomposable Z)
    {X : (ModuleCat.finDimProp k Λ).FullSubcategory} (hiX : Indecomposable X)
    (hX : addClosure P₀ X) : P₀ X := by
  obtain ⟨n, A, hA, ⟨r⟩⟩ := (addClosure_iff P₀ X).mp hX
  let := (IsKrullSchmidt.indecomposable_iff_isLocalRing_end X).mp hiX
  let u (j : Fin n) := End.of (r.i ≫ biproduct.π A j ≫ biproduct.ι A j ≫ r.r)
  have h1 : (∑ j : Fin n, u j) = 1 := End.ext <| by
    let f : End X →+ (X ⟶ X) := ⟨⟨End.asHom, rfl⟩, fun _ _ ↦ rfl⟩
    have hu : (∑ j, u j).asHom = r.i ≫ (∑ j, biproduct.π A j ≫ biproduct.ι A j) ≫ r.r := by
      change f (∑ j, u j) = _; rw [map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [f, u]; simp only [Category.assoc]
    change (∑ j, u j).asHom = 𝟙 X
    rw [hu, biproduct.total, Category.id_comp, r.retract]
  obtain ⟨j, _, huj⟩ := IsLocalRing.exists_of_isUnit_sum (h1 ▸ isUnit_one)
  obtain ⟨v, hv⟩ := huj.exists_right_inv
  let p := v.asHom ≫ r.i ≫ biproduct.π A j
  let q := biproduct.ι A j ≫ r.r
  have hpq : p ≫ q = 𝟙 X := by simpa [p, q, u, Category.assoc] using congrArg End.asHom hv
  rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp (hInd (hA j))).2 (q ≫ p)
      (by simp [reassoc_of% hpq]) with hz | hid
  · exact absurd ((IsZero.iff_id_eq_zero X).mpr (by
      rw [← hpq, ← Category.id_comp (p ≫ q), hpq, ← hpq, Category.assoc p q (p ≫ q),
        ← Category.assoc q p q, hz, zero_comp, comp_zero])) hiX.1
  · exact P₀.prop_of_iso ⟨q, p, hid, hpq⟩ (hA j)

private lemma intDimVector_biproduct_eucl {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q]
    {n : ℕ} (A : Fin n → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    intDimVector.{u, v, w} k Q (⨁ A).obj =
      ∑ i : Fin n, intDimVector.{u, v, w} k Q (A i).obj := by
  induction n with
  | zero =>
    have hz : IsZero (⨁ A) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ i.elim0)
    rw [intDimVector_eq_of_iso.{u, v, w} (fullSubIsZeroIso hz), intDimVector_zero_eq.{u, v, w}]
    simp
  | succ n ih =>
    let A' : Fin n → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
      fun i ↦ A (Fin.castSucc i)
    let e : (⨁ A) ≅ (⨁ A') ⊞ A (Fin.last n) :=
      { hom := biproduct.desc (Fin.lastCases biprod.inr fun i ↦ biproduct.ι A' i ≫ biprod.inl)
        inv := biprod.desc (biproduct.desc fun i ↦ biproduct.ι A (Fin.castSucc i))
          (biproduct.ι A (Fin.last n))
        hom_inv_id := by
          apply biproduct.hom_ext'; intro j
          induction j using Fin.lastCases with | last => simp | cast i => simp [A']
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biproduct.hom_ext'; intro i; simp [A']
          · simp }
    have hobj : (⨁ A).obj ≅ (⨁ A').obj ⊞ (A (Fin.last n)).obj :=
      fullSubMapIso e ≪≫ biprodFinDimIso (⨁ A') (A (Fin.last n))
    rw [intDimVector_eq_of_iso.{u, v, w} hobj, intDimVector_biprod.{u, v, w}, ih A',
      Fin.sum_univ_castSucc]

private lemma fm_kernel_shortExact {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {X Y : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hX : regularClass k (pathAlgebra k Q) X) (hY : regularClass k (pathAlgebra k Q) Y)
    (f : X ⟶ Y) (hf_epi : Epi f.hom) :
    ∃ (K : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
      (ι : K ⟶ X) (hz : ι.hom ≫ f.hom = 0),
      regularClass k (pathAlgebra k Q) K ∧
      (ShortComplex.mk ι.hom f.hom hz).ShortExact := by
  have hmem : (ModuleCat.finDimProp k (pathAlgebra k Q)) (Limits.kernel f.hom) :=
    (ModuleCat.finDimProp_iff k _ _).mpr
      (FiniteDimensional.of_injective ((Limits.kernel.ι f.hom).hom.restrictScalars k)
        ((ModuleCat.mono_iff_injective (Limits.kernel.ι f.hom)).mp inferInstance))
  let K : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory := ⟨Limits.kernel f.hom, hmem⟩
  let ι : K ⟶ X := fmHom (Limits.kernel.ι f.hom)
  have hz : ι.hom ≫ f.hom = 0 := Limits.kernel.condition f.hom
  have hι_mono : Mono ι.hom := by change Mono (Limits.kernel.ι f.hom); infer_instance
  have hsc_mod : (ShortComplex.mk ι.hom f.hom hz).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_f_is_kernel _ (Limits.kernelIsKernel f.hom)) hι_mono hf_epi
  let sc_fm : ShortComplex (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    ShortComplex.mk ι f (fm_ext hz)
  have hsc_fm : sc_fm.ShortExact :=
    (ExactStructure.abelian_conflation sc_fm).mp
      ((TauCeti.ExactStructure.reflectsConflations_abelian_of_faithful
        (ModuleCat.finDimProp k (pathAlgebra k Q)).ι).reflects_conflation
        ((ExactStructure.abelian_conflation
          (sc_fm.map (ModuleCat.finDimProp k (pathAlgebra k Q)).ι)).mpr hsc_mod))
  have hK_reg : regularClass k (pathAlgebra k Q) K := by
    let kf : KernelFork f := KernelFork.ofι ι (fm_ext hz)
    have hkf : IsLimit kf := hsc_fm.fIsKernel
    exact (isClosedUnderKernels_regularClass.{u, v, w} k Q).kernels_le K
      (.of_isLimit f kf hkf ⟨hX, hY⟩)
  exact ⟨K, ι, hz, hK_reg, hsc_mod⟩

private lemma fm_cokernel_shortExact {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {X Y : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hX : regularClass k (pathAlgebra k Q) X) (hY : regularClass k (pathAlgebra k Q) Y)
    (f : X ⟶ Y) (hf_mono : Mono f.hom) :
    ∃ (C : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
      (π : Y ⟶ C) (hz : f.hom ≫ π.hom = 0),
      regularClass k (pathAlgebra k Q) C ∧
      (ShortComplex.mk f.hom π.hom hz).ShortExact := by
  have hmem : (ModuleCat.finDimProp k (pathAlgebra k Q)) (Limits.cokernel f.hom) :=
    (ModuleCat.finDimProp_iff k _ _).mpr
      (Module.Finite.of_surjective ((Limits.cokernel.π f.hom).hom.restrictScalars k)
        ((ModuleCat.epi_iff_surjective (Limits.cokernel.π f.hom)).mp inferInstance))
  let C : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    ⟨Limits.cokernel f.hom, hmem⟩
  let π : Y ⟶ C := fmHom (Limits.cokernel.π f.hom)
  have hz : f.hom ≫ π.hom = 0 := Limits.cokernel.condition f.hom
  have hπ_epi : Epi π.hom := by change Epi (Limits.cokernel.π f.hom); infer_instance
  have hsc_mod : (ShortComplex.mk f.hom π.hom hz).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel f.hom)) hf_mono hπ_epi
  let sc_fm : ShortComplex (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    ShortComplex.mk f π (fm_ext hz)
  have hsc_fm : sc_fm.ShortExact :=
    (ExactStructure.abelian_conflation sc_fm).mp
      ((TauCeti.ExactStructure.reflectsConflations_abelian_of_faithful
        (ModuleCat.finDimProp k (pathAlgebra k Q)).ι).reflects_conflation
        ((ExactStructure.abelian_conflation
          (sc_fm.map (ModuleCat.finDimProp k (pathAlgebra k Q)).ι)).mpr hsc_mod))
  have hC_reg : regularClass k (pathAlgebra k Q) C := by
    let cf : CokernelCofork f := CokernelCofork.ofπ π (fm_ext hz)
    have hcf : IsColimit cf := hsc_fm.gIsCokernel
    exact (isClosedUnderCokernels_regularClass.{u, v, w} k Q).cokernels_le C
      (.of_isColimit f cf hcf ⟨hX, hY⟩)
  exact ⟨C, π, hz, hC_reg, hsc_mod⟩

private lemma fm_image_decomp_regular {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {X₁ X₂ : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hX₁ : regularClass k (pathAlgebra k Q) X₁) (hX₂ : regularClass k (pathAlgebra k Q) X₂)
    (f : X₁ ⟶ X₂) :
    ∃ (I : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
      (π : X₁ ⟶ I) (ι : I ⟶ X₂),
      Epi π.hom ∧ Mono ι.hom ∧ π ≫ ι = f ∧ regularClass k (pathAlgebra k Q) I := by
  let Λ := pathAlgebra k Q
  let im := LinearMap.range f.hom.hom
  let I_mod : ModuleCat.{max u v w} Λ := ModuleCat.of Λ im
  have : FiniteDimensional k I_mod :=
    FiniteDimensional.of_injective (im.subtype.restrictScalars k) Subtype.val_injective
  let I := mkFinMod k I_mod
  let π : X₁ ⟶ I := fmHom (ModuleCat.ofHom f.hom.hom.rangeRestrict)
  let ι : I ⟶ X₂ := fmHom (ModuleCat.ofHom im.subtype)
  have hπ_epi : Epi π.hom := (ModuleCat.epi_iff_surjective _).mpr f.hom.hom.surjective_rangeRestrict
  have hι_mono : Mono ι.hom := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  have hfac : π ≫ ι = f := fm_ext (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  have hI_reg : regularClass k Λ I := by
    rw [regularClass_iff_hom_orthogonal.{u, v, w}]
    refine ⟨fun P hP ↦ subsingleton_of_forall_eq 0 fun h ↦ fm_ext ((cancel_epi π.hom).mp
        ((congrArg (·.hom) ((subsingleton_hom_of_regularClass_of_preprojClass.{u, v, w}
          hX₁ hP).elim (π ≫ h) 0)).trans (by simp))),
      fun J hJ ↦ subsingleton_of_forall_eq 0 fun h ↦ fm_ext ((cancel_mono ι.hom).mp
        ((congrArg (·.hom) ((subsingleton_hom_of_preinjClass_of_regularClass.{u, v, w}
          hJ hX₂).elim (h ≫ ι) 0)).trans (by simp)))⟩
  exact ⟨I, π, ι, hπ_epi, hι_mono, hfac, hI_reg⟩

/-- A **regular simple** module over `Λ` is a nonzero object `S` of `regularClass k Λ` having no
proper nonzero subobjects in `regularClass k Λ`. -/
def isRegularSimple (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ] :
    ObjectProperty ((ModuleCat.finDimProp k Λ).FullSubcategory) :=
  fun S ↦ regularClass k Λ S ∧ ¬ IsZero S ∧
    ∀ ⦃Y : (ModuleCat.finDimProp k Λ).FullSubcategory⦄,
      regularClass k Λ Y → ∀ f : Y ⟶ S, Mono f.hom → IsZero Y ∨ IsIso f.hom

/-- Definitional unfolding of `isRegularSimple`. -/
theorem isRegularSimple_def {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    (S : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    isRegularSimple k Λ S = (regularClass k Λ S ∧ ¬ IsZero S ∧
      ∀ ⦃Y : (ModuleCat.finDimProp k Λ).FullSubcategory⦄,
        regularClass k Λ Y → ∀ f : Y ⟶ S, Mono f.hom → IsZero Y ∨ IsIso f.hom) := by
  rfl

/-- Logical characterization of `isRegularSimple`. -/
theorem isRegularSimple_iff {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]
    (S : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    isRegularSimple k Λ S ↔ regularClass k Λ S ∧ ¬ IsZero S ∧
      ∀ ⦃Y : (ModuleCat.finDimProp k Λ).FullSubcategory⦄,
        regularClass k Λ Y → ∀ f : Y ⟶ S, Mono f.hom → IsZero Y ∨ IsIso f.hom :=
  Iff.rfl

private abbrev regularClassMod := @regularClass

/-- Every regular simple module lies in `regularClass k Λ`. -/
theorem isRegularSimple.regularClass {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] {S : (ModuleCat.finDimProp k Λ).FullSubcategory}
    (hS : isRegularSimple k Λ S) :
    regularClass k Λ S :=
  hS.1

/-- Every regular simple module is nonzero. -/
theorem isRegularSimple.not_isZero {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] {S : (ModuleCat.finDimProp k Λ).FullSubcategory}
    (hS : isRegularSimple k Λ S) :
    ¬ IsZero S :=
  hS.2.1

/-- Regular simplicity is preserved by isomorphism. -/
theorem isRegularSimple.of_iso {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] {S₁ S₂ : (ModuleCat.finDimProp k Λ).FullSubcategory}
    (hS : isRegularSimple k Λ S₁) (e : S₁ ≅ S₂) :
    isRegularSimple k Λ S₂ := by
  refine ⟨(regularClassMod k Λ).prop_of_iso e hS.1,
    fun h0 ↦ hS.2.1 (h0.of_iso e), fun Y hY f hf ↦ ?_⟩
  have hmono : Mono (f ≫ e.inv).hom := by
    change Mono (f.hom ≫ e.inv.hom)
    have : IsIso e.inv.hom :=
      ⟨e.hom.hom, congrArg (·.hom) e.inv_hom_id, congrArg (·.hom) e.hom_inv_id⟩
    exact mono_comp _ _
  rcases hS.2.2 hY (f ≫ e.inv) hmono with hY0 | hiso
  · exact Or.inl hY0
  · right
    have heq : (f ≫ e.inv).hom ≫ e.hom.hom = f.hom :=
      congrArg (·.hom) (by simp : (f ≫ e.inv) ≫ e.hom = f)
    have : IsIso ((f ≫ e.inv).hom ≫ e.hom.hom) := by
      have : IsIso (f ≫ e.inv).hom := hiso
      have : IsIso e.hom.hom :=
        ⟨e.inv.hom, congrArg (·.hom) e.hom_inv_id, congrArg (·.hom) e.inv_hom_id⟩
      infer_instance
    rwa [heq] at this

/-- Every regular simple module is indecomposable. -/
theorem isRegularSimple.indecomposable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] {S : (ModuleCat.finDimProp k Λ).FullSubcategory}
    (hS : isRegularSimple k Λ S) :
    Indecomposable S := by
  refine ⟨hS.not_isZero, fun X Y e ↦ ?_⟩
  have hX : regularClassMod k Λ X :=
    (regularClassMod k Λ).prop_of_retract
      ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩ hS.1
  have hmonoX : Mono (biprod.inl ≫ e.inv : X ⟶ S).hom := by
    have : IsSplitMono (biprod.inl ≫ e.inv : X ⟶ S).hom :=
      ⟨⟨(e.hom ≫ biprod.fst : S ⟶ X).hom, congrArg InducedCategory.Hom.hom
        (by simp : (biprod.inl ≫ e.inv : X ⟶ S) ≫ (e.hom ≫ biprod.fst) = 𝟙 X)⟩⟩
    exact inferInstance
  rcases hS.2.2 hX (biprod.inl ≫ e.inv) hmonoX with hX0 | hiso
  · exact Or.inl hX0
  · right
    have : IsIso (biprod.inl ≫ e.inv : X ⟶ S) :=
      ⟨⟨fmHom (inv (biprod.inl ≫ e.inv : X ⟶ S).hom),
        fm_ext (IsIso.hom_inv_id _), fm_ext (IsIso.inv_hom_id _)⟩⟩
    have hz1 : (biprod.inl ≫ e.inv : X ⟶ S) ≫ (e.hom ≫ biprod.snd : S ⟶ Y) = 0 := by simp
    have hz2 : (e.hom ≫ biprod.snd : S ⟶ Y) = 0 := (cancel_epi (biprod.inl ≫ e.inv)).mp
      (hz1.trans comp_zero.symm)
    have hz3 : (biprod.snd : X ⊞ Y ⟶ Y) = 0 := by
      rw [← Category.id_comp biprod.snd, ← e.inv_hom_id, Category.assoc, hz2, comp_zero]
    rw [IsZero.iff_id_eq_zero, ← biprod.inr_snd, hz3, comp_zero]

/-- Every regular simple module lies in `isRegularIndec`. -/
theorem isRegularSimple.isRegularIndec {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] {S : (ModuleCat.finDimProp k Λ).FullSubcategory}
    (hS : isRegularSimple k Λ S) :
    isRegularIndec k Λ S :=
  indec_addClosure_reg (fun _ h ↦ ((isRegularIndec_iff k Λ _).mp h).1) hS.indecomposable hS.1

/-- Every nonzero module in `regularClass k (pathAlgebra k Q)` admits a regular simple
subobject. -/
theorem exists_isRegularSimple_mono_of_regularClass {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    ∀ (n : ℕ) (X : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory),
      totalDim.{u, v, w} k Q X.obj ≤ n → regularClass k (pathAlgebra k Q) X → ¬ IsZero X →
      ∃ S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory,
        isRegularSimple k (pathAlgebra k Q) S ∧ ∃ ι : S ⟶ X, Mono ι.hom := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro X hXn hX hnzX
  by_cases hS : isRegularSimple k (pathAlgebra k Q) X
  · exact ⟨X, hS, 𝟙 X, inferInstance⟩
  · have : ∃ (Y : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
        (f : Y ⟶ X), regularClass k (pathAlgebra k Q) Y ∧ ¬ IsZero Y ∧
          Mono f.hom ∧ ¬ IsIso f.hom := by
      by_contra hnone
      push Not at hnone
      apply hS
      refine ⟨hX, hnzX, fun Y hY f hf ↦ ?_⟩
      by_cases hY0 : IsZero Y
      · exact Or.inl hY0
      · exact Or.inr (hnone Y f hY hY0 hf)
    obtain ⟨Y, f, hY, hnzY, hf_mono, hf_niso⟩ := this
    obtain ⟨C, π, _, _, hsc⟩ := fm_cokernel_shortExact.{u, v, w} hY hX f hf_mono
    have hnzC : ¬ IsZero C := fun hC0 ↦ hf_niso <| by
      have hC0' : IsZero C.obj := (finMod_isZero_iff C).mp hC0
      have h1 : π.hom = 0 := hC0'.eq_of_tgt _ 0
      have : Epi f.hom := hsc.exact.epi_f_iff.mpr h1
      exact isIso_of_mono_of_epi f.hom
    have hCpos : 0 < totalDim.{u, v, w} k Q C.obj :=
      totalDim_pos_of_not_isZero.{u, v, w} C.obj ((finMod_isZero_iff C).not.mp hnzC)
    have htot := totalDim_shortExact.{u, v, w} hsc
    change totalDim.{u, v, w} k Q X.obj =
      totalDim.{u, v, w} k Q Y.obj + totalDim.{u, v, w} k Q C.obj at htot
    have hYlt : totalDim.{u, v, w} k Q Y.obj < n := by omega
    obtain ⟨S, hS', ι, hι_mono⟩ := ih _ hYlt Y (le_refl _) hY hnzY
    exact ⟨S, hS', ι ≫ f, mono_comp ι.hom f.hom⟩

/-- Every nonzero module in `regularClass k (pathAlgebra k Q)` admits a regular simple
quotient. -/
theorem exists_isRegularSimple_epi_of_regularClass {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    ∀ (n : ℕ) (X : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory),
      totalDim.{u, v, w} k Q X.obj ≤ n → regularClass k (pathAlgebra k Q) X → ¬ IsZero X →
      ∃ S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory,
        isRegularSimple k (pathAlgebra k Q) S ∧ ∃ π : X ⟶ S, Epi π.hom := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro X hXn hX hnzX
  by_cases hS : isRegularSimple k (pathAlgebra k Q) X
  · exact ⟨X, hS, 𝟙 X, inferInstance⟩
  · have : ∃ (Y : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
        (f : Y ⟶ X), regularClass k (pathAlgebra k Q) Y ∧ ¬ IsZero Y ∧
          Mono f.hom ∧ ¬ IsIso f.hom := by
      by_contra hnone
      push Not at hnone
      apply hS
      refine ⟨hX, hnzX, fun Y hY f hf ↦ ?_⟩
      by_cases hY0 : IsZero Y
      · exact Or.inl hY0
      · exact Or.inr (hnone Y f hY hY0 hf)
    obtain ⟨Y, f, hY, hnzY, hf_mono, hf_niso⟩ := this
    obtain ⟨C, π, _, hC, hsc⟩ := fm_cokernel_shortExact.{u, v, w} hY hX f hf_mono
    have hnzC : ¬ IsZero C := fun hC0 ↦ hf_niso <| by
      have hC0' : IsZero C.obj := (finMod_isZero_iff C).mp hC0
      have h1 : π.hom = 0 := hC0'.eq_of_tgt _ 0
      have : Epi f.hom := hsc.exact.epi_f_iff.mpr h1
      exact isIso_of_mono_of_epi f.hom
    have hYpos : 0 < totalDim.{u, v, w} k Q Y.obj :=
      totalDim_pos_of_not_isZero.{u, v, w} Y.obj ((finMod_isZero_iff Y).not.mp hnzY)
    have htot := totalDim_shortExact.{u, v, w} hsc
    change totalDim.{u, v, w} k Q X.obj =
      totalDim.{u, v, w} k Q Y.obj + totalDim.{u, v, w} k Q C.obj at htot
    have hClt : totalDim.{u, v, w} k Q C.obj < n := by omega
    obtain ⟨S, hS', q, hq_epi⟩ := ih _ hClt C (le_refl _) hC hnzC
    have : Epi π.hom := hsc.epi_g
    exact ⟨S, hS', π ≫ q, epi_comp π.hom q.hom⟩

/-- **Schur's lemma for regular simples**: any nonzero morphism `f : S₁ ⟶ S₂` between regular
simple modules is an isomorphism. -/
theorem isIso_of_ne_zero_of_isRegularSimple {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S₁ S₂ : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS₁ : isRegularSimple k (pathAlgebra k Q) S₁)
    (hS₂ : isRegularSimple k (pathAlgebra k Q) S₂) {f : S₁ ⟶ S₂} (hf : f ≠ 0) :
    IsIso f := by
  obtain ⟨I, π, ι, hπ_epi, hι_mono, hfac, hI_reg⟩ :=
    fm_image_decomp_regular.{u, v, w} hS₁.1 hS₂.1 f
  have hnzI : ¬ IsZero I := fun h0 ↦ hf <| by
    rw [← hfac]; exact fm_ext ((congrArg (π.hom ≫ ·) ((finMod_isZero_iff I).mp h0 |>.eq_of_src
      ι.hom 0)).trans Limits.comp_zero)
  have hiso_ι : IsIso ι.hom := (hS₂.2.2 hI_reg ι hι_mono).resolve_left hnzI
  obtain ⟨K, κ, hk_zero, hK_reg, hsc⟩ := fm_kernel_shortExact.{u, v, w} hS₁.1 hI_reg π hπ_epi
  have hκ_mono : Mono κ.hom := hsc.mono_f
  rcases hS₁.2.2 hK_reg κ hκ_mono with hK0 | hiso_κ
  · have hK0' : IsZero K.obj := (finMod_isZero_iff K).mp hK0
    have h1 : κ.hom = 0 := hK0'.eq_of_src _ 0
    have : Mono π.hom := hsc.exact.mono_g_iff.mpr h1
    have hiso_π : IsIso π.hom := isIso_of_mono_of_epi π.hom
    have hiso_f : IsIso f.hom := by
      rw [← hfac]; change IsIso (π.hom ≫ ι.hom); exact inferInstance
    exact ⟨⟨fmHom (inv f.hom), fm_ext (IsIso.hom_inv_id f.hom),
      fm_ext (IsIso.inv_hom_id f.hom)⟩⟩
  · exfalso; apply hnzI
    have hepi : Epi κ.hom := inferInstance
    have hzero : π.hom = 0 := (cancel_epi κ.hom).mp (hk_zero.trans comp_zero.symm)
    rw [finMod_isZero_iff, IsZero.iff_id_eq_zero]
    exact (cancel_epi π.hom).mp (by rw [hzero, zero_comp, comp_zero])

/-- Non-isomorphic regular simples are Hom-orthogonal. -/
theorem subsingleton_hom_of_isRegularSimple_of_not_iso {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S₁ S₂ : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS₁ : isRegularSimple k (pathAlgebra k Q) S₁)
    (hS₂ : isRegularSimple k (pathAlgebra k Q) S₂) (hnot : ¬ Nonempty (S₁.obj ≅ S₂.obj)) :
    Subsingleton (S₁.obj ⟶ S₂.obj) :=
  subsingleton_of_forall_eq 0 fun f ↦ by_contra fun hf0 ↦ hnot <| by
    have : IsIso (fmHom f) :=
      isIso_of_ne_zero_of_isRegularSimple.{u, v, w} hS₁ hS₂ fun h ↦ hf0 (congrArg (·.hom) h)
    exact ⟨⟨f, (inv (fmHom f)).hom, congrArg (·.hom) (IsIso.hom_inv_id (fmHom f)),
      congrArg (·.hom) (IsIso.inv_hom_id (fmHom f))⟩⟩

/-- Over an algebraically closed field `k`, isomorphic regular simples satisfy
`Module.finrank k (S₁.obj ⟶ S₂.obj) = 1`. -/
theorem finrank_hom_isRegularSimple_eq_one_of_iso {k : Type (max u v w)} [Field k] [IsAlgClosed k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q,
      Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S₁ S₂ : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS₁ : isRegularSimple k (pathAlgebra k Q) S₁)
    (_hS₂ : isRegularSimple k (pathAlgebra k Q) S₂) (he : Nonempty (S₁.obj ≅ S₂.obj)) :
    Module.finrank k (S₁.obj ⟶ S₂.obj) = 1 := by
  classical
  obtain ⟨e⟩ := he
  let eLin : (S₁.obj ⟶ S₂.obj) ≃ₗ[k] End S₁.obj :=
    { toFun := fun f ↦ End.of (f ≫ e.inv)
      invFun := fun g ↦ g.asHom ≫ e.hom
      left_inv := fun f ↦ by simp
      right_inv := fun g ↦ End.ext (by simp)
      map_add' := fun _ _ ↦ End.ext (by simp [Preadditive.add_comp])
      map_smul' := fun c f ↦ End.ext (by simp [Linear.smul_comp]) }
  rw [eLin.finrank_eq]
  have hdiv : ∀ f : End S₁.obj, f ≠ 0 → IsUnit f := fun f hf ↦ by
    have : IsIso (fmHom f.asHom) :=
      isIso_of_ne_zero_of_isRegularSimple.{u, v, w} hS₁ hS₁
        fun h0 ↦ hf (End.ext (congrArg (·.hom) h0))
    have : IsIso f.asHom := inferInstanceAs (IsIso (fmHom f.asHom).hom)
    exact ⟨⟨f, End.of (inv f.asHom), End.ext (by simp), End.ext (by simp)⟩, rfl⟩
  have hnt : Nontrivial (End S₁.obj) := ⟨⟨1, 0, fun h10 ↦ hS₁.not_isZero
    ((finMod_isZero_iff S₁).mpr ((IsZero.iff_id_eq_zero S₁.obj).mpr (congrArg End.asHom h10)))⟩⟩
  let : DivisionRing (End S₁.obj) := DivisionRing.ofIsUnitOrEqZero fun f ↦
    or_iff_not_imp_right.mpr fun hf ↦ hdiv f hf
  let ev : End S₁.obj →ₗ[k] (S₁.obj →ₗ[k] S₁.obj) :=
    { toFun := fun f ↦ f.asHom.hom.restrictScalars k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := fun f g hfg ↦ End.ext (ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ LinearMap.congr_fun hfg x))
  have : FiniteDimensional k (End S₁.obj) := FiniteDimensional.of_injective ev hev_inj
  have : Algebra.IsAlgebraic k (End S₁.obj) := Algebra.IsAlgebraic.of_finite k (End S₁.obj)
  exact (LinearEquiv.ofBijective (Algebra.linearMap k (End S₁.obj))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.finrank_eq.trans (Module.finrank_self k)

end RegularSimples

/-! ### 2. Hereditary `τ`-Invariance of Regular Simples and `Ext¹` Formulas -/

section RegularSimpleTranslate

/-- Over a finite acyclic quiver `Q`, `Ext.{max u v w} X Y (m + 2)` vanishes identically in
`ModuleCat.{max u v w} (pathAlgebra k Q)`. -/
theorem subsingleton_ext_add_two_moduleCat {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (X Y : ModuleCat.{max u v w} (pathAlgebra k Q)) (m : ℕ) :
    Subsingleton (Ext.{max u v w} X Y (m + 2)) := by
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  have hbij := G.mapExt_bijective_of_preservesProjectiveObjects X Y (m + 2)
  exact (Equiv.ofBijective _ hbij).subsingleton_congr.mpr
    (TauCeti.QuiverRep.subsingleton_ext_add_two (G.obj X) (G.obj Y) m)

/-- Over a finite-dimensional hereditary algebra `Λ` (with `Λᵐᵒᵖ` hereditary), `isRegularIndec`
is invariant under the inverse Auslander–Reiten translate `arInvTransObj`. -/
theorem isRegularIndec_arInvTransObj {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] {R : (ModuleCat.finDimProp k Λ).FullSubcategory}
    (hR : isRegularIndec k Λ R) :
    isRegularIndec k Λ ⟨arInvTransObj k R.obj,
      (ModuleCat.finDimProp_iff k Λ _).mpr inferInstance⟩ := by
  let R' : (ModuleCat.finDimProp k Λ).FullSubcategory :=
    ⟨arInvTransObj k R.obj, (ModuleCat.finDimProp_iff k Λ _).mpr inferInstance⟩
  obtain ⟨hiR, hnpR, hniR⟩ := (isRegularIndec_iff k Λ R).mp hR
  have hni_obj : ¬ Injective R.obj :=
    fun hI ↦ hniR ((isPreinjectiveIndec_iff k Λ R).mpr ⟨hiR, 0, hI⟩)
  have hiR'_obj : Indecomposable R'.obj :=
    (indecomposable_arInvTransObj_iff k R.obj ((finMod_indec_iff R).mp hiR)).mpr hni_obj
  have hiR' : Indecomposable R' := (finMod_indec_iff R').mpr hiR'_obj
  obtain ⟨erec⟩ :=
    nonempty_iso_arTransObj_arInvTransObj k R.obj ((finMod_indec_iff R).mp hiR) hni_obj
  refine (isRegularIndec_iff k Λ R').mpr ⟨hiR', fun hPR' ↦ ?_, fun hIR' ↦ ?_⟩
  · obtain ⟨_, s, hs⟩ := (isPreprojectiveIndec_iff k Λ R').mp hPR'
    cases s with
    | zero =>
      rw [iterate_zero_apply] at hs
      exact ((finMod_indec_iff R).mp hiR).1
        (((isZero_arTransObj_iff k R'.obj).mpr hs).of_iso erec.symm)
    | succ s =>
      rw [iterate_succ_apply] at hs
      have hstep : ∀ t : ℕ,
          Nonempty ((arTransObj k)^[t] (arTransObj k R'.obj) ≅ (arTransObj k)^[t] R.obj) := by
        intro t
        induction t with
        | zero => exact ⟨erec⟩
        | succ t ih =>
          have : FiniteDimensional k ((arTransObj k)^[t] (arTransObj k R'.obj)) :=
            finiteDimensional_iterate_arTransObj k t _
          have : FiniteDimensional k ((arTransObj k)^[t] R.obj) :=
            finiteDimensional_iterate_arTransObj k t _
          obtain ⟨et⟩ := ih
          obtain ⟨et1⟩ := nonempty_iso_arTransObj_of_iso k et
          exact ⟨by simpa [iterate_succ_apply'] using et1⟩
      obtain ⟨es⟩ := hstep s
      exact hnpR ((isPreprojectiveIndec_iff k Λ R).mpr ⟨hiR, s, Projective.of_iso es hs⟩)
  · obtain ⟨_, s, hs⟩ := (isPreinjectiveIndec_iff k Λ R').mp hIR'
    exact hniR ((isPreinjectiveIndec_iff k Λ R).mpr ⟨hiR, s + 1, by
      change Injective ((arInvTransObj k)^[s] (arInvTransObj k R.obj)) at hs
      rwa [← iterate_succ_apply (arInvTransObj k) s R.obj] at hs⟩)

private noncomputable def regularInvObj (k : Type (max u v w)) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
  ⟨arInvTransObj k M.obj, (ModuleCat.finDimProp_iff k _ _).mpr inferInstance⟩

private noncomputable def regularTauObj (k : Type (max u v w)) [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
  ⟨arTransObj k M.obj, (ModuleCat.finDimProp_iff k _ _).mpr inferInstance⟩

private lemma intDimVector_arInvTransObj_regularClass {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (X : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (hX : regularClass k (pathAlgebra k Q) X) :
    ∃ (X' : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory),
      regularClass k (pathAlgebra k Q) X' ∧
      intDimVector.{u, v, w} k Q X'.obj =
        (coxeterTransform Q).symm (intDimVector.{u, v, w} k Q X.obj) ∧
      ∃ (n : ℕ) (A : Fin n → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory),
        (∀ i, isRegularIndec k (pathAlgebra k Q) (A i)) ∧
        Nonempty (X ≅ ⨁ A) ∧
        Nonempty (X' ≅ ⨁ (fun i ↦ regularInvObj.{u, v, w} k (A i))) := by
  classical
  let Λ := pathAlgebra k Q
  obtain ⟨n, A, hIndA, ⟨eX⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  have hiA (i : Fin n) : Indecomposable (A i) :=
    (IsKrullSchmidt.indecomposable_iff_isLocalRing_end (A i)).mpr (hIndA i)
  have hAReg (i : Fin n) : isRegularIndec k Λ (A i) := by
    have hmem : regularClass k Λ (A i) := (regularClass k Λ).prop_of_retract
      ⟨biproduct.ι A i ≫ eX.inv, eX.hom ≫ biproduct.π A i, by simp⟩ hX
    exact (isRegularIndec_iff_defect_zero.{u, v, w} (A i)).mpr
      ⟨hiA i, defect_eq_zero_of_regularClass.{u, v, w} hmem⟩
  let B : Fin n → (ModuleCat.finDimProp k Λ).FullSubcategory :=
    fun i ↦ ⟨arInvTransObj k (A i).obj, (ModuleCat.finDimProp_iff k Λ _).mpr inferInstance⟩
  have hBReg (i : Fin n) : isRegularIndec k Λ (B i) := isRegularIndec_arInvTransObj (hAReg i)
  let X' := ⨁ B
  have hX'Reg : regularClass k Λ X' :=
    PaperLib.CategoryTheory.ObjectProperty.biproduct_mem_addClosure B hBReg
  have hdim_A : intDimVector.{u, v, w} k Q X.obj =
      ∑ i : Fin n, intDimVector.{u, v, w} k Q (A i).obj := by
    rw [intDimVector_eq_of_iso.{u, v, w} (fullSubMapIso eX), intDimVector_biproduct_eucl.{u, v, w}]
  have hdim_B : intDimVector.{u, v, w} k Q X'.obj =
      ∑ i : Fin n, intDimVector.{u, v, w} k Q (B i).obj :=
    intDimVector_biproduct_eucl.{u, v, w} B
  have hstep (i : Fin n) : intDimVector.{u, v, w} k Q (B i).obj =
      (coxeterTransform Q).symm (intDimVector.{u, v, w} k Q (A i).obj) := by
    have hnI : ¬ Injective (A i).obj :=
      fun hI ↦ ((isRegularIndec_iff k Λ _).mp (hAReg i)).2.2
        ((isPreinjectiveIndec_iff k Λ (A i)).mpr ⟨hiA i, 0, hI⟩)
    change intDimVector.{u, v, w} k Q (arInvTransObj k (A i).obj) = _
    exact intDimVector_arInvTransObj_eq_coxeterTransform_symm.{u, v, w} (A i).obj
      ((finMod_indec_iff (A i)).mp (hiA i)) hnI
  refine ⟨X', hX'Reg, ?_, n, A, hAReg, ⟨eX⟩, ⟨Iso.refl X'⟩⟩
  rw [hdim_B, hdim_A, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hstep i

private lemma intDimVector_arTransObj_regularClass {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (X : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (hX : regularClass k (pathAlgebra k Q) X) :
    ∃ (n : ℕ) (A : Fin n → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory),
      (∀ i, isRegularIndec k (pathAlgebra k Q) (A i)) ∧
      Nonempty (X ≅ ⨁ A) ∧
      intDimVector.{u, v, w} k Q (⨁ (fun i ↦ regularTauObj.{u, v, w} k (A i))).obj =
        coxeterTransform Q (intDimVector.{u, v, w} k Q X.obj) := by
  classical
  let Λ := pathAlgebra k Q
  obtain ⟨n, A, hIndA, ⟨eX⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  have hiA (i : Fin n) : Indecomposable (A i) :=
    (IsKrullSchmidt.indecomposable_iff_isLocalRing_end (A i)).mpr (hIndA i)
  have hAReg (i : Fin n) : isRegularIndec k Λ (A i) := by
    have hmem : regularClass k Λ (A i) := (regularClass k Λ).prop_of_retract
      ⟨biproduct.ι A i ≫ eX.inv, eX.hom ≫ biproduct.π A i, by simp⟩ hX
    exact (isRegularIndec_iff_defect_zero.{u, v, w} (A i)).mpr
      ⟨hiA i, defect_eq_zero_of_regularClass.{u, v, w} hmem⟩
  let B : Fin n → (ModuleCat.finDimProp k Λ).FullSubcategory :=
    fun i ↦ regularTauObj.{u, v, w} k (A i)
  have hdim_A : intDimVector.{u, v, w} k Q X.obj =
      ∑ i : Fin n, intDimVector.{u, v, w} k Q (A i).obj := by
    rw [intDimVector_eq_of_iso.{u, v, w} (fullSubMapIso eX), intDimVector_biproduct_eucl.{u, v, w}]
  have hdim_B : intDimVector.{u, v, w} k Q (⨁ B).obj =
      ∑ i : Fin n, intDimVector.{u, v, w} k Q (B i).obj :=
    intDimVector_biproduct_eucl.{u, v, w} B
  have hstep (i : Fin n) : intDimVector.{u, v, w} k Q (B i).obj =
      coxeterTransform Q (intDimVector.{u, v, w} k Q (A i).obj) := by
    have hnP : ¬ Projective (A i).obj :=
      fun hP ↦ ((isRegularIndec_iff k Λ _).mp (hAReg i)).2.1
        ((isPreprojectiveIndec_iff k Λ (A i)).mpr ⟨hiA i, 0, hP⟩)
    change intDimVector.{u, v, w} k Q (arTransObj k (A i).obj) = _
    exact intDimVector_arTransObj_eq_coxeterTransform.{u, v, w} (A i).obj
      ((finMod_indec_iff (A i)).mp (hiA i)) hnP
  refine ⟨n, A, hAReg, ⟨eX⟩, ?_⟩
  rw [hdim_B, hdim_A, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hstep i

/-- If `S` is regular simple, then `arTransObj k S.obj` is also regular simple. -/
theorem isRegularSimple_arTransObj {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) :
    isRegularSimple k (pathAlgebra k Q)
      ⟨arTransObj k S.obj, (ModuleCat.finDimProp_iff k (pathAlgebra k Q) _).mpr inferInstance⟩ := by
  have _ := instIsHereditaryPathAlgebra k Q
  have _ := instIsHereditaryPathAlgebraOp k Q
  let τS : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    ⟨arTransObj k S.obj, (ModuleCat.finDimProp_iff k (pathAlgebra k Q) _).mpr inferInstance⟩
  have hRegτS : isRegularIndec k (pathAlgebra k Q) τS :=
    isRegularIndec_arTransObj hS.isRegularIndec
  have hτS_reg : regularClass k (pathAlgebra k Q) τS := le_addClosure _ _ hRegτS
  have hnzτS : ¬ IsZero τS := ((isRegularIndec_iff k _ _).mp hRegτS).1.1
  refine ⟨hτS_reg, hnzτS, fun T hT f hf_mono ↦ ?_⟩
  by_cases hT0 : IsZero T
  · exact Or.inl hT0
  · obtain ⟨C, π, _, hC, hsc⟩ := fm_cokernel_shortExact.{u, v, w} hT hτS_reg f hf_mono
    by_cases hC0 : IsZero C
    · right
      have hC0' : IsZero C.obj := (finMod_isZero_iff C).mp hC0
      have h1 : π.hom = 0 := hC0'.eq_of_tgt _ 0
      have : Epi f.hom := hsc.exact.epi_f_iff.mpr h1
      exact isIso_of_mono_of_epi f.hom
    · exfalso
      obtain ⟨T', _, hdimT', nT, AT, hAT_reg, ⟨eT⟩, _⟩ :=
        intDimVector_arInvTransObj_regularClass.{u, v, w} T hT
      obtain ⟨C', _, hdimC', _, _, _, _, _⟩ :=
        intDimVector_arInvTransObj_regularClass.{u, v, w} C hC
      have hnz_f : f.hom ≠ 0 := fun h0 ↦ hT0 <| by
        rw [finMod_isZero_iff, IsZero.iff_id_eq_zero]
        exact (cancel_mono f.hom).mp (by rw [h0, zero_comp, comp_zero])
      have hex_i : ∃ i : Fin nT, Nonempty (Nontrivial ((AT i).obj ⟶ τS.obj)) := by
        by_contra hnone
        push Not at hnone
        have hsub : ∀ i : Fin nT, Subsingleton ((AT i).obj ⟶ τS.obj) := fun i ↦
          not_nontrivial_iff_subsingleton.mp fun hnt ↦ (hnone i).false hnt
        have hsub_fm : Subsingleton ((⨁ AT) ⟶ τS) :=
          ⟨fun u v ↦ biproduct.hom_ext' _ _ fun i ↦ fm_ext ((hsub i).elim _ _)⟩
        have h0_fm : eT.inv ≫ f = 0 := hsub_fm.elim _ 0
        exact hnz_f (congrArg (·.hom) ((cancel_epi eT.inv).mp (h0_fm.trans comp_zero.symm)))
      obtain ⟨i₀, ⟨hnt_AT⟩⟩ := hex_i
      have hnt_adj : Nontrivial (arInvTransObj k (AT i₀).obj ⟶ S.obj) :=
        (hereditaryARAdjEquiv k (AT i₀).obj S.obj).symm.toEquiv.nontrivial_congr.mp hnt_AT
      obtain ⟨g₀, hg₀⟩ := exists_ne (0 : arInvTransObj k (AT i₀).obj ⟶ S.obj)
      let A' := regularInvObj.{u, v, w} k (AT i₀)
      have hA'Reg : regularClass k (pathAlgebra k Q) A' :=
        le_addClosure _ _ (isRegularIndec_arInvTransObj (hAT_reg i₀))
      obtain ⟨I, πI, ιI, hπI_epi, hιI_mono, hfacI, hI_reg⟩ :=
        fm_image_decomp_regular.{u, v, w} hA'Reg hS.1 (fmHom (M := A') (N := S) g₀)
      have hnzI : ¬ IsZero I := fun h0 ↦ hg₀ <| by
        have : (fmHom (M := A') (N := S) g₀) = 0 := by
          rw [← hfacI]; exact fm_ext ((congrArg (πI.hom ≫ ·)
            ((finMod_isZero_iff I).mp h0 |>.eq_of_src ιI.hom 0)).trans Limits.comp_zero)
        exact congrArg (·.hom) this
      have : IsIso ιI.hom := (hS.2.2 hI_reg ιI hιI_mono).resolve_left hnzI
      have hg₀_epi : Epi g₀ := by
        have heq : g₀ = πI.hom ≫ ιI.hom := congrArg (·.hom) hfacI.symm
        rw [heq]; exact epi_comp πI.hom ιI.hom
      have hdim_le_S : totalDim.{u, v, w} k Q S.obj ≤ totalDim.{u, v, w} k Q A'.obj := by
        obtain ⟨K', _, _, _, hsc'⟩ :=
          fm_kernel_shortExact.{u, v, w} hA'Reg hS.1 (fmHom (M := A') (N := S) g₀) hg₀_epi
        have htot := totalDim_shortExact.{u, v, w} hsc'
        change totalDim.{u, v, w} k Q A'.obj =
          totalDim.{u, v, w} k Q K'.obj + totalDim.{u, v, w} k Q S.obj at htot
        omega
      have hdim_A'_T' : totalDim.{u, v, w} k Q A'.obj ≤ totalDim.{u, v, w} k Q T'.obj := by
        have hBsum : totalDim.{u, v, w} k Q T'.obj =
            ∑ i : Fin nT, totalDim.{u, v, w} k Q (regularInvObj.{u, v, w} k (AT i)).obj := by
          have hdim_eq : intDimVector.{u, v, w} k Q T'.obj =
              ∑ i : Fin nT, intDimVector.{u, v, w} k Q (regularInvObj.{u, v, w} k (AT i)).obj := by
            have hT_eq : intDimVector.{u, v, w} k Q T.obj =
                ∑ i : Fin nT, intDimVector.{u, v, w} k Q (AT i).obj := by
              rw [intDimVector_eq_of_iso.{u, v, w} (fullSubMapIso eT),
                intDimVector_biproduct_eucl.{u, v, w}]
            rw [hdimT', hT_eq, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hnI : ¬ Injective (AT i).obj :=
              fun hI ↦ ((isRegularIndec_iff k _ _).mp (hAT_reg i)).2.2
                ((isPreinjectiveIndec_iff k _ (AT i)).mpr
                  ⟨((isRegularIndec_iff k _ _).mp (hAT_reg i)).1, 0, hI⟩)
            exact (intDimVector_arInvTransObj_eq_coxeterTransform_symm.{u, v, w} (AT i).obj
              ((finMod_indec_iff (AT i)).mp
                ((isRegularIndec_iff k _ _).mp (hAT_reg i)).1) hnI).symm
          have hnat : (totalDim.{u, v, w} k Q T'.obj : ℤ) =
              ((∑ i : Fin nT, totalDim.{u, v, w} k Q (regularInvObj.{u, v,
                w} k (AT i)).obj : ℕ) : ℤ) := by
            simp only [totalDim_def.{u, v, w}, Nat.cast_sum, ← intDimVector_apply.{u, v, w},
              hdim_eq, Finset.sum_apply]
            exact Finset.sum_comm
          exact Nat.cast_injective hnat
        rw [hBsum]
        exact Finset.single_le_sum (f := fun i ↦ totalDim.{u, v, w} k Q
            (regularInvObj.{u, v, w} k (AT i)).obj)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      have hdim_S_sum :
          totalDim.{u, v, w} k Q S.obj =
            totalDim.{u, v, w} k Q T'.obj + totalDim.{u, v, w} k Q C'.obj := by
        have hnP : ¬ Projective S.obj := fun hP ↦
          ((isRegularIndec_iff k _ _).mp hS.isRegularIndec).2.1
            ((isPreprojectiveIndec_iff k _ S).mpr ⟨hS.indecomposable, 0, hP⟩)
        have hτ := intDimVector_arTransObj_eq_coxeterTransform.{u, v, w} S.obj
          ((finMod_indec_iff S).mp hS.indecomposable) hnP
        have hSE := intDimVector_shortExact.{u, v, w} hsc
        change intDimVector.{u, v, w} k Q τS.obj =
          intDimVector.{u, v, w} k Q T.obj + intDimVector.{u, v, w} k Q C.obj at hSE
        have hS_inv : intDimVector.{u, v, w} k Q S.obj =
            (coxeterTransform Q).symm (intDimVector.{u, v, w} k Q τS.obj) :=
          (coxeterTransform Q).eq_symm_apply.mpr hτ.symm
        rw [hSE, map_add, ← hdimT', ← hdimC'] at hS_inv
        have hnat : (totalDim.{u, v, w} k Q S.obj : ℤ) =
            ((totalDim.{u, v, w} k Q T'.obj + totalDim.{u, v, w} k Q C'.obj : ℕ) : ℤ) := by
          simp only [totalDim_def.{u, v, w}, Nat.cast_add, Nat.cast_sum,
            ← intDimVector_apply.{u, v, w}, hS_inv, Pi.add_apply, Finset.sum_add_distrib]
        exact Nat.cast_injective hnat
      have hC'pos : 0 < totalDim.{u, v, w} k Q C'.obj := by
        have hnzC' : ¬ IsZero C'.obj := fun hC'0 ↦ hC0 <| by
          have hC'_int : intDimVector.{u, v, w} k Q C'.obj = 0 := by
            funext q
            have hnn := intDimVector_nonneg.{u, v, w} C'.obj q
            have h0 := (totalDim_eq_zero_iff_isZero.{u, v, w} C'.obj).mpr hC'0
            have hle : intDimVector.{u, v, w} k Q C'.obj q ≤
                (totalDim.{u, v, w} k Q C'.obj : ℤ) := by
              rw [totalDim_def.{u, v, w}, Nat.cast_sum]
              simp_rw [← intDimVector_apply.{u, v, w}]
              exact Finset.single_le_sum (f := fun x ↦ intDimVector.{u, v, w} k Q C'.obj x)
                (fun x _ ↦ intDimVector_nonneg.{u, v, w} C'.obj x) (Finset.mem_univ q)
            rw [Pi.zero_apply]
            omega
          rw [hC'_int] at hdimC'
          have hC_int : intDimVector.{u, v, w} k Q C.obj = 0 :=
            (coxeterTransform Q).symm.injective (hdimC'.symm.trans (map_zero _).symm)
          have hC_tot : totalDim.{u, v, w} k Q C.obj = 0 := by
            have hz : (totalDim.{u, v, w} k Q C.obj : ℤ) = 0 := by
              rw [totalDim_def.{u, v, w}, Nat.cast_sum]
              simp_rw [← intDimVector_apply.{u, v, w}, hC_int]
              simp
            exact Nat.cast_injective hz
          exact (finMod_isZero_iff C).mpr ((totalDim_eq_zero_iff_isZero.{u, v, w} C.obj).mp hC_tot)
        exact totalDim_pos_of_not_isZero.{u, v, w} C'.obj hnzC'
      omega

/-- If `S` is regular simple, then `arInvTransObj k S.obj` is also regular simple. -/
theorem isRegularSimple_arInvTransObj {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) :
    isRegularSimple k (pathAlgebra k Q)
      ⟨arInvTransObj k S.obj,
        (ModuleCat.finDimProp_iff k (pathAlgebra k Q) _).mpr inferInstance⟩ := by
  have _ := instIsHereditaryPathAlgebra k Q
  have _ := instIsHereditaryPathAlgebraOp k Q
  let invS : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    ⟨arInvTransObj k S.obj, (ModuleCat.finDimProp_iff k (pathAlgebra k Q) _).mpr inferInstance⟩
  have hRegInvS : isRegularIndec k (pathAlgebra k Q) invS :=
    isRegularIndec_arInvTransObj hS.isRegularIndec
  have hInvS_reg : regularClass k (pathAlgebra k Q) invS := le_addClosure _ _ hRegInvS
  have hnzInvS : ¬ IsZero invS := ((isRegularIndec_iff k _ _).mp hRegInvS).1.1
  have hnI : ¬ Injective S.obj := fun hI ↦
    ((isRegularIndec_iff k _ _).mp hS.isRegularIndec).2.2
      ((isPreinjectiveIndec_iff k _ S).mpr ⟨hS.indecomposable, 0, hI⟩)
  refine ⟨hInvS_reg, hnzInvS, fun T hT f hf_mono ↦ ?_⟩
  by_cases hT0 : IsZero T
  · exact Or.inl hT0
  · obtain ⟨C, π, _, hC, hsc⟩ := fm_cokernel_shortExact.{u, v, w} hT hInvS_reg f hf_mono
    by_cases hC0 : IsZero C
    · right
      have hC0' : IsZero C.obj := (finMod_isZero_iff C).mp hC0
      have h1 : π.hom = 0 := hC0'.eq_of_tgt _ 0
      have : Epi f.hom := hsc.exact.epi_f_iff.mpr h1
      exact isIso_of_mono_of_epi f.hom
    · exfalso
      obtain ⟨nT, AT, _, _, hdimT⟩ := intDimVector_arTransObj_regularClass.{u, v, w} T hT
      obtain ⟨nC, AC, hAC_reg, ⟨eC⟩, hdimC⟩ :=
        intDimVector_arTransObj_regularClass.{u, v, w} C hC
      let T' := ⨁ (fun i ↦ regularTauObj.{u, v, w} k (AT i))
      let C' := ⨁ (fun i ↦ regularTauObj.{u, v, w} k (AC i))
      have hnz_π : π.hom ≠ 0 := fun h0 ↦ hC0 <| by
        rw [finMod_isZero_iff, IsZero.iff_id_eq_zero]
        have : Epi π.hom := hsc.epi_g
        exact (cancel_epi π.hom).mp (by rw [h0, comp_zero, zero_comp])
      have hex_i : ∃ i : Fin nC, Nonempty (Nontrivial (invS.obj ⟶ (AC i).obj)) := by
        by_contra hnone
        push Not at hnone
        have hsub : ∀ i : Fin nC, Subsingleton (invS.obj ⟶ (AC i).obj) := fun i ↦
          not_nontrivial_iff_subsingleton.mp fun hnt ↦ (hnone i).false hnt
        have hsub_fm : Subsingleton (invS ⟶ ⨁ AC) :=
          ⟨fun u v ↦ biproduct.hom_ext _ _ fun i ↦ fm_ext ((hsub i).elim _ _)⟩
        have h0_fm : π ≫ eC.hom = 0 := hsub_fm.elim _ 0
        exact hnz_π (congrArg (·.hom) ((cancel_mono eC.hom).mp (h0_fm.trans zero_comp.symm)))
      obtain ⟨i₀, ⟨hnt_AC⟩⟩ := hex_i
      have hnt_adj : Nontrivial (S.obj ⟶ arTransObj k (AC i₀).obj) :=
        (hereditaryARAdjEquiv k S.obj (AC i₀).obj).toEquiv.nontrivial_congr.mp hnt_AC
      obtain ⟨g₀, hg₀⟩ := exists_ne (0 : S.obj ⟶ arTransObj k (AC i₀).obj)
      let B' := regularTauObj.{u, v, w} k (AC i₀)
      have hB'Reg : regularClass k (pathAlgebra k Q) B' :=
        le_addClosure _ _ (isRegularIndec_arTransObj (hAC_reg i₀))
      obtain ⟨I, πI, ιI, hπI_epi, hιI_mono, hfacI, hI_reg⟩ :=
        fm_image_decomp_regular.{u, v, w} hS.1 hB'Reg (fmHom (M := S) (N := B') g₀)
      have hnzI : ¬ IsZero I := fun h0 ↦ hg₀ <| by
        have : (fmHom (M := S) (N := B') g₀) = 0 := by
          rw [← hfacI]; exact fm_ext ((congrArg (· ≫ ιI.hom)
            ((finMod_isZero_iff I).mp h0 |>.eq_of_tgt πI.hom 0)).trans Limits.zero_comp)
        exact congrArg (·.hom) this
      obtain ⟨K', κ', hk_zero, hK'_reg, hscK⟩ :=
        fm_kernel_shortExact.{u, v, w} hS.1 hI_reg πI hπI_epi
      have hnzK' : ¬ IsIso κ'.hom := fun hiso ↦ hnzI <| by
        rw [finMod_isZero_iff, IsZero.iff_id_eq_zero]
        have heq : πI.hom = 0 := (cancel_epi κ'.hom).mp (hk_zero.trans comp_zero.symm)
        exact (cancel_epi πI.hom).mp (by rw [heq, zero_comp, comp_zero])
      have hK'0 : IsZero K' := (hS.2.2 hK'_reg κ' hscK.mono_f).resolve_right hnzK'
      have hπI_mono : Mono πI.hom :=
        hscK.exact.mono_g_iff.mpr ((finMod_isZero_iff K').mp hK'0 |>.eq_of_src _ 0)
      have hg₀_mono : Mono g₀ := by
        have heq : g₀ = πI.hom ≫ ιI.hom := congrArg (·.hom) hfacI.symm
        rw [heq]; exact mono_comp πI.hom ιI.hom
      have hdim_le_S : totalDim.{u, v, w} k Q S.obj ≤ totalDim.{u, v, w} k Q B'.obj := by
        obtain ⟨Q', _, _, _, hscQ⟩ :=
          fm_cokernel_shortExact.{u, v, w} hS.1 hB'Reg (fmHom (M := S) (N := B') g₀) hg₀_mono
        have htot := totalDim_shortExact.{u, v, w} hscQ
        change totalDim.{u, v, w} k Q B'.obj =
          totalDim.{u, v, w} k Q S.obj + totalDim.{u, v, w} k Q Q'.obj at htot
        omega
      have hdim_B'_C' : totalDim.{u, v, w} k Q B'.obj ≤ totalDim.{u, v, w} k Q C'.obj := by
        have htot : totalDim.{u, v, w} k Q C'.obj =
            ∑ i : Fin nC, totalDim.{u, v, w} k Q (regularTauObj.{u, v, w} k (AC i)).obj := by
          have hC_b := intDimVector_biproduct_eucl.{u, v, w}
            (fun i ↦ regularTauObj.{u, v, w} k (AC i))
          have hnat : (totalDim.{u, v, w} k Q C'.obj : ℤ) =
              ((∑ i : Fin nC, totalDim.{u, v, w} k Q (regularTauObj.{u, v,
                w} k (AC i)).obj : ℕ) : ℤ) := by
            simp only [totalDim_def.{u, v, w}, Nat.cast_sum, ← intDimVector_apply.{u, v, w}]
            rw [show intDimVector.{u, v, w} k Q C'.obj = _ from hC_b]
            simp only [Finset.sum_apply]
            exact Finset.sum_comm
          exact Nat.cast_injective hnat
        rw [htot]
        exact Finset.single_le_sum (f := fun i ↦ totalDim.{u, v, w} k Q
            (regularTauObj.{u, v, w} k (AC i)).obj)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      have hdim_S_sum :
          totalDim.{u, v, w} k Q S.obj =
            totalDim.{u, v, w} k Q T'.obj + totalDim.{u, v, w} k Q C'.obj := by
        have hτinv := intDimVector_arInvTransObj_eq_coxeterTransform_symm.{u, v, w} S.obj
          ((finMod_indec_iff S).mp hS.indecomposable) hnI
        have hSE := intDimVector_shortExact.{u, v, w} hsc
        change intDimVector.{u, v, w} k Q invS.obj =
          intDimVector.{u, v, w} k Q T.obj + intDimVector.{u, v, w} k Q C.obj at hSE
        have hS_fwd : intDimVector.{u, v, w} k Q S.obj =
            coxeterTransform Q (intDimVector.{u, v, w} k Q invS.obj) :=
          ((coxeterTransform Q).eq_symm_apply.mp hτinv).symm
        rw [hSE, map_add, ← hdimT, ← hdimC] at hS_fwd
        have hnat : (totalDim.{u, v, w} k Q S.obj : ℤ) =
            ((totalDim.{u, v, w} k Q T'.obj + totalDim.{u, v, w} k Q C'.obj : ℕ) : ℤ) := by
          simp only [totalDim_def.{u, v, w}, Nat.cast_add, Nat.cast_sum,
            ← intDimVector_apply.{u, v, w}, hS_fwd, Pi.add_apply, Finset.sum_add_distrib]
          rfl
        exact Nat.cast_injective hnat
      have hT'pos : 0 < totalDim.{u, v, w} k Q T'.obj := by
        have hnzT' : ¬ IsZero T'.obj := fun hT'0 ↦ hT0 <| by
          have hT'_int : intDimVector.{u, v, w} k Q T'.obj = 0 := by
            funext q
            have hnn := intDimVector_nonneg.{u, v, w} T'.obj q
            have h0 := (totalDim_eq_zero_iff_isZero.{u, v, w} T'.obj).mpr hT'0
            have hle : intDimVector.{u, v, w} k Q T'.obj q ≤
                (totalDim.{u, v, w} k Q T'.obj : ℤ) := by
              rw [totalDim_def.{u, v, w}, Nat.cast_sum]
              simp_rw [← intDimVector_apply.{u, v, w}]
              exact Finset.single_le_sum (f := fun x ↦ intDimVector.{u, v, w} k Q T'.obj x)
                (fun x _ ↦ intDimVector_nonneg.{u, v, w} T'.obj x) (Finset.mem_univ q)
            rw [Pi.zero_apply]
            omega
          rw [hT'_int] at hdimT
          have hT_int : intDimVector.{u, v, w} k Q T.obj = 0 :=
            (coxeterTransform Q).injective (hdimT.symm.trans (map_zero _).symm)
          have hT_tot : totalDim.{u, v, w} k Q T.obj = 0 := by
            have hz : (totalDim.{u, v, w} k Q T.obj : ℤ) = 0 := by
              rw [totalDim_def.{u, v, w}, Nat.cast_sum]
              simp_rw [← intDimVector_apply.{u, v, w}, hT_int]
              simp
            exact Nat.cast_injective hz
          exact (finMod_isZero_iff T).mpr ((totalDim_eq_zero_iff_isZero.{u, v, w} T.obj).mp hT_tot)
        exact totalDim_pos_of_not_isZero.{u, v, w} T'.obj hnzT'
      omega

/-- Over a finite Euclidean quiver `Q`, `Ext S₁.obj S₂.obj 1` is `0` when `arTransObj k S₁.obj`
is not isomorphic to `S₂.obj`, for any regular simples `S₁, S₂`. -/
theorem subsingleton_ext_one_isRegularSimple_of_not_iso {k : Type (max u v w)} [Field k]
    {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S₁ S₂ : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS₁ : isRegularSimple k (pathAlgebra k Q) S₁)
    (hS₂ : isRegularSimple k (pathAlgebra k Q) S₂)
    (hnot : ¬ Nonempty (arTransObj k S₁.obj ≅ S₂.obj)) :
    Subsingleton (Ext.{max u v w} S₁.obj S₂.obj 1) := by
  have _ := instIsHereditaryPathAlgebra k Q
  have hnot' : ¬ Nonempty (S₂.obj ≅ arTransObj k S₁.obj) := fun ⟨e⟩ ↦ hnot ⟨e.symm⟩
  have hsub_hom : Subsingleton (S₂.obj ⟶ arTransObj k S₁.obj) :=
    subsingleton_hom_of_isRegularSimple_of_not_iso.{u, v, w} hS₂
      (isRegularSimple_arTransObj.{u, v, w} hS₁) hnot'
  have hsub_dual : Subsingleton (Module.Dual k (Ext.{max u v w} S₁.obj S₂.obj 1)) :=
    (hereditaryARExtDualEquiv k S₁.obj S₂.obj).toEquiv.subsingleton_congr.mp hsub_hom
  refine ⟨fun x y ↦ by_contra fun hne ↦ ?_⟩
  let b := Module.Basis.ofVectorSpace k (Ext.{max u v w} S₁.obj S₂.obj 1)
  let ⟨j, hj⟩ := Finsupp.ne_iff.mp fun h0 ↦ sub_ne_zero.mpr hne (b.repr.injective (h0.trans
    (map_zero _).symm))
  exact hj (congrArg (· (x - y)) (hsub_dual.elim (b.coord j) 0))

/-- Over an algebraically closed field `k`, `Module.finrank k (Ext S₁.obj S₂.obj 1) = 1` whenever
`arTransObj k S₁.obj ≅ S₂.obj` for regular simples `S₁, S₂`. -/
theorem finrank_ext_one_isRegularSimple_eq_one {k : Type (max u v w)} [Field k] [IsAlgClosed k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q,
      Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S₁ S₂ : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS₁ : isRegularSimple k (pathAlgebra k Q) S₁)
    (hS₂ : isRegularSimple k (pathAlgebra k Q) S₂) (he : Nonempty (arTransObj k S₁.obj ≅ S₂.obj)) :
    Module.finrank k (Ext.{max u v w} S₁.obj S₂.obj 1) = 1 := by
  have _ := instIsHereditaryPathAlgebra k Q
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  have hbij := G.mapExt_bijective_of_preservesProjectiveObjects S₁.obj S₂.obj 1
  have : FiniteDimensional k (Ext.{max u v w} (G.obj S₁.obj) (G.obj S₂.obj) 1) :=
    TauCeti.QuiverRep.finiteDimensional_ext_one.{max u v w, v, w, max u v w}
      (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q S₁.obj inferInstance)
      (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q S₂.obj inferInstance)
  have : FiniteDimensional k (Ext.{max u v w} S₁.obj S₂.obj 1) :=
    (LinearEquiv.ofBijective (G.mapExtLinearMap k S₁.obj S₂.obj 1) hbij).symm.finiteDimensional
  have hdu := (hereditaryARExtDualEquiv k S₁.obj S₂.obj).finrank_eq
  rw [Subspace.dual_finrank_eq] at hdu
  rw [← hdu]
  exact finrank_hom_isRegularSimple_eq_one_of_iso.{u, v, w} hS₂
    (isRegularSimple_arTransObj.{u, v, w} hS₁) ⟨he.some.symm⟩

/-- Euler form formula for finite-dimensional modules in
`ModuleCat.{max u v w} (pathAlgebra k Q)`. -/
theorem eulerForm_intDimVector_eq_finrank_hom_sub_finrank_ext_one {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (M N : ModuleCat.{max u v w} (pathAlgebra k Q))
    [FiniteDimensional k M] [FiniteDimensional k N] :
    TauCeti.eulerForm Q (intDimVector.{u, v, w} k Q M) (intDimVector.{u, v, w} k Q N) =
      (Module.finrank k (M ⟶ N) : ℤ) -
        (Module.finrank k (Ext.{max u v w} M N 1) : ℤ) := by
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  have hM : TauCeti.IsFinDim k Q (G.obj M) :=
    TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q M inferInstance
  have hN : TauCeti.IsFinDim k Q (G.obj N) :=
    TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q N inferInstance
  have heul := TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_ext_one.{max u v w, v, w,
    max u v w} hM hN
  have hhom : Module.finrank k (M ⟶ N) = Module.finrank k (G.obj M ⟶ G.obj N) :=
    (G.homLinearEquiv k M N).finrank_eq
  have hext : Module.finrank k (Ext.{max u v w} M N 1) =
      Module.finrank k (Ext.{max u v w} (G.obj M) (G.obj N) 1) :=
    (LinearEquiv.ofBijective (G.mapExtLinearMap k M N 1)
      (G.mapExt_bijective_of_preservesProjectiveObjects M N 1)).finrank_eq
  rw [← hhom, ← hext] at heul
  have hM_eq : (fun i ↦ (TauCeti.dimVector (G.obj M) i : ℤ)) = intDimVector.{u, v, w} k Q M :=
    funext fun i ↦ (intDimVector_apply.{u, v, w} M i).symm
  have hN_eq : (fun i ↦ (TauCeti.dimVector (G.obj N) i : ℤ)) = intDimVector.{u, v, w} k Q N :=
    funext fun i ↦ (intDimVector_apply.{u, v, w} N i).symm
  rw [hM_eq, hN_eq] at heul
  exact heul

end RegularSimpleTranslate

end PaperLib.RepresentationTheory.Quiver
