module

public import PaperLib.RepresentationTheory.Quiver.EuclideanDefect
public import PaperLib.RepresentationTheory.Quiver.EuclideanTame
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm

/-!
# Euclidean Defect Classification, Hom-Orthogonality, and Exact Regular Closure

For a finite Euclidean quiver `Q` and field `k`, this module characterizes the preprojective,
regular, and preinjective components of `(ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory`
via the sign of `euclideanDefect`, establishes Hom-orthogonality between components, proves that
`regularClass k (pathAlgebra k Q)` is an exact abelian subcategory, and gives concrete `ℚ`-witnesses
on the Kronecker quiver:

1. **Defect classification of Auslander–Reiten components**:
   `isPreprojectiveIndec_iff_defect_neg`, `isPreinjectiveIndec_iff_defect_pos`, and
   `isRegularIndec_iff_defect_zero`.
2. **Component Hom-orthogonality**:
   `subsingleton_hom_of_regular_of_preproj`, `subsingleton_hom_of_regularClass_of_preprojClass`,
   `subsingleton_hom_of_preinjClass_of_regularClass`,
   `subsingleton_hom_of_regularClass_of_projective`,
   `subsingleton_hom_of_injective_of_regularClass`, and `regularClass_iff_hom_orthogonal`.
3. **Abelian closure of `regularClass`**:
   `defect_eq_zero_of_regularClass` and closure instances (`ContainsZero`,
   `IsClosedUnderFiniteProducts`, `IsStableUnderRetracts`, `IsClosedUnderExtensions`,
   `IsClosedUnderKernels`, `IsClosedUnderCokernels`).
4. **Kronecker defect calculations**:
   `PaperLib.RepresentationTheory.Quiver.euclideanRadical_kronecker`.

## Main results

* `PaperLib.RepresentationTheory.Quiver.isPreprojectiveIndec_iff_defect_neg`,
  `PaperLib.RepresentationTheory.Quiver.isPreinjectiveIndec_iff_defect_pos`,
  `PaperLib.RepresentationTheory.Quiver.isRegularIndec_iff_defect_zero`,
  `PaperLib.RepresentationTheory.Quiver.regularClass_iff_hom_orthogonal`,
  `PaperLib.RepresentationTheory.Quiver.isClosedUnderExtensions_regularClass`,
  `PaperLib.RepresentationTheory.Quiver.isClosedUnderKernels_regularClass`,
  `PaperLib.RepresentationTheory.Quiver.isClosedUnderCokernels_regularClass`.

## References

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.1 and §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XI–XIII.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open _root_.RepresentationTheory.Quiver
open PaperLib.CategoryTheory.ObjectProperty
  (addClosure le_addClosure addClosure_iff biproduct_mem_addClosure)
open Function (iterate_succ_apply iterate_succ_apply' iterate_add_apply iterate_zero_apply)
open scoped BigOperators ZeroObject ModuleCat

namespace PaperLib.RepresentationTheory.Quiver

universe u v w

local instance instFinDimFullSubObjEuclClosure {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k Λ _).mp M.2

local instance instClosedUnderFiniteProductsFinDimEuclClosure (k Λ : Type u) [Field k] [Ring Λ]
    [Algebra k Λ] : (ModuleCat.finDimProp k Λ).IsClosedUnderFiniteProducts := .mk'

local instance instIsKrullSchmidtFinDimPropEuclClosure {k Λ : Type u} [Field k] [Ring Λ]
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

/-! ### 1. Full-Subcategory Infrastructure and Defect Classification -/

section DefectClassification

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

private noncomputable def biprodFinDimIso {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (X Y : (ModuleCat.finDimProp k Λ).FullSubcategory) : (X ⊞ Y).obj ≅ X.obj ⊞ Y.obj :=
  let _ : PreservesBinaryBiproducts (ModuleCat.finDimProp k Λ).ι :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  (ModuleCat.finDimProp k Λ).ι.mapBiprod X Y

private noncomputable def fullSubMapIso {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {X Y : (ModuleCat.finDimProp k Λ).FullSubcategory} (e : X ≅ Y) : X.obj ≅ Y.obj :=
  (ModuleCat.finDimProp k Λ).ι.mapIso e

private noncomputable def fullSubIsZeroIso {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {X : (ModuleCat.finDimProp k Λ).FullSubcategory} (hX : IsZero X) : X.obj ≅ 0 :=
  ((ModuleCat.finDimProp k Λ).ι.map_isZero hX).isoZero

private noncomputable def zeroBiprodIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasBinaryBiproducts C] (X : C) : (0 : C) ⊞ X ≅ X where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    refine biprod.hom_ext' _ _ (Subsingleton.elim _ _) ?_
    rw [← Category.assoc, biprod.inr_snd, Category.id_comp, Category.comp_id]
  inv_hom_id := by simp

private noncomputable def biprodZeroIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasBinaryBiproducts C] (X : C) : X ⊞ (0 : C) ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    refine biprod.hom_ext' _ _ ?_ (Subsingleton.elim _ _)
    rw [← Category.assoc, biprod.inl_fst, Category.id_comp, Category.comp_id]
  inv_hom_id := by simp

/-- A finite-dimensional `pathAlgebra k Q`-module over a Euclidean quiver `Q` is preprojective
indecomposable if and only if it is indecomposable and has strictly negative Euclidean defect. -/
theorem isPreprojectiveIndec_iff_defect_neg {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    isPreprojectiveIndec k (pathAlgebra k Q) M ↔
      Indecomposable M ∧ euclideanDefect Q (intDimVector.{u, v, w} k Q M.obj) < 0 := by
  classical
  rw [isPreprojectiveIndec_iff]
  refine ⟨fun ⟨hi, hex⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hneg⟩ ↦ ⟨hi, ?_⟩⟩
  · let t := Nat.find hex
    have ht : Projective ((arTransObj k)^[t] M.obj) := Nat.find_spec hex
    have hstep : ∀ s ≤ t, Indecomposable ((arTransObj k)^[s] M.obj) ∧
        euclideanDefect Q (intDimVector.{u, v, w} k Q ((arTransObj k)^[s] M.obj)) =
          euclideanDefect Q (intDimVector.{u, v, w} k Q M.obj) := fun s hs ↦ by
      induction s with
      | zero => exact ⟨(finMod_indec_iff M).mp hi, rfl⟩
      | succ s ih =>
        obtain ⟨his, hds⟩ := ih (Nat.le_of_succ_le hs)
        have : FiniteDimensional k ((arTransObj k)^[s] M.obj) :=
          finiteDimensional_iterate_arTransObj k s M.obj
        have hnP : ¬ Projective ((arTransObj k)^[s] M.obj) :=
          Nat.find_min hex (Nat.lt_of_succ_le hs)
        rw [iterate_succ_apply']
        exact ⟨(indecomposable_arTransObj_iff k _ his).mpr hnP, by
          rw [intDimVector_arTransObj_eq_coxeterTransform.{u, v, w} _ his hnP,
            euclideanDefect_coxeterTransform, hds]⟩
    obtain ⟨hit, hdt⟩ := hstep t (le_refl t)
    have : FiniteDimensional k ((arTransObj k)^[t] M.obj) :=
      finiteDimensional_iterate_arTransObj k t M.obj
    rw [← hdt]
    exact euclideanDefect_neg_of_indecomposable_projective.{u, v, w} _ hit
  · by_contra hno
    push Not at hno
    have hstep : ∀ s : ℕ, Indecomposable ((arTransObj k)^[s] M.obj) ∧
        intDimVector.{u, v, w} k Q ((arTransObj k)^[s] M.obj) =
          (coxeterTransform Q)^[s] (intDimVector.{u, v, w} k Q M.obj) := fun s ↦ by
      induction s with
      | zero => exact ⟨(finMod_indec_iff M).mp hi, rfl⟩
      | succ s ih =>
        obtain ⟨his, hds⟩ := ih
        have : FiniteDimensional k ((arTransObj k)^[s] M.obj) :=
          finiteDimensional_iterate_arTransObj k s M.obj
        rw [iterate_succ_apply', iterate_succ_apply']
        exact ⟨(indecomposable_arTransObj_iff k _ his).mpr (hno s), by
          rw [intDimVector_arTransObj_eq_coxeterTransform.{u, v, w} _ his (hno s), hds]⟩
    obtain ⟨m, c, _, hc, hm⟩ := coxeterTransform_pow_eq_add_smul_radical Q
    let i₀ := euclideanBaseVertex Q
    let d := intDimVector.{u, v, w} k Q M.obj
    let r := (d i₀).toNat + 1
    have hnonneg := intDimVector_nonneg.{u, v, w} ((arTransObj k)^[r * m] M.obj) i₀
    rw [(hstep (r * m)).2, coxeterTransform_mul_pow_eq_add hm] at hnonneg
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, i₀] at hnonneg
    rw [euclideanRadical_baseVertex, mul_one] at hnonneg
    change 0 ≤ d i₀ + (r : ℤ) * (c * euclideanDefect Q d) at hnonneg
    have h0 : 0 ≤ d i₀ := intDimVector_nonneg.{u, v, w} M.obj i₀
    have hlt : d i₀ < (r : ℤ) := by dsimp only [r]; omega
    have hcd : c * euclideanDefect Q d ≤ -1 := by nlinarith
    have hle : (r : ℤ) * (c * euclideanDefect Q d) ≤ -(r : ℤ) := by nlinarith
    linarith

/-- A finite-dimensional `pathAlgebra k Q`-module over a Euclidean quiver `Q` is preinjective
indecomposable if and only if it is indecomposable and has strictly positive Euclidean defect. -/
theorem isPreinjectiveIndec_iff_defect_pos {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    isPreinjectiveIndec k (pathAlgebra k Q) M ↔
      Indecomposable M ∧ 0 < euclideanDefect Q (intDimVector.{u, v, w} k Q M.obj) := by
  classical
  rw [isPreinjectiveIndec_iff]
  refine ⟨fun ⟨hi, hex⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hpos⟩ ↦ ⟨hi, ?_⟩⟩
  · let t := Nat.find hex
    have ht : Injective ((arInvTransObj k)^[t] M.obj) := Nat.find_spec hex
    have hstep : ∀ s ≤ t, Indecomposable ((arInvTransObj k)^[s] M.obj) ∧
        euclideanDefect Q (intDimVector.{u, v, w} k Q ((arInvTransObj k)^[s] M.obj)) =
          euclideanDefect Q (intDimVector.{u, v, w} k Q M.obj) := fun s hs ↦ by
      induction s with
      | zero => exact ⟨(finMod_indec_iff M).mp hi, rfl⟩
      | succ s ih =>
        obtain ⟨his, hds⟩ := ih (Nat.le_of_succ_le hs)
        have : FiniteDimensional k ((arInvTransObj k)^[s] M.obj) :=
          finiteDimensional_iterate_arInvTransObj k s M.obj
        have hnI : ¬ Injective ((arInvTransObj k)^[s] M.obj) :=
          Nat.find_min hex (Nat.lt_of_succ_le hs)
        rw [iterate_succ_apply']
        exact ⟨(indecomposable_arInvTransObj_iff k _ his).mpr hnI, by
          rw [intDimVector_arInvTransObj_eq_coxeterTransform_symm.{u, v, w} _ his hnI,
            euclideanDefect_coxeterTransform_symm, hds]⟩
    obtain ⟨hit, hdt⟩ := hstep t (le_refl t)
    have : FiniteDimensional k ((arInvTransObj k)^[t] M.obj) :=
      finiteDimensional_iterate_arInvTransObj k t M.obj
    rw [← hdt]
    exact euclideanDefect_pos_of_indecomposable_injective.{u, v, w} _ hit
  · by_contra hno
    push Not at hno
    have hstep : ∀ s : ℕ, Indecomposable ((arInvTransObj k)^[s] M.obj) ∧
        intDimVector.{u, v, w} k Q ((arInvTransObj k)^[s] M.obj) =
          ((coxeterTransform Q).symm)^[s] (intDimVector.{u, v, w} k Q M.obj) := fun s ↦ by
      induction s with
      | zero => exact ⟨(finMod_indec_iff M).mp hi, rfl⟩
      | succ s ih =>
        obtain ⟨his, hds⟩ := ih
        have : FiniteDimensional k ((arInvTransObj k)^[s] M.obj) :=
          finiteDimensional_iterate_arInvTransObj k s M.obj
        rw [iterate_succ_apply', iterate_succ_apply']
        exact ⟨(indecomposable_arInvTransObj_iff k _ his).mpr (hno s), by
          rw [intDimVector_arInvTransObj_eq_coxeterTransform_symm.{u, v, w} _ his (hno s), hds]⟩
    obtain ⟨m, c, _, hc, hm⟩ := coxeterTransform_pow_eq_add_smul_radical Q
    let i₀ := euclideanBaseVertex Q
    let d := intDimVector.{u, v, w} k Q M.obj
    let r := (d i₀).toNat + 1
    have hnonneg := intDimVector_nonneg.{u, v, w} ((arInvTransObj k)^[r * m] M.obj) i₀
    rw [(hstep (r * m)).2, coxeterTransform_symm_mul_pow_eq_sub hm] at hnonneg
    dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, i₀] at hnonneg
    rw [euclideanRadical_baseVertex, mul_one] at hnonneg
    change 0 ≤ d i₀ - (r : ℤ) * (c * euclideanDefect Q d) at hnonneg
    have h0 : 0 ≤ d i₀ := intDimVector_nonneg.{u, v, w} M.obj i₀
    have hlt : d i₀ < (r : ℤ) := by dsimp only [r]; omega
    have hcd : 1 ≤ c * euclideanDefect Q d := by nlinarith
    have hle : (r : ℤ) ≤ (r : ℤ) * (c * euclideanDefect Q d) := by nlinarith
    linarith

/-- A finite-dimensional `pathAlgebra k Q`-module over a Euclidean quiver `Q` is regular
indecomposable if and only if it is indecomposable and has Euclidean defect `0`. -/
theorem isRegularIndec_iff_defect_zero {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    isRegularIndec k (pathAlgebra k Q) M ↔
      Indecomposable M ∧ euclideanDefect Q (intDimVector.{u, v, w} k Q M.obj) = 0 := by
  simp only [isRegularIndec_iff]
  rw [isPreprojectiveIndec_iff_defect_neg.{u, v, w},
    isPreinjectiveIndec_iff_defect_pos.{u, v, w}]
  refine and_congr_right fun hi ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have h1' : ¬ euclideanDefect Q (intDimVector.{u, v, w} k Q M.obj) < 0 := fun hlt ↦ h1 ⟨hi, hlt⟩
    have h2' : ¬ 0 < euclideanDefect Q (intDimVector.{u, v, w} k Q M.obj) := fun hgt ↦ h2 ⟨hi, hgt⟩
    omega
  · exact ⟨fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega⟩

end DefectClassification

/-! ### 2. Hom-Orthogonality Between Auslander–Reiten Components -/

section ComponentOrthogonality

private lemma subsingleton_dual_iff_eucl {k : Type u} [Field k] {V : Type u} [AddCommGroup V]
    [Module k V] : Subsingleton (Module.Dual k V) ↔ Subsingleton V :=
  ⟨fun h ↦ ⟨fun x y ↦ by_contra fun hne ↦ let b := Module.Basis.ofVectorSpace k V
    let ⟨j, hj⟩ := Finsupp.ne_iff.mp fun h0 ↦ sub_ne_zero.mpr hne (b.repr.injective (h0.trans
      (map_zero _).symm))
    hj (congrArg (· (x - y)) (h.elim (b.coord j) 0))⟩,
   fun h ↦ ⟨fun _ _ ↦ LinearMap.ext fun x ↦ by simp [h.elim x 0]⟩⟩

private lemma injective_iff_projective_finDimDual_eucl (k : Type u) [Field k] {Λ : Type u}
    [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ] (M : ModuleCat.{u} Λ)
    [FiniteDimensional k M] :
    Injective M ↔ Module.Projective Λᵐᵒᵖ (ModuleCat.finDimDual k M) := by
  rw [← isZero_arInvTransObj_iff k M, arInvTransObj_def, ModuleCat.isZero_iff_subsingleton,
    (ModuleCat.finDimDualLeftEquiv k _).toEquiv.subsingleton_congr, subsingleton_dual_iff_eucl,
    ← ModuleCat.isZero_iff_subsingleton, isZero_arTransObj_iff k, IsProjective.iff_projective]

private lemma subsingleton_hom_not_preproj_proj {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {R : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hiR : Indecomposable R) (hdR : 0 ≤ euclideanDefect Q (intDimVector.{u, v, w} k Q R.obj))
    {P : ModuleCat.{max u v w} (pathAlgebra k Q)} [Projective P] :
    Subsingleton (R.obj ⟶ P) := by
  have := instIsHereditaryPathAlgebra k Q
  have hnP : ¬ Projective R.obj := fun hp ↦ by
    have hneg :=
      euclideanDefect_neg_of_indecomposable_projective.{u, v, w} R.obj ((finMod_indec_iff R).mp hiR)
    omega
  exact subsingleton_hom_of_not_projective_of_isHereditary ((finMod_indec_iff R).mp hiR) hnP

private lemma subsingleton_hom_not_preproj_of_preproj_aux {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] (t : ℕ) :
    ∀ {R P : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory},
      Indecomposable R → 0 ≤ euclideanDefect Q (intDimVector.{u, v, w} k Q R.obj) →
      Indecomposable P → Projective ((arTransObj k)^[t] P.obj) → Subsingleton (R.obj ⟶ P.obj) := by
  induction t with
  | zero =>
    intro R P hiR hdR _ hPP
    rw [iterate_zero_apply] at hPP
    exact subsingleton_hom_not_preproj_proj.{u, v, w} hiR hdR
  | succ t ih =>
    intro R P hiR hdR hiP hPP
    by_cases hP0 : Projective P.obj
    · exact subsingleton_hom_not_preproj_proj.{u, v, w} hiR hdR
    · have hnPR : ¬ Projective R.obj := fun hp ↦ by
        have hneg :=
          euclideanDefect_neg_of_indecomposable_projective.{u, v, w} R.obj
            ((finMod_indec_iff R).mp hiR)
        omega
      let R' := mkFinMod k (arTransObj k R.obj)
      let P' := mkFinMod k (arTransObj k P.obj)
      have hiR' : Indecomposable R' := (finMod_indec_iff _).mpr
        ((indecomposable_arTransObj_iff k R.obj ((finMod_indec_iff R).mp hiR)).mpr hnPR)
      have hiP' : Indecomposable P' := (finMod_indec_iff _).mpr
        ((indecomposable_arTransObj_iff k P.obj ((finMod_indec_iff P).mp hiP)).mpr hP0)
      have hPP' : Projective ((arTransObj k)^[t] P'.obj) := by
        change Projective ((arTransObj k)^[t] (arTransObj k P.obj))
        rwa [← iterate_succ_apply]
      have hdR' : 0 ≤ euclideanDefect Q (intDimVector.{u, v, w} k Q R'.obj) := by
        change 0 ≤ euclideanDefect Q (intDimVector.{u, v, w} k Q (arTransObj k R.obj))
        rw [intDimVector_arTransObj_eq_coxeterTransform.{u, v, w} _
            ((finMod_indec_iff R).mp hiR) hnPR,
          euclideanDefect_coxeterTransform]
        exact hdR
      have hsub := ih hiR' hdR' hiP' hPP'
      obtain ⟨eR⟩ := nonempty_iso_arInvTransObj_arTransObj k R.obj
        ((finMod_indec_iff R).mp hiR) hnPR
      have := instIsHereditaryPathAlgebra k Q
      have := instIsHereditaryPathAlgebraOp k Q
      have hsub' : Subsingleton (R'.obj ⟶ arTransObj k P.obj) := hsub
      have hadj : Subsingleton (arInvTransObj k R'.obj ⟶ P.obj) :=
        ((hereditaryARAdjEquiv k R'.obj P.obj).symm.toEquiv).subsingleton_congr.mp hsub'
      exact (eR.homCongr (Iso.refl P.obj)).subsingleton_congr.mp hadj

private lemma subsingleton_hom_inj_of_defect_nonpos {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {I : ModuleCat.{max u v w} (pathAlgebra k Q)} [FiniteDimensional k I] [Injective I]
    {R : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hiR : Indecomposable R) (hdR : euclideanDefect Q (intDimVector.{u, v, w} k Q R.obj) ≤ 0) :
    Subsingleton (I ⟶ R.obj) :=
  subsingleton_of_forall_eq 0 fun f ↦ by_contra fun hf ↦ by
    have := instIsHereditaryPathAlgebraOp k Q
    let im := LinearMap.range f.hom
    let M : ModuleCat.{max u v w} (pathAlgebra k Q) := ModuleCat.of (pathAlgebra k Q) im
    have : FiniteDimensional k M :=
      FiniteDimensional.of_injective (im.subtype.restrictScalars k) Subtype.val_injective
    let π : I ⟶ M := ModuleCat.ofHom f.hom.rangeRestrict
    let ι : M ⟶ R.obj := ModuleCat.ofHom im.subtype
    have : Mono ι := (ModuleCat.mono_iff_injective ι).mpr Subtype.val_injective
    have : Epi π := (ModuleCat.epi_iff_surjective π).mpr f.hom.surjective_rangeRestrict
    have : Module.Projective (pathAlgebra k Q)ᵐᵒᵖ (ModuleCat.finDimDual k I) :=
      (injective_iff_projective_finDimDual_eucl k I).mp inferInstance
    have : Module.Projective (pathAlgebra k Q)ᵐᵒᵖ
        (LinearMap.range (ModuleCat.finDimDualMap k π).hom) :=
      Ring.IsHereditary.projective_of_submodule' _
    have : Module.Projective (pathAlgebra k Q)ᵐᵒᵖ (ModuleCat.finDimDual k M) := .of_equiv
      (LinearEquiv.ofInjective _ ((ModuleCat.mono_iff_injective _).mp
        (ModuleCat.mono_finDimDualMap_of_epi k π))).symm
    have : Injective M := (injective_iff_projective_finDimDual_eucl k M).mpr inferInstance
    have hr : ι ≫ Injective.factorThru (𝟙 M) ι = 𝟙 M := Injective.comp_factorThru _ _
    rcases (indecomposable_iff_idempotent_eq_zero_or_id.mp ((finMod_indec_iff R).mp hiR)).2
        (Injective.factorThru (𝟙 M) ι ≫ ι) (by simp [reassoc_of% hr]) with hz | hid
    · apply hf
      change π ≫ ι = 0
      rw [← Category.id_comp ι, ← hr, Category.assoc ι _ ι, hz, comp_zero, comp_zero]
    · have : Injective R.obj :=
        Injective.of_iso ⟨ι, Injective.factorThru (𝟙 M) ι, hr, hid⟩ inferInstance
      have hpos :=
        euclideanDefect_pos_of_indecomposable_injective.{u, v, w} R.obj
          ((finMod_indec_iff R).mp hiR)
      omega

private lemma subsingleton_hom_preinj_of_defect_nonpos_aux {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] (t : ℕ) :
    ∀ {I R : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory},
      Indecomposable I → Injective ((arInvTransObj k)^[t] I.obj) →
      Indecomposable R → euclideanDefect Q (intDimVector.{u, v, w} k Q R.obj) ≤ 0 →
      Subsingleton (I.obj ⟶ R.obj) := by
  induction t with
  | zero =>
    intro I R _ hII hiR hdR
    rw [iterate_zero_apply] at hII
    exact subsingleton_hom_inj_of_defect_nonpos.{u, v, w} hiR hdR
  | succ t ih =>
    intro I R hiI hII hiR hdR
    by_cases hI0 : Injective I.obj
    · exact subsingleton_hom_inj_of_defect_nonpos.{u, v, w} hiR hdR
    · have hnIR : ¬ Injective R.obj := fun hI ↦ by
        have hpos :=
          euclideanDefect_pos_of_indecomposable_injective.{u, v, w} R.obj
            ((finMod_indec_iff R).mp hiR)
        omega
      let I' := mkFinMod k (arInvTransObj k I.obj)
      let R' := mkFinMod k (arInvTransObj k R.obj)
      have hiI' : Indecomposable I' := (finMod_indec_iff _).mpr
        ((indecomposable_arInvTransObj_iff k I.obj ((finMod_indec_iff I).mp hiI)).mpr hI0)
      have hiR' : Indecomposable R' := (finMod_indec_iff _).mpr
        ((indecomposable_arInvTransObj_iff k R.obj ((finMod_indec_iff R).mp hiR)).mpr hnIR)
      have hII' : Injective ((arInvTransObj k)^[t] I'.obj) := by
        change Injective ((arInvTransObj k)^[t] (arInvTransObj k I.obj))
        rwa [← iterate_succ_apply]
      have hdR' : euclideanDefect Q (intDimVector.{u, v, w} k Q R'.obj) ≤ 0 := by
        change euclideanDefect Q (intDimVector.{u, v, w} k Q (arInvTransObj k R.obj)) ≤ 0
        rw [intDimVector_arInvTransObj_eq_coxeterTransform_symm.{u, v, w} _
            ((finMod_indec_iff R).mp hiR) hnIR,
          euclideanDefect_coxeterTransform_symm]
        exact hdR
      have hsub := ih hiI' hII' hiR' hdR'
      obtain ⟨eR⟩ := nonempty_iso_arTransObj_arInvTransObj k R.obj ((finMod_indec_iff R).mp hiR)
        hnIR
      have := instIsHereditaryPathAlgebra k Q
      have := instIsHereditaryPathAlgebraOp k Q
      have hsub' : Subsingleton (arInvTransObj k I.obj ⟶ R'.obj) := hsub
      have hadj : Subsingleton (I.obj ⟶ arTransObj k R'.obj) :=
        ((hereditaryARAdjEquiv k I.obj R'.obj).toEquiv).subsingleton_congr.mp hsub'
      exact ((Iso.refl I.obj).homCongr eR).subsingleton_congr.mp hadj

private lemma subsingleton_hom_addClosure {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] {D₁ D₂ : ObjectProperty C}
    (hD : ∀ ⦃X Y : C⦄, D₁ X → D₂ Y → Subsingleton (X ⟶ Y))
    {X Y : C} (hX : addClosure D₁ X) (hY : addClosure D₂ Y) : Subsingleton (X ⟶ Y) := by
  obtain ⟨n, A, hA, ⟨rA⟩⟩ := (addClosure_iff D₁ X).mp hX
  obtain ⟨m, B, hB, ⟨rB⟩⟩ := (addClosure_iff D₂ Y).mp hY
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  have h0 : rA.r ≫ f ≫ rB.i = 0 := biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ by
    simpa using (hD (hA i) (hB j)).elim (biproduct.ι A i ≫ (rA.r ≫ f ≫ rB.i) ≫ biproduct.π B j) 0
  calc
    f = (rA.i ≫ rA.r) ≫ f ≫ (rB.i ≫ rB.r) := by
      rw [rA.retract, rB.retract, Category.id_comp, Category.comp_id]
    _ = rA.i ≫ (rA.r ≫ f ≫ rB.i) ≫ rB.r := by simp only [Category.assoc]
    _ = 0 := by rw [h0, zero_comp, comp_zero]

/-- There are no nonzero morphisms from a regular indecomposable module to a preprojective
indecomposable module. -/
theorem subsingleton_hom_of_regular_of_preproj {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {R P : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hR : isRegularIndec k (pathAlgebra k Q) R)
    (hP : isPreprojectiveIndec k (pathAlgebra k Q) P) :
    Subsingleton (R ⟶ P) := by
  have ⟨hiR, hdR⟩ := (isRegularIndec_iff_defect_zero.{u, v, w} R).mp hR
  rw [isPreprojectiveIndec_iff] at hP
  obtain ⟨t, ht⟩ := hP.2
  have hsub :=
    subsingleton_hom_not_preproj_of_preproj_aux.{u, v, w} t hiR (le_of_eq hdR.symm) hP.1 ht
  exact ⟨fun f g ↦ fm_ext (hsub.elim f.hom g.hom)⟩

/-- There are no nonzero morphisms from `regularClass` to `preprojClass`. -/
theorem subsingleton_hom_of_regularClass_of_preprojClass {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q]
    {R P : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hR : regularClass k (pathAlgebra k Q) R)
    (hP : preprojClass k (pathAlgebra k Q) P) :
    Subsingleton (R ⟶ P) :=
  subsingleton_hom_addClosure
    (fun _ _ h1 h2 ↦ subsingleton_hom_of_regular_of_preproj.{u, v, w} h1 h2) hR hP

/-- There are no nonzero morphisms from `preinjClass` to `regularClass`. -/
theorem subsingleton_hom_of_preinjClass_of_regularClass {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q]
    {I R : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hI : preinjClass k (pathAlgebra k Q) I)
    (hR : regularClass k (pathAlgebra k Q) R) :
    Subsingleton (I ⟶ R) :=
  subsingleton_hom_addClosure (fun I₀ R₀ h1 h2 ↦ by
    have ⟨hiR, hdR⟩ := (isRegularIndec_iff_defect_zero.{u, v, w} R₀).mp h2
    rw [isPreinjectiveIndec_iff] at h1
    obtain ⟨t, ht⟩ := h1.2
    have hsub := subsingleton_hom_preinj_of_defect_nonpos_aux.{u, v, w} t h1.1 ht hiR (le_of_eq hdR)
    exact ⟨fun f g ↦ fm_ext (hsub.elim f.hom g.hom)⟩) hI hR

private lemma biproduct_total_hom {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]
    {n : ℕ} (A : Fin n → (ModuleCat.finDimProp k Λ).FullSubcategory) :
    ∑ i : Fin n, (biproduct.π A i).hom ≫ (biproduct.ι A i).hom = 𝟙 (⨁ A).obj := by
  have htot := congrArg InducedCategory.Hom.hom (biproduct.total (f := A))
  rwa [show (∑ i : Fin n, biproduct.π A i ≫ biproduct.ι A i).hom =
      ∑ i : Fin n, (biproduct.π A i).hom ≫ (biproduct.ι A i).hom from by
    simpa using (ModuleCat.finDimProp k Λ).ι.map_sum
      (fun i ↦ biproduct.π A i ≫ biproduct.ι A i) Finset.univ] at htot

/-- There are no nonzero morphisms from any module in `regularClass` to any projective module. -/
theorem subsingleton_hom_of_regularClass_of_projective {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q]
    {R : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hR : regularClass k (pathAlgebra k Q) R)
    {P : ModuleCat.{max u v w} (pathAlgebra k Q)} [Projective P] :
    Subsingleton (R.obj ⟶ P) := by
  obtain ⟨n, A, hA, ⟨ret⟩⟩ := (addClosure_iff (isRegularIndec k (pathAlgebra k Q)) R).mp hR
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  have hcomp_zero (i : Fin n) : (biproduct.ι A i).hom ≫ ret.r.hom ≫ f = 0 := by
    have ⟨hiA, hd⟩ := (isRegularIndec_iff_defect_zero.{u, v, w} (A i)).mp (hA i)
    exact (subsingleton_hom_not_preproj_proj.{u, v, w} hiA (le_of_eq hd.symm)).elim _ 0
  have hr_zero : ret.r.hom ≫ f = 0 := by
    rw [← Category.id_comp (ret.r.hom ≫ f), ← biproduct_total_hom A, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Category.assoc, hcomp_zero i, comp_zero]
  have hret : ret.i.hom ≫ ret.r.hom = 𝟙 R.obj := congrArg InducedCategory.Hom.hom ret.retract
  rw [← Category.id_comp f, ← hret, Category.assoc, hr_zero, comp_zero]

/-- There are no nonzero morphisms from any finite-dimensional injective module to any module in
`regularClass`. -/
theorem subsingleton_hom_of_injective_of_regularClass {k : Type (max u v w)} [Field k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q]
    {I : ModuleCat.{max u v w} (pathAlgebra k Q)} [FiniteDimensional k I] [Injective I]
    {R : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hR : regularClass k (pathAlgebra k Q) R) :
    Subsingleton (I ⟶ R.obj) := by
  obtain ⟨n, A, hA, ⟨ret⟩⟩ := (addClosure_iff (isRegularIndec k (pathAlgebra k Q)) R).mp hR
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  have hcomp_zero (i : Fin n) : (f ≫ ret.i.hom) ≫ (biproduct.π A i).hom = 0 := by
    have ⟨hiA, hd⟩ := (isRegularIndec_iff_defect_zero.{u, v, w} (A i)).mp (hA i)
    exact (subsingleton_hom_inj_of_defect_nonpos.{u, v, w} hiA (le_of_eq hd)).elim _ 0
  have hi_zero : f ≫ ret.i.hom = 0 := by
    rw [← Category.comp_id (f ≫ ret.i.hom), ← biproduct_total_hom A, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [← Category.assoc, hcomp_zero i, zero_comp]
  have hret : ret.i.hom ≫ ret.r.hom = 𝟙 R.obj := congrArg InducedCategory.Hom.hom ret.retract
  rw [← Category.comp_id f, ← hret, ← Category.assoc, hi_zero, zero_comp]

end ComponentOrthogonality

/-! ### 3. Abelian Closure of `regularClass` -/

section RegularAbelianClosure

private lemma ks_dec_eucl {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (X : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    ∃ (n : ℕ) (A : Fin n → (ModuleCat.finDimProp k Λ).FullSubcategory) (_ : X ≅ ⨁ A),
      (∀ i, Indecomposable (A i)) ∧ ∀ i, Nonempty (Retract (A i) X) :=
  let ⟨n, A, hl, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  ⟨n, A, e, fun i ↦ (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).mpr (hl i),
    fun i ↦ ⟨⟨biproduct.ι A i ≫ e.inv, e.hom ≫ biproduct.π A i, by simp⟩⟩⟩

private lemma indec_addClosure_eucl {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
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

private lemma defect_biproduct_finDim {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {n : ℕ} (A : Fin n → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    euclideanDefect Q (intDimVector.{u, v, w} k Q (⨁ A).obj) =
      ∑ i : Fin n, euclideanDefect Q (intDimVector.{u, v, w} k Q (A i).obj) := by
  induction n with
  | zero =>
    have hz : IsZero (⨁ A) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ fun i ↦ i.elim0)
    rw [euclideanDefect_intDimVector_eq_of_iso.{u, v, w} (fullSubIsZeroIso hz),
      intDimVector_zero_eq.{u, v, w}, euclideanDefect_zero]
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
    rw [euclideanDefect_intDimVector_eq_of_iso.{u, v, w} hobj,
      euclideanDefect_intDimVector_biprod.{u, v, w}, ih A', Fin.sum_univ_castSucc]

private lemma isZero_of_addClosure_strict_defect {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {P₀ : ObjectProperty ((ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)}
    [P₀.IsClosedUnderIsomorphisms]
    (hInd : ∀ ⦃Z⦄, P₀ Z → Indecomposable Z)
    (hsign : (∀ ⦃Z⦄, P₀ Z → euclideanDefect Q (intDimVector.{u, v, w} k Q Z.obj) < 0) ∨
      (∀ ⦃Z⦄, P₀ Z → 0 < euclideanDefect Q (intDimVector.{u, v, w} k Q Z.obj)))
    {X : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hX : addClosure P₀ X) (hdef : euclideanDefect Q (intDimVector.{u, v, w} k Q X.obj) = 0) :
    IsZero X := by
  obtain ⟨n, A, e, hiA, hret⟩ := ks_dec_eucl X
  have hmem (i : Fin n) : P₀ (A i) :=
    indec_addClosure_eucl hInd (hiA i) ((addClosure P₀).prop_of_retract (hret i).some hX)
  have hsum : ∑ i : Fin n, euclideanDefect Q (intDimVector.{u, v, w} k Q (A i).obj) = 0 := by
    rw [← defect_biproduct_finDim.{u, v, w} A,
      ← euclideanDefect_intDimVector_eq_of_iso.{u, v, w} (fullSubMapIso e)]
    exact hdef
  have hempty : IsEmpty (Fin n) := ⟨fun i ↦ by
    rcases hsign with hneg | hpos
    · have h0 := Finset.sum_neg' (fun j _ ↦ le_of_lt (hneg (hmem j)))
        ⟨i, Finset.mem_univ i, hneg (hmem i)⟩
      omega
    · have h0 := Finset.sum_pos' (fun j _ ↦ le_of_lt (hpos (hmem j)))
        ⟨i, Finset.mem_univ i, hpos (hmem i)⟩
      omega⟩
  exact ((IsZero.iff_id_eq_zero _).mpr
    (biproduct.hom_ext' _ _ fun i ↦ (hempty.false i).elim)).of_iso e

/-- Every module in `regularClass k (pathAlgebra k Q)` has Euclidean defect `0`. -/
theorem defect_eq_zero_of_regularClass {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {X : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hX : regularClass k (pathAlgebra k Q) X) :
    euclideanDefect Q (intDimVector.{u, v, w} k Q X.obj) = 0 := by
  obtain ⟨n, A, e, hiA, hret⟩ := ks_dec_eucl X
  rw [euclideanDefect_intDimVector_eq_of_iso.{u, v, w} (fullSubMapIso e),
    defect_biproduct_finDim.{u, v, w} A]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmem := indec_addClosure_eucl (fun _ h ↦ ((isRegularIndec_iff _ _ _).mp h).1) (hiA i)
    ((regularClass k (pathAlgebra k Q)).prop_of_retract (hret i).some hX)
  exact ((isRegularIndec_iff_defect_zero.{u, v, w} (A i)).mp hmem).2

/-- A finite-dimensional `pathAlgebra k Q`-module lies in `regularClass` if and only if it has no
nonzero morphisms to `preprojClass` and no nonzero morphisms from `preinjClass`. -/
theorem regularClass_iff_hom_orthogonal {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (X : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    regularClass k (pathAlgebra k Q) X ↔
      (∀ P, preprojClass k (pathAlgebra k Q) P → Subsingleton (X ⟶ P)) ∧
      (∀ I, preinjClass k (pathAlgebra k Q) I → Subsingleton (I ⟶ X)) := by
  refine ⟨fun hX ↦ ⟨fun P hP ↦ subsingleton_hom_of_regularClass_of_preprojClass.{u, v, w} hX hP,
      fun I hI ↦ subsingleton_hom_of_preinjClass_of_regularClass.{u, v, w} hI hX⟩,
    fun ⟨hL, hR⟩ ↦ ?_⟩
  obtain ⟨X_P, X_R, X_Q, hP, hR', hQ, ⟨e⟩⟩ := exists_biprod_iso_preproj_regular_preinj X
  have hXP0 : IsZero X_P := by
    let ι : X_P ⟶ X := (biprod.inl ≫ biprod.inl) ≫ e.inv
    let π : X ⟶ X_P := e.hom ≫ biprod.fst ≫ biprod.fst
    have hcomp : ι ≫ π = 𝟙 X_P := by simp [ι, π]
    rw [(hL X_P hP).elim π 0, comp_zero] at hcomp
    exact (IsZero.iff_id_eq_zero X_P).mpr hcomp.symm
  have hXQ0 : IsZero X_Q := by
    let ι : X_Q ⟶ X := biprod.inr ≫ e.inv
    let π : X ⟶ X_Q := e.hom ≫ biprod.snd
    have hcomp : ι ≫ π = 𝟙 X_Q := by simp [ι, π]
    rw [(hR X_Q hQ).elim ι 0, zero_comp] at hcomp
    exact (IsZero.iff_id_eq_zero X_Q).mpr hcomp.symm
  have eR : X ≅ X_R := e ≪≫
    biprod.mapIso (biprod.mapIso hXP0.isoZero (Iso.refl X_R) ≪≫ zeroBiprodIso X_R)
      hXQ0.isoZero ≪≫
    biprodZeroIso X_R
  exact (regularClass k (pathAlgebra k Q)).prop_of_iso eR.symm hR'

/-- `regularClass k (pathAlgebra k Q)` is closed under extensions. -/
theorem isClosedUnderExtensions_regularClass (k : Type (max u v w)) [Field k] (Q : Type v)
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    (regularClass k (pathAlgebra k Q)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := hS.mono_f
    have := hS.epi_g
    rw [regularClass_iff_hom_orthogonal.{u, v, w}] at h₁ h₃ ⊢
    refine ⟨fun P hP ↦ subsingleton_of_forall_eq 0 fun f ↦ ?_,
        fun I hI ↦ subsingleton_of_forall_eq 0 fun f ↦ ?_⟩
    · obtain ⟨g, rfl⟩ := hS.exact.desc' f ((h₁.1 P hP).elim _ 0)
      rw [(h₃.1 P hP).elim g 0, comp_zero]
    · obtain ⟨g, rfl⟩ := hS.exact.lift' f ((h₃.2 I hI).elim _ 0)
      rw [(h₁.2 I hI).elim g 0, zero_comp]

private lemma regularClass_image_decomp {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {X₁ X₂ : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (f : X₁ ⟶ X₂) (hX₁ : regularClass k (pathAlgebra k Q) X₁)
    (hX₂ : regularClass k (pathAlgebra k Q) X₂) :
    ∃ (I : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
      (π : X₁ ⟶ I) (ι : I ⟶ X₂),
      Epi π ∧ Mono ι ∧ Epi π.hom ∧ Mono ι.hom ∧ π ≫ ι = f ∧
        regularClass k (pathAlgebra k Q) I := by
  let Λ := pathAlgebra k Q
  let im := LinearMap.range f.hom.hom
  let I_mod : ModuleCat.{max u v w} Λ := ModuleCat.of Λ im
  have : FiniteDimensional k I_mod :=
    FiniteDimensional.of_injective (im.subtype.restrictScalars k) Subtype.val_injective
  let I := mkFinMod k I_mod
  let π : X₁ ⟶ I := fmHom (ModuleCat.ofHom f.hom.hom.rangeRestrict)
  let ι : I ⟶ X₂ := fmHom (ModuleCat.ofHom im.subtype)
  have hπ_epi_mod : Epi π.hom :=
    (ModuleCat.epi_iff_surjective _).mpr f.hom.hom.surjective_rangeRestrict
  have hι_mono_mod : Mono ι.hom := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  have hπ_epi : Epi π := ⟨fun _ _ heq ↦ fm_ext ((cancel_epi π.hom).mp (congrArg (·.hom) heq))⟩
  have hι_mono : Mono ι := ⟨fun _ _ heq ↦ fm_ext ((cancel_mono ι.hom).mp (congrArg (·.hom) heq))⟩
  have hfac : π ≫ ι = f := fm_ext (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  have hI_reg : regularClass k Λ I := by
    rw [regularClass_iff_hom_orthogonal.{u, v, w}]
    refine ⟨fun P hP ↦ subsingleton_of_forall_eq 0 fun h ↦ (cancel_epi π).mp
        ((subsingleton_hom_of_regularClass_of_preprojClass.{u, v, w} hX₁ hP).elim (π ≫ h) 0 |>.trans
          comp_zero.symm),
      fun J hJ ↦ subsingleton_of_forall_eq 0 fun h ↦ (cancel_mono ι).mp
        ((subsingleton_hom_of_preinjClass_of_regularClass.{u, v, w} hJ hX₂).elim (h ≫ ι) 0 |>.trans
          zero_comp.symm)⟩
  exact ⟨I, π, ι, hπ_epi, hι_mono, hπ_epi_mod, hι_mono_mod, hfac, hI_reg⟩

private lemma fullSub_shortComplex_shortExact_map_of_kernel {k : Type u} [Field k] {Λ : Type u}
    [Ring Λ] [Algebra k Λ] {X₁ X₂ I : (ModuleCat.finDimProp k Λ).FullSubcategory}
    {f : X₁ ⟶ X₂} {kf : KernelFork f} (hkf : IsLimit kf)
    {π : X₁ ⟶ I} {ι : I ⟶ X₂} (hπ_epi : Epi π.hom) (_ : Mono ι.hom)
    (hfac : π ≫ ι = f) (hz : Fork.ι kf ≫ π = 0) :
    (ShortComplex.mk (Fork.ι kf).hom π.hom (congrArg (·.hom) hz)).ShortExact := by
  let ι_fin := (ModuleCat.finDimProp k Λ).ι
  have := (ModuleCat.finDimProp k Λ).preservesKernels_ι f
  let kf_raw : KernelFork f := KernelFork.ofι (Fork.ι kf) (KernelFork.condition kf)
  have hkf_raw : IsLimit kf_raw :=
    IsLimit.ofIsoLimit hkf (Fork.ext (Iso.refl _) (by simp [kf_raw]))
  have hkf_mod :
      IsLimit (KernelFork.ofι (Fork.ι kf).hom (congrArg (·.hom) (KernelFork.condition kf))) :=
    KernelFork.mapIsLimit kf_raw hkf_raw ι_fin
  have hmono_k : Mono (Fork.ι kf).hom := Fork.IsLimit.mono hkf_mod
  refine { mono_f := hmono_k, epi_g := hπ_epi, exact := ?_ }
  let kf_short : KernelFork π.hom := KernelFork.ofι (Fork.ι kf).hom (congrArg (·.hom) hz)
  have hsf : ∀ s : KernelFork π.hom, s.ι ≫ f.hom = 0 := fun s ↦ by
    have hs : s.ι ≫ π.hom = 0 := KernelFork.condition s
    rw [← hfac]; change s.ι ≫ π.hom ≫ ι.hom = 0; rw [← Category.assoc, hs, zero_comp]
  refine ShortComplex.exact_of_f_is_kernel _
    (Fork.IsLimit.mk kf_short
      (fun s ↦ (Fork.IsLimit.lift' hkf_mod s.ι (hsf s)).1)
      (fun s ↦ (Fork.IsLimit.lift' hkf_mod s.ι (hsf s)).2)
      (fun s m hm ↦ (cancel_mono (Fork.ι kf).hom).mp (hm.trans
        ((Fork.IsLimit.lift' hkf_mod s.ι (hsf s)).2.symm))))

private lemma fullSub_shortComplex_shortExact_map_of_cokernel {k : Type u} [Field k] {Λ : Type u}
    [Ring Λ] [Algebra k Λ] {X₁ X₂ I : (ModuleCat.finDimProp k Λ).FullSubcategory}
    {f : X₁ ⟶ X₂} {cf : CokernelCofork f} (hcf : IsColimit cf)
    {π : X₁ ⟶ I} {ι : I ⟶ X₂} (_ : Epi π.hom) (hι_mono : Mono ι.hom)
    (hfac : π ≫ ι = f) (hz : ι ≫ Cofork.π cf = 0) :
    (ShortComplex.mk ι.hom (Cofork.π cf).hom (congrArg (·.hom) hz)).ShortExact := by
  let ι_fin := (ModuleCat.finDimProp k Λ).ι
  have := (ModuleCat.finDimProp k Λ).preservesCokernels_ι f
  let cf_raw : CokernelCofork f := CokernelCofork.ofπ (Cofork.π cf) (CokernelCofork.condition cf)
  have hcf_raw : IsColimit cf_raw :=
    IsColimit.ofIsoColimit hcf (Cofork.ext (Iso.refl _) (by simp [cf_raw]))
  have hcf_mod :
      IsColimit (CokernelCofork.ofπ (Cofork.π cf).hom
        (congrArg (·.hom) (CokernelCofork.condition cf))) :=
    CokernelCofork.mapIsColimit cf_raw hcf_raw ι_fin
  have hepi_c : Epi (Cofork.π cf).hom := Cofork.IsColimit.epi hcf_mod
  refine { mono_f := hι_mono, epi_g := hepi_c, exact := ?_ }
  let cf_short : CokernelCofork ι.hom := CokernelCofork.ofπ (Cofork.π cf).hom (congrArg (·.hom) hz)
  have hsf : ∀ s : CokernelCofork ι.hom, f.hom ≫ s.π = 0 ≫ s.π := fun s ↦ by
    have hs : ι.hom ≫ s.π = 0 := CokernelCofork.condition s
    rw [zero_comp, ← hfac]; change (π.hom ≫ ι.hom) ≫ s.π = 0; rw [Category.assoc, hs, comp_zero]
  refine ShortComplex.exact_of_g_is_cokernel _
    (Cofork.IsColimit.mk cf_short
      (fun s ↦ (Cofork.IsColimit.desc' hcf_mod s.π (hsf s)).1)
      (fun s ↦ (Cofork.IsColimit.desc' hcf_mod s.π (hsf s)).2)
      (fun s m hm ↦ (cancel_epi (Cofork.π cf).hom).mp (hm.trans
        ((Cofork.IsColimit.desc' hcf_mod s.π (hsf s)).2.symm))))

/-- `regularClass k (pathAlgebra k Q)` is closed under kernels. -/
theorem isClosedUnderKernels_regularClass (k : Type (max u v w)) [Field k] (Q : Type v)
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    (regularClass k (pathAlgebra k Q)).IsClosedUnderKernels := by
  refine ⟨fun {M} hK ↦ ?_⟩
  cases hK with
  | @of_isLimit X₁ X₂ f kf hkf hf =>
    obtain ⟨hX₁, hX₂⟩ := hf
    let Λ := pathAlgebra k Q
    obtain ⟨I, π, ι, _, hι_mono, hπ_epi_mod, hι_mono_mod, hfac, hI_reg⟩ :=
      regularClass_image_decomp.{u, v, w} f hX₁ hX₂
    have := hι_mono
    have hz : Fork.ι kf ≫ π = 0 :=
      (cancel_mono ι).mp (by rw [Category.assoc, hfac, KernelFork.condition, zero_comp])
    have hSE := fullSub_shortComplex_shortExact_map_of_kernel hkf hπ_epi_mod hι_mono_mod hfac hz
    have hdef_se := euclideanDefect_intDimVector_shortExact.{u, v, w} hSE
    rw [defect_eq_zero_of_regularClass.{u, v, w} hX₁,
      defect_eq_zero_of_regularClass.{u, v, w} hI_reg, add_zero] at hdef_se
    have hdefK : euclideanDefect Q (intDimVector.{u, v, w} k Q kf.pt.obj) = 0 := hdef_se.symm
    obtain ⟨K_P, K_R, K_Q, hKP, hKR, hKQ, ⟨e⟩⟩ := exists_biprod_iso_preproj_regular_preinj kf.pt
    have : Mono (Fork.ι kf) := Fork.IsLimit.mono hkf
    have hKQ0 : IsZero K_Q := by
      let jQ : K_Q ⟶ kf.pt := biprod.inr ≫ e.inv
      let pQ : kf.pt ⟶ K_Q := e.hom ≫ biprod.snd
      have hjp : jQ ≫ pQ = 𝟙 K_Q := by simp [jQ, pQ]
      have hj0 : jQ = 0 := (cancel_mono (Fork.ι kf)).mp
        ((subsingleton_hom_of_preinjClass_of_regularClass.{u, v, w} hKQ hX₁).elim
          (jQ ≫ Fork.ι kf) 0 |>.trans zero_comp.symm)
      rw [hj0, zero_comp] at hjp
      exact (IsZero.iff_id_eq_zero K_Q).mpr hjp.symm
    have hobj1 : kf.pt.obj ≅ (K_P ⊞ K_R).obj ⊞ K_Q.obj :=
      fullSubMapIso e ≪≫ biprodFinDimIso (K_P ⊞ K_R) K_Q
    have hdef_split := euclideanDefect_intDimVector_eq_of_iso.{u, v, w} hobj1
    rw [euclideanDefect_intDimVector_biprod.{u, v, w},
      euclideanDefect_intDimVector_eq_of_iso.{u, v, w} (biprodFinDimIso K_P K_R),
      euclideanDefect_intDimVector_biprod.{u, v, w}, hdefK,
      defect_eq_zero_of_regularClass.{u, v, w} hKR, add_zero,
      euclideanDefect_intDimVector_eq_of_iso.{u, v, w} (fullSubIsZeroIso hKQ0),
      intDimVector_zero_eq.{u, v, w}, euclideanDefect_zero, add_zero] at hdef_split
    have hKP0 : IsZero K_P := isZero_of_addClosure_strict_defect.{u, v, w}
      (fun _ h ↦ ((isPreprojectiveIndec_iff _ _ _).mp h).1)
      (Or.inl fun _ h ↦ ((isPreprojectiveIndec_iff_defect_neg.{u, v, w} _).mp h).2)
      hKP hdef_split.symm
    have eR : kf.pt ≅ K_R := e ≪≫
      biprod.mapIso (biprod.mapIso hKP0.isoZero (Iso.refl K_R) ≪≫ zeroBiprodIso K_R)
        hKQ0.isoZero ≪≫
      biprodZeroIso K_R
    exact (regularClass k Λ).prop_of_iso eR.symm hKR

/-- `regularClass k (pathAlgebra k Q)` is closed under cokernels. -/
theorem isClosedUnderCokernels_regularClass (k : Type (max u v w)) [Field k] (Q : Type v)
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q] :
    (regularClass k (pathAlgebra k Q)).IsClosedUnderCokernels := by
  refine ⟨fun {M} hC ↦ ?_⟩
  cases hC with
  | @of_isColimit X₁ X₂ f cf hcf hf =>
    obtain ⟨hX₁, hX₂⟩ := hf
    let Λ := pathAlgebra k Q
    obtain ⟨I, π, ι, hπ_epi, _, hπ_epi_mod, hι_mono_mod, hfac, hI_reg⟩ :=
      regularClass_image_decomp.{u, v, w} f hX₁ hX₂
    have := hπ_epi
    have hz : ι ≫ Cofork.π cf = 0 :=
      (cancel_epi π).mp (by rw [← Category.assoc, hfac, CokernelCofork.condition, comp_zero])
    have hSE := fullSub_shortComplex_shortExact_map_of_cokernel hcf hπ_epi_mod hι_mono_mod hfac hz
    have hdef_se := euclideanDefect_intDimVector_shortExact.{u, v, w} hSE
    rw [defect_eq_zero_of_regularClass.{u, v, w} hX₂,
      defect_eq_zero_of_regularClass.{u, v, w} hI_reg, zero_add] at hdef_se
    have hdefC : euclideanDefect Q (intDimVector.{u, v, w} k Q cf.pt.obj) = 0 := hdef_se.symm
    obtain ⟨C_P, C_R, C_Q, hCP, hCR, hCQ, ⟨e⟩⟩ := exists_biprod_iso_preproj_regular_preinj cf.pt
    have : Epi (Cofork.π cf) := Cofork.IsColimit.epi hcf
    have hCP0 : IsZero C_P := by
      let jP : C_P ⟶ cf.pt := (biprod.inl ≫ biprod.inl) ≫ e.inv
      let pP : cf.pt ⟶ C_P := e.hom ≫ biprod.fst ≫ biprod.fst
      have hjp : jP ≫ pP = 𝟙 C_P := by simp [jP, pP]
      have hp0 : pP = 0 := (cancel_epi (Cofork.π cf)).mp
        ((subsingleton_hom_of_regularClass_of_preprojClass.{u, v, w} hX₂ hCP).elim
          (Cofork.π cf ≫ pP) 0 |>.trans comp_zero.symm)
      rw [hp0, comp_zero] at hjp
      exact (IsZero.iff_id_eq_zero C_P).mpr hjp.symm
    have hobj1 : cf.pt.obj ≅ (C_P ⊞ C_R).obj ⊞ C_Q.obj :=
      fullSubMapIso e ≪≫ biprodFinDimIso (C_P ⊞ C_R) C_Q
    have hdef_split := euclideanDefect_intDimVector_eq_of_iso.{u, v, w} hobj1
    rw [euclideanDefect_intDimVector_biprod.{u, v, w},
      euclideanDefect_intDimVector_eq_of_iso.{u, v, w} (biprodFinDimIso C_P C_R),
      euclideanDefect_intDimVector_biprod.{u, v, w}, hdefC,
      defect_eq_zero_of_regularClass.{u, v, w} hCR, add_zero,
      euclideanDefect_intDimVector_eq_of_iso.{u, v, w} (fullSubIsZeroIso hCP0),
      intDimVector_zero_eq.{u, v, w}, euclideanDefect_zero, zero_add] at hdef_split
    have hCQ0 : IsZero C_Q := isZero_of_addClosure_strict_defect.{u, v, w}
      (fun _ h ↦ ((isPreinjectiveIndec_iff _ _ _).mp h).1)
      (Or.inr fun _ h ↦ ((isPreinjectiveIndec_iff_defect_pos.{u, v, w} _).mp h).2)
      hCQ hdef_split.symm
    have eR : cf.pt ≅ C_R := e ≪≫
      biprod.mapIso (biprod.mapIso hCP0.isoZero (Iso.refl C_R) ≪≫ zeroBiprodIso C_R)
        hCQ0.isoZero ≪≫
      biprodZeroIso C_R
    exact (regularClass k Λ).prop_of_iso eR.symm hCR

end RegularAbelianClosure

/-! ### 4. Concrete Kronecker Defect Witnesses -/

section KroneckerWitnesses

/-- Every vertex of the Kronecker quiver `Kronecker (Fin 2)` has `euclideanRadical = 1`. -/
theorem euclideanRadical_kronecker (v : TauCeti.Quiver.Kronecker (Fin 2)) :
    euclideanRadical (TauCeti.Quiver.Kronecker (Fin 2)) v = 1 := by
  have heq :
      euclideanRadical (TauCeti.Quiver.Kronecker (Fin 2)) .src =
        euclideanRadical (TauCeti.Quiver.Kronecker (Fin 2)) .tgt :=
    (TauCeti.Quiver.Kronecker.titsForm_eq_zero_iff (Fintype.card_fin 2)
      (euclideanRadical (TauCeti.Quiver.Kronecker (Fin 2)))).mp
      (titsForm_euclideanRadical (TauCeti.Quiver.Kronecker (Fin 2)))
  have hbase :
      euclideanRadical (TauCeti.Quiver.Kronecker (Fin 2))
        (euclideanBaseVertex (TauCeti.Quiver.Kronecker (Fin 2))) = 1 :=
    euclideanRadical_baseVertex (TauCeti.Quiver.Kronecker (Fin 2))
  cases hbv : euclideanBaseVertex (TauCeti.Quiver.Kronecker (Fin 2)) <;> cases v <;>
    simp_all

/-- Concrete witnesses over `ℚ` on `TauCeti.Quiver.Kronecker (Fin 2)`:
- the Euclidean radical is `(1, 1)`;
- `indecProjModule ℚ (Kronecker (Fin 2)) .tgt` is preprojective indecomposable with
  `euclideanDefect = -1 < 0`;
- `indecInjModule ℚ (Kronecker (Fin 2)) .src` is preinjective indecomposable with
  `euclideanDefect = 1 > 0`;
- the `1`-dimensional Kronecker Jordan representation gives a regular indecomposable module with
  dimension vector `(1, 1)` and `euclideanDefect = 0`. -/
private theorem kronecker_euclideanDefect_witness :
    let krQ := TauCeti.Quiver.Kronecker (Fin 2)
    (∀ v : krQ, euclideanRadical krQ v = 1) ∧
      (∃ P : (ModuleCat.finDimProp ℚ (pathAlgebra ℚ krQ)).FullSubcategory,
        isPreprojectiveIndec ℚ (pathAlgebra ℚ krQ) P ∧
          euclideanDefect krQ (intDimVector ℚ krQ P.obj) = -1 ∧
          euclideanDefect krQ (intDimVector ℚ krQ P.obj) < 0) ∧
      (∃ I : (ModuleCat.finDimProp ℚ (pathAlgebra ℚ krQ)).FullSubcategory,
        isPreinjectiveIndec ℚ (pathAlgebra ℚ krQ) I ∧
          euclideanDefect krQ (intDimVector ℚ krQ I.obj) = 1 ∧
          0 < euclideanDefect krQ (intDimVector ℚ krQ I.obj)) ∧
      (∃ R : (ModuleCat.finDimProp ℚ (pathAlgebra ℚ krQ)).FullSubcategory,
        isRegularIndec ℚ (pathAlgebra ℚ krQ) R ∧
          (∀ v : krQ, intDimVector ℚ krQ R.obj v = 1) ∧
          euclideanDefect krQ (intDimVector ℚ krQ R.obj) = 0) := by
  let krQ := TauCeti.Quiver.Kronecker (Fin 2)
  let P_obj := indecProjModule ℚ krQ .tgt
  have hP_fd : FiniteDimensional ℚ P_obj :=
    finiteDimensional_indecProjModule.{0, 0, 0} ℚ (.tgt : krQ)
  have hP_ind : Indecomposable P_obj := indecomposable_indecProjModule.{0, 0, 0} ℚ (.tgt : krQ)
  let P : (ModuleCat.finDimProp ℚ (pathAlgebra ℚ krQ)).FullSubcategory :=
    ⟨P_obj, (ModuleCat.finDimProp_iff ℚ _ P_obj).mpr hP_fd⟩
  have hP_pre : isPreprojectiveIndec ℚ (pathAlgebra ℚ krQ) P :=
    (isPreprojectiveIndec_iff _ _ P).mpr
      ⟨(finMod_indec_iff P).mpr hP_ind, 0, by change Projective P_obj; infer_instance⟩
  have hP_def : euclideanDefect krQ (intDimVector ℚ krQ P.obj) = -1 := by
    change euclideanDefect krQ (intDimVector.{0, 0, 0} ℚ krQ (indecProjModule ℚ krQ .tgt)) = -1
    rw [euclideanDefect_intDimVector_indecProjModule.{0, 0, 0}, euclideanRadical_kronecker]
  let I_obj := indecInjModule ℚ krQ .src
  have hI_fd : FiniteDimensional ℚ I_obj :=
    finiteDimensional_indecInjModule.{0, 0, 0} ℚ (.src : krQ)
  have hI_ind : Indecomposable I_obj := indecomposable_indecInjModule.{0, 0, 0} ℚ (.src : krQ)
  let I : (ModuleCat.finDimProp ℚ (pathAlgebra ℚ krQ)).FullSubcategory :=
    ⟨I_obj, (ModuleCat.finDimProp_iff ℚ _ I_obj).mpr hI_fd⟩
  have hI_pre : isPreinjectiveIndec ℚ (pathAlgebra ℚ krQ) I :=
    (isPreinjectiveIndec_iff _ _ I).mpr
      ⟨(finMod_indec_iff I).mpr hI_ind, 0, by change Injective I_obj; infer_instance⟩
  have hI_def : euclideanDefect krQ (intDimVector ℚ krQ I.obj) = 1 := by
    change euclideanDefect krQ (intDimVector.{0, 0, 0} ℚ krQ (indecInjModule ℚ krQ .src)) = 1
    rw [euclideanDefect_intDimVector_indecInjModule.{0, 0, 0}, euclideanRadical_kronecker]
  let E := TauCeti.quiverRepEquivalence.{0, 0, 0, 0} ℚ krQ
  let G := TauCeti.quiverRepFunctor.{0, 0, 0, 0} ℚ krQ
  let JR := TauCeti.kroneckerJordanRep ℚ (1 : Fin 2) 0
  let R_obj := E.functor.obj JR
  have hJR_fd : TauCeti.IsFinDim ℚ krQ JR := TauCeti.isFinDim_kroneckerJordanRep
  have hR_fd : FiniteDimensional ℚ R_obj :=
    TauCeti.module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim ℚ krQ JR hJR_fd
  have hJR_ind : Indecomposable JR :=
    TauCeti.indecomposable_kroneckerJordanRep (by decide : (0 : Fin 2) ≠ 1)
  have hR_ind : Indecomposable R_obj :=
    E.functor.indecomposable_obj_of_map_bijective hJR_ind
      ((Functor.FullyFaithful.ofFullyFaithful E.functor).map_bijective _ _)
  let R : (ModuleCat.finDimProp ℚ (pathAlgebra ℚ krQ)).FullSubcategory :=
    ⟨R_obj, (ModuleCat.finDimProp_iff ℚ _ R_obj).mpr hR_fd⟩
  have hG_iso : G.obj R_obj ≅ JR :=
    eqToIso (congrArg (fun F ↦ F.obj (E.functor.obj JR))
      (TauCeti.quiverRepEquivalence_inverse.{0, 0, 0, 0} ℚ krQ).symm) ≪≫ E.unitIso.symm.app JR
  have hR_dim (v : krQ) : intDimVector ℚ krQ R.obj v = 1 := by
    rw [intDimVector_apply.{0, 0, 0}]
    change (TauCeti.dimVector (G.obj R_obj) v : ℤ) = 1
    rw [TauCeti.dimVector_eq_of_iso hG_iso, TauCeti.dimVector_kroneckerJordanRep]
    rfl
  have hR_def : euclideanDefect krQ (intDimVector ℚ krQ R.obj) = 0 := by
    have h_eq : intDimVector ℚ krQ R.obj = euclideanRadical krQ := by
      funext v; rw [hR_dim v, euclideanRadical_kronecker v]
    rw [h_eq, euclideanDefect_radical]
  have hR_reg : isRegularIndec ℚ (pathAlgebra ℚ krQ) R :=
    (isRegularIndec_iff_defect_zero.{0, 0, 0} R).mpr ⟨(finMod_indec_iff R).mpr hR_ind, hR_def⟩
  exact ⟨euclideanRadical_kronecker, ⟨P, hP_pre, hP_def, by rw [hP_def]; norm_num⟩,
    ⟨I, hI_pre, hI_def, by rw [hI_def]; norm_num⟩, ⟨R, hR_reg, hR_dim, hR_def⟩⟩

end KroneckerWitnesses

end PaperLib.RepresentationTheory.Quiver
