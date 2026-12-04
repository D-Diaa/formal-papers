module

public import PaperLib.RepresentationTheory.Quiver.RegularTubeSubcategory
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian

import PaperLib.RepresentationTheory.Quiver.StandardResolution
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Exact.BaseChange

/-!
# Regular Tube Rays and Exact Hom/Ext¹ Invariants

Constructs the standard uniserial ray tower `regularTubeRay hS u l` (length `l + 1`, with
`regularTubeRay hS u 0 = orbitSimple hS u`) inside `orbitTube hS` for a regular simple `S` of
minimal `τ`-period `r = regularSimplePeriod hS ≥ 1` over an algebraically closed field `k` and
finite Euclidean quiver `Q`, and proves its exact `Hom` and `Ext¹` invariants:

## Main definitions

* `PaperLib.RepresentationTheory.Quiver.regularTubeRay`, `regularTubeRayTopProj`,
  `regularTubeRaySocleInj`, `regularTubeRayProj`, `regularTubeRayIncl`, `regularTubeRayProjLe`.

## Main results

* `PaperLib.RepresentationTheory.Quiver.shortExact_regularTubeRay_top`,
  `shortExact_regularTubeRay_socle`, `topProj_precomp_bijective_orbitSimple`,
  `socleInj_postcomp_bijective_orbitSimple`, `finrank_ext_one_regularTubeRay_orbitSimple`,
  `exists_regularTubeRay_ext_kill_of_orbitTube`, `exists_regularTubeRay_hom_dim_bound`.

## References

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, LNM **1099**, Springer (1984), §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2, LMS Student Texts **71**, Cambridge Univ. Press (2007), Ch. XII–XIII.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open _root_.RepresentationTheory.Quiver TauCeti.ExactStructure
open scoped BigOperators ZeroObject ModuleCat

namespace PaperLib.RepresentationTheory.Quiver

universe u v w

local instance instFinDimFullSubObjRegTubeRay {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k Λ _).mp M.2

local instance instClosedUnderFiniteProductsFinDimRegTubeRay (k Λ : Type u) [Field k] [Ring Λ]
    [Algebra k Λ] : (ModuleCat.finDimProp k Λ).IsClosedUnderFiniteProducts := .mk'

/-! ### 1. Lightweight Exactness, Extension-Lifting, and Induction Helpers -/

section Helpers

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

private lemma fullSub_shortExact_of_map_mod {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    [P.IsClosedUnderFiniteProducts] {sc : ShortComplex P.FullSubcategory}
    (hsc : (sc.map P.ι).ShortExact) : sc.ShortExact :=
  (ExactStructure.abelian_conflation sc).mp
    ((TauCeti.ExactStructure.reflectsConflations_abelian_of_faithful P.ι).reflects_conflation
      ((ExactStructure.abelian_conflation (sc.map P.ι)).mpr hsc))

private lemma fullSub_shortExact_map {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    {sc : ShortComplex P.FullSubcategory} (hsc : sc.ShortExact) :
    (sc.map P.ι).ShortExact :=
  have := hsc.mono_f
  have := hsc.epi_g
  have := P.preservesKernels_ι
  have := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  .mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit (.ofι sc.f sc.zero)
    hsc.fIsKernel P.ι)) (P.ι.map_mono sc.f) (P.ι.map_epi sc.g)

private lemma finiteDimensional_hom_moduleCat {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (X Y : ModuleCat.{u} Λ) [FiniteDimensional k X] [FiniteDimensional k Y] :
    FiniteDimensional k (X ⟶ Y) := by
  let ev : (X ⟶ Y) →ₗ[k] (X →ₗ[k] Y) :=
    { toFun := fun f ↦ f.hom.restrictScalars k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective ev fun _ _ hfg ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun hfg x)

private lemma finiteDimensional_ext_one_moduleCat {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (X Y : ModuleCat.{max u v w} (pathAlgebra k Q))
    [FiniteDimensional k X] [FiniteDimensional k Y] :
    FiniteDimensional k (Ext.{max u v w} X Y 1) := by
  let _ := Fintype.ofFinite Q
  let _ := fun a b : Q ↦ Fintype.ofFinite (a ⟶ b)
  let G := TauCeti.quiverRepFunctor.{max u v w, v, w, max u v w} k Q
  have hbij := G.mapExt_bijective_of_preservesProjectiveObjects X Y 1
  have : FiniteDimensional k (Ext.{max u v w} (G.obj X) (G.obj Y) 1) :=
    TauCeti.QuiverRep.finiteDimensional_ext_one.{max u v w, v, w, max u v w}
      (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q X inferInstance)
      (TauCeti.isFinDim_quiverRepFunctor_obj.{max u v w, v, w, max u v w} k Q Y inferInstance)
  exact (LinearEquiv.ofBijective (G.mapExtLinearMap k X Y 1) hbij).symm.finiteDimensional

private lemma exists_extension_lift_of_shortExact {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {S₁ S₂ S₃ X : ModuleCat.{max u v w} (pathAlgebra k Q)}
    {k₀ : S₁ ⟶ S₂} {π : S₂ ⟶ S₃} {hkp : k₀ ≫ π = 0}
    (hS : (ShortComplex.mk k₀ π hkp).ShortExact)
    (e₃ : (ExactStructure.abelian (ModuleCat.{max u v w} (pathAlgebra k Q))).Extension X S₃) :
    ∃ (e₂ : (ExactStructure.abelian (ModuleCat.{max u v w} (pathAlgebra k Q))).Extension X S₂)
      (π' : e₂.obj ⟶ e₃.obj) (hcomm : e₂.f ≫ π' = π ≫ e₃.f),
      (ExactStructure.Ext1.mk e₂).pushout π = ExactStructure.Ext1.mk e₃ ∧
      π' ≫ e₃.g = e₂.g ∧
      (ShortComplex.mk (k₀ ≫ e₂.f) π'
        (by rw [Category.assoc, hcomm, ← Category.assoc, hkp, zero_comp])).ShortExact := by
  let x₃ : Ext.{max u v w} X S₃ 1 := (ExactStructure.Ext1.mk e₃).toExt
  have hx₃ : x₃.comp hS.extClass (rfl : 1 + 1 = 2) = 0 :=
    (subsingleton_ext_add_two_moduleCat.{u, v, w} X S₁ 0).elim _ 0
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ X hS x₃ rfl hx₃
  obtain ⟨e₂, he₂⟩ := ExactStructure.Ext1.mk_surjective
    ((ExactStructure.Ext1.abelianEquiv X S₂).symm x₂)
  have htoExt_e₂ : (ExactStructure.Ext1.mk e₂).toExt = x₂ := by
    rw [he₂, ExactStructure.Ext1.toExt_abelianEquiv_symm]
  have hpush : (ExactStructure.Ext1.mk e₂).pushout π = ExactStructure.Ext1.mk e₃ := by
    apply ExactStructure.Ext1.toExt_injective
    rw [ExactStructure.Ext1.toExt_pushout, htoExt_e₂, hx₂]
  have hrel : (e₂.pushout π).Rel e₃ := by
    rw [ExactStructure.Ext1.pushout_mk] at hpush
    exact (ExactStructure.Ext1.mk_eq_mk_iff _ _).mp hpush
  obtain ⟨φ, hφ₁, hφ₂⟩ := (ExactStructure.Extension.rel_iff _ _).mp hrel
  let π' : e₂.obj ⟶ e₃.obj := e₂.pushoutInl π ≫ φ.hom
  have hcomm : e₂.f ≫ π' = π ≫ e₃.f := by
    dsimp [π']; rw [← Category.assoc, e₂.f_pushoutInl, Category.assoc, hφ₁]
  have hcomm_g : π' ≫ e₃.g = e₂.g := by
    dsimp [π']; rw [Category.assoc, hφ₂, e₂.pushoutInl_pushout_g]
  have hsq : IsPushout e₂.f π π' e₃.f :=
    (e₂.isPushout π).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) φ
      (by simp) (by simp) (by simp [π']) (by simpa using hφ₁)
  have hconf := (ExactStructure.abelian _).conflation_comp_of_isPushout
    ((ExactStructure.abelian_conflation _).mpr hS) e₂.conflation hsq
  exact ⟨e₂, π', hcomm, hpush, hcomm_g, (ExactStructure.abelian_conflation _).mp hconf⟩

private lemma injective_of_finrank_eq_one_of_ne_zero {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (T : V →ₗ[k] W) (hdim : Module.finrank k V = 1) {v₀ : V} (hv₀ : T v₀ ≠ 0) :
    Function.Injective T := by
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv₀ (by rw [h0, T.map_zero])
  have hspan := (finrank_eq_one_iff_of_ne_zero' v₀ hv₀_ne).mp hdim
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := hspan x
  rw [T.map_smul, smul_eq_zero] at hx
  rcases hx with rfl | h0
  · exact zero_smul k v₀
  · exact absurd h0 hv₀

private lemma shortExact_precomp_cast_assoc {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {A' A B D : (ModuleCat.finDimProp k Λ).FullSubcategory} (h : A' = A)
    {f : A.obj ⟶ B.obj} {g : B.obj ⟶ D.obj} {hf : f ≫ g = 0}
    (hsc : (ShortComplex.mk f g hf).ShortExact) :
    (ShortComplex.mk ((eqToHom h).hom ≫ f) g (by simp [hf])).ShortExact := by
  cases h; simpa using hsc

private lemma shortExact_precomp_cast₂ {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {A₁ A₂ A₃ B D : (ModuleCat.finDimProp k Λ).FullSubcategory} (h₁ : A₁ = A₂) (h₂ : A₂ = A₃)
    {f : A₃.obj ⟶ B.obj} {g : B.obj ⟶ D.obj} {hf : f ≫ g = 0}
    (hsc : (ShortComplex.mk f g hf).ShortExact) :
    (ShortComplex.mk (((eqToHom h₁ ≫ eqToHom h₂).hom ≫ f)) g (by simp [hf])).ShortExact := by
  cases h₁; cases h₂; simpa using hsc

private lemma shortExact_congr_f {C : Type*} [Category* C] [Abelian C]
    {X Y Z : C} {f₁ f₂ : X ⟶ Y} {g : Y ⟶ Z} (h : f₁ = f₂) {hf₁ : f₁ ≫ g = 0}
    (hsc : (ShortComplex.mk f₁ g hf₁).ShortExact) :
    (ShortComplex.mk f₂ g (h ▸ hf₁)).ShortExact := by
  subst h; exact hsc

private lemma isIso_fullSub_hom {C : Type*} [Category* C] (P : ObjectProperty C)
    {X Y : P.FullSubcategory} (f : X ⟶ Y) [IsIso f] : IsIso f.hom :=
  P.ι.map_isIso f

private lemma ext1_pushout_ne_zero_of_isIso {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] {E : ExactStructure C} {Z X X' : C}
    {ξ : E.Ext1 Z X} (hξ : ξ ≠ 0) (f : X ⟶ X') [IsIso f] : ξ.pushout f ≠ 0 := fun h0 ↦ hξ <| by
  rw [← ExactStructure.Ext1.pushout_id ξ, ← IsIso.hom_inv_id f,
    ← ExactStructure.Ext1.pushout_pushout, h0, ExactStructure.Ext1.zero_pushout]

private lemma ext1_pullback_ne_zero_of_isIso {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] {E : ExactStructure C} {Z Z' X : C}
    {ξ : E.Ext1 Z X} (hξ : ξ ≠ 0) (g : Z' ⟶ Z) [IsIso g] : ξ.pullback g ≠ 0 := fun h0 ↦ hξ <| by
  rw [← ExactStructure.Ext1.pullback_id ξ, ← IsIso.inv_hom_id g,
    ← ExactStructure.Ext1.pullback_pullback, h0, ExactStructure.Ext1.zero_pullback]

private lemma bijective_finMod_of_hom {Λ : Type u} [Ring Λ] {k : Type u} [Field k] [Algebra k Λ]
    {A B C : (ModuleCat.finDimProp k Λ).FullSubcategory} {f : A ⟶ B}
    (hf : Function.Bijective (fun g : B.obj ⟶ C.obj ↦ f.hom ≫ g)) :
    Function.Bijective (fun g : B ⟶ C ↦ f ≫ g) :=
  ⟨fun _ _ eq ↦ fm_ext (hf.1 (congrArg (·.hom) eq)),
   fun g ↦ let ⟨h, hh⟩ := hf.2 g.hom; ⟨fmHom h, fm_ext hh⟩⟩

private lemma bijective_finMod_post_of_hom {Λ : Type u} [Ring Λ] {k : Type u} [Field k]
    [Algebra k Λ] {A B C : (ModuleCat.finDimProp k Λ).FullSubcategory} {f : B ⟶ C}
    (hf : Function.Bijective (fun g : A.obj ⟶ B.obj ↦ g ≫ f.hom)) :
    Function.Bijective (fun g : A ⟶ B ↦ g ≫ f) :=
  ⟨fun _ _ eq ↦ fm_ext (hf.1 (congrArg (·.hom) eq)),
   fun g ↦ let ⟨h, hh⟩ := hf.2 g.hom; ⟨fmHom h, fm_ext hh⟩⟩

private lemma orbitTube_mono_of_orbitSimple_ne_zero {k : Type (max u v w)} [Field k] [IsAlgClosed k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S)
    {A : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hA : orbitTube.{u, v, w} hS A)
    {u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)}
    (φ : orbitSimple.{u, v, w} hS u ⟶ A) (hφ_ne : φ ≠ 0) : Mono φ.hom := by
  let _ := orbitTube_isClosedUnderKernels.{u, v, w} hS
  let Λ := pathAlgebra k Q
  let im := LinearMap.range φ.hom.hom
  let I_mod : ModuleCat.{max u v w} Λ := ModuleCat.of Λ im
  have : FiniteDimensional k I_mod :=
    FiniteDimensional.of_injective (im.subtype.restrictScalars k) Subtype.val_injective
  let I : (ModuleCat.finDimProp k Λ).FullSubcategory :=
    ⟨I_mod, (ModuleCat.finDimProp_iff k Λ I_mod).mpr inferInstance⟩
  let π : orbitSimple.{u, v, w} hS u ⟶ I := fmHom (ModuleCat.ofHom φ.hom.hom.rangeRestrict)
  let ι : I ⟶ A := fmHom (ModuleCat.ofHom im.subtype)
  have hπ_epi : Epi π.hom :=
    (ModuleCat.epi_iff_surjective _).mpr φ.hom.hom.surjective_rangeRestrict
  have hι_mono : Mono ι.hom := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  have hfac : π ≫ ι = φ := fm_ext (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  have hI_reg : regularClass k Λ I := by
    rw [regularClass_iff_hom_orthogonal.{u, v, w}]
    refine ⟨fun P' hP' ↦ subsingleton_of_forall_eq 0 fun h ↦ fm_ext ((cancel_epi π.hom).mp
        ((congrArg (·.hom) ((subsingleton_hom_of_regularClass_of_preprojClass.{u, v, w}
          (isRegularSimple_orbitSimple.{u, v, w} hS u).regularClass hP').elim
          (π ≫ h) 0)).trans (by simp))),
      fun J hJ ↦ subsingleton_of_forall_eq 0 fun h ↦ fm_ext ((cancel_mono ι.hom).mp
        ((congrArg (·.hom) ((subsingleton_hom_of_preinjClass_of_regularClass.{u, v, w}
          hJ (orbitTube_le_regularClass.{u, v, w} hS _ hA)).elim
          (h ≫ ι) 0)).trans (by simp)))⟩
  have hnzI : ¬ IsZero I := fun h0 ↦ hφ_ne <| by
    rw [← hfac]
    exact fm_ext ((congrArg (π.hom ≫ ·) ((finMod_isZero_iff I).mp h0 |>.eq_of_src
      ι.hom 0)).trans Limits.comp_zero)
  have hK_mem : (ModuleCat.finDimProp k Λ) (Limits.kernel π.hom) :=
    (ModuleCat.finDimProp_iff k Λ _).mpr
      (FiniteDimensional.of_injective ((Limits.kernel.ι π.hom).hom.restrictScalars k)
        ((ModuleCat.mono_iff_injective (Limits.kernel.ι π.hom)).mp inferInstance))
  let K : (ModuleCat.finDimProp k Λ).FullSubcategory := ⟨Limits.kernel π.hom, hK_mem⟩
  let κ : K ⟶ orbitSimple.{u, v, w} hS u := fmHom (Limits.kernel.ι π.hom)
  have hκ_zero : κ.hom ≫ π.hom = 0 := Limits.kernel.condition π.hom
  have hκ_mono : Mono κ.hom := by change Mono (Limits.kernel.ι π.hom); infer_instance
  have hscK_mod : (ShortComplex.mk κ.hom π.hom hκ_zero).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_f_is_kernel _ (Limits.kernelIsKernel π.hom)) hκ_mono hπ_epi
  have hscK_fm : (ShortComplex.mk κ π (fm_ext hκ_zero)).ShortExact :=
    fullSub_shortExact_of_map_mod (ModuleCat.finDimProp k Λ) hscK_mod
  have hK_reg : regularClass k Λ K :=
    (isClosedUnderKernels_regularClass.{u, v, w} k Q).kernels_le K
      (.of_isLimit π (KernelFork.ofι κ (fm_ext hκ_zero)) hscK_fm.fIsKernel
        ⟨(isRegularSimple_orbitSimple.{u, v, w} hS u).regularClass, hI_reg⟩)
  have hSu_iff :=
    (isRegularSimple_iff (orbitSimple.{u, v, w} hS u)).mp (isRegularSimple_orbitSimple.{u, v,
      w} hS u)
  have hnzK : ¬ IsIso κ.hom := fun _ ↦ hnzI <| by
    rw [finMod_isZero_iff, IsZero.iff_id_eq_zero]
    have h0 : π.hom = 0 := (cancel_epi κ.hom).mp (hκ_zero.trans Limits.comp_zero.symm)
    exact (cancel_epi π.hom).mp (by rw [h0, Limits.zero_comp, Limits.comp_zero])
  have hK0 : IsZero K := (hSu_iff.2.2 hK_reg κ hκ_mono).resolve_right hnzK
  have hπ_mono : Mono π.hom :=
    hscK_mod.exact.mono_g_iff.mpr ((finMod_isZero_iff K).mp hK0 |>.eq_of_src _ 0)
  rw [← congrArg (·.hom) hfac]
  change Mono (π.hom ≫ ι.hom)
  exact mono_comp _ _

private lemma orbitTube_induction {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S)
    {P : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory → Prop}
    (hzero : ∀ A, IsZero A → P A) (hsimple : ∀ u, P (orbitSimple.{u, v, w} hS u))
    (hext : ∀ ⦃sc : ShortComplex (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory⦄,
      sc.ShortExact → P sc.X₁ → P sc.X₃ → P sc.X₂) :
    ∀ ⦃A : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory⦄,
      orbitTube.{u, v, w} hS A → P A := by
  let _ := orbitTube_containsZero.{u, v, w} hS
  let _ := orbitTube_isClosedUnderCokernels.{u, v, w} hS
  have hmain : ∀ (n : ℕ) (A : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory),
      totalDim.{u, v, w} k Q A.obj ≤ n → orbitTube.{u, v, w} hS A → P A := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro A hAn hA
    by_cases hAz : IsZero A
    · exact hzero A hAz
    · obtain ⟨u, ⟨f, g, hfg⟩⟩ :=
        exists_nontrivial_hom_orbitSimple_of_orbitTube.{u, v, w} hS hA hAz
      let φ : orbitSimple.{u, v, w} hS u ⟶ A := fmHom (f - g)
      have hφ_ne : φ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hfg (congrArg (·.hom) h0)
      have hφ_mono : Mono φ.hom :=
        orbitTube_mono_of_orbitSimple_ne_zero.{u, v, w} hS hA φ hφ_ne
      let Λ := pathAlgebra k Q
      have hC_mem : (ModuleCat.finDimProp k Λ) (Limits.cokernel φ.hom) :=
        (ModuleCat.finDimProp_iff k Λ _).mpr
          (Module.Finite.of_surjective ((Limits.cokernel.π φ.hom).hom.restrictScalars k)
            ((ModuleCat.epi_iff_surjective (Limits.cokernel.π φ.hom)).mp inferInstance))
      let C : (ModuleCat.finDimProp k Λ).FullSubcategory := ⟨Limits.cokernel φ.hom, hC_mem⟩
      let q : A ⟶ C := fmHom (Limits.cokernel.π φ.hom)
      have hq_zero : φ.hom ≫ q.hom = 0 := Limits.cokernel.condition φ.hom
      have hq_epi : Epi q.hom := by change Epi (Limits.cokernel.π φ.hom); infer_instance
      let sc_mod : ShortComplex (ModuleCat.{max u v w} Λ) := ShortComplex.mk φ.hom q.hom hq_zero
      have hsc_mod : sc_mod.ShortExact :=
        ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel φ.hom))
          hφ_mono hq_epi
      have hsc_fm : (ShortComplex.mk φ q (fm_ext hq_zero)).ShortExact :=
        fullSub_shortExact_of_map_mod (ModuleCat.finDimProp k Λ) hsc_mod
      have hC_tube : orbitTube.{u, v, w} hS C :=
        (orbitTube_isClosedUnderCokernels.{u, v, w} hS).cokernels_le C
          (.of_isColimit φ (CokernelCofork.ofπ q (fm_ext hq_zero)) hsc_fm.gIsCokernel
            ⟨orbitTube_orbitSimple.{u, v, w} hS u, hA⟩)
      have hC_tot : totalDim.{u, v, w} k Q C.obj < n := by
        have : FiniteDimensional k sc_mod.X₁ := (orbitSimple.{u, v, w} hS u).2
        have : FiniteDimensional k sc_mod.X₂ := A.2
        have : FiniteDimensional k sc_mod.X₃ := C.2
        have htot := totalDim_shortExact.{u, v, w} hsc_mod
        change totalDim.{u, v, w} k Q A.obj =
          totalDim.{u, v, w} k Q (orbitSimple.{u, v, w} hS u).obj +
          totalDim.{u, v, w} k Q C.obj at htot
        have hpos : 0 < totalDim.{u, v, w} k Q (orbitSimple.{u, v, w} hS u).obj :=
          totalDim_pos_of_not_isZero.{u, v, w} _
            ((finMod_isZero_iff _).not.mp (isRegularSimple_orbitSimple.{u, v, w} hS u).not_isZero)
        omega
      exact hext hsc_fm (hsimple u) (ih _ hC_tot C (le_refl _) hC_tube)
  exact fun A hA ↦ hmain _ A (le_refl _) hA

end Helpers

/-! ### 2. Inductive Construction of the Regular Tube Ray Tower -/

section RayTower

variable {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
  [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
  {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
  (hS : isRegularSimple k (pathAlgebra k Q) S)

private structure RayStep (l : ℕ) where
  cur : CyclicQuiver (regularSimplePeriod.{u, v, w} hS) →
    (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory
  curMem : ∀ u, orbitTube.{u, v, w} hS (cur u)
  curTop : ∀ u, cur u ⟶ orbitSimple.{u, v, w} hS u
  curSocle : ∀ u,
    orbitSimple.{u, v, w} hS ⟨u.val - (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ ⟶ cur u
  next : CyclicQuiver (regularSimplePeriod.{u, v, w} hS) →
    (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory
  nextMem : ∀ u, orbitTube.{u, v, w} hS (next u)
  nextTop : ∀ u, next u ⟶ orbitSimple.{u, v, w} hS u
  nextSocle : ∀ u,
    orbitSimple.{u, v, w} hS
      ⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ ⟶ next u
  incl : ∀ u, cur ⟨u.val - 1⟩ ⟶ next u
  proj : ∀ u, next u ⟶ cur u
  topZero : ∀ u, (incl u).hom ≫ (nextTop u).hom = 0
  topExact : ∀ u, (ShortComplex.mk (incl u).hom (nextTop u).hom (topZero u)).ShortExact
  extTopNeZero : ∀ u,
    ExactStructure.Ext1.mk
      ⟨(next u).obj, (incl u).hom, (nextTop u).hom, topZero u,
        (ExactStructure.abelian_conflation _).mpr (topExact u)⟩ ≠ 0
  socleZero : ∀ u, (nextSocle u).hom ≫ (proj u).hom = 0
  socleExact : ∀ u, (ShortComplex.mk (nextSocle u).hom (proj u).hom (socleZero u)).ShortExact
  projCompTop : ∀ u, proj u ≫ curTop u = nextTop u
  socleSucc : ∀ u,
    nextSocle u =
      (eqToHom (congrArg (orbitSimple.{u, v, w} hS) (CyclicQuiver.ext (by
        simp only [Nat.cast_add, Nat.cast_one]; ring))) ≫ curSocle ⟨u.val - 1⟩) ≫ incl u

private noncomputable def orbitSimpleCast
    (u₁ u₂ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (h : u₁.val = u₂.val) :
    orbitSimple.{u, v, w} hS u₁ ⟶ orbitSimple.{u, v, w} hS u₂ :=
  eqToHom (congrArg (orbitSimple.{u, v, w} hS) (CyclicQuiver.ext h))

private structure RayZeroChoice (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) where
  obj : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory
  mem : orbitTube.{u, v, w} hS obj
  incl : orbitSimple.{u, v, w} hS ⟨u.val - 1⟩ ⟶ obj
  topProj : obj ⟶ orbitSimple.{u, v, w} hS u
  zero : incl.hom ≫ topProj.hom = 0
  shortExact : (ShortComplex.mk incl.hom topProj.hom zero).ShortExact
  extNeZero :
    ExactStructure.Ext1.mk
      ⟨obj.obj, incl.hom, topProj.hom, zero,
        (ExactStructure.abelian_conflation _).mpr shortExact⟩ ≠ 0

private noncomputable def rayStepZeroChoice
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) : RayZeroChoice.{u, v, w} hS u := by
  let _ := orbitTube_isClosedUnderExtensions.{u, v, w} hS
  have hfin := finrank_ext_one_orbitSimple_pred.{u, v, w} hS u
  have hnt : Nontrivial (Ext.{max u v w}
      (orbitSimple.{u, v, w} hS u).obj (orbitSimple.{u, v, w} hS ⟨u.val - 1⟩).obj 1) :=
    not_subsingleton_iff_nontrivial.mp fun hsub ↦ by
      let _ := hsub
      have h0 : Module.finrank k (Ext.{max u v w}
          (orbitSimple.{u, v, w} hS u).obj (orbitSimple.{u, v, w} hS ⟨u.val - 1⟩).obj 1) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
  let hex_ne := exists_ne (0 : Ext.{max u v w}
    (orbitSimple.{u, v, w} hS u).obj (orbitSimple.{u, v, w} hS ⟨u.val - 1⟩).obj 1)
  let α := hex_ne.choose
  have hα : α ≠ 0 := hex_ne.choose_spec
  let e_spec := ExactStructure.Ext1.mk_surjective
    ((ExactStructure.Ext1.abelianEquiv
      (orbitSimple.{u, v, w} hS u).obj (orbitSimple.{u, v, w} hS ⟨u.val - 1⟩).obj).symm α)
  let e := e_spec.choose
  have he : ExactStructure.Ext1.mk e = _ := e_spec.choose_spec
  let obj : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    ⟨e.obj, (ModuleCat.finDimProp_iff k (pathAlgebra k Q) _).mpr
      ((ModuleCat.finDimProp k (pathAlgebra k Q)).prop_X₂_of_shortExact e.shortExact
        (orbitSimple.{u, v, w} hS ⟨u.val - 1⟩).2 (orbitSimple.{u, v, w} hS u).2)⟩
  let incl : orbitSimple.{u, v, w} hS ⟨u.val - 1⟩ ⟶ obj := fmHom e.f
  let topProj : obj ⟶ orbitSimple.{u, v, w} hS u := fmHom e.g
  refine ⟨obj, (orbitTube.{u, v, w} hS).prop_X₂_of_shortExact
    (fullSub_shortExact_of_map_mod _ (sc := ShortComplex.mk incl topProj (fm_ext e.zero))
      e.shortExact)
    (orbitTube_orbitSimple.{u, v, w} hS ⟨u.val - 1⟩) (orbitTube_orbitSimple.{u, v, w} hS u),
    incl, topProj, e.zero, e.shortExact, fun h0 ↦ hα ?_⟩
  rw [← ExactStructure.Ext1.toExt_abelianEquiv_symm α, ← he,
    show ExactStructure.Ext1.mk e = 0 from h0, ExactStructure.Ext1.toExt_zero]

private noncomputable def rayStepZero : RayStep.{u, v, w} hS 0 where
  cur := orbitSimple.{u, v, w} hS
  curMem := orbitTube_orbitSimple.{u, v, w} hS
  curTop := fun u ↦ 𝟙 (orbitSimple.{u, v, w} hS u)
  curSocle := fun u ↦ orbitSimpleCast.{u, v, w} hS
    ⟨u.val - ((0 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ u (by simp)
  next := fun u ↦ (rayStepZeroChoice.{u, v, w} hS u).obj
  nextMem := fun u ↦ (rayStepZeroChoice.{u, v, w} hS u).mem
  nextTop := fun u ↦ (rayStepZeroChoice.{u, v, w} hS u).topProj
  nextSocle := fun u ↦
    (orbitSimpleCast.{u, v, w} hS
      ⟨u.val - ((0 + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩
      ⟨(⟨u.val - 1⟩ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val -
        ((0 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ (by simp) ≫
      orbitSimpleCast.{u, v, w} hS
        ⟨(⟨u.val - 1⟩ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val -
          ((0 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩
        ⟨u.val - 1⟩ (by simp)) ≫ (rayStepZeroChoice.{u, v, w} hS u).incl
  incl := fun u ↦ (rayStepZeroChoice.{u, v, w} hS u).incl
  proj := fun u ↦ (rayStepZeroChoice.{u, v, w} hS u).topProj
  topZero := fun u ↦ (rayStepZeroChoice.{u, v, w} hS u).zero
  topExact := fun u ↦ (rayStepZeroChoice.{u, v, w} hS u).shortExact
  extTopNeZero := fun u ↦ (rayStepZeroChoice.{u, v, w} hS u).extNeZero
  socleZero := fun u ↦ by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
      (rayStepZeroChoice.{u, v, w} hS u).zero, Limits.comp_zero]
  socleExact := fun u ↦ by
    have h₁ : (⟨u.val - ((0 + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :
        CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) =
      ⟨(⟨u.val - 1⟩ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val -
        ((0 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ := CyclicQuiver.ext (by simp)
    have h₂ : (⟨(⟨u.val - 1⟩ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val -
        ((0 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :
        CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) = ⟨u.val - 1⟩ := CyclicQuiver.ext (by simp)
    exact shortExact_congr_f
      (by dsimp only [orbitSimpleCast]; simp only [ObjectProperty.FullSubcategory.comp_hom])
      (shortExact_precomp_cast₂ (congrArg (orbitSimple.{u, v, w} hS) h₁)
        (congrArg (orbitSimple.{u, v, w} hS) h₂) (rayStepZeroChoice.{u, v, w} hS u).shortExact)
  projCompTop := fun _ ↦ Category.comp_id _
  socleSucc := fun _ ↦ rfl

private structure RaySuccLift {l : ℕ} (prev : RayStep.{u, v, w} hS l)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) where
  obj : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory
  mem : orbitTube.{u, v, w} hS obj
  incl : prev.next ⟨u.val - 1⟩ ⟶ obj
  topProj : obj ⟶ orbitSimple.{u, v, w} hS u
  proj : obj ⟶ prev.next u
  topZero : incl.hom ≫ topProj.hom = 0
  topExact : (ShortComplex.mk incl.hom topProj.hom topZero).ShortExact
  extTopNeZero :
    ExactStructure.Ext1.mk
      ⟨obj.obj, incl.hom, topProj.hom, topZero,
        (ExactStructure.abelian_conflation _).mpr topExact⟩ ≠ 0
  projCompTop : proj ≫ prev.nextTop u = topProj
  inclCompProj : incl ≫ proj = prev.proj ⟨u.val - 1⟩ ≫ prev.incl u
  socleZero : ((prev.nextSocle ⟨u.val - 1⟩).hom ≫ incl.hom) ≫ proj.hom = 0
  socleExact : (ShortComplex.mk ((prev.nextSocle ⟨u.val - 1⟩).hom ≫ incl.hom) proj.hom
    socleZero).ShortExact

private noncomputable def rayStepSuccLift {l : ℕ} (prev : RayStep.{u, v, w} hS l)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    RaySuccLift.{u, v, w} hS prev u := by
  let _ := orbitTube_isClosedUnderExtensions.{u, v, w} hS
  let e₃ : (ExactStructure.abelian (ModuleCat.{max u v w} (pathAlgebra k Q))).Extension
      (orbitSimple.{u, v, w} hS u).obj (prev.cur ⟨u.val - 1⟩).obj :=
    ⟨(prev.next u).obj, (prev.incl u).hom, (prev.nextTop u).hom, prev.topZero u,
      (ExactStructure.abelian_conflation _).mpr (prev.topExact u)⟩
  let hspec := exists_extension_lift_of_shortExact.{u, v, w} (prev.socleExact ⟨u.val - 1⟩) e₃
  let e₂ := hspec.choose
  let π' := hspec.choose_spec.choose
  have hcomm : e₂.f ≫ π' = (prev.proj ⟨u.val - 1⟩).hom ≫ e₃.f :=
    hspec.choose_spec.choose_spec.choose
  have hpush := hspec.choose_spec.choose_spec.choose_spec.1
  have htop := hspec.choose_spec.choose_spec.choose_spec.2.1
  have hsoc := hspec.choose_spec.choose_spec.choose_spec.2.2
  let obj : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    ⟨e₂.obj, (ModuleCat.finDimProp_iff k (pathAlgebra k Q) _).mpr
      ((ModuleCat.finDimProp k (pathAlgebra k Q)).prop_X₂_of_shortExact e₂.shortExact
        (prev.next ⟨u.val - 1⟩).2 (orbitSimple.{u, v, w} hS u).2)⟩
  let incl : prev.next ⟨u.val - 1⟩ ⟶ obj := fmHom e₂.f
  let topProj : obj ⟶ orbitSimple.{u, v, w} hS u := fmHom e₂.g
  let proj : obj ⟶ prev.next u := fmHom π'
  have hsz : ((prev.nextSocle ⟨u.val - 1⟩).hom ≫ incl.hom) ≫ proj.hom = 0 := by
    change ((prev.nextSocle ⟨u.val - 1⟩).hom ≫ e₂.f) ≫ π' = 0
    rw [Category.assoc, hcomm, ← Category.assoc, prev.socleZero ⟨u.val - 1⟩, Limits.zero_comp]
  refine
    { obj := obj, incl := incl, topProj := topProj, proj := proj,
      topZero := e₂.zero, topExact := e₂.shortExact,
      mem := (orbitTube.{u, v, w} hS).prop_X₂_of_shortExact
        (fullSub_shortExact_of_map_mod _ (sc := ShortComplex.mk incl topProj (fm_ext e₂.zero))
          e₂.shortExact)
        (prev.nextMem ⟨u.val - 1⟩) (orbitTube_orbitSimple.{u, v, w} hS u),
      extTopNeZero := fun h0 ↦ prev.extTopNeZero u <| by
        rw [← hpush, show ExactStructure.Ext1.mk e₂ = 0 from h0, ExactStructure.Ext1.zero_pushout],
      projCompTop := fm_ext htop, inclCompProj := fm_ext hcomm, socleZero := hsz, socleExact :=
        hsoc }

private noncomputable def rayStepSucc {l : ℕ} (prev : RayStep.{u, v, w} hS l) :
    RayStep.{u, v, w} hS (l + 1) where
  cur := prev.next
  curMem := prev.nextMem
  curTop := prev.nextTop
  curSocle := prev.nextSocle
  next := fun u ↦ (rayStepSuccLift.{u, v, w} hS prev u).obj
  nextMem := fun u ↦ (rayStepSuccLift.{u, v, w} hS prev u).mem
  nextTop := fun u ↦ (rayStepSuccLift.{u, v, w} hS prev u).topProj
  nextSocle := fun u ↦
    (orbitSimpleCast.{u, v, w} hS
      ⟨u.val - (((l + 1) + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩
      ⟨(⟨u.val - 1⟩ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val -
        ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩
      (by push_cast; ring) ≫ prev.nextSocle ⟨u.val - 1⟩) ≫
      (rayStepSuccLift.{u, v, w} hS prev u).incl
  incl := fun u ↦ (rayStepSuccLift.{u, v, w} hS prev u).incl
  proj := fun u ↦ (rayStepSuccLift.{u, v, w} hS prev u).proj
  topZero := fun u ↦ (rayStepSuccLift.{u, v, w} hS prev u).topZero
  topExact := fun u ↦ (rayStepSuccLift.{u, v, w} hS prev u).topExact
  extTopNeZero := fun u ↦ (rayStepSuccLift.{u, v, w} hS prev u).extTopNeZero
  socleZero := fun u ↦ by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [← Category.assoc (prev.nextSocle ⟨u.val - 1⟩).hom,
      (rayStepSuccLift.{u, v, w} hS prev u).socleZero, Limits.comp_zero]
  socleExact := fun u ↦ by
    have h₁ : (⟨u.val - (((l + 1) + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :
        CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) =
      ⟨(⟨u.val - 1⟩ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val -
        ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :=
      CyclicQuiver.ext (by push_cast; ring)
    exact shortExact_congr_f
      (by
        dsimp only [orbitSimpleCast]
        rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
          Category.assoc])
      (shortExact_precomp_cast_assoc (congrArg (orbitSimple.{u, v, w} hS) h₁)
        (rayStepSuccLift.{u, v, w} hS prev u).socleExact)
  projCompTop := fun u ↦ (rayStepSuccLift.{u, v, w} hS prev u).projCompTop
  socleSucc := fun _ ↦ rfl

private noncomputable def rayStep : ∀ l : ℕ, RayStep.{u, v, w} hS l
  | 0 => rayStepZero.{u, v, w} hS
  | l + 1 => rayStepSucc.{u, v, w} hS (rayStep l)

/-- The regular tube ray module `P(u, l)` of regular length `l + 1` with top `orbitSimple hS u`.
At `l = 0`, `regularTubeRay hS u 0 = orbitSimple hS u`. -/
noncomputable def regularTubeRay (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
  (rayStep.{u, v, w} hS l).cur u

/-- At `l = 0`, `regularTubeRay hS u 0` equals `orbitSimple hS u`. -/
@[simp] theorem regularTubeRay_zero (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    regularTubeRay.{u, v, w} hS u 0 = orbitSimple.{u, v, w} hS u := by
  rfl

/-- Every regular tube ray module `regularTubeRay hS u l` belongs to `orbitTube hS`. -/
theorem regularTubeRay_mem_orbitTube (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) : orbitTube.{u, v, w} hS (regularTubeRay.{u, v, w} hS u l) :=
  (rayStep.{u, v, w} hS l).curMem u

/-- Canonical top quotient `regularTubeRay hS u l ⟶ orbitSimple hS u`. -/
noncomputable def regularTubeRayTopProj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) : regularTubeRay.{u, v, w} hS u l ⟶ orbitSimple.{u, v, w} hS u :=
  (rayStep.{u, v, w} hS l).curTop u

/-- At `l = 0`, `regularTubeRayTopProj` is the canonical identity isomorphism. -/
theorem regularTubeRayTopProj_zero (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    regularTubeRayTopProj.{u, v, w} hS u 0 = eqToHom (regularTubeRay_zero.{u, v, w} hS u) := by
  rfl

/-- Canonical socle inclusion
`orbitSimple hS ⟨u.val - (l : ZMod r)⟩ ⟶ regularTubeRay hS u l`. -/
noncomputable def regularTubeRaySocleInj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    orbitSimple.{u, v, w} hS ⟨u.val - (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ ⟶
      regularTubeRay.{u, v, w} hS u l :=
  (rayStep.{u, v, w} hS l).curSocle u

/-- At `l = 0`, `regularTubeRaySocleInj` is the canonical vertex-cast isomorphism. -/
theorem regularTubeRaySocleInj_zero (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    regularTubeRaySocleInj.{u, v, w} hS u 0 =
      eqToHom (by
        rw [regularTubeRay_zero.{u, v, w}]; congr 1; exact CyclicQuiver.ext (by simp)) := by
  rfl

/-- Step projection `regularTubeRay hS u (l + 1) ⟶ regularTubeRay hS u l`. -/
noncomputable def regularTubeRayProj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) : regularTubeRay.{u, v, w} hS u (l + 1) ⟶ regularTubeRay.{u, v, w} hS u l :=
  (rayStep.{u, v, w} hS l).proj u

/-- Step inclusion `regularTubeRay hS ⟨u.val - 1⟩ l ⟶ regularTubeRay hS u (l + 1)`. -/
noncomputable def regularTubeRayIncl (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    regularTubeRay.{u, v, w} hS ⟨u.val - 1⟩ l ⟶ regularTubeRay.{u, v, w} hS u (l + 1) :=
  (rayStep.{u, v, w} hS l).incl u

/-- The composite `Incl(u, l) ≫ TopProj(u, l + 1)` vanishes in `FinMod`. -/
@[reassoc (attr := simp)]
theorem regularTubeRayIncl_comp_topProj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    regularTubeRayIncl.{u, v, w} hS u l ≫ regularTubeRayTopProj.{u, v, w} hS u (l + 1) = 0 :=
  fm_ext ((rayStep.{u, v, w} hS l).topZero u)

/-- The composite `(Incl(u, l)).hom ≫ (TopProj(u, l + 1)).hom` vanishes in `ModuleCat`. -/
@[reassoc (attr := simp)]
theorem regularTubeRayIncl_comp_topProj_hom (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    (regularTubeRayIncl.{u, v, w} hS u l).hom ≫
      (regularTubeRayTopProj.{u, v, w} hS u (l + 1)).hom = 0 :=
  (rayStep.{u, v, w} hS l).topZero u

/-- Short exact sequence `0 → P(u - 1, l) → P(u, l + 1) → S_u → 0` in `ModuleCat`. -/
theorem shortExact_regularTubeRay_top (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    (ShortComplex.mk (regularTubeRayIncl.{u, v, w} hS u l).hom
      (regularTubeRayTopProj.{u, v, w} hS u (l + 1)).hom
      (regularTubeRayIncl_comp_topProj_hom.{u, v, w} hS u l)).ShortExact :=
  (rayStep.{u, v, w} hS l).topExact u

/-- Short exact sequence `0 → P(u - 1, l) → P(u, l + 1) → S_u → 0` in `FinMod`. -/
theorem shortExact_regularTubeRay_top_finMod (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    (ShortComplex.mk (regularTubeRayIncl.{u, v, w} hS u l)
      (regularTubeRayTopProj.{u, v, w} hS u (l + 1))
      (regularTubeRayIncl_comp_topProj.{u, v, w} hS u l)).ShortExact :=
  fullSub_shortExact_of_map_mod _ (shortExact_regularTubeRay_top.{u, v, w} hS u l)

/-- `regularTubeRayIncl hS u l` is a monomorphism. -/
instance mono_regularTubeRayIncl_hom (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) : Mono (regularTubeRayIncl.{u, v, w} hS u l).hom :=
  (shortExact_regularTubeRay_top.{u, v, w} hS u l).mono_f

/-- `regularTubeRayIncl hS u l` is a monomorphism in `FinMod`. -/
instance mono_regularTubeRayIncl (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Mono (regularTubeRayIncl.{u, v, w} hS u l) :=
  (shortExact_regularTubeRay_top_finMod.{u, v, w} hS u l).mono_f

/-- `regularTubeRayTopProj hS u (l + 1)` is an epimorphism. -/
instance epi_regularTubeRayTopProj_hom (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) : Epi (regularTubeRayTopProj.{u, v, w} hS u (l + 1)).hom :=
  (shortExact_regularTubeRay_top.{u, v, w} hS u l).epi_g

/-- `regularTubeRayTopProj hS u l` is an epimorphism in `FinMod` for all `l`. -/
instance epi_regularTubeRayTopProj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) : Epi (regularTubeRayTopProj.{u, v, w} hS u l) := by
  cases l with
  | zero => rw [regularTubeRayTopProj_zero.{u, v, w}]; infer_instance
  | succ l => exact (shortExact_regularTubeRay_top_finMod.{u, v, w} hS u l).epi_g

/-- The top extension `0 → P(u - 1, l) → P(u, l + 1) → S_u → 0` is nonsplit in `Ext1`. -/
theorem ext1_regularTubeRay_top_ne_zero (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    ExactStructure.Ext1.mk
      ⟨(regularTubeRay.{u, v, w} hS u (l + 1)).obj,
        (regularTubeRayIncl.{u, v, w} hS u l).hom,
        (regularTubeRayTopProj.{u, v, w} hS u (l + 1)).hom,
        regularTubeRayIncl_comp_topProj_hom.{u, v, w} hS u l,
        (ExactStructure.abelian_conflation _).mpr
          (shortExact_regularTubeRay_top.{u, v, w} hS u l)⟩ ≠ 0 :=
  (rayStep.{u, v, w} hS l).extTopNeZero u

/-- The derived `extClass` of `shortExact_regularTubeRay_top` is nonzero. -/
theorem extClass_shortExact_regularTubeRay_top_ne_zero
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    (shortExact_regularTubeRay_top.{u, v, w} hS u l).extClass ≠ 0 := by
  intro h0
  apply ext1_regularTubeRay_top_ne_zero.{u, v, w} hS u l
  rw [← ExactStructure.Ext1.toExt_eq_zero_iff, ExactStructure.Ext1.toExt_mk]
  exact h0

/-- The composite `SocleInj(u, l + 1) ≫ Proj(u, l)` vanishes in `FinMod`. -/
@[reassoc (attr := simp)]
theorem regularTubeRaySocleInj_comp_proj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    regularTubeRaySocleInj.{u, v, w} hS u (l + 1) ≫ regularTubeRayProj.{u, v, w} hS u l = 0 :=
  fm_ext ((rayStep.{u, v, w} hS l).socleZero u)

/-- The composite `(SocleInj(u, l + 1)).hom ≫ (Proj(u, l)).hom` vanishes in `ModuleCat`. -/
@[reassoc (attr := simp)]
theorem regularTubeRaySocleInj_comp_proj_hom (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    (regularTubeRaySocleInj.{u, v, w} hS u (l + 1)).hom ≫
      (regularTubeRayProj.{u, v, w} hS u l).hom = 0 :=
  (rayStep.{u, v, w} hS l).socleZero u

/-- Short exact sequence `0 → S_{u - (l + 1)} → P(u, l + 1) → P(u, l) → 0` in `ModuleCat`. -/
theorem shortExact_regularTubeRay_socle (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    (ShortComplex.mk (regularTubeRaySocleInj.{u, v, w} hS u (l + 1)).hom
      (regularTubeRayProj.{u, v, w} hS u l).hom
      (regularTubeRaySocleInj_comp_proj_hom.{u, v, w} hS u l)).ShortExact :=
  (rayStep.{u, v, w} hS l).socleExact u

/-- Short exact sequence `0 → S_{u - (l + 1)} → P(u, l + 1) → P(u, l) → 0` in `FinMod`. -/
theorem shortExact_regularTubeRay_socle_finMod
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    (ShortComplex.mk (regularTubeRaySocleInj.{u, v, w} hS u (l + 1))
      (regularTubeRayProj.{u, v, w} hS u l)
      (regularTubeRaySocleInj_comp_proj.{u, v, w} hS u l)).ShortExact :=
  fullSub_shortExact_of_map_mod _ (shortExact_regularTubeRay_socle.{u, v, w} hS u l)

/-- `regularTubeRaySocleInj hS u l` is a monomorphism in `FinMod`. -/
instance mono_regularTubeRaySocleInj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) : Mono (regularTubeRaySocleInj.{u, v, w} hS u l) := by
  cases l with
  | zero => rw [regularTubeRaySocleInj_zero.{u, v, w}]; infer_instance
  | succ l => exact (shortExact_regularTubeRay_socle_finMod.{u, v, w} hS u l).mono_f

/-- `regularTubeRaySocleInj hS u l` is a monomorphism in `ModuleCat`. -/
instance mono_regularTubeRaySocleInj_hom (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) : Mono (regularTubeRaySocleInj.{u, v, w} hS u l).hom :=
  have := (ModuleCat.finDimProp k (pathAlgebra k Q)).preservesMonomorphisms_ι_of_isNormalEpiCategory
  (ModuleCat.finDimProp k (pathAlgebra k Q)).ι.map_mono (regularTubeRaySocleInj.{u, v, w} hS u l)

/-- `regularTubeRayProj hS u l` is an epimorphism in `ModuleCat`. -/
instance epi_regularTubeRayProj_hom (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) : Epi (regularTubeRayProj.{u, v, w} hS u l).hom :=
  (shortExact_regularTubeRay_socle.{u, v, w} hS u l).epi_g

/-- `regularTubeRayProj hS u l` is an epimorphism in `FinMod`. -/
instance epi_regularTubeRayProj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Epi (regularTubeRayProj.{u, v, w} hS u l) :=
  (shortExact_regularTubeRay_socle_finMod.{u, v, w} hS u l).epi_g

/-- `regularTubeRayProj hS u l ≫ regularTubeRayTopProj hS u l =
regularTubeRayTopProj hS u (l + 1)`. -/
@[reassoc (attr := simp)]
theorem regularTubeRayProj_comp_topProj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    regularTubeRayProj.{u, v, w} hS u l ≫ regularTubeRayTopProj.{u, v, w} hS u l =
      regularTubeRayTopProj.{u, v, w} hS u (l + 1) :=
  (rayStep.{u, v, w} hS l).projCompTop u

/-- Compatibility square `Incl(u, l + 1) ≫ Proj(u, l + 1) = Proj(u - 1, l) ≫ Incl(u, l)`. -/
@[reassoc]
theorem regularTubeRayIncl_comp_proj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    regularTubeRayIncl.{u, v, w} hS u (l + 1) ≫ regularTubeRayProj.{u, v, w} hS u (l + 1) =
      regularTubeRayProj.{u, v, w} hS ⟨u.val - 1⟩ l ≫ regularTubeRayIncl.{u, v, w} hS u l :=
  (rayStepSuccLift.{u, v, w} hS (rayStep.{u, v, w} hS l) u).inclCompProj

/-- Factorization of `SocleInj(u, l + 1)` through `SocleInj(u - 1, l)` and `Incl(u, l)`. -/
theorem regularTubeRaySocleInj_succ (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    regularTubeRaySocleInj.{u, v, w} hS u (l + 1) =
      (eqToHom (congrArg (orbitSimple.{u, v, w} hS) (CyclicQuiver.ext (by
        simp only [Nat.cast_add, Nat.cast_one]; ring))) ≫
          regularTubeRaySocleInj.{u, v, w} hS ⟨u.val - 1⟩ l) ≫
        regularTubeRayIncl.{u, v, w} hS u l :=
  (rayStep.{u, v, w} hS l).socleSucc u

/-- `SocleInj(u, l + 1) ≫ TopProj(u, l + 1) = 0` for all `l`. -/
@[reassoc (attr := simp)]
theorem regularTubeRaySocleInj_comp_topProj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    regularTubeRaySocleInj.{u, v, w} hS u (l + 1) ≫
      regularTubeRayTopProj.{u, v, w} hS u (l + 1) = 0 := by
  rw [regularTubeRaySocleInj_succ.{u, v, w} hS u l, Category.assoc,
    regularTubeRayIncl_comp_topProj.{u, v, w} hS u l, Limits.comp_zero]

private noncomputable def regularTubeRayProjAdd
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    ∀ d : ℕ, regularTubeRay.{u, v, w} hS u (l + d) ⟶ regularTubeRay.{u, v, w} hS u l
  | 0 => 𝟙 (regularTubeRay.{u, v, w} hS u l)
  | d + 1 => regularTubeRayProj.{u, v, w} hS u (l + d) ≫ regularTubeRayProjAdd u l d

private lemma epi_regularTubeRayProjAdd (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l d : ℕ) : Epi (regularTubeRayProjAdd.{u, v, w} hS u l d) := by
  induction d with
  | zero => exact inferInstanceAs (Epi (𝟙 _))
  | succ d ih => exact epi_comp _ _

private lemma regularTubeRayProjAdd_comp (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l d₁ d₂ : ℕ) :
    regularTubeRayProjAdd.{u, v, w} hS u (l + d₁) d₂ ≫
      regularTubeRayProjAdd.{u, v, w} hS u l d₁ =
      eqToHom (by rw [Nat.add_assoc]) ≫ regularTubeRayProjAdd.{u, v, w} hS u l (d₁ + d₂) := by
  induction d₂ with
  | zero => simp [regularTubeRayProjAdd]
  | succ d₂ ih =>
    have hproj : ∀ {a b : ℕ} (h : a = b),
        regularTubeRayProj.{u, v, w} hS u a ≫
          eqToHom (congrArg (regularTubeRay.{u, v, w} hS u) h) =
        eqToHom (congrArg (regularTubeRay.{u, v, w} hS u) (congrArg (· + 1) h)) ≫
          regularTubeRayProj.{u, v, w} hS u b := by rintro a _ rfl; simp
    change (regularTubeRayProj.{u, v, w} hS u (l + d₁ + d₂) ≫
        regularTubeRayProjAdd.{u, v, w} hS u (l + d₁) d₂) ≫
      regularTubeRayProjAdd.{u, v, w} hS u l d₁ = _
    rw [Category.assoc, ih, ← Category.assoc, hproj (Nat.add_assoc l d₁ d₂), Category.assoc]
    rfl

private lemma regularTubeRayProjAdd_comp_topProj
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l d : ℕ) :
    regularTubeRayProjAdd.{u, v, w} hS u l d ≫ regularTubeRayTopProj.{u, v, w} hS u l =
      regularTubeRayTopProj.{u, v, w} hS u (l + d) := by
  induction d with
  | zero => simp [regularTubeRayProjAdd]
  | succ d ih =>
    change (regularTubeRayProj.{u, v, w} hS u (l + d) ≫
        regularTubeRayProjAdd.{u, v, w} hS u l d) ≫
      regularTubeRayTopProj.{u, v, w} hS u l = _
    rw [Category.assoc, ih, regularTubeRayProj_comp_topProj.{u, v, w}]
    rfl

private lemma regularTubeRayIncl_comp_projAdd
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l d : ℕ) :
    regularTubeRayIncl.{u, v, w} hS u (l + d) ≫
      (eqToHom (by rw [Nat.add_right_comm]) ≫
        regularTubeRayProjAdd.{u, v, w} hS u (l + 1) d) =
      regularTubeRayProjAdd.{u, v, w} hS ⟨u.val - 1⟩ l d ≫
        regularTubeRayIncl.{u, v, w} hS u l := by
  induction d with
  | zero => simp [regularTubeRayProjAdd]
  | succ d ih =>
    have hproj : ∀ {a b : ℕ} (h : a = b),
        eqToHom (congrArg (regularTubeRay.{u, v, w} hS u) (congrArg (· + 1) h.symm)) ≫
          regularTubeRayProj.{u, v, w} hS u a =
        regularTubeRayProj.{u, v, w} hS u b ≫
          eqToHom (congrArg (regularTubeRay.{u, v, w} hS u) h.symm) := by rintro a _ rfl; simp
    change regularTubeRayIncl.{u, v, w} hS u (l + d + 1) ≫
        (eqToHom _ ≫ regularTubeRayProj.{u, v, w} hS u (l + 1 + d) ≫
          regularTubeRayProjAdd.{u, v, w} hS u (l + 1) d) = _
    rw [← Category.assoc (eqToHom _), hproj (Nat.add_right_comm l 1 d),
      Category.assoc (regularTubeRayProj.{u, v, w} hS u (l + d + 1)),
      ← Category.assoc (regularTubeRayIncl.{u, v, w} hS u (l + d + 1)),
      regularTubeRayIncl_comp_proj.{u, v, w}, Category.assoc, ih, ← Category.assoc]
    rfl

/-- Iterated projection `regularTubeRay hS u m ⟶ regularTubeRay hS u l` for `l ≤ m`. -/
noncomputable def regularTubeRayProjLe (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l m : ℕ} (hlm : l ≤ m) :
    regularTubeRay.{u, v, w} hS u m ⟶ regularTubeRay.{u, v, w} hS u l :=
  eqToHom (congrArg (regularTubeRay.{u, v, w} hS u) (Nat.add_sub_cancel' hlm).symm) ≫
    regularTubeRayProjAdd.{u, v, w} hS u l (m - l)

private lemma regularTubeRayProjLe_eq_cast_projAdd
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l d m : ℕ} (hm : m = l + d) (h : l ≤ m) :
    regularTubeRayProjLe.{u, v, w} hS u h =
      eqToHom (congrArg (regularTubeRay.{u, v, w} hS u) hm) ≫
        regularTubeRayProjAdd.{u, v, w} hS u l d := by
  subst hm
  dsimp [regularTubeRayProjLe]
  rw [Category.id_comp]
  have haux : ∀ {d₁ : ℕ} (hd : d₁ = d)
      (heq : regularTubeRay.{u, v, w} hS u (l + d) = regularTubeRay.{u, v, w} hS u (l + d₁)),
      eqToHom heq ≫ regularTubeRayProjAdd.{u, v, w} hS u l d₁ =
        regularTubeRayProjAdd.{u, v, w} hS u l d := by rintro _ rfl _; simp
  exact haux (Nat.add_sub_cancel_left l d) _

/-- Reflexivity of iterated projections: `regularTubeRayProjLe hS u (le_refl l) = 𝟙 _`. -/
@[simp] theorem regularTubeRayProjLe_refl (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    regularTubeRayProjLe.{u, v, w} hS u (le_refl l) = 𝟙 (regularTubeRay.{u, v, w} hS u l) := by
  rw [regularTubeRayProjLe_eq_cast_projAdd.{u, v, w} hS u (d := 0) rfl (le_refl l),
    eqToHom_refl, Category.id_comp]
  rfl

/-- One-step iterated projection equals `regularTubeRayProj`. -/
@[simp] theorem regularTubeRayProjLe_step (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    regularTubeRayProjLe.{u, v, w} hS u (Nat.le_succ l) =
      regularTubeRayProj.{u, v, w} hS u l := by
  rw [regularTubeRayProjLe_eq_cast_projAdd.{u, v, w} hS u (d := 1) rfl (Nat.le_succ l),
    eqToHom_refl, Category.id_comp]
  exact Category.comp_id _

/-- Composition of iterated projections along `l ≤ m ≤ n`. -/
@[simp] theorem regularTubeRayProjLe_comp (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    regularTubeRayProjLe.{u, v, w} hS u hmn ≫ regularTubeRayProjLe.{u, v, w} hS u hlm =
      regularTubeRayProjLe.{u, v, w} hS u (hlm.trans hmn) := by
  obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hlm
  obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [regularTubeRayProjLe_eq_cast_projAdd.{u, v, w} hS u rfl hlm,
    regularTubeRayProjLe_eq_cast_projAdd.{u, v, w} hS u rfl hmn]
  simpa [regularTubeRayProjAdd_comp.{u, v, w}] using
    (regularTubeRayProjLe_eq_cast_projAdd.{u, v, w} hS u (Nat.add_assoc l d₁ d₂)
      (hlm.trans hmn)).symm

/-- Every iterated projection `regularTubeRayProjLe` is an epimorphism in `FinMod`. -/
instance epi_regularTubeRayProjLe (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l m : ℕ} (hlm : l ≤ m) : Epi (regularTubeRayProjLe.{u, v, w} hS u hlm) := by
  let _ := epi_regularTubeRayProjAdd.{u, v, w} hS u l (m - l)
  dsimp [regularTubeRayProjLe]; exact epi_comp _ _

/-- Every iterated projection `(regularTubeRayProjLe hS u hlm).hom` is an epimorphism in
`ModuleCat`. -/
instance epi_regularTubeRayProjLe_hom (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l m : ℕ} (hlm : l ≤ m) : Epi (regularTubeRayProjLe.{u, v, w} hS u hlm).hom :=
  have := (ModuleCat.finDimProp k (pathAlgebra k Q)).preservesEpimorphisms_ι_of_isNormalMonoCategory
  (ModuleCat.finDimProp k (pathAlgebra k Q)).ι.map_epi (regularTubeRayProjLe.{u, v, w} hS u hlm)

/-- Iterated projections commute with `regularTubeRayTopProj`. -/
@[reassoc (attr := simp)]
theorem regularTubeRayProjLe_comp_topProj (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l m : ℕ} (hlm : l ≤ m) :
    regularTubeRayProjLe.{u, v, w} hS u hlm ≫ regularTubeRayTopProj.{u, v, w} hS u l =
      regularTubeRayTopProj.{u, v, w} hS u m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlm
  rw [regularTubeRayProjLe_eq_cast_projAdd.{u, v, w} hS u rfl hlm, eqToHom_refl,
    Category.id_comp, regularTubeRayProjAdd_comp_topProj.{u, v, w}]

/-- Compatibility of `regularTubeRayIncl` with `regularTubeRayProjLe`. -/
@[reassoc]
theorem regularTubeRayIncl_comp_projLe (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l m : ℕ} (hlm : l ≤ m) :
    regularTubeRayIncl.{u, v, w} hS u m ≫
        regularTubeRayProjLe.{u, v, w} hS u (Nat.succ_le_succ hlm) =
      regularTubeRayProjLe.{u, v, w} hS ⟨u.val - 1⟩ hlm ≫ regularTubeRayIncl.{u, v, w} hS u l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlm
  rw [regularTubeRayProjLe_eq_cast_projAdd.{u, v, w} hS ⟨u.val - 1⟩ rfl hlm, eqToHom_refl,
    Category.id_comp, regularTubeRayProjLe_eq_cast_projAdd.{u, v, w} hS u
      (Nat.add_right_comm l d 1) (Nat.succ_le_succ hlm)]
  exact regularTubeRayIncl_comp_projAdd.{u, v, w} hS u l d

end RayTower

/-! ### 3. Exact Hom and Ext¹ Invariants on Regular Tube Rays -/

section HomExtInvariants

variable {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
  [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
  {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
  (hS : isRegularSimple k (pathAlgebra k Q) S)

private noncomputable def precompExt1Hom {X Y Z : ModuleCat.{max u v w} (pathAlgebra k Q)}
    (ξ : Ext.{max u v w} X Y 1) : (Y ⟶ Z) →ₗ[k] Ext.{max u v w} X Z 1 where
  toFun f := ξ.comp (Ext.mk₀ f) (add_zero 1)
  map_add' f g := by rw [Ext.mk₀_add, Ext.comp_add]
  map_smul' r f := by rw [Ext.mk₀_smul, Ext.comp_smul]; rfl

private noncomputable def postcompExt1Hom {X Y Z : ModuleCat.{max u v w} (pathAlgebra k Q)}
    (ξ : Ext.{max u v w} Y Z 1) : (X ⟶ Y) →ₗ[k] Ext.{max u v w} X Z 1 where
  toFun f := (Ext.mk₀ f).comp ξ (zero_add 1)
  map_add' f g := by rw [Ext.mk₀_add, Ext.add_comp]
  map_smul' r f := by rw [Ext.mk₀_smul, Ext.smul_comp]; rfl

private noncomputable def ext1Top (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    (ExactStructure.abelian (ModuleCat.{max u v w} (pathAlgebra k Q))).Ext1
      (orbitSimple.{u, v, w} hS u).obj (regularTubeRay.{u, v, w} hS ⟨u.val - 1⟩ l).obj :=
  ExactStructure.Ext1.mk
    ⟨(regularTubeRay.{u, v, w} hS u (l + 1)).obj, (regularTubeRayIncl.{u, v, w} hS u l).hom,
      (regularTubeRayTopProj.{u, v, w} hS u (l + 1)).hom,
      regularTubeRayIncl_comp_topProj_hom.{u, v, w} hS u l,
      (ExactStructure.abelian_conflation _).mpr (shortExact_regularTubeRay_top.{u, v, w} hS u l)⟩

private noncomputable def ext1Socle (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    (l : ℕ) :
    (ExactStructure.abelian (ModuleCat.{max u v w} (pathAlgebra k Q))).Ext1
      (regularTubeRay.{u, v, w} hS u l).obj
      (orbitSimple.{u, v, w} hS
        ⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩).obj :=
  ExactStructure.Ext1.mk
    ⟨(regularTubeRay.{u, v, w} hS u (l + 1)).obj,
      (regularTubeRaySocleInj.{u, v, w} hS u (l +
        1)).hom, (regularTubeRayProj.{u, v, w} hS u l).hom,
      regularTubeRaySocleInj_comp_proj_hom.{u, v, w} hS u l,
      (ExactStructure.abelian_conflation _).mpr (shortExact_regularTubeRay_socle.{u, v, w} hS u l)⟩

private lemma pushout_topProj_ext1Top_ne_zero (l : ℕ)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    (ext1Top.{u, v, w} hS u l).pushout
      (regularTubeRayTopProj.{u, v, w} hS ⟨u.val - 1⟩ l).hom ≠ 0 := by
  induction l generalizing u with
  | zero =>
    have : IsIso (regularTubeRayTopProj.{u, v, w} hS ⟨u.val - 1⟩ 0) := by
      rw [regularTubeRayTopProj_zero.{u, v, w}]; infer_instance
    have : IsIso (regularTubeRayTopProj.{u, v, w} hS ⟨u.val - 1⟩ 0).hom :=
      isIso_fullSub_hom _ _
    exact ext1_pushout_ne_zero_of_isIso (ext1_regularTubeRay_top_ne_zero.{u, v, w} hS u 0) _
  | succ l ih =>
    have heq : (ext1Top.{u, v, w} hS u (l + 1)).pushout
        (regularTubeRayProj.{u, v, w} hS ⟨u.val - 1⟩ l).hom = ext1Top.{u, v, w} hS u l :=
      (ExactStructure.Ext1.pushout_mk_eq_pullback_mk
        (regularTubeRayProj.{u, v, w} hS u (l + 1)).hom
        (congrArg (·.hom) (regularTubeRayIncl_comp_proj.{u, v, w} hS u l))
        (by
          rw [← ObjectProperty.FullSubcategory.comp_hom,
            regularTubeRayProj_comp_topProj.{u, v, w}, Category.comp_id])).trans
        (ExactStructure.Ext1.pullback_id _)
    rw [← regularTubeRayProj_comp_topProj.{u, v, w} hS ⟨u.val - 1⟩ l,
      ObjectProperty.FullSubcategory.comp_hom, ← ExactStructure.Ext1.pushout_pushout, heq]
    exact ih u

/-- Precomposition by `(regularTubeRayTopProj hS u l).hom` induces a bijection
`((orbitSimple hS u).obj ⟶ (orbitSimple hS w).obj) →
((regularTubeRay hS u l).obj ⟶ (orbitSimple hS w).obj)`. -/
theorem topProj_precomp_bijective_orbitSimple
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Function.Bijective (fun f : (orbitSimple.{u, v, w} hS u).obj ⟶
        (orbitSimple.{u, v, w} hS w).obj ↦
      (regularTubeRayTopProj.{u, v, w} hS u l).hom ≫ f) := by
  refine ⟨fun _ _ h ↦ ?_, ?_⟩
  · have :=
      (ModuleCat.finDimProp k (pathAlgebra k Q)).preservesEpimorphisms_ι_of_isNormalMonoCategory
    have : Epi (regularTubeRayTopProj.{u, v, w} hS u l).hom :=
      (ModuleCat.finDimProp k (pathAlgebra k Q)).ι.map_epi _
    exact (cancel_epi _).mp h
  · induction l generalizing u w with
    | zero =>
      intro g
      refine ⟨(eqToHom (regularTubeRay_zero.{u, v, w} hS u).symm).hom ≫ g, ?_⟩
      dsimp only
      rw [regularTubeRayTopProj_zero.{u, v, w}, ← Category.assoc,
        ← ObjectProperty.FullSubcategory.comp_hom, eqToHom_trans, eqToHom_refl,
        ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
    | succ l ih =>
      intro g
      let sc := shortExact_regularTubeRay_top.{u, v, w} hS u l
      obtain ⟨h₀, hh₀⟩ := ih ⟨u.val - 1⟩ w ((regularTubeRayIncl.{u, v, w} hS u l).hom ≫ g)
      dsimp only at hh₀
      have hh₁ : (regularTubeRayIncl.{u, v, w} hS u l).hom ≫ g = 0 := by
        by_cases hw : w = ⟨u.val - 1⟩
        · subst hw
          let ξ := (ext1Top.{u, v, w} hS u l).pushout
            (regularTubeRayTopProj.{u, v, w} hS ⟨u.val - 1⟩ l).hom
          let T := precompExt1Hom.{u, v, w} (Z := (orbitSimple.{u, v, w} hS ⟨u.val - 1⟩).obj)
            ξ.toExt
          have hT_id : T (𝟙 _) ≠ 0 := by
            change ξ.toExt.comp (Ext.mk₀ (𝟙 _)) (add_zero 1) ≠ 0
            rw [Ext.comp_mk₀_id]
            exact mt (ExactStructure.Ext1.toExt_eq_zero_iff _).mp
              (pushout_topProj_ext1Top_ne_zero.{u, v, w} hS l u)
          have hT_inj := injective_of_finrank_eq_one_of_ne_zero T
            (finrank_hom_orbitSimple_self.{u, v, w} hS ⟨u.val - 1⟩) hT_id
          have hTh₀ : T h₀ = 0 := by
            change ξ.toExt.comp (Ext.mk₀ h₀) (add_zero 1) = 0
            dsimp [ξ, ext1Top]
            rw [ExactStructure.Ext1.toExt_pushout, ExactStructure.Ext1.toExt_mk,
              Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hh₀, ← Ext.mk₀_comp_mk₀,
              ← Ext.comp_assoc_of_third_deg_zero, sc.extClass_comp, Ext.zero_comp]
          rw [← hh₀, hT_inj (hTh₀.trans T.map_zero.symm), Limits.comp_zero]
        · rw [← hh₀, (subsingleton_hom_orbitSimple_of_ne.{u, v, w} hS (Ne.symm hw)).elim h₀ 0,
            Limits.comp_zero]
      have hx : (Ext.mk₀ (regularTubeRayIncl.{u, v, w} hS u l).hom).comp (Ext.mk₀ g)
          (zero_add 0) = 0 := by
        rw [Ext.mk₀_comp_mk₀, hh₁, Ext.mk₀_zero]
      obtain ⟨x, hx'⟩ := Ext.contravariant_sequence_exact₂ sc (orbitSimple.{u, v, w} hS w).obj
        (Ext.mk₀ g) hx
      refine ⟨Ext.linearEquiv₀ (R := k) x, ?_⟩
      apply (Ext.linearEquiv₀ (R := k)).symm.injective
      rw [Ext.linearEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_linearEquiv₀_apply]
      exact hx'

/-- Linear equivalence induced by precomposition with `(regularTubeRayTopProj hS u l).hom`. -/
noncomputable def topProjPrecompEquivOrbitSimple
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    ((orbitSimple.{u, v, w} hS u).obj ⟶ (orbitSimple.{u, v, w} hS w).obj) ≃ₗ[k]
      ((regularTubeRay.{u, v, w} hS u l).obj ⟶ (orbitSimple.{u, v, w} hS w).obj) :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ (regularTubeRayTopProj.{u, v, w} hS u l).hom ≫ f
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    (topProj_precomp_bijective_orbitSimple.{u, v, w} hS u w l)

/-- Precomposition by `regularTubeRayTopProj hS u l` is bijective in `FinMod`. -/
theorem topProj_precomp_bijective_orbitSimple_finMod
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Function.Bijective (fun f : orbitSimple.{u, v, w} hS u ⟶ orbitSimple.{u, v, w} hS w ↦
      regularTubeRayTopProj.{u, v, w} hS u l ≫ f) :=
  bijective_finMod_of_hom (topProj_precomp_bijective_orbitSimple.{u, v, w} hS u w l)

/-- Dimension of `Hom(P(u, l), S_w)` over `k`. -/
theorem finrank_hom_regularTubeRay_orbitSimple
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Module.finrank k
      ((regularTubeRay.{u, v, w} hS u l).obj ⟶ (orbitSimple.{u, v, w} hS w).obj) =
      if u = w then 1 else 0 := by
  rw [← (topProjPrecompEquivOrbitSimple.{u, v, w} hS u w l).finrank_eq]
  split_ifs with h
  · subst h; exact finrank_hom_orbitSimple_self.{u, v, w} hS u
  · have := subsingleton_hom_orbitSimple_of_ne.{u, v, w} hS h
    exact Module.finrank_zero_of_subsingleton

private lemma pullback_socleInj_ext1Socle_ne_zero (l : ℕ)
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    (ext1Socle.{u, v, w} hS u l).pullback
      (regularTubeRaySocleInj.{u, v, w} hS u l).hom ≠ 0 := by
  induction l generalizing u with
  | zero =>
    have : IsIso (regularTubeRaySocleInj.{u, v, w} hS u 0) := by
      rw [regularTubeRaySocleInj_zero.{u, v, w}]; infer_instance
    have : IsIso (regularTubeRaySocleInj.{u, v, w} hS u 0).hom := isIso_fullSub_hom _ _
    refine ext1_pullback_ne_zero_of_isIso ?_ _
    let cast₁ : orbitSimple.{u, v, w} hS
        ⟨u.val - ((0 + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ ⟶
        regularTubeRay.{u, v, w} hS ⟨u.val - 1⟩ 0 :=
      eqToHom (congrArg (orbitSimple.{u, v, w} hS) (CyclicQuiver.ext (by simp))) ≫
        regularTubeRaySocleInj.{u, v, w} hS ⟨u.val - 1⟩ 0
    have : IsIso cast₁ := by
      dsimp [cast₁]; rw [regularTubeRaySocleInj_zero.{u, v, w}]; infer_instance
    have : IsIso cast₁.hom := isIso_fullSub_hom _ cast₁
    have : IsIso (regularTubeRayTopProj.{u, v, w} hS u 0) := by
      rw [regularTubeRayTopProj_zero.{u, v, w}]; infer_instance
    have : IsIso (regularTubeRayTopProj.{u, v, w} hS u 0).hom := isIso_fullSub_hom _ _
    have hsq : (ext1Socle.{u, v, w} hS u 0).pushout cast₁.hom =
        (ext1Top.{u, v, w} hS u 0).pullback (regularTubeRayTopProj.{u, v, w} hS u 0).hom :=
      ExactStructure.Ext1.pushout_mk_eq_pullback_mk (𝟙 _)
        (by dsimp [ext1Socle, ext1Top, cast₁]
            rw [Category.comp_id, regularTubeRaySocleInj_succ.{u, v, w} hS u 0]
            simp only [ObjectProperty.FullSubcategory.comp_hom])
        (by dsimp [ext1Socle, ext1Top]
            rw [Category.id_comp, ← ObjectProperty.FullSubcategory.comp_hom,
              regularTubeRayProj_comp_topProj.{u, v, w} hS u 0])
    intro h0
    have htop0 : (ext1Top.{u, v, w} hS u 0).pullback
        (regularTubeRayTopProj.{u, v, w} hS u 0).hom = 0 := by
      rw [← hsq, h0, ExactStructure.Ext1.zero_pushout]
    exact ext1_pullback_ne_zero_of_isIso (ext1_regularTubeRay_top_ne_zero.{u, v, w} hS u 0) _ htop0
  | succ l ih =>
    have h₂ : (⟨u.val - ((l + 1 + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :
        CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) =
      ⟨(⟨u.val - 1⟩ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val -
        ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :=
      CyclicQuiver.ext (by simp only [Nat.cast_add, Nat.cast_one]; ring)
    have h₃ : (⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :
        CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) =
      ⟨(⟨u.val - 1⟩ : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val -
        (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :=
      CyclicQuiver.ext (by simp only [Nat.cast_add, Nat.cast_one]; ring)
    let cast₂ := eqToHom (congrArg (orbitSimple.{u, v, w} hS) h₂)
    let cast₃ := eqToHom (congrArg (orbitSimple.{u, v, w} hS) h₃)
    have : IsIso cast₂.hom := isIso_fullSub_hom _ cast₂
    have : IsIso cast₃.hom := isIso_fullSub_hom _ cast₃
    have hsq : (ext1Socle.{u, v, w} hS ⟨u.val - 1⟩ l).pushout (inv cast₂.hom) =
        (ext1Socle.{u, v, w} hS u (l + 1)).pullback (regularTubeRayIncl.{u, v, w} hS u l).hom :=
      ExactStructure.Ext1.pushout_mk_eq_pullback_mk (regularTubeRayIncl.{u, v, w} hS u (l + 1)).hom
        (by dsimp [ext1Socle]
            rw [regularTubeRaySocleInj_succ.{u, v, w} hS u (l + 1),
              ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
              ← Category.assoc, IsIso.inv_hom_id_assoc])
        (congrArg (·.hom) (regularTubeRayIncl_comp_proj.{u, v, w} hS u l))
    rw [regularTubeRaySocleInj_succ.{u, v, w} hS u l, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom, ← ExactStructure.Ext1.pullback_pullback, ← hsq,
      ExactStructure.Ext1.pushout_pullback, ← ExactStructure.Ext1.pullback_pullback]
    exact ext1_pushout_ne_zero_of_isIso
      (ext1_pullback_ne_zero_of_isIso (ih ⟨u.val - 1⟩) cast₃.hom) (inv cast₂.hom)

/-- Postcomposition by `(regularTubeRaySocleInj hS u l).hom` induces a bijection
`((orbitSimple hS w).obj ⟶ (orbitSimple hS ⟨u.val - (l : ZMod r)⟩).obj) →
((orbitSimple hS w).obj ⟶ (regularTubeRay hS u l).obj)`. -/
theorem socleInj_postcomp_bijective_orbitSimple
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Function.Bijective
      (fun f : (orbitSimple.{u, v, w} hS w).obj ⟶
          (orbitSimple.{u, v, w} hS
            ⟨u.val - (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩).obj ↦
        f ≫ (regularTubeRaySocleInj.{u, v, w} hS u l).hom) := by
  refine ⟨fun _ _ h ↦ (cancel_mono _).mp h, ?_⟩
  induction l generalizing u w with
  | zero =>
    intro g
    have h0 : orbitSimple.{u, v, w} hS
        ⟨u.val - ((0 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ =
        regularTubeRay.{u, v, w} hS u 0 := by
      rw [regularTubeRay_zero.{u, v, w}]; congr 1; exact CyclicQuiver.ext (by simp)
    refine ⟨g ≫ (eqToHom h0.symm).hom, ?_⟩
    dsimp only
    rw [regularTubeRaySocleInj_zero.{u, v, w}, Category.assoc,
      ← ObjectProperty.FullSubcategory.comp_hom, eqToHom_trans, eqToHom_refl,
      ObjectProperty.FullSubcategory.id_hom, Category.comp_id]
  | succ l ih =>
    intro g
    let sc := shortExact_regularTubeRay_socle.{u, v, w} hS u l
    obtain ⟨h₀, hh₀⟩ := ih u w (g ≫ (regularTubeRayProj.{u, v, w} hS u l).hom)
    dsimp only at hh₀
    have hh₁ : g ≫ (regularTubeRayProj.{u, v, w} hS u l).hom = 0 := by
      by_cases hw : w = ⟨u.val - (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩
      · let ξ := (ext1Socle.{u, v, w} hS u l).pullback
          (regularTubeRaySocleInj.{u, v, w} hS u l).hom
        let T := postcompExt1Hom.{u, v, w} (X := (orbitSimple.{u, v, w} hS w).obj) ξ.toExt
        let v₀_fm := eqToHom (congrArg (orbitSimple.{u, v, w} hS) hw)
        have : IsIso v₀_fm.hom := isIso_fullSub_hom _ v₀_fm
        have hTv₀ : T v₀_fm.hom ≠ 0 := by
          change (Ext.mk₀ v₀_fm.hom).comp ξ.toExt (zero_add 1) ≠ 0
          rw [← ExactStructure.Ext1.toExt_pullback]
          exact mt (ExactStructure.Ext1.toExt_eq_zero_iff _).mp
            (ext1_pullback_ne_zero_of_isIso
              (pullback_socleInj_ext1Socle_ne_zero.{u, v, w} hS l u) v₀_fm.hom)
        have hdim_dom :
            Module.finrank k ((orbitSimple.{u, v, w} hS w).obj ⟶ (orbitSimple.{u, v, w} hS
              ⟨u.val - (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩).obj) = 1 := by
          rw [hw]; exact finrank_hom_orbitSimple_self.{u, v, w} hS _
        have hTh₀ : T h₀ = 0 := by
          change (Ext.mk₀ h₀).comp ξ.toExt (zero_add 1) = 0
          dsimp [ξ, ext1Socle]
          rw [ExactStructure.Ext1.toExt_pullback, ExactStructure.Ext1.toExt_mk,
            ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hh₀, ← Ext.mk₀_comp_mk₀,
            Ext.comp_assoc_of_second_deg_zero, sc.comp_extClass, Ext.comp_zero]
        rw [← hh₀, (injective_of_finrank_eq_one_of_ne_zero T hdim_dom hTv₀)
          (hTh₀.trans T.map_zero.symm), Limits.zero_comp]
      · rw [← hh₀, (subsingleton_hom_orbitSimple_of_ne.{u, v, w} hS hw).elim h₀ 0,
          Limits.zero_comp]
    have hx : (Ext.mk₀ g).comp (Ext.mk₀ (regularTubeRayProj.{u, v, w} hS u l).hom)
        (add_zero 0) = 0 := by
      rw [Ext.mk₀_comp_mk₀, hh₁, Ext.mk₀_zero]
    obtain ⟨x, hx'⟩ := Ext.covariant_sequence_exact₂ (orbitSimple.{u, v, w} hS w).obj sc
      (Ext.mk₀ g) hx
    refine ⟨Ext.linearEquiv₀ (R := k) x, ?_⟩
    apply (Ext.linearEquiv₀ (R := k)).symm.injective
    rw [Ext.linearEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_linearEquiv₀_apply]
    exact hx'

/-- Linear equivalence induced by postcomposition with `(regularTubeRaySocleInj hS u l).hom`. -/
noncomputable def socleInjPostcompEquivOrbitSimple
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    ((orbitSimple.{u, v, w} hS w).obj ⟶
        (orbitSimple.{u, v, w} hS
          ⟨u.val - (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩).obj) ≃ₗ[k]
      ((orbitSimple.{u, v, w} hS w).obj ⟶ (regularTubeRay.{u, v, w} hS u l).obj) :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ f ≫ (regularTubeRaySocleInj.{u, v, w} hS u l).hom
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    (socleInj_postcomp_bijective_orbitSimple.{u, v, w} hS u w l)

/-- Postcomposition by `regularTubeRaySocleInj hS u l` is bijective in `FinMod`. -/
theorem socleInj_postcomp_bijective_orbitSimple_finMod
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Function.Bijective
      (fun f : orbitSimple.{u, v, w} hS w ⟶
          orbitSimple.{u, v, w} hS ⟨u.val - (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ ↦
        f ≫ regularTubeRaySocleInj.{u, v, w} hS u l) :=
  bijective_finMod_post_of_hom (socleInj_postcomp_bijective_orbitSimple.{u, v, w} hS u w l)

/-- Dimension of `Hom(S_w, P(u, l))` over `k`. -/
theorem finrank_hom_orbitSimple_regularTubeRay
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Module.finrank k
      ((orbitSimple.{u, v, w} hS w).obj ⟶ (regularTubeRay.{u, v, w} hS u l).obj) =
      if w = ⟨u.val - (l : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ then 1 else 0 := by
  rw [← (socleInjPostcompEquivOrbitSimple.{u, v, w} hS u w l).finrank_eq]
  split_ifs with h
  · rw [h]; exact finrank_hom_orbitSimple_self.{u, v, w} hS _
  · have := subsingleton_hom_orbitSimple_of_ne.{u, v, w} hS h
    exact Module.finrank_zero_of_subsingleton

private lemma connecting_socle_injective
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Function.Injective (precompExt1Hom.{u, v, w} (Z := (orbitSimple.{u, v, w} hS w).obj)
      (shortExact_regularTubeRay_socle.{u, v, w} hS u l).extClass) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  change (shortExact_regularTubeRay_socle.{u, v, w} hS u l).extClass.comp (Ext.mk₀ f)
    (add_zero 1) = 0 at hf
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁
    (shortExact_regularTubeRay_socle.{u, v, w} hS u l) (orbitSimple.{u, v, w} hS w).obj
    (Ext.mk₀ f) rfl hf
  obtain ⟨h, hh⟩ := (topProj_precomp_bijective_orbitSimple.{u, v, w} hS u w (l + 1)).2
    (Ext.linearEquiv₀ (R := k) x₂)
  dsimp only at hh
  apply (Ext.linearEquiv₀ (R := k)).symm.injective
  rw [Ext.linearEquiv₀_symm_apply, Ext.linearEquiv₀_symm_apply, ← hx₂,
    ← Ext.mk₀_linearEquiv₀_apply (R := k) x₂, ← hh, Ext.mk₀_comp_mk₀, ← Category.assoc,
    ← ObjectProperty.FullSubcategory.comp_hom, regularTubeRaySocleInj_comp_topProj.{u, v, w}]
  change Ext.mk₀ ((ModuleCat.finDimProp k (pathAlgebra k Q)).ι.map 0 ≫ h) = Ext.mk₀ 0
  rw [Functor.map_zero, Limits.zero_comp]

private lemma connecting_socle_surjective_of_finrank
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ)
    (hdim : Module.finrank k (Ext.{max u v w}
      (regularTubeRay.{u, v, w} hS u l).obj (orbitSimple.{u, v, w} hS w).obj 1) =
      if w = ⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ then 1 else 0) :
    Function.Surjective (precompExt1Hom.{u, v, w} (Z := (orbitSimple.{u, v, w} hS w).obj)
      (shortExact_regularTubeRay_socle.{u, v, w} hS u l).extClass) := by
  have _ := finiteDimensional_hom_moduleCat (k := k) (orbitSimple.{u, v, w} hS
    ⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩).obj
    (orbitSimple.{u, v, w} hS w).obj
  have _ := finiteDimensional_ext_one_moduleCat.{u, v, w}
    (regularTubeRay.{u, v, w} hS u l).obj (orbitSimple.{u, v, w} hS w).obj
  have hdim_eq :
      Module.finrank k ((orbitSimple.{u, v, w} hS
          ⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩).obj ⟶
          (orbitSimple.{u, v, w} hS w).obj) =
        Module.finrank k (Ext.{max u v w}
          (regularTubeRay.{u, v, w} hS u l).obj (orbitSimple.{u, v, w} hS w).obj 1) := by
    rw [hdim]
    split_ifs with h
    · rw [h]; exact finrank_hom_orbitSimple_self.{u, v, w} hS _
    · have := subsingleton_hom_orbitSimple_of_ne.{u, v, w} hS (Ne.symm h)
      exact Module.finrank_zero_of_subsingleton
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
    (connecting_socle_injective.{u, v, w} hS u w l)

/-- Exact `k`-dimension formula `dim_k Ext¹(P(u, l), S_w) = 1` iff `w = u - (l + 1)`. -/
theorem finrank_ext_one_regularTubeRay_orbitSimple
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ) :
    Module.finrank k (Ext.{max u v w}
      (regularTubeRay.{u, v, w} hS u l).obj (orbitSimple.{u, v, w} hS w).obj 1) =
      if w = ⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ then 1 else 0 := by
  induction l generalizing u w with
  | zero =>
    rw [regularTubeRay_zero.{u, v, w}]
    split_ifs with hw
    · have hpred : (⟨u.val - ((0 + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :
          CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) = ⟨u.val - 1⟩ :=
        CyclicQuiver.ext (by simp)
      rw [hw, hpred]; exact finrank_ext_one_orbitSimple_pred.{u, v, w} hS u
    · have hne : w.val ≠ u.val - 1 := fun hval ↦
        hw (CyclicQuiver.ext (by simpa [Nat.cast_one] using hval))
      have := subsingleton_ext_one_orbitSimple_of_ne.{u, v, w} hS hne
      exact Module.finrank_zero_of_subsingleton
  | succ l ih =>
    let sc := shortExact_regularTubeRay_socle.{u, v, w} hS u l
    have hδ_surj := connecting_socle_surjective_of_finrank.{u, v, w} hS u w l (ih u w)
    let preSocle :
        Ext.{max u v w} (regularTubeRay.{u, v, w} hS u (l + 1)).obj
            (orbitSimple.{u, v, w} hS w).obj 1 →ₗ[k]
          Ext.{max u v w} (orbitSimple.{u, v, w} hS
            ⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩).obj
            (orbitSimple.{u, v, w} hS w).obj 1 :=
      { toFun := fun y ↦
          (Ext.mk₀ (regularTubeRaySocleInj.{u, v, w} hS u (l + 1)).hom).comp y (zero_add 1)
        map_add' := fun _ _ ↦ Ext.comp_add _ _ _ _
        map_smul' := fun r y ↦ by rw [Ext.comp_smul]; rfl }
    have hpre_surj : Function.Surjective preSocle := fun z ↦
      Ext.contravariant_sequence_exact₁ sc (orbitSimple.{u, v, w} hS w).obj z
        (by norm_num : 1 + 1 = 2) ((subsingleton_ext_add_two_moduleCat.{u, v, w}
          (regularTubeRay.{u, v, w} hS u l).obj (orbitSimple.{u, v, w} hS w).obj 0).elim _ 0)
    have hpre_inj : Function.Injective preSocle := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₂ sc (orbitSimple.{u, v, w} hS w).obj y hy
      obtain ⟨f, hf⟩ := hδ_surj x
      rw [← hx, ← hf]
      exact sc.comp_extClass_assoc (Ext.mk₀ f) rfl
    rw [(LinearEquiv.ofBijective preSocle ⟨hpre_inj, hpre_surj⟩).finrank_eq]
    split_ifs with hw
    · have heq : (w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) =
          ⟨(⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :
            CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val - 1⟩ := by
        apply CyclicQuiver.ext; rw [hw]; push_cast; ring
      rw [heq]; exact finrank_ext_one_orbitSimple_pred.{u, v, w} hS _
    · have hne : w.val ≠
          (⟨u.val - ((l + 1 : ℕ) : ZMod (regularSimplePeriod.{u, v, w} hS))⟩ :
            CyclicQuiver (regularSimplePeriod.{u, v, w} hS)).val - 1 := fun hval ↦
        hw (CyclicQuiver.ext (by rw [hval]; push_cast; ring))
      have := subsingleton_ext_one_orbitSimple_of_ne.{u, v, w} hS hne
      exact Module.finrank_zero_of_subsingleton

/-- Precomposition by `(regularTubeRayProj hS u l).hom` kills
`Ext¹(P(u, l), S_w) → Ext¹(P(u, l + 1), S_w)`. -/
theorem pullback_proj_ext_one_orbitSimple_eq_zero
    (u w : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) (l : ℕ)
    (x : Ext.{max u v w}
      (regularTubeRay.{u, v, w} hS u l).obj (orbitSimple.{u, v, w} hS w).obj 1) :
    (Ext.mk₀ (regularTubeRayProj.{u, v, w} hS u l).hom).comp x (zero_add 1) = 0 := by
  let sc := shortExact_regularTubeRay_socle.{u, v, w} hS u l
  obtain ⟨f, hf⟩ := connecting_socle_surjective_of_finrank.{u, v, w} hS u w l
    (finrank_ext_one_regularTubeRay_orbitSimple.{u, v, w} hS u w l) x
  rw [← hf]
  exact sc.comp_extClass_assoc (Ext.mk₀ f) rfl

private lemma regularTubeRayProjLe_congr
    (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
    {l m₁ m₂ : ℕ} (hm : m₁ = m₂) (h₁ : l ≤ m₁) (h₂ : l ≤ m₂) :
    eqToHom (congrArg (regularTubeRay.{u, v, w} hS u) hm.symm) ≫
      regularTubeRayProjLe.{u, v, w} hS u h₁ =
      regularTubeRayProjLe.{u, v, w} hS u h₂ := by
  subst hm; simp

/-- Every object `A` in `orbitTube hS` has `Ext¹(P(u, l), A)` uniformly killed after finitely
many ray projection steps. -/
theorem exists_regularTubeRay_ext_kill_of_orbitTube
    {A : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hA : orbitTube.{u, v, w} hS A) :
    ∃ m : ℕ, ∀ (l : ℕ) (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
      (x : Ext.{max u v w} (regularTubeRay.{u, v, w} hS u l).obj A.obj 1),
      (Ext.mk₀ (regularTubeRayProjLe.{u, v, w} hS u (Nat.le_add_right l m)).hom).comp x
        (zero_add 1) = 0 := by
  refine orbitTube_induction.{u, v, w} hS
    (P := fun B ↦ ∃ m : ℕ, ∀ (l : ℕ) (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS))
      (x : Ext.{max u v w} (regularTubeRay.{u, v, w} hS u l).obj B.obj 1),
      (Ext.mk₀ (regularTubeRayProjLe.{u, v, w} hS u (Nat.le_add_right l m)).hom).comp x
        (zero_add 1) = 0)
    (fun B hBz ↦ ⟨0, fun _ _ _ ↦
      (TauCeti.subsingleton_ext_of_isZero_right _ ((finMod_isZero_iff B).mp hBz) 1).elim _ 0⟩)
    (fun w ↦ ⟨1, fun l u x ↦ by
      rw [regularTubeRayProjLe_step.{u, v, w} hS u l]
      exact pullback_proj_ext_one_orbitSimple_eq_zero.{u, v, w} hS u w l x⟩)
    (fun sc hsc ⟨m₁, hm₁⟩ ⟨m₃, hm₃⟩ ↦ ⟨m₃ + m₁, fun l u x₂ ↦ ?_⟩) hA
  have hsc_mod := fullSub_shortExact_map (ModuleCat.finDimProp k (pathAlgebra k Q)) hsc
  let p₃ := (regularTubeRayProjLe.{u, v, w} hS u (Nat.le_add_right l m₃)).hom
  let x₂' := (Ext.mk₀ p₃).comp x₂ (zero_add 1)
  have hx₃ : x₂'.comp (Ext.mk₀ sc.g.hom) (add_zero 1) = 0 := by
    dsimp [x₂', p₃]; rw [Ext.comp_assoc_of_third_deg_zero]
    exact hm₃ l u (x₂.comp (Ext.mk₀ sc.g.hom) (add_zero 1))
  obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂
    (regularTubeRay.{u, v, w} hS u (l + m₃)).obj hsc_mod x₂' hx₃
  let p₁ := (regularTubeRayProjLe.{u, v, w} hS u (Nat.le_add_right (l + m₃) m₁)).hom
  have hkill₂ :
      (Ext.mk₀ (regularTubeRayProjLe.{u, v, w} hS u
        ((Nat.le_add_right l m₃).trans (Nat.le_add_right (l + m₃) m₁))).hom).comp
        x₂ (zero_add 1) = 0 := by
    rw [← regularTubeRayProjLe_comp.{u, v, w} hS u (Nat.le_add_right l m₃)
      (Nat.le_add_right (l + m₃) m₁), ObjectProperty.FullSubcategory.comp_hom,
      ← Ext.mk₀_comp_mk₀_assoc]
    change (Ext.mk₀ p₁).comp x₂' (zero_add 1) = 0
    rw [← hx₁, ← Ext.comp_assoc_of_third_deg_zero, hm₁ (l + m₃) u x₁, Ext.zero_comp]
  have hcongr := congrArg (·.hom) (regularTubeRayProjLe_congr.{u, v, w} hS u (Nat.add_assoc l m₃ m₁)
    ((Nat.le_add_right l m₃).trans (Nat.le_add_right (l + m₃) m₁)) (Nat.le_add_right l (m₃ + m₁)))
  rw [ObjectProperty.FullSubcategory.comp_hom] at hcongr
  rw [← hcongr, ← Ext.mk₀_comp_mk₀_assoc, hkill₂, Ext.comp_zero]

/-- For every `M` in `orbitTube hS` and cyclic vertex `u`, `dim_k Hom(P(u, l), M)` is uniformly
bounded in `l`. -/
theorem exists_regularTubeRay_hom_dim_bound
    {M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hM : orbitTube.{u, v, w} hS M) (u : CyclicQuiver (regularSimplePeriod.{u, v, w} hS)) :
    ∃ B : ℕ, ∀ l : ℕ,
      Module.finrank k ((regularTubeRay.{u, v, w} hS u l).obj ⟶ M.obj) ≤ B := by
  refine (orbitTube_induction.{u, v, w} hS
    (P := fun N ↦ ∀ v : CyclicQuiver (regularSimplePeriod.{u, v, w} hS),
      ∃ B : ℕ, ∀ l : ℕ,
        Module.finrank k ((regularTubeRay.{u, v, w} hS v l).obj ⟶ N.obj) ≤ B)
    (fun N hNz v ↦ ⟨0, fun l ↦ by
      have : Subsingleton ((regularTubeRay.{u, v, w} hS v l).obj ⟶ N.obj) :=
        ⟨fun f g ↦ ((finMod_isZero_iff N).mp hNz).eq_of_tgt f g⟩
      rw [Module.finrank_zero_of_subsingleton]⟩)
    (fun w v ↦ ⟨1, fun l ↦ by
      rw [finrank_hom_regularTubeRay_orbitSimple.{u, v, w} hS v w l]
      split_ifs <;> omega⟩)
    (fun sc hsc ih₁ ih₃ v ↦ ?_) hM) u
  obtain ⟨B₁, hB₁⟩ := ih₁ v
  obtain ⟨B₃, hB₃⟩ := ih₃ v
  refine ⟨B₁ + B₃, fun l ↦ ?_⟩
  let P := (regularTubeRay.{u, v, w} hS v l).obj
  have _ := finiteDimensional_hom_moduleCat (k := k) P sc.X₁.obj
  have _ := finiteDimensional_hom_moduleCat (k := k) P sc.X₂.obj
  have _ := finiteDimensional_hom_moduleCat (k := k) P sc.X₃.obj
  have hsc_mod := fullSub_shortExact_map (ModuleCat.finDimProp k (pathAlgebra k Q)) hsc
  let F₁ : (P ⟶ sc.X₁.obj) →ₗ[k] (P ⟶ sc.X₂.obj) :=
    { toFun := fun f ↦ f ≫ sc.f.hom, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let F₂ : (P ⟶ sc.X₂.obj) →ₗ[k] (P ⟶ sc.X₃.obj) :=
    { toFun := fun f ↦ f ≫ sc.g.hom, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  have hker : LinearMap.ker F₂ ≤ LinearMap.range F₁ := by
    intro h hh
    have hx : (Ext.mk₀ h).comp (Ext.mk₀ sc.g.hom) (add_zero 0) = 0 := by
      rw [Ext.mk₀_comp_mk₀]; change Ext.mk₀ (F₂ h) = 0; rw [hh, Ext.mk₀_zero]
    obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂ P hsc_mod (Ext.mk₀ h) hx
    refine ⟨Ext.linearEquiv₀ (R := k) x₁, ?_⟩
    apply (Ext.linearEquiv₀ (R := k)).symm.injective
    rw [Ext.linearEquiv₀_symm_apply, Ext.linearEquiv₀_symm_apply, ← hx₁]
    (conv_rhs => rw [← Ext.mk₀_linearEquiv₀_apply (R := k) x₁, Ext.mk₀_comp_mk₀])
    dsimp [F₁]
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker F₂
  have hdim_r₂ := (Submodule.finrank_le (LinearMap.range F₂)).trans (hB₃ l)
  have hdim_k₂ :=
    (Submodule.finrank_mono hker).trans ((LinearMap.finrank_range_le F₁).trans (hB₁ l))
  change Module.finrank k (P ⟶ sc.X₂.obj) ≤ B₁ + B₃; omega

end HomExtInvariants

end PaperLib.RepresentationTheory.Quiver
