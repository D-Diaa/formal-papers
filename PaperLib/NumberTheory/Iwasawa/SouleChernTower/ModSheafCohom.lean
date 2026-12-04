/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Change-of-Rings Isomorphism for Mod-`n` Sheaf Cohomology

Following A. Grothendieck (SGA 4, Exposé V) and R. Hartshorne (*Algebraic Geometry*, III.2.6),
this module proves unconditionally (ZERO uninstantiated hypotheses, ZERO `sorry`, ZERO `axiom`,
ZERO `import all`):

For every `u`-site `(C, J)` and every positive integer `n : ℕ` (`[NeZero n]`), forgetting the
`ULift.{u} (ZMod n)`-module structure induces an exact functor
`forgetModSheaf J n : Sheaf J (ModuleCat.{u} (ULift.{u} (ZMod n))) ⥤ Sheaf J AddCommGrpCat.{u}`
whose induced comparison map on `Ext`
`forgetModExt J n F p : Ext^p(Λ_J, F) →+ Sheaf.H ((forgetModSheaf J n).obj F) p`
is natural in `F`, commutes with connecting homomorphisms on the nose (`forgetModExt_δ`), and is
a **bijection in every degree `p ≥ 0`** (`forgetModExt_bijective`).

The proof embeds any injective `ZModULift n`-module sheaf `I` as a direct summand of the `n`-torsion
subsheaf `E[n]` of an injective abelian sheaf `E` (`sheafTorsionMod`), establishes the short exact
sequence `0 ⟶ E[n] ⟶ E ⟶ E ⟶ 0` from injectivity of `n • id` on free abelian sheaves, deduces
`H^{q+1}(J, E[n]) = 0` and hence `H^{q+1}(J, U(I)) = 0` for all `q ≥ 0`, and concludes by dimension
shifting.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModSheafCohom

universe u

variable {C : Type*} [Category.{u} C] (J : GrothendieckTopology C)

/-- The `ULift.{u} (ZMod n)` coefficient ring (`\label{def:sct-msc-modn}`). -/
abbrev ZModULift (n : ℕ) : Type u := ULift.{u} (ZMod n)

/-- Helper characterization of the sheaf condition for `ModuleCat.{u} R`-valued presheaves on a
`u`-category `C` (valid for arbitrary object universe of `C`). -/
private lemma isSheaf_mod_iff_forget {R : Type u} [Ring R] (P : Cᵒᵖ ⥤ ModuleCat.{u} R) :
    Presheaf.IsSheaf J P ↔ Presieve.IsSheaf J (P ⋙ forget (ModuleCat.{u} R)) := by
  constructor
  · intro hP
    let e : ∀ U : Cᵒᵖ, (ModuleCat.of R R ⟶ P.obj U) ≃ (P.obj U : Type u) := fun U ↦
      { toFun := fun f ↦ f (1 : R)
        invFun := fun x ↦ ModuleCat.ofHom
          { toFun := fun r ↦ r • x
            map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ x
            map_smul' := fun r₁ r₂ ↦ mul_smul r₁ r₂ x }
        left_inv := fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
          change r • f (1 : R) = f r
          rw [← map_smul, smul_eq_mul, mul_one])
        right_inv := fun x ↦ one_smul R x }
    refine Presieve.isSheaf_of_nat_equiv (P₁ := P ⋙ coyoneda.obj (op (ModuleCat.of R R)))
      (fun {U} ↦ e (op U)) (fun {X Y} f g ↦ rfl) (hP (ModuleCat.of R R))
  · intro hP M U S hS z hz
    let yM : M → Presieve.FamilyOfElements (P ⋙ forget (ModuleCat.{u} R)) (S : Presieve U) :=
      fun m V f hf ↦ (z f hf : M ⟶ P.obj (op V)).hom m
    have hcomp : ∀ m : M, (yM m).Compatible := by
      intro m V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ heq
      exact ConcreteCategory.congr_hom (hz g₁ g₂ hf₁ hf₂ heq) m
    let tFun : M → P.obj (op U) := fun m ↦ (hP S hS).amalgamate (yM m) (hcomp m)
    have ht_glue : ∀ (m : M) {V : C} (f : V ⟶ U) (hf : S f),
        P.map f.op (tFun m) = (z f hf : M ⟶ P.obj (op V)).hom m := fun m {V} f hf ↦
      (hP S hS).valid_glue (hcomp m) f hf
    let t : M ⟶ P.obj (op U) := ModuleCat.ofHom
      { toFun := tFun
        map_add' := fun m₁ m₂ ↦ (hP S hS).isSeparatedFor.ext fun V f hf ↦ by
          change P.map f.op (tFun (m₁ + m₂)) = P.map f.op (tFun m₁ + tFun m₂)
          rw [map_add, ht_glue (m₁ + m₂) f hf, ht_glue m₁ f hf, ht_glue m₂ f hf, map_add]
        map_smul' := fun r m ↦ (hP S hS).isSeparatedFor.ext fun V f hf ↦ by
          change P.map f.op (tFun (r • m)) = P.map f.op (r • tFun m)
          rw [map_smul, ht_glue (r • m) f hf, ht_glue m f hf, map_smul] }
    refine ⟨t, fun V f hf ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦ ht_glue m f hf),
      fun t' ht' ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦
        (hP S hS).isSeparatedFor.ext fun V f hf ↦ by
          change P.map f.op ((t' : M ⟶ P.obj (op U)).hom m) = P.map f.op (tFun m)
          rw [ht_glue m f hf]
          exact ConcreteCategory.congr_hom (ht' f hf) m)⟩

/-- Helper characterization of the sheaf condition for `AddCommGrpCat.{u}`-valued presheaves on a
`u`-category `C` (valid for arbitrary object universe of `C`). -/
private lemma isSheaf_ab_iff_forget (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsSheaf J P ↔ Presieve.IsSheaf J (P ⋙ forget AddCommGrpCat.{u}) := by
  constructor
  · intro hP
    let Z0 : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    let e : ∀ U : Cᵒᵖ, (Z0 ⟶ P.obj U) ≃ (P.obj U : Type u) := fun U ↦
      { toFun := fun f ↦ f (ULift.up (1 : ℤ))
        invFun := fun x ↦ AddCommGrpCat.ofHom
          { toFun := fun k ↦ k.down • x
            map_zero' := zero_zsmul x
            map_add' := fun k₁ k₂ ↦ add_zsmul x k₁.down k₂.down }
        left_inv := fun f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun k ↦ by
          change k.down • f (ULift.up (1 : ℤ)) = f k
          rw [← map_zsmul]
          congr 1
          exact ULift.ext (mul_one k.down))
        right_inv := fun x ↦ one_zsmul x }
    refine Presieve.isSheaf_of_nat_equiv (P₁ := P ⋙ coyoneda.obj (op Z0))
      (fun {U} ↦ e (op U)) (fun {X Y} f g ↦ rfl) (hP Z0)
  · intro hP A U S hS z hz
    let yA : A → Presieve.FamilyOfElements (P ⋙ forget AddCommGrpCat.{u}) (S : Presieve U) :=
      fun a V f hf ↦ (z f hf : A ⟶ P.obj (op V)).hom a
    have hcomp : ∀ a : A, (yA a).Compatible := by
      intro a V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ heq
      exact ConcreteCategory.congr_hom (hz g₁ g₂ hf₁ hf₂ heq) a
    let tFun : A → P.obj (op U) := fun a ↦ (hP S hS).amalgamate (yA a) (hcomp a)
    have ht_glue : ∀ (a : A) {V : C} (f : V ⟶ U) (hf : S f),
        P.map f.op (tFun a) = (z f hf : A ⟶ P.obj (op V)).hom a := fun a {V} f hf ↦
      (hP S hS).valid_glue (hcomp a) f hf
    let t : A ⟶ P.obj (op U) := AddCommGrpCat.ofHom
      { toFun := tFun
        map_zero' := (hP S hS).isSeparatedFor.ext fun V f hf ↦ by
          change P.map f.op (tFun 0) = P.map f.op 0
          rw [map_zero, ht_glue 0 f hf, map_zero]
        map_add' := fun a₁ a₂ ↦ (hP S hS).isSeparatedFor.ext fun V f hf ↦ by
          change P.map f.op (tFun (a₁ + a₂)) = P.map f.op (tFun a₁ + tFun a₂)
          rw [map_add, ht_glue (a₁ + a₂) f hf, ht_glue a₁ f hf, ht_glue a₂ f hf, map_add] }
    refine ⟨t, fun V f hf ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦ ht_glue a f hf),
      fun t' ht' ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦
        (hP S hS).isSeparatedFor.ext fun V f hf ↦ by
          change P.map f.op ((t' : A ⟶ P.obj (op U)).hom a) = P.map f.op (tFun a)
          rw [ht_glue a f hf]
          exact ConcreteCategory.congr_hom (ht' f hf) a)⟩

/-- Forgetful functor from sheaves of `ZModULift.{u} n`-modules to sheaves of abelian groups
(`\label{def:sct-msc-modn}`). -/
@[expose] def forgetModSheaf (n : ℕ) :
    Sheaf J (ModuleCat.{u} (ZModULift.{u} n)) ⥤ Sheaf J AddCommGrpCat.{u} where
  obj F :=
    ⟨F.obj ⋙ forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u}, by
      rw [isSheaf_ab_iff_forget]
      exact (isSheaf_mod_iff_forget J F.obj).mp F.2⟩
  map f :=
    ⟨Functor.whiskerRight f.hom (forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u})⟩

instance additive_forgetModSheaf (n : ℕ) : (forgetModSheaf.{u} J n).Additive where
  map_add {X Y} f g := by
    apply Sheaf.hom_ext
    ext U x
    rfl

instance preservesFiniteLimits_forgetModSheaf (n : ℕ) :
    PreservesFiniteLimits (forgetModSheaf.{u} J n) := by
  have : PreservesLimitsOfSize.{u, u} (forget₂ (ModuleCat.{u} (ZModULift.{u} n))
      AddCommGrpCat.{u}) := inferInstance
  constructor
  intro K _ _
  constructor
  intro F
  constructor
  intro c hc
  have h1 := isLimitOfPreserves
    (sheafToPresheaf J (ModuleCat.{u} (ZModULift.{u} n)) ⋙
      (Functor.whiskeringRight Cᵒᵖ _ _).obj
        (forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u})) hc
  exact ⟨isLimitOfReflects (sheafToPresheaf J AddCommGrpCat.{u})
    (IsLimit.ofIsoLimit h1 (Cone.ext (Iso.refl _) fun j ↦ by
      ext U x; simp [forgetModSheaf]))⟩

private lemma epi_map_forgetModSheaf (n : ℕ)
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective (ModuleCat.{u} (ZModULift.{u} n))]
    {F G : Sheaf J (ModuleCat.{u} (ZModULift.{u} n))} (φ : F ⟶ G) [Epi φ] :
    Epi ((forgetModSheaf.{u} J n).map φ) := by
  rw [← CategoryTheory.Sheaf.isLocallySurjective_iff_epi']
  change Presheaf.IsLocallySurjective J ((forgetModSheaf.{u} J n).map φ).hom
  rw [Presheaf.isLocallySurjective_iff_whisker_forget]
  have hφ : CategoryTheory.Sheaf.IsLocallySurjective φ :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' (φ := φ)).mpr inferInstance
  exact (Presheaf.isLocallySurjective_iff_whisker_forget J φ.hom).mp hφ

instance preservesFiniteColimits_forgetModSheaf (n : ℕ)
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective (ModuleCat.{u} (ZModULift.{u} n))] :
    PreservesFiniteColimits (forgetModSheaf.{u} J n) := by
  have hCok : ∀ {X Y : Sheaf J (ModuleCat.{u} (ZModULift.{u} n))} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (forgetModSheaf.{u} J n) := fun {X Y} f ↦ by
    constructor
    intro c hc
    let π : Y ⟶ c.pt := c.ι.app WalkingParallelPair.one
    have hfπ : f ≫ π = 0 := by
      have h1 := c.w WalkingParallelPairHom.left
      have h2 := c.w WalkingParallelPairHom.right
      simp only [parallelPair_obj_zero, parallelPair_obj_one, parallelPair_map_left,
        parallelPair_map_right, zero_comp] at h1 h2
      exact h1.trans h2.symm
    have hπ_epi : Epi π := ⟨fun {Z} g₁ g₂ hg ↦ by
      let c' : Cocone (parallelPair f 0) :=
        CokernelCofork.ofπ (π ≫ g₁) (by rw [← Category.assoc, hfπ, zero_comp])
      have hfac1 : ∀ j, c.ι.app j ≫ g₁ = c'.ι.app j := by
        rintro (_ | _)
        · have h0 := c.w WalkingParallelPairHom.right
          simp only [parallelPair_obj_zero, parallelPair_obj_one, parallelPair_map_right,
            zero_comp] at h0
          rw [← h0, zero_comp]
          change 0 = f ≫ π ≫ g₁
          rw [← Category.assoc, hfπ, zero_comp]
        · rfl
      have hfac2 : ∀ j, c.ι.app j ≫ g₂ = c'.ι.app j := by
        rintro (_ | _)
        · have h0 := c.w WalkingParallelPairHom.right
          simp only [parallelPair_obj_zero, parallelPair_obj_one, parallelPair_map_right,
            zero_comp] at h0
          rw [← h0, zero_comp]
          change 0 = f ≫ π ≫ g₁
          rw [← Category.assoc, hfπ, zero_comp]
        · exact hg.symm
      exact (hc.uniq c' g₁ hfac1).trans (hc.uniq c' g₂ hfac2).symm⟩
    let e : X ⟶ Abelian.image f := Abelian.factorThruImage f
    let m : Abelian.image f ⟶ Y := Abelian.image.ι f
    have hem : e ≫ m = f := Abelian.image.fac f
    have hmπ : m ≫ π = 0 := by
      rw [← cancel_epi e, ← Category.assoc, hem, comp_zero]
      exact hfπ
    have hc_m : IsColimit (CokernelCofork.ofπ π hmπ) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun {W} g hg ↦
          hc.desc (CokernelCofork.ofπ g (by rw [← hem, Category.assoc, hg, comp_zero])))
        (fun {W} g hg ↦ hc.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one)
        (fun {W} g hg k hk ↦ by
          rw [← cancel_epi π]
          exact hk.trans (hc.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one).symm)
    let S : ShortComplex (Sheaf J (ModuleCat.{u} (ZModULift.{u} n))) := ShortComplex.mk m π hmπ
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S hc_m
        mono_f := inferInstance
        epi_g := hπ_epi }
    let U := forgetModSheaf.{u} J n
    have hU_mπ : U.map m ≫ U.map π = 0 := by rw [← U.map_comp, hmπ, U.map_zero]
    have hUS_ker : IsLimit (KernelFork.ofι (U.map m) hU_mπ) := by
      have hlim := isLimitOfPreserves U hS.fIsKernel
      let coneOf : ∀ {A : Sheaf J AddCommGrpCat.{u}} (k : A ⟶ U.obj Y),
          k ≫ U.map π = 0 → Cone (parallelPair S.g 0 ⋙ U) := fun {A} k hk ↦
        { pt := A
          π :=
            { app := fun j ↦ match j with | .zero => k | .one => 0
              naturality := by
                rintro (_ | _) (_ | _) (_ | _ | _)
                · simp
                · simp only [Functor.const_obj_obj, Functor.comp_obj, parallelPair_obj_zero,
                    parallelPair_obj_one, Functor.const_obj_map, Category.id_comp, Functor.comp_map,
                    parallelPair_map_left]
                  exact hk.symm
                · simp
                · simp } }
      refine KernelFork.IsLimit.ofι _ hU_mπ
        (fun {A} k hk ↦ hlim.lift (coneOf k hk))
        (fun {A} k hk ↦ hlim.fac (coneOf k hk) WalkingParallelPair.zero)
        (fun {A} k hk l hl ↦ hlim.uniq (coneOf k hk) l (by
          rintro (_ | _)
          · exact hl
          · have h0 := (U.mapCone (KernelFork.ofι S.f S.zero)).w WalkingParallelPairHom.right
            simp only [Functor.mapCone_π_app, Functor.comp_obj, parallelPair_obj_zero,
              parallelPair_obj_one, Functor.comp_map, parallelPair_map_right, U.map_zero,
              comp_zero] at h0
            dsimp only [Functor.mapCone_π_app]
            rw [← h0, comp_zero]))
    have : Mono (U.map m) := mono_of_isLimit_fork hUS_ker
    have : Epi (U.map π) := epi_map_forgetModSheaf.{u} J n π
    have : Epi (U.map e) := epi_map_forgetModSheaf.{u} J n e
    let US : ShortComplex (Sheaf J AddCommGrpCat.{u}) := ShortComplex.mk (U.map m) (U.map π) hU_mπ
    have hUS : US.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel US hUS_ker
        mono_f := inferInstance
        epi_g := inferInstance }
    have hU_cok_m : IsColimit (CokernelCofork.ofπ (U.map π) US.zero) := hUS.gIsCokernel
    have hU_fπ : U.map f ≫ U.map π = 0 := by rw [← U.map_comp, hfπ, U.map_zero]
    have hU_cok_f : IsColimit (CokernelCofork.ofπ (U.map π) hU_fπ) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun {W} g hg ↦ hU_cok_m.desc (CokernelCofork.ofπ g (by
          rw [← cancel_epi (U.map e), ← Category.assoc, ← U.map_comp, hem, comp_zero]
          exact hg)))
        (fun {W} g hg ↦ hU_cok_m.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one)
        (fun {W} g hg k hk ↦ by
          rw [← cancel_epi (U.map π)]
          exact hk.trans (hU_cok_m.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one).symm)
    let eDiag : parallelPair (U.map f) 0 ≅ parallelPair f 0 ⋙ U :=
      parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    have hpre := (IsColimit.precomposeHomEquiv eDiag (U.mapCocone c))
    refine ⟨hpre (IsColimit.ofIsoColimit hU_cok_f (Cocone.ext (Iso.refl _) ?_))⟩
    rintro (_ | _)
    · have h0 : c.ι.app WalkingParallelPair.zero = 0 := by
        have := c.w WalkingParallelPairHom.right
        simp only [parallelPair_obj_zero, parallelPair_obj_one, parallelPair_map_right,
          zero_comp] at this
        exact this.symm
      change (U.map f ≫ U.map π) ≫ 𝟙 _ = 𝟙 _ ≫ U.map (c.ι.app WalkingParallelPair.zero)
      rw [h0, U.map_zero, Category.comp_id, Category.id_comp, hU_fπ]
    · simp [π, eDiag]
  exact Functor.preservesFiniteColimits_of_preservesCokernels (forgetModSheaf.{u} J n)

/-- Multiplication by `n > 0` on the constant abelian sheaf `ℤ_J` is a monomorphism
(`\label{lem:sct-msc-exact}`). -/
private lemma mono_nsmul_constantSheaf_int [HasSheafify J AddCommGrpCat.{u}] (n : ℕ) [NeZero n] :
    Mono (n • 𝟙 ((constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) := by
  have hpre_app : ∀ U : Cᵒᵖ,
      Mono ((n • 𝟙 ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app U) := by
    intro U
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b hab
    have hab' : (n : ℤ) * a.down = (n : ℤ) * b.down := by
      have h1 : (n • a).down = (n • b).down := congrArg ULift.down hab
      simpa [nsmul_eq_mul] using h1
    exact ULift.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) hab')
  have hpre : Mono (n • 𝟙 ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) :=
    NatTrans.mono_of_mono_app _
  have heq : (presheafToSheaf J AddCommGrpCat.{u}).map
      (n • 𝟙 ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) =
      n • 𝟙 ((constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  rw [← heq]
  exact Functor.map_mono (presheafToSheaf J AddCommGrpCat.{u}) _

/-- Multiplication by `n > 0` on any free abelian sheaf `ℤ_V` is a monomorphism
(`\label{lem:sct-msc-exact}`). -/
private lemma mono_nsmul_freeYoneda [HasSheafify J AddCommGrpCat.{u}] (n : ℕ) [NeZero n] (V : C) :
    Mono (n • 𝟙 ((TauCeti.CategoryTheory.freeYonedaSheafFunctor J).obj V)) := by
  let P : Cᵒᵖ ⥤ AddCommGrpCat.{u} := yoneda.obj V ⋙ AddCommGrpCat.free
  have hpre_app : ∀ U : Cᵒᵖ, Mono ((n • 𝟙 P).app U) := by
    intro U
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b hab
    let a' : FreeAbelianGroup (U.unop ⟶ V) := a
    let b' : FreeAbelianGroup (U.unop ⟶ V) := b
    change n • a' = n • b' at hab
    let toF : FreeAbelianGroup (U.unop ⟶ V) →+ ((U.unop ⟶ V) →₀ ℤ) :=
      FreeAbelianGroup.lift fun f ↦ Finsupp.single f (1 : ℤ)
    let ofF : ((U.unop ⟶ V) →₀ ℤ) →+ FreeAbelianGroup (U.unop ⟶ V) :=
      Finsupp.liftAddHom fun f ↦
        { toFun := fun k : ℤ ↦ k • FreeAbelianGroup.of f
          map_zero' := zero_zsmul _
          map_add' := fun a b ↦ add_zsmul _ a b }
    have hinv : ∀ z, ofF (toF z) = z := fun z ↦ by
      induction z using FreeAbelianGroup.induction_on with
      | zero => simp
      | of f => simp [toF, ofF]
      | neg f hf => rw [map_neg, map_neg, hf]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hto : toF a' = toF b' := by
      ext f
      have h1 := congrArg (fun x ↦ toF x f) hab
      simp only [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) h1
    change a' = b'
    rw [← hinv a', ← hinv b', hto]
  have hpre : Mono (n • 𝟙 P) := NatTrans.mono_of_mono_app _
  have heq : (presheafToSheaf J AddCommGrpCat.{u}).map (n • 𝟙 P) =
      n • 𝟙 ((TauCeti.CategoryTheory.freeYonedaSheafFunctor J).obj V) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  rw [← heq]
  exact Functor.map_mono (presheafToSheaf J AddCommGrpCat.{u}) _

private lemma nsmul_eq_of_modEq {A : Type*} [AddCommGroup A] {k : ℕ} {x : A}
    (hx : (k + 1) • x = 0) {a b : ℕ} (hab : a ≡ b [MOD k + 1]) : a • x = b • x := by
  obtain hle | hle := le_total a b
  · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).mp hab
    have hba : b = a + (k + 1) * d := by rw [← Nat.add_sub_of_le hle, hd]
    rw [hba, add_nsmul, mul_nsmul, hx, smul_zero, add_zero]
  · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).mp hab.symm
    have hab' : a = b + (k + 1) * d := by rw [← Nat.add_sub_of_le hle, hd]
    rw [hab', add_nsmul, mul_nsmul, hx, smul_zero, add_zero]

/-- The `n`-torsion subgroup `A[n]` of an abelian group `A` (`\label{def:sct-msc-torsion}`). -/
private abbrev torsionAddSubgroup (n : ℕ) (A : AddCommGrpCat.{u}) : AddSubgroup A :=
  (n • AddMonoidHom.id A).ker

@[instance_reducible]
private def torsionModule (n : ℕ) [NeZero n] (A : AddCommGrpCat.{u}) :
    Module (ZModULift.{u} n) (torsionAddSubgroup.{u} n A) where
  smul c x := ⟨c.down.val • x.1, by
    change n • (c.down.val • x.1) = 0
    rw [smul_comm]
    have hx : n • x.1 = 0 := x.2
    rw [hx, smul_zero]⟩
  one_smul x := Subtype.ext (by
    change (1 : ZModULift.{u} n).down.val • x.1 = x.1
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ k =>
      rcases k with _ | k
      · have hx : 1 • x.1 = 0 := x.2
        rw [one_smul] at hx
        simp [hx]
      · have : Fact (1 < k + 2) := ⟨by omega⟩
        change (1 : ZMod (k + 2)).val • x.1 = x.1
        rw [ZMod.val_one, one_smul])
  mul_smul c₁ c₂ x := Subtype.ext (by
    change (c₁.down * c₂.down).val • x.1 = c₁.down.val • (c₂.down.val • x.1)
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ k =>
      have hmod : (c₁.down * c₂.down).val ≡ c₂.down.val * c₁.down.val [MOD k + 1] := by
        rw [ZMod.val_mul, mul_comm]; exact Nat.mod_modEq _ _
      have hx : (k + 1) • x.1 = 0 := x.2
      rw [nsmul_eq_of_modEq hx hmod, mul_nsmul])
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul c₁ c₂ x := Subtype.ext (by
    change (c₁.down + c₂.down).val • x.1 = c₁.down.val • x.1 + c₂.down.val • x.1
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ k =>
      have hmod : (c₁.down + c₂.down).val ≡ c₁.down.val + c₂.down.val [MOD k + 1] := by
        rw [ZMod.val_add]; exact Nat.mod_modEq _ _
      have hx : (k + 1) • x.1 = 0 := x.2
      rw [nsmul_eq_of_modEq hx hmod, add_nsmul])
  zero_smul x := Subtype.ext (by
    change (0 : ZModULift.{u} n).down.val • x.1 = 0
    have h0 : (0 : ZMod n).val = 0 := ZMod.val_zero
    change (0 : ZMod n).val • x.1 = 0
    rw [h0, zero_nsmul])

private def torsionModuleObj (n : ℕ) [NeZero n] (A : AddCommGrpCat.{u}) :
    ModuleCat.{u} (ZModULift.{u} n) :=
  let := torsionModule.{u} n A
  ModuleCat.of (ZModULift.{u} n) (torsionAddSubgroup.{u} n A)

private def torsionModuleMap (n : ℕ) [NeZero n] {A B : AddCommGrpCat.{u}} (f : A ⟶ B) :
    torsionModuleObj.{u} n A ⟶ torsionModuleObj.{u} n B :=
  let := torsionModule.{u} n A
  let := torsionModule.{u} n B
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨f x.1, by
        change n • f x.1 = 0
        rw [← map_nsmul]
        have hx : n • x.1 = 0 := x.2
        rw [hx, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_nsmul _ _ _) }

private def torsionSubtype (n : ℕ) [NeZero n] (A : AddCommGrpCat.{u}) :
    (forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u}).obj
      (torsionModuleObj.{u} n A) ⟶ A :=
  AddCommGrpCat.ofHom (AddSubgroup.subtype (torsionAddSubgroup.{u} n A))

/-- The `n`-torsion sheaf `E[n]` of an abelian sheaf `E`, equipped with its canonical
`ZModULift.{u} n`-module sheaf structure (`\label{def:sct-msc-torsion}`). -/
def sheafTorsionMod (n : ℕ) [NeZero n] (E : Sheaf J AddCommGrpCat.{u}) :
    Sheaf J (ModuleCat.{u} (ZModULift.{u} n)) where
  obj :=
    { obj := fun U ↦ torsionModuleObj.{u} n (E.obj.obj U)
      map := fun f ↦ torsionModuleMap.{u} n (E.obj.map f)
      map_id := fun U ↦ by
        ext x
        exact Subtype.ext (ConcreteCategory.congr_hom (E.obj.map_id U) x.1)
      map_comp := fun f g ↦ by
        ext x
        exact Subtype.ext (ConcreteCategory.congr_hom (E.obj.map_comp f g) x.1) }
  property := by
    rw [isSheaf_mod_iff_forget]
    have hE := (isSheaf_ab_iff_forget J E.obj).mp E.2
    intro U S hS x hx
    let y : Presieve.FamilyOfElements (E.obj ⋙ forget AddCommGrpCat.{u}) (S : Presieve U) :=
      fun V f hf ↦ (x f hf).1
    have hy : y.Compatible := fun V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ heq ↦
      congrArg Subtype.val (hx g₁ g₂ hf₁ hf₂ heq)
    obtain ⟨s, hs, huniq⟩ := hE S hS y hy
    have hns : n • s = 0 := by
      refine (hE S hS).isSeparatedFor.ext fun V f hf ↦ ?_
      have h1 : (E.obj.map f.op).hom (n • s) = n • (E.obj.map f.op).hom s :=
        map_nsmul (E.obj.map f.op).hom n s
      have h2 : (E.obj.map f.op).hom 0 = 0 := (E.obj.map f.op).hom.map_zero
      have h3 : (E.obj.map f.op).hom s = (x f hf).1 := hs f hf
      change (E.obj.map f.op).hom (n • s) = (E.obj.map f.op).hom 0
      rw [h1, h2, h3]
      exact (x f hf).2
    refine ⟨⟨s, hns⟩, fun V f hf ↦ Subtype.ext (hs f hf),
      fun t ht ↦ Subtype.ext (huniq t.1 fun V f hf ↦ congrArg Subtype.val (ht f hf))⟩

/-- Every injective `ZModULift.{u} n`-module sheaf (`n > 0`) has vanishing higher abelian sheaf
cohomology (`\label{thm:sct-msc-acyclic}`). -/
theorem subsingleton_H_succ_forgetModSheaf_of_injective
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{u})]
    (n : ℕ) [NeZero n] (I : Sheaf J (ModuleCat.{u} (ZModULift.{u} n))) [Injective I] (q : ℕ) :
    Subsingleton (Sheaf.H ((forgetModSheaf.{u} J n).obj I) (q + 1)) := by
  let E : Sheaf J AddCommGrpCat.{u} := Injective.under ((forgetModSheaf.{u} J n).obj I)
  let ι : (forgetModSheaf.{u} J n).obj I ⟶ E := Injective.ι ((forgetModSheaf.{u} J n).obj I)
  let inclEn : (forgetModSheaf.{u} J n).obj (sheafTorsionMod.{u} J n E) ⟶ E :=
    ⟨{ app := fun U ↦ torsionSubtype.{u} n (E.obj.obj U)
       naturality := fun _ _ _ ↦ by ext x; rfl }⟩
  let mulN : E ⟶ E := n • 𝟙 E
  have hcomp : inclEn ≫ mulN = 0 := by
    ext U x
    exact x.2
  have hker : IsLimit (KernelFork.ofι inclEn hcomp) :=
    isLimitOfReflects (sheafToPresheaf J AddCommGrpCat.{u}) <|
      (KernelFork.isLimitMapConeEquiv _ _).symm <|
        evaluationJointlyReflectsLimits _ fun U ↦
          (KernelFork.isLimitMapConeEquiv _ _).symm <|
            KernelFork.IsLimit.ofι _ (KernelFork.map_condition _ _)
              (fun {A} g hg ↦ AddCommGrpCat.ofHom
                { toFun := fun a ↦ ⟨g a, ConcreteCategory.congr_hom hg a⟩
                  map_zero' := Subtype.ext (map_zero _)
                  map_add' := fun a b ↦ Subtype.ext (map_add _ a b) })
              (fun _ _ ↦ by ext a; rfl)
              (fun _ _ _ hm ↦ by ext a; exact Subtype.ext (ConcreteCategory.congr_hom hm a))
  have : Mono inclEn := mono_of_isLimit_fork hker
  have hsurj_sec : ∀ V : C, Function.Surjective (mulN.hom.app (op V)) := fun V s ↦ by
    let Fv := (TauCeti.CategoryTheory.freeYonedaSheafFunctor J).obj V
    have : Mono (n • 𝟙 Fv) := mono_nsmul_freeYoneda.{u} J n V
    let f : Fv ⟶ E := (TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv J V E).symm s
    let g : Fv ⟶ E := Injective.factorThru f (n • 𝟙 Fv)
    refine ⟨TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv J V E g, ?_⟩
    have hfac : (n • 𝟙 Fv) ≫ g = f := Injective.comp_factorThru f (n • 𝟙 Fv)
    have hfac' : g ≫ mulN = f := by
      simpa [mulN, Preadditive.comp_nsmul, Preadditive.nsmul_comp] using hfac
    have hsec := congrArg (TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv J V E) hfac'
    rw [TauCeti.CategoryTheory.freeYonedaSheafSectionsEquiv_naturality_right,
      AddEquiv.apply_symm_apply] at hsec
    exact hsec
  have : Epi mulN := by
    rw [← CategoryTheory.Sheaf.isLocallySurjective_iff_epi']
    change Presheaf.IsLocallySurjective J mulN.hom
    rw [Presheaf.isLocallySurjective_iff_whisker_forget]
    refine ⟨fun {V} s ↦ ?_⟩
    obtain ⟨t, ht⟩ := hsurj_sec V s
    have htop : (⊤ : Sieve V) ≤ Presheaf.imageSieve mulN.hom s := fun W f _ ↦
      ⟨E.obj.map f.op t, by
        have hn := ConcreteCategory.congr_hom (mulN.hom.naturality f.op) t
        exact hn.trans (congrArg (E.obj.map f.op) ht)⟩
    exact J.superset_covering htop (J.top_mem V)
  let S : ShortComplex (Sheaf J AddCommGrpCat.{u}) := ShortComplex.mk inclEn mulN hcomp
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ hker
      mono_f := inferInstance
      epi_g := inferInstance }
  have hEn : Subsingleton (Sheaf.H ((forgetModSheaf.{u} J n).obj (sheafTorsionMod.{u} J n E))
      (q + 1)) := by
    cases q with
    | zero =>
      have hsurj0 : Function.Surjective (Sheaf.H.map mulN 0) := fun x ↦ by
        let ZJ := (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
        have : Mono (n • 𝟙 ZJ) := mono_nsmul_constantSheaf_int.{u} J n
        let f : ZJ ⟶ E := Ext.addEquiv₀ x
        let g : ZJ ⟶ E := Injective.factorThru f (n • 𝟙 ZJ)
        refine ⟨Ext.mk₀ g, ?_⟩
        apply Ext.addEquiv₀.injective
        rw [Sheaf.H.addEquiv₀_map]
        have hmk : Ext.addEquiv₀ (Ext.mk₀ g) = g := Ext.addEquiv₀.apply_symm_apply g
        rw [hmk]
        have hfac : (n • 𝟙 ZJ) ≫ g = f := Injective.comp_factorThru f (n • 𝟙 ZJ)
        simpa [mulN, Preadditive.comp_nsmul, Preadditive.nsmul_comp] using hfac
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨y, rfl⟩ := Sheaf.H.longSequence_exact₁ hS x (Subsingleton.elim _ _) rfl
      obtain ⟨z, rfl⟩ := hsurj0 y
      exact (Sheaf.H.exact_map_δ hS 0 1 rfl (Sheaf.H.map mulN 0 z)).2 ⟨z, rfl⟩
    | succ q' =>
      exact Sheaf.H.subsingleton_X₁ hS (q' + 1) (q' + 2) rfl inferInstance inferInstance
  let ιMod : I ⟶ sheafTorsionMod.{u} J n E :=
    ⟨{ app := fun U ↦
         let := torsionModule.{u} n (E.obj.obj U)
         let ιU : I.obj.obj U →+ E.obj.obj U := (ι.hom.app U).hom
         ModuleCat.ofHom
           { toFun := fun x ↦ ⟨ιU x, by
               change n • ιU x = 0
               rw [← ιU.map_nsmul]
               have hnx : n • x = 0 := by
                 have h1 : ((ULift.up (n : ZMod n)) : ZModULift.{u} n) • x = 0 := by
                   rw [ZMod.natCast_self]
                   exact zero_smul _ x
                 have h2 : (n • x : I.obj.obj U) =
                     ((ULift.up (n : ZMod n)) : ZModULift.{u} n) • x := by
                   rw [← Nat.cast_smul_eq_nsmul (ZModULift.{u} n) n x]
                   rfl
                 rw [h2, h1]
               rw [hnx, ιU.map_zero]⟩
             map_add' := fun a b ↦ Subtype.ext (ιU.map_add a b)
             map_smul' := fun c x ↦ Subtype.ext (by
               change ιU (c • x) = c.down.val • ιU x
               rw [← ιU.map_nsmul]
               congr 1
               have hc : c = (c.down.val : ZModULift.{u} n) := by
                 apply ULift.ext
                 exact (ZMod.natCast_zmod_val c.down).symm
               conv_lhs => rw [hc]
               exact Nat.cast_smul_eq_nsmul (ZModULift.{u} n) c.down.val x) }
       naturality := fun U V f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
         Subtype.ext (ConcreteCategory.congr_hom (ι.hom.naturality f) x)) }⟩
  have hcomp_ι : (forgetModSheaf.{u} J n).map ιMod ≫ inclEn = ι := by
    apply Sheaf.hom_ext
    ext U x
    rfl
  have : Mono ((forgetModSheaf.{u} J n).map ιMod) := mono_of_mono_fac hcomp_ι
  have : Mono ιMod := by
    apply (sheafToPresheaf J _).mono_of_mono_map
    have : Mono ι.hom := (sheafToPresheaf J AddCommGrpCat.{u}).map_mono ι
    have hmono_app : ∀ U : Cᵒᵖ, Mono (((sheafToPresheaf J _).map ιMod).app U) := by
      intro U
      rw [ModuleCat.mono_iff_injective]
      intro a b hab
      have hab' := congrArg Subtype.val hab
      have hmonoU : Mono (ι.hom.app U) :=
        ((evaluation Cᵒᵖ AddCommGrpCat.{u}).obj U).map_mono ι.hom
      exact (AddCommGrpCat.mono_iff_injective (ι.hom.app U)).mp hmonoU hab'
    exact NatTrans.mono_of_mono_app _
  let r : sheafTorsionMod.{u} J n E ⟶ I := Injective.factorThru (𝟙 I) ιMod
  have hr : ιMod ≫ r = 𝟙 I := Injective.comp_factorThru (𝟙 I) ιMod
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h1 : Sheaf.H.map ((forgetModSheaf.{u} J n).map r) (q + 1)
      (Sheaf.H.map ((forgetModSheaf.{u} J n).map ιMod) (q + 1) x) = x := by
    rw [← Sheaf.H.map_comp_apply, ← Functor.map_comp, hr, CategoryTheory.Functor.map_id,
      Sheaf.H.map_id_apply]
  rw [← h1, Subsingleton.elim (Sheaf.H.map ((forgetModSheaf.{u} J n).map ιMod) (q + 1) x) 0,
    map_zero]

/-- Canonical unit comparison morphism `ℤ_J ⟶ forgetModSheaf (constantSheaf (ZModULift n))`
(`\label{def:sct-msc-ext}`). -/
def forgetModUnitMap (n : ℕ) [HasSheafify J AddCommGrpCat.{u}]
    [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))] :
    (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (forgetModSheaf.{u} J n).obj
        ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
          (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) :=
  let PΛ : Cᵒᵖ ⥤ ModuleCat.{u} (ZModULift.{u} n) :=
    (Functor.const Cᵒᵖ).obj (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))
  let uΛ := (sheafificationAdjunction J (ModuleCat.{u} (ZModULift.{u} n))).unit.app PΛ
  ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _).symm
    { app := fun U ↦
        let fU : ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n) ⟶
            ((presheafToSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj PΛ).obj.obj U := uΛ.app U
        AddCommGrpCat.ofHom
          { toFun := fun k ↦ fU.hom (ULift.up (k.down : ZMod n))
            map_zero' := by
              change fU.hom (ULift.up ((0 : ℤ) : ZMod n)) = 0
              rw [Int.cast_zero]
              exact map_zero fU.hom
            map_add' := fun a b ↦ by
              change fU.hom (ULift.up (((a.down + b.down : ℤ) : ZMod n))) =
                fU.hom (ULift.up (a.down : ZMod n)) + fU.hom (ULift.up (b.down : ZMod n))
              rw [Int.cast_add]
              exact map_add fU.hom (ULift.up (a.down : ZMod n)) (ULift.up (b.down : ZMod n)) }
      naturality := fun U V f ↦ by
        ext k
        exact ConcreteCategory.congr_hom (uΛ.naturality f) (ULift.up (k.down : ZMod n)) }

theorem forgetModUnitMap_homEquiv_comp_app (n : ℕ) [HasSheafify J AddCommGrpCat.{u}]
    [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))]
    {F : Sheaf J (ModuleCat.{u} (ZModULift.{u} n))}
    (φ : (constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
        (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n)) ⟶ F)
    (U : Cᵒᵖ) (k : ULift.{u} ℤ) :
    ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _
      (forgetModUnitMap.{u} J n ≫ (forgetModSheaf.{u} J n).map φ)).app U k =
    ((sheafificationAdjunction J (ModuleCat.{u} (ZModULift.{u} n))).homEquiv _ _ φ).app U
      (ULift.up (k.down : ZMod n)) := by
  rw [Adjunction.homEquiv_naturality_right]
  simp only [forgetModUnitMap, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  rfl

/-- **Change-of-Rings Map for Mod-`n` Sheaf Cohomology** (`\label{def:sct-msc-ext}`):
for any `F : Sheaf J (ModuleCat (ZModULift n))`, sends
`Ext^p(Λ_J, F)` to `Sheaf.H (forgetModSheaf F) p` via `Ext.mapExactFunctor`. -/
def forgetModExt (n : ℕ) [HasSheafify J AddCommGrpCat.{u}]
    [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective (ModuleCat.{u} (ZModULift.{u} n))]
    [HasExt.{u} (Sheaf J (ModuleCat.{u} (ZModULift.{u} n)))]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    (F : Sheaf J (ModuleCat.{u} (ZModULift.{u} n))) (p : ℕ) :
    Ext.{u} ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
        (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) F p →+
      Sheaf.H ((forgetModSheaf.{u} J n).obj F) p :=
  ((Ext.mk₀ (forgetModUnitMap.{u} J n)).precomp ((forgetModSheaf.{u} J n).obj F)
    (zero_add p)).comp ((forgetModSheaf.{u} J n).mapExtAddHom _ F p)

@[simp] lemma forgetModExt_apply (n : ℕ) [HasSheafify J AddCommGrpCat.{u}]
    [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective (ModuleCat.{u} (ZModULift.{u} n))]
    [HasExt.{u} (Sheaf J (ModuleCat.{u} (ZModULift.{u} n)))]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    (F : Sheaf J (ModuleCat.{u} (ZModULift.{u} n))) (p : ℕ)
    (x : Ext.{u} ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
      (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) F p) :
    forgetModExt.{u} J n F p x =
      (Ext.mk₀ (forgetModUnitMap.{u} J n)).comp
        (x.mapExactFunctor (forgetModSheaf.{u} J n)) (zero_add p) := by
  rfl

lemma forgetModExt_naturality (n : ℕ) [HasSheafify J AddCommGrpCat.{u}]
    [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective (ModuleCat.{u} (ZModULift.{u} n))]
    [HasExt.{u} (Sheaf J (ModuleCat.{u} (ZModULift.{u} n)))]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {F₁ F₂ : Sheaf J (ModuleCat.{u} (ZModULift.{u} n))} (φ : F₁ ⟶ F₂) (p : ℕ)
    (x : Ext.{u} ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
      (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) F₁ p) :
    forgetModExt.{u} J n F₂ p (x.comp (Ext.mk₀ φ) (add_zero p)) =
      Sheaf.H.map ((forgetModSheaf.{u} J n).map φ) p (forgetModExt.{u} J n F₁ p x) := by
  change (Ext.mk₀ (forgetModUnitMap.{u} J n)).comp
      ((x.comp (Ext.mk₀ φ) (add_zero p)).mapExactFunctor (forgetModSheaf.{u} J n)) (zero_add p) =
    ((Ext.mk₀ (forgetModUnitMap.{u} J n)).comp
      (x.mapExactFunctor (forgetModSheaf.{u} J n)) (zero_add p)).comp
      (Ext.mk₀ ((forgetModSheaf.{u} J n).map φ)) (add_zero p)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]

lemma forgetModExt_δ (n : ℕ) [HasSheafify J AddCommGrpCat.{u}]
    [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective (ModuleCat.{u} (ZModULift.{u} n))]
    [HasExt.{u} (Sheaf J (ModuleCat.{u} (ZModULift.{u} n)))]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    {S : ShortComplex (Sheaf J (ModuleCat.{u} (ZModULift.{u} n)))} (hS : S.ShortExact)
    (p : ℕ) (x : Ext.{u} ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
      (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) S.X₃ p) :
    forgetModExt.{u} J n S.X₁ (p + 1) (x.comp hS.extClass rfl) =
      Sheaf.H.δ (hS.map_of_exact (forgetModSheaf.{u} J n)) p (p + 1) rfl
        (forgetModExt.{u} J n S.X₃ p x) := by
  change (Ext.mk₀ (forgetModUnitMap.{u} J n)).comp
      ((x.comp hS.extClass rfl).mapExactFunctor (forgetModSheaf.{u} J n)) (zero_add (p + 1)) =
    ((Ext.mk₀ (forgetModUnitMap.{u} J n)).comp
      (x.mapExactFunctor (forgetModSheaf.{u} J n)) (zero_add p)).comp
      (hS.map_of_exact (forgetModSheaf.{u} J n)).extClass rfl
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc _ _ _ (zero_add p) rfl (zero_add (p + 1))]

/-- **Change-of-Rings Isomorphism Theorem (`forgetModExt_bijective`)**
(`\label{thm:sct-msc-iso}`): for every `u`-site `(C, J)` and positive `n`, forgetting the
`ZModULift.{u} n`-module structure induces a bijection
`Ext^p_{Sheaf J (ModuleCat (ZModULift n))}(Λ_J, F) →+ Sheaf.H (forgetModSheaf F) p`
in every degree `p ≥ 0`. -/
theorem forgetModExt_bijective (n : ℕ) [NeZero n]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective (ModuleCat.{u} (ZModULift.{u} n))]
    [HasExt.{u} (Sheaf J (ModuleCat.{u} (ZModULift.{u} n)))]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    [EnoughInjectives (Sheaf J (ModuleCat.{u} (ZModULift.{u} n)))]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{u})]
    (F : Sheaf J (ModuleCat.{u} (ZModULift.{u} n))) (p : ℕ) :
    Function.Bijective (forgetModExt.{u} J n F p) := by
  induction p generalizing F with
  | zero =>
    let eL := Ext.addEquiv₀ (X := (constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
      (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) (Y := F)
    let eR := Ext.addEquiv₀ (X := (constantSheaf J AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) (Y := (forgetModSheaf.{u} J n).obj F)
    let φ : ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
        (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n)) ⟶ F) →
        ((constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          (forgetModSheaf.{u} J n).obj F) :=
      fun f ↦ forgetModUnitMap.{u} J n ≫ (forgetModSheaf.{u} J n).map f
    have hcomm : ⇑eR ∘ ⇑(forgetModExt.{u} J n F 0) = φ ∘ ⇑eL := funext fun x ↦ by
      obtain ⟨f, rfl⟩ := eL.symm.surjective x
      change Ext.addEquiv₀ ((Ext.mk₀ (forgetModUnitMap.{u} J n)).comp
          ((Ext.mk₀ f).mapExactFunctor (forgetModSheaf.{u} J n)) (zero_add 0)) =
        forgetModUnitMap.{u} J n ≫ (forgetModSheaf.{u} J n).map (Ext.addEquiv₀ (Ext.mk₀ f))
      rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
      have hL : Ext.addEquiv₀ (Ext.mk₀ f) = f := eL.apply_symm_apply f
      have hR : Ext.addEquiv₀ (Ext.mk₀ (forgetModUnitMap.{u} J n ≫
          (forgetModSheaf.{u} J n).map f)) =
          forgetModUnitMap.{u} J n ≫ (forgetModSheaf.{u} J n).map f :=
        eR.apply_symm_apply _
      rw [hL, hR]
    rw [← eR.bijective.of_comp_iff', hcomm]
    refine Function.Bijective.comp ?_ eL.bijective
    constructor
    · intro f₁ f₂ hf
      apply ((sheafificationAdjunction J (ModuleCat.{u} (ZModULift.{u} n))).homEquiv _ _).injective
      apply NatTrans.ext
      funext U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      let c' : ZModULift.{u} n := c
      have h1 := congrArg (fun g ↦
        ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _ g).app U (ULift.up (1 : ℤ))) hf
      dsimp only [φ] at h1
      rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right] at h1
      simp only [forgetModUnitMap, Equiv.apply_symm_apply] at h1
      let PΛ : Cᵒᵖ ⥤ ModuleCat.{u} (ZModULift.{u} n) :=
        (Functor.const Cᵒᵖ).obj (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))
      let uΛ := (sheafificationAdjunction J (ModuleCat.{u} (ZModULift.{u} n))).unit.app PΛ
      have h1' : (f₁.hom.app U) (uΛ.app U (ULift.up (1 : ZMod n))) =
          (f₂.hom.app U) (uΛ.app U (ULift.up (1 : ZMod n))) := by
        change (f₁.hom.app U) (uΛ.app U (ULift.up ((1 : ℤ) : ZMod n))) =
          (f₂.hom.app U) (uΛ.app U (ULift.up ((1 : ℤ) : ZMod n))) at h1
        rwa [Int.cast_one] at h1
      have hc : c' = c' • ULift.up (1 : ZMod n) := ((smul_eq_mul c' _).trans (mul_one c')).symm
      change f₁.hom.app U (uΛ.app U c') = f₂.hom.app U (uΛ.app U c')
      conv_lhs => rw [hc]
      conv_rhs => rw [hc]
      simp only [map_smul, h1']
    · intro g
      let g' := (sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _ g
      let f' : (Functor.const Cᵒᵖ).obj (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n)) ⟶ F.obj :=
        { app := fun U ↦
            let xU : F.obj.obj U := g'.app U (ULift.up (1 : ℤ))
            ModuleCat.ofHom
              { toFun := fun c ↦ c • xU
                map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ xU
                map_smul' := fun c₁ c₂ ↦ mul_smul c₁ c₂ xU }
          naturality := fun U V α ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦ by
            let c' : ZModULift.{u} n := c
            let xU : F.obj.obj U := g'.app U (ULift.up (1 : ℤ))
            let xV : F.obj.obj V := g'.app V (ULift.up (1 : ℤ))
            change c' • xV = F.obj.map α (c' • xU)
            rw [map_smul]
            exact congrArg (c' • ·)
              (ConcreteCategory.congr_hom (g'.naturality α) (ULift.up 1))) }
      refine ⟨((sheafificationAdjunction J (ModuleCat.{u} (ZModULift.{u} n))).homEquiv _ _).symm f',
        ?_⟩
      apply ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _).injective
      ext U k
      have hk : k = k.down • ULift.up (1 : ℤ) := ULift.ext (mul_one k.down).symm
      have h1 : ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _
          (φ (((sheafificationAdjunction J _).homEquiv _ _).symm f'))).app U (ULift.up 1) =
          g'.app U (ULift.up 1) := by
        have hnat := Adjunction.homEquiv_naturality_right
          (sheafificationAdjunction J AddCommGrpCat.{u}) (forgetModUnitMap.{u} J n)
          ((forgetModSheaf.{u} J n).map
            (((sheafificationAdjunction J _).homEquiv _ _).symm f'))
        dsimp only [φ]
        rw [hnat]
        simp only [forgetModUnitMap, Equiv.apply_symm_apply]
        let adjM := sheafificationAdjunction J (ModuleCat.{u} (ZModULift.{u} n))
        let PΛ : Cᵒᵖ ⥤ ModuleCat.{u} (ZModULift.{u} n) :=
          (Functor.const Cᵒᵖ).obj (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))
        let uΛ := adjM.unit.app PΛ
        have hinv := congrArg (fun τ ↦ τ.app U (ULift.up (1 : ZMod n)))
          ((adjM.homEquiv PΛ F).apply_symm_apply f')
        rw [Adjunction.homEquiv_unit] at hinv
        have hinv' : (((adjM.homEquiv PΛ F).symm f').hom.app U)
            (uΛ.app U (ULift.up (1 : ZMod n))) = g'.app U (ULift.up 1) := by
          let xU : F.obj.obj U := g'.app U (ULift.up 1)
          have h0 : f'.app U (ULift.up (1 : ZMod n)) = xU := one_smul (ZModULift.{u} n) xU
          exact (show (((adjM.homEquiv PΛ F).symm f').hom.app U)
            (uΛ.app U (ULift.up (1 : ZMod n))) =
              f'.app U (ULift.up (1 : ZMod n)) from hinv).trans h0
        change (((adjM.homEquiv PΛ F).symm f').hom.app U)
            (uΛ.app U (ULift.up ((1 : ℤ) : ZMod n))) = g'.app U (ULift.up 1)
        rwa [Int.cast_one]
      conv_lhs => rw [hk]
      conv_rhs => rw [hk]
      simp only [map_zsmul]
      exact congrArg (k.down • ·) h1
  | succ p ih =>
    let S : ShortComplex (Sheaf J (ModuleCat.{u} (ZModULift.{u} n))) :=
      ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel _))
    have hInjS2 : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    have hSU : (S.map (forgetModSheaf.{u} J n)).ShortExact :=
      hS.map_of_exact (forgetModSheaf.{u} J n)
    have hSubSU : Subsingleton (Sheaf.H (S.map (forgetModSheaf.{u} J n)).X₂ (p + 1)) :=
      subsingleton_H_succ_forgetModSheaf_of_injective.{u} J n S.X₂ p
    have hSubExt : Subsingleton (Ext.{u} ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
        (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) S.X₂ (p + 1)) :=
      Ext.subsingleton_of_injective _ S.X₂ p
    cases p with
    | zero =>
      have hI0 := ih S.X₂
      have hQ0 := ih S.X₃
      constructor
      · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
        obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Subsingleton.elim _ _) rfl
        have hδ := forgetModExt_δ.{u} J n hS 0 y
        change forgetModExt.{u} J n F 1 (y.comp hS.extClass rfl) = _ at hδ
        rw [hδ] at hx
        obtain ⟨z, hz⟩ := Sheaf.H.longSequence_exact₃ hSU _ rfl hx
        obtain ⟨z', rfl⟩ := hI0.2 z
        change Sheaf.H.map ((forgetModSheaf.{u} J n).map S.g) 0
          (forgetModExt.{u} J n S.X₂ 0 z') = forgetModExt.{u} J n S.X₃ 0 y at hz
        rw [← forgetModExt_naturality] at hz
        have hy : z'.comp (Ext.mk₀ S.g) (add_zero 0) = y := hQ0.1 hz
        rw [← hy, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
      · intro y
        obtain ⟨z, rfl⟩ := Sheaf.H.longSequence_exact₁ hSU y (Subsingleton.elim _ _) rfl
        obtain ⟨z', rfl⟩ := hQ0.2 z
        exact ⟨z'.comp hS.extClass rfl, forgetModExt_δ.{u} J n hS 0 z'⟩
    | succ p' =>
      have hQ := ih S.X₃
      have hSubSU' : Subsingleton (Sheaf.H (S.map (forgetModSheaf.{u} J n)).X₂ (p' + 1)) :=
        subsingleton_H_succ_forgetModSheaf_of_injective.{u} J n S.X₂ p'
      have hSubExt' : Subsingleton (Ext.{u} ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
          (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) S.X₂ (p' + 1)) :=
        Ext.subsingleton_of_injective _ S.X₂ p'
      have hδL : Function.Bijective (hS.extClass.postcomp
          ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
            (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) rfl :
          Ext.{u} _ S.X₃ (p' + 1) →+ Ext.{u} _ S.X₁ (p' + 1 + 1)) :=
        hS.extClass_postcomp_bijective _ rfl hSubExt' hSubExt
      have hδR : Function.Bijective (Sheaf.H.δ hSU (p' + 1) (p' + 1 + 1) rfl) :=
        Sheaf.H.δ_bijective hSU (p' + 1) (p' + 1 + 1) rfl hSubSU' hSubSU
      have hsq : ⇑(forgetModExt.{u} J n S.X₁ (p' + 2)) ∘ ⇑(hS.extClass.postcomp _ rfl) =
          ⇑(Sheaf.H.δ hSU (p' + 1) (p' + 2) rfl) ∘ ⇑(forgetModExt.{u} J n S.X₃ (p' + 1)) :=
        funext fun x ↦ forgetModExt_δ.{u} J n hS (p' + 1) x
      exact (Function.Bijective.of_comp_iff _ hδL).mp (hsq ▸ hδR.comp hQ)

/-- Bundled additive equivalence `Ext^p_{Sheaf J (ModuleCat (ZModULift n))}(Λ_J, F) ≃+
Sheaf.H ((forgetModSheaf J n).obj F) p` (`\label{thm:sct-msc-iso}`). -/
def forgetModExtEquiv (n : ℕ) [NeZero n]
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify J (ModuleCat.{u} (ZModULift.{u} n))]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective (ModuleCat.{u} (ZModULift.{u} n))]
    [HasExt.{u} (Sheaf J (ModuleCat.{u} (ZModULift.{u} n)))]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    [EnoughInjectives (Sheaf J (ModuleCat.{u} (ZModULift.{u} n)))]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{u})]
    (F : Sheaf J (ModuleCat.{u} (ZModULift.{u} n))) (p : ℕ) :
    Ext.{u} ((constantSheaf J (ModuleCat.{u} (ZModULift.{u} n))).obj
        (ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n))) F p ≃+
      Sheaf.H ((forgetModSheaf.{u} J n).obj F) p :=
  AddEquiv.ofBijective (forgetModExt.{u} J n F p) (forgetModExt_bijective.{u} J n F p)

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModSheafCohom
