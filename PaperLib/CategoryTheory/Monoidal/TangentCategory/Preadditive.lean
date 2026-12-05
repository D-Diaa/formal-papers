/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.Functor
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Discrete and Preadditive Cartesian Tangent Categories

This module constructs canonical non-vacuous examples of tangent categories and tangent functors:

1. **Discrete tangent categories**: `CategoryTheory.TangentCategory.discrete C` on an arbitrary
   category `C` (with `T = 𝟭 C`), `CategoryTheory.TangentCategory.discrete_cartesian`, and the
   strict tangent functor upgrade `CategoryTheory.TangentFunctor.ofDiscrete F` for any functor
   `F : C ⥤ D`.
2. **Preadditive Cartesian tangent categories**: the diagonal product endofunctor
   `CategoryTheory.diagEndofunctor C` (`X ↦ X ⊗ X`), preservation of all limits
   (`CategoryTheory.instPreservesLimitsOfSizeDiagEndofunctor`), and the canonical nontrivial
   tangent structure `CategoryTheory.TangentCategory.ofPreadditiveCartesian C` on any preadditive
   Cartesian monoidal category `C`.
3. **Concrete witness in `AddCommGrpCat.{u}`**: `CategoryTheory.addCommGrpCatTangent`,
   `CategoryTheory.addCommGrpCatTangent_cartesian`, and the explicit nontriviality witness
   `CategoryTheory.addCommGrpCatTangent_nontrivial` showing `add ≠ π₀` and `c ≠ 𝟙` on
   `ULift.{u} ℤ`.

## References

* J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), JR1–JR11.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417.
-/

public section

universe w' w v v₁ v₂ u u₁ u₂

namespace CategoryTheory

open Limits hiding prodComparison prodComparison_fst prodComparison_snd
  prodComparison_fst_assoc prodComparison_snd_assoc terminalComparison
open PaperLib.CategoryTheory.Functor (iter iter_zero iter_succ idIterIso)

namespace TangentCategory

section Discrete

private lemma id_horiz_lift {C : Type u} [Category.{v} C] {W X : C} (f g : W ⟶ X)
    (h : f ≫ 𝟙 X = g ≫ 𝟙 X) : (IsPullback.id_horiz (𝟙 X)).lift f g h = f := by
  apply (IsPullback.id_horiz (𝟙 X)).hom_ext
  · rw [IsPullback.lift_fst, Category.comp_id]
  · rw [IsPullback.lift_snd]; simpa using h.symm

private lemma id_preserves_lift {C : Type u} [Category.{v} C] (X : C)
    (hp : PreservesLimit (WidePullbackShape.wideCospan X (fun _ : Fin 2 ↦ X) (fun _ ↦ 𝟙 X))
      (𝟭 C)) (hw : (𝟙 X ≫ 𝟙 X) ≫ (𝟭 C).map (𝟙 X) = (𝟙 X ≫ 𝟙 X) ≫ (𝟭 C).map (𝟙 X)) :
    (@isPullback_map_of_preservesWidePullback _ _ _ _ (𝟭 C) _ _ _ _ _ _
      (IsPullback.id_horiz (𝟙 X)) hp).lift (𝟙 X ≫ 𝟙 X) (𝟙 X ≫ 𝟙 X) hw = 𝟙 X := by
  apply (@isPullback_map_of_preservesWidePullback _ _ _ _ (𝟭 C) _ _ _ _ _ _
    (IsPullback.id_horiz (𝟙 X)) hp).hom_ext <;>
    [rw [IsPullback.lift_fst]; rw [IsPullback.lift_snd]] <;> simp

/-- The *discrete (trivial) tangent category* on any category `C`, with `T = 𝟭 C`. -/
@[expose, instance_reducible]
def discrete (C : Type u) [Category.{v} C] : TangentCategory C where
  T := 𝟭 C
  p := 𝟙 (𝟭 C)
  zero := 𝟙 (𝟭 C)
  T₂ := 𝟭 C
  π₀ := 𝟙 (𝟭 C)
  π₁ := 𝟙 (𝟭 C)
  isPullback_T₂ X := IsPullback.id_horiz (𝟙 X)
  add := 𝟙 (𝟭 C)
  ℓ := 𝟙 (𝟭 C)
  c := 𝟙 (𝟭 C)
  hasWidePullback n X :=
    ⟨⟨WidePullbackCone.mk (𝟙 X) (fun _ ↦ 𝟙 X) (fun _ ↦ by simp),
      WidePullbackCone.IsLimit.mk _ (fun s ↦ s.base) (fun _ ↦ Category.comp_id _)
        (fun s i ↦ (Category.comp_id s.base).trans (by simpa using (s.condition i).symm))
        (fun s m hm _ ↦ (Category.comp_id m).symm.trans hm)⟩⟩
  preservesWidePullback _ k _ := preservesLimit_of_natIso _ ((idIterIso C k).symm)
  zero_proj _ := Category.id_comp _
  add_proj _ := rfl
  add_comm X := by dsimp; rw [id_horiz_lift, Category.id_comp]
  add_zero_id X := by dsimp; rw [id_horiz_lift, Category.id_comp]
  add_assoc _ _ _ _ _ := by
    dsimp only [Functor.id_obj, NatTrans.id_app]; simp only [id_horiz_lift, Category.comp_id]
  c_c _ := Category.id_comp _
  c_yang_baxter _ := rfl
  c_proj _ := by simp
  zero_c _ := by simp
  add_c X := by dsimp; rw [id_horiz_lift, Category.comp_id, Category.comp_id]
  ℓ_proj _ := by simp
  zero_ℓ _ := by simp
  ℓ_coassoc _ := by simp
  ℓ_c _ := Category.id_comp _
  add_ℓ X := by
    dsimp only [Functor.id_obj, Functor.id_map, NatTrans.id_app]
    rw [id_preserves_lift X inferInstance, Category.comp_id]
  c_ℓ _ := by simp
  isPullback_μ k X := by
    have hp := preservesLimit_of_natIso (WidePullbackShape.wideCospan X (fun _ : Fin 2 ↦ X)
      (fun _ ↦ 𝟙 X)) ((idIterIso C 1).symm)
    dsimp only [NatTrans.id_app, Functor.id_obj, Functor.id_map]
    rw [id_preserves_lift X hp, Category.comp_id, (iter (𝟭 C) k).map_id]
    exact IsPullback.id_horiz _

theorem discrete_def (C : Type u) [Category.{v} C] :
    discrete C =
      { T := 𝟭 C, p := 𝟙 (𝟭 C), zero := 𝟙 (𝟭 C), T₂ := 𝟭 C, π₀ := 𝟙 (𝟭 C), π₁ := 𝟙 (𝟭 C),
        isPullback_T₂ := (discrete C).isPullback_T₂, add := 𝟙 (𝟭 C), ℓ := 𝟙 (𝟭 C),
        c := 𝟙 (𝟭 C), hasWidePullback := (discrete C).hasWidePullback,
        preservesWidePullback := (discrete C).preservesWidePullback,
        zero_proj := (discrete C).zero_proj, add_proj := (discrete C).add_proj,
        add_comm := (discrete C).add_comm, add_zero_id := (discrete C).add_zero_id,
        add_assoc := (discrete C).add_assoc, c_c := (discrete C).c_c,
        c_yang_baxter := (discrete C).c_yang_baxter, c_proj := (discrete C).c_proj,
        zero_c := (discrete C).zero_c, add_c := (discrete C).add_c,
        ℓ_proj := (discrete C).ℓ_proj, zero_ℓ := (discrete C).zero_ℓ,
        add_ℓ := (discrete C).add_ℓ, ℓ_coassoc := (discrete C).ℓ_coassoc,
        ℓ_c := (discrete C).ℓ_c, c_ℓ := (discrete C).c_ℓ,
        isPullback_μ := (discrete C).isPullback_μ } := rfl

@[simp] theorem discrete_T (C : Type u) [Category.{v} C] : (discrete C).T = 𝟭 C := rfl

@[simp] theorem discrete_p (C : Type u) [Category.{v} C] : (discrete C).p = 𝟙 (𝟭 C) := rfl

@[simp] theorem discrete_zero (C : Type u) [Category.{v} C] : (discrete C).zero = 𝟙 (𝟭 C) := rfl

@[simp] theorem discrete_T₂ (C : Type u) [Category.{v} C] : (discrete C).T₂ = 𝟭 C := rfl

@[simp] theorem discrete_π₀ (C : Type u) [Category.{v} C] : (discrete C).π₀ = 𝟙 (𝟭 C) := rfl

@[simp] theorem discrete_π₁ (C : Type u) [Category.{v} C] : (discrete C).π₁ = 𝟙 (𝟭 C) := rfl

@[simp] theorem discrete_add (C : Type u) [Category.{v} C] : (discrete C).add = 𝟙 (𝟭 C) := rfl

@[simp] theorem discrete_ℓ (C : Type u) [Category.{v} C] : (discrete C).ℓ = 𝟙 (𝟭 C) := rfl

@[simp] theorem discrete_c (C : Type u) [Category.{v} C] : (discrete C).c = 𝟙 (𝟭 C) := rfl

/-- The discrete tangent structure on a `CartesianMonoidalCategory` is Cartesian. -/
theorem discrete_cartesian (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    @CartesianTangentCategory C _ _ (discrete C) :=
  @CartesianTangentCategory.mk C _ _ (discrete C) (by rw [discrete_T]; infer_instance)

end Discrete

end TangentCategory

/-- Every functor `F : C ⥤ D` upgrades strictly to a tangent functor between discrete tangent
categories. -/
@[expose]
def TangentFunctor.ofDiscrete {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    @TangentFunctor C _ (TangentCategory.discrete C) D _ (TangentCategory.discrete D) :=
  @TangentFunctor.mk C _ (TangentCategory.discrete C) D _ (TangentCategory.discrete D) F
    ({ app := fun X ↦ 𝟙 (F.obj X), naturality := fun _ _ _ ↦ by simp } : 𝟭 C ⋙ F ⟶ F ⋙ 𝟭 D)
    (fun X ↦ by change 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) = F.map (𝟙 X); simp)
    (fun X ↦ by change F.map (𝟙 X) ≫ 𝟙 (F.obj X) = 𝟙 (F.obj X); simp)
    (fun X ↦ by
      dsimp only [TangentCategory.discrete, Functor.id_obj, Functor.id_map, NatTrans.id_app]
      rw [TangentCategory.id_horiz_lift]
      change F.map (𝟙 X) ≫ 𝟙 (F.obj X) = (F.map (𝟙 X) ≫ 𝟙 (F.obj X)) ≫ 𝟙 (F.obj X); simp)
    (fun X ↦ by change F.map (𝟙 X) ≫ 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) = 𝟙 (F.obj X) ≫ 𝟙 (F.obj X); simp)
    (fun X ↦ by
      change F.map (𝟙 X) ≫ 𝟙 (F.obj X) ≫ 𝟙 (F.obj X) =
        𝟙 (F.obj X) ≫ 𝟙 (F.obj X) ≫ 𝟙 (F.obj X); simp)

theorem TangentFunctor.ofDiscrete_def {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    TangentFunctor.ofDiscrete F =
      @TangentFunctor.mk C _ (TangentCategory.discrete C) D _ (TangentCategory.discrete D) F
        (@TangentFunctor.α _ _ (TangentCategory.discrete C) _ _ (TangentCategory.discrete D)
          (TangentFunctor.ofDiscrete F))
        (@TangentFunctor.map_proj _ _ (TangentCategory.discrete C) _ _
          (TangentCategory.discrete D) (TangentFunctor.ofDiscrete F))
        (@TangentFunctor.map_zero _ _ (TangentCategory.discrete C) _ _
          (TangentCategory.discrete D) (TangentFunctor.ofDiscrete F))
        (@TangentFunctor.map_add _ _ (TangentCategory.discrete C) _ _
          (TangentCategory.discrete D) (TangentFunctor.ofDiscrete F))
        (@TangentFunctor.map_ℓ _ _ (TangentCategory.discrete C) _ _
          (TangentCategory.discrete D) (TangentFunctor.ofDiscrete F))
        (@TangentFunctor.map_c _ _ (TangentCategory.discrete C) _ _
          (TangentCategory.discrete D) (TangentFunctor.ofDiscrete F)) := rfl

@[simp] theorem TangentFunctor.ofDiscrete_toFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    @TangentFunctor.toFunctor C _ (TangentCategory.discrete C) D _ (TangentCategory.discrete D)
      (TangentFunctor.ofDiscrete F) = F := rfl

@[simp] theorem TangentFunctor.ofDiscrete_α_app {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (X : C) :
    (@TangentFunctor.α C _ (TangentCategory.discrete C) D _ (TangentCategory.discrete D)
      (TangentFunctor.ofDiscrete F)).app X =
      (𝟙 (F.obj X) : F.obj ((TangentCategory.discrete C).T.obj X) ⟶
        (TangentCategory.discrete D).T.obj (F.obj X)) := rfl

section PreadditiveCartesian

open MonoidalCategory CartesianMonoidalCategory

/-- The diagonal product endofunctor `X ↦ X ⊗ X`, `f ↦ f ⊗ₘ f` on a Cartesian monoidal
category. -/
@[expose] def diagEndofunctor (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    C ⥤ C where
  obj X := X ⊗ X
  map f := f ⊗ₘ f

theorem diagEndofunctor_def (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :
    diagEndofunctor C = { obj := fun X ↦ X ⊗ X, map := fun f ↦ f ⊗ₘ f } := rfl

@[simp] theorem diagEndofunctor_obj {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (X : C) : (diagEndofunctor C).obj X = X ⊗ X := rfl

@[simp] theorem diagEndofunctor_map {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    {X Y : C} (f : X ⟶ Y) : (diagEndofunctor C).map f = f ⊗ₘ f := rfl

section
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

private def diagFst {X : C} : (diagEndofunctor C).obj X ⟶ X := fst X X

private def diagSnd {X : C} : (diagEndofunctor C).obj X ⟶ X := snd X X

private def diagLift {W X : C} (f g : W ⟶ X) : W ⟶ (diagEndofunctor C).obj X := lift f g

private lemma diagLift_fst {W X : C} (f g : W ⟶ X) : diagLift f g ≫ diagFst = f := lift_fst f g

private lemma diagLift_snd {W X : C} (f g : W ⟶ X) : diagLift f g ≫ diagSnd = g := lift_snd f g

private lemma diag_hom_ext {W X : C} {f g : W ⟶ (diagEndofunctor C).obj X}
    (h1 : f ≫ diagFst = g ≫ diagFst) (h2 : f ≫ diagSnd = g ≫ diagSnd) : f = g := by
  dsimp only [diagEndofunctor, diagFst, diagSnd] at h1 h2 ⊢; apply hom_ext <;> assumption

private lemma diag_map_fst {X Y : C} (f : X ⟶ Y) :
    (diagEndofunctor C).map f ≫ diagFst = diagFst ≫ f := tensorHom_fst f f

private lemma diag_map_snd {X Y : C} (f : X ⟶ Y) :
    (diagEndofunctor C).map f ≫ diagSnd = diagSnd ≫ f := tensorHom_snd f f

private abbrev diagCone {J : Type w} [Category.{w'} J] {K : J ⥤ C}
    (proj : ∀ {X : C}, (diagEndofunctor C).obj X ⟶ X)
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), (diagEndofunctor C).map f ≫ proj = proj ≫ f)
    (s : Cone (K ⋙ diagEndofunctor C)) : Cone K where
  pt := s.pt
  π :=
    { app := fun j ↦ s.π.app j ≫ proj
      naturality := fun j j' u ↦ by
        have hn := congrArg (· ≫ proj) (s.π.naturality u)
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          Functor.comp_map, Category.assoc, hnat] at hn ⊢; exact hn }

end

/-- The diagonal product endofunctor `diagEndofunctor C` preserves all limits that exist in
`C`. -/
instance instPreservesLimitsOfSizeDiagEndofunctor (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] : PreservesLimitsOfSize.{w', w} (diagEndofunctor C) where
  preservesLimitsOfShape {J} :=
    { preservesLimit := fun {K} ↦
        { preserves := fun {c} hc ↦
            ⟨{ lift := fun s ↦ diagLift (hc.lift (diagCone diagFst diag_map_fst s))
                  (hc.lift (diagCone diagSnd diag_map_snd s))
               fac := fun s j ↦ diag_hom_ext
                (by rw [Functor.mapCone_π_app, Category.assoc, diag_map_fst, ← Category.assoc,
                      diagLift_fst]; exact hc.fac _ j)
                (by rw [Functor.mapCone_π_app, Category.assoc, diag_map_snd, ← Category.assoc,
                      diagLift_snd]; exact hc.fac _ j)
               uniq := fun s m hm ↦ diag_hom_ext
                (by rw [diagLift_fst]
                    refine hc.uniq (diagCone diagFst diag_map_fst s) _ fun j ↦ ?_
                    have h1 := congrArg (· ≫ diagFst) (hm j)
                    rw [Functor.mapCone_π_app, Category.assoc, diag_map_fst,
                      ← Category.assoc] at h1
                    exact h1)
                (by rw [diagLift_snd]
                    refine hc.uniq (diagCone diagSnd diag_map_snd s) _ fun j ↦ ?_
                    have h1 := congrArg (· ≫ diagSnd) (hm j)
                    rw [Functor.mapCone_π_app, Category.assoc, diag_map_snd,
                      ← Category.assoc] at h1
                    exact h1) }⟩ } }

private theorem preservesLimitsOfSize_diagEndofunctor_iter (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] :
    ∀ k : ℕ, PreservesLimitsOfSize.{w', w} (iter (diagEndofunctor C) k)
  | 0 => by rw [iter_zero]; infer_instance
  | k + 1 => by
    rw [iter_succ]; have := preservesLimitsOfSize_diagEndofunctor_iter C k; infer_instance

section Helpers

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

private def vecPow (X : C) : ℕ → C | 0 => 𝟙_ C | n + 1 => X ⊗ vecPow X n

private def vecProj (X : C) : ∀ {n : ℕ}, Fin n → (vecPow X n ⟶ X)
  | 0 => Fin.elim0 | _ + 1 => Fin.cases (fst X _) (fun i ↦ snd X _ ≫ vecProj X i)

private def vecTuple {W X : C} : ∀ {n : ℕ}, (Fin n → (W ⟶ X)) → (W ⟶ vecPow X n)
  | 0, _ => toUnit W | _ + 1, f => lift (f 0) (vecTuple fun i ↦ f i.succ)

private lemma vecTuple_proj {W X : C} :
    ∀ {n : ℕ} (f : Fin n → (W ⟶ X)) (i : Fin n), vecTuple f ≫ vecProj X i = f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => Fin.cases
    (by change lift (f 0) (vecTuple fun i ↦ f i.succ) ≫ fst X _ = f 0; simp)
    (fun j ↦ by
      change lift (f 0) (vecTuple fun i ↦ f i.succ) ≫ (snd X _ ≫ vecProj X j) = f j.succ
      rw [← Category.assoc, lift_snd]; exact vecTuple_proj (fun k ↦ f k.succ) j) i

private lemma vecTuple_hom_ext {W X : C} :
    ∀ {n : ℕ} {g h : W ⟶ vecPow X n}, (∀ i : Fin n, g ≫ vecProj X i = h ≫ vecProj X i) → g = h
  | 0, g, h, _ => toUnit_unique g h
  | _ + 1, g, h, H => hom_ext _ _ (H 0) (vecTuple_hom_ext fun j ↦ by
      have h1 := H j.succ; dsimp only [vecProj, Fin.cases_succ] at h1
      exact (Category.assoc g _ _).trans (h1.trans (Category.assoc h _ _).symm))

private noncomputable def diagWidePullbackIsLimit (n : ℕ) (X : C) :
    IsLimit (WidePullbackCone.mk (f := fun _ : Fin n ↦ fst X X) (fst X (vecPow X n))
      (fun i ↦ lift (fst X (vecPow X n)) (snd X (vecPow X n) ≫ vecProj X i)) (fun _ ↦ by simp)) :=
  WidePullbackCone.IsLimit.mk _ (fun s ↦ lift s.base (vecTuple fun i ↦ s.π i ≫ snd X X))
    (fun s ↦ by simp only [WidePullbackCone.mk_base]; exact lift_fst _ _)
    (fun s i ↦ by
      change lift s.base (vecTuple fun i ↦ s.π i ≫ snd X X) ≫
        lift (fst X (vecPow X n)) (snd X (vecPow X n) ≫ vecProj X i) = s.π i
      apply hom_ext
      · simp only [Category.assoc, lift_fst]; exact (s.condition i).symm
      · simp only [Category.assoc, lift_snd, lift_snd_assoc, vecTuple_proj])
    (fun s m hm hπ ↦ by
      let m' : s.pt ⟶ X ⊗ vecPow X n := m
      have hm' : m' ≫ fst X (vecPow X n) = s.base := hm
      have hπ' : ∀ i, m' ≫ lift (fst X (vecPow X n)) (snd X (vecPow X n) ≫ vecProj X i) =
          s.π i := hπ
      change m' = lift s.base (vecTuple fun i ↦ s.π i ≫ snd X X); apply hom_ext
      · simp [hm']
      · simp only [lift_snd]; apply vecTuple_hom_ext; intro i
        have hi := congrArg (· ≫ snd X X) (hπ' i)
        simp only [Category.assoc, lift_snd] at hi; rw [Category.assoc, hi, vecTuple_proj])

private abbrev dZero [Preadditive C] (X : C) : X ⟶ X ⊗ X := lift (𝟙 X) 0

private abbrev dPi0 (X : C) : X ⊗ (X ⊗ X) ⟶ X ⊗ X :=
  lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X)

private abbrev dPi1 (X : C) : X ⊗ (X ⊗ X) ⟶ X ⊗ X :=
  lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ snd X X)

private abbrev dAdd [Preadditive C] (X : C) : X ⊗ (X ⊗ X) ⟶ X ⊗ X :=
  lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X + snd X (X ⊗ X) ≫ snd X X)

private abbrev dEll [Preadditive C] (X : C) : X ⊗ X ⟶ (X ⊗ X) ⊗ (X ⊗ X) :=
  lift (lift (fst X X) 0) (lift 0 (snd X X))

private abbrev dSwap (X : C) : (X ⊗ X) ⊗ (X ⊗ X) ⟶ (X ⊗ X) ⊗ (X ⊗ X) :=
  lift (lift (fst (X ⊗ X) (X ⊗ X) ≫ fst X X) (snd (X ⊗ X) (X ⊗ X) ≫ fst X X))
    (lift (fst (X ⊗ X) (X ⊗ X) ≫ snd X X) (snd (X ⊗ X) (X ⊗ X) ≫ snd X X))

private lemma diag_isPullback_T₂ (X : C) : IsPullback (dPi0 X) (dPi1 X) (fst X X) (fst X X) := by
  refine IsPullback.mk' (by simp) ?_ ?_
  · intro W φ φ' h₀ h₁; apply hom_ext
    · simpa using congrArg (· ≫ fst X X) h₀
    · apply hom_ext <;> [simpa [Category.assoc] using congrArg (· ≫ snd X X) h₀;
        simpa [Category.assoc] using congrArg (· ≫ snd X X) h₁]
  · intro W a b hab
    refine ⟨lift (a ≫ fst X X) (lift (a ≫ snd X X) (b ≫ snd X X)), ?_, ?_⟩ <;>
      apply hom_ext <;> simp [hab]

private lemma diag_isPullback_T₂_lift {W : C} (X : C) (a b : W ⟶ X ⊗ X)
    (hab : a ≫ fst X X = b ≫ fst X X) :
    (diag_isPullback_T₂ X).lift a b hab =
      lift (a ≫ fst X X) (lift (a ≫ snd X X) (b ≫ snd X X)) := by
  apply (diag_isPullback_T₂ X).hom_ext <;>
    [rw [(diag_isPullback_T₂ X).lift_fst]; rw [(diag_isPullback_T₂ X).lift_snd]] <;>
    apply hom_ext <;> simp [hab]

private lemma diag_isPullback_T₂_map_lift {W : C} (X : C)
    (hpres : IsPullback (dPi0 X ⊗ₘ dPi0 X) (dPi1 X ⊗ₘ dPi1 X)
      (fst X X ⊗ₘ fst X X) (fst X X ⊗ₘ fst X X))
    (a b : W ⟶ (X ⊗ X) ⊗ (X ⊗ X)) (hab : a ≫ (fst X X ⊗ₘ fst X X) = b ≫ (fst X X ⊗ₘ fst X X)) :
    hpres.lift a b hab = lift
      (lift (a ≫ fst (X ⊗ X) (X ⊗ X) ≫ fst X X)
        (lift (a ≫ fst (X ⊗ X) (X ⊗ X) ≫ snd X X) (b ≫ fst (X ⊗ X) (X ⊗ X) ≫ snd X X)))
      (lift (a ≫ snd (X ⊗ X) (X ⊗ X) ≫ fst X X)
        (lift (a ≫ snd (X ⊗ X) (X ⊗ X) ≫ snd X X) (b ≫ snd (X ⊗ X) (X ⊗ X) ≫ snd X X))) := by
  have h0 : a ≫ fst (X ⊗ X) (X ⊗ X) ≫ fst X X = b ≫ fst (X ⊗ X) (X ⊗ X) ≫ fst X X := by
    simpa [Category.assoc] using congrArg (· ≫ fst X X) hab
  have h1 : a ≫ snd (X ⊗ X) (X ⊗ X) ≫ fst X X = b ≫ snd (X ⊗ X) (X ⊗ X) ≫ fst X X := by
    simpa [Category.assoc] using congrArg (· ≫ snd X X) hab
  apply hpres.hom_ext
  · rw [hpres.lift_fst]; apply hom_ext <;> [apply hom_ext <;> simp; apply hom_ext <;> simp]
  · rw [hpres.lift_snd]
    apply hom_ext <;> [apply hom_ext <;> simp [h0]; apply hom_ext <;> simp [h1]]

private lemma diag_isPullback_μ_zero [Preadditive C] (X : C) :
    IsPullback (lift (dPi0 X) (lift 0 (snd X (X ⊗ X) ≫ snd X X)))
      (dPi0 X ≫ fst X X) (fst X X ⊗ₘ fst X X) (dZero X) := by
  refine IsPullback.mk' (by apply hom_ext <;> simp) ?_ ?_
  · intro W φ φ' h₀ h₁; apply hom_ext
    · simpa [Category.assoc] using h₁
    · apply hom_ext <;>
        [simpa [Category.assoc] using congrArg (· ≫ fst (X ⊗ X) (X ⊗ X) ≫ snd X X) h₀;
         simpa [Category.assoc] using congrArg (· ≫ snd (X ⊗ X) (X ⊗ X) ≫ snd X X) h₀]
  · intro W a b hab
    refine ⟨lift b (lift (a ≫ fst (X ⊗ X) (X ⊗ X) ≫ snd X X)
      (a ≫ snd (X ⊗ X) (X ⊗ X) ≫ snd X X)), ?_, by simp⟩
    have ha0 : a ≫ fst (X ⊗ X) (X ⊗ X) ≫ fst X X = b := by
      simpa [Category.assoc] using congrArg (· ≫ fst X X) hab
    have ha1 : a ≫ snd (X ⊗ X) (X ⊗ X) ≫ fst X X = 0 := by
      simpa [Category.assoc] using congrArg (· ≫ snd X X) hab
    apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp [Category.assoc, ha0, ha1]

private lemma diag_add_comm_aux [Preadditive C] {X P₁ P₂ P₃ : C} {f₀ f₁ : P₁ ⟶ P₂}
    {p₀ : P₂ ⟶ P₃} (hP : IsPullback f₀ f₁ p₀ p₀) {padd : P₁ ⟶ P₂} (e₁ : P₁ = X ⊗ (X ⊗ X))
    (e₂ : P₂ = X ⊗ X) (e₃ : P₃ = X) (hf₀ : f₀ ≍ dPi0 X) (hf₁ : f₁ ≍ dPi1 X)
    (hp₀ : p₀ ≍ fst X X) (hadd : padd ≍ dAdd X) : hP.lift f₁ f₀ hP.w.symm ≫ padd = padd := by
  subst P₁ P₂ P₃; rw [heq_iff_eq] at hf₀ hf₁ hp₀ hadd; subst hf₀ hf₁ hp₀ hadd
  rw [diag_isPullback_T₂_lift]; apply hom_ext
  · simp
  · simp only [Category.assoc, lift_fst, lift_snd, lift_snd_assoc, Preadditive.comp_add]
    rw [add_comm]

private lemma diag_add_zero_id_aux [Preadditive C] {X P₁ P₂ P₃ : C} {f₀ f₁ : P₁ ⟶ P₂}
    {p₀ : P₂ ⟶ P₃} (hP : IsPullback f₀ f₁ p₀ p₀) {pzero : P₃ ⟶ P₂} {padd : P₁ ⟶ P₂}
    (e₁ : P₁ = X ⊗ (X ⊗ X)) (e₂ : P₂ = X ⊗ X) (e₃ : P₃ = X) (hf₀ : f₀ ≍ dPi0 X)
    (hf₁ : f₁ ≍ dPi1 X) (hp₀ : p₀ ≍ fst X X) (hz : pzero ≍ dZero X) (hadd : padd ≍ dAdd X)
    (hw : 𝟙 P₂ ≫ p₀ = (p₀ ≫ pzero) ≫ p₀) : hP.lift (𝟙 P₂) (p₀ ≫ pzero) hw ≫ padd = 𝟙 P₂ := by
  subst P₁ P₂ P₃; rw [heq_iff_eq] at hf₀ hf₁ hp₀ hz hadd; subst hf₀ hf₁ hp₀ hz hadd
  rw [diag_isPullback_T₂_lift]; apply hom_ext <;> simp

private lemma diag_add_assoc_aux [Preadditive C] {W X P₁ P₂ P₃ : C} {f₀ f₁ : P₁ ⟶ P₂}
    {p₀ : P₂ ⟶ P₃} (hP : IsPullback f₀ f₁ p₀ p₀) {padd : P₁ ⟶ P₂} (e₁ : P₁ = X ⊗ (X ⊗ X))
    (e₂ : P₂ = X ⊗ X) (e₃ : P₃ = X) (hf₀ : f₀ ≍ dPi0 X) (hf₁ : f₁ ≍ dPi1 X)
    (hp₀ : p₀ ≍ fst X X) (hadd : padd ≍ dAdd X) {f g h : W ⟶ P₂} (hfg : f ≫ p₀ = g ≫ p₀)
    (hgh : g ≫ p₀ = h ≫ p₀) (hw₁ : (hP.lift f g hfg ≫ padd) ≫ p₀ = h ≫ p₀)
    (hw₂ : f ≫ p₀ = (hP.lift g h hgh ≫ padd) ≫ p₀) :
    hP.lift (hP.lift f g hfg ≫ padd) h hw₁ ≫ padd =
      hP.lift f (hP.lift g h hgh ≫ padd) hw₂ ≫ padd := by
  subst P₁ P₂ P₃; rw [heq_iff_eq] at hf₀ hf₁ hp₀ hadd; subst hf₀ hf₁ hp₀ hadd
  simp only [diag_isPullback_T₂_lift]; apply hom_ext
  · simp
  · simp only [comp_lift, lift_fst, Preadditive.comp_add, lift_snd_assoc, lift_snd]
    rw [add_assoc]

private lemma diag_add_c_aux [Preadditive C] {X P₁ P₂ P₃ Q₂ : C} {f₀ f₁ : P₁ ⟶ P₂}
    {p₀ : P₂ ⟶ P₃} (hP : IsPullback f₀ f₁ p₀ p₀) {tmadd tmπ₀ tmπ₁ : Q₂ ⟶ P₂} {pc : P₂ ⟶ P₂}
    {padd : P₁ ⟶ P₂} (e₁ : P₁ = (X ⊗ X) ⊗ ((X ⊗ X) ⊗ (X ⊗ X))) (e₂ : P₂ = (X ⊗ X) ⊗ (X ⊗ X))
    (e₃ : P₃ = X ⊗ X) (eQ : Q₂ = (X ⊗ (X ⊗ X)) ⊗ (X ⊗ (X ⊗ X))) (hf₀ : f₀ ≍ dPi0 (X ⊗ X))
    (hf₁ : f₁ ≍ dPi1 (X ⊗ X)) (hp₀ : p₀ ≍ fst (X ⊗ X) (X ⊗ X))
    (htmadd : tmadd ≍ (dAdd X ⊗ₘ dAdd X)) (htmπ₀ : tmπ₀ ≍ (dPi0 X ⊗ₘ dPi0 X))
    (htmπ₁ : tmπ₁ ≍ (dPi1 X ⊗ₘ dPi1 X)) (hpc : pc ≍ dSwap X) (hadd : padd ≍ dAdd (X ⊗ X))
    (hw : (tmπ₀ ≫ pc) ≫ p₀ = (tmπ₁ ≫ pc) ≫ p₀) :
    tmadd ≫ pc = hP.lift (tmπ₀ ≫ pc) (tmπ₁ ≫ pc) hw ≫ padd := by
  subst P₁ P₂ P₃ Q₂; rw [heq_iff_eq] at hf₀ hf₁ hp₀ htmadd htmπ₀ htmπ₁ hpc hadd
  subst hf₀ hf₁ hp₀ htmadd htmπ₀ htmπ₁ hpc hadd
  rw [diag_isPullback_T₂_lift]; apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp

private lemma diag_add_ℓ_aux [Preadditive C] {X P₁ P₂ P₃ Q₁ : C} {f₀ f₁ : P₁ ⟶ P₂}
    {p₀ : P₂ ⟶ P₃} (hpres : IsPullback f₀ f₁ p₀ p₀) {padd q₀ q₁ : Q₁ ⟶ P₃} {pℓ : P₃ ⟶ P₂}
    {pmadd : P₁ ⟶ P₂} (e₁ : P₁ = (X ⊗ (X ⊗ X)) ⊗ (X ⊗ (X ⊗ X))) (e₂ : P₂ = (X ⊗ X) ⊗ (X ⊗ X))
    (e₃ : P₃ = X ⊗ X) (eQ : Q₁ = X ⊗ (X ⊗ X)) (hf₀ : f₀ ≍ (dPi0 X ⊗ₘ dPi0 X))
    (hf₁ : f₁ ≍ (dPi1 X ⊗ₘ dPi1 X)) (hp₀ : p₀ ≍ fst X X ⊗ₘ fst X X) (hadd : padd ≍ dAdd X)
    (hq₀ : q₀ ≍ dPi0 X) (hq₁ : q₁ ≍ dPi1 X) (hℓ : pℓ ≍ dEll X)
    (hmadd : pmadd ≍ (dAdd X ⊗ₘ dAdd X)) (hw : (q₀ ≫ pℓ) ≫ p₀ = (q₁ ≫ pℓ) ≫ p₀) :
    padd ≫ pℓ = hpres.lift (q₀ ≫ pℓ) (q₁ ≫ pℓ) hw ≫ pmadd := by
  subst P₁ P₂ P₃ Q₁; rw [heq_iff_eq] at hf₀ hf₁ hp₀ hadd hq₀ hq₁ hℓ hmadd
  subst hf₀ hf₁ hp₀ hadd hq₀ hq₁ hℓ hmadd
  rw [diag_isPullback_T₂_map_lift X hpres]
  apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp

private lemma diag_isPullback_μ_aux [Preadditive C] (k : ℕ) (X : C) {P₁ P₂ P₃ B Q₁ : C}
    {f₀ f₁ : P₁ ⟶ P₂} {p₀ : P₂ ⟶ P₃} (hpres : IsPullback f₀ f₁ p₀ p₀) {q₀ q₁ : Q₁ ⟶ P₃}
    {pz pℓ : P₃ ⟶ P₂} {pmadd : P₁ ⟶ P₂} {pmp : P₂ ⟶ P₃} {pp : P₃ ⟶ B} {pzero : B ⟶ P₃}
    (e₁ : P₁ = (X ⊗ (X ⊗ X)) ⊗ (X ⊗ (X ⊗ X))) (e₂ : P₂ = (X ⊗ X) ⊗ (X ⊗ X)) (e₃ : P₃ = X ⊗ X)
    (eB : B = X) (eQ : Q₁ = X ⊗ (X ⊗ X)) (hf₀ : f₀ ≍ (dPi0 X ⊗ₘ dPi0 X))
    (hf₁ : f₁ ≍ (dPi1 X ⊗ₘ dPi1 X)) (hp₀ : p₀ ≍ fst X X ⊗ₘ fst X X) (hq₀ : q₀ ≍ dPi0 X)
    (hq₁ : q₁ ≍ dPi1 X) (hpz : pz ≍ dZero (X ⊗ X)) (hpℓ : pℓ ≍ dEll X)
    (hmadd : pmadd ≍ (dAdd X ⊗ₘ dAdd X)) (hpmp : pmp ≍ fst X X ⊗ₘ fst X X) (hpp : pp ≍ fst X X)
    (hpzero : pzero ≍ dZero X) (hw : (q₀ ≫ pz) ≫ p₀ = (q₁ ≫ pℓ) ≫ p₀) :
    IsPullback ((iter (diagEndofunctor C) k).map (hpres.lift (q₀ ≫ pz) (q₁ ≫ pℓ) hw ≫ pmadd))
      ((iter (diagEndofunctor C) k).map (q₀ ≫ pp)) ((iter (diagEndofunctor C) k).map pmp)
      ((iter (diagEndofunctor C) k).map pzero) := by
  subst P₁ P₂ P₃ B Q₁; rw [heq_iff_eq] at hf₀ hf₁ hp₀ hq₀ hq₁ hpz hpℓ hmadd hpmp hpp hpzero
  subst hf₀ hf₁ hp₀ hq₀ hq₁ hpz hpℓ hmadd hpmp hpp hpzero
  have hmu :
      hpres.lift (dPi0 X ≫ dZero (X ⊗ X)) (dPi1 X ≫ dEll X) hw ≫ (dAdd X ⊗ₘ dAdd X) =
        lift (dPi0 X) (lift 0 (snd X (X ⊗ X) ≫ snd X X)) := by
    rw [diag_isPullback_T₂_map_lift X hpres]
    apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp
  rw [hmu]; have := preservesLimitsOfSize_diagEndofunctor_iter C k
  exact (diag_isPullback_μ_zero X).map (iter (diagEndofunctor C) k)

end Helpers

/-- Any preadditive Cartesian monoidal category carries a canonical nontrivial tangent structure
with tangent endofunctor `T(X) = X ⊗ X` (`diagEndofunctor C`). -/
@[expose, instance_reducible]
noncomputable def TangentCategory.ofPreadditiveCartesian (C : Type u) [Category.{v} C]
    [Preadditive C] [CartesianMonoidalCategory C] : TangentCategory C where
  T := diagEndofunctor C
  p := { app := fun X ↦ fst X X, naturality := fun _ _ _ ↦ by dsimp [diagEndofunctor]; simp }
  zero :=
    { app := fun X ↦ (lift (𝟙 X) 0 : X ⟶ X ⊗ X)
      naturality := fun _ _ _ ↦ by dsimp [diagEndofunctor]; apply hom_ext <;> simp }
  T₂ := { obj := fun X ↦ X ⊗ (X ⊗ X), map := fun f ↦ f ⊗ₘ (f ⊗ₘ f) }
  π₀ :=
    { app := fun X ↦ (lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X) : X ⊗ (X ⊗ X) ⟶ X ⊗ X)
      naturality := fun _ _ _ ↦ by
        dsimp [diagEndofunctor]; apply hom_ext <;> simp [Category.assoc] }
  π₁ :=
    { app := fun X ↦ (lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ snd X X) : X ⊗ (X ⊗ X) ⟶ X ⊗ X)
      naturality := fun _ _ _ ↦ by
        dsimp [diagEndofunctor]; apply hom_ext <;> simp [Category.assoc] }
  isPullback_T₂ X := by exact diag_isPullback_T₂ X
  add :=
    { app := fun X ↦ (lift (fst X (X ⊗ X))
        (snd X (X ⊗ X) ≫ fst X X + snd X (X ⊗ X) ≫ snd X X) : X ⊗ (X ⊗ X) ⟶ X ⊗ X)
      naturality := fun _ _ _ ↦ by
        dsimp [diagEndofunctor]; apply hom_ext <;> simp [Category.assoc] }
  ℓ :=
    { app := fun X ↦ (lift (lift (fst X X) 0) (lift 0 (snd X X)) : X ⊗ X ⟶ (X ⊗ X) ⊗ (X ⊗ X))
      naturality := fun _ _ _ ↦ by
        dsimp [diagEndofunctor]; apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp }
  c :=
    { app := fun X ↦
        (lift (lift (fst (X ⊗ X) (X ⊗ X) ≫ fst X X) (snd (X ⊗ X) (X ⊗ X) ≫ fst X X))
            (lift (fst (X ⊗ X) (X ⊗ X) ≫ snd X X) (snd (X ⊗ X) (X ⊗ X) ≫ snd X X)) :
          (X ⊗ X) ⊗ (X ⊗ X) ⟶ (X ⊗ X) ⊗ (X ⊗ X))
      naturality := fun _ _ _ ↦ by
        dsimp [diagEndofunctor]
        apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp [Category.assoc] }
  hasWidePullback n X := by exact ⟨⟨_, diagWidePullbackIsLimit n X⟩⟩
  preservesWidePullback _ k _ := by
    exact (preservesLimitsOfSize_diagEndofunctor_iter C k).preservesLimitsOfShape.preservesLimit
  zero_proj X := by dsimp only [diagEndofunctor]; simp
  add_proj X := by dsimp only [diagEndofunctor]; simp
  add_comm X := by apply diag_add_comm_aux (X := X) <;> rfl
  add_zero_id X := by apply diag_add_zero_id_aux (X := X) <;> rfl
  add_assoc {W X} f g h hfg hgh := by apply diag_add_assoc_aux (X := X) <;> rfl
  c_c X := by
    dsimp only [diagEndofunctor]; apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp
  c_yang_baxter X := by
    dsimp only [diagEndofunctor]; apply hom_ext <;> [apply hom_ext; apply hom_ext] <;>
      [apply hom_ext; apply hom_ext; apply hom_ext; apply hom_ext] <;> simp
  c_proj X := by dsimp only [diagEndofunctor]; apply hom_ext <;> simp
  zero_c X := by
    dsimp only [diagEndofunctor]; apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp
  add_c X := by apply diag_add_c_aux (X := X) <;> rfl
  ℓ_proj X := by dsimp only [diagEndofunctor]; apply hom_ext <;> simp
  zero_ℓ X := by
    dsimp only [diagEndofunctor]; apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp
  add_ℓ X := by apply diag_add_ℓ_aux (X := X) <;> rfl
  ℓ_coassoc X := by
    dsimp only [diagEndofunctor]; apply hom_ext <;> [apply hom_ext; apply hom_ext] <;>
      [apply hom_ext; apply hom_ext; apply hom_ext; apply hom_ext] <;> simp
  ℓ_c X := by
    dsimp only [diagEndofunctor]; apply hom_ext <;> [apply hom_ext; apply hom_ext] <;> simp
  c_ℓ X := by
    dsimp only [diagEndofunctor]; apply hom_ext <;> [apply hom_ext; apply hom_ext] <;>
      [apply hom_ext; apply hom_ext; apply hom_ext; apply hom_ext] <;> simp
  isPullback_μ k X := by apply diag_isPullback_μ_aux k X <;> rfl

section
variable (C : Type u) [Category.{v} C] [Preadditive C] [CartesianMonoidalCategory C]

@[simp] theorem TangentCategory.ofPreadditiveCartesian_T :
    (TangentCategory.ofPreadditiveCartesian C).T = diagEndofunctor C := rfl

@[simp] theorem TangentCategory.ofPreadditiveCartesian_p_app (X : C) :
    (TangentCategory.ofPreadditiveCartesian C).p.app X = fst X X := rfl

@[simp] theorem TangentCategory.ofPreadditiveCartesian_zero_app (X : C) :
    (TangentCategory.ofPreadditiveCartesian C).zero.app X = lift (𝟙 X) 0 := rfl

@[simp] theorem TangentCategory.ofPreadditiveCartesian_π₀_app (X : C) :
    (TangentCategory.ofPreadditiveCartesian C).π₀.app X =
      lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X) := rfl

@[simp] theorem TangentCategory.ofPreadditiveCartesian_π₁_app (X : C) :
    (TangentCategory.ofPreadditiveCartesian C).π₁.app X =
      lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ snd X X) := rfl

@[simp] theorem TangentCategory.ofPreadditiveCartesian_add_app (X : C) :
    (TangentCategory.ofPreadditiveCartesian C).add.app X =
      lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X + snd X (X ⊗ X) ≫ snd X X) := rfl

@[simp] theorem TangentCategory.ofPreadditiveCartesian_ℓ_app (X : C) :
    (TangentCategory.ofPreadditiveCartesian C).ℓ.app X =
      lift (lift (fst X X) 0) (lift 0 (snd X X)) := rfl

@[simp] theorem TangentCategory.ofPreadditiveCartesian_c_app (X : C) :
    (TangentCategory.ofPreadditiveCartesian C).c.app X =
      lift (lift (fst (X ⊗ X) (X ⊗ X) ≫ fst X X) (snd (X ⊗ X) (X ⊗ X) ≫ fst X X))
        (lift (fst (X ⊗ X) (X ⊗ X) ≫ snd X X) (snd (X ⊗ X) (X ⊗ X) ≫ snd X X)) := rfl

/-- The diagonal tangent structure on a preadditive Cartesian monoidal category is Cartesian. -/
theorem TangentCategory.ofPreadditiveCartesian_cartesian :
    @CartesianTangentCategory C _ _ (TangentCategory.ofPreadditiveCartesian C) :=
  @CartesianTangentCategory.mk C _ _ (TangentCategory.ofPreadditiveCartesian C)
    (by rw [TangentCategory.ofPreadditiveCartesian_T]; infer_instance)
end

/-- Concrete nontrivial tangent category structure on `AddCommGrpCat.{u}` with `T(G) = G × G`. -/
@[expose, instance_reducible]
noncomputable def addCommGrpCatTangent : TangentCategory AddCommGrpCat.{u} :=
  @TangentCategory.ofPreadditiveCartesian AddCommGrpCat.{u} _ _
    AddCommGrpCat.cartesianMonoidalCategory

theorem addCommGrpCatTangent_def :
    addCommGrpCatTangent.{u} = @TangentCategory.ofPreadditiveCartesian AddCommGrpCat.{u} _ _
      AddCommGrpCat.cartesianMonoidalCategory := rfl

/-- `addCommGrpCatTangent.{u}` is a Cartesian tangent category. -/
theorem addCommGrpCatTangent_cartesian :
    @CartesianTangentCategory AddCommGrpCat.{u} _ AddCommGrpCat.cartesianMonoidalCategory
      addCommGrpCatTangent.{u} :=
  @TangentCategory.ofPreadditiveCartesian_cartesian AddCommGrpCat.{u} _ _
    AddCommGrpCat.cartesianMonoidalCategory

/-- Non-triviality witness: in `addCommGrpCatTangent.{u}`, evaluated at `G = AddCommGrpCat.of
(ULift.{u} ℤ)`, fiberwise addition differs from `π₀` and `c ≠ 𝟙`. -/
theorem addCommGrpCatTangent_nontrivial :
    let G := AddCommGrpCat.of (ULift.{u} ℤ)
    (@TangentCategory.add _ _ addCommGrpCatTangent.{u}).app G ≠
        (@TangentCategory.π₀ _ _ addCommGrpCatTangent.{u}).app G ∧
      (@TangentCategory.c _ _ addCommGrpCatTangent.{u}).app G ≠
        𝟙 ((@TangentCategory.T _ _ addCommGrpCatTangent.{u}).obj
          ((@TangentCategory.T _ _ addCommGrpCatTangent.{u}).obj G)) := by
  let _ := AddCommGrpCat.cartesianMonoidalCategory
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let x : (G ⊗ (G ⊗ G) : AddCommGrpCat.{u}) := (⟨(1 : ℤ)⟩, (⟨(1 : ℤ)⟩, ⟨(1 : ℤ)⟩))
    have hval := ConcreteCategory.congr_hom (congrArg (· ≫ snd G G) h) x
    have hadd : ((@TangentCategory.add _ _ addCommGrpCatTangent.{u}).app G ≫ snd G G) x =
        (⟨(2 : ℤ)⟩ : ULift.{u} ℤ) := by
      dsimp only [addCommGrpCatTangent_def, TangentCategory.ofPreadditiveCartesian_add_app,
        TangentCategory.ofPreadditiveCartesian_T, diagEndofunctor_obj]
      rw [lift_snd]; rfl
    have hpi : ((@TangentCategory.π₀ _ _ addCommGrpCatTangent.{u}).app G ≫ snd G G) x =
        (⟨(1 : ℤ)⟩ : ULift.{u} ℤ) := by
      dsimp only [addCommGrpCatTangent_def, TangentCategory.ofPreadditiveCartesian_π₀_app,
        TangentCategory.ofPreadditiveCartesian_T, diagEndofunctor_obj]
      rw [lift_snd]; rfl
    cases hadd.symm.trans (hval.trans hpi)
  · let x : ((G ⊗ G) ⊗ (G ⊗ G) : AddCommGrpCat.{u}) :=
      ((⟨(0 : ℤ)⟩, ⟨(1 : ℤ)⟩), (⟨(0 : ℤ)⟩, ⟨(0 : ℤ)⟩))
    have hval := ConcreteCategory.congr_hom (congrArg (· ≫ fst (G ⊗ G) (G ⊗ G) ≫ snd G G) h) x
    have hc : ((@TangentCategory.c _ _ addCommGrpCatTangent.{u}).app G ≫
          fst (G ⊗ G) (G ⊗ G) ≫ snd G G) x = (⟨(0 : ℤ)⟩ : ULift.{u} ℤ) := by
      dsimp only [addCommGrpCatTangent_def, TangentCategory.ofPreadditiveCartesian_c_app,
        Functor.comp_obj, TangentCategory.ofPreadditiveCartesian_T, diagEndofunctor_obj]
      rw [lift_fst_assoc, lift_snd]; rfl
    have hid : (𝟙 ((@TangentCategory.T _ _ addCommGrpCatTangent.{u}).obj
          ((@TangentCategory.T _ _ addCommGrpCatTangent.{u}).obj G)) ≫
        fst (G ⊗ G) (G ⊗ G) ≫ snd G G) x = (⟨(1 : ℤ)⟩ : ULift.{u} ℤ) := rfl
    cases hc.symm.trans (hval.trans hid)

end PreadditiveCartesian

end CategoryTheory
