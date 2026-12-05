module

public import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Basic
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

import PaperLib.AlgebraicTopology.Reedy.Orthogonal
import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Lifting
import Mathlib.Order.Zorn

/-!
# Reedy Inductive Factorization and Weak Factorization Systems

This module proves Zorn-inductive factorization for `(reedyLeft W₂ L, reedyRight W₁ R)` over lower
sets of object degrees and deduces the induced Reedy weak factorization system on `C ⥤ D`.

## Main declarations
- `HomotopicalAlgebra.ReedyStructure.hasFactorization_reedyLeft_reedyRight`: Reedy inductive
  factorization on `C ⥤ D`.
- `HomotopicalAlgebra.ReedyStructure.isWeakFactorizationSystem_reedy`: Reedy weak factorization
  system `(reedyLeft W₂ L, reedyRight W₁ R)` on `C ⥤ D`.
-/

open CategoryTheory Limits
private lemma dite_pos_aux {α : Sort*} {p : Prop} [Decidable p] (hp : p) {a : p → α}
    {b : ¬ p → α} : dite p a b = a hp := dite_eq_left_of_eq_true (eq_true hp)

private lemma dite_neg_aux {α : Sort*} {p : Prop} [Decidable p] (hp : ¬ p) {a : p → α}
    {b : ¬ p → α} : dite p a b = b hp := dite_eq_right_of_eq_false (eq_false hp)

private lemma isLowerSet_insert_of_lt {α : Type*} [PartialOrder α] {S : Set α}
    (hS : IsLowerSet S) {d : α} (hd : ∀ b < d, b ∈ S) : IsLowerSet (insert d S) := fun _ b hab ha ↦
  (Set.mem_insert_iff.mp ha).elim
    (fun h ↦ (h ▸ hab).eq_or_lt.elim (fun e ↦ e ▸ Set.mem_insert _ S)
      fun l ↦ Set.mem_insert_of_mem _ (hd b l))
    fun haS ↦ Set.mem_insert_of_mem d (hS hab haS)

private lemma eq_of_identities_hom {C : Type*} [Category* C] {x y : C} {f : x ⟶ y}
    (hf : MorphismProperty.identities C f) : ∃ h : x = y, f = eqToHom h := by
  obtain ⟨_⟩ := hf; exact ⟨rfl, rfl⟩

private lemma comp_eqToHom_cancel {D : Type*} [Category* D] {A B C' : D} {f : A ⟶ B}
    (h₁ : C' = B) (h₂ : C' = B) : (f ≫ eqToHom h₁.symm) ≫ eqToHom h₂ = f := by subst h₁; simp

private lemma eqToHom_comp_cancel {D : Type*} [Category* D] {A B A' : D} {f : A ⟶ B}
    (h₁ : A' = A) (h₂ : A' = A) : eqToHom h₁.symm ≫ (eqToHom h₂ ≫ f) = f := by subst h₁; simp

private lemma mem_iff_of_arrow_mk_eq {D : Type*} [Category* D] (P : MorphismProperty D)
    {A₁ B₁ A₂ B₂ : D} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} (h : Arrow.mk f₁ = Arrow.mk f₂) :
    P f₁ ↔ P f₂ := by
  obtain ⟨rfl, rfl, hhom⟩ := (Arrow.mk_eq_mk_iff f₁ f₂).mp h
  obtain rfl : f₁ = f₂ := by simpa using hhom
  rfl

private lemma arrow_pushout_desc_eq {C D : Type*} [Category* C] [Category* D]
    {W₂ : MorphismProperty C}
    [∀ x : C, HasColimitsOfShape (HomotopicalAlgebra.LatchingCategory W₂ x) D] [HasPushouts D]
    {X : C ⥤ D} {x : C} {G₁ G₂ : HomotopicalAlgebra.LatchingCategory W₂ x ⥤ D} (hG : G₁ = G₂)
    {W₁' W₂' : D} (hW : W₁' = W₂') {α₁ : HomotopicalAlgebra.latchingDiagram W₂ X x ⟶ G₁}
    {α₂ : HomotopicalAlgebra.latchingDiagram W₂ X x ⟶ G₂}
    (hα : ∀ u, α₁.app u ≫ eqToHom (congrArg (fun H ↦ H.obj u) hG) = α₂.app u)
    {β₁ : X.obj x ⟶ W₁'} {β₂ : X.obj x ⟶ W₂'} (hβ : β₁ ≫ eqToHom hW = β₂)
    {γ₁ : colimit G₁ ⟶ W₁'} {γ₂ : colimit G₂ ⟶ W₂'} (hγ : ∀ u, (colimit.ι G₁ u ≫ γ₁) ≫ eqToHom hW =
      eqToHom (congrArg (fun H ↦ H.obj u) hG) ≫ colimit.ι G₂ u ≫ γ₂)
    (w₁ : HomotopicalAlgebra.latchingMap W₂ X x ≫ β₁ = colimMap α₁ ≫ γ₁)
    (w₂ : HomotopicalAlgebra.latchingMap W₂ X x ≫ β₂ = colimMap α₂ ≫ γ₂) :
    Arrow.mk (pushout.desc β₁ γ₁ w₁) = Arrow.mk (pushout.desc β₂ γ₂ w₂) := by
  subst hG hW; obtain rfl : α₁ = α₂ := by ext u; simpa using hα u
  obtain rfl : β₁ = β₂ := by simpa using hβ
  obtain rfl : γ₁ = γ₂ := colimit.hom_ext fun u ↦ by simpa using hγ u
  rfl

private lemma arrow_pullback_lift_eq {C D : Type*} [Category* C] [Category* D]
    {W₁ : MorphismProperty C}
    [∀ x : C, HasLimitsOfShape (HomotopicalAlgebra.MatchingCategory W₁ x) D] [HasPullbacks D]
    {Y : C ⥤ D} {x : C} {G₁ G₂ : HomotopicalAlgebra.MatchingCategory W₁ x ⥤ D} (hG : G₁ = G₂)
    {W₁' W₂' : D} (hW : W₁' = W₂') {α₁ : G₁ ⟶ HomotopicalAlgebra.matchingDiagram W₁ Y x}
    {α₂ : G₂ ⟶ HomotopicalAlgebra.matchingDiagram W₁ Y x}
    (hα : ∀ v, eqToHom (congrArg (fun H ↦ H.obj v) hG).symm ≫ α₁.app v = α₂.app v)
    {β₁ : W₁' ⟶ Y.obj x} {β₂ : W₂' ⟶ Y.obj x} (hβ : eqToHom hW.symm ≫ β₁ = β₂)
    {γ₁ : W₁' ⟶ limit G₁} {γ₂ : W₂' ⟶ limit G₂} (hγ : ∀ v, eqToHom hW.symm ≫ (γ₁ ≫ limit.π G₁ v) =
      (γ₂ ≫ limit.π G₂ v) ≫ eqToHom (congrArg (fun H ↦ H.obj v) hG).symm)
    (w₁ : γ₁ ≫ limMap α₁ = β₁ ≫ HomotopicalAlgebra.matchingMap W₁ Y x)
    (w₂ : γ₂ ≫ limMap α₂ = β₂ ≫ HomotopicalAlgebra.matchingMap W₁ Y x) :
    Arrow.mk (pullback.lift γ₁ β₁ w₁) = Arrow.mk (pullback.lift γ₂ β₂ w₂) := by
  subst hG hW; obtain rfl : α₁ = α₂ := by ext v; simpa using hα v
  obtain rfl : β₁ = β₂ := by simpa using hβ
  obtain rfl : γ₁ = γ₂ := limit.hom_ext fun v ↦ by simpa using hγ v
  rfl

@[expose] public section

namespace HomotopicalAlgebra

universe v₁ u₁ v₂ u₂

namespace ReedyStructure

/-! ### Reedy inductive factorization -/
private structure PartialFacCore
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {W₁ W₂ : MorphismProperty C}
    [W₁.IsMultiplicative] [W₂.IsMultiplicative] {α : Type*} [LinearOrder α] [OrderBot α]
    [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {X Y : C ⥤ D} (τ : X ⟶ Y) where
  S : Set α
  lower : IsLowerSet S
  Z_obj {y : C} (hy : r.deg y ∈ S) : D
  Z_map {y₁ y₂ : C} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ S) (hy₂ : r.deg y₂ ∈ S) : Z_obj hy₁ ⟶ Z_obj hy₂
  Z_map_id {y : C} (hy : r.deg y ∈ S) : Z_map (𝟙 y) hy hy = 𝟙 (Z_obj hy)
  Z_map_comp {y₁ y₂ y₃ : C} (φ : y₁ ⟶ y₂) (ψ : y₂ ⟶ y₃)
    (hy₁ : r.deg y₁ ∈ S) (hy₂ : r.deg y₂ ∈ S) (hy₃ : r.deg y₃ ∈ S) :
    Z_map (φ ≫ ψ) hy₁ hy₃ = Z_map φ hy₁ hy₂ ≫ Z_map ψ hy₂ hy₃
  i_app {y : C} (hy : r.deg y ∈ S) : X.obj y ⟶ Z_obj hy
  p_app {y : C} (hy : r.deg y ∈ S) : Z_obj hy ⟶ Y.obj y
  i_nat {y₁ y₂ : C} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ S) (hy₂ : r.deg y₂ ∈ S) :
    X.map φ ≫ i_app hy₂ = i_app hy₁ ≫ Z_map φ hy₁ hy₂
  p_nat {y₁ y₂ : C} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ S) (hy₂ : r.deg y₂ ∈ S) :
    Z_map φ hy₁ hy₂ ≫ p_app hy₂ = p_app hy₁ ≫ Y.map φ
  fac {y : C} (hy : r.deg y ∈ S) : i_app hy ≫ p_app hy = τ.app y
section InductiveFactorization
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
private lemma deg_fac_lt_of_ne_id {r : ReedyStructure W₁ W₂ α} {y₁ y₂ : C} (φ : y₁ ⟶ y₂) {d : α}
    (hy₁ : r.deg y₁ ≤ d) (hy₂ : r.deg y₂ ≤ d) (hid : ¬ MorphismProperty.identities C φ) :
    r.deg (r.mapFactorizationData φ).Z < d := by
  let fac := r.mapFactorizationData φ
  have hle₁ := r.le₁ fac.i fac.hi; have hle₂ := r.le₂ fac.p fac.hp
  refine (hle₁.trans hy₁).lt_or_eq.resolve_right fun heq ↦ hid ?_
  have hi_id := r.identities_of_prop₁_of_eq fac.hi ((le_antisymm hy₁ (heq ▸ hle₁)).trans heq.symm)
  have hp_id := r.identities_of_prop₂_of_eq fac.hp (heq.trans (le_antisymm hy₂ (heq ▸ hle₂)).symm)
  exact fac.fac ▸ (MorphismProperty.identities C).comp_mem _ _ hi_id hp_id

private lemma deg_le_of_mem_insert {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y}
    (P : PartialFacCore r τ) {d : α} (hd_not : d ∉ P.S) {y : C} (hy : r.deg y ∈ insert d P.S) :
    r.deg y ≤ d :=
  (Set.mem_insert_iff.mp hy).elim le_of_eq fun hyS ↦
    le_of_lt (by_contra fun hge ↦ hd_not (P.lower (le_of_not_gt hge) hyS))

@[reducible] private def pfacLatchingDiag {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y}
    (P : PartialFacCore r τ) {x : C}
    (hx : ∀ u : LatchingCategory W₂ x, r.deg u.obj.left ∈ P.S) : LatchingCategory W₂ x ⥤ D where
  obj u := P.Z_obj (hx u); map k := P.Z_map k.hom.left (hx _) (hx _); map_id u := P.Z_map_id (hx u)
  map_comp k₁ k₂ := P.Z_map_comp k₁.hom.left k₂.hom.left (hx _) (hx _) (hx _)

private noncomputable def pfacLatchingObjMap
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y} (P : PartialFacCore r τ) {x : C}
    (hx : ∀ u : LatchingCategory W₂ x, r.deg u.obj.left ∈ P.S) :
    latchingObj W₂ X x ⟶ colimit (pfacLatchingDiag P hx) :=
  colimMap { app := fun u ↦ P.i_app (hx u), naturality := fun _ _ k ↦ P.i_nat k.hom.left _ _ }

@[reassoc (attr := simp)]
private lemma ι_pfacLatchingObjMap [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y} (P : PartialFacCore r τ) {x : C}
    (hx : ∀ u : LatchingCategory W₂ x, r.deg u.obj.left ∈ P.S) (u : LatchingCategory W₂ x) :
    colimit.ι (latchingDiagram W₂ X x) u ≫ pfacLatchingObjMap P hx =
      P.i_app (hx u) ≫ colimit.ι (pfacLatchingDiag P hx) u := ι_colimMap _ u

@[reducible] private def pfacMatchingDiag {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y}
    (P : PartialFacCore r τ) {x : C}
    (hx : ∀ v : MatchingCategory W₁ x, r.deg v.obj.right ∈ P.S) : MatchingCategory W₁ x ⥤ D where
  obj v := P.Z_obj (hx v); map k := P.Z_map k.hom.right (hx _) (hx _); map_id v := P.Z_map_id (hx v)
  map_comp k₁ k₂ := P.Z_map_comp k₁.hom.right k₂.hom.right (hx _) (hx _) (hx _)

private noncomputable def pfacMatchingObjMap [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y} (P : PartialFacCore r τ) {x : C}
    (hx : ∀ v : MatchingCategory W₁ x, r.deg v.obj.right ∈ P.S) :
    limit (pfacMatchingDiag P hx) ⟶ matchingObj W₁ Y x :=
  limMap { app := fun v ↦ P.p_app (hx v), naturality := fun _ _ k ↦ P.p_nat k.hom.right _ _ }

@[reassoc (attr := simp)]
private lemma pfacMatchingObjMap_π [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y} (P : PartialFacCore r τ) {x : C}
    (hx : ∀ v : MatchingCategory W₁ x, r.deg v.obj.right ∈ P.S) (v : MatchingCategory W₁ x) :
    pfacMatchingObjMap P hx ≫ limit.π (matchingDiagram W₁ Y x) v =
      limit.π (pfacMatchingDiag P hx) v ≫ P.p_app (hx v) := limMap_π _ v

private noncomputable def pfacRelLatchingMap
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y}
    (P : PartialFacCore r τ) {x : C} (hx : r.deg x ∈ P.S) :
    pushout (latchingMap W₂ X x)
      (pfacLatchingObjMap P fun u ↦ P.lower (r.latching_deg_lt u).le hx) ⟶ P.Z_obj hx :=
  pushout.desc (P.i_app hx)
    (colimit.desc (pfacLatchingDiag P fun u ↦ P.lower (r.latching_deg_lt u).le hx) ⟨P.Z_obj hx,
      { app := fun u ↦ P.Z_map u.obj.hom _ hx
        naturality := fun _ _ k ↦ by dsimp; rw [Category.comp_id, ← P.Z_map_comp, Over.w k.hom] }⟩)
    (latchingObj_hom_ext _ _ _ fun u ↦ by
      simp only [ι_latchingMap_assoc, ι_pfacLatchingObjMap_assoc, colimit.ι_desc]
      exact P.i_nat u.obj.hom _ hx)

private noncomputable def pfacRelMatchingMap
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y}
    (P : PartialFacCore r τ) {x : C} (hx : r.deg x ∈ P.S) :
    P.Z_obj hx ⟶ pullback (pfacMatchingObjMap P fun v ↦ P.lower (r.matching_deg_lt v).le hx)
      (matchingMap W₁ Y x) :=
  pullback.lift
    (limit.lift (pfacMatchingDiag P fun v ↦ P.lower (r.matching_deg_lt v).le hx) ⟨P.Z_obj hx,
      { app := fun v ↦ P.Z_map v.obj.hom hx _
        naturality := fun _ _ k ↦ by dsimp; rw [Category.id_comp, ← P.Z_map_comp, Under.w k.hom] }⟩)
    (P.p_app hx) (matchingObj_hom_ext _ _ _ fun v ↦ by
      rw [Category.assoc, pfacMatchingObjMap_π, ← Category.assoc, limit.lift_π,
        Category.assoc, matchingMap_π]
      exact P.p_nat v.obj.hom hx _)

private lemma arrow_pfacRelLatchingMap_mk_eq
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y}
    {P₀ Q : PartialFacCore r τ} {x : C} (hx : r.deg x ∈ Q.S)
    (huP : ∀ u : LatchingCategory W₂ x, r.deg u.obj.left ∈ P₀.S)
    (hZ_u : ∀ u, Q.Z_obj (Q.lower (r.latching_deg_lt u).le hx) = P₀.Z_obj (huP u))
    (hZ_m : ∀ (u₁ u₂ : LatchingCategory W₂ x) (k : u₁ ⟶ u₂),
      Q.Z_map k.hom.left (Q.lower (r.latching_deg_lt u₁).le hx)
          (Q.lower (r.latching_deg_lt u₂).le hx) =
        eqToHom (hZ_u u₁) ≫ P₀.Z_map k.hom.left (huP u₁) (huP u₂) ≫ eqToHom (hZ_u u₂).symm)
    (hi_u : ∀ u, Q.i_app (Q.lower (r.latching_deg_lt u).le hx) =
      P₀.i_app (huP u) ≫ eqToHom (hZ_u u).symm)
    {W₀ : D} (hW : Q.Z_obj hx = W₀)
    (u₀ : pushout (latchingMap W₂ X x) (pfacLatchingObjMap P₀ huP) ⟶ W₀)
    (hinl : Q.i_app hx ≫ eqToHom hW = pushout.inl _ _ ≫ u₀)
    (hinr : ∀ u, Q.Z_map u.obj.hom (Q.lower (r.latching_deg_lt u).le hx) hx ≫ eqToHom hW =
      eqToHom (hZ_u u) ≫ colimit.ι (pfacLatchingDiag P₀ huP) u ≫ pushout.inr _ _ ≫ u₀) :
    Arrow.mk (pfacRelLatchingMap Q hx) = Arrow.mk u₀ := by
  have hu₀ : u₀ = pushout.desc (pushout.inl _ _ ≫ u₀) (pushout.inr _ _ ≫ u₀)
      (pushout.condition_assoc u₀) := by apply pushout.hom_ext <;> simp
  have hdiag : pfacLatchingDiag Q (fun u ↦ Q.lower (r.latching_deg_lt u).le hx) =
      pfacLatchingDiag P₀ huP := CategoryTheory.Functor.ext hZ_u fun u₁ u₂ k ↦ hZ_m u₁ u₂ k
  rw [pfacRelLatchingMap, hu₀]; refine arrow_pushout_desc_eq hdiag hW ?_ hinl ?_ _ _
  · intro u; dsimp; rw [hi_u u]; exact comp_eqToHom_cancel (hZ_u u) (congrArg (·.obj u) hdiag)
  · intro u; rw [colimit.ι_desc]; dsimp; simpa [hdiag] using hinr u

private lemma arrow_pfacRelMatchingMap_mk_eq
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y}
    {P₀ Q : PartialFacCore r τ} {x : C} (hx : r.deg x ∈ Q.S)
    (hvP : ∀ v : MatchingCategory W₁ x, r.deg v.obj.right ∈ P₀.S)
    (hZ_v : ∀ v, Q.Z_obj (Q.lower (r.matching_deg_lt v).le hx) = P₀.Z_obj (hvP v))
    (hZ_m : ∀ (v₁ v₂ : MatchingCategory W₁ x) (k : v₁ ⟶ v₂),
      Q.Z_map k.hom.right (Q.lower (r.matching_deg_lt v₁).le hx)
          (Q.lower (r.matching_deg_lt v₂).le hx) =
        eqToHom (hZ_v v₁) ≫ P₀.Z_map k.hom.right (hvP v₁) (hvP v₂) ≫ eqToHom (hZ_v v₂).symm)
    (hp_v : ∀ v, Q.p_app (Q.lower (r.matching_deg_lt v).le hx) =
      eqToHom (hZ_v v) ≫ P₀.p_app (hvP v))
    {W₀ : D} (hW : Q.Z_obj hx = W₀)
    (p₀ : W₀ ⟶ pullback (pfacMatchingObjMap P₀ hvP) (matchingMap W₁ Y x))
    (hsnd : eqToHom hW.symm ≫ Q.p_app hx = p₀ ≫ pullback.snd _ _)
    (hfst : ∀ v, eqToHom hW.symm ≫ Q.Z_map v.obj.hom hx (Q.lower (r.matching_deg_lt v).le hx) =
      (p₀ ≫ pullback.fst _ _ ≫ limit.π (pfacMatchingDiag P₀ hvP) v) ≫ eqToHom (hZ_v v).symm) :
    Arrow.mk (pfacRelMatchingMap Q hx) = Arrow.mk p₀ := by
  have hp₀ : p₀ = pullback.lift (p₀ ≫ pullback.fst _ _) (p₀ ≫ pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, pullback.condition]) := by
    apply pullback.hom_ext <;> simp
  have hdiag : pfacMatchingDiag Q (fun v ↦ Q.lower (r.matching_deg_lt v).le hx) =
      pfacMatchingDiag P₀ hvP := CategoryTheory.Functor.ext hZ_v fun v₁ v₂ k ↦ hZ_m v₁ v₂ k
  rw [pfacRelMatchingMap, hp₀]; refine arrow_pullback_lift_eq hdiag hW ?_ hsnd ?_ _ _
  · intro v; dsimp; rw [hp_v v]; exact eqToHom_comp_cancel (congrArg (·.obj v) hdiag) (hZ_v v)
  · intro v; rw [limit.lift_π]; dsimp; simpa [hdiag] using hfst v

private lemma arrow_pfacRelLatchingMap_eq
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y} {P Q : PartialFacCore r τ}
    (hS : P.S ⊆ Q.S) (hZ_obj : ∀ {y} (hy : r.deg y ∈ P.S), Q.Z_obj (hS hy) = P.Z_obj hy)
    (hZ_map : ∀ {y₁ y₂} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ P.S) (hy₂ : r.deg y₂ ∈ P.S),
      Q.Z_map φ (hS hy₁) (hS hy₂) =
        eqToHom (hZ_obj hy₁) ≫ P.Z_map φ hy₁ hy₂ ≫ eqToHom (hZ_obj hy₂).symm)
    (hi_app : ∀ {y} (hy : r.deg y ∈ P.S), Q.i_app (hS hy) = P.i_app hy ≫ eqToHom (hZ_obj hy).symm)
    {x : C} (hx : r.deg x ∈ P.S) :
    Arrow.mk (pfacRelLatchingMap Q (hS hx)) = Arrow.mk (pfacRelLatchingMap P hx) := by
  let hu (u : LatchingCategory W₂ x) := P.lower (r.latching_deg_lt u).le hx
  refine arrow_pfacRelLatchingMap_mk_eq (hS hx) hu (fun u ↦ hZ_obj (hu u))
    (fun u₁ u₂ k ↦ hZ_map k.hom.left (hu u₁) (hu u₂)) (fun u ↦ hi_app (hu u)) (hZ_obj hx) _ ?_ ?_
  · rw [hi_app hx, pfacRelLatchingMap, pushout.inl_desc]
    exact comp_eqToHom_cancel (hZ_obj hx) (hZ_obj hx)
  · intro u; rw [hZ_map u.obj.hom (hu u) hx, pfacRelLatchingMap, pushout.inr_desc, colimit.ι_desc]
    simp

private lemma arrow_pfacRelMatchingMap_eq
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]
    {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y} {P Q : PartialFacCore r τ}
    (hS : P.S ⊆ Q.S) (hZ_obj : ∀ {y} (hy : r.deg y ∈ P.S), Q.Z_obj (hS hy) = P.Z_obj hy)
    (hZ_map : ∀ {y₁ y₂} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ P.S) (hy₂ : r.deg y₂ ∈ P.S),
      Q.Z_map φ (hS hy₁) (hS hy₂) =
        eqToHom (hZ_obj hy₁) ≫ P.Z_map φ hy₁ hy₂ ≫ eqToHom (hZ_obj hy₂).symm)
    (hp_app : ∀ {y} (hy : r.deg y ∈ P.S), Q.p_app (hS hy) = eqToHom (hZ_obj hy) ≫ P.p_app hy)
    {x : C} (hx : r.deg x ∈ P.S) :
    Arrow.mk (pfacRelMatchingMap Q (hS hx)) = Arrow.mk (pfacRelMatchingMap P hx) := by
  let hv (v : MatchingCategory W₁ x) := P.lower (r.matching_deg_lt v).le hx
  refine arrow_pfacRelMatchingMap_mk_eq (hS hx) hv (fun v ↦ hZ_obj (hv v))
    (fun v₁ v₂ k ↦ hZ_map k.hom.right (hv v₁) (hv v₂)) (fun v ↦ hp_app (hv v)) (hZ_obj hx) _ ?_ ?_
  · rw [hp_app hx, pfacRelMatchingMap, pullback.lift_snd]
    exact eqToHom_comp_cancel (hZ_obj hx) (hZ_obj hx)
  · intro v; rw [hZ_map v.obj.hom hx (hv v), pfacRelMatchingMap, pullback.lift_fst_assoc]
    rw [limit.lift_π]; simp
section AllColimitsLimits
variable [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
  [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]
private noncomputable def pfacComparisonMap {r : ReedyStructure W₁ W₂ α} {X Y : C ⥤ D} {τ : X ⟶ Y}
    (P : PartialFacCore r τ) {d : α} (hd_min : ∀ b < d, b ∈ P.S) (x : C) (hx : r.deg x = d) :
    pushout (latchingMap W₂ X x)
      (pfacLatchingObjMap P fun u ↦ hd_min _ (hx ▸ r.latching_deg_lt u)) ⟶
    pullback (pfacMatchingObjMap P fun v ↦ hd_min _ (hx ▸ r.matching_deg_lt v))
      (matchingMap W₁ Y x) := by
  let hu (u : LatchingCategory W₂ x) := hd_min _ (hx ▸ r.latching_deg_lt u)
  let hv (v : MatchingCategory W₁ x) := hd_min _ (hx ▸ r.matching_deg_lt v)
  let xToMZ : X.obj x ⟶ limit (pfacMatchingDiag P hv) :=
    limit.lift (pfacMatchingDiag P hv) ⟨X.obj x,
      { app := fun v ↦ X.map v.obj.hom ≫ P.i_app (hv v)
        naturality := fun _ _ k ↦ by
          dsimp; rw [Category.id_comp, Category.assoc, ← P.i_nat, ← X.map_comp_assoc,
            Under.w k.hom] }⟩
  let lzToY : colimit (pfacLatchingDiag P hu) ⟶ Y.obj x :=
    colimit.desc (pfacLatchingDiag P hu) ⟨Y.obj x,
      { app := fun u ↦ P.p_app (hu u) ≫ Y.map u.obj.hom
        naturality := fun _ _ k ↦ by
          dsimp; rw [Category.comp_id, ← Category.assoc, P.p_nat, Category.assoc, ← Y.map_comp,
            Over.w k.hom] }⟩
  let lzToMZ : colimit (pfacLatchingDiag P hu) ⟶ limit (pfacMatchingDiag P hv) :=
    colimit.desc (pfacLatchingDiag P hu) ⟨limit (pfacMatchingDiag P hv),
      { app := fun u ↦ limit.lift (pfacMatchingDiag P hv) ⟨P.Z_obj (hu u),
          { app := fun v ↦ P.Z_map (u.obj.hom ≫ v.obj.hom) (hu u) (hv v)
            naturality := fun _ _ k ↦ by
              dsimp; rw [Category.id_comp, ← P.Z_map_comp, Category.assoc, Under.w k.hom] }⟩
        naturality := fun _ _ k ↦ limit.hom_ext fun v ↦ by
          dsimp; rw [Category.comp_id, Category.assoc, limit.lift_π, limit.lift_π, ← P.Z_map_comp,
            ← Category.assoc, Over.w k.hom] }⟩
  refine pushout.desc
    (pullback.lift xToMZ (τ.app x) (matchingObj_hom_ext _ _ _ fun v ↦ by
      simp only [Category.assoc, pfacMatchingObjMap_π, matchingMap_π, xToMZ, limit.lift_π_assoc]
      rw [P.fac, τ.naturality]))
    (pullback.lift lzToMZ lzToY (colimit.hom_ext fun u ↦ matchingObj_hom_ext _ _ _ fun v ↦ by
      simp only [Category.assoc, pfacMatchingObjMap_π, matchingMap_π, lzToMZ, lzToY,
        colimit.ι_desc_assoc, limit.lift_π_assoc]
      rw [P.p_nat, Y.map_comp]))
    (latchingObj_hom_ext _ _ _ fun u ↦ pullback.hom_ext
      (limit.hom_ext fun v ↦ by
        simp only [Category.assoc]
        rw [ι_latchingMap_assoc, pullback.lift_fst_assoc, ι_pfacLatchingObjMap_assoc,
          pullback.lift_fst_assoc]
        dsimp only [xToMZ, lzToMZ]; rw [limit.lift_π, colimit.ι_desc_assoc, limit.lift_π]
        dsimp; rw [← X.map_comp_assoc, P.i_nat])
      (by
        simp only [Category.assoc, pullback.lift_snd, ι_latchingMap_assoc,
          ι_pfacLatchingObjMap_assoc, lzToY, colimit.ι_desc]
        rw [τ.naturality, ← Category.assoc, P.fac]))

private structure PartialReedyFac (r : ReedyStructure W₁ W₂ α)
    (L R : MorphismProperty D) {X Y : C ⥤ D} (τ : X ⟶ Y) extends PartialFacCore r τ where
  hi {y : C} (hy : r.deg y ∈ S) : L (pfacRelLatchingMap toPartialFacCore hy)
  hp {y : C} (hy : r.deg y ∈ S) : R (pfacRelMatchingMap toPartialFacCore hy)

private local instance instPreorderPartialReedyFac (r : ReedyStructure W₁ W₂ α)
    (L R : MorphismProperty D) {X Y : C ⥤ D} {τ : X ⟶ Y} : Preorder (PartialReedyFac r L R τ) where
  le P Q := ∃ (hS : P.S ⊆ Q.S) (hZ : ∀ {y} (hy : r.deg y ∈ P.S), Q.Z_obj (hS hy) = P.Z_obj hy),
    (∀ {y₁ y₂} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ P.S) (hy₂ : r.deg y₂ ∈ P.S),
      Q.Z_map φ (hS hy₁) (hS hy₂) =
        eqToHom (hZ hy₁) ≫ P.Z_map φ hy₁ hy₂ ≫ eqToHom (hZ hy₂).symm) ∧
    (∀ {y} (hy : r.deg y ∈ P.S), Q.i_app (hS hy) = P.i_app hy ≫ eqToHom (hZ hy).symm) ∧
    (∀ {y} (hy : r.deg y ∈ P.S), Q.p_app (hS hy) = eqToHom (hZ hy) ≫ P.p_app hy)
  le_refl _ := ⟨Set.Subset.rfl, fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  le_trans _ _ _ := fun ⟨hS₁, hZ₁, hM₁, hi₁, hp₁⟩ ⟨hS₂, hZ₂, hM₂, hi₂, hp₂⟩ ↦
    ⟨hS₁.trans hS₂, fun hy ↦ (hZ₂ (hS₁ hy)).trans (hZ₁ hy),
      fun φ hy₁ hy₂ ↦ by rw [hM₂ φ (hS₁ hy₁) (hS₁ hy₂), hM₁ φ hy₁ hy₂]; simp,
      fun hy ↦ by rw [hi₂ (hS₁ hy), hi₁ hy]; simp, fun hy ↦ by rw [hp₂ (hS₁ hy), hp₁ hy]; simp⟩
section ChainBound
variable {r : ReedyStructure W₁ W₂ α} {L R : MorphismProperty D} {X Y : C ⥤ D} {τ : X ⟶ Y}
private lemma pfac_le_S {P Q : PartialReedyFac r L R τ} (h : P ≤ Q) : P.S ⊆ Q.S := h.1

private lemma pfac_le_Z {P Q : PartialReedyFac r L R τ} (h : P ≤ Q) {y : C} (hy : r.deg y ∈ P.S) :
    Q.Z_obj (pfac_le_S h hy) = P.Z_obj hy := h.2.choose hy

private lemma pfac_le_map {P Q : PartialReedyFac r L R τ} (h : P ≤ Q) {y₁ y₂ : C} (φ : y₁ ⟶ y₂)
    (hy₁ : r.deg y₁ ∈ P.S) (hy₂ : r.deg y₂ ∈ P.S) :
    Q.Z_map φ (pfac_le_S h hy₁) (pfac_le_S h hy₂) =
      eqToHom (pfac_le_Z h hy₁) ≫ P.Z_map φ hy₁ hy₂ ≫ eqToHom (pfac_le_Z h hy₂).symm :=
  h.2.choose_spec.1 φ hy₁ hy₂

private lemma pfac_le_i {P Q : PartialReedyFac r L R τ} (h : P ≤ Q) {y : C} (hy : r.deg y ∈ P.S) :
    Q.i_app (pfac_le_S h hy) = P.i_app hy ≫ eqToHom (pfac_le_Z h hy).symm := h.2.choose_spec.2.1 hy

private lemma pfac_le_p {P Q : PartialReedyFac r L R τ} (h : P ≤ Q) {y : C} (hy : r.deg y ∈ P.S) :
    Q.p_app (pfac_le_S h hy) = eqToHom (pfac_le_Z h hy) ≫ P.p_app hy := h.2.choose_spec.2.2 hy

private noncomputable def chainPick {c : Set (PartialReedyFac r L R τ)} {y : C}
    (hy : r.deg y ∈ ⋃ P ∈ c, P.S) : PartialReedyFac r L R τ := (Set.mem_iUnion₂.mp hy).choose

private lemma chainPick_mem {c : Set (PartialReedyFac r L R τ)} {y : C}
    (hy : r.deg y ∈ ⋃ P ∈ c, P.S) : chainPick hy ∈ c := (Set.mem_iUnion₂.mp hy).choose_spec.choose

private lemma chainPick_deg {c : Set (PartialReedyFac r L R τ)} {y : C}
    (hy : r.deg y ∈ ⋃ P ∈ c, P.S) : r.deg y ∈ (chainPick hy).S :=
  (Set.mem_iUnion₂.mp hy).choose_spec.choose_spec

private noncomputable def chainZMap {c : Set (PartialReedyFac r L R τ)} (hc : IsChain (· ≤ ·) c)
    {y₁ y₂ : C} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ ⋃ P ∈ c, P.S) (hy₂ : r.deg y₂ ∈ ⋃ P ∈ c, P.S) :
    (chainPick hy₁).Z_obj (chainPick_deg hy₁) ⟶ (chainPick hy₂).Z_obj (chainPick_deg hy₂) := by
  classical
  exact if h : chainPick hy₁ ≤ chainPick hy₂ then
      eqToHom (pfac_le_Z h (chainPick_deg hy₁)).symm ≫
        (chainPick hy₂).Z_map φ (pfac_le_S h (chainPick_deg hy₁)) (chainPick_deg hy₂)
    else
      let h21 := (hc.total (chainPick_mem hy₁) (chainPick_mem hy₂)).resolve_left h
      (chainPick hy₁).Z_map φ (chainPick_deg hy₁) (pfac_le_S h21 (chainPick_deg hy₂)) ≫
        eqToHom (pfac_le_Z h21 (chainPick_deg hy₂))

private lemma chainZMap_eq {c : Set (PartialReedyFac r L R τ)} (hc : IsChain (· ≤ ·) c)
    {z₁ z₂ : C} (φ : z₁ ⟶ z₂) (hz₁ : r.deg z₁ ∈ ⋃ P ∈ c, P.S) (hz₂ : r.deg z₂ ∈ ⋃ P ∈ c, P.S)
    {Q : PartialReedyFac r L R τ} (hQ₁ : chainPick hz₁ ≤ Q) (hQ₂ : chainPick hz₂ ≤ Q) :
    chainZMap hc φ hz₁ hz₂ = eqToHom (pfac_le_Z hQ₁ (chainPick_deg hz₁)).symm ≫
      Q.Z_map φ (pfac_le_S hQ₁ (chainPick_deg hz₁)) (pfac_le_S hQ₂ (chainPick_deg hz₂)) ≫
      eqToHom (pfac_le_Z hQ₂ (chainPick_deg hz₂)) := by
  classical
  dsimp only [chainZMap]; split_ifs with h12
  · rw [pfac_le_map hQ₂ φ (pfac_le_S h12 (chainPick_deg hz₁)) (chainPick_deg hz₂)]; simp
  · let h21 := (hc.total (chainPick_mem hz₁) (chainPick_mem hz₂)).resolve_left h12
    rw [pfac_le_map hQ₁ φ (chainPick_deg hz₁) (pfac_le_S h21 (chainPick_deg hz₂))]; simp

private lemma chain_exists_upper₂ {c : Set (PartialReedyFac r L R τ)} (hc : IsChain (· ≤ ·) c)
    {P₁ P₂ : PartialReedyFac r L R τ} (h₁ : P₁ ∈ c) (h₂ : P₂ ∈ c) : ∃ Q ∈ c, P₁ ≤ Q ∧ P₂ ≤ Q :=
  (hc.total h₁ h₂).elim (fun h ↦ ⟨P₂, h₂, h, le_rfl⟩) fun h ↦ ⟨P₁, h₁, le_rfl, h⟩

@[reducible] private noncomputable def chainBoundCore (c : Set (PartialReedyFac r L R τ))
    (hc : IsChain (· ≤ ·) c) : PartialFacCore r τ where
  S := ⋃ P ∈ c, P.S; lower := isLowerSet_iUnion₂ fun P _ ↦ P.lower
  Z_obj hy := (chainPick hy).Z_obj (chainPick_deg hy); Z_map φ hy₁ hy₂ := chainZMap hc φ hy₁ hy₂
  Z_map_id hy := by rw [chainZMap_eq hc _ hy hy le_rfl le_rfl, (chainPick hy).Z_map_id]; simp
  Z_map_comp φ ψ hy₁ hy₂ hy₃ := by
    obtain ⟨Q₁₂, hQ₁₂c, h₁, h₂⟩ := chain_exists_upper₂ hc (chainPick_mem hy₁) (chainPick_mem hy₂)
    obtain ⟨Q, _, h₁₂, h₃⟩ := chain_exists_upper₂ hc hQ₁₂c (chainPick_mem hy₃)
    have hQ₁ := h₁.trans h₁₂; have hQ₂ := h₂.trans h₁₂
    rw [chainZMap_eq hc (φ ≫ ψ) hy₁ hy₃ hQ₁ h₃, chainZMap_eq hc φ hy₁ hy₂ hQ₁ hQ₂,
      chainZMap_eq hc ψ hy₂ hy₃ hQ₂ h₃,
      Q.Z_map_comp φ ψ (pfac_le_S hQ₁ (chainPick_deg hy₁)) (pfac_le_S hQ₂ (chainPick_deg hy₂)) _]
    simp
  i_app hy := (chainPick hy).i_app (chainPick_deg hy)
  p_app hy := (chainPick hy).p_app (chainPick_deg hy)
  i_nat φ hy₁ hy₂ := by
    obtain ⟨Q, _, hQ₁, hQ₂⟩ := chain_exists_upper₂ hc (chainPick_mem hy₁) (chainPick_mem hy₂)
    have hi₁ : (chainPick hy₁).i_app (chainPick_deg hy₁) =
        Q.i_app (pfac_le_S hQ₁ (chainPick_deg hy₁)) ≫ eqToHom (pfac_le_Z hQ₁ (chainPick_deg hy₁)) :=
      by rw [pfac_le_i hQ₁ (chainPick_deg hy₁)]; simp
    have hi₂ : (chainPick hy₂).i_app (chainPick_deg hy₂) =
        Q.i_app (pfac_le_S hQ₂ (chainPick_deg hy₂)) ≫ eqToHom (pfac_le_Z hQ₂ (chainPick_deg hy₂)) :=
      by rw [pfac_le_i hQ₂ (chainPick_deg hy₂)]; simp
    rw [hi₁, hi₂, chainZMap_eq hc φ hy₁ hy₂ hQ₁ hQ₂, ← Category.assoc,
      Q.i_nat φ (pfac_le_S hQ₁ (chainPick_deg hy₁)) (pfac_le_S hQ₂ (chainPick_deg hy₂))]; simp
  p_nat φ hy₁ hy₂ := by
    obtain ⟨Q, _, hQ₁, hQ₂⟩ := chain_exists_upper₂ hc (chainPick_mem hy₁) (chainPick_mem hy₂)
    have hp₁ : (chainPick hy₁).p_app (chainPick_deg hy₁) =
        eqToHom (pfac_le_Z hQ₁ (chainPick_deg hy₁)).symm ≫
          Q.p_app (pfac_le_S hQ₁ (chainPick_deg hy₁)) := by
      rw [pfac_le_p hQ₁ (chainPick_deg hy₁)]; simp
    have hp₂ : (chainPick hy₂).p_app (chainPick_deg hy₂) =
        eqToHom (pfac_le_Z hQ₂ (chainPick_deg hy₂)).symm ≫
          Q.p_app (pfac_le_S hQ₂ (chainPick_deg hy₂)) := by
      rw [pfac_le_p hQ₂ (chainPick_deg hy₂)]; simp
    rw [hp₁, hp₂, chainZMap_eq hc φ hy₁ hy₂ hQ₁ hQ₂]; simp [Q.p_nat]
  fac hy := (chainPick hy).fac (chainPick_deg hy)

private lemma chainBoundCore_compat {c : Set (PartialReedyFac r L R τ)} (hc : IsChain (· ≤ ·) c)
    {P : PartialReedyFac r L R τ} (hPc : P ∈ c) :
    ∃ (hS : P.S ⊆ (chainBoundCore c hc).S)
      (hZ : ∀ {y} (hy : r.deg y ∈ P.S), (chainBoundCore c hc).Z_obj (hS hy) = P.Z_obj hy),
      (∀ {y₁ y₂} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ P.S) (hy₂ : r.deg y₂ ∈ P.S),
        (chainBoundCore c hc).Z_map φ (hS hy₁) (hS hy₂) =
          eqToHom (hZ hy₁) ≫ P.Z_map φ hy₁ hy₂ ≫ eqToHom (hZ hy₂).symm) ∧
      (∀ {y} (hy : r.deg y ∈ P.S),
        (chainBoundCore c hc).i_app (hS hy) = P.i_app hy ≫ eqToHom (hZ hy).symm) ∧
      (∀ {y} (hy : r.deg y ∈ P.S),
        (chainBoundCore c hc).p_app (hS hy) = eqToHom (hZ hy) ≫ P.p_app hy) := by
  let hS : P.S ⊆ ⋃ Q ∈ c, Q.S := Set.subset_biUnion_of_mem (u := fun Q ↦ Q.S) hPc
  have hZ : ∀ {y} (hy : r.deg y ∈ P.S), (chainPick (hS hy)).Z_obj (chainPick_deg (hS hy)) =
      P.Z_obj hy := fun hy ↦ (hc.total hPc (chainPick_mem (hS hy))).elim
    (fun hPQ ↦ pfac_le_Z hPQ hy) fun hQP ↦ (pfac_le_Z hQP (chainPick_deg (hS hy))).symm
  refine ⟨hS, hZ, fun φ hy₁ hy₂ ↦ ?_, fun hy ↦ ?_, fun hy ↦ ?_⟩
  · dsimp only [chainBoundCore]
    obtain ⟨Q₁, hQ₁c, hPQ₁, h₁⟩ := chain_exists_upper₂ hc hPc (chainPick_mem (hS hy₁))
    obtain ⟨Q, _, hQ₁Q, h₂⟩ := chain_exists_upper₂ hc hQ₁c (chainPick_mem (hS hy₂))
    have hPQ := hPQ₁.trans hQ₁Q
    have hmap : P.Z_map φ hy₁ hy₂ = eqToHom (pfac_le_Z hPQ hy₁).symm ≫
        Q.Z_map φ (pfac_le_S hPQ hy₁) (pfac_le_S hPQ hy₂) ≫ eqToHom (pfac_le_Z hPQ hy₂) := by
      rw [pfac_le_map hPQ φ hy₁ hy₂]; simp
    rw [chainZMap_eq hc φ (hS hy₁) (hS hy₂) (h₁.trans hQ₁Q) h₂, hmap]
    have e₁ : pfac_le_S (h₁.trans hQ₁Q) (chainPick_deg (hS hy₁)) = pfac_le_S hPQ hy₁ := rfl
    have e₂ : pfac_le_S h₂ (chainPick_deg (hS hy₂)) = pfac_le_S hPQ hy₂ := rfl; rw [e₁, e₂]; simp
  · dsimp only [chainBoundCore]; rcases hc.total hPc (chainPick_mem (hS hy)) with hPQ | hQP
    · rw [← pfac_le_i hPQ hy]
    · have hi := pfac_le_i hQP (chainPick_deg (hS hy))
      have heq : pfac_le_S hQP (chainPick_deg (hS hy)) = hy := rfl
      conv_rhs => rw [← heq]; rw [hi]; simp
  · dsimp only [chainBoundCore]; rcases hc.total hPc (chainPick_mem (hS hy)) with hPQ | hQP
    · rw [← pfac_le_p hPQ hy]
    · have hp := pfac_le_p hQP (chainPick_deg (hS hy))
      have heq : pfac_le_S hQP (chainPick_deg (hS hy)) = hy := rfl
      conv_rhs => rw [← heq]; rw [hp]; simp

private noncomputable def chainBoundFac (c : Set (PartialReedyFac r L R τ))
    (hc : IsChain (· ≤ ·) c) : PartialReedyFac r L R τ where
  toPartialFacCore := chainBoundCore c hc
  hi hy := by
    obtain ⟨hS, hZ, hM, hi_eq, _⟩ := chainBoundCore_compat hc (chainPick_mem hy)
    exact (mem_iff_of_arrow_mk_eq L (arrow_pfacRelLatchingMap_eq hS hZ hM hi_eq _)).mpr
      ((chainPick hy).hi (chainPick_deg hy))
  hp hy := by
    obtain ⟨hS, hZ, hM, _, hp_eq⟩ := chainBoundCore_compat hc (chainPick_mem hy)
    exact (mem_iff_of_arrow_mk_eq R (arrow_pfacRelMatchingMap_eq hS hZ hM hp_eq _)).mpr
      ((chainPick hy).hp (chainPick_deg hy))
end ChainBound
section ExtendStep
variable {r : ReedyStructure W₁ W₂ α} (L R : MorphismProperty D) [L.HasFactorization R]
  {X Y : C ⥤ D} {τ : X ⟶ Y}
private noncomputable def extFacAt (P : PartialFacCore r τ) {d : α}
    (hd_min : ∀ b < d, b ∈ P.S) (x : C) (hx : r.deg x = d) :=
  MorphismProperty.factorizationData L R (pfacComparisonMap P hd_min x hx)

private noncomputable def extZObj (P : PartialFacCore r τ) {d : α}
    (hd_min : ∀ b < d, b ∈ P.S) {y : C} (hy : r.deg y ∈ insert d P.S) : D := by
  classical
  exact if hyS : r.deg y ∈ P.S then P.Z_obj hyS
    else (extFacAt L R P hd_min y ((Set.mem_insert_iff.mp hy).resolve_right hyS)).Z

private lemma extZObj_of_mem (P : PartialFacCore r τ) {d : α}
    (hd_min : ∀ b < d, b ∈ P.S) {y : C} (hy : r.deg y ∈ insert d P.S) (hyS : r.deg y ∈ P.S) :
    extZObj L R P hd_min hy = P.Z_obj hyS := by
  classical
  dsimp only [extZObj]; exact dite_pos_aux hyS

private lemma extZObj_of_eq (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) {y : C} (hy : r.deg y ∈ insert d P.S)
    (hyd : r.deg y = d) : extZObj L R P hd_min hy = (extFacAt L R P hd_min y hyd).Z := by
  classical
  dsimp only [extZObj]; exact dite_neg_aux (hyd ▸ hd_not)

private noncomputable def extMap₁ (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) {y₁ z : C} (e : y₁ ⟶ z) (he : W₁ e)
    (hy₁ : r.deg y₁ ∈ insert d P.S) (hz : r.deg z ∈ P.S) :
    extZObj L R P hd_min hy₁ ⟶ P.Z_obj hz := by
  classical
  exact if hy₁S : r.deg y₁ ∈ P.S then
      eqToHom (extZObj_of_mem L R P hd_min hy₁ hy₁S) ≫ P.Z_map e hy₁S hz
    else
      let hyd := (Set.mem_insert_iff.mp hy₁).resolve_right hy₁S
      have he_nid : ¬ MorphismProperty.identities C e := fun hid ↦ by
        obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₁S hz
      eqToHom (extZObj_of_eq L R P hd_not hd_min hy₁ hyd) ≫
        (extFacAt L R P hd_min y₁ hyd).p ≫ pullback.fst _ _ ≫
        limit.π (pfacMatchingDiag P fun v ↦ hd_min _ (hyd ▸ r.matching_deg_lt v))
          ⟨Under.mk e, he, he_nid⟩

private noncomputable def extMap₂ (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) {z y₂ : C} (m : z ⟶ y₂) (hm : W₂ m)
    (hz : r.deg z ∈ P.S) (hy₂ : r.deg y₂ ∈ insert d P.S) :
    P.Z_obj hz ⟶ extZObj L R P hd_min hy₂ := by
  classical
  exact if hy₂S : r.deg y₂ ∈ P.S then
      P.Z_map m hz hy₂S ≫ eqToHom (extZObj_of_mem L R P hd_min hy₂ hy₂S).symm
    else
      let hyd := (Set.mem_insert_iff.mp hy₂).resolve_right hy₂S
      have hm_nid : ¬ MorphismProperty.identities C m := fun hid ↦ by
        obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₂S hz
      colimit.ι (pfacLatchingDiag P fun u ↦ hd_min _ (hyd ▸ r.latching_deg_lt u))
          ⟨Over.mk m, hm, hm_nid⟩ ≫
        pushout.inr _ _ ≫ (extFacAt L R P hd_min y₂ hyd).i ≫
        eqToHom (extZObj_of_eq L R P hd_not hd_min hy₂ hyd).symm

private lemma extMap₁_comp (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) {y₁ z z' : C} (e : y₁ ⟶ z) (k : z ⟶ z')
    (he : W₁ e) (hk : W₁ k) (hy₁ : r.deg y₁ ∈ insert d P.S) (hz : r.deg z ∈ P.S)
    (hz' : r.deg z' ∈ P.S) : extMap₁ L R P hd_not hd_min (e ≫ k) (W₁.comp_mem _ _ he hk) hy₁ hz' =
      extMap₁ L R P hd_not hd_min e he hy₁ hz ≫ P.Z_map k hz hz' := by
  classical
  dsimp only [extMap₁]; split_ifs with hy₁S
  · rw [Category.assoc, ← P.Z_map_comp]
  · set hyd := (Set.mem_insert_iff.mp hy₁).resolve_right hy₁S
    have he_nid : ¬ MorphismProperty.identities C e := fun hid ↦ by
      obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₁S hz
    have hek_nid : ¬ MorphismProperty.identities C (e ≫ k) := fun hid ↦ by
      obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₁S hz'
    let v₁ : MatchingCategory W₁ y₁ := ⟨Under.mk e, he, he_nid⟩
    let v₂ : MatchingCategory W₁ y₁ := ⟨Under.mk (e ≫ k), W₁.comp_mem _ _ he hk, hek_nid⟩
    have hw := limit.w (pfacMatchingDiag P fun v ↦ hd_min _ (hyd ▸ r.matching_deg_lt v))
      (ObjectProperty.homMk (Under.homMk k rfl) : v₁ ⟶ v₂)
    dsimp at hw; simp only [Category.assoc]; rw [← hw]; rfl

private lemma extMap₂_comp (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) {z' z y₂ : C} (k : z' ⟶ z) (m : z ⟶ y₂)
    (hk : W₂ k) (hm : W₂ m) (hz' : r.deg z' ∈ P.S) (hz : r.deg z ∈ P.S)
    (hy₂ : r.deg y₂ ∈ insert d P.S) :
    extMap₂ L R P hd_not hd_min (k ≫ m) (W₂.comp_mem _ _ hk hm) hz' hy₂ =
      P.Z_map k hz' hz ≫ extMap₂ L R P hd_not hd_min m hm hz hy₂ := by
  classical
  dsimp only [extMap₂]; split_ifs with hy₂S
  · rw [← Category.assoc, ← P.Z_map_comp]
  · set hyd := (Set.mem_insert_iff.mp hy₂).resolve_right hy₂S
    have hm_nid : ¬ MorphismProperty.identities C m := fun hid ↦ by
      obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₂S hz
    have hkm_nid : ¬ MorphismProperty.identities C (k ≫ m) := fun hid ↦ by
      obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₂S hz'
    let u₁ : LatchingCategory W₂ y₂ := ⟨Over.mk (k ≫ m), W₂.comp_mem _ _ hk hm, hkm_nid⟩
    let u₂ : LatchingCategory W₂ y₂ := ⟨Over.mk m, hm, hm_nid⟩
    exact (colimit.w_assoc (pfacLatchingDiag P fun u ↦ hd_min _ (hyd ▸ r.latching_deg_lt u))
      (ObjectProperty.homMk (Over.homMk k rfl) : u₁ ⟶ u₂) _).symm

private lemma extMap₂_extMap₁ (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) {z₁ y z₂ : C} (m : z₁ ⟶ y) (e : y ⟶ z₂)
    (hm : W₂ m) (he : W₁ e) (hz₁ : r.deg z₁ ∈ P.S) (hy : r.deg y ∈ insert d P.S)
    (hz₂ : r.deg z₂ ∈ P.S) : extMap₂ L R P hd_not hd_min m hm hz₁ hy ≫
      extMap₁ L R P hd_not hd_min e he hy hz₂ = P.Z_map (m ≫ e) hz₁ hz₂ := by
  classical
  dsimp only [extMap₁, extMap₂]; split_ifs with hyS
  · simp [← P.Z_map_comp]
  · set hyd := (Set.mem_insert_iff.mp hy).resolve_right hyS
    have hm_nid : ¬ MorphismProperty.identities C m := fun hid ↦ by
      obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hyS hz₁
    have he_nid : ¬ MorphismProperty.identities C e := fun hid ↦ by
      obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hyS hz₂
    let u : LatchingCategory W₂ y := ⟨Over.mk m, hm, hm_nid⟩
    let v : MatchingCategory W₁ y := ⟨Under.mk e, he, he_nid⟩
    have h := congrArg (fun k ↦ colimit.ι _ u ≫ pushout.inr _ _ ≫ k ≫ pullback.fst _ _ ≫
      limit.π _ v) (extFacAt L R P hd_min y hyd).fac
    dsimp only [pfacComparisonMap] at h; rw [pushout.inr_desc_assoc, pullback.lift_fst_assoc,
      colimit.ι_desc_assoc, limit.lift_π] at h; simpa [u, v, Category.assoc] using h

private noncomputable def extZMap (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) {y₁ y₂ : C} (φ : y₁ ⟶ y₂)
    (hy₁ : r.deg y₁ ∈ insert d P.S) (hy₂ : r.deg y₂ ∈ insert d P.S) :
    extZObj L R P hd_min hy₁ ⟶ extZObj L R P hd_min hy₂ := by
  classical
  exact if hid : MorphismProperty.identities C φ then
      eqToHom (by obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; rfl)
    else
      let fac := r.mapFactorizationData φ
      have hw : r.deg fac.Z ∈ P.S := hd_min _ (deg_fac_lt_of_ne_id φ
        (deg_le_of_mem_insert P hd_not hy₁) (deg_le_of_mem_insert P hd_not hy₂) hid)
      extMap₁ L R P hd_not hd_min fac.i fac.hi hy₁ hw ≫
        extMap₂ L R P hd_not hd_min fac.p fac.hp hw hy₂

private lemma extZMap_of_fac (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) {y₁ w y₂ : C} (e : y₁ ⟶ w) (m : w ⟶ y₂)
    (he : W₁ e) (hm : W₂ m) (hw : r.deg w ∈ P.S) (hy₁ : r.deg y₁ ∈ insert d P.S)
    (hy₂ : r.deg y₂ ∈ insert d P.S) : extZMap L R P hd_not hd_min (e ≫ m) hy₁ hy₂ =
      extMap₁ L R P hd_not hd_min e he hy₁ hw ≫ extMap₂ L R P hd_not hd_min m hm hw hy₂ := by
  classical
  dsimp only [extZMap]; split_ifs with hid
  · obtain ⟨h12, hφ⟩ := eq_of_identities_hom hid; subst h12
    have h_end : e ≫ m = 𝟙 y₁ := by simpa using hφ
    have he_id : MorphismProperty.identities C e := by
      have hle2 : r.deg y₁ ≤ r.deg w := by
        have := r.degHom_eq ⟨w, e, m, h_end, he, hm⟩
        rw [r.degHom_of_prop₂ (h_end.symm ▸ W₂.id_mem y₁)] at this; exact this.le
      exact r.identities_of_prop₁_of_eq he (le_antisymm hle2 (r.le₁ e he))
    obtain ⟨rfl, rfl⟩ := eq_of_identities_hom he_id; obtain rfl : m = 𝟙 y₁ := by simpa using h_end
    dsimp only [extMap₁, extMap₂]; rw [dite_pos_aux hw, dite_pos_aux hw]; simp [P.Z_map_id]
  · have hgen : ∀ (w₁ w₂ : C) (e₁ : y₁ ⟶ w₁) (e₂ : y₁ ⟶ w₂) (m₁ : w₁ ⟶ y₂) (m₂ : w₂ ⟶ y₂)
        (he₁ : W₁ e₁) (he₂ : W₁ e₂) (hm₁ : W₂ m₁) (hm₂ : W₂ m₂) (hw₁ : r.deg w₁ ∈ P.S)
        (hw₂ : r.deg w₂ ∈ P.S) (hZ : w₁ = w₂) (_ : e₁ = e₂ ≫ eqToHom hZ.symm)
        (_ : m₁ = eqToHom hZ ≫ m₂),
        extMap₁ L R P hd_not hd_min e₁ he₁ hy₁ hw₁ ≫ extMap₂ L R P hd_not hd_min m₁ hm₁ hw₁ hy₂ =
        extMap₁ L R P hd_not hd_min e₂ he₂ hy₁ hw₂ ≫ extMap₂ L R P hd_not hd_min m₂ hm₂ hw₂ hy₂ :=
      by rintro w₁ _ e₁ e₂ m₁ m₂ he₁ he₂ hm₁ hm₂ hw₁ hw₂ rfl he_eq hm_eq
         obtain rfl : e₁ = e₂ := by simpa using he_eq
         obtain rfl : m₁ = m₂ := by simpa using hm_eq
         rfl
    let fac := r.mapFactorizationData (e ≫ m)
    obtain ⟨hZ, hi_eq, hp_eq⟩ := r.unique fac ⟨w, e, m, rfl, he, hm⟩
    exact hgen fac.Z w fac.i e fac.p m fac.hi he fac.hp hm _ hw hZ hi_eq hp_eq

private lemma extZMap_of_mem (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) {y₁ y₂ : C} (φ : y₁ ⟶ y₂)
    (hy₁ : r.deg y₁ ∈ insert d P.S) (hy₂ : r.deg y₂ ∈ insert d P.S)
    (hy₁S : r.deg y₁ ∈ P.S) (hy₂S : r.deg y₂ ∈ P.S) :
    extZMap L R P hd_not hd_min φ hy₁ hy₂ = eqToHom (extZObj_of_mem L R P hd_min hy₁ hy₁S) ≫
      P.Z_map φ hy₁S hy₂S ≫ eqToHom (extZObj_of_mem L R P hd_min hy₂ hy₂S).symm := by
  classical
  let fac := r.mapFactorizationData φ
  have hw : r.deg fac.Z ∈ P.S := P.lower (r.le₁ fac.i fac.hi) hy₁S
  conv_lhs => rw [← fac.fac]
  rw [extZMap_of_fac L R P hd_not hd_min fac.i fac.p fac.hi fac.hp hw hy₁ hy₂]
  dsimp only [extMap₁, extMap₂]; rw [dite_pos_aux hy₁S, dite_pos_aux hy₂S]
  simp only [Category.assoc]; congr 1; rw [← Category.assoc, ← P.Z_map_comp, fac.fac]

@[reducible] private noncomputable def extendFacCore (P : PartialFacCore r τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) : PartialFacCore r τ := by
  classical
  have hle_d {y : C} (hy : r.deg y ∈ insert d P.S) (hy_not : r.deg y ∉ P.S) : r.deg y = d :=
    (Set.mem_insert_iff.mp hy).resolve_right hy_not
  have hzMap_id {y₁ y₂ : C} (φ : y₁ ⟶ y₂) (hid : MorphismProperty.identities C φ)
      (hy₁ : r.deg y₁ ∈ insert d P.S) (hy₂ : r.deg y₂ ∈ insert d P.S) :
      extZMap L R P hd_not hd_min φ hy₁ hy₂ =
        eqToHom (by obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; rfl) := by
    dsimp only [extZMap]; exact dite_pos_aux hid
  let i' {y : C} (hy : r.deg y ∈ insert d P.S) : X.obj y ⟶ extZObj L R P hd_min hy :=
    if hyS : r.deg y ∈ P.S then P.i_app hyS ≫ eqToHom (extZObj_of_mem L R P hd_min hy hyS).symm
    else pushout.inl _ _ ≫ (extFacAt L R P hd_min y (hle_d hy hyS)).i ≫
      eqToHom (extZObj_of_eq L R P hd_not hd_min hy (hle_d hy hyS)).symm
  let p' {y : C} (hy : r.deg y ∈ insert d P.S) : extZObj L R P hd_min hy ⟶ Y.obj y :=
    if hyS : r.deg y ∈ P.S then eqToHom (extZObj_of_mem L R P hd_min hy hyS) ≫ P.p_app hyS
    else eqToHom (extZObj_of_eq L R P hd_not hd_min hy (hle_d hy hyS)) ≫
      (extFacAt L R P hd_min y (hle_d hy hyS)).p ≫ pullback.snd _ _
  have hi_map₁ {y₁ z : C} (e : y₁ ⟶ z) (he : W₁ e) (hy₁ : r.deg y₁ ∈ insert d P.S)
      (hz : r.deg z ∈ P.S) :
      X.map e ≫ P.i_app hz = i' hy₁ ≫ extMap₁ L R P hd_not hd_min e he hy₁ hz := by
    dsimp only [i', extMap₁]; split_ifs with hy₁S
    · simp [P.i_nat e hy₁S hz]
    · set hyd := hle_d hy₁ hy₁S
      have he_nid : ¬ MorphismProperty.identities C e := fun hid ↦ by
        obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₁S hz
      let v : MatchingCategory W₁ y₁ := ⟨Under.mk e, he, he_nid⟩
      have h := congrArg (fun k ↦ pushout.inl _ _ ≫ k ≫ pullback.fst _ _ ≫ limit.π _ v)
        (extFacAt L R P hd_min y₁ hyd).fac
      dsimp only [pfacComparisonMap] at h; rw [pushout.inl_desc_assoc, pullback.lift_fst_assoc,
        limit.lift_π] at h; simpa [v, Category.assoc] using h.symm
  have hmap₂_i {z y₂ : C} (m : z ⟶ y₂) (hm : W₂ m) (hz : r.deg z ∈ P.S)
      (hy₂ : r.deg y₂ ∈ insert d P.S) :
      X.map m ≫ i' hy₂ = P.i_app hz ≫ extMap₂ L R P hd_not hd_min m hm hz hy₂ := by
    dsimp only [i', extMap₂]; split_ifs with hy₂S
    · rw [← Category.assoc, P.i_nat m hz hy₂S, Category.assoc]
    · have hm_nid : ¬ MorphismProperty.identities C m := fun hid ↦ by
        obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₂S hz
      let u : LatchingCategory W₂ y₂ := ⟨Over.mk m, hm, hm_nid⟩
      have h1 : X.map m = colimit.ι (latchingDiagram W₂ X y₂) u ≫ latchingMap W₂ X y₂ :=
        (ι_latchingMap W₂ X y₂ u).symm
      rw [h1, Category.assoc, ← Category.assoc (latchingMap W₂ X y₂), pushout.condition,
        Category.assoc, ι_pfacLatchingObjMap_assoc]
  have hmap₁_p {y₁ z : C} (e : y₁ ⟶ z) (he : W₁ e) (hy₁ : r.deg y₁ ∈ insert d P.S)
      (hz : r.deg z ∈ P.S) :
      extMap₁ L R P hd_not hd_min e he hy₁ hz ≫ P.p_app hz = p' hy₁ ≫ Y.map e := by
    dsimp only [p', extMap₁]; split_ifs with hy₁S
    · rw [Category.assoc, P.p_nat e hy₁S hz, Category.assoc]
    · have he_nid : ¬ MorphismProperty.identities C e := fun hid ↦ by
        obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₁S hz
      let v : MatchingCategory W₁ y₁ := ⟨Under.mk e, he, he_nid⟩
      have h1 : Y.map e = matchingMap W₁ Y y₁ ≫ limit.π (matchingDiagram W₁ Y y₁) v :=
        (matchingMap_π W₁ Y y₁ v).symm
      rw [h1]; simp only [Category.assoc]; congr 2
      rw [← pfacMatchingObjMap_π P _ v, ← Category.assoc, pullback.condition, Category.assoc]
  have hmap₂_p {z y₂ : C} (m : z ⟶ y₂) (hm : W₂ m) (hz : r.deg z ∈ P.S)
      (hy₂ : r.deg y₂ ∈ insert d P.S) :
      extMap₂ L R P hd_not hd_min m hm hz hy₂ ≫ p' hy₂ = P.p_app hz ≫ Y.map m := by
    dsimp only [p', extMap₂]; split_ifs with hy₂S
    · simp [P.p_nat m hz hy₂S]
    · set hyd := hle_d hy₂ hy₂S
      have hm_nid : ¬ MorphismProperty.identities C m := fun hid ↦ by
        obtain ⟨rfl, _⟩ := eq_of_identities_hom hid; exact hy₂S hz
      let u : LatchingCategory W₂ y₂ := ⟨Over.mk m, hm, hm_nid⟩
      have h := congrArg (fun k ↦ colimit.ι _ u ≫ pushout.inr _ _ ≫ k ≫ pullback.snd _ _)
        (extFacAt L R P hd_min y₂ hyd).fac
      dsimp only [pfacComparisonMap] at h; rw [pushout.inr_desc_assoc, pullback.lift_snd,
        colimit.ι_desc] at h; simpa [u, Category.assoc] using h
  refine
    { S := insert d P.S, lower := isLowerSet_insert_of_lt P.lower hd_min
      Z_obj := extZObj L R P hd_min, Z_map := extZMap L R P hd_not hd_min
      Z_map_id := fun {y} hy ↦ by rw [hzMap_id (𝟙 y) (MorphismProperty.id_mem _ _) hy hy]; simp
      Z_map_comp := fun φ ψ hy₁ hy₂ hy₃ ↦ by
        by_cases hid₁ : MorphismProperty.identities C φ
        · rw [hzMap_id φ hid₁ hy₁ hy₂]; obtain ⟨rfl, rfl⟩ := eq_of_identities_hom hid₁; simp
        · by_cases hid₂ : MorphismProperty.identities C ψ
          · rw [hzMap_id ψ hid₂ hy₂ hy₃]; obtain ⟨rfl, rfl⟩ := eq_of_identities_hom hid₂; simp
          · let fac₁ := r.mapFactorizationData φ; let fac₂ := r.mapFactorizationData ψ
            have hw₁ := hd_min _ (deg_fac_lt_of_ne_id φ (deg_le_of_mem_insert P hd_not hy₁)
              (deg_le_of_mem_insert P hd_not hy₂) hid₁)
            have hw₂ := hd_min _ (deg_fac_lt_of_ne_id ψ (deg_le_of_mem_insert P hd_not hy₂)
              (deg_le_of_mem_insert P hd_not hy₃) hid₂)
            let facM := r.mapFactorizationData (fac₁.p ≫ fac₂.i)
            have hwM : r.deg facM.Z ∈ P.S := P.lower (r.le₁ facM.i facM.hi) hw₁
            have hcomp_eq : φ ≫ ψ = (fac₁.i ≫ facM.i) ≫ (facM.p ≫ fac₂.p) := by
              rw [Category.assoc, ← Category.assoc facM.i, facM.fac, Category.assoc,
                ← Category.assoc fac₁.i, fac₁.fac, fac₂.fac]
            rw [hcomp_eq, extZMap_of_fac L R P hd_not hd_min (fac₁.i ≫ facM.i) (facM.p ≫ fac₂.p)
              (W₁.comp_mem _ _ fac₁.hi facM.hi) (W₂.comp_mem _ _ facM.hp fac₂.hp) hwM hy₁ hy₃]
            conv_rhs => rw [← fac₁.fac, ← fac₂.fac]
            rw [extZMap_of_fac L R P hd_not hd_min fac₁.i fac₁.p fac₁.hi fac₁.hp hw₁ hy₁ hy₂,
              extZMap_of_fac L R P hd_not hd_min fac₂.i fac₂.p fac₂.hi fac₂.hp hw₂ hy₂ hy₃,
              extMap₁_comp L R P hd_not hd_min fac₁.i facM.i fac₁.hi facM.hi hy₁ hw₁ hwM,
              extMap₂_comp L R P hd_not hd_min facM.p fac₂.p facM.hp fac₂.hp hwM hw₂ hy₃]
            simp only [Category.assoc]; congr 1
            have hmid : P.Z_map (fac₁.p ≫ fac₂.i) hw₁ hw₂ =
                P.Z_map facM.i hw₁ hwM ≫ P.Z_map facM.p hwM hw₂ := by
              conv_lhs => rw [← facM.fac]; exact P.Z_map_comp facM.i facM.p hw₁ hwM hw₂
            rw [← Category.assoc (extMap₂ L R P hd_not hd_min fac₁.p fac₁.hp hw₁ hy₂),
              extMap₂_extMap₁ L R P hd_not hd_min fac₁.p fac₂.i fac₁.hp fac₂.hi hw₁ hy₂ hw₂,
              hmid, Category.assoc]
      i_app := i', p_app := p'
      i_nat := fun φ hy₁ hy₂ ↦ by
        by_cases hid : MorphismProperty.identities C φ
        · rw [hzMap_id φ hid hy₁ hy₂]; obtain ⟨rfl, rfl⟩ := eq_of_identities_hom hid; simp
        · let fac := r.mapFactorizationData φ
          have hw := hd_min _ (deg_fac_lt_of_ne_id φ (deg_le_of_mem_insert P hd_not hy₁)
            (deg_le_of_mem_insert P hd_not hy₂) hid)
          conv_rhs => rw [← fac.fac]
          rw [extZMap_of_fac L R P hd_not hd_min fac.i fac.p fac.hi fac.hp hw hy₁ hy₂]
          conv_lhs => rw [← fac.fac]
          rw [X.map_comp, Category.assoc, hmap₂_i fac.p fac.hp hw hy₂,
            ← Category.assoc, hi_map₁ fac.i fac.hi hy₁ hw, Category.assoc]
      p_nat := fun φ hy₁ hy₂ ↦ by
        by_cases hid : MorphismProperty.identities C φ
        · rw [hzMap_id φ hid hy₁ hy₂]; obtain ⟨rfl, rfl⟩ := eq_of_identities_hom hid; simp
        · let fac := r.mapFactorizationData φ
          have hw := hd_min _ (deg_fac_lt_of_ne_id φ (deg_le_of_mem_insert P hd_not hy₁)
            (deg_le_of_mem_insert P hd_not hy₂) hid)
          conv_lhs => rw [← fac.fac]
          rw [extZMap_of_fac L R P hd_not hd_min fac.i fac.p fac.hi fac.hp hw hy₁ hy₂]
          conv_rhs => rw [← fac.fac]
          rw [Y.map_comp, Category.assoc, hmap₂_p fac.p fac.hp hw hy₂,
            ← Category.assoc, hmap₁_p fac.i fac.hi hy₁ hw, Category.assoc]
      fac := fun {y} hy ↦ by
        dsimp only [i', p']; split_ifs with hyS
        · simp [P.fac hyS]
        · set hyd := hle_d hy hyS
          have h := congrArg (fun k ↦ pushout.inl _ _ ≫ k ≫ pullback.snd _ _)
            (extFacAt L R P hd_min y hyd).fac
          dsimp only [pfacComparisonMap] at h
          rw [pushout.inl_desc_assoc, pullback.lift_snd] at h; simpa [Category.assoc] using h }
end ExtendStep
private lemma exists_extendFac (r : ReedyStructure W₁ W₂ α) (L R : MorphismProperty D)
    [L.HasFactorization R] {X Y : C ⥤ D} {τ : X ⟶ Y} (P : PartialReedyFac r L R τ) {d : α}
    (hd_not : d ∉ P.S) (hd_min : ∀ b < d, b ∈ P.S) :
    ∃ Q : PartialReedyFac r L R τ, P ≤ Q ∧ d ∈ Q.S := by
  classical
  let core := extendFacCore L R P.toPartialFacCore hd_not hd_min
  let hS : P.S ⊆ core.S := Set.subset_insert d P.S
  have hZ : ∀ {y} (hy : r.deg y ∈ P.S), core.Z_obj (hS hy) = P.Z_obj hy :=
    fun hy ↦ extZObj_of_mem L R P.toPartialFacCore hd_min (hS hy) hy
  have hM : ∀ {y₁ y₂} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ P.S) (hy₂ : r.deg y₂ ∈ P.S),
      core.Z_map φ (hS hy₁) (hS hy₂) =
        eqToHom (hZ hy₁) ≫ P.Z_map φ hy₁ hy₂ ≫ eqToHom (hZ hy₂).symm :=
    fun φ hy₁ hy₂ ↦ extZMap_of_mem L R P.toPartialFacCore hd_not hd_min φ (hS hy₁) (hS hy₂) hy₁ hy₂
  have hi_eq : ∀ {y} (hy : r.deg y ∈ P.S), core.i_app (hS hy) = P.i_app hy ≫ eqToHom (hZ hy).symm :=
    fun hy ↦ dite_pos_aux hy
  have hp_eq : ∀ {y} (hy : r.deg y ∈ P.S), core.p_app (hS hy) = eqToHom (hZ hy) ≫ P.p_app hy :=
    fun hy ↦ dite_pos_aux hy
  have h_at_d {x : C} (hx : r.deg x ∈ core.S) (hxd : r.deg x = d) :
      L (pfacRelLatchingMap core hx) ∧ R (pfacRelMatchingMap core hx) := by
    have hx_not : r.deg x ∉ P.S := hxd ▸ hd_not
    have h_eq_d : (Set.mem_insert_iff.mp hx).resolve_right hx_not = hxd := Subsingleton.elim _ _
    let huP (u : LatchingCategory W₂ x) := hd_min _ (hxd ▸ r.latching_deg_lt u)
    let huQ (u : LatchingCategory W₂ x) := core.lower (r.latching_deg_lt u).le hx
    let hvP (v : MatchingCategory W₁ x) := hd_min _ (hxd ▸ r.matching_deg_lt v)
    let hvQ (v : MatchingCategory W₁ x) := core.lower (r.matching_deg_lt v).le hx
    have harrL : Arrow.mk (pfacRelLatchingMap core hx) =
        Arrow.mk (extFacAt L R P.toPartialFacCore hd_min x hxd).i :=
      arrow_pfacRelLatchingMap_mk_eq hx huP
        (fun u ↦ extZObj_of_mem L R P.toPartialFacCore hd_min (huQ u) (huP u))
        (fun u₁ u₂ k ↦ extZMap_of_mem L R P.toPartialFacCore hd_not hd_min
          k.hom.left (huQ u₁) (huQ u₂) (huP u₁) (huP u₂))
        (fun u ↦ dite_pos_aux (huP u)) (extZObj_of_eq L R P.toPartialFacCore hd_not hd_min hx hxd)
        _ (by dsimp [core, extendFacCore]; rw [dite_neg_aux hx_not]; cases h_eq_d; simp)
        fun u ↦ by
          dsimp [core, extendFacCore]
          have hu_comp : u.obj.hom = 𝟙 u.obj.left ≫ u.obj.hom := (Category.id_comp _).symm
          rw [hu_comp, extZMap_of_fac L R P.toPartialFacCore hd_not hd_min (𝟙 _) u.obj.hom
            (W₁.id_mem _) u.property.1 (huP u) (huQ u) hx]
          dsimp only [extMap₁, extMap₂]
          rw [dite_pos_aux (huP u), dite_neg_aux hx_not, P.Z_map_id, Category.comp_id]
          cases h_eq_d; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rcases u with ⟨⟨_, ⟨⟨⟩⟩, _⟩, _, _⟩; rfl
    have harrR : Arrow.mk (pfacRelMatchingMap core hx) =
        Arrow.mk (extFacAt L R P.toPartialFacCore hd_min x hxd).p :=
      arrow_pfacRelMatchingMap_mk_eq hx hvP
        (fun v ↦ extZObj_of_mem L R P.toPartialFacCore hd_min (hvQ v) (hvP v))
        (fun v₁ v₂ k ↦ extZMap_of_mem L R P.toPartialFacCore hd_not hd_min
          k.hom.right (hvQ v₁) (hvQ v₂) (hvP v₁) (hvP v₂))
        (fun v ↦ dite_pos_aux (hvP v)) (extZObj_of_eq L R P.toPartialFacCore hd_not hd_min hx hxd)
        _ (by dsimp [core, extendFacCore]; rw [dite_neg_aux hx_not]; cases h_eq_d; simp)
        fun v ↦ by
          dsimp [core, extendFacCore]
          have hv_comp : v.obj.hom = v.obj.hom ≫ 𝟙 v.obj.right := (Category.comp_id _).symm
          rw [hv_comp, extZMap_of_fac L R P.toPartialFacCore hd_not hd_min v.obj.hom (𝟙 _)
            v.property.1 (W₂.id_mem _) (hvP v) hx (hvQ v)]
          dsimp only [extMap₁, extMap₂]
          rw [dite_neg_aux hx_not, dite_pos_aux (hvP v), P.Z_map_id, Category.id_comp]
          cases h_eq_d; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl]
          rw [Category.id_comp]
          rcases v with ⟨⟨⟨⟨⟩⟩, _, _⟩, _, _⟩; rfl
    exact ⟨(mem_iff_of_arrow_mk_eq L harrL).mpr (extFacAt L R P.toPartialFacCore hd_min x hxd).hi,
      (mem_iff_of_arrow_mk_eq R harrR).mpr (extFacAt L R P.toPartialFacCore hd_min x hxd).hp⟩
  refine ⟨⟨core, fun hy ↦ (Set.mem_insert_iff.mp hy).elim (fun e ↦ (h_at_d hy e).1) fun s ↦
      (mem_iff_of_arrow_mk_eq L (arrow_pfacRelLatchingMap_eq hS hZ hM hi_eq s)).mpr (P.hi s),
    fun hy ↦ (Set.mem_insert_iff.mp hy).elim (fun e ↦ (h_at_d hy e).2) fun s ↦
      (mem_iff_of_arrow_mk_eq R (arrow_pfacRelMatchingMap_eq hS hZ hM hp_eq s)).mpr (P.hp s)⟩,
    ⟨hS, hZ, hM, hi_eq, hp_eq⟩, Set.mem_insert d P.S⟩

/-- Reedy inductive factorization: if `(L, R)` has factorizations on `D`, then
`(reedyLeft W₂ L, reedyRight W₁ R)` has factorizations on `C ⥤ D`. -/
theorem hasFactorization_reedyLeft_reedyRight (r : ReedyStructure W₁ W₂ α)
    (L R : MorphismProperty D) [L.HasFactorization R] :
    (reedyLeft W₂ L).HasFactorization (reedyRight W₁ R) where
  nonempty_mapFactorizationData {X Y} τ := by
    classical
    obtain ⟨M, hM⟩ := zorn_le (α := PartialReedyFac r L R τ) fun c hc ↦
      ⟨chainBoundFac c hc, fun _ hPc ↦ chainBoundCore_compat hc hPc⟩
    have hM_univ : M.S = Set.univ := by
      by_contra hne
      obtain ⟨d, hd_not, hd_not_lt⟩ := wellFounded_lt.has_min M.Sᶜ (Set.nonempty_compl.mpr hne)
      obtain ⟨M', hMM', hd_mem⟩ := exists_extendFac r L R M hd_not
        fun b hb ↦ by_contra fun hb_not ↦ hd_not_lt b hb_not hb
      exact hd_not ((hM hMM').1 hd_mem)
    have hmem (x : C) : r.deg x ∈ M.S := hM_univ ▸ Set.mem_univ _
    let Z : C ⥤ D :=
      { obj := fun x ↦ M.Z_obj (hmem x), map := fun φ ↦ M.Z_map φ _ _
        map_id := fun x ↦ M.Z_map_id _, map_comp := fun φ ψ ↦ M.Z_map_comp φ ψ _ _ _ }
    let i : X ⟶ Z := { app := fun x ↦ M.i_app (hmem x), naturality := fun _ _ φ ↦ M.i_nat φ _ _ }
    let p : Z ⟶ Y := { app := fun x ↦ M.p_app (hmem x), naturality := fun _ _ φ ↦ M.p_nat φ _ _ }
    refine ⟨{ Z := Z, i := i, p := p, fac := by ext x; exact M.fac (hmem x),
              hi := fun x ↦ ?_, hp := fun x ↦ ?_ }⟩
    · refine (mem_iff_of_arrow_mk_eq L ?_).mpr (M.hi (hmem x))
      have hG : latchingDiagram W₂ Z x = pfacLatchingDiag M.toPartialFacCore _ :=
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp [Z]
      rw [pfacRelLatchingMap, relativeLatchingMap_def]
      exact arrow_pushout_desc_eq hG rfl (fun _ ↦ by simp [i]) (by simp [i])
        (fun u ↦ by rw [ι_latchingMap, colimit.ι_desc]; simp [Z]) _ _
    · refine (mem_iff_of_arrow_mk_eq R ?_).mpr (M.hp (hmem x))
      have hG : matchingDiagram W₁ Z x = pfacMatchingDiag M.toPartialFacCore _ :=
        CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp [Z]
      rw [pfacRelMatchingMap, relativeMatchingMap_def]
      exact arrow_pullback_lift_eq hG rfl (fun _ ↦ by simp [p]) (by simp [p])
        (fun v ↦ by rw [matchingMap_π, limit.lift_π]; simp [Z]) _ _

/-- Reedy weak factorization system: if `(L, R)` is a weak factorization system on `D`, then
`(reedyLeft W₂ L, reedyRight W₁ R)` is a weak factorization system on `C ⥤ D`. -/
theorem isWeakFactorizationSystem_reedy (r : ReedyStructure W₁ W₂ α)
    (L R : MorphismProperty D) [L.IsWeakFactorizationSystem R] :
    (reedyLeft W₂ L).IsWeakFactorizationSystem (reedyRight W₁ R) := by
  have := r.hasFactorization_reedyLeft_reedyRight L R
  have : L.IsStableUnderRetracts := MorphismProperty.llp_eq_of_wfs L R ▸ inferInstance
  have : R.IsStableUnderRetracts := MorphismProperty.rlp_eq_of_wfs L R ▸ inferInstance
  exact MorphismProperty.IsWeakFactorizationSystem.mk' (reedyLeft W₂ L) (reedyRight W₁ R)
    fun _ _ hi hp ↦ r.hasLiftingProperty_of_reedyLeft_of_reedyRight
      (fun i₀ p₀ ↦ MorphismProperty.hasLiftingProperty_of_wfs i₀ p₀) hi hp
end AllColimitsLimits
end InductiveFactorization
end ReedyStructure

end HomotopicalAlgebra
