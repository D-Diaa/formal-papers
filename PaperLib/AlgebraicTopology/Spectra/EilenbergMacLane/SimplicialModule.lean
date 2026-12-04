/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Circle
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Closed
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.ReducedFree

/-!
# Interval Maximum, Circle Section, and Canonical Simplicial `R`-Modules

This module constructs the point-set simplicial algebra inputs underlying the loop–suspension
weak homotopy equivalence for reduced free simplicial modules:

* The pointwise maximum morphism `intervalMax : I ⊗ I ⟶ I` on the pointed simplicial interval
  `I = (Δ[1], 1)` together with its vertex-`0` simplex `intervalZero`, pointwise maximum operation
  `maxSimplex`, and a degreewise section `liftInterval` of the circle quotient `I ⟶ S¹` (built via
  an explicit quotient model collapsing `{0_n, 1_n}`).
* The canonical based action `reducedFreeAct : K ⊗ R~[X] ⟶ R~[K ⊗ X]` over any ring `R` (matching
  `reducedFreeι ▷ R~[X] ≫ reducedFreeμ` when `R` is commutative).
* The canonical simplicial `R`-module structures `reducedFreeSimplicialModule`,
  `reducedFreeTensorSimplicialModule`, the underlying pointed simplicial set
  `simplicialModuleToPointed`, and the pointwise simplicial `R`-module `basedMapsSimplicialModule`
  on `Map_*(K, G)` together with contravariant precomposition `basedMapsPre` and evaluation at `0`
  `basedMapsEvalZero`.

## Main declarations

* `TauCeti.PointedSSet.intervalZero`, `maxSimplex`, `intervalMax`: the `0`-simplex, pointwise
  maximum on simplices, and based maximum morphism `I ⊗ I ⟶ I`.
* `TauCeti.PointedSSet.liftInterval`, `circleQuotient_app_zero`, `circleQuotient_app_surjective`,
  `subsingleton_circle_zero`: degreewise section of `I ⟶ S¹` and uniqueness of `0`-simplices of
  `S¹`.
* `TauCeti.PointedSSet.reducedFreeAct`: canonical based action `K ⊗ R~[X] ⟶ R~[K ⊗ X]` over any
  ring `R`.
* `TauCeti.PointedSSet.reducedFreeSimplicialModule`, `reducedFreeTensorSimplicialModule`,
  `simplicialModuleToPointed`, `basedMapsType`, `basedMapsEval`, `basedMapsMk`,
  `basedMapsSimplicialModule`, `basedMapsForgetIso`, `basedMapsPre`, `basedMapsEvalZero`:
  canonical simplicial `R`-modules on `R~[X]`, `M~[X]`, and `Map_*(K, G)`.
-/

public section

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory Limits Opposite Simplicial
open scoped TensorProduct

namespace TauCeti

/-! ### 1. Interval `max`, the simplicial circle `S¹`, and its simplices -/

namespace PointedSSet

/-- The constant `0`-vertex `n`-simplex of `PointedSSet.interval = (Δ[1], 1)`. -/
def intervalZero (n : SimplexCategoryᵒᵖ) : interval.right.obj n :=
  SSet.stdSimplex.const 1 0 n

/-- Definition expansion of `intervalZero`. -/
lemma intervalZero_def (n : SimplexCategoryᵒᵖ) :
    intervalZero n = SSet.stdSimplex.const 1 0 n := by rfl

/-- Every vertex of the basepoint simplex of `PointedSSet.interval` equals `1`. -/
lemma interval_point_apply {n : SimplexCategoryᵒᵖ} (i : Fin (n.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv (interval.point n)).toOrderHom i = 1 := by rw [point_mk]; rfl

/-- Every vertex of `intervalZero n` equals `0`. -/
lemma intervalZero_apply {n : SimplexCategoryᵒᵖ} (i : Fin (n.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv (intervalZero n)).toOrderHom i = 0 := by rfl

/-- The constant `0`-simplex of `interval` is distinct from its basepoint `1`-simplex. -/
lemma intervalZero_ne_point (n : SimplexCategoryᵒᵖ) :
    intervalZero n ≠ interval.point n := fun h ↦ by
  have h0 := congrArg
    (fun t ↦ (SSet.stdSimplex.objEquiv t).toOrderHom (0 : Fin (n.unop.len + 1))) h
  rw [intervalZero_apply, interval_point_apply] at h0; exact Fin.zero_ne_one h0

/-- Simplicial structure maps of `interval` preserve `intervalZero`. -/
lemma map_intervalZero {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    interval.right.map f (intervalZero n) = intervalZero m :=
  SSet.stdSimplex.objEquiv.injective (by ext i; rfl)

/-- Simplicial structure maps of `interval` preserve the basepoint `interval.point`. -/
lemma map_intervalPoint {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    interval.right.map f (interval.point n) = interval.point m := map_point interval f

/-- The face map `δ 0 : Δ[0] ⟶ Δ[1]` lands on the basepoint `interval.point`. -/
lemma interval_δ_zero_app (n : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{0}).obj n) :
    (SSet.stdSimplex.δ (0 : Fin 2)).app n x = interval.point n := hom_app interval n x

/-- The face map `δ 1 : Δ[0] ⟶ Δ[1]` lands on the `0`-vertex `intervalZero`. -/
lemma interval_δ_one_app (n : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{0}).obj n) :
    (SSet.stdSimplex.δ (1 : Fin 2)).app n x = intervalZero n := by
  have hx : x = SSet.stdSimplex.const 0 0 n :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  subst hx; exact SSet.stdSimplex.objEquiv.injective (by ext i; rfl)

/-- Pointwise maximum of two `n`-simplices of `PointedSSet.interval = (Δ[1], 1)`. -/
def maxSimplex {n : SimplexCategoryᵒᵖ} (a b : interval.right.obj n) :
    interval.right.obj n :=
  SSet.stdSimplex.objEquiv.symm <| SimplexCategory.Hom.mk
    ⟨fun i ↦ max ((SSet.stdSimplex.objEquiv a).toOrderHom i)
        ((SSet.stdSimplex.objEquiv b).toOrderHom i),
      fun _ _ h ↦ max_le_max ((SSet.stdSimplex.objEquiv a).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv b).toOrderHom.monotone h)⟩

/-- Vertex evaluation of `maxSimplex`. -/
lemma maxSimplex_apply {n : SimplexCategoryᵒᵖ} (a b : interval.right.obj n)
    (i : Fin (n.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv (maxSimplex a b)).toOrderHom i =
      max ((SSet.stdSimplex.objEquiv a).toOrderHom i)
        ((SSet.stdSimplex.objEquiv b).toOrderHom i) := by
  rw [maxSimplex, Equiv.apply_symm_apply]; rfl

/-- Simplicial structure maps of `interval` commute with `maxSimplex`. -/
lemma map_maxSimplex {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (a b : interval.right.obj n) :
    interval.right.map f (maxSimplex a b) =
      maxSimplex (interval.right.map f a) (interval.right.map f b) :=
  SSet.stdSimplex.objEquiv.injective (by ext i; rfl)

/-- Taking `maxSimplex` with the basepoint `1` on the left returns `1`. -/
lemma maxSimplex_point_left {n : SimplexCategoryᵒᵖ} (b : interval.right.obj n) :
    maxSimplex (interval.point n) b = interval.point n :=
  SSet.stdSimplex.objEquiv.injective <| by
    ext i; rw [maxSimplex_apply, interval_point_apply]
    exact congrArg Fin.val (max_eq_left (Fin.le_last _))

/-- Taking `maxSimplex` with the basepoint `1` on the right returns `1`. -/
lemma maxSimplex_point_right {n : SimplexCategoryᵒᵖ} (a : interval.right.obj n) :
    maxSimplex a (interval.point n) = interval.point n :=
  SSet.stdSimplex.objEquiv.injective <| by
    ext i; rw [maxSimplex_apply, interval_point_apply]
    exact congrArg Fin.val (max_eq_right (Fin.le_last _))

/-- Taking `maxSimplex` with `intervalZero` on the left is the identity. -/
lemma maxSimplex_zero_left {n : SimplexCategoryᵒᵖ} (b : interval.right.obj n) :
    maxSimplex (intervalZero n) b = b :=
  SSet.stdSimplex.objEquiv.injective <| by
    ext i; rw [maxSimplex_apply, intervalZero_apply]
    exact congrArg Fin.val (max_eq_right (Fin.zero_le _))

/-- Taking `maxSimplex` with `intervalZero` on the right is the identity. -/
lemma maxSimplex_zero_right {n : SimplexCategoryᵒᵖ} (a : interval.right.obj n) :
    maxSimplex a (intervalZero n) = a :=
  SSet.stdSimplex.objEquiv.injective <| by
    ext i; rw [maxSimplex_apply, intervalZero_apply]
    exact congrArg Fin.val (max_eq_left (Fin.zero_le _))

/-- The based maximum morphism `I ⊗ I ⟶ I` on `PointedSSet.interval = (Δ[1], 1)`, sending a pair
`(α, β)` of simplices of `Δ[1]` to the pointwise maximum `i ↦ max (α i) (β i)`. -/
noncomputable def intervalMax : interval ⊗ interval ⟶ interval :=
  smashLift
    { app n := ↾fun p ↦ maxSimplex p.1 p.2
      naturality _ _ f := by ext ⟨a, b⟩; exact (map_maxSimplex f a b).symm }
    (fun _ b ↦ maxSimplex_point_left b)
    (fun _ a ↦ maxSimplex_point_right a)

/-- Vertex evaluation of `intervalMax` on a smash generator `smashMk a b`. -/
lemma intervalMax_app_smashMk_apply {n : SimplexCategoryᵒᵖ} (a b : interval.right.obj n)
    (i : Fin (n.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv (intervalMax.right.app n (smashMk a b))).toOrderHom i =
      max ((SSet.stdSimplex.objEquiv a).toOrderHom i)
        ((SSet.stdSimplex.objEquiv b).toOrderHom i) :=
  (congrArg (fun t ↦ (SSet.stdSimplex.objEquiv t).toOrderHom i)
    (smashLift_app_smashMk _ _ _ a b)).trans (maxSimplex_apply a b i)

/-- Left unit law for `intervalMax`: smashing with the constant `0`-simplex on the left acts as the
identity. -/
lemma intervalMax_app_smashMk_zero_left {n : SimplexCategoryᵒᵖ} (b : interval.right.obj n) :
    intervalMax.right.app n (smashMk (SSet.stdSimplex.const 1 0 n) b) = b :=
  (smashLift_app_smashMk _ _ _ _ _).trans (maxSimplex_zero_left b)

/-- Right unit law for `intervalMax`: smashing with the constant `0`-simplex on the right acts as
the identity. -/
lemma intervalMax_app_smashMk_zero_right {n : SimplexCategoryᵒᵖ} (a : interval.right.obj n) :
    intervalMax.right.app n (smashMk a (SSet.stdSimplex.const 1 0 n)) = a :=
  (smashLift_app_smashMk _ _ _ _ _).trans (maxSimplex_zero_right a)

private abbrev NonConstInterval (n : SimplexCategoryᵒᵖ) : Type :=
  { s : interval.right.obj n // s ≠ interval.point n ∧ s ≠ intervalZero n }

private noncomputable def s1Classify (n : SimplexCategoryᵒᵖ) (t : interval.right.obj n) :
    Option (NonConstInterval n) := by
  classical
  exact if h : t ≠ interval.point n ∧ t ≠ intervalZero n then some ⟨t, h⟩ else none

private lemma s1Classify_pos {n : SimplexCategoryᵒᵖ} {t : interval.right.obj n}
    (h : t ≠ interval.point n ∧ t ≠ intervalZero n) : s1Classify n t = some ⟨t, h⟩ := by
  dsimp only [s1Classify]; exact dite_eq_left h

private lemma s1Classify_point (n : SimplexCategoryᵒᵖ) :
    s1Classify n (interval.point n) = none := by
  dsimp only [s1Classify]; exact dite_eq_right fun h ↦ absurd rfl h.1

private lemma s1Classify_zero (n : SimplexCategoryᵒᵖ) :
    s1Classify n (intervalZero n) = none := by
  dsimp only [s1Classify]; exact dite_eq_right fun h ↦ absurd rfl h.2

/-- Explicit model of `Δ[1] / ∂Δ[1]` collapsing `{0_n, 1_n}` to `none` in each degree `n`. -/
private noncomputable def s1Model : SSet.{0} where
  obj n := Option (NonConstInterval n)
  map {n m} f := ↾fun o ↦ o.bind fun t ↦ s1Classify m (interval.right.map f t.1)
  map_id n := ConcreteCategory.hom_ext _ _ fun o ↦ by
    cases o with
    | none => rfl
    | some t =>
      have h : interval.right.map (𝟙 n) t.1 = t.1 := by rw [interval.right.map_id]; rfl
      change s1Classify n (interval.right.map (𝟙 n) t.1) = some t
      rw [h, s1Classify_pos t.2]
  map_comp {n m k} f g := ConcreteCategory.hom_ext _ _ fun o ↦ by
    cases o with
    | none => rfl
    | some t =>
      change s1Classify k (interval.right.map (f ≫ g) t.1) =
        (s1Classify m (interval.right.map f t.1)).bind
          fun s ↦ s1Classify k (interval.right.map g s.1)
      simp only [Functor.map_comp, types_comp_apply]
      by_cases h : interval.right.map f t.1 ≠ interval.point m ∧
          interval.right.map f t.1 ≠ intervalZero m
      · rw [s1Classify_pos h, Option.bind_some]
      · rw [not_and_or, not_ne_iff, not_ne_iff] at h
        rcases h with hp | hz
        · rw [hp, map_intervalPoint, s1Classify_point, s1Classify_point]; rfl
        · rw [hz, map_intervalZero, s1Classify_zero, s1Classify_zero]; rfl

private noncomputable def s1ToModel : SSet.S1 ⟶ s1Model :=
  SSet.S1.desc
    { app n := ↾s1Classify n
      naturality n m f := ConcreteCategory.hom_ext _ _ fun t ↦ by
        change s1Classify m (interval.right.map f t) =
          (s1Classify n t).bind fun s ↦ s1Classify m (interval.right.map f s.1)
        by_cases h : t ≠ interval.point n ∧ t ≠ intervalZero n
        · rw [s1Classify_pos h, Option.bind_some]
        · rw [not_and_or, not_ne_iff, not_ne_iff] at h
          rcases h with rfl | rfl
          · rw [map_intervalPoint, s1Classify_point, s1Classify_point]; rfl
          · rw [map_intervalZero, s1Classify_zero, s1Classify_zero]; rfl }
    (NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      change s1Classify m ((SSet.stdSimplex.δ (0 : Fin 2)).app m x) =
        s1Classify m ((SSet.stdSimplex.δ (1 : Fin 2)).app m x)
      rw [interval_δ_zero_app, interval_δ_one_app, s1Classify_point, s1Classify_zero]))

private lemma s1ToModel_quotient {n : SimplexCategoryᵒᵖ} (t : interval.right.obj n) :
    s1ToModel.app n (circleQuotient.right.app n t) = s1Classify n t := by
  rw [circleQuotient_right]; exact congr_hom (congr_app (SSet.S1.quotient_desc _ _) n) t

/-- The circle quotient sends `intervalZero n` to the basepoint of `circle`. -/
lemma circleQuotient_app_zero (n : SimplexCategoryᵒᵖ) :
    circleQuotient.right.app n (intervalZero n) = circle.point n := by
  rw [circleQuotient_right, ← interval_δ_one_app n (SSet.stdSimplex.const 0 0 n)]
  exact (congr_hom (congr_app (SSet.S1.δ_quotient 1) n) _).trans (hom_app circle n _)

private lemma circleQuotient_app_eq_point_iff {n : SimplexCategoryᵒᵖ} (t : interval.right.obj n) :
    circleQuotient.right.app n t = circle.point n ↔ t = interval.point n ∨ t = intervalZero n := by
  refine ⟨fun ht ↦ ?_, fun h ↦ h.elim (· ▸ app_point _ n) (· ▸ circleQuotient_app_zero n)⟩
  have hnone : s1Classify n t = none := by
    rw [← s1ToModel_quotient, ht, ← app_point circleQuotient n, s1ToModel_quotient,
      s1Classify_point]
  by_contra hne; rw [not_or] at hne
  exact Option.some_ne_none _ ((s1Classify_pos hne).symm.trans hnone)

private lemma circleQuotient_app_injOn {n : SimplexCategoryᵒᵖ} {t₁ t₂ : interval.right.obj n}
    (h₁ : t₁ ≠ interval.point n ∧ t₁ ≠ intervalZero n)
    (heq : circleQuotient.right.app n t₁ = circleQuotient.right.app n t₂) : t₁ = t₂ := by
  have h₂ : t₂ ≠ interval.point n ∧ t₂ ≠ intervalZero n := by
    by_contra hbad; rw [not_and_or, not_ne_iff, not_ne_iff] at hbad
    exact ((circleQuotient_app_eq_point_iff t₁).1
      (heq.trans ((circleQuotient_app_eq_point_iff t₂).2 hbad))).elim h₁.1 h₁.2
  have hm : s1Classify n t₁ = s1Classify n t₂ := by
    rw [← s1ToModel_quotient, heq, s1ToModel_quotient]
  exact congrArg Subtype.val
    (Option.some.inj ((s1Classify_pos h₁).symm.trans (hm.trans (s1Classify_pos h₂))))

/-- In every degree `n`, the circle quotient `I_n ⟶ (S¹)_n` is surjective. -/
lemma circleQuotient_app_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (circleQuotient.right.app n) := by
  rw [circleQuotient_right]
  exact (epi_iff_surjective _).1
    ((NatTrans.epi_iff_epi_app _).1 (inferInstanceAs (Epi SSet.S1.quotient)) n)

/-- Chosen degreewise section of `circleQuotient` sending the basepoint of `circle` to
`interval.point n`. -/
noncomputable def liftInterval (n : SimplexCategoryᵒᵖ) (u : circle.right.obj n) :
    interval.right.obj n := by
  classical
  exact if u = circle.point n then interval.point n else (circleQuotient_app_surjective n u).choose

/-- `liftInterval` sends the basepoint of `circle` to the basepoint of `interval`. -/
lemma liftInterval_point (n : SimplexCategoryᵒᵖ) :
    liftInterval n (circle.point n) = interval.point n := by classical simp [liftInterval]

/-- `liftInterval` is a right inverse to `circleQuotient` in every degree. -/
lemma circleQuotient_liftInterval (n : SimplexCategoryᵒᵖ) (u : circle.right.obj n) :
    circleQuotient.right.app n (liftInterval n u) = u := by
  classical
  dsimp only [liftInterval]; split_ifs with hu
  · rw [hu, app_point]
  · exact (circleQuotient_app_surjective n u).choose_spec

/-- `liftInterval` recovers any non-constant simplex of `interval` from its image in `circle`. -/
lemma liftInterval_circleQuotient {n : SimplexCategoryᵒᵖ} {t : interval.right.obj n}
    (ht : t ≠ interval.point n ∧ t ≠ intervalZero n) :
    liftInterval n (circleQuotient.right.app n t) = t :=
  (circleQuotient_app_injOn ht
    (circleQuotient_liftInterval n (circleQuotient.right.app n t)).symm).symm

/-- The simplicial circle `S¹` has a unique `0`-simplex. -/
lemma subsingleton_circle_zero : Subsingleton (circle.right _⦋0⦌) := by
  have hconst (t : interval.right _⦋0⦌) :
      circleQuotient.right.app (op ⦋0⦌) t = circle.point (op ⦋0⦌) := by
    rw [circleQuotient_app_eq_point_iff]
    have h0 : (SSet.stdSimplex.objEquiv t).toOrderHom 0 = 0 ∨
        (SSet.stdSimplex.objEquiv t).toOrderHom 0 = 1 := by
      generalize (SSet.stdSimplex.objEquiv t).toOrderHom 0 = x; fin_cases x <;> simp
    rcases h0 with h | h
    · exact Or.inr (SSet.stdSimplex.objEquiv.injective <| by
        ext i; fin_cases i; exact congrArg Fin.val (h.trans (intervalZero_apply 0).symm))
    · exact Or.inl (SSet.stdSimplex.objEquiv.injective <| by
        ext i; fin_cases i; exact congrArg Fin.val (h.trans (interval_point_apply 0).symm))
  exact ⟨fun u v ↦ by
    obtain ⟨a, rfl⟩ := circleQuotient_app_surjective (op ⦋0⦌) u
    obtain ⟨b, rfl⟩ := circleQuotient_app_surjective (op ⦋0⦌) v
    exact (hconst a).trans (hconst b).symm⟩

/-! ### 2. Reduced free action and canonical simplicial `R`-modules -/

section ReducedFreeAct

universe u

/-- For any ring `R` and pointed simplicial sets `K, X`, the canonical based action
`K ⊗ R~[X] ⟶ R~[K ⊗ X]` sending `k ∧ ∑ rᵢ [xᵢ] ↦ ∑ rᵢ [k ∧ xᵢ]`. -/
noncomputable def reducedFreeAct (R : Type u) [Ring R] (K X : PointedSSet.{u}) :
    K ⊗ (reducedFree R).obj X ⟶ (reducedFree R).obj (K ⊗ X) :=
  smashLift
    { app n := ↾fun p : K.right.obj n × ((reducedFree R).obj X).right.obj n ↦
        (ReducedFreeModule.map R (fun x ↦ smashMk p.1 x) (smashMk_point_right p.1) p.2 :
          ((reducedFree R).obj (K ⊗ X)).right.obj n)
      naturality n m f := by
        ext ⟨k, v⟩
        change ReducedFreeModule.map R _ _ (ReducedFreeModule.map R _ _ v) =
          ReducedFreeModule.map R _ _ (ReducedFreeModule.map R _ _ v)
        rw [ReducedFreeModule.map_map, ReducedFreeModule.map_map]
        congr 1; ext x; simp [map_smashMk]; rfl }
    (fun n v ↦ by
      rw [reducedFree_obj_point]
      change ReducedFreeModule.map R (fun x ↦ smashMk (K.point n) x) (smashMk_point_right _) v = 0
      induction v using ReducedFreeModule.induction_on with
      | zero => exact map_zero _
      | add _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul_mk r x => simp)
    (fun n k ↦ by
      rw [reducedFree_obj_point, reducedFree_obj_point]
      exact map_zero (ReducedFreeModule.map R (fun x ↦ smashMk k x) (smashMk_point_right k)))

/-- Evaluation of `reducedFreeAct` on a smash generator `smashMk k v`. -/
@[simp]
lemma reducedFreeAct_app_smashMk (R : Type u) [Ring R] {K X : PointedSSet.{u}}
    {n : SimplexCategoryᵒᵖ} (k : K.right.obj n) (v : ((reducedFree R).obj X).right.obj n) :
    (reducedFreeAct R K X).right.app n (smashMk k v) =
      ReducedFreeModule.map R (fun x ↦ smashMk k x) (smashMk_point_right k) v :=
  smashLift_app_smashMk _ _ _ k v

/-- Over a commutative ring `R`, `reducedFreeAct R K X` agrees with
`reducedFreeι R K ▷ R~[X] ≫ reducedFreeμ R K X`. -/
lemma reducedFreeAct_eq_reducedFreeι_whiskerRight_comp_reducedFreeμ (R : Type u) [CommRing R]
    (K X : PointedSSet.{u}) :
    reducedFreeAct R K X = reducedFreeι R K ▷ (reducedFree R).obj X ≫ reducedFreeμ R K X := by
  ext n k v
  simp only [reducedFreeAct_app_smashMk, comp_right_app_apply, whiskerRight_app_smashMk,
    reducedFreeι_right_app, reducedFreeμ_app_smashMk]
  exact (ReducedFreeModule.map₂_mk_left R smashMk (fun _ ↦ smashMk_point_left _)
    (fun _ ↦ smashMk_point_right _) k v).symm

end ReducedFreeAct

section SimplicialModules

/-- The canonical simplicial `R`-module `n ↦ R~[X_n]` underlying
`(PointedSSet.reducedFree R).obj X`. -/
@[expose, implicit_reducible]
noncomputable def reducedFreeSimplicialModule (R : Type) [Ring R] (X : PointedSSet.{0}) :
    SimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R (ReducedFreeModule R (X.point n))
  map f := ModuleCat.ofHom (ReducedFreeModule.map R (X.right.map f ·) (X.map_point f))
  map_id _ := by ext x; simp
  map_comp _ _ := by ext x; simp

/-- Object-level formula for `reducedFreeSimplicialModule R X` in simplicial degree `n`. -/
lemma reducedFreeSimplicialModule_obj (R : Type) [Ring R] (X : PointedSSet.{0})
    (n : SimplexCategoryᵒᵖ) :
    (reducedFreeSimplicialModule R X).obj n = ModuleCat.of R (ReducedFreeModule R (X.point n)) :=
  rfl

/-- Morphism-level formula for `reducedFreeSimplicialModule R X` on a simplicial operator `f`. -/
lemma reducedFreeSimplicialModule_map (R : Type) [Ring R] (X : PointedSSet.{0})
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (reducedFreeSimplicialModule R X).map f =
      ModuleCat.ofHom (ReducedFreeModule.map R (X.right.map f ·) (X.map_point f)) := rfl

/-- Evaluation of the simplicial structure map of `reducedFreeSimplicialModule R X` on an element
`v`. -/
@[simp]
lemma reducedFreeSimplicialModule_map_apply (R : Type) [Ring R] (X : PointedSSet.{0})
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (v : ReducedFreeModule R (X.point n)) :
    ((reducedFreeSimplicialModule R X).map f).hom v =
      ReducedFreeModule.map R (X.right.map f ·) (X.map_point f) v := rfl

/-- The canonical simplicial `R`-module `n ↦ R~[X_n] ⊗_R M` underlying
`(PointedSSet.reducedFreeTensor R M).obj X`. -/
@[expose, implicit_reducible]
noncomputable def reducedFreeTensorSimplicialModule (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] (X : PointedSSet.{0}) :
    SimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R (ReducedFreeModule R (X.point n) ⊗[R] M)
  map f := ModuleCat.ofHom
    (LinearMap.rTensor M (ReducedFreeModule.map R (X.right.map f ·) (X.map_point f)))
  map_id _ := ModuleCat.hom_ext <| by
    rw [show ReducedFreeModule.map R (X.right.map (𝟙 _) ·) (X.map_point (𝟙 _)) = LinearMap.id from
      by ext x; simp, LinearMap.rTensor_id]; rfl
  map_comp f g := ModuleCat.hom_ext <| by
    rw [show ReducedFreeModule.map R (X.right.map (f ≫ g) ·) (X.map_point (f ≫ g)) =
      (ReducedFreeModule.map R (X.right.map g ·) (X.map_point g)).comp
        (ReducedFreeModule.map R (X.right.map f ·) (X.map_point f)) from by ext x; simp,
      LinearMap.rTensor_comp]; rfl

/-- Object-level formula for `reducedFreeTensorSimplicialModule R M X` in simplicial degree `n`. -/
lemma reducedFreeTensorSimplicialModule_obj (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] (X : PointedSSet.{0}) (n : SimplexCategoryᵒᵖ) :
    (reducedFreeTensorSimplicialModule R M X).obj n =
      ModuleCat.of R (ReducedFreeModule R (X.point n) ⊗[R] M) := rfl

/-- Evaluation of the simplicial structure map of `reducedFreeTensorSimplicialModule R M X` on an
element `t`. -/
@[simp]
lemma reducedFreeTensorSimplicialModule_map_apply (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] (X : PointedSSet.{0})
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (t : ReducedFreeModule R (X.point n) ⊗[R] M) :
    ((reducedFreeTensorSimplicialModule R M X).map f).hom t =
      LinearMap.rTensor M (ReducedFreeModule.map R (X.right.map f ·) (X.map_point f)) t := rfl

variable {R : Type} [Ring R]

/-- The pointed simplicial set underlying a simplicial `R`-module, pointed at `0`. -/
@[expose, implicit_reducible]
def simplicialModuleToPointed (G : SimplicialObject (ModuleCat.{0} R)) : PointedSSet.{0} :=
  Under.mk (show (Δ[0] : SSet.{0}) ⟶ G ⋙ forget (ModuleCat.{0} R) from
    { app n := ↾fun _ ↦ (0 : G.obj n)
      naturality _ _ f := by ext _; exact (map_zero (G.map f).hom).symm })

/-- The basepoint of `simplicialModuleToPointed G` in degree `n` is `0`. -/
@[simp]
lemma simplicialModuleToPointed_point (G : SimplicialObject (ModuleCat.{0} R))
    (n : SimplexCategoryᵒᵖ) : (simplicialModuleToPointed G).point n = (0 : G.obj n) :=
  point_mk _ n

/-- Type synonym for `n`-simplices of `Map_*(K, G)` carrying the pointwise `R`-module structure. -/
@[expose, implicit_reducible]
def basedMapsType (K : PointedSSet.{0}) (G : SimplicialObject (ModuleCat.{0} R))
    (n : SimplexCategoryᵒᵖ) : Type :=
  ((PointedSSet.ihom K).obj (simplicialModuleToPointed G)).right.obj n

/-- Evaluate a simplex of `basedMapsType K G n` at `(m, f, x)` in `G.obj m`. -/
@[expose, implicit_reducible]
def basedMapsEval {K : PointedSSet.{0}} {G : SimplicialObject (ModuleCat.{0} R)}
    {n m : SimplexCategoryᵒᵖ} (φ : basedMapsType K G n) (f : n ⟶ m) (x : K.right.obj m) :
    G.obj m :=
  (φ : (basedMaps K (simplicialModuleToPointed G)).obj n).1.app m f x

/-- Constructor for a simplex of `basedMapsType K G n` from a natural family of pointed maps. -/
@[expose, implicit_reducible]
def basedMapsMk {K : PointedSSet.{0}} {G : SimplicialObject (ModuleCat.{0} R)}
    {n : SimplexCategoryᵒᵖ}
    (F : ∀ m, (n ⟶ m) → K.right.obj m → G.obj m)
    (hnat : ∀ {m k} (g : m ⟶ k) (f : n ⟶ m) (x : K.right.obj m),
      F k (f ≫ g) (K.right.map g x) = (G.map g).hom (F m f x))
    (hpt : ∀ m (f : n ⟶ m), F m f (K.point m) = 0) :
    basedMapsType K G n :=
  ⟨{ app m f := ↾fun x ↦ F m f x
     naturality g f := by ext x; exact hnat g f x },
   (mem_basedMaps_iff _).2 fun m f ↦ (hpt m f).trans (simplicialModuleToPointed_point G m).symm⟩

/-- Extensionality for `basedMapsType K G n`. -/
@[ext]
lemma basedMapsType_ext {K : PointedSSet.{0}} {G : SimplicialObject (ModuleCat.{0} R)}
    {n : SimplexCategoryᵒᵖ} {φ ψ : basedMapsType K G n}
    (h : ∀ m (f : n ⟶ m) (x : K.right.obj m), basedMapsEval φ f x = basedMapsEval ψ f x) :
    φ = ψ := ihom_obj_right_ext h

/-- Evaluation of a simplex constructed via `basedMapsMk`. -/
@[simp]
lemma basedMapsEval_mk {K : PointedSSet.{0}} {G : SimplicialObject (ModuleCat.{0} R)}
    {n m : SimplexCategoryᵒᵖ} (F : ∀ k, (n ⟶ k) → K.right.obj k → G.obj k)
    (hnat : ∀ {k l} (g : k ⟶ l) (f : n ⟶ k) (x : K.right.obj k),
      F l (f ≫ g) (K.right.map g x) = (G.map g).hom (F k f x))
    (hpt : ∀ k (f : n ⟶ k), F k f (K.point k) = 0) (f : n ⟶ m) (x : K.right.obj m) :
    basedMapsEval (basedMapsMk F hnat hpt) f x = F m f x := rfl

/-- Naturality of `basedMapsEval` under simplicial operators. -/
lemma basedMapsEval_naturality {K : PointedSSet.{0}}
    {G : SimplicialObject (ModuleCat.{0} R)} {n m k : SimplexCategoryᵒᵖ}
    (φ : basedMapsType K G n) (g : m ⟶ k) (f : n ⟶ m) (x : K.right.obj m) :
    basedMapsEval φ (f ≫ g) (K.right.map g x) = (G.map g).hom (basedMapsEval φ f x) :=
  congr_hom (φ.1.naturality g f) x

/-- Every simplex of `basedMapsType K G n` vanishes on the basepoint of `K`. -/
lemma basedMapsEval_point {K : PointedSSet.{0}} {G : SimplicialObject (ModuleCat.{0} R)}
    {n m : SimplexCategoryᵒᵖ} (φ : basedMapsType K G n) (f : n ⟶ m) :
    basedMapsEval φ f (K.point m) = 0 :=
  (basedMaps_app_point φ f).trans (simplicialModuleToPointed_point G m)

/-- Pointwise abelian group structure on `basedMapsType K G n`. -/
instance basedMapsTypeAddCommGroup (K : PointedSSet.{0}) (G : SimplicialObject (ModuleCat.{0} R))
    (n : SimplexCategoryᵒᵖ) : AddCommGroup (basedMapsType K G n) where
  zero := basedMapsMk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ (map_zero _).symm) (fun _ _ ↦ rfl)
  add φ ψ := basedMapsMk (fun m f x ↦ basedMapsEval φ f x + basedMapsEval ψ f x)
    (fun g f x ↦ by rw [map_add, ← basedMapsEval_naturality φ, ← basedMapsEval_naturality ψ])
    (fun m f ↦ by rw [basedMapsEval_point φ, basedMapsEval_point ψ, add_zero])
  neg φ := basedMapsMk (fun m f x ↦ -basedMapsEval φ f x)
    (fun g f x ↦ by rw [map_neg, ← basedMapsEval_naturality φ])
    (fun m f ↦ by rw [basedMapsEval_point φ, neg_zero])
  sub φ ψ := basedMapsMk (fun m f x ↦ basedMapsEval φ f x - basedMapsEval ψ f x)
    (fun g f x ↦ by rw [map_sub, ← basedMapsEval_naturality φ, ← basedMapsEval_naturality ψ])
    (fun m f ↦ by rw [basedMapsEval_point φ, basedMapsEval_point ψ, sub_zero])
  nsmul k φ := basedMapsMk (fun m f x ↦ k • basedMapsEval φ f x)
    (fun g f x ↦ by rw [map_nsmul, ← basedMapsEval_naturality φ])
    (fun m f ↦ by rw [basedMapsEval_point φ, smul_zero])
  zsmul k φ := basedMapsMk (fun m f x ↦ k • basedMapsEval φ f x)
    (fun g f x ↦ by rw [map_zsmul, ← basedMapsEval_naturality φ])
    (fun m f ↦ by rw [basedMapsEval_point φ, smul_zero])
  add_assoc _ _ _ := basedMapsType_ext fun _ _ _ ↦ add_assoc _ _ _
  zero_add _ := basedMapsType_ext fun _ _ _ ↦ zero_add _
  add_zero _ := basedMapsType_ext fun _ _ _ ↦ add_zero _
  nsmul_zero _ := basedMapsType_ext fun _ _ _ ↦ zero_nsmul _
  nsmul_succ k _ := basedMapsType_ext fun _ _ _ ↦ succ_nsmul _ k
  sub_eq_add_neg _ _ := basedMapsType_ext fun _ _ _ ↦ sub_eq_add_neg _ _
  zsmul_zero' _ := basedMapsType_ext fun _ _ _ ↦ zero_zsmul _
  zsmul_succ' k _ := basedMapsType_ext fun _ _ _ ↦ SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k _ := basedMapsType_ext fun _ _ _ ↦ SubNegMonoid.zsmul_neg' k _
  neg_add_cancel _ := basedMapsType_ext fun _ _ _ ↦ neg_add_cancel _
  add_comm _ _ := basedMapsType_ext fun _ _ _ ↦ add_comm _ _

/-- Pointwise `R`-module structure on `basedMapsType K G n`. -/
instance basedMapsTypeModule (K : PointedSSet.{0}) (G : SimplicialObject (ModuleCat.{0} R))
    (n : SimplexCategoryᵒᵖ) : Module R (basedMapsType K G n) where
  smul r φ := basedMapsMk (fun m f x ↦ r • basedMapsEval φ f x)
    (fun g f x ↦ by rw [map_smul, ← basedMapsEval_naturality φ])
    (fun m f ↦ by rw [basedMapsEval_point φ, smul_zero])
  one_smul _ := basedMapsType_ext fun _ _ _ ↦ one_smul R _
  mul_smul r s _ := basedMapsType_ext fun _ _ _ ↦ mul_smul r s _
  smul_zero r := basedMapsType_ext fun _ _ _ ↦ smul_zero r
  smul_add r _ _ := basedMapsType_ext fun _ _ _ ↦ smul_add r _ _
  add_smul r s _ := basedMapsType_ext fun _ _ _ ↦ add_smul r s _
  zero_smul _ := basedMapsType_ext fun _ _ _ ↦ zero_smul R _

/-- The canonical simplicial `R`-module structure on the pointed mapping space `Map_*(K, G)` into
a simplicial `R`-module `G`, with pointwise `R`-module operations. -/
@[expose, implicit_reducible]
def basedMapsSimplicialModule (K : PointedSSet.{0}) (G : SimplicialObject (ModuleCat.{0} R)) :
    SimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R (basedMapsType K G n)
  map {n m} g := ModuleCat.ofHom
    { toFun := fun φ : basedMapsType K G n ↦
        (((PointedSSet.ihom K).obj (simplicialModuleToPointed G)).right.map g φ :
          basedMapsType K G m)
      map_add' _ _ := basedMapsType_ext fun _ _ _ ↦ rfl
      map_smul' _ _ := basedMapsType_ext fun _ _ _ ↦ rfl }
  map_id n := ModuleCat.hom_ext <| LinearMap.ext fun φ ↦
    congr_hom (((PointedSSet.ihom K).obj _).right.map_id n) φ
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun φ ↦
    congr_hom (((PointedSSet.ihom K).obj (simplicialModuleToPointed G)).right.map_comp f g) φ

/-- Object-level formula for `basedMapsSimplicialModule K G` in simplicial degree `n`. -/
@[simp]
lemma basedMapsSimplicialModule_obj (K : PointedSSet.{0})
    (G : SimplicialObject (ModuleCat.{0} R)) (n : SimplexCategoryᵒᵖ) :
    (basedMapsSimplicialModule K G).obj n = ModuleCat.of R (basedMapsType K G n) := rfl

/-- Pointwise addition evaluation formula for `basedMapsType K G n`. -/
@[simp]
lemma basedMapsSimplicialModule_add_coe_app_apply (K : PointedSSet.{0})
    (G : SimplicialObject (ModuleCat.{0} R)) {n m : SimplexCategoryᵒᵖ}
    (φ ψ : basedMapsType K G n) (f : n ⟶ m) (x : K.right.obj m) :
    basedMapsEval (φ + ψ) f x = basedMapsEval φ f x + basedMapsEval ψ f x := rfl

/-- Pointwise scalar-multiplication evaluation formula for `basedMapsType K G n`. -/
@[simp]
lemma basedMapsSimplicialModule_smul_coe_app_apply (K : PointedSSet.{0})
    (G : SimplicialObject (ModuleCat.{0} R)) {n m : SimplexCategoryᵒᵖ} (r : R)
    (φ : basedMapsType K G n) (f : n ⟶ m) (x : K.right.obj m) :
    basedMapsEval (r • φ) f x = r • basedMapsEval φ f x := rfl

/-- Zero-simplex evaluation formula for `basedMapsType K G n`. -/
@[simp]
lemma basedMapsSimplicialModule_zero_coe_app_apply (K : PointedSSet.{0})
    (G : SimplicialObject (ModuleCat.{0} R)) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (x : K.right.obj m) :
    basedMapsEval (0 : basedMapsType K G n) f x = 0 := rfl

/-- Canonical isomorphism identifying the underlying simplicial set of
`basedMapsSimplicialModule K G` with `Map_*(K, G)^un`. -/
@[expose]
def basedMapsForgetIso (K : PointedSSet.{0}) (G : SimplicialObject (ModuleCat.{0} R)) :
    basedMapsSimplicialModule K G ⋙ forget (ModuleCat.{0} R) ≅
      ((PointedSSet.ihom K).obj (simplicialModuleToPointed G)).right :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext _; rfl)

/-- Contravariant precomposition `Map_*(K₂, G) ⟶ Map_*(K₁, G)` on `basedMapsSimplicialModule`
induced by a based morphism `u : K₁ ⟶ K₂`. -/
def basedMapsPre {K₁ K₂ : PointedSSet.{0}} (u : K₁ ⟶ K₂)
    (G : SimplicialObject (ModuleCat.{0} R)) :
    basedMapsSimplicialModule K₂ G ⟶ basedMapsSimplicialModule K₁ G where
  app n := ModuleCat.ofHom (X := basedMapsType K₂ G n) (Y := basedMapsType K₁ G n)
    { toFun := fun φ ↦ basedMapsMk (fun m f x ↦ basedMapsEval φ f (u.right.app m x))
        (fun {m k} g f x ↦ by
          rw [NatTrans.naturality_apply u.right g x, basedMapsEval_naturality])
        (fun m f ↦ by rw [app_point, basedMapsEval_point])
      map_add' _ _ := basedMapsType_ext fun _ _ _ ↦ rfl
      map_smul' _ _ := basedMapsType_ext fun _ _ _ ↦ rfl }
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ basedMapsType_ext fun _ _ _ ↦ rfl

/-- Evaluation of contravariant precomposition `basedMapsPre u G` at a simplex `φ`. -/
lemma basedMapsEval_basedMapsPre_app {K₁ K₂ : PointedSSet.{0}} (u : K₁ ⟶ K₂)
    (G : SimplicialObject (ModuleCat.{0} R)) {n m : SimplexCategoryᵒᵖ}
    (φ : basedMapsType K₂ G n) (f : n ⟶ m) (x : K₁.right.obj m) :
    basedMapsEval (((basedMapsPre u G).app n).hom φ) f x =
      basedMapsEval φ f (u.right.app m x) := by rfl

/-- Evaluation at the `0`-vertex `intervalZero` as a morphism of simplicial `R`-modules
`Map_*(I, G) ⟶ G`. -/
noncomputable def basedMapsEvalZero (G : SimplicialObject (ModuleCat.{0} R)) :
    basedMapsSimplicialModule interval G ⟶ G where
  app n := ModuleCat.ofHom (X := basedMapsType interval G n)
    { toFun := fun φ ↦ basedMapsEval φ (𝟙 n) (intervalZero n)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  naturality n m f := ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ by
    change basedMapsEval φ (f ≫ 𝟙 m) (intervalZero m) =
      (G.map f).hom (basedMapsEval φ (𝟙 n) (intervalZero n))
    rw [Category.comp_id, ← map_intervalZero f, ← basedMapsEval_naturality φ f (𝟙 n),
      Category.id_comp]

/-- Evaluation formula for `basedMapsEvalZero G` on a simplex `φ` in degree `n`. -/
lemma basedMapsEvalZero_app_apply (G : SimplicialObject (ModuleCat.{0} R))
    {n : SimplexCategoryᵒᵖ} (φ : basedMapsType interval G n) :
    ((basedMapsEvalZero G).app n).hom φ = basedMapsEval φ (𝟙 n) (intervalZero n) := by rfl

end SimplicialModules

end PointedSSet

end TauCeti
