module

public import PaperLib.RepresentationTheory.GrothendieckGroup.BlockDecomposition.Cartan
public import TauCeti.CategoryTheory.Exact.Product

/-!
# Categorical Product Equivalences of Module, Finitely Generated, and Projective Categories

For associative unital rings `R₁` and `R₂`, coordinate extension of scalars along `RingHom.fst` and
`RingHom.snd` and external Cartesian product form a canonical equivalence of categories
`ModuleCat (R₁ × R₂) ≌ ModuleCat R₁ × ModuleCat R₂`, restricting to mutually quasi-inverse
conflation-exact equivalences on finitely generated modules
`FGModuleCat (R₁ × R₂) ≌ FGModuleCat R₁ × FGModuleCat R₂` and on finitely generated projective
modules
`(finiteProjectiveModules (R₁ × R₂)).FullSubcategory ≌
  (finiteProjectiveModules R₁).FullSubcategory × (finiteProjectiveModules R₂).FullSubcategory`.

## Main declarations

* `TauCeti.moduleCatProdEquivalence`: categorical equivalence
  `ModuleCat (R₁ × R₂) ≌ ModuleCat R₁ × ModuleCat R₂`.
* `TauCeti.fgModuleCatProdEquivalence`,
  `TauCeti.isConflationExact_fgModuleCatProdEquivalence_functor`,
  `TauCeti.isConflationExact_fgModuleCatProdEquivalence_inverse`: exact equivalence
  `FGModuleCat (R₁ × R₂) ≌ FGModuleCat R₁ × FGModuleCat R₂`.
* `TauCeti.finiteProjectiveModulesProdEquivalence`,
  `TauCeti.isConflationExact_finiteProjectiveModulesProdEquivalence_functor`,
  `TauCeti.isConflationExact_finiteProjectiveModulesProdEquivalence_inverse`: exact equivalence
  `(finiteProjectiveModules (R₁ × R₂)).FullSubcategory ≌
    (finiteProjectiveModules R₁).FullSubcategory × (finiteProjectiveModules R₂).FullSubcategory`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Prod CategoryTheory.ObjectProperty
open scoped ModuleCat.Algebra

universe u

section ProdEquivalence

variable (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]

/-- External Cartesian product functor `ModuleCat R₁ × ModuleCat R₂ ⥤ ModuleCat (R₁ × R₂)`. -/
@[expose] noncomputable def moduleCatProdInverse :
    ModuleCat.{u} R₁ × ModuleCat.{u} R₂ ⥤ ModuleCat.{u} (R₁ × R₂) where
  obj X :=
    ModuleCat.of (R₁ × R₂)
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj X.1) ×
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj X.2))
  map f :=
    ModuleCat.ofHom
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).map f.1).hom.prodMap
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).map f.2).hom)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- Coordinate projection functor `ModuleCat (R₁ × R₂) ⥤ ModuleCat R₁ × ModuleCat R₂` sending `M`
to `(R₁ ⊗_{R₁ × R₂} M, R₂ ⊗_{R₁ × R₂} M)`. -/
@[expose] noncomputable def moduleCatProdFunctor :
    ModuleCat.{u} (R₁ × R₂) ⥤ ModuleCat.{u} R₁ × ModuleCat.{u} R₂ :=
  (BalancedExtension.functor.{u, u, u} (RingHom.fst R₁ R₂)).prod'
    (BalancedExtension.functor.{u, u, u} (RingHom.snd R₁ R₂))

private noncomputable def coordEval {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R →ₙ+* S) (hsec : ∀ s, ι 1 * s = ι (π s) * ι 1)
    (M : Type u) [AddCommGroup M] [Module S M] :
    BalancedExtension π M →+ M := by
  let P : AddSubgroup M :=
    { carrier := { x : M | ι 1 • x = x }
      zero_mem' := smul_zero (ι 1)
      add_mem' := fun hx hy ↦ by change ι 1 • (_ + _) = _; rw [smul_add, hx, hy]
      neg_mem' := fun hx ↦ by change ι 1 • (-_) = _; rw [smul_neg, hx] }
  let _ : Module R P :=
    { smul := fun r x ↦ ⟨ι r • x.1, by
        change ι 1 • (ι r • x.1) = _; rw [← mul_smul, ← map_mul, one_mul]⟩
      one_smul := fun x ↦ Subtype.ext x.2
      mul_smul := fun r s x ↦ Subtype.ext <| by
        change ι (r * s) • x.1 = ι r • (ι s • x.1); rw [map_mul, mul_smul]
      smul_zero := fun r ↦ Subtype.ext (smul_zero (ι r))
      smul_add := fun r x y ↦ Subtype.ext (smul_add (ι r) x.1 y.1)
      add_smul := fun r s x ↦ Subtype.ext <| by
        change ι (r + s) • x.1 = ι r • x.1 + ι s • x.1; rw [map_add, add_smul]
      zero_smul := fun x ↦ Subtype.ext <| by change ι 0 • x.1 = 0; rw [map_zero, zero_smul] }
  let p : M →ₛₗ[π] P :=
    { toFun := fun m ↦ ⟨ι 1 • m, by
        change ι 1 • (ι 1 • m) = _; rw [← mul_smul, ← map_mul, one_mul]⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add (ι 1) x y)
      map_smul' := fun s m ↦ Subtype.ext <| by
        change ι 1 • (s • m) = ι (π s) • (ι 1 • m); rw [← mul_smul, ← mul_smul, hsec s] }
  exact P.subtype.comp (BalancedExtension.lift p).toAddMonoidHom

private lemma coordEval_tmul {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R →ₙ+* S) (hsec : ∀ s, ι 1 * s = ι (π s) * ι 1)
    (M : Type u) [AddCommGroup M] [Module S M] (r : R) (m : M) :
    coordEval π ι hsec M (BalancedExtension.tmul π r m) = ι r • m := by
  simp only [coordEval, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
    LinearMap.toAddMonoidHom_coe, BalancedExtension.lift_tmul]
  change ι r • (ι 1 • m) = ι r • m
  rw [← mul_smul, ← map_mul, mul_one]

private lemma tmul_coordEval_self {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R →ₙ+* S) (hsec : ∀ s, ι 1 * s = ι (π s) * ι 1)
    (hπ : ∀ r, π (ι r) = r) (M : Type u) [AddCommGroup M] [Module S M]
    (u : BalancedExtension π M) :
    BalancedExtension.tmul π 1 (coordEval π ι hsec M u) = u := by
  induction u using BalancedExtension.induction_on with
  | tmul r m => rw [coordEval_tmul, BalancedExtension.tmul_smul, hπ, one_mul]
  | add x y hx hy => rw [map_add, BalancedExtension.tmul_add, hx, hy]

private lemma tmul_coordEval_orthog {R R' S : Type u} [Ring R] [Ring R'] [Ring S]
    (π : S →+* R) (π' : S →+* R') (ι : R →ₙ+* S) (hsec : ∀ s, ι 1 * s = ι (π s) * ι 1)
    (horth : ∀ r, π' (ι r) = 0) (M : Type u) [AddCommGroup M] [Module S M]
    (u : BalancedExtension π M) :
    BalancedExtension.tmul π' 1 (coordEval π ι hsec M u) = 0 := by
  induction u using BalancedExtension.induction_on with
  | tmul r m =>
    rw [coordEval_tmul, BalancedExtension.tmul_smul, horth, mul_zero, BalancedExtension.zero_tmul]
  | add x y hx hy => rw [map_add, BalancedExtension.tmul_add, hx, hy, add_zero]

private noncomputable def moduleCatProdUnitLinearEquiv (M : ModuleCat.{u} (R₁ × R₂)) :
    M ≃ₗ[R₁ × R₂]
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj
          (ModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) M))) ×
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj
          (ModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) M)))) :=
  let B₁ : Type u := (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj
    (ModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) M))
  let B₂ : Type u := (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj
    (ModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) M))
  let ι₁ : R₁ →ₙ+* R₁ × R₂ :=
    { toFun := fun r₁ ↦ (r₁, 0)
      map_zero' := rfl
      map_add' := fun _ _ ↦ by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp }
  let ι₂ : R₂ →ₙ+* R₁ × R₂ :=
    { toFun := fun r₂ ↦ (0, r₂)
      map_zero' := rfl
      map_add' := fun _ _ ↦ by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp }
  have hsec₁ : ∀ s : R₁ × R₂, ι₁ 1 * s = ι₁ (RingHom.fst R₁ R₂ s) * ι₁ 1 := fun s ↦
    Prod.ext (by change 1 * s.1 = s.1 * 1; rw [one_mul, mul_one])
      (by change 0 * s.2 = 0 * 0; rw [zero_mul, zero_mul])
  have hsec₂ : ∀ s : R₁ × R₂, ι₂ 1 * s = ι₂ (RingHom.snd R₁ R₂ s) * ι₂ 1 := fun s ↦
    Prod.ext (by change 0 * s.1 = 0 * 0; rw [zero_mul, zero_mul])
      (by change 1 * s.2 = s.2 * 1; rw [one_mul, mul_one])
  let L₁ := coordEval (RingHom.fst R₁ R₂) ι₁ hsec₁ M
  let L₂ := coordEval (RingHom.snd R₁ R₂) ι₂ hsec₂ M
  { toFun := fun m ↦
      (show B₁ from BalancedExtension.tmul (RingHom.fst R₁ R₂) 1 m,
        show B₂ from BalancedExtension.tmul (RingHom.snd R₁ R₂) 1 m)
    invFun := fun p ↦ L₁ (show BalancedExtension (RingHom.fst R₁ R₂) M from p.1) +
      L₂ (show BalancedExtension (RingHom.snd R₁ R₂) M from p.2)
    left_inv := fun m ↦ by
      dsimp only
      rw [coordEval_tmul, coordEval_tmul, ← add_smul,
        show ι₁ 1 + ι₂ 1 = (1 : R₁ × R₂) from Prod.ext (add_zero 1) (zero_add 1), one_smul]
    right_inv := fun ⟨b₁', b₂'⟩ ↦ by
      dsimp only
      let u₁ : BalancedExtension (RingHom.fst R₁ R₂) M := b₁'
      let u₂ : BalancedExtension (RingHom.snd R₁ R₂) M := b₂'
      exact Prod.ext
        (by change BalancedExtension.tmul _ 1 (L₁ u₁ + L₂ u₂) = u₁
            rw [BalancedExtension.tmul_add,
              tmul_coordEval_self _ ι₁ hsec₁ (fun _ ↦ rfl) M u₁,
              tmul_coordEval_orthog _ _ ι₂ hsec₂ (fun _ ↦ rfl) M u₂, add_zero])
        (by change BalancedExtension.tmul _ 1 (L₁ u₁ + L₂ u₂) = u₂
            rw [BalancedExtension.tmul_add,
              tmul_coordEval_orthog _ _ ι₁ hsec₁ (fun _ ↦ rfl) M u₁,
              tmul_coordEval_self _ ι₂ hsec₂ (fun _ ↦ rfl) M u₂, zero_add])
    map_add' := fun x y ↦ Prod.ext (BalancedExtension.tmul_add 1 x y)
      (BalancedExtension.tmul_add 1 x y)
    map_smul' := fun r m ↦ by
      rw [RingHom.id_apply]
      refine Prod.ext ?_ ?_
      · change BalancedExtension.tmul (RingHom.fst R₁ R₂) 1 (r • m) =
          r • (show B₁ from BalancedExtension.tmul (RingHom.fst R₁ R₂) 1 m)
        rw [ModuleCat.restrictScalars.smul_def (RingHom.fst R₁ R₂) r,
          BalancedExtension.tmul_smul, BalancedExtension.smul_tmul, one_mul, mul_one]
      · change BalancedExtension.tmul (RingHom.snd R₁ R₂) 1 (r • m) =
          r • (show B₂ from BalancedExtension.tmul (RingHom.snd R₁ R₂) 1 m)
        rw [ModuleCat.restrictScalars.smul_def (RingHom.snd R₁ R₂) r,
          BalancedExtension.tmul_smul, BalancedExtension.smul_tmul, one_mul, mul_one] }

private noncomputable def balancedExtensionSplitProjEquiv {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (hπ : ∀ r, π (ι r) = r)
    {Y N : Type u} [AddCommGroup Y] [Module S Y] [AddCommGroup N] [Module R N]
    (fwd : Y →ₛₗ[π] N) (inc : N →+ Y)
    (hfwd_inc : ∀ x, fwd (inc x) = x)
    (hinc_smul : ∀ r x, inc (r • x) = ι r • inc x)
    (hproj : ∀ y, ι 1 • y = inc (fwd y)) :
    BalancedExtension π Y ≃ₗ[R] N :=
  let bwd : N →ₗ[R] BalancedExtension π Y :=
    { toFun := fun x ↦ BalancedExtension.tmul π 1 (inc x)
      map_add' := fun a b ↦ by rw [map_add, BalancedExtension.tmul_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, hinc_smul, BalancedExtension.tmul_smul, hπ, one_mul,
          BalancedExtension.smul_tmul, mul_one] }
  LinearEquiv.ofLinearMap (BalancedExtension.lift fwd) bwd
    (LinearMap.ext fun x ↦ by
      change BalancedExtension.lift fwd (BalancedExtension.tmul π 1 (inc x)) = x
      rw [BalancedExtension.lift_tmul, one_smul, hfwd_inc])
    (BalancedExtension.hom_ext fun y ↦ by
      change BalancedExtension.tmul π 1
        (inc (BalancedExtension.lift fwd (BalancedExtension.tmul π 1 y))) = _
      rw [BalancedExtension.lift_tmul, one_smul, ← hproj, BalancedExtension.tmul_smul, hπ 1,
        one_mul]
      rfl)

private noncomputable def moduleCatProdCounitFstEquiv (X : ModuleCat.{u} R₁ × ModuleCat.{u} R₂) :
    BalancedExtension (RingHom.fst R₁ R₂)
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj X.1) ×
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj X.2)) ≃ₗ[R₁] X.1 :=
  balancedExtensionSplitProjEquiv (RingHom.fst R₁ R₂) (fun r₁ ↦ (r₁, 0)) (fun _ ↦ rfl)
    { toFun := Prod.fst, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r p ↦ ModuleCat.restrictScalars.smul_def (RingHom.fst R₁ R₂) r p.1 }
    (AddMonoidHom.inl _ _) (fun _ ↦ rfl)
    (fun r₁ _ ↦ Prod.ext
      (ModuleCat.restrictScalars.smul_def (RingHom.fst R₁ R₂) (r₁, 0) _).symm (smul_zero _).symm)
    (fun ⟨p₁, p₂⟩ ↦ Prod.ext
      ((ModuleCat.restrictScalars.smul_def (RingHom.fst R₁ R₂) (1, 0) p₁).trans (one_smul _ _))
      ((ModuleCat.restrictScalars.smul_def (RingHom.snd R₁ R₂) (1, 0) p₂).trans (zero_smul _ _)))

private noncomputable def moduleCatProdCounitSndEquiv (X : ModuleCat.{u} R₁ × ModuleCat.{u} R₂) :
    BalancedExtension (RingHom.snd R₁ R₂)
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj X.1) ×
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj X.2)) ≃ₗ[R₂] X.2 :=
  balancedExtensionSplitProjEquiv (RingHom.snd R₁ R₂) (fun r₂ ↦ (0, r₂)) (fun _ ↦ rfl)
    { toFun := Prod.snd, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r p ↦ ModuleCat.restrictScalars.smul_def (RingHom.snd R₁ R₂) r p.2 }
    (AddMonoidHom.inr _ _) (fun _ ↦ rfl)
    (fun r₂ _ ↦ Prod.ext (smul_zero _).symm
      (ModuleCat.restrictScalars.smul_def (RingHom.snd R₁ R₂) (0, r₂) _).symm)
    (fun ⟨p₁, p₂⟩ ↦ Prod.ext
      ((ModuleCat.restrictScalars.smul_def (RingHom.fst R₁ R₂) (0, 1) p₁).trans (zero_smul _ _))
      ((ModuleCat.restrictScalars.smul_def (RingHom.snd R₁ R₂) (0, 1) p₂).trans (one_smul _ _)))

/-- Object action of `TauCeti.moduleCatProdInverse` as the external Cartesian product of scalar
restrictions. -/
@[simp, grind =]
theorem moduleCatProdInverse_obj (X : ModuleCat.{u} R₁ × ModuleCat.{u} R₂) :
    (moduleCatProdInverse R₁ R₂).obj X =
      ModuleCat.of (R₁ × R₂)
        (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj X.1) ×
          ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj X.2)) := (rfl)

/-- Morphism action of `TauCeti.moduleCatProdInverse` as `LinearMap.prodMap` of restricted maps. -/
@[simp, grind =]
theorem moduleCatProdInverse_map_hom {X Y : ModuleCat.{u} R₁ × ModuleCat.{u} R₂} (f : X ⟶ Y) :
    ((moduleCatProdInverse R₁ R₂).map f).hom =
      ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).map f.1).hom.prodMap
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).map f.2).hom := (rfl)

/-- Definitional expansion of `TauCeti.moduleCatProdFunctor`. -/
theorem moduleCatProdFunctor_def :
    moduleCatProdFunctor R₁ R₂ =
      (BalancedExtension.functor.{u, u, u} (RingHom.fst R₁ R₂)).prod'
        (BalancedExtension.functor.{u, u, u} (RingHom.snd R₁ R₂)) := (rfl)

/-- First coordinate of `(moduleCatProdFunctor R₁ R₂).obj M`. -/
@[simp, grind =]
theorem moduleCatProdFunctor_obj_fst (M : ModuleCat.{u} (R₁ × R₂)) :
    ((moduleCatProdFunctor R₁ R₂).obj M).1 =
      (BalancedExtension.functor.{u, u, u} (RingHom.fst R₁ R₂)).obj M := (rfl)

/-- Second coordinate of `(moduleCatProdFunctor R₁ R₂).obj M`. -/
@[simp, grind =]
theorem moduleCatProdFunctor_obj_snd (M : ModuleCat.{u} (R₁ × R₂)) :
    ((moduleCatProdFunctor R₁ R₂).obj M).2 =
      (BalancedExtension.functor.{u, u, u} (RingHom.snd R₁ R₂)).obj M := (rfl)

/-- **Canonical equivalence of module categories**
`ModuleCat (R₁ × R₂) ≌ ModuleCat R₁ × ModuleCat R₂`. -/
noncomputable def moduleCatProdEquivalence :
    ModuleCat.{u} (R₁ × R₂) ≌ ModuleCat.{u} R₁ × ModuleCat.{u} R₂ :=
  CategoryTheory.Equivalence.mk (moduleCatProdFunctor R₁ R₂) (moduleCatProdInverse R₁ R₂)
    (NatIso.ofComponents
      (fun M ↦ (moduleCatProdUnitLinearEquiv R₁ R₂ M).toModuleIso)
      (fun {M N} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ Prod.ext
        (BalancedExtension.map_tmul (f := RingHom.fst R₁ R₂) f.hom 1 m).symm
        (BalancedExtension.map_tmul (f := RingHom.snd R₁ R₂) f.hom 1 m).symm))
    (NatIso.ofComponents
      (fun X ↦ Iso.prod (moduleCatProdCounitFstEquiv R₁ R₂ X).toModuleIso
        (moduleCatProdCounitSndEquiv R₁ R₂ X).toModuleIso)
      (fun {X Y} f ↦
        let gXY :
            (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj X.1) ×
              ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj X.2)) →ₗ[R₁ × R₂]
            (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj Y.1) ×
              ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj Y.2)) :=
          ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).map f.1).hom.prodMap
            ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).map f.2).hom
        Prod.hom_ext
          (ModuleCat.hom_ext <| BalancedExtension.hom_ext fun ⟨p₁, p₂⟩ ↦ by
            change moduleCatProdCounitFstEquiv R₁ R₂ Y
                (BalancedExtension.map (RingHom.fst R₁ R₂) gXY
                  (BalancedExtension.tmul _ 1 (p₁, p₂))) =
              f.1.hom (moduleCatProdCounitFstEquiv R₁ R₂ X (BalancedExtension.tmul _ 1 (p₁, p₂)))
            rw [BalancedExtension.map_tmul]
            change BalancedExtension.lift _ (BalancedExtension.tmul _ 1 _) =
              f.1.hom (BalancedExtension.lift _ (BalancedExtension.tmul _ 1 _))
            rw [BalancedExtension.lift_tmul, BalancedExtension.lift_tmul, one_smul, one_smul]
            rfl)
          (ModuleCat.hom_ext <| BalancedExtension.hom_ext fun ⟨p₁, p₂⟩ ↦ by
            change moduleCatProdCounitSndEquiv R₁ R₂ Y
                (BalancedExtension.map (RingHom.snd R₁ R₂) gXY
                  (BalancedExtension.tmul _ 1 (p₁, p₂))) =
              f.2.hom (moduleCatProdCounitSndEquiv R₁ R₂ X (BalancedExtension.tmul _ 1 (p₁, p₂)))
            rw [BalancedExtension.map_tmul]
            change BalancedExtension.lift _ (BalancedExtension.tmul _ 1 _) =
              f.2.hom (BalancedExtension.lift _ (BalancedExtension.tmul _ 1 _))
            rw [BalancedExtension.lift_tmul, BalancedExtension.lift_tmul, one_smul, one_smul]
            rfl)))

/-- Forward functor of `TauCeti.moduleCatProdEquivalence` is `TauCeti.moduleCatProdFunctor`. -/
@[simp, grind =]
theorem moduleCatProdEquivalence_functor :
    (moduleCatProdEquivalence R₁ R₂).functor = moduleCatProdFunctor R₁ R₂ := (rfl)

/-- Inverse functor of `TauCeti.moduleCatProdEquivalence` is `TauCeti.moduleCatProdInverse`. -/
@[simp, grind =]
theorem moduleCatProdEquivalence_inverse :
    (moduleCatProdEquivalence R₁ R₂).inverse = moduleCatProdInverse R₁ R₂ := (rfl)

private instance instAdditiveModuleCatProdInverse :
    (moduleCatProdInverse R₁ R₂).Additive where
  map_add := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

private def fullyFaithfulProdι {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (P₁ : ObjectProperty C₁) (P₂ : ObjectProperty C₂) :
    (P₁.ι.prod P₂.ι).FullyFaithful where
  preimage f := P₁.homMk f.1 ×ₘ P₂.homMk f.2

private noncomputable def fullSubcategoryProdEquivalence
    (P : ObjectProperty (ModuleCat.{u} (R₁ × R₂)))
    (P₁ : ObjectProperty (ModuleCat.{u} R₁))
    (P₂ : ObjectProperty (ModuleCat.{u} R₂))
    (F : P.FullSubcategory ⥤ P₁.FullSubcategory × P₂.FullSubcategory)
    (G : P₁.FullSubcategory × P₂.FullSubcategory ⥤ P.FullSubcategory)
    (α : F ⋙ (P₁.ι.prod P₂.ι) ≅ P.ι ⋙ (moduleCatProdEquivalence R₁ R₂).functor)
    (β : G ⋙ P.ι ≅ (P₁.ι.prod P₂.ι) ⋙ (moduleCatProdEquivalence R₁ R₂).inverse) :
    P.FullSubcategory ≌ P₁.FullSubcategory × P₂.FullSubcategory :=
  let E := moduleCatProdEquivalence R₁ R₂
  let I := P.ι
  let J := P₁.ι.prod P₂.ι
  CategoryTheory.Equivalence.mk F G
    ((P.fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.leftUnitor I ≪≫ (Functor.rightUnitor I).symm ≪≫
        Functor.isoWhiskerLeft I E.unitIso ≪≫
        (Functor.associator I E.functor E.inverse).symm ≪≫
        Functor.isoWhiskerRight α.symm E.inverse ≪≫
        Functor.associator F J E.inverse ≪≫
        Functor.isoWhiskerLeft F β.symm ≪≫
        (Functor.associator F G I).symm))
    (((fullyFaithfulProdι P₁ P₂).whiskeringRight _).preimageIso
      (Functor.associator G F J ≪≫
        Functor.isoWhiskerLeft G α ≪≫
        (Functor.associator G I E.functor).symm ≪≫
        Functor.isoWhiskerRight β E.functor ≪≫
        Functor.associator J E.inverse E.functor ≪≫
        Functor.isoWhiskerLeft J E.counitIso ≪≫
        Functor.rightUnitor J ≪≫
        (Functor.leftUnitor J).symm))

private noncomputable def prodFunctorCompιIso
    {P : ObjectProperty (ModuleCat.{u} (R₁ × R₂))}
    {P₁ : ObjectProperty (ModuleCat.{u} R₁)} {P₂ : ObjectProperty (ModuleCat.{u} R₂)}
    {F₁ : P.FullSubcategory ⥤ P₁.FullSubcategory} {F₂ : P.FullSubcategory ⥤ P₂.FullSubcategory}
    (hobj₁ : ∀ M, (F₁.obj M).obj = ModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) M.obj))
    (hmap₁ : ∀ {M N} (f : M ⟶ N), (F₁.map f).hom =
      eqToHom (hobj₁ M) ≫ ModuleCat.ofHom (BalancedExtension.map (RingHom.fst R₁ R₂) f.hom.hom) ≫
        eqToHom (hobj₁ N).symm)
    (hobj₂ : ∀ M, (F₂.obj M).obj = ModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) M.obj))
    (hmap₂ : ∀ {M N} (f : M ⟶ N), (F₂.map f).hom =
      eqToHom (hobj₂ M) ≫ ModuleCat.ofHom (BalancedExtension.map (RingHom.snd R₁ R₂) f.hom.hom) ≫
        eqToHom (hobj₂ N).symm) :
    F₁.prod' F₂ ⋙ (P₁.ι.prod P₂.ι) ≅ P.ι ⋙ (moduleCatProdEquivalence R₁ R₂).functor :=
  NatIso.ofComponents (fun M ↦ Iso.prod (eqToIso (hobj₁ M)) (eqToIso (hobj₂ M))) fun f ↦
    Prod.hom_ext
      (by change (F₁.map f).hom ≫ eqToHom (hobj₁ _) = _
          rw [hmap₁, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rfl)
      (by change (F₂.map f).hom ≫ eqToHom (hobj₂ _) = _
          rw [hmap₂, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rfl)

/-- Coordinate projection functor `FGModuleCat (R₁ × R₂) ⥤ FGModuleCat R₁ × FGModuleCat R₂`. -/
@[expose] noncomputable def fgModuleCatProdFunctor :
    FGModuleCat.{u} (R₁ × R₂) ⥤ FGModuleCat.{u} R₁ × FGModuleCat.{u} R₂ :=
  (splitExtendFG (RingHom.fst R₁ R₂)).prod' (splitExtendFG (RingHom.snd R₁ R₂))

/-- Definitional expansion of `TauCeti.fgModuleCatProdFunctor`. -/
theorem fgModuleCatProdFunctor_def :
    fgModuleCatProdFunctor R₁ R₂ =
      (splitExtendFG (RingHom.fst R₁ R₂)).prod' (splitExtendFG (RingHom.snd R₁ R₂)) := (rfl)

/-- First coordinate of `(fgModuleCatProdFunctor R₁ R₂).obj M`. -/
@[simp, grind =]
theorem fgModuleCatProdFunctor_obj_fst (M : FGModuleCat.{u} (R₁ × R₂)) :
    ((fgModuleCatProdFunctor R₁ R₂).obj M).1 =
      (splitExtendFG (RingHom.fst R₁ R₂)).obj M := (rfl)

/-- Second coordinate of `(fgModuleCatProdFunctor R₁ R₂).obj M`. -/
@[simp, grind =]
theorem fgModuleCatProdFunctor_obj_snd (M : FGModuleCat.{u} (R₁ × R₂)) :
    ((fgModuleCatProdFunctor R₁ R₂).obj M).2 =
      (splitExtendFG (RingHom.snd R₁ R₂)).obj M := (rfl)

/-- External Cartesian product functor `FGModuleCat R₁ × FGModuleCat R₂ ⥤ FGModuleCat (R₁ × R₂)`. -/
@[expose] noncomputable def fgModuleCatProdInverse :
    FGModuleCat.{u} R₁ × FGModuleCat.{u} R₂ ⥤ FGModuleCat.{u} (R₁ × R₂) :=
  (ModuleCat.isFG (R₁ × R₂)).lift
    (((ModuleCat.isFG R₁).ι.prod (ModuleCat.isFG R₂).ι) ⋙ moduleCatProdInverse R₁ R₂)
    fun N ↦ Eq.mp (congrArg (ModuleCat.isFG (R₁ × R₂)) (fgModuleCatProdObj_obj N.1 N.2))
      (fgModuleCatProdObj N.1 N.2).property

/-- Object action of `TauCeti.fgModuleCatProdInverse` as `TauCeti.fgModuleCatProdObj`. -/
@[simp, grind =]
theorem fgModuleCatProdInverse_obj (N : FGModuleCat.{u} R₁ × FGModuleCat.{u} R₂) :
    (fgModuleCatProdInverse R₁ R₂).obj N = fgModuleCatProdObj N.1 N.2 :=
  ObjectProperty.FullSubcategory.ext (fgModuleCatProdObj_obj N.1 N.2).symm

private noncomputable def fgModuleCatProdFunctorCompιIso :
    fgModuleCatProdFunctor R₁ R₂ ⋙ ((ModuleCat.isFG R₁).ι.prod (ModuleCat.isFG R₂).ι) ≅
      (ModuleCat.isFG (R₁ × R₂)).ι ⋙ (moduleCatProdEquivalence R₁ R₂).functor :=
  prodFunctorCompιIso R₁ R₂
    (splitExtendFG_obj_obj (RingHom.fst R₁ R₂)) (splitExtendFG_map_hom (RingHom.fst R₁ R₂))
    (splitExtendFG_obj_obj (RingHom.snd R₁ R₂)) (splitExtendFG_map_hom (RingHom.snd R₁ R₂))

private noncomputable def fgModuleCatProdInverseCompιIso :
    fgModuleCatProdInverse R₁ R₂ ⋙ (ModuleCat.isFG (R₁ × R₂)).ι ≅
      ((ModuleCat.isFG R₁).ι.prod (ModuleCat.isFG R₂).ι) ⋙
        (moduleCatProdEquivalence R₁ R₂).inverse :=
  (ModuleCat.isFG (R₁ × R₂)).liftCompιIso _ _

/-- **Canonical categorical equivalence `mod(R₁ × R₂) ≌ mod R₁ × mod R₂`.** -/
noncomputable def fgModuleCatProdEquivalence :
    FGModuleCat.{u} (R₁ × R₂) ≌ FGModuleCat.{u} R₁ × FGModuleCat.{u} R₂ :=
  let hE := fullSubcategoryProdEquivalence R₁ R₂
    (ModuleCat.isFG (R₁ × R₂)) (ModuleCat.isFG R₁) (ModuleCat.isFG R₂)
    (fgModuleCatProdFunctor R₁ R₂) (fgModuleCatProdInverse R₁ R₂)
    (fgModuleCatProdFunctorCompιIso R₁ R₂) (fgModuleCatProdInverseCompιIso R₁ R₂)
  { functor := fgModuleCatProdFunctor R₁ R₂
    inverse := fgModuleCatProdInverse R₁ R₂
    unitIso := hE.unitIso
    counitIso := hE.counitIso
    functor_unitIso_comp := hE.functor_unitIso_comp }

/-- Forward functor of `TauCeti.fgModuleCatProdEquivalence` is `TauCeti.fgModuleCatProdFunctor`. -/
@[simp, grind =]
theorem fgModuleCatProdEquivalence_functor :
    (fgModuleCatProdEquivalence R₁ R₂).functor = fgModuleCatProdFunctor R₁ R₂ := (rfl)

/-- Inverse functor of `TauCeti.fgModuleCatProdEquivalence` is `TauCeti.fgModuleCatProdInverse`. -/
@[simp, grind =]
theorem fgModuleCatProdEquivalence_inverse :
    (fgModuleCatProdEquivalence R₁ R₂).inverse = fgModuleCatProdInverse R₁ R₂ := (rfl)

/-- First component of `fgModuleCatProdEquivalence.functor`. -/
theorem fgModuleCatProdEquivalence_functor_fst (M : FGModuleCat.{u} (R₁ × R₂)) :
    ((fgModuleCatProdEquivalence R₁ R₂).functor.obj M).1 =
      (splitExtendFG (RingHom.fst R₁ R₂)).obj M := (rfl)

/-- Second component of `fgModuleCatProdEquivalence.functor`. -/
theorem fgModuleCatProdEquivalence_functor_snd (M : FGModuleCat.{u} (R₁ × R₂)) :
    ((fgModuleCatProdEquivalence R₁ R₂).functor.obj M).2 =
      (splitExtendFG (RingHom.snd R₁ R₂)).obj M := (rfl)

/-- Object action of `fgModuleCatProdEquivalence.inverse`. -/
theorem fgModuleCatProdEquivalence_inverse_obj
    (N : FGModuleCat.{u} R₁ × FGModuleCat.{u} R₂) :
    (fgModuleCatProdEquivalence R₁ R₂).inverse.obj N = fgModuleCatProdObj N.1 N.2 :=
  fgModuleCatProdInverse_obj R₁ R₂ N

/-- `fgModuleCatProdEquivalence.functor` is additive. -/
instance instAdditiveFGModuleCatProdEquivalenceFunctor :
    (fgModuleCatProdEquivalence R₁ R₂).functor.Additive where
  map_add := Prod.hom_ext
    ((splitExtendFG (RingHom.fst R₁ R₂)).map_add)
    ((splitExtendFG (RingHom.snd R₁ R₂)).map_add)

/-- `fgModuleCatProdEquivalence.inverse` is additive. -/
instance instAdditiveFGModuleCatProdEquivalenceInverse :
    (fgModuleCatProdEquivalence R₁ R₂).inverse.Additive :=
  have : ((fgModuleCatProdEquivalence R₁ R₂).inverse ⋙ (ModuleCat.isFG (R₁ × R₂)).ι).Additive :=
    inferInstanceAs
      ((((ModuleCat.isFG R₁).ι.prod (ModuleCat.isFG R₂).ι) ⋙ moduleCatProdInverse R₁ R₂).Additive)
  Functor.additive_of_comp_faithful _ (ModuleCat.isFG (R₁ × R₂)).ι

/-- **Forward conflation-exactness of `fgModuleCatProdEquivalence`.** -/
theorem isConflationExact_fgModuleCatProdEquivalence_functor :
    (finiteModulesExactStructure (R₁ × R₂)).IsConflationExact
      ((finiteModulesExactStructure R₁).prod (finiteModulesExactStructure R₂))
      (fgModuleCatProdEquivalence R₁ R₂).functor where
  map_conflation {S} hS := by
    rw [ExactStructure.prod_conflation_iff]
    have h₁ := (isConflationExact_splitExtendFG (RingHom.fst R₁ R₂)
      (fun r₁ ↦ (r₁, 0)) (by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
      (fun _ _ ↦ by ext <;> simp) (fun _ ↦ rfl) (fun _ ↦ by ext <;> simp)).map_conflation hS
    have h₂ := (isConflationExact_splitExtendFG (RingHom.snd R₁ R₂)
      (fun r₂ ↦ (0, r₂)) (by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
      (fun _ _ ↦ by ext <;> simp) (fun _ ↦ rfl) (fun _ ↦ by ext <;> simp)).map_conflation hS
    exact ⟨h₁, h₂⟩

/-- **Inverse conflation-exactness of `fgModuleCatProdEquivalence`.** -/
theorem isConflationExact_fgModuleCatProdEquivalence_inverse :
    ((finiteModulesExactStructure R₁).prod (finiteModulesExactStructure R₂)).IsConflationExact
      (finiteModulesExactStructure (R₁ × R₂))
      (fgModuleCatProdEquivalence R₁ R₂).inverse where
  map_conflation {S} hS := by
    rw [ExactStructure.prod_conflation_iff] at hS
    rcases hS with ⟨h₁, h₂⟩
    rw [finiteModulesExactStructure_conflation_iff] at h₁ h₂ ⊢
    let α := fgModuleCatProdInverseCompιIso R₁ R₂
    rw [← ShortComplex.map_comp]
    refine ShortComplex.shortExact_of_iso (S.mapNatIso α.symm) ?_
    have hinj₁ : Function.Injective (S.map (CategoryTheory.Prod.fst _ _)).f.hom.hom :=
      h₁.moduleCat_injective_f
    have hsurj₁ : Function.Surjective (S.map (CategoryTheory.Prod.fst _ _)).g.hom.hom :=
      h₁.moduleCat_surjective_g
    have hex₁ : Function.Exact (S.map (CategoryTheory.Prod.fst _ _)).f.hom.hom
        (S.map (CategoryTheory.Prod.fst _ _)).g.hom.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h₁.exact
    have hinj₂ : Function.Injective (S.map (CategoryTheory.Prod.snd _ _)).f.hom.hom :=
      h₂.moduleCat_injective_f
    have hsurj₂ : Function.Surjective (S.map (CategoryTheory.Prod.snd _ _)).g.hom.hom :=
      h₂.moduleCat_surjective_g
    have hex₂ : Function.Exact (S.map (CategoryTheory.Prod.snd _ _)).f.hom.hom
        (S.map (CategoryTheory.Prod.snd _ _)).g.hom.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h₂.exact
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · rintro ⟨y₁, y₂⟩
      refine ⟨fun hy ↦ ?_, fun ⟨⟨x₁, x₂⟩, hx⟩ ↦ ?_⟩
      · obtain ⟨x₁, hx₁⟩ := (hex₁ y₁).mp (Prod.ext_iff.mp hy).1
        obtain ⟨x₂, hx₂⟩ := (hex₂ y₂).mp (Prod.ext_iff.mp hy).2
        exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩
      · have hx₁ : (S.map (CategoryTheory.Prod.fst _ _)).f.hom.hom x₁ = y₁ := (Prod.ext_iff.mp hx).1
        have hx₂ : (S.map (CategoryTheory.Prod.snd _ _)).f.hom.hom x₂ = y₂ := (Prod.ext_iff.mp hx).2
        exact Prod.ext (hx₁ ▸ hex₁.apply_apply_eq_zero x₁) (hx₂ ▸ hex₂.apply_apply_eq_zero x₂)
    · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
      exact Prod.ext (hinj₁ (Prod.ext_iff.mp hab).1) (hinj₂ (Prod.ext_iff.mp hab).2)
    · rintro ⟨z₁, z₂⟩
      obtain ⟨y₁, hy₁⟩ := hsurj₁ z₁
      obtain ⟨y₂, hy₂⟩ := hsurj₂ z₂
      exact ⟨(y₁, y₂), Prod.ext hy₁ hy₂⟩

/-- Coordinate projection functor on finitely generated projective modules over `R₁ × R₂`. -/
@[expose] noncomputable def finiteProjectiveModulesProdFunctor :
    (finiteProjectiveModules (R₁ × R₂)).FullSubcategory ⥤
      (finiteProjectiveModules R₁).FullSubcategory ×
        (finiteProjectiveModules R₂).FullSubcategory :=
  (RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars.prod'
    (RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars

/-- Definitional expansion of `TauCeti.finiteProjectiveModulesProdFunctor`. -/
theorem finiteProjectiveModulesProdFunctor_def :
    finiteProjectiveModulesProdFunctor R₁ R₂ =
      (RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars.prod'
        (RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars := (rfl)

/-- First coordinate of `(finiteProjectiveModulesProdFunctor R₁ R₂).obj P`. -/
@[simp, grind =]
theorem finiteProjectiveModulesProdFunctor_obj_fst
    (P : (finiteProjectiveModules (R₁ × R₂)).FullSubcategory) :
    ((finiteProjectiveModulesProdFunctor R₁ R₂).obj P).1 =
      (RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars.obj P := (rfl)

/-- Second coordinate of `(finiteProjectiveModulesProdFunctor R₁ R₂).obj P`. -/
@[simp, grind =]
theorem finiteProjectiveModulesProdFunctor_obj_snd
    (P : (finiteProjectiveModules (R₁ × R₂)).FullSubcategory) :
    ((finiteProjectiveModulesProdFunctor R₁ R₂).obj P).2 =
      (RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars.obj P := (rfl)

/-- External Cartesian product functor on finitely generated projective modules over `R₁` and
`R₂`. -/
@[expose] noncomputable def finiteProjectiveModulesProdInverse :
    (finiteProjectiveModules R₁).FullSubcategory ×
      (finiteProjectiveModules R₂).FullSubcategory ⥤
        (finiteProjectiveModules (R₁ × R₂)).FullSubcategory :=
  (finiteProjectiveModules (R₁ × R₂)).lift
    (((finiteProjectiveModules R₁).ι.prod (finiteProjectiveModules R₂).ι) ⋙
      moduleCatProdInverse R₁ R₂)
    fun P ↦ Eq.mp
      (congrArg (finiteProjectiveModules (R₁ × R₂)) (finiteProjectiveModulesProdObj_obj P.1 P.2))
      (finiteProjectiveModulesProdObj P.1 P.2).property

/-- Object action of `TauCeti.finiteProjectiveModulesProdInverse` as
`TauCeti.finiteProjectiveModulesProdObj`. -/
@[simp, grind =]
theorem finiteProjectiveModulesProdInverse_obj
    (P : (finiteProjectiveModules R₁).FullSubcategory ×
      (finiteProjectiveModules R₂).FullSubcategory) :
    (finiteProjectiveModulesProdInverse R₁ R₂).obj P =
      finiteProjectiveModulesProdObj P.1 P.2 :=
  ObjectProperty.FullSubcategory.ext (finiteProjectiveModulesProdObj_obj P.1 P.2).symm

private noncomputable def finiteProjectiveModulesProdFunctorCompιIso :
    finiteProjectiveModulesProdFunctor R₁ R₂ ⋙
        ((finiteProjectiveModules R₁).ι.prod (finiteProjectiveModules R₂).ι) ≅
      (finiteProjectiveModules (R₁ × R₂)).ι ⋙ (moduleCatProdEquivalence R₁ R₂).functor :=
  prodFunctorCompιIso R₁ R₂
    (RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars_obj_obj
    (RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars_map_hom
    (RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars_obj_obj
    (RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars_map_hom

private noncomputable def finiteProjectiveModulesProdInverseCompιIso :
    finiteProjectiveModulesProdInverse R₁ R₂ ⋙ (finiteProjectiveModules (R₁ × R₂)).ι ≅
      ((finiteProjectiveModules R₁).ι.prod (finiteProjectiveModules R₂).ι) ⋙
        (moduleCatProdEquivalence R₁ R₂).inverse :=
  (finiteProjectiveModules (R₁ × R₂)).liftCompιIso _ _

/-- **Canonical categorical equivalence `proj(R₁ × R₂) ≌ proj R₁ × proj R₂`.** -/
noncomputable def finiteProjectiveModulesProdEquivalence :
    (finiteProjectiveModules (R₁ × R₂)).FullSubcategory ≌
      (finiteProjectiveModules R₁).FullSubcategory ×
        (finiteProjectiveModules R₂).FullSubcategory :=
  let hE := fullSubcategoryProdEquivalence R₁ R₂
    (finiteProjectiveModules (R₁ × R₂))
    (finiteProjectiveModules R₁) (finiteProjectiveModules R₂)
    (finiteProjectiveModulesProdFunctor R₁ R₂)
    (finiteProjectiveModulesProdInverse R₁ R₂)
    (finiteProjectiveModulesProdFunctorCompιIso R₁ R₂)
    (finiteProjectiveModulesProdInverseCompιIso R₁ R₂)
  { functor := finiteProjectiveModulesProdFunctor R₁ R₂
    inverse := finiteProjectiveModulesProdInverse R₁ R₂
    unitIso := hE.unitIso
    counitIso := hE.counitIso
    functor_unitIso_comp := hE.functor_unitIso_comp }

/-- Forward functor of `TauCeti.finiteProjectiveModulesProdEquivalence` is
`TauCeti.finiteProjectiveModulesProdFunctor`. -/
@[simp, grind =]
theorem finiteProjectiveModulesProdEquivalence_functor :
    (finiteProjectiveModulesProdEquivalence R₁ R₂).functor =
      finiteProjectiveModulesProdFunctor R₁ R₂ := (rfl)

/-- Inverse functor of `TauCeti.finiteProjectiveModulesProdEquivalence` is
`TauCeti.finiteProjectiveModulesProdInverse`. -/
@[simp, grind =]
theorem finiteProjectiveModulesProdEquivalence_inverse :
    (finiteProjectiveModulesProdEquivalence R₁ R₂).inverse =
      finiteProjectiveModulesProdInverse R₁ R₂ := (rfl)

/-- First component of `finiteProjectiveModulesProdEquivalence.functor`. -/
theorem finiteProjectiveModulesProdEquivalence_functor_fst
    (P : (finiteProjectiveModules (R₁ × R₂)).FullSubcategory) :
    ((finiteProjectiveModulesProdEquivalence R₁ R₂).functor.obj P).1 =
      (RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars.obj P := (rfl)

/-- Second component of `finiteProjectiveModulesProdEquivalence.functor`. -/
theorem finiteProjectiveModulesProdEquivalence_functor_snd
    (P : (finiteProjectiveModules (R₁ × R₂)).FullSubcategory) :
    ((finiteProjectiveModulesProdEquivalence R₁ R₂).functor.obj P).2 =
      (RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars.obj P := (rfl)

/-- Object action of `finiteProjectiveModulesProdEquivalence.inverse`. -/
theorem finiteProjectiveModulesProdEquivalence_inverse_obj
    (P : (finiteProjectiveModules R₁).FullSubcategory ×
      (finiteProjectiveModules R₂).FullSubcategory) :
    (finiteProjectiveModulesProdEquivalence R₁ R₂).inverse.obj P =
      finiteProjectiveModulesProdObj P.1 P.2 :=
  finiteProjectiveModulesProdInverse_obj R₁ R₂ P

/-- `finiteProjectiveModulesProdEquivalence.functor` is additive. -/
instance instAdditiveFiniteProjectiveModulesProdEquivalenceFunctor :
    (finiteProjectiveModulesProdEquivalence R₁ R₂).functor.Additive where
  map_add := Prod.hom_ext
    ((RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars.map_add)
    ((RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars.map_add)

/-- `finiteProjectiveModulesProdEquivalence.inverse` is additive. -/
instance instAdditiveFiniteProjectiveModulesProdEquivalenceInverse :
    (finiteProjectiveModulesProdEquivalence R₁ R₂).inverse.Additive :=
  have : ((finiteProjectiveModulesProdEquivalence R₁ R₂).inverse ⋙
      (finiteProjectiveModules (R₁ × R₂)).ι).Additive :=
    inferInstanceAs
      ((((finiteProjectiveModules R₁).ι.prod (finiteProjectiveModules R₂).ι) ⋙
        moduleCatProdInverse R₁ R₂).Additive)
  Functor.additive_of_comp_faithful _ (finiteProjectiveModules (R₁ × R₂)).ι

/-- **Forward conflation-exactness of `finiteProjectiveModulesProdEquivalence`.** -/
theorem isConflationExact_finiteProjectiveModulesProdEquivalence_functor :
    (finiteProjectiveModulesExactStructure (R₁ × R₂)).IsConflationExact
      ((finiteProjectiveModulesExactStructure R₁).prod
        (finiteProjectiveModulesExactStructure R₂))
      (finiteProjectiveModulesProdEquivalence R₁ R₂).functor where
  map_conflation {S} hS := by
    rw [ExactStructure.prod_conflation_iff]
    exact ⟨(RingHom.fst R₁ R₂).isConflationExact_finiteProjectiveModulesExtendScalars.map_conflation
        hS,
      (RingHom.snd R₁ R₂).isConflationExact_finiteProjectiveModulesExtendScalars.map_conflation hS⟩

/-- **Inverse conflation-exactness of `finiteProjectiveModulesProdEquivalence`.** -/
theorem isConflationExact_finiteProjectiveModulesProdEquivalence_inverse :
    ((finiteProjectiveModulesExactStructure R₁).prod
      (finiteProjectiveModulesExactStructure R₂)).IsConflationExact
      (finiteProjectiveModulesExactStructure (R₁ × R₂))
      (finiteProjectiveModulesProdEquivalence R₁ R₂).inverse where
  map_conflation {S} hS := by
    rw [ExactStructure.prod_conflation_iff] at hS
    rcases hS with ⟨h₁, h₂⟩
    rw [finiteProjectiveModulesExactStructure_eq_split, ExactStructure.split_conflation] at h₁ h₂ ⊢
    obtain ⟨s₁⟩ := h₁
    obtain ⟨s₂⟩ := h₂
    have hs : Nonempty S.Splitting :=
      ⟨{ r := s₁.r ×ₘ s₂.r
         s := s₁.s ×ₘ s₂.s
         f_r := Prod.hom_ext s₁.f_r s₂.f_r
         s_g := Prod.hom_ext s₁.s_g s₂.s_g
         id := Prod.hom_ext s₁.id s₂.id }⟩
    obtain ⟨s⟩ := hs
    exact ⟨s.map (finiteProjectiveModulesProdEquivalence R₁ R₂).inverse⟩

end ProdEquivalence

end TauCeti
