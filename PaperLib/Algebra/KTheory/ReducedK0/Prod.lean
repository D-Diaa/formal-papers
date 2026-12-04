module

public import PaperLib.Algebra.KTheory.ReducedK0.Basic

import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent

/-!
# Product Additivity of Projective `K₀` and Nontriviality of `K̃₀(ℤ × ℤ)`

For associative unital rings `R₁` and `R₂`, extension of scalars along the coordinate projections
`R₁ × R₂ →+* R₁` and `R₁ × R₂ →+* R₂` induces a canonical isomorphism
`K₀(R₁ × R₂) ≃+ K₀(R₁) × K₀(R₂)`, with inverse sending `([P₁], [P₂])` to `[P₁ × P₂]`.
Specializing to `R₁ = R₂ = ℤ` yields `K̃₀(ℤ × ℤ) ≃+ ℤ`, demonstrating nontriviality of the reduced
projective class group in contrast to `Subsingleton (ReducedProjectiveK0 ℤ)`.

## Main declarations

* `TauCeti.finiteProjectiveModulesProdObj`: Cartesian product `P₁ × P₂` as a finitely generated
  projective `(R₁ × R₂)`-module.
* `TauCeti.finiteProjectiveModulesK0ProdEquiv`: product additivity `K₀(R₁ × R₂) ≃+ K₀(R₁) × K₀(R₂)`.
* `TauCeti.reducedProjectiveK0IntProdEquiv`: canonical isomorphism `K̃₀(ℤ × ℤ) ≃+ ℤ`.
* `TauCeti.instNontrivialReducedProjectiveK0IntProd`: nontriviality of `K̃₀(ℤ × ℤ)`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti

/-! ### Product additivity of `K₀` and nontriviality of `K̃₀(ℤ × ℤ)`
(`\label{prop:ktheory-k0-product}`) -/

section Prod

private theorem restrictScalars_prod_finite_projective {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (hadd : ∀ a b, ι (a + b) = ι a + ι b)
    (hsmul : ∀ s r, ι (π s * r) = s * ι r) (hπ : ∀ r, π (ι r) = r) :
    finiteProjectiveModules R ≤
      (finiteProjectiveModules S).inverseImage (ModuleCat.restrictScalars π) := by
  rw [π.finiteProjectiveModules_le_inverseImage_restrictScalars_iff]
  let _ : Module S R := π.toModule
  let inl : R →ₗ[S] S := { toFun := ι, map_add' := hadd, map_smul' := hsmul }
  let proj : S →ₗ[S] R :=
    { toFun := π, map_add' := map_add π, map_smul' := fun s x ↦ map_mul π s x }
  exact ⟨Module.Finite.of_surjective proj fun r ↦ ⟨ι r, hπ r⟩,
    Module.Projective.of_split inl proj (LinearMap.ext hπ)⟩

private noncomputable def prodCoordFunctor {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (hadd : ∀ a b, ι (a + b) = ι a + ι b)
    (hsmul : ∀ s r, ι (π s * r) = s * ι r) (hπ : ∀ r, π (ι r) = r) :
    (finiteProjectiveModules R).FullSubcategory ⥤
      (finiteProjectiveModules S).FullSubcategory :=
  (finiteProjectiveModules S).lift
    ((finiteProjectiveModules R).ι ⋙ ModuleCat.restrictScalars π)
    fun P ↦ restrictScalars_prod_finite_projective π ι hadd hsmul hπ P.obj P.property

private instance instAdditiveProdCoordFunctor {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (hadd : ∀ a b, ι (a + b) = ι a + ι b)
    (hsmul : ∀ s r, ι (π s * r) = s * ι r) (hπ : ∀ r, π (ι r) = r) :
    (prodCoordFunctor π ι hadd hsmul hπ).Additive := by
  have : (prodCoordFunctor π ι hadd hsmul hπ ⋙ (finiteProjectiveModules S).ι).Additive :=
    inferInstanceAs ((finiteProjectiveModules R).ι ⋙ ModuleCat.restrictScalars π).Additive
  exact Functor.additive_of_comp_faithful _ (finiteProjectiveModules S).ι

private noncomputable def prodCoordK0 {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (hadd : ∀ a b, ι (a + b) = ι a + ι b)
    (hsmul : ∀ s r, ι (π s * r) = s * ι r) (hπ : ∀ r, π (ι r) = r) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure S) :=
  ExactK0.map (prodCoordFunctor π ι hadd hsmul hπ) <| by
    rw [finiteProjectiveModulesExactStructure_eq_split,
      finiteProjectiveModulesExactStructure_eq_split]
    exact ExactStructure.isConflationExact_split _

private noncomputable abbrev prodInlFunctor (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    (finiteProjectiveModules R₁).FullSubcategory ⥤
      (finiteProjectiveModules (R₁ × R₂)).FullSubcategory :=
  prodCoordFunctor (RingHom.fst R₁ R₂) (fun r₁ ↦ (r₁, 0))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ rfl)

private noncomputable abbrev prodInrFunctor (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    (finiteProjectiveModules R₂).FullSubcategory ⥤
      (finiteProjectiveModules (R₁ × R₂)).FullSubcategory :=
  prodCoordFunctor (RingHom.snd R₁ R₂) (fun r₂ ↦ (0, r₂))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ rfl)

/-- The Cartesian product `P₁ × P₂` of finitely generated projective modules over `R₁` and `R₂`,
viewed as an object of `(finiteProjectiveModules (R₁ × R₂)).FullSubcategory` with scalars acting
coordinatewise via `RingHom.fst` and `RingHom.snd`. -/
noncomputable def finiteProjectiveModulesProdObj {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (P₁ : (finiteProjectiveModules R₁).FullSubcategory)
    (P₂ : (finiteProjectiveModules R₂).FullSubcategory) :
    (finiteProjectiveModules (R₁ × R₂)).FullSubcategory :=
  ⟨ModuleCat.of (R₁ × R₂)
      ((prodInlFunctor R₁ R₂ |>.obj P₁).obj × (prodInrFunctor R₁ R₂ |>.obj P₂).obj),
    finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩

/-- Underlying `ModuleCat (R₁ × R₂)` object of `finiteProjectiveModulesProdObj P₁ P₂`. -/
@[simp] theorem finiteProjectiveModulesProdObj_obj {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (P₁ : (finiteProjectiveModules R₁).FullSubcategory)
    (P₂ : (finiteProjectiveModules R₂).FullSubcategory) :
    (finiteProjectiveModulesProdObj P₁ P₂).obj =
      ModuleCat.of (R₁ × R₂)
        (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj P₁.obj) ×
          ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj P₂.obj)) := by rfl

private noncomputable def prodInlK0 (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R₁) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure (R₁ × R₂)) :=
  prodCoordK0 (RingHom.fst R₁ R₂) (fun r₁ ↦ (r₁, 0))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ rfl)

private noncomputable def prodInrK0 (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R₂) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure (R₁ × R₂)) :=
  prodCoordK0 (RingHom.snd R₁ R₂) (fun r₂ ↦ (0, r₂))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by ext <;> simp) (fun _ ↦ rfl)

private theorem prodInlK0_add_prodInrK0_of {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (P₁ : (finiteProjectiveModules R₁).FullSubcategory)
    (P₂ : (finiteProjectiveModules R₂).FullSubcategory) :
    prodInlK0 R₁ R₂ (ExactK0.of.{u, u, u + 1} P₁) +
        prodInrK0 R₁ R₂ (ExactK0.of.{u, u, u + 1} P₂) =
      ExactK0.of.{u, u, u + 1} (finiteProjectiveModulesProdObj P₁ P₂) := by
  rw [prodInlK0, prodInrK0]
  simp only [prodCoordK0, ExactK0.map_of]
  have hsplit :
      SplitK0.of.{u} (finiteProjectiveModulesProdObj P₁ P₂) =
        SplitK0.of.{u} ((prodInlFunctor R₁ R₂).obj P₁) +
          SplitK0.of.{u} ((prodInrFunctor R₁ R₂).obj P₂) :=
    SplitK0.of_eq_add_of_linearEquiv_prod (.refl _ _)
  simpa using (congrArg (finiteProjectiveModulesFromSplitEquiv (R₁ × R₂)) hsplit).symm

private noncomputable def balancedExtensionProjSectionEquiv {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (hπ : ∀ r, π (ι r) = r) (P : ModuleCat.{u} R) :
    BalancedExtension π ((ModuleCat.restrictScalars π).obj P) ≃ₗ[R] P :=
  let M := (ModuleCat.restrictScalars π).obj P
  let g : M →ₛₗ[π] P :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun s x ↦ ModuleCat.restrictScalars.smul_def π s x }
  let inv : P →ₗ[R] BalancedExtension π M :=
    { toFun := fun x ↦ BalancedExtension.tmul π 1 (show M from x)
      map_add' := fun x y ↦ BalancedExtension.tmul_add 1 (show M from x) (show M from y)
      map_smul' := fun r x ↦ by
        let xm : M := x
        have hsmul : (show M from r • x) = ι r • xm := by
          rw [ModuleCat.restrictScalars.smul_def π (ι r) xm, hπ]
        rw [RingHom.id_apply, hsmul, BalancedExtension.tmul_smul, hπ, one_mul,
          BalancedExtension.smul_tmul, mul_one] }
  LinearEquiv.ofLinearMap (BalancedExtension.lift g) inv
    (LinearMap.ext fun x ↦ by
      change (BalancedExtension.lift g) (BalancedExtension.tmul π 1 (show M from x)) = x
      rw [BalancedExtension.lift_tmul, one_smul]; rfl)
    (BalancedExtension.hom_ext fun x ↦ by
      change BalancedExtension.tmul π 1
          (show M from (BalancedExtension.lift g) (BalancedExtension.tmul π 1 x)) = _
      rw [BalancedExtension.lift_tmul, one_smul]; rfl)

private theorem exactK0_extend_same_eq_of {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S)
    (hadd : ∀ a b, ι (a + b) = ι a + ι b) (hsmul : ∀ s r, ι (π s * r) = s * ι r)
    (hπ : ∀ r, π (ι r) = r) (P : (finiteProjectiveModules R).FullSubcategory) :
    π.finiteProjectiveModulesK0Extend (prodCoordK0 π ι hadd hsmul hπ (ExactK0.of.{u, u, u + 1} P)) =
      ExactK0.of.{u, u, u + 1} P := by
  rw [prodCoordK0, ExactK0.map_of]
  exact π.finiteProjectiveModulesK0Extend_of_linearEquiv
    ((prodCoordFunctor π ι hadd hsmul hπ).obj P) P
    (balancedExtensionProjSectionEquiv π ι hπ P.obj)

private theorem subsingleton_balancedExtension_orthog {R₁ R₂ S : Type u} [Ring R₁] [Ring R₂]
    [Ring S] (π₁ : S →+* R₁) (π₂ : S →+* R₂) (e₁ : S) (he₁ : π₁ e₁ = 1) (he₂ : π₂ e₁ = 0)
    (P₁ : ModuleCat.{u} R₁) :
    Subsingleton (BalancedExtension π₂ ((ModuleCat.restrictScalars π₁).obj P₁)) := by
  let M₁ := (ModuleCat.restrictScalars π₁).obj P₁
  refine Subsingleton.intro fun a b ↦ ?_
  suffices ∀ z : BalancedExtension π₂ M₁, z = 0 by rw [this a, this b]
  intro z
  induction z using BalancedExtension.induction_on with
  | tmul s₂ x =>
    have hx : (x : M₁) = e₁ • (x : M₁) := by
      have h := ModuleCat.restrictScalars.smul_def π₁ e₁ x
      rw [he₁, one_smul] at h; exact h.symm
    rw [hx, BalancedExtension.tmul_smul, he₂, mul_zero, BalancedExtension.zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

private theorem exactK0_extend_orthog_eq_zero {R₁ R₂ S : Type u} [Ring R₁] [Ring R₂] [Ring S]
    (π₁ : S →+* R₁) (π₂ : S →+* R₂) (ι₁ : R₁ → S)
    (hadd : ∀ a b, ι₁ (a + b) = ι₁ a + ι₁ b) (hsmul : ∀ s r, ι₁ (π₁ s * r) = s * ι₁ r)
    (hπ₁ : ∀ r, π₁ (ι₁ r) = r) (he₂ : π₂ (ι₁ 1) = 0)
    (P₁ : (finiteProjectiveModules R₁).FullSubcategory) :
    π₂.finiteProjectiveModulesK0Extend
        (prodCoordK0 π₁ ι₁ hadd hsmul hπ₁ (ExactK0.of.{u, u, u + 1} P₁)) = 0 := by
  rw [prodCoordK0, ExactK0.map_of, RingHom.finiteProjectiveModulesK0Extend_of]
  let Z := π₂.finiteProjectiveModulesExtendScalars.obj
    ((prodCoordFunctor π₁ ι₁ hadd hsmul hπ₁).obj P₁)
  have hsub : Subsingleton Z.obj := by
    rw [π₂.finiteProjectiveModulesExtendScalars_obj_obj]
    exact subsingleton_balancedExtension_orthog π₁ π₂ (ι₁ 1) (hπ₁ 1) he₂ P₁.obj
  exact ExactK0.of_eq_zero_of_isZero
    (IsZero.of_full_of_faithful_of_isZero (finiteProjectiveModules R₂).ι Z
      (ModuleCat.isZero_of_subsingleton Z.obj))

private noncomputable def idempotentFactorSubgroup {S : Type u} [Ring S] (e' : S)
    (M : Type u) [AddCommGroup M] [Module S M] : AddSubgroup M where
  carrier := { x : M | e' • x = 0 }
  zero_mem' := smul_zero e'
  add_mem' {x y} hx hy := by change e' • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
  neg_mem' {x} hx := by change e' • (-x) = 0; rw [smul_neg, hx, neg_zero]

@[implicit_reducible]
private def idempotentFactorModule {R S : Type u} [Ring R] [Ring S] (ι : R → S) (e' : S)
    (hι0 : ι 0 = 0) (hadd : ∀ a b, ι (a + b) = ι a + ι b) (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (he_sum : ι 1 + e' = 1) (he'ι : ∀ r, e' * ι r = 0)
    (M : Type u) [AddCommGroup M] [Module S M] :
    Module R (idempotentFactorSubgroup e' M) where
  smul r x := ⟨ι r • x.1, by change e' • (ι r • x.1) = 0; rw [← mul_smul, he'ι r, zero_smul]⟩
  one_smul x := Subtype.ext <| by
    have h1 : (ι 1 + e') • x.1 = x.1 := by rw [he_sum, one_smul]
    have hx' : e' • x.1 = 0 := x.2
    rwa [add_smul, hx', add_zero] at h1
  mul_smul r s x := Subtype.ext <| by
    change ι (r * s) • x.1 = ι r • (ι s • x.1); rw [hmul, mul_smul]
  smul_zero r := Subtype.ext (smul_zero (ι r))
  smul_add r x y := Subtype.ext (smul_add (ι r) x.1 y.1)
  add_smul r s x := Subtype.ext <| by
    change ι (r + s) • x.1 = ι r • x.1 + ι s • x.1; rw [hadd, add_smul]
  zero_smul x := Subtype.ext <| by change ι 0 • x.1 = 0; rw [hι0, zero_smul]

private noncomputable def idempotentFactorAddHom {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (e' : S)
    (hι0 : ι 0 = 0) (hadd : ∀ a b, ι (a + b) = ι a + ι b) (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (he_sum : ι 1 + e' = 1) (he'ι : ∀ r, e' * ι r = 0) (hsec : ∀ s, ι 1 * s = ι (π s) * ι 1)
    (M : Type u) [AddCommGroup M] [Module S M] :
    BalancedExtension π M →+ M :=
  let _ : Module R (idempotentFactorSubgroup e' M) :=
    idempotentFactorModule ι e' hι0 hadd hmul he_sum he'ι M
  let g : M →ₛₗ[π] idempotentFactorSubgroup e' M :=
    { toFun := fun m ↦ ⟨ι 1 • m, by change e' • (ι 1 • m) = 0; rw [← mul_smul, he'ι 1, zero_smul]⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add (ι 1) x y)
      map_smul' := fun s m ↦ Subtype.ext <| by
        change ι 1 • (s • m) = ι (π s) • (ι 1 • m); rw [← mul_smul, ← mul_smul, hsec s] }
  (idempotentFactorSubgroup e' M).subtype.comp (BalancedExtension.lift g).toAddMonoidHom

private lemma idempotentFactorAddHom_tmul {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (e' : S)
    (hι0 : ι 0 = 0) (hadd : ∀ a b, ι (a + b) = ι a + ι b) (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (he_sum : ι 1 + e' = 1) (he'ι : ∀ r, e' * ι r = 0) (hsec : ∀ s, ι 1 * s = ι (π s) * ι 1)
    (M : Type u) [AddCommGroup M] [Module S M] (r : R) (m : M) :
    idempotentFactorAddHom π ι e' hι0 hadd hmul he_sum he'ι hsec M
        (BalancedExtension.tmul π r m) = ι r • m := by
  let _ : Module R (idempotentFactorSubgroup e' M) :=
    idempotentFactorModule ι e' hι0 hadd hmul he_sum he'ι M
  simp only [idempotentFactorAddHom, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
    LinearMap.toAddMonoidHom_coe, BalancedExtension.lift_tmul]
  change ι r • (ι 1 • m) = ι r • m
  rw [← mul_smul, ← hmul, mul_one]

private lemma idempotentFactor_tmul_same {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (hπ : ∀ r, π (ι r) = r)
    (M : Type u) [AddCommGroup M] [Module S M] (r : R) (m : M) :
    BalancedExtension.tmul π 1 (ι r • m) = BalancedExtension.tmul π r m := by
  rw [BalancedExtension.tmul_smul, hπ r, one_mul]

private lemma idempotentFactor_tmul_orthog {R₁ R₂ S : Type u} [Ring R₂] [Ring S]
    (π₂ : S →+* R₂) (ι₁ : R₁ → S) (h0 : ∀ r, π₂ (ι₁ r) = 0)
    (M : Type u) [AddCommGroup M] [Module S M] (r : R₁) (m : M) :
    BalancedExtension.tmul π₂ 1 (ι₁ r • m) = 0 := by
  rw [BalancedExtension.tmul_smul, h0 r, mul_zero, BalancedExtension.zero_tmul]

private noncomputable def prodIdempotentDecompEquiv (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (M : Type u) [AddCommGroup M] [Module (R₁ × R₂) M] :
    M ≃ₗ[R₁ × R₂]
      ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj
          (ModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) M)) ×
        (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj
          (ModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) M))) := by
  let π₁ := RingHom.fst R₁ R₂; let π₂ := RingHom.snd R₁ R₂
  let ι₁ : R₁ → R₁ × R₂ := fun r₁ ↦ (r₁, 0); let ι₂ : R₂ → R₁ × R₂ := fun r₂ ↦ (0, r₂)
  let A₁ := (ModuleCat.restrictScalars π₁).obj (ModuleCat.of R₁ (BalancedExtension π₁ M))
  let A₂ := (ModuleCat.restrictScalars π₂).obj (ModuleCat.of R₂ (BalancedExtension π₂ M))
  let ψ₁ : BalancedExtension π₁ M →+ M :=
    idempotentFactorAddHom π₁ ι₁ (ι₂ 1) (by ext <;> simp [ι₁]) (fun _ _ ↦ by ext <;> simp [ι₁])
      (fun _ _ ↦ by ext <;> simp [ι₁]) (by ext <;> simp [ι₁, ι₂])
      (fun _ ↦ by ext <;> simp [ι₁, ι₂]) (fun _ ↦ by ext <;> simp [ι₁, π₁]) M
  let ψ₂ : BalancedExtension π₂ M →+ M :=
    idempotentFactorAddHom π₂ ι₂ (ι₁ 1) (by ext <;> simp [ι₂]) (fun _ _ ↦ by ext <;> simp [ι₂])
      (fun _ _ ↦ by ext <;> simp [ι₂]) (by ext <;> simp [ι₁, ι₂])
      (fun _ ↦ by ext <;> simp [ι₁, ι₂]) (fun _ ↦ by ext <;> simp [ι₂, π₂]) M
  have hψ₁ (r₁ : R₁) (m : M) : ψ₁ (BalancedExtension.tmul π₁ r₁ m) = ι₁ r₁ • m :=
    idempotentFactorAddHom_tmul ..
  have hψ₂ (r₂ : R₂) (m : M) : ψ₂ (BalancedExtension.tmul π₂ r₂ m) = ι₂ r₂ • m :=
    idempotentFactorAddHom_tmul ..
  let t₁ (m : M) : A₁ := BalancedExtension.tmul π₁ 1 m
  let t₂ (m : M) : A₂ := BalancedExtension.tmul π₂ 1 m
  have ht₁ (r : R₁ × R₂) (m : M) : t₁ (r • m) = r • t₁ m := by
    rw [ModuleCat.restrictScalars.smul_def π₁ r (t₁ m)]
    simp [t₁, BalancedExtension.tmul_smul, BalancedExtension.smul_tmul]; rfl
  have ht₂ (r : R₁ × R₂) (m : M) : t₂ (r • m) = r • t₂ m := by
    rw [ModuleCat.restrictScalars.smul_def π₂ r (t₂ m)]
    simp [t₂, BalancedExtension.tmul_smul, BalancedExtension.smul_tmul]; rfl
  let φ : M →ₗ[R₁ × R₂] A₁ × A₂ :=
    { toFun := fun m ↦ (t₁ m, t₂ m)
      map_add' := fun x y ↦
        Prod.ext (BalancedExtension.tmul_add 1 x y) (BalancedExtension.tmul_add 1 x y)
      map_smul' := fun r m ↦ Prod.ext (ht₁ r m) (ht₂ r m) }
  refine LinearEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun ⟨z₁, z₂⟩ ↦ ⟨ψ₁ z₁ + ψ₂ z₂, ?_⟩⟩
  · have h1 := congrArg (fun p : A₁ × A₂ ↦ ψ₁ p.1 + ψ₂ p.2) hxy
    have key (m : M) :
        ψ₁ (BalancedExtension.tmul π₁ 1 m) + ψ₂ (BalancedExtension.tmul π₂ 1 m) = m := by
      rw [hψ₁, hψ₂, ← add_smul, show ι₁ 1 + ι₂ 1 = (1 : R₁ × R₂) by ext <;> simp [ι₁, ι₂], one_smul]
    simpa [φ, t₁, t₂, key] using h1
  · have hz₁ (z : BalancedExtension π₁ M) : φ (ψ₁ z) = (show A₁ from z, 0) := by
      induction z using BalancedExtension.induction_on with
      | tmul s₁ m =>
        rw [hψ₁]; exact Prod.ext (idempotentFactor_tmul_same π₁ ι₁ (fun _ ↦ rfl) M s₁ m)
          (idempotentFactor_tmul_orthog π₂ ι₁ (fun _ ↦ rfl) M s₁ m)
      | add a b ha hb => rw [map_add, map_add, ha, hb]; exact Prod.ext rfl (add_zero 0)
    have hz₂ (z : BalancedExtension π₂ M) : φ (ψ₂ z) = (0, show A₂ from z) := by
      induction z using BalancedExtension.induction_on with
      | tmul s₂ m =>
        rw [hψ₂]; exact Prod.ext (idempotentFactor_tmul_orthog π₁ ι₂ (fun _ ↦ rfl) M s₂ m)
          (idempotentFactor_tmul_same π₂ ι₂ (fun _ ↦ rfl) M s₂ m)
      | add a b ha hb => rw [map_add, map_add, ha, hb]; exact Prod.ext (add_zero 0) rfl
    rw [map_add, hz₁ z₁, hz₂ z₂]; exact Prod.ext (add_zero z₁) (zero_add z₂)

/-- Product additivity of projective `K₀`: for associative unital rings `R₁` and `R₂`, the
coordinate projections induce a canonical isomorphism `K₀(R₁ × R₂) ≃+ K₀(R₁) × K₀(R₂)` whose
inverse sends `([P₁], [P₂])` to `[P₁ × P₂]`. -/
noncomputable def finiteProjectiveModulesK0ProdEquiv (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure (R₁ × R₂)) ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure R₁) ×
        ExactK0.{u} (finiteProjectiveModulesExactStructure R₂) :=
  let fwd :=
    (RingHom.fst R₁ R₂).finiteProjectiveModulesK0Extend.prod
      (RingHom.snd R₁ R₂).finiteProjectiveModulesK0Extend
  let bwd := (prodInlK0 R₁ R₂).coprod (prodInrK0 R₁ R₂)
  AddMonoidHom.toAddEquiv fwd bwd
    (ExactK0.hom_ext fun M ↦ by
      simp only [fwd, bwd, AddMonoidHom.comp_apply, AddMonoidHom.prod_apply,
        AddMonoidHom.coprod_apply, RingHom.finiteProjectiveModulesK0Extend_of,
        prodInlK0_add_prodInrK0_of, AddMonoidHom.id_apply]
      refine ExactK0.of_congr (ObjectProperty.isoMk _ ?_)
      have hobj :
          (finiteProjectiveModulesProdObj
              ((RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars.obj M)
              ((RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars.obj M)).obj =
            ModuleCat.of (R₁ × R₂)
              (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj
                  (ModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) M.obj))) ×
                ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj
                  (ModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) M.obj)))) := by
        rw [finiteProjectiveModulesProdObj_obj,
          (RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars_obj_obj,
          (RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars_obj_obj]
      exact eqToIso hobj ≪≫ (prodIdempotentDecompEquiv R₁ R₂ M.obj).symm.toModuleIso)
    (by
      have h₁ : fwd.comp (prodInlK0 R₁ R₂) = AddMonoidHom.inl _ _ :=
        ExactK0.hom_ext fun P₁ ↦ Prod.ext
          (exactK0_extend_same_eq_of (RingHom.fst R₁ R₂) (fun r₁ ↦ (r₁, 0)) _ _ (fun _ ↦ rfl) P₁)
          (exactK0_extend_orthog_eq_zero (RingHom.fst R₁ R₂) (RingHom.snd R₁ R₂)
            (fun r₁ ↦ (r₁, 0)) _ _ (fun _ ↦ rfl) rfl P₁)
      have h₂ : fwd.comp (prodInrK0 R₁ R₂) = AddMonoidHom.inr _ _ :=
        ExactK0.hom_ext fun P₂ ↦ Prod.ext
          (exactK0_extend_orthog_eq_zero (RingHom.snd R₁ R₂) (RingHom.fst R₁ R₂)
            (fun r₂ ↦ (0, r₂)) _ _ (fun _ ↦ rfl) rfl P₂)
          (exactK0_extend_same_eq_of (RingHom.snd R₁ R₂) (fun r₂ ↦ (0, r₂)) _ _ (fun _ ↦ rfl) P₂)
      refine AddMonoidHom.ext fun ⟨x₁, x₂⟩ ↦ ?_
      change fwd (prodInlK0 R₁ R₂ x₁ + prodInrK0 R₁ R₂ x₂) = (x₁, x₂)
      rw [map_add, ← AddMonoidHom.comp_apply fwd (prodInlK0 R₁ R₂),
        ← AddMonoidHom.comp_apply fwd (prodInrK0 R₁ R₂), h₁, h₂]; simp)

/-- Forward formula for `finiteProjectiveModulesK0ProdEquiv`. -/
@[simp] theorem finiteProjectiveModulesK0ProdEquiv_apply (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure (R₁ × R₂))) :
    finiteProjectiveModulesK0ProdEquiv R₁ R₂ x =
      ((RingHom.fst R₁ R₂).finiteProjectiveModulesK0Extend x,
        (RingHom.snd R₁ R₂).finiteProjectiveModulesK0Extend x) := by rfl

/-- Underlying additive homomorphism of `finiteProjectiveModulesK0ProdEquiv`. -/
@[simp]
theorem finiteProjectiveModulesK0ProdEquiv_toAddMonoidHom (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    (finiteProjectiveModulesK0ProdEquiv R₁ R₂ :
        ExactK0.{u} (finiteProjectiveModulesExactStructure (R₁ × R₂)) →+ _) =
      (RingHom.fst R₁ R₂).finiteProjectiveModulesK0Extend.prod
        (RingHom.snd R₁ R₂).finiteProjectiveModulesK0Extend := by ext <;> rfl

/-- Inverse of `finiteProjectiveModulesK0ProdEquiv` sends `([P₁], [P₂])` to `[P₁ × P₂]`. -/
@[simp] theorem finiteProjectiveModulesK0ProdEquiv_symm_of_of (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (P₁ : (finiteProjectiveModules R₁).FullSubcategory)
    (P₂ : (finiteProjectiveModules R₂).FullSubcategory) :
    (finiteProjectiveModulesK0ProdEquiv R₁ R₂).symm
        (ExactK0.of.{u, u, u + 1} P₁, ExactK0.of.{u, u, u + 1} P₂) =
      ExactK0.of.{u, u, u + 1} (finiteProjectiveModulesProdObj P₁ P₂) :=
  prodInlK0_add_prodInrK0_of P₁ P₂

/-- Canonical isomorphism `K̃₀(ℤ × ℤ) ≃+ ℤ` induced by `(a, b) ↦ a - b` on `K₀(ℤ × ℤ) ≃+ ℤ × ℤ`. -/
noncomputable def reducedProjectiveK0IntProdEquiv :
    ReducedProjectiveK0 (ℤ × ℤ) ≃+ ℤ :=
  let e : ExactK0.{0} (finiteProjectiveModulesExactStructure (ℤ × ℤ)) ≃+ ℤ × ℤ :=
    (finiteProjectiveModulesK0ProdEquiv ℤ ℤ).trans
      (intProjectiveK0Equiv.prodCongr intProjectiveK0Equiv)
  let diff : ℤ × ℤ →+ ℤ := (AddMonoidHom.fst ℤ ℤ) - (AddMonoidHom.snd ℤ ℤ)
  have he_unit : e (ExactK0.of.{0, 0, 1} (freeUnitObj (ℤ × ℤ))) = (1, 1) := by
    change (intProjectiveK0Equiv ((RingHom.fst ℤ ℤ).finiteProjectiveModulesK0Extend _),
      intProjectiveK0Equiv ((RingHom.snd ℤ ℤ).finiteProjectiveModulesK0Extend _)) = (1, 1)
    rw [(RingHom.fst ℤ ℤ).finiteProjectiveModulesK0Extend_freeUnitObj,
      (RingHom.snd ℤ ℤ).finiteProjectiveModulesK0Extend_freeUnitObj,
      intProjectiveK0Equiv_def, projectiveFinrankEquiv_freeUnitObj]
  let fwd : ReducedProjectiveK0 (ℤ × ℤ) →+ ℤ :=
    ReducedProjectiveK0.lift (diff.comp e.toAddMonoidHom) (by simp [diff, he_unit])
  let bwd : ℤ →+ ReducedProjectiveK0 (ℤ × ℤ) :=
    (ReducedProjectiveK0.mk (ℤ × ℤ)).comp
      (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl ℤ ℤ))
  AddMonoidHom.toAddEquiv fwd bwd
    (ReducedProjectiveK0.hom_ext fun x ↦ by
      have he1 : e.symm (1, 1) = ExactK0.of.{0, 0, 1} (freeUnitObj (ℤ × ℤ)) :=
        e.symm_apply_eq.mpr he_unit.symm
      have hdecomp : e x = ((e x).1 - (e x).2, 0) + (e x).2 • ((1 : ℤ), (1 : ℤ)) := by
        ext <;> simp
      have hx : x = e.symm ((e x).1 - (e x).2, 0) + freeClassHom (ℤ × ℤ) (e x).2 := by
        conv_lhs => rw [← e.symm_apply_apply x, hdecomp]
        rw [map_add, map_zsmul, he1, freeClassHom_apply]
      conv_rhs => rw [AddMonoidHom.id_apply, hx]
      simp [fwd, bwd, diff])
    (AddMonoidHom.ext_int <| by simp [fwd, bwd, diff])

/-- Formula for `reducedProjectiveK0IntProdEquiv` on `mk (ℤ × ℤ) x`. -/
@[simp] theorem reducedProjectiveK0IntProdEquiv_mk
    (x : ExactK0.{0} (finiteProjectiveModulesExactStructure (ℤ × ℤ))) :
    reducedProjectiveK0IntProdEquiv (ReducedProjectiveK0.mk (ℤ × ℤ) x) =
      intProjectiveK0Equiv ((RingHom.fst ℤ ℤ).finiteProjectiveModulesK0Extend x) -
        intProjectiveK0Equiv ((RingHom.snd ℤ ℤ).finiteProjectiveModulesK0Extend x) := by
  change ReducedProjectiveK0.lift _ _ (ReducedProjectiveK0.mk (ℤ × ℤ) x) = _
  rw [ReducedProjectiveK0.lift_mk]
  rfl

/-- Inverse of `reducedProjectiveK0IntProdEquiv` sends `n` to the reduced class of `(n[ℤ], 0)`. -/
@[simp] theorem reducedProjectiveK0IntProdEquiv_symm_apply (n : ℤ) :
    reducedProjectiveK0IntProdEquiv.symm n =
      ReducedProjectiveK0.mk (ℤ × ℤ)
        ((finiteProjectiveModulesK0ProdEquiv ℤ ℤ).symm (freeClassHom ℤ n, 0)) := by
  change ReducedProjectiveK0.mk (ℤ × ℤ)
      ((finiteProjectiveModulesK0ProdEquiv ℤ ℤ).symm
        (intProjectiveK0Equiv.symm n, intProjectiveK0Equiv.symm 0)) = _
  simp

/-- The reduced projective class group `K̃₀(ℤ × ℤ)` is nontrivial, contrasting with
`Subsingleton (ReducedProjectiveK0 ℤ)`. -/
instance instNontrivialReducedProjectiveK0IntProd :
    Nontrivial (ReducedProjectiveK0 (ℤ × ℤ)) :=
  reducedProjectiveK0IntProdEquiv.symm.injective.nontrivial

end Prod

end TauCeti
