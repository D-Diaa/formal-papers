module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars

import TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent

/-!
# Split Scalar Extension and Finite-Product Grothendieck Group Decompositions

For a surjective ring homomorphism `π : S →+* R` admitting a nonunital multiplicative section `ι`
with central idempotent `ι 1`, scalar extension `R ⊗_S -` restricts to an exact additive functor
`TauCeti.splitExtendFG π : FGModuleCat S ⥤ FGModuleCat R`. Applying this along the coordinate
projections of a finite product ring `∀ b, R b` decomposes both the exact Grothendieck group
`G₀(mod (∀ b, R b))` and the projective Grothendieck group `K₀(proj (∀ b, R b))` into finite
products of the block Grothendieck groups.

## Main declarations

* `TauCeti.instEssentiallySmallFiniteProjectiveModulesFullSubcategory`: direct `EssentiallySmall`
  instance on `(finiteProjectiveModules R).FullSubcategory`.
* `TauCeti.splitExtendFG`, `TauCeti.isConflationExact_splitExtendFG`: scalar extension on finitely
  generated modules and its conflation-exactness for split projections.
* `TauCeti.fgModuleCatPiObj`, `TauCeti.finiteProjectiveModulesPiObj`,
  `TauCeti.finiteModulesK0PiEquiv`, `TauCeti.finiteProjectiveModulesK0PiEquiv`: finite-product
  objects and canonical equivalences `G₀(mod (∀ b, R b)) ≃+ ∀ b, G₀(mod (R b))` and
  `K₀(proj (∀ b, R b)) ≃+ ∀ b, K₀(proj (R b))`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped ModuleCat.Algebra

universe u

/-- Direct `EssentiallySmall.{u}` instance on the full subcategory of finitely generated
projective `R`-modules, bypassing `LocallySmall` metavariable synthesis on dependent families. -/
instance instEssentiallySmallFiniteProjectiveModulesFullSubcategory (R : Type u) [Ring R] :
    EssentiallySmall.{u} (finiteProjectiveModules R).FullSubcategory :=
  have _ : LocallySmall.{u} (ModuleCat.{u} R) := locallySmall_self _
  inferInstance

/-! ### Section 1: Split Scalar Extension on Finitely Generated Modules -/

section SplitScalarExtension

private def splitPieceSubgroup {S : Type u} [Ring S] (e : S)
    (M : Type u) [AddCommGroup M] [Module S M] : AddSubgroup M where
  carrier := { x : M | e • x = x }
  zero_mem' := smul_zero e
  add_mem' {x y} hx hy := by change e • (x + y) = x + y; rw [smul_add, hx, hy]
  neg_mem' {x} hx := by change e • (-x) = -x; rw [smul_neg, hx]

@[implicit_reducible]
private def splitPieceModule {R S : Type u} [Ring R] [Ring S] (ι : R → S)
    (hι0 : ι 0 = 0) (hadd : ∀ a b, ι (a + b) = ι a + ι b) (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (M : Type u) [AddCommGroup M] [Module S M] :
    Module R (splitPieceSubgroup (ι 1) M) where
  smul r x := ⟨ι r • x.1, by
    change ι 1 • (ι r • x.1) = ι r • x.1; rw [← mul_smul, ← hmul, one_mul]⟩
  one_smul x := Subtype.ext x.2
  mul_smul r s x := Subtype.ext <| by
    change ι (r * s) • x.1 = ι r • (ι s • x.1); rw [hmul, mul_smul]
  smul_zero r := Subtype.ext (smul_zero (ι r))
  smul_add r x y := Subtype.ext (smul_add (ι r) x.1 y.1)
  add_smul r s x := Subtype.ext <| by
    change ι (r + s) • x.1 = ι r • x.1 + ι s • x.1; rw [hadd, add_smul]
  zero_smul x := Subtype.ext <| by change ι 0 • x.1 = 0; rw [hι0, zero_smul]

section SplitPiece

variable {R S : Type u} [Ring R] [Ring S]
  (π : S →+* R) (ι : R → S)
  (hι0 : ι 0 = 0) (hadd : ∀ a b, ι (a + b) = ι a + ι b) (hmul : ∀ a b, ι (a * b) = ι a * ι b)
  (hπ : ∀ r, π (ι r) = r) (hsec : ∀ s, ι 1 * s = ι (π s) * ι 1)

private noncomputable def splitPieceBalancedEquiv
    (M : Type u) [AddCommGroup M] [Module S M] :
    let _ : Module R (splitPieceSubgroup (ι 1) M) := splitPieceModule ι hι0 hadd hmul M
    BalancedExtension π M ≃ₗ[R] splitPieceSubgroup (ι 1) M := by
  let _ : Module R (splitPieceSubgroup (ι 1) M) := splitPieceModule ι hι0 hadd hmul M
  let P := splitPieceSubgroup (ι 1) M
  let p : M →ₛₗ[π] P :=
    { toFun := fun m ↦ ⟨ι 1 • m, by
        change ι 1 • (ι 1 • m) = ι 1 • m; rw [← mul_smul, ← hmul, one_mul]⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add (ι 1) x y)
      map_smul' := fun s m ↦ Subtype.ext <| by
        change ι 1 • (s • m) = ι (π s) • (ι 1 • m); rw [← mul_smul, ← mul_smul, hsec s] }
  let inv : P →ₗ[R] BalancedExtension π M :=
    { toFun := fun x ↦ BalancedExtension.tmul π 1 x.1
      map_add' := fun x y ↦ BalancedExtension.tmul_add 1 x.1 y.1
      map_smul' := fun r x ↦ by
        change BalancedExtension.tmul π 1 (ι r • x.1) = r • BalancedExtension.tmul π 1 x.1
        rw [BalancedExtension.tmul_smul, hπ r, one_mul, BalancedExtension.smul_tmul, mul_one] }
  refine LinearEquiv.ofLinearMap (BalancedExtension.lift p) inv
    (LinearMap.ext fun x ↦ ?_) (BalancedExtension.hom_ext fun m ↦ ?_)
  · change BalancedExtension.lift p (BalancedExtension.tmul π 1 x.1) = x
    rw [BalancedExtension.lift_tmul, one_smul]; exact Subtype.ext x.2
  · change BalancedExtension.tmul π 1
        (BalancedExtension.lift p (BalancedExtension.tmul π 1 m)).1 = _
    rw [BalancedExtension.lift_tmul, one_smul]
    change BalancedExtension.tmul π 1 (ι 1 • m) = BalancedExtension.tmul π 1 m
    rw [BalancedExtension.tmul_smul, hπ 1, one_mul]

private lemma splitPieceBalancedEquiv_tmul_val
    (M : Type u) [AddCommGroup M] [Module S M] (r : R) (m : M) :
    (splitPieceBalancedEquiv π ι hι0 hadd hmul hπ hsec M (BalancedExtension.tmul π r m)).1 =
      ι r • m := by
  let _ : Module R (splitPieceSubgroup (ι 1) M) := splitPieceModule ι hι0 hadd hmul M
  simp only [splitPieceBalancedEquiv, LinearEquiv.coe_ofLinearMap, BalancedExtension.lift_tmul]
  change ι r • (ι 1 • m) = ι r • m; rw [← mul_smul, ← hmul, mul_one]

private lemma splitPieceBalancedEquiv_map_val
    {M N : Type u} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (f : M →ₗ[S] N) (x : BalancedExtension π M) :
    (splitPieceBalancedEquiv π ι hι0 hadd hmul hπ hsec N (BalancedExtension.map π f x)).1 =
      f (splitPieceBalancedEquiv π ι hι0 hadd hmul hπ hsec M x).1 := by
  let _ : Module R (splitPieceSubgroup (ι 1) M) := splitPieceModule ι hι0 hadd hmul M
  let _ : Module R (splitPieceSubgroup (ι 1) N) := splitPieceModule ι hι0 hadd hmul N
  induction x using BalancedExtension.induction_on with
  | tmul r m =>
    rw [BalancedExtension.map_tmul, splitPieceBalancedEquiv_tmul_val,
      splitPieceBalancedEquiv_tmul_val, f.map_smul]
  | add x y hx hy =>
    rw [map_add, map_add, AddSubgroup.coe_add, hx, hy, ← f.map_add, ← AddSubgroup.coe_add,
      ← map_add]

private theorem tmul_sub_piece_same
    (M : Type u) [AddCommGroup M] [Module S M] (z : BalancedExtension π M) :
    BalancedExtension.tmul π 1
      ((splitPieceSubgroup (ι 1) M).subtype.comp
        (splitPieceBalancedEquiv π ι hι0 hadd hmul hπ hsec M).toAddMonoidHom z) = z := by
  induction z using BalancedExtension.induction_on with
  | tmul r m =>
    change BalancedExtension.tmul π 1
        (splitPieceBalancedEquiv π ι hι0 hadd hmul hπ hsec M
          (BalancedExtension.tmul π r m)).1 = _
    rw [splitPieceBalancedEquiv_tmul_val, BalancedExtension.tmul_smul, hπ, one_mul]
  | add u v hu hv => rw [map_add, BalancedExtension.tmul_add 1 _ _, hu, hv]

end SplitPiece

private theorem tmul_sub_piece_orthog {R₁ R₂ S : Type u} [Ring R₁] [Ring R₂] [Ring S]
    (π₁ : S →+* R₁) (π₂ : S →+* R₂) (ι₁ : R₁ → S)
    (hι0 : ι₁ 0 = 0) (hadd : ∀ a b, ι₁ (a + b) = ι₁ a + ι₁ b)
    (hmul : ∀ a b, ι₁ (a * b) = ι₁ a * ι₁ b) (hπ₁ : ∀ r, π₁ (ι₁ r) = r)
    (hsec₁ : ∀ s, ι₁ 1 * s = ι₁ (π₁ s) * ι₁ 1) (horth : ∀ r₁, π₂ (ι₁ r₁) = 0)
    (M : Type u) [AddCommGroup M] [Module S M] (z : BalancedExtension π₁ M) :
    BalancedExtension.tmul π₂ 1
      ((splitPieceSubgroup (ι₁ 1) M).subtype.comp
        (splitPieceBalancedEquiv π₁ ι₁ hι0 hadd hmul hπ₁ hsec₁ M).toAddMonoidHom z) = 0 := by
  induction z using BalancedExtension.induction_on with
  | tmul r₁ m =>
    change BalancedExtension.tmul π₂ 1
        (splitPieceBalancedEquiv π₁ ι₁ hι0 hadd hmul hπ₁ hsec₁ M
          (BalancedExtension.tmul π₁ r₁ m)).1 = 0
    rw [splitPieceBalancedEquiv_tmul_val, BalancedExtension.tmul_smul, horth, mul_zero,
      BalancedExtension.zero_tmul]
  | add u v hu hv => rw [map_add, BalancedExtension.tmul_add 1 _ _, hu, hv, add_zero]

/-- Extension of scalars `R ⊗_S -` restricted to finitely generated modules. -/
noncomputable def splitExtendFG {R S : Type u} [Ring R] [Ring S] (π : S →+* R) :
    FGModuleCat.{u} S ⥤ FGModuleCat.{u} R :=
  (ModuleCat.isFG R).lift ((ModuleCat.isFG S).ι ⋙ BalancedExtension.functor.{u, u, u} π) fun M ↦ by
    have : Module.Finite S M.obj := (ModuleCat.isFG_iff M.obj).mp M.property
    exact (ModuleCat.isFG_iff _).mpr (inferInstanceAs (Module.Finite R (BalancedExtension π M.obj)))

/-- Underlying `ModuleCat R` object of `(splitExtendFG π).obj M`. -/
@[simp]
theorem splitExtendFG_obj_obj {R S : Type u} [Ring R] [Ring S] (π : S →+* R)
    (M : FGModuleCat.{u} S) :
    ((splitExtendFG π).obj M).obj = ModuleCat.of R (BalancedExtension π M.obj) := (rfl)

/-- Underlying `ModuleCat R` morphism of `(splitExtendFG π).map g`. -/
@[simp]
theorem splitExtendFG_map_hom {R S : Type u} [Ring R] [Ring S] (π : S →+* R)
    {M N : FGModuleCat.{u} S} (g : M ⟶ N) :
    ((splitExtendFG π).map g).hom =
      eqToHom (splitExtendFG_obj_obj π M) ≫
        ModuleCat.ofHom (BalancedExtension.map π g.hom.hom) ≫
          eqToHom (splitExtendFG_obj_obj π N).symm := (rfl)

/-- `TauCeti.splitExtendFG` is an additive functor. -/
instance instAdditiveSplitExtendFG {R S : Type u} [Ring R] [Ring S] (π : S →+* R) :
    (splitExtendFG π).Additive :=
  have : (splitExtendFG π ⋙ (ModuleCat.isFG R).ι).Additive :=
    inferInstanceAs ((ModuleCat.isFG S).ι ⋙ BalancedExtension.functor.{u, u, u} π).Additive
  Functor.additive_of_comp_faithful _ (ModuleCat.isFG R).ι

/-- When `π : S →+* R` admits a nonunital multiplicative section `ι` with central idempotent
`ι 1`, `TauCeti.splitExtendFG π` preserves conflations of finitely generated modules. -/
theorem isConflationExact_splitExtendFG {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S)
    (hι0 : ι 0 = 0) (hadd : ∀ a b, ι (a + b) = ι a + ι b) (hmul : ∀ a b, ι (a * b) = ι a * ι b)
    (hπ : ∀ r, π (ι r) = r) (hsec : ∀ s, ι 1 * s = ι (π s) * ι 1) :
    (finiteModulesExactStructure S).IsConflationExact (finiteModulesExactStructure R)
      (splitExtendFG π) where
  map_conflation {T} hT := by
    rw [finiteModulesExactStructure_conflation_iff] at hT ⊢
    rw [← ShortComplex.map_comp]
    refine ShortComplex.shortExact_of_iso
      (T.mapNatIso (ObjectProperty.liftCompιIso _ _ _).symm) ?_
    have hinj : Function.Injective T.f.hom.hom := hT.moduleCat_injective_f
    have hsurj : Function.Surjective T.g.hom.hom := hT.moduleCat_surjective_g
    have hexact : Function.Exact T.f.hom.hom T.g.hom.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hT.exact
    let _ := splitPieceModule ι hι0 hadd hmul T.X₁.obj
    let _ := splitPieceModule ι hι0 hadd hmul T.X₂.obj
    let _ := splitPieceModule ι hι0 hadd hmul T.X₃.obj
    let e₁ := splitPieceBalancedEquiv π ι hι0 hadd hmul hπ hsec T.X₁.obj
    let e₂ := splitPieceBalancedEquiv π ι hι0 hadd hmul hπ hsec T.X₂.obj
    let e₃ := splitPieceBalancedEquiv π ι hι0 hadd hmul hπ hsec T.X₃.obj
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · intro (y : BalancedExtension π T.X₂.obj)
      refine ⟨fun (hy : BalancedExtension.map π T.g.hom.hom y = 0) ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸
        (T.map ((ModuleCat.isFG S).ι ⋙ BalancedExtension.functor π)).zero_apply x⟩
      have hy3 : T.g.hom.hom (e₂ y).1 = 0 := by
        rw [← splitPieceBalancedEquiv_map_val π ι hι0 hadd hmul hπ hsec T.g.hom.hom y, hy,
          map_zero, AddSubgroup.coe_zero]
      obtain ⟨x₁, hx₁⟩ := (hexact (e₂ y).1).mp hy3
      refine ⟨e₁.symm ⟨ι 1 • x₁, by
        change ι 1 • (ι 1 • x₁) = _; rw [← mul_smul, ← hmul, one_mul]⟩, ?_⟩
      apply e₂.injective; apply Subtype.ext
      change (e₂ (BalancedExtension.map π T.f.hom.hom _)).1 = (e₂ y).1
      rw [splitPieceBalancedEquiv_map_val, e₁.apply_symm_apply, T.f.hom.hom.map_smul, hx₁, (e₂ y).2]
    · intro (x : BalancedExtension π T.X₁.obj) (y : BalancedExtension π T.X₁.obj) hxy
      apply e₁.injective; apply Subtype.ext; apply hinj
      rw [← splitPieceBalancedEquiv_map_val π ι hι0 hadd hmul hπ hsec T.f.hom.hom x,
        ← splitPieceBalancedEquiv_map_val π ι hι0 hadd hmul hπ hsec T.f.hom.hom y]
      exact congrArg (fun z ↦ (e₂ z).1) hxy
    · intro (z : BalancedExtension π T.X₃.obj)
      obtain ⟨y₂, hy₂⟩ := hsurj (e₃ z).1
      refine ⟨e₂.symm ⟨ι 1 • y₂, by
        change ι 1 • (ι 1 • y₂) = _; rw [← mul_smul, ← hmul, one_mul]⟩, ?_⟩
      apply e₃.injective; apply Subtype.ext
      change (e₃ (BalancedExtension.map π T.g.hom.hom _)).1 = (e₃ z).1
      rw [splitPieceBalancedEquiv_map_val, e₂.apply_symm_apply, T.g.hom.hom.map_smul, hy₂, (e₃ z).2]

private theorem finite_of_surjective_ringHom {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (hsurj : Function.Surjective π) :
    let _ := π.toModule; Module.Finite S R := by
  let _ : Module S R := π.toModule
  exact Module.Finite.of_surjective
    ({ toFun := π, map_add' := map_add π, map_smul' := fun s x ↦ map_mul π s x } : S →ₗ[S] R) hsurj

private noncomputable def balancedExtensionRestrSectionEquiv {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (ι : R → S) (hπ : ∀ r, π (ι r) = r) (M : ModuleCat.{u} R) :
    BalancedExtension π ((ModuleCat.restrictScalars π).obj M) ≃ₗ[R] M :=
  let N := (ModuleCat.restrictScalars π).obj M
  let g : N →ₛₗ[π] M :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun s x ↦ ModuleCat.restrictScalars.smul_def π s x }
  let inv : M →ₗ[R] BalancedExtension π N :=
    { toFun := fun x ↦ BalancedExtension.tmul π 1 (show N from x)
      map_add' := fun x y ↦ BalancedExtension.tmul_add 1 (show N from x) (show N from y)
      map_smul' := fun r x ↦ by
        let xn : N := x
        have hsmul : (show N from r • x) = ι r • xn := by
          rw [ModuleCat.restrictScalars.smul_def π (ι r) xn, hπ]
        rw [RingHom.id_apply, hsmul, BalancedExtension.tmul_smul, hπ, one_mul,
          BalancedExtension.smul_tmul, mul_one] }
  LinearEquiv.ofLinearMap (BalancedExtension.lift g) inv
    (LinearMap.ext fun x ↦ by
      change (BalancedExtension.lift g) (BalancedExtension.tmul π 1 (show N from x)) = x
      rw [BalancedExtension.lift_tmul, one_smul]; rfl)
    (BalancedExtension.hom_ext fun x ↦ by
      change BalancedExtension.tmul π 1
          (show N from (BalancedExtension.lift g) (BalancedExtension.tmul π 1 x)) = _
      rw [BalancedExtension.lift_tmul, one_smul]; rfl)

private theorem subsingleton_balancedExtension_orthog_mod {R₁ R₂ S : Type u} [Ring R₁] [Ring R₂]
    [Ring S] (π₁ : S →+* R₁) (π₂ : S →+* R₂) (e₁ : S) (he₁ : π₁ e₁ = 1) (he₂ : π₂ e₁ = 0)
    (M₁ : ModuleCat.{u} R₁) :
    Subsingleton (BalancedExtension π₂ ((ModuleCat.restrictScalars π₁).obj M₁)) := by
  let N₁ := (ModuleCat.restrictScalars π₁).obj M₁
  refine Subsingleton.intro fun a b ↦ ?_
  suffices ∀ z : BalancedExtension π₂ N₁, z = 0 by rw [this a, this b]
  intro z
  induction z using BalancedExtension.induction_on with
  | tmul s₂ x =>
    have hx : (x : N₁) = e₁ • (x : N₁) := by
      have h := ModuleCat.restrictScalars.smul_def π₁ e₁ x; rw [he₁, one_smul] at h; exact h.symm
    rw [hx, BalancedExtension.tmul_smul, he₂, mul_zero, BalancedExtension.zero_tmul]
  | add x y hx hy => rw [hx, hy, add_zero]

end SplitScalarExtension

/-! ### Section 2: Finite-Product Decompositions of `G₀` and `K₀(proj)` -/

section PiDecompositions

private theorem projective_pi_of_finite {R : Type u} [Ring R] {B : Type u} [Finite B]
    (P : B → Type u) [∀ b, AddCommGroup (P b)] [∀ b, Module R (P b)]
    [∀ b, Module.Projective R (P b)] : Module.Projective R (∀ b, P b) := by
  classical
  have _ := Fintype.ofFinite B
  exact Module.Projective.of_equiv'
    (DFinsupp.linearEquivFunOnFintype : (Π₀ b, P b) ≃ₗ[R] (∀ b, P b))

section PiCoordHelpers

variable {B : Type u} (R : B → Type u) [∀ b, Ring (R b)]

private theorem surjective_evalRingHom (b : B) : Function.Surjective (Pi.evalRingHom R b) := by
  classical exact fun r ↦ ⟨Pi.single b r, Pi.single_eq_same b r⟩

private theorem finite_restrictScalars_evalRingHom (b : B) (M : ModuleCat.{u} (R b))
    [Module.Finite (R b) M] :
    Module.Finite (∀ c, R c) ((ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj M) :=
  ((Pi.evalRingHom R b).finite_restrictScalars_iff (surjective_evalRingHom R b) M).mpr inferInstance

private theorem projective_restrictScalars_evalRingHom (b : B) (P : ModuleCat.{u} (R b))
    [Module.Finite (R b) P] [Module.Projective (R b) P] :
    Module.Projective (∀ c, R c) ((ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj P) := by
  classical
  let π := Pi.evalRingHom R b
  have hle : finiteProjectiveModules (R b) ≤
      (finiteProjectiveModules (∀ c, R c)).inverseImage (ModuleCat.restrictScalars π) := by
    rw [π.finiteProjectiveModules_le_inverseImage_restrictScalars_iff]
    let _ : Module (∀ c, R c) (R b) := π.toModule
    let inl : R b →ₗ[∀ c, R c] (∀ c, R c) :=
      { toFun := Pi.single b
        map_add' := Pi.single_add b
        map_smul' := fun s r ↦ funext fun c ↦ by
          change Pi.single b (s b * r) c = s c * Pi.single b r c
          rcases eq_or_ne c b with rfl | hcb <;> simp [Pi.single_eq_same, Pi.single_eq_of_ne, *] }
    let proj : (∀ c, R c) →ₗ[∀ c, R c] R b :=
      { toFun := π, map_add' := map_add π, map_smul' := fun s x ↦ map_mul π s x }
    exact ⟨Module.Finite.of_surjective proj (surjective_evalRingHom R b),
      Module.Projective.of_split inl proj (LinearMap.ext (Pi.single_eq_same b))⟩
  exact (finiteProjectiveModules_iff.mp
    (hle P (finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩))).2

private lemma pi_single_mul_same [DecidableEq B] (b : B) (x y : R b) :
    Pi.single b (x * y) = Pi.single b x * Pi.single b y :=
  funext fun c ↦ by
    change Pi.single b (x * y) c = Pi.single b x c * Pi.single b y c
    rcases eq_or_ne c b with rfl | hcb
    · rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hcb, Pi.single_eq_of_ne hcb, zero_mul]

private lemma pi_single_one_mul_eq [DecidableEq B] (b : B) (s : ∀ c, R c) :
    Pi.single b (1 : R b) * s = Pi.single b (s b) * Pi.single b (1 : R b) :=
  funext fun c ↦ by
    change Pi.single b (1 : R b) c * s c = Pi.single b (s b) c * Pi.single b (1 : R b) c
    rcases eq_or_ne c b with rfl | hcb
    · rw [Pi.single_eq_same, Pi.single_eq_same, one_mul, mul_one]
    · rw [Pi.single_eq_of_ne hcb, zero_mul, mul_zero]

private noncomputable def piCoordExtendModulesK0 (b : B) :
    ExactK0.{u} (finiteModulesExactStructure (∀ b, R b)) →+
      ExactK0.{u} (finiteModulesExactStructure (R b)) := by
  classical
  exact ExactK0.map (splitExtendFG (Pi.evalRingHom R b))
    (isConflationExact_splitExtendFG (Pi.evalRingHom R b) (Pi.single b)
      (Pi.single_zero b) (Pi.single_add b) (pi_single_mul_same R b)
      (Pi.single_eq_same b) (pi_single_one_mul_eq R b))

private noncomputable def piCoordInlModulesK0 (b : B) :
    ExactK0.{u} (finiteModulesExactStructure (R b)) →+
      ExactK0.{u} (finiteModulesExactStructure (∀ b, R b)) :=
  (Pi.evalRingHom R b).finiteModulesK0Restrict
    (finite_of_surjective_ringHom (Pi.evalRingHom R b) (surjective_evalRingHom R b))

private noncomputable def piCoordInlProjectiveFunctor (b : B) :
    (finiteProjectiveModules (R b)).FullSubcategory ⥤
      (finiteProjectiveModules (∀ b, R b)).FullSubcategory :=
  (finiteProjectiveModules (∀ b, R b)).lift
    ((finiteProjectiveModules (R b)).ι ⋙ ModuleCat.restrictScalars (Pi.evalRingHom R b))
    fun P ↦ finiteProjectiveModules_iff.mpr
      ⟨finite_restrictScalars_evalRingHom R b P.obj,
        projective_restrictScalars_evalRingHom R b P.obj⟩

private instance (b : B) : (piCoordInlProjectiveFunctor R b).Additive :=
  have : (piCoordInlProjectiveFunctor R b ⋙ (finiteProjectiveModules (∀ b, R b)).ι).Additive :=
    inferInstanceAs
      ((finiteProjectiveModules (R b)).ι ⋙ ModuleCat.restrictScalars (Pi.evalRingHom R b)).Additive
  Functor.additive_of_comp_faithful _ (finiteProjectiveModules (∀ b, R b)).ι

private noncomputable def piCoordInlProjectiveK0 (b : B) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure (R b)) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure (∀ b, R b)) :=
  ExactK0.map (piCoordInlProjectiveFunctor R b) <| by
    rw [finiteProjectiveModulesExactStructure_eq_split,
      finiteProjectiveModulesExactStructure_eq_split]
    exact ExactStructure.isConflationExact_split _

private lemma splitExtendFG_restrictScalars_obj_obj (b c : B) (M : FGModuleCat.{u} (R b)) :
    ((splitExtendFG (Pi.evalRingHom R c)).obj
      (((Pi.evalRingHom R b).finiteModulesRestrictScalars
        (finite_of_surjective_ringHom (Pi.evalRingHom R b) (surjective_evalRingHom R b))).obj
          M)).obj =
      ModuleCat.of (R c) (BalancedExtension (Pi.evalRingHom R c)
        ((ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj M.obj)) := by
  change ModuleCat.of (R c) (BalancedExtension (Pi.evalRingHom R c)
    (((Pi.evalRingHom R b).finiteModulesRestrictScalars _).obj M).obj) = _
  rw [RingHom.finiteModulesRestrictScalars_obj_obj]

private theorem exactK0_fg_eq_zero_of_subsingleton {R : Type u} [Ring R] (Z : FGModuleCat.{u} R)
    [Subsingleton Z.obj] : (ExactK0.of Z : ExactK0.{u} (finiteModulesExactStructure R)) = 0 :=
  ExactK0.of_eq_zero_of_isZero
    (IsZero.of_full_of_faithful_of_isZero (ModuleCat.isFG R).ι Z
      (ModuleCat.isZero_of_subsingleton Z.obj))

private theorem exactK0_proj_eq_zero_of_subsingleton {R : Type u} [Ring R]
    (Z : (finiteProjectiveModules R).FullSubcategory) [Subsingleton Z.obj] :
    ExactK0.of.{u, u, u + 1} (E := finiteProjectiveModulesExactStructure R) Z = 0 :=
  ExactK0.of_eq_zero_of_isZero
    (IsZero.of_full_of_faithful_of_isZero (finiteProjectiveModules R).ι Z
      (ModuleCat.isZero_of_subsingleton Z.obj))

private theorem piCoordExtendModulesK0_inl_same (b : B)
    (x : ExactK0.{u} (finiteModulesExactStructure (R b))) :
    piCoordExtendModulesK0 R b (piCoordInlModulesK0 R b x) = x := by
  classical
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (piCoordExtendModulesK0 R b).comp (piCoordInlModulesK0 R b))
    (g := AddMonoidHom.id _) fun M ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, piCoordInlModulesK0, piCoordExtendModulesK0,
    RingHom.finiteModulesK0Restrict_of, ExactK0.map_of, AddMonoidHom.id_apply]
  exact ExactK0.of_congr (ObjectProperty.isoMk _
    (eqToIso (splitExtendFG_restrictScalars_obj_obj R b b M) ≪≫
      (balancedExtensionRestrSectionEquiv (Pi.evalRingHom R b) (Pi.single b)
        (Pi.single_eq_same b) M.obj).toModuleIso))

private theorem piCoordExtendModulesK0_inl_ne {b c : B} (hbc : b ≠ c)
    (x : ExactK0.{u} (finiteModulesExactStructure (R b))) :
    piCoordExtendModulesK0 R c (piCoordInlModulesK0 R b x) = 0 := by
  classical
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (piCoordExtendModulesK0 R c).comp (piCoordInlModulesK0 R b))
    (g := 0) fun M ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, piCoordInlModulesK0, piCoordExtendModulesK0,
    RingHom.finiteModulesK0Restrict_of, ExactK0.map_of, AddMonoidHom.zero_apply]
  let hf := finite_of_surjective_ringHom (Pi.evalRingHom R b) (surjective_evalRingHom R b)
  have _ : Subsingleton (((splitExtendFG (Pi.evalRingHom R c)).obj
      (((Pi.evalRingHom R b).finiteModulesRestrictScalars hf).obj M)).obj) := by
    rw [splitExtendFG_restrictScalars_obj_obj]
    exact subsingleton_balancedExtension_orthog_mod (Pi.evalRingHom R b) (Pi.evalRingHom R c)
      (Pi.single b 1) (Pi.single_eq_same b 1) (Pi.single_eq_of_ne hbc.symm 1) M.obj
  exact exactK0_fg_eq_zero_of_subsingleton _

private theorem piProjectiveExtend_inl_same (b : B)
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure (R b))) :
    (Pi.evalRingHom R b).finiteProjectiveModulesK0Extend (piCoordInlProjectiveK0 R b x) = x := by
  classical
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (Pi.evalRingHom R b).finiteProjectiveModulesK0Extend.comp (piCoordInlProjectiveK0 R b))
    (g := AddMonoidHom.id _) fun P ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, piCoordInlProjectiveK0, ExactK0.map_of, AddMonoidHom.id_apply]
  exact (Pi.evalRingHom R b).finiteProjectiveModulesK0Extend_of_linearEquiv
    ((piCoordInlProjectiveFunctor R b).obj P) P
    (balancedExtensionRestrSectionEquiv (Pi.evalRingHom R b) (Pi.single b)
      (Pi.single_eq_same b) P.obj)

private theorem piProjectiveExtend_inl_ne {b c : B} (hbc : b ≠ c)
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure (R b))) :
    (Pi.evalRingHom R c).finiteProjectiveModulesK0Extend (piCoordInlProjectiveK0 R b x) = 0 := by
  classical
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (Pi.evalRingHom R c).finiteProjectiveModulesK0Extend.comp (piCoordInlProjectiveK0 R b))
    (g := 0) fun P ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, piCoordInlProjectiveK0, ExactK0.map_of,
    RingHom.finiteProjectiveModulesK0Extend_of, AddMonoidHom.zero_apply]
  have _ : Subsingleton (((Pi.evalRingHom R c).finiteProjectiveModulesExtendScalars.obj
      ((piCoordInlProjectiveFunctor R b).obj P)).obj) := by
    rw [(Pi.evalRingHom R c).finiteProjectiveModulesExtendScalars_obj_obj]
    exact subsingleton_balancedExtension_orthog_mod (Pi.evalRingHom R b) (Pi.evalRingHom R c)
      (Pi.single b (1 : R b)) (Pi.single_eq_same b 1) (Pi.single_eq_of_ne hbc.symm 1) P.obj
  exact exactK0_proj_eq_zero_of_subsingleton _

private noncomputable def piBalancedModuleDecompEquiv [Fintype B] [DecidableEq B]
    (M : Type u) [AddCommGroup M] [Module (∀ b, R b) M] :
    M ≃ₗ[∀ b, R b]
      ∀ b, (ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj
        (ModuleCat.of (R b) (BalancedExtension (Pi.evalRingHom R b) M)) := by
  let A (b : B) := (ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj
    (ModuleCat.of (R b) (BalancedExtension (Pi.evalRingHom R b) M))
  let eb (b : B) := splitPieceBalancedEquiv (Pi.evalRingHom R b) (Pi.single b)
    (Pi.single_zero b) (Pi.single_add b) (pi_single_mul_same R b)
    (Pi.single_eq_same b) (pi_single_one_mul_eq R b) M
  let ψ (b : B) := (splitPieceSubgroup (Pi.single b 1) M).subtype.comp (eb b).toAddMonoidHom
  let tb (b : B) (m : M) : A b := BalancedExtension.tmul (Pi.evalRingHom R b) 1 m
  let φ : M →ₗ[∀ b, R b] ∀ b, A b :=
    { toFun := fun m b ↦ tb b m
      map_add' := fun x y ↦ funext fun b ↦ BalancedExtension.tmul_add 1 x y
      map_smul' := fun r m ↦ funext fun b ↦ by
        change tb b (r • m) = r • tb b m
        rw [ModuleCat.restrictScalars.smul_def (Pi.evalRingHom R b)]
        change BalancedExtension.tmul (Pi.evalRingHom R b) 1 (r • m) =
          r b • BalancedExtension.tmul (Pi.evalRingHom R b) 1 m
        rw [BalancedExtension.tmul_smul, Pi.evalRingHom_apply, one_mul,
          BalancedExtension.smul_tmul, mul_one] }
  refine LinearEquiv.ofBijective φ
    ⟨fun x y hxy ↦ ?_, fun z ↦ ⟨∑ b, ψ b (z b), funext fun c ↦ ?_⟩⟩
  · have h1 : (∑ b, ψ b (tb b x)) = ∑ b, ψ b (tb b y) :=
      congrArg (fun (p : ∀ b, A b) ↦ ∑ b, ψ b (p b)) hxy
    have key (m : M) : (∑ b, ψ b (tb b m)) = m := by
      have hterm : (∑ b, ψ b (tb b m)) = ∑ b, Pi.single b (1 : R b) • m :=
        Finset.sum_congr rfl fun b _ ↦ splitPieceBalancedEquiv_tmul_val ..
      have hsum1 : (∑ i : B, Pi.single i (1 : R i)) = 1 :=
        funext fun _ ↦ by simp [Finset.sum_apply]
      rw [hterm, ← Finset.sum_smul, hsum1, one_smul]
    rwa [key x, key y] at h1
  · have hmap : BalancedExtension.tmul (Pi.evalRingHom R c) 1 (∑ b, ψ b (z b)) =
        ∑ b, BalancedExtension.tmul (Pi.evalRingHom R c) 1 (ψ b (z b)) := by
      change (φ (∑ b, ψ b (z b))) c = _; rw [map_sum, Finset.sum_apply]; rfl
    change BalancedExtension.tmul (Pi.evalRingHom R c) 1 (∑ b, ψ b (z b)) = z c
    rw [hmap, Finset.sum_eq_single c]
    · exact tmul_sub_piece_same ..
    · intro b _ hbc
      exact tmul_sub_piece_orthog (Pi.evalRingHom R b) (Pi.evalRingHom R c) (Pi.single b)
        (Pi.single_zero b) (Pi.single_add b) (pi_single_mul_same R b) (Pi.single_eq_same b)
        (pi_single_one_mul_eq R b) (fun rb ↦ Pi.single_eq_of_ne hbc.symm rb) M (z b)
    · intro hc; exact absurd (Finset.mem_univ c) hc

end PiCoordHelpers

private noncomputable def piFinsetInsertEquiv {R : Type u} [Ring R] {B : Type u} [DecidableEq B]
    (M : B → Type u) [∀ b, AddCommGroup (M b)] [∀ b, Module R (M b)]
    {a : B} {s : Finset B} (has : a ∉ s) :
    (∀ b : (insert a s : Finset B), M b.1) ≃ₗ[R] M a × (∀ b : s, M b.1) where
  toFun x := (x ⟨a, Finset.mem_insert_self a s⟩, fun b ↦ x ⟨b.1, Finset.mem_insert_of_mem b.2⟩)
  invFun p := fun ⟨b, hb⟩ ↦
    if h : b = a then h ▸ p.1 else p.2 ⟨b, (Finset.mem_insert.mp hb).resolve_left h⟩
  left_inv _ := funext fun ⟨b, _⟩ ↦ by dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun ⟨b, hb⟩ ↦ by
    simp [show b ≠ a from fun h ↦ has (h ▸ hb)])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def piUnivLinearEquiv {R : Type u} [Ring R] {B : Type u} [Fintype B]
    (A : B → Type u) [∀ b, AddCommGroup (A b)] [∀ b, Module R (A b)] :
    (∀ b, A b) ≃ₗ[R] (∀ b : (Finset.univ : Finset B), A b.1) where
  toFun x b := x b.1
  invFun x b := x ⟨b, Finset.mem_univ b⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exactK0_fgModuleCat_pi {R : Type u} [Ring R] {B : Type u}
    (M : B → Type u) [∀ b, AddCommGroup (M b)] [∀ b, Module R (M b)] [∀ b, Module.Finite R (M b)]
    (s : Finset B) :
    (ExactK0.of (FGModuleCat.of R (∀ b : s, M b.1)) :
        ExactK0.{u} (finiteModulesExactStructure R)) =
      ∑ b ∈ s, ExactK0.of (FGModuleCat.of R (M b)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have _ : Subsingleton (FGModuleCat.of R (∀ b : (∅ : Finset B), M b.1)).obj :=
      inferInstanceAs (Subsingleton (∀ b : (∅ : Finset B), M b.1))
    exact exactK0_fg_eq_zero_of_subsingleton _
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ← ih,
      ExactK0.of_congr (piFinsetInsertEquiv M has).toFGModuleCatIso, exactK0_fgModuleCat_prod]

private theorem exactK0_proj_pi {R : Type u} [Ring R] {B : Type u}
    (P : B → Type u) [∀ b, AddCommGroup (P b)] [∀ b, Module R (P b)]
    [∀ b, Module.Finite R (P b)] [∀ b, Module.Projective R (P b)] (s : Finset B) :
    ExactK0.of.{u, u, u + 1} (E := finiteProjectiveModulesExactStructure R)
        ⟨ModuleCat.of R (∀ b : s, P b.1),
          finiteProjectiveModules_iff.mpr ⟨inferInstance, projective_pi_of_finite _⟩⟩ =
      ∑ b ∈ s, ExactK0.of.{u, u, u + 1} (E := finiteProjectiveModulesExactStructure R)
        ⟨ModuleCat.of R (P b),
          finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have _ : Subsingleton (ModuleCat.of R (∀ b : (∅ : Finset B), P b.1)) :=
      inferInstanceAs (Subsingleton (∀ b : (∅ : Finset B), P b.1))
    exact exactK0_proj_eq_zero_of_subsingleton _
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ← ih]
    have hsplit : SplitK0.of.{u}
          (⟨ModuleCat.of R (∀ b : (insert a s : Finset B), P b.1),
            finiteProjectiveModules_iff.mpr ⟨inferInstance, projective_pi_of_finite _⟩⟩ :
            (finiteProjectiveModules R).FullSubcategory) =
        SplitK0.of.{u} ⟨ModuleCat.of R (P a),
            finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ +
          SplitK0.of.{u} ⟨ModuleCat.of R (∀ b : s, P b.1),
            finiteProjectiveModules_iff.mpr ⟨inferInstance, projective_pi_of_finite _⟩⟩ :=
      SplitK0.of_eq_add_of_linearEquiv_prod (piFinsetInsertEquiv P has)
    simpa only [map_add, ExactK0.fromSplit_of] using
      congrArg (ExactK0.fromSplit.{u, u, u + 1} (E := finiteProjectiveModulesExactStructure R))
        hsplit

/-- The Cartesian product `∀ b, M b` of a finite family of finitely generated modules over `R b`,
viewed as an object of `FGModuleCat (∀ b, R b)` with scalars acting coordinatewise. -/
noncomputable def fgModuleCatPiObj {B : Type u} [Fintype B] {R : B → Type u} [∀ b, Ring (R b)]
    (M : ∀ b, FGModuleCat.{u} (R b)) : FGModuleCat.{u} (∀ b, R b) :=
  let A (b : B) : Type u := (ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj (M b).obj
  have _ : ∀ b, Module.Finite (∀ c, R c) (A b) :=
    fun b ↦ finite_restrictScalars_evalRingHom R b (M b).obj
  ⟨ModuleCat.of (∀ b, R b) (∀ b, A b),
    (ModuleCat.isFG_iff _).mpr (Module.Finite.pi (R := ∀ b, R b) (M := A))⟩

/-- Underlying `ModuleCat (∀ b, R b)` object of `TauCeti.fgModuleCatPiObj M`. -/
@[simp]
theorem fgModuleCatPiObj_obj {B : Type u} [Fintype B] {R : B → Type u} [∀ b, Ring (R b)]
    (M : ∀ b, FGModuleCat.{u} (R b)) :
    (fgModuleCatPiObj M).obj =
      ModuleCat.of (∀ b, R b)
        (∀ b, (ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj (M b).obj) := by rfl

/-- The Cartesian product `∀ b, P b` of a finite family of finitely generated projective modules
over `R b`, viewed as an object of `(finiteProjectiveModules (∀ b, R b)).FullSubcategory`. -/
noncomputable def finiteProjectiveModulesPiObj {B : Type u} [Fintype B] {R : B → Type u}
    [∀ b, Ring (R b)] (P : ∀ b, (finiteProjectiveModules (R b)).FullSubcategory) :
    (finiteProjectiveModules (∀ b, R b)).FullSubcategory :=
  let A (b : B) : Type u := (ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj (P b).obj
  have _ : ∀ b, Module.Finite (∀ c, R c) (A b) :=
    fun b ↦ finite_restrictScalars_evalRingHom R b (P b).obj
  have _ : ∀ b, Module.Projective (∀ c, R c) (A b) :=
    fun b ↦ projective_restrictScalars_evalRingHom R b (P b).obj
  ⟨ModuleCat.of (∀ b, R b) (∀ b, A b),
    finiteProjectiveModules_iff.mpr
      ⟨Module.Finite.pi (R := ∀ b, R b) (M := A), projective_pi_of_finite A⟩⟩

/-- Underlying `ModuleCat (∀ b, R b)` object of `TauCeti.finiteProjectiveModulesPiObj P`. -/
@[simp]
theorem finiteProjectiveModulesPiObj_obj {B : Type u} [Fintype B] {R : B → Type u}
    [∀ b, Ring (R b)] (P : ∀ b, (finiteProjectiveModules (R b)).FullSubcategory) :
    (finiteProjectiveModulesPiObj P).obj =
      ModuleCat.of (∀ b, R b)
        (∀ b, (ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj (P b).obj) := by rfl

/-- Finite-product additivity of `G₀(mod R)`: for any finite family of associative unital rings
`R : B → Type u`, coordinate scalar extension induces a canonical additive equivalence
`G₀(mod (∀ b, R b)) ≃+ ∀ b, G₀(mod (R b))`. -/
noncomputable def finiteModulesK0PiEquiv {B : Type u} [Fintype B] (R : B → Type u)
    [∀ b, Ring (R b)] :
    ExactK0.{u} (finiteModulesExactStructure (∀ b, R b)) ≃+
      ∀ b, ExactK0.{u} (finiteModulesExactStructure (R b)) := by
  classical
  let fwd := AddMonoidHom.pi fun b ↦ piCoordExtendModulesK0 R b
  let bwd : (∀ b, ExactK0.{u} (finiteModulesExactStructure (R b))) →+
      ExactK0.{u} (finiteModulesExactStructure (∀ b, R b)) :=
    AddMonoidHom.mk' (fun f ↦ ∑ b, piCoordInlModulesK0 R b (f b))
      (fun f g ↦ by simp [Finset.sum_add_distrib])
  refine AddMonoidHom.toAddEquiv fwd bwd (ExactK0.hom_ext fun M ↦ ?_) (AddMonoidHom.ext fun f ↦ ?_)
  · simp only [fwd, bwd, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
      AddMonoidHom.pi_apply, AddMonoidHom.id_apply]
    let A (b : B) : Type u :=
      (ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj
        (ModuleCat.of (R b) (BalancedExtension (Pi.evalRingHom R b) M.obj))
    have _ : ∀ b, Module.Finite (∀ c, R c) (A b) :=
      fun b ↦ finite_restrictScalars_evalRingHom R b
        (ModuleCat.of (R b) (BalancedExtension (Pi.evalRingHom R b) M.obj))
    have hM : (ExactK0.of M : ExactK0.{u} (finiteModulesExactStructure (∀ b, R b))) =
        ExactK0.of (FGModuleCat.of (∀ b, R b) (∀ b : (Finset.univ : Finset B), A b.1)) :=
      ExactK0.of_congr
        ((piBalancedModuleDecompEquiv R M.obj).trans (piUnivLinearEquiv A)).toFGModuleCatIso
    conv_rhs => rw [hM, exactK0_fgModuleCat_pi A Finset.univ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [piCoordExtendModulesK0, ExactK0.map_of, piCoordInlModulesK0,
      RingHom.finiteModulesK0Restrict_of]
    let hf := finite_of_surjective_ringHom (Pi.evalRingHom R b) (surjective_evalRingHom R b)
    exact ExactK0.of_congr (ObjectProperty.isoMk _ (eqToIso
      (RingHom.finiteModulesRestrictScalars_obj_obj (Pi.evalRingHom R b) hf
        ((splitExtendFG (Pi.evalRingHom R b)).obj M))))
  · ext c
    change piCoordExtendModulesK0 R c (∑ b, piCoordInlModulesK0 R b (f b)) = f c
    rw [map_sum, Finset.sum_eq_single c]
    · exact piCoordExtendModulesK0_inl_same R c (f c)
    · intro b _ hbc; exact piCoordExtendModulesK0_inl_ne R hbc (f b)
    · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Coordinate evaluation of `TauCeti.finiteModulesK0PiEquiv` on an object class `[M]`. -/
@[simp]
theorem finiteModulesK0PiEquiv_of_apply {B : Type u} [Fintype B] (R : B → Type u)
    [∀ b, Ring (R b)] (M : FGModuleCat.{u} (∀ b, R b)) (b : B) :
    finiteModulesK0PiEquiv R (ExactK0.of M) b =
      ExactK0.of (FGModuleCat.of (R b) (BalancedExtension (Pi.evalRingHom R b) M.obj)) := by
  classical
  simp only [finiteModulesK0PiEquiv, AddMonoidHom.toAddEquiv_apply, AddMonoidHom.pi_apply,
    piCoordExtendModulesK0, ExactK0.map_of]
  rfl

/-- Inverse of `TauCeti.finiteModulesK0PiEquiv` sends `(b ↦ [M b])` to `[∀ b, M b]`. -/
@[simp]
theorem finiteModulesK0PiEquiv_symm_of {B : Type u} [Fintype B] (R : B → Type u)
    [∀ b, Ring (R b)] (M : ∀ b, FGModuleCat.{u} (R b)) :
    (finiteModulesK0PiEquiv R).symm (fun b ↦ ExactK0.of (M b)) =
      ExactK0.of (fgModuleCatPiObj M) := by
  classical
  let A (c : B) : Type u := (ModuleCat.restrictScalars (Pi.evalRingHom R c)).obj (M c).obj
  have _ : ∀ c, Module.Finite (∀ d, R d) (A c) :=
    fun c ↦ finite_restrictScalars_evalRingHom R c (M c).obj
  have hcongr : (ExactK0.of (fgModuleCatPiObj M) :
      ExactK0.{u} (finiteModulesExactStructure (∀ c, R c))) =
      ExactK0.of (FGModuleCat.of (∀ c, R c) (∀ c : (Finset.univ : Finset B), A c.1)) :=
    ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (fgModuleCatPiObj_obj M) ≪≫ (piUnivLinearEquiv A).toModuleIso))
  change (∑ c, piCoordInlModulesK0 R c (ExactK0.of (M c))) = _
  rw [hcongr, exactK0_fgModuleCat_pi A Finset.univ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [piCoordInlModulesK0, RingHom.finiteModulesK0Restrict_of]
  let hf := finite_of_surjective_ringHom (Pi.evalRingHom R c) (surjective_evalRingHom R c)
  exact ExactK0.of_congr (ObjectProperty.isoMk _ (eqToIso
    (RingHom.finiteModulesRestrictScalars_obj_obj (Pi.evalRingHom R c) hf (M c))))

/-- Finite-product additivity of projective `K₀`: for any finite family of associative unital rings
`R : B → Type u`, coordinate scalar extension induces a canonical additive equivalence
`K₀(proj (∀ b, R b)) ≃+ ∀ b, K₀(proj (R b))`. -/
noncomputable def finiteProjectiveModulesK0PiEquiv {B : Type u} [Fintype B] (R : B → Type u)
    [∀ b, Ring (R b)] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure (∀ b, R b)) ≃+
      ∀ b, ExactK0.{u} (finiteProjectiveModulesExactStructure (R b)) := by
  classical
  let fwd := AddMonoidHom.pi fun b ↦
    (Pi.evalRingHom R b : (∀ c, R c) →+* R b).finiteProjectiveModulesK0Extend
  let bwd : (∀ b, ExactK0.{u} (finiteProjectiveModulesExactStructure (R b))) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure (∀ b, R b)) :=
    AddMonoidHom.mk' (fun f ↦ ∑ b, piCoordInlProjectiveK0 R b (f b))
      (fun f g ↦ by simp_rw [Pi.add_apply, map_add]; exact Finset.sum_add_distrib)
  refine AddMonoidHom.toAddEquiv fwd bwd (ExactK0.hom_ext fun P ↦ ?_) (AddMonoidHom.ext fun f ↦ ?_)
  · change (∑ b, piCoordInlProjectiveK0 R b
        ((Pi.evalRingHom R b : (∀ c, R c) →+* R b).finiteProjectiveModulesK0Extend
          (ExactK0.of.{u, u, u + 1} P))) = ExactK0.of.{u, u, u + 1} P
    let A (b : B) : Type u :=
      (ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj
        (ModuleCat.of (R b) (BalancedExtension (Pi.evalRingHom R b) P.obj))
    have _ : ∀ b, Module.Finite (∀ c, R c) (A b) :=
      fun b ↦ finite_restrictScalars_evalRingHom R b _
    have _ : ∀ b, Module.Projective (∀ c, R c) (A b) :=
      fun b ↦ projective_restrictScalars_evalRingHom R b _
    have hP : ExactK0.of.{u, u, u + 1} (E := finiteProjectiveModulesExactStructure (∀ b, R b)) P =
        ExactK0.of.{u, u, u + 1} ⟨ModuleCat.of (∀ b, R b) (∀ b : (Finset.univ : Finset B), A b.1),
          finiteProjectiveModules_iff.mpr ⟨inferInstance, projective_pi_of_finite _⟩⟩ :=
      ExactK0.of_congr (ObjectProperty.isoMk _
        ((piBalancedModuleDecompEquiv R P.obj).trans (piUnivLinearEquiv A)).toModuleIso)
    conv_rhs => rw [hP, exactK0_proj_pi A Finset.univ]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RingHom.finiteProjectiveModulesK0Extend_of, piCoordInlProjectiveK0, ExactK0.map_of]
    refine ExactK0.of_congr (ObjectProperty.isoMk _ (eqToIso ?_))
    change (ModuleCat.restrictScalars (Pi.evalRingHom R b)).obj
        (((Pi.evalRingHom R b).finiteProjectiveModulesExtendScalars.obj P).obj) =
      ModuleCat.of (∀ c, R c) (A b)
    rw [(Pi.evalRingHom R b).finiteProjectiveModulesExtendScalars_obj_obj]
  · ext c
    change (Pi.evalRingHom R c : (∀ d, R d) →+* R c).finiteProjectiveModulesK0Extend
      (∑ b, piCoordInlProjectiveK0 R b (f b)) = f c
    rw [map_sum, Finset.sum_eq_single c]
    · exact piProjectiveExtend_inl_same R c (f c)
    · intro b _ hbc; exact piProjectiveExtend_inl_ne R hbc (f b)
    · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Coordinate evaluation of `TauCeti.finiteProjectiveModulesK0PiEquiv`. -/
@[simp]
theorem finiteProjectiveModulesK0PiEquiv_apply {B : Type u} [Fintype B] (R : B → Type u)
    [∀ b, Ring (R b)]
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure (∀ b, R b))) (b : B) :
    finiteProjectiveModulesK0PiEquiv R x b =
      (Pi.evalRingHom R b : (∀ c, R c) →+* R b).finiteProjectiveModulesK0Extend x := by
  classical rfl

/-- Inverse of `TauCeti.finiteProjectiveModulesK0PiEquiv` sends `(b ↦ [P b])` to `[∀ b, P b]`. -/
@[simp]
theorem finiteProjectiveModulesK0PiEquiv_symm_of {B : Type u} [Fintype B] (R : B → Type u)
    [∀ b, Ring (R b)] (P : ∀ b, (finiteProjectiveModules (R b)).FullSubcategory) :
    (finiteProjectiveModulesK0PiEquiv R).symm (fun b ↦ ExactK0.of.{u, u, u + 1} (P b)) =
      ExactK0.of.{u, u, u + 1} (finiteProjectiveModulesPiObj P) := by
  classical
  let A (b : B) : Type u := ((piCoordInlProjectiveFunctor R b).obj (P b)).obj
  have hcongr : ExactK0.of.{u, u, u + 1} (E := finiteProjectiveModulesExactStructure (∀ c, R c))
        (finiteProjectiveModulesPiObj P) =
      ExactK0.of.{u, u, u + 1} ⟨ModuleCat.of (∀ c, R c) (∀ c : (Finset.univ : Finset B), A c.1),
        finiteProjectiveModules_iff.mpr ⟨inferInstance, projective_pi_of_finite _⟩⟩ :=
    ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (finiteProjectiveModulesPiObj_obj P) ≪≫ (piUnivLinearEquiv A).toModuleIso))
  change (∑ c, piCoordInlProjectiveK0 R c (ExactK0.of.{u, u, u + 1} (P c))) = _
  rw [hcongr, exactK0_proj_pi A Finset.univ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [piCoordInlProjectiveK0, ExactK0.map_of]; rfl

end PiDecompositions

end TauCeti
