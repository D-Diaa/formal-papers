module

public import PaperLib.Algebra.KTheory.ReducedK0.Basic

import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Augmentation Splitting, Stably Free Criterion, and Inner Invariance for `K₀` and `K̃₀`

Given any unital ring homomorphism `ε : R →+* ℤ` (in particular, the integral group-ring
augmentation `ℤ[G] →+* ℤ`), extension of scalars `ℤ ⊗_R -` and `ℤ`-rank define a homomorphism
`augmentedRankHom ε : K₀(R) →+ ℤ` splitting `freeClassHom R`. This yields a natural direct-sum
decomposition `K₀(R) ≃+ ℤ × K̃₀(R)`, identifies `ker(rk_ε) ≃+ K̃₀(R)`, and characterizes vanishing
in `K̃₀(R)` as stable freeness `[P] = 0 ↔ ∃ n k, P × Rᵏ ≃ₗ[R] Rⁿ⁺ᵏ`.

This module also establishes triviality of inner endomorphisms on `K₀(R)` and `K̃₀(R)` (hence of
group conjugation on `K₀(ℤ[G])` and `K̃₀(ℤ[G])`) and vanishing of `K̃₀(ℤ[G])` for trivial groups
and monoids `G`.

## Main declarations

* `TauCeti.instFiniteIntBalancedExtension`, `TauCeti.instProjectiveIntBalancedExtension`,
  `TauCeti.instFreeIntBalancedExtension`: finiteness, projectivity, and freeness of `ℤ ⊗_R M`.
* `TauCeti.augmentedRankHom`, `TauCeti.reducedSectionHom`, `TauCeti.augmentedK0SplittingEquiv`,
  `TauCeti.augmentedRankKerEquiv`: augmentation rank, section, splitting `K₀(R) ≃+ ℤ × K̃₀(R)`,
  and kernel identification `ker(rk_ε) ≃+ K̃₀(R)`.
* `TauCeti.groupRingRankHom`, `TauCeti.groupRingK0SplittingEquiv`: specializations to `ℤ[G]` and
  naturality along monoid homomorphisms.
* `TauCeti.ReducedProjectiveK0.mk_of_eq_zero_iff_stablyFree`: stably free characterization.
* `RingHom.finiteProjectiveModulesK0Extend_eq_id_of_inner`,
  `TauCeti.ReducedProjectiveK0.map_eq_id_of_inner`,
  `MonoidAlgebra.mapDomainRingHom_conj_finiteProjectiveModulesK0Extend`: inner automorphism and
  conjugation invariance.
* `TauCeti.monoidAlgebraSubsingletonIntRingEquiv`,
  `TauCeti.instSubsingletonReducedProjectiveK0MonoidAlgebra`,
  `TauCeti.ReducedProjectiveK0.subsingleton_monoidAlgebra_of_subsingleton`: trivial-group
  vanishing of `K̃₀(ℤ[G])`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace TauCeti

/-! ### Augmentation splitting of `K₀` and stably free criterion
(`\label{thm:ktheory-k0-augmentation-splitting}`) -/

section Augmentation

/-- For a unital ring homomorphism `ε : R →+* ℤ`, the extension of scalars `ℤ ⊗_R M` of a finitely
generated `R`-module is finitely generated over `ℤ` for `AddCommGroup.toIntModule`. -/
instance instFiniteIntBalancedExtension {R : Type u} [Ring R] (ε : R →+* ℤ) (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    @Module.Finite ℤ (BalancedExtension ε M) _ _ (AddCommGroup.toIntModule _) := by
  have h : @Module.Finite ℤ (BalancedExtension ε M) _ _ (BalancedExtension.instModule ε M) :=
    inferInstance
  rwa [Subsingleton.elim (BalancedExtension.instModule ε M)
    (AddCommGroup.toIntModule (BalancedExtension ε M))] at h

/-- For a unital ring homomorphism `ε : R →+* ℤ`, the extension of scalars `ℤ ⊗_R M` of a
projective `R`-module is projective over `ℤ` for `AddCommGroup.toIntModule`. -/
instance instProjectiveIntBalancedExtension {R : Type u} [Ring R] (ε : R →+* ℤ) (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Projective R M] :
    @Module.Projective ℤ _ (BalancedExtension ε M) _ (AddCommGroup.toIntModule _) := by
  have h : @Module.Projective ℤ _ (BalancedExtension ε M) _ (BalancedExtension.instModule ε M) :=
    inferInstance
  rwa [Subsingleton.elim (BalancedExtension.instModule ε M)
    (AddCommGroup.toIntModule (BalancedExtension ε M))] at h

private instance instFreeBalancedExtensionInstModule {R : Type u} [Ring R] (ε : R →+* ℤ)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Projective R M] :
    @Module.Free ℤ (BalancedExtension ε M) _ _ (BalancedExtension.instModule ε M) :=
  let _ : Module ℤ (BalancedExtension ε M) := BalancedExtension.instModule ε M
  Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
    (LinearMap.id : BalancedExtension ε M →ₗ[ℤ] BalancedExtension ε M) Function.injective_id

/-- For a unital ring homomorphism `ε : R →+* ℤ`, the extension of scalars `ℤ ⊗_R M` of a
projective `R`-module is a free `ℤ`-module for `AddCommGroup.toIntModule`. -/
instance instFreeIntBalancedExtension {R : Type u} [Ring R] (ε : R →+* ℤ) (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Projective R M] :
    @Module.Free ℤ (BalancedExtension ε M) _ _ (AddCommGroup.toIntModule _) := by
  have h : @Module.Free ℤ (BalancedExtension ε M) _ _ (BalancedExtension.instModule ε M) :=
    inferInstance
  rwa [Subsingleton.elim (BalancedExtension.instModule ε M)
    (AddCommGroup.toIntModule (BalancedExtension ε M))] at h

private lemma finrank_int_eq_of_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {mA : Module ℤ A} {mB : Module ℤ B} (mA' : Module ℤ A) (mB' : Module ℤ B)
    (θ : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ A B _ _ mA mB) :
    @Module.finrank ℤ A _ _ mA' = @Module.finrank ℤ B _ _ mB' := by
  rw [Subsingleton.elim mA' (AddCommGroup.toIntModule A),
    Subsingleton.elim mB' (AddCommGroup.toIntModule B)]
  let _ : Module ℤ A := AddCommGroup.toIntModule A
  let _ : Module ℤ B := AddCommGroup.toIntModule B
  exact (AddEquiv.toIntLinearEquiv ⟨θ.toEquiv, θ.map_add'⟩).finrank_eq

private noncomputable def augmentedRankSplitInvariant {R : Type u} [Ring R] (ε : R →+* ℤ) :
    SplitK0.AdditiveInvariant (finiteProjectiveModules R).FullSubcategory ℤ where
  obj P := (Module.finrank ℤ (BalancedExtension ε P.obj) : ℤ)
  map_iso P Q e := by
    let θ := BalancedExtension.congr ε ((finiteProjectiveModules R).ι.mapIso e).toLinearEquiv
    exact congrArg Nat.cast (finrank_int_eq_of_equiv _ _
      (θ : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ _ _ _ _
        (BalancedExtension.instModule ε P.obj) (BalancedExtension.instModule ε Q.obj)))
  map_biprod P Q := by
    let mProd := @Prod.instModule ℤ (BalancedExtension ε P.obj) (BalancedExtension ε Q.obj) _ _ _
      (BalancedExtension.instModule ε P.obj) (BalancedExtension.instModule ε Q.obj)
    let mStd := @Prod.instModule ℤ (BalancedExtension ε P.obj) (BalancedExtension ε Q.obj) _ _ _
      (AddCommGroup.toIntModule _) (AddCommGroup.toIntModule _)
    have h₁₂ : Module.finrank ℤ (BalancedExtension ε (P ⊞ Q).obj) =
        @Module.finrank ℤ (BalancedExtension ε P.obj × BalancedExtension ε Q.obj) _ _ mStd :=
      finrank_int_eq_of_equiv _ mStd
        ((BalancedExtension.congr ε (FiniteProjectiveModules.biprodLinearEquiv P Q)).trans
          (BalancedExtension.prodRightEquiv ε P.obj Q.obj) :
          @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ _ _ _ _
            (BalancedExtension.instModule ε (P ⊞ Q).obj) mProd)
    have h₃ := @Module.finrank_prod ℤ (BalancedExtension ε P.obj) (BalancedExtension ε Q.obj) _ _ _
      (AddCommGroup.toIntModule _) (AddCommGroup.toIntModule _) _ _ _ _ _
    rw [finrank_int_eq_of_equiv (AddCommGroup.toIntModule _) _ (LinearEquiv.refl ℤ _),
      finrank_int_eq_of_equiv (AddCommGroup.toIntModule _) _ (LinearEquiv.refl ℤ _)] at h₃
    exact_mod_cast h₁₂.trans h₃

/-- The `ε`-rank homomorphism `rk_ε : K₀(R) →+ ℤ` associated to a unital ring homomorphism
`ε : R →+* ℤ`, sending `[P]` to `finrank_ℤ (ℤ ⊗_R P)`. -/
noncomputable def augmentedRankHom {R : Type u} [Ring R] (ε : R →+* ℤ) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) →+ ℤ :=
  (SplitK0.lift.{u, u, u + 1, 0} (augmentedRankSplitInvariant ε)).comp
    (finiteProjectiveModulesFromSplitEquiv R).symm.toAddMonoidHom

/-- `augmentedRankHom ε` sends `[P]` to `Module.finrank ℤ (BalancedExtension ε P.obj)`. -/
@[simp] theorem augmentedRankHom_of {R : Type u} [Ring R] (ε : R →+* ℤ)
    (P : (finiteProjectiveModules R).FullSubcategory) :
    augmentedRankHom ε (ExactK0.of.{u, u, u + 1} P) =
      (Module.finrank ℤ (BalancedExtension ε P.obj) : ℤ) := by
  change SplitK0.lift.{u, u, u + 1, 0} (augmentedRankSplitInvariant ε)
      ((finiteProjectiveModulesFromSplitEquiv R).symm (ExactK0.of.{u, u, u + 1} P)) = _
  rw [finiteProjectiveModulesFromSplitEquiv_symm_of, SplitK0.lift_of]; rfl

/-- On the regular module `R`, `ℤ ⊗_R R` has `ℤ`-rank `1`. -/
@[simp] theorem finrank_int_balancedExtension_self {R : Type u} [Ring R] (ε : R →+* ℤ) :
    Module.finrank ℤ (BalancedExtension ε R) = 1 :=
  (finrank_int_eq_of_equiv _ Semiring.toModule
    (BalancedExtension.ringRight ε :
      @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ _ _ _ _
        (BalancedExtension.instModule ε R) Semiring.toModule)).trans
    (Module.finrank_self ℤ)

/-- The `ε`-rank of the regular module `[R]` is `1`. -/
theorem augmentedRankHom_freeUnitObj {R : Type u} [Ring R] (ε : R →+* ℤ) :
    augmentedRankHom ε (ExactK0.of.{u, u, u + 1} (freeUnitObj R)) = 1 := by
  rw [augmentedRankHom_of, freeUnitObj_obj]
  exact congrArg Nat.cast (finrank_int_balancedExtension_self ε)

/-- For `R : Type 0`, `augmentedRankHom ε` agrees with `intProjectiveK0Equiv ∘ ε_*`. -/
theorem augmentedRankHom_eq_comp_extend {R : Type} [Ring R] (ε : R →+* ℤ) :
    augmentedRankHom ε =
      intProjectiveK0Equiv.toAddMonoidHom.comp ε.finiteProjectiveModulesK0Extend := by
  refine ExactK0.hom_ext fun P ↦ ?_
  rw [augmentedRankHom_of, AddMonoidHom.comp_apply, RingHom.finiteProjectiveModulesK0Extend_of,
    AddEquiv.coe_toAddMonoidHom, intProjectiveK0Equiv_of,
    RingHom.finiteProjectiveModulesExtendScalars_obj_obj]
  exact congrArg Nat.cast (finrank_int_eq_of_equiv _ _ (LinearEquiv.refl ℤ _))

/-- For `R : Type 0`, the kernel of `augmentedRankHom ε` coincides with the kernel of `ε_*`. -/
theorem ker_augmentedRankHom_eq_ker_extend {R : Type} [Ring R] (ε : R →+* ℤ) :
    (augmentedRankHom ε).ker = ε.finiteProjectiveModulesK0Extend.ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, augmentedRankHom_eq_comp_extend,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    map_eq_zero_iff _ intProjectiveK0Equiv.injective]

/-- The `ε`-rank homomorphism splits `freeClassHom R`: `(augmentedRankHom ε) ∘ α_R = id_ℤ`. -/
@[simp] theorem augmentedRankHom_comp_freeClassHom {R : Type u} [Ring R] (ε : R →+* ℤ) :
    (augmentedRankHom ε).comp (freeClassHom R) = AddMonoidHom.id ℤ := by
  refine AddMonoidHom.ext_int ?_
  rw [AddMonoidHom.comp_apply, freeClassHom_one, augmentedRankHom_freeUnitObj,
    AddMonoidHom.id_apply]

/-- Pointwise left-inverse identity `augmentedRankHom ε (freeClassHom R m) = m`. -/
theorem augmentedRankHom_freeClassHom {R : Type u} [Ring R] (ε : R →+* ℤ) (m : ℤ) :
    augmentedRankHom ε (freeClassHom R m) = m :=
  DFunLike.congr_fun (augmentedRankHom_comp_freeClassHom ε) m

/-- Whenever `R` admits a unital ring homomorphism `ε : R →+* ℤ`, the free-class homomorphism
`α_R : ℤ →+ K₀(R)` is injective. -/
theorem freeClassHom_injective {R : Type u} [Ring R] (ε : R →+* ℤ) :
    Function.Injective (freeClassHom R) :=
  Function.LeftInverse.injective (augmentedRankHom_freeClassHom ε)

/-- Naturality of `augmentedRankHom` along any unital ring homomorphism `f : R →+* S` compatible
with augmentations (`ε' ∘ f = ε`). -/
theorem augmentedRankHom_comp_extend {R S : Type u} [Ring R] [Ring S]
    (ε : R →+* ℤ) (ε' : S →+* ℤ) (f : R →+* S) (hf : ε'.comp f = ε) :
    (augmentedRankHom ε').comp f.finiteProjectiveModulesK0Extend = augmentedRankHom ε := by
  subst hf
  refine ExactK0.hom_ext fun P ↦ ?_
  rw [AddMonoidHom.comp_apply, f.finiteProjectiveModulesK0Extend_of, augmentedRankHom_of,
    augmentedRankHom_of, f.finiteProjectiveModulesExtendScalars_obj_obj]
  exact congrArg Nat.cast
    (finrank_int_eq_of_equiv _ _
      (BalancedExtension.cancelBaseChange f ε' (P := P.obj) :
        @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ _ _ _ _
          (BalancedExtension.instModule ε' (BalancedExtension f P.obj))
          (BalancedExtension.instModule (ε'.comp f) P.obj)))

/-- Pointwise naturality of `augmentedRankHom` along `f : R →+* S` with `ε' ∘ f = ε`. -/
theorem augmentedRankHom_extend_apply {R S : Type u} [Ring R] [Ring S]
    (ε : R →+* ℤ) (ε' : S →+* ℤ) (f : R →+* S) (hf : ε'.comp f = ε)
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    augmentedRankHom ε' (f.finiteProjectiveModulesK0Extend x) = augmentedRankHom ε x :=
  DFunLike.congr_fun (augmentedRankHom_comp_extend ε ε' f hf) x

/-- Canonical section `σ_ε : K̃₀(R) →+ K₀(R)` induced by an augmentation `ε : R →+* ℤ`, sending
`q_R(x)` to `x - α_R(rk_ε(x))`. -/
noncomputable def reducedSectionHom {R : Type u} [Ring R] (ε : R →+* ℤ) :
    ReducedProjectiveK0 R →+ ExactK0.{u} (finiteProjectiveModulesExactStructure R) :=
  ReducedProjectiveK0.lift (AddMonoidHom.id _ - (freeClassHom R).comp (augmentedRankHom ε)) (by
    rw [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
      augmentedRankHom_freeUnitObj, freeClassHom_one, sub_self])

/-- Formula for `reducedSectionHom ε` on `ReducedProjectiveK0.mk R x`. -/
@[simp] theorem reducedSectionHom_mk {R : Type u} [Ring R] (ε : R →+* ℤ)
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    reducedSectionHom ε (ReducedProjectiveK0.mk R x) =
      x - freeClassHom R (augmentedRankHom ε x) := ReducedProjectiveK0.lift_mk _ _ x

/-- `augmentedRankHom ε` vanishes on `reducedSectionHom ε`. -/
@[simp] theorem augmentedRankHom_reducedSectionHom {R : Type u} [Ring R] (ε : R →+* ℤ)
    (w : ReducedProjectiveK0 R) :
    augmentedRankHom ε (reducedSectionHom ε w) = 0 := by
  induction w using ReducedProjectiveK0.induction_on with
  | mk x => rw [reducedSectionHom_mk, map_sub, augmentedRankHom_freeClassHom, sub_self]

/-- `ReducedProjectiveK0.mk R` is a left inverse to `reducedSectionHom ε`. -/
@[simp] theorem mk_reducedSectionHom {R : Type u} [Ring R] (ε : R →+* ℤ)
    (w : ReducedProjectiveK0 R) :
    ReducedProjectiveK0.mk R (reducedSectionHom ε w) = w := by
  induction w using ReducedProjectiveK0.induction_on with | mk x => simp

/-- Canonical direct-sum splitting `K₀(R) ≃+ ℤ × K̃₀(R)` induced by a unital ring homomorphism
`ε : R →+* ℤ`, with forward map `(augmentedRankHom ε, ReducedProjectiveK0.mk R)` and inverse
`(m, w) ↦ freeClassHom R m + reducedSectionHom ε w`. -/
noncomputable def augmentedK0SplittingEquiv {R : Type u} [Ring R] (ε : R →+* ℤ) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure R) ≃+ ℤ × ReducedProjectiveK0 R :=
  AddMonoidHom.toAddEquiv
    ((augmentedRankHom ε).prod (ReducedProjectiveK0.mk R))
    ((freeClassHom R).coprod (reducedSectionHom ε))
    (AddMonoidHom.ext fun x ↦ by simp [add_sub_cancel])
    (AddMonoidHom.ext fun ⟨m, w⟩ ↦ Prod.ext
      (by
        change augmentedRankHom ε (freeClassHom R m + reducedSectionHom ε w) = m
        rw [map_add, augmentedRankHom_freeClassHom, augmentedRankHom_reducedSectionHom, add_zero])
      (by simp))

/-- Forward formula for `augmentedK0SplittingEquiv ε`. -/
@[simp] theorem augmentedK0SplittingEquiv_apply {R : Type u} [Ring R] (ε : R →+* ℤ)
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    augmentedK0SplittingEquiv ε x = (augmentedRankHom ε x, ReducedProjectiveK0.mk R x) := by rfl

/-- Underlying additive homomorphism of `augmentedK0SplittingEquiv ε`. -/
@[simp] theorem augmentedK0SplittingEquiv_toAddMonoidHom {R : Type u} [Ring R] (ε : R →+* ℤ) :
    (augmentedK0SplittingEquiv ε :
        ExactK0.{u} (finiteProjectiveModulesExactStructure R) →+ _) =
      (augmentedRankHom ε).prod (ReducedProjectiveK0.mk R) := by ext <;> rfl

/-- Inverse formula for `augmentedK0SplittingEquiv ε`. -/
@[simp] theorem augmentedK0SplittingEquiv_symm_apply {R : Type u} [Ring R] (ε : R →+* ℤ)
    (m : ℤ) (w : ReducedProjectiveK0 R) :
    (augmentedK0SplittingEquiv ε).symm (m, w) = freeClassHom R m + reducedSectionHom ε w := by rfl

/-- Naturality of `augmentedK0SplittingEquiv` along any unital ring homomorphism `f : R →+* S`
satisfying `ε' ∘ f = ε`. -/
theorem augmentedK0SplittingEquiv_naturality {R S : Type u} [Ring R] [Ring S]
    (ε : R →+* ℤ) (ε' : S →+* ℤ) (f : R →+* S) (hf : ε'.comp f = ε) :
    (augmentedK0SplittingEquiv ε').toAddMonoidHom.comp f.finiteProjectiveModulesK0Extend =
      ((AddMonoidHom.id ℤ).prodMap (ReducedProjectiveK0.map f)).comp
        (augmentedK0SplittingEquiv ε).toAddMonoidHom := by
  refine AddMonoidHom.ext fun x ↦ Prod.ext ?_ ?_
  · simpa using augmentedRankHom_extend_apply ε ε' f hf x
  · simp

/-- Canonical isomorphism `(augmentedRankHom ε).ker ≃+ ReducedProjectiveK0 R` identifying `K̃₀(R)`
with the kernel of the augmentation rank homomorphism. -/
noncomputable def augmentedRankKerEquiv {R : Type u} [Ring R] (ε : R →+* ℤ) :
    (augmentedRankHom ε).ker ≃+ ReducedProjectiveK0 R :=
  { toFun := fun x ↦ ReducedProjectiveK0.mk R x.1
    invFun := fun w ↦ ⟨reducedSectionHom ε w, augmentedRankHom_reducedSectionHom ε w⟩
    left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      have hx0 : augmentedRankHom ε x = 0 := hx
      simp [hx0]
    right_inv := fun w ↦ mk_reducedSectionHom ε w
    map_add' := fun x y ↦ map_add (ReducedProjectiveK0.mk R) x.1 y.1 }

/-- Forward formula for `augmentedRankKerEquiv ε`. -/
@[simp] theorem augmentedRankKerEquiv_apply {R : Type u} [Ring R] (ε : R →+* ℤ)
    (x : (augmentedRankHom ε).ker) :
    augmentedRankKerEquiv ε x = ReducedProjectiveK0.mk R x.1 := by rfl

/-- Inverse formula for `augmentedRankKerEquiv ε`. -/
@[simp] theorem augmentedRankKerEquiv_symm_coe {R : Type u} [Ring R] (ε : R →+* ℤ)
    (w : ReducedProjectiveK0 R) :
    ((augmentedRankKerEquiv ε).symm w : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) =
      reducedSectionHom ε w := by rfl

/-- Group-ring augmentation rank homomorphism `K₀(ℤ[G]) →+ ℤ`. -/
noncomputable def groupRingRankHom (G : Type u) [Monoid G] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure (MonoidAlgebra ℤ G)) →+ ℤ :=
  augmentedRankHom (MonoidAlgebra.augmentation ℤ G)

/-- Defining equation of `TauCeti.groupRingRankHom`. -/
theorem groupRingRankHom_def (G : Type u) [Monoid G] :
    groupRingRankHom G = augmentedRankHom (MonoidAlgebra.augmentation ℤ G) := by rfl

/-- `groupRingRankHom G` sends `[P]` to `finrank_ℤ (ℤ ⊗_{ℤ[G]} P)`. -/
@[simp, grind =] theorem groupRingRankHom_of (G : Type u) [Monoid G]
    (P : (finiteProjectiveModules (MonoidAlgebra ℤ G)).FullSubcategory) :
    groupRingRankHom G (ExactK0.of.{u, u, u + 1} P) =
      (Module.finrank ℤ
        (BalancedExtension (MonoidAlgebra.augmentation ℤ G) P.obj) : ℤ) :=
  augmentedRankHom_of (MonoidAlgebra.augmentation ℤ G) P

/-- The augmentation rank of the regular module `[ℤ[G]]` is `1`. -/
@[grind =] theorem groupRingRankHom_freeUnitObj (G : Type u) [Monoid G] :
    groupRingRankHom G (ExactK0.of.{u, u, u + 1} (freeUnitObj (MonoidAlgebra ℤ G))) = 1 :=
  augmentedRankHom_freeUnitObj (MonoidAlgebra.augmentation ℤ G)

/-- Canonical splitting `K₀(ℤ[G]) ≃+ ℤ × K̃₀(ℤ[G])` induced by the integral augmentation. -/
noncomputable def groupRingK0SplittingEquiv (G : Type u) [Monoid G] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure (MonoidAlgebra ℤ G)) ≃+
      ℤ × ReducedProjectiveK0 (MonoidAlgebra ℤ G) :=
  augmentedK0SplittingEquiv (MonoidAlgebra.augmentation ℤ G)

/-- Defining equation of `TauCeti.groupRingK0SplittingEquiv`. -/
theorem groupRingK0SplittingEquiv_def (G : Type u) [Monoid G] :
    groupRingK0SplittingEquiv G =
      augmentedK0SplittingEquiv (MonoidAlgebra.augmentation ℤ G) := by rfl

/-- Forward formula for `groupRingK0SplittingEquiv G`. -/
@[simp, grind =] theorem groupRingK0SplittingEquiv_apply (G : Type u) [Monoid G]
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure (MonoidAlgebra ℤ G))) :
    groupRingK0SplittingEquiv G x =
      (groupRingRankHom G x, ReducedProjectiveK0.mk (MonoidAlgebra ℤ G) x) := by rfl

/-- Inverse formula for `groupRingK0SplittingEquiv G`. -/
@[simp, grind =] theorem groupRingK0SplittingEquiv_symm_apply (G : Type u) [Monoid G]
    (p : ℤ × ReducedProjectiveK0 (MonoidAlgebra ℤ G)) :
    (groupRingK0SplittingEquiv G).symm p =
      freeClassHom (MonoidAlgebra ℤ G) p.1 +
        reducedSectionHom (MonoidAlgebra.augmentation ℤ G) p.2 := by rfl

/-- Naturality of the group-ring splitting `K₀(ℤ[G]) ≃+ ℤ × K̃₀(ℤ[G])` with respect to monoid (or
group) homomorphisms `φ : G →* H`. -/
theorem groupRingK0SplittingEquiv_naturality {G H : Type u} [Monoid G] [Monoid H] (φ : G →* H) :
    (groupRingK0SplittingEquiv H).toAddMonoidHom.comp
        (MonoidAlgebra.mapDomainRingHom ℤ φ).finiteProjectiveModulesK0Extend =
      ((AddMonoidHom.id ℤ).prodMap (ReducedProjectiveK0.mapGroupHom φ)).comp
        (groupRingK0SplittingEquiv G).toAddMonoidHom := by
  rw [ReducedProjectiveK0.mapGroupHom_def]
  exact augmentedK0SplittingEquiv_naturality (MonoidAlgebra.augmentation ℤ G)
    (MonoidAlgebra.augmentation ℤ H) (MonoidAlgebra.mapDomainRingHom ℤ φ)
    (MonoidAlgebra.augmentation_comp_mapDomainRingHom ℤ φ)

namespace ReducedProjectiveK0

private theorem exactK0_of_eq_freeClassHom_of_prod_linearEquiv_fin {R : Type u} [Ring R]
    {P : (finiteProjectiveModules R).FullSubcategory} {n k : ℕ}
    (e : (P.obj × (Fin k → R)) ≃ₗ[R] (Fin (n + k) → R)) :
    ExactK0.of.{u, u, u + 1} P = freeClassHom R (n : ℤ) := by
  let Fk : (finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R (Fin k → R), finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  let X : (finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R (P.obj × (Fin k → R)),
      finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  let hR : (freeUnitObj R).obj ≃ₗ[R] R := (eqToIso (freeUnitObj_obj R)).toLinearEquiv
  have hX_add : SplitK0.of.{u} X = SplitK0.of.{u} P + SplitK0.of.{u} Fk :=
    SplitK0.of_eq_add_of_linearEquiv_prod (X := X) (P := P) (Q := Fk) (.refl _ _)
  have hFk : SplitK0.of.{u} Fk = k • SplitK0.of.{u} (freeUnitObj R) :=
    SplitK0.of_eq_nsmul_of_linearEquiv_fin (X := Fk) (R' := freeUnitObj R) (.refl _ _) hR
  have hX_fin : SplitK0.of.{u} X = (n + k) • SplitK0.of.{u} (freeUnitObj R) :=
    SplitK0.of_eq_nsmul_of_linearEquiv_fin (X := X) (R' := freeUnitObj R) e hR
  have hP : SplitK0.of.{u} P = n • SplitK0.of.{u} (freeUnitObj R) := by
    apply add_right_cancel (b := SplitK0.of.{u} Fk)
    rw [← hX_add, hX_fin, hFk, add_nsmul]
  simpa [freeClassHom_apply, natCast_zsmul] using
    congrArg (finiteProjectiveModulesFromSplitEquiv R) hP

/-- If `P × Rᵏ ≃ₗ[R] Rⁿ⁺ᵏ` over a ring equipped with `ε : R →+* ℤ`, then the stable rank `n` equals
`augmentedRankHom ε [P]`. -/
theorem natCast_eq_augmentedRankHom_of_prod_linearEquiv_fin {R : Type u} [Ring R] (ε : R →+* ℤ)
    {P : (finiteProjectiveModules R).FullSubcategory} {n k : ℕ}
    (e : (P.obj × (Fin k → R)) ≃ₗ[R] (Fin (n + k) → R)) :
    (n : ℤ) = augmentedRankHom ε (ExactK0.of.{u, u, u + 1} P) := by
  rw [exactK0_of_eq_freeClassHom_of_prod_linearEquiv_fin e, augmentedRankHom_freeClassHom]

/-- Stably free characterization in `K̃₀(R)`: over a ring admitting an augmentation `ε : R →+* ℤ`, a
finitely generated projective module `P` represents the zero class in `K̃₀(R)` if and only if `P` is
stably free (`P × Rᵏ ≃ₗ[R] Rⁿ⁺ᵏ` for some `n, k : ℕ`). -/
theorem mk_of_eq_zero_iff_stablyFree {R : Type u} [Ring R] (ε : R →+* ℤ)
    (P : (finiteProjectiveModules R).FullSubcategory) :
    mk R (ExactK0.of.{u, u, u + 1} P) = 0 ↔
      ∃ n k : ℕ, Nonempty ((P.obj × (Fin k → R)) ≃ₗ[R] (Fin (n + k) → R)) := by
  constructor
  · intro h0
    obtain ⟨m, hm⟩ := (mk_eq_zero_iff _).mp h0
    let n : ℕ := Module.finrank ℤ (BalancedExtension ε P.obj)
    have hmn : m = (n : ℤ) := by
      have := congrArg (augmentedRankHom ε) hm
      rwa [augmentedRankHom_freeClassHom, augmentedRankHom_of] at this
    subst hmn
    let Fn : (finiteProjectiveModules R).FullSubcategory :=
      ⟨ModuleCat.of R (Fin n → R), finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
    let hR : (freeUnitObj R).obj ≃ₗ[R] R := (eqToIso (freeUnitObj_obj R)).toLinearEquiv
    have hFn : SplitK0.of.{u} Fn = n • SplitK0.of.{u} (freeUnitObj R) :=
      SplitK0.of_eq_nsmul_of_linearEquiv_fin (X := Fn) (R' := freeUnitObj R) (.refl _ _) hR
    have hP_split : SplitK0.of.{u} P = SplitK0.of.{u} Fn := by
      have hex :
          n • (ExactK0.of.{u, u, u + 1} (freeUnitObj R) :
              ExactK0.{u} (finiteProjectiveModulesExactStructure R)) =
            ExactK0.of.{u, u, u + 1} P := by
        simpa [freeClassHom_apply, natCast_zsmul] using hm
      have hsp := congrArg (finiteProjectiveModulesFromSplitEquiv R).symm hex.symm
      simpa [hFn] using hsp
    exact ⟨n, (SplitK0.of_eq_of_iff_exists_prod_linearEquiv_fin (P := P) (Q := Fn)
      (.refl _ _)).mp hP_split⟩
  · rintro ⟨n, k, ⟨e⟩⟩
    rw [exactK0_of_eq_freeClassHom_of_prod_linearEquiv_fin e, mk_freeClassHom]

end ReducedProjectiveK0

end Augmentation

end TauCeti

/-! ### Inner automorphism invariance and trivial-group vanishing
(`\label{cor:ktheory-k0-inner-trivial}`) -/

namespace RingHom

open TauCeti

/-- An inner ring endomorphism `f(r) = u r u⁻¹` induces the identity homomorphism on `K₀(R)`. -/
theorem finiteProjectiveModulesK0Extend_eq_id_of_inner {R : Type u} [Ring R]
    (f : R →+* R) (u : Rˣ) (hf : ∀ r, f r = (u : R) * r * ↑u⁻¹) :
    f.finiteProjectiveModulesK0Extend = AddMonoidHom.id _ :=
  ExactK0.hom_ext fun P ↦
    f.finiteProjectiveModulesK0Extend_of_linearEquiv P P
      (BalancedExtension.innerAutEquiv f u hf)

end RingHom

namespace TauCeti

namespace ReducedProjectiveK0

/-- An inner ring endomorphism `f(r) = u r u⁻¹` induces the identity homomorphism on `K̃₀(R)`. -/
theorem map_eq_id_of_inner {R : Type u} [Ring R]
    (f : R →+* R) (u : Rˣ) (hf : ∀ r, f r = (u : R) * r * ↑u⁻¹) :
    map f = AddMonoidHom.id (ReducedProjectiveK0 R) := by
  ext x
  simp [f.finiteProjectiveModulesK0Extend_eq_id_of_inner u hf]

end ReducedProjectiveK0

private theorem mapDomainRingHom_conj_eq_inner {G : Type u} [Group G] (γ : G)
    (r : MonoidAlgebra ℤ G) :
    MonoidAlgebra.mapDomainRingHom ℤ (MulAut.conj γ : G →* G) r =
      (Units.map (MonoidAlgebra.of ℤ G) (toUnits γ) : MonoidAlgebra ℤ G) * r *
        ↑(Units.map (MonoidAlgebra.of ℤ G) (toUnits γ))⁻¹ := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]
  | single g c =>
    rw [← map_inv, ← map_inv]
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, MulAut.conj_apply]

/-- Conjugation by any group element `γ : G` induces the identity automorphism on `K₀(ℤ[G])`. -/
@[simp]
theorem _root_.MonoidAlgebra.mapDomainRingHom_conj_finiteProjectiveModulesK0Extend {G : Type u}
    [Group G] (γ : G) :
    (MonoidAlgebra.mapDomainRingHom ℤ (MulAut.conj γ : G →* G)).finiteProjectiveModulesK0Extend =
      AddMonoidHom.id _ :=
  RingHom.finiteProjectiveModulesK0Extend_eq_id_of_inner _
    (Units.map (MonoidAlgebra.of ℤ G) (toUnits γ)) (mapDomainRingHom_conj_eq_inner γ)

namespace ReducedProjectiveK0

/-- Conjugation by any group element `γ : G` induces the identity automorphism on `K̃₀(ℤ[G])`. -/
@[simp] theorem map_mapDomainRingHom_conj {G : Type u} [Group G] (γ : G) :
    map (MonoidAlgebra.mapDomainRingHom ℤ (MulAut.conj γ : G →* G)) =
      AddMonoidHom.id (ReducedProjectiveK0 (MonoidAlgebra ℤ G)) :=
  map_eq_id_of_inner _ (Units.map (MonoidAlgebra.of ℤ G) (toUnits γ))
    (mapDomainRingHom_conj_eq_inner γ)

/-- Conjugation by `γ : G` induces the identity via `ReducedProjectiveK0.mapGroupHom`. -/
@[simp] theorem mapGroupHom_conj {G : Type u} [Group G] (γ : G) :
    mapGroupHom (MulAut.conj γ : G →* G) =
      AddMonoidHom.id (ReducedProjectiveK0 (MonoidAlgebra ℤ G)) := by
  rw [mapGroupHom_def]
  exact map_mapDomainRingHom_conj γ

end ReducedProjectiveK0

section TrivialGroup

/-- For a trivial monoid (in particular any trivial group) `G`, the augmentation identifies
`MonoidAlgebra ℤ G ≃+* ℤ`, with inverse given by `Int.castRingHom` (so `simp` reduces inverse
applications to integer casts via `eq_intCast`). -/
noncomputable def monoidAlgebraSubsingletonIntRingEquiv (G : Type u) [Monoid G] [Subsingleton G] :
    MonoidAlgebra ℤ G ≃+* ℤ :=
  RingEquiv.ofRingHom (MonoidAlgebra.augmentation ℤ G)
    (Int.castRingHom (MonoidAlgebra ℤ G))
    (RingHom.ext_int _ _)
    (MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) <| MonoidHom.ext fun g ↦ by
      rw [Subsingleton.elim g 1]; simp [MonoidAlgebra.of_apply, MonoidAlgebra.one_def])

/-- Forward formula for `monoidAlgebraSubsingletonIntRingEquiv G` via the augmentation. -/
@[simp, grind =] theorem monoidAlgebraSubsingletonIntRingEquiv_apply (G : Type u) [Monoid G]
    [Subsingleton G] (x : MonoidAlgebra ℤ G) :
    monoidAlgebraSubsingletonIntRingEquiv G x = MonoidAlgebra.augmentation ℤ G x := by rfl

/-- Evaluating `monoidAlgebraSubsingletonIntRingEquiv G` on `single g n` gives `n`. -/
@[grind =] theorem monoidAlgebraSubsingletonIntRingEquiv_single (G : Type u) [Monoid G]
    [Subsingleton G] (g : G) (n : ℤ) :
    monoidAlgebraSubsingletonIntRingEquiv G (MonoidAlgebra.single g n) = n := by simp

/-- Inverse of `monoidAlgebraSubsingletonIntRingEquiv G` sends `n` to `single 1 n` (`simp`
simplifies `(e.symm) n` to `(n : MonoidAlgebra ℤ G)` via `eq_intCast`). -/
@[grind =] theorem monoidAlgebraSubsingletonIntRingEquiv_symm_apply (G : Type u) [Monoid G]
    [Subsingleton G] (n : ℤ) :
    (monoidAlgebraSubsingletonIntRingEquiv G).symm n = MonoidAlgebra.single 1 n :=
  (eq_intCast (monoidAlgebraSubsingletonIntRingEquiv G).symm n).trans (MonoidAlgebra.intCast_def n)

/-- Underlying inverse ring homomorphism of `monoidAlgebraSubsingletonIntRingEquiv G`. -/
@[simp] theorem monoidAlgebraSubsingletonIntRingEquiv_symm_toRingHom (G : Type u) [Monoid G]
    [Subsingleton G] :
    ((monoidAlgebraSubsingletonIntRingEquiv G).symm : ℤ →+* MonoidAlgebra ℤ G) =
      Int.castRingHom (MonoidAlgebra ℤ G) := by rfl

/-- For any trivial group (or trivial monoid) `G`, the reduced projective class group `K̃₀(ℤ[G])`
vanishes. -/
instance instSubsingletonReducedProjectiveK0MonoidAlgebra (G : Type u) [Monoid G]
    [Subsingleton G] : Subsingleton (ReducedProjectiveK0 (MonoidAlgebra ℤ G)) := by
  let e := monoidAlgebraSubsingletonIntRingEquiv G
  let _ : CommMonoid G :=
    { ‹Monoid G› with mul_comm := fun a b ↦ Subsingleton.elim _ _ }
  have : Nontrivial (MonoidAlgebra ℤ G) := e.symm.injective.nontrivial
  have : NoZeroDivisors (MonoidAlgebra ℤ G) := e.toMulEquiv.noZeroDivisors
  have : StrongRankCondition (MonoidAlgebra ℤ G) := commRing_strongRankCondition _
  have : IsPrincipalIdealRing (MonoidAlgebra ℤ G) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  exact instSubsingletonReducedProjectiveK0 (MonoidAlgebra ℤ G)

/-- Explicit theorem form of trivial-group vanishing `Subsingleton (ReducedProjectiveK0 (ℤ[G]))`. -/
theorem ReducedProjectiveK0.subsingleton_monoidAlgebra_of_subsingleton (G : Type u) [Group G]
    [Subsingleton G] : Subsingleton (ReducedProjectiveK0 (MonoidAlgebra ℤ G)) := inferInstance

end TrivialGroup

end TauCeti
