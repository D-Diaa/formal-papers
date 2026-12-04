module

public import PaperLib.RepresentationTheory.GrothendieckGroup.BlockDecomposition.Cartan
public import TauCeti.RepresentationTheory.GrothendieckGroup.CartanMatrix

import PaperLib.RepresentationTheory.GrothendieckGroup.BlockEquivalence

/-!
# Block Diagonalization of Cartan Matrices over Product Rings

Building on `PaperLib.RepresentationTheory.GrothendieckGroup.BlockDecomposition.Cartan`, this
module establishes block diagonalization of Cartan matrices over left Artinian product rings: for
left Artinian rings `R₁` and `R₂` equipped with finite exhaustive pairwise nonisomorphic
indecomposable projective and simple families indexed by `I₁` and `I₂`, lifting by zero along
`I₁ ⊕ I₂` yields exhaustive pairwise nonisomorphic families over `R₁ × R₂` whose Cartan matrix is
`Matrix.fromBlocks C₁ 0 0 C₂` with determinant `det C₁ * det C₂`.

## Main declarations

* `TauCeti.zeroProjObj`, `TauCeti.zeroFGObj`, `TauCeti.sumProjectiveFamily`,
  `TauCeti.sumSimpleFamily`: zero projective and finitely generated objects and their
  disjoint-union lifts across `R₁ × R₂`.
* `TauCeti.instIsSimpleModuleSumSimpleFamily`,
  `TauCeti.isIndecomposableModule_sumProjectiveFamily`,
  `TauCeti.pairwise_noniso_sumProjectiveFamily`, `TauCeti.pairwise_noniso_sumSimpleFamily`,
  `TauCeti.isExhaustiveIndecomposableProjectiveFamily_sumProjectiveFamily`,
  `TauCeti.isExhaustiveSimpleFamily_sumSimpleFamily`: transfer of simplicity, indecomposability,
  pairwise nonisomorphism, and exhaustiveness along `I₁ ⊕ I₂`.
* `TauCeti.cartanMatrix_sum_eq_fromBlocks`, `TauCeti.det_cartanMatrix_sum`: block diagonalization
  `C_{R₁ × R₂} = Matrix.fromBlocks C₁ 0 0 C₂` and determinant multiplicativity
  `det C_{R₁ × R₂} = det C₁ * det C₂`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped ModuleCat.Algebra Matrix

universe u v₁ v₂

/-! ### Block Diagonalization of Cartan Matrices -/

section BlockCartanMatrix

variable {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]

/-- The zero finitely generated projective `R`-module `PUnit`, bundled in
`(finiteProjectiveModules R).FullSubcategory`. -/
noncomputable def zeroProjObj (R : Type u) [Ring R] :
    (finiteProjectiveModules R).FullSubcategory :=
  ⟨ModuleCat.of R PUnit, finiteProjectiveModules_iff.mpr ⟨inferInstance, .of_free⟩⟩

/-- Underlying `R`-module of `TauCeti.zeroProjObj R` is `ModuleCat.of R PUnit`. -/
@[simp]
theorem zeroProjObj_obj (R : Type u) [Ring R] :
    (zeroProjObj R).obj = ModuleCat.of R PUnit := (rfl)

/-- The zero finitely generated `R`-module `PUnit`, bundled in `FGModuleCat R`. -/
noncomputable def zeroFGObj (R : Type u) [Ring R] : FGModuleCat.{u} R :=
  FGModuleCat.of R PUnit

/-- Underlying `R`-module of `TauCeti.zeroFGObj R` is `ModuleCat.of R PUnit`. -/
@[simp]
theorem zeroFGObj_obj (R : Type u) [Ring R] :
    (zeroFGObj R).obj = ModuleCat.of R PUnit := (rfl)

/-- The class of `TauCeti.zeroProjObj R` in `K₀(proj R)` is `0`. -/
@[simp]
theorem exactK0_zeroProjObj (R : Type u) [Ring R] :
    (ExactK0.of.{u, u, u + 1} (zeroProjObj R) :
      ExactK0.{u} (finiteProjectiveModulesExactStructure R)) = 0 := by
  have : Subsingleton (zeroProjObj R).obj := inferInstanceAs (Subsingleton PUnit)
  exact ExactK0.of_eq_zero_of_isZero (IsZero.of_full_of_faithful_of_isZero
    (finiteProjectiveModules R).ι (zeroProjObj R)
    (ModuleCat.isZero_of_subsingleton (zeroProjObj R).obj))

/-- The class of `TauCeti.zeroFGObj R` in `G₀(mod R)` is `0`. -/
@[simp]
theorem exactK0_zeroFGObj (R : Type u) [Ring R] :
    (ExactK0.of (zeroFGObj R) : ExactK0.{u} (finiteModulesExactStructure R)) = 0 := by
  have : Subsingleton (zeroFGObj R).obj := inferInstanceAs (Subsingleton PUnit)
  exact ExactK0.of_eq_zero_of_isZero (IsZero.of_full_of_faithful_of_isZero
    (ModuleCat.isFG R).ι (zeroFGObj R)
    (ModuleCat.isZero_of_subsingleton (zeroFGObj R).obj))

/-- Disjoint-union lift of projective families `P₁ : I₁ → proj R₁` and `P₂ : I₂ → proj R₂` to
`proj (R₁ × R₂)`, sending `Sum.inl i` to `P₁ i × 0` and `Sum.inr a` to `0 × P₂ a`. -/
noncomputable def sumProjectiveFamily {I₁ : Type v₁} {I₂ : Type v₂}
    (P₁ : I₁ → (finiteProjectiveModules R₁).FullSubcategory)
    (P₂ : I₂ → (finiteProjectiveModules R₂).FullSubcategory) :
    I₁ ⊕ I₂ → (finiteProjectiveModules (R₁ × R₂)).FullSubcategory
  | .inl i => finiteProjectiveModulesProdObj (P₁ i) (zeroProjObj R₂)
  | .inr a => finiteProjectiveModulesProdObj (zeroProjObj R₁) (P₂ a)

/-- Evaluation of `TauCeti.sumProjectiveFamily` on the left summand `Sum.inl i`. -/
@[simp, grind =]
theorem sumProjectiveFamily_inl {I₁ : Type v₁} {I₂ : Type v₂}
    (P₁ : I₁ → (finiteProjectiveModules R₁).FullSubcategory)
    (P₂ : I₂ → (finiteProjectiveModules R₂).FullSubcategory) (i : I₁) :
    sumProjectiveFamily P₁ P₂ (.inl i) =
      finiteProjectiveModulesProdObj (P₁ i) (zeroProjObj R₂) := (rfl)

/-- Evaluation of `TauCeti.sumProjectiveFamily` on the right summand `Sum.inr a`. -/
@[simp, grind =]
theorem sumProjectiveFamily_inr {I₁ : Type v₁} {I₂ : Type v₂}
    (P₁ : I₁ → (finiteProjectiveModules R₁).FullSubcategory)
    (P₂ : I₂ → (finiteProjectiveModules R₂).FullSubcategory) (a : I₂) :
    sumProjectiveFamily P₁ P₂ (.inr a) =
      finiteProjectiveModulesProdObj (zeroProjObj R₁) (P₂ a) := (rfl)

/-- Disjoint-union lift of finitely generated module families `S₁ : I₁ → mod R₁` and
`S₂ : I₂ → mod R₂` to `mod (R₁ × R₂)`, sending `Sum.inl i` to `S₁ i × 0` and `Sum.inr a` to
`0 × S₂ a`. -/
noncomputable def sumSimpleFamily {I₁ : Type v₁} {I₂ : Type v₂}
    (S₁ : I₁ → FGModuleCat.{u} R₁) (S₂ : I₂ → FGModuleCat.{u} R₂) :
    I₁ ⊕ I₂ → FGModuleCat.{u} (R₁ × R₂)
  | .inl i => fgModuleCatProdObj (S₁ i) (zeroFGObj R₂)
  | .inr a => fgModuleCatProdObj (zeroFGObj R₁) (S₂ a)

/-- Evaluation of `TauCeti.sumSimpleFamily` on the left summand `Sum.inl i`. -/
@[simp, grind =]
theorem sumSimpleFamily_inl {I₁ : Type v₁} {I₂ : Type v₂}
    (S₁ : I₁ → FGModuleCat.{u} R₁) (S₂ : I₂ → FGModuleCat.{u} R₂) (i : I₁) :
    sumSimpleFamily S₁ S₂ (.inl i) = fgModuleCatProdObj (S₁ i) (zeroFGObj R₂) := (rfl)

/-- Evaluation of `TauCeti.sumSimpleFamily` on the right summand `Sum.inr a`. -/
@[simp, grind =]
theorem sumSimpleFamily_inr {I₁ : Type v₁} {I₂ : Type v₂}
    (S₁ : I₁ → FGModuleCat.{u} R₁) (S₂ : I₂ → FGModuleCat.{u} R₂) (a : I₂) :
    sumSimpleFamily S₁ S₂ (.inr a) = fgModuleCatProdObj (zeroFGObj R₁) (S₂ a) := (rfl)

private def submoduleRestrictScalarsOrderIso {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (hπ : Function.Surjective π) (M : ModuleCat.{u} R) :
    Submodule S ((ModuleCat.restrictScalars π).obj M) ≃o Submodule R M where
  toFun L :=
    { carrier := L.carrier
      add_mem' := L.add_mem
      zero_mem' := L.zero_mem
      smul_mem' := fun r x hx ↦ by
        obtain ⟨s, rfl⟩ := hπ r
        have hs : s • (show (ModuleCat.restrictScalars π).obj M from x) ∈ L := L.smul_mem s hx
        rw [ModuleCat.restrictScalars.smul_def π] at hs
        exact hs }
  invFun N :=
    { carrier := N.carrier
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun s x hx ↦ by
        change s • x ∈ N.carrier
        rw [ModuleCat.restrictScalars.smul_def π]
        exact N.smul_mem (π s) hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem isSimpleModule_restrictScalars_iff_of_surjective {R S : Type u} [Ring R] [Ring S]
    (π : S →+* R) (hπ : Function.Surjective π) (M : ModuleCat.{u} R) :
    IsSimpleModule S ((ModuleCat.restrictScalars π).obj M) ↔ IsSimpleModule R M := by
  rw [isSimpleModule_iff, isSimpleModule_iff]
  exact (submoduleRestrictScalarsOrderIso π hπ M).isSimpleOrder_iff

private theorem isIndecomposableModule_restrictScalars_iff_of_surjective {R S : Type u}
    [Ring R] [Ring S] (π : S →+* R) (hπ : Function.Surjective π) (M : ModuleCat.{u} R) :
    IsIndecomposableModule S ((ModuleCat.restrictScalars π).obj M) ↔
      IsIndecomposableModule R M := by
  let e := submoduleRestrictScalarsOrderIso π hπ M
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have _ : Nontrivial M := h.nontrivial
    refine isIndecomposableModule_of_forall_isCompl fun p q hpq ↦ ?_
    rcases h.eq_bot_or_eq_bot (hpq.map e.symm) with hp | hq
    · exact Or.inl (e.symm.injective (hp.trans e.symm.map_bot.symm))
    · exact Or.inr (e.symm.injective (hq.trans e.symm.map_bot.symm))
  · have _ : Nontrivial ((ModuleCat.restrictScalars π).obj M) := h.nontrivial
    refine isIndecomposableModule_of_forall_isCompl fun p q hpq ↦ ?_
    rcases h.eq_bot_or_eq_bot (hpq.map e) with hp | hq
    · exact Or.inl (e.injective (hp.trans e.map_bot.symm))
    · exact Or.inr (e.injective (hq.trans e.map_bot.symm))

private noncomputable def prodSubsingletonRightEquiv {S M Z : Type u} [Ring S]
    [AddCommGroup M] [Module S M] [AddCommGroup Z] [Module S Z] [Subsingleton Z] :
    (M × Z) ≃ₗ[S] M where
  toFun p := p.1
  invFun m := (m, 0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def prodSubsingletonLeftEquiv {S Z M : Type u} [Ring S]
    [AddCommGroup Z] [Module S Z] [Subsingleton Z] [AddCommGroup M] [Module S M] :
    (Z × M) ≃ₗ[S] M where
  toFun p := p.2
  invFun m := (0, m)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every member of `TauCeti.sumSimpleFamily S₁ S₂` is a simple `(R₁ × R₂)`-module. -/
instance instIsSimpleModuleSumSimpleFamily {I₁ : Type v₁} {I₂ : Type v₂}
    (S₁ : I₁ → FGModuleCat.{u} R₁) (S₂ : I₂ → FGModuleCat.{u} R₂)
    [∀ i, IsSimpleModule R₁ (S₁ i)] [∀ a, IsSimpleModule R₂ (S₂ a)] :
    ∀ w, IsSimpleModule (R₁ × R₂) (sumSimpleFamily S₁ S₂ w)
  | .inl i => by
    have : IsSimpleModule (R₁ × R₂)
        ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj (S₁ i).obj) :=
      (isSimpleModule_restrictScalars_iff_of_surjective (RingHom.fst R₁ R₂) Prod.fst_surjective
        (S₁ i).obj).mpr inferInstance
    have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj (zeroFGObj R₂).obj) :=
      inferInstanceAs (Subsingleton PUnit)
    let e : (sumSimpleFamily S₁ S₂ (.inl i) : Type u) ≃ₗ[R₁ × R₂]
        (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj (S₁ i).obj :=
      (eqToIso (fgModuleCatProdObj_obj (S₁ i) (zeroFGObj R₂))).toLinearEquiv.trans
        prodSubsingletonRightEquiv
    exact IsSimpleModule.congr e
  | .inr a => by
    have : IsSimpleModule (R₁ × R₂)
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj (S₂ a).obj) :=
      (isSimpleModule_restrictScalars_iff_of_surjective (RingHom.snd R₁ R₂) Prod.snd_surjective
        (S₂ a).obj).mpr inferInstance
    have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj (zeroFGObj R₁).obj) :=
      inferInstanceAs (Subsingleton PUnit)
    let e : (sumSimpleFamily S₁ S₂ (.inr a) : Type u) ≃ₗ[R₁ × R₂]
        (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj (S₂ a).obj :=
      (eqToIso (fgModuleCatProdObj_obj (zeroFGObj R₁) (S₂ a))).toLinearEquiv.trans
        prodSubsingletonLeftEquiv
    exact IsSimpleModule.congr e

/-- Every member of `TauCeti.sumProjectiveFamily P₁ P₂` is indecomposable over `R₁ × R₂`. -/
theorem isIndecomposableModule_sumProjectiveFamily {I₁ : Type v₁} {I₂ : Type v₂}
    {P₁ : I₁ → (finiteProjectiveModules R₁).FullSubcategory}
    {P₂ : I₂ → (finiteProjectiveModules R₂).FullSubcategory}
    (h₁ : ∀ i, IsIndecomposableModule R₁ (P₁ i).obj)
    (h₂ : ∀ a, IsIndecomposableModule R₂ (P₂ a).obj) :
    ∀ w, IsIndecomposableModule (R₁ × R₂) (sumProjectiveFamily P₁ P₂ w).obj
  | .inl i => by
    have hi := (isIndecomposableModule_restrictScalars_iff_of_surjective (RingHom.fst R₁ R₂)
      Prod.fst_surjective (P₁ i).obj).mpr (h₁ i)
    have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj (zeroProjObj R₂).obj) :=
      inferInstanceAs (Subsingleton PUnit)
    let e : ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj (P₁ i).obj) ≃ₗ[R₁ × R₂]
        (sumProjectiveFamily P₁ P₂ (.inl i)).obj :=
      prodSubsingletonRightEquiv.symm.trans
        (eqToIso (finiteProjectiveModulesProdObj_obj (P₁ i) (zeroProjObj R₂))).symm.toLinearEquiv
    exact hi.of_linearEquiv e
  | .inr a => by
    have ha := (isIndecomposableModule_restrictScalars_iff_of_surjective (RingHom.snd R₁ R₂)
      Prod.snd_surjective (P₂ a).obj).mpr (h₂ a)
    have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj (zeroProjObj R₁).obj) :=
      inferInstanceAs (Subsingleton PUnit)
    let e : ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj (P₂ a).obj) ≃ₗ[R₁ × R₂]
        (sumProjectiveFamily P₁ P₂ (.inr a)).obj :=
      prodSubsingletonLeftEquiv.symm.trans
        (eqToIso (finiteProjectiveModulesProdObj_obj (zeroProjObj R₁) (P₂ a))).symm.toLinearEquiv
    exact ha.of_linearEquiv e

private noncomputable def restrictScalarsFstProdEquiv {M₁ N₁ : ModuleCat.{u} R₁}
    {Z₁ Z₂ : ModuleCat.{u} R₂} [Subsingleton Z₁] [Subsingleton Z₂]
    (e : (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁) ×
      ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj Z₁)) ≃ₗ[R₁ × R₂]
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj N₁) ×
      ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj Z₂))) :
    M₁ ≃ₗ[R₁] N₁ := by
  have : Subsingleton ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj Z₁) :=
    inferInstanceAs (Subsingleton Z₁)
  have : Subsingleton ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj Z₂) :=
    inferInstanceAs (Subsingleton Z₂)
  let e' : ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁) ≃ₗ[R₁ × R₂]
      ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj N₁) :=
    prodSubsingletonRightEquiv.symm.trans (e.trans prodSubsingletonRightEquiv)
  exact
    { toFun := fun m ↦
        (show N₁ from e' (show (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁ from m))
      invFun := fun n ↦
        (show M₁ from e'.symm (show (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj N₁ from n))
      left_inv := fun m ↦ e'.symm_apply_apply _
      right_inv := fun n ↦ e'.apply_symm_apply _
      map_add' := fun x y ↦ e'.map_add x y
      map_smul' := fun r₁ x ↦ by
        let x' : (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁ := x
        have hx : (show (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁ from r₁ • x) =
            (r₁, (0 : R₂)) • x' :=
          (ModuleCat.restrictScalars.smul_def (RingHom.fst R₁ R₂) (r₁, 0) x').symm
        rw [RingHom.id_apply, hx, e'.map_smul,
          ModuleCat.restrictScalars.smul_def (RingHom.fst R₁ R₂) (r₁, 0)]
        rfl }

private noncomputable def restrictScalarsSndProdEquiv {Z₁ Z₂ : ModuleCat.{u} R₁}
    [Subsingleton Z₁] [Subsingleton Z₂] {M₂ N₂ : ModuleCat.{u} R₂}
    (e : (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj Z₁) ×
      ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂)) ≃ₗ[R₁ × R₂]
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj Z₂) ×
      ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj N₂))) :
    M₂ ≃ₗ[R₂] N₂ := by
  have : Subsingleton ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj Z₁) :=
    inferInstanceAs (Subsingleton Z₁)
  have : Subsingleton ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj Z₂) :=
    inferInstanceAs (Subsingleton Z₂)
  let e' : ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂) ≃ₗ[R₁ × R₂]
      ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj N₂) :=
    prodSubsingletonLeftEquiv.symm.trans (e.trans prodSubsingletonLeftEquiv)
  exact
    { toFun := fun m ↦
        (show N₂ from e' (show (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂ from m))
      invFun := fun n ↦
        (show M₂ from e'.symm (show (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj N₂ from n))
      left_inv := fun m ↦ e'.symm_apply_apply _
      right_inv := fun n ↦ e'.apply_symm_apply _
      map_add' := fun x y ↦ e'.map_add x y
      map_smul' := fun r₂ x ↦ by
        let x' : (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂ := x
        have hx : (show (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂ from r₂ • x) =
            ((0 : R₁), r₂) • x' :=
          (ModuleCat.restrictScalars.smul_def (RingHom.snd R₁ R₂) (0, r₂) x').symm
        rw [RingHom.id_apply, hx, e'.map_smul,
          ModuleCat.restrictScalars.smul_def (RingHom.snd R₁ R₂) (0, r₂)]
        rfl }

private theorem isEmpty_cross_prodEquiv {M₁ : ModuleCat.{u} R₁} {M₂ : ModuleCat.{u} R₂}
    {Z₂ : ModuleCat.{u} R₂} {Z₁ : ModuleCat.{u} R₁} [Nontrivial M₁] [Subsingleton Z₁]
    [Subsingleton Z₂] :
    IsEmpty ((((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁) ×
      ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj Z₂)) ≃ₗ[R₁ × R₂]
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj Z₁) ×
      ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂))) := by
  have : Subsingleton ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj Z₁) :=
    inferInstanceAs (Subsingleton Z₁)
  have : Subsingleton ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj Z₂) :=
    inferInstanceAs (Subsingleton Z₂)
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : M₁)
  let x : ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁) ×
      ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj Z₂) := (m, 0)
  have hx0 : x ≠ 0 := fun h ↦ hm (congrArg Prod.fst h)
  have hx1 : ((1 : R₁), (0 : R₂)) • x = x := by
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    exact (ModuleCat.restrictScalars.smul_def (RingHom.fst R₁ R₂) (1, 0)
      (show (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁ from m)).trans (one_smul _ _)
  have hy0 : ((1 : R₁), (0 : R₂)) • e x = 0 := by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    exact (ModuleCat.restrictScalars.smul_def (RingHom.snd R₁ R₂) (1, 0) (e x).2).trans
      (zero_smul _ _)
  have hex : e x = 0 := by rw [← hx1, e.map_smul, hy0]
  exact hx0 (e.injective (hex.trans e.map_zero.symm))

/-- Pairwise nonisomorphism transfers to `TauCeti.sumProjectiveFamily P₁ P₂`. -/
theorem pairwise_noniso_sumProjectiveFamily {I₁ : Type v₁} {I₂ : Type v₂}
    {P₁ : I₁ → (finiteProjectiveModules R₁).FullSubcategory}
    {P₂ : I₂ → (finiteProjectiveModules R₂).FullSubcategory}
    (hind₁ : ∀ i, IsIndecomposableModule R₁ (P₁ i).obj)
    (h₁ : Pairwise fun i j ↦ IsEmpty (↥(P₁ i).obj ≃ₗ[R₁] ↥(P₁ j).obj))
    (h₂ : Pairwise fun a b ↦ IsEmpty (↥(P₂ a).obj ≃ₗ[R₂] ↥(P₂ b).obj)) :
    Pairwise fun w₁ w₂ ↦ IsEmpty
      (↥(sumProjectiveFamily P₁ P₂ w₁).obj ≃ₗ[R₁ × R₂] ↥(sumProjectiveFamily P₁ P₂ w₂).obj) := by
  intro w₁ w₂ hw
  cases w₁ with
  | inl i =>
    cases w₂ with
    | inl j =>
      refine ⟨fun e ↦ (h₁ (fun hij ↦ hw (congrArg Sum.inl hij))).false ?_⟩
      have : Subsingleton (zeroProjObj R₂).obj := inferInstanceAs (Subsingleton PUnit)
      exact restrictScalarsFstProdEquiv
        ((eqToIso (finiteProjectiveModulesProdObj_obj (P₁ i)
          (zeroProjObj R₂))).symm.toLinearEquiv.trans
          (e.trans
            (eqToIso (finiteProjectiveModulesProdObj_obj (P₁ j) (zeroProjObj R₂))).toLinearEquiv))
    | inr a =>
      refine ⟨fun e ↦ ?_⟩
      have : Nontrivial (P₁ i).obj := (hind₁ i).nontrivial
      have : Subsingleton (zeroProjObj R₁).obj := inferInstanceAs (Subsingleton PUnit)
      have : Subsingleton (zeroProjObj R₂).obj := inferInstanceAs (Subsingleton PUnit)
      exact isEmpty_cross_prodEquiv.false
        ((eqToIso (finiteProjectiveModulesProdObj_obj (P₁ i)
          (zeroProjObj R₂))).symm.toLinearEquiv.trans
          (e.trans
            (eqToIso (finiteProjectiveModulesProdObj_obj (zeroProjObj R₁) (P₂ a))).toLinearEquiv))
  | inr a =>
    cases w₂ with
    | inl i =>
      refine ⟨fun e ↦ ?_⟩
      have : Nontrivial (P₁ i).obj := (hind₁ i).nontrivial
      have : Subsingleton (zeroProjObj R₁).obj := inferInstanceAs (Subsingleton PUnit)
      have : Subsingleton (zeroProjObj R₂).obj := inferInstanceAs (Subsingleton PUnit)
      exact isEmpty_cross_prodEquiv.false
        ((eqToIso (finiteProjectiveModulesProdObj_obj (P₁ i)
          (zeroProjObj R₂))).symm.toLinearEquiv.trans
          (e.symm.trans
            (eqToIso (finiteProjectiveModulesProdObj_obj (zeroProjObj R₁) (P₂ a))).toLinearEquiv))
    | inr b =>
      refine ⟨fun e ↦ (h₂ (fun hab ↦ hw (congrArg Sum.inr hab))).false ?_⟩
      have : Subsingleton (zeroProjObj R₁).obj := inferInstanceAs (Subsingleton PUnit)
      exact restrictScalarsSndProdEquiv
        ((eqToIso (finiteProjectiveModulesProdObj_obj (zeroProjObj R₁)
          (P₂ a))).symm.toLinearEquiv.trans
          (e.trans
            (eqToIso (finiteProjectiveModulesProdObj_obj (zeroProjObj R₁) (P₂ b))).toLinearEquiv))

/-- Pairwise nonisomorphism transfers to `TauCeti.sumSimpleFamily S₁ S₂`. -/
theorem pairwise_noniso_sumSimpleFamily {I₁ : Type v₁} {I₂ : Type v₂}
    {S₁ : I₁ → FGModuleCat.{u} R₁} {S₂ : I₂ → FGModuleCat.{u} R₂}
    [∀ i, IsSimpleModule R₁ (S₁ i)]
    (h₁ : Pairwise fun i j ↦ IsEmpty ((S₁ i : Type u) ≃ₗ[R₁] S₁ j))
    (h₂ : Pairwise fun a b ↦ IsEmpty ((S₂ a : Type u) ≃ₗ[R₂] S₂ b)) :
    Pairwise fun w₁ w₂ ↦ IsEmpty
      ((sumSimpleFamily S₁ S₂ w₁ : Type u) ≃ₗ[R₁ × R₂] sumSimpleFamily S₁ S₂ w₂) := by
  intro w₁ w₂ hw
  cases w₁ with
  | inl i =>
    cases w₂ with
    | inl j =>
      refine ⟨fun e ↦ (h₁ (fun hij ↦ hw (congrArg Sum.inl hij))).false ?_⟩
      have : Subsingleton (zeroFGObj R₂).obj := inferInstanceAs (Subsingleton PUnit)
      exact restrictScalarsFstProdEquiv
        ((eqToIso (fgModuleCatProdObj_obj (S₁ i) (zeroFGObj R₂))).symm.toLinearEquiv.trans
          (e.trans (eqToIso (fgModuleCatProdObj_obj (S₁ j) (zeroFGObj R₂))).toLinearEquiv))
    | inr a =>
      refine ⟨fun e ↦ ?_⟩
      have : Nontrivial (S₁ i).obj := IsSimpleModule.nontrivial R₁ (S₁ i).obj
      have : Subsingleton (zeroFGObj R₁).obj := inferInstanceAs (Subsingleton PUnit)
      have : Subsingleton (zeroFGObj R₂).obj := inferInstanceAs (Subsingleton PUnit)
      exact isEmpty_cross_prodEquiv.false
        ((eqToIso (fgModuleCatProdObj_obj (S₁ i) (zeroFGObj R₂))).symm.toLinearEquiv.trans
          (e.trans (eqToIso (fgModuleCatProdObj_obj (zeroFGObj R₁) (S₂ a))).toLinearEquiv))
  | inr a =>
    cases w₂ with
    | inl i =>
      refine ⟨fun e ↦ ?_⟩
      have : Nontrivial (S₁ i).obj := IsSimpleModule.nontrivial R₁ (S₁ i).obj
      have : Subsingleton (zeroFGObj R₁).obj := inferInstanceAs (Subsingleton PUnit)
      have : Subsingleton (zeroFGObj R₂).obj := inferInstanceAs (Subsingleton PUnit)
      exact isEmpty_cross_prodEquiv.false
        ((eqToIso (fgModuleCatProdObj_obj (S₁ i) (zeroFGObj R₂))).symm.toLinearEquiv.trans
          (e.symm.trans (eqToIso (fgModuleCatProdObj_obj (zeroFGObj R₁) (S₂ a))).toLinearEquiv))
    | inr b =>
      refine ⟨fun e ↦ (h₂ (fun hab ↦ hw (congrArg Sum.inr hab))).false ?_⟩
      have : Subsingleton (zeroFGObj R₁).obj := inferInstanceAs (Subsingleton PUnit)
      exact restrictScalarsSndProdEquiv
        ((eqToIso (fgModuleCatProdObj_obj (zeroFGObj R₁) (S₂ a))).symm.toLinearEquiv.trans
          (e.trans (eqToIso (fgModuleCatProdObj_obj (zeroFGObj R₁) (S₂ b))).toLinearEquiv))

private theorem isIndecomposable_prod_cases (M : ModuleCat.{u} (R₁ × R₂))
    (hM : IsIndecomposableModule (R₁ × R₂) M) :
    Nonempty (M ≃ₗ[R₁ × R₂]
        (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj
          (ModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) M))) ∨
      Nonempty (M ≃ₗ[R₁ × R₂]
        (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj
          (ModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) M))) := by
  have hobj : ((moduleCatProdEquivalence R₁ R₂).functor ⋙
      (moduleCatProdEquivalence R₁ R₂).inverse).obj M =
    ModuleCat.of (R₁ × R₂)
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj
          (ModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) M))) ×
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj
          (ModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) M)))) := by
    simp only [Functor.comp_obj, moduleCatProdEquivalence_functor,
      moduleCatProdEquivalence_inverse, moduleCatProdInverse_obj]
    rfl
  let e := (((moduleCatProdEquivalence R₁ R₂).unitIso.app M) ≪≫ eqToIso hobj).toLinearEquiv
  rcases (hM.of_linearEquiv e).eq_bot_or_eq_bot LinearMap.isCompl_range_inl_inr with h₁ | h₂
  · have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj
          (ModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) M))) :=
      subsingleton_of_forall_eq 0 fun a ↦
        congrArg Prod.fst ((Submodule.eq_bot_iff _).mp h₁ (a, 0) ⟨a, rfl⟩)
    exact Or.inr ⟨e.trans prodSubsingletonLeftEquiv⟩
  · have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj
          (ModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) M))) :=
      subsingleton_of_forall_eq 0 fun b ↦
        congrArg Prod.snd ((Submodule.eq_bot_iff _).mp h₂ (0, b) ⟨b, rfl⟩)
    exact Or.inl ⟨e.trans prodSubsingletonRightEquiv⟩

/-- Exhaustiveness transfers from `S₁` and `S₂` to `TauCeti.sumSimpleFamily S₁ S₂`. -/
theorem isExhaustiveSimpleFamily_sumSimpleFamily {I₁ : Type v₁} {I₂ : Type v₂}
    {S₁ : I₁ → FGModuleCat.{u} R₁} {S₂ : I₂ → FGModuleCat.{u} R₂}
    (h₁ : IsExhaustiveSimpleFamily S₁) (h₂ : IsExhaustiveSimpleFamily S₂) :
    IsExhaustiveSimpleFamily (sumSimpleFamily S₁ S₂) := by
  rw [isExhaustiveSimpleFamily_iff]
  intro M hM
  rcases isIndecomposable_prod_cases M.obj
    (@IsSimpleModule.isIndecomposableModule _ _ _ _ _ hM) with hcase | hcase
  · obtain ⟨eM⟩ := hcase
    let N₁ := (splitExtendFG (RingHom.fst R₁ R₂)).obj M
    let eM' : M.obj ≃ₗ[R₁ × R₂] (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj N₁.obj :=
      eM.trans (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).mapIso
        (eqToIso (splitExtendFG_obj_obj (RingHom.fst R₁ R₂) M).symm)).toLinearEquiv)
    have hSimpR₁ : IsSimpleModule R₁ N₁.obj :=
      (isSimpleModule_restrictScalars_iff_of_surjective (RingHom.fst R₁ R₂)
        Prod.fst_surjective N₁.obj).mp (by let _ := hM; exact IsSimpleModule.congr eM'.symm)
    obtain ⟨i, ⟨ei⟩⟩ := (isExhaustiveSimpleFamily_iff S₁).mp h₁ N₁ hSimpR₁
    have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj (zeroFGObj R₂).obj) :=
      inferInstanceAs (Subsingleton PUnit)
    exact ⟨.inl i, ⟨eM'.trans ((((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).mapIso
      ei.toModuleIso).toLinearEquiv).trans (prodSubsingletonRightEquiv.symm.trans
        (eqToIso (fgModuleCatProdObj_obj (S₁ i) (zeroFGObj R₂))).symm.toLinearEquiv))⟩⟩
  · obtain ⟨eM⟩ := hcase
    let N₂ := (splitExtendFG (RingHom.snd R₁ R₂)).obj M
    let eM' : M.obj ≃ₗ[R₁ × R₂] (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj N₂.obj :=
      eM.trans (((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).mapIso
        (eqToIso (splitExtendFG_obj_obj (RingHom.snd R₁ R₂) M).symm)).toLinearEquiv)
    have hSimpR₂ : IsSimpleModule R₂ N₂.obj :=
      (isSimpleModule_restrictScalars_iff_of_surjective (RingHom.snd R₁ R₂)
        Prod.snd_surjective N₂.obj).mp (by let _ := hM; exact IsSimpleModule.congr eM'.symm)
    obtain ⟨a, ⟨ea⟩⟩ := (isExhaustiveSimpleFamily_iff S₂).mp h₂ N₂ hSimpR₂
    have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj (zeroFGObj R₁).obj) :=
      inferInstanceAs (Subsingleton PUnit)
    exact ⟨.inr a, ⟨eM'.trans ((((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).mapIso
      ea.toModuleIso).toLinearEquiv).trans (prodSubsingletonLeftEquiv.symm.trans
        (eqToIso (fgModuleCatProdObj_obj (zeroFGObj R₁) (S₂ a))).symm.toLinearEquiv))⟩⟩

/-- Exhaustiveness transfers from `P₁` and `P₂` to `TauCeti.sumProjectiveFamily P₁ P₂`. -/
theorem isExhaustiveIndecomposableProjectiveFamily_sumProjectiveFamily
    {I₁ : Type v₁} {I₂ : Type v₂}
    {P₁ : I₁ → (finiteProjectiveModules R₁).FullSubcategory}
    {P₂ : I₂ → (finiteProjectiveModules R₂).FullSubcategory}
    (h₁ : IsExhaustiveIndecomposableProjectiveFamily P₁)
    (h₂ : IsExhaustiveIndecomposableProjectiveFamily P₂) :
    IsExhaustiveIndecomposableProjectiveFamily (sumProjectiveFamily P₁ P₂) := by
  rw [isExhaustiveIndecomposableProjectiveFamily_iff]
  intro X hX
  rcases isIndecomposable_prod_cases X.obj hX with hcase | hcase
  · obtain ⟨eX⟩ := hcase
    let N₁ := (RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars.obj X
    have hN₁ : N₁.obj = ModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) X.obj) :=
      (RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars_obj_obj X
    let eX' : X.obj ≃ₗ[R₁ × R₂] (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj N₁.obj :=
      eX.trans (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).mapIso
        (eqToIso hN₁.symm)).toLinearEquiv)
    have hIndR₁ : IsIndecomposableModule R₁ N₁.obj :=
      (isIndecomposableModule_restrictScalars_iff_of_surjective (RingHom.fst R₁ R₂)
        Prod.fst_surjective N₁.obj).mp (hX.of_linearEquiv eX')
    obtain ⟨i, ⟨ei⟩⟩ := (isExhaustiveIndecomposableProjectiveFamily_iff P₁).mp h₁ N₁ hIndR₁
    have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj (zeroProjObj R₂).obj) :=
      inferInstanceAs (Subsingleton PUnit)
    exact ⟨.inl i, ⟨eX'.trans ((((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).mapIso
      ei.toModuleIso).toLinearEquiv).trans (prodSubsingletonRightEquiv.symm.trans
        (eqToIso (finiteProjectiveModulesProdObj_obj (P₁ i)
          (zeroProjObj R₂))).symm.toLinearEquiv))⟩⟩
  · obtain ⟨eX⟩ := hcase
    let N₂ := (RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars.obj X
    have hN₂ : N₂.obj = ModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) X.obj) :=
      (RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars_obj_obj X
    let eX' : X.obj ≃ₗ[R₁ × R₂] (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj N₂.obj :=
      eX.trans (((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).mapIso
        (eqToIso hN₂.symm)).toLinearEquiv)
    have hIndR₂ : IsIndecomposableModule R₂ N₂.obj :=
      (isIndecomposableModule_restrictScalars_iff_of_surjective (RingHom.snd R₁ R₂)
        Prod.snd_surjective N₂.obj).mp (hX.of_linearEquiv eX')
    obtain ⟨a, ⟨ea⟩⟩ := (isExhaustiveIndecomposableProjectiveFamily_iff P₂).mp h₂ N₂ hIndR₂
    have _ : Subsingleton
        ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj (zeroProjObj R₁).obj) :=
      inferInstanceAs (Subsingleton PUnit)
    exact ⟨.inr a, ⟨eX'.trans ((((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).mapIso
      ea.toModuleIso).toLinearEquiv).trans (prodSubsingletonLeftEquiv.symm.trans
        (eqToIso (finiteProjectiveModulesProdObj_obj (zeroProjObj R₁)
          (P₂ a))).symm.toLinearEquiv))⟩⟩

/-- **Block diagonalization of Cartan matrices over left Artinian product rings**: the Cartan
matrix of `R₁ × R₂` with respect to `sumProjectiveFamily P₁ P₂` and `sumSimpleFamily S₁ S₂` is
`Matrix.fromBlocks C₁ 0 0 C₂`. -/
theorem cartanMatrix_sum_eq_fromBlocks [IsArtinianRing R₁] [IsArtinianRing R₂]
    {I₁ : Type v₁} {I₂ : Type v₂} [Fintype I₁] [Fintype I₂]
    (P₁ : I₁ → (finiteProjectiveModules R₁).FullSubcategory)
    (P₂ : I₂ → (finiteProjectiveModules R₂).FullSubcategory)
    (S₁ : I₁ → FGModuleCat.{u} R₁) (S₂ : I₂ → FGModuleCat.{u} R₂)
    [∀ i, IsSimpleModule R₁ (S₁ i)] [∀ a, IsSimpleModule R₂ (S₂ a)]
    (hind₁ : ∀ i, IsIndecomposableModule R₁ (P₁ i).obj)
    (hind₂ : ∀ a, IsIndecomposableModule R₂ (P₂ a).obj)
    (hPnoniso₁ : Pairwise fun i j ↦ IsEmpty (↥(P₁ i).obj ≃ₗ[R₁] ↥(P₁ j).obj))
    (hPnoniso₂ : Pairwise fun a b ↦ IsEmpty (↥(P₂ a).obj ≃ₗ[R₂] ↥(P₂ b).obj))
    (hPexh₁ : IsExhaustiveIndecomposableProjectiveFamily P₁)
    (hPexh₂ : IsExhaustiveIndecomposableProjectiveFamily P₂)
    (hSnoniso₁ : Pairwise fun i j ↦ IsEmpty ((S₁ i : Type u) ≃ₗ[R₁] S₁ j))
    (hSnoniso₂ : Pairwise fun a b ↦ IsEmpty ((S₂ a : Type u) ≃ₗ[R₂] S₂ b))
    (hSexh₁ : IsExhaustiveSimpleFamily S₁) (hSexh₂ : IsExhaustiveSimpleFamily S₂) :
    cartanMatrix (sumProjectiveFamily P₁ P₂) (sumSimpleFamily S₁ S₂)
      (isIndecomposableModule_sumProjectiveFamily hind₁ hind₂)
      (pairwise_noniso_sumProjectiveFamily hind₁ hPnoniso₁ hPnoniso₂)
      (isExhaustiveIndecomposableProjectiveFamily_sumProjectiveFamily hPexh₁ hPexh₂)
      (pairwise_noniso_sumSimpleFamily hSnoniso₁ hSnoniso₂)
      (isExhaustiveSimpleFamily_sumSimpleFamily hSexh₁ hSexh₂) =
      Matrix.fromBlocks
        (cartanMatrix P₁ S₁ hind₁ hPnoniso₁ hPexh₁ hSnoniso₁ hSexh₁) 0 0
        (cartanMatrix P₂ S₂ hind₂ hPnoniso₂ hPexh₂ hSnoniso₂ hSexh₂) := by
  classical
  let bS := simpleClassBasis (sumSimpleFamily S₁ S₂)
    (pairwise_noniso_sumSimpleFamily hSnoniso₁ hSnoniso₂)
    (isExhaustiveSimpleFamily_sumSimpleFamily hSexh₁ hSexh₂)
  have hbS_inl (i : I₁) : bS (.inl i) =
      (finiteModulesK0ProdEquiv R₁ R₂).symm (ExactK0.of (S₁ i), 0) := by
    rw [simpleClassBasis_apply, sumSimpleFamily_inl, ← exactK0_zeroFGObj R₂,
      finiteModulesK0ProdEquiv_symm_of_of]
  have hbS_inr (a : I₂) : bS (.inr a) =
      (finiteModulesK0ProdEquiv R₁ R₂).symm (0, ExactK0.of (S₂ a)) := by
    rw [simpleClassBasis_apply, sumSimpleFamily_inr, ← exactK0_zeroFGObj R₁,
      finiteModulesK0ProdEquiv_symm_of_of]
  have hcol_inl (j : I₁) :
      cartanMap (R₁ × R₂) (ExactK0.of.{u, u, u + 1} (sumProjectiveFamily P₁ P₂ (.inl j))) =
        ∑ i : I₁,
          cartanMatrix P₁ S₁ hind₁ hPnoniso₁ hPexh₁ hSnoniso₁ hSexh₁ i j • bS (.inl i) := by
    have hP : ExactK0.of.{u, u, u + 1} (sumProjectiveFamily P₁ P₂ (.inl j)) =
        (finiteProjectiveModulesK0ProdEquiv R₁ R₂).symm
          (ExactK0.of.{u, u, u + 1} (P₁ j), 0) := by
      rw [sumProjectiveFamily_inl, ← exactK0_zeroProjObj R₂,
        finiteProjectiveModulesK0ProdEquiv_symm_of_of]
    apply (finiteModulesK0ProdEquiv R₁ R₂).injective
    rw [hP, finiteModulesK0ProdEquiv_cartanMap, AddEquiv.apply_symm_apply, map_zero,
      cartanMap_of_eq_sum P₁ S₁ hSnoniso₁ hSexh₁ j, map_sum]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cartanMatrix_apply, map_zsmul, hbS_inl i, AddEquiv.apply_symm_apply, Prod.smul_mk]
    · rw [Prod.snd_sum]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_zsmul, hbS_inl i, AddEquiv.apply_symm_apply, Prod.smul_mk, smul_zero]
  have hcol_inr (b : I₂) :
      cartanMap (R₁ × R₂) (ExactK0.of.{u, u, u + 1} (sumProjectiveFamily P₁ P₂ (.inr b))) =
        ∑ a : I₂,
          cartanMatrix P₂ S₂ hind₂ hPnoniso₂ hPexh₂ hSnoniso₂ hSexh₂ a b • bS (.inr a) := by
    have hP : ExactK0.of.{u, u, u + 1} (sumProjectiveFamily P₁ P₂ (.inr b)) =
        (finiteProjectiveModulesK0ProdEquiv R₁ R₂).symm
          (0, ExactK0.of.{u, u, u + 1} (P₂ b)) := by
      rw [sumProjectiveFamily_inr, ← exactK0_zeroProjObj R₁,
        finiteProjectiveModulesK0ProdEquiv_symm_of_of]
    apply (finiteModulesK0ProdEquiv R₁ R₂).injective
    rw [hP, finiteModulesK0ProdEquiv_cartanMap, AddEquiv.apply_symm_apply, map_zero,
      cartanMap_of_eq_sum P₂ S₂ hSnoniso₂ hSexh₂ b, map_sum]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [map_zsmul, hbS_inr a, AddEquiv.apply_symm_apply, Prod.smul_mk, smul_zero]
    · rw [Prod.snd_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [cartanMatrix_apply, map_zsmul, hbS_inr a, AddEquiv.apply_symm_apply, Prod.smul_mk]
  ext w₁ w₂
  have hentry (u : I₁ ⊕ I₂) (v : I₁ ⊕ I₂) :
      cartanMatrix (sumProjectiveFamily P₁ P₂) (sumSimpleFamily S₁ S₂)
        (isIndecomposableModule_sumProjectiveFamily hind₁ hind₂)
        (pairwise_noniso_sumProjectiveFamily hind₁ hPnoniso₁ hPnoniso₂)
        (isExhaustiveIndecomposableProjectiveFamily_sumProjectiveFamily hPexh₁ hPexh₂)
        (pairwise_noniso_sumSimpleFamily hSnoniso₁ hSnoniso₂)
        (isExhaustiveSimpleFamily_sumSimpleFamily hSexh₁ hSexh₂) u v =
      bS.coord u
        (cartanMap (R₁ × R₂) (ExactK0.of.{u, u, u + 1} (sumProjectiveFamily P₁ P₂ v))) := by
    rw [cartanMatrix_eq_toMatrix, LinearMap.toMatrix_apply,
      indecomposableProjectiveClassBasis_apply, AddMonoidHom.coe_toIntLinearMap, bS.coord_apply]
  rw [hentry w₁ w₂]
  cases w₂ with
  | inl j =>
    rw [hcol_inl j, map_sum]
    cases w₁ with
    | inl i =>
      rw [Matrix.fromBlocks_apply₁₁, Finset.sum_eq_single i]
      · rw [map_zsmul, bS.coord_apply, bS.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro i' _ hi'
        rw [map_zsmul, bS.coord_apply, bS.repr_self,
          Finsupp.single_eq_of_ne (fun h ↦ hi' (Sum.inl.inj h).symm), smul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    | inr a =>
      rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      rw [map_zsmul, bS.coord_apply, bS.repr_self,
        Finsupp.single_eq_of_ne (by simp), smul_zero]
  | inr b =>
    rw [hcol_inr b, map_sum]
    cases w₁ with
    | inl i =>
      rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun a' _ ↦ ?_
      rw [map_zsmul, bS.coord_apply, bS.repr_self,
        Finsupp.single_eq_of_ne (by simp), smul_zero]
    | inr a =>
      rw [Matrix.fromBlocks_apply₂₂, Finset.sum_eq_single a]
      · rw [map_zsmul, bS.coord_apply, bS.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro a' _ ha'
        rw [map_zsmul, bS.coord_apply, bS.repr_self,
          Finsupp.single_eq_of_ne (fun h ↦ ha' (Sum.inr.inj h).symm), smul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Determinant multiplicativity of block Cartan matrices**:
`det(C_{R₁ × R₂}) = det(C_{R₁}) * det(C_{R₂})`. -/
theorem det_cartanMatrix_sum [IsArtinianRing R₁] [IsArtinianRing R₂]
    {I₁ : Type v₁} {I₂ : Type v₂} [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂]
    (P₁ : I₁ → (finiteProjectiveModules R₁).FullSubcategory)
    (P₂ : I₂ → (finiteProjectiveModules R₂).FullSubcategory)
    (S₁ : I₁ → FGModuleCat.{u} R₁) (S₂ : I₂ → FGModuleCat.{u} R₂)
    [∀ i, IsSimpleModule R₁ (S₁ i)] [∀ a, IsSimpleModule R₂ (S₂ a)]
    (hind₁ : ∀ i, IsIndecomposableModule R₁ (P₁ i).obj)
    (hind₂ : ∀ a, IsIndecomposableModule R₂ (P₂ a).obj)
    (hPnoniso₁ : Pairwise fun i j ↦ IsEmpty (↥(P₁ i).obj ≃ₗ[R₁] ↥(P₁ j).obj))
    (hPnoniso₂ : Pairwise fun a b ↦ IsEmpty (↥(P₂ a).obj ≃ₗ[R₂] ↥(P₂ b).obj))
    (hPexh₁ : IsExhaustiveIndecomposableProjectiveFamily P₁)
    (hPexh₂ : IsExhaustiveIndecomposableProjectiveFamily P₂)
    (hSnoniso₁ : Pairwise fun i j ↦ IsEmpty ((S₁ i : Type u) ≃ₗ[R₁] S₁ j))
    (hSnoniso₂ : Pairwise fun a b ↦ IsEmpty ((S₂ a : Type u) ≃ₗ[R₂] S₂ b))
    (hSexh₁ : IsExhaustiveSimpleFamily S₁) (hSexh₂ : IsExhaustiveSimpleFamily S₂) :
    (cartanMatrix (sumProjectiveFamily P₁ P₂) (sumSimpleFamily S₁ S₂)
      (isIndecomposableModule_sumProjectiveFamily hind₁ hind₂)
      (pairwise_noniso_sumProjectiveFamily hind₁ hPnoniso₁ hPnoniso₂)
      (isExhaustiveIndecomposableProjectiveFamily_sumProjectiveFamily hPexh₁ hPexh₂)
      (pairwise_noniso_sumSimpleFamily hSnoniso₁ hSnoniso₂)
      (isExhaustiveSimpleFamily_sumSimpleFamily hSexh₁ hSexh₂)).det =
      (cartanMatrix P₁ S₁ hind₁ hPnoniso₁ hPexh₁ hSnoniso₁ hSexh₁).det *
        (cartanMatrix P₂ S₂ hind₂ hPnoniso₂ hPexh₂ hSnoniso₂ hSexh₂).det := by
  rw [cartanMatrix_sum_eq_fromBlocks, Matrix.det_fromBlocks_zero₂₁]

end BlockCartanMatrix

end TauCeti
