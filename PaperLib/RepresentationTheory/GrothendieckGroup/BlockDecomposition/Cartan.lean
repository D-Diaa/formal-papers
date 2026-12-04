module

public import PaperLib.Algebra.KTheory.ReducedK0.Augmentation
public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import PaperLib.Algebra.KTheory.ReducedK0.Prod
public import PaperLib.RepresentationTheory.GrothendieckGroup.BlockDecomposition.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.RingEquiv

/-!
# Binary Product Decompositions and Cartan Map Intertwining

Building on the finite-product decompositions in
`PaperLib.RepresentationTheory.GrothendieckGroup.BlockDecomposition.Basic`, this module
establishes the binary Cartesian product decomposition
`G₀(mod (R₁ × R₂)) ≃+ G₀(mod R₁) × G₀(mod R₂)`, proves that both finite- and binary-product
decompositions intertwine `TauCeti.cartanMap`, transfers injectivity, surjectivity, and bijectivity
blockwise, and splits the kernel and cokernel of `TauCeti.cartanMap (R₁ × R₂)` into products of
the block kernels and cokernels.

## Main declarations

* `TauCeti.fgModuleCatProdObj`, `TauCeti.finiteModulesK0ProdEquiv`: binary Cartesian product
  object and canonical equivalence `G₀(mod (R₁ × R₂)) ≃+ G₀(mod R₁) × G₀(mod R₂)`.
* `TauCeti.finiteModulesK0PiEquiv_cartanMap`, `TauCeti.finiteModulesK0ProdEquiv_cartanMap`,
  `TauCeti.cartanMap_pi_injective_iff`, `TauCeti.cartanMap_pi_surjective_iff`,
  `TauCeti.cartanMap_pi_bijective_iff`, `TauCeti.cartanMap_prod_injective_iff`,
  `TauCeti.cartanMap_prod_surjective_iff`, `TauCeti.cartanMap_prod_bijective_iff`,
  `TauCeti.cartanMapProdKerEquiv`, `TauCeti.cartanMapProdCokerEquiv`: block intertwining of
  `TauCeti.cartanMap`, transfer of injectivity/surjectivity/bijectivity, and product splittings of
  kernels and cokernels.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped ModuleCat.Algebra

universe u

/-! ### Section 1: Binary Cartesian Product Decomposition of `G₀` -/

section BinaryProductDecomposition

@[reducible]
private def boolFam (X₁ X₂ : Type u) : ULift.{u} Bool → Type u
  | ⟨false⟩ => X₁
  | ⟨true⟩ => X₂

private instance (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] : ∀ b, Ring (boolFam R₁ R₂ b)
  | ⟨false⟩ => inferInstanceAs (Ring R₁)
  | ⟨true⟩ => inferInstanceAs (Ring R₂)

private def prodBoolRingEquiv (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    (R₁ × R₂) ≃+* ∀ b, boolFam R₁ R₂ b where
  toFun p | ⟨false⟩ => p.1 | ⟨true⟩ => p.2
  invFun f := (f ⟨false⟩, f ⟨true⟩)
  left_inv _ := rfl
  right_inv _ := funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl
  map_mul' _ _ := funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl
  map_add' _ _ := funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl

private def boolPiPairEquiv (G : ULift.{u} Bool → Type u) [∀ b, AddCommGroup (G b)] :
    (∀ b, G b) ≃+ G ⟨false⟩ × G ⟨true⟩ where
  toFun f := (f ⟨false⟩, f ⟨true⟩)
  invFun p | ⟨false⟩ => p.1 | ⟨true⟩ => p.2
  left_inv _ := funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def boolFGModFam {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (M₁ : FGModuleCat.{u} R₁) (M₂ : FGModuleCat.{u} R₂) :
    ∀ b, FGModuleCat.{u} (boolFam R₁ R₂ b)
  | ⟨false⟩ => M₁
  | ⟨true⟩ => M₂

private noncomputable def boolPiRestrictEquivProd {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (M₁ : FGModuleCat.{u} R₁) (M₂ : FGModuleCat.{u} R₂) :
    ((ModuleCat.restrictScalars (prodBoolRingEquiv R₁ R₂).toRingHom).obj
      (ModuleCat.of (∀ b, boolFam R₁ R₂ b)
        (∀ b, (ModuleCat.restrictScalars (Pi.evalRingHom (boolFam R₁ R₂) b)).obj
          (boolFGModFam M₁ M₂ b).obj))) ≃ₗ[R₁ × R₂]
    (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁.obj) ×
      ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂.obj)) :=
  let Piu : Type u :=
    ∀ b, (ModuleCat.restrictScalars (Pi.evalRingHom (boolFam R₁ R₂) b)).obj
      (boolFGModFam M₁ M₂ b).obj
  let X₁ := (ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁.obj
  let X₂ := (ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂.obj
  { toFun := fun f ↦ (show X₁ from (show Piu from f) ⟨false⟩,
                      show X₂ from (show Piu from f) ⟨true⟩)
    invFun := fun p ↦ (show Piu from fun | ⟨false⟩ => p.1 | ⟨true⟩ => p.2)
    left_inv := fun _ ↦ funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun r f ↦ by
      let g : Piu := f
      have hs := ModuleCat.restrictScalars.smul_def (prodBoolRingEquiv R₁ R₂).toRingHom r f
      refine Prod.ext ?_ ?_
      · have hf := congrArg (fun (h : Piu) ↦ h ⟨false⟩) hs
        have hpi : (show Piu from prodBoolRingEquiv R₁ R₂ r • g) ⟨false⟩ =
            r.1 • (show M₁.obj from g ⟨false⟩) :=
          ModuleCat.restrictScalars.smul_def (Pi.evalRingHom (boolFam R₁ R₂) ⟨false⟩)
            (prodBoolRingEquiv R₁ R₂ r) (g ⟨false⟩)
        change (show M₁.obj from (show Piu from r • f) ⟨false⟩) =
          (r • (show X₁ from g ⟨false⟩, show X₂ from g ⟨true⟩)).1
        rw [Prod.smul_fst, ModuleCat.restrictScalars.smul_def (RingHom.fst R₁ R₂)]
        exact hf.trans hpi
      · have hf := congrArg (fun (h : Piu) ↦ h ⟨true⟩) hs
        have hpi : (show Piu from prodBoolRingEquiv R₁ R₂ r • g) ⟨true⟩ =
            r.2 • (show M₂.obj from g ⟨true⟩) :=
          ModuleCat.restrictScalars.smul_def (Pi.evalRingHom (boolFam R₁ R₂) ⟨true⟩)
            (prodBoolRingEquiv R₁ R₂ r) (g ⟨true⟩)
        change (show M₂.obj from (show Piu from r • f) ⟨true⟩) =
          (r • (show X₁ from g ⟨false⟩, show X₂ from g ⟨true⟩)).2
        rw [Prod.smul_snd, ModuleCat.restrictScalars.smul_def (RingHom.snd R₁ R₂)]
        exact hf.trans hpi }

private noncomputable def balancedExtensionRestrictEquiv {R S T : Type u} [Ring R] [Ring S] [Ring T]
    (e : S ≃+* T) (π : S →+* R) (π' : T →+* R) (hπ : ∀ t, π' t = π (e.symm t))
    (M : ModuleCat.{u} T) :
    BalancedExtension π ((ModuleCat.restrictScalars e.toRingHom).obj M) ≃ₗ[R]
      BalancedExtension π' M :=
  let N := (ModuleCat.restrictScalars e.toRingHom).obj M
  let fwd : N →ₛₗ[π] BalancedExtension π' M :=
    { toFun := fun m ↦ BalancedExtension.tmul π' 1 (show M from m)
      map_add' := fun x y ↦ BalancedExtension.tmul_add 1 (show M from x) (show M from y)
      map_smul' := fun s m ↦ by
        have hm : (show M from s • m) = e s • (show M from m) :=
          ModuleCat.restrictScalars.smul_def e.toRingHom s m
        rw [hm, BalancedExtension.tmul_smul, BalancedExtension.smul_tmul, mul_one, one_mul, hπ,
          e.symm_apply_apply] }
  let bwd : M →ₛₗ[π'] BalancedExtension π N :=
    { toFun := fun m ↦ BalancedExtension.tmul π 1 (show N from m)
      map_add' := fun x y ↦ BalancedExtension.tmul_add 1 (show N from x) (show N from y)
      map_smul' := fun t m ↦ by
        have hm : (show N from t • m) = e.symm t • (show N from m) := by
          rw [ModuleCat.restrictScalars.smul_def e.toRingHom (e.symm t) (show N from m)]
          exact congrArg (· • (show M from m)) (e.apply_symm_apply t).symm
        rw [hm, BalancedExtension.tmul_smul, BalancedExtension.smul_tmul, mul_one, one_mul, hπ] }
  LinearEquiv.ofLinearMap (BalancedExtension.lift fwd) (BalancedExtension.lift bwd)
    (BalancedExtension.hom_ext fun m ↦ by
      change BalancedExtension.lift fwd
          (BalancedExtension.lift bwd (BalancedExtension.tmul π' 1 m)) =
        BalancedExtension.tmul π' 1 m
      rw [BalancedExtension.lift_tmul, one_smul]
      change BalancedExtension.lift fwd (BalancedExtension.tmul π 1 (show N from m)) = _
      rw [BalancedExtension.lift_tmul, one_smul]; rfl)
    (BalancedExtension.hom_ext fun m ↦ by
      change BalancedExtension.lift bwd
          (BalancedExtension.lift fwd (BalancedExtension.tmul π 1 m)) =
        BalancedExtension.tmul π 1 m
      rw [BalancedExtension.lift_tmul, one_smul]
      change BalancedExtension.lift bwd (BalancedExtension.tmul π' 1 (show M from m)) = _
      rw [BalancedExtension.lift_tmul, one_smul]; rfl)

/-- The Cartesian product `M₁ × M₂` of finitely generated modules over `R₁` and `R₂`, viewed as an
object of `FGModuleCat (R₁ × R₂)` with scalars acting coordinatewise via `RingHom.fst` and
`RingHom.snd`. -/
noncomputable def fgModuleCatProdObj {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (M₁ : FGModuleCat.{u} R₁) (M₂ : FGModuleCat.{u} R₂) : FGModuleCat.{u} (R₁ × R₂) :=
  let _ : Module.Finite (R₁ × R₂) ((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁.obj) :=
    ((RingHom.fst R₁ R₂).finite_restrictScalars_iff Prod.fst_surjective M₁.obj).mpr inferInstance
  let _ : Module.Finite (R₁ × R₂) ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂.obj) :=
    ((RingHom.snd R₁ R₂).finite_restrictScalars_iff Prod.snd_surjective M₂.obj).mpr inferInstance
  ⟨ModuleCat.of (R₁ × R₂)
      (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁.obj) ×
        ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂.obj)),
    (ModuleCat.isFG_iff _).mpr inferInstance⟩

/-- Underlying `ModuleCat (R₁ × R₂)` object of `TauCeti.fgModuleCatProdObj M₁ M₂`. -/
@[simp]
theorem fgModuleCatProdObj_obj {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (M₁ : FGModuleCat.{u} R₁) (M₂ : FGModuleCat.{u} R₂) :
    (fgModuleCatProdObj M₁ M₂).obj =
      ModuleCat.of (R₁ × R₂)
        (((ModuleCat.restrictScalars (RingHom.fst R₁ R₂)).obj M₁.obj) ×
          ((ModuleCat.restrictScalars (RingHom.snd R₁ R₂)).obj M₂.obj)) := by rfl

/-- Product additivity of `G₀(mod R)`: for associative unital rings `R₁` and `R₂`, coordinate
scalar extension induces a canonical additive equivalence
`G₀(mod (R₁ × R₂)) ≃+ G₀(mod R₁) × G₀(mod R₂)` whose inverse sends `([M₁], [M₂])` to
`[M₁ × M₂]`. -/
noncomputable def finiteModulesK0ProdEquiv (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    ExactK0.{u} (finiteModulesExactStructure (R₁ × R₂)) ≃+
      ExactK0.{u} (finiteModulesExactStructure R₁) ×
        ExactK0.{u} (finiteModulesExactStructure R₂) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (prodBoolRingEquiv R₁ R₂).symm).finiteModulesK0Equiv.trans
    ((finiteModulesK0PiEquiv (boolFam R₁ R₂)).trans
      (boolPiPairEquiv fun b ↦ ExactK0.{u} (finiteModulesExactStructure (boolFam R₁ R₂ b))))

/-- Value of `TauCeti.finiteModulesK0ProdEquiv` on an object class `[M]`. -/
@[simp]
theorem finiteModulesK0ProdEquiv_of (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (M : FGModuleCat.{u} (R₁ × R₂)) :
    finiteModulesK0ProdEquiv R₁ R₂ (ExactK0.of M) =
      (ExactK0.of (FGModuleCat.of R₁ (BalancedExtension (RingHom.fst R₁ R₂) M.obj)),
        ExactK0.of (FGModuleCat.of R₂ (BalancedExtension (RingHom.snd R₁ R₂) M.obj))) := by
  let eR := prodBoolRingEquiv R₁ R₂
  let Mpi :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv eR.symm).finiteModulesEquivalence.functor.obj M
  have hMpi : Mpi.obj = (ModuleCat.restrictScalars eR.symm.toRingHom).obj M.obj :=
    Equivalence.finiteModulesEquivalence_functor_obj_obj _ M
  simp only [finiteModulesK0ProdEquiv, AddEquiv.trans_apply, Equivalence.finiteModulesK0Equiv_of]
  change (finiteModulesK0PiEquiv (boolFam R₁ R₂) (ExactK0.of Mpi) ⟨false⟩,
          finiteModulesK0PiEquiv (boolFam R₁ R₂) (ExactK0.of Mpi) ⟨true⟩) = _
  rw [finiteModulesK0PiEquiv_of_apply, finiteModulesK0PiEquiv_of_apply]
  exact Prod.ext
    (ExactK0.of_congr (((BalancedExtension.congr (Pi.evalRingHom (boolFam R₁ R₂) ⟨false⟩)
        (eqToIso hMpi).toLinearEquiv).trans
      (balancedExtensionRestrictEquiv eR.symm (Pi.evalRingHom (boolFam R₁ R₂) ⟨false⟩)
        (RingHom.fst R₁ R₂) (fun _ ↦ rfl) M.obj)).toFGModuleCatIso))
    (ExactK0.of_congr (((BalancedExtension.congr (Pi.evalRingHom (boolFam R₁ R₂) ⟨true⟩)
        (eqToIso hMpi).toLinearEquiv).trans
      (balancedExtensionRestrictEquiv eR.symm (Pi.evalRingHom (boolFam R₁ R₂) ⟨true⟩)
        (RingHom.snd R₁ R₂) (fun _ ↦ rfl) M.obj)).toFGModuleCatIso))

/-- Inverse of `TauCeti.finiteModulesK0ProdEquiv` sends `([M₁], [M₂])` to `[M₁ × M₂]`. -/
@[simp]
theorem finiteModulesK0ProdEquiv_symm_of_of (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (M₁ : FGModuleCat.{u} R₁) (M₂ : FGModuleCat.{u} R₂) :
    (finiteModulesK0ProdEquiv R₁ R₂).symm (ExactK0.of M₁, ExactK0.of M₂) =
      ExactK0.of (fgModuleCatProdObj M₁ M₂) := by
  have h1 : (boolPiPairEquiv fun b ↦
      ExactK0.{u} (finiteModulesExactStructure (boolFam R₁ R₂ b))).symm
        (ExactK0.of M₁, ExactK0.of M₂) = fun b ↦ ExactK0.of (boolFGModFam M₁ M₂ b) :=
    funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl
  simp only [finiteModulesK0ProdEquiv, AddEquiv.symm_trans_apply]
  rw [h1, finiteModulesK0PiEquiv_symm_of, Equivalence.finiteModulesK0Equiv_symm_of]
  have hobj : ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (prodBoolRingEquiv R₁ R₂).symm).finiteModulesEquivalence.inverse.obj
        (fgModuleCatPiObj (boolFGModFam M₁ M₂))).obj =
      (ModuleCat.restrictScalars (prodBoolRingEquiv R₁ R₂).toRingHom).obj
        (ModuleCat.of (∀ b, boolFam R₁ R₂ b)
          (∀ b, (ModuleCat.restrictScalars (Pi.evalRingHom (boolFam R₁ R₂) b)).obj
            (boolFGModFam M₁ M₂ b).obj)) := by
    rw [Equivalence.finiteModulesEquivalence_inverse_obj_obj, fgModuleCatPiObj_obj]; rfl
  exact ExactK0.of_congr (ObjectProperty.isoMk _
    (eqToIso hobj ≪≫ (boolPiRestrictEquivProd M₁ M₂).toModuleIso))

/-- Value of `TauCeti.finiteModulesK0ProdEquiv` on `[M₁ × M₂]`. -/
theorem finiteModulesK0ProdEquiv_of_prodObj (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (M₁ : FGModuleCat.{u} R₁) (M₂ : FGModuleCat.{u} R₂) :
    finiteModulesK0ProdEquiv R₁ R₂ (ExactK0.of (fgModuleCatProdObj M₁ M₂)) =
      (ExactK0.of M₁, ExactK0.of M₂) := by
  rw [← finiteModulesK0ProdEquiv_symm_of_of, AddEquiv.apply_symm_apply]

end BinaryProductDecomposition

/-! ### Section 2: Cartan Map Intertwining, Kernels, and Cokernels -/

section CartanIntertwining

private theorem cartanMap_piCoordExtend {B : Type u} [Fintype B] (R : B → Type u)
    [∀ b, Ring (R b)]
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure (∀ b, R b))) (b : B) :
    finiteModulesK0PiEquiv R (cartanMap (∀ c, R c) u) b =
      cartanMap (R b) (finiteProjectiveModulesK0PiEquiv R u b) := by
  rw [finiteProjectiveModulesK0PiEquiv_apply]
  let ev : (∀ c, ExactK0.{u} (finiteModulesExactStructure (R c))) →+
      ExactK0.{u} (finiteModulesExactStructure (R b)) :=
    Pi.evalAddMonoidHom (fun c ↦ ExactK0.{u} (finiteModulesExactStructure (R c))) b
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (ev.comp (finiteModulesK0PiEquiv R).toAddMonoidHom).comp (cartanMap (∀ c, R c)))
    (g := (cartanMap (R b)).comp
      (Pi.evalRingHom R b : (∀ c, R c) →+* R b).finiteProjectiveModulesK0Extend)
    fun P ↦ ?_) u
  simp only [ev, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom,
    cartanMap_of, finiteModulesK0PiEquiv_of_apply,
    RingHom.finiteProjectiveModulesK0Extend_of]
  exact ExactK0.of_congr (ObjectProperty.isoMk _ (eqToIso
    ((Pi.evalRingHom R b).finiteProjectiveModulesExtendScalars_obj_obj P).symm))

/-- **Finite-product intertwining of Cartan maps**: coordinate decompositions of `G₀` and
`K₀(proj)` commute with `TauCeti.cartanMap`. -/
@[simp, grind =]
theorem finiteModulesK0PiEquiv_cartanMap {B : Type u} [Fintype B] (R : B → Type u)
    [∀ b, Ring (R b)]
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure (∀ b, R b))) :
    finiteModulesK0PiEquiv R (cartanMap (∀ b, R b) u) =
      fun b ↦ cartanMap (R b) (finiteProjectiveModulesK0PiEquiv R u b) :=
  funext (cartanMap_piCoordExtend R u)

/-- **Binary-product intertwining of Cartan maps**: `finiteModulesK0ProdEquiv` and
`finiteProjectiveModulesK0ProdEquiv` intertwine `cartanMap (R₁ × R₂)` with
`cartanMap R₁ × cartanMap R₂`. -/
@[simp, grind =]
theorem finiteModulesK0ProdEquiv_cartanMap (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure (R₁ × R₂))) :
    finiteModulesK0ProdEquiv R₁ R₂ (cartanMap (R₁ × R₂) u) =
      (cartanMap R₁ ((finiteProjectiveModulesK0ProdEquiv R₁ R₂ u).1),
        cartanMap R₂ ((finiteProjectiveModulesK0ProdEquiv R₁ R₂ u).2)) := by
  let pm : ExactK0.{u} (finiteProjectiveModulesExactStructure R₁) ×
      ExactK0.{u} (finiteProjectiveModulesExactStructure R₂) →+
      ExactK0.{u} (finiteModulesExactStructure R₁) ×
        ExactK0.{u} (finiteModulesExactStructure R₂) :=
    ((cartanMap R₁).comp (AddMonoidHom.fst _ _)).prod
      ((cartanMap R₂).comp (AddMonoidHom.snd _ _))
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (finiteModulesK0ProdEquiv R₁ R₂).toAddMonoidHom.comp (cartanMap (R₁ × R₂)))
    (g := pm.comp (finiteProjectiveModulesK0ProdEquiv R₁ R₂).toAddMonoidHom)
    fun P ↦ ?_) u
  simp only [pm, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, cartanMap_of,
    finiteModulesK0ProdEquiv_of, finiteProjectiveModulesK0ProdEquiv_apply,
    AddMonoidHom.prod_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
    RingHom.finiteProjectiveModulesK0Extend_of]
  exact Prod.ext
    (ExactK0.of_congr (ObjectProperty.isoMk _ (eqToIso
      ((RingHom.fst R₁ R₂).finiteProjectiveModulesExtendScalars_obj_obj P).symm)))
    (ExactK0.of_congr (ObjectProperty.isoMk _ (eqToIso
      ((RingHom.snd R₁ R₂).finiteProjectiveModulesExtendScalars_obj_obj P).symm)))

/-- The Cartan map of a finite product ring `∀ b, R b` is injective if and only if every block
Cartan map `cartanMap (R b)` is injective. -/
theorem cartanMap_pi_injective_iff {B : Type u} [Finite B] (R : B → Type u)
    [∀ b, Ring (R b)] :
    Function.Injective (cartanMap (∀ b, R b)) ↔
      ∀ b, Function.Injective (cartanMap (R b)) := by
  classical
  let _ := Fintype.ofFinite B
  rw [← Equiv.comp_injective (cartanMap (∀ b, R b)) (finiteModulesK0PiEquiv R).toEquiv,
    show ((finiteModulesK0PiEquiv R).toEquiv ∘ cartanMap (∀ b, R b)) =
        ((Pi.map fun b ↦ cartanMap (R b)) ∘ (finiteProjectiveModulesK0PiEquiv R).toEquiv) from
      funext (finiteModulesK0PiEquiv_cartanMap R),
    (finiteProjectiveModulesK0PiEquiv R).toEquiv.injective_comp]
  refine ⟨fun hinj b x y hxy ↦ ?_, fun h f g hfg ↦ funext fun b ↦ h b (congrFun hfg b)⟩
  have hsingle : (Pi.map fun c ↦ cartanMap (R c)) (Pi.single b x) =
      (Pi.map fun c ↦ cartanMap (R c)) (Pi.single b y) := by
    ext c
    rcases eq_or_ne c b with rfl | hcb
    · simpa [Pi.map_apply] using hxy
    · simp [Pi.map_apply, Pi.single_eq_of_ne hcb]
  simpa using congrFun (hinj hsingle) b

/-- The Cartan map of a finite product ring `∀ b, R b` is surjective if and only if every block
Cartan map `cartanMap (R b)` is surjective. -/
theorem cartanMap_pi_surjective_iff {B : Type u} [Finite B] (R : B → Type u)
    [∀ b, Ring (R b)] :
    Function.Surjective (cartanMap (∀ b, R b)) ↔
      ∀ b, Function.Surjective (cartanMap (R b)) := by
  classical
  let _ := Fintype.ofFinite B
  rw [← Equiv.comp_surjective (cartanMap (∀ b, R b)) (finiteModulesK0PiEquiv R).toEquiv,
    show ((finiteModulesK0PiEquiv R).toEquiv ∘ cartanMap (∀ b, R b)) =
        ((Pi.map fun b ↦ cartanMap (R b)) ∘ (finiteProjectiveModulesK0PiEquiv R).toEquiv) from
      funext (finiteModulesK0PiEquiv_cartanMap R),
    (finiteProjectiveModulesK0PiEquiv R).toEquiv.surjective_comp]
  refine ⟨fun hsurj b y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (Pi.single b y)
    exact ⟨x b, by simpa [Pi.map_apply] using congrFun hx b⟩
  · choose x hx using fun b ↦ h b (y b)
    exact ⟨x, funext hx⟩

/-- The Cartan map of a finite product ring `∀ b, R b` is bijective if and only if every block
Cartan map `cartanMap (R b)` is bijective. -/
theorem cartanMap_pi_bijective_iff {B : Type u} [Finite B] (R : B → Type u)
    [∀ b, Ring (R b)] :
    Function.Bijective (cartanMap (∀ b, R b)) ↔
      ∀ b, Function.Bijective (cartanMap (R b)) := by
  rw [Function.Bijective, cartanMap_pi_injective_iff, cartanMap_pi_surjective_iff, ← forall_and]
  rfl

/-- The Cartan map of a binary product ring `R₁ × R₂` is injective if and only if both
`cartanMap R₁` and `cartanMap R₂` are injective. -/
theorem cartanMap_prod_injective_iff (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    Function.Injective (cartanMap (R₁ × R₂)) ↔
      Function.Injective (cartanMap R₁) ∧ Function.Injective (cartanMap R₂) := by
  rw [← Equiv.comp_injective (cartanMap (R₁ × R₂)) (finiteModulesK0ProdEquiv R₁ R₂).toEquiv,
    show ((finiteModulesK0ProdEquiv R₁ R₂).toEquiv ∘ cartanMap (R₁ × R₂)) =
        (Prod.map (cartanMap R₁) (cartanMap R₂) ∘
          (finiteProjectiveModulesK0ProdEquiv R₁ R₂).toEquiv) from
      funext (finiteModulesK0ProdEquiv_cartanMap R₁ R₂),
    (finiteProjectiveModulesK0ProdEquiv R₁ R₂).toEquiv.injective_comp]
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h ↦ Prod.ext (h₁ (Prod.ext_iff.mp h).1)
      (h₂ (Prod.ext_iff.mp h).2)⟩
  · exact (Prod.ext_iff.mp (h (a₁ := (x, 0)) (a₂ := (y, 0)) (Prod.ext hxy rfl))).1
  · exact (Prod.ext_iff.mp (h (a₁ := (0, x)) (a₂ := (0, y)) (Prod.ext rfl hxy))).2

/-- The Cartan map of a binary product ring `R₁ × R₂` is surjective if and only if both
`cartanMap R₁` and `cartanMap R₂` are surjective. -/
theorem cartanMap_prod_surjective_iff (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    Function.Surjective (cartanMap (R₁ × R₂)) ↔
      Function.Surjective (cartanMap R₁) ∧ Function.Surjective (cartanMap R₂) := by
  rw [← Equiv.comp_surjective (cartanMap (R₁ × R₂)) (finiteModulesK0ProdEquiv R₁ R₂).toEquiv,
    show ((finiteModulesK0ProdEquiv R₁ R₂).toEquiv ∘ cartanMap (R₁ × R₂)) =
        (Prod.map (cartanMap R₁) (cartanMap R₂) ∘
          (finiteProjectiveModulesK0ProdEquiv R₁ R₂).toEquiv) from
      funext (finiteModulesK0ProdEquiv_cartanMap R₁ R₂),
    (finiteProjectiveModulesK0ProdEquiv R₁ R₂).toEquiv.surjective_comp]
  exact Prod.map_surjective

/-- The Cartan map of a binary product ring `R₁ × R₂` is bijective if and only if both
`cartanMap R₁` and `cartanMap R₂` are bijective. -/
theorem cartanMap_prod_bijective_iff (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    Function.Bijective (cartanMap (R₁ × R₂)) ↔
      Function.Bijective (cartanMap R₁) ∧ Function.Bijective (cartanMap R₂) := by
  rw [Function.Bijective, cartanMap_prod_injective_iff, cartanMap_prod_surjective_iff]
  exact and_and_and_comm

/-- Canonical additive equivalence `ker(c_{R₁ × R₂}) ≃+ ker(c_{R₁}) × ker(c_{R₂})`. -/
noncomputable def cartanMapProdKerEquiv (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    (cartanMap (R₁ × R₂)).ker ≃+ (cartanMap R₁).ker × (cartanMap R₂).ker where
  toFun u :=
    (⟨(finiteProjectiveModulesK0ProdEquiv R₁ R₂ u.1).1, by
        have h := congrArg Prod.fst (finiteModulesK0ProdEquiv_cartanMap R₁ R₂ u.1)
        rw [AddMonoidHom.mem_ker.mp u.2, map_zero, Prod.fst_zero] at h
        exact AddMonoidHom.mem_ker.mpr h.symm⟩,
     ⟨(finiteProjectiveModulesK0ProdEquiv R₁ R₂ u.1).2, by
        have h := congrArg Prod.snd (finiteModulesK0ProdEquiv_cartanMap R₁ R₂ u.1)
        rw [AddMonoidHom.mem_ker.mp u.2, map_zero, Prod.snd_zero] at h
        exact AddMonoidHom.mem_ker.mpr h.symm⟩)
  invFun p :=
    ⟨(finiteProjectiveModulesK0ProdEquiv R₁ R₂).symm (p.1.1, p.2.1),
      AddMonoidHom.mem_ker.mpr <| (finiteModulesK0ProdEquiv R₁ R₂).injective <| by
        rw [finiteModulesK0ProdEquiv_cartanMap, AddEquiv.apply_symm_apply,
          AddMonoidHom.mem_ker.mp p.1.2, AddMonoidHom.mem_ker.mp p.2.2, map_zero]
        rfl⟩
  left_inv u := Subtype.ext ((finiteProjectiveModulesK0ProdEquiv R₁ R₂).symm_apply_apply u.1)
  right_inv p := by
    have h := (finiteProjectiveModulesK0ProdEquiv R₁ R₂).apply_symm_apply (p.1.1, p.2.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  map_add' u v := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp

/-- First component of `TauCeti.cartanMapProdKerEquiv` agrees with the first projection of
`TauCeti.finiteProjectiveModulesK0ProdEquiv`. -/
@[simp, grind =]
theorem fst_val_cartanMapProdKerEquiv (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (u : (cartanMap (R₁ × R₂)).ker) :
    ((cartanMapProdKerEquiv R₁ R₂ u).1).1 =
      (finiteProjectiveModulesK0ProdEquiv R₁ R₂ u.1).1 := (rfl)

/-- Second component of `TauCeti.cartanMapProdKerEquiv` agrees with the second projection of
`TauCeti.finiteProjectiveModulesK0ProdEquiv`. -/
@[simp, grind =]
theorem snd_val_cartanMapProdKerEquiv (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (u : (cartanMap (R₁ × R₂)).ker) :
    ((cartanMapProdKerEquiv R₁ R₂ u).2).1 =
      (finiteProjectiveModulesK0ProdEquiv R₁ R₂ u.1).2 := (rfl)

/-- Underlying class of `(cartanMapProdKerEquiv R₁ R₂).symm p` via
`(finiteProjectiveModulesK0ProdEquiv R₁ R₂).symm`. -/
@[simp, grind =]
theorem val_cartanMapProdKerEquiv_symm (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (p : (cartanMap R₁).ker × (cartanMap R₂).ker) :
    ((cartanMapProdKerEquiv R₁ R₂).symm p).1 =
      (finiteProjectiveModulesK0ProdEquiv R₁ R₂).symm (p.1.1, p.2.1) := (rfl)

/-- Canonical additive equivalence
`coker(c_{R₁ × R₂}) ≃+ coker(c_{R₁}) × coker(c_{R₂})` on Cartan cokernels. -/
noncomputable def cartanMapProdCokerEquiv (R₁ R₂ : Type u) [Ring R₁] [Ring R₂] :
    (ExactK0.{u} (finiteModulesExactStructure (R₁ × R₂)) ⧸ (cartanMap (R₁ × R₂)).range) ≃+
      (ExactK0.{u} (finiteModulesExactStructure R₁) ⧸ (cartanMap R₁).range) ×
        (ExactK0.{u} (finiteModulesExactStructure R₂) ⧸ (cartanMap R₂).range) :=
  let qprod : ExactK0.{u} (finiteModulesExactStructure R₁) ×
      ExactK0.{u} (finiteModulesExactStructure R₂) →+
      (ExactK0.{u} (finiteModulesExactStructure R₁) ⧸ (cartanMap R₁).range) ×
        (ExactK0.{u} (finiteModulesExactStructure R₂) ⧸ (cartanMap R₂).range) :=
    ((QuotientAddGroup.mk' (cartanMap R₁).range).comp (AddMonoidHom.fst _ _)).prod
      ((QuotientAddGroup.mk' (cartanMap R₂).range).comp (AddMonoidHom.snd _ _))
  let fwd0 := qprod.comp (finiteModulesK0ProdEquiv R₁ R₂).toAddMonoidHom
  have hker_fwd : (cartanMap (R₁ × R₂)).range ≤ fwd0.ker := by
    rintro _ ⟨u, rfl⟩
    rw [AddMonoidHom.mem_ker]
    simp only [fwd0, qprod, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      finiteModulesK0ProdEquiv_cartanMap, AddMonoidHom.prod_apply, AddMonoidHom.coe_fst,
      AddMonoidHom.coe_snd]
    exact Prod.ext
      ((QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩)
      ((QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩)
  let fwd := QuotientAddGroup.lift (cartanMap (R₁ × R₂)).range fwd0 hker_fwd
  let bwd₁ : (ExactK0.{u} (finiteModulesExactStructure R₁) ⧸ (cartanMap R₁).range) →+
      ExactK0.{u} (finiteModulesExactStructure (R₁ × R₂)) ⧸ (cartanMap (R₁ × R₂)).range :=
    QuotientAddGroup.lift (cartanMap R₁).range
      ((QuotientAddGroup.mk' (cartanMap (R₁ × R₂)).range).comp
        ((finiteModulesK0ProdEquiv R₁ R₂).symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)))
      (by
        rintro _ ⟨u₁, rfl⟩
        rw [AddMonoidHom.mem_ker]
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.inl_apply, AddEquiv.coe_toAddMonoidHom,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        refine ⟨(finiteProjectiveModulesK0ProdEquiv R₁ R₂).symm (u₁, 0), ?_⟩
        apply (finiteModulesK0ProdEquiv R₁ R₂).injective
        rw [finiteModulesK0ProdEquiv_cartanMap, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply, map_zero])
  let bwd₂ : (ExactK0.{u} (finiteModulesExactStructure R₂) ⧸ (cartanMap R₂).range) →+
      ExactK0.{u} (finiteModulesExactStructure (R₁ × R₂)) ⧸ (cartanMap (R₁ × R₂)).range :=
    QuotientAddGroup.lift (cartanMap R₂).range
      ((QuotientAddGroup.mk' (cartanMap (R₁ × R₂)).range).comp
        ((finiteModulesK0ProdEquiv R₁ R₂).symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)))
      (by
        rintro _ ⟨u₂, rfl⟩
        rw [AddMonoidHom.mem_ker]
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, AddEquiv.coe_toAddMonoidHom,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        refine ⟨(finiteProjectiveModulesK0ProdEquiv R₁ R₂).symm (0, u₂), ?_⟩
        apply (finiteModulesK0ProdEquiv R₁ R₂).injective
        rw [finiteModulesK0ProdEquiv_cartanMap, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply, map_zero])
  let bwd := bwd₁.coprod bwd₂
  AddMonoidHom.toAddEquiv fwd bwd
    (AddMonoidHom.ext fun q ↦ by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
      change bwd₁ (QuotientAddGroup.mk (finiteModulesK0ProdEquiv R₁ R₂ y).1) +
        bwd₂ (QuotientAddGroup.mk (finiteModulesK0ProdEquiv R₁ R₂ y).2) = QuotientAddGroup.mk y
      change QuotientAddGroup.mk ((finiteModulesK0ProdEquiv R₁ R₂).symm
          ((finiteModulesK0ProdEquiv R₁ R₂ y).1, 0)) +
        QuotientAddGroup.mk ((finiteModulesK0ProdEquiv R₁ R₂).symm
          (0, (finiteModulesK0ProdEquiv R₁ R₂ y).2)) = QuotientAddGroup.mk y
      rw [← QuotientAddGroup.mk_add, ← map_add]
      have hpair : ((finiteModulesK0ProdEquiv R₁ R₂ y).1, (0 : ExactK0.{u} _)) +
          (0, (finiteModulesK0ProdEquiv R₁ R₂ y).2) = finiteModulesK0ProdEquiv R₁ R₂ y :=
        Prod.ext (add_zero _) (zero_add _)
      rw [hpair, AddEquiv.symm_apply_apply])
    (AddMonoidHom.ext fun ⟨q₁, q₂⟩ ↦ by
      obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨y₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      change fwd (QuotientAddGroup.mk ((finiteModulesK0ProdEquiv R₁ R₂).symm (y₁, 0)) +
        QuotientAddGroup.mk ((finiteModulesK0ProdEquiv R₁ R₂).symm (0, y₂))) =
        (QuotientAddGroup.mk y₁, QuotientAddGroup.mk y₂)
      rw [← QuotientAddGroup.mk_add, ← map_add]
      have hpair : (y₁, (0 : ExactK0.{u} _)) + (0, y₂) = (y₁, y₂) :=
        Prod.ext (add_zero _) (zero_add _)
      rw [hpair]
      change fwd0 ((finiteModulesK0ProdEquiv R₁ R₂).symm (y₁, y₂)) = _
      simp [fwd0, qprod])

/-- Forward action of `TauCeti.cartanMapProdCokerEquiv` on a coset `QuotientAddGroup.mk y`. -/
@[simp, grind =]
theorem cartanMapProdCokerEquiv_mk (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (y : ExactK0.{u} (finiteModulesExactStructure (R₁ × R₂))) :
    cartanMapProdCokerEquiv R₁ R₂ (QuotientAddGroup.mk y) =
      (QuotientAddGroup.mk (finiteModulesK0ProdEquiv R₁ R₂ y).1,
        QuotientAddGroup.mk (finiteModulesK0ProdEquiv R₁ R₂ y).2) := (rfl)

/-- Inverse action of `TauCeti.cartanMapProdCokerEquiv` on a pair of cosets. -/
@[simp, grind =]
theorem cartanMapProdCokerEquiv_symm_mk_mk (R₁ R₂ : Type u) [Ring R₁] [Ring R₂]
    (y₁ : ExactK0.{u} (finiteModulesExactStructure R₁))
    (y₂ : ExactK0.{u} (finiteModulesExactStructure R₂)) :
    (cartanMapProdCokerEquiv R₁ R₂).symm (QuotientAddGroup.mk y₁, QuotientAddGroup.mk y₂) =
      QuotientAddGroup.mk ((finiteModulesK0ProdEquiv R₁ R₂).symm (y₁, y₂)) := by
  apply (cartanMapProdCokerEquiv R₁ R₂).injective
  rw [AddEquiv.apply_symm_apply, cartanMapProdCokerEquiv_mk, AddEquiv.apply_symm_apply]

end CartanIntertwining

end TauCeti
