module

public import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
public import PaperLib.AlgebraicGeometry.TangentPositivity.ProjectiveDuality
public import PaperLib.AlgebraicGeometry.TangentPositivity.SerreVanishing

import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
import PaperLib.AlgebraicGeometry.TangentPositivity.HyperplaneInduction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Projective Yoneda–Serre Duality (Hartshorne Theorem III.7.1)

This module proves (under standard Lean axioms) projective Yoneda–Serre duality on `ℙ^{n+1}_k` over
an arbitrary
field `k`:

* For any canonical trace isomorphism `tr : Ext^{n+1}(𝒪, 𝒪(-(n + 2))) ≃ₗ[k] k`, every coherent
  sheaf `M` on `ℙ^{n+1}_k`, and every `q ≤ n + 1`, the Yoneda pairing
  `Ext^q(M, 𝒪(-(n + 2))) →ₗ[k] Dual k (Ext^{n+1-q}(𝒪, M))`
  is a `k`-linear isomorphism (`AlgebraicGeometry.bijective_yonedaSerreMap_of_isCoherent`,
  `AlgebraicGeometry.yonedaSerreEquiv`).
* Higher `Ext` vanishes: `Ext^q(M, 𝒪(-(n + 2))) = 0` for all `q > n + 1`
  (`AlgebraicGeometry.subsingleton_ext_gt_of_isCoherent`).
* Cohomology-form equivalences:
  `Ext^q(M, ω_P) ≃ₗ[k] Dual k (H^{n+1-q}(ℙ^{n+1}_k, M))` and
  `H^{n+1-q}(ℙ^{n+1}_k, M) ≃ₗ[k] Dual k (Ext^q(M, ω_P))`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
  (Cohomology cohomologyFunctor cohomologyMap cohomologyδ)
open scoped SchemeModulesLinear

universe u

namespace AlgebraicGeometry

private abbrev 𝒜sym (R : Type u) [CommRing R] (n : ℕ) :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R)

/-- Projective space `ℙ^{n+1}_k = Proj Sym(k^{n+2})`. -/
abbrev projSymSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k))

/-- Canonical twisting sheaf `𝒪_{ℙ^{n+1}}(-(n+2))`. -/
abbrev projSymCanonical (k : Type u) [Field k] (n : ℕ) :
    (projSymSpace k n).Modules :=
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k))
    (-(n + 2 : ℤ))

local notation "P" => projSymSpace
local notation "ωP" => projSymCanonical

/-! ### 1. Linear-Algebra Helpers -/

section LinearAlgebraHelpers

variable {k : Type u} [Field k]

private lemma exact_dualMap {A B C : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    {f : A →ₗ[k] B} {g : B →ₗ[k] C} (hex : Function.Exact f g) :
    Function.Exact g.dualMap f.dualMap := by
  rw [LinearMap.exact_iff] at hex ⊢
  ext ψ
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hψ
    have hle : LinearMap.ker g ≤ LinearMap.ker ψ := by
      rw [hex]
      rintro _ ⟨a, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun hψ a
    let ψQ : (B ⧸ LinearMap.ker g) →ₗ[k] k := Submodule.liftQ (LinearMap.ker g) ψ hle
    let ψR : LinearMap.range g →ₗ[k] k := ψQ.comp g.quotKerEquivRange.symm.toLinearMap
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range g)
    let φ : C →ₗ[k] k :=
      (ψR.coprod (0 : W →ₗ[k] k)).comp (Submodule.prodEquivOfIsCompl _ _ hW).symm.toLinearMap
    refine ⟨φ, ?_⟩
    ext b
    change φ (g b) = ψ b
    have hgb : (Submodule.prodEquivOfIsCompl (LinearMap.range g) W hW).symm (g b) =
        (⟨g b, ⟨b, rfl⟩⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl (LinearMap.range g) W hW).injective
      rw [LinearEquiv.apply_symm_apply]
      change g b = g b + 0
      rw [add_zero]
    change (ψR.coprod (0 : W →ₗ[k] k))
      ((Submodule.prodEquivOfIsCompl (LinearMap.range g) W hW).symm (g b)) = ψ b
    rw [hgb, LinearMap.coprod_apply, LinearMap.zero_apply, add_zero]
    change ψQ (g.quotKerEquivRange.symm ⟨g b, ⟨b, rfl⟩⟩) = ψ b
    have hq : g.quotKerEquivRange.symm ⟨g b, ⟨b, rfl⟩⟩ = Submodule.Quotient.mk b := by
      apply g.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hq]
    rfl
  · rintro ⟨φ, rfl⟩
    ext a
    change φ (g (f a)) = 0
    have hmem : f a ∈ LinearMap.ker g := by
      rw [hex]; exact ⟨a, rfl⟩
    rw [LinearMap.mem_ker.mp hmem, map_zero]

private lemma injective_dualMap_of_surjective {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {g : A →ₗ[k] B} (hg : Function.Surjective g) :
    Function.Injective g.dualMap := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  ext b
  obtain ⟨a, rfl⟩ := hg b
  exact LinearMap.congr_fun hφ a

private lemma surjective_dualMap_of_injective {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {g : A →ₗ[k] B} (hg : Function.Injective g) :
    Function.Surjective g.dualMap := by
  intro φ
  obtain ⟨ψ, hψ⟩ := (exact_dualMap (f := (0 : PUnit.{1} →ₗ[k] A)) (g := g) (by
    intro x
    constructor
    · intro hx; exact ⟨PUnit.unit, ((injective_iff_map_eq_zero _).mp hg x hx).symm⟩
    · rintro ⟨_, rfl⟩; simp) φ).mp (by ext; simp)
  exact ⟨ψ, hψ⟩

private lemma bijective_of_leftExact_commSquare {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [Module k A₁] [AddCommGroup B₁] [Module k B₁]
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup A₂] [Module k A₂]
    [AddCommGroup B₂] [Module k B₂] [AddCommGroup C₂] [Module k C₂]
    {i₁ : A₁ →ₗ[k] B₁} {g₁ : B₁ →ₗ[k] C₁}
    {i₂ : A₂ →ₗ[k] B₂} {g₂ : B₂ →ₗ[k] C₂}
    {αA : A₁ →ₗ[k] A₂} {αB : B₁ →ₗ[k] B₂} {αC : C₁ →ₗ[k] C₂}
    (hi₁ : Function.Injective i₁) (hex₁ : Function.Exact i₁ g₁)
    (hi₂ : Function.Injective i₂) (hex₂ : Function.Exact i₂ g₂)
    (hsq₁ : ∀ a, αB (i₁ a) = i₂ (αA a)) (hsq₂ : ∀ b, αC (g₁ b) = g₂ (αB b))
    (hB : Function.Bijective αB) (hC : Function.Injective αC) :
    Function.Bijective αA := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    apply hi₁
    apply hB.1
    rw [hsq₁, ha, map_zero, map_zero, map_zero]
  · intro y
    obtain ⟨b, hb⟩ := hB.2 (i₂ y)
    have hgb : g₁ b = 0 := by
      apply hC
      rw [hsq₂, hb, map_zero]
      exact hex₂.apply_apply_eq_zero y
    obtain ⟨a, ha⟩ := (hex₁ b).mp hgb
    refine ⟨a, hi₂ ?_⟩
    rw [← hsq₁, ha, hb]

private lemma bijective_of_rightExact_commSquare {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [Module k A₁] [AddCommGroup B₁] [Module k B₁]
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup A₂] [Module k A₂]
    [AddCommGroup B₂] [Module k B₂] [AddCommGroup C₂] [Module k C₂]
    {f₁ : A₁ →ₗ[k] B₁} {p₁ : B₁ →ₗ[k] C₁}
    {f₂ : A₂ →ₗ[k] B₂} {p₂ : B₂ →ₗ[k] C₂}
    {αA : A₁ →ₗ[k] A₂} {αB : B₁ →ₗ[k] B₂} {αC : C₁ →ₗ[k] C₂}
    (hp₁ : Function.Surjective p₁) (hex₁ : Function.Exact f₁ p₁)
    (hp₂ : Function.Surjective p₂) (hex₂ : Function.Exact f₂ p₂)
    (hsq₁ : ∀ a, αB (f₁ a) = f₂ (αA a)) (hsq₂ : ∀ b, αC (p₁ b) = p₂ (αB b))
    (hA : Function.Surjective αA) (hB : Function.Bijective αB) :
    Function.Bijective αC := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := hp₁ x
    have hpb : p₂ (αB b) = 0 := by rw [← hsq₂, hx]
    obtain ⟨a₂, ha₂⟩ := (hex₂ (αB b)).mp hpb
    obtain ⟨a₁, rfl⟩ := hA a₂
    have hb : b = f₁ a₁ := hB.1 (ha₂.symm.trans (hsq₁ a₁).symm)
    rw [hb]
    exact hex₁.apply_apply_eq_zero a₁
  · intro y
    obtain ⟨b₂, rfl⟩ := hp₂ y
    obtain ⟨b₁, rfl⟩ := hB.2 b₂
    exact ⟨p₁ b₁, hsq₂ b₁⟩

private def dualPiEquivPiDual {J : Type*} [Fintype J] [DecidableEq J]
    (V : J → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] :
    Module.Dual k (∀ j, V j) ≃ₗ[k] ∀ j, Module.Dual k (V j) where
  toFun φ j := φ.comp (LinearMap.single k V j)
  invFun ψ := ∑ j : J, (ψ j).comp (LinearMap.proj j)
  left_inv φ := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ j : J, LinearMap.single k V j (v j) := by
      ext i
      simp [Finset.sum_apply]
    conv_rhs => rw [hv]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  right_inv ψ := by
    ext j x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have h : LinearMap.single k V j x i = 0 := Pi.single_eq_of_ne (M := V) hij x
      rw [h, map_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

end LinearAlgebraHelpers

/-! ### 2. Abstract Scheme-Level Yoneda Pairing & Invertible-Sheaf Helpers -/

section AbstractSchemeHelpers

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

private lemma isLocallyFree_of_isInvertible {Y : Scheme.{u}} (M : Y.Modules)
    [TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) M] : M.IsLocallyFree :=
  TauCeti.SheafOfModules.IsInvertible.isLocallyFree M

private lemma isFiniteType_of_isInvertible {Y : Scheme.{u}} (M : Y.Modules)
    [TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) M] : M.IsFiniteType :=
  let F : _root_.SheafOfModules Y.ringCatSheaf := M
  have _ : F.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M)
  inferInstanceAs F.IsFiniteType

@[instance_reducible]
private def exactPairing_of_isFiniteLocallyFree {Y : Scheme.{u}} (M : Y.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] :
    ExactPairing M ((ihom M).obj (𝟙_ Y.Modules)) :=
  let _ : ExactPairing ((ihom M).obj (𝟙_ Y.Modules)) M :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := M)
  BraidedCategory.exactPairing_swap _ _

private lemma whiskerLeft_globalSectionsSmul {Y : Scheme.{u}} (A B : Y.Modules) (r : Γ(Y, ⊤)) :
    A ◁ B.globalSectionsSmul r = (A ⊗ B).globalSectionsSmul r := by
  let R := TauCeti.SheafOfModules.ringCatSheaf Y.sheaf
  let A' : _root_.SheafOfModules R := A
  let B' : _root_.SheafOfModules R := B
  let f : B' ⟶ B' := B.globalSectionsSmul r
  let g : A' ⊗ B' ⟶ A' ⊗ B' := (A ⊗ B).globalSectionsSmul r
  change A' ◁ f = g
  apply TauCeti.SheafOfModules.tensor_hom_ext (R := Y.sheaf)
  rw [← Functor.LaxMonoidal.μ_natural_right]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  let r_U : Y.sheaf.obj.obj U := Y.presheaf.map U.unop.leTop.op r
  let r_U' : R.obj.obj U := r_U
  let μU := (Functor.LaxMonoidal.μ (SheafOfModules.forget R) A' B').app U
  simp only [PresheafOfModules.comp_app]
  change μU.hom (a ⊗ₜ[Y.sheaf.obj.obj U] ((B.globalSectionsSmul r).app U.unop b)) =
    ((A ⊗ B).globalSectionsSmul r).app U.unop (μU.hom (a ⊗ₜ[Y.sheaf.obj.obj U] b))
  rw [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.globalSectionsSmul_app]
  change μU.hom (a ⊗ₜ[Y.sheaf.obj.obj U] (r_U • b)) =
    r_U' • μU.hom (a ⊗ₜ[Y.sheaf.obj.obj U] b)
  exact (congrArg μU.hom (TensorProduct.tmul_smul r_U a b)).trans
    (μU.hom.map_smul r_U' (a ⊗ₜ[Y.sheaf.obj.obj U] b))

private def dualIsoOfTensorUnit {Y : Scheme.{u}} (L L' : Y.Modules)
    [TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) L]
    (eMul : L ⊗ L' ≅ 𝟙_ Y.Modules) :
    ((ihom L).obj (𝟙_ Y.Modules)) ≅ L' :=
  let D := (ihom L).obj (𝟙_ Y.Modules)
  let eEval : D ⊗ L ≅ 𝟙_ Y.Modules :=
    (β_ D L) ≪≫ (InvertibleSheaf.evaluationDualIsoSheaf ⟨L, inferInstance⟩)
  (ρ_ D).symm ≪≫ whiskerLeftIso D eMul.symm ≪≫ (α_ D L L').symm ≪≫
    whiskerRightIso eEval L' ≪≫ λ_ L'

private def homInvertibleLinearEquiv (L L' ω T : X.Modules)
    [TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L]
    (eMul : L ⊗ L' ≅ 𝟙_ X.Modules) (eTgt : L' ⊗ ω ≅ T) :
    (L ⟶ ω) ≃ₗ[k] (𝟙_ X.Modules ⟶ T) :=
  let _ : L.IsLocallyFree := isLocallyFree_of_isInvertible L
  let _ : L.IsFiniteType := isFiniteType_of_isInvertible L
  let D := (ihom L).obj (𝟙_ X.Modules)
  let _ : ExactPairing D L := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := L)
  let adj : tensorLeft L ⊣ tensorLeft D := tensorLeftAdjunction D L
  let eDTgt : D ⊗ ω ≅ T := whiskerRightIso (dualIsoOfTensorUnit L L' eMul) ω ≪≫ eTgt
  { toFun := fun f ↦ (adj.homEquiv (𝟙_ X.Modules) ω ((ρ_ L).hom ≫ f)) ≫ eDTgt.hom
    invFun := fun g ↦ (ρ_ L).inv ≫ (adj.homEquiv (𝟙_ X.Modules) ω).symm (g ≫ eDTgt.inv)
    left_inv := fun f ↦ by
      dsimp only
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply,
        Iso.inv_hom_id_assoc]
    right_inv := fun g ↦ by
      dsimp only
      rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    map_add' := fun f g ↦ by
      have _ : MonoidalPreadditive X.Modules :=
        TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      rw [Preadditive.comp_add, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]
    map_smul' := fun r f ↦ by
      let r₀ : Γ(X, ⊤) := Scheme.Modules.baseRingToGlobalSections k X r
      dsimp only [RingHom.id_apply]
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
        modulesLinear_smul_eq, modulesLinear_smul_eq,
        ← Category.assoc (ρ_ L).hom f, Functor.map_comp]
      have hsm : (tensorLeft D).map (ω.globalSectionsSmul r₀) =
          (D ⊗ ω).globalSectionsSmul r₀ := whiskerLeft_globalSectionsSmul D ω r₀
      rw [hsm, Category.assoc, Category.assoc,
        Scheme.Modules.globalSectionsSmul_naturality eDTgt.hom r₀,
        ← Category.assoc, ← Category.assoc] }

private def extInvertibleAddEquiv (L L' ω T : X.Modules)
    [TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L]
    (eMul : L' ⊗ L ≅ 𝟙_ X.Modules) (eTgt : L' ⊗ ω ≅ T) (p : ℕ) :
    Abelian.Ext L ω p ≃+ Abelian.Ext (𝟙_ X.Modules) T p := by
  have _ : L.IsLocallyFree := isLocallyFree_of_isInvertible L
  have _ : L.IsFiniteType := isFiniteType_of_isInvertible L
  let D := (ihom L).obj (𝟙_ X.Modules)
  let _ : ExactPairing D L := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := L)
  let _ : ExactPairing L D := exactPairing_of_isFiniteLocallyFree L
  let adj : tensorLeft L ⊣ tensorLeft D := tensorLeftAdjunction D L
  let adj' : tensorLeft D ⊣ tensorLeft L := tensorLeftAdjunction L D
  have _ : PreservesLimits (tensorLeft L) := adj'.rightAdjoint_preservesLimits
  have _ : PreservesColimits (tensorLeft L) := adj.leftAdjoint_preservesColimits
  have _ : PreservesLimits (tensorLeft D) := adj.rightAdjoint_preservesLimits
  have _ : PreservesColimits (tensorLeft D) := adj'.leftAdjoint_preservesColimits
  have _ : (tensorLeft L).Additive := by
    let _ : MonoidalPreadditive X.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    infer_instance
  have _ : (tensorLeft D).Additive := by
    let _ : MonoidalPreadditive X.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    infer_instance
  let eDTgt : D ⊗ ω ≅ T :=
    whiskerRightIso (dualIsoOfTensorUnit L L' ((β_ L L') ≪≫ eMul)) ω ≪≫ eTgt
  let e1 : Abelian.Ext L ω p ≃+ Abelian.Ext (L ⊗ 𝟙_ X.Modules) ω p :=
    { toFun := fun α ↦ (Abelian.Ext.mk₀ (ρ_ L).hom).comp α (zero_add p)
      invFun := fun α ↦ (Abelian.Ext.mk₀ (ρ_ L).inv).comp α (zero_add p)
      left_inv := fun α ↦ by
        dsimp only
        rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
          Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp]
      right_inv := fun α ↦ by
        dsimp only
        rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
          Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]
      map_add' := fun _ _ ↦ Abelian.Ext.comp_add _ _ _ _ }
  let e2 : Abelian.Ext (𝟙_ X.Modules) (D ⊗ ω) p ≃+ Abelian.Ext (𝟙_ X.Modules) T p :=
    { toFun := fun α ↦ α.comp (Abelian.Ext.mk₀ eDTgt.hom) (add_zero p)
      invFun := fun α ↦ α.comp (Abelian.Ext.mk₀ eDTgt.inv) (add_zero p)
      left_inv := fun α ↦ by
        dsimp only
        rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
          Iso.hom_inv_id, Abelian.Ext.comp_mk₀_id]
      right_inv := fun α ↦ by
        dsimp only
        rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
          Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id]
      map_add' := fun _ _ ↦ Abelian.Ext.add_comp _ _ _ _ }
  exact (e1.trans (adj.extEquiv (X := 𝟙_ X.Modules) (Y := ω) (n := p))).trans e2

private lemma isCoherent_biproduct_const [IsLocallyNoetherian X]
    [HasFiniteBiproducts X.Modules] (N : ℕ) (T : X.Modules) [T.IsCoherent] :
    (⨁ fun _ : Fin N ↦ T).IsCoherent := by
  let F : Fin N → X.Modules := fun _ ↦ T
  have hQ : T.IsQuasicoherent := inferInstance
  have _ : (⨁ F).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit (fun _ ↦ hQ) (biproduct.isColimit F)
  rw [Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType]
  refine ⟨inferInstance, ?_⟩
  rw [Scheme.Modules.isFiniteType_iff_finite_sections]
  intro U hU
  have _ : Module.Finite Γ(X, U) Γ(T, U) := T.finite_sections_of_isAffineOpen U hU
  let eBip : Γ(⨁ F, U) ≃ₗ[Γ(X, U)] (Fin N → Γ(T, U)) :=
    { toFun := fun x i ↦ (biproduct.π F i).app U x
      invFun := fun v ↦ ∑ i : Fin N, (biproduct.ι F i).app U (v i)
      map_add' := fun x y ↦ by ext i; exact map_add ((biproduct.π F i).app U).hom x y
      map_smul' := fun r x ↦ by
        ext i; exact ((biproduct.π F i).val.app (op U)).hom.map_smul r x
      left_inv := fun x ↦ by
        have htot := congrArg (fun h : (⨁ F) ⟶ (⨁ F) ↦ h.app U x)
          (biproduct.total (f := F))
        have happ : ∀ (s : Finset (Fin N)) (g : Fin N → ((⨁ F) ⟶ (⨁ F))),
            (∑ i ∈ s, g i).app U x = ∑ i ∈ s, (g i).app U x := by
          intro s g
          induction s using Finset.cons_induction with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty, Scheme.Modules.Hom.zero_app]
            rfl
          | cons a s _ ihs =>
            rw [Finset.sum_cons, Finset.sum_cons, Scheme.Modules.Hom.add_app]
            change (g a).app U x + (∑ i ∈ s, g i).app U x = _
            rw [ihs]
        rw [happ Finset.univ, Scheme.Modules.Hom.id_app] at htot
        exact htot
      right_inv := fun v ↦ by
        ext j
        dsimp only
        rw [map_sum ((biproduct.π F j).app U).hom, Finset.sum_eq_single j]
        · change (biproduct.ι F j ≫ biproduct.π F j).app U (v j) = v j
          rw [biproduct.ι_π_self, Scheme.Modules.Hom.id_app]
          rfl
        · intro i _ hij
          change (biproduct.ι F i ≫ biproduct.π F j).app U (v i) = 0
          rw [biproduct.ι_π_ne _ hij, Scheme.Modules.Hom.zero_app]
          rfl
        · intro hj; exact (hj (Finset.mem_univ j)).elim }
  exact Module.Finite.equiv eBip.symm

private lemma exists_shortExact_twist_tensorRight (S₀ : ShortComplex X.Modules)
    (hS₀ : S₀.ShortExact) (M Od Od' E : X.Modules)
    [Od'.IsLocallyFree] [Od'.IsFiniteType]
    (hM₀ : S₀.X₃ = M ⊗ Od) (eCancel : Od ⊗ Od' ≅ 𝟙_ X.Modules)
    (eTwist : S₀.X₂ ⊗ Od' ≅ E) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧ S.X₁ = S₀.X₁ ⊗ Od' ∧ S.X₂ = E ∧ S.X₃ = M := by
  let _ : MonoidalPreadditive X.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have hS₁ : (S₀.map (tensorRight Od')).ShortExact :=
    Scheme.Modules.shortExact_map_tensorRight Od' hS₀
  let eCancelM : S₀.X₃ ⊗ Od' ≅ M :=
    eqToIso (congrArg (· ⊗ Od') hM₀) ≪≫ α_ M Od Od' ≪≫
      whiskerLeftIso M eCancel ≪≫ ρ_ M
  let S : ShortComplex X.Modules :=
    ShortComplex.mk (S₀.f ▷ Od' ≫ eTwist.hom)
      (eTwist.inv ≫ (S₀.g ▷ Od') ≫ eCancelM.hom) <| by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, S₀.zero,
        MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  have hIsoS : S₀.map (tensorRight Od') ≅ S :=
    ShortComplex.isoMk (Iso.refl _) eTwist eCancelM (by simp [S]) (by simp [S])
  exact ⟨S, (ShortComplex.shortExact_iff_of_iso hIsoS).mp hS₁, rfl, rfl, rfl⟩

private lemma exists_shortExact_twist_biproduct [HasFiniteBiproducts X.Modules]
    (S₀ : ShortComplex X.Modules) (hS₀ : S₀.ShortExact)
    (N : ℕ) (M Od Od' A B : X.Modules)
    [Od'.IsLocallyFree] [Od'.IsFiniteType]
    (hE₀ : S₀.X₂ = (⨁ fun _ : Fin N ↦ A)) (hM₀ : S₀.X₃ = M ⊗ Od)
    (eCancel : Od ⊗ Od' ≅ 𝟙_ X.Modules) (eAB : A ⊗ Od' ≅ B) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧ S.X₁ = S₀.X₁ ⊗ Od' ∧
      S.X₂ = (⨁ fun _ : Fin N ↦ B) ∧ S.X₃ = M := by
  let _ : MonoidalPreadditive X.Modules :=
    TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let eTwistE : S₀.X₂ ⊗ Od' ≅ ⨁ fun _ : Fin N ↦ B :=
    eqToIso (congrArg (· ⊗ Od') hE₀) ≪≫
      rightDistributor (fun _ : Fin N ↦ A) Od' ≪≫
      biproduct.mapIso fun _ ↦ eAB
  exact exists_shortExact_twist_tensorRight X S₀ hS₀ M Od Od' (⨁ fun _ : Fin N ↦ B)
    hM₀ eCancel eTwistE

private lemma subsingleton_ext_biproduct_const [HasFiniteBiproducts X.Modules]
    (N : ℕ) (T ω : X.Modules) (p : ℕ) [Subsingleton (Abelian.Ext T ω p)] :
    Subsingleton (Abelian.Ext (⨁ fun _ : Fin N ↦ T) ω p) :=
  (Abelian.Ext.biproductAddEquiv (biproduct.isBilimit (fun _ : Fin N ↦ T)) ω
    p).toEquiv.subsingleton

include k in
private lemma subsingleton_cohomology_biproduct_const [HasFiniteBiproducts X.Modules]
    (N : ℕ) (T : X.Modules) (p : ℕ) [Subsingleton (Cohomology T p)] :
    Subsingleton (Cohomology (⨁ fun _ : Fin N ↦ T) p) :=
  (Scheme.Modules.cohomologyBiproductLinearEquiv k (fun _ : Fin N ↦ T) p).toEquiv.subsingleton

/-- Abstract Yoneda pairing `Ext^q(M, ω) →ₗ[k] Dual k (Ext^{d-q}(𝒪_X, M))`. -/
private def yonedaPairingMap (d : ℕ) (ω : X.Modules)
    (tr : Abelian.Ext (𝟙_ X.Modules) ω d ≃ₗ[k] k)
    (M : X.Modules) (q : ℕ) (hq : q ≤ d) :
    Abelian.Ext M ω q →ₗ[k] Module.Dual k (Abelian.Ext (𝟙_ X.Modules) M (d - q)) where
  toFun α :=
    (tr : Abelian.Ext (𝟙_ X.Modules) ω d →ₗ[k] k).comp
      (Abelian.Ext.postcompOfLinear α k (𝟙_ X.Modules) (Nat.sub_add_cancel hq))
  map_add' α β := by
    ext x
    change tr (x.comp (α + β) (Nat.sub_add_cancel hq)) =
      tr (x.comp α (Nat.sub_add_cancel hq)) + tr (x.comp β (Nat.sub_add_cancel hq))
    rw [Abelian.Ext.comp_add, map_add]
  map_smul' c α := by
    ext x
    change tr (x.comp (c • α) (Nat.sub_add_cancel hq)) =
      c • tr (x.comp α (Nat.sub_add_cancel hq))
    rw [Abelian.Ext.comp_smul, map_smul]

private lemma yonedaPairingMap_naturality (d : ℕ) (ω : X.Modules)
    (tr : Abelian.Ext (𝟙_ X.Modules) ω d ≃ₗ[k] k)
    {M N : X.Modules} (f : M ⟶ N) (q : ℕ) (hq : q ≤ d) (α : Abelian.Ext N ω q) :
    yonedaPairingMap k X d ω tr M q hq ((Abelian.Ext.mk₀ f).comp α (zero_add q)) =
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ f) k (𝟙_ X.Modules)
        (add_zero (d - q))).dualMap (yonedaPairingMap k X d ω tr N q hq α) := by
  ext x
  change tr (x.comp ((Abelian.Ext.mk₀ f).comp α (zero_add q)) (Nat.sub_add_cancel hq)) =
    tr ((x.comp (Abelian.Ext.mk₀ f) (add_zero (d - q))).comp α (Nat.sub_add_cancel hq))
  congr 1
  exact (Abelian.Ext.comp_assoc_of_second_deg_zero x (Abelian.Ext.mk₀ f) α
    (Nat.sub_add_cancel hq)).symm

private lemma yonedaPairingMap_δ (d : ℕ) (ω : X.Modules)
    (tr : Abelian.Ext (𝟙_ X.Modules) ω d ≃ₗ[k] k)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ) (hq : q + 1 ≤ d)
    (α : Abelian.Ext S.X₁ ω q) :
    yonedaPairingMap k X d ω tr S.X₃ (q + 1) hq (hS.extClass.comp α (add_comm 1 q)) =
      (Abelian.Ext.postcompOfLinear hS.extClass k (𝟙_ X.Modules)
        (by omega : (d - (q + 1)) + 1 = d - q)).dualMap
          (yonedaPairingMap k X d ω tr S.X₁ q (by omega) α) := by
  ext x
  change tr (x.comp (hS.extClass.comp α (add_comm 1 q)) (Nat.sub_add_cancel hq)) =
    tr ((x.comp hS.extClass (by omega)).comp α (Nat.sub_add_cancel (by omega)))
  congr 1
  exact (Abelian.Ext.comp_assoc x hS.extClass α (by omega) (add_comm 1 q) (by omega)).symm

private lemma bijective_yonedaPairingMap_biproduct (d : ℕ) (ω : X.Modules)
    (tr : Abelian.Ext (𝟙_ X.Modules) ω d ≃ₗ[k] k)
    [HasFiniteBiproducts X.Modules] {J : Type} [Finite J]
    (F : J → X.Modules) (q : ℕ) (hq : q ≤ d)
    (hF : ∀ j, Function.Bijective (yonedaPairingMap k X d ω tr (F j) q hq)) :
    Function.Bijective (yonedaPairingMap k X d ω tr (⨁ F) q hq) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let e1 : Abelian.Ext (⨁ F) ω q ≃ₗ[k] ∀ j, Abelian.Ext (F j) ω q :=
    { toAddEquiv := Abelian.Ext.biproductAddEquiv (biproduct.isBilimit F) ω q
      map_smul' := fun r α ↦ by
        ext j
        change (Abelian.Ext.mk₀ (biproduct.ι F j)).comp (r • α) (zero_add q) =
          r • ((Abelian.Ext.mk₀ (biproduct.ι F j)).comp α (zero_add q))
        exact Abelian.Ext.comp_smul _ _ _ _ }
  let e2 : Abelian.Ext (𝟙_ X.Modules) (⨁ F) (d - q) ≃ₗ[k]
      ∀ j, Abelian.Ext (𝟙_ X.Modules) (F j) (d - q) :=
    { toAddEquiv := Abelian.Ext.addEquivBiproduct (𝟙_ X.Modules) (biproduct.isBilimit F) (d - q)
      map_smul' := fun r x ↦ by
        ext j
        change (r • x).comp (Abelian.Ext.mk₀ (biproduct.π F j)) (add_zero _) =
          r • (x.comp (Abelian.Ext.mk₀ (biproduct.π F j)) (add_zero _))
        exact Abelian.Ext.smul_comp _ _ _ _ }
  let eDual : Module.Dual k (Abelian.Ext (𝟙_ X.Modules) (⨁ F) (d - q)) ≃ₗ[k]
      ∀ j, Module.Dual k (Abelian.Ext (𝟙_ X.Modules) (F j) (d - q)) :=
    e2.symm.dualMap.trans (dualPiEquivPiDual (fun j ↦ Abelian.Ext (𝟙_ X.Modules) (F j) (d - q)))
  let prodMap : (∀ j, Abelian.Ext (F j) ω q) →ₗ[k]
      ∀ j, Module.Dual k (Abelian.Ext (𝟙_ X.Modules) (F j) (d - q)) :=
    { toFun := fun v j ↦ yonedaPairingMap k X d ω tr (F j) q hq (v j)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let V : J → Type u := fun j ↦ Abelian.Ext (𝟙_ X.Modules) (F j) (d - q)
  have hcomm : ∀ α, eDual (yonedaPairingMap k X d ω tr (⨁ F) q hq α) = prodMap (e1 α) := by
    intro α
    ext j x
    change tr ((e2.symm (LinearMap.single k V j x)).comp α (Nat.sub_add_cancel hq)) =
      tr (x.comp ((Abelian.Ext.mk₀ (biproduct.ι F j)).comp α (zero_add q))
        (Nat.sub_add_cancel hq))
    congr 1
    have hs : e2.symm (LinearMap.single k V j x) =
        x.comp (Abelian.Ext.mk₀ (biproduct.ι F j)) (add_zero _) := by
      change ∑ i : J, (LinearMap.single k V j x i).comp
          (Abelian.Ext.mk₀ (biproduct.ι F i)) (add_zero _) = _
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have h : LinearMap.single k V j x i = 0 := Pi.single_eq_of_ne (M := V) hij x
        rw [h, Abelian.Ext.zero_comp]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hs]
    exact Abelian.Ext.comp_assoc_of_second_deg_zero x
      (Abelian.Ext.mk₀ (biproduct.ι F j)) α (Nat.sub_add_cancel hq)
  have hprod : Function.Bijective prodMap := by
    refine ⟨fun u v huv ↦ funext fun j ↦ (hF j).1 (congrFun huv j), fun w ↦ ?_⟩
    choose u hu using fun j ↦ (hF j).2 (w j)
    exact ⟨u, funext hu⟩
  have hcomp : Function.Bijective (eDual.toEquiv.symm ∘ prodMap ∘ e1.toEquiv) :=
    eDual.toEquiv.symm.bijective.comp (hprod.comp e1.toEquiv.bijective)
  have heq : (yonedaPairingMap k X d ω tr (⨁ F) q hq : _ → _) =
      eDual.toEquiv.symm ∘ prodMap ∘ e1.toEquiv := by
    funext α
    change yonedaPairingMap k X d ω tr (⨁ F) q hq α = eDual.symm (prodMap (e1 α))
    rw [← hcomm, LinearEquiv.symm_apply_apply]
  rwa [heq]

private lemma exact_ext_covariant_mk₀_mk₀ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (r : ℕ) :
    Function.Exact
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ S.f) k (𝟙_ X.Modules) (add_zero r))
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ S.g) k (𝟙_ X.Modules) (add_zero r)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ (𝟙_ X.Modules) hS x hx
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    change (y.comp (Abelian.Ext.mk₀ S.f) (add_zero r)).comp (Abelian.Ext.mk₀ S.g) (add_zero r) = 0
    rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, S.zero,
      Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

private lemma exact_ext_covariant_mk₀_δ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    {r₀ r₁ : ℕ} (hr : r₀ + 1 = r₁) :
    Function.Exact
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ S.g) k (𝟙_ X.Modules) (add_zero r₀))
      (Abelian.Ext.postcompOfLinear hS.extClass k (𝟙_ X.Modules) hr) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ (𝟙_ X.Modules) hS x hr hx
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    change (y.comp (Abelian.Ext.mk₀ S.g) (add_zero r₀)).comp hS.extClass hr = 0
    rw [Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Abelian.Ext.comp_zero]

private lemma exact_ext_covariant_δ_mk₀ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    {r₀ r₁ : ℕ} (hr : r₀ + 1 = r₁) :
    Function.Exact
      (Abelian.Ext.postcompOfLinear hS.extClass k (𝟙_ X.Modules) hr)
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ S.f) k (𝟙_ X.Modules) (add_zero r₁)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (𝟙_ X.Modules) hS x hx hr
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    change (y.comp hS.extClass hr).comp (Abelian.Ext.mk₀ S.f) (add_zero r₁) = 0
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Abelian.Ext.comp_zero]

private lemma exact_ext_contravariant_mk₀_δ (ω : X.Modules) {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (q : ℕ) :
    Function.Exact
      (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ S.f) k ω (zero_add q))
      (Abelian.Ext.precompOfLinear hS.extClass k ω (add_comm 1 q)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS ω x (add_comm 1 q) hx
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    change hS.extClass.comp ((Abelian.Ext.mk₀ S.f).comp y (zero_add q)) (add_comm 1 q) = 0
    exact hS.extClass_comp_assoc y

private lemma exact_ext_contravariant_δ_mk₀ (ω : X.Modules) {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (q : ℕ) :
    Function.Exact
      (Abelian.Ext.precompOfLinear hS.extClass k ω (add_comm 1 q))
      (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ S.g) k ω (zero_add (q + 1))) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS ω x hx (add_comm 1 q)
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    change (Abelian.Ext.mk₀ S.g).comp (hS.extClass.comp y (add_comm 1 q)) (zero_add (q + 1)) = 0
    exact hS.comp_extClass_assoc y (add_comm 1 q)

private lemma injective_ext_zero_precomp_of_epi (ω : X.Modules) {A B : X.Modules}
    (p : A ⟶ B) [Epi p] :
    Function.Injective (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ p) k ω (zero_add 0)) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  let f : B ⟶ ω := Abelian.Ext.linearEquiv₀ (R := k) α
  have hfα : Abelian.Ext.mk₀ f = α := Abelian.Ext.mk₀_linearEquiv₀_apply (R := k) α
  have hpf : p ≫ f = 0 := by
    apply (Abelian.Ext.linearEquiv₀ (R := k) (X := A) (Y := ω)).symm.injective
    rw [Abelian.Ext.linearEquiv₀_symm_apply, map_zero, ← Abelian.Ext.mk₀_comp_mk₀, hfα]
    exact hα
  have hf0 : f = 0 := by
    rw [← cancel_epi p, Limits.comp_zero]
    exact hpf
  rw [← hfα, hf0, Abelian.Ext.mk₀_zero]

private lemma surjective_ext_top_postcomp (d : ℕ) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [Subsingleton (Abelian.Ext (𝟙_ X.Modules) S.X₁ (d + 1))] :
    Function.Surjective
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ S.g) k (𝟙_ X.Modules) (add_zero d)) :=
  fun x ↦ (exact_ext_covariant_mk₀_δ k X hS (rfl : d + 1 = d + 1) x).mp (Subsingleton.elim _ _)

private lemma bijective_yonedaPairingMap_zero_of_presentation (d : ℕ) (ω : X.Modules)
    (tr : Abelian.Ext (𝟙_ X.Modules) ω d ≃ₗ[k] k)
    {S₀ S₁ : ShortComplex X.Modules} (hS₀ : S₀.ShortExact) (hS₁ : S₁.ShortExact)
    (hM₁ : S₁.X₃ = S₀.X₁)
    [Subsingleton (Abelian.Ext (𝟙_ X.Modules) S₀.X₁ (d + 1))]
    [Subsingleton (Abelian.Ext (𝟙_ X.Modules) S₁.X₁ (d + 1))]
    (hBijE₀ : Function.Bijective (yonedaPairingMap k X d ω tr S₀.X₂ 0 (Nat.zero_le d)))
    (hInjE₁ : Function.Injective (yonedaPairingMap k X d ω tr S₁.X₂ 0 (Nat.zero_le d))) :
    Function.Bijective (yonedaPairingMap k X d ω tr S₀.X₃ 0 (Nat.zero_le d)) := by
  let d₁ : S₁.X₂ ⟶ S₀.X₂ := S₁.g ≫ eqToHom hM₁ ≫ S₀.f
  have _ : Epi S₀.g := hS₀.epi_g
  have _ : Epi S₁.g := hS₁.epi_g
  have hi₁ : Function.Injective
      (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ S₀.g) k ω (zero_add 0)) :=
    injective_ext_zero_precomp_of_epi k X ω S₀.g
  have hex₁ : Function.Exact
      (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ S₀.g) k ω (zero_add 0))
      (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ d₁) k ω (zero_add 0)) := by
    intro α
    constructor
    · intro hα
      have hcomp : (Abelian.Ext.mk₀ S₁.g).comp
          ((Abelian.Ext.mk₀ (eqToHom hM₁ ≫ S₀.f)).comp α (zero_add 0)) (zero_add 0) = 0 := by
        rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
        exact hα
      have hKα : (Abelian.Ext.mk₀ (eqToHom hM₁ ≫ S₀.f)).comp α (zero_add 0) = 0 :=
        (injective_iff_map_eq_zero _).mp (injective_ext_zero_precomp_of_epi k X ω S₁.g) _ hcomp
      have hfα : (Abelian.Ext.mk₀ S₀.f).comp α (zero_add 0) = 0 := by
        have h := congrArg
          (fun z ↦ (Abelian.Ext.mk₀ (eqToHom hM₁.symm)).comp z (zero_add 0)) hKα
        rw [Abelian.Ext.comp_zero, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
          Abelian.Ext.mk₀_comp_mk₀, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp] at h
        exact h
      exact Abelian.Ext.contravariant_sequence_exact₂ hS₀ ω α hfα
    · rintro ⟨β, rfl⟩
      change (Abelian.Ext.mk₀ d₁).comp ((Abelian.Ext.mk₀ S₀.g).comp β (zero_add 0))
        (zero_add 0) = 0
      rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
      have hd : d₁ ≫ S₀.g = 0 := by
        dsimp only [d₁]
        rw [Category.assoc, Category.assoc, S₀.zero, Limits.comp_zero, Limits.comp_zero]
      rw [hd, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
  have hsurj₀ : Function.Surjective
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ S₀.g) k (𝟙_ X.Modules) (add_zero d)) :=
    surjective_ext_top_postcomp k X d hS₀
  have hsurj₁ : Function.Surjective
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (S₁.g ≫ eqToHom hM₁)) k
        (𝟙_ X.Modules) (add_zero d)) := by
    have hsub := surjective_ext_top_postcomp k X d hS₁
    intro y
    obtain ⟨z, hz⟩ := hsub (y.comp (Abelian.Ext.mk₀ (eqToHom hM₁.symm)) (add_zero _))
    change z.comp (Abelian.Ext.mk₀ S₁.g) (add_zero d) = _ at hz
    refine ⟨z, ?_⟩
    change z.comp (Abelian.Ext.mk₀ (S₁.g ≫ eqToHom hM₁)) (add_zero _) = y
    rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero, hz,
      Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, eqToHom_trans,
      eqToHom_refl, Abelian.Ext.comp_mk₀_id]
  have hexCov : Function.Exact
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ d₁) k (𝟙_ X.Modules) (add_zero d))
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ S₀.g) k (𝟙_ X.Modules) (add_zero d)) := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (exact_ext_covariant_mk₀_mk₀ k X hS₀ d x).mp hx
      obtain ⟨z, rfl⟩ := hsurj₁ y
      refine ⟨z, ?_⟩
      change z.comp (Abelian.Ext.mk₀ ((S₁.g ≫ eqToHom hM₁) ≫ S₀.f)) (add_zero _) = x
      rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero]
      exact hy
    · rintro ⟨z, rfl⟩
      change (z.comp (Abelian.Ext.mk₀ d₁) (add_zero _)).comp
        (Abelian.Ext.mk₀ S₀.g) (add_zero _) = 0
      rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
      have hd : d₁ ≫ S₀.g = 0 := by
        dsimp only [d₁]
        rw [Category.assoc, Category.assoc, S₀.zero, Limits.comp_zero, Limits.comp_zero]
      rw [hd, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  exact bijective_of_leftExact_commSquare hi₁ hex₁
    (injective_dualMap_of_surjective hsurj₀) (exact_dualMap hexCov)
    (fun α ↦ yonedaPairingMap_naturality k X d ω tr S₀.g 0 (Nat.zero_le d) α)
    (fun α ↦ yonedaPairingMap_naturality k X d ω tr d₁ 0 (Nat.zero_le d) α)
    hBijE₀ hInjE₁

private lemma bijective_yonedaPairingMap_succ_of_shortExact (d : ℕ) (ω : X.Modules)
    (tr : Abelian.Ext (𝟙_ X.Modules) ω d ≃ₗ[k] k)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ) (hq : q + 1 ≤ d)
    [Subsingleton (Abelian.Ext S.X₂ ω (q + 1))]
    [Subsingleton (Abelian.Ext (𝟙_ X.Modules) S.X₂ (d - (q + 1)))]
    (hSurjE : Function.Surjective (yonedaPairingMap k X d ω tr S.X₂ q (by omega)))
    (hBijK : Function.Bijective (yonedaPairingMap k X d ω tr S.X₁ q (by omega))) :
    Function.Bijective (yonedaPairingMap k X d ω tr S.X₃ (q + 1) hq) := by
  have hp₁ : Function.Surjective
      (Abelian.Ext.precompOfLinear hS.extClass k ω (add_comm 1 q)) :=
    fun x ↦ (exact_ext_contravariant_δ_mk₀ k X ω hS q x).mp (Subsingleton.elim _ _)
  have hp₂ : Function.Surjective
      (Abelian.Ext.postcompOfLinear hS.extClass k (𝟙_ X.Modules)
        (by omega : (d - (q + 1)) + 1 = d - q)).dualMap := by
    apply surjective_dualMap_of_injective
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, hz⟩ := (exact_ext_covariant_mk₀_δ k X hS (by omega) y).mp hy
    rw [Subsingleton.elim z 0, map_zero] at hz
    exact hz.symm
  exact bijective_of_rightExact_commSquare hp₁ (exact_ext_contravariant_mk₀_δ k X ω hS q)
    hp₂ (exact_dualMap (exact_ext_covariant_δ_mk₀ k X hS (by omega)))
    (fun α ↦ yonedaPairingMap_naturality k X d ω tr S.f q (by omega) α)
    (fun α ↦ yonedaPairingMap_δ k X d ω tr hS q hq α)
    hSurjE hBijK

include k in
private lemma subsingleton_ext_succ_of_shortExact (ω : X.Modules)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    [Subsingleton (Abelian.Ext S.X₁ ω q)] [Subsingleton (Abelian.Ext S.X₂ ω (q + 1))] :
    Subsingleton (Abelian.Ext S.X₃ ω (q + 1)) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : Abelian.Ext S.X₃ ω (q + 1), z = 0 by rw [h0 x, h0 y]
  intro z
  obtain ⟨w, hw⟩ := (exact_ext_contravariant_δ_mk₀ k X ω hS q z).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim w 0, map_zero] at hw
  exact hw.symm

private lemma bijective_yonedaPairingMap_zero_of_injective_and_finrank (d : ℕ) (ω Om T : X.Modules)
    (tr : Abelian.Ext (𝟙_ X.Modules) ω d ≃ₗ[k] k)
    (hinj : ∀ f : Om ⟶ ω, (∀ x : Cohomology Om d, cohomologyMap f d x = 0) → f = 0)
    (eHom : (Om ⟶ ω) ≃ₗ[k] (𝟙_ X.Modules ⟶ T))
    (eSerre : Cohomology Om d ≃ₗ[k] Module.Dual k (Cohomology T 0))
    [FiniteDimensional k (Cohomology Om d)]
    [FiniteDimensional k (Cohomology T 0)] :
    Function.Bijective (yonedaPairingMap k X d ω tr Om 0 (Nat.zero_le d)) := by
  have hInjMap : Function.Injective (yonedaPairingMap k X d ω tr Om 0 (Nat.zero_le d)) := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    let f : Om ⟶ ω := Abelian.Ext.linearEquiv₀ (R := k) α
    have hfα : Abelian.Ext.mk₀ f = α := Abelian.Ext.mk₀_linearEquiv₀_apply (R := k) α
    have hcoh : ∀ x : Cohomology Om d, cohomologyMap f d x = 0 := by
      intro x
      apply (cohomologyIsoExt k X d ω).injective
      apply tr.injective
      rw [map_zero, map_zero, cohomologyIsoExt_naturality k X d f x, hfα]
      exact LinearMap.congr_fun hα (cohomologyIsoExt k X d Om x)
    have hf0 : f = 0 := hinj f hcoh
    rw [← hfα, hf0, Abelian.Ext.mk₀_zero]
  let eDom : Abelian.Ext Om ω 0 ≃ₗ[k] Cohomology T 0 :=
    ((Abelian.Ext.linearEquiv₀ (R := k)).trans eHom).trans <|
      (Abelian.Ext.linearEquiv₀ (R := k)).symm.trans (cohomologyIsoExt k X 0 T).symm
  let eCod : Module.Dual k (Abelian.Ext (𝟙_ X.Modules) Om d) ≃ₗ[k]
      Module.Dual k (Cohomology Om d) :=
    (cohomologyIsoExt k X d Om).dualMap
  have _ : FiniteDimensional k (Abelian.Ext Om ω 0) := Module.Finite.equiv eDom.symm
  have _ : FiniteDimensional k (Module.Dual k (Abelian.Ext (𝟙_ X.Modules) Om d)) :=
    Module.Finite.equiv eCod.symm
  have hfin : Module.finrank k (Abelian.Ext Om ω 0) =
      Module.finrank k (Module.Dual k (Abelian.Ext (𝟙_ X.Modules) Om d)) := by
    rw [eDom.finrank_eq, eCod.finrank_eq, Subspace.dual_finrank_eq,
      eSerre.finrank_eq, Subspace.dual_finrank_eq]
  exact ⟨hInjMap, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hInjMap⟩

end AbstractSchemeHelpers

/-! ### 3. Hartshorne Theorem III.7.1 — Projective Yoneda–Serre Duality -/

section ProjectiveYonedaSerre

variable (k : Type u) [Field k] (n : ℕ)

/-- The projective Yoneda–Serre pairing
`Ext^q(M, ω_P) →ₗ[k] Dual k (Ext^{n+1-q}(𝒪_P, M))` induced by a trace isomorphism
`tr : Ext^{n+1}(𝒪_P, ω_P) ≃ₗ[k] k`. -/
def yonedaSerreMap (tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k)
    (M : (P k n).Modules) (q : ℕ) (hq : q ≤ n + 1) :
    Abelian.Ext M (ωP k n) q →ₗ[k]
      Module.Dual k (Abelian.Ext (𝟙_ (P k n).Modules) M (n + 1 - q)) :=
  yonedaPairingMap k (P k n) (n + 1) (ωP k n) tr M q hq

@[simp]
theorem yonedaSerreMap_apply
    (tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k)
    (M : (P k n).Modules) (q : ℕ) (hq : q ≤ n + 1)
    (α : Abelian.Ext M (ωP k n) q) (x : Abelian.Ext (𝟙_ (P k n).Modules) M (n + 1 - q)) :
    yonedaSerreMap k n tr M q hq α x = tr (x.comp α (Nat.sub_add_cancel hq)) := by
  dsimp [yonedaSerreMap, yonedaPairingMap]
  rfl

/-- Naturality of `yonedaSerreMap` with respect to morphisms `f : M ⟶ N`. -/
theorem yonedaSerreMap_naturality
    (tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k)
    {M N : (P k n).Modules} (f : M ⟶ N) (q : ℕ) (hq : q ≤ n + 1)
    (α : Abelian.Ext N (ωP k n) q) :
    yonedaSerreMap k n tr M q hq ((Abelian.Ext.mk₀ f).comp α (zero_add q)) =
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ f) k (𝟙_ (P k n).Modules)
        (add_zero (n + 1 - q))).dualMap (yonedaSerreMap k n tr N q hq α) :=
  yonedaPairingMap_naturality k (P k n) (n + 1) (ωP k n) tr f q hq α

/-- Compatibility of `yonedaSerreMap` with connecting homomorphisms of short exact sequences
(sign-free via `Ext.comp_assoc`). -/
theorem yonedaSerreMap_δ
    (tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k)
    {S : ShortComplex (P k n).Modules} (hS : S.ShortExact) (q : ℕ) (hq : q + 1 ≤ n + 1)
    (α : Abelian.Ext S.X₁ (ωP k n) q) :
    yonedaSerreMap k n tr S.X₃ (q + 1) hq (hS.extClass.comp α (add_comm 1 q)) =
      (Abelian.Ext.postcompOfLinear hS.extClass k (𝟙_ (P k n).Modules)
        (by omega : (n + 1 - (q + 1)) + 1 = n + 1 - q)).dualMap
          (yonedaSerreMap k n tr S.X₁ q (by omega) α) :=
  yonedaPairingMap_δ k (P k n) (n + 1) (ωP k n) tr hS q hq α

private def symTensorIsoDef (a b : ℤ) :
    Proj.twistingSheaf (𝒜sym k n) a ⊗ Proj.twistingSheaf (𝒜sym k n) b ≅
      Proj.twistingSheaf (𝒜sym k n) (a + b) :=
  Proj.twistingSheafMonoidalIso
    (_root_.SymmetricAlgebra.ι k (Fin (n + 2) → k))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Fin (n + 2) → k))
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k (Fin (n + 2) → k) id (by simp)) a b

private def symTensorUnitIso (a : ℤ) :
    Proj.twistingSheaf (𝒜sym k n) a ⊗ Proj.twistingSheaf (𝒜sym k n) (-a) ≅
      𝟙_ (P k n).Modules :=
  symTensorIsoDef k n a (-a) ≪≫
    eqToIso (congrArg (Proj.twistingSheaf (𝒜sym k n)) (by ring : a + (-a) = 0)) ≪≫
    (Proj.unitIsoTwistingSheafZero (𝒜sym k n)).symm

private def symTensorCanonicalIso (a : ℤ) :
    Proj.twistingSheaf (𝒜sym k n) a ⊗ ωP k n ≅
      Proj.twistingSheaf (𝒜sym k n) (a - (n + 2)) :=
  symTensorIsoDef k n a (-(n + 2 : ℤ)) ≪≫
    eqToIso (congrArg (Proj.twistingSheaf (𝒜sym k n))
      (by ring : a + -(n + 2 : ℤ) = a - (n + 2)))

private lemma isLocallyNoetherian_P : IsLocallyNoetherian (P k n) := by
  let b := Pi.basisFun k (Fin (n + 2))
  let e := projSymmetricAlgebraIsoProjectiveSpace b
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian (projectiveSpace k (n + 1)) :=
    isNoetherian_of_finiteType (projectiveSpace k (n + 1) ↘ Spec (.of k))
  exact isLocallyNoetherian_of_isOpenImmersion e.hom

private lemma isCoherent_tensor_twistingSheaf (M : (P k n).Modules) [M.IsCoherent] (t : ℤ) :
    (M ⊗ Proj.twistingSheaf (𝒜sym k n) t).IsCoherent := by
  let Ot := Proj.twistingSheaf (𝒜sym k n) t
  have _ : Ot.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := Ot)
  exact Scheme.Modules.isCoherent_tensorObj_of_left M Ot

private lemma serre_theoremA_of_eq {m₁ m₂ : ℕ} (h : m₁ = m₂)
    [HasFiniteBiproducts
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₂ → k))).Modules]
    (M : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₂ → k))).Modules)
    [M.IsCoherent]
    (h1 : ∀ [HasFiniteBiproducts
        (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₁ → k))).Modules]
      (N : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₁ → k))).Modules)
      [N.IsCoherent],
      ∃ (r c : ℕ) (S : ShortComplex
          (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₁ → k))).Modules),
        S.ShortExact ∧ S.X₁.IsCoherent ∧
          S.X₂ = (⨁ fun _ : Fin c ↦ Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₁ → k)) (-(r : ℤ))) ∧
          S.X₃ = N) :
    ∃ (r c : ℕ) (S : ShortComplex
        (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₂ → k))).Modules),
      S.ShortExact ∧ S.X₁.IsCoherent ∧
        S.X₂ = (⨁ fun _ : Fin c ↦ Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₂ → k)) (-(r : ℤ))) ∧
        S.X₃ = M := by
  subst h
  exact h1 M

/-- Shifted Serre Theorem A on `ℙ^{n+1}_k`: every coherent sheaf `M` admits a short exact
sequence `0 → K → ⨁_{Fin N} 𝒪(-m) → M → 0` with `K` coherent and `m ≥ d`. -/
theorem exists_epi_biproduct_twistingSheaf_neg_ge
    [HasFiniteBiproducts (P k n).Modules]
    (M : (P k n).Modules) [M.IsCoherent] (d : ℕ) :
    ∃ (m N : ℕ) (S : ShortComplex (P k n).Modules),
      d ≤ m ∧ S.ShortExact ∧ S.X₁.IsCoherent ∧
        S.X₂ = (⨁ fun _ : Fin N ↦ Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (n + 2) → k)) (-(m : ℤ))) ∧
        S.X₃ = M := by
  have _ : IsLocallyNoetherian (P k n) := isLocallyNoetherian_P k n
  let Od := Proj.twistingSheaf (𝒜sym k n) (d : ℤ)
  let Od' := Proj.twistingSheaf (𝒜sym k n) (-(d : ℤ))
  have _ : (M ⊗ Od).IsCoherent := isCoherent_tensor_twistingSheaf k n M (d : ℤ)
  have _ : Od'.IsLocallyFree := isLocallyFree_of_isInvertible Od'
  have _ : Od'.IsFiniteType := isFiniteType_of_isInvertible Od'
  obtain ⟨r, N, S₀, hS₀, hK₀, hE₀, hM₀⟩ :=
    serre_theoremA_of_eq k (Nat.add_assoc n 1 1) (M ⊗ Od)
      (fun N _ ↦ serre_theoremA_projectiveSpace (R := k) (n + 1) N)
  let eAB : Proj.twistingSheaf (𝒜sym k n) (-(r : ℤ)) ⊗ Od' ≅
      Proj.twistingSheaf (𝒜sym k n) (-((r + d : ℕ) : ℤ)) :=
    symTensorIsoDef k n (-(r : ℤ)) (-(d : ℤ)) ≪≫
      eqToIso (congrArg (Proj.twistingSheaf (𝒜sym k n)) (by push_cast; ring))
  obtain ⟨S, hS, hX₁, hX₂, hX₃⟩ := exists_shortExact_twist_biproduct (P k n) S₀ hS₀ N M Od Od'
    (Proj.twistingSheaf (𝒜sym k n) (-(r : ℤ)))
    (Proj.twistingSheaf (𝒜sym k n) (-((r + d : ℕ) : ℤ)))
    hE₀ hM₀ (symTensorUnitIso k n (d : ℤ)) eAB
  have _ : S₀.X₁.IsCoherent := hK₀
  have hK : S.X₁.IsCoherent := hX₁ ▸ isCoherent_tensor_twistingSheaf k n S₀.X₁ (-(d : ℤ))
  exact ⟨r + d, N, S, by omega, hS, hK, hX₂, hX₃⟩

private theorem bijective_yonedaSerreMap_twistingSheaf_zero
    (tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k) (m : ℤ) :
    Function.Bijective (yonedaSerreMap k n tr
      (Proj.twistingSheaf (𝒜sym k n) m) 0 (Nat.zero_le _)) := by
  let b := Pi.basisFun k (Fin (n + 2))
  let T := Proj.twistingSheaf (𝒜sym k n) (-m - (n + 2))
  have _ : FiniteDimensional k (Cohomology (Proj.twistingSheaf (𝒜sym k n) m) (n + 1)) :=
    b.finite_cohomology_twistingSheaf m (n + 1)
  have _ : FiniteDimensional k (Cohomology T 0) :=
    b.finite_cohomology_twistingSheaf (-m - (n + 2)) 0
  obtain ⟨eSerre⟩ := b.nonempty_cohomology_top_twistingSheaf_linearEquiv_dual_zero m
    (Fintype.card_fin (n + 2))
  exact bijective_yonedaPairingMap_zero_of_injective_and_finrank k (P k n) (n + 1) (ωP k n)
    (Proj.twistingSheaf (𝒜sym k n) m) T tr
    (eq_zero_of_cohomologyMap_top_eq_zero k n m)
    (homInvertibleLinearEquiv k (P k n)
      (Proj.twistingSheaf (𝒜sym k n) m)
      (Proj.twistingSheaf (𝒜sym k n) (-m)) (ωP k n) T
      (symTensorUnitIso k n m) (symTensorCanonicalIso k n (-m)))
    eSerre

private lemma subsingleton_ext_twistingSheaf_canonical_of_pos
    {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    Subsingleton (Abelian.Ext (Proj.twistingSheaf (𝒜sym k n) (-(m : ℤ))) (ωP k n) p) := by
  let e : Abelian.Ext (Proj.twistingSheaf (𝒜sym k n) (-(m : ℤ))) (ωP k n) p ≃+
      Cohomology (Proj.twistingSheaf (𝒜sym k n) ((m : ℤ) - (n + 2))) p :=
    (extInvertibleAddEquiv (P k n)
      (Proj.twistingSheaf (𝒜sym k n) (-(m : ℤ)))
      (Proj.twistingSheaf (𝒜sym k n) (m : ℤ))
      (ωP k n) (Proj.twistingSheaf (𝒜sym k n) ((m : ℤ) - (n + 2)))
      (symTensorUnitIso k n (m : ℤ))
      (symTensorCanonicalIso k n (m : ℤ)) p).trans
      (cohomologyIsoExt k (P k n) p _).symm.toAddEquiv
  have _ : Subsingleton
      (Cohomology (Proj.twistingSheaf (𝒜sym k n) ((m : ℤ) - (n + 2))) p) :=
    (Pi.basisFun k (Fin (n + 2))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by rw [Fintype.card_fin]; omega) (by omega)
  exact e.toEquiv.subsingleton

private lemma subsingleton_cohomology_twistingSheaf_neg_of_le_n {m r : ℕ} (hm : 1 ≤ m)
    (hr : r ≤ n) :
    Subsingleton (Cohomology (Proj.twistingSheaf (𝒜sym k n) (-(m : ℤ))) r) := by
  let b := Pi.basisFun k (Fin (n + 2))
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
  · exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (by omega) b
  · exact b.subsingleton_cohomology_twistingSheaf_of_lt_card (-(m : ℤ)) hrpos
      (by rw [Fintype.card_fin]; omega)

private lemma subsingleton_ext_top_succ_of_isQuasicoherent (M : (P k n).Modules)
    [M.IsQuasicoherent] :
    Subsingleton (Abelian.Ext (𝟙_ (P k n).Modules) M (n + 2)) := by
  have _ : Subsingleton (Cohomology M (n + 2)) :=
    (Pi.basisFun k (Fin (n + 2))).subsingleton_cohomology_proj_of_card_le M (n + 2) (by simp)
  exact (cohomologyIsoExt k (P k n) (n + 2) M).symm.toEquiv.subsingleton

private lemma isCoherent_twistingSheaf_neg (m : ℕ) :
    (Proj.twistingSheaf (𝒜sym k n) (-(m : ℤ))).IsCoherent := by
  have _ : IsLocallyNoetherian (P k n) := isLocallyNoetherian_P k n
  rw [Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType]
  exact ⟨Proj.isQuasicoherent_twistingSheaf _ _, isFiniteType_of_isInvertible _⟩

/-- **Hartshorne Theorem III.7.1 (Projective Yoneda–Serre Duality)**: for every coherent sheaf
`M` on `ℙ^{n+1}_k` and every `q ≤ n + 1`, the Yoneda pairing
`Ext^q(M, ω_P) →ₗ[k] Dual k (Ext^{n+1-q}(𝒪_P, M))` is bijective. -/
theorem bijective_yonedaSerreMap_of_isCoherent
    (tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k) :
    ∀ (q : ℕ) (hq : q ≤ n + 1) (M : (P k n).Modules) [M.IsCoherent],
      Function.Bijective (yonedaSerreMap k n tr M q hq) := by
  let _ : HasFiniteBiproducts (P k n).Modules := Abelian.hasFiniteBiproducts
  have _ : IsLocallyNoetherian (P k n) := isLocallyNoetherian_P k n
  intro q
  induction q with
  | zero =>
    intro _ M _
    obtain ⟨m₀, N₀, S₀, _, hS₀, hK₀, hE₀, hM₀⟩ :=
      exists_epi_biproduct_twistingSheaf_neg_ge k n M 0
    have _ : S₀.X₁.IsCoherent := hK₀
    have _ : S₀.X₁.IsQuasicoherent := inferInstance
    obtain ⟨m₁, N₁, S₁, _, hS₁, hK₁, hE₁, hM₁⟩ :=
      exists_epi_biproduct_twistingSheaf_neg_ge k n S₀.X₁ 0
    have _ : S₁.X₁.IsCoherent := hK₁
    have _ : S₁.X₁.IsQuasicoherent := inferInstance
    have _ : Subsingleton (Abelian.Ext (𝟙_ (P k n).Modules) S₀.X₁ (n + 2)) :=
      subsingleton_ext_top_succ_of_isQuasicoherent k n S₀.X₁
    have _ : Subsingleton (Abelian.Ext (𝟙_ (P k n).Modules) S₁.X₁ (n + 2)) :=
      subsingleton_ext_top_succ_of_isQuasicoherent k n S₁.X₁
    have hBijE₀ : Function.Bijective
        (yonedaPairingMap k (P k n) (n + 1) (ωP k n) tr S₀.X₂ 0 (Nat.zero_le _)) := by
      rw [hE₀]
      exact bijective_yonedaPairingMap_biproduct k (P k n) (n + 1) (ωP k n) tr _ 0
        (Nat.zero_le _) fun _ ↦ bijective_yonedaSerreMap_twistingSheaf_zero k n tr _
    have hBijE₁ : Function.Bijective
        (yonedaPairingMap k (P k n) (n + 1) (ωP k n) tr S₁.X₂ 0 (Nat.zero_le _)) := by
      rw [hE₁]
      exact bijective_yonedaPairingMap_biproduct k (P k n) (n + 1) (ωP k n) tr _ 0
        (Nat.zero_le _) fun _ ↦ bijective_yonedaSerreMap_twistingSheaf_zero k n tr _
    subst hM₀
    exact bijective_yonedaPairingMap_zero_of_presentation k (P k n) (n + 1) (ωP k n) tr
      hS₀ hS₁ hM₁ hBijE₀ hBijE₁.1
  | succ q ih =>
    intro hq M _
    obtain ⟨m, N, S, hm, hS, hK, hE, hM⟩ :=
      exists_epi_biproduct_twistingSheaf_neg_ge k n M 1
    have _ : S.X₁.IsCoherent := hK
    have _ : S.X₂.IsCoherent := by
      rw [hE]
      have _ := isCoherent_twistingSheaf_neg k n m
      exact isCoherent_biproduct_const (P k n) N _
    have _ : Subsingleton (Abelian.Ext S.X₂ (ωP k n) (q + 1)) := by
      rw [hE]
      have _ := subsingleton_ext_twistingSheaf_canonical_of_pos k n hm (Nat.succ_pos q)
      exact subsingleton_ext_biproduct_const (P k n) N _ (ωP k n) (q + 1)
    have _ : Subsingleton (Abelian.Ext (𝟙_ (P k n).Modules) S.X₂ (n + 1 - (q + 1))) := by
      rw [hE]
      have _ := subsingleton_cohomology_twistingSheaf_neg_of_le_n k n
        (r := n + 1 - (q + 1)) hm (by omega)
      have _ := subsingleton_cohomology_biproduct_const k (P k n) N
        (Proj.twistingSheaf (𝒜sym k n) (-(m : ℤ))) (n + 1 - (q + 1))
      exact (cohomologyIsoExt k (P k n) (n + 1 - (q + 1)) _).symm.toEquiv.subsingleton
    subst hM
    exact bijective_yonedaPairingMap_succ_of_shortExact k (P k n) (n + 1) (ωP k n) tr hS q hq
      (ih (by omega) S.X₂).2 (ih (by omega) S.X₁)

/-- `k`-linear equivalence `Ext^q(M, ω_P) ≃ₗ[k] Dual k (Ext^{n+1-q}(𝒪_P, M))` for any coherent
sheaf `M` on `ℙ^{n+1}_k` and any `q ≤ n + 1`. -/
def yonedaSerreEquiv (tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k)
    (M : (P k n).Modules) [M.IsCoherent] (q : ℕ) (hq : q ≤ n + 1) :
    Abelian.Ext M (ωP k n) q ≃ₗ[k]
      Module.Dual k (Abelian.Ext (𝟙_ (P k n).Modules) M (n + 1 - q)) :=
  LinearEquiv.ofBijective (yonedaSerreMap k n tr M q hq)
    (bijective_yonedaSerreMap_of_isCoherent k n tr q hq M)

@[simp]
theorem yonedaSerreEquiv_apply
    (tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k)
    (M : (P k n).Modules) [M.IsCoherent] (q : ℕ) (hq : q ≤ n + 1)
    (α : Abelian.Ext M (ωP k n) q) :
    yonedaSerreEquiv k n tr M q hq α = yonedaSerreMap k n tr M q hq α := by
  dsimp [yonedaSerreEquiv]

/-- Higher `Ext` vanishing on `ℙ^{n+1}_k`: `Ext^q(M, ω_P) = 0` for every coherent sheaf `M` and
every `q > n + 1`. -/
theorem subsingleton_ext_gt_of_isCoherent :
    ∀ (t : ℕ) (M : (P k n).Modules) [M.IsCoherent],
      Subsingleton (Abelian.Ext M (ωP k n) (n + 2 + t)) := by
  let _ : HasFiniteBiproducts (P k n).Modules := Abelian.hasFiniteBiproducts
  let b := Pi.basisFun k (Fin (n + 2))
  obtain ⟨trH⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf_canonical
    (Fintype.card_fin (n + 2))
  let tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k :=
    (cohomologyIsoExt k (P k n) (n + 1) (ωP k n)).symm.trans trH
  intro t
  induction t with
  | zero =>
    intro M _
    obtain ⟨m, N, S, hm, hS, hK, hE, hM⟩ :=
      exists_epi_biproduct_twistingSheaf_neg_ge k n M 1
    have _ : S.X₁.IsCoherent := hK
    have _ : Subsingleton (Cohomology S.X₂ 0) := by
      rw [hE]
      have _ := subsingleton_cohomology_twistingSheaf_neg_of_le_n k n hm (Nat.zero_le n)
      exact subsingleton_cohomology_biproduct_const k (P k n) N _ 0
    have _ : Subsingleton (Cohomology S.X₁ 0) := by
      have _ : Mono S.f := hS.mono_f
      have hinj : Function.Injective (cohomologyMap S.f 0) :=
        TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyMap_injective S.f
      exact ⟨fun a b ↦ hinj (Subsingleton.elim _ _)⟩
    have _ : Subsingleton (Abelian.Ext S.X₁ (ωP k n) (n + 1)) := by
      have _ : Subsingleton (Abelian.Ext (𝟙_ (P k n).Modules) S.X₁ (n + 1 - (n + 1))) := by
        rw [Nat.sub_self]
        exact (cohomologyIsoExt k (P k n) 0 S.X₁).symm.toEquiv.subsingleton
      have _ : Subsingleton
          (Module.Dual k (Abelian.Ext (𝟙_ (P k n).Modules) S.X₁ (n + 1 - (n + 1)))) :=
        ⟨fun φ ψ ↦ LinearMap.ext fun x ↦ by
          rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      exact (yonedaSerreEquiv k n tr S.X₁ (n + 1) le_rfl).toEquiv.subsingleton
    have _ : Subsingleton (Abelian.Ext S.X₂ (ωP k n) (n + 2)) := by
      rw [hE]
      have _ := subsingleton_ext_twistingSheaf_canonical_of_pos k n (p := n + 2) hm (by omega)
      exact subsingleton_ext_biproduct_const (P k n) N _ (ωP k n) (n + 2)
    subst hM
    exact subsingleton_ext_succ_of_shortExact k (P k n) (ωP k n) hS (n + 1)
  | succ t ih =>
    intro M _
    obtain ⟨m, N, S, hm, hS, hK, hE, hM⟩ :=
      exists_epi_biproduct_twistingSheaf_neg_ge k n M 1
    have _ : S.X₁.IsCoherent := hK
    have _ : Subsingleton (Abelian.Ext S.X₁ (ωP k n) (n + 2 + t)) := ih S.X₁
    have _ : Subsingleton (Abelian.Ext S.X₂ (ωP k n) (n + 2 + (t + 1))) := by
      rw [hE]
      have _ := subsingleton_ext_twistingSheaf_canonical_of_pos k n
        (p := n + 2 + (t + 1)) hm (by omega)
      exact subsingleton_ext_biproduct_const (P k n) N _ (ωP k n) (n + 2 + (t + 1))
    subst hM
    exact subsingleton_ext_succ_of_shortExact k (P k n) (ωP k n) hS (n + 2 + t)

/-- **Cohomology-form projective Yoneda–Serre duality**: for every coherent sheaf `M` on
`ℙ^{n+1}_k` and every `q ≤ n + 1`, `Ext^q(M, ω_P) ≃ₗ[k] Dual k (H^{n+1-q}(ℙ^{n+1}_k, M))`. -/
theorem nonempty_ext_canonical_linearEquiv_dual_cohomology (M : (P k n).Modules) [M.IsCoherent]
    (q : ℕ) (hq : q ≤ n + 1) :
    Nonempty (Abelian.Ext M (ωP k n) q ≃ₗ[k] Module.Dual k (Cohomology M (n + 1 - q))) := by
  obtain ⟨trH⟩ :=
    (Pi.basisFun k (Fin (n + 2))).nonempty_linearEquiv_cohomology_top_twistingSheaf_canonical
      (Fintype.card_fin (n + 2))
  let tr : Abelian.Ext (𝟙_ (P k n).Modules) (ωP k n) (n + 1) ≃ₗ[k] k :=
    (cohomologyIsoExt k (P k n) (n + 1) (ωP k n)).symm.trans trH
  exact ⟨(yonedaSerreEquiv k n tr M q hq).trans
    (cohomologyIsoExt k (P k n) (n + 1 - q) M).dualMap⟩

private lemma serre_finiteness_of_eq {m₁ m₂ : ℕ} (h : m₁ = m₂) (q : ℕ)
    (M : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₂ → k))).Modules)
    [M.IsCoherent]
    (h1 : ∀ (N : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin m₁ → k))).Modules),
      [N.IsCoherent] → Module.Finite k (Cohomology N q)) :
    Module.Finite k (Cohomology M q) := by
  subst h
  exact h1 M

/-- **Dual cohomology-form projective Yoneda–Serre duality**: for every coherent sheaf `M` on
`ℙ^{n+1}_k` and every `q ≤ n + 1`, `H^{n+1-q}(ℙ^{n+1}_k, M) ≃ₗ[k] Dual k (Ext^q(M, ω_P))`. -/
theorem nonempty_cohomology_linearEquiv_dual_ext_canonical (M : (P k n).Modules) [M.IsCoherent]
    (q : ℕ) (hq : q ≤ n + 1) :
    Nonempty (Cohomology M (n + 1 - q) ≃ₗ[k] Module.Dual k (Abelian.Ext M (ωP k n) q)) := by
  obtain ⟨e⟩ := nonempty_ext_canonical_linearEquiv_dual_cohomology k n M q hq
  have _ : FiniteDimensional k (Cohomology M (n + 1 - q)) :=
    serre_finiteness_of_eq k (Nat.add_assoc n 1 1) (n + 1 - q) M
      (fun N _ ↦ serre_finiteness_projectiveSpace (R := k) n (n + 1 - q) N)
  exact ⟨(Module.evalEquiv k (Cohomology M (n + 1 - q))).trans e.dualMap⟩

end ProjectiveYonedaSerre

end AlgebraicGeometry

end
