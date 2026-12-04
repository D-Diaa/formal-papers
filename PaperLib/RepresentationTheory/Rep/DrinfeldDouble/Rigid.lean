/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import PaperLib.RepresentationTheory.Rep.DrinfeldDouble.Defs
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.CategoryTheory.Action.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Contraction

/-!
# Rigid monoidal structure on representations of the Drinfeld double

This file constructs the explicit right and left duals on `FDRep.DrinfeldDoubleRep k G`, equipping
it with a `CategoryTheory.RigidCategory` instance whose underlying representations, evaluations,
and coevaluations coincide with those of `FDRep k G`.

## Main definitions

* `FDRep.DrinfeldDoubleRep.rightDualEquivDual`: linear equivalence identifying `(Vᘁ : FDRep k G)`
  with `Module.Dual k V`.
* `FDRep.DrinfeldDoubleRep.dualObj`: the right dual object `Vᘁ` with degree-$g$ projection
  `(V.proj g⁻¹).dualMap`.
* `FDRep.DrinfeldDoubleRep.instRigidCategory`: rigid monoidal structure on `DrinfeldDoubleRep k G`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u v

namespace FDRep

namespace DrinfeldDoubleRep

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- Canonical linear equivalence identifying the underlying vector space of `Vᘁ : FDRep k G` with
`Module.Dual k V`. -/
noncomputable def rightDualEquivDual (V : FDRep k G) :
    ((Vᘁ : FDRep k G) : Type u) ≃ₗ[k] Module.Dual k V :=
  LinearEquiv.refl k (Module.Dual k V)

/-- Evaluation on `Vᘁ ⊗ V` in `FDRep k G` applies the linear functional to the vector. -/
theorem fdrep_evaluation_tmul (V : FDRep k G) (ψ : (Vᘁ : FDRep k G)) (w : V) :
    (ε_ V Vᘁ).hom.hom.hom (ψ ⊗ₜ[k] w) = rightDualEquivDual V ψ w := by
  have h1 : (ε_ V Vᘁ).hom = ε_ V.V V.Vᘁ := Action.evaluation_hom V
  have h2 : (ε_ V Vᘁ).hom.hom.hom (ψ ⊗ₜ[k] w) = (ε_ V.V V.Vᘁ).hom.hom (ψ ⊗ₜ[k] w) := by
    rw [h1]; rfl
  rw [h2, FGModuleCat.evaluation_hom_hom]
  exact contractLeft_apply (rightDualEquivDual V ψ) w

/-- Action of `g : G` on the right dual `Vᘁ` in `FDRep k G` is the dual map of `V.ρ g⁻¹`. -/
theorem fdrep_rightDual_ρ_apply (V : FDRep k G) (g : G) (φ : (Vᘁ : FDRep k G)) (v : V) :
    rightDualEquivDual V ((Vᘁ : FDRep k G).ρ g φ) v =
      rightDualEquivDual V φ (V.ρ g⁻¹ v) := by
  have h := congrArg (fun f : (Vᘁ : FDRep k G).V ⟶ (Vᘁ : FDRep k G).V ↦
      rightDualEquivDual V (f.hom.hom φ) v)
    (Action.rightDual_ρ (X := V) g)
  refine h.trans ?_
  let f : V.V ⟶ V.V := (Action.ρ V g⁻¹).asHom
  have hcomp := congrArg (fun m : (V.Vᘁ ⊗ V.V : FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat k) ↦
      m.hom.hom (φ ⊗ₜ[k] v))
    (rightAdjointMate_comp_evaluation f)
  change (ε_ V.V V.Vᘁ).hom.hom (((fᘁ : V.Vᘁ ⟶ V.Vᘁ).hom.hom φ) ⊗ₜ[k] v) =
    (ε_ V.V V.Vᘁ).hom.hom (φ ⊗ₜ[k] f.hom.hom v) at hcomp
  rw [FGModuleCat.evaluation_hom_hom] at hcomp
  exact hcomp

variable [Fintype G]

/-- The explicit right dual object `Vᘁ` in `DrinfeldDoubleRep k G`, with underlying representation
`V.repᘁ` and degree-$g$ projection transported from `(V.proj g⁻¹).dualMap`. -/
noncomputable def dualObj (V : DrinfeldDoubleRep k G) : DrinfeldDoubleRep k G where
  rep := V.repᘁ
  proj g :=
    (rightDualEquivDual V.rep).symm.toLinearMap ∘ₗ (V.proj g⁻¹).dualMap ∘ₗ
      (rightDualEquivDual V.rep).toLinearMap
  proj_comp_self g := LinearMap.ext fun φ ↦ (rightDualEquivDual V.rep).injective <|
    LinearMap.ext fun v ↦ by
      change rightDualEquivDual V.rep φ (V.proj g⁻¹ (V.proj g⁻¹ v)) =
        rightDualEquivDual V.rep φ (V.proj g⁻¹ v)
      rw [V.proj_proj_apply]
  proj_comp_of_ne g h hgh := LinearMap.ext fun φ ↦ (rightDualEquivDual V.rep).injective <|
    LinearMap.ext fun v ↦ by
      change rightDualEquivDual V.rep φ (V.proj h⁻¹ (V.proj g⁻¹ v)) = 0
      have hne : h⁻¹ ≠ g⁻¹ := fun heq ↦ hgh (inv_injective heq).symm
      rw [V.proj_proj_apply_of_ne hne, map_zero]
  sum_proj := LinearMap.ext fun φ ↦ (rightDualEquivDual V.rep).injective <|
    LinearMap.ext fun v ↦ by
      rw [LinearMap.sum_apply, LinearMap.id_apply, map_sum, LinearMap.sum_apply]
      change ∑ g : G, rightDualEquivDual V.rep φ (V.proj g⁻¹ v) = rightDualEquivDual V.rep φ v
      rw [← map_sum]
      congr 1
      exact (Equiv.sum_comp (Equiv.inv G) (fun g ↦ V.proj g v)).trans (V.sum_proj_apply v)
  proj_conj x h := LinearMap.ext fun φ ↦ (rightDualEquivDual V.rep).injective <|
    LinearMap.ext fun v ↦ by
      change rightDualEquivDual V.rep
          (V.repᘁ.ρ x ((rightDualEquivDual V.rep).symm
            ((V.proj h⁻¹).dualMap (rightDualEquivDual V.rep φ)))) v =
        ((V.proj (x * h * x⁻¹)⁻¹).dualMap (rightDualEquivDual V.rep (V.repᘁ.ρ x φ))) v
      rw [fdrep_rightDual_ρ_apply, LinearEquiv.apply_symm_apply, LinearMap.dualMap_apply,
        LinearMap.dualMap_apply, fdrep_rightDual_ρ_apply]
      have hinv : (x * h * x⁻¹)⁻¹ = x * h⁻¹ * x⁻¹ := by group
      rw [hinv, V.ρ_proj_apply]
      have hmul : x⁻¹ * (x * h⁻¹ * x⁻¹) * x⁻¹⁻¹ = h⁻¹ := by group
      rw [hmul]

/-- Evaluation morphism `dualObj V ⊗ V ⟶ 𝟙_` in `DrinfeldDoubleRep k G`. -/
noncomputable def dualEvaluation (V : DrinfeldDoubleRep k G) :
    dualObj V ⊗ V ⟶ 𝟙_ (DrinfeldDoubleRep k G) where
  f := ε_ V.rep V.repᘁ
  comm_proj g := TensorProduct.ext' (R := k) (M := (dualObj V).rep) (N := V.rep) fun φ v ↦ by
    classical
    let evL : (↑(dualObj V).rep.V ⊗[k] ↑V.rep.V) →ₗ[k] k := (ε_ V.rep V.repᘁ).hom.hom.hom
    have hev : ∀ (ψ : dualObj V) (w : V), evL (ψ ⊗ₜ[k] w) = rightDualEquivDual V.rep ψ w :=
      fun ψ w ↦ fdrep_evaluation_tmul V.rep ψ w
    change evL ((dualObj V ⊗ V : DrinfeldDoubleRep k G).proj g (φ ⊗ₜ[k] v)) =
      (𝟙_ (DrinfeldDoubleRep k G)).proj g (evL (φ ⊗ₜ[k] v))
    rw [tensor_proj_tmul (dualObj V) V g φ v, map_sum, hev, tensorUnit_proj_apply]
    have hterm : ∀ a : G,
        evL (((dualObj V).proj a φ) ⊗ₜ[k] V.proj (a⁻¹ * g) v) =
          rightDualEquivDual V.rep φ (V.proj a⁻¹ (V.proj (a⁻¹ * g) v)) := fun a ↦ by
      rw [hev]; rfl
    simp_rw [hterm]
    split_ifs with hg
    · subst hg
      simp_rw [mul_one, V.proj_proj_apply, ← map_sum]
      congr 1
      exact (Equiv.sum_comp (Equiv.inv G) (fun a ↦ V.proj a v)).trans (V.sum_proj_apply v)
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : a⁻¹ ≠ a⁻¹ * g := fun heq ↦ hg (by
        have := congrArg (a * ·) heq
        simpa [mul_assoc] using this.symm)
      rw [V.proj_proj_apply_of_ne hne, map_zero]

/-- Coevaluation morphism `𝟙_ ⟶ V ⊗ dualObj V` in `DrinfeldDoubleRep k G`. -/
noncomputable def dualCoevaluation (V : DrinfeldDoubleRep k G) :
    𝟙_ (DrinfeldDoubleRep k G) ⟶ V ⊗ dualObj V where
  f := η_ V.rep V.repᘁ
  comm_proj g := LinearMap.ext fun (c : k) ↦ by
    classical
    let coevL : k →ₗ[k] (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V) := (η_ V.rep V.repᘁ).hom.hom.hom
    let projG : (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V) →ₗ[k] (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V) :=
      (V ⊗ dualObj V : DrinfeldDoubleRep k G).proj g
    change coevL ((𝟙_ (DrinfeldDoubleRep k G)).proj g c) = projG (coevL c)
    have hunit_proj : (𝟙_ (DrinfeldDoubleRep k G)).proj g c = if g = 1 then c else 0 :=
      tensorUnit_proj_apply g c
    rw [hunit_proj]
    let eR : (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V) ≃ₗ[k] (↑V.rep.V ⊗[k] Module.Dual k V) :=
      TensorProduct.congr (LinearEquiv.refl k V) (rightDualEquivDual V.rep)
    let Φ : (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V) ≃ₗ[k] (V →ₗ[k] V) :=
      eR.trans ((TensorProduct.comm k V (Module.Dual k V)).trans (dualTensorHomEquiv k V V))
    have hΦ_tmul : ∀ (x : V) (ψ : dualObj V) (w : V),
        Φ (x ⊗ₜ[k] ψ) w = rightDualEquivDual V.rep ψ w • x := fun _ _ _ ↦ rfl
    let bdual : Module.Basis.ofVectorSpaceIndex k V → (dualObj V) :=
      fun i ↦ (rightDualEquivDual V.rep).symm ((Module.Basis.ofVectorSpace k V).coord i)
    let coevVec : (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V) :=
      ∑ i : Module.Basis.ofVectorSpaceIndex k V,
        (Module.Basis.ofVectorSpace k V i) ⊗ₜ[k] (bdual i)
    have hcoev : ∀ x : k, coevL x = x • coevVec := fun x ↦ by
      have h1 : (η_ V.rep V.repᘁ).hom = η_ V.rep.V V.rep.Vᘁ := Action.coevaluation_hom V.rep
      have h2 : coevL x = eR.symm (coevaluation k V x) := by
        change (η_ V.rep V.repᘁ).hom.hom.hom x = _
        have h3 : (η_ V.rep V.repᘁ).hom.hom.hom x = (η_ V.rep.V V.rep.Vᘁ).hom.hom x := by
          rw [h1]; rfl
        rw [h3, FGModuleCat.coevaluation_hom_hom]
        apply eR.injective
        rw [LinearEquiv.apply_symm_apply]
        change (TensorProduct.congr (LinearEquiv.refl k V) (LinearEquiv.refl k (Module.Dual k V)))
          (coevaluation k V x) = coevaluation k V x
        simp
      rw [h2]
      have hx : x = x • (1 : k) := ((smul_eq_mul x 1).trans (mul_one x)).symm
      conv_lhs => rw [hx]
      rw [map_smul, map_smul, coevaluation_apply_one, map_sum]
      rfl
    apply Φ.injective
    apply LinearMap.ext
    intro w
    have hsum : ∀ h : G,
        Φ (((V ⊗ dualObj V : DrinfeldDoubleRep k G).proj h :
            (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V) →ₗ[k] (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V))
          coevVec) w = if h = 1 then w else 0 := fun h ↦ by
      let projH : (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V) →ₗ[k]
          (↑V.rep.V ⊗[k] ↑(dualObj V).rep.V) := (V ⊗ dualObj V : DrinfeldDoubleRep k G).proj h
      change Φ (projH coevVec) w = if h = 1 then w else 0
      dsimp only [coevVec]
      rw [map_sum, map_sum, LinearMap.sum_apply]
      have hterm : ∀ i : Module.Basis.ofVectorSpaceIndex k V,
          Φ (projH (Module.Basis.ofVectorSpace k V i ⊗ₜ[k] bdual i)) w =
            ∑ a : G, ((Module.Basis.ofVectorSpace k V).coord i (V.proj (a⁻¹ * h)⁻¹ w)) •
              V.proj a (Module.Basis.ofVectorSpace k V i) := fun i ↦ by
        have hp : projH (Module.Basis.ofVectorSpace k V i ⊗ₜ[k] bdual i) =
            ∑ a : G, V.proj a (Module.Basis.ofVectorSpace k V i) ⊗ₜ[k]
              (dualObj V).proj (a⁻¹ * h) (bdual i) :=
          tensor_proj_tmul V (dualObj V) h (Module.Basis.ofVectorSpace k V i) (bdual i)
        rw [hp, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hΦ_tmul]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ a : G,
          ∑ i : Module.Basis.ofVectorSpaceIndex k V,
            ((Module.Basis.ofVectorSpace k V).coord i (V.proj (a⁻¹ * h)⁻¹ w)) •
              V.proj a (Module.Basis.ofVectorSpace k V i) =
            V.proj a (V.proj (a⁻¹ * h)⁻¹ w) := fun a ↦ by
        simp_rw [← map_smul, ← map_sum]
        congr 1
        exact (Module.Basis.ofVectorSpace k V).sum_repr (V.proj (a⁻¹ * h)⁻¹ w)
      simp_rw [hinner]
      split_ifs with hh
      · subst hh
        simp_rw [mul_one, inv_inv, V.proj_proj_apply]
        exact V.sum_proj_apply w
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : a ≠ (a⁻¹ * h)⁻¹ := fun heq ↦ hh (by
          have h1 : a⁻¹ = a⁻¹ * h := by simpa using congrArg Inv.inv heq
          have h2 := congrArg (a * ·) h1
          simpa [mul_assoc] using h2.symm)
        exact V.proj_proj_apply_of_ne hne w
    split_ifs with hg
    · subst hg
      rw [hcoev c, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
      have h1 : Φ (projG coevVec) w = w := (hsum 1).trans (by simp)
      change c • (Φ coevVec) w = c • (Φ (projG coevVec)) w
      rw [h1]
      congr 1
      dsimp only [coevVec]
      rw [map_sum, LinearMap.sum_apply]
      simp_rw [hΦ_tmul]
      exact (Module.Basis.ofVectorSpace k V).sum_repr w
    · rw [map_zero, map_zero, hcoev c, map_smul, map_smul, LinearMap.smul_apply]
      have hg' : Φ (projG coevVec) w = 0 := (hsum g).trans (by simp [hg])
      change (0 : V) = c • (Φ (projG coevVec)) w
      rw [hg', smul_zero]

/-- Exact right-dual pairing `(V, dualObj V)` in `DrinfeldDoubleRep k G`. -/
@[instance_reducible]
noncomputable def exactPairing (V : DrinfeldDoubleRep k G) :
    ExactPairing V (dualObj V) where
  coevaluation' := dualCoevaluation V
  evaluation' := dualEvaluation V
  coevaluation_evaluation' := hom_ext (ExactPairing.coevaluation_evaluation V.rep V.repᘁ)
  evaluation_coevaluation' := hom_ext (ExactPairing.evaluation_coevaluation V.rep V.repᘁ)

/-- Explicit right-dual instance for `DrinfeldDoubleRep k G`. -/
noncomputable instance instHasRightDual (V : DrinfeldDoubleRep k G) : HasRightDual V where
  rightDual := dualObj V
  exact := exactPairing V

/-- `DrinfeldDoubleRep k G` is a right rigid monoidal category. -/
noncomputable instance instRightRigidCategory : RightRigidCategory (DrinfeldDoubleRep k G) where

/-- `DrinfeldDoubleRep k G` is a left rigid monoidal category (via the braiding and right duals). -/
noncomputable instance instLeftRigidCategory : LeftRigidCategory (DrinfeldDoubleRep k G) where
  leftDual _ := BraidedCategory.hasLeftDualOfHasRightDual

/-- `DrinfeldDoubleRep k G` is a rigid monoidal category. -/
noncomputable instance instRigidCategory : RigidCategory (DrinfeldDoubleRep k G) where

@[simp]
theorem rightDual_rep (V : DrinfeldDoubleRep k G) : (Vᘁ).rep = V.repᘁ := rfl

theorem rightDual_proj_apply (V : DrinfeldDoubleRep k G) (g : G) (φ : (Vᘁ : DrinfeldDoubleRep k G))
    (v : V) :
    rightDualEquivDual V.rep ((Vᘁ).proj g φ) v =
      rightDualEquivDual V.rep φ (V.proj g⁻¹ v) := rfl

@[simp]
theorem evaluation_f (V : DrinfeldDoubleRep k G) :
    (ε_ V Vᘁ).f = ε_ V.rep V.repᘁ := rfl

@[simp]
theorem coevaluation_f (V : DrinfeldDoubleRep k G) :
    (η_ V Vᘁ).f = η_ V.rep V.repᘁ := rfl

theorem evaluation_tmul (V : DrinfeldDoubleRep k G) (φ : (Vᘁ : DrinfeldDoubleRep k G)) (v : V) :
    ((ε_ V Vᘁ).f : V.repᘁ ⊗ V.rep ⟶ 𝟙_ (FDRep k G)).hom.hom.hom (φ ⊗ₜ[k] v) =
      rightDualEquivDual V.rep φ v := by
  rw [evaluation_f]
  exact fdrep_evaluation_tmul V.rep φ v

end DrinfeldDoubleRep

end FDRep
