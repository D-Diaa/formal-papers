/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenBraiding
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

/-!
# Balanced Twist, Partial Trace, and Ribbon Subcategory of $U_q(\mathfrak{so}_{2r})$-Modules

Equips `SoEvenMod r hr t ht` with the balanced structure `TauCeti.balancedOfBraidedPivotal`,
computes the explicit action of the braiding, Drinfeld isomorphism, ribbon twist, and right
partial trace of the double braiding on highest-weight vectors, and constructs the full
spherical ribbon subcategory `RibbonSoEvenMod r hr t ht` of objects whose twist commutes with
right duality (`θ_{X^*} = (θ_X)^*`).

## Main declarations

- `SoEvenMod.instBalancedCategory`: balanced structure `θ_X = φ_X ≫ u_X⁻¹` on `SoEvenMod`.
- `SoEvenMod.twist_hom_apply_hw`: highest-weight twist eigenvalue
  $\zeta^{\langle w, w + 4\rho \rangle_4}$, matching `soEvenTwist` at $t = 1/(k + 2r - 2)$.
- `SoEvenMod.rightPartialTrace` and `SoEvenMod.wtProj_rightPartialTrace_doubleBraiding_hw`:
  categorical right partial trace and its explicit character eigenvalue on highest-weight vectors.
- `SoEvenMod.isRibbonObj` and `RibbonSoEvenMod`: full `ℂ`-linear monoidal, braided, rigid,
  pivotal, balanced, ribbon, and spherical subcategory closed under unit, tensor products, duals,
  retracts, zero object, and finite biproducts.
-/

@[expose] public section

open scoped TensorProduct ZeroObject
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing

namespace CategoryTheory

namespace SoEvenMod

variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

private abbrev asDual {X : SoEvenMod r hr t ht} (φ : Xᘁ.carrier) : Module.Dual ℂ X.carrier := φ

/-! ### Balanced Structure on `SoEvenMod` -/

/-- Balanced structure on `SoEvenMod r hr t ht` induced by the braiding and pivotal structure. -/
noncomputable instance instBalancedCategory :
    TauCeti.BalancedCategory (SoEvenMod r hr t ht) :=
  TauCeti.balancedOfBraidedPivotal (SoEvenMod r hr t ht)

lemma twist_hom_app_eq (X : SoEvenMod r hr t ht) :
    TauCeti.BalancedCategory.twist.hom.app X =
      (TauCeti.pivotalIsoApp X).hom ≫ (TauCeti.drinfeldIso X).inv :=
  TauCeti.balancedOfBraidedPivotal_twist_hom_app X

lemma twist_hom_comp_drinfeldIso_hom (X : SoEvenMod r hr t ht) :
    TauCeti.BalancedCategory.twist.hom.app X ≫ (TauCeti.drinfeldIso X).hom =
      (TauCeti.pivotalIsoApp X).hom := by
  rw [twist_hom_app_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### Highest-Weight Action of Quasi-$R$-Matrix, Braiding, Drinfeld Iso, and Twist -/

lemma wordOp_opE_eq_zero_of_hw {X : SoEvenMod r hr t ht} {x : X.carrier}
    (hE : ∀ i : Fin r, X.opE i x = 0) {u : List (Fin r)} (hu : u ≠ []) :
    wordOp X.opE u x = 0 := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons i xs ih =>
    rw [wordOp_cons, LinearMap.comp_apply]
    cases xs with
    | nil => simpa using hE i
    | cons j ys => rw [ih (List.cons_ne_nil j ys), map_zero]

lemma wordEval_opE_eq_zero_of_ne_zero_hw {X : SoEvenMod r hr t ht} {x : X.carrier}
    (hE : ∀ i : Fin r, X.opE i x = 0) {ν : Fin r → ℕ} (hν : ν ≠ 0) (f : Word r ν → ℂ) :
    wordEval X.opE f x = 0 := by
  rw [wordEval_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hu : u.1 ≠ [] := fun hnil ↦ hν (by rw [← u.2, hnil, wordDeg_nil])
  rw [LinearMap.smul_apply, wordOp_opE_eq_zero_of_hw hE hu, smul_zero]

lemma thetaTerm_apply_hw_left {X Y : SoEvenMod r hr t ht} {x : X.carrier}
    (hE : ∀ i : Fin r, X.opE i x = 0) {ν : Fin r → ℕ} (hν : ν ≠ 0) (y : Y.carrier) :
    thetaTerm X Y ν (x ⊗ₜ[ℂ] y) = 0 := by
  rw [thetaTerm_def, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [TensorProduct.map_tmul, wordEval_opE_eq_zero_of_ne_zero_hw hE hν, TensorProduct.zero_tmul]

lemma thetaMap_apply_hw_left {X Y : SoEvenMod r hr t ht} {x : X.carrier}
    (hE : ∀ i : Fin r, X.opE i x = 0) (y : Y.carrier) :
    thetaMap X Y (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y := by
  rw [thetaMap_eq_sum_of_ge X Y (le_refl _), LinearMap.sum_apply,
    Finset.sum_eq_single (0 : Fin r → ℕ)]
  · rw [thetaTerm_zero, LinearMap.id_apply]
  · intro ν _ hν; exact thetaTerm_apply_hw_left hE hν y
  · intro h; exact (h (zero_mem_degBox r _)).elim

lemma braiding_apply_hw_left {X Y : SoEvenMod r hr t ht} {w₁ w₂ : SoEvenWt r}
    {x : X.carrier} {y : Y.carrier} (hx : X.wtProj w₁ x = x)
    (hE : ∀ i : Fin r, X.opE i x = 0) (hy : Y.wtProj w₂ y = y) :
    (β_ X Y).hom.toLinearMap (x ⊗ₜ[ℂ] y) =
      qZeta t ^ soEvenInner4 w₁.1 w₂.1 • (y ⊗ₜ[ℂ] x) := by
  change ((TensorProduct.comm ℂ X.carrier Y.carrier).toLinearMap ∘ₗ
      thetaMap X Y ∘ₗ piMap X Y) (x ⊗ₜ[ℂ] y) = _
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    piMap_apply_wt X Y hx hy, map_smul, map_smul, thetaMap_apply_hw_left hE y,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]

private lemma dual_apply_eq_zero_of_wt_ne {X : SoEvenMod r hr t ht} {w u : SoEvenWt r}
    {x : X.carrier} {φ : (Xᘁ : SoEvenMod r hr t ht).carrier}
    (hx : X.wtProj w x = x) (hφ : (Xᘁ : SoEvenMod r hr t ht).wtProj u φ = φ) (hne : u ≠ -w) :
    asDual φ x = 0 := by
  have h1 : asDual φ x = asDual ((Xᘁ : SoEvenMod r hr t ht).wtProj u φ) (X.wtProj w x) := by
    rw [hφ, hx]
  have h2 : asDual ((Xᘁ : SoEvenMod r hr t ht).wtProj u φ) (X.wtProj w x) =
      asDual φ ((X.wtProj (-u) ∘ₗ X.wtProj w) x) := rfl
  have hne' : -u ≠ w := fun h ↦ hne (by rw [← h, neg_neg])
  rw [h1, h2, X.wtProj_orth (-u) w hne', LinearMap.zero_apply, map_zero]

/-- On a highest-weight vector of weight `w`, the Drinfeld isomorphism acts as
$\zeta^{-\langle w, w \rangle_4} \cdot \mathrm{eval}$. -/
theorem drinfeldIso_hom_apply_hw {X : SoEvenMod r hr t ht} {w : SoEvenWt r} {x : X.carrier}
    (hx : X.wtProj w x = x) (hE : ∀ i : Fin r, X.opE i x = 0) :
    (TauCeti.drinfeldIso X).hom.toLinearMap x =
      (qZeta t ^ (-soEvenInner4 w.1 w.1) • (Module.evalEquiv ℂ X.carrier x) :
        ((Xᘁ : SoEvenMod r hr t ht)ᘁ : SoEvenMod r hr t ht).carrier) := by
  let d : Module.Dual ℂ (Xᘁ : SoEvenMod r hr t ht).carrier :=
    (TauCeti.drinfeldIso X).hom.toLinearMap x
  let ev : Module.Dual ℂ (Xᘁ : SoEvenMod r hr t ht).carrier :=
    qZeta t ^ (-soEvenInner4 w.1 w.1) • (Module.evalEquiv ℂ X.carrier x)
  change d = ev
  apply LinearMap.ext; intro φ
  let φ' : (Xᘁ : SoEvenMod r hr t ht).carrier := φ
  have hdeq : φ' = ∑ u ∈ (Xᘁ : SoEvenMod r hr t ht).wtSupp,
      (Xᘁ : SoEvenMod r hr t ht).wtProj u φ' := (sum_wtProj_apply Xᘁ φ').symm
  have hwt : ∀ u : SoEvenWt r, ∀ ψ : (Xᘁ : SoEvenMod r hr t ht).carrier,
      (Xᘁ : SoEvenMod r hr t ht).wtProj u ψ = ψ →
      d ψ = ev ψ := by
    intro u ψ hψ
    have hev := congrArg
      (fun g : X ⊗ Xᘁ ⟶ 𝟙_ (SoEvenMod r hr t ht) ↦ g.toLinearMap (x ⊗ₜ[ℂ] ψ))
      (TauCeti.drinfeldIso_hom_comp_evaluation X)
    simp only [comp_toLinearMap, whiskerRight_toLinearMap, evaluation_toLinearMap] at hev
    change contractLeft ℂ (Xᘁ : SoEvenMod r hr t ht).carrier
        (TensorProduct.map ((TauCeti.drinfeldIso X).hom.toLinearMap :
            X.carrier →ₗ[ℂ] Module.Dual ℂ (Xᘁ : SoEvenMod r hr t ht).carrier)
          (LinearMap.id : (Xᘁ : SoEvenMod r hr t ht).carrier →ₗ[ℂ] _) (x ⊗ₜ[ℂ] ψ)) =
      contractLeft ℂ X.carrier ((β_ X Xᘁ).hom.toLinearMap (x ⊗ₜ[ℂ] ψ)) at hev
    rw [TensorProduct.map_tmul, LinearMap.id_apply] at hev
    change contractLeft ℂ (Xᘁ : SoEvenMod r hr t ht).carrier (d ⊗ₜ[ℂ] ψ) =
      contractLeft ℂ X.carrier ((β_ X Xᘁ).hom.toLinearMap (x ⊗ₜ[ℂ] ψ)) at hev
    rw [contractLeft_apply, braiding_apply_hw_left hx hE hψ] at hev
    change d ψ = contractLeft ℂ X.carrier
      (qZeta t ^ soEvenInner4 w.1 u.1 • (asDual ψ ⊗ₜ[ℂ] x)) at hev
    rw [map_smul, contractLeft_apply, smul_eq_mul] at hev
    change d ψ = (qZeta t ^ (-soEvenInner4 w.1 w.1) • (Module.evalEquiv ℂ X.carrier x)) (asDual ψ)
    rw [hev, LinearMap.smul_apply, smul_eq_mul, Module.evalEquiv_apply, Module.Dual.eval_apply]
    by_cases hu : u = -w
    · subst hu
      rw [AddSubgroup.coe_neg, soEvenInner4_neg_right]
    · have h0 : asDual ψ x = 0 := dual_apply_eq_zero_of_wt_ne hx hψ hu
      change qZeta t ^ soEvenInner4 w.1 u.1 * asDual ψ x =
        qZeta t ^ (-soEvenInner4 w.1 w.1) * asDual ψ x
      simp [h0]
  change d φ' = ev φ'
  rw [hdeq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun u _ ↦
    hwt u ((Xᘁ : SoEvenMod r hr t ht).wtProj u φ') (wtProj_eq_self_of_wtProj Xᘁ u φ')

/-- On a highest-weight vector of weight `w`, the balanced twist acts by the Kac--Peterson
Casimir scalar $\zeta^{\langle w, w + 4\rho \rangle_4}$. -/
theorem twist_hom_apply_hw {X : SoEvenMod r hr t ht} {w : SoEvenWt r} {x : X.carrier}
    (hx : X.wtProj w x = x) (hE : ∀ i : Fin r, X.opE i x = 0) :
    (TauCeti.BalancedCategory.twist.hom.app X).toLinearMap x =
      qZeta t ^ soEvenInner4 w.1 (w + soEvenFourRho r).1 • x := by
  let θ : X ⟶ X := TauCeti.BalancedCategory.twist.hom.app X
  let y : X.carrier := θ.toLinearMap x
  have hy_wt : X.wtProj w y = y := by
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (θ.map_wtProj w)
    simpa only [LinearMap.comp_apply, hx, y] using h.symm
  have hy_E : ∀ i : Fin r, X.opE i y = 0 := fun i ↦ by
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x) (θ.map_opE i)
    simpa only [LinearMap.comp_apply, hE i, map_zero, y] using h.symm
  have hcomp := congrArg
    (fun g : X ⟶ ((Xᘁ : SoEvenMod r hr t ht)ᘁ : SoEvenMod r hr t ht) ↦ g.toLinearMap x)
    (twist_hom_comp_drinfeldIso_hom X)
  simp only [comp_toLinearMap, LinearMap.comp_apply, pivotalIsoApp_eq,
    pivotalIsoApp_hom_toLinearMap] at hcomp
  have hcomp' : (TauCeti.drinfeldIso X).hom.toLinearMap y =
      (Module.evalEquiv ℂ X.carrier (X.opK2Rho x) :
        ((Xᘁ : SoEvenMod r hr t ht)ᘁ : SoEvenMod r hr t ht).carrier) := hcomp
  rw [drinfeldIso_hom_apply_hw hy_wt hy_E, opK2Rho_def, wtDiag_apply_of_wtProj X _ hx] at hcomp'
  change qZeta t ^ (-soEvenInner4 w.1 w.1) • (Module.evalEquiv ℂ X.carrier y) =
    Module.evalEquiv ℂ X.carrier (qZeta t ^ soEvenInner4 w.1 (soEvenFourRho r).1 • x) at hcomp'
  rw [map_smul] at hcomp'
  have hscaled := congrArg (qZeta t ^ soEvenInner4 w.1 w.1 • ·) hcomp'
  rw [smul_smul, ← zpow_add₀ (qZeta_ne_zero t), add_neg_cancel, zpow_zero, one_smul,
    smul_smul, ← zpow_add₀ (qZeta_ne_zero t), ← soEvenInner4_add_right,
    ← AddSubgroup.coe_add, ← map_smul] at hscaled
  exact (Module.evalEquiv ℂ X.carrier).injective hscaled

/-- At $t = 1/(k + 2r - 2)$, the highest-weight twist eigenvalue equals `soEvenTwist r k w`. -/
theorem qZeta_twist_eq_soEvenTwist (r k : ℕ) (w : soEvenAlcove r k) :
    qZeta (1 / ((k : ℝ) + 2 * (r : ℝ) - 2)) ^
        soEvenInner4 w.1 (soEvenAlcoveToWt w + soEvenFourRho r).1 =
      soEvenTwist r k w := by
  rw [qZeta_zpow_eq_exp, soEvenTwist_def]
  congr 1
  have hsum : (soEvenInner4 w.1 (soEvenAlcoveToWt w + soEvenFourRho r).1 : ℂ) =
      ∑ a : Fin r, (w.1 a : ℂ) * ((w.1 a : ℂ) + 4 * ((r : ℂ) - 1 - (a.1 : ℂ))) := by
    change ((∑ a : Fin r, w.1 a * (w.1 a + 4 * ((r : ℤ) - 1 - (a.1 : ℤ))) : ℤ) : ℂ) = _
    push_cast
    rfl
  rw [hsum]
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-! ### Weight-Space Trace and Right Partial Trace -/

lemma trace_wtProj (X : SoEvenMod r hr t ht) (w : SoEvenWt r) :
    LinearMap.trace ℂ X.carrier (X.wtProj w) =
      (Module.finrank ℂ (LinearMap.range (X.wtProj w)) : ℂ) := by
  have h1 : (LinearMap.range (X.wtProj w)).subtype ∘ₗ (X.wtProj w).rangeRestrict =
      X.wtProj w := rfl
  have h2 : (X.wtProj w).rangeRestrict ∘ₗ (LinearMap.range (X.wtProj w)).subtype =
      LinearMap.id := by
    ext ⟨_, x, rfl⟩
    exact congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f x) (X.wtProj_idem w)
  conv_lhs => rw [← h1]
  rw [LinearMap.trace_comp_comm', h2, LinearMap.trace_id]

lemma trace_wtDiag (X : SoEvenMod r hr t ht) (f : SoEvenWt r → ℂ) :
    LinearMap.trace ℂ X.carrier (X.wtDiag f) =
      ∑ w ∈ X.wtSupp, f w * (Module.finrank ℂ (LinearMap.range (X.wtProj w)) : ℂ) := by
  rw [wtDiag_def, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, trace_wtProj, smul_eq_mul]

/-- Right quantum dimension expressed as a weighted sum of weight-space dimensions. -/
theorem rightDim_eq_sum_finrank (X : SoEvenMod r hr t ht) :
    unitScalar (TauCeti.rightDim X) =
      ∑ w ∈ X.wtSupp, qZeta t ^ soEvenInner4 w.1 (soEvenFourRho r).1 *
        (Module.finrank ℂ (LinearMap.range (X.wtProj w)) : ℂ) := by
  rw [rightDim_apply_one, opK2Rho_def, trace_wtDiag]

/-- Categorical right partial trace `ptr_Y(f) : X ⟶ X` of an endomorphism `f : X ⊗ Y ⟶ X ⊗ Y`. -/
noncomputable def rightPartialTrace {X Y : SoEvenMod r hr t ht} (f : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ f ▷ Yᘁ ≫ (α_ X Y Yᘁ).hom ≫
    X ◁ ((TauCeti.pivotalIsoApp Y).hom ▷ Yᘁ ≫ ε_ Yᘁ Yᘁᘁ) ≫ (ρ_ X).hom

private lemma rightPartialTrace_apply {X Y : SoEvenMod r hr t ht} (f : X ⊗ Y ⟶ X ⊗ Y)
    (x : X.carrier) :
    (rightPartialTrace f).toLinearMap x =
      let bY := Module.Basis.ofVectorSpace ℂ Y.carrier
      ∑ j : Module.Basis.ofVectorSpaceIndex ℂ Y.carrier,
        TensorProduct.rid ℂ X.carrier
          (TensorProduct.map LinearMap.id (bY.coord j ∘ₗ Y.opK2Rho)
            (f.toLinearMap (x ⊗ₜ[ℂ] bY j))) := by
  classical
  let bY := Module.Basis.ofVectorSpace ℂ Y.carrier
  let f' : (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) := f.toLinearMap
  have hcontract : ∀ (z : X.carrier ⊗[ℂ] Y.carrier) (ψ : Module.Dual ℂ Y.carrier),
      (TensorProduct.rid ℂ X.carrier)
        (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
          (contractLeft ℂ (Module.Dual ℂ Y.carrier) ∘ₗ
            TensorProduct.map ((Module.evalEquiv ℂ Y.carrier).toLinearMap ∘ₗ Y.opK2Rho)
              (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _))
          ((TensorProduct.assoc ℂ X.carrier Y.carrier (Module.Dual ℂ Y.carrier))
            (z ⊗ₜ[ℂ] ψ))) =
      TensorProduct.rid ℂ X.carrier
        (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) (ψ ∘ₗ Y.opK2Rho) z) := by
    intro z ψ
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, contractLeft_apply,
        Module.evalEquiv_apply, Module.Dual.eval_apply, TensorProduct.rid_tmul]
    | add a b iha ihb =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add, iha, ihb]
  rw [rightPartialTrace]
  simp only [comp_toLinearMap, rightUnitor_inv_toLinearMap, whiskerLeft_toLinearMap,
    coevaluation_toLinearMap, associator_inv_toLinearMap, whiskerRight_toLinearMap,
    associator_hom_toLinearMap, pivotalIsoApp_eq, pivotalIsoApp_hom_toLinearMap,
    evaluation_toLinearMap, rightUnitor_hom_toLinearMap]
  change (TensorProduct.rid ℂ X.carrier)
    (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
      (contractLeft ℂ (Module.Dual ℂ Y.carrier) ∘ₗ
        TensorProduct.map ((Module.evalEquiv ℂ Y.carrier).toLinearMap ∘ₗ Y.opK2Rho)
          (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _))
      ((TensorProduct.assoc ℂ X.carrier Y.carrier (Module.Dual ℂ Y.carrier))
        (TensorProduct.map f' (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _)
          ((TensorProduct.assoc ℂ X.carrier Y.carrier (Module.Dual ℂ Y.carrier)).symm
            (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
              (coevaluation ℂ Y.carrier) (x ⊗ₜ[ℂ] (1 : ℂ))))))) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, coevaluation_apply_one]
  change (TensorProduct.rid ℂ X.carrier)
    (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
      (contractLeft ℂ (Module.Dual ℂ Y.carrier) ∘ₗ
        TensorProduct.map ((Module.evalEquiv ℂ Y.carrier).toLinearMap ∘ₗ Y.opK2Rho)
          (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _))
      ((TensorProduct.assoc ℂ X.carrier Y.carrier (Module.Dual ℂ Y.carrier))
        (TensorProduct.map f' (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _)
          ((TensorProduct.assoc ℂ X.carrier Y.carrier (Module.Dual ℂ Y.carrier)).symm
            (x ⊗ₜ[ℂ] ∑ j : Module.Basis.ofVectorSpaceIndex ℂ Y.carrier,
              bY j ⊗ₜ[ℂ] bY.coord j))))) = _
  rw [TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  exact hcontract (f' (x ⊗ₜ[ℂ] bY j)) (bY.coord j)

/-- The right trace of the right partial trace equals the right trace on the tensor product. -/
theorem rightTrace_rightPartialTrace {X Y : SoEvenMod r hr t ht} (f : X ⊗ Y ⟶ X ⊗ Y) :
    TauCeti.rightTrace (rightPartialTrace f) = TauCeti.rightTrace f := by
  classical
  rw [endUnit_eq_smul (TauCeti.rightTrace (rightPartialTrace f)),
    endUnit_eq_smul (TauCeti.rightTrace f)]
  congr 1
  rw [rightTrace_apply_one, rightTrace_apply_one]
  let bX := Module.Basis.ofVectorSpace ℂ X.carrier
  let bY := Module.Basis.ofVectorSpace ℂ Y.carrier
  let bXY := bX.tensorProduct bY
  let gXY : (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
    (X ⊗ Y).opK2Rho ∘ₗ f.toLinearMap
  change LinearMap.trace ℂ X.carrier (X.opK2Rho ∘ₗ (rightPartialTrace f).toLinearMap) =
    LinearMap.trace ℂ (X.carrier ⊗[ℂ] Y.carrier) gXY
  rw [LinearMap.trace_eq_matrix_trace ℂ bX, LinearMap.trace_eq_matrix_trace ℂ bXY]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Module.Basis.coord_apply, rightPartialTrace_apply f (bX i), map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ z : X.carrier ⊗[ℂ] Y.carrier,
      bX.repr (X.opK2Rho (TensorProduct.rid ℂ X.carrier
        (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
          (bY.coord j ∘ₗ Y.opK2Rho) z))) i =
      bXY.repr (TensorProduct.map X.opK2Rho Y.opK2Rho z) (i, j) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        TensorProduct.rid_tmul, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Module.Basis.coord_apply, bXY, Module.Basis.tensorProduct_repr_tmul_apply]
    | add a b iha ihb => simp [map_add, iha, ihb]
  have hbXY : bXY (i, j) = bX i ⊗ₜ[ℂ] bY j := by simp [bXY]
  rw [Module.Basis.coord_apply]
  change bX.repr (X.opK2Rho (TensorProduct.rid ℂ X.carrier
        (TensorProduct.map LinearMap.id (bY.coord j ∘ₗ Y.opK2Rho)
          (f.toLinearMap (bX i ⊗ₜ[ℂ] bY j))))) i =
    bXY.repr ((X.tensorMod Y).opK2Rho (f.toLinearMap (bXY (i, j)))) (i, j)
  rw [hbXY, tensorMod_opK2Rho]
  exact hterm (f.toLinearMap (bX i ⊗ₜ[ℂ] bY j))

private lemma wtProj_doubleBraiding_hw {X Y : SoEvenMod r hr t ht} {w u : SoEvenWt r}
    {x : X.carrier} {y : Y.carrier} (hx : X.wtProj w x = x)
    (hE : ∀ i : Fin r, X.opE i x = 0) (hy : Y.wtProj u y = y) :
    TensorProduct.map (X.wtProj w) (LinearMap.id : Y.carrier →ₗ[ℂ] Y.carrier)
        (((β_ X Y).hom ≫ (β_ Y X).hom).toLinearMap (x ⊗ₜ[ℂ] y)) =
      qZeta t ^ (2 * soEvenInner4 w.1 u.1) • (x ⊗ₜ[ℂ] y) := by
  let bYX : (Y.carrier ⊗[ℂ] X.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
    (β_ Y X).hom.toLinearMap
  change TensorProduct.map (X.wtProj w) (LinearMap.id : Y.carrier →ₗ[ℂ] Y.carrier)
      (bYX ((β_ X Y).hom.toLinearMap (x ⊗ₜ[ℂ] y))) = _
  rw [braiding_apply_hw_left hx hE hy, map_smul, map_smul]
  change qZeta t ^ soEvenInner4 w.1 u.1 •
      TensorProduct.map (X.wtProj w) (LinearMap.id : Y.carrier →ₗ[ℂ] Y.carrier)
        (((TensorProduct.comm ℂ Y.carrier X.carrier).toLinearMap ∘ₗ
          thetaMap Y X ∘ₗ piMap Y X) (y ⊗ₜ[ℂ] x)) = _
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    piMap_apply_wt Y X hy hx, map_smul, map_smul, map_smul, smul_smul,
    soEvenInner4_comm u.1 w.1, ← zpow_add₀ (qZeta_ne_zero t), ← two_mul]
  congr 1
  rw [thetaMap_eq_sum_of_ge Y X (le_refl _), LinearMap.sum_apply, map_sum, map_sum,
    Finset.sum_eq_single (0 : Fin r → ℕ)]
  · rw [thetaTerm_zero, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul, TensorProduct.map_tmul, hx, LinearMap.id_apply]
  · intro ν _ hν
    rw [thetaTerm_def, LinearMap.sum_apply, map_sum, map_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply]
    have hFx := wordEval_opF_apply_wt X (lusztigDualBasis r t ν m) hx
    have hne : w ≠ w - degWt r ν := by
      intro heq
      have hpos : 0 < ∑ i : Fin r, ν i := by
        by_contra h0
        have hs0 : ∑ i : Fin r, ν i = 0 := Nat.eq_zero_of_not_pos h0
        apply hν; funext i
        have hi := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ν j)) (Finset.mem_univ i)
        simp only [Pi.zero_apply]; omega
      have hval := congrArg (fun v : SoEvenWt r ↦ soEvenInner4 v.1 (soEvenFourRho r).1) heq
      rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_left, soEvenInner4_neg_left,
        soEvenInner4_degWt_fourRho hr ν] at hval
      have hposZ : (0 : ℤ) < ∑ i : Fin r, (ν i : ℤ) := by exact_mod_cast hpos
      omega
    rw [wtProj_eq_zero_of_ne X hne hFx, TensorProduct.zero_tmul]
  · intro h; exact (h (zero_mem_degBox r _)).elim

/-- On a highest-weight vector `x` of weight `w`, the `w`-weight projection of the right partial
trace of the double braiding `β_{X,Y} ≫ β_{Y,X}` multiplies `x` by the quantum character of `Y`
evaluated at `2w + 4ρ`. -/
theorem wtProj_rightPartialTrace_doubleBraiding_hw {X Y : SoEvenMod r hr t ht} {w : SoEvenWt r}
    {x : X.carrier} (hx : X.wtProj w x = x) (hE : ∀ i : Fin r, X.opE i x = 0) :
    X.wtProj w ((rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom)).toLinearMap x) =
      (LinearMap.trace ℂ Y.carrier
        (Y.wtDiag (fun u ↦ qZeta t ^ soEvenInner4 u.1 (2 • w + soEvenFourRho r).1))) • x := by
  classical
  let bY := Module.Basis.ofVectorSpace ℂ Y.carrier
  let D : Y.carrier →ₗ[ℂ] Y.carrier :=
    Y.wtDiag (fun u ↦ qZeta t ^ (2 * soEvenInner4 w.1 u.1))
  let dbl : (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
    ((β_ X Y).hom ≫ (β_ Y X).hom).toLinearMap
  have hwt_comm : ∀ (ψ : Module.Dual ℂ Y.carrier) (z : X.carrier ⊗[ℂ] Y.carrier),
      X.wtProj w (TensorProduct.rid ℂ X.carrier
        (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) (ψ ∘ₗ Y.opK2Rho) z)) =
      TensorProduct.rid ℂ X.carrier
        (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) (ψ ∘ₗ Y.opK2Rho)
          (TensorProduct.map (X.wtProj w) (LinearMap.id : Y.carrier →ₗ[ℂ] Y.carrier) z)) := by
    intro ψ z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        TensorProduct.rid_tmul, map_smul]
    | add a b iha ihb => simp [map_add, iha, ihb]
  have hdbl : ∀ y : Y.carrier,
      TensorProduct.map (X.wtProj w) (LinearMap.id : Y.carrier →ₗ[ℂ] Y.carrier)
        (dbl (x ⊗ₜ[ℂ] y)) =
      x ⊗ₜ[ℂ] D y := by
    intro y
    conv_lhs => rw [← sum_wtProj_apply Y y]
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    conv_rhs => dsimp only [D]; rw [wtDiag_def, LinearMap.sum_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact (wtProj_doubleBraiding_hw hx hE (wtProj_eq_self_of_wtProj Y u y)).trans
      (by rw [LinearMap.smul_apply, TensorProduct.tmul_smul])
  rw [rightPartialTrace_apply, map_sum]
  have hsum : ∑ j : Module.Basis.ofVectorSpaceIndex ℂ Y.carrier,
        X.wtProj w (TensorProduct.rid ℂ X.carrier
          (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
            (bY.coord j ∘ₗ Y.opK2Rho) (dbl (x ⊗ₜ[ℂ] bY j)))) =
      (∑ j : Module.Basis.ofVectorSpaceIndex ℂ Y.carrier,
        bY.coord j (Y.opK2Rho (D (bY j)))) • x := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hwt_comm, hdbl (bY j), TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.comp_apply, TensorProduct.rid_tmul]
  change ∑ j : Module.Basis.ofVectorSpaceIndex ℂ Y.carrier,
        X.wtProj w (TensorProduct.rid ℂ X.carrier
          (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
            (bY.coord j ∘ₗ Y.opK2Rho) (dbl (x ⊗ₜ[ℂ] bY j)))) = _
  rw [hsum]
  congr 1
  have htr : ∑ j : Module.Basis.ofVectorSpaceIndex ℂ Y.carrier,
        bY.coord j (Y.opK2Rho (D (bY j))) =
      LinearMap.trace ℂ Y.carrier (Y.opK2Rho ∘ₗ D) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ bY]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      Module.Basis.coord_apply]
  rw [htr, opK2Rho_def, wtDiag_comp_wtDiag]
  congr 1; congr 1; funext u
  rw [← zpow_add₀ (qZeta_ne_zero t), AddSubgroup.coe_add, AddSubgroup.coe_nsmul,
    soEvenInner4_add_right, soEvenInner4_comm w.1 u.1, two_smul, soEvenInner4_add_right]
  congr 1; ring

/-- If the right partial trace of the double braiding on `X ⊗ Y` is scalar `c • 𝟙 X`, then the
right trace of the double braiding equals `c * rightDim X`. -/
theorem rightTrace_doubleBraiding_of_scalar_partialTrace {X Y : SoEvenMod r hr t ht} {c : ℂ}
    (h : rightPartialTrace ((β_ X Y).hom ≫ (β_ Y X).hom) = c • 𝟙 X) :
    unitScalar (TauCeti.rightTrace ((β_ X Y).hom ≫ (β_ Y X).hom)) =
      c * unitScalar (TauCeti.rightDim X) := by
  rw [← rightTrace_rightPartialTrace, h, rightTrace_apply_one, smul_toLinearMap, id_toLinearMap,
    LinearMap.comp_smul, map_smul, LinearMap.comp_id, smul_eq_mul, rightDim_apply_one]

/-! ### Ribbon Object Property and Closure Lemmas -/

/-- Property picking out objects `X` of `SoEvenMod r hr t ht` whose balanced twist commutes
with right duality (`θ_{X^*} = (θ_X)^*`). -/
def isRibbonObj (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    ObjectProperty (SoEvenMod r hr t ht) :=
  fun X ↦
    TauCeti.BalancedCategory.twist.hom.app (Xᘁ : SoEvenMod r hr t ht) =
      (TauCeti.BalancedCategory.twist.hom.app X)ᘁ

lemma isRibbonObj_iff (X : SoEvenMod r hr t ht) :
    isRibbonObj r hr t ht X ↔
      TauCeti.BalancedCategory.twist.hom.app (Xᘁ : SoEvenMod r hr t ht) =
        (TauCeti.BalancedCategory.twist.hom.app X)ᘁ := Iff.rfl

private lemma rightAdjointMate_add {X Y : SoEvenMod r hr t ht} (f g : X ⟶ Y) :
    (f + g)ᘁ = fᘁ + gᘁ := by
  apply SoEvenModHom.ext
  rw [rightAdjointMate_toLinearMap, add_toLinearMap, add_toLinearMap,
    rightAdjointMate_toLinearMap, rightAdjointMate_toLinearMap]
  change (f.toLinearMap + g.toLinearMap).dualMap = f.toLinearMap.dualMap + g.toLinearMap.dualMap
  ext φ x
  simp

private lemma rightAdjointMate_zero {X Y : SoEvenMod r hr t ht} :
    (0 : X ⟶ Y)ᘁ = 0 := by
  apply SoEvenModHom.ext
  rw [rightAdjointMate_toLinearMap, zero_toLinearMap, zero_toLinearMap]
  change (0 : X.carrier →ₗ[ℂ] Y.carrier).dualMap = 0
  ext φ x
  simp

private lemma rightAdjointMate_sum {ι : Type*} (s : Finset ι) {X Y : SoEvenMod r hr t ht}
    (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ := by
  classical
  induction s using Finset.induction with
  | empty => simp [rightAdjointMate_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rightAdjointMate_add, ih]

private lemma rightAdjointMate_smul {X Y : SoEvenMod r hr t ht} (c : ℂ) (f : X ⟶ Y) :
    (c • f)ᘁ = c • fᘁ := by
  apply SoEvenModHom.ext
  rw [rightAdjointMate_toLinearMap, smul_toLinearMap, smul_toLinearMap,
    rightAdjointMate_toLinearMap]
  change (c • f.toLinearMap).dualMap = c • f.toLinearMap.dualMap
  ext φ x
  simp

/-- The tensor unit is a ribbon object. -/
theorem isRibbonObj_unit : isRibbonObj r hr t ht (𝟙_ (SoEvenMod r hr t ht)) := by
  rw [isRibbonObj_iff]
  have h1 : (TauCeti.BalancedCategory.twist.hom.app (𝟙_ (SoEvenMod r hr t ht)))ᘁ =
      𝟙 ((𝟙_ (SoEvenMod r hr t ht))ᘁ : SoEvenMod r hr t ht) := by
    have hu : TauCeti.BalancedCategory.twist.hom.app (𝟙_ (SoEvenMod r hr t ht)) =
        𝟙 (𝟙_ (SoEvenMod r hr t ht)) := TauCeti.BalancedCategory.twist_hom_app_unit
    exact (congrArg rightAdjointMate hu).trans rightAdjointMate_id
  rw [h1]
  let e := rightDualIso
    (RightRigidCategory.rightDual (𝟙_ (SoEvenMod r hr t ht))).exact exactPairingUnit
  have hnat := TauCeti.BalancedCategory.twist.hom.naturality e.hom
  dsimp only [Functor.id_obj, Functor.id_map] at hnat
  rw [TauCeti.BalancedCategory.twist_hom_app_unit, Category.comp_id] at hnat
  rw [← cancel_mono e.hom]
  exact hnat.symm.trans (Category.id_comp e.hom).symm

/-- An object whose twist and dual twist act by the same scalar is a ribbon object. -/
theorem isRibbonObj_of_scalar_twist_dual {X : SoEvenMod r hr t ht} {c : ℂ}
    (hX : TauCeti.BalancedCategory.twist.hom.app X = c • 𝟙 X)
    (hXd : TauCeti.BalancedCategory.twist.hom.app (Xᘁ : SoEvenMod r hr t ht) =
      c • 𝟙 (Xᘁ : SoEvenMod r hr t ht)) :
    isRibbonObj r hr t ht X := by
  rw [isRibbonObj_iff, hXd]
  have h1 : (TauCeti.BalancedCategory.twist.hom.app X)ᘁ = (c • 𝟙 X)ᘁ :=
    congrArg rightAdjointMate hX
  rw [h1, rightAdjointMate_smul, rightAdjointMate_id]

/-- Ribbon objects are closed under retracts (hence direct summands and isomorphisms). -/
theorem isRibbonObj_of_retract {X Y : SoEvenMod r hr t ht} (hX : isRibbonObj r hr t ht X)
    (s : Y ⟶ X) (p : X ⟶ Y) (hsp : s ≫ p = 𝟙 Y) :
    isRibbonObj r hr t ht Y := by
  rw [isRibbonObj_iff] at hX ⊢
  let θY : Y ⟶ Y := TauCeti.BalancedCategory.twist.hom.app Y
  have hcomp : pᘁ ≫ sᘁ = 𝟙 (Yᘁ : SoEvenMod r hr t ht) := by
    rw [← comp_rightAdjointMate, hsp, rightAdjointMate_id]
  have hnat_s := TauCeti.BalancedCategory.twist.hom.naturality s
  have hnat_sd := TauCeti.BalancedCategory.twist.hom.naturality (sᘁ)
  dsimp only [Functor.id_obj, Functor.id_map] at hnat_s hnat_sd
  have hlast : (θY ≫ s ≫ p)ᘁ = θYᘁ := by
    rw [hsp, Category.comp_id]
  calc TauCeti.BalancedCategory.twist.hom.app (Yᘁ : SoEvenMod r hr t ht)
      = 𝟙 (Yᘁ : SoEvenMod r hr t ht) ≫
          TauCeti.BalancedCategory.twist.hom.app (Yᘁ : SoEvenMod r hr t ht) :=
          (Category.id_comp _).symm
    _ = pᘁ ≫ sᘁ ≫ TauCeti.BalancedCategory.twist.hom.app (Yᘁ : SoEvenMod r hr t ht) := by
          rw [← Category.assoc, hcomp]
    _ = pᘁ ≫ TauCeti.BalancedCategory.twist.hom.app (Xᘁ : SoEvenMod r hr t ht) ≫ sᘁ := by
          rw [← hnat_sd]
    _ = pᘁ ≫ (TauCeti.BalancedCategory.twist.hom.app X)ᘁ ≫ sᘁ := by rw [hX]
    _ = (s ≫ TauCeti.BalancedCategory.twist.hom.app X ≫ p)ᘁ := by
          rw [comp_rightAdjointMate, comp_rightAdjointMate, Category.assoc]
    _ = (θY ≫ s ≫ p)ᘁ := by
          rw [← Category.assoc, hnat_s, Category.assoc]
    _ = θYᘁ := hlast

/-- Ribbon objects are closed under isomorphism. -/
theorem isRibbonObj_of_iso {X Y : SoEvenMod r hr t ht} (hX : isRibbonObj r hr t ht X)
    (e : X ≅ Y) : isRibbonObj r hr t ht Y :=
  isRibbonObj_of_retract hX e.inv e.hom e.inv_hom_id

/-- Ribbon objects are closed under right duality. -/
theorem isRibbonObj_rightDual {X : SoEvenMod r hr t ht} (hX : isRibbonObj r hr t ht X) :
    isRibbonObj r hr t ht (Xᘁ : SoEvenMod r hr t ht) := by
  rw [isRibbonObj_iff] at hX ⊢
  let Xd : SoEvenMod r hr t ht := Xᘁ
  let Xdd : SoEvenMod r hr t ht := Xdᘁ
  have h1 := TauCeti.pivotalIsoApp_hom_naturality (TauCeti.BalancedCategory.twist.hom.app X)
  have h2 := TauCeti.BalancedCategory.twist.hom.naturality (TauCeti.pivotalIsoApp X).hom
  dsimp only [Functor.id_obj, Functor.id_map] at h2
  rw [← cancel_epi (TauCeti.pivotalIsoApp X).hom]
  calc (TauCeti.pivotalIsoApp X).hom ≫ TauCeti.BalancedCategory.twist.hom.app Xdd
      = TauCeti.BalancedCategory.twist.hom.app X ≫ (TauCeti.pivotalIsoApp X).hom := h2
    _ = (TauCeti.pivotalIsoApp X).hom ≫ ((TauCeti.BalancedCategory.twist.hom.app X)ᘁ)ᘁ := h1
    _ = (TauCeti.pivotalIsoApp X).hom ≫ (TauCeti.BalancedCategory.twist.hom.app Xd)ᘁ := by
          rw [← hX]

/-- Ribbon objects are closed under tensor products. -/
theorem isRibbonObj_tensor {X Y : SoEvenMod r hr t ht}
    (hX : isRibbonObj r hr t ht X) (hY : isRibbonObj r hr t ht Y) :
    isRibbonObj r hr t ht (X ⊗ Y) := by
  rw [isRibbonObj_iff] at hX hY ⊢
  let θX : X ⟶ X := TauCeti.BalancedCategory.twist.hom.app X
  let θY : Y ⟶ Y := TauCeti.BalancedCategory.twist.hom.app Y
  let θXY : X ⊗ Y ⟶ X ⊗ Y := TauCeti.BalancedCategory.twist.hom.app (X ⊗ Y)
  let e := rightDualTensorIso X Y
  rw [← cancel_epi e.inv]
  dsimp only [Functor.id_obj]
  refine ExactPairing.rightHom_ext (X := X ⊗ Y) ?_
  have hnat := TauCeti.BalancedCategory.twist.hom.naturality e.inv
  dsimp only [Functor.id_obj, Functor.id_map] at hnat
  have hmate_tensor : (θYᘁ ⊗ₘ θXᘁ) ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      (Yᘁ ⊗ Xᘁ) ◁ (θX ⊗ₘ θY) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
    have hrm := ExactPairing.rightMate_tensorHom (inferInstance : ExactPairing X Xᘁ)
      (inferInstance : ExactPairing Y Yᘁ) (inferInstance : ExactPairing X Xᘁ)
      (inferInstance : ExactPairing Y Yᘁ) θX θY
    have hce := ExactPairing.rightMate_comp_evaluation
      (inferInstance : ExactPairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ))
      (inferInstance : ExactPairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ)) (θX ⊗ₘ θY)
    rw [hrm] at hce
    simpa only [← TauCeti.rightAdjointMate_eq_rightMate] using hce
  have hbraid_comm : ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (θX ⊗ₘ θY) =
      (θX ⊗ₘ θY) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) := by
    rw [Category.assoc, ← braiding_naturality, ← Category.assoc, ← braiding_naturality,
      Category.assoc]
  calc (e.inv ≫ TauCeti.BalancedCategory.twist.hom.app ((X ⊗ Y)ᘁ : SoEvenMod r hr t ht)) ▷ (X ⊗ Y) ≫
        ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ)
      = (TauCeti.BalancedCategory.twist.hom.app (Yᘁ ⊗ Xᘁ) ≫ e.inv) ▷ (X ⊗ Y) ≫
          ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ) := by rw [← hnat]
    _ = TauCeti.BalancedCategory.twist.hom.app (Yᘁ ⊗ Xᘁ) ▷ (X ⊗ Y) ≫
          e.inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ) := by
          rw [comp_whiskerRight, Category.assoc]
    _ = TauCeti.BalancedCategory.twist.hom.app (Yᘁ ⊗ Xᘁ) ▷ (X ⊗ Y) ≫
          ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
          rw [TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation]
    _ = ((TauCeti.BalancedCategory.twist.hom.app (Yᘁ : SoEvenMod r hr t ht) ⊗ₘ
            TauCeti.BalancedCategory.twist.hom.app (Xᘁ : SoEvenMod r hr t ht)) ▷ (X ⊗ Y)) ≫
          ((β_ (Yᘁ) (Xᘁ)).hom ≫ (β_ (Xᘁ) (Yᘁ)).hom) ▷ (X ⊗ Y) ≫
          ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
          rw [TauCeti.BalancedCategory.twist_tensor, comp_whiskerRight, Category.assoc]
    _ = (θYᘁ ⊗ₘ θXᘁ) ▷ (X ⊗ Y) ≫
          (Yᘁ ⊗ Xᘁ) ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
          rw [hX, hY, TauCeti.whiskerLeft_braiding_comp_braiding_comp_tensor_evaluation]
    _ = (Yᘁ ⊗ Xᘁ) ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
          (θYᘁ ⊗ₘ θXᘁ) ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
          rw [whisker_exchange_assoc]
    _ = (Yᘁ ⊗ Xᘁ) ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
          (Yᘁ ⊗ Xᘁ) ◁ (θX ⊗ₘ θY) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
          rw [hmate_tensor]
    _ = (Yᘁ ⊗ Xᘁ) ◁ θXY ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
          rw [← whiskerLeft_comp_assoc, hbraid_comm]
          exact congrArg (fun g : X ⊗ Y ⟶ X ⊗ Y ↦ (Yᘁ ⊗ Xᘁ) ◁ g ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ))
            (TauCeti.BalancedCategory.twist_tensor X Y).symm
    _ = (Yᘁ ⊗ Xᘁ) ◁ θXY ≫ e.inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ) := by
          rw [TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation]
    _ = e.inv ▷ (X ⊗ Y) ≫ (X ⊗ Y)ᘁ ◁ θXY ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ) := by
          rw [← whisker_exchange_assoc]
    _ = (e.inv ≫ θXYᘁ) ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ) := by
          rw [← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc]

/-- The zero object is a ribbon object. -/
theorem isRibbonObj_zero : isRibbonObj r hr t ht (0 : SoEvenMod r hr t ht) :=
  isRibbonObj_of_retract isRibbonObj_unit
    (0 : (0 : SoEvenMod r hr t ht) ⟶ 𝟙_ (SoEvenMod r hr t ht))
    (0 : 𝟙_ (SoEvenMod r hr t ht) ⟶ (0 : SoEvenMod r hr t ht))
    ((Limits.isZero_zero (SoEvenMod r hr t ht)).eq_of_src _ _)

/-- Ribbon objects are closed under finite biproducts. -/
theorem isRibbonObj_biproduct {J : Type} [Finite J] (F : J → SoEvenMod r hr t ht)
    (hF : ∀ j, isRibbonObj r hr t ht (F j)) :
    isRibbonObj r hr t ht (⨁ F) := by
  let _ := Fintype.ofFinite J
  rw [isRibbonObj_iff]
  have htot : (∑ j : J, biproduct.π F j ≫ biproduct.ι F j) = 𝟙 (⨁ F) := biproduct.total
  have hlast : ((∑ j : J, biproduct.π F j ≫ biproduct.ι F j) ≫
        (TauCeti.BalancedCategory.twist.hom.app (⨁ F) : (⨁ F) ⟶ (⨁ F)))ᘁ =
      (TauCeti.BalancedCategory.twist.hom.app (⨁ F))ᘁ := by
    rw [htot, Category.id_comp]
  calc TauCeti.BalancedCategory.twist.hom.app ((⨁ F)ᘁ : SoEvenMod r hr t ht)
      = (𝟙 (⨁ F))ᘁ ≫ TauCeti.BalancedCategory.twist.hom.app ((⨁ F)ᘁ : SoEvenMod r hr t ht) := by
          rw [rightAdjointMate_id, Category.id_comp]
    _ = (∑ j : J, biproduct.π F j ≫ biproduct.ι F j)ᘁ ≫
          TauCeti.BalancedCategory.twist.hom.app ((⨁ F)ᘁ : SoEvenMod r hr t ht) := by rw [htot]
    _ = ∑ j : J, (biproduct.ι F j)ᘁ ≫ (biproduct.π F j)ᘁ ≫
          TauCeti.BalancedCategory.twist.hom.app ((⨁ F)ᘁ : SoEvenMod r hr t ht) := by
          rw [rightAdjointMate_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [comp_rightAdjointMate, Category.assoc]
    _ = ∑ j : J, (biproduct.ι F j)ᘁ ≫
          TauCeti.BalancedCategory.twist.hom.app ((F j)ᘁ : SoEvenMod r hr t ht) ≫
          (biproduct.π F j)ᘁ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnat := TauCeti.BalancedCategory.twist.hom.naturality ((biproduct.π F j)ᘁ)
          dsimp only [Functor.id_obj, Functor.id_map] at hnat
          rw [← hnat]
    _ = ∑ j : J, (biproduct.π F j ≫ TauCeti.BalancedCategory.twist.hom.app (F j) ≫
          biproduct.ι F j)ᘁ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(isRibbonObj_iff (F j)).mp (hF j), comp_rightAdjointMate, comp_rightAdjointMate,
            Category.assoc]
    _ = (∑ j : J, (biproduct.π F j ≫ biproduct.ι F j) ≫
          (TauCeti.BalancedCategory.twist.hom.app (⨁ F) : (⨁ F) ⟶ (⨁ F)))ᘁ := by
          rw [← rightAdjointMate_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnat := TauCeti.BalancedCategory.twist.hom.naturality (biproduct.ι F j)
          dsimp only [Functor.id_obj, Functor.id_map] at hnat
          rw [← hnat, Category.assoc]
    _ = ((∑ j : J, biproduct.π F j ≫ biproduct.ι F j) ≫
          (TauCeti.BalancedCategory.twist.hom.app (⨁ F) : (⨁ F) ⟶ (⨁ F)))ᘁ := by
          rw [Preadditive.sum_comp]
    _ = (TauCeti.BalancedCategory.twist.hom.app (⨁ F))ᘁ := hlast

instance instIsMonoidalIsRibbonObj : (isRibbonObj r hr t ht).IsMonoidal where
  prop_unit := isRibbonObj_unit
  prop_tensor _ _ h₁ h₂ := isRibbonObj_tensor h₁ h₂

instance instContainsZeroIsRibbonObj : (isRibbonObj r hr t ht).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, isRibbonObj_zero⟩

instance instIsClosedUnderIsomorphismsIsRibbonObj :
    (isRibbonObj r hr t ht).IsClosedUnderIsomorphisms where
  of_iso e hX := isRibbonObj_of_iso hX e

end SoEvenMod

/-! ### Full Spherical Ribbon Subcategory `RibbonSoEvenMod` -/

/-- The full subcategory of `SoEvenMod r hr t ht` spanned by ribbon objects (`θ_{X^*} = (θ_X)^*`).
It inherits `ℂ`-linear monoidal, braided, rigid, pivotal, balanced, ribbon, and spherical
structures, together with zero object and finite biproducts. -/
abbrev RibbonSoEvenMod (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) : Type 1 :=
  (SoEvenMod.isRibbonObj r hr t ht).FullSubcategory

namespace RibbonSoEvenMod

variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

noncomputable instance instHasFiniteBiproducts :
    HasFiniteBiproducts (RibbonSoEvenMod r hr t ht) where
  out n := ⟨fun F ↦ by
    classical
    let pt : RibbonSoEvenMod r hr t ht :=
      ⟨⨁ fun j ↦ (F j).obj, SoEvenMod.isRibbonObj_biproduct _ fun j ↦ (F j).property⟩
    refine hasBiproduct_of_total
      { pt := pt
        π := fun j ↦ ObjectProperty.homMk (biproduct.π (fun k ↦ (F k).obj) j)
        ι := fun j ↦ ObjectProperty.homMk (biproduct.ι (fun k ↦ (F k).obj) j)
        ι_π := fun i j ↦ by
          apply ObjectProperty.hom_ext
          change biproduct.ι (fun k ↦ (F k).obj) i ≫ biproduct.π (fun k ↦ (F k).obj) j = _
          rw [biproduct.ι_π]
          split_ifs with h
          · subst h; rfl
          · rfl }
      (by
        apply ObjectProperty.hom_ext
        have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → (pt ⟶ pt)),
            (∑ j ∈ s, g j).hom = ∑ j ∈ s, (g j).hom := fun s g ↦ by
          induction s using Finset.induction with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        rw [hsum]
        exact biproduct.total)⟩

/-- Right exact pairing on `RibbonSoEvenMod` lifted from `SoEvenMod`. -/
@[instance_reducible]
noncomputable def exactPairing (X : RibbonSoEvenMod r hr t ht) :
    ExactPairing X ⟨X.objᘁ, SoEvenMod.isRibbonObj_rightDual X.property⟩ where
  coevaluation' := ObjectProperty.homMk (η_ X.obj X.objᘁ)
  evaluation' := ObjectProperty.homMk (ε_ X.obj X.objᘁ)
  coevaluation_evaluation' := by
    apply ObjectProperty.hom_ext
    exact ExactPairing.coevaluation_evaluation X.obj X.objᘁ
  evaluation_coevaluation' := by
    apply ObjectProperty.hom_ext
    exact ExactPairing.evaluation_coevaluation X.obj X.objᘁ

noncomputable instance instHasRightDual (X : RibbonSoEvenMod r hr t ht) : HasRightDual X where
  rightDual := ⟨X.objᘁ, SoEvenMod.isRibbonObj_rightDual X.property⟩
  exact := exactPairing X

noncomputable instance instRightRigidCategory :
    RightRigidCategory (RibbonSoEvenMod r hr t ht) where

@[simp] lemma rightDual_obj (X : RibbonSoEvenMod r hr t ht) :
    (Xᘁ : RibbonSoEvenMod r hr t ht).obj = X.objᘁ := rfl

@[simp] lemma evaluation_hom (X : RibbonSoEvenMod r hr t ht) :
    (ε_ X Xᘁ).hom = ε_ X.obj X.objᘁ := rfl

@[simp] lemma coevaluation_hom (X : RibbonSoEvenMod r hr t ht) :
    (η_ X Xᘁ).hom = η_ X.obj X.objᘁ := rfl

@[simp] lemma whiskerLeft_hom (X : RibbonSoEvenMod r hr t ht) {Y Z : RibbonSoEvenMod r hr t ht}
    (f : Y ⟶ Z) : (X ◁ f).hom = X.obj ◁ f.hom := rfl

@[simp] lemma whiskerRight_hom {X Y : RibbonSoEvenMod r hr t ht} (f : X ⟶ Y)
    (Z : RibbonSoEvenMod r hr t ht) : (f ▷ Z).hom = f.hom ▷ Z.obj := rfl

@[simp] lemma braiding_hom_hom (X Y : RibbonSoEvenMod r hr t ht) :
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom := rfl

@[simp] lemma rightAdjointMate_hom {X Y : RibbonSoEvenMod r hr t ht} (f : X ⟶ Y) :
    (fᘁ).hom = (f.hom)ᘁ := by
  refine @ExactPairing.rightHom_ext _ _ _ X.obj X.objᘁ Y.objᘁ
    (inferInstance : ExactPairing X.obj X.objᘁ) _ _ ?_
  have h := congrArg (fun g : Yᘁ ⊗ X ⟶ 𝟙_ (RibbonSoEvenMod r hr t ht) ↦ g.hom)
    (rightAdjointMate_comp_evaluation f)
  exact h.trans (rightAdjointMate_comp_evaluation f.hom).symm

private lemma rightMate_hom {X X' Y Y' : RibbonSoEvenMod r hr t ht}
    (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (qX : ExactPairing X.obj X'.obj) (qY : ExactPairing Y.obj Y'.obj)
    (heX : (@ExactPairing.evaluation _ _ _ X X' pX).hom =
      @ExactPairing.evaluation _ _ _ X.obj X'.obj qX)
    (heY : (@ExactPairing.evaluation _ _ _ Y Y' pY).hom =
      @ExactPairing.evaluation _ _ _ Y.obj Y'.obj qY)
    (f : X ⟶ Y) :
    (ExactPairing.rightMate pX pY f).hom = ExactPairing.rightMate qX qY f.hom := by
  refine @ExactPairing.rightHom_ext _ _ _ X.obj X'.obj Y'.obj qX _ _ ?_
  have h1 := congrArg (fun g : Y' ⊗ X ⟶ 𝟙_ (RibbonSoEvenMod r hr t ht) ↦ g.hom)
    (ExactPairing.rightMate_comp_evaluation pX pY f)
  have h2 := ExactPairing.rightMate_comp_evaluation qX qY f.hom
  change (ExactPairing.rightMate pX pY f).hom ▷ X.obj ≫
      (@ExactPairing.evaluation _ _ _ X X' pX).hom =
    Y'.obj ◁ f.hom ≫ (@ExactPairing.evaluation _ _ _ Y Y' pY).hom at h1
  rw [heX, heY] at h1
  exact h1.trans h2.symm

/-- Pivotal natural isomorphism on `RibbonSoEvenMod` lifted from `SoEvenMod`. -/
noncomputable def pivotalIso (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    𝟭 (RibbonSoEvenMod r hr t ht) ≅
      TauCeti.doubleRightDualFunctor (RibbonSoEvenMod r hr t ht) :=
  NatIso.ofComponents
    (fun X ↦ (SoEvenMod.isRibbonObj r hr t ht).isoMk (TauCeti.pivotalIsoApp X.obj))
    (fun {X Y} f ↦ by
      apply ObjectProperty.hom_ext
      change f.hom ≫ (TauCeti.pivotalIsoApp Y.obj).hom =
        (TauCeti.pivotalIsoApp X.obj).hom ≫ ((fᘁ)ᘁ).hom
      rw [rightAdjointMate_hom, rightAdjointMate_hom]
      exact TauCeti.pivotalIsoApp_hom_naturality f.hom)

noncomputable instance instIsMonoidalPivotalIso :
    NatTrans.IsMonoidal (pivotalIso r hr t ht).hom where
  unit := by
    apply ObjectProperty.hom_ext
    rw [Functor.LaxMonoidal.id_ε, Category.id_comp,
      TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate]
    have h := TauCeti.pivotalIsoApp_unit_hom (C := SoEvenMod r hr t ht)
    rw [TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate] at h
    have hi : (rightDualIso
        (RightRigidCategory.rightDual (𝟙_ (RibbonSoEvenMod r hr t ht))).exact
        exactPairingUnit).inv.hom =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ (SoEvenMod r hr t ht))).exact
        exactPairingUnit).inv := by
      rw [ExactPairing.rightDualIso_inv, ExactPairing.rightDualIso_inv]
      exact rightMate_hom _ _ _ _ rfl rfl (𝟙 _)
    have hh : (rightDualIso
        (RightRigidCategory.rightDual (𝟙_ (RibbonSoEvenMod r hr t ht))).exact
        exactPairingUnit).hom.hom =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ (SoEvenMod r hr t ht))).exact
        exactPairingUnit).hom := by
      rw [ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_hom]
      exact rightMate_hom _ _ _ _ rfl rfl (𝟙 _)
    change (TauCeti.pivotalIsoApp (𝟙_ (SoEvenMod r hr t ht))).hom =
      (rightDualIso
        (RightRigidCategory.rightDual (𝟙_ (RibbonSoEvenMod r hr t ht))).exact
        exactPairingUnit).inv.hom ≫
      ((rightDualIso
        (RightRigidCategory.rightDual (𝟙_ (RibbonSoEvenMod r hr t ht))).exact
        exactPairingUnit).homᘁ).hom
    rw [rightAdjointMate_hom, hi, hh]
    exact h
  tensor X Y := by
    apply ObjectProperty.hom_ext
    rw [Functor.LaxMonoidal.id_μ, Category.id_comp, TauCeti.doubleRightDualFunctor_μ]
    have h := TauCeti.pivotalIsoApp_tensor_hom X.obj Y.obj
    rw [TauCeti.doubleRightDualFunctor_μ] at h
    have h1 : (rightDualTensorIso X Y).hom.hom =
        (rightDualTensorIso X.obj Y.obj).hom := by
      refine @ExactPairing.rightHom_ext _ _ _ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ)
        ((X.obj ⊗ Y.obj)ᘁ) (inferInstance : ExactPairing (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ)) _ _ ?_
      have ha := congrArg
        (fun g : (X ⊗ Y)ᘁ ⊗ (X ⊗ Y) ⟶ 𝟙_ (RibbonSoEvenMod r hr t ht) ↦ g.hom)
        (TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X Y)
      have hb := TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X.obj Y.obj
      exact ha.trans hb.symm
    have h2 : (rightDualTensorIso Yᘁ Xᘁ).inv.hom =
        (rightDualTensorIso Y.objᘁ X.objᘁ).inv := by
      refine @ExactPairing.rightHom_ext _ _ _ (Y.objᘁ ⊗ X.objᘁ) ((Y.objᘁ ⊗ X.objᘁ)ᘁ)
        ((X.objᘁ : SoEvenMod r hr t ht)ᘁ ⊗ (Y.objᘁ : SoEvenMod r hr t ht)ᘁ)
        (inferInstance : ExactPairing (Y.objᘁ ⊗ X.objᘁ) ((Y.objᘁ ⊗ X.objᘁ)ᘁ)) _ _ ?_
      let Xdd : RibbonSoEvenMod r hr t ht := (Xᘁ : RibbonSoEvenMod r hr t ht)ᘁ
      let Ydd : RibbonSoEvenMod r hr t ht := (Yᘁ : RibbonSoEvenMod r hr t ht)ᘁ
      have ha := congrArg
        (fun g : (Xdd ⊗ Ydd) ⊗ (Yᘁ ⊗ Xᘁ) ⟶ 𝟙_ (RibbonSoEvenMod r hr t ht) ↦ g.hom)
        (TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation Yᘁ Xᘁ)
      have hb := TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation Y.objᘁ X.objᘁ
      exact ha.trans hb.symm
    change (TauCeti.pivotalIsoApp (X.obj ⊗ Y.obj)).hom =
      ((TauCeti.pivotalIsoApp X.obj).hom ⊗ₘ (TauCeti.pivotalIsoApp Y.obj).hom) ≫
        (rightDualTensorIso Yᘁ Xᘁ).inv.hom ≫
        ((rightDualTensorIso X Y).homᘁ).hom
    rw [rightAdjointMate_hom, h1, h2]
    exact h

noncomputable instance instRigidCategory : RigidCategory (RibbonSoEvenMod r hr t ht) :=
  TauCeti.rigidCategoryOfIsoDoubleRightDual (pivotalIso r hr t ht).app

noncomputable instance instPivotalCategory :
    TauCeti.PivotalCategory (RibbonSoEvenMod r hr t ht) :=
  TauCeti.pivotalCategoryOfRightRigid (pivotalIso r hr t ht)

@[simp] lemma pivotalIsoApp_hom_hom (X : RibbonSoEvenMod r hr t ht) :
    (TauCeti.pivotalIsoApp X).hom.hom = (TauCeti.pivotalIsoApp X.obj).hom := by
  rw [TauCeti.pivotalIsoApp_pivotalCategoryOfRightRigid]; rfl

@[simp] lemma pivotalIsoApp_inv_hom (X : RibbonSoEvenMod r hr t ht) :
    (TauCeti.pivotalIsoApp X).inv.hom = (TauCeti.pivotalIsoApp X.obj).inv := by
  rw [TauCeti.pivotalIsoApp_pivotalCategoryOfRightRigid]; rfl

noncomputable instance instBalancedCategory :
    TauCeti.BalancedCategory (RibbonSoEvenMod r hr t ht) :=
  TauCeti.balancedOfBraidedPivotal (RibbonSoEvenMod r hr t ht)

@[simp] lemma drinfeldIso_hom_hom (X : RibbonSoEvenMod r hr t ht) :
    (TauCeti.drinfeldIso X).hom.hom = (TauCeti.drinfeldIso X.obj).hom := by
  refine @ExactPairing.rightHom_ext _ _ _ X.objᘁ ((X.objᘁ : SoEvenMod r hr t ht)ᘁ) X.obj
    (inferInstance : ExactPairing X.objᘁ ((X.objᘁ : SoEvenMod r hr t ht)ᘁ)) _ _ ?_
  have h := congrArg (fun g : X ⊗ Xᘁ ⟶ 𝟙_ (RibbonSoEvenMod r hr t ht) ↦ g.hom)
    (TauCeti.drinfeldIso_hom_comp_evaluation X)
  exact h.trans (TauCeti.drinfeldIso_hom_comp_evaluation X.obj).symm

@[simp] lemma drinfeldIso_inv_hom (X : RibbonSoEvenMod r hr t ht) :
    (TauCeti.drinfeldIso X).inv.hom = (TauCeti.drinfeldIso X.obj).inv := by
  rw [← cancel_mono (TauCeti.drinfeldIso X.obj).hom, Iso.inv_hom_id, ← drinfeldIso_hom_hom]
  exact congrArg (fun g : ((Xᘁ : RibbonSoEvenMod r hr t ht)ᘁ : RibbonSoEvenMod r hr t ht) ⟶
      ((Xᘁ : RibbonSoEvenMod r hr t ht)ᘁ : RibbonSoEvenMod r hr t ht) ↦ g.hom)
    (TauCeti.drinfeldIso X).inv_hom_id

lemma twist_hom_app_hom (X : RibbonSoEvenMod r hr t ht) :
    (TauCeti.BalancedCategory.twist.hom.app X).hom =
      TauCeti.BalancedCategory.twist.hom.app X.obj := by
  rw [TauCeti.balancedOfBraidedPivotal_twist_hom_app,
    TauCeti.balancedOfBraidedPivotal_twist_hom_app,
    ObjectProperty.FullSubcategory.comp_hom, pivotalIsoApp_hom_hom, drinfeldIso_inv_hom]

noncomputable instance instRibbonCategory :
    TauCeti.RibbonCategory (RibbonSoEvenMod r hr t ht) where
  twist_rightDual X := by
    apply ObjectProperty.hom_ext
    have h1 := twist_hom_app_hom (Xᘁ : RibbonSoEvenMod r hr t ht)
    have h2 := rightAdjointMate_hom (TauCeti.BalancedCategory.twist.hom.app X)
    have h3 := twist_hom_app_hom X
    exact h1.trans (X.property.trans ((congrArg rightAdjointMate h3.symm).trans h2.symm))

noncomputable instance instSphericalCategory :
    TauCeti.SphericalCategory (RibbonSoEvenMod r hr t ht) :=
  TauCeti.sphericalCategory_of_ribbonCategory inferInstance

/-! ### Trace, Quantum Dimension, and Hopf-Link Bridges -/

@[simp] lemma rightTrace_hom {X : RibbonSoEvenMod r hr t ht} (f : X ⟶ X) :
    (TauCeti.rightTrace f).hom = TauCeti.rightTrace f.hom := by
  rw [TauCeti.rightTrace_eq_pivotalIsoApp, TauCeti.rightTrace_eq_pivotalIsoApp]
  simp only [ObjectProperty.FullSubcategory.comp_hom, coevaluation_hom,
    whiskerRight_hom, pivotalIsoApp_hom_hom, evaluation_hom, rightDual_obj]

@[simp] lemma trace_hom {X : RibbonSoEvenMod r hr t ht} (f : X ⟶ X) :
    (TauCeti.trace f).hom = TauCeti.rightTrace f.hom := by
  rw [TauCeti.trace_eq_rightTrace, rightTrace_hom]

@[simp] lemma quantumDim_hom (X : RibbonSoEvenMod r hr t ht) :
    (TauCeti.quantumDim X).hom = TauCeti.rightDim X.obj := by
  rw [← TauCeti.trace_id, trace_hom, ← TauCeti.rightTrace_id]; rfl

@[simp] lemma hopfLink_hom (X Y : RibbonSoEvenMod r hr t ht) :
    (hopfLink X Y).hom = TauCeti.rightTrace ((β_ X.obj Y.obj).hom ≫ (β_ Y.obj X.obj).hom) := by
  rw [hopfLink_def, trace_hom]; rfl

lemma endUnit_eq_smul
    (a : 𝟙_ (RibbonSoEvenMod r hr t ht) ⟶ 𝟙_ (RibbonSoEvenMod r hr t ht)) :
    a = SoEvenMod.unitScalar a.hom • 𝟙 (𝟙_ (RibbonSoEvenMod r hr t ht)) := by
  apply ObjectProperty.hom_ext
  exact SoEvenMod.endUnit_eq_smul a.hom

end RibbonSoEvenMod

end CategoryTheory
