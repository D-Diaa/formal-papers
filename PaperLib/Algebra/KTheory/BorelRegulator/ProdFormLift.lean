/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.GardingOrbit

import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Equivariant Lift of Product Kuga Forms and Maurer–Cartan Law on `ArchPosCone F₀ N`

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`CartanCoframe`, `ProductKugaForms`, and `GardingOrbit`, the `ArchProd F₀ N`-equivariant lift
`liftProdForm` from `ProdFormSpace F₀ N W d` to `W`-valued differential forms on `ArchPosCone F₀ N`:

1. **Equivariant Lift (`liftProdFormAmb`, `liftProdForm`)**:
   proves direct coframe evaluation (`liftProdFormAmb_apply`), exact `ArchProd`-equivariance
   (`liftProdFormAmb_archConeAct`), placewise scaling invariance (`liftProdFormAmb_scale`),
   continuous operator-norm domination (`liftProdFormAmb_norm_le`), and `C¹` regularity for
   Gårding forms (`isSmoothForm_liftProdForm`).
2. **Exact Maurer–Cartan Identity (`extDeriv_liftProdFormAmb`, `mextDeriv_liftProdForm`)**:
   proves `mextDeriv (liftProdForm hN ρ d ξ) P = liftProdForm hN ρ (d + 1) (extProd ρ d ξ) P`
   at every `P : ArchPosCone F₀ N`, first at `archConeBasepoint F₀ N` and then globally by
   linear pullback along `archHermScaleCLM ∘ archHermAct (projSL hN P)`.
-/

public noncomputable section

open Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.GardingOrbit
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
open PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open TauCeti
open scoped BigOperators ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix
  MatrixGroups MatrixOrder NNReal NumberField
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.ProdFormLift
/-! ### 2. Equivariant Lift `liftProdForm` and Exact Maurer–Cartan Identity -/

section EquivariantLift

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

private def altSmulRightCLM {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (d : ℕ) :
    (E [⋀^Fin d]→L[ℝ] ℝ) →L[ℝ] W →L[ℝ] (E [⋀^Fin d]→L[ℝ] W) :=
  LinearMap.mkContinuous₂
    { toFun := fun α ↦
        { toFun := fun w ↦ α.smulRight w
          map_add' := fun w₁ w₂ ↦ by ext v; simp [smul_add]
          map_smul' := fun c w ↦ by
            ext v
            rw [RingHom.id_apply, ContinuousAlternatingMap.smul_apply,
              ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.smulRight_apply,
              smul_comm] }
      map_add' := fun α₁ α₂ ↦ by ext w v; simp [add_smul]
      map_smul' := fun c α ↦ by ext w v; simp [smul_smul] }
    1 fun α w ↦ by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun v ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smulRight_apply,
        norm_smul, Real.norm_eq_abs]
      calc |α v| * ‖w‖ ≤ (‖α‖ * ∏ i, ‖v i‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (α.le_opNorm v) (norm_nonneg _)
        _ = ‖α‖ * ‖w‖ * ∏ i, ‖v i‖ := by ring

private theorem extDeriv_smulRight_of_closed {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ}
    {α : E → E [⋀^Fin d]→L[ℝ] ℝ} {F : E → W} {x : E}
    (hα : DifferentiableAt ℝ α x) (hF : DifferentiableAt ℝ F x)
    (hclosed : extDeriv α x = 0) (v : Fin (d + 1) → E) :
    extDeriv (fun y ↦ (α y).smulRight (F y)) x v =
      ∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) • (α x (r.removeNth v) • fderiv ℝ F x (v r)) := by
  have hfd := (altSmulRightCLM (E := E) (W := W) d).hasFDerivAt_of_bilinear
    hα.hasFDerivAt hF.hasFDerivAt
  have hfeq : (fun y ↦ (α y).smulRight (F y)) =
      fun y ↦ (altSmulRightCLM (E := E) (W := W) d (α y)) (F y) := rfl
  rw [extDeriv, hfeq, hfd.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hterm : ∀ r : Fin (d + 1),
      ((-1 : ℤ) ^ (r : ℕ)) •
        ((((ContinuousLinearMap.precompR E (altSmulRightCLM (E := E) (W := W) d)) (α x)
            (fderiv ℝ F x) +
          (ContinuousLinearMap.precompL E (altSmulRightCLM (E := E) (W := W) d))
            (fderiv ℝ α x) (F x)) (v r))
          (r.removeNth v)) =
      (((-1 : ℤ) ^ (r : ℕ)) • fderiv ℝ α x (v r) (r.removeNth v)) • F x +
        ((-1 : ℝ) ^ (r : ℕ)) • (α x (r.removeNth v) • fderiv ℝ F x (v r)) := fun r ↦ by
    change ((-1 : ℤ) ^ (r : ℕ)) •
        (((α x).smulRight (fderiv ℝ F x (v r)) +
          (fderiv ℝ α x (v r)).smulRight (F x)) (r.removeNth v)) = _
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
      smul_add, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [add_comm, smul_smul, smul_eq_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
  have h0 : ∑ r : Fin (d + 1), ((-1 : ℤ) ^ (r : ℕ)) • fderiv ℝ α x (v r) (r.removeNth v) = 0 := by
    have hv := congrArg (fun η : E [⋀^Fin (d + 1)]→L[ℝ] ℝ ↦ η v) hclosed
    simpa only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] using hv
  rw [h0, zero_smul, zero_add]

private theorem extDeriv_sum_gen {E W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ}
    (s : Finset ι) (f : ι → E → E [⋀^Fin d]→L[ℝ] W) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    extDeriv (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, extDeriv (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      ext v
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert a s ha ih =>
      have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
      have hfs : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x :=
        DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
        funext fun y ↦ Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, extDeriv_fun_add hfa hfs,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Ambient `W`-valued `d`-form lifting `ξ : ProdFormSpace F₀ N W d` to `ArchHermSpace F₀ N`
(`\label{def:br-pfl-lift}`). -/
@[expose]
def liftProdFormAmb (hN : 1 ≤ N)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (d : ℕ)
    (ξ : ProdFormSpace F₀ N W d) (P : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] W :=
  ((d.factorial : ℝ)⁻¹) •
    ∑ I : Fin d → ProdSymIdx F₀ N,
      (wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P)).smulRight (orbitAmb hN ρ (ξ I) P)

/-- Equivariant `W`-valued `RoughForm` lifting `ξ : ProdFormSpace F₀ N W d` to `ArchPosCone F₀ N`
(`\label{def:br-pfl-lift}`). -/
@[expose]
def liftProdForm (hN : 1 ≤ N)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (d : ℕ)
    (ξ : ProdFormSpace F₀ N W d) :
    RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) W d :=
  fun P ↦ liftProdFormAmb hN ρ d ξ P.1

/-- Direct coframe evaluation formula for `liftProdFormAmb` on alternating `ξ ∈ prodFormSub ρ d`
(`\label{prop:br-pfl-eval}`). -/
theorem liftProdFormAmb_apply (hN : 1 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W} {d : ℕ}
    {ξ : ProdFormSpace F₀ N W d} (hξ : ξ ∈ prodFormSub ρ d)
    (P : ArchPosCone F₀ N) (v : Fin d → ArchHermSpace F₀ N) :
    liftProdFormAmb hN ρ d ξ P.1 v =
      ρ (projSL hN P) (∑ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) • ξ I) := by
  unfold liftProdFormAmb
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, orbitAmb_eq, wedgeOneAlt_apply_eq_perm_sum]
  have h1 : ∀ I : Fin d → ProdSymIdx F₀ N,
      (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin d, cartanOneFormAmb (I i) P.1 (fun _ ↦ v (σ i))) • ρ (projSL hN P) (ξ I) =
      ∑ σ : Equiv.Perm (Fin d),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, cartanCoordCLM (I i) P.1 (v (σ i))) •
          ρ (projSL hN P) (ξ I) := fun I ↦ by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ ↦ rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hσ_eq : ∀ σ : Equiv.Perm (Fin d),
      ∑ I : Fin d → ProdSymIdx F₀ N,
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, cartanCoordCLM (I i) P.1 (v (σ i))) •
          ρ (projSL hN P) (ξ I) =
      ρ (projSL hN P) (∑ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) • ξ I) := fun σ ↦ by
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (ProdSymIdx F₀ N))) _ _ fun I ↦ ?_
    change (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, cartanCoordCLM (I i) P.1 (v (σ i))) •
        ρ (projSL hN P) (ξ I) =
      ρ (projSL hN P)
        ((∏ i : Fin d, cartanCoordCLM (I (σ.symm i)) P.1 (v i)) • ξ (I ∘ σ.symm))
    have hprod : ∏ i : Fin d, cartanCoordCLM (I (σ.symm i)) P.1 (v i) =
        ∏ i : Fin d, cartanCoordCLM (I i) P.1 (v (σ i)) := by
      refine Fintype.prod_equiv σ.symm _ _ fun i ↦ by simp
    have hs : ((Equiv.Perm.sign σ.symm : ℤ) : ℝ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [show σ.symm = σ⁻¹ from rfl, map_inv, Int.units_inv_eq_self]
    rw [hprod, hξ.1 σ.symm I, hs, map_smul, map_smul, smul_smul, mul_comm]
  simp_rw [hσ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]

/-- Exact `ArchProd`-equivariance of `liftProdFormAmb` (`\label{prop:br-pfl-equiv}`). -/
theorem liftProdFormAmb_archConeAct (hN : 1 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W} {d : ℕ}
    {ξ : ProdFormSpace F₀ N W d} (hξ : ξ ∈ prodFormSub ρ d)
    (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) :
    (liftProdFormAmb hN ρ d ξ (archConeAct g P).1).compContinuousLinearMap (archHermAct g) =
      (ρ g).compContinuousAlternatingMap (liftProdFormAmb hN ρ d ξ P.1) := by
  ext v
  change liftProdFormAmb hN ρ d ξ (archConeAct g P).1 (fun i ↦ archHermAct g (v i)) =
    ρ g (liftProdFormAmb hN ρ d ξ P.1 v)
  rw [liftProdFormAmb_apply hN hξ (archConeAct g P), liftProdFormAmb_apply hN hξ P,
    projSL_archConeAct hN g P]
  let k := polarFactor hN g P
  let hk := polarFactor_isUnitary hN g P
  rw [rep_mul_apply, rep_mul_apply]
  congr 2
  have hexp : ∑ J : Fin d → ProdSymIdx F₀ N,
      (∏ i : Fin d, cartanCoordCLM (J i) (archConeAct g P).1 (archHermAct g (v i))) • ξ J =
      ρ k (∑ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) • ξ I) := by
    have hprod : ∀ J : Fin d → ProdSymIdx F₀ N,
        ∏ i : Fin d, cartanCoordCLM (J i) (archConeAct g P).1 (archHermAct g (v i)) =
          ∑ I : Fin d → ProdSymIdx F₀ N,
            (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) *
              (∏ i : Fin d, conjMatProd k hk (I i) (J i)) := fun J ↦ by
      simp_rw [cartanCoordCLM_archConeAct hN g P]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_mul_distrib
    simp_rw [hprod, Finset.sum_smul]
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [map_smul, hξ.2 k hk I, Finset.smul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ (smul_smul _ _ _).symm
  rw [hexp, ← rep_mul_apply, inv_mul_cancel, rep_one_apply]

/-- Placewise scaling invariance of `liftProdFormAmb` (`\label{prop:br-pfl-equiv}`). -/
theorem liftProdFormAmb_scale (hN : 1 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W} {d : ℕ}
    {ξ : ProdFormSpace F₀ N W d} (hξ : ξ ∈ prodFormSub ρ d)
    {cR : RealPlace F₀ → ℝ} {cC : ComplexPlace F₀ → ℝ}
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (P : ArchPosCone F₀ N) :
    (liftProdFormAmb hN ρ d ξ (archConeScale cR cC hcR hcC P).1).compContinuousLinearMap
        (archHermScaleCLM cR cC) =
      liftProdFormAmb hN ρ d ξ P.1 := by
  ext v
  change liftProdFormAmb hN ρ d ξ (archConeScale cR cC hcR hcC P).1
      (fun i ↦ archHermScaleCLM cR cC (v i)) =
    liftProdFormAmb hN ρ d ξ P.1 v
  rw [liftProdFormAmb_apply hN hξ (archConeScale cR cC hcR hcC P), liftProdFormAmb_apply hN hξ P,
    projSL_archConeScale hN hcR hcC P]
  refine congrArg (ρ (projSL hN P)) (Finset.sum_congr rfl fun I _ ↦ ?_)
  refine congrArg (· • ξ I) (Finset.prod_congr rfl fun i _ ↦ ?_)
  exact cartanCoordCLM_scale cR cC hcR hcC P (v i) (I i)

/-- Linearity of `liftProdFormAmb` in `ξ` (`\label{prop:br-pfl-norm}`). -/
theorem liftProdFormAmb_sub (hN : 1 ≤ N)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (d : ℕ)
    (ξ₁ ξ₂ : ProdFormSpace F₀ N W d) (P : ArchPosCone F₀ N) :
    liftProdFormAmb hN ρ d (ξ₁ - ξ₂) P.1 =
      liftProdFormAmb hN ρ d ξ₁ P.1 - liftProdFormAmb hN ρ d ξ₂ P.1 := by
  ext v
  unfold liftProdFormAmb
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply, orbitAmb_eq,
    PiLp.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]

/-- Pointwise operator-norm bound on `liftProdFormAmb` with continuous weight on `ArchPosCone F₀ N`
(`\label{prop:br-pfl-norm}`). -/
theorem liftProdFormAmb_norm_le (hN : 1 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W} (hunit : ρ.IsUnitary) (d : ℕ)
    (ξ : ProdFormSpace F₀ N W d) (P : ArchPosCone F₀ N) :
    ‖liftProdFormAmb hN ρ d ξ P.1‖ ≤
      ((d.factorial : ℝ)⁻¹ *
        ∑ I : Fin d → ProdSymIdx F₀ N,
          ‖wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P.1)‖) * ‖ξ‖ := by
  unfold liftProdFormAmb
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  rw [orbitAmb_eq]
  refine (ContinuousAlternatingMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v ↦ ?_)
  simp only [ContinuousAlternatingMap.smulRight_apply, norm_smul, Real.norm_eq_abs,
    hunit.norm_map (projSL hN P)]
  calc |wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P.1) v| * ‖ξ I‖
      ≤ (‖wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P.1)‖ * ∏ i, ‖v i‖) * ‖ξ‖ :=
        mul_le_mul ((wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P.1)).le_opNorm v)
          (PiLp.norm_apply_le ξ I) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    _ = ‖wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P.1)‖ * ‖ξ‖ * ∏ i, ‖v i‖ := by ring

/-- `C¹` regularity of `liftProdFormAmb` on `archPosConeOpens F₀ N` for Gårding forms
(`\label{prop:br-pfl-smooth}`). -/
theorem contDiffOn_liftProdFormAmb (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {d : ℕ}
    {ξ : ProdFormSpace F₀ N W d} (hg : IsGardingProdForm μR μC ρ d ξ) :
    ContDiffOn ℝ 1 (liftProdFormAmb hN ρ d ξ) (archPosConeOpens F₀ N) := by
  unfold liftProdFormAmb
  refine (ContDiffOn.sum fun I _ ↦ ?_).const_smul ((d.factorial : ℝ)⁻¹)
  have hα : ContDiffOn ℝ 1 (fun P ↦ wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P))
      (archPosConeOpens F₀ N) :=
    contDiffOn_wedgeOneAlt fun i ↦ (contDiffOn_cartanOneFormAmb (I i)).of_le (by simp)
  have hF : ContDiffOn ℝ 1 (orbitAmb hN ρ (ξ I)) (archPosConeOpens F₀ N) :=
    (contDiffOn_garding_orbit hN μR μC hunit hsc (hg I)).1
  exact ((altSmulRightCLM (E := ArchHermSpace F₀ N) (W := W) d).contDiff.comp_contDiffOn
    hα).clm_apply hF

/-- `C¹` manifold smoothness (`IsSmoothForm 1`) of `liftProdForm` for Gårding forms
(`\label{prop:br-pfl-smooth}`). -/
theorem isSmoothForm_liftProdForm (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {d : ℕ}
    {ξ : ProdFormSpace F₀ N W d} (hg : IsGardingProdForm μR μC ρ d ξ) :
    IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (liftProdForm hN ρ d ξ) :=
  (isSmoothForm_opens_iff (fun _ ↦ rfl)).mpr (contDiffOn_liftProdFormAmb hN μR μC hunit hsc hg)

/-- Basepoint Maurer–Cartan identity `extDeriv (liftProdFormAmb ξ) I₀ = liftProdFormAmb (d ξ) I₀`
(`\label{thm:br-pfl-mc}`). -/
theorem extDeriv_liftProdFormAmb_basepoint (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {d : ℕ}
    {ξ : ProdFormSpace F₀ N W d} (hξ : ξ ∈ prodFormSub ρ d)
    (hg : IsGardingProdForm μR μC ρ d ξ) :
    extDeriv (liftProdFormAmb hN ρ d ξ) (archConeBasepoint F₀ N).1 =
      liftProdFormAmb hN ρ (d + 1) (extProd ρ d ξ) (archConeBasepoint F₀ N).1 := by
  let x₀ := (archConeBasepoint F₀ N).1
  have hmem : (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ∈ 𝓝 x₀ :=
    (archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2
  have hterm_diff : ∀ I : Fin d → ProdSymIdx F₀ N,
      DifferentiableAt ℝ (fun P ↦ (wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P)).smulRight
        (orbitAmb hN ρ (ξ I) P)) x₀ := fun I ↦ by
    have hα : ContDiffOn ℝ 1 (fun P ↦ wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P))
        (archPosConeOpens F₀ N) :=
      contDiffOn_wedgeOneAlt fun i ↦ (contDiffOn_cartanOneFormAmb (I i)).of_le (by simp)
    have hF : ContDiffOn ℝ 1 (orbitAmb hN ρ (ξ I)) (archPosConeOpens F₀ N) :=
      (contDiffOn_garding_orbit hN μR μC hunit hsc (hg I)).1
    exact ((((altSmulRightCLM (E := ArchHermSpace F₀ N) (W := W) d).contDiff.comp_contDiffOn
      hα).clm_apply hF).contDiffAt hmem).differentiableAt one_ne_zero
  ext v
  rw [liftProdFormAmb_apply hN (extProd_mem μR μC hunit hsc hξ hg) (archConeBasepoint F₀ N),
    projSL_basepoint, rep_one_apply]
  have hsm : extDeriv (liftProdFormAmb hN ρ d ξ) x₀ =
      ((d.factorial : ℝ)⁻¹) • ∑ I : Fin d → ProdSymIdx F₀ N,
        extDeriv (fun P ↦ (wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P)).smulRight
          (orbitAmb hN ρ (ξ I) P)) x₀ := by
    change extDeriv (((d.factorial : ℝ)⁻¹) • fun P ↦ ∑ I : Fin d → ProdSymIdx F₀ N,
      (wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P)).smulRight (orbitAmb hN ρ (ξ I) P)) x₀ = _
    rw [extDeriv_smul]
    congr 1
    exact extDeriv_sum_gen Finset.univ _ x₀ fun I _ ↦ hterm_diff I
  rw [hsm]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
  have hterm_eval : ∀ I : Fin d → ProdSymIdx F₀ N,
      extDeriv (fun P ↦ (wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P)).smulRight
        (orbitAmb hN ρ (ξ I) P)) x₀ v =
      ∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) •
        (wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) x₀) (r.removeNth v) •
          ∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) • lieDerivSym ρ α (ξ I)) := fun I ↦ by
    have hα : DifferentiableAt ℝ (fun P ↦ wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P)) x₀ :=
      ((contDiffOn_wedgeOneAlt fun i ↦
        (contDiffOn_cartanOneFormAmb (I i)).of_le (by simp)).contDiffAt
          hmem).differentiableAt one_ne_zero
    have hF_pair := contDiffOn_garding_orbit hN μR μC hunit hsc (hg I)
    have hF : DifferentiableAt ℝ (orbitAmb hN ρ (ξ I)) x₀ :=
      (hF_pair.1.contDiffAt hmem).differentiableAt one_ne_zero
    rw [extDeriv_smulRight_of_closed hα hF (extDeriv_wedgeOneAlt_cartan_basepoint I) v]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hF_pair.2 (v r)]
  simp_rw [hterm_eval]
  rw [Finset.sum_comm, Finset.smul_sum]
  have hr_term : ∀ r : Fin (d + 1),
      ((d.factorial : ℝ)⁻¹) • ∑ I : Fin d → ProdSymIdx F₀ N,
        ((-1 : ℝ) ^ (r : ℕ)) •
          (wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) x₀) (r.removeNth v) •
            ∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) • lieDerivSym ρ α (ξ I)) =
      ∑ J : Fin (d + 1) → ProdSymIdx F₀ N,
        (∏ k : Fin (d + 1), cartanCoordCLM (J k) x₀ (v k)) •
          (((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (J r) (ξ (J ∘ r.succAbove))) := fun r ↦ by
    have hcollapse : ((d.factorial : ℝ)⁻¹) • ∑ I : Fin d → ProdSymIdx F₀ N,
        (wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) x₀) (r.removeNth v)) •
          (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) • lieDerivSym ρ α (ξ I)) =
        ∑ I : Fin d → ProdSymIdx F₀ N,
          (∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove i))) •
            (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) • lieDerivSym ρ α (ξ I)) := by
      simp_rw [wedgeOneAlt_apply_eq_perm_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      have hσ_eq : ∀ σ : Equiv.Perm (Fin d),
          ∑ I : Fin d → ProdSymIdx F₀ N,
            (((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ i : Fin d, cartanOneFormAmb (I i) x₀ (fun _ ↦ r.removeNth v (σ i))) •
              (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) • lieDerivSym ρ α (ξ I)) =
          ∑ I : Fin d → ProdSymIdx F₀ N,
            (∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove i))) •
              (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) • lieDerivSym ρ α (ξ I)) :=
        fun σ ↦ by
          refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (ProdSymIdx F₀ N))) _ _
            fun I ↦ ?_
          change (((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove (σ i)))) •
              (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) • lieDerivSym ρ α (ξ I)) =
            (∏ i : Fin d, cartanCoordCLM (I (σ.symm i)) x₀ (v (r.succAbove i))) •
              (∑ α : ProdSymIdx F₀ N,
                cartanCoordCLM α x₀ (v r) • lieDerivSym ρ α (ξ (I ∘ σ.symm)))
          have hprod : ∏ i : Fin d, cartanCoordCLM (I (σ.symm i)) x₀ (v (r.succAbove i)) =
              ∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove (σ i))) :=
            Fintype.prod_equiv σ.symm _ _ fun i ↦ by simp
          have hs : ((Equiv.Perm.sign σ.symm : ℤ) : ℝ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
            rw [show σ.symm = σ⁻¹ from rfl, map_inv, Int.units_inv_eq_self]
          rw [hprod, hξ.1 σ.symm I, hs]
          simp_rw [lieDerivSym_lin_smul μR μC hunit hsc _ _ (hg I),
            smul_comm (cartanCoordCLM _ x₀ (v r)) ((Equiv.Perm.sign σ : ℤ) : ℝ),
            ← Finset.smul_sum, smul_smul, mul_comm]
      simp_rw [hσ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]
    rw [← Finset.smul_sum, smul_comm, hcollapse, Finset.smul_sum]
    have hbi := Fintype.sum_equiv (insertNthEquiv (α := ProdSymIdx F₀ N) r)
      (fun p : ProdSymIdx F₀ N × (Fin d → ProdSymIdx F₀ N) ↦
        (∏ k : Fin (d + 1),
            cartanCoordCLM (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 k) x₀ (v k)) •
          (((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ p.1 (ξ p.2)))
      (fun J : Fin (d + 1) → ProdSymIdx F₀ N ↦
        (∏ k : Fin (d + 1), cartanCoordCLM (J k) x₀ (v k)) •
          (((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (J r) (ξ (J ∘ r.succAbove))))
      (fun p ↦ by
        have hsame : r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 r = p.1 :=
          Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N) r p.1 p.2
        have hcomp : r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 ∘ r.succAbove = p.2 :=
          funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ProdSymIdx F₀ N) r p.1 p.2 i
        change (∏ k : Fin (d + 1),
              cartanCoordCLM (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 k) x₀ (v k)) •
            (((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ p.1 (ξ p.2)) =
          (∏ k : Fin (d + 1),
              cartanCoordCLM (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 k) x₀ (v k)) •
            (((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ
              (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 r)
              (ξ (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 ∘ r.succAbove)))
        rw [hsame, hcomp])
    rw [← hbi, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hprod : ∏ k : Fin (d + 1),
          cartanCoordCLM (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) α I k) x₀ (v k) =
        cartanCoordCLM α x₀ (v r) *
          ∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove i)) := by
      rw [Fin.prod_univ_succAbove _ r, Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N)]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ProdSymIdx F₀ N)]
    rw [hprod, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hr_term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Finset.smul_sum]; rfl

/-- Global Maurer–Cartan identity `extDeriv (liftProdFormAmb ξ) P = liftProdFormAmb (d ξ) P` at
every point `P : ArchPosCone F₀ N` (`\label{thm:br-pfl-mc}`). -/
theorem extDeriv_liftProdFormAmb (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {d : ℕ}
    {ξ : ProdFormSpace F₀ N W d} (hξ : ξ ∈ prodFormSub ρ d)
    (hg : IsGardingProdForm μR μC ρ d ξ) (P : ArchPosCone F₀ N) :
    extDeriv (liftProdFormAmb hN ρ d ξ) P.1 =
      liftProdFormAmb hN ρ (d + 1) (extProd ρ d ξ) P.1 := by
  let g := projSL hN P
  let cR : RealPlace F₀ → ℝ := fun w ↦ (RCLike.re (P.1.1 w).1.det) ^ (1 / (N : ℝ))
  let cC : ComplexPlace F₀ → ℝ := fun w ↦ (RCLike.re (P.1.2 w).1.det) ^ (1 / (N : ℝ))
  have hcR : ∀ w, 0 < cR w := fun w ↦
    Real.rpow_pos_of_pos (posDef_re_det_pos (cone_posDef_real P w)).1 _
  have hcC : ∀ w, 0 < cC w := fun w ↦
    Real.rpow_pos_of_pos (posDef_re_det_pos (cone_posDef_cpx P w)).1 _
  let T : ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
    (archHermScaleCLM cR cC).comp (archHermAct g)
  let Tinv : ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
    (archHermAct g⁻¹).comp (archHermScaleCLM (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹))
  have hact_inv : ∀ V : ArchHermSpace F₀ N, archHermAct g (archHermAct g⁻¹ V) = V := by
    have hev : ((archHermAct g).comp (archHermAct g⁻¹) :
          ArchHermSpace F₀ N → ArchHermSpace F₀ N) =ᶠ[𝓝 (archConeBasepoint F₀ N).1] id :=
      Filter.eventually_of_mem ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2)
        fun Q hQ ↦ by
          change archHermAct g (archHermAct g⁻¹ Q) = Q
          rw [← coe_archConeAct g⁻¹ ⟨Q, hQ⟩, ← coe_archConeAct g (archConeAct g⁻¹ ⟨Q, hQ⟩),
            ← archConeAct_mul, mul_inv_cancel, archConeAct_one]
    have hclm : (archHermAct g).comp (archHermAct g⁻¹) = ContinuousLinearMap.id ℝ _ := by
      rw [← ((archHermAct g).comp (archHermAct g⁻¹)).hasFDerivAt.fderiv, hev.fderiv_eq,
        (hasFDerivAt_id _).fderiv]
    exact fun V ↦ congrArg (fun L : ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N ↦ L V) hclm
  have hT_inv : ∀ V, T (Tinv V) = V := fun V ↦ by
    dsimp only [T, Tinv]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hact_inv,
      archHermScaleCLM_inv_comp (fun w ↦ (hcR w).ne') (fun w ↦ (hcC w).ne')]
  have hT_base : T (archConeBasepoint F₀ N).1 = P.1 := by
    dsimp only [T]
    rw [ContinuousLinearMap.comp_apply, ← coe_archConeAct g (archConeBasepoint F₀ N)]
    exact archConeScale_archConeAct_projSL_basepoint hN P
  have hT_pull : ∀ {m : ℕ} {η : ProdFormSpace F₀ N W m} (hη : η ∈ prodFormSub ρ m)
      (Q : ArchPosCone F₀ N),
      (liftProdFormAmb hN ρ m η (T Q.1)).compContinuousLinearMap T =
        (ρ g).compContinuousAlternatingMap (liftProdFormAmb hN ρ m η Q.1) := fun {m η} hη Q ↦ by
    have hTQ : T Q.1 = (archConeScale cR cC hcR hcC (archConeAct g Q)).1 := by
      change archHermScaleCLM cR cC (archHermAct g Q.1) =
        archHermScaleCLM cR cC (archConeAct g Q).1
      rw [coe_archConeAct g Q]
    rw [hTQ]
    ext v
    have h1 := congrArg (fun α ↦ α (fun i ↦ archHermAct g (v i)))
      (liftProdFormAmb_scale hN hη hcR hcC (archConeAct g Q))
    have h2 := congrArg (fun α ↦ α v) (liftProdFormAmb_archConeAct hN hη g Q)
    change liftProdFormAmb hN ρ m η (archConeScale cR cC hcR hcC (archConeAct g Q)).1
        (fun i ↦ archHermScaleCLM cR cC (archHermAct g (v i))) =
      ρ g (liftProdFormAmb hN ρ m η Q.1 v)
    exact h1.trans h2
  have hcd := contDiffOn_liftProdFormAmb hN μR μC hunit hsc hg
  have hdiff_P : DifferentiableAt ℝ (liftProdFormAmb hN ρ d ξ) (T (archConeBasepoint F₀ N).1) :=
    hT_base.symm ▸ (hcd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
      one_ne_zero
  have hdiff_0 : DifferentiableAt ℝ (liftProdFormAmb hN ρ d ξ) (archConeBasepoint F₀ N).1 :=
    (hcd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
      (archConeBasepoint F₀ N).2)).differentiableAt one_ne_zero
  have hev : (fun Q ↦ (liftProdFormAmb hN ρ d ξ (T Q)).compContinuousLinearMap T) =ᶠ[
      𝓝 (archConeBasepoint F₀ N).1]
      fun Q ↦ (ρ g).compContinuousAlternatingMap (liftProdFormAmb hN ρ d ξ Q) :=
    Filter.eventually_of_mem ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2)
      fun Q hQ ↦ hT_pull hξ ⟨Q, hQ⟩
  have hpull_eq :
      (extDeriv (liftProdFormAmb hN ρ d ξ) P.1).compContinuousLinearMap T =
        (liftProdFormAmb hN ρ (d + 1) (extProd ρ d ξ) P.1).compContinuousLinearMap T := by
    calc (extDeriv (liftProdFormAmb hN ρ d ξ) P.1).compContinuousLinearMap T
        = (extDeriv (liftProdFormAmb hN ρ d ξ)
            (T (archConeBasepoint F₀ N).1)).compContinuousLinearMap
            T := by rw [hT_base]
      _ = extDeriv (fun Q ↦ (liftProdFormAmb hN ρ d ξ (T Q)).compContinuousLinearMap T)
            (archConeBasepoint F₀ N).1 := (T.extDeriv_pullback hdiff_P).symm
      _ = extDeriv (fun Q ↦ (ρ g).compContinuousAlternatingMap (liftProdFormAmb hN ρ d ξ Q))
            (archConeBasepoint F₀ N).1 := hev.extDeriv_eq
      _ = (ρ g).compContinuousAlternatingMap
            (extDeriv (liftProdFormAmb hN ρ d ξ) (archConeBasepoint F₀ N).1) :=
            (ρ g).extDeriv_compContinuousAlternatingMap hdiff_0
      _ = (ρ g).compContinuousAlternatingMap
            (liftProdFormAmb hN ρ (d + 1) (extProd ρ d ξ) (archConeBasepoint F₀ N).1) := by
            rw [extDeriv_liftProdFormAmb_basepoint hN μR μC hunit hsc hξ hg]
      _ = (liftProdFormAmb hN ρ (d + 1) (extProd ρ d ξ) P.1).compContinuousLinearMap T := by
            rw [← hT_base, ← hT_pull (extProd_mem μR μC hunit hsc hξ hg) (archConeBasepoint F₀ N)]
  ext v
  have hv := congrArg (fun α ↦ α (fun i ↦ Tinv (v i))) hpull_eq
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hv
  have heq : (⇑T ∘ fun i ↦ Tinv (v i)) = v := funext fun i ↦ hT_inv (v i)
  rwa [heq] at hv

/-- Manifold Maurer–Cartan identity `mextDeriv (liftProdForm ξ) P = liftProdForm (d ξ) P` on
`ArchPosCone F₀ N` (`\label{thm:br-pfl-mc}`). -/
theorem mextDeriv_liftProdForm (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {d : ℕ}
    {ξ : ProdFormSpace F₀ N W d} (hξ : ξ ∈ prodFormSub ρ d)
    (hg : IsGardingProdForm μR μC ρ d ξ) (P : ArchPosCone F₀ N) :
    mextDeriv (liftProdForm hN ρ d ξ) P = liftProdForm hN ρ (d + 1) (extProd ρ d ξ) P :=
  (mextDeriv_opens_eq_extDeriv (fun _ ↦ rfl) P).trans
    (extDeriv_liftProdFormAmb hN μR μC hunit hsc hξ hg P)

end EquivariantLift

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `liftProdFormAmb` and `liftProdFormAmb_apply`
(`\label{prop:br-pfl-ground}`). -/
theorem ground_prod_form_lift (ρ : ContRepresentation ℝ (ArchProd ℚ 12) ℝ) :
    liftProdFormAmb (F₀ := ℚ) (N := 12) (by omega) ρ 2 (0 : ProdFormSpace ℚ 12 ℝ 2)
        (archConeBasepoint ℚ 12).1 = 0 := by
  ext v
  rw [liftProdFormAmb_apply (by omega) (Submodule.zero_mem _)]
  simp

end PaperLib.Algebra.KTheory.BorelRegulator.ProdFormLift

end
