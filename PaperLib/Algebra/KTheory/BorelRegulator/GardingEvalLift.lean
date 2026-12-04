/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.GardingDiff
public import PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Pointwise Gårding Form Lift, Maurer–Cartan Identity, and `piNorm` Homotopy

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`GardingDiff`, `GardingRep`, `ProdFormLift`, and `VoronoiCechComplex`, the smooth real-valued
form realization of Gårding `L²` forms and the determinant-`1` homotopy on `ArchPosCone F₀ N`:

1. **Real-Valued Form Lift (`evalProdForm`) & Exact Maurer–Cartan Law**:
   lifts every Gårding `d`-form `ξ ∈ prodFormSub (fundKoopman) d` to a `C¹` `congElem`-invariant
   placewise scale-invariant real `d`-form `evalProdForm` on `ArchPosCone F₀ N` satisfying
   `frameEvalProdFun (evalProdFormAmb ξ) I = gardingRep (ξ I)` identically and
   `mextDeriv (evalProdForm ξ) = evalProdForm (extProd (fundKoopman) d ξ)` everywhere.
2. **Determinant-`1` Pullback `piNormForm` & Straight-Line Homotopy**:
   proves via `TauCeti.homotopyOperator` that pulling back a closed `C¹` `congElem`-invariant
   `(r + 1)`-form along `piNorm hN` preserves `frameEvalProdFun` identically and shifts
   `cochainOfRoughFormCong` by an explicit `congElem`-coboundary.
-/

public noncomputable section

open Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.GardingDiff
open PaperLib.Algebra.KTheory.BorelRegulator.GardingOrbit
open PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open PaperLib.Algebra.KTheory.BorelRegulator.HigherSiegelMoment
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFormBridge
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFrameEval
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.ProdFormLift
open PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
open PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelKoopmanShapiro
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open TauCeti
open scoped BigOperators ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix
  MatrixGroups Matrix.Norms.L2Operator MatrixOrder NNReal NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.GardingEvalLift

/-! ### 2. Real-Valued Form Lift (`evalProdForm`) & Exact Maurer–Cartan Identity -/

section EvalProdForm

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

private theorem mfderiv_openSubmanifold_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : TopologicalSpace.Opens E} {f : U → U} {A : E → E} {L : E →L[ℝ] E} {x : U}
    (hcomp : ∀ y : U, (f y : E) = A y.1) (hA : HasFDerivAt A L x.1)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v : E) = L (v : E) := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)),
    show (Subtype.val : U → E) ∘ f = A ∘ Subtype.val from funext hcomp,
    Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)),
    mfderiv_eq_fderiv, hA.fderiv]; rfl

private theorem isGardingProdForm_extProd
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {d : ℕ} {ξ : ProdFormSpace F₀ N W d}
    (hg : IsGardingProdForm μR μC ρ d ξ) :
    IsGardingProdForm μR μC ρ (d + 1) (extProd ρ d ξ) := fun I ↦ by
  change (∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (I r) (ξ (I ∘ r.succAbove))) ∈
    gardingProdSub μR μC ρ
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
    (gardingProd_lieDerivSym μR μC hunit hsc (I r) (hg (I ∘ r.succAbove)))

/-- Shifted ambient real-valued `d`-form on `ArchHermSpace F₀ N` associated to a Gårding `d`-form
`ξ` and left translation `g : ArchProd F₀ N` (`\label{def:br-gel-eval}`). -/
@[expose]
def evalProdFormShifted (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) (d : ℕ) (g : ArchProd F₀ N)
    (ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d)
    (P : ArchHermSpace F₀ N) : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ :=
  ((d.factorial : ℝ)⁻¹) • ∑ I : Fin d → ProdSymIdx F₀ N,
    gardingRep (by omega) μR μC C (haar_cong_fund hN (archProdHaar μR μC) C) (ξ I)
        (g * projSLAmb (by omega) P) •
      wedgeOneAlt d fun i ↦ cartanOneFormAmb (I i) P

/-- Ambient real-valued `d`-form lift `evalProdFormAmb` (`g = 1`) (`\label{def:br-gel-eval}`). -/
@[expose]
def evalProdFormAmb (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) (d : ℕ)
    (ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d) :
    ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ :=
  evalProdFormShifted hN μR μC C d 1 ξ

/-- Real-valued manifold `d`-form lift `evalProdForm` on `ArchPosCone F₀ N`
(`\label{def:br-gel-eval}`). -/
@[expose]
def evalProdForm (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) (d : ℕ)
    (ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d) :
    RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d :=
  fun P ↦ evalProdFormAmb hN μR μC C d ξ P.1

theorem evalProdFormShifted_apply (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ} (g : ArchProd F₀ N)
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) d)
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ)
    (P : ArchPosCone F₀ N) (v : Fin d → ArchHermSpace F₀ N) :
    evalProdFormShifted hN μR μC C d g ξ P.1 v =
      gardingRep (by omega) μR μC C (haar_cong_fund hN (archProdHaar μR μC) C)
        (∑ I : Fin d → ProdSymIdx F₀ N, (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) • ξ I)
        (g * projSL (by omega) P) := by
  let hN1 : 1 ≤ N := by omega
  let hfin := haar_cong_fund hN (archProdHaar (F₀ := F₀) (N := N) μR μC) C
  unfold evalProdFormShifted
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, projSLAmb_eq hN1 P,
    wedgeOneAlt_apply_eq_perm_sum]
  rw [show (∑ I : Fin d → ProdSymIdx F₀ N,
      gardingRep (by omega) μR μC C hfin (ξ I) (g * projSL hN1 P) *
        ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin d, cartanOneFormAmb (I i) P.1 (fun _ ↦ v (σ i))) =
    ∑ σ : Equiv.Perm (Fin d), ∑ I : Fin d → ProdSymIdx F₀ N,
      gardingRep (by omega) μR μC C hfin (ξ I) (g * projSL hN1 P) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin d, cartanOneFormAmb (I i) P.1 (fun _ ↦ v (σ i))) by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm]
  have hrep_sum : gardingRep (by omega) μR μC C hfin
      (∑ I : Fin d → ProdSymIdx F₀ N, (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) • ξ I)
      (g * projSL hN1 P) =
      ∑ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) *
          gardingRep (by omega) μR μC C hfin (ξ I) (g * projSL hN1 P) := by
    rw [gardingRep_sum (by omega) μR μC C hfin _ _ (fun I _ ↦ Submodule.smul_mem _ _ (hg I)),
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun I _ ↦ by
      rw [gardingRep_smul (by omega) μR μC C hfin _ (hg I), Pi.smul_apply, smul_eq_mul]
  have hσ_eq : ∀ σ : Equiv.Perm (Fin d),
      ∑ I : Fin d → ProdSymIdx F₀ N,
        gardingRep (by omega) μR μC C hfin (ξ I) (g * projSL hN1 P) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin d, cartanOneFormAmb (I i) P.1 (fun _ ↦ v (σ i))) =
      ∑ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) *
          gardingRep (by omega) μR μC C hfin (ξ I) (g * projSL hN1 P) := fun σ ↦ by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (ProdSymIdx F₀ N))) _ _ fun I ↦ ?_
    change gardingRep (by omega) μR μC C hfin (ξ I) (g * projSL hN1 P) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, cartanCoordCLM (I i) P.1 (v (σ i))) =
      (∏ i : Fin d, cartanCoordCLM (I (σ.symm i)) P.1 (v i)) *
        gardingRep (by omega) μR μC C hfin (ξ (I ∘ σ.symm)) (g * projSL hN1 P)
    have hprod : ∏ i : Fin d, cartanCoordCLM (I (σ.symm i)) P.1 (v i) =
        ∏ i : Fin d, cartanCoordCLM (I i) P.1 (v (σ i)) :=
      Fintype.prod_equiv σ.symm _ _ fun i ↦ by simp
    have hs : ((Equiv.Perm.sign σ.symm : ℤ) : ℝ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [show σ.symm = σ⁻¹ from rfl, map_inv, Int.units_inv_eq_self]
    rw [hprod, hξ.1 σ.symm I, hs, gardingRep_smul (by omega) μR μC C hfin _ (hg I),
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun σ _ ↦ hσ_eq σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hrep_sum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)),
    one_mul]

/-- Exact `ArchProd`-equivariance: pulling back `evalProdFormAmb ξ` by `archConeAct g` equals
`evalProdFormShifted g ξ` (`\label{prop:br-gel-equiv}`). -/
theorem evalProdFormAmb_archConeAct_shifted (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ} (g : ArchProd F₀ N)
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) d)
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ)
    (Q : ArchPosCone F₀ N) :
    (evalProdFormAmb hN μR μC C d ξ (archConeAct g Q).1).compContinuousLinearMap (archHermAct g) =
      evalProdFormShifted hN μR μC C d g ξ Q.1 := by
  let hN1 : 1 ≤ N := by omega
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  let ρK := fundKoopman (by omega : 5 ≤ N) μ C
  ext v
  change evalProdFormShifted hN μR μC C d 1 ξ (archConeAct g Q).1 (fun i ↦ archHermAct g (v i)) =
    evalProdFormShifted hN μR μC C d g ξ Q.1 v
  rw [evalProdFormShifted_apply hN μR μC C 1 hξ hg (archConeAct g Q),
    evalProdFormShifted_apply hN μR μC C g hξ hg Q, one_mul, projSL_archConeAct hN1 g Q]
  let k := polarFactor hN1 g Q
  let hk := polarFactor_isUnitary hN1 g Q
  let u := ∑ I : Fin d → ProdSymIdx F₀ N, (∏ i : Fin d, cartanCoordCLM (I i) Q.1 (v i)) • ξ I
  have hu_g : u ∈ gardingProdSub μR μC ρK :=
    Submodule.sum_mem _ fun I _ ↦ Submodule.smul_mem _ _ (hg I)
  have hexp : ∑ J : Fin d → ProdSymIdx F₀ N,
      (∏ i : Fin d, cartanCoordCLM (J i) (archConeAct g Q).1 (archHermAct g (v i))) • ξ J =
      ρK k u := by
    have hprod : ∀ J : Fin d → ProdSymIdx F₀ N,
        ∏ i : Fin d, cartanCoordCLM (J i) (archConeAct g Q).1 (archHermAct g (v i)) =
          ∑ I : Fin d → ProdSymIdx F₀ N,
            (∏ i : Fin d, cartanCoordCLM (I i) Q.1 (v i)) *
              (∏ i : Fin d, conjMatProd k hk (I i) (J i)) := fun J ↦ by
      simp_rw [cartanCoordCLM_archConeAct hN1 g Q]
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun I _ ↦ Finset.prod_mul_distrib
    simp_rw [hprod, Finset.sum_smul]
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [map_smul, hξ.2 k hk I, Finset.smul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ (smul_smul _ _ _).symm
  have hku_g : ρK k u ∈ gardingProdSub μR μC ρK := by
    rw [← hexp]; exact Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _ _ (hg J)
  rw [hexp, gardingRep_koopman (by omega) μR μC C (haar_cong_fund hN μ C) k hu_g hku_g,
    inv_mul_cancel_right]

/-- Exact `congElem F₀ N`-invariance of `evalProdForm` (`\label{prop:br-gel-equiv}`). -/
theorem mpullback_evalProdForm_cong (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ}
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) d)
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ)
    (γ : congElem F₀ N) :
    TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (evalProdForm hN μR μC C d ξ) =
      evalProdForm hN μR μC C d ξ := by
  ext P v
  rw [TauCeti.mpullback_apply]
  have hmf : (fun i : Fin d ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct (archEmbed F₀ N γ.1.1)) P (v i)) =
      fun i ↦ archHermAct (archEmbed F₀ N γ.1.1) (v i) := funext fun i ↦
    mfderiv_openSubmanifold_apply (f := archConeAct (archEmbed F₀ N γ.1.1)) (coe_archConeAct _)
      (archHermAct (archEmbed F₀ N γ.1.1)).hasFDerivAt (v i)
  change evalProdFormAmb hN μR μC C d ξ (archConeAct (archEmbed F₀ N γ.1.1) P).1
      (fun i ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) P (v i)) =
    evalProdFormAmb hN μR μC C d ξ P.1 v
  rw [hmf]
  have hsh := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ ↦ α v)
    (evalProdFormAmb_archConeAct_shifted hN μR μC C (archEmbed F₀ N γ.1.1) hξ hg P)
  refine hsh.trans ?_
  unfold evalProdFormAmb evalProdFormShifted
  rw [one_mul]
  congr 1; congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_
  congr 1
  exact (gardingRep_spec (by omega) μR μC C (haar_cong_fund hN (archProdHaar μR μC) C)
    (hg I)).2.1 γ _

/-- Placewise scaling invariance of `evalProdFormAmb` (`\label{prop:br-gel-equiv}`). -/
theorem evalProdFormAmb_scale (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ}
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) d)
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ)
    {cR : RealPlace F₀ → ℝ} {cC : ComplexPlace F₀ → ℝ}
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (P : ArchPosCone F₀ N) :
    (evalProdFormAmb hN μR μC C d ξ (archConeScale cR cC hcR hcC P).1).compContinuousLinearMap
        (archHermScaleCLM cR cC) =
      evalProdFormAmb hN μR μC C d ξ P.1 := by
  ext v
  change evalProdFormShifted hN μR μC C d 1 ξ (archConeScale cR cC hcR hcC P).1
      (fun i ↦ archHermScaleCLM cR cC (v i)) =
    evalProdFormShifted hN μR μC C d 1 ξ P.1 v
  rw [evalProdFormShifted_apply hN μR μC C 1 hξ hg (archConeScale cR cC hcR hcC P),
    evalProdFormShifted_apply hN μR μC C 1 hξ hg P, projSL_archConeScale (by omega) hcR hcC P]
  refine congrArg (fun u ↦ gardingRep (by omega) μR μC C
      (haar_cong_fund hN (archProdHaar μR μC) C) u (1 * projSL (by omega) P))
    (Finset.sum_congr rfl fun I _ ↦ congrArg (· • ξ I)
      (Finset.prod_congr rfl fun i _ ↦ cartanCoordCLM_scale cR cC hcR hcC P (v i) (I i)))

/-- Exact frame evaluation identity: `frameEvalProdFun (evalProdFormAmb ξ) I q = gardingRep (ξ I) q`
for every `q : ArchProd F₀ N` (`\label{prop:br-gel-frame}`). -/
theorem frameEvalProdFun_evalProdForm (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ}
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) d)
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ)
    (I : Fin d → ProdSymIdx F₀ N) (q : ArchProd F₀ N) :
    frameEvalProdFun (evalProdFormAmb hN μR μC C d ξ) I q =
      gardingRep (by omega) μR μC C (haar_cong_fund hN (archProdHaar μR μC) C) (ξ I) q := by
  classical
  change evalProdFormAmb hN μR μC C d ξ (archConeAct q (archConeBasepoint F₀ N)).1
      (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) = _
  have harg : (fun i : Fin d ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) =
      fun i ↦ archHermAct q ((2 : ℝ) • prodSymElem (I i)) :=
    funext fun i ↦ (map_smul (archHermAct q) (2 : ℝ) _).symm
  rw [harg]
  have hsh := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ ↦
      α fun i ↦ (2 : ℝ) • prodSymElem (I i))
    (evalProdFormAmb_archConeAct_shifted hN μR μC C q hξ hg (archConeBasepoint F₀ N))
  refine hsh.trans ?_
  rw [evalProdFormShifted_apply hN μR μC C q hξ hg (archConeBasepoint F₀ N),
    projSL_basepoint, mul_one]
  refine congrArg (fun u ↦ gardingRep (by omega) μR μC C
      (haar_cong_fund hN (archProdHaar μR μC) C) u q) ?_
  rw [Finset.sum_eq_single I]
  · have h1 : ∏ i : Fin d, cartanCoordCLM (I i) (archConeBasepoint F₀ N).1
        ((2 : ℝ) • prodSymElem (I i)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        rw [map_smul, cartanCoordCLM_basepoint_prodSymElem]; simp
    rw [h1, one_smul]
  · intro J _ hne
    obtain ⟨i, hi⟩ : ∃ i, I i ≠ J i := by
      by_contra hall; push Not at hall; exact hne (funext fun i ↦ (hall i).symm)
    have h0 : ∏ r : Fin d, cartanCoordCLM (J r) (archConeBasepoint F₀ N).1
        ((2 : ℝ) • prodSymElem (I r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [map_smul, cartanCoordCLM_basepoint_prodSymElem]
        simp only [hi, ↓reduceIte, smul_zero])
    rw [h0, zero_smul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `C¹` regularity of `evalProdFormShifted` on `archPosConeOpens F₀ N`
(`\label{prop:br-gel-smooth}`). -/
theorem contDiffOn_evalProdFormShifted (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ} (g : ArchProd F₀ N)
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ) :
    ContDiffOn ℝ 1 (evalProdFormShifted hN μR μC C d g ξ) (archPosConeOpens F₀ N) := by
  unfold evalProdFormShifted
  refine (ContDiffOn.sum fun I _ ↦ ?_).const_smul _
  exact (contDiffOn_gardingRep_mul_projSL hN μR μC C (hg I) g).1.smul
    (contDiffOn_wedgeOneAlt fun i ↦ (contDiffOn_cartanOneFormAmb (I i)).of_le (by simp))

/-- `evalProdForm` is a `C¹` `d`-form on `ArchPosCone F₀ N` (`\label{prop:br-gel-smooth}`). -/
theorem isSmoothForm_evalProdForm (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ}
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ) :
    IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (evalProdForm hN μR μC C d ξ) :=
  (isSmoothForm_opens_iff (ω₀ := evalProdFormAmb hN μR μC C d ξ) (fun _ ↦ rfl)).mpr
    (contDiffOn_evalProdFormShifted hN μR μC C 1 hg)

private theorem extDeriv_sum_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (s : Finset ι) (f : ι → E → E [⋀^Fin d]→L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    extDeriv (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, extDeriv (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]; ext v
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs := DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
        funext fun y ↦ Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, extDeriv_fun_add hfa hfs,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem extDeriv_smul_of_closed_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → ℝ} {α : E → E [⋀^Fin d]→L[ℝ] ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hα : DifferentiableAt ℝ α x) (hclosed : extDeriv α x = 0)
    (v : Fin (d + 1) → E) :
    extDeriv (fun y ↦ f y • α y) x v =
      ∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) * (fderiv ℝ f x (v r) * α x (r.removeNth v)) := by
  have h1 : HasFDerivAt (fun y ↦ f y • α y)
      (f x • fderiv ℝ α x + (fderiv ℝ f x).smulRight (α x)) x := hf.hasFDerivAt.smul hα.hasFDerivAt
  rw [extDeriv, h1.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hcl :
      ∑ r : Fin (d + 1), ((-1 : ℤ) ^ (r : ℕ)) • (fderiv ℝ α x (v r)) (r.removeNth v) = 0 := by
    have h0 := congrArg (fun η : E [⋀^Fin (d + 1)]→L[ℝ] ℝ ↦ η v) hclosed
    simpa [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] using h0
  have hsplit : ∑ r : Fin (d + 1),
      ((-1 : ℤ) ^ (r : ℕ)) •
        ((f x • fderiv ℝ α x + (fderiv ℝ f x).smulRight (α x)) (v r)) (r.removeNth v) =
      f x * (∑ r : Fin (d + 1), ((-1 : ℤ) ^ (r : ℕ)) • (fderiv ℝ α x (v r)) (r.removeNth v)) +
      ∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) * (fderiv ℝ f x (v r) * α x (r.removeNth v)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]; ring
  rw [hsplit, hcl, mul_zero, zero_add]

private theorem extDeriv_evalProdFormShifted_basepoint (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ} (g : ArchProd F₀ N)
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) d)
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ) :
    extDeriv (evalProdFormShifted hN μR μC C d g ξ) (archConeBasepoint F₀ N).1 =
      evalProdFormShifted hN μR μC C (d + 1) g
        (extProd (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ)
        (archConeBasepoint F₀ N).1 := by
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  let hfin := haar_cong_fund hN μ C
  let ρK := fundKoopman (by omega : 5 ≤ N) μ C
  have hunit : ρK.IsUnitary := unitary_fundKoopman (by omega) μ C
  have hsc : ρK.IsJointlyContinuous := cont_fundKoopman hN μ C
  let x₀ := (archConeBasepoint F₀ N).1
  have hmem0 : x₀ ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    (archConeBasepoint F₀ N).2
  ext v
  rw [evalProdFormShifted_apply hN μR μC C g (extProd_mem μR μC hunit hsc hξ hg)
      (isGardingProdForm_extProd μR μC hunit hsc hg) (archConeBasepoint F₀ N) v,
    projSL_basepoint, mul_one]
  unfold evalProdFormShifted
  change (extDeriv ((d.factorial : ℝ)⁻¹ • fun P ↦ ∑ I : Fin d → ProdSymIdx F₀ N,
    gardingRep (by omega) μR μC C hfin (ξ I) (g * projSLAmb (by omega) P) •
      wedgeOneAlt d fun i ↦ cartanOneFormAmb (I i) P) x₀) v = _
  rw [extDeriv_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hdiff_t : ∀ I : Fin d → ProdSymIdx F₀ N,
      DifferentiableAt ℝ (fun P ↦
          gardingRep (by omega) μR μC C hfin (ξ I) (g * projSLAmb (by omega) P) •
        wedgeOneAlt d fun i ↦ cartanOneFormAmb (I i) P) x₀ := fun I ↦
    (((contDiffOn_gardingRep_mul_projSL hN μR μC C (hg I) g).1.smul
      (contDiffOn_wedgeOneAlt fun i ↦
        (contDiffOn_cartanOneFormAmb (I i)).of_le (by simp))).contDiffAt
        ((archPosConeOpens F₀ N).isOpen.mem_nhds hmem0)).differentiableAt one_ne_zero
  rw [extDeriv_sum_real Finset.univ _ x₀ (fun I _ ↦ hdiff_t I),
    ContinuousAlternatingMap.sum_apply]
  have hterm : ∀ I : Fin d → ProdSymIdx F₀ N,
      extDeriv (fun P ↦ gardingRep (by omega) μR μC C hfin (ξ I) (g * projSLAmb (by omega) P) •
          wedgeOneAlt d fun i ↦ cartanOneFormAmb (I i) P) x₀ v =
        ∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) *
          ((∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
              gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) *
            wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) x₀) (r.removeNth v)) := fun I ↦ by
    have hf := ((contDiffOn_gardingRep_mul_projSL hN μR μC C (hg I) g).1.contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds hmem0)).differentiableAt one_ne_zero
    have hα := ((contDiffOn_wedgeOneAlt fun i ↦
      (contDiffOn_cartanOneFormAmb (I i)).of_le (by simp)).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds hmem0)).differentiableAt one_ne_zero
    rw [extDeriv_smul_of_closed_real hf hα (extDeriv_wedgeOneAlt_cartan_basepoint I) v]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [(contDiffOn_gardingRep_mul_projSL hN μR μC C (hg I) g).2 (v r)]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hR_exp : gardingRep (by omega) μR μC C hfin
      (∑ J : Fin (d + 1) → ProdSymIdx F₀ N,
        (∏ k : Fin (d + 1), cartanCoordCLM (J k) x₀ (v k)) • extProd ρK d ξ J) g =
      ∑ r : Fin (d + 1), ∑ J : Fin (d + 1) → ProdSymIdx F₀ N,
        (∏ k : Fin (d + 1), cartanCoordCLM (J k) x₀ (v k)) *
          ((-1 : ℝ) ^ (r : ℕ) *
            gardingRep (by omega) μR μC C hfin
              (lieDerivSym ρK (J r) (ξ (J ∘ r.succAbove))) g) := by
    rw [gardingRep_sum (by omega) μR μC C hfin _ _ (fun J _ ↦ Submodule.smul_mem _ _
      (isGardingProdForm_extProd μR μC hunit hsc hg J)), Finset.sum_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [gardingRep_smul (by omega) μR μC C hfin _
        (isGardingProdForm_extProd μR μC hunit hsc hg J),
      Pi.smul_apply, smul_eq_mul]
    change _ * gardingRep (by omega) μR μC C hfin
      (∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρK (J r) (ξ (J ∘ r.succAbove))) g = _
    rw [gardingRep_sum (by omega) μR μC C hfin _ _ (fun r _ ↦ Submodule.smul_mem _ _
      (gardingProd_lieDerivSym μR μC hunit hsc _ (hg _))), Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [gardingRep_smul (by omega) μR μC C hfin _
          (gardingProd_lieDerivSym μR μC hunit hsc _ (hg _)),
        Pi.smul_apply, smul_eq_mul]
  rw [hR_exp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcol : ((d.factorial : ℝ)⁻¹) * ∑ I : Fin d → ProdSymIdx F₀ N,
      ((∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
          gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) *
        wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) x₀) (r.removeNth v)) =
      ∑ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove i))) *
          (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
            gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) := by
    rw [show (∑ I : Fin d → ProdSymIdx F₀ N,
        (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
            gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) *
          wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) x₀) (r.removeNth v)) =
      ∑ σ : Equiv.Perm (Fin d), ∑ I : Fin d → ProdSymIdx F₀ N,
        (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
            gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin d, cartanOneFormAmb (I i) x₀ (fun _ ↦ r.removeNth v (σ i))) by
      simp_rw [wedgeOneAlt_apply_eq_perm_sum, Finset.mul_sum]; exact Finset.sum_comm]
    have hσ_eq : ∀ σ : Equiv.Perm (Fin d),
        ∑ I : Fin d → ProdSymIdx F₀ N,
          (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
            gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin d, cartanOneFormAmb (I i) x₀ (fun _ ↦ r.removeNth v (σ i))) =
        ∑ I : Fin d → ProdSymIdx F₀ N,
          (∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove i))) *
            (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
              gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) := fun σ ↦ by
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (ProdSymIdx F₀ N))) _ _ fun I ↦ ?_
      change (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
            gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove (σ i)))) =
        (∏ i : Fin d, cartanCoordCLM (I (σ.symm i)) x₀ (v (r.succAbove i))) *
          (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
            gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ (I ∘ σ.symm))) g)
      have hprod : ∏ i : Fin d, cartanCoordCLM (I (σ.symm i)) x₀ (v (r.succAbove i)) =
          ∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove (σ i))) :=
        Fintype.prod_equiv σ.symm _ _ fun i ↦ by simp
      have hs : ((Equiv.Perm.sign σ.symm : ℤ) : ℝ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
        rw [show σ.symm = σ⁻¹ from rfl, map_inv, Int.units_inv_eq_self]
      rw [hprod, hξ.1 σ.symm I, hs]
      have hsm : ∀ α, gardingRep (by omega) μR μC C hfin
          (lieDerivSym ρK α (((Equiv.Perm.sign σ : ℤ) : ℝ) • ξ I)) g =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g :=
        fun α ↦ by
          have hld : lieDerivSym ρK α (((Equiv.Perm.sign σ : ℤ) : ℝ) • ξ I) =
              ((Equiv.Perm.sign σ : ℤ) : ℝ) • lieDerivSym ρK α (ξ I) := by
            have hx' := gardingProd_isDiffProd μR μC hunit hsc (hg I)
            rcases α with ⟨w, a⟩ | ⟨w, a⟩
            · exact (hasLieDeriv_smul _ (isDiffVec_hasDeriv (hx'.1 w)
                (symBasis ℝ N a).val (symBasis ℝ N a).tr)).eq_lieDeriv
            · exact (hasLieDeriv_smul _ (isDiffVec_hasDeriv (hx'.2 w)
                (symBasis ℂ N a).val (symBasis ℂ N a).tr)).eq_lieDeriv
          rw [hld, gardingRep_smul (by omega) μR μC C hfin _
              (gardingProd_lieDerivSym μR μC hunit hsc α (hg I)),
            Pi.smul_apply, smul_eq_mul]
      simp_rw [hsm]; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [Finset.sum_congr rfl fun σ _ ↦ hσ_eq σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]
  have hfac : ((d.factorial : ℝ)⁻¹) * ∑ I : Fin d → ProdSymIdx F₀ N,
        ((-1 : ℝ) ^ (r : ℕ)) *
          ((∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
              gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) *
            wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) x₀) (r.removeNth v)) =
      ((-1 : ℝ) ^ (r : ℕ)) * (((d.factorial : ℝ)⁻¹) * ∑ I : Fin d → ProdSymIdx F₀ N,
        (∑ α : ProdSymIdx F₀ N, cartanCoordCLM α x₀ (v r) *
          gardingRep (by omega) μR μC C hfin (lieDerivSym ρK α (ξ I)) g) *
        wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) x₀) (r.removeNth v)) := by
    rw [← Finset.mul_sum]; ring
  rw [hfac, hcol, Finset.mul_sum]
  let insEquiv : ProdSymIdx F₀ N × (Fin d → ProdSymIdx F₀ N) ≃
      (Fin (d + 1) → ProdSymIdx F₀ N) :=
    { toFun := fun p ↦ r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2
      invFun := fun J ↦ (J r, J ∘ r.succAbove)
      left_inv := fun p ↦ Prod.ext
        (Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N) r p.1 p.2)
        (funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ProdSymIdx F₀ N) r p.1 p.2 i)
      right_inv := fun J ↦ funext fun k ↦ r.succAboveCases
        (Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N) r (J r) (J ∘ r.succAbove))
        (fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ProdSymIdx F₀ N)
          r (J r) (J ∘ r.succAbove) i) k }
  have hbi := Fintype.sum_equiv insEquiv
    (fun p : ProdSymIdx F₀ N × (Fin d → ProdSymIdx F₀ N) ↦
      (∏ k : Fin (d + 1),
          cartanCoordCLM (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 k) x₀ (v k)) *
        ((-1 : ℝ) ^ (r : ℕ) *
          gardingRep (by omega) μR μC C hfin (lieDerivSym ρK p.1 (ξ p.2)) g))
    (fun J : Fin (d + 1) → ProdSymIdx F₀ N ↦
      (∏ k : Fin (d + 1), cartanCoordCLM (J k) x₀ (v k)) *
        ((-1 : ℝ) ^ (r : ℕ) *
          gardingRep (by omega) μR μC C hfin
            (lieDerivSym ρK (J r) (ξ (J ∘ r.succAbove))) g))
    (fun p ↦ by
      have hsame : r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 r = p.1 :=
        Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N) r p.1 p.2
      have hcomp : r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) p.1 p.2 ∘ r.succAbove = p.2 :=
        funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ProdSymIdx F₀ N) r p.1 p.2 i
      dsimp only [insEquiv, Equiv.coe_fn_mk]; rw [hsame, hcomp])
  rw [← hbi, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : ∏ k : Fin (d + 1),
        cartanCoordCLM (r.insertNth (α := fun _ ↦ ProdSymIdx F₀ N) α I k) x₀ (v k) =
      cartanCoordCLM α x₀ (v r) * ∏ i : Fin d, cartanCoordCLM (I i) x₀ (v (r.succAbove i)) := by
    rw [Fin.prod_univ_succAbove _ r, Fin.insertNth_apply_same (α := fun _ ↦ ProdSymIdx F₀ N)]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦
      by rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ProdSymIdx F₀ N)]
  rw [hprod]; ring

/-- **Global Real-Valued Maurer–Cartan Law**: `extDeriv (evalProdFormAmb ξ) P = evalProdFormAmb
(extProd ρK d ξ) P` at every point `P : ArchPosCone F₀ N` (`\label{thm:br-gel-mc}`). -/
theorem extDeriv_evalProdFormAmb (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ}
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) d)
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ)
    (P : ArchPosCone F₀ N) :
    extDeriv (evalProdFormAmb hN μR μC C d ξ) P.1 =
      evalProdFormAmb hN μR μC C (d + 1)
        (extProd (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ) P.1 := by
  let hN1 : 1 ≤ N := by omega
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  let ρK := fundKoopman (by omega : 5 ≤ N) μ C
  have hunit : ρK.IsUnitary := unitary_fundKoopman (by omega) μ C
  have hsc : ρK.IsJointlyContinuous := cont_fundKoopman hN μ C
  let g := projSL hN1 P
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
    exact archConeScale_archConeAct_projSL_basepoint hN1 P
  have hT_pull : ∀ {m : ℕ}
      {η : ProdFormSpace F₀ N (Lp ℝ 2 (μ.restrict C.fundDom)) m}
      (hη : η ∈ prodFormSub ρK m) (hηg : IsGardingProdForm μR μC ρK m η) (Q : ArchPosCone F₀ N),
      (evalProdFormAmb hN μR μC C m η (T Q.1)).compContinuousLinearMap T =
        evalProdFormShifted hN μR μC C m g η Q.1 := fun {m η} hη hηg Q ↦ by
    have hTQ : T Q.1 = (archConeScale cR cC hcR hcC (archConeAct g Q)).1 := by
      change archHermScaleCLM cR cC (archHermAct g Q.1) =
        archHermScaleCLM cR cC (archConeAct g Q).1
      rw [coe_archConeAct g Q]
    rw [hTQ]; ext v
    have h1 := congrArg (fun α ↦ α (fun i ↦ archHermAct g (v i)))
      (evalProdFormAmb_scale hN μR μC C hη hηg hcR hcC (archConeAct g Q))
    have h2 := congrArg (fun α ↦ α v)
      (evalProdFormAmb_archConeAct_shifted hN μR μC C g hη hηg Q)
    exact h1.trans h2
  have hcd := contDiffOn_evalProdFormShifted hN μR μC C 1 hg
  have hdiff_P : DifferentiableAt ℝ (evalProdFormAmb hN μR μC C d ξ)
      (T (archConeBasepoint F₀ N).1) :=
    hT_base.symm ▸ (hcd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
      one_ne_zero
  have hev : (fun Q ↦ (evalProdFormAmb hN μR μC C d ξ (T Q)).compContinuousLinearMap T) =ᶠ[
      𝓝 (archConeBasepoint F₀ N).1]
      evalProdFormShifted hN μR μC C d g ξ :=
    Filter.eventually_of_mem ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2)
      fun Q hQ ↦ hT_pull hξ hg ⟨Q, hQ⟩
  have hpull_eq :
      (extDeriv (evalProdFormAmb hN μR μC C d ξ) P.1).compContinuousLinearMap T =
        (evalProdFormAmb hN μR μC C (d + 1) (extProd ρK d ξ) P.1).compContinuousLinearMap T := by
    calc (extDeriv (evalProdFormAmb hN μR μC C d ξ) P.1).compContinuousLinearMap T
        = (extDeriv (evalProdFormAmb hN μR μC C d ξ)
            (T (archConeBasepoint F₀ N).1)).compContinuousLinearMap T := by rw [hT_base]
      _ = extDeriv (fun Q ↦ (evalProdFormAmb hN μR μC C d ξ (T Q)).compContinuousLinearMap T)
            (archConeBasepoint F₀ N).1 := (T.extDeriv_pullback hdiff_P).symm
      _ = extDeriv (evalProdFormShifted hN μR μC C d g ξ) (archConeBasepoint F₀ N).1 :=
            hev.extDeriv_eq
      _ = evalProdFormShifted hN μR μC C (d + 1) g (extProd ρK d ξ) (archConeBasepoint F₀ N).1 :=
            extDeriv_evalProdFormShifted_basepoint hN μR μC C g hξ hg
      _ = (evalProdFormAmb hN μR μC C (d + 1) (extProd ρK d ξ) P.1).compContinuousLinearMap T := by
            rw [← hT_base, ← hT_pull (extProd_mem μR μC hunit hsc hξ hg)
              (isGardingProdForm_extProd μR μC hunit hsc hg) (archConeBasepoint F₀ N)]
  ext v
  have hv := congrArg (fun α ↦ α (fun i ↦ Tinv (v i))) hpull_eq
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hv
  have heq : (⇑T ∘ fun i ↦ Tinv (v i)) = v := funext fun i ↦ hT_inv (v i)
  rwa [heq] at hv

/-- **Manifold Maurer–Cartan Identity for `evalProdForm`**: `mextDeriv (evalProdForm ξ) =
evalProdForm (extProd ρK d ξ)` everywhere on `ArchPosCone F₀ N` (`\label{thm:br-gel-mc}`). -/
theorem mextDeriv_evalProdForm (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N) {d : ℕ}
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) d}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) d)
    (hg : IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ) :
    mextDeriv (evalProdForm hN μR μC C d ξ) =
      evalProdForm hN μR μC C (d + 1)
        (extProd (fundKoopman (by omega) (archProdHaar μR μC) C) d ξ) :=
  funext fun P ↦ (mextDeriv_opens_eq_extDeriv (fun _ ↦ rfl) P).trans
    (extDeriv_evalProdFormAmb hN μR μC C hξ hg P)

end EvalProdForm

/-! ### 3. Determinant-`1` Pullback `piNormForm` & Straight-Line Homotopy -/

section PiNormHomotopy

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Smoothness of `piNorm hN : ArchPosCone F₀ N → ArchPosCone F₀ N`
(`\label{lem:br-gel-pinorm}`). -/
theorem contMDiff_piNorm (hN : 1 ≤ N) :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (piNorm (F₀ := F₀) (N := N) hN) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff,
    show Subtype.val ∘ piNorm (F₀ := F₀) (N := N) hN = piNormAmb ∘ Subtype.val from
      funext (coe_piNorm_eq_amb hN)]
  have hcd : ContDiffOn ℝ ∞ (piNormAmb (F₀ := F₀) (N := N))
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := contDiffOn_piNormAmb
  have hmd : ContMDiffOn 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (piNormAmb (F₀ := F₀) (N := N)) (archPosConeOpens F₀ N) := hcd.contMDiffOn
  exact hmd.comp_contMDiff contMDiff_subtype_val fun P ↦ P.2

/-- Ambient pullback of an ambient `d`-form along `piNormAmb` (`\label{def:br-gel-pinorm}`). -/
@[expose]
def piNormFormAmb {d : ℕ}
    (ηAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (P : ArchHermSpace F₀ N) : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ :=
  (ηAmb (piNormAmb P)).compContinuousLinearMap (fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P)

omit [NumberField F₀] in
/-- Zero-form preservation for `piNormFormAmb` (`\label{def:br-gel-pinorm}`). -/
@[simp]
theorem piNormFormAmb_zero {d : ℕ} (P : ArchHermSpace F₀ N) :
    piNormFormAmb (F₀ := F₀) (N := N) (d := d) 0 P = 0 := by
  ext v; simp [piNormFormAmb]

/-- Manifold pullback of a rough `d`-form along `piNorm hN` (`\label{def:br-gel-pinorm}`). -/
@[expose]
def piNormForm (hN : 1 ≤ N) {d : ℕ}
    (η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d) :
    RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d :=
  TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) (piNorm hN) η

theorem piNormForm_eq_amb (hN : 1 ≤ N) {d : ℕ}
    {η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d}
    {ηAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hη : ∀ P : ArchPosCone F₀ N, η P = ηAmb P.1) (P : ArchPosCone F₀ N) :
    piNormForm hN η P = piNormFormAmb ηAmb P.1 := by
  have hdiff : DifferentiableAt ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 :=
    (contDiffOn_piNormAmb.contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt (by simp)
  ext v
  rw [piNormForm, TauCeti.mpullback_apply, hη (piNorm hN P), coe_piNorm_eq_amb hN P]
  change ηAmb (piNormAmb P.1) (fun i ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N)
      𝓘(ℝ, ArchHermSpace F₀ N) (piNorm hN) P (v i)) =
    ηAmb (piNormAmb P.1) (fun i ↦ fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 (v i))
  congr 1; funext i
  exact mfderiv_openSubmanifold_apply (f := piNorm hN) (coe_piNorm_eq_amb hN)
    hdiff.hasFDerivAt (v i)

/-- `piNormForm` preserves `C¹` regularity (`\label{prop:br-gel-pinorm}`). -/
theorem isSmoothForm_piNormForm (hN : 1 ≤ N) {d : ℕ}
    {η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d}
    (hη : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 η) :
    IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (piNormForm hN η) :=
  hη.mpullback ((contMDiff_piNorm hN).of_le (by simp))

/-- `piNormForm` preserves `congElem F₀ N`-invariance (`\label{prop:br-gel-pinorm}`). -/
theorem mpullback_piNormForm_cong (hN : 1 ≤ N) {d : ℕ}
    {η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d}
    (hinv : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) η = η)
    (γ : congElem F₀ N) :
    TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (piNormForm hN η) =
      piNormForm hN η := by
  let g := archEmbed F₀ N γ.1.1
  have hmd_g : MDifferentiable 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct g) :=
    (contMDiff_archConeAct g).mdifferentiable (by simp)
  have hmd_p : MDifferentiable 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (piNorm hN) :=
    (contMDiff_piNorm hN).mdifferentiable (by simp)
  have hcomm : piNorm hN ∘ archConeAct g = archConeAct g ∘ piNorm hN :=
    funext fun P ↦ piNorm_archConeAct hN g P
  rw [piNormForm, ← TauCeti.mpullback_comp hmd_g hmd_p, hcomm,
    TauCeti.mpullback_comp hmd_p hmd_g, hinv γ]

/-- Pulling back along `piNormAmb` preserves `frameEvalProdFun` identically
(`\label{prop:br-gel-pinorm}`). -/
theorem frameEvalProdFun_piNormForm_eq (hN : 1 ≤ N) {d : ℕ}
    (ηAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (I : Fin d → ProdSymIdx F₀ N) (q : ArchProd F₀ N) :
    frameEvalProdFun (piNormFormAmb ηAmb) I q = frameEvalProdFun ηAmb I q := by
  change (piNormFormAmb ηAmb (archConeAct q (archConeBasepoint F₀ N)).1)
      (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) =
    ηAmb (archConeAct q (archConeBasepoint F₀ N)).1
      (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i)))
  unfold piNormFormAmb
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hpi_q : piNorm hN (archConeAct q (archConeBasepoint F₀ N)) =
      archConeAct q (archConeBasepoint F₀ N) := by
    rw [piNorm_archConeAct hN q, piNorm_basepoint]
  have hval_q : piNormAmb (archConeAct q (archConeBasepoint F₀ N)).1 =
      (archConeAct q (archConeBasepoint F₀ N)).1 :=
    (coe_piNorm_eq_amb hN _).symm.trans (congrArg Subtype.val hpi_q)
  rw [hval_q]
  congr 1; funext i
  simp only [Function.comp_apply]
  let x₀ : ArchHermSpace F₀ N := (archConeBasepoint F₀ N).1
  have hdiff_q : DifferentiableAt ℝ (piNormAmb (F₀ := F₀) (N := N)) (archHermAct q x₀) := by
    rw [← coe_archConeAct q (archConeBasepoint F₀ N)]
    exact ((contDiffOn_piNormAmb (F₀ := F₀) (N := N)).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds
        (archConeAct q (archConeBasepoint F₀ N)).2)).differentiableAt (by simp)
  have hdiff_0 : DifferentiableAt ℝ (piNormAmb (F₀ := F₀) (N := N)) x₀ :=
    ((contDiffOn_piNormAmb (F₀ := F₀) (N := N)).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds
        (archConeBasepoint F₀ N).2)).differentiableAt (by simp)
  have heq_ev : (piNormAmb (F₀ := F₀) (N := N) ∘ archHermAct q) =ᶠ[𝓝 x₀]
      (archHermAct q ∘ piNormAmb (F₀ := F₀) (N := N)) :=
    Filter.eventually_of_mem
      ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2) fun P hP ↦ by
        let Q : ArchPosCone F₀ N := ⟨P, hP⟩
        change piNormAmb (archHermAct q Q.1) = archHermAct q (piNormAmb Q.1)
        rw [← coe_archConeAct q Q, ← coe_piNorm_eq_amb hN (archConeAct q Q),
          piNorm_archConeAct hN q Q, coe_archConeAct, coe_piNorm_eq_amb hN Q]
  have h1 := hdiff_q.hasFDerivAt.comp x₀ (archHermAct q).hasFDerivAt
  have h2 := ((archHermAct q).hasFDerivAt.comp x₀ hdiff_0.hasFDerivAt).congr_of_eventuallyEq heq_ev
  have hfd_comm :=
    DFunLike.congr_fun (h1.unique h2) ((2 : ℝ) • prodSymElem (I i))
  have h0_fix : fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) x₀ ((2 : ℝ) • prodSymElem (I i)) =
      (2 : ℝ) • prodSymElem (I i) := by
    classical
    have h1_ev : (archHermAct (1 : ArchProd F₀ N) :
        ArchHermSpace F₀ N → ArchHermSpace F₀ N) =ᶠ[𝓝 x₀] id :=
      Filter.eventually_of_mem
        ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2) fun P hP ↦ by
          rw [← coe_archConeAct 1 ⟨P, hP⟩, archConeAct_one]; rfl
    have h1act : archHermAct (1 : ArchProd F₀ N) (prodSymElem (I i)) = prodSymElem (I i) :=
      DFunLike.congr_fun
        (((archHermAct (1 : ArchProd F₀ N)).hasFDerivAt.congr_of_eventuallyEq h1_ev.symm).unique
          (hasFDerivAt_id x₀)) (prodSymElem (I i))
    rw [fderiv_piNormAmb_eq_sum hN (archConeBasepoint F₀ N), projSL_basepoint hN]
    rw [Finset.sum_eq_single (I i)]
    · rw [map_smul, cartanCoordCLM_basepoint_prodSymElem]
      simp only [↓reduceIte, smul_eq_mul, h1act]
      have h21 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h21, one_smul]
    · intro α _ hne
      rw [map_smul, cartanCoordCLM_basepoint_prodSymElem]
      simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsm : (2 : ℝ) • archHermAct q (prodSymElem (I i)) =
      archHermAct q ((2 : ℝ) • prodSymElem (I i)) := (map_smul _ _ _).symm
  calc fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) (archConeAct q (archConeBasepoint F₀ N)).1
        ((2 : ℝ) • archHermAct q (prodSymElem (I i)))
      = fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) (archHermAct q x₀)
          (archHermAct q ((2 : ℝ) • prodSymElem (I i))) := by rw [coe_archConeAct, hsm]
    _ = archHermAct q (fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) x₀ ((2 : ℝ) • prodSymElem (I i))) :=
        hfd_comm
    _ = (2 : ℝ) • archHermAct q (prodSymElem (I i)) := by rw [h0_fix, map_smul]

/-- Convex straight-line homotopy `H (P, t) = (1 - t) • P + t • piNorm P` on `ArchPosCone F₀ N`
(`\label{def:br-gel-homotopy}`). -/
@[expose]
def piNormHomotopy (hN : 1 ≤ N)
    (p : ArchPosCone F₀ N × Icc (0 : ℝ) 1) : ArchPosCone F₀ N :=
  ⟨(1 - (p.2 : ℝ)) • p.1.1 + (p.2 : ℝ) • (piNorm hN p.1).1,
    convex_archPosConeOpens F₀ N p.1.2 (piNorm hN p.1).2
      (sub_nonneg.mpr p.2.2.2) p.2.2.1 (sub_add_cancel _ _)⟩

private theorem contMDiff_piNormHomotopy (hN : 1 ≤ N) :
    ContMDiff (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (piNormHomotopy (F₀ := F₀) (N := N) hN) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
  have ht : ContMDiff (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : ArchPosCone F₀ N × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hpi_val : ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞
      (fun P : ArchPosCone F₀ N ↦ (piNorm hN P).1) :=
    contMDiff_subtype_val.comp (contMDiff_piNorm hN)
  exact ((contMDiff_const.sub ht).smul (contMDiff_subtype_val.comp contMDiff_fst)).add
    (ht.smul (hpi_val.comp contMDiff_fst))

/-- **Equivariant Straight-Line Homotopy Primitive**: for every closed `C¹` `congElem`-invariant
`(r + 1)`-form `ω` on `ArchPosCone F₀ N`, `piNormForm hN ω - ω = mextDeriv β` for an explicit
`C¹` `congElem`-invariant `r`-form `β` (`\label{thm:br-gel-homotopy}`). -/
theorem exists_piNorm_homotopy_primitive (hN : 1 ≤ N) {r : ℕ}
    {η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + 1)}
    (hη : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 η)
    (hinv : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) η = η)
    (hclosed : mextDeriv η = 0) :
    ∃ β : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r,
      IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 β ∧
      (∀ γ : congElem F₀ N,
        TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
          (archConeAct (archEmbed F₀ N γ.1.1)) β = β) ∧
      mextDeriv β = piNormForm hN η - η := by
  let H := piNormHomotopy (F₀ := F₀) (N := N) hN
  have hH_cd : ContMDiff (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) 𝓘(ℝ, ArchHermSpace F₀ N) ∞ H :=
    contMDiff_piNormHomotopy hN
  let φ : RoughForm (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1))
      (ArchPosCone F₀ N × Icc (0 : ℝ) 1) ℝ (r + 1) :=
    TauCeti.mpullback (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) 𝓘(ℝ, ArchHermSpace F₀ N) H η
  have hφ_sm : IsSmoothForm (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) 1 φ :=
    hη.mpullback (hH_cd.of_le (by simp))
  have hφ_cl : mextDeriv φ = 0 := hη.mextDeriv_mpullback_eq_zero hclosed (hH_cd.of_le (by simp))
  refine ⟨TauCeti.homotopyOperator φ, hφ_sm.homotopyOperator, fun γ ↦ ?_, ?_⟩
  · let g := archEmbed F₀ N γ.1.1
    have hmd_g : MDifferentiable 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct g) := (contMDiff_archConeAct g).mdifferentiable (by simp)
    have hmd_gid : MDifferentiable (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1))
        (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1)) (Prod.map (archConeAct g) id) :=
      hmd_g.prodMap (mdifferentiable_id (I := 𝓡∂ 1) (M := Icc (0 : ℝ) 1))
    have hmd_H : MDifferentiable (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1))
        𝓘(ℝ, ArchHermSpace F₀ N) H := hH_cd.mdifferentiable (by simp)
    have hH_comm : H ∘ Prod.map (archConeAct g) id = archConeAct g ∘ H := by
      funext ⟨P, t⟩
      apply Subtype.ext
      change (1 - (t : ℝ)) • (archConeAct g P).1 + (t : ℝ) • (piNorm hN (archConeAct g P)).1 =
        (archConeAct g (H (P, t))).1
      rw [piNorm_archConeAct hN g P, coe_archConeAct, coe_archConeAct, coe_archConeAct,
        show (H (P, t)).1 = (1 - (t : ℝ)) • P.1 + (t : ℝ) • (piNorm hN P).1 from rfl,
        map_add, map_smul, map_smul]
    rw [← TauCeti.homotopyOperator_mpullback_prodMap_id_of_isSmoothForm hmd_g
      (hφ_sm.of_le (by simp))]
    congr 1
    rw [← TauCeti.mpullback_comp hmd_gid hmd_H, hH_comm,
      TauCeti.mpullback_comp hmd_H hmd_g, hinv γ]
  · funext P
    rw [TauCeti.mextDeriv_homotopyOperator hφ_sm hφ_cl P]
    have hmd_H : MDifferentiable (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1))
        𝓘(ℝ, ArchHermSpace F₀ N) H := hH_cd.mdifferentiable (by simp)
    have hmd_i1 : MDifferentiable 𝓘(ℝ, ArchHermSpace F₀ N)
        (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1))
        (fun y : ArchPosCone F₀ N ↦ (y, (1 : Icc (0 : ℝ) 1))) :=
      mdifferentiable_id.prodMk (mdifferentiable_const)
    have hmd_i0 : MDifferentiable 𝓘(ℝ, ArchHermSpace F₀ N)
        (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1))
        (fun y : ArchPosCone F₀ N ↦ (y, (0 : Icc (0 : ℝ) 1))) :=
      mdifferentiable_id.prodMk (mdifferentiable_const)
    have h1_eq : H ∘ (fun y : ArchPosCone F₀ N ↦ (y, (1 : Icc (0 : ℝ) 1))) = piNorm hN := by
      funext Q; apply Subtype.ext; simp [H, piNormHomotopy]
    have h0_eq : H ∘ (fun y : ArchPosCone F₀ N ↦ (y, (0 : Icc (0 : ℝ) 1))) = id := by
      funext Q; apply Subtype.ext; simp [H, piNormHomotopy]
    have h1 : TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1))
        (fun y ↦ (y, (1 : Icc (0 : ℝ) 1))) φ = piNormForm hN η := by
      rw [← TauCeti.mpullback_comp hmd_i1 hmd_H, h1_eq]; rfl
    have h0 : TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) (𝓘(ℝ, ArchHermSpace F₀ N).prod (𝓡∂ 1))
        (fun y ↦ (y, (0 : Icc (0 : ℝ) 1))) φ = η := by
      rw [← TauCeti.mpullback_comp hmd_i0 hmd_H, h0_eq, TauCeti.mpullback_id]
    rw [h1, h0]; rfl

/-- **Cohomological Invariance of `piNormForm`**: for every closed `C¹` `congElem`-invariant
`(r + 1)`-form `η`, `cochainOfRoughFormCong (piNormForm hN η)` differs from
`cochainOfRoughFormCong η` by an explicit `congElem`-coboundary (`\label{thm:br-gel-cohom}`). -/
theorem cochainOfRoughForm_cong_piNormForm_cohom_eq (hN : 1 ≤ N) {r : ℕ}
    {η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + 1)}
    (hη : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 η)
    (hinv : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) η = η)
    (hclosed : mextDeriv η = 0) :
    ∃ b : (Fin r → congElem F₀ N) → ℝ,
      cochainOfRoughFormCong (piNormForm hN η) - cochainOfRoughFormCong η =
        inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) r b := by
  obtain ⟨β, hβ_sm, hβ_inv, hβ_d⟩ := exists_piNorm_homotopy_primitive hN hη hinv hclosed
  refine ⟨cochainOfRoughFormCong β, ?_⟩
  rw [← cochainOfRoughForm_cong_mextDeriv hβ_sm hβ_inv, hβ_d]
  funext g
  exact (SmoothSimplex.integral_sub
    (coneSimplex fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i).1.1) (archConeBasepoint F₀ N))
    ((isSmoothForm_piNormForm hN hη).of_le bot_le) (hη.of_le bot_le)).symm

end PiNormHomotopy

/-! ### 4. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `evalProdForm`, `mextDeriv_evalProdForm`,
and `cochainOfRoughForm_cong_piNormForm_cohom_eq` (`\label{prop:br-gel-ground}`). -/
theorem ground_garding_eval_lift (φ : InvCartanForm ℚ 12 2) :
    let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 12) ℝ) := borel _
    let _ : BorelSpace (Matrix.SpecialLinearGroup (Fin 12) ℝ) := ⟨rfl⟩
    let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin 12) ℂ) := borel _
    let _ : BorelSpace (Matrix.SpecialLinearGroup (Fin 12) ℂ) := ⟨rfl⟩
    ∀ (μR : Measure (Matrix.SpecialLinearGroup (Fin 12) ℝ)) [μR.IsHaarMeasure]
      (μC : Measure (Matrix.SpecialLinearGroup (Fin 12) ℂ)) [μC.IsHaarMeasure],
      evalProdFormAmb (F₀ := ℚ) (N := 12) (by omega) μR μC (congCover ℚ (by omega)) 2 0
          (archConeBasepoint ℚ 12).1 = 0 ∧
        ∃ b : (Fin 1 → congElem ℚ 12) → ℝ,
          cochainOfRoughFormCong (piNormForm (by omega) (invSmoothForm φ).1) -
            cochainOfRoughFormCong (invSmoothForm φ).1 =
          inhomogeneousCochains.d (Rep.trivial ℝ (congElem ℚ 12) ℝ) 1 b := by
  intro _ _ _ _ μR _ μC _
  refine ⟨?_, cochainOfRoughForm_cong_piNormForm_cohom_eq (by omega)
    ((invSmoothForm φ).isSmoothForm.of_le (by simp))
    (fun γ ↦ (SmoothForm.coe_mpullback _ _ _).symm.trans
      (congrArg Subtype.val (mpullback_archConeAct_invSmoothForm (archEmbed ℚ 12 γ.1.1) φ)))
    ((TauCeti.mextDerivₗ_apply 𝓘(ℝ, ArchHermSpace ℚ 12) 2 (invSmoothForm φ)).symm.trans
      (congrArg Subtype.val (mextDerivₗ_invSmoothForm_eq_zero φ)))⟩
  ext v
  unfold evalProdFormAmb evalProdFormShifted
  simp [gardingRep_zero]

end PaperLib.Algebra.KTheory.BorelRegulator.GardingEvalLift

end
