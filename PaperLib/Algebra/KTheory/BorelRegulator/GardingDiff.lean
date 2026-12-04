/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.GardingRep

import all PaperLib.Algebra.KTheory.BorelRegulator.GardingOrbit
import all PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Smoothness and Infinitesimal Derivative of Gårding Representatives along `projSLAmb`

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`GardingRep`, `GardingOrbit`, and `ProductGardingMollifier`, the `C¹` regularity and basepoint
Fréchet derivative of pointwise Gårding representatives `P ↦ gardingRep u (g * projSLAmb hN1 P)`
on the open positive-definite cone `archPosConeOpens F₀ N`:

1. **Matrix Inverse Square-Root Derivative**: computes the basepoint Fréchet derivative of the
   real and complex inverse square roots `P ↦ P ^ (-(1/2))` along Hermitian perturbations.
2. **Dominated Parametric Differentiation (`contDiffOn_convFun_mul_projSL`)**: differentiates the
   product convolution `convFun` under the integral sign using compact support and the local `L¹`
   multiplicity bound from `GardingRep`.
3. **Gårding Representative Derivative (`contDiffOn_gardingRep_mul_projSL`)**: concludes that
   `P ↦ gardingRep u (g * projSLAmb hN1 P)` is `C¹` on `archPosConeOpens F₀ N` with basepoint
   derivative `V ↦ ∑ α, cartanCoordCLM α I₀ V * gardingRep (lieDerivSym α u) g`.
-/

public noncomputable section

open Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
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
  MatrixGroups MatrixOrder NNReal NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.GardingDiff


section GardingDifferentiation

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

private theorem hasFDerivAt_finset_prod_real {E ι : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (f' : ι → E →L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact hasFDerivAt_const (1 : ℝ) x
  | insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hmul := hfa.mul hfs
      have hfun : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
        funext fun y ↦ Finset.prod_insert ha
      rw [hfun]
      refine hmul.congr_fderiv ?_
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      refine ContinuousLinearMap.ext fun V ↦ ?_
      simp only [add_apply, _root_.smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_assoc]

private theorem ginvR_fderiv_base (hN : 1 ≤ N) (w : RealPlace F₀) (V : ArchHermSpace F₀ N) :
    DifferentiableAt ℝ (fun P : ArchHermSpace F₀ N ↦ (matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ)))
      (archConeBasepoint F₀ N).1 ∧
    fderiv ℝ (fun P : ArchHermSpace F₀ N ↦ (matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ)))
        (archConeBasepoint F₀ N).1 V =
      ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
        cartanCoordCLM (Sum.inl (w, a)) (archConeBasepoint F₀ N).1 V •
          (-(symBasis ℝ N a).val) := by
  have hfd := (hasFDerivAt_matInvSqrt (N := N) (𝕜 := ℝ) hN).comp (archConeBasepoint F₀ N).1
    (CartanCoframe.realPlaceProj w).hasFDerivAt
  have heq : (fun P : ArchHermSpace F₀ N ↦ (matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ))) =
      (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) ↦
        (matPiNorm N P.1) ^ (-(1 / 2 : ℝ))) ∘ CartanCoframe.realPlaceProj w := rfl
  refine ⟨heq ▸ hfd.differentiableAt, ?_⟩
  rw [heq, hfd.fderiv]
  have hcoord : ∀ a, cartanCoordCLM (Sum.inl (w, a)) (archConeBasepoint F₀ N).1 V =
      (1 / 2 : ℝ) * RCLike.re ((V.1 w).1 * (symBasis ℝ N a).val).trace := fun a ↦ by
    rw [cartanCoordCLM_apply_real]
    have h1 : ((archConeBasepoint F₀ N).1.1 w).1 ^ (-(1 / 2 : ℝ)) = 1 := one_rpow _
    rw [h1, Matrix.one_mul, Matrix.mul_one, RCLike.re_to_real]
  simp_rw [hcoord]
  have hval : ∀ X : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ),
      CartanCoframe.selfAdjointValL ℝ N X = X.1 := fun _ ↦ rfl
  have hpr : CartanCoframe.realPlaceProj w V = V.1 w := rfl
  simpa only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, RCLike.reCLM_apply,
    hval, hpr, Pi.smul_apply, Pi.sub_apply, smul_smul] using
    matInvSqrt_fderiv_eq_sum hN (V.1 w).2

private theorem ginvC_fderiv_base (hN : 1 ≤ N) (w : ComplexPlace F₀) (V : ArchHermSpace F₀ N) :
    DifferentiableAt ℝ (fun P : ArchHermSpace F₀ N ↦ (matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ)))
      (archConeBasepoint F₀ N).1 ∧
    fderiv ℝ (fun P : ArchHermSpace F₀ N ↦ (matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ)))
        (archConeBasepoint F₀ N).1 V =
      ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
        cartanCoordCLM (Sum.inr (w, a)) (archConeBasepoint F₀ N).1 V •
          (-(symBasis ℂ N a).val) := by
  have hfd := (hasFDerivAt_matInvSqrt (N := N) (𝕜 := ℂ) hN).comp (archConeBasepoint F₀ N).1
    (CartanCoframe.cpxPlaceProj w).hasFDerivAt
  have heq : (fun P : ArchHermSpace F₀ N ↦ (matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ))) =
      (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        (matPiNorm N P.1) ^ (-(1 / 2 : ℝ))) ∘ CartanCoframe.cpxPlaceProj w := rfl
  refine ⟨heq ▸ hfd.differentiableAt, ?_⟩
  rw [heq, hfd.fderiv]
  have hcoord : ∀ a, cartanCoordCLM (Sum.inr (w, a)) (archConeBasepoint F₀ N).1 V =
      (1 / 2 : ℝ) * RCLike.re ((V.2 w).1 * (symBasis ℂ N a).val).trace := fun a ↦ by
    rw [cartanCoordCLM_apply_cpx]
    have h1 : ((archConeBasepoint F₀ N).1.2 w).1 ^ (-(1 / 2 : ℝ)) = 1 := one_rpow _
    rw [h1, Matrix.one_mul, Matrix.mul_one]; rfl
  simp_rw [hcoord]
  have hval : ∀ X : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ),
      CartanCoframe.selfAdjointValL ℂ N X = X.1 := fun _ ↦ rfl
  have hpr : CartanCoframe.cpxPlaceProj w V = V.2 w := rfl
  simpa only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, RCLike.reCLM_apply,
    hval, hpr, Pi.smul_apply, Pi.sub_apply, smul_smul] using
    matInvSqrt_fderiv_eq_sum hN (V.2 w).2

private theorem continuousOn_projSLAmb (hN : 1 ≤ N) :
    ContinuousOn (fun P : ArchHermSpace F₀ N ↦ projSLAmb hN P) (archPosConeOpens F₀ N) := by
  have hc : Continuous (fun P : ArchPosCone F₀ N ↦ projSL hN P) := by
    refine Continuous.prodMk
      (continuous_pi fun w ↦
        Continuous.subtype_mk (p := fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.det = 1) ?_ _)
      (continuous_pi fun w ↦
        Continuous.subtype_mk (p := fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.det = 1) ?_ _)
    · exact ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℝ) (1 / 2 : ℝ)
        (k := ∞)).restrict_scalars ℝ).continuousOn.comp_continuous
        ((contDiffOn_matPiNorm (N := N) (𝕜 := ℝ)).continuousOn.comp_continuous
          (((CartanCoframe.selfAdjointValL ℝ N).comp
            (CartanCoframe.realPlaceProj w)).continuous.comp continuous_subtype_val)
          fun P ↦ cone_posDef_real P w)
        fun P ↦ matPiNorm_posDef (cone_posDef_real P w)
    · exact ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℂ) (1 / 2 : ℝ)
        (k := ∞)).restrict_scalars ℝ).continuousOn.comp_continuous
        ((contDiffOn_matPiNorm (N := N) (𝕜 := ℂ)).continuousOn.comp_continuous
          (((CartanCoframe.selfAdjointValL ℂ N).comp
            (CartanCoframe.cpxPlaceProj w)).continuous.comp continuous_subtype_val)
          fun P ↦ cone_posDef_cpx P w)
        fun P ↦ matPiNorm_posDef (cone_posDef_cpx P w)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (hc.congr fun P ↦ (projSLAmb_eq hN P).symm)

private theorem contDiffOn_Kfun_joint
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR_l2 : ∀ w, ContDiff ℝ ∞ (fR w)) (hfC_l2 : ∀ w, ContDiff ℝ ∞ (fC w)) :
    ContDiffOn ℝ ∞ (fun p : ArchHermSpace F₀ N ×
        ((RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ) ×
          (ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ)) ↦
      (∏ w : RealPlace F₀, fR w ((matPiNorm N (p.1.1 w).1) ^ (-(1 / 2 : ℝ)) * p.2.1 w)) *
        (∏ w : ComplexPlace F₀, fC w ((matPiNorm N (p.1.2 w).1) ^ (-(1 / 2 : ℝ)) * p.2.2 w)))
      ((archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ×ˢ Set.univ) := by
  classical
  have hginvR_cd : ∀ w : RealPlace F₀,
      ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦ (matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ)))
        (archPosConeOpens F₀ N) := fun w ↦
    ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℝ) (-(1 / 2 : ℝ))
      (k := ∞)).restrict_scalars ℝ).comp
      ((contDiffOn_matPiNorm (N := N) (𝕜 := ℝ)).comp
        ((CartanCoframe.selfAdjointValL ℝ N).comp
          (CartanCoframe.realPlaceProj w)).contDiff.contDiffOn
        fun P hP ↦ ((mem_archPosConeOpens P).mp hP).1 w)
      fun P hP ↦ matPiNorm_posDef (((mem_archPosConeOpens P).mp hP).1 w)
  have hginvC_cd : ∀ w : ComplexPlace F₀,
      ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦ (matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ)))
        (archPosConeOpens F₀ N) := fun w ↦
    ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℂ) (-(1 / 2 : ℝ))
      (k := ∞)).restrict_scalars ℝ).comp
      ((contDiffOn_matPiNorm (N := N) (𝕜 := ℂ)).comp
        ((CartanCoframe.selfAdjointValL ℂ N).comp
          (CartanCoframe.cpxPlaceProj w)).contDiff.contDiffOn
        fun P hP ↦ ((mem_archPosConeOpens P).mp hP).2 w)
      fun P hP ↦ matPiNorm_posDef (((mem_archPosConeOpens P).mp hP).2 w)
  have h1 : ∀ s : Finset (RealPlace F₀), ContDiffOn ℝ ∞ (fun p : ArchHermSpace F₀ N ×
      ((RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ) × (ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ)) ↦
      ∏ w ∈ s, fR w ((matPiNorm N (p.1.1 w).1) ^ (-(1 / 2 : ℝ)) * p.2.1 w))
      ((archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ×ˢ Set.univ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
    | insert w s hw ih =>
        simp_rw [Finset.prod_insert hw]
        have hmul : ContDiffOn ℝ ∞ (fun p : ArchHermSpace F₀ N ×
            ((RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ) ×
              (ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ)) ↦
            (matPiNorm N (p.1.1 w).1) ^ (-(1 / 2 : ℝ)) * p.2.1 w)
            ((archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ×ˢ Set.univ) :=
          ((hginvR_cd w).comp contDiff_fst.contDiffOn (fun _ hp ↦ (Set.mem_prod.mp hp).1)).mul
            (((contDiff_apply ℝ _ w).comp (contDiff_fst.comp contDiff_snd)).contDiffOn)
        exact ((hfR_l2 w).comp_contDiffOn hmul).mul ih
  have h2 : ∀ s : Finset (ComplexPlace F₀), ContDiffOn ℝ ∞ (fun p : ArchHermSpace F₀ N ×
      ((RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ) × (ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ)) ↦
      ∏ w ∈ s, fC w ((matPiNorm N (p.1.2 w).1) ^ (-(1 / 2 : ℝ)) * p.2.2 w))
      ((archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ×ˢ Set.univ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
    | insert w s hw ih =>
        simp_rw [Finset.prod_insert hw]
        have hmul : ContDiffOn ℝ ∞ (fun p : ArchHermSpace F₀ N ×
            ((RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ) ×
              (ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ)) ↦
            (matPiNorm N (p.1.2 w).1) ^ (-(1 / 2 : ℝ)) * p.2.2 w)
            ((archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ×ˢ Set.univ) :=
          ((hginvC_cd w).comp contDiff_fst.contDiffOn (fun _ hp ↦ (Set.mem_prod.mp hp).1)).mul
            (((contDiff_apply ℝ _ w).comp (contDiff_snd.comp contDiff_snd)).contDiffOn)
        exact ((hfC_l2 w).comp_contDiffOn hmul).mul ih
  exact (h1 Finset.univ).mul (h2 Finset.univ)

private def shiftedKernel (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (P : ArchHermSpace F₀ N) (h' : ArchProd F₀ N) : ℝ :=
  (∏ w : RealPlace F₀, fR w ((matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ)) * (h'.1 w).1)) *
    (∏ w : ComplexPlace F₀, fC w ((matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ)) * (h'.2 w).1))

private theorem contDiffOn_shiftedKernel
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR_l2 : ∀ w, ContDiff ℝ ∞ (fR w)) (hfC_l2 : ∀ w, ContDiff ℝ ∞ (fC w))
    (h' : ArchProd F₀ N) :
    ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦ shiftedKernel fR fC P h')
      (archPosConeOpens F₀ N) := by
  classical
  have h1 : ∀ s : Finset (RealPlace F₀), ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦
      ∏ w ∈ s, fR w ((matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ)) * (h'.1 w).1))
      (archPosConeOpens F₀ N) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
    | insert w s hw ih =>
        simp_rw [Finset.prod_insert hw]
        have hg : ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦
            (matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ))) (archPosConeOpens F₀ N) :=
          ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℝ) (-(1 / 2 : ℝ))
            (k := ∞)).restrict_scalars ℝ).comp
            ((contDiffOn_matPiNorm (N := N) (𝕜 := ℝ)).comp
              ((CartanCoframe.selfAdjointValL ℝ N).comp
                (CartanCoframe.realPlaceProj w)).contDiff.contDiffOn
              fun P hP ↦ ((mem_archPosConeOpens P).mp hP).1 w)
            fun P hP ↦ matPiNorm_posDef (((mem_archPosConeOpens P).mp hP).1 w)
        exact ((hfR_l2 w).comp_contDiffOn (hg.mul contDiffOn_const)).mul ih
  have h2 : ∀ s : Finset (ComplexPlace F₀), ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦
      ∏ w ∈ s, fC w ((matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ)) * (h'.2 w).1))
      (archPosConeOpens F₀ N) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
    | insert w s hw ih =>
        simp_rw [Finset.prod_insert hw]
        have hg : ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦
            (matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ))) (archPosConeOpens F₀ N) :=
          ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℂ) (-(1 / 2 : ℝ))
            (k := ∞)).restrict_scalars ℝ).comp
            ((contDiffOn_matPiNorm (N := N) (𝕜 := ℂ)).comp
              ((CartanCoframe.selfAdjointValL ℂ N).comp
                (CartanCoframe.cpxPlaceProj w)).contDiff.contDiffOn
              fun P hP ↦ ((mem_archPosConeOpens P).mp hP).2 w)
            fun P hP ↦ matPiNorm_posDef (((mem_archPosConeOpens P).mp hP).2 w)
        exact ((hfC_l2 w).comp_contDiffOn (hg.mul contDiffOn_const)).mul ih
  exact (h1 Finset.univ).mul (h2 Finset.univ)

private theorem shiftedKernel_eq_prodKernel (hN1 : 1 ≤ N)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (P : ArchPosCone F₀ N) (h' : ArchProd F₀ N) :
    shiftedKernel fR fC P.1 h' = prodKernel fR fC ((projSL hN1 P)⁻¹ * h') := by
  have hginvR_eq : ∀ w : RealPlace F₀,
      (((projSL hN1 P).1 w)⁻¹).1 = (matPiNorm N (P.1.1 w).1) ^ (-(1 / 2 : ℝ)) := fun w ↦ by
    have hinv : ((projSL hN1 P).1 w)⁻¹.1 * ((projSL hN1 P).1 w).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel ((projSL hN1 P).1 w))
    have hmul : (matPiNorm N (P.1.1 w).1) ^ (-(1 / 2 : ℝ)) * ((projSL hN1 P).1 w).1 = 1 := by
      change (matPiNorm N (P.1.1 w).1) ^ (-(1 / 2 : ℝ)) *
          (matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ) = 1
      rw [← posDef_rpow_add (matPiNorm_posDef (cone_posDef_real P w)), neg_add_cancel,
        posDef_rpow_zero (matPiNorm_posDef (cone_posDef_real P w))]
    have hu : IsUnit ((projSL hN1 P).1 w).1 :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [((projSL hN1 P).1 w).2]; exact isUnit_one)
    exact hu.mul_left_inj.mp (hinv.trans hmul.symm)
  have hginvC_eq : ∀ w : ComplexPlace F₀,
      (((projSL hN1 P).2 w)⁻¹).1 = (matPiNorm N (P.1.2 w).1) ^ (-(1 / 2 : ℝ)) := fun w ↦ by
    have hinv : ((projSL hN1 P).2 w)⁻¹.1 * ((projSL hN1 P).2 w).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel ((projSL hN1 P).2 w))
    have hmul : (matPiNorm N (P.1.2 w).1) ^ (-(1 / 2 : ℝ)) * ((projSL hN1 P).2 w).1 = 1 := by
      change (matPiNorm N (P.1.2 w).1) ^ (-(1 / 2 : ℝ)) *
          (matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ) = 1
      rw [← posDef_rpow_add (matPiNorm_posDef (cone_posDef_cpx P w)), neg_add_cancel,
        posDef_rpow_zero (matPiNorm_posDef (cone_posDef_cpx P w))]
    have hu : IsUnit ((projSL hN1 P).2 w).1 :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [((projSL hN1 P).2 w).2]; exact isUnit_one)
    exact hu.mul_left_inj.mp (hinv.trans hmul.symm)
  dsimp only [shiftedKernel]
  change _ = (∏ w : RealPlace F₀, fR w (((projSL hN1 P)⁻¹ * h').1 w).1) *
    (∏ w : ComplexPlace F₀, fC w (((projSL hN1 P)⁻¹ * h').2 w).1)
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [← hginvR_eq w]; rfl
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [← hginvC_eq w]; rfl

private theorem continuousOn_fderiv_shiftedKernel
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR_l2 : ∀ w, ContDiff ℝ ∞ (fR w)) (hfC_l2 : ∀ w, ContDiff ℝ ∞ (fC w)) :
    ContinuousOn (fun p : ArchHermSpace F₀ N × ArchProd F₀ N ↦
        fderiv ℝ (fun Q ↦ shiftedKernel fR fC Q p.2) p.1)
      ((archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ×ˢ Set.univ) := by
  have hKfun_cd_joint := contDiffOn_Kfun_joint (F₀ := F₀) (N := N) hfR_l2 hfC_l2
  let M := (RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ) × (ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ)
  let emb : ArchProd F₀ N → M := fun h' ↦ (fun w ↦ (h'.1 w).1, fun w ↦ (h'.2 w).1)
  have hemb_c : Continuous emb :=
    (continuous_pi fun w ↦
      continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)).prodMk
    (continuous_pi fun w ↦ continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd))
  have hfd_joint := (hKfun_cd_joint.fderiv_of_isOpen (m := 0)
    ((archPosConeOpens F₀ N).isOpen.prod isOpen_univ) (by simp)).continuousOn
  have hcomp_c : ContinuousOn (fun p : ArchHermSpace F₀ N × ArchProd F₀ N ↦
      (fderiv ℝ (fun q : ArchHermSpace F₀ N × M ↦
          (∏ w : RealPlace F₀, fR w ((matPiNorm N (q.1.1 w).1) ^ (-(1 / 2 : ℝ)) * q.2.1 w)) *
            (∏ w : ComplexPlace F₀, fC w ((matPiNorm N (q.1.2 w).1) ^ (-(1 / 2 : ℝ)) * q.2.2 w)))
        (p.1, emb p.2)).comp (ContinuousLinearMap.inl ℝ (ArchHermSpace F₀ N) M))
      ((archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ×ˢ Set.univ) :=
    let inlM := ContinuousLinearMap.inl ℝ (ArchHermSpace F₀ N) M
    ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := ArchHermSpace F₀ N)
      (F := ArchHermSpace F₀ N × M) (G := ℝ)).continuous.comp
        (continuous_id.prodMk (continuous_const (y := inlM)))).comp_continuousOn
      (hfd_joint.comp (continuous_fst.prodMk (hemb_c.comp continuous_snd)).continuousOn
        fun (p : ArchHermSpace F₀ N × ArchProd F₀ N) hp ↦ ⟨hp.1, trivial⟩)
  refine hcomp_c.congr fun p hp ↦ ?_
  have hdiff_j := (hKfun_cd_joint.contDiffAt
    (((archPosConeOpens F₀ N).isOpen.prod isOpen_univ).mem_nhds
      (x := (p.1, emb p.2)) ⟨hp.1, trivial⟩)).differentiableAt (by simp)
  have hinl : HasFDerivAt (fun x : ArchHermSpace F₀ N ↦ (x, emb p.2))
      (ContinuousLinearMap.inl ℝ (ArchHermSpace F₀ N) M) p.1 :=
    (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) (emb p.2) p.1)
  exact (hdiff_j.hasFDerivAt.comp p.1 hinl).fderiv

private theorem hasFDerivAt_shiftedKernel_integral (hN : 12 ≤ N)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℝ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fR w) ∧
      HasCompactSupport (fun g : SL(N, ℝ) ↦ fR w g.1))
    (hfC : ∀ w, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℂ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fC w) ∧
      HasCompactSupport (fun g : SL(N, ℂ) ↦ fC w g.1))
    (z : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom))
    (g : ArchProd F₀ N) {P₀ : ArchHermSpace F₀ N}
    (hP₀ : P₀ ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    HasFDerivAt
      (fun P ↦ ∫ h' : ArchProd F₀ N,
        shiftedKernel fR fC P h' * fundExt C z (g * h') ∂(archProdHaar μR μC))
      (∫ h' : ArchProd F₀ N,
        fundExt C z (g * h') • fderiv ℝ (fun Q ↦ shiftedKernel fR fC Q h') P₀
        ∂(archProdHaar μR μC)) P₀ ∧
    ContinuousAt
      (fun P ↦ ∫ h' : ArchProd F₀ N,
        fundExt C z (g * h') • fderiv ℝ (fun Q ↦ shiftedKernel fR fC Q h') P
        ∂(archProdHaar μR μC)) P₀ ∧
    Integrable (fun h' : ArchProd F₀ N ↦
        fundExt C z (g * h') • fderiv ℝ (fun Q ↦ shiftedKernel fR fC Q h') P₀)
      (archProdHaar μR μC) := by
  have hN1 : 1 ≤ N := by omega
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  have _ : LocallyCompactSpace SL(N, ℝ) := locCompact_sl ℝ N
  have _ : LocallyCompactSpace SL(N, ℂ) := locCompact_sl ℂ N
  have hfR_l2 : ∀ w, ContDiff ℝ ∞ (fR w) := fun w ↦ contDiff_l2Op_of_opNorm (hfR w).1
  have hfC_l2 : ∀ w, ContDiff ℝ ∞ (fC w) := fun w ↦ contDiff_l2Op_of_opNorm (hfC w).1
  let Kfun := shiftedKernel fR fC
  have hKfun_prod : ∀ (P : ArchPosCone F₀ N) (h' : ArchProd F₀ N),
      Kfun P.1 h' = prodKernel fR fC ((projSL hN1 P)⁻¹ * h') :=
    shiftedKernel_eq_prodKernel hN1 fR fC
  let D_Kfun (P : ArchHermSpace F₀ N) (h' : ArchProd F₀ N) : ArchHermSpace F₀ N →L[ℝ] ℝ :=
    fderiv ℝ (fun Q ↦ Kfun Q h') P
  have hKfun_cd : ∀ h' : ArchProd F₀ N, ContDiffOn ℝ ∞ (fun P ↦ Kfun P h')
      (archPosConeOpens F₀ N) := fun h' ↦ contDiffOn_shiftedKernel hfR_l2 hfC_l2 h'
  have hD_cont_joint : ContinuousOn (fun p : ArchHermSpace F₀ N × ArchProd F₀ N ↦
      D_Kfun p.1 p.2) ((archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ×ˢ Set.univ) :=
    continuousOn_fderiv_shiftedKernel hfR_l2 hfC_l2
  have hopen_proj : ContinuousOn (fun P : ArchHermSpace F₀ N ↦ projSLAmb hN1 P)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    continuousOn_projSLAmb (F₀ := F₀) hN1
  have hfz_m : Measurable (fundExt C z) := measurable_fundExt C (Lp.stronglyMeasurable z).measurable
  have hF_c : Continuous (prodKernel fR fC) :=
    continuous_prodKernel (fun w ↦ (hfR_l2 w).continuous.comp continuous_subtype_val)
      (fun w ↦ (hfC_l2 w).continuous.comp continuous_subtype_val)
  have hF_cs : HasCompactSupport (prodKernel fR fC) :=
    hasCompactSupport_prodKernel (fun w ↦ (hfR w).2) (fun w ↦ (hfC w).2)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (archPosConeOpens F₀ N).isOpen P₀ hP₀
  let ε := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  have hB_sub : Metric.closedBall P₀ ε ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    (Metric.closedBall_subset_ball (by dsimp only [ε]; linarith)).trans hr_sub
  have hB_c : IsCompact (Metric.closedBall P₀ ε) := isCompact_closedBall P₀ ε
  have hB_nhds : Metric.closedBall P₀ ε ∈ 𝓝 P₀ := Metric.closedBall_mem_nhds P₀ hε_pos
  let K₀ := tsupport (prodKernel fR fC)
  let K₁ : Set (ArchProd F₀ N) := (projSLAmb hN1 '' Metric.closedBall P₀ ε) * K₀
  have hK₁_c : IsCompact K₁ := (hB_c.image_of_continuousOn (hopen_proj.mono hB_sub)).mul hF_cs
  have hK₁_m : MeasurableSet K₁ := hK₁_c.isClosed.measurableSet
  have hvan_out : ∀ P ∈ Metric.closedBall P₀ ε, ∀ h' : ArchProd F₀ N, h' ∉ K₁ →
      Kfun P h' = 0 ∧ D_Kfun P h' = 0 := fun P hP h' hh' ↦ by
    have hnotK₀_nhds : ∀ᶠ Q in 𝓝 P, Kfun Q h' = 0 := by
      have hmem_open : P ∈ archPosConeOpens F₀ N := hB_sub hP
      have hnotK₀ : (projSLAmb hN1 P)⁻¹ * h' ∉ K₀ := fun hm ↦ hh' (by
        have heq : h' = projSLAmb hN1 P * ((projSLAmb hN1 P)⁻¹ * h') :=
          (mul_inv_cancel_left _ _).symm
        rw [heq]; exact Set.mul_mem_mul ⟨P, hP, rfl⟩ hm)
      have hcont_inv : ContinuousOn (fun Q ↦ (projSLAmb hN1 Q)⁻¹ * h')
          (archPosConeOpens F₀ N) := hopen_proj.inv.mul continuousOn_const
      have hpre := (hcont_inv P hmem_open).preimage_mem_nhdsWithin
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hnotK₀)
      rw [nhdsWithin_eq_nhds.mpr ((archPosConeOpens F₀ N).isOpen.mem_nhds hmem_open)] at hpre
      filter_upwards [(archPosConeOpens F₀ N).isOpen.mem_nhds hmem_open, hpre] with Q hQ hQnot
      rw [hKfun_prod ⟨Q, hQ⟩ h', ← projSLAmb_eq hN1 ⟨Q, hQ⟩]
      exact image_eq_zero_of_notMem_tsupport hQnot
    have heq0 : (fun Q ↦ Kfun Q h') =ᶠ[𝓝 P] fun _ ↦ (0 : ℝ) := hnotK₀_nhds
    exact ⟨hnotK₀_nhds.self_of_nhds, by
      dsimp only [D_Kfun]; rw [heq0.fderiv_eq, fderiv_const_apply]⟩
  have hD_c_BK : ContinuousOn (fun p : ArchHermSpace F₀ N × ArchProd F₀ N ↦ ‖D_Kfun p.1 p.2‖)
      (Metric.closedBall P₀ ε ×ˢ K₁) :=
    (hD_cont_joint.mono fun (p : ArchHermSpace F₀ N × ArchProd F₀ N) hp ↦
      ⟨hB_sub (Set.mem_prod.mp hp).1, trivial⟩).norm
  obtain ⟨MD, hMD⟩ := (hB_c.prod hK₁_c).exists_bound_of_continuousOn hD_c_BK
  let M : ℝ := max MD 0
  have hM_le : ∀ P ∈ Metric.closedBall P₀ ε, ∀ h' ∈ K₁, ‖D_Kfun P h'‖ ≤ M := fun P hP h' hh' ↦ by
    have h := hMD (P, h') ⟨hP, hh'⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hint_K₁ : IntegrableOn (fun h' ↦ fundExt C z (g * h')) K₁ μ :=
    integrableOn_fundExt_compact μ C (haar_cong_fund hN μ C) z g K₁ hK₁_c
  let bound : ArchProd F₀ N → ℝ := K₁.indicator (fun h' ↦ M * |fundExt C z (g * h')|)
  have hbound_int : Integrable bound μ :=
    (integrable_indicator_iff hK₁_m).mpr (hint_K₁.norm.const_mul M)
  have hmeas_D : ∀ P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      AEStronglyMeasurable (fun h' ↦ fundExt C z (g * h') • D_Kfun P h') μ := fun P hP ↦ by
    have hDc : Continuous (fun h' ↦ D_Kfun P h') :=
      hD_cont_joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hP, trivial⟩
    exact ((hfz_m.comp (measurable_const_mul g)).aestronglyMeasurable.smul
      hDc.aestronglyMeasurable)
  have hmeas_K : ∀ P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      AEStronglyMeasurable (fun h' ↦ Kfun P h' * fundExt C z (g * h')) μ := fun P hP ↦ by
    have hKc : Continuous (fun h' ↦ Kfun P h') := by
      have heq : (fun h' ↦ Kfun P h') = fun h' ↦ prodKernel fR fC ((projSL hN1 ⟨P, hP⟩)⁻¹ * h') :=
        funext fun h' ↦ hKfun_prod ⟨P, hP⟩ h'
      rw [heq]; exact hF_c.comp (continuous_const.mul continuous_id)
    exact hKc.aestronglyMeasurable.mul (hfz_m.comp (measurable_const_mul g)).aestronglyMeasurable
  have hK_int0 : Integrable (fun h' ↦ Kfun P₀ h' * fundExt C z (g * h')) μ := by
    obtain ⟨MK, hMK⟩ := hF_cs.exists_bound_of_continuous hF_c
    let MK' : ℝ := max MK 0
    refine ((integrable_indicator_iff hK₁_m).mpr (hint_K₁.norm.const_mul MK')).mono'
      (hmeas_K P₀ hP₀) (.of_forall fun h' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hh' : h' ∈ K₁
    · rw [Set.indicator_of_mem hh', hKfun_prod ⟨P₀, hP₀⟩ h']
      exact mul_le_mul_of_nonneg_right ((hMK _).trans (le_max_left _ _)) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hh',
        (hvan_out P₀ (Metric.mem_closedBall_self hε_pos.le) h' hh').1,
        abs_zero, zero_mul]
  have hbd_all : ∀ P ∈ Metric.closedBall P₀ ε, ∀ h' : ArchProd F₀ N,
      ‖fundExt C z (g * h') • D_Kfun P h'‖ ≤ bound h' := fun P hP h' ↦ by
    rw [norm_smul, Real.norm_eq_abs]; dsimp only [bound]
    by_cases hh' : h' ∈ K₁
    · rw [Set.indicator_of_mem hh', mul_comm]
      exact mul_le_mul_of_nonneg_right (hM_le P hP h' hh') (abs_nonneg _)
    · rw [Set.indicator_of_notMem hh', (hvan_out P hP h' hh').2, norm_zero, mul_zero]
  have hfd_at : HasFDerivAt (fun P ↦ ∫ h', Kfun P h' * fundExt C z (g * h') ∂μ)
      (∫ h', fundExt C z (g * h') • D_Kfun P₀ h' ∂μ) P₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le hB_nhds
      (Filter.eventually_of_mem hB_nhds fun P hP ↦ hmeas_K P (hB_sub hP))
      hK_int0 (hmeas_D P₀ hP₀) (.of_forall fun h' P hP ↦ hbd_all P hP h') hbound_int
      (.of_forall fun h' P hP ↦ ?_)
    have hdK : HasFDerivAt (fun Q ↦ Kfun Q h') (D_Kfun P h') P :=
      ((hKfun_cd h').contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
        (hB_sub hP))).differentiableAt (by simp) |>.hasFDerivAt
    simpa only [mul_comm (Kfun _ h') (fundExt C z (g * h'))] using
      hdK.const_mul (fundExt C z (g * h'))
  have hcont_at : ContinuousAt
      (fun P ↦ ∫ h' : ArchProd F₀ N, fundExt C z (g * h') • D_Kfun P h' ∂μ) P₀ :=
    continuousAt_of_dominated
      (Filter.eventually_of_mem hB_nhds fun P hP ↦ hmeas_D P (hB_sub hP))
      (Filter.eventually_of_mem hB_nhds fun P hP ↦ .of_forall fun h' ↦ hbd_all P hP h')
      hbound_int
      (.of_forall fun h' ↦ by
        have hDc : ContinuousOn (fun P : ArchHermSpace F₀ N ↦ D_Kfun P h')
            (archPosConeOpens F₀ N) :=
          ((hKfun_cd h').fderiv_of_isOpen (m := 0)
            (archPosConeOpens F₀ N).isOpen (by simp)).continuousOn
        exact (continuousAt_const (y := fundExt C z (g * h'))).smul
          (hDc.continuousAt ((archPosConeOpens F₀ N).isOpen.mem_nhds hP₀)))
  exact ⟨hfd_at, hcont_at, hbound_int.mono' (hmeas_D P₀ hP₀)
    (.of_forall fun h' ↦ hbd_all P₀ (Metric.mem_closedBall_self hε_pos.le) h')⟩

private theorem convFun_mul_projSL_c1 (hN : 12 ≤ N)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℝ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fR w) ∧
      HasCompactSupport (fun g : SL(N, ℝ) ↦ fR w g.1))
    (hfC : ∀ w, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℂ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fC w) ∧
      HasCompactSupport (fun g : SL(N, ℂ) ↦ fC w g.1))
    (z : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom))
    (g : ArchProd F₀ N) :
    let hN1 : 1 ≤ N := by omega
    ContDiffOn ℝ 1 (fun P ↦ convFun μR μC C fR fC z (g * projSLAmb hN1 P))
      (archPosConeOpens F₀ N) ∧
    fderiv ℝ (fun P ↦ convFun μR μC C fR fC z (g * projSLAmb hN1 P))
      (archConeBasepoint F₀ N).1 =
      ∫ h' : ArchProd F₀ N,
        fundExt C z (g * h') •
          fderiv ℝ (fun Q ↦ shiftedKernel fR fC Q h') (archConeBasepoint F₀ N).1
        ∂(archProdHaar μR μC) ∧
    Integrable (fun h' : ArchProd F₀ N ↦
        fundExt C z (g * h') •
          fderiv ℝ (fun Q ↦ shiftedKernel fR fC Q h') (archConeBasepoint F₀ N).1)
      (archProdHaar μR μC) := by
  intro hN1
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  have hshift_eq : ∀ P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      convFun μR μC C fR fC z (g * projSLAmb hN1 P) =
        ∫ h' : ArchProd F₀ N, shiftedKernel fR fC P h' * fundExt C z (g * h') ∂μ := fun P hP ↦ by
    rw [projSLAmb_eq hN1 ⟨P, hP⟩]
    change ∫ h : ArchProd F₀ N, prodKernel fR fC h *
      fundExt C z ((g * projSL hN1 ⟨P, hP⟩) * h) ∂μ = _
    have hmp : MeasurePreserving (MeasurableEquiv.mulLeft (projSL hN1 ⟨P, hP⟩)) μ μ :=
      measurePreserving_mul_left μ (projSL hN1 ⟨P, hP⟩)
    rw [← hmp.integral_comp' (g := fun h' ↦ shiftedKernel fR fC P h' * fundExt C z (g * h'))]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    simp only [MeasurableEquiv.coe_mulLeft, mul_assoc,
      shiftedKernel_eq_prodKernel hN1 fR fC ⟨P, hP⟩, inv_mul_cancel_left]
  have hdiff_every := fun (P₀ : ArchHermSpace F₀ N)
      (hP₀ : P₀ ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) ↦
    hasFDerivAt_shiftedKernel_integral hN μR μC C hfR hfC z g hP₀
  have hcd_int : ContDiffOn ℝ 1
      (fun P ↦ ∫ h' : ArchProd F₀ N, shiftedKernel fR fC P h' * fundExt C z (g * h') ∂μ)
      (archPosConeOpens F₀ N) := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (archPosConeOpens F₀ N).isOpen).mpr
      ⟨fun P hP ↦ (hdiff_every P hP).1.differentiableAt.differentiableWithinAt,
       by simp, contDiffOn_zero.mpr ?_⟩
    refine ContinuousOn.congr
      (f := fun P ↦ ∫ h', fundExt C z (g * h') • fderiv ℝ (fun Q ↦ shiftedKernel fR fC Q h') P ∂μ)
      (fun P hP ↦ (hdiff_every P hP).2.1.continuousWithinAt)
      fun P hP ↦ (hdiff_every P hP).1.fderiv
  refine ⟨hcd_int.congr hshift_eq, ?_, (hdiff_every _ (archConeBasepoint F₀ N).2).2.2⟩
  have hev_base : (fun P ↦ convFun μR μC C fR fC z (g * projSLAmb hN1 P)) =ᶠ[
      𝓝 (archConeBasepoint F₀ N).1]
      fun P ↦ ∫ h', shiftedKernel fR fC P h' * fundExt C z (g * h') ∂μ :=
    Filter.eventually_of_mem
      ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2) hshift_eq
  rw [hev_base.fderiv_eq, (hdiff_every _ (archConeBasepoint F₀ N).2).1.fderiv]

private theorem contDiffOn_convFun_mul_projSL (hN : 12 ≤ N)
    [DecidableEq (RealPlace F₀)] [DecidableEq (ComplexPlace F₀)]
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℝ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fR w) ∧
      HasCompactSupport (fun g : SL(N, ℝ) ↦ fR w g.1))
    (hfC : ∀ w, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℂ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fC w) ∧
      HasCompactSupport (fun g : SL(N, ℂ) ↦ fC w g.1))
    (z : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom))
    (g : ArchProd F₀ N) :
    let hN1 : 1 ≤ N := by omega
    ContDiffOn ℝ 1 (fun P ↦ convFun μR μC C fR fC z (g * projSLAmb hN1 P))
      (archPosConeOpens F₀ N) ∧
    ∀ V : ArchHermSpace F₀ N,
      fderiv ℝ (fun P ↦ convFun μR μC C fR fC z (g * projSLAmb hN1 P))
        (archConeBasepoint F₀ N).1 V =
        (∑ w : RealPlace F₀, ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
          cartanCoordCLM (Sum.inl (w, a)) (archConeBasepoint F₀ N).1 V *
            convFun μR μC C (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w))) fC z g) +
        (∑ w : ComplexPlace F₀, ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
          cartanCoordCLM (Sum.inr (w, a)) (archConeBasepoint F₀ N).1 V *
            convFun μR μC C fR
              (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w))) z g) := by
  intro hN1
  obtain ⟨hcd, hfd_int, hint_DK⟩ := convFun_mul_projSL_c1 hN μR μC C hfR hfC z g
  refine ⟨hcd, fun V ↦ ?_⟩
  rw [hfd_int]
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  have _ : LocallyCompactSpace SL(N, ℝ) := locCompact_sl ℝ N
  have _ : LocallyCompactSpace SL(N, ℂ) := locCompact_sl ℂ N
  have hfR_l2 : ∀ w, ContDiff ℝ ∞ (fR w) := fun w ↦ contDiff_l2Op_of_opNorm (hfR w).1
  have hfC_l2 : ∀ w, ContDiff ℝ ∞ (fC w) := fun w ↦ contDiff_l2Op_of_opNorm (hfC w).1
  let ginvR (w : RealPlace F₀) (P : ArchHermSpace F₀ N) : Matrix (Fin N) (Fin N) ℝ :=
    (matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ))
  let ginvC (w : ComplexPlace F₀) (P : ArchHermSpace F₀ N) : Matrix (Fin N) (Fin N) ℂ :=
    (matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ))
  let Kfun := shiftedKernel fR fC
  let D_Kfun (P : ArchHermSpace F₀ N) (h' : ArchProd F₀ N) : ArchHermSpace F₀ N →L[ℝ] ℝ :=
    fderiv ℝ (fun Q ↦ Kfun Q h') P
  have hfz_m : Measurable (fundExt C z) := measurable_fundExt C (Lp.stronglyMeasurable z).measurable
  -- Evaluate `D_Kfun (archConeBasepoint F₀ N).1 h' V` explicitly by the product rule
  let I₀ := (archConeBasepoint F₀ N).1
  have hDK_base : ∀ h' : ArchProd F₀ N,
      D_Kfun I₀ h' V =
        (∑ w : RealPlace F₀, ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
          cartanCoordCLM (Sum.inl (w, a)) I₀ V *
            prodKernel (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w))) fC h') +
        (∑ w : ComplexPlace F₀, ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
          cartanCoordCLM (Sum.inr (w, a)) I₀ V *
            prodKernel fR (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w))) h') :=
    fun h' ↦ by
      have h1R : ∀ w : RealPlace F₀, ginvR w I₀ = 1 := fun w ↦ by
        dsimp only [ginvR, I₀]; rw [show ((archConeBasepoint F₀ N).1.1 w).1 = 1 from rfl,
          matPiNorm_one, one_rpow]
      have h1C : ∀ w : ComplexPlace F₀, ginvC w I₀ = 1 := fun w ↦ by
        dsimp only [ginvC, I₀]; rw [show ((archConeBasepoint F₀ N).1.2 w).1 = 1 from rfl,
          matPiNorm_one, one_rpow]
      have hfdR : ∀ w : RealPlace F₀, HasFDerivAt (fun P ↦ fR w (ginvR w P * (h'.1 w).1))
          ((fderiv ℝ (fR w) (h'.1 w).1).comp
            (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip (h'.1 w).1).comp
              (fderiv ℝ (ginvR w) I₀))) I₀ := fun w ↦ by
        have hgi : HasFDerivAt (ginvR w) (fderiv ℝ (ginvR w) I₀) I₀ :=
          (ginvR_fderiv_base (F₀ := F₀) hN1 w V).1.hasFDerivAt
        have hmul : HasFDerivAt (fun P ↦ ginvR w P * (h'.1 w).1)
            (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip (h'.1 w).1).comp
              (fderiv ℝ (ginvR w) I₀)) I₀ :=
          ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip
            (h'.1 w).1).hasFDerivAt.comp I₀ hgi
        have hf : HasFDerivAt (fR w) (fderiv ℝ (fR w) (h'.1 w).1) (ginvR w I₀ * (h'.1 w).1) := by
          rw [h1R w, Matrix.one_mul]
          exact ((hfR_l2 w).differentiable (by simp)).differentiableAt.hasFDerivAt
        exact hf.comp I₀ hmul
      have hfdC : ∀ w : ComplexPlace F₀, HasFDerivAt (fun P ↦ fC w (ginvC w P * (h'.2 w).1))
          ((fderiv ℝ (fC w) (h'.2 w).1).comp
            (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip (h'.2 w).1).comp
              (fderiv ℝ (ginvC w) I₀))) I₀ := fun w ↦ by
        have hgi : HasFDerivAt (ginvC w) (fderiv ℝ (ginvC w) I₀) I₀ :=
          (ginvC_fderiv_base (F₀ := F₀) hN1 w V).1.hasFDerivAt
        have hmul : HasFDerivAt (fun P ↦ ginvC w P * (h'.2 w).1)
            (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip (h'.2 w).1).comp
              (fderiv ℝ (ginvC w) I₀)) I₀ :=
          ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip
            (h'.2 w).1).hasFDerivAt.comp I₀ hgi
        have hf : HasFDerivAt (fC w) (fderiv ℝ (fC w) (h'.2 w).1) (ginvC w I₀ * (h'.2 w).1) := by
          rw [h1C w, Matrix.one_mul]
          exact ((hfC_l2 w).differentiable (by simp)).differentiableAt.hasFDerivAt
        exact hf.comp I₀ hmul
      have hprodR := hasFDerivAt_finset_prod_real Finset.univ
        (fun w P ↦ fR w (ginvR w P * (h'.1 w).1)) _ I₀ fun w _ ↦ hfdR w
      have hprodC := hasFDerivAt_finset_prod_real Finset.univ
        (fun w P ↦ fC w (ginvC w P * (h'.2 w).1)) _ I₀ fun w _ ↦ hfdC w
      have htot := hprodR.mul hprodC
      rw [show D_Kfun I₀ h' = _ from htot.fderiv]
      simp only [add_apply, _root_.smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
      rw [add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hgi := (ginvR_fderiv_base (F₀ := F₀) hN1 w V).2
        rw [show fderiv ℝ (ginvR w) I₀ V = _ from hgi, Finset.sum_mul, map_sum,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_mul_assoc, map_smul, smul_eq_mul,
          fderiv_neg_mul_eq_leftDiff (hfR w).1 (symBasis ℝ N a).val (symBasis ℝ N a).tr (h'.1 w)]
        have hpk : prodKernel (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w))) fC h' =
            leftDiff (symBasis ℝ N a).val (fR w) (h'.1 w).1 *
              (∏ v ∈ Finset.univ.erase w, fR v (h'.1 v).1) *
              (∏ v : ComplexPlace F₀, fC v (h'.2 v).1) := by
          change (∏ v : RealPlace F₀,
              Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) v (h'.1 v).1) *
            (∏ v : ComplexPlace F₀, fC v (h'.2 v).1) = _
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), Function.update_self]
          congr 1; congr 1
          exact Finset.prod_congr rfl fun v hv ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
        have h1_prodR : ∏ j ∈ Finset.univ.erase w, fR j (ginvR j I₀ * (h'.1 j).1) =
            ∏ j ∈ Finset.univ.erase w, fR j (h'.1 j).1 :=
          Finset.prod_congr rfl fun j _ ↦ by rw [h1R j, Matrix.one_mul]
        have h1_prodC : ∏ j : ComplexPlace F₀, fC j (ginvC j I₀ * (h'.2 j).1) =
            ∏ j : ComplexPlace F₀, fC j (h'.2 j).1 :=
          Finset.prod_congr rfl fun j _ ↦ by rw [h1C j, Matrix.one_mul]
        rw [hpk, h1_prodR, h1_prodC]; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hgi := (ginvC_fderiv_base (F₀ := F₀) hN1 w V).2
        rw [show fderiv ℝ (ginvC w) I₀ V = _ from hgi, Finset.sum_mul, map_sum,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_mul_assoc, map_smul, smul_eq_mul,
          fderiv_neg_mul_eq_leftDiff (hfC w).1 (symBasis ℂ N a).val (symBasis ℂ N a).tr (h'.2 w)]
        have hpk : prodKernel fR (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w))) h' =
            (∏ v : RealPlace F₀, fR v (h'.1 v).1) *
              (leftDiff (symBasis ℂ N a).val (fC w) (h'.2 w).1 *
                ∏ v ∈ Finset.univ.erase w, fC v (h'.2 v).1) := by
          change (∏ v : RealPlace F₀, fR v (h'.1 v).1) *
            (∏ v : ComplexPlace F₀,
              Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) v (h'.2 v).1) = _
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), Function.update_self]
          congr 1; congr 1
          exact Finset.prod_congr rfl fun v hv ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
        have h1_prodR : ∏ j : RealPlace F₀, fR j (ginvR j I₀ * (h'.1 j).1) =
            ∏ j : RealPlace F₀, fR j (h'.1 j).1 :=
          Finset.prod_congr rfl fun j _ ↦ by rw [h1R j, Matrix.one_mul]
        have h1_prodC : ∏ j ∈ Finset.univ.erase w, fC j (ginvC j I₀ * (h'.2 j).1) =
            ∏ j ∈ Finset.univ.erase w, fC j (h'.2 j).1 :=
          Finset.prod_congr rfl fun j _ ↦ by rw [h1C j, Matrix.one_mul]
        rw [hpk, h1_prodR, h1_prodC]; ring
  have hint_term : ∀ (fR' : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
      (fC' : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ),
      (∀ w, Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR' w h.1) ∧
        HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR' w h.1)) →
      (∀ w, Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC' w h.1) ∧
        HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC' w h.1)) →
      Integrable (fun h' : ArchProd F₀ N ↦ prodKernel fR' fC' h' * fundExt C z (g * h')) μ := by
    intro fR' fC' hR' hC'
    have hc := continuous_prodKernel (fun w ↦ (hR' w).1) (fun w ↦ (hC' w).1)
    have hcs := hasCompactSupport_prodKernel (fun w ↦ (hR' w).2) (fun w ↦ (hC' w).2)
    obtain ⟨M', hM'⟩ := hcs.exists_bound_of_continuous hc
    let K' := tsupport (prodKernel fR' fC')
    refine ((integrable_indicator_iff hcs.isClosed.measurableSet).mpr
      ((integrableOn_fundExt_compact μ C (haar_cong_fund hN μ C) z g K' hcs).norm.const_mul
        (max M' 0))).mono'
      (hc.aestronglyMeasurable.mul (hfz_m.comp (measurable_const_mul g)).aestronglyMeasurable)
      (.of_forall fun h' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hh' : h' ∈ K'
    · rw [Set.indicator_of_mem hh']
      exact mul_le_mul_of_nonneg_right ((hM' h').trans (le_max_left _ _)) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hh', image_eq_zero_of_notMem_tsupport hh', abs_zero, zero_mul]
  have hupdR : ∀ (w : RealPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℝ N))) (v : RealPlace F₀),
      Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
        Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) v h.1) ∧
      HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
        Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) v h.1) := fun w a v ↦ by
    by_cases h : v = w
    · subst h; rw [Function.update_self]
      exact ⟨(contDiff_l2Op_of_opNorm (contDiff_leftDiff _ (hfR v).1)).continuous.comp
          continuous_subtype_val,
        compact_leftDiff _ (symBasis ℝ N a).tr (hfR v).1 (hfR v).2⟩
    · rw [Function.update_of_ne h]
      exact ⟨(hfR_l2 v).continuous.comp continuous_subtype_val, (hfR v).2⟩
  have hupdC : ∀ (w : ComplexPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℂ N)))
      (v : ComplexPlace F₀),
      Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
        Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) v h.1) ∧
      HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
        Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) v h.1) := fun w a v ↦ by
    by_cases h : v = w
    · subst h; rw [Function.update_self]
      exact ⟨(contDiff_l2Op_of_opNorm (contDiff_leftDiff _ (hfC v).1)).continuous.comp
          continuous_subtype_val,
        compact_leftDiff _ (symBasis ℂ N a).tr (hfC v).1 (hfC v).2⟩
    · rw [Function.update_of_ne h]
      exact ⟨(hfC_l2 v).continuous.comp continuous_subtype_val, (hfC v).2⟩
  have hfR_cont : ∀ v, Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v h.1) ∧
      HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v h.1) := fun v ↦
    ⟨(hfR_l2 v).continuous.comp continuous_subtype_val, (hfR v).2⟩
  have hfC_cont : ∀ v, Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v h.1) ∧
      HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v h.1) := fun v ↦
    ⟨(hfC_l2 v).continuous.comp continuous_subtype_val, (hfC v).2⟩
  rw [ContinuousLinearMap.integral_apply hint_DK V]
  have hrew_int : (fun h' : ArchProd F₀ N ↦ (fundExt C z (g * h') • D_Kfun I₀ h') V) =
      fun h' ↦
        (∑ w : RealPlace F₀, ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
          cartanCoordCLM (Sum.inl (w, a)) I₀ V *
            (prodKernel (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w))) fC h' *
              fundExt C z (g * h'))) +
        (∑ w : ComplexPlace F₀, ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
          cartanCoordCLM (Sum.inr (w, a)) I₀ V *
            (prodKernel fR (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w))) h' *
              fundExt C z (g * h'))) := funext fun h' ↦ by
    rw [_root_.smul_apply, smul_eq_mul, hDK_base h', mul_add,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    · refine Finset.sum_congr rfl fun w _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hrew_int, integral_add
      (integrable_sum_finset fun w _ ↦ integrable_sum_finset fun a _ ↦
        (hint_term _ _ (hupdR w a) hfC_cont).const_mul _)
      (integrable_sum_finset fun w _ ↦ integrable_sum_finset fun a _ ↦
        (hint_term _ _ hfR_cont (hupdC w a)).const_mul _)]
  congr 1
  · rw [integral_sum_finset fun w _ ↦ integrable_sum_finset fun a _ ↦
        (hint_term _ _ (hupdR w a) hfC_cont).const_mul _]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [integral_sum_finset fun a _ ↦ (hint_term _ _ (hupdR w a) hfC_cont).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul]; rfl
  · rw [integral_sum_finset fun w _ ↦ integrable_sum_finset fun a _ ↦
        (hint_term _ _ hfR_cont (hupdC w a)).const_mul _]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [integral_sum_finset fun a _ ↦ (hint_term _ _ hfR_cont (hupdC w a)).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul]; rfl

/-- **`C¹` Orbit Smoothness & Basepoint Derivative of `gardingRep`**: for every Gårding vector
`u ∈ gardingProdSub μR μC (fundKoopman)` and every `g : ArchProd F₀ N`, `P ↦ gardingRep u
(g * projSLAmb hN1 P)` is `C¹` on `archPosConeOpens F₀ N` with basepoint derivative given by
`lieDerivSym` (`\label{thm:br-gel-diff}`). -/
theorem contDiffOn_gardingRep_mul_projSL (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    {u : Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)}
    (hu : u ∈ gardingProdSub μR μC (fundKoopman (by omega) (archProdHaar μR μC) C))
    (g : ArchProd F₀ N) :
    let hN1 : 1 ≤ N := by omega
    ContDiffOn ℝ 1
      (fun P ↦ gardingRep (by omega) μR μC C (haar_cong_fund hN (archProdHaar μR μC) C) u
        (g * projSLAmb hN1 P))
      (archPosConeOpens F₀ N) ∧
    ∀ V : ArchHermSpace F₀ N,
      fderiv ℝ
        (fun P ↦ gardingRep (by omega) μR μC C (haar_cong_fund hN (archProdHaar μR μC) C) u
          (g * projSLAmb hN1 P))
        (archConeBasepoint F₀ N).1 V =
        ∑ α : ProdSymIdx F₀ N,
          cartanCoordCLM α (archConeBasepoint F₀ N).1 V *
            gardingRep (by omega) μR μC C (haar_cong_fund hN (archProdHaar μR μC) C)
              (lieDerivSym (fundKoopman (by omega) (archProdHaar μR μC) C) α u) g := by
  classical
  intro hN1
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  have hfin : μ C.fundDom < ⊤ := haar_cong_fund hN μ C
  let ρK := fundKoopman (by omega : 5 ≤ N) μ C
  have hunit : ρK.IsUnitary := unitary_fundKoopman (by omega) μ C
  have hsc : ρK.IsJointlyContinuous := cont_fundKoopman hN μ C
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨fR, fC, z, hfR, hfC, rfl⟩
    have hfR' : ∀ w, Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w h.1) ∧
        HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w h.1) := fun w ↦
      ⟨(contDiff_l2Op_of_opNorm (hfR w).1).continuous.comp continuous_subtype_val, (hfR w).2⟩
    have hfC' : ∀ w, Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w h.1) ∧
        HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w h.1) := fun w ↦
      ⟨(contDiff_l2Op_of_opNorm (hfC w).1).continuous.comp continuous_subtype_val, (hfC w).2⟩
    have hmem_gen : convList μR μC ρK fR fC (allPlacesList F₀) z ∈ gardingProdSub μR μC ρK :=
      Submodule.subset_span ⟨fR, fC, z, hfR, hfC, rfl⟩
    have hrep : gardingRep (by omega) μR μC C hfin
        (convList μR μC ρK fR fC (allPlacesList F₀) z) = convFun μR μC C fR fC z :=
      gardingRep_eq_of_spec (by omega) μR μC C hfin hmem_gen
        (continuous_convFun μR μC C hfin hfR' hfC' z)
        (convFun_cong_inv μR μC C fR fC z)
        (convFun_ae_eq_convList (by omega) μR μC C hfin hfR' hfC' z)
    obtain ⟨hcd, hfd⟩ := contDiffOn_convFun_mul_projSL hN μR μC C hfR hfC z g
    refine ⟨hrep ▸ hcd, fun V ↦ ?_⟩
    rw [hrep, hfd V, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      have hld := convList_lieDeriv_real μR μC hunit hsc fR fC hfR hfC w
        (symBasis ℝ N a).val (symBasis ℝ N a).tr z
      have hupd : ∀ v, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℝ) Matrix.linftyOpNormedAddCommGroup
          Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞)
            (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) v) ∧
          HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
            Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) v h.1) := fun v ↦ by
        by_cases hv : v = w
        · subst hv; rw [Function.update_self]
          exact ⟨contDiff_leftDiff _ (hfR v).1, compact_leftDiff _ (symBasis ℝ N a).tr
            (hfR v).1 (hfR v).2⟩
        · rw [Function.update_of_ne hv]; exact hfR v
      have hupd' : ∀ v, Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
            Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) v h.1) ∧
          HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
            Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) v h.1) := fun v ↦
        ⟨(contDiff_l2Op_of_opNorm (hupd v).1).continuous.comp continuous_subtype_val, (hupd v).2⟩
      have hrep_d := gardingRep_eq_of_spec (by omega) μR μC C hfin
        (Submodule.subset_span ⟨_, fC, z, hupd, hfC, rfl⟩)
        (continuous_convFun μR μC C hfin hupd' hfC' z)
        (convFun_cong_inv μR μC C _ fC z)
        (convFun_ae_eq_convList (by omega) μR μC C hfin hupd' hfC' z)
      change _ = gardingRep (by omega) μR μC C hfin
        (lieDeriv (ρReal ρK w) (symBasis ℝ N a).val (symBasis ℝ N a).tr _) g
      rw [hld, hrep_d]
    · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      have hld := convList_lieDeriv_cpx μR μC hunit hsc fR fC hfR hfC w
        (symBasis ℂ N a).val (symBasis ℂ N a).tr z
      have hupd : ∀ v, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℂ) Matrix.linftyOpNormedAddCommGroup
          Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞)
            (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) v) ∧
          HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
            Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) v h.1) := fun v ↦ by
        by_cases hv : v = w
        · subst hv; rw [Function.update_self]
          exact ⟨contDiff_leftDiff _ (hfC v).1, compact_leftDiff _ (symBasis ℂ N a).tr
            (hfC v).1 (hfC v).2⟩
        · rw [Function.update_of_ne hv]; exact hfC v
      have hupd' : ∀ v, Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
            Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) v h.1) ∧
          HasCompactSupport (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
            Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) v h.1) := fun v ↦
        ⟨(contDiff_l2Op_of_opNorm (hupd v).1).continuous.comp continuous_subtype_val, (hupd v).2⟩
      have hrep_d := gardingRep_eq_of_spec (by omega) μR μC C hfin
        (Submodule.subset_span ⟨fR, _, z, hfR, hupd, rfl⟩)
        (continuous_convFun μR μC C hfin hfR' hupd' z)
        (convFun_cong_inv μR μC C fR _ z)
        (convFun_ae_eq_convList (by omega) μR μC C hfin hfR' hupd' z)
      change _ = gardingRep (by omega) μR μC C hfin
        (lieDeriv (ρCpx ρK w) (symBasis ℂ N a).val (symBasis ℂ N a).tr _) g
      rw [hld, hrep_d]
  · simp_rw [gardingRep_zero]
    refine ⟨contDiffOn_const, fun V ↦ ?_⟩
    rw [show (fun _ : ArchHermSpace F₀ N ↦ (0 : ArchProd F₀ N → ℝ) _) = fun _ ↦ 0 from rfl,
      fderiv_const_apply]
    symm; refine Finset.sum_eq_zero fun α _ ↦ ?_
    have h0 : lieDerivSym ρK α 0 = 0 := by
      rcases α with ⟨w, a⟩ | ⟨w, a⟩
      · exact (hasLieDeriv_zero (ρReal ρK w) (symBasis ℝ N a).val (symBasis ℝ N a).tr).eq_lieDeriv
      · exact (hasLieDeriv_zero (ρCpx ρK w) (symBasis ℂ N a).val (symBasis ℂ N a).tr).eq_lieDeriv
    rw [h0, gardingRep_zero]; simp
  · rintro x y hx hy ⟨hcdx, hfdx⟩ ⟨hcdy, hfdy⟩
    have hfun : (fun P ↦ gardingRep (by omega) μR μC C hfin (x + y) (g * projSLAmb hN1 P)) =
        (fun P ↦ gardingRep (by omega) μR μC C hfin x (g * projSLAmb hN1 P)) +
          fun P ↦ gardingRep (by omega) μR μC C hfin y (g * projSLAmb hN1 P) := funext fun P ↦ by
      rw [gardingRep_add (by omega) μR μC C hfin hx hy]; rfl
    refine ⟨hfun ▸ hcdx.add hcdy, fun V ↦ ?_⟩
    have hdx := (hcdx.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
      (archConeBasepoint F₀ N).2)).differentiableAt one_ne_zero
    have hdy := (hcdy.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
      (archConeBasepoint F₀ N).2)).differentiableAt one_ne_zero
    rw [hfun, fderiv_add hdx hdy, add_apply, hfdx V, hfdy V,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hld : lieDerivSym ρK α (x + y) = lieDerivSym ρK α x + lieDerivSym ρK α y := by
      have hx' := gardingProd_isDiffProd μR μC hunit hsc hx
      have hy' := gardingProd_isDiffProd μR μC hunit hsc hy
      rcases α with ⟨w, a⟩ | ⟨w, a⟩
      · exact (hasLieDeriv_add
          (isDiffVec_hasDeriv (hx'.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)
          (isDiffVec_hasDeriv (hy'.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)).eq_lieDeriv
      · exact (hasLieDeriv_add
          (isDiffVec_hasDeriv (hx'.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)
          (isDiffVec_hasDeriv (hy'.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)).eq_lieDeriv
    rw [hld, gardingRep_add (by omega) μR μC C hfin
      (gardingProd_lieDerivSym μR μC hunit hsc α hx)
      (gardingProd_lieDerivSym μR μC hunit hsc α hy), Pi.add_apply, mul_add]
  · rintro c x hx ⟨hcdx, hfdx⟩
    have hfun : (fun P ↦ gardingRep (by omega) μR μC C hfin (c • x) (g * projSLAmb hN1 P)) =
        c • fun P ↦ gardingRep (by omega) μR μC C hfin x (g * projSLAmb hN1 P) := funext fun P ↦ by
      rw [gardingRep_smul (by omega) μR μC C hfin c hx]; rfl
    refine ⟨hfun ▸ hcdx.const_smul c, fun V ↦ ?_⟩
    have hdx := (hcdx.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
      (archConeBasepoint F₀ N).2)).differentiableAt one_ne_zero
    rw [hfun, fderiv_const_smul hdx, _root_.smul_apply, smul_eq_mul, hfdx V,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hld : lieDerivSym ρK α (c • x) = c • lieDerivSym ρK α x := by
      have hx' := gardingProd_isDiffProd μR μC hunit hsc hx
      rcases α with ⟨w, a⟩ | ⟨w, a⟩
      · exact (hasLieDeriv_smul c
          (isDiffVec_hasDeriv (hx'.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)).eq_lieDeriv
      · exact (hasLieDeriv_smul c
          (isDiffVec_hasDeriv (hx'.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)).eq_lieDeriv
    rw [hld, gardingRep_smul (by omega) μR μC C hfin c
        (gardingProd_lieDerivSym μR μC hunit hsc α hx),
      Pi.smul_apply, smul_eq_mul]; ring

end GardingDifferentiation

end PaperLib.Algebra.KTheory.BorelRegulator.GardingDiff

end
