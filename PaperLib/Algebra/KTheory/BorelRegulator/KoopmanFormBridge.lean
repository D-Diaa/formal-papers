/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFrameEval
public import PaperLib.MeasureTheory.Group.BorelFundamentalDomain

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Koopman Form Bridge: Infinitesimal Differentiation and Exterior Derivative

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`KoopmanFrameEval` and `BorelFundamentalDomain`, the infinitesimal differentiation theorem linking
smooth exterior derivatives on `ArchPosCone F₀ N` to the algebraic differential `extProd` on
`ProdFormSpace` for arbitrary discrete finite-moment (in particular, finite-covolume or
congruence) subgroups:

1. **One-Parameter Curve Differentiation (`realSymSum`, `cpxSymSum`, `realFrameDeriv`,
   `cpxFrameDeriv`, `hasDerivAt_slExp_conj`, `hasDerivAt_frameEval_real`,
   `hasDerivAt_frameEval_cpx`)**:
   computes pointwise derivatives of `frameEvalProdFun ωAmb I (q * γ(s))` along real and complex
   one-parameter subgroups `slExp (s • Y)`.
2. **General Bochner–FTC Criterion and Discrete Koopman (`frameEvalProdOn`,
   `memLp_of_poly_bound_on`, `memLp_frameEvalProdFun_on`,
   `hasDerivAt_koopman_of_curve_deriv`, `discreteKoopman`, `cont_discreteKoopman`)**:
   proves `L²` differentiability from pointwise curve derivatives and constructs the unitary,
   strongly continuous Koopman representation on `borelFundamentalDomain Γ` for any discrete
   finite-covolume subgroup `Γ`.
3. **Algebraic Exterior Derivative Identification (`isDiffProdForm_and_extProd_frameEvalProd`,
   `isDiffProdForm_and_extProd_frameEvalProd_discrete`)**:
   proves that every `C¹` `Γ`-invariant `d`-form with polynomial frame and derivative bounds and
   finite `(2 * max k₀ k₁)`-th `archEnv` moment yields an `IsDiffProdForm` element whose
   algebraic differential `extProd` equals `frameEvalProdOn (extDeriv ωAmb)` identically.
-/

open Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator
open CartanCoframe GardingOrbit HigherSiegelMoment KoopmanFrameEval PosDefPolar ProdFormLift
  ProductGardingMollifier ProductKugaForms ProductSpectralGap SymmetricConeForms
open PaperLib.Algebra.KTheory.GarlandSiegel
open ArchimedeanProductSiegel BochnerCocycleSmooth CartanCurvatureBound
  CartanSpaceBasis KugaFormSpace SmoothLieAction SmoothLieMollifier
open TauCeti
open scoped BigOperators ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix
  MatrixGroups MatrixOrder NNReal NumberField Pointwise symmDiff
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFormBridge

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. One-Parameter Curve Differentiation -/

section CurveDeriv

private lemma hasDerivAt_exp_smul {N : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Y)) (NormedSpace.exp (t • Y) * Y) t := by
  have h00 : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℝ _) ((0 : ℝ) • Y) := by
    simpa only [zero_smul] using hasFDerivAt_exp_zero_mat (N := N) (𝕜 := 𝕜)
  have h0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Y)) Y 0 :=
    (h00.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const Y)).congr_deriv (by simp)
  have hmul : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (t • Y) * NormedSpace.exp (s • Y))
      (NormedSpace.exp (t • Y) * Y) 0 :=
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)
      (NormedSpace.exp (t • Y))).hasFDerivAt.comp_hasDerivAt 0 h0).congr_deriv
      (by simp [ContinuousLinearMap.mul_apply'])
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ s - t) t
    (by rw [sub_self]; exact hmul.hasFDerivAt) hsub
  rw [show (fun s : ℝ ↦ NormedSpace.exp (s • Y)) =
      (fun u ↦ NormedSpace.exp (t • Y) * NormedSpace.exp (u • Y)) ∘ (fun s ↦ s - t) from
    funext fun s ↦ by simpa only [add_sub_cancel, slExp_val, Matrix.SpecialLinearGroup.coe_mul,
      Function.comp_apply] using congrArg Subtype.val (slExp_add Y hY t (s - t))]
  exact h1.congr_deriv (by simp)

/-- Derivative of `s ↦ A * slExp(s • Y) * B * slExp(s • Y)ᴴ * Aᴴ` along a traceless matrix `Y`
(`\label{lem:br-kfb-deriv}`). -/
public theorem hasDerivAt_slExp_conj {N : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) (A B : Matrix (Fin N) (Fin N) 𝕜)
    (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ A * (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1 * B *
        (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1ᴴ * Aᴴ)
      (A * (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1 * (Y * B + B * Yᴴ) *
        (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1ᴴ * Aᴴ) t := by
  have hexp := hasDerivAt_exp_smul Y hY t
  let conjL : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M ↦ by simp [Matrix.conjTranspose_smul], cont := continuous_star }
  have hexpH : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • Y))ᴴ)
      (Yᴴ * (NormedSpace.exp (t • Y))ᴴ) t :=
    (conjL.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv
      (by change (NormedSpace.exp (t • Y) * Y)ᴴ = _; rw [Matrix.conjTranspose_mul])
  let mulL := ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)
  have hL := (mulL.flip B).hasFDerivAt.comp_hasDerivAt t
    ((mulL A).hasFDerivAt.comp_hasDerivAt t hexp)
  have hR := (mulL.flip Aᴴ).hasFDerivAt.comp_hasDerivAt t hexpH
  refine ((hL.mul hR).congr_of_eventuallyEq (.of_forall fun s ↦ by
    simp only [mulL, Pi.mul_apply, Function.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', slExp_val, Matrix.mul_assoc])).congr_deriv ?_
  simp only [mulL, Function.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', slExp_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

private lemma hasDerivAt_conj_selfAdjoint {N : ℕ} {𝕜 : Type} [RCLike 𝕜] (c : ℝ)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    (A B : Matrix (Fin N) (Fin N) 𝕜) (hB : IsSelfAdjoint B)
    (f : ℝ → selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜))
    (D : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜)) (t : ℝ)
    (hf : ∀ s : ℝ, (f s).1 = c •
      (A * (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1 * B *
        (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1ᴴ * Aᴴ))
    (hD : D.1 =
      A * (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1 * (c • (Y * B + B * Yᴴ)) *
        (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1ᴴ * Aᴴ) :
    HasDerivAt f D t := by
  have hd := ((CartanCoframe.selfAdjointProjL 𝕜 N).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_slExp_conj Y hY A B t)).const_smul c
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ Subtype.ext ?_)).congr_deriv (Subtype.ext ?_)
  · have hsa : IsSelfAdjoint
        (A * (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1 * B *
          (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1ᴴ * Aᴴ) := by
      simpa only [Matrix.mul_assoc, Matrix.conjTranspose_mul] using
        isSelfAdjoint_conj (A * (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1) hB
    rw [hf s, Pi.smul_apply, Submodule.coe_smul, Function.comp_apply,
      CartanCoframe.selfAdjointProjL_val hsa]
  · have hsa : IsSelfAdjoint
        (A * (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1 * (Y * B + B * Yᴴ) *
          (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1ᴴ * Aᴴ) := by
      simpa only [Matrix.mul_assoc, Matrix.conjTranspose_mul] using
        isSelfAdjoint_conj (A * (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1)
          (by change star _ = _; rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, show Bᴴ = B from hB, add_comm])
    rw [hD, Submodule.coe_smul, CartanCoframe.selfAdjointProjL_val hsa]
    simp only [Matrix.smul_mul, Matrix.mul_smul]

private lemma pe_inl_1 {F₀ : Type} [Field F₀] {N : ℕ} (w v : RealPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℝ N))) : (prodSymElem (F₀ := F₀) (N := N)
      (Sum.inl (w, a))).1 v = @ite _ (v = w) (Classical.propDecidable _)
      ⟨(symBasis ℝ N a).val, (symBasis ℝ N a).herm⟩ 0 := rfl
private lemma pe_inl_2 {F₀ : Type} [Field F₀] {N : ℕ} (w : RealPlace F₀) (v : ComplexPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℝ N))) :
    (prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w, a))).2 v = 0 := rfl
private lemma pe_inr_1 {F₀ : Type} [Field F₀] {N : ℕ} (w : ComplexPlace F₀) (v : RealPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℂ N))) :
    (prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w, a))).1 v = 0 := rfl
private lemma pe_inr_2 {F₀ : Type} [Field F₀] {N : ℕ} (w v : ComplexPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℂ N))) : (prodSymElem (F₀ := F₀) (N := N)
      (Sum.inr (w, a))).2 v = @ite _ (v = w) (Classical.propDecidable _)
      ⟨(symBasis ℂ N a).val, (symBasis ℂ N a).herm⟩ 0 := rfl

/-- Placewise self-adjoint embedding `Y ↦ Y + Yᴴ` at a real place `w`
(`\label{def:br-kfb-deriv}`). -/
public noncomputable def realSymSum {F₀ : Type} [Field F₀] {N : ℕ}
    (w : RealPlace F₀) (Y : Matrix (Fin N) (Fin N) ℝ) : ArchHermSpace F₀ N :=
  (fun v ↦ @ite _ (v = w) (Classical.propDecidable _) ⟨Y + Yᴴ, by
    change star (Y + Yᴴ) = _; simp [Matrix.star_eq_conjTranspose, add_comm]⟩ 0, fun _ ↦ 0)

/-- Placewise self-adjoint embedding `Y ↦ Y + Yᴴ` at a complex place `w`
(`\label{def:br-kfb-deriv}`). -/
public noncomputable def cpxSymSum {F₀ : Type} [Field F₀] {N : ℕ}
    (w : ComplexPlace F₀) (Y : Matrix (Fin N) (Fin N) ℂ) : ArchHermSpace F₀ N :=
  (fun _ ↦ 0, fun v ↦ @ite _ (v = w) (Classical.propDecidable _) ⟨Y + Yᴴ, by
    change star (Y + Yᴴ) = _; simp [Matrix.star_eq_conjTranspose, add_comm]⟩ 0)

/-- Placewise infinitesimal frame variation `2 • (Y V_w + V_w Yᴴ)` at a real place `w`
(`\label{def:br-kfb-deriv}`). -/
public noncomputable def realFrameDeriv {F₀ : Type} [Field F₀] {N : ℕ}
    (w : RealPlace F₀) (Y : Matrix (Fin N) (Fin N) ℝ)
    (α : ProdSymIdx F₀ N) : ArchHermSpace F₀ N :=
  match α with
  | Sum.inl (w', a) => @ite _ (w' = w) (Classical.propDecidable _)
      (fun v ↦ @ite _ (v = w) (Classical.propDecidable _)
        ⟨(2 : ℝ) • (Y * (symBasis ℝ N a).val + (symBasis ℝ N a).val * Yᴴ), by
          change star _ = _; rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, (symBasis ℝ N a).herm, star_trivial, add_comm]⟩
        0, fun _ ↦ 0) 0
  | Sum.inr _ => 0

/-- Placewise infinitesimal frame variation `2 • (Y V_w + V_w Yᴴ)` at a complex place `w`
(`\label{def:br-kfb-deriv}`). -/
public noncomputable def cpxFrameDeriv {F₀ : Type} [Field F₀] {N : ℕ}
    (w : ComplexPlace F₀) (Y : Matrix (Fin N) (Fin N) ℂ)
    (α : ProdSymIdx F₀ N) : ArchHermSpace F₀ N :=
  match α with
  | Sum.inl _ => 0
  | Sum.inr (w', a) => @ite _ (w' = w) (Classical.propDecidable _)
      (fun _ ↦ 0, fun v ↦ @ite _ (v = w) (Classical.propDecidable _)
        ⟨(2 : ℝ) • (Y * (symBasis ℂ N a).val + (symBasis ℂ N a).val * Yᴴ), by
          change star _ = _; rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, (symBasis ℂ N a).herm, star_trivial, add_comm]⟩
        0) 0

section PlaceDeriv

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

private lemma hasDerivAt_alt_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : ℝ → E [⋀^Fin d]→L[ℝ] ℝ} {f' : E [⋀^Fin d]→L[ℝ] ℝ}
    {v : Fin d → ℝ → E} {v' : Fin d → E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hv : ∀ i : Fin d, HasDerivAt (v i) (v' i) t) :
    HasDerivAt (fun s : ℝ ↦ f s (fun i ↦ v i s))
      (f' (fun i ↦ v i t) + ∑ j : Fin d, f t (Function.update (fun i ↦ v i t) j (v' j))) t := by
  have htoM : HasDerivAt (fun s : ℝ ↦ (f s).toContinuousMultilinearMap)
      f'.toContinuousMultilinearMap t :=
    ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
      (E := E) (F := ℝ) (ι := Fin d)).hasFDerivAt.comp_hasDerivAt t hf).congr_deriv rfl
  have hfd_eval := (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry (𝕜 := ℝ)
    (E := fun _ : Fin d ↦ E) (F := ℝ)
    ((f t).toContinuousMultilinearMap, fun i ↦ v i t)).hasFDerivAt
  have hres := hfd_eval.comp_hasDerivAt t (htoM.prodMk (hasDerivAt_pi.2 hv))
  exact hres.congr_deriv (by
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.linearDeriv_apply,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap])

private lemma hasDerivAt_frameEval_combine {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcd : ContDiffOn ℝ 1 ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (I : Fin d → ProdSymIdx F₀ N) (q : ArchProd F₀ N) (γ : ℝ → ArchProd F₀ N)
    (S : ArchHermSpace F₀ N) (F : ProdSymIdx F₀ N → ArchHermSpace F₀ N) (t : ℝ)
    (hc_der : HasDerivAt (fun s : ℝ ↦ (archConeAct (q * γ s) (archConeBasepoint F₀ N)).1)
      (archHermAct (q * γ t) S) t)
    (hv_der : ∀ i : Fin d,
      HasDerivAt (fun s : ℝ ↦ (2 : ℝ) • archHermAct (q * γ s) (prodSymElem (I i)))
        (archHermAct (q * γ t) (F (I i))) t) :
    HasDerivAt (fun s : ℝ ↦ frameEvalProdFun ωAmb I (q * γ s))
      ((fderiv ℝ ωAmb (archConeAct (q * γ t) (archConeBasepoint F₀ N)).1
          (archHermAct (q * γ t) S))
          (fun i ↦ (2 : ℝ) • archHermAct (q * γ t) (prodSymElem (I i))) +
        ∑ j : Fin d, ωAmb (archConeAct (q * γ t) (archConeBasepoint F₀ N)).1
          (Function.update (fun i ↦ (2 : ℝ) • archHermAct (q * γ t) (prodSymElem (I i))) j
            (archHermAct (q * γ t) (F (I j))))) t := by
  have hω_diff : DifferentiableAt ℝ ωAmb (archConeAct (q * γ t) (archConeBasepoint F₀ N)).1 :=
    (hcd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
      (archConeAct (q * γ t) (archConeBasepoint F₀ N)).2)).differentiableAt one_ne_zero
  exact hasDerivAt_alt_eval (hω_diff.hasFDerivAt.comp_hasDerivAt t hc_der) hv_der

private lemma hcoe_fst (g : ArchProd F₀ N) (v : RealPlace F₀) :
    ((archConeAct g (archConeBasepoint F₀ N)).1.1 v).1 = (g.1 v).1 * 1 * (g.1 v).1ᴴ := by
  rw [coe_archConeAct, archHermAct_fst_val, archConeBasepoint_fst_val]

private lemma hcoe_snd (g : ArchProd F₀ N) (v : ComplexPlace F₀) :
    ((archConeAct g (archConeBasepoint F₀ N)).1.2 v).1 = (g.2 v).1 * 1 * (g.2 v).1ᴴ := by
  rw [coe_archConeAct, archHermAct_snd_val, archConeBasepoint_snd_val]

/-- Pointwise derivative of `frameEvalProdFun ωAmb I (q * γ s)` along a real-place one-parameter
subgroup `γ(s) = realFactorHom w (slExp (s • Y))` (`\label{lem:br-kfb-deriv}`). -/
public theorem hasDerivAt_frameEval_real {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcd : ContDiffOn ℝ 1 ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (I : Fin d → ProdSymIdx F₀ N) (w : RealPlace F₀)
    (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Y.trace = 0) (q : ArchProd F₀ N) (t : ℝ) :
    let γ : ℝ → ArchProd F₀ N := fun s ↦
      realFactorHom F₀ N w (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))
    HasDerivAt (fun s : ℝ ↦ frameEvalProdFun ωAmb I (q * γ s))
      ((fderiv ℝ ωAmb (archConeAct (q * γ t) (archConeBasepoint F₀ N)).1
          (archHermAct (q * γ t) (realSymSum w Y)))
          (fun i ↦ (2 : ℝ) • archHermAct (q * γ t) (prodSymElem (I i))) +
        ∑ j : Fin d, ωAmb (archConeAct (q * γ t) (archConeBasepoint F₀ N)).1
          (Function.update (fun i ↦ (2 : ℝ) • archHermAct (q * γ t) (prodSymElem (I i))) j
            (archHermAct (q * γ t) (realFrameDeriv w Y (I j))))) t := by
  classical
  intro γ
  have hqγR : ∀ s v, ((q * γ s).1 v).1 = (q.1 v).1 *
      (if v = w then (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1 else 1) :=
    fun s v ↦ by
      have h1 : (realFactorHom F₀ N w
          (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))).1 v =
          @ite _ (v = w) (Classical.propDecidable _) (slExp (s • Y) _) 1 := rfl
      rw [show ((q * γ s).1 v).1 = (q.1 v).1 *
          ((realFactorHom F₀ N w (slExp (s • Y) _)).1 v).1 from rfl, h1]
      by_cases h : v = w <;> simp only [h, ↓reduceIte, Matrix.SpecialLinearGroup.coe_one, mul_one]
  let base := archHermAct q (archConeBasepoint F₀ N).1
  refine hasDerivAt_frameEval_combine hcd I q γ (realSymSum w Y) (realFrameDeriv w Y) t ?_ ?_
  · refine (hasDerivAt_pi.2 fun v : RealPlace F₀ ↦ ?_).prodMk
      (hasDerivAt_pi.2 fun v : ComplexPlace F₀ ↦ ?_)
    · by_cases hvw : v = w
      · subst hvw
        refine hasDerivAt_conj_selfAdjoint 1 Y hY (q.1 v).1 1 (IsSelfAdjoint.one _) _ _ t
          (fun s ↦ by rw [hcoe_fst, hqγR]; simp only [↓reduceIte, one_smul,
            Matrix.conjTranspose_mul, Matrix.mul_assoc])
          (by erw [archHermAct_fst_val]; rw [hqγR]; simp only [↓reduceIte, one_smul,
            Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, realSymSum])
      · exact ((hasDerivAt_const t (base.1 v)).congr_of_eventuallyEq (.of_forall fun s ↦
          Subtype.ext (by
            rw [hcoe_fst, archHermAct_fst_val, archConeBasepoint_fst_val, hqγR]
            simp only [hvw, ↓reduceIte, Matrix.mul_one]))).congr_deriv
          (Subtype.ext (by erw [archHermAct_fst_val]; simp [realSymSum, hvw]))
    · exact ((hasDerivAt_const t (base.2 v)).congr_of_eventuallyEq (.of_forall fun s ↦
        Subtype.ext (by
          rw [hcoe_snd, archHermAct_snd_val, archConeBasepoint_snd_val]
          change ((q.2 v).1 * 1) * _ * ((q.2 v).1 * 1)ᴴ = _; simp))).congr_deriv
        (Subtype.ext (by erw [archHermAct_snd_val]; simp [realSymSum]))
  · intro i; rcases hi : I i with ⟨w', a⟩ | ⟨w', a⟩
    · by_cases hww : w' = w
      · subst hww
        refine (hasDerivAt_pi.2 fun v : RealPlace F₀ ↦ ?_).prodMk
          (hasDerivAt_pi.2 fun v : ComplexPlace F₀ ↦ ?_)
        · by_cases hvw : v = w'
          · subst hvw
            exact hasDerivAt_conj_selfAdjoint 2 Y hY (q.1 v).1 (symBasis ℝ N a).val
              (symBasis ℝ N a).herm _ _ t
              (fun s ↦ by
                simp only [Pi.smul_apply, Submodule.coe_smul]; rw [archHermAct_fst_val, hqγR]
                simp only [pe_inl_1, ↓reduceIte, Matrix.conjTranspose_mul, Matrix.mul_assoc])
              (by erw [archHermAct_fst_val]; rw [hqγR]; simp only [realFrameDeriv, ↓reduceIte,
                    Matrix.conjTranspose_mul, Matrix.mul_assoc])
          · exact ((hasDerivAt_const t (0 : _)).congr_of_eventuallyEq (.of_forall fun s ↦
              Subtype.ext (by
                simp only [Pi.smul_apply, Submodule.coe_smul]; rw [archHermAct_fst_val]
                simp [pe_inl_1, hvw]))).congr_deriv
              (Subtype.ext (by erw [archHermAct_fst_val]; simp [realFrameDeriv, hvw]))
        · exact ((hasDerivAt_const t (0 : _)).congr_of_eventuallyEq (.of_forall fun s ↦
            Subtype.ext (by
              simp only [Pi.smul_apply, Submodule.coe_smul]; rw [archHermAct_snd_val]
              simp [pe_inl_2]))).congr_deriv
            (Subtype.ext (by erw [archHermAct_snd_val]; simp [realFrameDeriv]))
      · rw [show (fun s : ℝ ↦ (2 : ℝ) • archHermAct (q * γ s) (prodSymElem (Sum.inl (w', a)))) =
            fun _ ↦ (2 : ℝ) • archHermAct q (prodSymElem (Sum.inl (w', a))) from funext fun s ↦
          Prod.ext (funext fun v ↦ Subtype.ext (by
            simp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul]
            rw [archHermAct_fst_val, archHermAct_fst_val]
            by_cases hvw : v = w'
            · subst hvw; rw [hqγR]; simp only [hww, ↓reduceIte, Matrix.mul_one]
            · simp [pe_inl_1, hvw]))
            (funext fun v ↦ Subtype.ext (by
              simp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul]
              rw [archHermAct_snd_val, archHermAct_snd_val]; simp [pe_inl_2])),
          show realFrameDeriv w Y (Sum.inl (w', a)) = 0 by simp [realFrameDeriv, hww], map_zero]
        exact hasDerivAt_const t _
    · rw [show (fun s : ℝ ↦ (2 : ℝ) • archHermAct (q * γ s) (prodSymElem (Sum.inr (w', a)))) =
          fun _ ↦ (2 : ℝ) • archHermAct q (prodSymElem (Sum.inr (w', a))) from funext fun s ↦
        Prod.ext (funext fun v ↦ Subtype.ext (by
            simp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul]
            rw [archHermAct_fst_val, archHermAct_fst_val]; simp [pe_inr_1]))
          (funext fun v ↦ Subtype.ext (by
            simp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul]
            rw [archHermAct_snd_val, archHermAct_snd_val,
              show ((q * γ s).2 v).1 = (q.2 v).1 from by change (q.2 v).1 * 1 = _; simp])),
        show realFrameDeriv w Y (Sum.inr (w', a)) = 0 from rfl, map_zero]
      exact hasDerivAt_const t _

/-- Pointwise derivative of `frameEvalProdFun ωAmb I (q * γ s)` along a complex-place
one-parameter subgroup `γ(s) = cpxFactorHom w (slExp (s • Y))` (`\label{lem:br-kfb-deriv}`). -/
public theorem hasDerivAt_frameEval_cpx {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcd : ContDiffOn ℝ 1 ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (I : Fin d → ProdSymIdx F₀ N) (w : ComplexPlace F₀)
    (Y : Matrix (Fin N) (Fin N) ℂ) (hY : Y.trace = 0) (q : ArchProd F₀ N) (t : ℝ) :
    let γ : ℝ → ArchProd F₀ N := fun s ↦
      cpxFactorHom F₀ N w (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))
    HasDerivAt (fun s : ℝ ↦ frameEvalProdFun ωAmb I (q * γ s))
      ((fderiv ℝ ωAmb (archConeAct (q * γ t) (archConeBasepoint F₀ N)).1
          (archHermAct (q * γ t) (cpxSymSum w Y)))
          (fun i ↦ (2 : ℝ) • archHermAct (q * γ t) (prodSymElem (I i))) +
        ∑ j : Fin d, ωAmb (archConeAct (q * γ t) (archConeBasepoint F₀ N)).1
          (Function.update (fun i ↦ (2 : ℝ) • archHermAct (q * γ t) (prodSymElem (I i))) j
            (archHermAct (q * γ t) (cpxFrameDeriv w Y (I j))))) t := by
  classical
  intro γ
  have hqγC : ∀ s v, ((q * γ s).2 v).1 = (q.2 v).1 *
      (if v = w then (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1 else 1) :=
    fun s v ↦ by
      have h1 : (cpxFactorHom F₀ N w
          (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))).2 v =
          @ite _ (v = w) (Classical.propDecidable _) (slExp (s • Y) _) 1 := rfl
      rw [show ((q * γ s).2 v).1 = (q.2 v).1 *
          ((cpxFactorHom F₀ N w (slExp (s • Y) _)).2 v).1 from rfl, h1]
      by_cases h : v = w <;> simp only [h, ↓reduceIte, Matrix.SpecialLinearGroup.coe_one, mul_one]
  let base := archHermAct q (archConeBasepoint F₀ N).1
  refine hasDerivAt_frameEval_combine hcd I q γ (cpxSymSum w Y) (cpxFrameDeriv w Y) t ?_ ?_
  · refine (hasDerivAt_pi.2 fun v : RealPlace F₀ ↦ ?_).prodMk
      (hasDerivAt_pi.2 fun v : ComplexPlace F₀ ↦ ?_)
    · exact ((hasDerivAt_const t (base.1 v)).congr_of_eventuallyEq (.of_forall fun s ↦
        Subtype.ext (by
          rw [hcoe_fst, archHermAct_fst_val, archConeBasepoint_fst_val]
          change ((q.1 v).1 * 1) * _ * ((q.1 v).1 * 1)ᴴ = _; simp))).congr_deriv
        (Subtype.ext (by erw [archHermAct_fst_val]; simp [cpxSymSum]))
    · by_cases hvw : v = w
      · subst hvw
        refine hasDerivAt_conj_selfAdjoint 1 Y hY (q.2 v).1 1 (IsSelfAdjoint.one _) _ _ t
          (fun s ↦ by rw [hcoe_snd, hqγC]; simp only [↓reduceIte, one_smul,
            Matrix.conjTranspose_mul, Matrix.mul_assoc])
          (by erw [archHermAct_snd_val]; rw [hqγC]; simp only [↓reduceIte, one_smul,
            Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, cpxSymSum])
      · exact ((hasDerivAt_const t (base.2 v)).congr_of_eventuallyEq (.of_forall fun s ↦
          Subtype.ext (by
            rw [hcoe_snd, archHermAct_snd_val, archConeBasepoint_snd_val, hqγC]
            simp only [hvw, ↓reduceIte, Matrix.mul_one]))).congr_deriv
          (Subtype.ext (by erw [archHermAct_snd_val]; simp [cpxSymSum, hvw]))
  · intro i; rcases hi : I i with ⟨w', a⟩ | ⟨w', a⟩
    · rw [show (fun s : ℝ ↦ (2 : ℝ) • archHermAct (q * γ s) (prodSymElem (Sum.inl (w', a)))) =
          fun _ ↦ (2 : ℝ) • archHermAct q (prodSymElem (Sum.inl (w', a))) from funext fun s ↦
        Prod.ext (funext fun v ↦ Subtype.ext (by
          simp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul]
          rw [archHermAct_fst_val, archHermAct_fst_val,
            show ((q * γ s).1 v).1 = (q.1 v).1 from by change (q.1 v).1 * 1 = _; simp]))
          (funext fun v ↦ Subtype.ext (by
            simp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul]
            rw [archHermAct_snd_val, archHermAct_snd_val]; simp [pe_inl_2])),
        show cpxFrameDeriv w Y (Sum.inl (w', a)) = 0 from rfl, map_zero]
      exact hasDerivAt_const t _
    · by_cases hww : w' = w
      · subst hww
        refine (hasDerivAt_pi.2 fun v : RealPlace F₀ ↦ ?_).prodMk
          (hasDerivAt_pi.2 fun v : ComplexPlace F₀ ↦ ?_)
        · exact ((hasDerivAt_const t (0 : _)).congr_of_eventuallyEq (.of_forall fun s ↦
            Subtype.ext (by
              simp only [Pi.smul_apply, Submodule.coe_smul]; rw [archHermAct_fst_val]
              simp [pe_inr_1]))).congr_deriv
            (Subtype.ext (by
              change _ = ((archHermAct (q * γ t) (cpxFrameDeriv w' Y (Sum.inr (w', a)))).1 v).1
              rw [archHermAct_fst_val]; simp [cpxFrameDeriv]))
        · by_cases hvw : v = w'
          · subst hvw
            exact hasDerivAt_conj_selfAdjoint 2 Y hY (q.2 v).1 (symBasis ℂ N a).val
              (symBasis ℂ N a).herm _ _ t
              (fun s ↦ by
                simp only [Pi.smul_apply, Submodule.coe_smul]; rw [archHermAct_snd_val, hqγC]
                simp only [pe_inr_2, ↓reduceIte, Matrix.conjTranspose_mul, Matrix.mul_assoc])
              (by change ((archHermAct (q * γ t) (cpxFrameDeriv v Y (Sum.inr (v, a)))).2 v).1 = _
                  rw [archHermAct_snd_val, hqγC]
                  simp only [cpxFrameDeriv, ↓reduceIte, Matrix.conjTranspose_mul, Matrix.mul_assoc])
          · exact ((hasDerivAt_const t (0 : _)).congr_of_eventuallyEq (.of_forall fun s ↦
              Subtype.ext (by
                simp only [Pi.smul_apply, Submodule.coe_smul]; rw [archHermAct_snd_val]
                simp [pe_inr_2, hvw]))).congr_deriv
              (Subtype.ext (by
                change _ = ((archHermAct (q * γ t) (cpxFrameDeriv w' Y (Sum.inr (w', a)))).2 v).1
                rw [archHermAct_snd_val]; simp [cpxFrameDeriv, hvw]))
      · rw [show (fun s : ℝ ↦ (2 : ℝ) • archHermAct (q * γ s) (prodSymElem (Sum.inr (w', a)))) =
            fun _ ↦ (2 : ℝ) • archHermAct q (prodSymElem (Sum.inr (w', a))) from funext fun s ↦
          Prod.ext (funext fun v ↦ Subtype.ext (by
              simp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul]
              rw [archHermAct_fst_val, archHermAct_fst_val]; simp [pe_inr_1]))
            (funext fun v ↦ Subtype.ext (by
              simp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul]
              rw [archHermAct_snd_val, archHermAct_snd_val]
              by_cases hvw : v = w'
              · subst hvw; rw [hqγC]; simp only [hww, ↓reduceIte, Matrix.mul_one]
              · simp [pe_inr_2, hvw])),
          show cpxFrameDeriv w Y (Sum.inr (w', a)) = 0 by simp [cpxFrameDeriv, hww], map_zero]
        exact hasDerivAt_const t _

end PlaceDeriv

end CurveDeriv

/-! ### 2. General Bochner–FTC Criterion, `L²` Bounds, and Discrete Koopman -/

section BochnerFTC

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- `L²` product form associated to a continuous `d`-form on an arbitrary measure space
`ν = μ.restrict ℱ` (`\label{def:br-kfb-eval}`). -/
@[expose] public noncomputable def frameEvalProdOn {d : ℕ}
    [MeasurableSpace (ArchProd F₀ N)]
    (ν : Measure (ArchProd F₀ N))
    (ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (hmem : ∀ I : Fin d → ProdSymIdx F₀ N, MemLp (frameEvalProdFun ωAmb I) 2 ν) :
    ProdFormSpace F₀ N (Lp ℝ 2 ν) d :=
  WithLp.toLp 2 fun I ↦ (hmem I).toLp (frameEvalProdFun ωAmb I)

private theorem archEnv_continuous : Continuous (archEnv : ArchProd F₀ N → ℝ) := by
  rw [show (archEnv : ArchProd F₀ N → ℝ) = fun x ↦
      (∑ w : RealPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.1 w).1 i j‖ *
        ∑ i' : Fin N, ∑ j' : Fin N, ‖((x.1 w)⁻¹).1 i' j'‖) +
      (∑ w : ComplexPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.2 w).1 i j‖ *
        ∑ i' : Fin N, ∑ j' : Fin N, ‖((x.2 w)⁻¹).1 i' j'‖) from funext fun x ↦ by
    rw [archEnv_apply]; congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ ?_ <;>
      · rw [ProjectiveHaarBox.slEnv_def, ProjectiveHaarBox.matNorm_def,
          ProjectiveHaarBox.matNorm_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _]
  fun_prop

/-- `L²` membership on `μ.restrict ℱ` for any continuous function with polynomial `archEnv` growth
whenever `powArch (2 * k)` is integrable on `ℱ` (`\label{lem:br-kfb-memlp-on}`). -/
public theorem memLp_of_poly_bound_on {k : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) {ℱ : Set (ArchProd F₀ N)} (hℱ : MeasurableSet ℱ)
    (hmom : (∫⁻ q in ℱ, powArch (2 * k) q ∂μ) < ⊤)
    {f : ArchProd F₀ N → ℝ} (hf_cont : Continuous f)
    {M : ℝ} (hbd : ∀ q ∈ ℱ, |f q| ≤ M * (1 + archEnv q) ^ k) :
    MemLp f 2 (μ.restrict ℱ) := by
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)]
  change eLpNorm f (2 : ℝ≥0) (μ.restrict ℱ) ^ ((2 : ℝ≥0) : ℝ) < ⊤
  rw [eLpNorm_nnreal_pow_eq_lintegral (by norm_num) hf_cont.aestronglyMeasurable]
  have hpt : ∀ q ∈ ℱ, (‖f q‖ₑ) ^ (2 : ℝ) ≤ ENNReal.ofReal (M ^ 2) * powArch (2 * k) q :=
    fun q hq ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
        powArch_apply, ← ENNReal.ofReal_mul (sq_nonneg M)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |f q| ^ 2 ≤ (M * (1 + archEnv q) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd q hq) 2
        _ = M ^ 2 * (1 + archEnv q) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  have hmeas_pow : Measurable (powArch (2 * k) : ArchProd F₀ N → ℝ≥0∞) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_pow (2 * k)).comp (continuous_const.add archEnv_continuous)).measurable)
  exact ((setLIntegral_mono' hℱ hpt).trans_eq (lintegral_const_mul _ hmeas_pow)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmom)

/-- `L²` membership of `frameEvalProdFun ωAmb I` on `μ.restrict ℱ` under polynomial Cartan-frame
growth and finite `(2 * k)`-th `archEnv` moment (`\label{lem:br-kfb-memlp-on}`). -/
public theorem memLp_frameEvalProdFun_on {d k : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) {ℱ : Set (ArchProd F₀ N)} (hℱ : MeasurableSet ℱ)
    (hmom : (∫⁻ q in ℱ, powArch (2 * k) q ∂μ) < ⊤)
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcont : ContinuousOn ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ q ∈ ℱ,
      ‖(ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)‖ ≤
        M * (1 + archEnv q) ^ k)
    (I : Fin d → ProdSymIdx F₀ N) :
    MemLp (frameEvalProdFun ωAmb I) 2 (μ.restrict ℱ) := by
  let B : ℝ := ∏ i : Fin d, ‖(2 : ℝ) • prodSymElem (I i)‖
  have hB : 0 ≤ B := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  refine memLp_of_poly_bound_on (M := M * B) μ hℱ hmom (continuous_frameEvalProdFun hcont I)
    fun q hq ↦ ?_
  rw [show frameEvalProdFun ωAmb I q =
      (ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)
        (fun i ↦ (2 : ℝ) • prodSymElem (I i)) from by
    change ωAmb _ (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) =
      ωAmb _ (fun i ↦ archHermAct q ((2 : ℝ) • prodSymElem (I i)))
    congr 1; funext i; exact (map_smul (archHermAct q) (2 : ℝ) (prodSymElem (I i))).symm]
  have h1 := ((ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap
    (archHermAct q)).le_opNorm (fun i ↦ (2 : ℝ) • prodSymElem (I i))
  exact (h1.trans (mul_le_mul_of_nonneg_right (hbd q hq) hB)).trans_eq (by ring)

private lemma moment_mono_le [MeasurableSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) (ℱ : Set (ArchProd F₀ N)) {p q : ℕ} (hpq : p ≤ q)
    (hmom : (∫⁻ x in ℱ, powArch q x ∂μ) < ⊤) : (∫⁻ x in ℱ, powArch p x ∂μ) < ⊤ :=
  (lintegral_mono fun x ↦ by
    rw [powArch_apply, powArch_apply]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (le_add_of_nonneg_right
      (archEnv_nonneg x)) hpq)).trans_lt hmom

private lemma finite_measure_of_powArch_moment [MeasurableSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) (ℱ : Set (ArchProd F₀ N)) {p : ℕ}
    (hmom : (∫⁻ x in ℱ, powArch p x ∂μ) < ⊤) : μ ℱ < ⊤ :=
  ((setLIntegral_one (μ := μ) (s := ℱ)).symm.trans_le (lintegral_mono fun x ↦
    one_le_powArch p x)).trans_lt hmom

/-- `L²` membership of `frameEvalProdFun (extDeriv ωAmb) J` on `μ.restrict ℱ` under polynomial
derivative bounds and finite `(2 * max k₀ k₁)`-th `archEnv` moment
(`\label{lem:br-kfb-memlp-on}`). -/
public theorem memLp_frameEvalProdFun_extDeriv_on {d k₀ k₁ : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) {ℱ : Set (ArchProd F₀ N)} (hℱ : MeasurableSet ℱ)
    (hmom : (∫⁻ q in ℱ, powArch (2 * max k₀ k₁) q ∂μ) < ⊤)
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcd : ContDiffOn ℝ 1 ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hbd₁ : ∀ q ∈ ℱ, ∀ V : ArchHermSpace F₀ N,
      ‖(fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
          (archHermAct q V)).compContinuousLinearMap (archHermAct q)‖ ≤
        M₁ * (1 + archEnv q) ^ k₁ * ‖V‖)
    (J : Fin (d + 1) → ProdSymIdx F₀ N) :
    MemLp (frameEvalProdFun (extDeriv ωAmb) J) 2 (μ.restrict ℱ) := by
  have hd_cont : ContinuousOn (extDeriv ωAmb) (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ArchHermSpace F₀ N) ℝ
      (n := d)).continuous.comp_continuousOn
        (hcd.continuousOn_fderiv_of_isOpen (archPosConeOpens F₀ N).isOpen le_rfl))
  refine memLp_frameEvalProdFun_on (k := k₁) μ hℱ
    (moment_mono_le μ ℱ (Nat.mul_le_mul_left 2 (le_max_right k₀ k₁)) hmom) hd_cont
    (mul_nonneg (Nat.cast_nonneg (d + 1)) hM₁) (fun q hq ↦ ?_) J
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by have := archEnv_nonneg q; positivity)
    fun v ↦ ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, extDeriv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r : Fin (d + 1),
          ‖((-1 : ℤ) ^ (r : ℕ)) • fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
              (archHermAct q (v r)) (r.removeNth (archHermAct q ∘ v))‖
      ≤ ∑ r : Fin (d + 1), M₁ * (1 + archEnv q) ^ k₁ * ∏ i, ‖v i‖ :=
        Finset.sum_le_sum fun r _ ↦ by
          rw [zsmul_eq_mul, norm_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow,
            norm_neg, norm_one, one_pow, one_mul]
          have h1 := ((fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
              (archHermAct q (v r))).compContinuousLinearMap (archHermAct q)).le_opNorm
            (r.removeNth v)
          exact (h1.trans (mul_le_mul_of_nonneg_right (hbd₁ q hq (v r))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq (by
              rw [mul_assoc]; congr 1
              exact (Fin.prod_univ_succAbove (fun i ↦ ‖v i‖) r).symm)
    _ = ((d + 1 : ℕ) : ℝ) * M₁ * (1 + archEnv q) ^ k₁ * ∏ i : Fin (d + 1), ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **General Bochner–FTC Infinitesimal Differentiation Criterion**: for any subgroup/action
`ι : Γ →* ArchProd F₀ N`, finite-measure domain `ℱ`, unitary strongly continuous Koopman
representation `ρ` acting by right translation modulo `Γ`, and continuous 1-parameter subgroup
`γ : ℝ → ArchProd F₀ N`, pointwise curve differentiation `d/ds uFun(q * γ(s)) = vFun(q * γ(t))`
implies strong `L²` differentiability `HasDerivAt (fun t ↦ ρ (γ t) u) v 0`
(`\label{lem:br-kfb-ftc-gen}`). -/
public theorem hasDerivAt_koopman_of_curve_deriv
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) {ℱ : Set (ArchProd F₀ N)} (hℱ_fin : μ ℱ < ⊤)
    {Γ : Type*} [Group Γ] (ι : Γ →* ArchProd F₀ N)
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) (Lp ℝ 2 (μ.restrict ℱ))}
    (hρ_unit : ρ.IsUnitary) (hρ_cont : ρ.IsJointlyContinuous)
    (hρ_act : ∀ (g : ArchProd F₀ N) {f : ArchProd F₀ N → ℝ},
      (∀ δ : Γ, ∀ x : ArchProd F₀ N, f (ι δ * x) = f x) →
      ∀ hf : MemLp f 2 (μ.restrict ℱ),
        ((ρ g (hf.toLp f) : ArchProd F₀ N → ℝ)) =ᵐ[μ.restrict ℱ] fun q ↦ f (q * g))
    {γ : ℝ → ArchProd F₀ N} (hγ_cont : Continuous γ) (hγ0 : γ 0 = 1)
    {uFun vFun : ArchProd F₀ N → ℝ}
    (hu_inv : ∀ δ : Γ, ∀ x : ArchProd F₀ N, uFun (ι δ * x) = uFun x)
    (hv_inv : ∀ δ : Γ, ∀ x : ArchProd F₀ N, vFun (ι δ * x) = vFun x)
    (hv_cont : Continuous vFun)
    (hu : MemLp uFun 2 (μ.restrict ℱ)) (hv : MemLp vFun 2 (μ.restrict ℱ))
    (hpt : ∀ (q : ArchProd F₀ N) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ uFun (q * γ s)) (vFun (q * γ t)) t) :
    HasDerivAt (fun t : ℝ ↦ ρ (γ t) (hu.toLp uFun)) (hv.toLp vFun) 0 := by
  let ν := μ.restrict ℱ; let u : Lp ℝ 2 ν := hu.toLp uFun; let v : Lp ℝ 2 ν := hv.toLp vFun
  have hF_cont : Continuous (fun s : ℝ ↦ ρ (γ s) v) :=
    hρ_cont.continuous_comp hγ_cont continuous_const
  have _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hℱ_fin⟩
  have h_ftc : ∀ t : ℝ, ρ (γ t) u - u = ∫ s in (0 : ℝ)..t, ρ (γ s) v := fun t ↦ by
    refine ext_inner_left ℝ fun ψ ↦ ?_
    have hcomm := (innerSL ℝ ψ).intervalIntegral_comp_comm
      (hF_cont.intervalIntegrable (μ := volume) 0 t)
    change inner ℝ ψ (ρ (γ t) u - u) = (innerSL ℝ ψ) (∫ s in (0 : ℝ)..t, ρ (γ s) v)
    rw [← hcomm]
    have hinner_s : ∀ s : ℝ, inner ℝ ψ (ρ (γ s) v) = ∫ q, ψ q * vFun (q * γ s) ∂ν := fun s ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hρ_act (γ s) hv_inv hv] with q hq
      rw [hq, RCLike.inner_apply, conj_trivial, mul_comm]
    have hinner_lhs : inner ℝ ψ (ρ (γ t) u - u) =
        ∫ q, ψ q * (uFun (q * γ t) - uFun (q * γ 0)) ∂ν := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ρ (γ t) u) u, hρ_act (γ t) hu_inv hu,
        hu.coeFn_toLp] with q hsub hqt hq0
      rw [hsub, Pi.sub_apply, hqt, hq0, hγ0, mul_one, RCLike.inner_apply, conj_trivial, mul_comm]
    have hswap_Ioc : ∀ a b : ℝ, a ≤ b → ∫ s in Set.Ioc a b, (∫ q, ψ q * vFun (q * γ s) ∂ν) =
          ∫ q, (∫ s in Set.Ioc a b, ψ q * vFun (q * γ s)) ∂ν := fun a b _ ↦ by
      let μI : Measure ℝ := volume.restrict (Set.Ioc a b)
      have _ : IsFiniteMeasure μI := ⟨by simp [μI]⟩
      have hψ_sq : Integrable (fun q ↦ (ψ q) ^ 2) ν := (Lp.memLp ψ).integrable_sq
      have hprod_int : Integrable (Function.uncurry fun s q ↦ ψ q * vFun (q * γ s))
          (μI.prod ν) := by
        rw [MeasureTheory.integrable_prod_iff]
        · refine ⟨.of_forall fun s ↦ (Lp.memLp ψ).integrable_mul
              ((Lp.memLp (ρ (γ s) v)).ae_eq (hρ_act (γ s) hv_inv hv)), ?_⟩
          have hbd_s : ∀ s : ℝ, ∫ q, ‖ψ q * vFun (q * γ s)‖ ∂ν ≤
                (∫ q, (ψ q) ^ 2 ∂ν) + (∫ q, (vFun q) ^ 2 ∂ν) := fun s ↦ by
            have hv_s : MemLp (fun q ↦ vFun (q * γ s)) 2 ν :=
              (Lp.memLp (ρ (γ s) v)).ae_eq (hρ_act (γ s) hv_inv hv)
            have hv_sq_int : Integrable (fun q ↦ (vFun (q * γ s)) ^ 2) ν := hv_s.integrable_sq
            have hv_sq_eq : ∫ q, (vFun (q * γ s)) ^ 2 ∂ν = ∫ q, (vFun q) ^ 2 ∂ν := by
              have h1 : ∫ q, (vFun (q * γ s)) ^ 2 ∂ν = inner ℝ (ρ (γ s) v) (ρ (γ s) v) := by
                rw [L2.inner_def]; refine integral_congr_ae ?_
                filter_upwards [hρ_act (γ s) hv_inv hv] with q hq
                rw [hq, RCLike.inner_apply, conj_trivial, sq]
              have h3 : inner ℝ v v = ∫ q, (vFun q) ^ 2 ∂ν := by
                rw [L2.inner_def]; refine integral_congr_ae ?_
                filter_upwards [hv.coeFn_toLp] with q hq
                rw [hq, RCLike.inner_apply, conj_trivial, sq]
              rw [h1, real_inner_self_eq_norm_sq, hρ_unit.norm_map (γ s) v,
                ← real_inner_self_eq_norm_sq, h3]
            calc ∫ q, ‖ψ q * vFun (q * γ s)‖ ∂ν
                ≤ ∫ q, ((ψ q) ^ 2 + (vFun (q * γ s)) ^ 2) ∂ν :=
                  integral_mono (((Lp.memLp ψ).integrable_mul hv_s).norm)
                    (hψ_sq.add hv_sq_int) fun q ↦ by
                    rw [Real.norm_eq_abs, abs_mul]
                    nlinarith [sq_nonneg (|ψ q| - |vFun (q * γ s)|), sq_abs (ψ q),
                      sq_abs (vFun (q * γ s))]
              _ = (∫ q, (ψ q) ^ 2 ∂ν) + (∫ q, (vFun q) ^ 2 ∂ν) := by
                  rw [integral_add hψ_sq hv_sq_int, hv_sq_eq]
          exact (integrable_const ((∫ q, (ψ q) ^ 2 ∂ν) + (∫ q, (vFun q) ^ 2 ∂ν))).mono'
            ((((Lp.stronglyMeasurable ψ).measurable.comp measurable_snd).mul
              (hv_cont.comp (continuous_snd.mul (hγ_cont.comp continuous_fst))).measurable).norm
              |>.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
            (.of_forall fun s ↦ by
              rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hbd_s s)
        · exact (((Lp.stronglyMeasurable ψ).measurable.comp measurable_snd).mul (hv_cont.comp
            (continuous_snd.mul (hγ_cont.comp continuous_fst))).measurable).aestronglyMeasurable
      exact MeasureTheory.integral_integral_swap hprod_int
    have hswap : ∫ s in (0 : ℝ)..t, (∫ q, ψ q * vFun (q * γ s) ∂ν) =
        ∫ q, (∫ s in (0 : ℝ)..t, ψ q * vFun (q * γ s)) ∂ν := by
      rcases le_total 0 t with ht | ht
      · simp_rw [intervalIntegral.integral_of_le ht]; exact hswap_Ioc 0 t ht
      · simp_rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_of_le ht,
          integral_neg]; rw [hswap_Ioc t 0 ht]
    rw [hinner_lhs]; change _ = ∫ s in (0 : ℝ)..t, inner ℝ ψ (ρ (γ s) v)
    simp_rw [hinner_s]; rw [hswap]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only; rw [intervalIntegral.integral_const_mul]; congr 1
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hpt q s)
      ((hv_cont.comp (continuous_const.mul hγ_cont)).intervalIntegrable 0 t)).symm
  rw [show (fun t : ℝ ↦ ρ (γ t) u) = fun t ↦ u + ∫ s in (0 : ℝ)..t, ρ (γ s) v from
    funext fun t ↦ by rw [← h_ftc t]; abel]
  have hres := (hasDerivAt_const (0 : ℝ) u).add (intervalIntegral.integral_hasDerivAt_right
    (hF_cont.intervalIntegrable 0 0) (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt)
  rwa [zero_add, hγ0, rep_one_apply] at hres

private theorem fderiv_archAct_inv {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcd : ContDiffOn ℝ 1 ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (g : ArchProd F₀ N)
    (hinv : ∀ P : ArchPosCone F₀ N,
      (ωAmb (archConeAct g P).1).compContinuousLinearMap (archHermAct g) = ωAmb P.1)
    (P : ArchPosCone F₀ N) (V : ArchHermSpace F₀ N) :
    (fderiv ℝ ωAmb (archConeAct g P).1 (archHermAct g V)).compContinuousLinearMap (archHermAct g) =
      fderiv ℝ ωAmb P.1 V := by
  have hmem_gP : archHermAct g P.1 ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    coe_archConeAct g P ▸ (archConeAct g P).2
  have hL : HasFDerivAt (fun X : ArchHermSpace F₀ N ↦
      (ωAmb (archHermAct g X)).compContinuousLinearMap (archHermAct g)) _ P.1 :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (E := ArchHermSpace F₀ N)
      (F := ℝ) (E' := ArchHermSpace F₀ N) (ι := Fin d)
      (archHermAct g)).hasFDerivAt.comp P.1
      (((hcd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
        hmem_gP)).differentiableAt one_ne_zero).hasFDerivAt.comp P.1 (archHermAct g).hasFDerivAt)
  have heq : (fun X : ArchHermSpace F₀ N ↦
      (ωAmb (archHermAct g X)).compContinuousLinearMap (archHermAct g)) =ᶠ[𝓝 P.1] ωAmb := by
    filter_upwards [(archPosConeOpens F₀ N).isOpen.mem_nhds P.2] with X hX
    have hX' := hinv ⟨X, hX⟩; rwa [coe_archConeAct] at hX'
  have hR : HasFDerivAt ωAmb (fderiv ℝ ωAmb P.1) P.1 :=
    ((hcd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hres := DFunLike.congr_fun ((hL.congr_of_eventuallyEq heq.symm).unique hR) V
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply] at hres
  rwa [coe_archConeAct]

private theorem continuous_alt_eval {d : ℕ} :
    Continuous (fun p : (ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ) ×
      (Fin d → ArchHermSpace F₀ N) ↦ p.1 p.2) :=
  (continuous_iff_continuousAt.mpr fun ⟨α, v⟩ ↦
    (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry (𝕜 := ℝ)
      (E := fun _ : Fin d ↦ ArchHermSpace F₀ N) (F := ℝ) (α, v)).continuousAt).comp
    ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
      (E := ArchHermSpace F₀ N) (F := ℝ) (ι := Fin d)).continuous.prodMap continuous_id)

private noncomputable def dFunAux {d : ℕ}
    (ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (I : Fin d → ProdSymIdx F₀ N) (S : ArchHermSpace F₀ N)
    (F : ProdSymIdx F₀ N → ArchHermSpace F₀ N) (q : ArchProd F₀ N) : ℝ :=
  (fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q S))
      (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) +
    ∑ j : Fin d, ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
      (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
        (archHermAct q (F (I j))))

private theorem dFunAux_props {d k₀ k₁ : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N))
    {Γ : Type*} [Group Γ] (ι : Γ →* ArchProd F₀ N)
    {ℱ : Set (ArchProd F₀ N)} (hℱ : MeasurableSet ℱ)
    (hmom : (∫⁻ q in ℱ, powArch (2 * max k₀ k₁) q ∂μ) < ⊤)
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcd : ContDiffOn ℝ 1 ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hinv : ∀ (γ : Γ) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (ι γ) P).1).compContinuousLinearMap (archHermAct (ι γ)) = ωAmb P.1)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hbd₀ : ∀ q ∈ ℱ,
      ‖(ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)‖ ≤
        M₀ * (1 + archEnv q) ^ k₀)
    (hbd₁ : ∀ q ∈ ℱ, ∀ V : ArchHermSpace F₀ N,
      ‖(fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
          (archHermAct q V)).compContinuousLinearMap (archHermAct q)‖ ≤
        M₁ * (1 + archEnv q) ^ k₁ * ‖V‖)
    (I : Fin d → ProdSymIdx F₀ N) (S : ArchHermSpace F₀ N)
    (F : ProdSymIdx F₀ N → ArchHermSpace F₀ N) :
    Continuous (dFunAux ωAmb I S F) ∧
    (∀ (δ : Γ) (q : ArchProd F₀ N),
      dFunAux ωAmb I S F (ι δ * q) = dFunAux ωAmb I S F q) ∧
    MemLp (dFunAux ωAmb I S F) 2 (μ.restrict ℱ) := by
  have hbase : Continuous (fun q : ArchProd F₀ N ↦ (archConeAct q (archConeBasepoint F₀ N)).1) := by
    simpa only [coe_archConeAct] using continuous_archHermAct_apply (archConeBasepoint F₀ N).1
  have hfd_c := ((hcd.continuousOn_fderiv_of_isOpen (archPosConeOpens F₀ N).isOpen
    le_rfl).comp_continuous hbase fun q ↦ (archConeAct q (archConeBasepoint F₀ N)).2).clm_apply
    (continuous_archHermAct_apply S)
  have hj_cont : ∀ j : Fin d, Continuous (fun q : ArchProd F₀ N ↦
      ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
        (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
          (archHermAct q (F (I j))))) := fun j ↦ by
    rw [show (fun q : ArchProd F₀ N ↦ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
        (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
          (archHermAct q (F (I j))))) = fun q ↦ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
        (fun i ↦ if i = j then archHermAct q (F (I j))
          else (2 : ℝ) • archHermAct q (prodSymElem (I i))) from funext fun q ↦
      congrArg _ (funext fun i ↦ by by_cases hij : i = j <;> simp [hij])]
    refine continuous_alt_eval.comp ((hcd.continuousOn.comp_continuous hbase fun q ↦
      (archConeAct q (archConeBasepoint F₀ N)).2).prodMk (continuous_pi fun i ↦ ?_))
    by_cases hij : i = j
    · exact (continuous_archHermAct_apply (F (I j))).congr fun q ↦ by
        change _ = if i = j then _ else _; simp [hij]
    · exact ((continuous_archHermAct_apply (prodSymElem (I i))).const_smul (2 : ℝ)).congr
        fun q ↦ by change _ = if i = j then _ else _; simp [hij]
  have hsum_cont : ∀ s : Finset (Fin d), Continuous (fun q : ArchProd F₀ N ↦ ∑ j ∈ s,
      ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
        (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
          (archHermAct q (F (I j))))) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      rw [show (fun q ↦ ∑ j ∈ insert a s, ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
          (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
            (archHermAct q (F (I j))))) = fun q ↦ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
          (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) a
            (archHermAct q (F (I a)))) + ∑ j ∈ s, ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
          (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
            (archHermAct q (F (I j)))) from funext fun q ↦ Finset.sum_insert ha]
      exact (hj_cont a).add ih
  have hcont : Continuous (dFunAux ωAmb I S F) :=
    (continuous_alt_eval.comp (hfd_c.prodMk (continuous_pi fun i ↦
      (continuous_archHermAct_apply (prodSymElem (I i))).const_smul (2 : ℝ)))).add
      (hsum_cont Finset.univ)
  have hinv_d : ∀ (δ : Γ) (q : ArchProd F₀ N),
      dFunAux ωAmb I S F (ι δ * q) = dFunAux ωAmb I S F q := fun δ q ↦ by
    dsimp only [dFunAux]; rw [archConeAct_mul]; congr 1
    · rw [archHermAct_mul, show (fun i ↦ (2 : ℝ) • archHermAct (ι δ * q) (prodSymElem (I i))) =
          fun i ↦ archHermAct (ι δ) ((2 : ℝ) • archHermAct q (prodSymElem (I i))) from
        funext fun i ↦ by rw [archHermAct_mul, map_smul]]
      exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ ↦
          α (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))))
        (fderiv_archAct_inv hcd (ι δ) (hinv δ) (archConeAct q (archConeBasepoint F₀ N))
          (archHermAct q S))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Function.update (fun i ↦ (2 : ℝ) • archHermAct (ι δ * q)
            (prodSymElem (I i))) j (archHermAct (ι δ * q) (F (I j))) =
          fun i ↦ archHermAct (ι δ)
            (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
              (archHermAct q (F (I j))) i) from funext fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self]; exact archHermAct_mul (ι δ) q _
        · simp only [Function.update_of_ne hij]; rw [archHermAct_mul, map_smul]]
      exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ ↦ α _)
        (hinv δ (archConeAct q (archConeBasepoint F₀ N)))
  let B₁ : ℝ := M₁ * ‖S‖ * ∏ i : Fin d, ‖(2 : ℝ) • prodSymElem (I i)‖
  let B₀ : ℝ := M₀ * ∑ j : Fin d, ∏ i : Fin d,
    ‖Function.update (fun r : Fin d ↦ (2 : ℝ) • prodSymElem (I r)) j (F (I j)) i‖
  have hmem_d : MemLp (dFunAux ωAmb I S F) 2 (μ.restrict ℱ) :=
    memLp_of_poly_bound_on (k := max k₀ k₁) (M := B₁ + B₀) μ hℱ hmom hcont fun q hq ↦ by
      have hge1 : 1 ≤ 1 + archEnv q := le_add_of_nonneg_right (archEnv_nonneg q)
      dsimp only [dFunAux]; refine (abs_add_le _ _).trans ?_
      have ht1 : |(fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
            (archHermAct q S)) (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i)))| ≤
          B₁ * (1 + archEnv q) ^ max k₀ k₁ := by
        rw [show (fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
            (archHermAct q S)) (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) =
            ((fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
              (archHermAct q S)).compContinuousLinearMap (archHermAct q))
              (fun i ↦ (2 : ℝ) • prodSymElem (I i)) from by
            rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
            congr 1; funext i; exact (map_smul (archHermAct q) (2 : ℝ) _).symm]
        have h1 := ((fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
            (archHermAct q S)).compContinuousLinearMap (archHermAct q)).le_opNorm
          (fun i ↦ (2 : ℝ) • prodSymElem (I i))
        refine (h1.trans (mul_le_mul_of_nonneg_right (hbd₁ q hq _)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans ?_
        calc _ = B₁ * (1 + archEnv q) ^ k₁ := by dsimp only [B₁]; ring
          _ ≤ B₁ * (1 + archEnv q) ^ max k₀ k₁ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (le_max_right _ _)) (by positivity)
      have ht0 : |∑ j : Fin d, ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
            (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
              (archHermAct q (F (I j))))| ≤ B₀ * (1 + archEnv q) ^ max k₀ k₁ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : Fin d, |ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
                (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
                  (archHermAct q (F (I j))))|
            ≤ ∑ j : Fin d, (M₀ * (1 + archEnv q) ^ max k₀ k₁) * ∏ i : Fin d,
                ‖Function.update (fun r : Fin d ↦ (2 : ℝ) • prodSymElem (I r)) j
                  (F (I j)) i‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [show Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) j
                    (archHermAct q (F (I j))) = archHermAct q ∘ Function.update
                    (fun r ↦ (2 : ℝ) • prodSymElem (I r)) j (F (I j)) from funext fun i ↦ by
                  by_cases hij : i = j <;> simp [hij, map_smul]]
              exact (((ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap
                (archHermAct q)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hbd₀ q hq).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge1 (le_max_left k₀ k₁)) hM₀))
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          _ = B₀ * (1 + archEnv q) ^ max k₀ k₁ := by rw [← Finset.mul_sum]; dsimp only [B₀]; ring
      linarith
  exact ⟨hcont, hinv_d, hmem_d⟩

private theorem frameEvalProdFun_inv {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    {Γ : Type*} [Group Γ] (ι : Γ →* ArchProd F₀ N)
    (hinv : ∀ (γ : Γ) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (ι γ) P).1).compContinuousLinearMap (archHermAct (ι γ)) = ωAmb P.1)
    (I : Fin d → ProdSymIdx F₀ N) (δ : Γ) (q : ArchProd F₀ N) :
    frameEvalProdFun ωAmb I (ι δ * q) = frameEvalProdFun ωAmb I q := by
  dsimp only [frameEvalProdFun]; rw [archConeAct_mul,
    show (fun i : Fin d ↦ (2 : ℝ) • archHermAct (ι δ * q) (prodSymElem (I i))) =
      fun i : Fin d ↦ archHermAct (ι δ) ((2 : ℝ) • archHermAct q (prodSymElem (I i))) from
      funext fun i ↦ by rw [archHermAct_mul, map_smul]]
  exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ ↦
    α (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))))
    (hinv δ (archConeAct q (archConeBasepoint F₀ N)))

private theorem isDiffVec_frameEval_aux {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) (ℱ : Set (ArchProd F₀ N))
    (ρsub : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) (Lp ℝ 2 (μ.restrict ℱ)))
    (ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (I : Fin d → ProdSymIdx F₀ N) (u : Lp ℝ 2 (μ.restrict ℱ))
    (Smap : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] ArchHermSpace F₀ N)
    (Fmap : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] (ProdSymIdx F₀ N → ArchHermSpace F₀ N))
    (hmem : ∀ Y, MemLp (dFunAux ωAmb I (Smap Y) (Fmap Y)) 2 (μ.restrict ℱ))
    (hlie : ∀ (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0),
      HasLieDeriv ρsub Y hY u ((hmem Y).toLp (dFunAux ωAmb I (Smap Y) (Fmap Y)))) :
    IsDiffVec ρsub u := by
  refine ⟨{
      toFun := fun Y ↦ (hmem Y).toLp (dFunAux ωAmb I (Smap Y) (Fmap Y))
      map_add' := fun X Y ↦ Lp.ext_iff.mpr (by
        filter_upwards [(hmem (X + Y)).coeFn_toLp, Lp.coeFn_add ((hmem X).toLp _)
          ((hmem Y).toLp _), (hmem X).coeFn_toLp, (hmem Y).coeFn_toLp] with q hxy hadd hx hy
        rw [hxy, hadd, Pi.add_apply, hx, hy]; dsimp only [dFunAux]
        rw [Smap.map_add, map_add, map_add, ContinuousAlternatingMap.add_apply]
        simp only [Fmap.map_add, Pi.add_apply, ContinuousLinearMap.map_add,
          ContinuousAlternatingMap.map_update_add, Finset.sum_add_distrib]; ring)
      map_smul' := fun c X ↦ Lp.ext_iff.mpr (by
        filter_upwards [(hmem (c • X)).coeFn_toLp, Lp.coeFn_smul c ((hmem X).toLp _),
          (hmem X).coeFn_toLp] with q hcx hsm hx
        simp only [RingHom.id_apply]; rw [hcx, hsm, Pi.smul_apply, hx, smul_eq_mul]
        dsimp only [dFunAux]
        rw [Smap.map_smul, map_smul, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show Fmap (c • X) (I j) = c • Fmap X (I j) by rw [Fmap.map_smul, Pi.smul_apply],
          map_smul, ContinuousAlternatingMap.map_update_smul, smul_eq_mul]) },
    fun Y hY ↦ hlie Y hY⟩

private noncomputable def realSymSumL (w : RealPlace F₀) :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ArchHermSpace F₀ N where
  toFun := realSymSum w
  map_add' _ _ := Prod.ext (funext fun v ↦ Subtype.ext (by
    by_cases h : v = w <;> simp [realSymSum, h]; abel))
    (funext fun _ ↦ Subtype.ext (by simp [realSymSum]))
  map_smul' _ _ := Prod.ext (funext fun v ↦ Subtype.ext (by
    by_cases h : v = w <;> simp [realSymSum, h, smul_add]))
    (funext fun _ ↦ Subtype.ext (by simp [realSymSum]))

private noncomputable def realFrameDerivL (w : RealPlace F₀) :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] (ProdSymIdx F₀ N → ArchHermSpace F₀ N) where
  toFun := realFrameDeriv w
  map_add' _ _ := funext fun α ↦ by
    rcases α with ⟨w', _⟩ | ⟨_, _⟩; swap; focus simp [realFrameDeriv]
    by_cases hww : w' = w; swap; focus simp [realFrameDeriv, hww]
    subst hww; refine Prod.ext (funext fun v ↦ Subtype.ext ?_)
      (funext fun _ ↦ Subtype.ext (by simp [realFrameDeriv]))
    by_cases hvw : v = w'; swap; focus simp [realFrameDeriv, hvw]
    subst hvw; simp only [realFrameDeriv, ↓reduceIte, Prod.fst_add, Pi.add_apply,
      Submodule.coe_add, Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_add, smul_add]; abel
  map_smul' c _ := funext fun α ↦ by
    rcases α with ⟨w', _⟩ | ⟨_, _⟩; swap; focus simp [realFrameDeriv]
    by_cases hww : w' = w; swap; focus simp [realFrameDeriv, hww]
    subst hww; refine Prod.ext (funext fun v ↦ Subtype.ext ?_)
      (funext fun _ ↦ Subtype.ext (by simp [realFrameDeriv]))
    by_cases hvw : v = w'; swap; focus simp [realFrameDeriv, hvw]
    subst hvw
    simp only [realFrameDeriv, ↓reduceIte, RingHom.id_apply, Prod.smul_fst, Pi.smul_apply,
      Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, star_trivial,
      smul_add, smul_comm (2 : ℝ) c]

private noncomputable def cpxSymSumL (w : ComplexPlace F₀) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ArchHermSpace F₀ N where
  toFun := cpxSymSum w
  map_add' _ _ := Prod.ext (funext fun _ ↦ Subtype.ext (by simp [cpxSymSum]))
    (funext fun v ↦ Subtype.ext (by by_cases h : v = w <;> simp [cpxSymSum, h]; abel))
  map_smul' _ _ := Prod.ext (funext fun _ ↦ Subtype.ext (by simp [cpxSymSum])) (funext fun v ↦
    Subtype.ext (by by_cases h : v = w <;> simp [cpxSymSum, h, Matrix.conjTranspose_smul,
      smul_add]))

private noncomputable def cpxFrameDerivL (w : ComplexPlace F₀) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] (ProdSymIdx F₀ N → ArchHermSpace F₀ N) where
  toFun := cpxFrameDeriv w
  map_add' _ _ := funext fun α ↦ by
    rcases α with ⟨_, _⟩ | ⟨w', _⟩; · simp [cpxFrameDeriv]
    by_cases hww : w' = w; swap; focus simp [cpxFrameDeriv, hww]
    subst hww; refine Prod.ext (funext fun _ ↦ Subtype.ext (by simp [cpxFrameDeriv]))
      (funext fun v ↦ Subtype.ext ?_)
    by_cases hvw : v = w'; swap; focus simp [cpxFrameDeriv, hvw]
    subst hvw; simp only [cpxFrameDeriv, ↓reduceIte, Prod.snd_add, Pi.add_apply,
      Submodule.coe_add, Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_add, smul_add]; abel
  map_smul' c _ := funext fun α ↦ by
    rcases α with ⟨_, _⟩ | ⟨w', _⟩; · simp [cpxFrameDeriv]
    by_cases hww : w' = w; swap; focus simp [cpxFrameDeriv, hww]
    subst hww; refine Prod.ext (funext fun _ ↦ Subtype.ext (by simp [cpxFrameDeriv]))
      (funext fun v ↦ Subtype.ext ?_)
    by_cases hvw : v = w'; swap; focus simp [cpxFrameDeriv, hvw]
    subst hvw; simp only [cpxFrameDeriv, ↓reduceIte, RingHom.id_apply, Prod.smul_snd, Pi.smul_apply,
      Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, star_trivial,
      smul_add, smul_comm (2 : ℝ) c]

omit [NumberField F₀] in
private lemma frameDerivSym_eq (α β : ProdSymIdx F₀ N) :
    (match α with
      | Sum.inl (w, a) => realFrameDeriv w (symBasis ℝ N a).val β
      | Sum.inr (w, a) => cpxFrameDeriv w (symBasis ℂ N a).val β) =
    (match β with
      | Sum.inl (w, a) => realFrameDeriv w (symBasis ℝ N a).val α
      | Sum.inr (w, a) => cpxFrameDeriv w (symBasis ℂ N a).val α) := by
  rcases α with ⟨w₁, a₁⟩ | ⟨w₁, a₁⟩ <;> rcases β with ⟨w₂, a₂⟩ | ⟨w₂, a₂⟩
  · by_cases hw : w₁ = w₂
    · subst hw; refine Prod.ext (funext fun v ↦ Subtype.ext ?_)
        (funext fun _ ↦ Subtype.ext (by simp [realFrameDeriv]))
      by_cases hvw : v = w₁
      · subst hvw; simp only [realFrameDeriv, ↓reduceIte]
        change (2 : ℝ) • ((symBasis ℝ N a₁).val * (symBasis ℝ N a₂).val +
            (symBasis ℝ N a₂).val * (symBasis ℝ N a₁).valᴴ) = (2 : ℝ) •
          ((symBasis ℝ N a₂).val * (symBasis ℝ N a₁).val +
            (symBasis ℝ N a₁).val * (symBasis ℝ N a₂).valᴴ)
        rw [(symBasis ℝ N a₁).herm, (symBasis ℝ N a₂).herm, add_comm]
      · simp [realFrameDeriv, hvw]
    · simp [realFrameDeriv, hw, Ne.symm hw]
  · rfl
  · rfl
  · by_cases hw : w₁ = w₂
    · subst hw; refine Prod.ext (funext fun _ ↦ Subtype.ext (by simp [cpxFrameDeriv]))
        (funext fun v ↦ Subtype.ext ?_)
      by_cases hvw : v = w₁
      · subst hvw; simp only [cpxFrameDeriv, ↓reduceIte]
        change (2 : ℝ) • ((symBasis ℂ N a₁).val * (symBasis ℂ N a₂).val +
            (symBasis ℂ N a₂).val * (symBasis ℂ N a₁).valᴴ) = (2 : ℝ) •
          ((symBasis ℂ N a₂).val * (symBasis ℂ N a₁).val +
            (symBasis ℂ N a₁).val * (symBasis ℂ N a₂).valᴴ)
        rw [(symBasis ℂ N a₁).herm, (symBasis ℂ N a₂).herm, add_comm]
      · simp [cpxFrameDeriv, hvw]
    · simp [cpxFrameDeriv, hw, Ne.symm hw]

omit [NumberField F₀] in
private lemma symSum_basis_eq (α : ProdSymIdx F₀ N) :
    (match α with
      | Sum.inl (w, a) => realSymSum w (symBasis ℝ N a).val
      | Sum.inr (w, a) => cpxSymSum w (symBasis ℂ N a).val) = (2 : ℝ) • prodSymElem α := by
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · refine Prod.ext (funext fun v ↦ Subtype.ext ?_)
      (funext fun _ ↦ Subtype.ext (by simp [realSymSum, pe_inl_2]))
    by_cases hvw : v = w
    · subst hvw; simp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul, pe_inl_1,
        realSymSum, ↓reduceIte]; rw [(symBasis ℝ N a).herm, two_smul]
    · simp [realSymSum, pe_inl_1, hvw]
  · refine Prod.ext (funext fun _ ↦ Subtype.ext (by simp [cpxSymSum, pe_inr_1]))
      (funext fun v ↦ Subtype.ext ?_)
    by_cases hvw : v = w
    · subst hvw; simp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, pe_inr_2,
        cpxSymSum, ↓reduceIte]; rw [(symBasis ℂ N a).herm, two_smul]
    · simp [cpxSymSum, pe_inr_2, hvw]

/-- **General Algebraic Exterior Derivative Identification**: for any group homomorphism
`ι : Γ →* ArchProd F₀ N`, measurable domain `ℱ`, unitary strongly continuous Koopman
representation `ρ` acting by right translation modulo `Γ`, and `C¹` `Γ`-invariant `d`-form
`ωAmb` with polynomial Cartan-frame bounds `(M₀, k₀)` and `(M₁, k₁)` and finite
`(2 * max k₀ k₁)`-th `archEnv` moment on `ℱ`, the `L²` frame evaluation `frameEvalProdOn` is
infinitesimally differentiable (`IsDiffProdForm`) with `extProd` equal to
`frameEvalProdOn (extDeriv ωAmb)` identically (`\label{thm:br-kfb-ext}`). -/
public theorem isDiffProdForm_and_extProd_frameEvalProd {d k₀ k₁ : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N))
    {Γ : Type*} [Group Γ] (ι : Γ →* ArchProd F₀ N)
    {ℱ : Set (ArchProd F₀ N)} (hℱ : MeasurableSet ℱ)
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) (Lp ℝ 2 (μ.restrict ℱ)))
    (hρ_unit : ρ.IsUnitary) (hρ_cont : ρ.IsJointlyContinuous)
    (hρ_act : ∀ (g : ArchProd F₀ N) {f : ArchProd F₀ N → ℝ},
      (∀ δ : Γ, ∀ x : ArchProd F₀ N, f (ι δ * x) = f x) →
      ∀ hf : MemLp f 2 (μ.restrict ℱ),
        ((ρ g (hf.toLp f) : ArchProd F₀ N → ℝ)) =ᵐ[μ.restrict ℱ] fun q ↦ f (q * g))
    (hmom : (∫⁻ q in ℱ, powArch (2 * max k₀ k₁) q ∂μ) < ⊤)
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcd : ContDiffOn ℝ 1 ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hinv : ∀ (γ : Γ) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (ι γ) P).1).compContinuousLinearMap (archHermAct (ι γ)) = ωAmb P.1)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hbd₀ : ∀ q ∈ ℱ,
      ‖(ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)‖ ≤
        M₀ * (1 + archEnv q) ^ k₀)
    (hbd₁ : ∀ q ∈ ℱ, ∀ V : ArchHermSpace F₀ N,
      ‖(fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
          (archHermAct q V)).compContinuousLinearMap (archHermAct q)‖ ≤
        M₁ * (1 + archEnv q) ^ k₁ * ‖V‖) :
    let hmom₀ : (∫⁻ q in ℱ, powArch (2 * k₀) q ∂μ) < ⊤ :=
      (lintegral_mono fun x ↦ by
        rw [powArch_apply, powArch_apply]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀
          (le_add_of_nonneg_right (archEnv_nonneg x))
          (Nat.mul_le_mul_left 2 (le_max_left k₀ k₁)))).trans_lt hmom
    let hmem₀ := fun I ↦ memLp_frameEvalProdFun_on μ hℱ hmom₀ hcd.continuousOn hM₀ hbd₀ I
    let hmem₁ := fun J ↦ memLp_frameEvalProdFun_extDeriv_on μ hℱ hmom hcd hM₁ hbd₁ J
    IsDiffProdForm ρ d (frameEvalProdOn (μ.restrict ℱ) ωAmb hmem₀) ∧
      extProd ρ d (frameEvalProdOn (μ.restrict ℱ) ωAmb hmem₀) =
        frameEvalProdOn (μ.restrict ℱ) (extDeriv ωAmb) hmem₁ := by
  intro hmom₀ hmem₀ hmem₁
  let ν := μ.restrict ℱ; have hℱ_fin := finite_measure_of_powArch_moment μ ℱ hmom
  have hd_props : ∀ I S F, Continuous (dFunAux ωAmb I S F) ∧
      (∀ δ q, dFunAux ωAmb I S F (ι δ * q) = dFunAux ωAmb I S F q) ∧
      MemLp (dFunAux ωAmb I S F) 2 ν :=
    dFunAux_props μ ι hℱ hmom hcd hinv hM₀ hM₁ hbd₀ hbd₁
  have hlie_real : ∀ I w Y (hY : Y.trace = 0),
      HasLieDeriv (ρReal ρ w) Y hY ((hmem₀ I).toLp (frameEvalProdFun ωAmb I))
        ((hd_props I _ _).2.2.toLp (dFunAux ωAmb I (realSymSum w Y) (realFrameDeriv w Y))) :=
    fun I w Y hY ↦
    let hp := hd_props I (realSymSum w Y) (realFrameDeriv w Y)
    hasDerivAt_koopman_of_curve_deriv μ hℱ_fin ι hρ_unit hρ_cont hρ_act
      ((realFactorHom F₀ N w).continuous.comp (continuous_induced_rng.2
        ((continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul Y hY t).continuousAt).congr
          fun s ↦ (slExp_val (s • Y) _).symm)))
      (by change realFactorHom F₀ N w (slExp ((0 : ℝ) • Y) _) = 1
          rw [show slExp ((0 : ℝ) • Y) _ = 1 from Subtype.ext (by simp [slExp_val]), map_one])
      (frameEvalProdFun_inv ι hinv I) hp.2.1 hp.1 (hmem₀ I) hp.2.2
      (fun q t ↦ hasDerivAt_frameEval_real hcd I w Y hY q t)
  have hlie_cpx : ∀ I w Y (hY : Y.trace = 0),
      HasLieDeriv (ρCpx ρ w) Y hY ((hmem₀ I).toLp (frameEvalProdFun ωAmb I))
        ((hd_props I _ _).2.2.toLp (dFunAux ωAmb I (cpxSymSum w Y) (cpxFrameDeriv w Y))) :=
    fun I w Y hY ↦
    let hp := hd_props I (cpxSymSum w Y) (cpxFrameDeriv w Y)
    hasDerivAt_koopman_of_curve_deriv μ hℱ_fin ι hρ_unit hρ_cont hρ_act
      ((cpxFactorHom F₀ N w).continuous.comp (continuous_induced_rng.2
        ((continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul Y hY t).continuousAt).congr
          fun s ↦ (slExp_val (s • Y) _).symm)))
      (by change cpxFactorHom F₀ N w (slExp ((0 : ℝ) • Y) _) = 1
          rw [show slExp ((0 : ℝ) • Y) _ = 1 from Subtype.ext (by simp [slExp_val]), map_one])
      (frameEvalProdFun_inv ι hinv I) hp.2.1 hp.1 (hmem₀ I) hp.2.2
      (fun q t ↦ hasDerivAt_frameEval_cpx hcd I w Y hY q t)
  refine ⟨fun I ↦ ⟨fun w ↦ isDiffVec_frameEval_aux μ ℱ (ρReal ρ w) ωAmb I _
      (realSymSumL w) (realFrameDerivL w) (fun Y ↦ (hd_props I _ _).2.2) (hlie_real I w),
      fun w ↦ isDiffVec_frameEval_aux μ ℱ (ρCpx ρ w) ωAmb I _
        (cpxSymSumL w) (cpxFrameDerivL w) (fun Y ↦ (hd_props I _ _).2.2) (hlie_cpx I w)⟩, ?_⟩
  apply WithLp.ofLp_injective; funext J; refine Lp.ext_iff.mpr ?_
  let symDeriv (α : ProdSymIdx F₀ N) (I : Fin d → ProdSymIdx F₀ N) (q : ArchProd F₀ N) : ℝ :=
    match α with
    | Sum.inl (w, a) => dFunAux ωAmb I (realSymSum w (symBasis ℝ N a).val)
        (realFrameDeriv w (symBasis ℝ N a).val) q
    | Sum.inr (w, a) => dFunAux ωAmb I (cpxSymSum w (symBasis ℂ N a).val)
        (cpxFrameDeriv w (symBasis ℂ N a).val) q
  have hlie_ae : ∀ r : Fin (d + 1), (((lieDerivSym ρ (J r) ((hmem₀ (J ∘ r.succAbove)).toLp
        (frameEvalProdFun ωAmb (J ∘ r.succAbove))) : Lp ℝ 2 ν) : ArchProd F₀ N → ℝ)) =ᵐ[ν]
      symDeriv (J r) (J ∘ r.succAbove) := fun r ↦ by
    rcases hJr : J r with ⟨w, a⟩ | ⟨w, a⟩
    · rw [lieDerivSym_inl, (hlie_real _ w _ (symBasis ℝ N a).tr).eq_lieDeriv]
      exact (hd_props _ _ _).2.2.coeFn_toLp
    · rw [lieDerivSym_inr, (hlie_cpx _ w _ (symBasis ℂ N a).tr).eq_lieDeriv]
      exact (hd_props _ _ _).2.2.coeFn_toLp
  have hsum_ae : ∀ s : Finset (Fin (d + 1)), ((∑ r ∈ s, ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (J r)
        ((hmem₀ (J ∘ r.succAbove)).toLp (frameEvalProdFun ωAmb (J ∘ r.succAbove))) :
        Lp ℝ 2 ν) : ArchProd F₀ N → ℝ) =ᵐ[ν]
      fun q ↦ ∑ r ∈ s, ((-1 : ℝ) ^ (r : ℕ)) * symDeriv (J r) (J ∘ r.succAbove) q := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 ν
    | insert r s hr ih =>
      simp only [Finset.sum_insert hr]
      filter_upwards [Lp.coeFn_add (E := ℝ) (p := 2) (μ := ν) _ _,
        Lp.coeFn_smul ((-1 : ℝ) ^ (r : ℕ)) (lieDerivSym ρ (J r) ((hmem₀ (J ∘ r.succAbove)).toLp
          (frameEvalProdFun ωAmb _))), hlie_ae r, ih] with q ha hs hlr hih
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, hlr, hih, smul_eq_mul]
  filter_upwards [hsum_ae Finset.univ, (hmem₁ J).coeFn_toLp] with q hq1 hq2
  change ((∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) • lieDerivSym ρ (J r)
      ((hmem₀ (J ∘ r.succAbove)).toLp (frameEvalProdFun ωAmb (J ∘ r.succAbove))) :
      Lp ℝ 2 ν) : ArchProd F₀ N → ℝ) q = ((hmem₁ J).toLp (frameEvalProdFun (extDeriv ωAmb) J)) q
  rw [hq1, hq2]
  let W (α β : ProdSymIdx F₀ N) : ArchHermSpace F₀ N := match α with
    | Sum.inl (w, a) => realFrameDeriv w (symBasis ℝ N a).val β
    | Sum.inr (w, a) => cpxFrameDeriv w (symBasis ℂ N a).val β
  have hsplit : ∀ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) * symDeriv (J r) (J ∘ r.succAbove) q =
      ((-1 : ℝ) ^ (r : ℕ)) * (fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
        ((2 : ℝ) • archHermAct q (prodSymElem (J r)))
        (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (J (r.succAbove i))))) +
      ((-1 : ℝ) ^ (r : ℕ)) * ∑ j : Fin d, ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
        (Function.update (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (J (r.succAbove i)))) j
          (archHermAct q (W (J r) (J (r.succAbove j))))) := fun r ↦ by
    have hsr := symSum_basis_eq (J r); rcases hJr : J r with ⟨w, a⟩ | ⟨w, a⟩ <;>
      · rw [hJr] at hsr; simp only [symDeriv, dFunAux, hsr, map_smul, mul_add, W,
          Function.comp_apply]
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]
  have hvan : ∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) * ∑ j : Fin d,
      ωAmb (archConeAct q (archConeBasepoint F₀ N)).1 (Function.update (fun i ↦ (2 : ℝ) •
        archHermAct q (prodSymElem (J (r.succAbove i)))) j
          (archHermAct q (W (J r) (J (r.succAbove j))))) = 0 :=
    alt_sym_variation_sum_eq_zero (ωAmb (archConeAct q (archConeBasepoint F₀ N)).1)
      (fun k ↦ (2 : ℝ) • archHermAct q (prodSymElem (J k)))
      (fun a b ↦ archHermAct q (W (J a) (J b)))
      (fun a b ↦ congrArg _ (frameDerivSym_eq (J a) (J b)))
  rw [hvan, add_zero]; change _ = ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ωAmb
    (archConeAct q (archConeBasepoint F₀ N)).1)
    (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (J i)))
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; rfl

/-! ### 3. Discrete Subgroup Koopman Representation on `borelFundamentalDomain` -/

/-- Induced right action `x ↦ borelRightCosetSection Γ (rightCosetMk Γ (x * g))` on Mackey's
strict Borel fundamental domain for any discrete subgroup `Γ ≤ ArchProd F₀ N`
(`\label{def:br-kfb-disc}`). -/
public noncomputable def actDomDiscrete (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ]
    (x g : ArchProd F₀ N) : ArchProd F₀ N := borelRightCosetSection Γ (rightCosetMk Γ (x * g))

private lemma countable_of_discrete_subgroup (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ] :
    Countable Γ :=
  Function.Surjective.countable (f := TopologicalSpace.denseSeq Γ) fun γ ↦ by
    simpa only [(isClosed_discrete (range (TopologicalSpace.denseSeq Γ))).closure_eq,
      Set.mem_range] using (TopologicalSpace.denseRange_denseSeq (α := Γ)) γ

private lemma actDomDiscrete_one (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ]
    {q : ArchProd F₀ N} (hq : q ∈ borelFundamentalDomain Γ) : actDomDiscrete Γ q 1 = q := by
  rw [actDomDiscrete, mul_one, borelRightCosetSection_eq_of_mem Γ hq]

private lemma actDomDiscrete_mul (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ]
    (q g₁ g₂ : ArchProd F₀ N) :
    actDomDiscrete Γ q (g₁ * g₂) = actDomDiscrete Γ (actDomDiscrete Γ q g₁) g₂ := by
  rw [actDomDiscrete, actDomDiscrete, actDomDiscrete,
    ← (borelRightCosetSection_rightCosetMk Γ (q * g₁)).symm,
    mul_assoc ((borelRightCosetCoord Γ (q * g₁))⁻¹ : ArchProd F₀ N) (q * g₁) g₂, mul_assoc q g₁ g₂]
  exact congrArg (borelRightCosetSection Γ)
    (rightCosetMk_mul_left Γ (borelRightCosetCoord Γ (q * g₁))⁻¹ (q * (g₁ * g₂))).symm

/-- Measurability of the induced fundamental-domain right action `q ↦ actDomDiscrete Γ q g`
(`\label{def:br-kfb-disc}`). -/
@[fun_prop] public theorem measurable_actDomDiscrete_const
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ] (g : ArchProd F₀ N) :
    Measurable (fun q : ArchProd F₀ N ↦ actDomDiscrete Γ q g) :=
  (measurable_borelRightCosetSection Γ).comp
    ((measurable_rightCosetMk Γ).comp (continuous_mul_const g).measurable)

private lemma pres_actDomDiscrete
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ] (g : ArchProd F₀ N) :
    MeasurePreserving (fun q ↦ actDomDiscrete Γ q g)
      (μ.restrict (borelFundamentalDomain Γ)) (μ.restrict (borelFundamentalDomain Γ)) := by
  have _ : Countable Γ := countable_of_discrete_subgroup Γ
  let ret (x h : ArchProd F₀ N) : Γ := (borelRightCosetCoord Γ (x * h))⁻¹
  have hret_iff : ∀ x h γ,
      ret x h = γ ↔ (γ : ArchProd F₀ N) * (x * h) ∈ borelFundamentalDomain Γ := fun x h γ ↦ by
    dsimp only [ret]; rw [inv_eq_iff_eq_inv, borelRightCosetCoord_eq_iff, Subgroup.coe_inv, inv_inv]
  have hact_eq : ∀ x h, actDomDiscrete Γ x h = (ret x h : ArchProd F₀ N) * (x * h) := fun x h ↦
    borelRightCosetSection_rightCosetMk Γ (x * h)
  have hm_ret : ∀ h γ, MeasurableSet { x : ArchProd F₀ N | ret x h = γ } := fun h γ ↦
    ((isOpen_discrete {γ⁻¹}).measurableSet.preimage
      ((measurable_borelRightCosetCoord Γ).comp (continuous_mul_const h).measurable)).congr
      (by ext x; simp [ret, inv_eq_iff_eq_inv])
  have hfund := measurableSet_borelFundamentalDomain Γ
  have hm_act := measurable_actDomDiscrete_const Γ g
  refine ⟨hm_act, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hm_act hA, Measure.restrict_apply (hm_act hA), Measure.restrict_apply hA]
  let L (γ : Γ) := { q ∈ borelFundamentalDomain Γ | actDomDiscrete Γ q g ∈ A ∧ ret q g = γ }
  let R (δ : Γ) := { y ∈ borelFundamentalDomain Γ | y ∈ A ∧ ret y g⁻¹ = δ }
  have hL_meas : ∀ γ, MeasurableSet (L γ) := fun γ ↦
    (hfund.inter ((hm_act hA).inter (hm_ret g γ))).congr (by ext q; simp [L]; tauto)
  have hR_meas : ∀ δ, MeasurableSet (R δ) := fun δ ↦
    (hfund.inter (hA.inter (hm_ret g⁻¹ δ))).congr (by ext y; simp [R]; tauto)
  have hL_union :
      ((fun q ↦ actDomDiscrete Γ q g) ⁻¹' A) ∩ borelFundamentalDomain Γ = ⋃ γ : Γ, L γ := by
    ext q; simp only [L, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred]
    exact ⟨fun ⟨ha, hq⟩ ↦ ⟨ret q g, hq, ha, rfl⟩, fun ⟨_, hq, ha, _⟩ ↦ ⟨ha, hq⟩⟩
  have hR_union : A ∩ borelFundamentalDomain Γ = ⋃ γ : Γ, R γ⁻¹ := by
    ext y; simp only [R, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred]
    exact ⟨fun ⟨hyA, hyF⟩ ↦ ⟨(ret y g⁻¹)⁻¹, hyF, hyA, (inv_inv _).symm⟩,
      fun ⟨_, hyF, hyA, _⟩ ↦ ⟨hyA, hyF⟩⟩
  have hL_disj : Pairwise (Disjoint on L) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.2.symm.trans h₂.2.2)
  have hR_disj : Pairwise (Disjoint on fun γ : Γ ↦ R γ⁻¹) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (inv_injective (h₁.2.2.symm.trans h₂.2.2))
  rw [hL_union, hR_union, measure_iUnion hL_disj hL_meas,
    measure_iUnion hR_disj fun γ ↦ hR_meas γ⁻¹]
  refine tsum_congr fun γ ↦ ?_
  let T : ArchProd F₀ N → ArchProd F₀ N := (fun x ↦ (γ : ArchProd F₀ N) * x) ∘ (fun x ↦ x * g)
  have hpre : T ⁻¹' (R γ⁻¹) = L γ := by
    ext q; simp only [T, Function.comp_apply, R, L, Set.mem_preimage, Set.mem_ofPred]; constructor
    · rintro ⟨hTF, hTA, hTret⟩; have hret_q := (hret_iff q g γ).mpr hTF
      exact ⟨by simpa [Subgroup.coe_inv, mul_assoc] using
        (hret_iff ((γ : ArchProd F₀ N) * (q * g)) g⁻¹ γ⁻¹).mp hTret,
        by rwa [hact_eq, hret_q], hret_q⟩
    · rintro ⟨hqF, hactA, hret_q⟩
      exact ⟨(hret_iff q g γ).mp hret_q, by rwa [← hret_q, ← hact_eq],
        by rw [hret_iff]; simpa [Subgroup.coe_inv, mul_assoc] using hqF⟩
  rw [← hpre]; exact ((measurePreserving_mul_left μ (γ : ArchProd F₀ N)).comp
    (measurePreserving_mul_right μ g)).measure_preimage (hR_meas γ⁻¹).nullMeasurableSet

/-- Continuous Koopman representation on `Lp ℝ 2 (μ.restrict (borelFundamentalDomain Γ))` for any
discrete subgroup `Γ ≤ ArchProd F₀ N` (`\label{def:br-kfb-disc}`). -/
public noncomputable def discreteKoopman
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ] :
    ContRepresentation ℝ (ArchProd F₀ N) (Lp ℝ 2 (μ.restrict (borelFundamentalDomain Γ))) where
  toMonoidHom :=
    { toFun := fun g ↦ (Lp.compMeasurePreservingₗᵢ ℝ (fun q ↦ actDomDiscrete Γ q g)
        (pres_actDomDiscrete μ Γ g)).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun φ ↦ Lp.ext_iff.mpr (by
        filter_upwards [Lp.coeFn_compMeasurePreserving φ (pres_actDomDiscrete μ Γ 1),
          ae_restrict_mem (measurableSet_borelFundamentalDomain Γ)] with q hcomp hq
        change (Lp.compMeasurePreserving _ (pres_actDomDiscrete μ Γ 1) φ) q = φ q
        rw [hcomp, Function.comp_apply, actDomDiscrete_one Γ hq])
      map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun φ ↦ by
        change Lp.compMeasurePreserving _ (pres_actDomDiscrete μ Γ (g₁ * g₂)) φ =
          Lp.compMeasurePreserving _ (pres_actDomDiscrete μ Γ g₁)
            (Lp.compMeasurePreserving _ (pres_actDomDiscrete μ Γ g₂) φ)
        have hpres_eq := (pres_actDomDiscrete μ Γ g₂).comp (pres_actDomDiscrete μ Γ g₁)
        rw [← Lp.compMeasurePreserving_comp_apply φ (pres_actDomDiscrete μ Γ g₂)
          (pres_actDomDiscrete μ Γ g₁)]
        refine Lp.ext_iff.mpr ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving φ (pres_actDomDiscrete μ Γ (g₁ * g₂)),
          Lp.coeFn_compMeasurePreserving φ hpres_eq] with q h1 h2
        rw [h1, h2, show (fun q ↦ actDomDiscrete Γ q (g₁ * g₂)) =
          (fun y ↦ actDomDiscrete Γ y g₂) ∘ (fun q ↦ actDomDiscrete Γ q g₁) from
          funext fun q ↦ actDomDiscrete_mul Γ q g₁ g₂] }

/-- Unitarity of `discreteKoopman μ Γ` (`\label{prop:br-kfb-disc}`). -/
public theorem unitary_discreteKoopman
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ] :
    (discreteKoopman μ Γ).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g φ ↦
    Lp.norm_compMeasurePreserving φ (pres_actDomDiscrete μ Γ g)

private theorem symmDiff_actDomDiscrete_tendsto
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ]
    (hfin : μ (borelFundamentalDomain Γ) < ⊤) {A : Set (ArchProd F₀ N)}
    (hA : MeasurableSet A) (hA_sub : A ⊆ borelFundamentalDomain Γ) :
    Tendsto (fun g : ArchProd F₀ N ↦ (μ.restrict (borelFundamentalDomain Γ))
      (((fun q ↦ actDomDiscrete Γ q g) ⁻¹' A) ∆ A)) (𝓝 1) (𝓝 0) := by
  have _ : Countable Γ := countable_of_discrete_subgroup Γ
  let Atilde : Set (ArchProd F₀ N) := ⋃ γ : Γ, (fun y ↦ (γ : ArchProd F₀ N) * y) ⁻¹' A
  have hAt_meas : MeasurableSet Atilde := MeasurableSet.iUnion fun γ ↦
    hA.preimage (show Continuous fun y : ArchProd F₀ N ↦ (γ : ArchProd F₀ N) * y by
      fun_prop).measurable
  have hact_iff : ∀ q g : ArchProd F₀ N, actDomDiscrete Γ q g ∈ A ↔ q * g ∈ Atilde := fun q g ↦ by
    simp only [Atilde, Set.mem_iUnion, Set.mem_preimage]
    refine ⟨fun h ↦ ⟨(borelRightCosetCoord Γ (q * g))⁻¹, by
      simpa only [actDomDiscrete, borelRightCosetSection_rightCosetMk, Subgroup.coe_inv] using h⟩,
      fun ⟨γ, hγ⟩ ↦ ?_⟩
    have hγ_eq : (borelRightCosetCoord Γ (q * g))⁻¹ = γ := by
      rw [inv_eq_iff_eq_inv, borelRightCosetCoord_eq_iff, Subgroup.coe_inv, inv_inv]
      exact hA_sub hγ
    have h1 : (↑(borelRightCosetCoord Γ (q * g)) : ArchProd F₀ N)⁻¹ = (γ : ArchProd F₀ N) := by
      rw [← hγ_eq]; rfl
    rwa [actDomDiscrete, borelRightCosetSection_rightCosetMk, h1]
  have hfund_iff : ∀ {q}, q ∈ borelFundamentalDomain Γ → (q ∈ A ↔ q ∈ Atilde) :=
    fun {q} hq ↦ by have h1 := hact_iff q 1; rwa [actDomDiscrete_one Γ hq, mul_one] at h1
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K₀, _, hK₀_comp, _, hK₀_diff⟩ :=
    (measurableSet_borelFundamentalDomain Γ).exists_isCompact_isClosed_sdiff_lt hfin.ne hε2.ne'
  obtain ⟨U₁, hU₁_comp, hU₁_nhds⟩ := exists_compact_mem_nhds (1 : ArchProd F₀ N)
  let W := K₀ * U₁; have hW_comp := hK₀_comp.mul hU₁_comp; let E := Atilde ∩ W
  let mulMap : ArchProd F₀ N → C(ArchProd F₀ N, ArchProd F₀ N) :=
    fun g ↦ ⟨fun x ↦ x * g, continuous_mul_const g⟩
  have htend_E := tendsto_measure_symmDiff_preimage_nhds_zero
    ((ContinuousMap.continuous_of_continuous_uncurry mulMap
      (show Continuous fun p : ArchProd F₀ N × ArchProd F₀ N ↦ p.2 * p.1 by fun_prop)).tendsto 1)
    (Eventually.of_forall (measurePreserving_mul_right μ)) (measurePreserving_mul_right μ 1)
    (hAt_meas.inter hW_comp.isClosed.measurableSet).nullMeasurableSet
    ((measure_mono Set.inter_subset_right).trans_lt hW_comp.measure_lt_top).ne
  rw [show (mulMap 1) ⁻¹' E = E by ext x; change x * 1 ∈ E ↔ x ∈ E; rw [mul_one]] at htend_E
  filter_upwards [hU₁_nhds, (ENNReal.tendsto_nhds_zero.mp htend_E) (ε / 2) hε2] with g hg_U₁ hg_E
  rw [Measure.restrict_apply ((hA.preimage (measurable_actDomDiscrete_const Γ g)).symmDiff hA)]
  have hsub_split : (((fun q ↦ actDomDiscrete Γ q g) ⁻¹' A) ∆ A) ∩ borelFundamentalDomain Γ ⊆
      (((mulMap g) ⁻¹' E) ∆ E) ∪ (borelFundamentalDomain Γ \ K₀) := by
    intro q ⟨hq_sd, hq_F⟩; by_cases hq_K₀ : q ∈ K₀
    · left; have hq_W : q ∈ W := ⟨q, hq_K₀, 1, mem_of_mem_nhds hU₁_nhds, mul_one q⟩
      have hqg_W : q * g ∈ W := ⟨q, hq_K₀, g, hg_U₁, rfl⟩
      rcases hq_sd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨⟨(hact_iff q g).mp h1, hqg_W⟩, fun hE ↦ h2 ((hfund_iff hq_F).mpr hE.1)⟩
      · exact Or.inr ⟨⟨(hfund_iff hq_F).mp h1, hq_W⟩, fun hE ↦ h2 ((hact_iff q g).mpr hE.1)⟩
    · exact Or.inr ⟨hq_F, hq_K₀⟩
  exact le_trans ((measure_mono hsub_split).trans (measure_union_le _ _))
    (by rw [← ENNReal.add_halves ε]; exact add_le_add hg_E hK₀_diff.le)

/-- Joint continuity of `discreteKoopman μ Γ` whenever `borelFundamentalDomain Γ` has finite
covolume (`\label{prop:br-kfb-disc}`). -/
public theorem cont_discreteKoopman
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ]
    (hfin : μ (borelFundamentalDomain Γ) < ⊤) :
    (discreteKoopman μ Γ).IsJointlyContinuous := by
  let ν := μ.restrict (borelFundamentalDomain Γ); let ρ := discreteKoopman μ Γ
  have hunit := unitary_discreteKoopman μ Γ; have hfund := measurableSet_borelFundamentalDomain Γ
  rw [hunit.isJointlyContinuous_iff_forall_continuousAt_one]
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (motive := fun φ : Lp ℝ 2 ν ↦ ContinuousAt (fun g : ArchProd F₀ N ↦ ρ g φ) 1) ?_ ?_ ?_
  · intro c s hs hνs
    let A := s ∩ borelFundamentalDomain Γ; have hA := hs.inter hfund
    have hνA : ν A ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt hνs).ne
    have hind_eq : (Lp.simpleFunc.indicatorConst 2 hs hνs.ne c : Lp ℝ 2 ν) =
        indicatorConstLp 2 hA hνA c := by
      rw [Lp.simpleFunc.coe_indicatorConst]; refine Lp.ext_iff.mpr ?_
      filter_upwards [indicatorConstLp_coeFn (s := s) (p := 2) (hs := hs) (hμs := hνs.ne) (c := c),
        indicatorConstLp_coeFn (s := A) (p := 2) (hs := hA) (hμs := hνA) (c := c),
        ae_restrict_mem hfund] with q h1 h2 hq
      rw [h1, h2]; by_cases hqs : q ∈ s
      · rw [Set.indicator_of_mem hqs, Set.indicator_of_mem (s := A) ⟨hqs, hq⟩]
      · rw [Set.indicator_of_notMem hqs, Set.indicator_of_notMem (s := A) (fun h ↦ hqs h.1)]
    rw [hind_eq, ContinuousAt, map_one, one_apply_eq_self,
      show (fun g : ArchProd F₀ N ↦ ρ g (indicatorConstLp 2 hA hνA c)) = fun g ↦ indicatorConstLp 2
        (hA.preimage (pres_actDomDiscrete μ Γ g).measurable)
        (by rwa [(pres_actDomDiscrete μ Γ g).measure_preimage hA.nullMeasurableSet]) c from
        funext fun g ↦
          Lp.indicatorConstLp_compMeasurePreserving hA hνA c (pres_actDomDiscrete μ Γ g)]
    exact tendsto_indicatorConstLp_set (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (symmDiff_actDomDiscrete_tendsto μ Γ hfin hA Set.inter_subset_right)
  · intro f₁ f₂ hf₁ hf₂ _ h1 h2
    rw [show (fun g : ArchProd F₀ N ↦ ρ g (hf₁.toLp f₁ + hf₂.toLp f₂)) =
      fun g ↦ ρ g (hf₁.toLp f₁) + ρ g (hf₂.toLp f₂) from funext fun g ↦ (ρ g).map_add _ _]
    exact h1.add h2
  · rw [isClosed_iff_nhds]; intro φ hcl
    change ContinuousAt (fun g : ArchProd F₀ N ↦ ρ g φ) 1
    rw [ContinuousAt, map_one, one_apply_eq_self, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨ψ, hψ_dist, hψ_mem⟩ :=
      hcl (Metric.ball φ (ε / 3)) (Metric.ball_mem_nhds φ (by linarith))
    have hψ_cont : ContinuousAt (fun g : ArchProd F₀ N ↦ ρ g ψ) 1 := hψ_mem
    rw [ContinuousAt, map_one, one_apply_eq_self, Metric.tendsto_nhds] at hψ_cont
    filter_upwards [hψ_cont (ε / 3) (by linarith)] with g hg_ψ
    rw [dist_eq_norm] at hg_ψ ⊢
    calc ‖ρ g φ - φ‖ = ‖ρ g (φ - ψ) + (ρ g ψ - ψ) + (ψ - φ)‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖ρ g (φ - ψ)‖ + ‖ρ g ψ - ψ‖ + ‖ψ - φ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = 2 * ‖φ - ψ‖ + ‖ρ g ψ - ψ‖ := by rw [hunit.norm_map g (φ - ψ), norm_sub_rev ψ φ]; ring
      _ < ε := by linarith [show ‖φ - ψ‖ < ε / 3 by simpa [dist_eq_norm'] using hψ_dist]

/-- Pointwise evaluation of `discreteKoopman μ Γ g` on `Γ`-invariant `L²` functions
(`\label{prop:br-kfb-disc}`). -/
public theorem discreteKoopman_act_ae
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ]
    (g : ArchProd F₀ N) {f : ArchProd F₀ N → ℝ}
    (hf_inv : ∀ (δ : Γ) (x : ArchProd F₀ N), f ((δ : ArchProd F₀ N) * x) = f x)
    (hf : MemLp f 2 (μ.restrict (borelFundamentalDomain Γ))) :
    ((discreteKoopman μ Γ g (hf.toLp f) : ArchProd F₀ N → ℝ)) =ᵐ[
      μ.restrict (borelFundamentalDomain Γ)] fun q ↦ f (q * g) := by
  refine (Lp.coeFn_compMeasurePreserving (hf.toLp f) (pres_actDomDiscrete μ Γ g)).trans ?_
  filter_upwards [(pres_actDomDiscrete μ Γ g).quasiMeasurePreserving.ae_eq_comp
    hf.coeFn_toLp] with q hq
  dsimp only [Function.comp_apply] at hq ⊢
  rw [hq, actDomDiscrete, borelRightCosetSection_rightCosetMk]
  exact hf_inv (borelRightCosetCoord Γ (q * g))⁻¹ (q * g)

/-- Exterior derivative identification for `discreteKoopman μ Γ` on `borelFundamentalDomain Γ` for
any discrete subgroup `Γ ≤ ArchProd F₀ N` with finite `(2 * max k₀ k₁)`-th `archEnv` moment
(`\label{thm:br-kfb-ext}`). -/
public theorem isDiffProdForm_and_extProd_frameEvalProd_discrete {d k₀ k₁ : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Γ : Subgroup (ArchProd F₀ N)) [DiscreteTopology Γ]
    (hmom : (∫⁻ q in borelFundamentalDomain Γ, powArch (2 * max k₀ k₁) q ∂μ) < ⊤)
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcd : ContDiffOn ℝ 1 ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hinv : ∀ (γ : Γ) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (γ : ArchProd F₀ N) P).1).compContinuousLinearMap
          (archHermAct (γ : ArchProd F₀ N)) = ωAmb P.1)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hbd₀ : ∀ q ∈ borelFundamentalDomain Γ,
      ‖(ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)‖ ≤
        M₀ * (1 + archEnv q) ^ k₀)
    (hbd₁ : ∀ q ∈ borelFundamentalDomain Γ, ∀ V : ArchHermSpace F₀ N,
      ‖(fderiv ℝ ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
          (archHermAct q V)).compContinuousLinearMap (archHermAct q)‖ ≤
        M₁ * (1 + archEnv q) ^ k₁ * ‖V‖) :
    let hmom₀ : (∫⁻ q in borelFundamentalDomain Γ, powArch (2 * k₀) q ∂μ) < ⊤ :=
      (lintegral_mono fun x ↦ by
        rw [powArch_apply, powArch_apply]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀
          (le_add_of_nonneg_right (archEnv_nonneg x))
          (Nat.mul_le_mul_left 2 (le_max_left k₀ k₁)))).trans_lt hmom
    let hmem₀ := fun I ↦ memLp_frameEvalProdFun_on μ (measurableSet_borelFundamentalDomain Γ)
      hmom₀ hcd.continuousOn hM₀ hbd₀ I
    let hmem₁ := fun J ↦ memLp_frameEvalProdFun_extDeriv_on μ
      (measurableSet_borelFundamentalDomain Γ) hmom hcd hM₁ hbd₁ J
    IsDiffProdForm (discreteKoopman μ Γ) d
        (frameEvalProdOn (μ.restrict (borelFundamentalDomain Γ)) ωAmb hmem₀) ∧
      extProd (discreteKoopman μ Γ) d
          (frameEvalProdOn (μ.restrict (borelFundamentalDomain Γ)) ωAmb hmem₀) =
        frameEvalProdOn (μ.restrict (borelFundamentalDomain Γ)) (extDeriv ωAmb) hmem₁ :=
  isDiffProdForm_and_extProd_frameEvalProd μ Γ.subtype (measurableSet_borelFundamentalDomain Γ)
    (discreteKoopman μ Γ) (unitary_discreteKoopman μ Γ)
    (cont_discreteKoopman μ Γ (finite_measure_of_powArch_moment μ (borelFundamentalDomain Γ) hmom))
    (fun g {_} hf_inv hf ↦ discreteKoopman_act_ae μ Γ g hf_inv hf) hmom hcd hinv hM₀ hM₁
    hbd₀ hbd₁

end BochnerFTC

end PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFormBridge
