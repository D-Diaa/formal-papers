/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex

import all PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import all PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
import all PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.SmoothSingular.Stokes

/-!
# Voronoï Cusp Forms: Polynomial Frame Bounds and Bar-Resolution Homotopy

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`VoronoiCechComplex` and `VoronoiPartitionUnity`, the quantitative $L^2$-frame growth estimates
and bar-resolution cohomological equivalence for Čech–de Rham forms `cechForm`:

1. **Polynomial Frame & First-Derivative Bounds on `C.fundDom` (`2 ≤ N`)**:
   proves that for every Čech `r`-cochain `a`, `‖frameEvalRough (cechForm hN a) q‖` grows at most
   like `(1 + archEnv q) ^ (2 * r)` and its first directional frame derivative grows at most like
   `(1 + archEnv q) ^ (2 * r + 2) * ‖Y‖` uniformly on `C.fundDom` (`cechForm_frame_bounds`),
   yielding $L^2$ integrability whenever `4 * r + 5 < N`.
2. **Bar-Resolution Chain Homotopy (Surjectivity Direction)**:
   constructs an explicit `congElem F₀ N`-equivariant contracting homotopy on the free bar
   resolution `B_*(congElem F₀ N)` proving that for every inhomogeneous `q`-cocycle `α`,
   `cochainOfRoughFormCong (cechForm hN (cechPullback (toHomog α)))` represents the exact same
   cohomology class as `α` in `H^q(congElem F₀ N; ℝ)` (`cechForm_cohom_eq`).
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Matrix MeasureTheory Metric Module NumberField
open Opposite Set Simplicial Submodule TopologicalSpace Topology
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.HarmonicConeBump
open PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators Manifold Matrix MatrixGroups Matrix.Norms.L2Operator
  NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCuspForms

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Polynomial Frame & First-Derivative Bounds on `C.fundDom` (`2 ≤ N`) -/

section FrameBounds

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Frame evaluation of an arbitrary rough `r`-form at `q ∈ ArchProd F₀ N`:
`v ↦ η(q · I)(q v₁ q*, …, q v_r q*)` (`\label{def:br-vcf-frame}`). -/
@[expose]
def frameEvalRough {r : ℕ}
    (η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r)
    (q : ArchProd F₀ N) : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ :=
  (η (archConeAct q (archConeBasepoint F₀ N))).compContinuousLinearMap (archHermAct q)

/-- Compatibility `frameEvalRough η.1 q = frameEval η q` for bundled smooth forms
(`\label{prop:br-vcf-frame}`). -/
theorem frameEvalRough_eq_frameEval {r : ℕ}
    (η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r) (q : ArchProd F₀ N) :
    frameEvalRough η.1 q = frameEval η q := by
  ext v
  let v' : Fin r → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) (archConeBasepoint F₀ N) := v
  have hmf : ∀ i, mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct q) (archConeBasepoint F₀ N) (v' i) = archHermAct q (v i) := fun i ↦
    mfderiv_openSubmanifold_apply (f := archConeAct q) (fun _ ↦ rfl) (archHermAct q).hasFDerivAt
      (v i)
  change η.1 (archConeAct q (archConeBasepoint F₀ N)) (fun i ↦ archHermAct q (v i)) =
    (SmoothForm.mpullback (archConeAct q) (contMDiff_archConeAct q) η).1
      (archConeBasepoint F₀ N) v'
  rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
  exact congrArg (η.1 (archConeAct q (archConeBasepoint F₀ N))) (funext fun i ↦ (hmf i).symm)

/-- First directional derivative bound of `wedgeOneAlt` on an open set
(`\label{lem:br-vcf-frame}`). -/
private theorem hasFDerivAt_wedgeOneAlt_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {β : Fin r → E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {β' : Fin r → E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ} {P : E} (L : E →L[ℝ] E) (Y : E)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hdiff : ∀ i, HasFDerivAt (β i) (β' i) P)
    (hb₁ : ∀ i, ‖(β i P).compContinuousLinearMap L‖ ≤ B₁)
    (hb₂ : ∀ i, ‖(β' i Y).compContinuousLinearMap L‖ ≤ B₂) :
    ∃ D : E →L[ℝ] E [⋀^Fin r]→L[ℝ] ℝ,
      HasFDerivAt (fun x ↦ wedgeOneAlt r (fun i ↦ β i x)) D P ∧
      ‖(D Y).compContinuousLinearMap L‖ ≤ (r : ℝ) * (r.factorial : ℝ) * B₁ ^ (r - 1) * B₂ := by
  induction r with
  | zero =>
      refine ⟨0, hasFDerivAt_const _ P, ?_⟩
      have h0 : (0 : E [⋀^Fin 0]→L[ℝ] ℝ).compContinuousLinearMap L = 0 := by ext v; rfl
      simp [h0]
  | succ r ih =>
      obtain ⟨D₀, hD₀, hD₀_le⟩ := ih (β := fun i ↦ β i.castSucc) (β' := fun i ↦ β' i.castSucc)
        (fun i ↦ hdiff i.castSucc) (fun i ↦ hb₁ i.castSucc) (fun i ↦ hb₂ i.castSucc)
      let W₀ := wedgeOneAlt r (fun i ↦ β i.castSucc P)
      let L₁ : E →L[ℝ] E [⋀^Fin (r + 1)]→L[ℝ] ℝ :=
        ((flatWedgeCLM r 1).flip (β (Fin.last r) P)).comp D₀ +
          (flatWedgeCLM r 1 W₀).comp (β' (Fin.last r))
      have hD₁ : HasFDerivAt (fun x ↦ wedgeOneAlt (r + 1) (fun i ↦ β i x)) L₁ P := by
        refine (((flatWedgeCLM r 1).hasFDerivAt.comp P hD₀).clm_apply
          (hdiff (Fin.last r))).congr_fderiv ?_
        ext Z
        simp only [L₁, W₀, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, Function.comp_apply]
        exact add_comm _ _
      have hDY : L₁ Y = (D₀ Y).wedge (β (Fin.last r) P) + W₀.wedge (β' (Fin.last r) Y) := rfl
      refine ⟨L₁, hD₁, ?_⟩
      rw [hDY, ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_add,
        ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
        ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
        ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
        ← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
      have hW₀_le : ‖W₀.compContinuousLinearMap L‖ ≤ (r.factorial : ℝ) * B₁ ^ r := by
        rw [wedgeOneAlt_compCLM]
        refine (norm_wedgeOneAlt_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        calc ∏ i : Fin r, ‖(β i.castSucc P).compContinuousLinearMap L‖
            ≤ ∏ _i : Fin r, B₁ := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun i _ ↦ hb₁ i.castSucc
          _ = B₁ ^ r := by simp
      have hch : ((r + 1).choose r : ℝ) = (r + 1 : ℝ) := by
        rw [Nat.choose_succ_self_right]; push_cast; rfl
      have ht1 : ‖((D₀ Y).compContinuousLinearMap L).wedge
            ((β (Fin.last r) P).compContinuousLinearMap L)‖ ≤
          (r : ℝ) * ((r + 1).factorial : ℝ) * B₁ ^ r * B₂ := by
        refine (ContinuousAlternatingMap.norm_wedge_le _ _).trans ?_
        rw [hch]
        rcases r with _ | r'
        · have h0 : ‖(D₀ Y).compContinuousLinearMap L‖ ≤ 0 := by simpa using hD₀_le
          rw [le_antisymm h0 (norm_nonneg _)]
          simp
        · calc ((r' + 1 : ℕ) + 1 : ℝ) * ‖(D₀ Y).compContinuousLinearMap L‖ *
                  ‖(β (Fin.last (r' + 1)) P).compContinuousLinearMap L‖
              ≤ ((r' + 1 : ℕ) + 1 : ℝ) *
                  (((r' + 1 : ℕ) : ℝ) * ((r' + 1).factorial : ℝ) * B₁ ^ r' * B₂) * B₁ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hD₀_le (by positivity))
                  (hb₁ (Fin.last (r' + 1))) (norm_nonneg _) (by positivity)
            _ = ((r' + 1 : ℕ) : ℝ) * (((r' + 1 + 1).factorial : ℝ)) *
                  B₁ ^ (r' + 1) * B₂ := by
                rw [Nat.factorial_succ (r' + 1)]; push_cast; ring
      have ht2 : ‖(W₀.compContinuousLinearMap L).wedge
            ((β' (Fin.last r) Y).compContinuousLinearMap L)‖ ≤
          ((r + 1).factorial : ℝ) * B₁ ^ r * B₂ := by
        refine (ContinuousAlternatingMap.norm_wedge_le _ _).trans ?_
        rw [hch]
        calc (r + 1 : ℝ) * ‖W₀.compContinuousLinearMap L‖ *
              ‖(β' (Fin.last r) Y).compContinuousLinearMap L‖
            ≤ (r + 1 : ℝ) * ((r.factorial : ℝ) * B₁ ^ r) * B₂ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW₀_le (by positivity))
                (hb₂ (Fin.last r)) (norm_nonneg _) (by positivity)
          _ = ((r + 1).factorial : ℝ) * B₁ ^ r * B₂ := by
              rw [Nat.factorial_succ]; push_cast; ring
      calc ‖((D₀ Y).compContinuousLinearMap L).wedge
              ((β (Fin.last r) P).compContinuousLinearMap L) +
            (W₀.compContinuousLinearMap L).wedge
              ((β' (Fin.last r) Y).compContinuousLinearMap L)‖
          ≤ ‖((D₀ Y).compContinuousLinearMap L).wedge
              ((β (Fin.last r) P).compContinuousLinearMap L)‖ +
            ‖(W₀.compContinuousLinearMap L).wedge
              ((β' (Fin.last r) Y).compContinuousLinearMap L)‖ := norm_add_le _ _
        _ ≤ (r : ℝ) * ((r + 1).factorial : ℝ) * B₁ ^ r * B₂ +
              ((r + 1).factorial : ℝ) * B₁ ^ r * B₂ := add_le_add ht1 ht2
        _ = ((r + 1 : ℕ) : ℝ) * ((r + 1).factorial : ℝ) * B₁ ^ ((r + 1) - 1) * B₂ := by
            simp only [Nat.add_sub_cancel]; push_cast; ring

/-- Vanishing of the first derivative of `wedgeOneAlt` when one factor vanishes to first order
(`\label{lem:br-vcf-frame}`). -/
private theorem fderiv_wedgeOneAlt_eq_zero_of_vanish {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {P : E} (j' : Fin m)
    (β : Fin m → E → E [⋀^Fin 1]→L[ℝ] ℝ)
    (hβd : ∀ k, DifferentiableAt ℝ (β k) P)
    (h0v : β j' P = 0) (h0d : fderiv ℝ (β j') P = 0) :
    fderiv ℝ (fun x ↦ wedgeOneAlt m (fun k ↦ β k x)) P = 0 := by
  induction m with
  | zero => exact Fin.elim0 j'
  | succ m ihm =>
      have hW_d : DifferentiableAt ℝ (fun x ↦ wedgeOneAlt m fun k ↦ β k.castSucc x) P := by
        have := hasFDerivAt_wedgeOneAlt_norm_le
          (β := fun k ↦ β k.castSucc) (β' := fun k ↦ fderiv ℝ (β k.castSucc) P)
          (ContinuousLinearMap.id ℝ _) (0 : E)
          (B₁ := ∑ k : Fin m, ‖β k.castSucc P‖) (B₂ := 0)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) le_rfl
          (fun k ↦ (hβd k.castSucc).hasFDerivAt)
          (fun k ↦ by
            have hid : (β k.castSucc P).compContinuousLinearMap (ContinuousLinearMap.id ℝ E) =
                β k.castSucc P := by ext v; rfl
            rw [hid]
            exact Finset.single_le_sum (f := fun k ↦ ‖β k.castSucc P‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k))
          (fun k ↦ by
            have h0 : (0 : E [⋀^Fin 1]→L[ℝ] ℝ).compContinuousLinearMap
                (ContinuousLinearMap.id ℝ E) = 0 := by ext v; rfl
            simp [h0])
        exact this.choose_spec.1.differentiableAt
      let hprod := ((flatWedgeCLM (E := E) m 1).hasFDerivAt.comp P hW_d.hasFDerivAt).clm_apply
        (hβd (Fin.last m)).hasFDerivAt
      have hfun : (fun x ↦ wedgeOneAlt (m + 1) fun k ↦ β k x) =
          fun y ↦ ((⇑(flatWedgeCLM (E := E) m 1) ∘
            fun x ↦ wedgeOneAlt m fun k ↦ β k.castSucc x) y) (β (Fin.last m) y) :=
        funext fun _ ↦ rfl
      rw [hfun, hprod.fderiv]
      ext U w
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        Function.comp_apply, zero_apply]
      induction j' using Fin.lastCases with
      | last =>
          rw [h0v, h0d]; simp
      | cast k' =>
          have h0m : wedgeOneAlt m (fun k ↦ β k.castSucc P) = 0 := by
            have h1 := sum_wedgeOneAlt_eq_zero (s := ({()} : Finset Unit)) k'
              (fun _ k ↦ β k.castSucc P) (fun _ _ _ _ ↦ rfl) (by simp [h0v])
            simpa using h1
          have hdm : fderiv ℝ (fun x ↦ wedgeOneAlt m fun k ↦ β k.castSucc x) P = 0 :=
            ihm k' (fun k ↦ β k.castSucc) (fun k ↦ hβd k.castSucc) h0v h0d
          rw [h0m, hdm]; simp

private theorem fderiv_smul_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → ℝ} {f : E → F} {x : E}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x)
    (h : (c x = 0 ∧ fderiv ℝ c x = 0) ∨ (f x = 0 ∧ fderiv ℝ f x = 0)) :
    fderiv ℝ (fun y ↦ c y • f y) x = 0 := by
  have hprod : HasFDerivAt (fun y ↦ c y • f y)
      (c x • fderiv ℝ f x + (fderiv ℝ c x).smulRight (f x)) x :=
    hc.hasFDerivAt.smul hf.hasFDerivAt
  rw [hprod.fderiv]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero]
  · rw [h1, h2, smul_zero, zero_add]; ext u; simp

private theorem fderiv_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → ℝ} {f : E → F}
    {c' : E →L[ℝ] ℝ} {f' : E →L[ℝ] F} {x : E}
    (hc : HasFDerivAt c c' x) (hf : HasFDerivAt f f' x) (u : E) :
    fderiv ℝ (fun y ↦ c y • f y) x u = c' u • f x + c x • f' u := by
  have hprod : HasFDerivAt (fun y ↦ c y • f y) (c x • f' + c'.smulRight (f x)) x :=
    hc.smul hf
  rw [hprod.fderiv, add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]

private theorem cechForm_term_fderiv_bound {hN1 : 1 ≤ N} {r : ℕ}
    (q : ArchProd F₀ N) (Y : ArchHermSpace F₀ N) (c : ℝ)
    (S : Fin (r + 1) → VoronoiFace F₀ N)
    {C₁ C₂ : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hd0_le : |fderiv ℝ (voronoiPoUCone F₀ hN1 (S 0))
        (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q Y)| ≤
      C₁ * (1 + archEnv q) ^ 2 * ‖Y‖)
    (hdψ_norm : ∀ i : Fin r,
      ‖(poUDerivAmb hN1 (S i.succ)
          (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)‖ ≤
        C₁ * (1 + archEnv q) ^ 2)
    (hd2ψ_norm : ∀ i : Fin r,
      ‖(fderiv ℝ (poUDerivAmb hN1 (S i.succ))
          (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q Y)).compContinuousLinearMap
            (archHermAct q)‖ ≤ C₂ * (1 + archEnv q) ^ 4 * ‖Y‖) :
    ‖(fderiv ℝ (fun x ↦ (c * voronoiPoUCone F₀ hN1 (S 0) x) •
        wedgeOneAlt r (fun i ↦ poUDerivAmb hN1 (S i.succ) x))
        (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q Y)).compContinuousLinearMap
        (archHermAct q)‖ ≤
      |c| * (r.factorial : ℝ) * (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) *
        (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := by
  have harch : 0 ≤ 1 + archEnv q := by linarith [archEnv_nonneg q]
  let P : ArchPosCone F₀ N := archConeAct q (archConeBasepoint F₀ N)
  have hg_diff : HasFDerivAt (fun x ↦ c * voronoiPoUCone F₀ hN1 (S 0) x)
      (c • fderiv ℝ (voronoiPoUCone F₀ hN1 (S 0)) P.1) P.1 :=
    (((voronoiPoUCone_contDiffOn hN1 (S 0)).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
        (by norm_num)).hasFDerivAt.const_mul c
  obtain ⟨DW, hDW, hDW_le⟩ := hasFDerivAt_wedgeOneAlt_norm_le
    (β := fun i ↦ poUDerivAmb hN1 (S i.succ))
    (β' := fun i ↦ fderiv ℝ (poUDerivAmb hN1 (S i.succ)) P.1)
    (L := archHermAct q) (Y := archHermAct q Y)
    (B₁ := C₁ * (1 + archEnv q) ^ 2) (B₂ := C₂ * (1 + archEnv q) ^ 4 * ‖Y‖)
    (by positivity) (by positivity)
    (fun i ↦ (((contDiffOn_poUDerivAmb hN1 (S i.succ)).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt one_ne_zero).hasFDerivAt)
    hdψ_norm hd2ψ_norm
  rw [fderiv_smul_apply hg_diff hDW (archHermAct q Y), _root_.smul_apply, smul_eq_mul,
    ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_add, map_smul, map_smul,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  refine (norm_add_le _ _).trans ?_
  have hW_le : ‖(wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
        (archHermAct q)‖ ≤ (r.factorial : ℝ) * (C₁ * (1 + archEnv q) ^ 2) ^ r := by
    rw [wedgeOneAlt_compCLM]
    refine (norm_wedgeOneAlt_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    calc ∏ i : Fin r, ‖(poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap (archHermAct q)‖
        ≤ ∏ _i : Fin r, (C₁ * (1 + archEnv q) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hdψ_norm i
      _ = (C₁ * (1 + archEnv q) ^ 2) ^ r := by simp
  have ht1 : ‖(c * fderiv ℝ (voronoiPoUCone F₀ hN1 (S 0)) P.1 (archHermAct q Y)) •
        (wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
          (archHermAct q)‖ ≤
      |c| * (r.factorial : ℝ) * C₁ ^ (r + 1) * (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |c| * |fderiv ℝ (voronoiPoUCone F₀ hN1 (S 0)) P.1 (archHermAct q Y)| *
          ‖(wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
            (archHermAct q)‖
        ≤ |c| * (C₁ * (1 + archEnv q) ^ 2 * ‖Y‖) *
            ((r.factorial : ℝ) * (C₁ * (1 + archEnv q) ^ 2) ^ r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd0_le (abs_nonneg _))
            hW_le (norm_nonneg _) (by positivity)
      _ = |c| * (r.factorial : ℝ) * C₁ ^ (r + 1) * (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := by
          rw [mul_pow, ← pow_mul, pow_succ, pow_add]; ring
  have ht2 : ‖(c * voronoiPoUCone F₀ hN1 (S 0) P.1) •
        (DW (archHermAct q Y)).compContinuousLinearMap (archHermAct q)‖ ≤
      |c| * (r.factorial : ℝ) * ((r : ℝ) * C₁ ^ (r - 1) * C₂) *
        (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := by
    have hψ_nn : 0 ≤ voronoiPoUCone F₀ hN1 (S 0) P.1 := voronoiPoU_nonneg hN1 (S 0) _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hψ_nn]
    have h1 : |c| * voronoiPoUCone F₀ hN1 (S 0) P.1 ≤ |c| :=
      mul_le_of_le_one_right (abs_nonneg _) (voronoiPoU_le_one hN1 (S 0) _)
    rcases r with _ | r'
    · have h0 : ‖(DW (archHermAct q Y)).compContinuousLinearMap (archHermAct q)‖ ≤ 0 := by
        simpa using hDW_le
      rw [le_antisymm h0 (norm_nonneg _)]
      simp
    · calc |c| * voronoiPoUCone F₀ hN1 (S 0) P.1 *
            ‖(DW (archHermAct q Y)).compContinuousLinearMap (archHermAct q)‖
          ≤ |c| * (((r' + 1 : ℕ) : ℝ) * ((r' + 1).factorial : ℝ) *
              (C₁ * (1 + archEnv q) ^ 2) ^ r' * (C₂ * (1 + archEnv q) ^ 4 * ‖Y‖)) :=
            mul_le_mul h1 (by simpa using hDW_le) (norm_nonneg _) (abs_nonneg _)
        _ = |c| * ((r' + 1).factorial : ℝ) * (((r' + 1 : ℕ) : ℝ) * C₁ ^ r' * C₂) *
              (1 + archEnv q) ^ (2 * (r' + 1) + 2) * ‖Y‖ := by
            rw [mul_pow, ← pow_mul]
            have hexp : (1 + archEnv q) ^ (2 * r') * (1 + archEnv q) ^ 4 =
                (1 + archEnv q) ^ (2 * (r' + 1) + 2) := by
              rw [← pow_add, show 2 * r' + 4 = 2 * (r' + 1) + 2 by omega]
            calc |c| * (((r' + 1 : ℕ) : ℝ) * ((r' + 1).factorial : ℝ) *
                  (C₁ ^ r' * (1 + archEnv q) ^ (2 * r')) * (C₂ * (1 + archEnv q) ^ 4 * ‖Y‖))
                = |c| * ((r' + 1).factorial : ℝ) * (((r' + 1 : ℕ) : ℝ) * C₁ ^ r' * C₂) *
                    ((1 + archEnv q) ^ (2 * r') * (1 + archEnv q) ^ 4) * ‖Y‖ := by ring
              _ = _ := by rw [hexp]
  calc ‖(c * fderiv ℝ (voronoiPoUCone F₀ hN1 (S 0)) P.1 (archHermAct q Y)) •
          (wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
            (archHermAct q)‖ +
        ‖(c * voronoiPoUCone F₀ hN1 (S 0) P.1) •
          (DW (archHermAct q Y)).compContinuousLinearMap (archHermAct q)‖
      ≤ |c| * (r.factorial : ℝ) * C₁ ^ (r + 1) * (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ +
        |c| * (r.factorial : ℝ) * ((r : ℝ) * C₁ ^ (r - 1) * C₂) *
          (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := add_le_add ht1 ht2
    _ = |c| * (r.factorial : ℝ) * (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) *
          (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := by ring

private theorem cechForm_fderiv_bound_at {hN1 : 1 ≤ N} {r : ℕ}
    (a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ)
    (𝒮 : Finset (VoronoiFace F₀ N))
    (q : ArchProd F₀ N) (Y : ArchHermSpace F₀ N)
    {C₁ C₂ M₁ : ℝ} (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hnotS_van : ∀ S : VoronoiFace F₀ N, S ∉ 𝒮 →
      voronoiPoUCone F₀ hN1 S (archConeAct q (archConeBasepoint F₀ N)).1 = 0 ∧
      poUDerivAmb hN1 S (archConeAct q (archConeBasepoint F₀ N)).1 = 0 ∧
      fderiv ℝ (poUDerivAmb hN1 S) (archConeAct q (archConeBasepoint F₀ N)).1 = 0)
    (hd0_le : ∀ S : VoronoiFace F₀ N,
      |fderiv ℝ (voronoiPoUCone F₀ hN1 S)
          (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q Y)| ≤
        C₁ * (1 + archEnv q) ^ 2 * ‖Y‖)
    (hdψ_norm : ∀ S : VoronoiFace F₀ N,
      ‖(poUDerivAmb hN1 S
          (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)‖ ≤
        C₁ * (1 + archEnv q) ^ 2)
    (hd2ψ_norm : ∀ S : VoronoiFace F₀ N,
      ‖(fderiv ℝ (poUDerivAmb hN1 S)
          (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q Y)).compContinuousLinearMap
            (archHermAct q)‖ ≤ C₂ * (1 + archEnv q) ^ 4 * ‖Y‖)
    (hM₁_le : (∑ S ∈ Fintype.piFinset (fun _ : Fin (r + 1) ↦ 𝒮), |a S|) * (r.factorial : ℝ) *
        (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) ≤ M₁) :
    ‖(fderiv ℝ (cechFormAmb hN1 a) (archConeAct q (archConeBasepoint F₀ N)).1
        (archHermAct q Y)).compContinuousLinearMap (archHermAct q)‖ ≤
      M₁ * (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := by
  classical
  have harch : 0 ≤ 1 + archEnv q := by linarith [archEnv_nonneg q]
  let P : ArchPosCone F₀ N := archConeAct q (archConeBasepoint F₀ N)
  let finS : Finset (Fin (r + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ 𝒮
  obtain ⟨V, F, hV_open, hPV, _, hvan, _, _⟩ := voronoiCover_locallyFinite_cone hN1 P
  let finF : Finset (Fin (r + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let termAmb (S : Fin (r + 1) → VoronoiFace F₀ N) (x : ArchHermSpace F₀ N) :
      ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ :=
    (a S * voronoiPoUCone F₀ hN1 (S 0) x) •
      wedgeOneAlt r (fun i ↦ poUDerivAmb hN1 (S i.succ) x)
  have hev : cechFormAmb hN1 a =ᶠ[𝓝 P.1] fun x ↦ ∑ S ∈ finF, termAmb S x :=
    Filter.eventually_of_mem (hV_open.mem_nhds hPV) fun x hx ↦
      cechFormAmb_eq_finset_sum hN1 a fun S hS ↦ ⟨(hvan x hx S hS).1, (hvan x hx S hS).2.1⟩
  have hterm_diff : ∀ S : Fin (r + 1) → VoronoiFace F₀ N, DifferentiableAt ℝ (termAmb S) P.1 :=
    fun S ↦ (((contDiffOn_const.mul ((voronoiPoUCone_contDiffOn hN1 (S 0)).of_le
      (by norm_num))).smul (contDiffOn_wedgeOneAlt fun i ↦
        contDiffOn_poUDerivAmb hN1 (S i.succ))).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt one_ne_zero
  have hfd_sum : fderiv ℝ (cechFormAmb hN1 a) P.1 =
      ∑ S ∈ finF, fderiv ℝ (termAmb S) P.1 := by
    rw [hev.fderiv_eq, (HasFDerivAt.fun_sum fun S _ ↦ (hterm_diff S).hasFDerivAt).fderiv]
  have hsum_app : (∑ S ∈ finF, fderiv ℝ (termAmb S) P.1) (archHermAct q Y) =
      ∑ S ∈ finF, fderiv ℝ (termAmb S) P.1 (archHermAct q Y) := by simp
  rw [hfd_sum, hsum_app,
    ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
  simp_rw [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  have hterm_zero_notS : ∀ S : Fin (r + 1) → VoronoiFace F₀ N, S ∉ finS →
      fderiv ℝ (termAmb S) P.1 = 0 := fun S hS ↦ by
    rw [Fintype.mem_piFinset] at hS; push Not at hS
    obtain ⟨j, hj⟩ := hS
    have hW_diff : DifferentiableAt ℝ (fun x ↦ wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) x)
        P.1 := ((contDiffOn_wedgeOneAlt fun i ↦ contDiffOn_poUDerivAmb hN1 (S i.succ)).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt one_ne_zero
    have hg_diff : DifferentiableAt ℝ (fun x ↦ a S * voronoiPoUCone F₀ hN1 (S 0) x) P.1 :=
      (((voronoiPoUCone_contDiffOn hN1 (S 0)).contDiffAt
        ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
          (by norm_num)).const_mul (a S)
    refine Fin.cases ?_ (fun i ↦ ?_) j hj
    · intro h0
      have hψ0 : voronoiPoUCone F₀ hN1 (S 0) P.1 = 0 := (hnotS_van (S 0) h0).1
      have hdψ0 : fderiv ℝ (fun x ↦ a S * voronoiPoUCone F₀ hN1 (S 0) x) P.1 = 0 := by
        have hd := (((voronoiPoUCone_contDiffOn hN1 (S 0)).contDiffAt
          ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
            (by norm_num)).hasFDerivAt.const_mul (a S)
        have hfd0 : fderiv ℝ (voronoiPoUCone F₀ hN1 (S 0)) P.1 = 0 := by
          have h0_eq : (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
              (E := ArchHermSpace F₀ N) (F := ℝ) (ι := Fin 1) 0)
              (fderiv ℝ (voronoiPoUCone F₀ hN1 (S 0)) P.1) = 0 := (hnotS_van (S 0) h0).2.1
          exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N)
            (F := ℝ) (ι := Fin 1) 0).injective (by rw [h0_eq, map_zero])
        rw [hd.fderiv, hfd0, smul_zero]
      exact fderiv_smul_eq_zero hg_diff hW_diff (Or.inl ⟨by rw [hψ0, mul_zero], hdψ0⟩)
    · intro hi
      have hβ_diff : ∀ k : Fin r, DifferentiableAt ℝ (poUDerivAmb hN1 (S k.succ)) P.1 := fun k ↦
        ((contDiffOn_poUDerivAmb hN1 (S k.succ)).contDiffAt
          ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt one_ne_zero
      have hW0 : wedgeOneAlt r (fun k ↦ poUDerivAmb hN1 (S k.succ) P.1) = 0 := by
        have h1 := sum_wedgeOneAlt_eq_zero (s := ({()} : Finset Unit)) i
          (fun _ k ↦ poUDerivAmb hN1 (S k.succ) P.1) (fun _ _ _ _ ↦ rfl)
          (by simpa only [Finset.sum_singleton] using (hnotS_van (S i.succ) hi).2.1)
        simpa using h1
      have hDW0 : fderiv ℝ
          (fun x ↦ wedgeOneAlt r fun k ↦ poUDerivAmb hN1 (S k.succ) x) P.1 = 0 :=
        fderiv_wedgeOneAlt_eq_zero_of_vanish i (fun k ↦ poUDerivAmb hN1 (S k.succ))
          hβ_diff (hnotS_van (S i.succ) hi).2.1 (hnotS_van (S i.succ) hi).2.2
      exact fderiv_smul_eq_zero hg_diff hW_diff (Or.inr ⟨hW0, hDW0⟩)
  have hsplit : ∑ S ∈ finF, (fderiv ℝ (termAmb S) P.1 (archHermAct q Y)).compContinuousLinearMap
        (archHermAct q) =
      ∑ S ∈ finF ∩ finS, (fderiv ℝ (termAmb S) P.1 (archHermAct q Y)).compContinuousLinearMap
        (archHermAct q) := by
    symm; refine Finset.sum_subset Finset.inter_subset_left fun S hSF hnot ↦ ?_
    have hnotS : S ∉ finS := fun h ↦ hnot (Finset.mem_inter.mpr ⟨hSF, h⟩)
    rw [hterm_zero_notS S hnotS, zero_apply,
      ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_zero]
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  have hterm_le : ∀ S ∈ finF ∩ finS,
      ‖(fderiv ℝ (termAmb S) P.1 (archHermAct q Y)).compContinuousLinearMap (archHermAct q)‖ ≤
        |a S| * (r.factorial : ℝ) * (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) *
          (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := fun S _ ↦
    cechForm_term_fderiv_bound q Y (a S) S hC₁_pos hC₂_pos
      (hd0_le (S 0)) (fun i ↦ hdψ_norm (S i.succ)) (fun i ↦ hd2ψ_norm (S i.succ))
  calc ∑ S ∈ finF ∩ finS,
          ‖(fderiv ℝ (termAmb S) P.1 (archHermAct q Y)).compContinuousLinearMap (archHermAct q)‖
      ≤ ∑ S ∈ finF ∩ finS,
          |a S| * (r.factorial : ℝ) * (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) *
            (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := Finset.sum_le_sum hterm_le
    _ ≤ ∑ S ∈ finS,
          |a S| * (r.factorial : ℝ) * (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) *
            (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ ↦ by positivity
    _ = (∑ S ∈ finS, |a S|) * (r.factorial : ℝ) *
          (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) *
          (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := by
        simp only [← Finset.sum_mul]
    _ ≤ M₁ * (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM₁_le (by positivity)) (norm_nonneg Y)

/-- **Polynomial Frame & First-Derivative Bounds for `cechForm` on `C.fundDom` (`2 ≤ N`)**:
for every Čech `r`-cochain `a`, `frameEvalRough (cechForm hN a) q` is `O((1 + archEnv q) ^ (2 * r))`
and its first frame derivative `fderiv (cechFormAmb hN a) (q · I) (q Y q*) ∘ (q · q*)` is
`O((1 + archEnv q) ^ (2 * r + 2) * ‖Y‖)` uniformly on `C.fundDom`
(`\label{thm:br-vcf-bounds}`). -/
theorem cechForm_frame_bounds (hN : 2 ≤ N) (C : CongCover F₀ N) {r : ℕ}
    (a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ) :
    ∃ (M₀ M₁ : ℝ), 0 < M₀ ∧ 0 < M₁ ∧
      ∀ q ∈ C.fundDom,
        ‖frameEvalRough (cechForm (by omega : 1 ≤ N) a) q‖ ≤ M₀ * (1 + archEnv q) ^ (2 * r) ∧
        ∀ Y : ArchHermSpace F₀ N,
          ‖(fderiv ℝ (cechFormAmb (by omega : 1 ≤ N) a)
              (archConeAct q (archConeBasepoint F₀ N)).1 (archHermAct q Y)).compContinuousLinearMap
              (archHermAct q)‖ ≤
            M₁ * (1 + archEnv q) ^ (2 * r + 2) * ‖Y‖ := by
  classical
  have hN1 : 1 ≤ N := by omega
  let 𝒮 : Finset (VoronoiFace F₀ N) := (finite_voronoiFaces_fundDom hN C).toFinset
  let finS : Finset (Fin (r + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ 𝒮
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hfb⟩ := voronoiPoUCone_frame_bounds hN C
  let Asum : ℝ := ∑ S ∈ finS, |a S|
  have hAsum_nn : 0 ≤ Asum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let Amax : ℝ := 1 + Asum
  have hAmax_pos : 0 < Amax := by linarith
  let M₀ : ℝ := Amax * (r.factorial : ℝ) * C₁ ^ r + 1
  let M₁ : ℝ := Amax * (r.factorial : ℝ) * (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) + 1
  have hM₀_pos : 0 < M₀ := by
    have h1 : 0 ≤ Amax * (r.factorial : ℝ) * C₁ ^ r :=
      mul_nonneg (mul_nonneg hAmax_pos.le (Nat.cast_nonneg _)) (pow_nonneg hC₁_pos.le _)
    linarith
  have hM₁_pos : 0 < M₁ := by
    have h1 : 0 ≤ Amax * (r.factorial : ℝ) * (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) :=
      mul_nonneg (mul_nonneg hAmax_pos.le (Nat.cast_nonneg _))
        (add_nonneg (pow_nonneg hC₁_pos.le _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC₁_pos.le _)) hC₂_pos.le))
    linarith
  have hM₁_le : Asum * (r.factorial : ℝ) * (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) ≤ M₁ := by
    have hfac : 0 ≤ (r.factorial : ℝ) * (C₁ ^ (r + 1) + (r : ℝ) * C₁ ^ (r - 1) * C₂) :=
      mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (pow_nonneg hC₁_pos.le _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC₁_pos.le _)) hC₂_pos.le))
    have hstep := mul_le_mul_of_nonneg_right (show Asum ≤ Amax by dsimp only [Amax]; linarith) hfac
    dsimp only [M₁]; linarith
  refine ⟨M₀, M₁, hM₀_pos, hM₁_pos, fun q hq ↦ ?_⟩
  have harch : 0 ≤ 1 + archEnv q := by linarith [archEnv_nonneg q]
  let P : ArchPosCone F₀ N := archConeAct q (archConeBasepoint F₀ N)
  have hnotS_van : ∀ S : VoronoiFace F₀ N, S ∉ 𝒮 →
      voronoiPoUCone F₀ hN1 S P.1 = 0 ∧ poUDerivAmb hN1 S P.1 = 0 ∧
      fderiv ℝ (poUDerivAmb hN1 S) P.1 = 0 := fun S hS ↦ by
    have hnotC : archHermToRyshkov F₀ N P.1 ∉ voronoiConvCover F₀ hN1 S := fun hc ↦
      hS ((Set.Finite.mem_toFinset _).mpr ⟨q, hq, voronoiConvCover_subset_star hN1 S hc⟩)
    obtain ⟨h0, h1, h2⟩ := voronoiPoUCone_vanish_jet hN1 S P.2 hnotC
    refine ⟨h0, by
      change ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N)
        (F := ℝ) (ι := Fin 1) 0 (fderiv ℝ (voronoiPoUCone F₀ hN1 S) P.1) = 0
      rw [h1, map_zero], ?_⟩
    have hd : HasFDerivAt (poUDerivAmb hN1 S)
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
          (ι := Fin 1) 0).toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ (voronoiPoUCone F₀ hN1 S)) P.1)) P.1 :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
        (ι := Fin 1) 0).toContinuousLinearMap.hasFDerivAt.comp P.1
        (((voronoiPoUCone_contDiffOn hN1 S).fderiv_of_isOpen (archPosConeOpens F₀ N).isOpen
          (by norm_num)).differentiableOn one_ne_zero P.1 P.2 |>.differentiableAt
          ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).hasFDerivAt
    rw [hd.fderiv, h2, ContinuousLinearMap.comp_zero]
  have hdψ_norm : ∀ S : VoronoiFace F₀ N,
      ‖(poUDerivAmb hN1 S P.1).compContinuousLinearMap (archHermAct q)‖ ≤
        C₁ * (1 + archEnv q) ^ 2 := fun S ↦ by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Fin.prod_univ_one]
    change |fderiv ℝ (voronoiPoUCone F₀ hN1 S) P.1 (archHermAct q (v 0))| ≤ _
    exact (hfb q hq S (v 0) 0).1
  have hd2ψ_norm : ∀ (S : VoronoiFace F₀ N) (Y : ArchHermSpace F₀ N),
      ‖(fderiv ℝ (poUDerivAmb hN1 S) P.1 (archHermAct q Y)).compContinuousLinearMap
          (archHermAct q)‖ ≤ C₂ * (1 + archEnv q) ^ 4 * ‖Y‖ := fun S Y ↦ by
    have hd : HasFDerivAt (poUDerivAmb hN1 S)
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
          (ι := Fin 1) 0).toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ (voronoiPoUCone F₀ hN1 S)) P.1)) P.1 :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
        (ι := Fin 1) 0).toContinuousLinearMap.hasFDerivAt.comp P.1
        (((voronoiPoUCone_contDiffOn hN1 S).fderiv_of_isOpen (archPosConeOpens F₀ N).isOpen
          (by norm_num)).differentiableOn one_ne_zero P.1 P.2 |>.differentiableAt
          ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).hasFDerivAt
    rw [hd.fderiv]
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.comp_apply, Fin.prod_univ_one]
    change |fderiv ℝ (fderiv ℝ (voronoiPoUCone F₀ hN1 S)) P.1
        (archHermAct q Y) (archHermAct q (v 0))| ≤ _
    exact (hfb q hq S Y (v 0)).2.trans_eq (by ring)
  refine ⟨?_, fun Y ↦ cechForm_fderiv_bound_at a 𝒮 q Y hC₁_pos hC₂_pos hnotS_van
      (fun S ↦ (hfb q hq S Y 0).1) hdψ_norm (fun S ↦ hd2ψ_norm S Y) hM₁_le⟩
  change ‖(cechFormAmb hN1 a P.1).compContinuousLinearMap (archHermAct q)‖ ≤ _
  rw [cechFormAmb_eq_finset_sum hN1 a fun S hS ↦ ⟨(hnotS_van S hS).1, (hnotS_van S hS).2.1⟩,
    ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
  simp_rw [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ S ∈ finS, ‖((a S * voronoiPoUCone F₀ hN1 (S 0) P.1) •
          wedgeOneAlt r (fun i ↦ poUDerivAmb hN1 (S i.succ) P.1)).compContinuousLinearMap
            (archHermAct q)‖
      ≤ ∑ S ∈ finS, |a S| * ((r.factorial : ℝ) * (C₁ * (1 + archEnv q) ^ 2) ^ r) := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        have hψ_nn : 0 ≤ voronoiPoUCone F₀ hN1 (S 0) P.1 := voronoiPoU_nonneg hN1 (S 0) _
        rw [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_smul,
          ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, norm_smul,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg hψ_nn, wedgeOneAlt_compCLM]
        have h1 : |a S| * voronoiPoUCone F₀ hN1 (S 0) P.1 ≤ |a S| :=
          mul_le_of_le_one_right (abs_nonneg _) (voronoiPoU_le_one hN1 (S 0) _)
        have h2 : ‖wedgeOneAlt r fun i ↦
              (poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap (archHermAct q)‖ ≤
            (r.factorial : ℝ) * (C₁ * (1 + archEnv q) ^ 2) ^ r := by
          refine (norm_wedgeOneAlt_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          calc ∏ i : Fin r, ‖(poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
                  (archHermAct q)‖
              ≤ ∏ _i : Fin r, (C₁ * (1 + archEnv q) ^ 2) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hdψ_norm (S i.succ)
            _ = (C₁ * (1 + archEnv q) ^ 2) ^ r := by simp
        exact mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
    _ = Asum * ((r.factorial : ℝ) * C₁ ^ r) * (1 + archEnv q) ^ (2 * r) := by
        rw [← Finset.sum_mul, mul_pow, ← pow_mul]; ring
    _ ≤ M₀ * (1 + archEnv q) ^ (2 * r) := by
        have hle : Asum * ((r.factorial : ℝ) * C₁ ^ r) ≤ M₀ := by
          have hfac : 0 ≤ (r.factorial : ℝ) * C₁ ^ r :=
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC₁_pos.le _)
          have hstep : Asum * ((r.factorial : ℝ) * C₁ ^ r) ≤
              Amax * ((r.factorial : ℝ) * C₁ ^ r) :=
            mul_le_mul_of_nonneg_right (by dsimp only [Amax]; linarith) hfac
          dsimp only [M₀]
          linarith
        exact mul_le_mul_of_nonneg_right hle (by positivity)

end FrameBounds

/-! ### 2. Bar-Resolution Chain Homotopy (Surjectivity Direction) -/

section BarHomotopy

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Free real vector space on `(r + 1)`-tuples of a group `G`, the degree-`r` homogeneous bar
chain module (`\label{def:br-vcf-bar}`). -/
private abbrev BarChain (G : Type*) (r : ℕ) := (Fin (r + 1) → G) →₀ ℝ

/-- Left `G`-translation on `BarChain G r` (`\label{def:br-vcf-bar}`). -/
private def barAct {G : Type*} [Group G] {r : ℕ} (γ : G) : BarChain G r →ₗ[ℝ] BarChain G r :=
  Finsupp.lmapDomain ℝ ℝ (fun (h : Fin (r + 1) → G) (i : Fin (r + 1)) ↦ γ * h i)

private theorem barAct_single {G : Type*} [Group G] {r : ℕ} (γ : G)
    (h : Fin (r + 1) → G) (c : ℝ) :
    barAct γ (Finsupp.single h c) = Finsupp.single (fun i ↦ γ * h i) c := by
  rw [barAct, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem barAct_mul {G : Type*} [Group G] {r : ℕ} (γ₁ γ₂ : G) (x : BarChain G r) :
    barAct (γ₁ * γ₂) x = barAct γ₁ (barAct γ₂ x) := by
  refine x.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun h c ↦ ?_
  simp only [barAct_single, mul_assoc]

/-- Bar boundary `∂ : BarChain G (r + 1) →ₗ[ℝ] BarChain G r` (`\label{def:br-vcf-bar}`). -/
private def barBdry {G : Type*} (r : ℕ) : BarChain G (r + 1) →ₗ[ℝ] BarChain G r :=
  Finsupp.lsum ℝ fun h ↦
    { toFun := fun c ↦
        ∑ j : Fin (r + 2), Finsupp.single (h ∘ j.succAbove) (((-1 : ℝ) ^ (j : ℕ)) * c)
      map_add' := fun a b ↦ by
        simp_rw [mul_add, Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun s a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.smul_sum, Finsupp.smul_single]
        refine Finset.sum_congr rfl fun j _ ↦ by congr 1; ring }

private theorem barBdry_single {G : Type*} {r : ℕ} (h : Fin (r + 2) → G) (c : ℝ) :
    barBdry r (Finsupp.single h c) =
      ∑ j : Fin (r + 2), Finsupp.single (h ∘ j.succAbove) (((-1 : ℝ) ^ (j : ℕ)) * c) :=
  Finsupp.lsum_single ..

private theorem barBdry_barAct {G : Type*} [Group G] {r : ℕ} (γ : G) (x : BarChain G (r + 1)) :
    barBdry r (barAct γ x) = barAct γ (barBdry r x) := by
  refine x.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun h c ↦ ?_
  simp only [barAct_single, barBdry_single, map_sum]; rfl

/-- Augmentation `ε : BarChain G 0 →ₗ[ℝ] ℝ` (`\label{def:br-vcf-bar}`). -/
private def barAug {G : Type*} : BarChain G 0 →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun _ ↦ LinearMap.id

private theorem barAug_single {G : Type*} (h : Fin 1 → G) (c : ℝ) :
    barAug (Finsupp.single h c) = c := Finsupp.lsum_single ..

/-- Standard non-equivariant contracting homotopy `h_r : [x₀, …, x_r] ↦ [1, x₀, …, x_r]`
(`\label{def:br-vcf-bar}`). -/
private def barCone {G : Type*} [One G] (r : ℕ) : BarChain G r →ₗ[ℝ] BarChain G (r + 1) :=
  Finsupp.lmapDomain ℝ ℝ (fun h : Fin (r + 1) → G ↦ Fin.cons (1 : G) h)

private theorem barCone_single {G : Type*} [One G] {r : ℕ} (h : Fin (r + 1) → G) (c : ℝ) :
    barCone r (Finsupp.single h c) = Finsupp.single (Fin.cons 1 h) c := by
  rw [barCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem barBdry_barCone_zero {G : Type*} [One G] (x : BarChain G 0) :
    barBdry 0 (barCone 0 x) = x - Finsupp.single (fun _ ↦ (1 : G)) (barAug x) := by
  refine x.induction_linear (by simp) (fun a b ha hb ↦ by
    simp only [map_add, ha, hb, Finsupp.single_add]; abel) fun h c ↦ ?_
  rw [barCone_single, barBdry_single, barAug_single, Fin.sum_univ_two]
  have h0 : Fin.cons (1 : G) h ∘ (0 : Fin 2).succAbove = h := funext fun i ↦ by fin_cases i; rfl
  have h1 : Fin.cons (1 : G) h ∘ (1 : Fin 2).succAbove = fun _ ↦ (1 : G) :=
    funext fun i ↦ by fin_cases i; rfl
  rw [h0, h1]
  simp [sub_eq_add_neg, Finsupp.single_neg]

private theorem barBdry_barCone_succ {G : Type*} [One G] (r : ℕ) (x : BarChain G (r + 1)) :
    barBdry (r + 1) (barCone (r + 1) x) + barCone r (barBdry r x) = x := by
  refine x.induction_linear (by simp) (fun a b ha hb ↦ by
    simp only [map_add]
    calc (barBdry (r + 1) (barCone (r + 1) a) + barBdry (r + 1) (barCone (r + 1) b)) +
            (barCone r (barBdry r a) + barCone r (barBdry r b))
        = (barBdry (r + 1) (barCone (r + 1) a) + barCone r (barBdry r a)) +
            (barBdry (r + 1) (barCone (r + 1) b) + barCone r (barBdry r b)) := by abel
      _ = a + b := by rw [ha, hb]) fun h c ↦ ?_
  rw [barCone_single, barBdry_single, barBdry_single, map_sum, Fin.sum_univ_succ]
  have h0 : Fin.cons (1 : G) h ∘ (0 : Fin (r + 3)).succAbove = h := funext fun _ ↦ rfl
  rw [h0, Fin.val_zero, pow_zero, one_mul, add_assoc]
  suffices hcancel :
      (∑ j : Fin (r + 2), Finsupp.single (Fin.cons (1 : G) h ∘ j.succ.succAbove)
          ((-1 : ℝ) ^ ((j : ℕ) + 1) * c)) +
        ∑ j : Fin (r + 2), barCone r (Finsupp.single (h ∘ j.succAbove) ((-1 : ℝ) ^ (j : ℕ) * c)) =
      0 by
    simp only [Fin.val_succ]
    rw [hcancel, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [barCone_single]
  have hface : Fin.cons (1 : G) h ∘ j.succ.succAbove = Fin.cons (1 : G) (h ∘ j.succAbove) :=
    funext fun i ↦ Fin.cases rfl (fun k ↦ by
      simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]) i
  rw [hface, ← Finsupp.single_add]
  have h0c : (-1 : ℝ) ^ ((j : ℕ) + 1) * c + (-1 : ℝ) ^ (j : ℕ) * c = 0 := by rw [pow_succ]; ring
  rw [h0c, Finsupp.single_zero]

/-- Pairing of a homogeneous cochain `c` with a bar chain `x` (`\label{def:br-vcf-bar}`). -/
private def barPair {G : Type*} {r : ℕ} (c : (Fin (r + 1) → G) → ℝ) : BarChain G r →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun h ↦ LinearMap.smulRight LinearMap.id (c h)

private theorem barPair_single {G : Type*} {r : ℕ} (c : (Fin (r + 1) → G) → ℝ)
    (h : Fin (r + 1) → G) (w : ℝ) :
    barPair c (Finsupp.single h w) = w * c h := by
  simp [barPair, mul_comm]

private theorem barPair_zero {G : Type*} {r : ℕ} (x : BarChain G r) :
    barPair (0 : (Fin (r + 1) → G) → ℝ) x = 0 :=
  x.induction_linear (by simp) (fun _ _ ha hb ↦ by simp [ha, hb]) fun h w ↦ by
    rw [barPair_single]; simp

private lemma cechDiff_apply_eq {α : Type*} {r : ℕ} (a : (Fin (r + 1) → α) → ℝ)
    (S : Fin (r + 2) → α) :
    cechDiff a S = ∑ j : Fin (r + 2), (-1 : ℝ) ^ (j : ℕ) * a (S ∘ j.succAbove) :=
  rfl

private theorem barPair_barBdry {G : Type*} {r : ℕ} (c : (Fin (r + 1) → G) → ℝ)
    (x : BarChain G (r + 1)) :
    barPair c (barBdry r x) = barPair (cechDiff c) x := by
  refine x.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun h w ↦ ?_
  rw [barBdry_single, map_sum, barPair_single]
  simp only [barPair_single, cechDiff_apply_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem barPair_barAct {G : Type*} [Group G] {r : ℕ} {c : (Fin (r + 1) → G) → ℝ}
    (hc : ∀ (γ : G) (h : Fin (r + 1) → G), c (fun i ↦ γ * h i) = c h)
    (γ : G) (x : BarChain G r) :
    barPair c (barAct γ x) = barPair c x := by
  refine x.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun h w ↦ ?_
  rw [barAct_single, barPair_single, barPair_single, hc]

/-- Inductive `G`-equivariant chain homotopy `s_r` for any `G`-equivariant chain map
`T : BarChain G _ →ₗ[ℝ] BarChain G _` preserving augmentation (`\label{lem:br-vcf-barhom}`). -/
private def barEquivHomotopy {G : Type} [Group G]
    (T : ∀ r, BarChain G r →ₗ[ℝ] BarChain G r) :
    ∀ r : ℕ, BarChain G r →ₗ[ℝ] BarChain G (r + 1) :=
  Nat.rec (motive := fun r ↦ BarChain G r →ₗ[ℝ] BarChain G (r + 1))
    (Finsupp.lsum ℝ fun h : Fin 1 → G ↦
      LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        (barAct (h 0) (barCone 0 (T 0 (Finsupp.single (fun _ ↦ 1) 1) -
          Finsupp.single (fun _ ↦ 1) 1))))
    (fun r prev ↦ Finsupp.lsum ℝ fun h : Fin (r + 2) → G ↦
      let h0 : Fin (r + 2) → G := fun i ↦ (h 0)⁻¹ * h i
      LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        (barAct (h 0) (barCone (r + 1)
          (T (r + 1) (Finsupp.single h0 1) - Finsupp.single h0 1 -
            prev (barBdry r (Finsupp.single h0 1))))))

private theorem barEquivHomotopy_single_zero {G : Type} [Group G]
    (T : ∀ r, BarChain G r →ₗ[ℝ] BarChain G r) (h : Fin 1 → G) :
    barEquivHomotopy T 0 (Finsupp.single h 1) =
      barAct (h 0) (barCone 0 (T 0 (Finsupp.single (fun _ ↦ 1) 1) -
        Finsupp.single (fun _ ↦ 1) 1)) := by
  simp [barEquivHomotopy]

private theorem barEquivHomotopy_single_succ {G : Type} [Group G]
    (T : ∀ r, BarChain G r →ₗ[ℝ] BarChain G r) (r : ℕ) (h : Fin (r + 2) → G) :
    barEquivHomotopy T (r + 1) (Finsupp.single h 1) =
      barAct (h 0) (barCone (r + 1)
        (T (r + 1) (Finsupp.single (fun i ↦ (h 0)⁻¹ * h i) 1) -
          Finsupp.single (fun i ↦ (h 0)⁻¹ * h i) 1 -
          barEquivHomotopy T r (barBdry r (Finsupp.single (fun i ↦ (h 0)⁻¹ * h i) 1)))) := by
  simp [barEquivHomotopy]

private theorem barEquivHomotopy_barAct {G : Type} [Group G]
    (T : ∀ r, BarChain G r →ₗ[ℝ] BarChain G r) (r : ℕ) (γ : G) (x : BarChain G r) :
    barEquivHomotopy T r (barAct γ x) = barAct γ (barEquivHomotopy T r x) := by
  refine x.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun h c ↦ ?_
  have h1 : Finsupp.single h c = c • Finsupp.single h 1 := by simp
  rw [h1, map_smul, map_smul, map_smul, map_smul]; congr 1
  rw [barAct_single]
  rcases r with _ | r
  · rw [barEquivHomotopy_single_zero, barEquivHomotopy_single_zero, barAct_mul]
  · rw [barEquivHomotopy_single_succ, barEquivHomotopy_single_succ, barAct_mul]
    have heq : (fun i : Fin (r + 2) ↦ (γ * h 0)⁻¹ * (γ * h i)) = fun i ↦ (h 0)⁻¹ * h i :=
      funext fun i ↦ by group
    rw [heq]

private theorem barEquivHomotopy_spec {G : Type} [Group G]
    (T : ∀ r, BarChain G r →ₗ[ℝ] BarChain G r)
    (hT_act : ∀ r (γ : G) (x : BarChain G r), T r (barAct γ x) = barAct γ (T r x))
    (hT_comm : ∀ r (x : BarChain G (r + 1)), barBdry r (T (r + 1) x) = T r (barBdry r x))
    (hT_aug : ∀ x : BarChain G 0, barAug (T 0 x) = barAug x) :
    (∀ x : BarChain G 0, barBdry 0 (barEquivHomotopy T 0 x) = T 0 x - x) ∧
    (∀ r (x : BarChain G (r + 1)),
      barBdry (r + 1) (barEquivHomotopy T (r + 1) x) +
        barEquivHomotopy T r (barBdry r x) = T (r + 1) x - x) := by
  have h0 : ∀ x : BarChain G 0, barBdry 0 (barEquivHomotopy T 0 x) = T 0 x - x := fun x ↦ by
    refine x.induction_linear (by simp) (fun a b ha hb ↦ by
      simp only [map_add, ha, hb]; abel) fun h c ↦ ?_
    have hc : Finsupp.single h c = c • Finsupp.single h 1 := by simp
    rw [hc, map_smul, map_smul, map_smul, ← smul_sub]; congr 1
    rw [barEquivHomotopy_single_zero, barBdry_barAct, barBdry_barCone_zero,
      map_sub barAug, hT_aug, sub_self, Finsupp.single_zero, sub_zero, map_sub, ← hT_act,
      barAct_single]
    have heq : (fun _ : Fin 1 ↦ h 0 * (1 : G)) = h := funext fun i ↦ by fin_cases i; simp
    rw [heq]
  refine ⟨h0, fun r ↦ ?_⟩
  induction r with
  | zero =>
      intro x
      refine x.induction_linear (by simp) (fun a b ha hb ↦ by
        simp only [map_add]
        calc (barBdry 1 (barEquivHomotopy T 1 a) + barBdry 1 (barEquivHomotopy T 1 b)) +
                (barEquivHomotopy T 0 (barBdry 0 a) + barEquivHomotopy T 0 (barBdry 0 b))
            = (barBdry 1 (barEquivHomotopy T 1 a) + barEquivHomotopy T 0 (barBdry 0 a)) +
                (barBdry 1 (barEquivHomotopy T 1 b) + barEquivHomotopy T 0 (barBdry 0 b)) := by abel
          _ = (T 1 a - a) + (T 1 b - b) := by rw [ha, hb]
          _ = T 1 a + T 1 b - (a + b) := by abel) fun h c ↦ ?_
      have hc : Finsupp.single h c = c • Finsupp.single h 1 := by simp
      rw [hc, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]; congr 1
      let h' : Fin 2 → G := fun i ↦ (h 0)⁻¹ * h i
      have hh : (fun i ↦ h 0 * h' i) = h := funext fun i ↦ by simp [h']
      have hact_s : barAct (h 0) (Finsupp.single h' 1) = Finsupp.single h 1 := by
        rw [barAct_single, hh]
      rw [barEquivHomotopy_single_succ, barBdry_barAct]
      set y := T 1 (Finsupp.single h' 1) - Finsupp.single h' 1 -
        barEquivHomotopy T 0 (barBdry 0 (Finsupp.single h' 1))
      have hy0 : barBdry 0 y = 0 := by
        dsimp only [y]
        rw [map_sub, map_sub, hT_comm 0, h0]
        abel
      have hbc := barBdry_barCone_succ 0 y
      rw [hy0, map_zero, add_zero] at hbc
      rw [hbc, ← hact_s, barBdry_barAct, barEquivHomotopy_barAct, ← map_add]
      dsimp only [y]
      rw [sub_add_cancel, map_sub, ← hT_act]
  | succ r ih =>
      intro x
      refine x.induction_linear (by simp) (fun a b ha hb ↦ by
        simp only [map_add]
        calc (barBdry (r + 2) (barEquivHomotopy T (r + 2) a) +
                barBdry (r + 2) (barEquivHomotopy T (r + 2) b)) +
              (barEquivHomotopy T (r + 1) (barBdry (r + 1) a) +
                barEquivHomotopy T (r + 1) (barBdry (r + 1) b))
            = (barBdry (r + 2) (barEquivHomotopy T (r + 2) a) +
                barEquivHomotopy T (r + 1) (barBdry (r + 1) a)) +
              (barBdry (r + 2) (barEquivHomotopy T (r + 2) b) +
                barEquivHomotopy T (r + 1) (barBdry (r + 1) b)) := by abel
          _ = (T (r + 2) a - a) + (T (r + 2) b - b) := by rw [ha, hb]
          _ = T (r + 2) a + T (r + 2) b - (a + b) := by abel) fun h c ↦ ?_
      have hc : Finsupp.single h c = c • Finsupp.single h 1 := by simp
      rw [hc, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]; congr 1
      let h' : Fin (r + 3) → G := fun i ↦ (h 0)⁻¹ * h i
      have hh : (fun i ↦ h 0 * h' i) = h := funext fun i ↦ by simp [h']
      have hact_s : barAct (h 0) (Finsupp.single h' 1) = Finsupp.single h 1 := by
        rw [barAct_single, hh]
      rw [barEquivHomotopy_single_succ, barBdry_barAct]
      set y := T (r + 2) (Finsupp.single h' 1) - Finsupp.single h' 1 -
        barEquivHomotopy T (r + 1) (barBdry (r + 1) (Finsupp.single h' 1))
      have hbb : barBdry r (barBdry (r + 1) (Finsupp.single h' 1)) = 0 := by
        classical
        ext u
        have hpair : ∀ c : (Fin (r + 1) → G) → ℝ,
            barPair c (barBdry r (barBdry (r + 1) (Finsupp.single h' 1))) = 0 := fun c ↦ by
          rw [barPair_barBdry, barPair_barBdry, barPair_single, one_mul]
          have hcomp : cechDiff (cechDiff c) h' = 0 := by
            simp only [cechDiff_apply_eq, Finset.mul_sum, Function.comp_assoc]
            have hsign : ∀ (i : Fin (r + 3)) (j : Fin (r + 2)),
                (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (j : ℕ) * c (h' ∘ i.succAbove ∘ j.succAbove)) =
                  (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * c (h' ∘ i.succAbove ∘ j.succAbove) := by
              intro i j; rw [pow_add]; ring
            simp_rw [hsign]
            have hsplit : ∑ i : Fin (r + 3), ∑ j : Fin (r + 2),
                  (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * c (h' ∘ i.succAbove ∘ j.succAbove) =
                (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 3) × Fin (r + 2) ↦ (p.1 : ℕ) ≤ p.2),
                  (-1 : ℝ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * c (h' ∘ p.1.succAbove ∘ p.2.succAbove)) +
                (∑ p ∈ Finset.univ.filter (fun p : Fin (r + 3) × Fin (r + 2) ↦ (p.2 : ℕ) < p.1),
                  (-1 : ℝ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * c (h' ∘ p.1.succAbove ∘ p.2.succAbove)) := by
              rw [← Finset.sum_product']
              refine (Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun p : Fin (r + 3) × Fin (r + 2) ↦ (p.1 : ℕ) ≤ p.2) _).symm.trans ?_
              congr 1; exact Finset.sum_congr (by ext p; simp) fun _ _ ↦ rfl
            rw [hsplit]
            have hneg : ∑ p ∈ Finset.univ.filter
                  (fun p : Fin (r + 3) × Fin (r + 2) ↦ (p.1 : ℕ) ≤ p.2),
                  (-1 : ℝ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * c (h' ∘ p.1.succAbove ∘ p.2.succAbove) =
                - ∑ p ∈ Finset.univ.filter
                  (fun p : Fin (r + 3) × Fin (r + 2) ↦ (p.2 : ℕ) < p.1),
                  (-1 : ℝ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * c (h' ∘ p.1.succAbove ∘ p.2.succAbove) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_bij (fun p hp ↦ (p.2.succ, p.1.castPred (show p.1 ≠ Fin.last (r + 2)
                  from fun h0 ↦ by
                    have hle := (Finset.mem_filter.mp hp).2
                    have h1 := congrArg Fin.val h0
                    simp only [Fin.val_last] at h1; omega)))
                (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hle := (Finset.mem_filter.mp hp).2
                  change (p.1 : ℕ) < (p.2 : ℕ) + 1; omega⟩)
                (fun p₁ _ p₂ _ heq ↦ by
                  have h2 : p₁.2 = p₂.2 := Fin.succ_injective _ (congrArg Prod.fst heq)
                  have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := congrArg (fun q ↦ (q.2 : ℕ)) heq
                  exact Prod.ext (Fin.ext h1) h2)
                (fun q hq ↦ by
                  have hlt := (Finset.mem_filter.mp hq).2
                  have hq1_ne : q.1 ≠ 0 := fun h0 ↦ by simp [h0] at hlt
                  refine ⟨(q.2.castSucc, q.1.pred hq1_ne),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      simp only [Fin.val_castSucc, Fin.val_pred]; omega⟩,
                    Prod.ext (Fin.succ_pred _ hq1_ne) (Fin.ext rfl)⟩)
                fun p hp ↦ by
                  have hle := (Finset.mem_filter.mp hp).2
                  have hne : p.1 ≠ Fin.last (r + 2) := fun h0 ↦ by
                    have h1 := congrArg Fin.val h0; simp only [Fin.val_last] at h1; omega
                  have hval : ∀ {n : ℕ} (i : Fin (n + 1)) (j : Fin n),
                      (i.succAbove j : ℕ) = if (j : ℕ) < (i : ℕ) then (j : ℕ) else (j : ℕ) + 1 :=
                    fun i j ↦ by
                      by_cases h : j.castSucc < i
                      · rw [Fin.succAbove_of_castSucc_lt _ _ h,
                          ite_eq_left (by simpa [Fin.lt_def] using h)]; rfl
                      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h),
                          ite_eq_right (by simpa [Fin.lt_def] using h)]; rfl
                  have hcomp_s : p.1.succAbove ∘ p.2.succAbove =
                      p.2.succ.succAbove ∘ (p.1.castPred hne).succAbove := by
                    funext k; apply Fin.ext
                    simp only [Function.comp_apply, hval, Fin.val_succ]
                    change (if (if (k : ℕ) < (p.2 : ℕ) then (k : ℕ) else (k : ℕ) + 1) < (p.1 : ℕ)
                        then (if (k : ℕ) < (p.2 : ℕ) then (k : ℕ) else (k : ℕ) + 1)
                        else (if (k : ℕ) < (p.2 : ℕ) then (k : ℕ) else (k : ℕ) + 1) + 1) =
                      (if (if (k : ℕ) < (p.1 : ℕ) then (k : ℕ) else (k : ℕ) + 1) < (p.2 : ℕ) + 1
                        then (if (k : ℕ) < (p.1 : ℕ) then (k : ℕ) else (k : ℕ) + 1)
                        else (if (k : ℕ) < (p.1 : ℕ) then (k : ℕ) else (k : ℕ) + 1) + 1)
                    split_ifs <;> omega
                  rw [hcomp_s]
                  change (-1 : ℝ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) * _ =
                    -((-1 : ℝ) ^ (((p.2 : ℕ) + 1) + (p.1 : ℕ)) * _)
                  have hexp : (p.2 : ℕ) + 1 + (p.1 : ℕ) = ((p.1 : ℕ) + (p.2 : ℕ)) + 1 := by omega
                  rw [hexp, pow_succ]; ring
            rw [hneg, neg_add_cancel]
          exact hcomp
        have h1 := hpair (fun v ↦ if v = u then 1 else 0)
        rw [barPair, Finsupp.lsum_apply, Finsupp.sum] at h1
        have hsum : (barBdry r (barBdry (r + 1) (Finsupp.single h' 1))).support.sum
            (fun a ↦ (barBdry r (barBdry (r + 1) (Finsupp.single h' 1))) a *
              if a = u then (1 : ℝ) else 0) =
            (barBdry r (barBdry (r + 1) (Finsupp.single h' 1))) u := by
          by_cases hu : u ∈ (barBdry r (barBdry (r + 1) (Finsupp.single h' 1))).support
          · rw [Finset.sum_eq_single u]
            · simp
            · intro a _ ha; simp [ha]
            · intro h; exact absurd hu h
          · rw [Finsupp.notMem_support_iff.mp hu]
            exact Finset.sum_eq_zero fun a ha ↦ by
              have hne : a ≠ u := fun h ↦ hu (h ▸ ha)
              simp [hne]
        simpa [hsum] using h1
      have hy0 : barBdry (r + 1) y = 0 := by
        dsimp only [y]
        rw [map_sub, map_sub, hT_comm (r + 1)]
        have hih := ih (barBdry (r + 1) (Finsupp.single h' 1))
        rw [hbb, map_zero, add_zero] at hih
        rw [hih]; abel
      have hbc := barBdry_barCone_succ (r + 1) y
      rw [hy0, map_zero, add_zero] at hbc
      rw [hbc, ← hact_s, barBdry_barAct, barEquivHomotopy_barAct, ← map_add]
      dsimp only [y]
      rw [sub_add_cancel, map_sub, ← hT_act]

/-- Compact simplex image in `ArchPosCone F₀ N` intersects only finitely many Voronoï cover sets
(`\label{lem:br-vcf-simplexfin}`). -/
private theorem simplex_finite_voronoiFaces (hN : 1 ≤ N) {r : ℕ}
    (P : Fin (r + 1) → ArchPosCone F₀ N) :
    ∃ F : Finset (VoronoiFace F₀ N),
      ∀ x : fullSimplex r, ∀ S : VoronoiFace F₀ N, S ∉ F →
        voronoiPoUCone F₀ hN S ((coneSimplex P).toContinuousMap x).1 = 0 ∧
        poUDerivAmb hN S ((coneSimplex P).toContinuousMap x).1 = 0 := by
  classical
  have : CompactSpace (fullSimplex r) := isCompact_iff_compactSpace.mp (isCompact_fullSimplex r)
  let K : Set (ArchPosCone F₀ N) := Set.range (coneSimplex P).toContinuousMap
  have hK_comp : IsCompact K := isCompact_range (coneSimplex P).toContinuousMap.continuous
  choose V F hV_open hPV _ hvan _ _ using fun Q : ArchPosCone F₀ N ↦
    voronoiCover_locallyFinite_cone hN Q
  let U : ArchPosCone F₀ N → Set (ArchPosCone F₀ N) := fun Q ↦ Subtype.val ⁻¹' V Q
  have hcov : K ⊆ ⋃ Q : ArchPosCone F₀ N, U Q := fun Q _ ↦ Set.mem_iUnion.mpr ⟨Q, hPV Q⟩
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover U
    (fun Q ↦ (hV_open Q).preimage continuous_subtype_val) hcov
  refine ⟨t.biUnion F, fun x S hS ↦ ?_⟩
  have hxK : (coneSimplex P).toContinuousMap x ∈ ⋃ Q ∈ t, U Q := ht ⟨x, rfl⟩
  obtain ⟨Q, hQt, hxU⟩ := Set.mem_iUnion₂.mp hxK
  have hnotF : S ∉ F Q := fun h ↦ hS (Finset.mem_biUnion.mpr ⟨Q, hQt, h⟩)
  exact ⟨(hvan Q _ hxU S hnotF).1, (hvan Q _ hxU S hnotF).2.1⟩

/-- Integration weight of a single Voronoï face tuple `S` over the affine simplex spanned by
`g : Fin (r + 1) → congElem F₀ N` (`\label{def:br-vcf-bar}`). -/
private def simplexFaceWeight (hN : 1 ≤ N) {r : ℕ}
    (g : Fin (r + 1) → congElem F₀ N) (S : Fin (r + 1) → VoronoiFace F₀ N) : ℝ :=
  (coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
    (archConeBasepoint F₀ N))).integral
    (fun Q ↦ voronoiPoUCone F₀ hN (S 0) Q.1 •
      wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q)

private theorem simplexFaceWeight_smul (hN : 1 ≤ N) {r : ℕ} (γ : congElem F₀ N)
    (g : Fin (r + 1) → congElem F₀ N) (S : Fin (r + 1) → VoronoiFace F₀ N) :
    simplexFaceWeight hN (fun i ↦ γ * g i) (fun i ↦ congProdIncl F₀ N γ • S i) =
      simplexFaceWeight hN g S := by
  unfold simplexFaceWeight
  let Gact := archConeAct (archEmbed F₀ N γ.1.1)
  have hsim : coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (γ * g i).1.1)
        (archConeBasepoint F₀ N)) =
      (smoothSingularSubcomplexMap Gact (contMDiff_archConeAct _)).app (op ⦋r⦌)
        (coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
          (archConeBasepoint F₀ N))) := by
    rw [map_archConeAct_coneSimplex]
    congr 1; funext i
    change archConeAct (archEmbed F₀ N (γ.1.1 * (g i).1.1)) _ = _
    rw [map_mul, archConeAct_mul]
  rw [hsim, SmoothSimplex.integral_smoothSingularSubcomplexMap_app]
  congr 1
  ext Q v
  let v0 : Fin r → ArchHermSpace F₀ N := v
  rw [TauCeti.mpullback_apply]
  have hmf : ∀ (X : ArchPosCone F₀ N) (u : ArchHermSpace F₀ N),
      mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) Gact X u =
        archHermAct (archEmbed F₀ N γ.1.1) u := fun X u ↦
    mfderiv_openSubmanifold_apply (f := Gact) (fun _ ↦ rfl) (archHermAct _).hasFDerivAt u
  let w : Fin r → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) (Gact Q) :=
    fun j ↦ archHermAct (archEmbed F₀ N γ.1.1) (v0 j)
  have harg : (fun j : Fin r ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) Gact Q
      (v j)) = w := funext fun j ↦ hmf Q (v0 j)
  rw [harg]
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, smul_eq_mul, wedgeOneForms_apply, wedgeOneForms_apply]
  simp_rw [poUDeriv_eq_amb]
  change voronoiPoUCone F₀ hN (congProdIncl F₀ N γ • S 0) (Gact Q).1 *
      wedgeOneAlt r (fun i ↦ poUDerivAmb hN (congProdIncl F₀ N γ • S i.succ) (Gact Q).1)
        (fun j ↦ archHermAct (archEmbed F₀ N γ.1.1) (v0 j)) =
    voronoiPoUCone F₀ hN (S 0) Q.1 *
      wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) Q.1) v0
  rw [show (Gact Q).1 = archHermAct (archEmbed F₀ N γ.1.1) Q.1 from rfl,
    voronoiPoUCone_archEmbed hN γ (S 0) Q.1]
  congr 1
  have hw := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ ↦ α v0)
    (wedgeOneAlt_compCLM (archHermAct (archEmbed F₀ N γ.1.1))
      (fun i ↦ poUDerivAmb hN (congProdIncl F₀ N γ • S i.succ)
        (archHermAct (archEmbed F₀ N γ.1.1) Q.1)))
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hw
  change (wedgeOneAlt r fun i ↦ poUDerivAmb hN (congProdIncl F₀ N γ • S i.succ)
      (archHermAct (archEmbed F₀ N γ.1.1) Q.1))
    (⇑(archHermAct (archEmbed F₀ N γ.1.1)) ∘ v0) = _
  rw [hw]
  congr 2; funext i
  have hp := congrArg (fun η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 1 ↦ η Q)
    (mpullback_poUDeriv hN γ (S i.succ))
  ext u
  let u' : Fin 1 → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) Q := u
  have hpu := congrArg (fun α : TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) Q [⋀^Fin 1]→L[ℝ] ℝ ↦ α u') hp
  rw [TauCeti.mpullback_apply] at hpu
  have huarg : (fun j : Fin 1 ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) Gact Q
      (u' j)) = fun j ↦ archHermAct (archEmbed F₀ N γ.1.1) (u j) := funext fun j ↦ hmf Q (u j)
  rw [huarg] at hpu
  rw [poUDeriv_eq_amb, poUDeriv_eq_amb] at hpu
  exact hpu

private theorem integral_cechForm_eq_sum (hN : 1 ≤ N) {r : ℕ}
    (a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ) (g : Fin (r + 1) → congElem F₀ N)
    {F : Finset (VoronoiFace F₀ N)}
    (hF : ∀ x : fullSimplex r, ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S
        ((coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
          (archConeBasepoint F₀ N))).toContinuousMap x).1 = 0 ∧
      poUDerivAmb hN S
        ((coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
          (archConeBasepoint F₀ N))).toContinuousMap x).1 = 0) :
    (coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
        (archConeBasepoint F₀ N))).integral (cechForm hN a) =
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (r + 1) ↦ F),
        a S * simplexFaceWeight hN g S := by
  let σ := coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1) (archConeBasepoint F₀ N))
  let finF : Finset (Fin (r + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let term (S : Fin (r + 1) → VoronoiFace F₀ N) :
      RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r :=
    fun Q ↦ (a S * voronoiPoUCone F₀ hN (S 0) Q.1) •
      wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q
  have hcongr : ∀ x : fullSimplex r,
      cechForm hN a (σ.toContinuousMap x) = (∑ S ∈ finF, term S) (σ.toContinuousMap x) := by
    intro x
    ext v
    let v0 : Fin r → ArchHermSpace F₀ N := v
    change cechFormAmb hN a (σ.toContinuousMap x).1 v0 =
      (∑ S ∈ finF, term S) (σ.toContinuousMap x) v
    rw [cechFormAmb_eq_finset_sum hN a (hF x), ContinuousAlternatingMap.sum_apply,
      Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    change ((a S * voronoiPoUCone F₀ hN (S 0) (σ.toContinuousMap x).1) •
        wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) (σ.toContinuousMap x).1)) v0 =
      ((a S * voronoiPoUCone F₀ hN (S 0) (σ.toContinuousMap x).1) •
        wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) (σ.toContinuousMap x)) v
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      wedgeOneForms_apply]
    simp_rw [poUDeriv_eq_amb]
    rfl
  have hint_eq : σ.integral (cechForm hN a) = σ.integral (∑ S ∈ finF, term S) := by
    rw [SmoothSimplex.integral_def, SmoothSimplex.integral_def]
    refine setIntegral_congr_fun (isClosed_fullSimplex r).measurableSet fun x hx ↦ ?_
    let e : Fin r → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) x :=
      fun i ↦ EuclideanSpace.single i 1
    change mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, ArchHermSpace F₀ N) σ.extension
        (fullSimplex r) (cechForm hN a) x e =
      mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, ArchHermSpace F₀ N) σ.extension
        (fullSimplex r) (∑ S ∈ finF, term S) x e
    rw [mpullbackWithin_apply, mpullbackWithin_apply, σ.extension_coe ⟨x, hx⟩, hcongr ⟨x, hx⟩]
  have hterm_cont : ∀ S ∈ finF, IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 0 (term S) := fun S _ ↦
    ((isSmoothForm_opens_iff
      (ω₀ := fun x ↦ (a S * voronoiPoUCone F₀ hN (S 0) x) •
        wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) x))
      (fun Q ↦ by ext v; simp [term, wedgeOneForms_apply, poUDeriv_eq_amb]; rfl)).mpr
      ((contDiffOn_const.mul ((voronoiPoUCone_contDiffOn hN (S 0)).of_le (by norm_num))).smul
        (contDiffOn_wedgeOneAlt fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ)))).of_le bot_le
  rw [hint_eq, SmoothSimplex.integral_sum σ finF term hterm_cont]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsm : term S = a S • (fun Q ↦ voronoiPoUCone F₀ hN (S 0) Q.1 •
      wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q) := by
    funext Q; simp [term, mul_smul]
  rw [hsm, SmoothSimplex.integral_smul]; rfl

/-- Bar chain map `T_r : BarChain (congElem F₀ N) r →ₗ[ℝ] BarChain (congElem F₀ N) r` dual to
`c ↦ (g ↦ ∫_{Δ(g)} Φ(π^* c))` (`\label{def:br-vcf-bar}`). -/
private def cechBarMap (hN : 1 ≤ N) (r : ℕ) :
    BarChain (congElem F₀ N) r →ₗ[ℝ] BarChain (congElem F₀ N) r :=
  Finsupp.lsum ℝ fun g ↦
    let F := (simplex_finite_voronoiFaces hN (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
      (archConeBasepoint F₀ N))).choose
    LinearMap.smulRight LinearMap.id
      (∑ S ∈ (Fintype.piFinset fun _ : Fin (r + 1) ↦ F),
        Finsupp.single (fun i ↦ faceOrbitProj (S i)) (simplexFaceWeight hN g S))

private lemma cechPullback_apply_eq {r : ℕ} (c : (Fin (r + 1) → congElem F₀ N) → ℝ)
    (S : Fin (r + 1) → VoronoiFace F₀ N) :
    cechPullback (F₀ := F₀) (N := N) c S = c (fun i ↦ faceOrbitProj (S i)) :=
  rfl

private theorem barPair_cechBarMap (hN : 1 ≤ N) {r : ℕ}
    (c : (Fin (r + 1) → congElem F₀ N) → ℝ) (g : Fin (r + 1) → congElem F₀ N) :
    barPair c (cechBarMap hN r (Finsupp.single g 1)) =
      (coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
        (archConeBasepoint F₀ N))).integral (cechForm hN (cechPullback c)) := by
  let hF := (simplex_finite_voronoiFaces hN (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
    (archConeBasepoint F₀ N))).choose_spec
  rw [integral_cechForm_eq_sum hN (cechPullback c) g hF]
  unfold cechBarMap
  simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
    map_sum, barPair_single, cechPullback_apply_eq]
  refine Finset.sum_congr rfl fun S _ ↦ mul_comm _ _

/-- **Bar-Resolution Cohomology Equivalence (Surjectivity Direction)**: for every inhomogeneous
`q`-cocycle `α` on `congElem F₀ N`, the Čech–de Rham form `cechForm hN (cechPullback (toHomog α))`
is `C^1`, `congElem F₀ N`-invariant, closed, and its simplex integration cochain represents the
exact same cohomology class as `α` in `H^q(congElem F₀ N; ℝ)` (`\label{thm:br-vcf-surj}`). -/
theorem cechForm_cohom_eq (hN : 1 ≤ N) {q : ℕ}
    (α : (Fin q → congElem F₀ N) → ℝ)
    (hα : inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) q α = 0) :
    let ω := cechForm (F₀ := F₀) (N := N) hN (cechPullback (toHomog α))
    IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 ω ∧
    (∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) ω = ω) ∧
    mextDeriv ω = 0 ∧
    ∃ hω : inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) q
        (cochainOfRoughFormCong ω) = 0,
      (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) q).hom
          (groupCohomology.cocyclesMk (cochainOfRoughFormCong ω) hω) =
        (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) q).hom
          (groupCohomology.cocyclesMk α hα) := by
  intro ω
  classical
  have hsm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 ω := isSmoothForm_cechForm hN _
  have hinv : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) ω = ω :=
    mpullback_cechForm hN fun γ S ↦ by
      rw [cechPullback_apply_eq, cechPullback_apply_eq]
      simp_rw [faceOrbitProj_smul hN]
      exact toHomog_inv α γ (fun i ↦ faceOrbitProj (S i))
  have hcl : mextDeriv ω = 0 := by
    rw [mextDeriv_cechForm, cechDiff_cechPullback, ← toHomog_d, hα]
    ext P v
    have hzero :
        cechFormAmb hN (cechPullback (toHomog (0 : (Fin (q + 1) → congElem F₀ N) → ℝ))) P.1 =
          0 := by
      change ∑' S : Fin (q + 2) → VoronoiFace F₀ N,
        ((0 : ℝ) * voronoiPoUCone F₀ hN (S 0) P.1) •
          wedgeOneAlt (q + 1) (fun i ↦ poUDerivAmb hN (S i.succ) P.1) = 0
      simp only [zero_mul, zero_smul, tsum_zero]
    change cechFormAmb hN (cechPullback (toHomog (0 : (Fin (q + 1) → congElem F₀ N) → ℝ))) P.1 v = 0
    rw [hzero]; rfl
  have hω_coc : inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) q
      (cochainOfRoughFormCong ω) = 0 := by
    rw [← cochainOfRoughForm_cong_mextDeriv hsm hinv, hcl]
    funext g; exact SmoothSimplex.integral_zero _
  refine ⟨hsm, hinv, hcl, hω_coc, ?_⟩
  have hT_act : ∀ r (γ : congElem F₀ N) (x : BarChain (congElem F₀ N) r),
      cechBarMap hN r (barAct γ x) = barAct γ (cechBarMap hN r x) := fun r γ x ↦ by
    refine x.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun g c ↦ ?_
    have hc : Finsupp.single g c = c • Finsupp.single g 1 := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul]; congr 1
    ext u
    have hpair : ∀ (φ : (Fin (r + 1) → congElem F₀ N) → ℝ),
        barPair φ (cechBarMap hN r (barAct γ (Finsupp.single g 1))) =
          barPair φ (barAct γ (cechBarMap hN r (Finsupp.single g 1))) := fun φ ↦ by
      rw [barAct_single, barPair_cechBarMap]
      let φ' : (Fin (r + 1) → congElem F₀ N) → ℝ := fun h ↦ φ (fun i ↦ γ * h i)
      have hR : barPair φ (barAct γ (cechBarMap hN r (Finsupp.single g 1))) =
          barPair φ' (cechBarMap hN r (Finsupp.single g 1)) := by
        have hgen : ∀ y : BarChain (congElem F₀ N) r, barPair φ (barAct γ y) = barPair φ' y :=
          fun y ↦ y.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun h w ↦ by
            rw [barAct_single, barPair_single, barPair_single]
        exact hgen _
      rw [hR, barPair_cechBarMap]
      let hFg := (simplex_finite_voronoiFaces hN (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
        (archConeBasepoint F₀ N))).choose_spec
      let Fg := (simplex_finite_voronoiFaces hN (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
        (archConeBasepoint F₀ N))).choose
      let Fγg := (simplex_finite_voronoiFaces hN (fun i ↦ archConeAct (archEmbed F₀ N (γ * g i).1.1)
        (archConeBasepoint F₀ N))).choose
      let hFγg := (simplex_finite_voronoiFaces hN
        (fun i ↦ archConeAct (archEmbed F₀ N (γ * g i).1.1)
          (archConeBasepoint F₀ N))).choose_spec
      let Ftot := Fg ∪ Fγg.image (fun S ↦ (congProdIncl F₀ N γ)⁻¹ • S)
      have hFtot_g : ∀ x : fullSimplex r, ∀ S ∉ Ftot,
          voronoiPoUCone F₀ hN S ((coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
            (archConeBasepoint F₀ N))).toContinuousMap x).1 = 0 ∧
          poUDerivAmb hN S ((coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (g i).1.1)
            (archConeBasepoint F₀ N))).toContinuousMap x).1 = 0 := fun x S hS ↦
        hFg x S fun h ↦ hS (Finset.mem_union_left _ h)
      have hFtot_γg : ∀ x : fullSimplex r, ∀ S ∉ Ftot.image (congProdIncl F₀ N γ • ·),
          voronoiPoUCone F₀ hN S ((coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (γ * g i).1.1)
            (archConeBasepoint F₀ N))).toContinuousMap x).1 = 0 ∧
          poUDerivAmb hN S ((coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (γ * g i).1.1)
            (archConeBasepoint F₀ N))).toContinuousMap x).1 = 0 := fun x S hS ↦
        hFγg x S fun h ↦ hS <| Finset.mem_image.mpr
          ⟨(congProdIncl F₀ N γ)⁻¹ • S, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h),
            smul_inv_smul _ S⟩
      rw [integral_cechForm_eq_sum hN (cechPullback φ) (fun i ↦ γ * g i) hFtot_γg,
        integral_cechForm_eq_sum hN (cechPullback φ') g hFtot_g]
      let e : (Fin (r + 1) → VoronoiFace F₀ N) ≃ (Fin (r + 1) → VoronoiFace F₀ N) :=
        Equiv.piCongrRight fun _ ↦ MulAction.toPerm (congProdIncl F₀ N γ)
      refine Finset.sum_bij (fun S _ ↦ e.symm S)
        (fun S hS ↦ by
          rw [Fintype.mem_piFinset] at hS ⊢; intro i
          obtain ⟨T, hT, hTS⟩ := Finset.mem_image.mp (hS i)
          simpa [e, ← hTS] using hT)
        (fun S₁ _ S₂ _ h ↦ e.symm.injective h)
        (fun T hT ↦ ⟨e T, by
          rw [Fintype.mem_piFinset] at hT ⊢; intro i
          exact Finset.mem_image_of_mem _ (hT i), e.symm_apply_apply T⟩)
        fun S _ ↦ by
          let T := e.symm S
          have hST : S = fun i ↦ congProdIncl F₀ N γ • T i := (e.apply_symm_apply S).symm
          change cechPullback φ S * simplexFaceWeight hN (fun i ↦ γ * g i) S =
            cechPullback φ' T * simplexFaceWeight hN g T
          rw [hST, simplexFaceWeight_smul hN γ g T]
          rw [cechPullback_apply_eq, cechPullback_apply_eq]
          dsimp only [φ']
          simp_rw [faceOrbitProj_smul hN]
    have h1 := hpair (fun v ↦ if v = u then 1 else 0)
    have heval : ∀ y : BarChain (congElem F₀ N) r,
        barPair (fun v ↦ if v = u then 1 else 0) y = y u := fun y ↦ by
      rw [barPair, Finsupp.lsum_apply, Finsupp.sum]
      by_cases hu : u ∈ y.support
      · rw [Finset.sum_eq_single u]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd hu h
      · rw [Finsupp.notMem_support_iff.mp hu]
        exact Finset.sum_eq_zero fun a ha ↦ by
          have hne : a ≠ u := fun h ↦ hu (h ▸ ha); simp [hne]
    rwa [heval, heval] at h1
  have hT_comm : ∀ r (x : BarChain (congElem F₀ N) (r + 1)),
      barBdry r (cechBarMap hN (r + 1) x) = cechBarMap hN r (barBdry r x) := fun r x ↦ by
    refine x.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun g c ↦ ?_
    have hc : Finsupp.single g c = c • Finsupp.single g 1 := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul]; congr 1
    ext u
    have hpair : ∀ (φ : (Fin (r + 1) → congElem F₀ N) → ℝ),
        barPair φ (barBdry r (cechBarMap hN (r + 1) (Finsupp.single g 1))) =
          barPair φ (cechBarMap hN r (barBdry r (Finsupp.single g 1))) := fun φ ↦ by
      rw [barPair_barBdry, barPair_cechBarMap, barBdry_single, map_sum, map_sum,
        ← cechDiff_cechPullback, ← mextDeriv_cechForm hN (cechPullback φ),
        SmoothSimplex.integral_mextDeriv _ (isSmoothForm_cechForm hN _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [delta_coneSimplex]
      have hsm : Finsupp.single (g ∘ j.succAbove) (((-1 : ℝ) ^ (j : ℕ)) * 1) =
          ((-1 : ℝ) ^ (j : ℕ)) • Finsupp.single (g ∘ j.succAbove) 1 := by simp
      rw [hsm, map_smul, map_smul, barPair_cechBarMap]
      rfl
    have h1 := hpair (fun v ↦ if v = u then 1 else 0)
    have heval : ∀ y : BarChain (congElem F₀ N) r,
        barPair (fun v ↦ if v = u then 1 else 0) y = y u := fun y ↦ by
      rw [barPair, Finsupp.lsum_apply, Finsupp.sum]
      by_cases hu : u ∈ y.support
      · rw [Finset.sum_eq_single u]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd hu h
      · rw [Finsupp.notMem_support_iff.mp hu]
        exact Finset.sum_eq_zero fun a ha ↦ by
          have hne : a ≠ u := fun h ↦ hu (h ▸ ha); simp [hne]
    rwa [heval, heval] at h1
  have hT_aug : ∀ x : BarChain (congElem F₀ N) 0,
      barAug (cechBarMap hN 0 x) = barAug x := fun x ↦ by
    refine x.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun g c ↦ ?_
    have hc : Finsupp.single g c = c • Finsupp.single g 1 := by simp
    rw [hc, map_smul, map_smul, map_smul]; congr 1
    have h1 : barAug (cechBarMap hN 0 (Finsupp.single g 1)) =
        barPair (fun _ ↦ (1 : ℝ)) (cechBarMap hN 0 (Finsupp.single g 1)) := by
      have hgen : ∀ y : BarChain (congElem F₀ N) 0, barAug y = barPair (fun _ ↦ 1) y := fun y ↦
        y.induction_linear (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun h w ↦ by
          rw [barAug_single, barPair_single, mul_one]
      exact hgen _
    rw [h1, barPair_cechBarMap, barAug_single]
    have hconst : cechForm hN (cechPullback (fun _ : Fin 1 → congElem F₀ N ↦ (1 : ℝ))) =
        RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N) (fun _ : ArchPosCone F₀ N ↦ (1 : ℝ)) := by
      ext Q v
      obtain ⟨V, F, _, hQV, _, hvan, hsum1, _⟩ := voronoiCover_locallyFinite_cone hN Q
      let v0 : Fin 0 → ArchHermSpace F₀ N := v
      change cechFormAmb hN (cechPullback (fun _ : Fin 1 → congElem F₀ N ↦ (1 : ℝ))) Q.1 v0 =
        (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N) (fun _ : ArchPosCone F₀ N ↦ (1 : ℝ)) Q) v
      rw [RoughForm.ofFunction_apply,
        cechFormAmb_eq_finset_sum hN _ fun S hS ↦ ⟨(hvan _ hQV S hS).1, (hvan _ hQV S hS).2.1⟩,
        ContinuousAlternatingMap.sum_apply]
      have hbij : ∑ S ∈ (Fintype.piFinset fun _ : Fin 1 ↦ F),
            ((1 * voronoiPoUCone F₀ hN (S 0) Q.1) •
              wedgeOneAlt 0 (fun i ↦ poUDerivAmb hN (S i.succ) Q.1)) v0 =
          ∑ S ∈ F, voronoiPoUCone F₀ hN S Q.1 := by
        refine Finset.sum_bij (fun S _ ↦ S 0)
          (fun S hS ↦ Fintype.mem_piFinset.mp hS 0)
          (fun S₁ _ S₂ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
          (fun S hS ↦ ⟨fun _ ↦ S, Fintype.mem_piFinset.mpr fun _ ↦ hS, rfl⟩)
          fun S _ ↦ by
            rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, one_mul]
            change voronoiPoUCone F₀ hN (S 0) Q.1 *
              ContinuousAlternatingMap.constOfIsEmpty ℝ (ArchHermSpace F₀ N) (Fin 0) (1 : ℝ) v0 = _
            rw [ContinuousAlternatingMap.constOfIsEmpty_apply, mul_one]
      simp_rw [cechPullback_apply_eq]
      exact hbij.trans (hsum1 Q.1 hQV)
    rw [hconst, SmoothSimplex.integral_ofFunction]
  obtain ⟨hs0, hs_succ⟩ := barEquivHomotopy_spec (cechBarMap hN) hT_act hT_comm hT_aug
  rcases q with _ | r
  · have heq : cochainOfRoughFormCong ω = α := by
      funext g
      have hL : cochainOfRoughFormCong ω g =
          barPair (toHomog α) (cechBarMap hN 0 (Finsupp.single (barPrefix g) 1)) :=
        (barPair_cechBarMap hN (toHomog α) (barPrefix g)).symm
      have hR : α g = barPair (toHomog α) (Finsupp.single (barPrefix g) 1) := by
        rw [barPair_single, one_mul]; exact (congrFun (ofHomog_toHomog α) g).symm
      have hstep := congrArg (barPair (toHomog α)) (hs0 (Finsupp.single (barPrefix g) 1))
      have hcl0 : cechDiff (toHomog α) = 0 := by rw [← toHomog_d, hα]; rfl
      rw [barPair_barBdry, hcl0, barPair_zero, map_sub] at hstep
      rw [hL, hR]
      exact sub_eq_zero.mp hstep.symm
    revert hω_coc; rw [heq]; intro hω_coc; rfl
  · let cα := toHomog α
    have hcα_cl : cechDiff cα = 0 := by rw [← toHomog_d, hα]; rfl
    let βhom : (Fin (r + 1) → congElem F₀ N) → ℝ :=
      fun h ↦ barPair cα (barEquivHomotopy (cechBarMap hN) r (Finsupp.single h 1))
    have hβ_inv : ∀ (γ : congElem F₀ N) (h : Fin (r + 1) → congElem F₀ N),
        βhom (fun i ↦ γ * h i) = βhom h := fun γ h ↦ by
      dsimp only [βhom]
      rw [← barAct_single, barEquivHomotopy_barAct, barPair_barAct (toHomog_inv α)]
    refine groupCohomology_mk_eq_of_sub_eq_d hω_coc hα (ofHomog βhom) ?_
    rw [← ofHomog_cechDiff hβ_inv]
    funext g
    have hL : cochainOfRoughFormCong ω g =
        barPair cα (cechBarMap hN (r + 1) (Finsupp.single (barPrefix g) 1)) :=
      (barPair_cechBarMap hN cα (barPrefix g)).symm
    have hR : α g = barPair cα (Finsupp.single (barPrefix g) 1) := by
      rw [barPair_single, one_mul]; exact (congrFun (ofHomog_toHomog α) g).symm
    have hstep := congrArg (barPair cα) (hs_succ r (Finsupp.single (barPrefix g) 1))
    rw [map_add, map_sub, barPair_barBdry, hcα_cl, barPair_zero, zero_add] at hstep
    have hbd : barPair cα (barEquivHomotopy (cechBarMap hN) r (barBdry r
          (Finsupp.single (barPrefix g) 1))) =
        cechDiff βhom (barPrefix g) := by
      rw [barBdry_single, map_sum, map_sum, cechDiff_apply_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsm : Finsupp.single (barPrefix g ∘ j.succAbove) (((-1 : ℝ) ^ (j : ℕ)) * 1) =
          ((-1 : ℝ) ^ (j : ℕ)) • Finsupp.single (barPrefix g ∘ j.succAbove) 1 := by simp
      rw [hsm, map_smul, map_smul, smul_eq_mul]
    rw [Pi.sub_apply, hL, hR, ← hstep, hbd]; rfl

end BarHomotopy

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `cechForm_frame_bounds`
(`\label{prop:br-vcf-ground}`). -/
theorem ground_voronoi_cusp_forms :
    let hN : (1 : ℕ) ≤ 12 := by omega
    let a : (Fin 3 → VoronoiFace ℚ 12) → ℝ := fun _ ↦ 1
    ∃ M₀ M₁ : ℝ, 0 < M₀ ∧ 0 < M₁ ∧
      ∀ q ∈ (congCover ℚ (by omega)).fundDom,
        ‖frameEvalRough (cechForm hN a) q‖ ≤ M₀ * (1 + archEnv q) ^ 4 ∧
        ∀ Y : ArchHermSpace ℚ 12,
          ‖(fderiv ℝ (cechFormAmb hN a)
              (archConeAct q (archConeBasepoint ℚ 12)).1
              (archHermAct q Y)).compContinuousLinearMap
              (archHermAct q)‖ ≤
            M₁ * (1 + archEnv q) ^ 6 * ‖Y‖ := by
  intro hN a
  exact cechForm_frame_bounds (by omega) (congCover ℚ (by omega)) a

end PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCuspForms

end
