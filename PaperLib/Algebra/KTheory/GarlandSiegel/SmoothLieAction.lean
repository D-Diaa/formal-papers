/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Infinitesimal Lie Action, Gårding Space, and Casimir Commutation

This module builds on `SmoothLieMollifier` (under standard Lean axioms) to construct the
left-invariant differential operator `leftDiff`, the infinitesimal Lie derivative `lieDeriv`,
the `C^1` predicate `IsDiffVec`, the Gårding smooth subspace `gardingSub`, Schwarz Lie brackets,
and Casimir commutation with group translations and smooth mollifiers for `SL(N, 𝕜)`.

## Main declarations

- `leftDiff`, `contDiff_leftDiff`, `compact_leftDiff`, `leftDiff_bracket`: left-invariant matrix
  differential operator and Schwarz bracket identity.
- `HasLieDeriv`, `lieDeriv`, `convOp_deriv`, `hasLieDeriv_skew`, `hasLieDeriv_conj`:
  infinitesimal Lie derivatives along one-parameter subgroups.
- `IsDiffVec`, `isDiffVec_conv`, `moll_deriv_tendsto`: `C^1` vectors and mollifier derivative
  convergence `dρ(Y)(T_r v) → dρ(Y) v`.
- `gardingSub`, `garding_lieDeriv`, `garding_bracket`, `casimirOp`, `casimir_comm_rep`,
  `casimir_comm_moll`, `casimir_inner`: Gårding smooth subspace and Casimir commutation.
- `ground_smooth_lie`: concrete ground witness at `N = 3`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot
open PaperLib.Algebra.KTheory.GarlandSiegel.KazhdanFactorGap
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction

/-! ### 1. Left-Invariant Matrix Differential and Schwarz Bracket -/

/-- Left-invariant matrix differential operator `(leftDiff Y f)(A) = -Df(A)[Y A]`
(`\label{def:gs-sla-diff}`). -/
@[expose]
def leftDiff {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ)
    (A : Matrix (Fin N) (Fin N) 𝕜) : ℝ :=
  -fderiv ℝ f A (Y * A)

/-- Zero-matrix evaluation of `leftDiff` (`\label{def:gs-sla-diff}`). -/
@[scoped simp]
theorem leftDiff_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (A : Matrix (Fin N) (Fin N) 𝕜) :
    leftDiff 0 f A = 0 := by
  unfold leftDiff
  rw [Matrix.zero_mul, map_zero, neg_zero]

private def leftMulCLM {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) :
    Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
  ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜) Y

private theorem cont_sl_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ g.1) :=
  continuous_subtype_val

/-- Conjugating a trace-zero matrix by `g ∈ SL(N, 𝕜)` preserves zero trace
(`\label{prop:gs-sla-deriv}`). -/
theorem trace_conj_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {Y : Matrix (Fin N) (Fin N) 𝕜} (hY : Y.trace = 0) :
    (g⁻¹.1 * Y * g.1).trace = 0 := by
  have hmul : g.1 * g⁻¹.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.trace_mul_comm (g⁻¹.1 * Y) g.1, ← Matrix.mul_assoc, hmul, Matrix.one_mul, hY]

private theorem slExp_zero_smul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    slExp ((0 : ℝ) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) = 1 := by
  ext i j
  rw [slExp_val, zero_smul, NormedSpace.exp_zero, Matrix.SpecialLinearGroup.coe_one]

private theorem contDiff_neg_fderiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : E ↦ -fderiv ℝ f A (L A)) :=
  ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply L.contDiff).neg

private theorem fderiv_neg_apply_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (A v : E) :
    -fderiv ℝ (fun B : E ↦ -fderiv ℝ f B (L B)) A v =
      fderiv ℝ (fderiv ℝ f) A v (L A) + fderiv ℝ f A (L v) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) A :=
    ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).differentiableAt
  have hneg : fderiv ℝ (fun B : E ↦ -fderiv ℝ f B (L B)) A =
      -(fderiv ℝ (fun B : E ↦ fderiv ℝ f B (L B)) A) := fderiv_neg
  have hclm := fderiv_clm_apply hdf L.differentiableAt
  rw [hneg, neg_apply, neg_neg]
  have hev := congrArg (fun T : E →L[ℝ] ℝ ↦ T v) hclm
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.fderiv] at hev
  rw [hev]
  ring

private theorem integrable_sum {α W ι : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W]
    (s : Finset ι) (F : ι → α → W) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun g ↦ ∑ i ∈ s, F i g) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero _ _ _
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private theorem continuous_sum {α W ι : Type} [TopologicalSpace α] [AddCommMonoid W]
    [TopologicalSpace W] [ContinuousAdd W]
    (s : Finset ι) (F : ι → α → W) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Smoothness (`C^∞`) of `leftDiff Y f` (`\label{prop:gs-sla-deriv}`). -/
theorem contDiff_leftDiff {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (leftDiff Y f) :=
  contDiff_neg_fderiv_apply (leftMulCLM Y) hf

/-- Directional derivative along `t ↦ slExp (-t • Y) * g` computes `leftDiff Y f`
(`\label{prop:gs-sla-deriv}`). -/
theorem hasDerivAt_leftDiff {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        f (slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1)
      (leftDiff Y f (slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-Y)))
      (NormedSpace.exp (t • (-Y)) * (-Y)) t :=
    hasDerivAt_exp_smul_const (-Y) t
  have hcomm : NormedSpace.exp (t • (-Y)) * (-Y) = (-Y) * NormedSpace.exp (t • (-Y)) :=
    (Commute.smul_left (Commute.refl (-Y)) t).exp_left
  rw [hcomm] at hexp
  have hmul : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-Y)) * g.1)
      (((-Y) * NormedSpace.exp (t • (-Y))) * g.1) t := hexp.mul_const g.1
  have hcurve : (fun s : ℝ ↦
      f (slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1) =
      fun s ↦ f (NormedSpace.exp (s • (-Y)) * g.1) := funext fun s ↦ by
    rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, smul_neg, neg_smul]
  rw [hcurve]
  have hdf : HasFDerivAt f (fderiv ℝ f (NormedSpace.exp (t • (-Y)) * g.1))
      (NormedSpace.exp (t • (-Y)) * g.1) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hdf.comp_hasDerivAt t hmul
  have heq : (slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1 =
      NormedSpace.exp (t • (-Y)) * g.1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, smul_neg, neg_smul]
  rw [heq]
  refine hcomp.congr_deriv ?_
  unfold leftDiff
  rw [Matrix.mul_assoc, Matrix.neg_mul]
  exact map_neg (fderiv ℝ f (NormedSpace.exp (t • (-Y)) * g.1)) _

/-- Compact support preservation for `leftDiff Y f` on `SL(N, 𝕜)`
(`\label{prop:gs-sla-deriv}`). -/
theorem compact_leftDiff {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1)) :
    HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y f g.1) := by
  refine HasCompactSupport.of_support_subset_isCompact hfc fun g hg ↦ ?_
  by_contra hnot
  have hopen : IsOpen (tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f x.1))ᶜ :=
    (isClosed_tsupport _).isOpen_compl
  have hcont_c : Continuous (fun s : ℝ ↦
      slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g) :=
    ((cont_slExp Y hY).comp continuous_neg).mul continuous_const
  have h0 : slExp ((-(0 : ℝ)) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g = g := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, neg_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul]
  have hmem : (fun s : ℝ ↦
      slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g) ⁻¹'
      (tsupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f x.1))ᶜ ∈ 𝓝 (0 : ℝ) :=
    hcont_c.continuousAt (hopen.mem_nhds (by rwa [h0]))
  have hzero : (fun s : ℝ ↦
      f (slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hmem] with s hs
    exact image_eq_zero_of_notMem_tsupport
      (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f x.1) hs
  have hd := hasDerivAt_leftDiff Y hY hf g 0
  rw [h0] at hd
  exact hg (hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero))

/-- Additivity of `leftDiff` in the matrix argument (`\label{prop:gs-sla-deriv}`). -/
theorem leftDiff_add {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) 𝕜) (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ)
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    leftDiff (X + Y) f A = leftDiff X f A + leftDiff Y f A := by
  unfold leftDiff
  rw [Matrix.add_mul, map_add, neg_add]

/-- Scalar homogeneity of `leftDiff` in the matrix argument (`\label{prop:gs-sla-deriv}`). -/
theorem leftDiff_smul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (c : ℝ) (Y : Matrix (Fin N) (Fin N) 𝕜) (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ)
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    leftDiff (c • Y) f A = c * leftDiff Y f A := by
  unfold leftDiff
  rw [Matrix.smul_mul, map_smul, smul_eq_mul]
  ring

/-- Schwarz Lie bracket identity `[leftDiff X, leftDiff Y] f = leftDiff (X Y - Y X) f`
(`\label{prop:gs-sla-deriv}`). -/
theorem leftDiff_bracket {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) 𝕜) {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (A : Matrix (Fin N) (Fin N) 𝕜) :
    leftDiff X (leftDiff Y f) A - leftDiff Y (leftDiff X f) A =
      leftDiff (X * Y - Y * X) f A := by
  have hcomp : ∀ U V : Matrix (Fin N) (Fin N) 𝕜,
      leftDiff U (leftDiff V f) A =
        fderiv ℝ (fderiv ℝ f) A (U * A) (V * A) + fderiv ℝ f A (V * (U * A)) := fun U V ↦
    fderiv_neg_apply_clm (leftMulCLM V) hf A (U * A)
  rw [hcomp X Y, hcomp Y X]
  have hsymm : fderiv ℝ (fderiv ℝ f) A (X * A) (Y * A) =
      fderiv ℝ (fderiv ℝ f) A (Y * A) (X * A) := by
    have hle : minSmoothness ℝ 2 ≤ (⊤ : ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      norm_cast
    exact hf.contDiffAt.isSymmSndFDerivAt hle (X * A) (Y * A)
  rw [hsymm]
  unfold leftDiff
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, map_sub]
  ring

/-! ### 2. Infinitesimal Lie Derivatives, `C^1` Vectors, and Gårding Subspace -/

/-- Infinitesimal Lie derivative predicate along `t ↦ slExp (t • Y)`
(`\label{def:gs-sla-diff}`). -/
@[expose]
def HasLieDeriv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) (v w : W) : Prop :=
  HasDerivAt (fun t : ℝ ↦
    ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) v) w 0

/-- Infinitesimal Lie derivative `lieDeriv ρ Y hY v = d/dt|_{t=0} ρ(slExp(t • Y)) v`
(`\label{def:gs-sla-diff}`). -/
@[expose]
def lieDeriv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) (v : W) : W :=
  deriv (fun t : ℝ ↦
    ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) v) 0

/-- Identification of `lieDeriv` from a `HasLieDeriv` witness
(`\label{prop:gs-sla-deriv}`). -/
theorem HasLieDeriv.eq_lieDeriv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    {Y : Matrix (Fin N) (Fin N) 𝕜} {hY : Y.trace = 0} {v w : W}
    (h : HasLieDeriv ρ Y hY v w) :
    lieDeriv ρ Y hY v = w :=
  h.deriv

/-- Zero vector has zero Lie derivative (`\label{prop:gs-sla-deriv}`). -/
theorem hasLieDeriv_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    HasLieDeriv ρ Y hY 0 0 := by
  unfold HasLieDeriv
  simp_rw [map_zero]
  exact hasDerivAt_const (0 : ℝ) (0 : W)

/-- Additivity of `HasLieDeriv` in the vector argument (`\label{prop:gs-sla-deriv}`). -/
theorem hasLieDeriv_add {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    {Y : Matrix (Fin N) (Fin N) 𝕜} {hY : Y.trace = 0} {v₁ v₂ w₁ w₂ : W}
    (h₁ : HasLieDeriv ρ Y hY v₁ w₁) (h₂ : HasLieDeriv ρ Y hY v₂ w₂) :
    HasLieDeriv ρ Y hY (v₁ + v₂) (w₁ + w₂) := by
  unfold HasLieDeriv at h₁ h₂ ⊢
  simp_rw [map_add]
  exact h₁.add h₂

/-- Scalar homogeneity of `HasLieDeriv` in the vector argument (`\label{prop:gs-sla-deriv}`). -/
theorem hasLieDeriv_smul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    {Y : Matrix (Fin N) (Fin N) 𝕜} {hY : Y.trace = 0} {v w : W}
    (c : ℝ) (h : HasLieDeriv ρ Y hY v w) :
    HasLieDeriv ρ Y hY (c • v) (c • w) := by
  unfold HasLieDeriv at h ⊢
  simp_rw [map_smul]
  exact h.const_smul c

/-- Skew-adjointness of `HasLieDeriv` on unitary representations
(`\label{prop:gs-sla-deriv}`). -/
theorem hasLieDeriv_skew {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) {Y : Matrix (Fin N) (Fin N) 𝕜} {hY : Y.trace = 0}
    {v v' w w' : W}
    (hv : HasLieDeriv ρ Y hY v v') (hw : HasLieDeriv ρ Y hY w w') :
    inner ℝ v' w + inner ℝ v w' = 0 := by
  have hd := hv.inner ℝ hw
  have hconst : (fun t : ℝ ↦ inner ℝ
      (ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) v)
      (ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) w)) =
      fun _ ↦ inner ℝ v w := funext fun t ↦ hunit.inner_map_map _ v w
  rw [hconst] at hd
  have h0 := (hasDerivAt_const (0 : ℝ) (inner ℝ v w)).unique hd
  rw [slExp_zero_smul Y hY, rep_one_apply, rep_one_apply] at h0
  linarith

/-- Adjoint equivariance `dρ(Y)(ρ(g) v) = ρ(g)(dρ(g⁻¹ Y g) v)`
(`\label{prop:gs-sla-deriv}`). -/
theorem hasLieDeriv_conj {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) {v w : W}
    (h : HasLieDeriv ρ (g⁻¹.1 * Y * g.1) (trace_conj_zero g hY) v w) :
    HasLieDeriv ρ Y hY (ρ g v) (ρ g w) := by
  unfold HasLieDeriv at h ⊢
  have hfun : (fun t : ℝ ↦
      ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (ρ g v)) =
      fun t ↦ ρ g (ρ (slExp (t • (g⁻¹.1 * Y * g.1))
        (by rw [Matrix.trace_smul, trace_conj_zero g hY, smul_zero])) v) := funext fun t ↦ by
    rw [← rep_mul_apply, ← rep_mul_apply]
    congr 1
    have hc := slExp_conj g⁻¹ (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])
    have hsm : g⁻¹.1 * (t • Y) * g.1 = t • (g⁻¹.1 * Y * g.1) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have h1 : g⁻¹ * slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g =
        slExp (t • (g⁻¹.1 * Y * g.1))
          (by rw [Matrix.trace_smul, trace_conj_zero g hY, smul_zero]) := by
      ext i j
      have hv := congrFun (congrFun (congrArg Subtype.val hc) i) j
      rw [slExp_val, inv_inv, hsm] at hv
      rw [slExp_val]
      exact hv
    rw [← h1]
    group
  rw [hfun]
  exact (ρ g).hasFDerivAt.comp_hasDerivAt 0 h

/-- Lie derivative of a smooth convolution `dρ(Y)(convOp μ ρ f v) = convOp μ ρ (leftDiff Y f) v`
(`\label{prop:gs-sla-deriv}`). -/
theorem convOp_deriv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (v : W) :
    HasLieDeriv ρ Y hY (convOp μ ρ f v) (convOp μ ρ (leftDiff Y f) v) := by
  unfold HasLieDeriv
  have hcont_f : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1) :=
    hf.continuous.comp continuous_subtype_val
  have hshift : (fun t : ℝ ↦
      ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (convOp μ ρ f v)) =
      fun t ↦ ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        f (slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1 • ρ g v ∂μ := by
    funext t
    rw [convOp_def,
      ← (ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))).integral_comp_comm
        (integrable_conv μ hsc hcont_f hfc v)]
    have hmul := integral_mul_left_eq_self
      (f := fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        f (slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1 • ρ g v)
      (μ := μ) (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))
    rw [← hmul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [map_smul, ← rep_mul_apply]
    have hcancel : slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) *
        (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g) = g := by
      rw [← mul_assoc, ← slExp_add (hY := hY)]
      have h1 : slExp ((-t + t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) = 1 := by
        ext i j
        rw [slExp_val, neg_add_cancel, zero_smul, NormedSpace.exp_zero,
          Matrix.SpecialLinearGroup.coe_one]
      rw [h1, one_mul]
    rw [hcancel]
  rw [hshift]
  let F : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 → W := fun t g ↦
    f (slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1 • ρ g v
  let F' : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 → W := fun t g ↦
    leftDiff Y f (slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1 • ρ g v
  let K0 : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
    tsupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1)
  let K1 : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
    (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      slExp (p.1 • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * p.2) ''
      (Set.Icc (-1 : ℝ) 1 ×ˢ K0)
  have hK1_comp : IsCompact K1 :=
    (isCompact_Icc.prod hfc).image (((cont_slExp Y hY).comp continuous_fst).mul continuous_snd)
  have hcont_ld : Continuous (fun p : ℝ × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      |leftDiff Y f (slExp ((-p.1) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * p.2).1|) :=
    continuous_abs.comp ((contDiff_leftDiff Y hf).continuous.comp
      (continuous_subtype_val.comp ((((cont_slExp Y hY).comp continuous_neg).comp
        continuous_fst).mul continuous_snd)))
  obtain ⟨M, hM⟩ :=
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK1_comp).exists_bound_of_continuousOn
      hcont_ld.continuousOn
  let bound : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ := K1.indicator fun _ ↦ (max M 0) * ‖v‖
  have hbound_int : Integrable bound μ :=
    (integrableOn_const hK1_comp.measure_lt_top.ne).integrable_indicator hK1_comp.measurableSet
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := .of_forall fun t ↦
    ((hcont_f.comp (continuous_const.mul continuous_id)).smul
      (hsc.continuous_apply v)).aestronglyMeasurable
  have hF_int : Integrable (F 0) μ := by
    have hF0 : F 0 = fun g ↦ f g.1 • ρ g v := funext fun g ↦ by
      dsimp only [F]
      have h0 : slExp ((-(0 : ℝ)) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) = 1 := by
        ext i j
        rw [slExp_val, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.SpecialLinearGroup.coe_one]
      rw [h0, one_mul]
    rw [hF0]
    exact integrable_conv μ hsc hcont_f hfc v
  have hF'_meas : AEStronglyMeasurable (F' 0) μ :=
    (((contDiff_leftDiff Y hf).continuous.comp (cont_sl_val.comp
      (continuous_const.mul continuous_id))).smul (hsc.continuous_apply v)).aestronglyMeasurable
  have hdiff : ∀ᵐ g ∂μ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun s ↦ F s g) (F' t g) t :=
    .of_forall fun g t _ ↦ (hasDerivAt_leftDiff Y hY hf g t).smul_const (ρ g v)
  have hbd : ∀ᵐ g ∂μ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖F' t g‖ ≤ bound g := .of_forall fun g t ht ↦ by
    dsimp only [F', bound]
    rw [norm_smul, Real.norm_eq_abs, hunit.norm_map g v]
    by_cases hg : g ∈ K1
    · rw [Set.indicator_of_mem hg]
      have hle := hM (t, g) ⟨⟨ht.1.le, ht.2.le⟩, hg⟩
      rw [Real.norm_eq_abs, abs_abs] at hle
      exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left M 0)) (norm_nonneg v)
    · rw [Set.indicator_of_notMem hg]
      have hnot :
          slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g ∉ K0 := fun hm ↦ by
        apply hg
        refine ⟨(t, slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g),
          ⟨⟨ht.1.le, ht.2.le⟩, hm⟩, ?_⟩
        dsimp only
        rw [← mul_assoc, ← slExp_add (hY := hY)]
        have h0 : slExp ((t + -t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) = 1 := by
          ext i j
          rw [slExp_val, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
            Matrix.SpecialLinearGroup.coe_one]
        rw [h0, one_mul]
      have hld0 : leftDiff Y f
          (slExp ((-t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1 = 0 := by
        have hopen : IsOpen K0ᶜ := (isClosed_tsupport _).isOpen_compl
        have hcont_c : Continuous (fun s : ℝ ↦
            slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g) :=
          ((cont_slExp Y hY).comp continuous_neg).mul continuous_const
        have hmem : (fun s : ℝ ↦
            slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g) ⁻¹' K0ᶜ ∈ 𝓝 t :=
          hcont_c.continuousAt (hopen.mem_nhds hnot)
        have hzero : (fun s : ℝ ↦
            f (slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1) =ᶠ[𝓝 t] 0 := by
          filter_upwards [hmem] with s hs
          exact image_eq_zero_of_notMem_tsupport
            (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f x.1) hs
        exact (hasDerivAt_leftDiff Y hY hf g t).unique
          ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero)
      rw [hld0, abs_zero, zero_mul]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by norm_num)
    (by norm_num)) hF_meas hF_int hF'_meas hbd hbound_int hdiff).2
  have hF'0 : (∫ g, F' 0 g ∂μ) = convOp μ ρ (leftDiff Y f) v := by
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only [F']
    have h0 : slExp ((-(0 : ℝ)) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) = 1 := by
      ext i j
      rw [slExp_val, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.SpecialLinearGroup.coe_one]
    rw [h0, one_mul]
  rw [hF'0] at hres
  exact hres

/-- A vector `v` is `C^1` (`IsDiffVec`) if its Lie derivatives exist along every trace-zero matrix
and depend `ℝ`-linearly on `Y` (`\label{def:gs-sla-diff}`). -/
@[expose]
def IsDiffVec {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) (v : W) : Prop :=
  ∃ L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] W,
    ∀ (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0), HasLieDeriv ρ Y hY v (L Y)

/-- Zero vector is `C^1` (`\label{prop:gs-sla-deriv}`). -/
theorem isDiffVec_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) :
    IsDiffVec ρ 0 :=
  ⟨0, fun Y hY ↦ hasLieDeriv_zero ρ Y hY⟩

/-- Sum of `C^1` vectors is `C^1` (`\label{prop:gs-sla-deriv}`). -/
theorem isDiffVec_add {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W} {v₁ v₂ : W}
    (h₁ : IsDiffVec ρ v₁) (h₂ : IsDiffVec ρ v₂) :
    IsDiffVec ρ (v₁ + v₂) := by
  obtain ⟨L₁, hL₁⟩ := h₁
  obtain ⟨L₂, hL₂⟩ := h₂
  exact ⟨L₁ + L₂, fun Y hY ↦ hasLieDeriv_add (hL₁ Y hY) (hL₂ Y hY)⟩

/-- Scalar multiple of a `C^1` vector is `C^1` (`\label{prop:gs-sla-deriv}`). -/
theorem isDiffVec_smul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W} {v : W}
    (c : ℝ) (h : IsDiffVec ρ v) :
    IsDiffVec ρ (c • v) := by
  obtain ⟨L, hL⟩ := h
  exact ⟨c • L, fun Y hY ↦ hasLieDeriv_smul c (hL Y hY)⟩

/-- Smooth convolution vectors are `C^1` (`\label{prop:gs-sla-deriv}`). -/
theorem isDiffVec_conv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (v : W) :
    IsDiffVec ρ (convOp μ ρ f v) := by
  let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] W :=
    { toFun := fun Y ↦
        (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          RCLike.re (Y * (symBasis 𝕜 N a).val).trace •
            convOp μ ρ (leftDiff (symBasis 𝕜 N a).val f) v) +
        (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          (-RCLike.re (Y * (skewBasis 𝕜 N r).val).trace) •
            convOp μ ρ (leftDiff (skewBasis 𝕜 N r).val f) v)
      map_add' := fun X Y ↦ by
        simp only [Matrix.add_mul, Matrix.trace_add, map_add, neg_add, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun c Y ↦ by
        simp only [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
          RCLike.re_ofReal_mul, RingHom.id_apply, Finset.smul_sum, smul_add, smul_smul]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        ring }
  refine ⟨L, fun Y hY ↦ ?_⟩
  have hd := convOp_deriv μ hunit hsc Y hY hf hfc v
  have hLY : L Y = convOp μ ρ (leftDiff Y f) v := by
    have hfun : (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ leftDiff Y f g.1 • ρ g v) =
        fun g ↦
          (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            RCLike.re (Y * (symBasis 𝕜 N a).val).trace •
              (leftDiff (symBasis 𝕜 N a).val f g.1 • ρ g v)) +
          (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
            (-RCLike.re (Y * (skewBasis 𝕜 N r).val).trace) •
              (leftDiff (skewBasis 𝕜 N r).val f g.1 • ρ g v)) := funext fun g ↦ by
      have hld : leftDiff Y f g.1 =
          (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            RCLike.re (Y * (symBasis 𝕜 N a).val).trace *
              leftDiff (symBasis 𝕜 N a).val f g.1) +
          (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
            (-RCLike.re (Y * (skewBasis 𝕜 N r).val).trace) *
              leftDiff (skewBasis 𝕜 N r).val f g.1) := by
        conv_lhs => rw [cartan_decomp Y hY]
        rw [leftDiff_add]
        have hsum_ld : ∀ {ι : Type} (s : Finset ι) (F : ι → Matrix (Fin N) (Fin N) 𝕜),
            leftDiff (∑ x ∈ s, F x) f g.1 = ∑ x ∈ s, leftDiff (F x) f g.1 := by
          intro ι s F
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx, leftDiff_add, ih]
        rw [hsum_ld, hsum_ld]
        simp_rw [leftDiff_smul]
      rw [hld, add_smul, Finset.sum_smul, Finset.sum_smul]
      simp_rw [mul_smul]
    rw [convOp_def, hfun]
    have hintP : ∀ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          RCLike.re (Y * (symBasis 𝕜 N a).val).trace •
            (leftDiff (symBasis 𝕜 N a).val f g.1 • ρ g v)) μ := fun a ↦
      (integrable_conv μ hsc
        ((contDiff_leftDiff _ hf).continuous.comp continuous_subtype_val)
        (compact_leftDiff _ (symBasis 𝕜 N a).tr hf hfc) v).smul _
    have hintK : ∀ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (-RCLike.re (Y * (skewBasis 𝕜 N r).val).trace) •
            (leftDiff (skewBasis 𝕜 N r).val f g.1 • ρ g v)) μ := fun r ↦
      (integrable_conv μ hsc
        ((contDiff_leftDiff _ hf).continuous.comp continuous_subtype_val)
        (compact_leftDiff _ (skewBasis 𝕜 N r).tr hf hfc) v).smul _
    rw [integral_add (integrable_sum _ _ fun a _ ↦ hintP a) (integrable_sum _ _ fun r _ ↦ hintK r),
      integral_finsetSum _ fun a _ ↦ hintP a,
      integral_finsetSum _ fun r _ ↦ hintK r]
    simp_rw [integral_smul]
    rfl
  rw [hLY]
  exact hd

/-- Every `C^1` vector satisfies `HasLieDeriv` with its `lieDeriv`
(`\label{prop:gs-sla-deriv}`). -/
theorem isDiffVec_hasDeriv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W} {v : W}
    (hv : IsDiffVec ρ v) (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    HasLieDeriv ρ Y hY v (lieDeriv ρ Y hY v) := by
  obtain ⟨L, hL⟩ := hv
  have h := hL Y hY
  rw [h.eq_lieDeriv]
  exact h

/-- `lieDeriv` is additive in the Lie-algebra matrix for `C^1` vectors
(`\label{prop:gs-sla-deriv}`). -/
theorem lieDeriv_mat_add {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W} {v : W}
    (hv : IsDiffVec ρ v) {X Y : Matrix (Fin N) (Fin N) 𝕜} (hX : X.trace = 0) (hY : Y.trace = 0) :
    lieDeriv ρ (X + Y) (by rw [Matrix.trace_add, hX, hY, add_zero]) v =
      lieDeriv ρ X hX v + lieDeriv ρ Y hY v := by
  obtain ⟨L, hL⟩ := hv
  rw [(hL (X + Y) _).eq_lieDeriv, (hL X hX).eq_lieDeriv, (hL Y hY).eq_lieDeriv, map_add]

/-- `lieDeriv` is homogeneous in the Lie-algebra matrix for `C^1` vectors
(`\label{prop:gs-sla-deriv}`). -/
theorem lieDeriv_mat_smul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W} {v : W}
    (hv : IsDiffVec ρ v) (c : ℝ) {Y : Matrix (Fin N) (Fin N) 𝕜} (hY : Y.trace = 0) :
    lieDeriv ρ (c • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) v =
      c • lieDeriv ρ Y hY v := by
  obtain ⟨L, hL⟩ := hv
  rw [(hL (c • Y) _).eq_lieDeriv, (hL Y hY).eq_lieDeriv, map_smul]

/-- Group action preserves `IsDiffVec` (`\label{prop:gs-sla-deriv}`). -/
theorem isDiffVec_rep {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W} {v : W}
    (hv : IsDiffVec ρ v) (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    IsDiffVec ρ (ρ g v) := by
  obtain ⟨L, hL⟩ := hv
  let Lg : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] W :=
    { toFun := fun Y ↦ ρ g (L (g⁻¹.1 * Y * g.1))
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, map_add, map_add]
      map_smul' := fun c Y ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, map_smul]
        rfl }
  exact ⟨Lg, fun Y hY ↦ hasLieDeriv_conj g Y hY (hL _ _)⟩

private theorem bump_lieDeriv_int {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) {r : ℝ} (hr : 0 < r)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    {F F' : Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hF : Continuous F) (hF' : Continuous F')
    (hdiff : ∀ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, HasLieDeriv ρ Y hY (F g) (F' g)) :
    HasLieDeriv ρ Y hY
      (∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, bumpMat μ r g.1 • F g ∂μ)
      (∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, bumpMat μ r g.1 • F' g ∂μ) := by
  unfold HasLieDeriv
  have hcont_b : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r g.1) :=
    (contDiff_bumpMat μ r).continuous.comp continuous_subtype_val
  have hsupp_b := compact_bumpMat μ hr
  have hint_F : Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      bumpMat μ r g.1 • F g) μ :=
    (hcont_b.smul hF).integrable_of_hasCompactSupport hsupp_b.smul_right
  have hshift : (fun t : ℝ ↦
      ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))
        (∫ g, bumpMat μ r g.1 • F g ∂μ)) =
      fun t ↦ ∫ g, bumpMat μ r g.1 •
        ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (F g) ∂μ := funext fun t ↦ by
    rw [← (ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))).integral_comp_comm hint_F]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [map_smul]
  rw [hshift]
  let G : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 → W := fun t g ↦
    bumpMat μ r g.1 • ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (F g)
  let G' : ℝ → Matrix.SpecialLinearGroup (Fin N) 𝕜 → W := fun t g ↦
    bumpMat μ r g.1 • ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (F' g)
  let K : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
    { g : Matrix.SpecialLinearGroup (Fin N) 𝕜 | frobMat g.1 ≤ r }
  have hK_comp : IsCompact K := compact_frobMat_le r
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn (hcont_b.mul hF'.norm).continuousOn
  let bound : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ := K.indicator fun _ ↦ max C 0
  have hbound_int : Integrable bound μ :=
    (integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator hK_comp.measurableSet
  have hG_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (G t) μ := .of_forall fun t ↦
    (hcont_b.smul ((ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero]))).continuous.comp
      hF)).aestronglyMeasurable
  have hG_int : Integrable (G 0) μ := by
    have hG0 : G 0 = fun g ↦ bumpMat μ r g.1 • F g := funext fun g ↦ by
      dsimp only [G]
      rw [slExp_zero_smul Y hY, rep_one_apply]
    rw [hG0]
    exact hint_F
  have hG'_meas : AEStronglyMeasurable (G' 0) μ := by
    have hG'0 : G' 0 = fun g ↦ bumpMat μ r g.1 • F' g := funext fun g ↦ by
      dsimp only [G']
      rw [slExp_zero_smul Y hY, rep_one_apply]
    rw [hG'0]
    exact (hcont_b.smul hF').aestronglyMeasurable
  have hbd : ∀ᵐ g ∂μ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖G' t g‖ ≤ bound g := .of_forall fun g t _ ↦ by
    dsimp only [G', bound]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bumpMat_nonneg μ hr g.1), hunit.norm_map]
    by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg]
      have hle : bumpMat μ r g.1 * ‖F' g‖ ≤ C :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hC g hg))
      exact hle.trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem hg, bumpMat_zero μ r hr (le_of_not_ge hg), zero_mul]
  have hdiff_pt : ∀ᵐ g ∂μ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun s ↦ G s g) (G' t g) t :=
    .of_forall fun g t _ ↦ by
      have hstep : HasDerivAt (fun s : ℝ ↦
          ρ (slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (F g))
          (ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (F' g)) t := by
        let eT := slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])
        have hcomp : HasDerivAt (fun u : ℝ ↦
            ρ eT (ρ (slExp (u • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) (F g)))
            (ρ eT (F' g)) (t - t) := by
          simpa only [Function.comp_def, sub_self] using
            (ρ eT).hasFDerivAt.comp_hasDerivAt 0 (hdiff g)
        have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
          simpa only [id_eq] using (hasDerivAt_id t).sub_const t
        have hcomp2 := HasDerivAt.scomp (h := fun s : ℝ ↦ s - t) t hcomp hsub
        rw [one_smul] at hcomp2
        refine hcomp2.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
        symm
        dsimp only [Function.comp_def, eT]
        rw [← rep_mul_apply, ← slExp_add (hY := hY)]
        congr 2
        ext i j
        rw [slExp_val, slExp_val, add_sub_cancel]
      exact hstep.const_smul (bumpMat μ r g.1)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num) (by norm_num)) hG_meas hG_int hG'_meas hbd hbound_int hdiff_pt).2
  have hG'0 : (∫ g, G' 0 g ∂μ) = ∫ g, bumpMat μ r g.1 • F' g ∂μ := by
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only [G']
    rw [slExp_zero_smul Y hY, rep_one_apply]
  rw [hG'0] at hres
  exact hres

/-- Mollifier derivative convergence `dρ(Y)(mollOp μ ρ r v) → dρ(Y) v` for every `C^1` vector `v`
(`\label{prop:gs-sla-deriv}`). -/
theorem moll_deriv_tendsto {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v : W} (hv : IsDiffVec ρ v)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    Tendsto (fun r : ℝ ↦ lieDeriv ρ Y hY (mollOp μ ρ r v)) (𝓝[>] 0)
      (𝓝 (lieDeriv ρ Y hY v)) := by
  obtain ⟨L, hL⟩ := hv
  have _ : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) 𝕜) := Module.Finite.matrix
  have hF' : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      ρ g (L (g⁻¹.1 * Y * g.1))) :=
    hsc.continuous_comp continuous_id (L.continuous_of_finiteDimensional.comp
      (((cont_sl_val.comp continuous_inv).mul continuous_const).mul cont_sl_val))
  have hlim := bump_int_tendsto μ hF'
  have h1 : ρ 1 (L ((1 : Matrix.SpecialLinearGroup (Fin N) 𝕜)⁻¹.1 * Y *
      (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜).1)) = lieDeriv ρ Y hY v := by
    rw [rep_one_apply, inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one,
      (hL Y hY).eq_lieDeriv]
  rw [h1] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (bump_lieDeriv_int μ hunit hr Y hY (hsc.continuous_apply v) hF'
    (fun g ↦ hasLieDeriv_conj g Y hY (hL _ _))).eq_lieDeriv.symm

/-- Gårding smooth subspace spanned by smooth compactly supported convolutions `convOp μ ρ f w`
(`\label{def:gs-sla-diff}`). -/
@[expose]
def gardingSub {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) :
    Submodule ℝ W :=
  Submodule.span ℝ { u : W | ∃ (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (w : W),
    ContDiff ℝ (⊤ : ℕ∞) f ∧
    HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1) ∧
    u = convOp μ ρ f w }

/-- Every smooth compactly supported convolution vector lies in `gardingSub`
(`\label{prop:gs-sla-deriv}`). -/
theorem mem_garding_conv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (w : W) :
    convOp μ ρ f w ∈ gardingSub μ ρ :=
  Submodule.subset_span ⟨f, w, hf, hfc, rfl⟩

/-- Every mollified vector `mollOp μ ρ r w` (`0 < r`) lies in `gardingSub`
(`\label{prop:gs-sla-deriv}`). -/
theorem mem_garding_moll {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    {r : ℝ} (hr : 0 < r) (w : W) :
    mollOp μ ρ r w ∈ gardingSub μ ρ :=
  mem_garding_conv μ ρ (contDiff_bumpMat μ r) (compact_bumpMat μ hr) w

/-- Every Gårding smooth vector is `C^1` (`\label{prop:gs-sla-deriv}`). -/
theorem garding_isDiffVec {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v : W} (hv : v ∈ gardingSub μ ρ) :
    IsDiffVec ρ v := by
  refine Submodule.span_induction ?_ (isDiffVec_zero ρ) (fun _ _ _ _ h1 h2 ↦ isDiffVec_add h1 h2)
    (fun c _ _ h ↦ isDiffVec_smul c h) hv
  rintro u ⟨f, w, hf, hfc, rfl⟩
  exact isDiffVec_conv μ hunit hsc hf hfc w

/-- `gardingSub` is closed under every infinitesimal Lie derivative `lieDeriv ρ Y hY`
(`\label{prop:gs-sla-deriv}`). -/
theorem garding_lieDeriv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    {v : W} (hv : v ∈ gardingSub μ ρ) :
    lieDeriv ρ Y hY v ∈ gardingSub μ ρ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro u ⟨f, w, hf, hfc, rfl⟩
    rw [(convOp_deriv μ hunit hsc Y hY hf hfc w).eq_lieDeriv]
    exact mem_garding_conv μ ρ (contDiff_leftDiff Y hf) (compact_leftDiff Y hY hf hfc) w
  · rw [(hasLieDeriv_zero ρ Y hY).eq_lieDeriv]
    exact Submodule.zero_mem _
  · intro x y hx hy ihx ihy
    have hdx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hx) Y hY
    have hdy := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hy) Y hY
    rw [(hasLieDeriv_add hdx hdy).eq_lieDeriv]
    exact Submodule.add_mem _ ihx ihy
  · intro c x hx ihx
    have hdx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hx) Y hY
    rw [(hasLieDeriv_smul c hdx).eq_lieDeriv]
    exact Submodule.smul_mem _ c ihx

/-- `gardingSub` is invariant under every `ρ g` (`\label{prop:gs-sla-deriv}`). -/
theorem garding_rep {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) {v : W} (hv : v ∈ gardingSub μ ρ) :
    ρ g v ∈ gardingSub μ ρ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro u ⟨f, w, hf, hfc, rfl⟩
    let fg : Matrix (Fin N) (Fin N) 𝕜 → ℝ := fun A ↦ f (g⁻¹.1 * A)
    have hfg_cd : ContDiff ℝ (⊤ : ℕ∞) fg := hf.comp (leftMulCLM g⁻¹.1).contDiff
    have hfg_supp : HasCompactSupport (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ fg x.1) := by
      have heq : (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ fg x.1) =
          fun x ↦ f (g⁻¹ * x).1 := funext fun x ↦ by
        dsimp only [fg]
        rw [Matrix.SpecialLinearGroup.coe_mul]
      rw [heq]
      exact hfc.comp_homeomorph (Homeomorph.mulLeft g⁻¹)
    have heq : ρ g (convOp μ ρ f w) = convOp μ ρ fg w := by
      rw [convOp_def, convOp_def, ← (ρ g).integral_comp_comm
        (integrable_conv μ hsc (hf.continuous.comp continuous_subtype_val) hfc w)]
      have hmul := integral_mul_left_eq_self
        (f := fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ fg x.1 • ρ x w) (μ := μ) g
      rw [← hmul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [map_smul, ← rep_mul_apply]
      dsimp only [fg]
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
    rw [heq]
    exact mem_garding_conv μ ρ hfg_cd hfg_supp w
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ ih1 ih2
    rw [map_add]
    exact Submodule.add_mem _ ih1 ih2
  · intro c _ _ ih
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-- Lie bracket identity `[dρ(X), dρ(Y)] v = dρ([X, Y]) v` on `gardingSub`
(`\label{prop:gs-sla-deriv}`). -/
theorem garding_bracket {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (X Y : Matrix (Fin N) (Fin N) 𝕜) (hX : X.trace = 0) (hY : Y.trace = 0)
    {v : W} (hv : v ∈ gardingSub μ ρ) :
    lieDeriv ρ X hX (lieDeriv ρ Y hY v) - lieDeriv ρ Y hY (lieDeriv ρ X hX v) =
      lieDeriv ρ (X * Y - Y * X)
        (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]) v := by
  have hXY : (X * Y - Y * X).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro u ⟨f, w, hf, hfc, rfl⟩
    have hY_cd := contDiff_leftDiff Y hf
    have hY_supp := compact_leftDiff Y hY hf hfc
    have hX_cd := contDiff_leftDiff X hf
    have hX_supp := compact_leftDiff X hX hf hfc
    rw [(convOp_deriv μ hunit hsc Y hY hf hfc w).eq_lieDeriv,
      (convOp_deriv μ hunit hsc X hX hY_cd hY_supp w).eq_lieDeriv,
      (convOp_deriv μ hunit hsc X hX hf hfc w).eq_lieDeriv,
      (convOp_deriv μ hunit hsc Y hY hX_cd hX_supp w).eq_lieDeriv,
      (convOp_deriv μ hunit hsc (X * Y - Y * X) hXY hf hfc w).eq_lieDeriv]
    rw [convOp_def, convOp_def, convOp_def]
    have hint1 := integrable_conv μ hsc ((contDiff_leftDiff X hY_cd).continuous.comp
      continuous_subtype_val) (compact_leftDiff X hX hY_cd hY_supp) w
    have hint2 := integrable_conv μ hsc ((contDiff_leftDiff Y hX_cd).continuous.comp
      continuous_subtype_val) (compact_leftDiff Y hY hX_cd hX_supp) w
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [← sub_smul, leftDiff_bracket X Y hf g.1]
  · simp_rw [(hasLieDeriv_zero ρ _ _).eq_lieDeriv, sub_self]
  · intro x y hx hy ihx ihy
    have hdXx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hx) X hX
    have hdXy := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hy) X hX
    have hdYx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hx) Y hY
    have hdYy := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hy) Y hY
    have hdXYx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hx) (X * Y - Y * X) hXY
    have hdXYy := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hy) (X * Y - Y * X) hXY
    have hX_Yx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
      (garding_lieDeriv μ hunit hsc Y hY hx)) X hX
    have hX_Yy := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
      (garding_lieDeriv μ hunit hsc Y hY hy)) X hX
    have hY_Xx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
      (garding_lieDeriv μ hunit hsc X hX hx)) Y hY
    have hY_Xy := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
      (garding_lieDeriv μ hunit hsc X hX hy)) Y hY
    rw [(hasLieDeriv_add hdYx hdYy).eq_lieDeriv, (hasLieDeriv_add hdXx hdXy).eq_lieDeriv,
      (hasLieDeriv_add hX_Yx hX_Yy).eq_lieDeriv, (hasLieDeriv_add hY_Xx hY_Xy).eq_lieDeriv,
      (hasLieDeriv_add hdXYx hdXYy).eq_lieDeriv, ← ihx, ← ihy]
    abel
  · intro c x hx ihx
    have hdXx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hx) X hX
    have hdYx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hx) Y hY
    have hdXYx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hx) (X * Y - Y * X) hXY
    have hX_Yx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
      (garding_lieDeriv μ hunit hsc Y hY hx)) X hX
    have hY_Xx := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
      (garding_lieDeriv μ hunit hsc X hX hx)) Y hY
    rw [(hasLieDeriv_smul c hdYx).eq_lieDeriv, (hasLieDeriv_smul c hdXx).eq_lieDeriv,
      (hasLieDeriv_smul c hX_Yx).eq_lieDeriv, (hasLieDeriv_smul c hY_Xx).eq_lieDeriv,
      (hasLieDeriv_smul c hdXYx).eq_lieDeriv, ← smul_sub, ihx]

/-! ### 3. Casimir Operator and Commutation -/

/-- Casimir operator `casimirOp ρ v = -∑_a dρ(X_a)² v + ∑_r dρ(A_r)² v`
(`\label{def:gs-sla-diff}`). -/
@[expose]
def casimirOp {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) (v : W) : W :=
  -(∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
        (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v)) +
  (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
      lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr
        (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v))

/-- `gardingSub` is preserved by `casimirOp` (`\label{prop:gs-sla-deriv}`). -/
theorem garding_casimir {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v : W} (hv : v ∈ gardingSub μ ρ) :
    casimirOp ρ v ∈ gardingSub μ ρ := by
  unfold casimirOp
  refine Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ ↦ ?_))
    (Submodule.sum_mem _ fun r _ ↦ ?_)
  · exact garding_lieDeriv μ hunit hsc _ _ (garding_lieDeriv μ hunit hsc _ _ hv)
  · exact garding_lieDeriv μ hunit hsc _ _ (garding_lieDeriv μ hunit hsc _ _ hv)

private def gardingBilin {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) (v : W) :
    Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] W where
  toFun X :=
    { toFun := fun Y ↦
        (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          RCLike.re (X * (symBasis 𝕜 N a).val).trace •
            ((∑ b : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
              RCLike.re (Y * (symBasis 𝕜 N b).val).trace •
                lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
                  (lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr v)) +
             (∑ s : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
              (-RCLike.re (Y * (skewBasis 𝕜 N s).val).trace) •
                lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
                  (lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr v)))) +
        (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          (-RCLike.re (X * (skewBasis 𝕜 N r).val).trace) •
            ((∑ b : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
              RCLike.re (Y * (symBasis 𝕜 N b).val).trace •
                lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr
                  (lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr v)) +
             (∑ s : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
              (-RCLike.re (Y * (skewBasis 𝕜 N s).val).trace) •
                lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr
                  (lieDeriv ρ (skewBasis 𝕜 N s).val (skewBasis 𝕜 N s).tr v))))
      map_add' := fun Y₁ Y₂ ↦ by
        simp only [Matrix.add_mul, Matrix.trace_add, map_add, neg_add, add_smul,
          Finset.sum_add_distrib, smul_add]
        abel
      map_smul' := fun c Y ↦ by
        simp only [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
          RCLike.re_ofReal_mul, RingHom.id_apply, smul_add, Finset.smul_sum, smul_smul]
        congr 1
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 1
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            congr 1
            ring
          · refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1
            ring
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            congr 1
            ring
          · refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1
            ring }
  map_add' X₁ X₂ := by
    ext Y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Matrix.add_mul,
      Matrix.trace_add, map_add, neg_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c X := by
    ext Y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      smul_add, Finset.smul_sum, smul_smul]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        ring
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        ring
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        ring
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        ring

private theorem gardingBilin_eval {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v : W} (hv : v ∈ gardingSub μ ρ)
    (X Y : Matrix (Fin N) (Fin N) 𝕜) (hX : X.trace = 0) (hY : Y.trace = 0) :
    gardingBilin ρ v X Y = lieDeriv ρ X hX (lieDeriv ρ Y hY v) := by
  have h1 : ∀ (Z : Matrix (Fin N) (Fin N) 𝕜) (hZ : Z.trace = 0) {u : W}, u ∈ gardingSub μ ρ →
      lieDeriv ρ Z hZ u =
        (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          RCLike.re (Z * (symBasis 𝕜 N a).val).trace •
            lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr u) +
        (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          (-RCLike.re (Z * (skewBasis 𝕜 N r).val).trace) •
            lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr u) := by
    intro Z hZ u hu
    obtain ⟨Lu, hLu⟩ := garding_isDiffVec μ hunit hsc hu
    rw [(hLu Z hZ).eq_lieDeriv]
    conv_lhs => rw [cartan_decomp Z hZ]
    rw [map_add, map_sum, map_sum]
    simp_rw [map_smul]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [(hLu _ (symBasis 𝕜 N a).tr).eq_lieDeriv]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(hLu _ (skewBasis 𝕜 N r).tr).eq_lieDeriv]
  have hlin_u : ∀ (Z : Matrix (Fin N) (Fin N) 𝕜) (hZ : Z.trace = 0)
      {u₁ u₂ : W}, u₁ ∈ gardingSub μ ρ → u₂ ∈ gardingSub μ ρ →
      lieDeriv ρ Z hZ (u₁ + u₂) = lieDeriv ρ Z hZ u₁ + lieDeriv ρ Z hZ u₂ :=
    fun Z hZ _ _ hu₁ hu₂ ↦ (hasLieDeriv_add
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hu₁) Z hZ)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hu₂) Z hZ)).eq_lieDeriv
  have hlin_s : ∀ (Z : Matrix (Fin N) (Fin N) 𝕜) (hZ : Z.trace = 0)
      (c : ℝ) {u : W}, u ∈ gardingSub μ ρ →
      lieDeriv ρ Z hZ (c • u) = c • lieDeriv ρ Z hZ u :=
    fun Z hZ c _ hu ↦ (hasLieDeriv_smul c
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hu) Z hZ)).eq_lieDeriv
  have hlin_sum : ∀ {ι : Type} (s : Finset ι) (Z : Matrix (Fin N) (Fin N) 𝕜) (hZ : Z.trace = 0)
      (F : ι → W), (∀ i ∈ s, F i ∈ gardingSub μ ρ) →
      lieDeriv ρ Z hZ (∑ i ∈ s, F i) = ∑ i ∈ s, lieDeriv ρ Z hZ (F i) := by
    intro ι s Z hZ F hF
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact (hasLieDeriv_zero ρ Z hZ).eq_lieDeriv
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          hlin_u Z hZ (hF i (Finset.mem_insert_self i s))
            (Submodule.sum_mem _ fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
          ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]
  rw [h1 X hX (garding_lieDeriv μ hunit hsc Y hY hv), h1 Y hY hv]
  dsimp only [gardingBilin, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [hlin_u _ _ (Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _
        (garding_lieDeriv μ hunit hsc _ _ hv))
      (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
        (garding_lieDeriv μ hunit hsc _ _ hv)),
      hlin_sum _ _ _ _ (fun b _ ↦ Submodule.smul_mem _ _ (garding_lieDeriv μ hunit hsc _ _ hv)),
      hlin_sum _ _ _ _ (fun s _ ↦ Submodule.smul_mem _ _ (garding_lieDeriv μ hunit hsc _ _ hv))]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦
        (hlin_s _ _ _ (garding_lieDeriv μ hunit hsc _ _ hv)).symm
    · refine Finset.sum_congr rfl fun s _ ↦
        (hlin_s _ _ _ (garding_lieDeriv μ hunit hsc _ _ hv)).symm
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [hlin_u _ _ (Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _
        (garding_lieDeriv μ hunit hsc _ _ hv))
      (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
        (garding_lieDeriv μ hunit hsc _ _ hv)),
      hlin_sum _ _ _ _ (fun b _ ↦ Submodule.smul_mem _ _ (garding_lieDeriv μ hunit hsc _ _ hv)),
      hlin_sum _ _ _ _ (fun s _ ↦ Submodule.smul_mem _ _ (garding_lieDeriv μ hunit hsc _ _ hv))]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦
        (hlin_s _ _ _ (garding_lieDeriv μ hunit hsc _ _ hv)).symm
    · refine Finset.sum_congr rfl fun s _ ↦
        (hlin_s _ _ _ (garding_lieDeriv μ hunit hsc _ _ hv)).symm

private theorem continuous_gardingBilin_diag {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) (v : W) :
    Continuous (fun M : Matrix (Fin N) (Fin N) 𝕜 ↦ gardingBilin ρ v M M) := by
  have hre : ∀ B : Matrix (Fin N) (Fin N) 𝕜,
      Continuous (fun M : Matrix (Fin N) (Fin N) 𝕜 ↦ RCLike.re (M * B).trace) := fun B ↦
    RCLike.continuous_re.comp ((continuous_id.mul continuous_const).matrix_trace)
  dsimp only [gardingBilin, LinearMap.coe_mk, AddHom.coe_mk]
  refine (continuous_sum _ _ fun a _ ↦ (hre _).smul
    ((continuous_sum _ _ fun b _ ↦ (hre _).smul continuous_const).add
      (continuous_sum _ _ fun s _ ↦ (hre _).neg.smul continuous_const))).add
    (continuous_sum _ _ fun r _ ↦ (hre _).neg.smul
      ((continuous_sum _ _ fun b _ ↦ (hre _).smul continuous_const).add
        (continuous_sum _ _ fun s _ ↦ (hre _).neg.smul continuous_const)))

/-- `casimirOp` commutes with every `ρ g` on `gardingSub`
(`\label{prop:gs-sla-deriv}`). -/
theorem casimir_comm_rep {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) {v : W} (hv : v ∈ gardingSub μ ρ) :
    casimirOp ρ (ρ g v) = ρ g (casimirOp ρ v) := by
  have hconj_twice : ∀ (Z : Matrix (Fin N) (Fin N) 𝕜) (hZ : Z.trace = 0),
      lieDeriv ρ Z hZ (lieDeriv ρ Z hZ (ρ g v)) =
        ρ g (gardingBilin ρ v (g⁻¹.1 * Z * g.1) (g⁻¹.1 * Z * g.1)) := by
    intro Z hZ
    have hZc := trace_conj_zero g hZ
    have h1 := (hasLieDeriv_conj g Z hZ
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hv) _ hZc)).eq_lieDeriv
    have h2 := (hasLieDeriv_conj g Z hZ
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (garding_lieDeriv μ hunit hsc _ hZc hv)) _ hZc)).eq_lieDeriv
    rw [h1, h2, gardingBilin_eval μ hunit hsc hv _ _ hZc hZc]
  unfold casimirOp
  simp_rw [hconj_twice]
  rw [map_add, map_neg, map_sum, map_sum]
  have hinv_eq := casimir_ad_invariant (gardingBilin ρ v) (Matrix.SpecialLinearGroup.toGL g⁻¹)
  have hcoe1 : (Matrix.SpecialLinearGroup.toGL g⁻¹).1 = g⁻¹.1 := rfl
  have hcoe2 : ((Matrix.SpecialLinearGroup.toGL g⁻¹)⁻¹).1 = g.1 := by
    rw [← map_inv, inv_inv]
    rfl
  rw [hcoe1, hcoe2] at hinv_eq
  have hneg_eq : (-(∑ a, gardingBilin ρ v (g⁻¹.1 * (symBasis 𝕜 N a).val * g.1)
          (g⁻¹.1 * (symBasis 𝕜 N a).val * g.1))) +
      (∑ r, gardingBilin ρ v (g⁻¹.1 * (skewBasis 𝕜 N r).val * g.1)
          (g⁻¹.1 * (skewBasis 𝕜 N r).val * g.1)) =
      -(∑ a, gardingBilin ρ v (symBasis 𝕜 N a).val (symBasis 𝕜 N a).val) +
      (∑ r, gardingBilin ρ v (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).val) := by
    calc _ = -((∑ a, gardingBilin ρ v (g⁻¹.1 * (symBasis 𝕜 N a).val * g.1)
            (g⁻¹.1 * (symBasis 𝕜 N a).val * g.1)) -
          (∑ r, gardingBilin ρ v (g⁻¹.1 * (skewBasis 𝕜 N r).val * g.1)
            (g⁻¹.1 * (skewBasis 𝕜 N r).val * g.1))) := by abel
      _ = -((∑ a, gardingBilin ρ v (symBasis 𝕜 N a).val (symBasis 𝕜 N a).val) -
          (∑ r, gardingBilin ρ v (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).val)) :=
          congrArg Neg.neg hinv_eq
      _ = _ := by abel
  have hmap := congrArg (ρ g) hneg_eq
  rw [map_add, map_neg, map_sum, map_sum, map_add, map_neg, map_sum, map_sum] at hmap
  rw [hmap]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [gardingBilin_eval μ hunit hsc hv _ _ (symBasis 𝕜 N a).tr (symBasis 𝕜 N a).tr]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [gardingBilin_eval μ hunit hsc hv _ _ (skewBasis 𝕜 N r).tr (skewBasis 𝕜 N r).tr]

/-- `casimirOp` commutes with the smooth mollifier `mollOp μ ρ r` on `gardingSub`
(`\label{prop:gs-sla-deriv}`). -/
theorem casimir_comm_moll {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {r : ℝ} (hr : 0 < r) {v : W} (hv : v ∈ gardingSub μ ρ) :
    casimirOp ρ (mollOp μ ρ r v) = mollOp μ ρ r (casimirOp ρ v) := by
  obtain ⟨L1, hL1⟩ := garding_isDiffVec μ hunit hsc hv
  have hcont_b : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r g.1) :=
    (contDiff_bumpMat μ r).continuous.comp continuous_subtype_val
  have hsupp_b := compact_bumpMat μ hr
  have hderiv2 : ∀ (Z : Matrix (Fin N) (Fin N) 𝕜) (hZ : Z.trace = 0),
      lieDeriv ρ Z hZ (lieDeriv ρ Z hZ (mollOp μ ρ r v)) =
        ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
          bumpMat μ r g.1 • lieDeriv ρ Z hZ (lieDeriv ρ Z hZ (ρ g v)) ∂μ ∧
      Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        bumpMat μ r g.1 • lieDeriv ρ Z hZ (lieDeriv ρ Z hZ (ρ g v))) μ := by
    intro Z hZ
    have hconj_cont : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        g⁻¹.1 * Z * g.1) :=
      ((cont_sl_val.comp continuous_inv).mul continuous_const).mul cont_sl_val
    have _ : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) 𝕜) := Module.Finite.matrix
    have hF1 : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        ρ g (L1 (g⁻¹.1 * Z * g.1))) :=
      hsc.continuous_comp continuous_id (L1.continuous_of_finiteDimensional.comp hconj_cont)
    have hF2 : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        ρ g (gardingBilin ρ v (g⁻¹.1 * Z * g.1) (g⁻¹.1 * Z * g.1))) :=
      hsc.continuous_comp continuous_id ((continuous_gardingBilin_diag ρ v).comp hconj_cont)
    have h1 := (bump_lieDeriv_int μ hunit hr Z hZ (hsc.continuous_apply v) hF1
      (fun g ↦ hasLieDeriv_conj g Z hZ (hL1 _ _))).eq_lieDeriv
    have h2_pt : ∀ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        HasLieDeriv ρ Z hZ (ρ g (L1 (g⁻¹.1 * Z * g.1)))
          (ρ g (gardingBilin ρ v (g⁻¹.1 * Z * g.1) (g⁻¹.1 * Z * g.1))) := fun g ↦ by
      have hZc := trace_conj_zero g hZ
      rw [← (hL1 _ hZc).eq_lieDeriv, gardingBilin_eval μ hunit hsc hv _ _ hZc hZc]
      exact hasLieDeriv_conj g Z hZ (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (garding_lieDeriv μ hunit hsc _ hZc hv)) _ hZc)
    have h2 := (bump_lieDeriv_int μ hunit hr Z hZ hF1 hF2 h2_pt).eq_lieDeriv
    have heq_fn : ∀ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        ρ g (gardingBilin ρ v (g⁻¹.1 * Z * g.1) (g⁻¹.1 * Z * g.1)) =
          lieDeriv ρ Z hZ (lieDeriv ρ Z hZ (ρ g v)) := fun g ↦ by
      have hfirst : lieDeriv ρ Z hZ (ρ g v) = ρ g (L1 (g⁻¹.1 * Z * g.1)) :=
        (hasLieDeriv_conj g Z hZ (hL1 _ (trace_conj_zero g hZ))).eq_lieDeriv
      rw [hfirst, (h2_pt g).eq_lieDeriv]
    refine ⟨?_, ?_⟩
    · rw [mollOp_def, convOp_def, h1, h2]
      simp_rw [heq_fn]
    · simp_rw [← heq_fn]
      exact (hcont_b.smul hF2).integrable_of_hasCompactSupport hsupp_b.smul_right
  have hneg_int : Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      -∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)), bumpMat μ r g.1 •
        lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ρ g v))) μ :=
    (integrable_sum _ _ fun a _ ↦ (hderiv2 (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr).2).neg
  have hpos_int : Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      ∑ p : Fin (Module.finrank ℝ (SkewLie 𝕜 N)), bumpMat μ r g.1 •
        lieDeriv ρ (skewBasis 𝕜 N p).val (skewBasis 𝕜 N p).tr
          (lieDeriv ρ (skewBasis 𝕜 N p).val (skewBasis 𝕜 N p).tr (ρ g v))) μ :=
    integrable_sum _ _ fun p _ ↦ (hderiv2 (skewBasis 𝕜 N p).val (skewBasis 𝕜 N p).tr).2
  conv_lhs => unfold casimirOp
  simp_rw [fun a ↦ (hderiv2 (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr).1,
    fun p ↦ (hderiv2 (skewBasis 𝕜 N p).val (skewBasis 𝕜 N p).tr).1]
  rw [mollOp_def, convOp_def,
    ← integral_finsetSum _ fun a _ ↦ (hderiv2 (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr).2,
    ← integral_finsetSum _ fun p _ ↦ (hderiv2 (skewBasis 𝕜 N p).val (skewBasis 𝕜 N p).tr).2,
    ← integral_neg, ← integral_add hneg_int hpos_int]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [← casimir_comm_rep μ hunit hsc g hv]
  unfold casimirOp
  rw [smul_add, smul_neg, Finset.smul_sum, Finset.smul_sum]

/-- Quadratic form identity for `casimirOp` on `gardingSub`
(`\label{prop:gs-sla-deriv}`). -/
theorem casimir_inner {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v w : W} (hv : v ∈ gardingSub μ ρ) (hw : w ∈ gardingSub μ ρ) :
    inner ℝ (casimirOp ρ v) w =
      (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v)
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr w)) -
      (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        inner ℝ (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v)
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr w)) := by
  unfold casimirOp
  rw [inner_add_left, inner_neg_left, sum_inner, sum_inner, sub_eq_add_neg]
  have hP : -(∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v)) w) =
      ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        inner ℝ (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v)
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr w) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsk := hasLieDeriv_skew hunit
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (garding_lieDeriv μ hunit hsc (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr hv))
        (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hw)
        (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr)
    linarith
  have hK : (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        inner ℝ (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v)) w) =
      -(∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        inner ℝ (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v)
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr w)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsk := hasLieDeriv_skew hunit
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (garding_lieDeriv μ hunit hsc (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr hv))
        (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hw)
        (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr)
    linarith
  rw [hP, hK]

/-! ### 4. Ground Realization -/

/-- Ground realization exercising `leftDiff` and `isDiffVec_zero` at `N = 3`
(`\label{prop:gs-sla-ground}`). -/
theorem ground_smooth_lie :
    leftDiff (0 : Matrix (Fin 3) (Fin 3) ℝ) (fun _ ↦ (0 : ℝ)) 1 = 0 ∧
    (∀ (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ),
      IsDiffVec ρ 0) :=
  ⟨leftDiff_zero _ _, fun ρ ↦ isDiffVec_zero ρ⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
