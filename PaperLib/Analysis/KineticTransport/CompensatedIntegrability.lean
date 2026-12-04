/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.MongeAmpere.Decomposition
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.OptimalTransport.Brenier

/-!
# Serre's Compensated Integrability Theorem

Pure-formalization under standard Lean axioms of Denis Serre's compensated integrability
inequality for integrable
positive-semidefinite matrix fields on `ℝ^d` (`d ≥ 2`) with measure-valued row divergence, together
with its four-dimensional spacetime specialization, scalar/time-cutoff localization,
boundary-cylinder formulation, and concrete non-vacuity witnesses.

The whole-space proof follows Serre (2019) via Brenier's optimal transport theorem
(`TauCeti.exists_isKantorovichOptimalTransportMap_gradient`), Alexandrov's second-differentiability
theorem (`TauCeti.exists_mongeAmpereMeasure_eq_singularPart_add_withDensity`), mollification of a
globally `1`-Lipschitz convex Brenier potential against a shrinking smooth bump family with
pointwise Hessian convergence at every Aleksandrov point, Fatou's lemma, and the mixed
determinant--trace AM--GM inequality
(`LinearMap.IsPositive.det_mul_det_le_sum_mul_apply_div_card_pow`).

## Main declarations

- Row-divergence pairings and bounds: `rowDivPairing`, `HasRowDivNormLe`, `HasL1RowDiv`,
  `HasL1RowDiv.hasRowDivNormLe`, `HasRowDivNormLe.of_le`, `HasRowDivNormLe.test_bounded`,
  `HasRowDivNormLe.smul_cutoff`, `HasRowDivNormLe.smul_timeCutoff`.
- Pointwise and whole-space compensated integrability: `serreUnitBallVolume`,
  `serreWholeSpaceConst`, `serre_pointwise_amgm_bound`, `serre_compensated_integrability`,
  `serre_compensated_integrability_four`.
- Cylinder formulation for bounded domains: `spacetimeSpatial`, `HasCylinderRowDivAndTraceBound`,
  `SatisfiesCylinderCompensatedIntegrability`, `satisfiesCylinderCompensatedIntegrability_univ`.
- Non-vacuity and sharpness witnesses: `scalarTensor`, `hasL1RowDiv_scalarTensor`,
  `hasRowDivNormLe_scalarTensor`, `exists_nontrivial_serre_witness`, `exists_not_hasRowDivNormLe`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal Gradient NNReal InnerProductSpace

namespace KineticTransport

/-! ### 1. Row-divergence pairings, cutoffs, and distributional bounds -/

section RowDiv

variable {d : ℕ}

/-- The distributional row-divergence pairing
`∫ x, ∑ i, ∑ j, S x i j * (fderiv ℝ ξ x (EuclideanSpace.single j 1) i)` of a matrix field `S`
on `ℝ^d` with a vector field `ξ : ℝ^d → ℝ^d`. -/
def rowDivPairing (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, ∑ i : Fin d, ∑ j : Fin d, S x i j * (fderiv ℝ ξ x (EuclideanSpace.single j 1) i)

theorem rowDivPairing_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    rowDivPairing S ξ =
      ∫ x, ∑ i : Fin d, ∑ j : Fin d, S x i j * (fderiv ℝ ξ x (EuclideanSpace.single j 1) i) := by
  rw [rowDivPairing]

@[simp, grind =]
theorem rowDivPairing_zero_left (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    rowDivPairing (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) ξ = 0 := by
  simp [rowDivPairing_def]

@[simp, grind =]
theorem rowDivPairing_zero_right (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    rowDivPairing S 0 = 0 := by simp [rowDivPairing_def]

/-- Distributional row-divergence total variation bound `‖Div S‖_ℳ ≤ M` on `ℝ^d`: for every
compactly supported `C¹` vector field `ξ : ℝ^d → ℝ^d` with `‖ξ x‖ ≤ 1` everywhere,
`|∫ ∑_{i,j} S_{ij} ∂_j ξ_i| ≤ M`. -/
def HasRowDivNormLe (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    ContDiff ℝ 1 ξ → HasCompactSupport ξ → (∀ x, ‖ξ x‖ ≤ 1) → |rowDivPairing S ξ| ≤ M

theorem hasRowDivNormLe_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (M : ℝ) :
    HasRowDivNormLe S M ↔ 0 ≤ M ∧ ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 ξ → HasCompactSupport ξ → (∀ x, ‖ξ x‖ ≤ 1) → |rowDivPairing S ξ| ≤ M := Iff.rfl

@[simp, grind =]
theorem hasRowDivNormLe_iff {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {M : ℝ} :
    HasRowDivNormLe S M ↔ 0 ≤ M ∧ ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 ξ → HasCompactSupport ξ → (∀ x, ‖ξ x‖ ≤ 1) → |rowDivPairing S ξ| ≤ M := Iff.rfl

/-- Monotonicity of the row-divergence total variation bound in `M`. -/
theorem HasRowDivNormLe.of_le {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {M M' : ℝ} (hS : HasRowDivNormLe S M) (hMM' : M ≤ M') : HasRowDivNormLe S M' :=
  ⟨hS.1.trans hMM', fun ξ hξ hcpt hnorm ↦ (hS.2 ξ hξ hcpt hnorm).trans hMM'⟩

/-- The zero matrix field has zero row-divergence total variation. -/
theorem hasRowDivNormLe_zero :
    HasRowDivNormLe (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) 0 :=
  ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Strong `L¹` distributional row-divergence: `Div S = q` in the sense of distributions on
`ℝ^d`, i.e. `q` is integrable and `∫ ∑_{i,j} S_{ij} ∂_j ξ_i = -∫ ⟪q, ξ⟫` for all compactly
supported `C¹` vector fields `ξ`. -/
def HasL1RowDiv (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Integrable q ∧ ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    ContDiff ℝ 1 ξ → HasCompactSupport ξ → rowDivPairing S ξ = -∫ x, ⟪q x, ξ x⟫_ℝ

theorem hasL1RowDiv_def (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasL1RowDiv S q ↔ Integrable q ∧ ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 ξ → HasCompactSupport ξ → rowDivPairing S ξ = -∫ x, ⟪q x, ξ x⟫_ℝ := Iff.rfl

@[simp, grind =]
theorem hasL1RowDiv_iff {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasL1RowDiv S q ↔ Integrable q ∧ ∀ ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 ξ → HasCompactSupport ξ → rowDivPairing S ξ = -∫ x, ⟪q x, ξ x⟫_ℝ := Iff.rfl

/-- An `L¹` distributional row divergence `Div S = q` gives `‖Div S‖_ℳ ≤ ∫ ‖q‖`. -/
theorem HasL1RowDiv.hasRowDivNormLe {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : HasL1RowDiv S q) :
    HasRowDivNormLe S (∫ x, ‖q x‖) := by
  refine ⟨integral_nonneg fun _ ↦ norm_nonneg _, fun ξ hξ hcpt hnorm ↦ ?_⟩
  rw [h.2 ξ hξ hcpt, abs_neg, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le h.1.norm (Eventually.of_forall fun x ↦
    (norm_inner_le_norm (q x) (ξ x)).trans
      ((mul_le_mul_of_nonneg_left (hnorm x) (norm_nonneg _)).trans_eq (mul_one _)))

private theorem norm_fderiv_single_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)} (j : Fin d) {B : ℝ}
    (hB : ‖fderiv ℝ f x‖ ≤ B) : ‖fderiv ℝ f x (EuclideanSpace.single j 1)‖ ≤ B :=
  ((fderiv ℝ f x).le_opNorm _).trans (by simpa using hB)

private theorem fderiv_smul_apply {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ContDiff ℝ 1 ψ) (hξ : ContDiff ℝ 1 ξ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ ψ y • ξ y) x v = ψ x • fderiv ℝ ξ x v + (fderiv ℝ ψ x v) • ξ x := by
  rw [(((hψ.differentiable one_ne_zero x).hasFDerivAt).fun_smul
    ((hξ.differentiable one_ne_zero x).hasFDerivAt)).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]

private theorem hasFDerivAt_comp_const_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ φ (s • y))
      ((fderiv ℝ φ (s • x)).comp (s • ContinuousLinearMap.id ℝ _)) x :=
  ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul s)

private theorem exists_expanding_cutoff (d : ℕ) :
    ∃ (ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℕ → ℝ),
      (∀ n, ContDiff ℝ 1 (ψ n)) ∧ (∀ n, HasCompactSupport (ψ n)) ∧
      (∀ n x, 0 ≤ ψ n x) ∧ (∀ n x, ψ n x ≤ 1) ∧
      (∀ n, 0 ≤ c n) ∧ (∀ n, c n ≤ c 0) ∧ Tendsto c atTop (𝓝 0) ∧
      (∀ n x, ‖fderiv ℝ (ψ n) x‖ ≤ c n) ∧ (∀ x, Tendsto (fun n ↦ ψ n x) atTop (𝓝 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨D, hD⟩ :=
    ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (χ.hasCompactSupport.fderiv ℝ).norm
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD ⟨0, rfl⟩)
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by positivity
  have hs_lim : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨fun n x ↦ χ (s n • x), fun n ↦ s n * D,
    fun n ↦ (χ.contDiff (n := 1)).comp (contDiff_id.const_smul (s n)),
    fun n ↦ HasCompactSupport.intro (isCompact_closedBall (0 : E) (χ.rOut / s n)) fun x hx ↦
      χ.zero_of_le_dist (by
        rw [mem_closedBall_zero_iff, not_le] at hx
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hs_pos n).le]
        exact ((div_lt_iff₀ (hs_pos n)).1 hx |>.trans_eq (mul_comm _ _)).le),
    fun _ _ ↦ χ.nonneg, fun _ _ ↦ χ.le_one, fun n ↦ mul_nonneg (hs_pos n).le hD0,
    fun n ↦ mul_le_mul_of_nonneg_right
      ((inv_le_one_of_one_le₀ (by linarith)).trans_eq (by simp [s])) hD0,
    by simpa using hs_lim.mul_const D, fun n x ↦ ?_, fun x ↦ ?_⟩
  · rw [(hasFDerivAt_comp_const_smul (χ.contDiff (n := 1)) (s n) x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hs_pos n).le hD0) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    refine ((fderiv ℝ χ _).le_opNorm _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hs_pos n).le, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hD ⟨s n • x, rfl⟩) (norm_nonneg v)) (hs_pos n).le
  · have h := (χ.continuous.tendsto 0).comp (show Tendsto (fun n ↦ s n • x) atTop (𝓝 0) by
      simpa using hs_lim.smul_const x)
    rwa [χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)] at h

private theorem integrable_rowDiv_integrand
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_int : ∀ i j, Integrable fun x ↦ S x i j)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hξ : ContDiff ℝ 1 ξ)
    {B : ℝ} (hξB : ∀ x, ‖fderiv ℝ ξ x‖ ≤ B) :
    Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      S x i j * (fderiv ℝ ξ x (EuclideanSpace.single j 1) i)) volume :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    Integrable.mono' ((hS_int i j).abs.const_mul B)
      ((hS_int i j).aestronglyMeasurable.mul
        (((EuclideanSpace.proj i).continuous.comp
          ((hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
          ((PiLp.norm_apply_le _ i).trans (norm_fderiv_single_le j (hξB x))))
          (abs_nonneg _)).trans_eq (mul_comm _ _))

private theorem integrable_abs_mul_fderiv_single
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_int : ∀ i j, Integrable fun x ↦ S x i j)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {C : ℝ} (hψC : ∀ x, ‖fderiv ℝ ψ x‖ ≤ C) :
    Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      |S x i j| * |fderiv ℝ ψ x (EuclideanSpace.single j 1)|) volume :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    Integrable.mono' ((hS_int i j).abs.const_mul C)
      ((hS_int i j).abs.aestronglyMeasurable.mul
        (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
          (norm_fderiv_single_le j (hψC x))) (abs_nonneg _)).trans_eq (mul_comm _ _))

private theorem rowDiv_smul_integrand_eq
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hξ : ContDiff ℝ 1 ξ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, ∑ j : Fin d, (ψ x • S x) i j * (fderiv ℝ ξ x (EuclideanSpace.single j 1) i)) =
      (∑ i : Fin d, ∑ j : Fin d,
        S x i j * (fderiv ℝ (fun y ↦ ψ y • ξ y) x (EuclideanSpace.single j 1) i)) -
      (∑ i : Fin d, ∑ j : Fin d,
        S x i j * (fderiv ℝ ψ x (EuclideanSpace.single j 1) * ξ x i)) := by
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_smul_apply hψ hξ x (EuclideanSpace.single j 1),
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Product rule for the row-divergence bound under a smooth scalar cutoff `ψ : ℝ^d → [0, 1]` with
bounded derivative: `‖Div (ψ S)‖_ℳ ≤ M + ∫ ∑_{i,j} |S_{ij}| * |∂_j ψ|`. -/
theorem HasRowDivNormLe.smul_cutoff {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {M K : ℝ} (hS_int : ∀ i j, Integrable fun x ↦ S x i j) (hS_div : HasRowDivNormLe S M)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1) {C : ℝ} (hψC : ∀ x, ‖fderiv ℝ ψ x‖ ≤ C)
    (hK : ∫ x, ∑ i : Fin d, ∑ j : Fin d,
      |S x i j| * |fderiv ℝ ψ x (EuclideanSpace.single j 1)| ≤ K) :
    HasRowDivNormLe (fun x ↦ ψ x • S x) (M + K) := by
  have hK0 : 0 ≤ K := (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hK
  rw [hasRowDivNormLe_iff]
  refine ⟨add_nonneg hS_div.1 hK0, fun ξ hξ hξc hξ1 ↦ ?_⟩
  have hη_cd : ContDiff ℝ 1 (fun x ↦ ψ x • ξ x) := hψ.smul hξ
  have hη_cpt : HasCompactSupport (fun x ↦ ψ x • ξ x) :=
    HasCompactSupport.intro hξc fun _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have hmain : |rowDivPairing S (fun x ↦ ψ x • ξ x)| ≤ M :=
    hS_div.2 (fun x ↦ ψ x • ξ x) hη_cd hη_cpt fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hψ0 x)]
      exact (mul_le_mul (hψ1 x) (hξ1 x) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  obtain ⟨Bη, hBη⟩ := (hη_cd.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (hη_cpt.fderiv ℝ).norm
  have hη_int := integrable_rowDiv_integrand hS_int hη_cd fun x ↦ hBη ⟨x, rfl⟩
  have hdom := integrable_abs_mul_fderiv_single hS_int hψ hψC
  have herr_le : ∀ x, ‖∑ i : Fin d, ∑ j : Fin d,
      S x i j * (fderiv ℝ ψ x (EuclideanSpace.single j 1) * ξ x i)‖ ≤
        ∑ i : Fin d, ∑ j : Fin d, |S x i j| * |fderiv ℝ ψ x (EuclideanSpace.single j 1)| :=
    fun x ↦ (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hξi : |ξ x i| ≤ 1 :=
          (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ i).trans (hξ1 x))
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hξi (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
  have herr_int : Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      S x i j * (fderiv ℝ ψ x (EuclideanSpace.single j 1) * ξ x i)) volume :=
    Integrable.mono' hdom
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (hS_int i j).aestronglyMeasurable.mul
            ((((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((EuclideanSpace.proj i).continuous.comp hξ.continuous)).aestronglyMeasurable))
      (Eventually.of_forall herr_le)
  have hpair_eq : rowDivPairing (fun x ↦ ψ x • S x) ξ = rowDivPairing S (fun x ↦ ψ x • ξ x) -
      ∫ x, ∑ i : Fin d, ∑ j : Fin d,
        S x i j * (fderiv ℝ ψ x (EuclideanSpace.single j 1) * ξ x i) := by
    rw [rowDivPairing_def, rowDivPairing_def, ← integral_sub hη_int herr_int]
    exact integral_congr_ae (Eventually.of_forall (rowDiv_smul_integrand_eq S hψ hξ))
  rw [hpair_eq]
  exact (abs_sub _ _).trans (add_le_add hmain <| (Real.norm_eq_abs _).symm.trans_le <|
    (norm_integral_le_of_norm_le hdom (Eventually.of_forall herr_le)).trans hK)

/-- If `S` is entrywise integrable and satisfies `HasRowDivNormLe S M`, then
`|rowDivPairing S ξ| ≤ M` extends by spatial cutoffs to every `C¹` vector field `ξ` with
`‖ξ x‖ ≤ 1` and uniformly bounded `fderiv ℝ ξ`. -/
theorem HasRowDivNormLe.test_bounded {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {M : ℝ} (hS : HasRowDivNormLe S M) (hSint : ∀ i j, Integrable fun x ↦ S x i j)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hξ : ContDiff ℝ 1 ξ)
    (hξ1 : ∀ x, ‖ξ x‖ ≤ 1) {B : ℝ} (hξB : ∀ x, ‖fderiv ℝ ξ x‖ ≤ B) :
    |rowDivPairing S ξ| ≤ M := by
  obtain ⟨ψ, c, hψ_cd, hψ_cpt, hψ0, hψ1, hc0, hc_le, hc_lim, hψ_fd, hψ_lim⟩ :=
    exists_expanding_cutoff d
  let ξn : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun n x ↦ ψ n x • ξ x
  have hξn_cd : ∀ n, ContDiff ℝ 1 (ξn n) := fun n ↦ (hψ_cd n).smul hξ
  have hfderiv_ξn : ∀ n x j, fderiv ℝ (ξn n) x (EuclideanSpace.single j 1) =
      ψ n x • fderiv ℝ ξ x (EuclideanSpace.single j 1) +
        (fderiv ℝ (ψ n) x (EuclideanSpace.single j 1)) • ξ x :=
    fun n x j ↦ fderiv_smul_apply (hψ_cd n) hξ x (EuclideanSpace.single j 1)
  have hBound : ∀ n x,
      ‖∑ i : Fin d, ∑ j : Fin d, S x i j * (fderiv ℝ (ξn n) x (EuclideanSpace.single j 1) i)‖ ≤
        (B + c 0) * ∑ i : Fin d, ∑ j : Fin d, |S x i j| := fun n x ↦ by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, hfderiv_ξn n x j]
    refine (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le <|
      (PiLp.norm_apply_le _ i).trans <| (norm_add_le _ _).trans <| add_le_add ?_ ?_)
      (abs_nonneg _)).trans_eq (mul_comm _ _)
    · rw [norm_smul, Real.norm_of_nonneg (hψ0 n x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ1 n x)).trans
        (norm_fderiv_single_le j (hξB x))
    · rw [norm_smul]
      exact (mul_le_mul ((norm_fderiv_single_le j (hψ_fd n x)).trans (hc_le n))
        (hξ1 x) (norm_nonneg _) (hc0 0)).trans_eq (mul_one _)
  have hIntTendsto : Tendsto (fun n ↦ rowDivPairing S (ξn n)) atTop (𝓝 (rowDivPairing S ξ)) := by
    simp_rw [rowDivPairing_def]
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (hSint i j).aestronglyMeasurable.mul (((EuclideanSpace.proj i).continuous.comp
            (((hξn_cd n).continuous_fderiv one_ne_zero).clm_apply
              continuous_const)).aestronglyMeasurable))
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hSint i j).abs).const_mul _)
      (fun n ↦ Eventually.of_forall (hBound n)) (Eventually.of_forall fun x ↦
        tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul <| by
          simp_rw [hfderiv_ξn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h0 : Tendsto (fun n ↦ fderiv ℝ (ψ n) x (EuclideanSpace.single j 1))
              atTop (𝓝 0) := squeeze_zero_norm (fun n ↦ norm_fderiv_single_le j (hψ_fd n x)) hc_lim
          simpa using ((hψ_lim x).mul_const _).add (h0.mul_const (ξ x i)))
  exact le_of_tendsto (continuous_abs.tendsto _ |>.comp hIntTendsto)
    (Eventually.of_forall fun n ↦ hS.2 (ξn n) (hξn_cd n) (hψ_cpt n).smul_right fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hψ0 n x)]
      exact (mul_le_mul (hψ1 n x) (hξ1 x) (norm_nonneg _) zero_le_one).trans_eq (mul_one _))

end RowDiv

/-! ### 2. Explicit constants and pointwise Serre--Brenier AM--GM bound -/

section PointwiseAMGM

variable {d : ℕ}

/-- The Euclidean volume `|B_1|` of the unit ball in `ℝ^d` as a real number. -/
def serreUnitBallVolume (d : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

theorem serreUnitBallVolume_def (d : ℕ) :
    serreUnitBallVolume d =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  rw [serreUnitBallVolume]

/-- For every `d : ℕ`, the unit ball in `ℝ^d` has strictly positive finite Lebesgue volume. -/
theorem serreUnitBallVolume_pos (d : ℕ) : 0 < serreUnitBallVolume d := by
  rw [serreUnitBallVolume_def]
  exact ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    measure_closedBall_lt_top.ne

/-- The sharp Serre whole-space constant `(d^d * |B_1|)^{-1/(d-1)}` on `ℝ^d`. -/
def serreWholeSpaceConst (d : ℕ) : ℝ :=
  (((d : ℝ) ^ d) * serreUnitBallVolume d)⁻¹ ^ ((1 : ℝ) / ((d : ℝ) - 1))

theorem serreWholeSpaceConst_def (d : ℕ) :
    serreWholeSpaceConst d =
      (((d : ℝ) ^ d) * serreUnitBallVolume d)⁻¹ ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
  rw [serreWholeSpaceConst]

/-- Serre's whole-space compensated integrability constant is strictly positive for `d ≥ 1`. -/
theorem serreWholeSpaceConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < serreWholeSpaceConst d := by
  rw [serreWholeSpaceConst_def]
  exact Real.rpow_pos_of_pos
    (inv_pos.2 (mul_pos (pow_pos (Nat.cast_pos.2 hd) d) (serreUnitBallVolume_pos d))) _

/-- In dimension `4`, the unit ball has volume `π^2 / 2`. -/
theorem serreUnitBallVolume_four : serreUnitBallVolume 4 = Real.pi ^ 2 / 2 := by
  rw [serreUnitBallVolume_def, InnerProductSpace.volume_closedBall_of_dim_even
    (E := EuclideanSpace ℝ (Fin 4)) (k := 2) (by simp) 0 1,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num

/-- In dimension `4`, Serre's sharp constant equals `(128 * π^2)⁻¹ ^ (1/3)`. -/
theorem serreWholeSpaceConst_four :
    serreWholeSpaceConst 4 = (128 * Real.pi ^ 2)⁻¹ ^ ((1 : ℝ) / 3) := by
  rw [serreWholeSpaceConst_def, serreUnitBallVolume_four]
  congr 1; · congr 1; ring
  · norm_num

/-- **Pointwise Serre--Brenier AM--GM inequality.** For `d ≥ 2`, `A ⪰ 0`, a positive operator
`T` on `ℝ^d`, and positive scalars `vol, I > 0` satisfying `det T = (vol / I) * (det A)^{1/(d-1)}`,
we have `(vol / I)^{1/d} * (det A)^{1/(d-1)} ≤ (1/d) * ∑_{i,j} A_{ij} (T e_j)_i`. -/
theorem serre_pointwise_amgm_bound (hd : 2 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} (hT : T.IsPositive)
    {vol I : ℝ} (hvol : 0 < vol) (hI : 0 < I)
    (hMA : LinearMap.det T = (vol / I) * (A.det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) :
    (vol / I) ^ ((1 : ℝ) / (d : ℝ)) * (A.det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      (∑ i : Fin d, ∑ j : Fin d, A i j * T (EuclideanSpace.single j 1) i) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hmul : LinearMap.det T * A.det ≤
      ((∑ i : Fin d, ∑ j : Fin d, A i j * T (EuclideanSpace.single j 1) i) / (d : ℝ)) ^ d := by
    simpa [Fintype.card_fin] using hT.det_mul_det_le_sum_mul_apply_div_card_pow hA
  have hpow : ((vol / I) ^ ((1 : ℝ) / (d : ℝ)) * (A.det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ d =
      LinearMap.det T * A.det := by
    rw [mul_pow, hMA, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hvol hI).le,
      show (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 by field_simp, Real.rpow_one, mul_assoc]
    congr 1
    by_cases h0 : A.det = 0
    · rw [h0, Real.zero_rpow (by positivity), zero_pow (by omega), zero_mul]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hA.det_nonneg, ← Real.rpow_add_one h0]
      congr 1; field_simp; ring
  exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0)
    (div_nonneg (hT.sum_mul_apply_nonneg hA) hd_pos.le) (hpow.trans_le hmul)

end PointwiseAMGM

/-! ### 3. Mollification of a convex gradient and pointwise convergence at Aleksandrov points -/

section MollifierAlexandrov

variable {d : ℕ}

private theorem integral_fderiv_smul_neg_linear
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφ1 : ∫ y, φ y = 1) (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, (fderiv ℝ φ y v) • (-H y) = H v := by
  have hneg : ∀ y, fderiv ℝ (fun z ↦ -H z) y v = -H v := fun y ↦ by
    rw [(H.hasFDerivAt (x := y)).fun_neg.fderiv]; simp
  have hfg' : Integrable (fun y ↦ φ y • fderiv ℝ (fun z ↦ -H z) y v) volume := by
    rw [show (fun y ↦ φ y • fderiv ℝ (fun z ↦ -H z) y v) = fun y ↦ φ y • (-H v) from
      funext fun y ↦ by rw [hneg y]]
    exact (hφ.continuous.smul continuous_const).integrable_of_hasCompactSupport hφc.smul_right
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    ((((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
      H.continuous.neg).integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) v).smul_right)
    hfg' ((hφ.continuous.smul H.continuous.neg).integrable_of_hasCompactSupport hφc.smul_right)
    (fun y _ ↦ hφ.differentiable one_ne_zero y) (fun y _ ↦ H.differentiableAt.neg)
  have hEq : (∫ y, φ y • fderiv ℝ (fun z ↦ -H z) y v) = -H v := by
    rw [show (fun y ↦ φ y • fderiv ℝ (fun z ↦ -H z) y v) = fun y ↦ φ y • (-H v) from
      funext fun y ↦ by rw [hneg y], integral_smul_const, hφ1, one_smul]
  rw [hEq] at hibp
  exact (neg_inj.1 hibp).symm

private theorem mul_integral_norm_fderiv_shrinking_eq (n : ℕ) :
    ((n : ℝ) + 1)⁻¹ *
        ∫ y, ‖fderiv ℝ ((ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d)))
          zero_lt_one n).normed volume) y‖ =
      ∫ z, ‖fderiv ℝ ((ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d)))
        zero_lt_one 0).normed volume) z‖ := by
  let S : ℝ := (n : ℝ) + 1
  have hS : 0 < S := by positivity
  have hSd : (0 : ℝ) < S ^ d := pow_pos hS d
  let ρn := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) zero_lt_one n
  let ρ0 := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) zero_lt_one 0
  have hpt : ∀ t : EuclideanSpace ℝ (Fin d), (ρn t : ℝ) = (ρ0 (S • t) : ℝ) := fun t ↦ by
    simpa [ρn, ρ0, S] using ContDiffBump.shrinking_apply_eq
      (E := EuclideanSpace ℝ (Fin d)) zero_lt_one n t
  have hI : ∫ t, (ρn t : ℝ) = (S ^ d)⁻¹ * ∫ s, (ρ0 s : ℝ) := by
    rw [show (fun t ↦ (ρn t : ℝ)) = fun t ↦ (ρ0 (S • t) : ℝ) from funext hpt,
      Measure.integral_comp_smul_of_nonneg volume _ S (hR := hS.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
  have hnormed : (ρn.normed volume) = fun t ↦ S ^ d * ρ0.normed volume (S • t) := by
    ext t; rw [ContDiffBump.normed_def, ContDiffBump.normed_def, hI, hpt t]
    field_simp [ρ0.integral_pos.ne', hSd.ne']
  have hnorm_eq : (fun y ↦ ‖fderiv ℝ (ρn.normed volume) y‖) =
      fun y ↦ (S ^ d * S) * ‖fderiv ℝ (ρ0.normed volume) (S • y)‖ := funext fun t ↦ by
    have hf : fderiv ℝ (ρn.normed volume) t =
        (S ^ d * S) • fderiv ℝ (ρ0.normed volume) (S • t) := by
      rw [hnormed, ((hasFDerivAt_comp_const_smul ρ0.contDiff_normed S t).const_mul (S ^ d)).fderiv]
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul]; ring
    rw [hf, norm_smul, Real.norm_of_nonneg (by positivity)]
  change S⁻¹ * ∫ y, ‖fderiv ℝ (ρn.normed volume) y‖ = ∫ z, ‖fderiv ℝ (ρ0.normed volume) z‖
  rw [hnorm_eq, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun z ↦ ‖fderiv ℝ (ρ0.normed volume) z‖) S (hR := hS.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp [hS.ne', hSd.ne']

private theorem locallyIntegrable_of_norm_le {F : Type*} [NormedAddCommGroup F]
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) : LocallyIntegrable g volume := fun x ↦ by
  refine ⟨Metric.closedBall x 1, closedBall_mem_nhds x zero_lt_one, ?_⟩
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact (MemLp.of_bound hg.restrict C (Eventually.of_forall hC)).integrable one_le_two

private theorem tendsto_fderiv_mollified_gradient
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG_meas : AEStronglyMeasurable G volume) (hG_bdd : ∀ y, ‖G y‖ ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hAlex : ∀ ε > 0, ∃ δ > 0, ∀ᵐ y ∂volume, y ∈ Metric.ball x δ →
      ‖G y - G x - H (y - x)‖ ≤ ε * ‖y - x‖)
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ fderiv ℝ (((ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d)))
        zero_lt_one n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x v)
      atTop (𝓝 (H v)) := by
  have hG_loc := locallyIntegrable_of_norm_le hG_meas hG_bdd
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking zero_lt_one
  let C0 : ℝ := ∫ z, ‖fderiv ℝ ((ρ 0).normed volume) z‖
  have hC0 : 0 ≤ C0 := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_atTop]; intro η hη
  set ε : ℝ := η / (2 * ((C0 + 1) * (‖v‖ + 1)))
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hδ_ae⟩ := hAlex ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hrn_lt : ((n : ℝ) + 1)⁻¹ < δ :=
    (inv_lt_comm₀ (by positivity) hδ).2 (lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn))
  let φ := (ρ n).normed volume
  have hφ_cd : ContDiff ℝ 1 φ := (ρ n).contDiff_normed
  have hφ_cpt : HasCompactSupport φ := (ρ n).hasCompactSupport_normed
  have hDφ_cont : Continuous fun y ↦ fderiv ℝ φ y v :=
    (hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDφ_cpt : HasCompactSupport fun y ↦ fderiv ℝ φ y v := hφ_cpt.fderiv_apply (𝕜 := ℝ) v
  have hfderiv_eq : fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x v =
      ∫ y, (fderiv ℝ φ y v) • G (x - y) := by
    rw [← convolution_flip,
      hφ_cpt.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hG_loc hφ_cd x v,
      convolution_def]
    have hsub := integral_sub_left_eq_self (fun y ↦ (fderiv ℝ φ y v) • G (x - y)) volume x
    simp only [sub_sub_cancel] at hsub
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] using hsub
  have hInt1 : Integrable fun y ↦ (fderiv ℝ φ y v) • G (x - y) :=
    Integrable.mono' (hDφ_cont.norm.integrable_of_hasCompactSupport hDφ_cpt.norm)
      (hDφ_cont.aestronglyMeasurable.smul (hG_meas.comp_quasiMeasurePreserving
        (volume.measurePreserving_sub_left x).quasiMeasurePreserving))
      (Eventually.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hG_bdd (x - y)) (abs_nonneg _)).trans_eq (mul_one _))
  have hInt2 : Integrable fun y ↦ (fderiv ℝ φ y v) • G x :=
    (hDφ_cont.smul continuous_const).integrable_of_hasCompactSupport hDφ_cpt.smul_right
  have hInt3 : Integrable fun y ↦ (fderiv ℝ φ y v) • (-H y) :=
    (hDφ_cont.smul H.continuous.neg).integrable_of_hasCompactSupport hDφ_cpt.smul_right
  have hdiff : fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x v - H v =
      ∫ y, (fderiv ℝ φ y v) • (G (x - y) - G x - H (-y)) := by
    rw [hfderiv_eq, ← integral_fderiv_smul_neg_linear hφ_cd hφ_cpt (ρ n).integral_normed H v]
    have hzero : ∫ y, (fderiv ℝ φ y v) • G x = 0 := by
      rw [integral_smul_const, TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        hφ_cd hφ_cpt v, zero_smul]
    calc (∫ y, (fderiv ℝ φ y v) • G (x - y)) - ∫ y, (fderiv ℝ φ y v) • (-H y)
        = ((∫ y, (fderiv ℝ φ y v) • G (x - y)) - ∫ y, (fderiv ℝ φ y v) • G x) -
            ∫ y, (fderiv ℝ φ y v) • (-H y) := by rw [hzero, sub_zero]
      _ = (∫ y, ((fderiv ℝ φ y v) • G (x - y) - (fderiv ℝ φ y v) • G x)) -
            ∫ y, (fderiv ℝ φ y v) • (-H y) := by rw [← integral_sub hInt1 hInt2]
      _ = ∫ y, (((fderiv ℝ φ y v) • G (x - y) - (fderiv ℝ φ y v) • G x) -
            (fderiv ℝ φ y v) • (-H y)) := (integral_sub (hInt1.sub hInt2) hInt3).symm
      _ = ∫ y, (fderiv ℝ φ y v) • (G (x - y) - G x - H (-y)) :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [map_neg, smul_sub, smul_sub])
  rw [dist_eq_norm, hdiff]
  have hDom : Integrable fun y ↦ (ε * ((n : ℝ) + 1)⁻¹ * ‖v‖) * ‖fderiv ℝ φ y‖ :=
    (((hφ_cd.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
      (hφ_cpt.fderiv ℝ).norm).const_mul _
  have hle : ‖∫ y, (fderiv ℝ φ y v) • (G (x - y) - G x - H (-y))‖ ≤
      ∫ y, (ε * ((n : ℝ) + 1)⁻¹ * ‖v‖) * ‖fderiv ℝ φ y‖ := by
    refine norm_integral_le_of_norm_le hDom ?_
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hδ_ae] with y hy
    by_cases hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)⁻¹
    · have hy_norm : ‖y‖ ≤ ((n : ℝ) + 1)⁻¹ := by simpa using hmem
      have herr := hy (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
                          exact hy_norm.trans_lt hrn_lt)
      simp only [sub_sub_cancel_left, norm_neg] at herr
      rw [norm_smul, Real.norm_eq_abs]
      have hDv : |fderiv ℝ φ y v| ≤ ‖fderiv ℝ φ y‖ * ‖v‖ :=
        (Real.norm_eq_abs _).symm.trans_le ((fderiv ℝ φ y).le_opNorm v)
      calc |fderiv ℝ φ y v| * ‖G (x - y) - G x - H (-y)‖
          ≤ (‖fderiv ℝ φ y‖ * ‖v‖) * (ε * ‖y‖) :=
            mul_le_mul hDv herr (norm_nonneg _) (by positivity)
        _ ≤ (‖fderiv ℝ φ y‖ * ‖v‖) * (ε * ((n : ℝ) + 1)⁻¹) := by gcongr
        _ = (ε * ((n : ℝ) + 1)⁻¹ * ‖v‖) * ‖fderiv ℝ φ y‖ := by ring
    · have hnot : y ∉ tsupport φ := by
        rw [(ρ n).tsupport_normed_eq, ContDiffBump.rOut_shrinking, one_div]; exact hmem
      rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply, zero_smul, norm_zero]; positivity
  calc ‖∫ y, (fderiv ℝ φ y v) • (G (x - y) - G x - H (-y))‖
      ≤ ∫ y, (ε * ((n : ℝ) + 1)⁻¹ * ‖v‖) * ‖fderiv ℝ φ y‖ := hle
    _ = ε * ‖v‖ * (((n : ℝ) + 1)⁻¹ * ∫ y, ‖fderiv ℝ φ y‖) := by rw [integral_const_mul]; ring
    _ = ε * ‖v‖ * C0 := by rw [mul_integral_norm_fderiv_shrinking_eq n]
    _ ≤ ε * (‖v‖ + 1) * (C0 + 1) := by have := norm_nonneg v; nlinarith
    _ = η / 2 := by
        dsimp [ε]; have h1 : (0 : ℝ) < C0 + 1 := by linarith
        have h2 : (0 : ℝ) < ‖v‖ + 1 := by positivity
        field_simp [h1.ne', h2.ne']
    _ < η := half_lt_self hη

private theorem mollified_convex_properties
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_conv : ConvexOn ℝ univ w)
    (hw_lip : LipschitzWith 1 w) (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    let φ := ρ.normed volume
    let wφ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w
    let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ if ‖∇ w x‖ ≤ 1 then ∇ w x else 0
    ContDiff ℝ 1 (∇ wφ) ∧ (∀ x, ‖∇ wφ x‖ ≤ 1) ∧ (∃ B : ℝ, ∀ x, ‖fderiv ℝ (∇ wφ) x‖ ≤ B) ∧
    (∀ x, (fderiv ℝ (∇ wφ) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)).IsPositive) ∧
    ∇ wφ = φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G := by
  let E := EuclideanSpace ℝ (Fin d)
  intro φ wφ G
  have hw_loc : LocallyIntegrable w volume := hw_lip.continuous.locallyIntegrable
  have hφ_cd : ContDiff ℝ ∞ φ := ρ.contDiff_normed
  have hφ_cpt : HasCompactSupport φ := ρ.hasCompactSupport_normed
  have hwφ_smooth : ContDiff ℝ ∞ wφ :=
    hφ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd hw_loc
  have hgrad_cd : ContDiff ℝ 1 (∇ wφ) :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff (n := 1)).comp
      (hwφ_smooth.fderiv_right (m := 1) (by simp))
  have hwφ_conv : ConvexOn ℝ univ wφ := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hInt : ∀ z : E, Integrable fun t ↦ φ t * w (z - t) := fun z ↦
      (hφ_cpt.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd.continuous
        hw_loc z).integrable
    simp only [wφ, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt x).const_mul a) ((hInt y).const_mul b)]
    refine integral_mono (hInt (a • x + b • y))
      (((hInt x).const_mul a).add ((hInt y).const_mul b)) fun t ↦ ?_
    rw [show (a • x + b • y) - t = a • (x - t) + b • (y - t) by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]]
    exact (mul_le_mul_of_nonneg_left (hw_conv.2 (mem_univ _) (mem_univ _) ha hb hab)
      (ρ.nonneg_normed t)).trans_eq (by ring)⟩
  have hG_bdd : ∀ x, ‖G x‖ ≤ 1 := fun x ↦ by dsimp [G]; split_ifs with h <;> [exact h; simp]
  have hG_loc : LocallyIntegrable G volume := locallyIntegrable_of_norm_le
    ((TauCeti.measurable_gradient w).ite
      (measurableSet_le (TauCeti.measurable_gradient w).norm measurable_const)
      measurable_const).aestronglyMeasurable hG_bdd
  have hgrad_eq : ∇ wφ = φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G := by
    ext x i
    have hconv_int : Integrable fun t ↦ φ t • G (x - t) :=
      (hφ_cpt.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ_cd.continuous
        hG_loc x).integrable
    have hinner : ⟪∇ wφ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        ⟪(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ :=
      calc ⟪∇ wφ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ
          = fderiv ℝ wφ x (EuclideanSpace.single i 1) := by
            rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
        _ = (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              fun y ↦ lineDeriv ℝ w y (EuclideanSpace.single i 1)) x :=
            LipschitzWith.fderiv_normed_convolution_apply hw_lip ρ x (EuclideanSpace.single i 1)
        _ = ⟪(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x,
              EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
            rw [convolution_def, convolution_def, real_inner_comm]
            simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
            rw [← innerSL_apply_apply (𝕜 := ℝ),
              ← ContinuousLinearMap.integral_comp_comm _ hconv_int]
            simp only [innerSL_apply_apply, real_inner_smul_right]
            refine integral_congr_ae ?_
            filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
              hw_lip.ae_differentiableAt] with t ht
            have hnorm : ‖∇ w (x - t)‖ ≤ 1 := by
              rw [gradient, LinearIsometryEquiv.norm_map]
              exact (norm_fderiv_le_of_lipschitz ℝ hw_lip).trans_eq NNReal.coe_one
            rw [show G (x - t) = ∇ w (x - t) from ite_eq_left_iff.2 fun h ↦ absurd hnorm h,
              real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient,
              ht.lineDeriv_eq_fderiv]
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, one_mul, one_mul]
      at hinner
    exact hinner
  refine ⟨hgrad_cd, fun x ↦ ?_, ⟨∫ y, ‖fderiv ℝ φ y‖, fun x ↦ by
      rw [hgrad_eq]
      simpa using hφ_cpt.norm_fderiv_convolution_left_le (ρ.contDiff_normed (n := 1))
        hG_loc hG_bdd x⟩,
    fun x ↦ hwφ_conv.isPositive_of_hasFDerivAt_gradient univ_mem
      (Eventually.of_forall fun y ↦ hwφ_smooth.differentiable (by simp) y)
      (hgrad_cd.differentiable one_ne_zero x).hasFDerivAt, hgrad_eq⟩
  rw [hgrad_eq, convolution_def]
  exact (norm_integral_le_of_norm_le (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cpt)
    (Eventually.of_forall fun t ↦ by
      simp only [ContinuousLinearMap.lsmul_apply]
      rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
      exact (mul_le_mul_of_nonneg_left (hG_bdd (x - t)) (ρ.nonneg_normed t)).trans_eq
        (mul_one _))).trans_eq ρ.integral_normed

end MollifierAlexandrov

/-! ### 4. Serre's Compensated Integrability Theorem on `ℝ^d` (under standard Lean axioms) -/

section SerreWholeSpace

variable {d : ℕ}

private theorem exists_lipschitz_brenier_potential (hd : 2 ≤ d)
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hS_psd : ∀ᵐ x ∂volume, (S x).PosSemidef)
    (hg_int : Integrable fun x ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
    (hg_cpt : HasCompactSupport fun x ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
    (hI_pos : 0 < ∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) :
    let E := EuclideanSpace ℝ (Fin d)
    let I : ℝ := ∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))
    let vol : ℝ := serreUnitBallVolume d
    ∃ (v : E → EReal) (H : E → E →L[ℝ] E),
      Convex ℝ {p : E × ℝ | v p.1 ≤ p.2} ∧ (∀ x, v x ≠ ⊥) ∧ (∀ x, v x ≠ ⊤) ∧
      ConvexOn ℝ univ (fun x ↦ (v x).toReal) ∧ LipschitzWith 1 (fun x ↦ (v x).toReal) ∧
      (∀ x, TauCeti.subdifferential (innerₗ E) v x ⊆ Metric.closedBall 0 1) ∧
      (∀ᵐ x ∂volume, (H x).IsPositive ∧ ∀ ε > 0, ∀ᶠ x' in 𝓝 x,
        ∀ y' ∈ TauCeti.subdifferential (innerₗ E) v x',
          ‖y' - ∇ (fun z ↦ (v z).toReal) x - H x (x' - x)‖ ≤ ε * ‖x' - x‖) ∧
      (∀ᵐ x ∂volume,
        (vol / I) ^ ((1 : ℝ) / (d : ℝ)) * ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
          (∑ i : Fin d, ∑ j : Fin d, S x i j * (H x (EuclideanSpace.single j 1) i)) / (d : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  set I : ℝ := ∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  set vol : ℝ := serreUnitBallVolume d
  have hvol_pos : 0 < vol := serreUnitBallVolume_pos d
  let g₀_real : E → ℝ := fun x ↦ I⁻¹ * ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  have hg₀_nonneg : ∀ᵐ x ∂volume, 0 ≤ g₀_real x :=
    hS_psd.mono fun _ hx ↦ mul_nonneg (inv_nonneg.2 hI_pos.le) (Real.rpow_nonneg hx.det_nonneg _)
  have hg₀_int : Integrable g₀_real volume := hg_int.const_mul I⁻¹
  let μ : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (g₀_real x)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg₀_int hg₀_nonneg,
      show ∫ x, g₀_real x = 1 by
        dsimp [g₀_real]; rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne'],
      ENNReal.ofReal_one]⟩
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  let K : Set E := Metric.closedBall 0 1
  let g₁ : E → ℝ≥0∞ := K.indicator fun _ ↦ ENNReal.ofReal vol⁻¹
  have hg₁_meas : Measurable g₁ := measurable_const.indicator isClosed_closedBall.measurableSet
  let ν : Measure E := volume.withDensity g₁
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const,
      ENNReal.ofReal_inv_of_pos hvol_pos,
      show volume K = ENNReal.ofReal vol by
        dsimp [K, vol]; rw [serreUnitBallVolume_def]
        exact (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hvol_pos).ne' ENNReal.ofReal_ne_top]⟩
  have hνK : ν Kᶜ = 0 := by
    rw [withDensity_apply _ isClosed_closedBall.measurableSet.compl,
      setLIntegral_eq_zero_iff' isClosed_closedBall.measurableSet.compl
        hg₁_meas.aemeasurable.restrict]
    exact Eventually.of_forall fun _ hy ↦ Set.indicator_of_notMem hy _
  have hμ_fin : TauCeti.HasFiniteMoment 2 μ := by
    let gFun : E → ℝ := fun x ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))
    have hnull : μ (tsupport gFun)ᶜ = 0 := by
      rw [withDensity_apply _ (isClosed_tsupport gFun).measurableSet.compl,
        setLIntegral_eq_zero_iff' (isClosed_tsupport gFun).measurableSet.compl
          hg₀_int.aemeasurable.ennreal_ofReal.restrict]
      exact Eventually.of_forall fun x hx ↦ by
        change ENNReal.ofReal (I⁻¹ * gFun x) = 0
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, ENNReal.ofReal_zero]
    exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E) hg_cpt.isCompact.isBounded
      (mem_ae_iff.2 hnull)
  have hν_fin : TauCeti.HasFiniteMoment 2 ν :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E)
      (isBounded_closedBall (x := (0 : E)) (r := 1)) (mem_ae_iff.2 hνK)
  have hfin : TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      μ ν ≠ (∞ : ℝ≥0∞) := by
    have h := TauCeti.transportCost_norm_sub_sq_div_two_ne_top
      (TauCeti.WassersteinSpace.mk ⟨μ, hμ_prob⟩ hμ_fin)
      (TauCeti.WassersteinSpace.mk ⟨ν, hν_prob⟩ hν_fin)
    have h1 : ((TauCeti.WassersteinSpace.mk ⟨μ, hμ_prob⟩ hμ_fin :
        ProbabilityMeasure E) : Measure E) = μ :=
      (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans rfl
    have h2 : ((TauCeti.WassersteinSpace.mk ⟨ν, hν_prob⟩ hν_fin :
        ProbabilityMeasure E) : Measure E) = ν :=
      (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans rfl
    rwa [h1, h2] at h
  obtain ⟨u₀, hu₀_conv, _, hu₀_bot, hu₀_diff, hu₀_opt, _⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient hμ_ac hfin
  classical
  let φ : E → EReal := fun y ↦ if y ∈ K then TauCeti.fenchelConjugate (innerₗ E) u₀ y else ⊤
  let v : E → EReal := TauCeti.fenchelConjugate (innerₗ E) φ
  have hv_conv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) φ
  have hv_subK : ∀ x, TauCeti.subdifferential (innerₗ E) v x ⊆ K :=
    TauCeti.subdifferential_fenchelConjugate_subset_of_eq_top (convex_closedBall 0 1)
      isClosed_closedBall fun y hy ↦ by
        dsimp [φ, K]; exact ite_eq_right_iff.2 fun h ↦ absurd h hy
  set T₀ := ∇ fun x ↦ (u₀ x).toReal
  have hv_sub_ae : ∀ᵐ x ∂μ, T₀ x ∈ TauCeti.subdifferential (innerₗ E) v x := by
    have hT₀K : ∀ᵐ x ∂μ, T₀ x ∈ K := ae_of_ae_map hu₀_opt.toHasLaw.aemeasurable
      (by rw [hu₀_opt.toHasLaw.map_eq]; exact mem_ae_iff.2 hνK)
    filter_upwards [hu₀_diff, hT₀K] with x hx hxK
    have hφ_ge : TauCeti.fenchelConjugate (innerₗ E) u₀ ≤ φ := fun y ↦ by
      dsimp [φ]; split_ifs <;> simp
    have hφ_le : φ (T₀ x) ≤ TauCeti.fenchelConjugate (innerₗ E) u₀ (T₀ x) := by
      dsimp [φ]; rw [ite_eq_left_iff.2 fun h ↦ absurd hxK h]
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_flip_of_le (innerₗ E) hφ_ge hφ_le
        (TauCeti.gradient_toReal_mem_subdifferential hu₀_conv hu₀_bot hx.1.self_of_nhds hx.2)
  have hμ_neBot : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x₀, hx₀_sub⟩ := hv_sub_ae.exists
  have hv_bot : ∀ x, v x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ E) hx₀_sub
  have hv_le_add_norm : ∀ x₁ x₂ : E, v x₁ ≠ ⊤ → v x₂ ≤ ((v x₁).toReal + ‖x₂ - x₁‖ : ℝ) := by
    intro x₁ x₂ hx₁
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
    by_cases hy : y ∈ K
    · have hsub1 : (innerₗ E y x₁ : EReal) - φ y ≤ v x₁ :=
        TauCeti.sub_le_fenchelConjugate (innerₗ E) φ y x₁
      rw [← EReal.coe_toReal hx₁ (hv_bot x₁)] at hsub1
      have hinner_diff : ⟪y, x₂⟫_ℝ - ⟪y, x₁⟫_ℝ ≤ ‖x₂ - x₁‖ := by
        rw [← inner_sub_right, real_inner_comm]
        calc ⟪x₂ - x₁, y⟫_ℝ ≤ ‖⟪x₂ - x₁, y⟫_ℝ‖ := le_abs_self _
          _ ≤ ‖x₂ - x₁‖ * ‖y‖ := norm_inner_le_norm _ _
          _ ≤ ‖x₂ - x₁‖ * 1 := mul_le_mul_of_nonneg_left (by simpa [K] using hy) (norm_nonneg _)
          _ = ‖x₂ - x₁‖ := mul_one _
      cases hφy : φ y with
      | bot =>
        rw [hφy, EReal.sub_bot (EReal.coe_ne_bot _)] at hsub1
        exact absurd (top_le_iff.1 hsub1) (EReal.coe_ne_top _)
      | top => rw [EReal.sub_top]; exact bot_le
      | coe r =>
        rw [hφy] at hsub1
        simp only [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub1 ⊢
        linarith
    · simp only [φ, ite_eq_right_iff.2 fun h ↦ absurd h hy, EReal.sub_top]; exact bot_le
  have hv_top : ∀ x : E, v x ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (hv_le_add_norm x₀ x (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hx₀_sub))
  let w : E → ℝ := fun x ↦ (v x).toReal
  have hv_dom : {x : E | v x ≠ ⊤} = univ := Set.eq_univ_iff_forall.2 hv_top
  have hw_conv : ConvexOn ℝ univ w := by
    have hc := TauCeti.convexOn_toReal hv_conv hv_bot; rwa [hv_dom] at hc
  have hw_lip : LipschitzWith 1 w := lipschitzWith_iff_dist_le_mul.2 fun x₁ x₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hstep : ∀ a b, w b - w a ≤ ‖b - a‖ := fun a b ↦ by
      have h := hv_le_add_norm a b (hv_top a)
      rw [← EReal.coe_toReal (hv_top b) (hv_bot b), EReal.coe_le_coe_iff] at h; linarith
    exact abs_le.2 ⟨by linarith [hstep x₁ x₂, norm_sub_rev x₁ x₂], hstep x₂ x₁⟩
  have hgrad_ae : (∇ w) =ᵐ[μ] T₀ := by
    filter_upwards [hμ_ac.ae_le (TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal
      (μ := volume) hv_conv hv_bot), hv_sub_ae] with x hx hxs
    exact TauCeti.gradient_toReal_eq_of_mem_subdifferential hxs
      (Eventually.of_forall hv_top) (hx (hv_top x)).2
  have hv_MA : TauCeti.mongeAmpereMeasure volume v =
      volume.withDensity ((fun x ↦ ENNReal.ofReal (g₀_real x)) * fun x ↦ (g₁ ((∇ w) x))⁻¹) :=
    (TauCeti.mongeAmpereMeasure_eq_withDensity_inv_of_convex hv_conv hv_bot hg₁_meas
      (Eventually.of_forall fun y ↦ by dsimp [g₁]; by_cases hy : y ∈ K <;> simp [hy])
      (hu₀_opt.toHasLaw.congr hgrad_ae)
      (Eventually.of_forall fun x ↦ by rw [hv_dom, interior_univ]; exact mem_univ x)
      (by filter_upwards [hv_sub_ae, hgrad_ae] with x hx hx'; rwa [hx'])
      (convex_closedBall 0 1)
      (fun y hy ↦ by
        obtain ⟨x, -, hxy⟩ := (TauCeti.mem_subgradientImage_iff _).1 hy
        exact subset_closure (hv_subK x hxy))
      (Eventually.of_forall fun y hy ↦ by
        dsimp [g₁]; rw [Set.indicator_of_mem hy]
        exact (ENNReal.ofReal_pos.2 (inv_pos.2 hvol_pos)).ne')).trans
      (withDensity_mul₀ hg₀_int.aemeasurable.ennreal_ofReal
        (hg₁_meas.comp (TauCeti.measurable_gradient w)).inv.aemeasurable).symm
  obtain ⟨H, hH_alex, _⟩ :=
    TauCeti.exists_mongeAmpereMeasure_eq_singularPart_add_withDensity volume hv_conv hv_bot
  have hMA_dens := TauCeti.ae_eq_indicator_ofReal_det_of_mongeAmpereMeasure_eq_withDensity
    volume hv_conv hv_bot (hH_alex.mono fun _ hx _ ↦ ⟨_, (hx (hv_top _)).2⟩)
    (hg₀_int.aemeasurable.ennreal_ofReal.mul
      (hg₁_meas.comp (TauCeti.measurable_gradient w)).inv.aemeasurable) hv_MA
  refine ⟨v, H, hv_conv, hv_bot, hv_top, hw_conv, hw_lip, hv_subK,
    hH_alex.mono fun x hx ↦ hx (hv_top x), ?_⟩
  filter_upwards [hH_alex, hMA_dens, hS_psd,
    TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume) hv_conv hv_bot]
    with x hxH hxMA hxS hxR
  have hposL : (H x : E →ₗ[ℝ] E).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff (H x)).2 (hxH (hv_top x)).1
  have hmem : ∇ w x ∈ K := hv_subK x
    (TauCeti.gradient_toReal_mem_subdifferential hv_conv hv_bot (hv_top x) (hxR (hv_top x)).2)
  have hxMA' : ENNReal.ofReal (g₀_real x * vol) = ENNReal.ofReal (H x).det := by
    have h : ENNReal.ofReal (g₀_real x) * (g₁ (∇ w x))⁻¹ =
        (interior {x : E | v x ≠ ⊤}).indicator (fun y ↦ ENNReal.ofReal (H y).det) x := hxMA
    rw [hv_dom, interior_univ, Set.indicator_univ,
      show g₁ (∇ w x) = ENNReal.ofReal vol⁻¹ by simp [g₁, hmem],
      ENNReal.ofReal_inv_of_pos hvol_pos, inv_inv,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hI_pos.le)
        (Real.rpow_nonneg hxS.det_nonneg _))] at h
    exact h
  have hreal : g₀_real x * vol = LinearMap.det (H x : E →ₗ[ℝ] E) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (mul_nonneg (inv_nonneg.2 hI_pos.le) (Real.rpow_nonneg hxS.det_nonneg _))
        hvol_pos.le) hposL.det_nonneg).1 hxMA'
  refine serre_pointwise_amgm_bound hd hxS hposL hvol_pos hI_pos ?_
  rw [← hreal]; dsimp [g₀_real]; ring

private theorem serre_compact_support_step (hd : 2 ≤ d)
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {M : ℝ}
    (hS_psd : ∀ᵐ x ∂volume, (S x).PosSemidef)
    (hS_int : ∀ i j, Integrable fun x ↦ S x i j)
    (hS_div : HasRowDivNormLe S M)
    (hg_int : Integrable fun x ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
    (hg_cpt : HasCompactSupport fun x ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
    (hI_pos : 0 < ∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) :
    serreUnitBallVolume d ^ ((1 : ℝ) / (d : ℝ)) *
        (∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
      M / (d : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  set I : ℝ := ∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  set vol : ℝ := serreUnitBallVolume d
  have hvol_pos : 0 < vol := serreUnitBallVolume_pos d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  obtain ⟨v, H, hv_conv, hv_bot, hv_top, hw_conv, hw_lip, hv_subK, hH_alex, hpt_amgm⟩ :=
    exists_lipschitz_brenier_potential hd hS_psd hg_int hg_cpt hI_pos
  let w : E → ℝ := fun x ↦ (v x).toReal
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let G : E → E := fun x ↦ if ‖∇ w x‖ ≤ 1 then ∇ w x else 0
  let ξ : ℕ → E → E := fun n ↦ ∇ (((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w)
  have hG_bdd : ∀ x, ‖G x‖ ≤ 1 := fun x ↦ by dsimp [G]; split_ifs with h <;> [exact h; simp]
  have hG_meas : AEStronglyMeasurable G volume :=
    ((TauCeti.measurable_gradient w).ite
      (measurableSet_le (TauCeti.measurable_gradient w).norm measurable_const)
      measurable_const).aestronglyMeasurable
  have hG_sub : ∀ᵐ y ∂volume, G y ∈ TauCeti.subdifferential (innerₗ E) v y := by
    filter_upwards [TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume)
      hv_conv hv_bot] with y hy
    have hmem := TauCeti.gradient_toReal_mem_subdifferential hv_conv hv_bot (hv_top y)
      (hy (hv_top y)).2
    have hnorm : ‖∇ w y‖ ≤ 1 := by simpa using hv_subK y hmem
    simpa [G, hnorm] using hmem
  have hξ_props := fun n ↦ mollified_convex_properties hw_conv hw_lip (ρ n)
  let F : ℕ → E → ℝ := fun n x ↦
    ∑ i : Fin d, ∑ j : Fin d, S x i j * (fderiv ℝ (ξ n) x (EuclideanSpace.single j 1) i)
  have hF_int : ∀ n, Integrable (F n) volume := fun n ↦ by
    obtain ⟨B, hB⟩ := (hξ_props n).2.2.1
    exact integrable_rowDiv_integrand hS_int (hξ_props n).1 hB
  have hF_lintegral_le : ∀ n, ∫⁻ x, ENNReal.ofReal (F n x) ≤ ENNReal.ofReal M := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int n)
      (hS_psd.mono fun x hx ↦ (hξ_props n).2.2.2.1 x |>.sum_mul_apply_nonneg hx)]
    obtain ⟨B, hB⟩ := (hξ_props n).2.2.1
    have hb := hS_div.test_bounded hS_int (hξ_props n).1 (hξ_props n).2.1 hB
    rw [rowDivPairing_def] at hb
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hb)
  have hF_tendsto : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop
      (𝓝 (∑ i : Fin d, ∑ j : Fin d, S x i j * (H x (EuclideanSpace.single j 1) i))) := by
    filter_upwards [hH_alex,
      TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume) hv_conv hv_bot]
      with x hxH hxR
    have hGx_eq : G x = ∇ w x := by
      have hmem := TauCeti.gradient_toReal_mem_subdifferential hv_conv hv_bot (hv_top x)
        (hxR (hv_top x)).2
      simp [G, show ‖∇ w x‖ ≤ 1 by simpa using hv_subK x hmem]
    have hAlex_x : ∀ ε > 0, ∃ δ > 0, ∀ᵐ y ∂volume, y ∈ Metric.ball x δ →
        ‖G y - G x - H x (y - x)‖ ≤ ε * ‖y - x‖ := fun ε hε ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hxH.2 ε hε)
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hG_sub] with y hy_sub hy_ball
      rw [hGx_eq]; exact hball (Metric.mem_ball.1 hy_ball) (G y) hy_sub
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul ?_
    simp_rw [show ∀ n, ξ n = ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G from
      fun n ↦ (hξ_props n).2.2.2.2]
    exact ((EuclideanSpace.proj i).continuous.tendsto _).comp
      (tendsto_fderiv_mollified_gradient hG_meas hG_bdd hAlex_x (EuclideanSpace.single j 1))
  let L : E → ℝ := fun x ↦
    (d : ℝ) * (vol / I) ^ ((1 : ℝ) / (d : ℝ)) * ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  have hL_lint_le : ∫⁻ x, ENNReal.ofReal (L x) ≤ ENNReal.ofReal M :=
    calc ∫⁻ x, ENNReal.ofReal (L x)
        ≤ ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (F n x)) atTop := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt_amgm, hF_tendsto] with x hpt htend
          have hlim : Tendsto (fun n ↦ ENNReal.ofReal (F n x)) atTop
              (𝓝 (ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin d,
                S x i j * (H x (EuclideanSpace.single j 1) i)))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend
          exact (ENNReal.ofReal_le_ofReal
            (by dsimp [L]; linarith [(le_div_iff₀ hd_pos).1 hpt])).trans_eq hlim.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (F n x)) atTop :=
          lintegral_liminf_le' fun n ↦ (hF_int n).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal M :=
          liminf_le_of_frequently_le' (Eventually.of_forall hF_lintegral_le).frequently
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hg_int.const_mul ((d : ℝ) * (vol / I) ^ ((1 : ℝ) / (d : ℝ))))
    (hS_psd.mono fun _ hx ↦ mul_nonneg
      (mul_nonneg hd_pos.le (Real.rpow_nonneg (div_pos hvol_pos hI_pos).le _))
      (Real.rpow_nonneg hx.det_nonneg _))] at hL_lint_le
  have hL_real : ∫ x, L x ≤ M := (ENNReal.ofReal_le_ofReal_iff hS_div.1).1 hL_lint_le
  have hL_eval : ∫ x, L x =
      (d : ℝ) * (vol ^ ((1 : ℝ) / (d : ℝ)) * I ^ (((d : ℝ) - 1) / (d : ℝ))) := by
    dsimp [L]; rw [integral_const_mul, mul_assoc, Real.div_rpow hvol_pos.le hI_pos.le,
      div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hI_pos.le]
    congr 2
    calc I * I ^ (-((1 : ℝ) / (d : ℝ)))
        = I ^ ((1 : ℝ) + -((1 : ℝ) / (d : ℝ))) := by rw [Real.rpow_add hI_pos, Real.rpow_one]
      _ = I ^ (((d : ℝ) - 1) / (d : ℝ)) := by congr 1; field_simp; ring
  rw [hL_eval] at hL_real
  exact (le_div_iff₀ hd_pos).2 (by linarith)

private theorem serre_rearrange_bound (hd : 2 ≤ d) {I M : ℝ} (hI : 0 ≤ I) (hM : 0 ≤ M)
    (h : serreUnitBallVolume d ^ ((1 : ℝ) / (d : ℝ)) * I ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
      M / (d : ℝ)) :
    I ≤ serreWholeSpaceConst d * M ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hvol_pos : 0 < serreUnitBallVolume d := serreUnitBallVolume_pos d
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hvol_pos.le _) (Real.rpow_nonneg hI _))
    h (div_pos hd_pos hdm1_pos).le
  rw [Real.mul_rpow (Real.rpow_nonneg hvol_pos.le _) (Real.rpow_nonneg hI _),
    ← Real.rpow_mul hvol_pos.le, ← Real.rpow_mul hI, Real.div_rpow hM hd_pos.le,
    show (1 : ℝ) / (d : ℝ) * ((d : ℝ) / ((d : ℝ) - 1)) = (1 : ℝ) / ((d : ℝ) - 1) by field_simp,
    show ((d : ℝ) - 1) / (d : ℝ) * ((d : ℝ) / ((d : ℝ) - 1)) = 1 by field_simp,
    Real.rpow_one] at hpow
  have hconst_eq : serreWholeSpaceConst d =
      (((d : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) *
        (serreUnitBallVolume d ^ ((1 : ℝ) / ((d : ℝ) - 1))))⁻¹ := by
    rw [serreWholeSpaceConst_def, Real.inv_rpow (mul_nonneg (pow_nonneg hd_pos.le d) hvol_pos.le),
      Real.mul_rpow (pow_nonneg hd_pos.le d) hvol_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hd_pos.le]
    congr 3; ring
  rw [hconst_eq, inv_mul_eq_div,
    le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hd_pos _) (Real.rpow_pos_of_pos hvol_pos _))]
  linarith [(le_div_iff₀ (Real.rpow_pos_of_pos hd_pos _)).1 hpow]

/-- **Serre's Compensated Integrability Theorem on `ℝ^d` (`d ≥ 2`, compactly supported form).** -/
theorem serre_compensated_integrability_compactSupport (hd : 2 ≤ d)
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {M : ℝ}
    (hS_psd : ∀ᵐ x ∂volume, (S x).PosSemidef)
    (hS_int : ∀ i j, Integrable fun x ↦ S x i j)
    (hS_div : HasRowDivNormLe S M)
    (hg_int : Integrable fun x ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
    (hg_cpt : HasCompactSupport fun x ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) :
    ∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      serreWholeSpaceConst d * M ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hI_nonneg : 0 ≤ ∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
    integral_nonneg_of_ae (hS_psd.mono fun _ hx ↦ Real.rpow_nonneg hx.det_nonneg _)
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hIpos
  · rw [← hI0]
    exact mul_nonneg (serreWholeSpaceConst_pos (by omega)).le (Real.rpow_nonneg hS_div.1 _)
  · exact serre_rearrange_bound hd hI_nonneg hS_div.1
      (serre_compact_support_step hd hS_psd hS_int hS_div hg_int hg_cpt hIpos)

/-- **Serre's Compensated Integrability Theorem on `ℝ^d` (`d ≥ 2`, general integrable form).**
Let `S : ℝ^d → Matrix (Fin d) (Fin d) ℝ` be a.e. positive semidefinite and entrywise integrable,
satisfying `HasRowDivNormLe S M`, and assume `(det S)^{1/(d-1)}` is integrable. Then
`∫ (det S)^{1/(d-1)} ≤ serreWholeSpaceConst d * M^{d/(d-1)}`, with the sharp explicit constant
`serreWholeSpaceConst d = (d^d * |B_1|)^{-1/(d-1)}`. -/
theorem serre_compensated_integrability (hd : 2 ≤ d)
    {S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {M : ℝ}
    (hS_psd : ∀ᵐ x ∂volume, (S x).PosSemidef)
    (hS_int : ∀ i j, Integrable fun x ↦ S x i j)
    (hS_div : HasRowDivNormLe S M)
    (hg_int : Integrable fun x ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) :
    ∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      serreWholeSpaceConst d * M ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.2 (Nat.one_lt_cast.2 (by omega))
  have hexp_pos : 0 < (d : ℝ) / ((d : ℝ) - 1) := div_pos (Nat.cast_pos.2 (by omega)) hdm1_pos
  obtain ⟨ψ, c, hψ_cd, hψ_cpt, hψ0, hψ1, _, _, hc_lim, hψ_fd, hψ_lim⟩ := exists_expanding_cutoff d
  let Sn : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun n x ↦ ψ n x • S x
  have hL1S_int : Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, |S x i j|) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hS_int i j).abs
  let Mn : ℕ → ℝ := fun n ↦ M + c n * ∫ x, ∑ i : Fin d, ∑ j : Fin d, |S x i j|
  have hSn_div : ∀ n, HasRowDivNormLe (Sn n) (Mn n) := fun n ↦
    hS_div.smul_cutoff hS_int (hψ_cd n) (hψ0 n) (hψ1 n) (hψ_fd n) <|
      (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (hL1S_int.const_mul (c n)) (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
            (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
              (norm_fderiv_single_le j (hψ_fd n x))) (abs_nonneg _)).trans_eq
              (mul_comm _ _))).trans_eq (integral_const_mul _ _)
  have hdet_eq : ∀ n, (fun x ↦ ((Sn n x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) =ᵐ[volume]
      fun x ↦ (ψ n x) ^ ((d : ℝ) / ((d : ℝ) - 1)) * ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    intro n; filter_upwards [hS_psd] with x hx
    simp only [Sn, Matrix.det_smul, Fintype.card_fin]
    rw [Real.mul_rpow (pow_nonneg (hψ0 n x) d) hx.det_nonneg, ← Real.rpow_natCast,
      ← Real.rpow_mul (hψ0 n x)]; congr 2; ring
  have hdom_bd : ∀ n x, ‖(ψ n x) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
      ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))‖ ≤ |((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))| :=
    fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hψ0 n x) _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one (hψ0 n x) (hψ1 n x) hexp_pos.le)
  have hmeas_n : ∀ n, AEStronglyMeasurable (fun x ↦
      (ψ n x) ^ ((d : ℝ) / ((d : ℝ) - 1)) * ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) volume :=
    fun n ↦ (((hψ_cd n).continuous.rpow_const fun _ ↦ Or.inr hexp_pos.le).aestronglyMeasurable).mul
      hg_int.aestronglyMeasurable
  have hSn_bound : ∀ n, ∫ x, ((Sn n x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      serreWholeSpaceConst d * (Mn n) ^ ((d : ℝ) / ((d : ℝ) - 1)) := fun n ↦
    serre_compensated_integrability_compactSupport hd
      (hS_psd.mono fun x hx ↦ hx.smul (hψ0 n x))
      (fun i j ↦ Integrable.mono' (hS_int i j).abs
        ((hψ_cd n).continuous.aestronglyMeasurable.mul (hS_int i j).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simp only [Sn, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hψ0 n x)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ1 n x)))
      (hSn_div n)
      ((Integrable.mono' hg_int.abs (hmeas_n n) (Eventually.of_forall (hdom_bd n))).congr
        (hdet_eq n).symm)
      (HasCompactSupport.intro (hψ_cpt n) fun x hx ↦ by
        have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
        simp only [Sn, image_eq_zero_of_notMem_tsupport hx, zero_smul, Matrix.det_zero]
        exact Real.zero_rpow (div_pos zero_lt_one hdm1_pos).ne')
  have hLim_int : Tendsto (fun n ↦ ∫ x, ((Sn n x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
      atTop (𝓝 (∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)))) := by
    simp_rw [fun n ↦ integral_congr_ae (hdet_eq n)]
    exact tendsto_integral_of_dominated_convergence _ hmeas_n hg_int.abs
      (fun n ↦ Eventually.of_forall (hdom_bd n)) (Eventually.of_forall fun x ↦ by
        simpa using ((hψ_lim x).rpow_const (Or.inl one_ne_zero)).mul_const
          (((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))))
  have hMn : Tendsto Mn atTop (𝓝 M) := by
    simpa [Mn] using tendsto_const_nhds.add (hc_lim.mul_const _)
  exact le_of_tendsto_of_tendsto hLim_int
    (tendsto_const_nhds.mul (hMn.rpow_const (Or.inr hexp_pos.le)))
    (Eventually.of_forall hSn_bound)

/-- **Four-dimensional spacetime specialization of Serre's Compensated Integrability Theorem**
(`thm:kt-serre`). For an a.e. positive-semidefinite, entrywise integrable matrix field
`S : ℝ^4 → Matrix (Fin 4) (Fin 4) ℝ` with `HasRowDivNormLe S M` and `(det S)^{1/3}` integrable,
`∫ (det S)^{1/3} ≤ (128 * π^2)^{-1/3} * M^{4/3}`. -/
theorem serre_compensated_integrability_four
    {S : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ} {M : ℝ}
    (hS_psd : ∀ᵐ x ∂volume, (S x).PosSemidef) (hS_int : ∀ i j, Integrable fun x ↦ S x i j)
    (hS_div : HasRowDivNormLe S M)
    (hg_int : Integrable fun x ↦ ((S x).det) ^ ((1 : ℝ) / 3)) :
    ∫ x, ((S x).det) ^ ((1 : ℝ) / 3) ≤
      (128 * Real.pi ^ 2)⁻¹ ^ ((1 : ℝ) / 3) * M ^ ((4 : ℝ) / 3) := by
  have h43 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  have h := serre_compensated_integrability (d := 4) (by norm_num) hS_psd hS_int hS_div
    (by rw [h43]; exact hg_int)
  rwa [serreWholeSpaceConst_four, h43, show ((4 : ℕ) : ℝ) = 4 by norm_num] at h

end SerreWholeSpace

/-! ### 5. Time-slab cutoff extension and boundary-cylinder formulation -/

section TimeCutoffAndCylinder

/-- **Time-cutoff row-divergence bound (`Div (η S) = η Div S + η' S e₀`).** For an entrywise
integrable matrix field `S` on `ℝ^4` with `HasRowDivNormLe S M` and a `C¹` time cutoff
`η : ℝ → [0, 1]` with bounded derivative satisfying `∫ |η'(t)| * (∑ i, |S_{i,0}|) ≤ K`, the
time-localized tensor `z ↦ η (z 0) • S z` satisfies `HasRowDivNormLe _ (M + K)`. -/
theorem HasRowDivNormLe.smul_timeCutoff
    {S : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ} {M K : ℝ}
    (hS_int : ∀ i j, Integrable fun z ↦ S z i j) (hS_div : HasRowDivNormLe S M)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hη_nonneg : ∀ t, 0 ≤ η t) (hη_le : ∀ t, η t ≤ 1)
    {C : ℝ} (hη' : ∀ t, |deriv η t| ≤ C)
    (hK : ∫ z : EuclideanSpace ℝ (Fin 4), |deriv η (z 0)| * (∑ i : Fin 4, |S z i 0|) ≤ K) :
    HasRowDivNormLe (fun z ↦ η (z 0) • S z) (M + K) := by
  let E := EuclideanSpace ℝ (Fin 4)
  let p0 : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  have hfd_apply : ∀ z v : E,
      fderiv ℝ (fun y : E ↦ η (y 0)) z v = deriv η (z 0) * v 0 := fun z v ↦ by
    have hfd : fderiv ℝ (fun y : E ↦ η (y 0)) z =
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv η (z 0))).comp p0 :=
      (((hη.differentiable one_ne_zero (z 0)).hasDerivAt).hasFDerivAt.comp z p0.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]; rfl
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hη' 0)
  refine hS_div.smul_cutoff hS_int (hη.comp (p0.contDiff (n := 1)))
    (fun z ↦ hη_nonneg (z 0)) (fun z ↦ hη_le (z 0))
    (fun z ↦ ContinuousLinearMap.opNorm_le_bound _ hC0 fun v ↦ by
      rw [hfd_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hη' (z 0))
        ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v 0)) (abs_nonneg _) hC0)
    ((le_of_eq <| integral_congr_ae <| Eventually.of_forall fun z ↦ by
      dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [hfd_apply]; simp [mul_comm]
      · intro j _ hj; rw [hfd_apply]; simp [Ne.symm hj]
      · intro h0; exact absurd (Finset.mem_univ 0) h0).trans hK)

/-- Spatial projection mapping a spacetime point `z ∈ ℝ^4` to `(z 1, z 2, z 3) ∈ ℝ^3`. -/
def spacetimeSpatial (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun k ↦ z k.succ

theorem spacetimeSpatial_def (z : EuclideanSpace ℝ (Fin 4)) :
    spacetimeSpatial z = (EuclideanSpace.equiv (Fin 3) ℝ).symm fun k ↦ z k.succ := by
  rw [spacetimeSpatial]

@[simp, grind =]
theorem spacetimeSpatial_apply (z : EuclideanSpace ℝ (Fin 4)) (k : Fin 3) :
    spacetimeSpatial z k = z k.succ := by rw [spacetimeSpatial_def]; simp

/-- **Cylinder distributional row-divergence and tangential trace bound** on `ℝ × Ω ⊆ ℝ^4`
(`def:kt-row-div`). Given a spatial domain `Ω ⊆ ℝ^3` with outward unit
normal field `n` on `frontier Ω`, `HasCylinderRowDivAndTraceBound Ω n S M` asserts that
`|∫_{ℝ × Ω} ∑_{i,j} S_{ij} ∂_j ζ_i| ≤ M` for every compactly supported `C¹` vector field
`ζ : ℝ^4 → ℝ^4` with `‖ζ‖ ≤ 1` whose spatial part is tangential on `frontier Ω`. -/
def HasCylinderRowDivAndTraceBound (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ ζ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
    ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ z, ‖ζ z‖ ≤ 1) →
    (∀ z, spacetimeSpatial z ∈ frontier Ω →
      ⟪spacetimeSpatial (ζ z), n (spacetimeSpatial z)⟫_ℝ = 0) →
    |∫ z in {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω},
      ∑ i : Fin 4, ∑ j : Fin 4, S z i j * (fderiv ℝ ζ z (EuclideanSpace.single j 1) i)| ≤ M

theorem hasCylinderRowDivAndTraceBound_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ) :
    HasCylinderRowDivAndTraceBound Ω n S M ↔
      0 ≤ M ∧ ∀ ζ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
        ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ z, ‖ζ z‖ ≤ 1) →
        (∀ z, spacetimeSpatial z ∈ frontier Ω →
          ⟪spacetimeSpatial (ζ z), n (spacetimeSpatial z)⟫_ℝ = 0) →
        |∫ z in {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω},
          ∑ i : Fin 4, ∑ j : Fin 4, S z i j * (fderiv ℝ ζ z (EuclideanSpace.single j 1) i)| ≤ M :=
  Iff.rfl

@[simp, grind =]
theorem hasCylinderRowDivAndTraceBound_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ} {M : ℝ} :
    HasCylinderRowDivAndTraceBound Ω n S M ↔
      0 ≤ M ∧ ∀ ζ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
        ContDiff ℝ 1 ζ → HasCompactSupport ζ → (∀ z, ‖ζ z‖ ≤ 1) →
        (∀ z, spacetimeSpatial z ∈ frontier Ω →
          ⟪spacetimeSpatial (ζ z), n (spacetimeSpatial z)⟫_ℝ = 0) →
        |∫ z in {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω},
          ∑ i : Fin 4, ∑ j : Fin 4, S z i j * (fderiv ℝ ζ z (EuclideanSpace.single j 1) i)| ≤ M :=
  Iff.rfl

/-- **Serre's cylinder compensated integrability property** on `ℝ × Ω` (`def:kt-row-div`):
there exists `C > 0` depending only on `(Ω, n)` such that every a.e.
positive-semidefinite, entrywise integrable matrix field `S` on `ℝ × Ω` satisfying
`HasCylinderRowDivAndTraceBound Ω n S M` with `(det S)^{1/3}` integrable on `ℝ × Ω` obeys
`∫_{ℝ × Ω} (det S)^{1/3} ≤ C * (M + ∫_{ℝ × Ω} ∑_{i,j} |S_{ij}|)^{4/3}`. -/
def SatisfiesCylinderCompensatedIntegrability (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (S : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ),
    (∀ᵐ z ∂volume.restrict {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω},
      (S z).PosSemidef) →
    (∀ i j, IntegrableOn (fun z ↦ S z i j)
      {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω}) →
    HasCylinderRowDivAndTraceBound Ω n S M →
    IntegrableOn (fun z ↦ ((S z).det) ^ ((1 : ℝ) / 3))
      {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω} →
    ∫ z in {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω}, ((S z).det) ^ ((1 : ℝ) / 3) ≤
      C * (M + ∫ z in {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω},
        ∑ i : Fin 4, ∑ j : Fin 4, |S z i j|) ^ ((4 : ℝ) / 3)

theorem satisfiesCylinderCompensatedIntegrability_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesCylinderCompensatedIntegrability Ω n ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (S : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ),
        (∀ᵐ z ∂volume.restrict {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω},
          (S z).PosSemidef) →
        (∀ i j, IntegrableOn (fun z ↦ S z i j)
          {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω}) →
        HasCylinderRowDivAndTraceBound Ω n S M →
        IntegrableOn (fun z ↦ ((S z).det) ^ ((1 : ℝ) / 3))
          {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω} →
        ∫ z in {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω},
            ((S z).det) ^ ((1 : ℝ) / 3) ≤
          C * (M + ∫ z in {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ Ω},
            ∑ i : Fin 4, ∑ j : Fin 4, |S z i j|) ^ ((4 : ℝ) / 3) :=
  Iff.rfl

/-- **Non-vacuity of `SatisfiesCylinderCompensatedIntegrability`:** the whole-space cylinder
`Ω = univ` satisfies `SatisfiesCylinderCompensatedIntegrability univ n` for any `n`, directly
from `serre_compensated_integrability_four`. -/
theorem satisfiesCylinderCompensatedIntegrability_univ
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesCylinderCompensatedIntegrability (univ : Set (EuclideanSpace ℝ (Fin 3))) n := by
  refine ⟨(128 * Real.pi ^ 2)⁻¹ ^ ((1 : ℝ) / 3), by positivity,
    fun S M hS_psd hS_int hS_cyl hg_int ↦ ?_⟩
  have hset : {z : EuclideanSpace ℝ (Fin 4) | spacetimeSpatial z ∈ (univ : Set _)} = univ :=
    Set.eq_univ_iff_forall.2 fun _ ↦ trivial
  rw [hset, Measure.restrict_univ] at hS_psd
  simp only [hset, integrableOn_univ, Measure.restrict_univ] at hS_int hg_int ⊢
  have hdiv : HasRowDivNormLe S M := ⟨hS_cyl.1, fun ξ hξ hξc hξ1 ↦ by
    simpa [hset, rowDivPairing_def] using
      hS_cyl.2 ξ hξ hξc hξ1 (fun _ hz ↦ by simp [frontier_univ] at hz)⟩
  have hL1_nonneg : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 4), ∑ i : Fin 4, ∑ j : Fin 4, |S z i j| :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact (serre_compensated_integrability_four hS_psd hS_int hdiv hg_int).trans <|
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdiv.1 (le_add_of_nonneg_right hL1_nonneg) (by norm_num)) (by positivity)

end TimeCutoffAndCylinder

/-! ### 6. Concrete scalar-tensor witnesses and non-vacuity / sharpness checks -/

section Witnesses

variable {d : ℕ}

/-- The diagonal scalar tensor `S(x) = φ(x) • I_d` on `ℝ^d`. -/
def scalarTensor (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
  fun x ↦ φ x • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem scalarTensor_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarTensor φ = fun x ↦ φ x • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  funext x; rw [scalarTensor]

@[simp, grind =]
theorem scalarTensor_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    scalarTensor φ x i j = if i = j then φ x else 0 := by
  rw [scalarTensor_def]; simp [Matrix.one_apply]

/-- For `φ ∈ C_c^1(ℝ^d)`, the diagonal scalar tensor `φ • I_d` has `L¹` distributional row
divergence `∇ φ`. -/
theorem hasL1RowDiv_scalarTensor {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    HasL1RowDiv (scalarTensor φ) (∇ φ) := by
  let E := EuclideanSpace ℝ (Fin d)
  refine ⟨((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      ((hφc.fderiv ℝ).comp_left (map_zero _)), fun ξ hξ _ ↦ ?_⟩
  rw [rowDivPairing_def]
  have hξc : ∀ i : Fin d, ContDiff ℝ 1 (fun y : E ↦ ξ y i) := fun i ↦
    ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff (n := 1)).comp hξ
  have hpair_eq : ∀ x : E,
      (∑ i : Fin d, ∑ j : Fin d,
        scalarTensor φ x i j * (fderiv ℝ ξ x (EuclideanSpace.single j 1) i)) =
        ∑ i : Fin d, φ x * (fderiv ℝ (fun y : E ↦ ξ y i) x (EuclideanSpace.single i 1)) :=
    fun x ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [scalarTensor_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      have hfd : HasFDerivAt (fun y : E ↦ ξ y i)
          ((EuclideanSpace.proj i : E →L[ℝ] ℝ).comp (fderiv ℝ ξ x)) x :=
        (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp x
          (hξ.differentiable one_ne_zero x).hasFDerivAt
      rw [hfd.fderiv]; simp
  simp_rw [hpair_eq]
  have hInt : ∀ i : Fin d,
      Integrable fun x : E ↦ φ x * fderiv ℝ (fun y : E ↦ ξ y i) x (EuclideanSpace.single i 1) :=
    fun i ↦ (hφ.continuous.mul (((hξc i).continuous_fderiv
      one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport hφc.mul_right
  have hInt' : ∀ i : Fin d,
      Integrable fun x : E ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) * (ξ x i) := fun i ↦
    ((((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((EuclideanSpace.proj i).continuous.comp hξ.continuous))).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_right
  have hIntP : ∀ i : Fin d, Integrable fun x : E ↦ φ x * ξ x i := fun i ↦
    (hφ.continuous.mul ((EuclideanSpace.proj i).continuous.comp
      hξ.continuous)).integrable_of_hasCompactSupport hφc.mul_right
  rw [integral_finsetSum Finset.univ fun i _ ↦ hInt i]
  have hibp : ∀ i : Fin d,
      ∫ x : E, φ x * fderiv ℝ (fun y : E ↦ ξ y i) x (EuclideanSpace.single i 1) =
        -∫ x : E, fderiv ℝ φ x (EuclideanSpace.single i 1) * ξ x i := fun i ↦
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hInt' i) (hInt i) (hIntP i)
      (fun x _ ↦ hφ.differentiable one_ne_zero x) (fun x _ ↦ (hξc i).differentiable one_ne_zero x)
  simp_rw [hibp, Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun i _ ↦ hInt' i]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]; congr 1
  have hgrad : ⟪∇ φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  rw [EuclideanSpace.inner_single_right, one_mul] at hgrad; exact hgrad.symm

/-- For `φ ∈ C_c^1(ℝ^d)`, the diagonal scalar tensor `φ • I_d` satisfies
`HasRowDivNormLe (scalarTensor φ) (∫ ‖∇ φ‖)`. -/
theorem hasRowDivNormLe_scalarTensor {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    HasRowDivNormLe (scalarTensor φ) (∫ x, ‖∇ φ x‖) :=
  (hasL1RowDiv_scalarTensor hφ hφc).hasRowDivNormLe

/-- **Active non-vacuity witness for Serre's Compensated Integrability Theorem.** For every
`d ≥ 2`, there exists a smooth compactly supported positive-semidefinite matrix field `S` on
`ℝ^d` and `M > 0` satisfying every hypothesis of `serre_compensated_integrability`, with
strictly positive left-hand side `∫ (det S)^{1/(d-1)} > 0` and right-hand side `M > 0`. -/
theorem exists_nontrivial_serre_witness (hd : 2 ≤ d) :
    ∃ (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (M : ℝ),
      0 < M ∧ (∀ x, (S x).PosSemidef) ∧ (∀ i j, Integrable fun x ↦ S x i j) ∧
      HasRowDivNormLe S M ∧
      Integrable (fun x ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ∧
      0 < ∫ x, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let S := scalarTensor (φ : E → ℝ)
  let M : ℝ := ∫ x : E, ‖∇ (φ : E → ℝ) x‖
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.2 (Nat.one_lt_cast.2 (by omega))
  have hexp : 0 < (d : ℝ) / ((d : ℝ) - 1) := div_pos (Nat.cast_pos.2 (by omega)) hdm1
  have hS_psd : ∀ x, (S x).PosSemidef := fun _ ↦ Matrix.PosSemidef.one.smul φ.nonneg
  have hS_int : ∀ i j, Integrable fun x ↦ S x i j := fun i j ↦ by
    simp only [S, scalarTensor_apply]; split_ifs
    · exact φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    · exact integrable_zero _ _ _
  have hS_div : HasRowDivNormLe S M :=
    hasRowDivNormLe_scalarTensor (φ.contDiff (n := 1)) φ.hasCompactSupport
  have hdet_eq : ∀ x : E, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) =
      (φ x) ^ ((d : ℝ) / ((d : ℝ) - 1)) := fun x ↦ by
    simp only [S, scalarTensor_def, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    rw [← Real.rpow_natCast, ← Real.rpow_mul φ.nonneg]; congr 1; ring
  have hg_int_phi : Integrable (fun x : E ↦ (φ x) ^ ((d : ℝ) / ((d : ℝ) - 1))) volume :=
    (φ.continuous.rpow_const fun _ ↦ Or.inr hexp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := fun r : ℝ ↦ r ^ ((d : ℝ) / ((d : ℝ) - 1)))
        φ.hasCompactSupport (Real.zero_rpow hexp.ne'))
  have hg_int : Integrable fun x : E ↦ ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    simp_rw [hdet_eq]; exact hg_int_phi
  have hg_pos : 0 < ∫ x : E, ((S x).det) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    simp_rw [hdet_eq]
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ Real.rpow_nonneg φ.nonneg _)
      hg_int_phi).2 <| (measure_ball_pos volume (0 : E) zero_lt_one).trans_le
        (measure_mono fun x hx ↦ by simp [φ.one_of_mem_closedBall (ball_subset_closedBall hx)])
  have hM_pos : 0 < M := by
    by_contra hM_le; push Not at hM_le
    have hserre := serre_compensated_integrability hd (Eventually.of_forall hS_psd) hS_int
      hS_div hg_int
    rw [le_antisymm hM_le hS_div.1, Real.zero_rpow hexp.ne', mul_zero] at hserre; linarith
  exact ⟨S, M, hM_pos, hS_psd, hS_int, hS_div, hg_int, hg_pos⟩

/-- **Negative witness for `HasRowDivNormLe`:** for every `d ≥ 2`, there exists a smooth
compactly supported positive-semidefinite tensor `S` on `ℝ^d` that does NOT satisfy
`HasRowDivNormLe S 0`. -/
theorem exists_not_hasRowDivNormLe (hd : 2 ≤ d) :
    ∃ S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      (∀ x, (S x).PosSemidef) ∧ ¬ HasRowDivNormLe S 0 := by
  obtain ⟨S, _, _, hS_psd, hS_int, _, hg_int, hg_pos⟩ := exists_nontrivial_serre_witness hd
  refine ⟨S, hS_psd, fun h0 ↦ ?_⟩
  have hserre := serre_compensated_integrability hd (Eventually.of_forall hS_psd) hS_int h0 hg_int
  have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.2 (Nat.one_lt_cast.2 (by omega))
  rw [Real.zero_rpow (div_pos (Nat.cast_pos.2 (by omega)) hdm1).ne', mul_zero] at hserre; linarith

end Witnesses

end KineticTransport
