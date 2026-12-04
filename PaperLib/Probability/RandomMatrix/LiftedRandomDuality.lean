/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lifted Random Duality Theory and Nested Gaussian Cumulants

Foundational structures and identities for fully lifted random duality theory (fl-RDT):

* Lifted overlap sequences (`PaperLib.ProbabilityTheory.IsLiftedOverlapSeq`), positive weight
  sequences (`PaperLib.ProbabilityTheory.IsLiftedWeightSeq`), decreasing weight sequences
  (`PaperLib.ProbabilityTheory.IsDecreasingLiftedWeightSeq`), Gaussian lifting increments
  (`PaperLib.ProbabilityTheory.liftedIncrement`), and the quadratic coupling term
  (`PaperLib.ProbabilityTheory.liftedQuadTerm`).
* General recursive nested exponential moments (`PaperLib.ProbabilityTheory.nestedExpMoment`) and
  nested cumulant-generating functionals (`PaperLib.ProbabilityTheory.nestedGaussianCumulant`) over
  arbitrary probability measures, including constant shifts, product factorization, finite
  product-sum additivity, and zero-temperature (`c → 0⁺`) cumulant limits.
* The square-root variational trick (`PaperLib.ProbabilityTheory.sqrt_trick_le`,
  `PaperLib.ProbabilityTheory.sqrt_trick_eq_at`, `PaperLib.ProbabilityTheory.sInf_sqrt_trick`).
* Bilinear random primal (`PaperLib.ProbabilityTheory.flRdtRandomPrimal`), lifted dual objective
  (`PaperLib.ProbabilityTheory.flRdtDualObjective`), normalized nested cumulant
  (`PaperLib.ProbabilityTheory.flRdtBarPsi`), random dual
  (`PaperLib.ProbabilityTheory.flRdtRandomDual`), interior stationarity
  (`PaperLib.ProbabilityTheory.IsProportionalFlRdtSetup`), asymptotic stationarity
  (`PaperLib.ProbabilityTheory.IsAsymptoticStationaryFlRdtSeq`), and dense overlap sequences
  (`PaperLib.ProbabilityTheory.HasDenseLiftedOverlaps`).

## Main declarations

* `PaperLib.ProbabilityTheory.IsLiftedOverlapSeq`,
  `PaperLib.ProbabilityTheory.IsLiftedWeightSeq`,
  `PaperLib.ProbabilityTheory.IsDecreasingLiftedWeightSeq`,
  `PaperLib.ProbabilityTheory.liftedIncrement`,
  `PaperLib.ProbabilityTheory.sum_sq_liftedIncrement`,
  `PaperLib.ProbabilityTheory.liftedQuadTerm`.
* `PaperLib.ProbabilityTheory.nestedExpMoment`,
  `PaperLib.ProbabilityTheory.nestedGaussianCumulant`,
  `PaperLib.ProbabilityTheory.nestedExpMoment_add_const`,
  `PaperLib.ProbabilityTheory.nestedGaussianCumulant_add_const`,
  `PaperLib.ProbabilityTheory.nestedExpMoment_const`,
  `PaperLib.ProbabilityTheory.nestedGaussianCumulant_const`,
  `PaperLib.ProbabilityTheory.nestedExpMoment_prod_add`,
  `PaperLib.ProbabilityTheory.nestedGaussianCumulant_prod_add`,
  `PaperLib.ProbabilityTheory.nestedExpMoment_pi_sum`,
  `PaperLib.ProbabilityTheory.nestedGaussianCumulant_pi_sum`,
  `PaperLib.ProbabilityTheory.tendsto_inv_mul_log_integral_exp_of_nonpos`,
  `PaperLib.ProbabilityTheory.tendsto_inv_mul_log_integral_exp_of_exp_abs`,
  `PaperLib.ProbabilityTheory.tendsto_cumulant_zero_nhdsGT`.
* `PaperLib.ProbabilityTheory.sqrt_trick_le`, `PaperLib.ProbabilityTheory.sqrt_trick_eq_at`,
  `PaperLib.ProbabilityTheory.sInf_sqrt_trick`.
* `PaperLib.ProbabilityTheory.flRdtRandomPrimal`,
  `PaperLib.ProbabilityTheory.flRdtDualObjective`, `PaperLib.ProbabilityTheory.flRdtBarPsi`,
  `PaperLib.ProbabilityTheory.flRdtRandomDual`, `PaperLib.ProbabilityTheory.IsFlRdtStationary`,
  `PaperLib.ProbabilityTheory.IsProportionalFlRdtSetup`,
  `PaperLib.ProbabilityTheory.IsAsymptoticStationaryFlRdtSeq`,
  `PaperLib.ProbabilityTheory.HasDenseLiftedOverlaps`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Lifted Overlap and Weight Sequences -/

section LiftedParameters

/-- A sequence `p : Fin (r + 2) → ℝ` is a lifted overlap sequence if `p 0 = 1`,
`p (Fin.last (r + 1)) = 0`, and `p` is antitone (`1 = p₀ ≥ p₁ ≥ ⋯ ≥ p_{r+1} = 0`). -/
@[expose] public def IsLiftedOverlapSeq (r : ℕ) (p : Fin (r + 2) → ℝ) : Prop :=
  p 0 = 1 ∧ p (Fin.last (r + 1)) = 0 ∧ Antitone p

/-- Characterization of `PaperLib.ProbabilityTheory.IsLiftedOverlapSeq`. -/
public theorem isLiftedOverlapSeq_iff {r : ℕ} {p : Fin (r + 2) → ℝ} :
    IsLiftedOverlapSeq r p ↔ p 0 = 1 ∧ p (Fin.last (r + 1)) = 0 ∧ Antitone p := by rfl

/-- Every entry of a lifted overlap sequence is nonnegative. -/
public theorem IsLiftedOverlapSeq.nonneg {r : ℕ} {p : Fin (r + 2) → ℝ}
    (hp : IsLiftedOverlapSeq r p) (k : Fin (r + 2)) : 0 ≤ p k :=
  hp.2.1 ▸ hp.2.2 (Fin.le_last k)

/-- Every entry of a lifted overlap sequence is at most `1`. -/
public theorem IsLiftedOverlapSeq.le_one {r : ℕ} {p : Fin (r + 2) → ℝ}
    (hp : IsLiftedOverlapSeq r p) (k : Fin (r + 2)) : p k ≤ 1 :=
  hp.1 ▸ hp.2.2 (Fin.zero_le k)

/-- Consecutive differences of a lifted overlap sequence are nonnegative. -/
public theorem IsLiftedOverlapSeq.step_nonneg {r : ℕ} {p : Fin (r + 2) → ℝ}
    (hp : IsLiftedOverlapSeq r p) (k : Fin (r + 1)) : 0 ≤ p k.castSucc - p k.succ :=
  sub_nonneg.mpr (hp.2.2 (Fin.castSucc_le_succ k))

/-- A sequence `c : Fin (r + 2) → ℝ` is a lifted weight sequence if `c 0 = 1`,
`c (Fin.last (r + 1)) = 0`, and all interior weights `c k` (`1 ≤ k ≤ r`) are strictly positive. -/
@[expose] public def IsLiftedWeightSeq (r : ℕ) (c : Fin (r + 2) → ℝ) : Prop :=
  c 0 = 1 ∧ c (Fin.last (r + 1)) = 0 ∧ ∀ k : Fin (r + 2), 0 < k.val → k.val ≤ r → 0 < c k

/-- Characterization of `PaperLib.ProbabilityTheory.IsLiftedWeightSeq`. -/
public theorem isLiftedWeightSeq_iff {r : ℕ} {c : Fin (r + 2) → ℝ} :
    IsLiftedWeightSeq r c ↔
      c 0 = 1 ∧ c (Fin.last (r + 1)) = 0 ∧
        ∀ k : Fin (r + 2), 0 < k.val → k.val ≤ r → 0 < c k := by rfl

/-- A lifted weight sequence is decreasing if it is also antitone
(`1 = c₀ ≥ c₁ ≥ ⋯ ≥ c_{r+1} = 0`). -/
@[expose] public def IsDecreasingLiftedWeightSeq (r : ℕ) (c : Fin (r + 2) → ℝ) : Prop :=
  IsLiftedWeightSeq r c ∧ Antitone c

/-- Characterization of `PaperLib.ProbabilityTheory.IsDecreasingLiftedWeightSeq`. -/
public theorem isDecreasingLiftedWeightSeq_iff {r : ℕ} {c : Fin (r + 2) → ℝ} :
    IsDecreasingLiftedWeightSeq r c ↔ IsLiftedWeightSeq r c ∧ Antitone c := by rfl

/-- Standard-deviation lifting increment `√(p_{k+1} - p_{k+2})` for `k : Fin r`. -/
@[expose] public def liftedIncrement (r : ℕ) (p : Fin (r + 2) → ℝ) (k : Fin r) : ℝ :=
  Real.sqrt (p k.succ.castSucc - p k.succ.succ)

@[simp]
public theorem liftedIncrement_apply (r : ℕ) (p : Fin (r + 2) → ℝ) (k : Fin r) :
    liftedIncrement r p k = Real.sqrt (p k.succ.castSucc - p k.succ.succ) := by rfl

private theorem sum_sub_succ_eq :
    ∀ (r : ℕ) (p : Fin (r + 2) → ℝ),
      ∑ k : Fin r, (p k.succ.castSucc - p k.succ.succ) = p ⟨1, by omega⟩ - p (Fin.last (r + 1))
  | 0, p => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, sub_self]
  | r + 1, p => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_sub_succ_eq r (fun j : Fin (r + 2) ↦ p j.castSucc)
      have hcast (k : Fin r) : p (k.castSucc).succ.castSucc - p (k.castSucc).succ.succ =
          p (k.succ.castSucc).castSucc - p (k.succ.succ).castSucc := by congr 2
      simp_rw [hcast, ih]
      have h1 : (⟨1, by omega⟩ : Fin (r + 2)).castSucc = ⟨1, by omega⟩ := rfl
      have h2 : (Fin.last (r + 1)).castSucc = (Fin.last r).succ.castSucc := Fin.ext rfl
      have h3 : (Fin.last r).succ.succ = Fin.last (r + 2) := Fin.ext rfl
      rw [h1, h2, h3]; ring

/-- The squared lifting increments telescope to `p₁` for any lifted overlap sequence `p`. -/
public theorem sum_sq_liftedIncrement {r : ℕ} {p : Fin (r + 2) → ℝ}
    (hp : IsLiftedOverlapSeq r p) :
    ∑ k : Fin r, (liftedIncrement r p k) ^ 2 = p ⟨1, by omega⟩ := by
  have hsq : ∀ k : Fin r, (liftedIncrement r p k) ^ 2 = p k.succ.castSucc - p k.succ.succ :=
    fun k ↦ Real.sq_sqrt (hp.step_nonneg k.succ)
  simp_rw [hsq, sum_sub_succ_eq r p, hp.2.1, sub_zero]

/-- Quadratic coupling term `(1/2) ∑_{k=2}^{r+1} (p_{k-1} q_{k-1} - p_k q_k) c_k` appearing in
the lifted random dual. -/
@[expose] public def liftedQuadTerm (r : ℕ) (p q c : Fin (r + 2) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ k : Fin r,
    (p k.succ.castSucc * q k.succ.castSucc - p k.succ.succ * q k.succ.succ) * c k.succ.succ

@[simp]
public theorem liftedQuadTerm_apply (r : ℕ) (p q c : Fin (r + 2) → ℝ) :
    liftedQuadTerm r p q c =
      (2 : ℝ)⁻¹ * ∑ k : Fin r,
        (p k.succ.castSucc * q k.succ.castSucc - p k.succ.succ * q k.succ.succ) *
          c k.succ.succ := by rfl

end LiftedParameters

/-! ### 2. Nested Gaussian Cumulant-Generating Recursion -/

section NestedCumulants

/-- Recursive nested exponential moment of depth `k` under a base measure `μ`, parameter weights
`c : Fin (k + 1) → ℝ`, and test function `F : (Fin (k + 1) → Ω) → ℝ`. -/
public def nestedExpMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    (k : ℕ) → (Fin (k + 1) → ℝ) → ((Fin (k + 1) → Ω) → ℝ) → ℝ
  | 0, c, F => ∫ ω, Real.exp (c 0 * F (fun _ ↦ ω)) ∂μ
  | k + 1, c, F =>
      ∫ ω, (nestedExpMoment μ k (fun i ↦ c i.castSucc)
          (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω))) ^
        (c (Fin.last (k + 1)) / c (Fin.last k).castSucc) ∂μ

@[simp]
public theorem nestedExpMoment_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : Fin 1 → ℝ) (F : (Fin 1 → Ω) → ℝ) :
    nestedExpMoment μ 0 c F = ∫ ω, Real.exp (c 0 * F (fun _ ↦ ω)) ∂μ := by rfl

@[simp]
public theorem nestedExpMoment_succ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k : ℕ) (c : Fin (k + 2) → ℝ) (F : (Fin (k + 2) → Ω) → ℝ) :
    nestedExpMoment μ (k + 1) c F =
      ∫ ω, (nestedExpMoment μ k (fun i ↦ c i.castSucc)
          (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω))) ^
        (c (Fin.last (k + 1)) / c (Fin.last k).castSucc) ∂μ := by rfl

/-- Every nested exponential moment is nonnegative. -/
public theorem nestedExpMoment_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k : ℕ) (c : Fin (k + 1) → ℝ) (F : (Fin (k + 1) → Ω) → ℝ) :
    0 ≤ nestedExpMoment μ k c F := by
  induction k with
  | zero => exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  | succ k ih => exact integral_nonneg fun _ ↦ Real.rpow_nonneg (ih _ _) _

/-- Shifting `F` by a constant `a` multiplies `nestedExpMoment μ k c F` by
`exp (c (Fin.last k) * a)`. -/
public theorem nestedExpMoment_add_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k : ℕ) {c : Fin (k + 1) → ℝ} (hc : ∀ i, c i ≠ 0)
    (F : (Fin (k + 1) → Ω) → ℝ) (a : ℝ) :
    nestedExpMoment μ k c (fun v ↦ F v + a) =
      Real.exp (c (Fin.last k) * a) * nestedExpMoment μ k c F := by
  induction k with
  | zero =>
      simp only [nestedExpMoment_zero]
      have hrew (ω : Ω) : Real.exp (c 0 * (F (fun _ ↦ ω) + a)) =
          Real.exp (c (Fin.last 0) * a) * Real.exp (c 0 * F (fun _ ↦ ω)) := by
        rw [mul_add, Real.exp_add, mul_comm]; rfl
      simp_rw [hrew, integral_const_mul]
  | succ k ih =>
      simp only [nestedExpMoment_succ]
      have hexp : (Real.exp (c (Fin.last k).castSucc * a)) ^
          (c (Fin.last (k + 1)) / c (Fin.last k).castSucc) =
          Real.exp (c (Fin.last (k + 1)) * a) := by
        rw [← Real.exp_mul]; congr 1
        have hne := hc (Fin.last k).castSucc; field_simp
      have hrew (ω : Ω) : (nestedExpMoment μ k (fun i ↦ c i.castSucc)
            (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω) + a)) ^
            (c (Fin.last (k + 1)) / c (Fin.last k).castSucc) =
          Real.exp (c (Fin.last (k + 1)) * a) *
            (nestedExpMoment μ k (fun i ↦ c i.castSucc)
              (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω))) ^
              (c (Fin.last (k + 1)) / c (Fin.last k).castSucc) := by
        rw [ih (fun i ↦ hc i.castSucc) (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω)),
          Real.mul_rpow (Real.exp_pos _).le (nestedExpMoment_nonneg _ _ _ _), hexp]
      simp_rw [hrew, integral_const_mul]

/-- Evaluation of `nestedExpMoment` on a constant function under a probability measure. -/
public theorem nestedExpMoment_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ) {c : Fin (k + 1) → ℝ} (hc : ∀ i, c i ≠ 0) (a : ℝ) :
    nestedExpMoment μ k c (fun _ ↦ a) = Real.exp (c (Fin.last k) * a) := by
  induction k with
  | zero => simp [nestedExpMoment_zero]
  | succ k ih =>
      simp only [nestedExpMoment_succ]
      have hexp : (nestedExpMoment μ k (fun i ↦ c i.castSucc) (fun _ ↦ a)) ^
          (c (Fin.last (k + 1)) / c (Fin.last k).castSucc) =
          Real.exp (c (Fin.last (k + 1)) * a) := by
        rw [ih (fun i ↦ hc i.castSucc), ← Real.exp_mul]; congr 1
        have hne := hc (Fin.last k).castSucc; field_simp
      simp [hexp]

/-- Evaluation of `nestedExpMoment` on the zero function under a probability measure, without
requiring nonzero weights. -/
public theorem nestedExpMoment_zero_fun {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ) (c : Fin (k + 1) → ℝ) :
    nestedExpMoment μ k c (fun _ ↦ 0) = 1 := by
  induction k with
  | zero => simp [nestedExpMoment_zero]
  | succ k ih => simp [nestedExpMoment_succ, ih]

/-- Normalized nested Gaussian cumulant-generating functional
`(c_k)⁻¹ ∫ log (nestedExpMoment ...)` used in lifted random duality. -/
public def nestedGaussianCumulant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k : ℕ) (c : Fin (k + 1) → ℝ) (F : (Fin (k + 2) → Ω) → ℝ) : ℝ :=
  (c (Fin.last k))⁻¹ *
    ∫ ω, Real.log (nestedExpMoment μ k c (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω))) ∂μ

@[simp]
public theorem nestedGaussianCumulant_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k : ℕ) (c : Fin (k + 1) → ℝ) (F : (Fin (k + 2) → Ω) → ℝ) :
    nestedGaussianCumulant μ k c F =
      (c (Fin.last k))⁻¹ *
        ∫ ω, Real.log
          (nestedExpMoment μ k c (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω))) ∂μ := by rfl

/-- Evaluation of `nestedGaussianCumulant` on a constant function under a probability measure. -/
public theorem nestedGaussianCumulant_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ) {c : Fin (k + 1) → ℝ} (hc : ∀ i, c i ≠ 0) (a : ℝ) :
    nestedGaussianCumulant μ k c (fun _ ↦ a) = a := by
  simp [nestedGaussianCumulant_apply, nestedExpMoment_const μ k hc a,
    inv_mul_cancel_left₀ (hc (Fin.last k)) a]

/-- Shifting `F` by a constant `a` shifts `nestedGaussianCumulant μ k c F` by `a`. -/
public theorem nestedGaussianCumulant_add_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ) {c : Fin (k + 1) → ℝ} (hc : ∀ i, c i ≠ 0)
    {F : (Fin (k + 2) → Ω) → ℝ}
    (hpos : ∀ᵐ ω ∂μ, 0 < nestedExpMoment μ k c (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω)))
    (hint : Integrable (fun ω ↦
      Real.log (nestedExpMoment μ k c (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω)))) μ)
    (a : ℝ) :
    nestedGaussianCumulant μ k c (fun v ↦ F v + a) = nestedGaussianCumulant μ k c F + a := by
  rw [nestedGaussianCumulant_apply, nestedGaussianCumulant_apply]
  have hae : (fun ω ↦ Real.log (nestedExpMoment μ k c
      (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω) + a))) =ᵐ[μ]
      fun ω ↦ c (Fin.last k) * a +
        Real.log (nestedExpMoment μ k c (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω))) := by
    filter_upwards [hpos] with ω hω
    rw [nestedExpMoment_add_const μ k hc (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω)) a,
      Real.log_mul (Real.exp_pos _).ne' hω.ne', Real.log_exp]
  rw [integral_congr_ae hae, integral_add (integrable_const _) hint, integral_const,
    probReal_univ, one_smul, mul_add, inv_mul_cancel_left₀ (hc (Fin.last k)) a, add_comm]

private lemma fun_fst_snoc {Ω₁ Ω₂ : Type*} {k : ℕ} (v : Fin (k + 1) → Ω₁ × Ω₂) (ω : Ω₁ × Ω₂) :
    (fun i : Fin (k + 2) ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).1) =
      Fin.snoc (α := fun _ ↦ Ω₁) (fun j ↦ (v j).1) ω.1 := by
  funext i; cases i using Fin.lastCases <;> simp

private lemma fun_snd_snoc {Ω₁ Ω₂ : Type*} {k : ℕ} (v : Fin (k + 1) → Ω₁ × Ω₂) (ω : Ω₁ × Ω₂) :
    (fun i : Fin (k + 2) ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).2) =
      Fin.snoc (α := fun _ ↦ Ω₂) (fun j ↦ (v j).2) ω.2 := by
  funext i; cases i using Fin.lastCases <;> simp

private lemma measurePreserving_integral_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  have h := integral_map hφ.measurable.aemeasurable (by rw [hφ.map_eq]; exact hg)
  rw [hφ.map_eq] at h
  exact h.symm

/-- Product factorization of `nestedExpMoment` for sums of decoupled functions on a product
measure `μ₁.prod μ₂`. -/
public theorem nestedExpMoment_prod_add {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₁] [SFinite μ₂]
    (k : ℕ) (c : Fin (k + 1) → ℝ)
    (F₁ : (Fin (k + 1) → Ω₁) → ℝ) (F₂ : (Fin (k + 1) → Ω₂) → ℝ) :
    nestedExpMoment (μ₁.prod μ₂) k c
      (fun ω ↦ F₁ (fun i ↦ (ω i).1) + F₂ (fun i ↦ (ω i).2)) =
      nestedExpMoment μ₁ k c F₁ * nestedExpMoment μ₂ k c F₂ := by
  induction k with
  | zero =>
      simp only [nestedExpMoment_zero]
      simp_rw [mul_add, Real.exp_add]
      exact MeasureTheory.integral_prod_mul
        (fun ω₁ ↦ Real.exp (c 0 * F₁ (fun _ ↦ ω₁)))
        (fun ω₂ ↦ Real.exp (c 0 * F₂ (fun _ ↦ ω₂)))
  | succ k ih =>
      simp only [nestedExpMoment_succ]
      have hrew (ω : Ω₁ × Ω₂) :
          nestedExpMoment (μ₁.prod μ₂) k (fun i ↦ c i.castSucc)
            (fun v ↦ F₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).1) +
              F₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).2)) =
            nestedExpMoment μ₁ k (fun i ↦ c i.castSucc)
              (fun v₁ ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) v₁ ω.1)) *
            nestedExpMoment μ₂ k (fun i ↦ c i.castSucc)
              (fun v₂ ↦ F₂ (Fin.snoc (α := fun _ ↦ Ω₂) v₂ ω.2)) := by
        have hinner :
            (fun v : Fin (k + 1) → Ω₁ × Ω₂ ↦
              F₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).1) +
                F₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).2)) =
              fun v ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) (fun j ↦ (v j).1) ω.1) +
                F₂ (Fin.snoc (α := fun _ ↦ Ω₂) (fun j ↦ (v j).2) ω.2) := by
          funext v; rw [fun_fst_snoc v ω, fun_snd_snoc v ω]
        rw [hinner]
        exact ih (fun i ↦ c i.castSucc)
          (fun v₁ ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) v₁ ω.1))
          (fun v₂ ↦ F₂ (Fin.snoc (α := fun _ ↦ Ω₂) v₂ ω.2))
      simp_rw [hrew, Real.mul_rpow (nestedExpMoment_nonneg _ _ _ _)
        (nestedExpMoment_nonneg _ _ _ _)]
      exact MeasureTheory.integral_prod_mul
        (fun ω₁ ↦ (nestedExpMoment μ₁ k (fun i ↦ c i.castSucc)
          (fun v₁ ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) v₁ ω₁))) ^
            (c (Fin.last (k + 1)) / c (Fin.last k).castSucc))
        (fun ω₂ ↦ (nestedExpMoment μ₂ k (fun i ↦ c i.castSucc)
          (fun v₂ ↦ F₂ (Fin.snoc (α := fun _ ↦ Ω₂) v₂ ω₂))) ^
            (c (Fin.last (k + 1)) / c (Fin.last k).castSucc))

/-- Additivity of `nestedGaussianCumulant` for decoupled sums on a product probability space. -/
public theorem nestedGaussianCumulant_prod_add {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (k : ℕ) (c : Fin (k + 1) → ℝ)
    {F₁ : (Fin (k + 2) → Ω₁) → ℝ} {F₂ : (Fin (k + 2) → Ω₂) → ℝ}
    (hpos₁ : ∀ᵐ ω₁ ∂μ₁,
      0 < nestedExpMoment μ₁ k c (fun v ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) v ω₁)))
    (hpos₂ : ∀ᵐ ω₂ ∂μ₂,
      0 < nestedExpMoment μ₂ k c (fun v ↦ F₂ (Fin.snoc (α := fun _ ↦ Ω₂) v ω₂)))
    (hint₁ : Integrable (fun ω₁ ↦
      Real.log (nestedExpMoment μ₁ k c (fun v ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) v ω₁)))) μ₁)
    (hint₂ : Integrable (fun ω₂ ↦
      Real.log (nestedExpMoment μ₂ k c (fun v ↦ F₂ (Fin.snoc (α := fun _ ↦ Ω₂) v ω₂)))) μ₂) :
    nestedGaussianCumulant (μ₁.prod μ₂) k c
      (fun ω ↦ F₁ (fun i ↦ (ω i).1) + F₂ (fun i ↦ (ω i).2)) =
      nestedGaussianCumulant μ₁ k c F₁ + nestedGaussianCumulant μ₂ k c F₂ := by
  rw [nestedGaussianCumulant_apply, nestedGaussianCumulant_apply, nestedGaussianCumulant_apply]
  have hfst_mp := MeasureTheory.measurePreserving_fst (μ := μ₁) (ν := μ₂)
  have hsnd_mp := MeasureTheory.measurePreserving_snd (μ := μ₁) (ν := μ₂)
  have hae : (fun ω : Ω₁ × Ω₂ ↦ Real.log (nestedExpMoment (μ₁.prod μ₂) k c
      (fun v ↦ F₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).1) +
        F₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).2)))) =ᵐ[μ₁.prod μ₂]
      fun ω : Ω₁ × Ω₂ ↦
        Real.log (nestedExpMoment μ₁ k c (fun v₁ ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) v₁ ω.1))) +
        Real.log (nestedExpMoment μ₂ k c (fun v₂ ↦ F₂ (Fin.snoc (α := fun _ ↦ Ω₂) v₂ ω.2))) := by
    filter_upwards [hfst_mp.quasiMeasurePreserving.ae hpos₁,
      hsnd_mp.quasiMeasurePreserving.ae hpos₂] with ω hω₁ hω₂
    have hinner : (fun v : Fin (k + 1) → Ω₁ × Ω₂ ↦
          F₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).1) +
            F₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) v ω i).2)) =
        fun v ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) (fun j ↦ (v j).1) ω.1) +
          F₂ (Fin.snoc (α := fun _ ↦ Ω₂) (fun j ↦ (v j).2) ω.2) := by
      funext v; rw [fun_fst_snoc v ω, fun_snd_snoc v ω]
    have hprod := nestedExpMoment_prod_add μ₁ μ₂ k c
      (fun v₁ ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) v₁ ω.1))
      (fun v₂ ↦ F₂ (Fin.snoc (α := fun _ ↦ Ω₂) v₂ ω.2))
    rw [hinner, hprod, Real.log_mul hω₁.ne' hω₂.ne']
  have hI₁ : Integrable (fun ω : Ω₁ × Ω₂ ↦ Real.log (nestedExpMoment μ₁ k c
      (fun v₁ ↦ F₁ (Fin.snoc (α := fun _ ↦ Ω₁) v₁ ω.1)))) (μ₁.prod μ₂) :=
    (hfst_mp.integrable_comp hint₁.aestronglyMeasurable).mpr hint₁
  have hI₂ : Integrable (fun ω : Ω₁ × Ω₂ ↦ Real.log (nestedExpMoment μ₂ k c
      (fun v₂ ↦ F₂ (Fin.snoc (α := fun _ ↦ Ω₂) v₂ ω.2)))) (μ₁.prod μ₂) :=
    (hsnd_mp.integrable_comp hint₂.aestronglyMeasurable).mpr hint₂
  rw [integral_congr_ae hae, integral_add hI₁ hI₂,
    measurePreserving_integral_comp hfst_mp hint₁.aestronglyMeasurable,
    measurePreserving_integral_comp hsnd_mp hint₂.aestronglyMeasurable, mul_add]

/-- Transport of `nestedExpMoment` along a measure-preserving measurable equivalence. -/
public theorem nestedExpMoment_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {e : Ω₁ ≃ᵐ Ω₂}
    (he : MeasurePreserving e μ₁ μ₂) (k : ℕ) (c : Fin (k + 1) → ℝ)
    (F : (Fin (k + 1) → Ω₂) → ℝ) :
    nestedExpMoment μ₁ k c (fun v ↦ F (fun i ↦ e (v i))) = nestedExpMoment μ₂ k c F := by
  induction k with
  | zero =>
      simp only [nestedExpMoment_zero]
      rw [← he.map_eq, e.measurableEmbedding.integral_map]
  | succ k ih =>
      simp only [nestedExpMoment_succ]
      have hrew (ω : Ω₁) :
          nestedExpMoment μ₁ k (fun i ↦ c i.castSucc)
            (fun v ↦ F (fun j ↦ e (Fin.snoc (α := fun _ ↦ Ω₁) v ω j))) =
          nestedExpMoment μ₂ k (fun i ↦ c i.castSucc)
            (fun v₂ ↦ F (Fin.snoc (α := fun _ ↦ Ω₂) v₂ (e ω))) := by
        have hsnoc : (fun v : Fin (k + 1) → Ω₁ ↦
            F (fun j ↦ e (Fin.snoc (α := fun _ ↦ Ω₁) v ω j))) =
            fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω₂) (fun i ↦ e (v i)) (e ω)) := by
          funext v; congr 1; funext j; cases j using Fin.lastCases <;> simp
        rw [hsnoc, ih _ (fun v₂ ↦ F (Fin.snoc (α := fun _ ↦ Ω₂) v₂ (e ω)))]
      simp_rw [hrew]
      rw [← he.map_eq, e.measurableEmbedding.integral_map]

/-- Product-measure factorization of `nestedExpMoment` on a family of coordinate functions
over `Fin n`. -/
public theorem nestedExpMoment_pi_sum_family {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n k : ℕ) (c : Fin (k + 1) → ℝ)
    (g : Fin n → (Fin (k + 1) → Ω) → ℝ) :
    nestedExpMoment (Measure.pi fun _ : Fin n ↦ μ) k c
      (fun ω ↦ ∑ i : Fin n, g i (fun j ↦ ω j i)) =
      ∏ i : Fin n, nestedExpMoment μ k c (g i) := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
      exact nestedExpMoment_zero_fun (Measure.pi fun _ : Fin 0 ↦ μ) k c
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
      have he : MeasurePreserving e.symm
          (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
      have htrans := nestedExpMoment_measurePreserving he k c
        (fun ω ↦ ∑ i : Fin (n + 1), g i (fun j ↦ ω j i))
      have hrew : (fun v : Fin (k + 1) → Ω × (Fin n → Ω) ↦
          ∑ i : Fin (n + 1), g i (fun j ↦ e.symm (v j) i)) =
          fun v ↦ g 0 (fun j ↦ (v j).1) + ∑ i : Fin n, g i.succ (fun j ↦ (v j).2 i) := by
        funext v
        rw [Fin.sum_univ_succ]
        refine congr_arg₂ (· + ·) (congrArg (g 0) (funext fun j ↦ ?_))
          (Finset.sum_congr rfl fun i _ ↦ congrArg (g i.succ) (funext fun j ↦ ?_))
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [← htrans, hrew, nestedExpMoment_prod_add μ (Measure.pi fun _ : Fin n ↦ μ) k c
        (g 0) (fun ω ↦ ∑ i : Fin n, g i.succ (fun j ↦ ω j i)),
        ih (fun i ↦ g i.succ), Fin.prod_univ_succ]

/-- Tensorization of `nestedExpMoment` for sums of i.i.d. coordinate functionals. -/
public theorem nestedExpMoment_pi_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n k : ℕ) (c : Fin (k + 1) → ℝ)
    (g : (Fin (k + 1) → Ω) → ℝ) :
    nestedExpMoment (Measure.pi fun _ : Fin n ↦ μ) k c
      (fun ω ↦ ∑ i : Fin n, g (fun j ↦ ω j i)) =
      (nestedExpMoment μ k c g) ^ n := by
  rw [nestedExpMoment_pi_sum_family μ n k c (fun _ ↦ g), Finset.prod_const, Finset.card_fin]

/-- Additivity of `nestedGaussianCumulant` over `n` i.i.d. coordinates under `Measure.pi`. -/
public theorem nestedGaussianCumulant_pi_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n k : ℕ) (c : Fin (k + 1) → ℝ)
    {g : (Fin (k + 2) → Ω) → ℝ}
    (hpos : ∀ᵐ ω ∂μ,
      0 < nestedExpMoment μ k c (fun v ↦ g (Fin.snoc (α := fun _ ↦ Ω) v ω)))
    (hint : Integrable (fun ω ↦
      Real.log (nestedExpMoment μ k c (fun v ↦ g (Fin.snoc (α := fun _ ↦ Ω) v ω)))) μ) :
    nestedGaussianCumulant (Measure.pi fun _ : Fin n ↦ μ) k c
      (fun ω ↦ ∑ i : Fin n, g (fun j ↦ ω j i)) =
      (n : ℝ) * nestedGaussianCumulant μ k c g := by
  rw [nestedGaussianCumulant_apply, nestedGaussianCumulant_apply]
  have heval (i : Fin n) := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  have hpos_pi : ∀ᵐ ω : Fin n → Ω ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ i : Fin n,
      0 < nestedExpMoment μ k c (fun v ↦ g (Fin.snoc (α := fun _ ↦ Ω) v (ω i))) :=
    Filter.eventually_all.mpr fun i ↦ (heval i).quasiMeasurePreserving.ae hpos
  have hae : (fun ω : Fin n → Ω ↦ Real.log (nestedExpMoment (Measure.pi fun _ : Fin n ↦ μ) k c
      (fun v ↦ ∑ i : Fin n, g (fun j ↦ Fin.snoc (α := fun _ ↦ Fin n → Ω) v ω j i)))) =ᵐ[
        Measure.pi fun _ : Fin n ↦ μ]
      fun ω : Fin n → Ω ↦ ∑ i : Fin n,
        Real.log (nestedExpMoment μ k c (fun v ↦ g (Fin.snoc (α := fun _ ↦ Ω) v (ω i)))) := by
    filter_upwards [hpos_pi] with ω hω
    have hrew : (fun v : Fin (k + 1) → Fin n → Ω ↦
          ∑ i : Fin n, g (fun j ↦ Fin.snoc (α := fun _ ↦ Fin n → Ω) v ω j i)) =
        fun v ↦ ∑ i : Fin n, g (Fin.snoc (α := fun _ ↦ Ω) (fun r ↦ v r i) (ω i)) := by
      funext v; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; funext j; cases j using Fin.lastCases <;> simp
    rw [hrew, nestedExpMoment_pi_sum_family μ n k c
      (fun i v ↦ g (Fin.snoc (α := fun _ ↦ Ω) v (ω i))), Real.log_prod (fun i _ ↦ (hω i).ne')]
  have hint_pi (i : Fin n) : Integrable (fun ω : Fin n → Ω ↦
      Real.log (nestedExpMoment μ k c (fun v ↦ g (Fin.snoc (α := fun _ ↦ Ω) v (ω i)))))
      (Measure.pi fun _ : Fin n ↦ μ) :=
    ((heval i).integrable_comp hint.aestronglyMeasurable).mpr hint
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦ hint_pi i]
  have hterm (i : Fin n) : (∫ ω : Fin n → Ω,
      Real.log (nestedExpMoment μ k c (fun v ↦ g (Fin.snoc (α := fun _ ↦ Ω) v (ω i))))
        ∂(Measure.pi fun _ : Fin n ↦ μ)) =
      ∫ ω, Real.log (nestedExpMoment μ k c (fun v ↦ g (Fin.snoc (α := fun _ ↦ Ω) v ω))) ∂μ :=
    measurePreserving_integral_comp (heval i) hint.aestronglyMeasurable
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private theorem abs_exp_sub_one_le (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_or_gt 0 t with ht | ht
  · have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have h2 : Real.exp t * (1 - t) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le).trans_eq
        (Real.exp_neg t ▸ mul_inv_cancel₀ (Real.exp_pos t).ne')
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht)), abs_of_nonneg ht]; linarith
  · have h1 := Real.add_one_le_exp t
    have h2 : -t ≤ (-t) * Real.exp (-t) :=
      le_mul_of_one_le_right (neg_nonneg.mpr ht.le) (Real.one_le_exp (neg_pos.mpr ht).le)
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht.le)), abs_of_neg ht]; linarith

private theorem tendsto_inv_mul_log_of_tendsto_sub_one_div {H : ℝ → ℝ} {L : ℝ}
    (hH0 : H 0 = 1) (htend : Tendsto (fun c : ℝ ↦ (H c - 1) / c) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun c : ℝ ↦ c⁻¹ * Real.log (H c)) (𝓝[>] 0) (𝓝 L) := by
  have hdiff_set : (Set.Ioi (0 : ℝ) \ {0}) = Set.Ioi 0 := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact fun hx ↦ hx.ne'
  have hH_deriv : HasDerivWithinAt H L (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set]
    exact htend.congr' (eventually_nhdsWithin_of_forall fun c _ ↦ by simp [slope_def_field, hH0])
  have hlog := (by simpa [hH0] using Real.hasDerivAt_log one_ne_zero :
    HasDerivAt Real.log 1 (H 0)).comp_hasDerivWithinAt 0 hH_deriv
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set, one_mul] at hlog
  exact hlog.congr' (eventually_nhdsWithin_of_forall fun c _ ↦ by
    simp [slope_def_field, hH0, Real.log_one, div_eq_inv_mul])

private theorem tendsto_inv_mul_log_integral_exp_of_dom {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g b : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hg_meas : AEStronglyMeasurable g μ) (hb_int : Integrable b μ)
    (hexp_int : ∀ c ∈ Set.Ioo (0 : ℝ) r, Integrable (fun ω ↦ Real.exp (c * g ω)) μ)
    (hbdd : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂μ, ‖(Real.exp (c * g ω) - 1) / c‖ ≤ b ω) :
    Tendsto (fun c : ℝ ↦ c⁻¹ * Real.log (∫ ω, Real.exp (c * g ω) ∂μ))
      (𝓝[>] 0) (𝓝 (∫ ω, g ω ∂μ)) := by
  let H : ℝ → ℝ := fun c ↦ ∫ ω, Real.exp (c * g ω) ∂μ
  refine tendsto_inv_mul_log_of_tendsto_sub_one_div (by simp) ?_
  have hrew : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      (H c - 1) / c = ∫ ω, (Real.exp (c * g ω) - 1) / c ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT hr] with c hc
    dsimp [H]
    rw [show (∫ ω, Real.exp (c * g ω) ∂μ) - 1 = ∫ ω, (Real.exp (c * g ω) - 1) ∂μ by
      rw [integral_sub (hexp_int c hc) (integrable_const 1)]; simp, integral_div]
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  refine tendsto_integral_filter_of_dominated_convergence b ?_ hbdd hb_int ?_
  · filter_upwards [self_mem_nhdsWithin] with c _
    have hsm : AEStronglyMeasurable (fun ω ↦ Real.exp (c * g ω) - 1) μ :=
      (Real.continuous_exp.comp_aestronglyMeasurable
        (hg_meas.const_mul c)).sub aestronglyMeasurable_const
    simpa [div_eq_mul_inv] using hsm.mul_const c⁻¹
  · filter_upwards with ω
    have hd : HasDerivAt (fun c : ℝ ↦ Real.exp (c * g ω)) (g ω) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g ω)).exp
    rw [hasDerivAt_iff_tendsto_slope] at hd
    refine (hd.mono_left (nhdsWithin_mono 0
        (fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt (Set.mem_Ioi.mp hx)))).congr'
      (eventually_nhdsWithin_of_forall fun c _ ↦ by simp [slope_def_field])

/-- Zero-temperature (`c → 0⁺`) cumulant limit for nonpositive integrable functionals `g ≤ 0`:
`c⁻¹ * log ∫ exp(c * g) dμ → ∫ g dμ`. -/
public theorem tendsto_inv_mul_log_integral_exp_of_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg_le : ∀ᵐ ω ∂μ, g ω ≤ 0) (hg_int : Integrable g μ) :
    Tendsto (fun c : ℝ ↦ c⁻¹ * Real.log (∫ ω, Real.exp (c * g ω) ∂μ))
      (𝓝[>] 0) (𝓝 (∫ ω, g ω ∂μ)) := by
  refine tendsto_inv_mul_log_integral_exp_of_dom one_pos hg_int.aestronglyMeasurable hg_int.norm
    (fun c ⟨hc0, _⟩ ↦ (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        (hg_int.aestronglyMeasurable.const_mul c)) ?_) ?_
  · filter_upwards [hg_le] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc0.le hω)
  · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    filter_upwards [hg_le] with ω hω
    have hcg : c * g ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hω
    have h1 : c * g ω + 1 ≤ Real.exp (c * g ω) := Real.add_one_le_exp (c * g ω)
    have h2 : Real.exp (c * g ω) ≤ 1 := Real.exp_le_one_iff.mpr hcg
    have hsub_le : (Real.exp (c * g ω) - 1) / c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    have hle_sub : g ω ≤ (Real.exp (c * g ω) - 1) / c := (le_div_iff₀ hc).mpr (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hsub_le, abs_of_nonpos hω]; linarith

/-- Zero-temperature (`c → 0⁺`) cumulant limit under exponential integrability
`Integrable (fun ω ↦ Real.exp (δ * |g ω|)) μ` (`δ > 0`):
`c⁻¹ * log ∫ exp(c * g) dμ → ∫ g dμ`. -/
public theorem tendsto_inv_mul_log_integral_exp_of_exp_abs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hg_meas : AEStronglyMeasurable g μ)
    (hg_exp : Integrable (fun ω ↦ Real.exp (δ * |g ω|)) μ) :
    Tendsto (fun c : ℝ ↦ c⁻¹ * Real.log (∫ ω, Real.exp (c * g ω) ∂μ))
      (𝓝[>] 0) (𝓝 (∫ ω, g ω ∂μ)) := by
  refine tendsto_inv_mul_log_integral_exp_of_dom (half_pos hδ) hg_meas (hg_exp.const_mul (2 / δ))
    (fun c ⟨hc0, hcd⟩ ↦ hg_exp.mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hg_meas.const_mul c))
      (ae_of_all _ fun ω ↦ ?_)) ?_
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self (c * g ω)).trans (by
      rw [abs_mul, abs_of_pos hc0]
      exact mul_le_mul_of_nonneg_right (hcd.le.trans (half_le_self hδ.le)) (abs_nonneg _)))
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with c ⟨hc0, hcd⟩
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hc0]
    have h1 := abs_exp_sub_one_le (c * g ω)
    rw [abs_mul, abs_of_pos hc0] at h1
    have h2 : (c * |g ω| * Real.exp (c * |g ω|)) / c = |g ω| * Real.exp (c * |g ω|) := by
      field_simp [hc0.ne']
    have h3 : |g ω| * Real.exp (c * |g ω|) ≤ |g ω| * Real.exp ((δ / 2) * |g ω|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hcd.le (abs_nonneg _))) (abs_nonneg _)
    have h4 : (δ / 2) * |g ω| ≤ Real.exp ((δ / 2) * |g ω|) := by
      linarith [Real.add_one_le_exp ((δ / 2) * |g ω|)]
    have h5 : |g ω| ≤ (2 / δ) * Real.exp ((δ / 2) * |g ω|) := by
      calc |g ω| = (2 / δ) * ((δ / 2) * |g ω|) := by field_simp [hδ.ne']
        _ ≤ (2 / δ) * Real.exp ((δ / 2) * |g ω|) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : |g ω| * Real.exp ((δ / 2) * |g ω|) ≤ (2 / δ) * Real.exp (δ * |g ω|) := by
      calc |g ω| * Real.exp ((δ / 2) * |g ω|)
          ≤ ((2 / δ) * Real.exp ((δ / 2) * |g ω|)) * Real.exp ((δ / 2) * |g ω|) :=
            mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
        _ = (2 / δ) * Real.exp (δ * |g ω|) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    exact (div_le_div_of_nonneg_right h1 hc0.le).trans (h2.symm ▸ h3.trans h6)

/-- Zero-temperature (`c → 0⁺`) limit of the depth-`0` nested Gaussian cumulant for bounded
measurable functions `F : (Fin 2 → Ω) → ℝ`:
`nestedGaussianCumulant μ 0 (fun _ ↦ c) F → ∫ ω, ∫ ω₀, F (Fin.snoc (fun _ ↦ ω₀) ω) ∂μ ∂μ`. -/
public theorem tendsto_cumulant_zero_nhdsGT {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : (Fin 2 → Ω) → ℝ} {M : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ v, |F v| ≤ M) :
    Tendsto (fun c : ℝ ↦ nestedGaussianCumulant μ 0 (fun _ ↦ c) F)
      (𝓝[>] 0) (𝓝 (∫ ω, ∫ ω₀, F (Fin.snoc (α := fun _ ↦ Ω) (fun _ ↦ ω₀) ω) ∂μ ∂μ)) := by
  let fslice : Ω → Ω → ℝ := fun ω₀ ω ↦ F (Fin.snoc (α := fun _ ↦ Ω) (fun _ : Fin 1 ↦ ω₀) ω)
  have hsnoc_meas :
      Measurable (fun p : Ω × Ω ↦ Fin.snoc (α := fun _ ↦ Ω) (fun _ : Fin 1 ↦ p.1) p.2) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    cases i using Fin.lastCases with
    | cast j => simpa [Fin.snoc] using measurable_fst
    | last => simpa [Fin.snoc] using measurable_snd
  have hF_comp_meas : Measurable (fun p : Ω × Ω ↦ fslice p.1 p.2) := hF_meas.comp hsnoc_meas
  have hslice_meas (ω : Ω) : Measurable (fun ω₀ : Ω ↦ fslice ω₀ ω) :=
    hF_comp_meas.comp (measurable_id.prodMk measurable_const)
  have hrew : ∀ᶠ c in 𝓝[>] (0 : ℝ), nestedGaussianCumulant μ 0 (fun _ ↦ c) F =
      ∫ ω, c⁻¹ * Real.log (∫ ω₀, Real.exp (c * fslice ω₀ ω) ∂μ) ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with c _
    rw [nestedGaussianCumulant_apply, ← integral_const_mul]
    simp_rw [nestedExpMoment_zero]
    rfl
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · filter_upwards [self_mem_nhdsWithin] with c _
    have hsm : StronglyMeasurable (fun p : Ω × Ω ↦ Real.exp (c * fslice p.1 p.2)) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hF_comp_meas)).stronglyMeasurable
    exact ((Real.measurable_log.comp hsm.integral_prod_left'.measurable).const_mul c⁻¹
      ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    filter_upwards with ω
    have hint : Integrable (fun ω₀ ↦ Real.exp (c * fslice ω₀ ω)) μ := by
      refine (integrable_const (Real.exp (c * M))).mono'
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hslice_meas ω))).aestronglyMeasurable
        (ae_of_all _ fun ω₀ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hF_bdd _)) hc.le)
    have hlo : Real.exp (-c * M) ≤ ∫ ω₀, Real.exp (c * fslice ω₀ ω) ∂μ := by
      calc Real.exp (-c * M) = ∫ _, Real.exp (-c * M) ∂μ := by simp
        _ ≤ ∫ ω₀, Real.exp (c * fslice ω₀ ω) ∂μ :=
            integral_mono (integrable_const _) hint fun ω₀ ↦ Real.exp_le_exp.mpr (by
              have := abs_le.mp (hF_bdd (Fin.snoc (α := fun _ ↦ Ω) (fun _ : Fin 1 ↦ ω₀) ω))
              nlinarith)
    have hhi : ∫ ω₀, Real.exp (c * fslice ω₀ ω) ∂μ ≤ Real.exp (c * M) := by
      calc ∫ ω₀, Real.exp (c * fslice ω₀ ω) ∂μ ≤ ∫ _, Real.exp (c * M) ∂μ :=
            integral_mono hint (integrable_const _) fun ω₀ ↦ Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hF_bdd _)) hc.le)
        _ = Real.exp (c * M) := by simp
    have hlog_lo : -c * M ≤ Real.log (∫ ω₀, Real.exp (c * fslice ω₀ ω) ∂μ) := by
      rw [← Real.log_exp (-c * M)]; exact Real.log_le_log (Real.exp_pos _) hlo
    have hlog_hi : Real.log (∫ ω₀, Real.exp (c * fslice ω₀ ω) ∂μ) ≤ c * M := by
      rw [← Real.log_exp (c * M)]; exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlo) hhi
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · calc -M = c⁻¹ * (-c * M) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * Real.log (∫ ω₀, Real.exp (c * fslice ω₀ ω) ∂μ) :=
            mul_le_mul_of_nonneg_left hlog_lo (inv_nonneg.mpr hc.le)
    · calc c⁻¹ * Real.log (∫ ω₀, Real.exp (c * fslice ω₀ ω) ∂μ)
          ≤ c⁻¹ * (c * M) := mul_le_mul_of_nonneg_left hlog_hi (inv_nonneg.mpr hc.le)
        _ = M := by field_simp [hc.ne']
  · filter_upwards with ω
    refine tendsto_inv_mul_log_integral_exp_of_exp_abs (δ := 1) one_pos
      (hslice_meas ω).aestronglyMeasurable ?_
    refine (integrable_const (Real.exp M)).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp
          (hslice_meas ω)))).aestronglyMeasurable
      (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr (hF_bdd _)

end NestedCumulants

/-! ### 3. Square-Root Variational Identity -/

section SqrtTrick

/-- Variational upper bound `a ≤ a ^ 2 / (4 * γ) + γ` for `a ≥ 0` and `γ > 0`. -/
public theorem sqrt_trick_le {a γ : ℝ} (_ha : 0 ≤ a) (hγ : 0 < γ) : a ≤ a ^ 2 / (4 * γ) + γ := by
  have hsq : 0 ≤ (a - 2 * γ) ^ 2 := sq_nonneg (a - 2 * γ)
  have h1 : 4 * γ * a ≤ a ^ 2 + 4 * γ ^ 2 := by linarith
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4 * γ)]
  calc (a - γ) * (4 * γ) = 4 * γ * a - 4 * γ ^ 2 := by ring
    _ ≤ a ^ 2 := by linarith

/-- Equality holds in the square-root variational bound at `γ = a / 2` for `a > 0`. -/
public theorem sqrt_trick_eq_at {a : ℝ} (ha : 0 < a) : a ^ 2 / (4 * (a / 2)) + a / 2 = a := by
  field_simp [ha.ne']
  ring

/-- Exact variational infimum `inf_{γ > 0} (a ^ 2 / (4 * γ) + γ) = a` for all `a ≥ 0`. -/
public theorem sInf_sqrt_trick {a : ℝ} (ha : 0 ≤ a) :
    sInf ((fun γ : ℝ ↦ a ^ 2 / (4 * γ) + γ) '' Set.Ioi 0) = a := by
  have hne : ((fun γ : ℝ ↦ a ^ 2 / (4 * γ) + γ) '' Set.Ioi 0).Nonempty :=
    ⟨a ^ 2 / (4 * 1) + 1, 1, by norm_num, rfl⟩
  have hbdd : BddBelow ((fun γ : ℝ ↦ a ^ 2 / (4 * γ) + γ) '' Set.Ioi 0) :=
    ⟨a, fun _ ⟨γ, hγ, h⟩ ↦ h ▸ sqrt_trick_le ha hγ⟩
  apply le_antisymm
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hle : sInf ((fun γ : ℝ ↦ (0 : ℝ) ^ 2 / (4 * γ) + γ) '' Set.Ioi 0) ≤ ε :=
        (csInf_le hbdd ⟨ε, hε, rfl⟩).trans_eq (by simp)
      linarith
    · exact csInf_le hbdd ⟨a / 2, half_pos ha_pos, sqrt_trick_eq_at ha_pos⟩
  · exact le_csInf hne fun _ ⟨γ, hγ, h⟩ ↦ h ▸ sqrt_trick_le ha hγ

end SqrtTrick

/-! ### 4. Bilinear Random Primal and Fl-RDT Random Dual -/

section FlRdtFramework

/-- Random primal functional `- sup_{x ∈ X, z ∈ Zset} s * sup_{y ∈ Y} (yᵀ G x + f z y)`. -/
@[expose] public def flRdtRandomPrimal {m n : ℕ} {Z : Type*} (G : Matrix (Fin m) (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) (Zset : Set Z)
    (f : Z → (Fin m → ℝ) → ℝ) (s : ℝ) : ℝ :=
  -sSup ((fun p : (Fin n → ℝ) × Z ↦
    s * sSup ((fun y : Fin m → ℝ ↦ dotProduct y (G *ᵥ p.1) + f p.2 y) '' Y)) '' (X ×ˢ Zset))

public theorem flRdtRandomPrimal_apply {m n : ℕ} {Z : Type*} (G : Matrix (Fin m) (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) (Zset : Set Z)
    (f : Z → (Fin m → ℝ) → ℝ) (s : ℝ) :
    flRdtRandomPrimal G X Y Zset f s =
      -sSup ((fun p : (Fin n → ℝ) × Z ↦
        s * sSup ((fun y : Fin m → ℝ ↦ dotProduct y (G *ᵥ p.1) + f p.2 y) '' Y)) ''
          (X ×ˢ Zset)) := by rfl

/-- Decoupled lifted dual objective `D_{0,S,∞}` at lifting depth `k` (`r = k + 2`). -/
@[expose] public def flRdtDualObjective {m n : ℕ} {Z : Type*} (k : ℕ) (p q : Fin (k + 4) → ℝ)
    (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) (Zset : Set Z)
    (f : Z → (Fin m → ℝ) → ℝ) (s : ℝ)
    (hu : Fin (k + 2) → (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  sSup ((fun xz : (Fin n → ℝ) × Z ↦ s * sSup ((fun y : Fin m → ℝ ↦
    Real.sqrt n * f xz.2 y +
      Real.sqrt n * dotProduct (∑ j : Fin (k + 2), liftedIncrement (k + 2) q j • (hu j).1) xz.1 +
      Real.sqrt n * dotProduct y
        (∑ j : Fin (k + 2), liftedIncrement (k + 2) p j • (hu j).2)) '' Y)) '' (X ×ˢ Zset))

public theorem flRdtDualObjective_apply {m n : ℕ} {Z : Type*} (k : ℕ) (p q : Fin (k + 4) → ℝ)
    (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) (Zset : Set Z)
    (f : Z → (Fin m → ℝ) → ℝ) (s : ℝ)
    (hu : Fin (k + 2) → (Fin n → ℝ) × (Fin m → ℝ)) :
    flRdtDualObjective k p q X Y Zset f s hu =
      sSup ((fun xz : (Fin n → ℝ) × Z ↦ s * sSup ((fun y : Fin m → ℝ ↦
        Real.sqrt n * f xz.2 y +
          Real.sqrt n *
            dotProduct (∑ j : Fin (k + 2), liftedIncrement (k + 2) q j • (hu j).1) xz.1 +
          Real.sqrt n * dotProduct y
            (∑ j : Fin (k + 2), liftedIncrement (k + 2) p j • (hu j).2)) '' Y)) ''
          (X ×ˢ Zset)) := by rfl

/-- Normalized nested Gaussian cumulant `ψ̄_{S,∞} = n⁻¹ * nestedGaussianCumulant ...` for the
decoupled lifted dual objective. -/
@[expose] public def flRdtBarPsi {m n : ℕ} {Z : Type*} (k : ℕ) (p q : Fin (k + 4) → ℝ)
    (c : Fin (k + 1) → ℝ) (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) (Zset : Set Z)
    (f : Z → (Fin m → ℝ) → ℝ) (s : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * nestedGaussianCumulant
    ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
    k c (flRdtDualObjective k p q X Y Zset f s)

public theorem flRdtBarPsi_apply {m n : ℕ} {Z : Type*} (k : ℕ) (p q : Fin (k + 4) → ℝ)
    (c : Fin (k + 1) → ℝ) (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) (Zset : Set Z)
    (f : Z → (Fin m → ℝ) → ℝ) (s : ℝ) :
    flRdtBarPsi k p q c X Y Zset f s =
      (n : ℝ)⁻¹ * nestedGaussianCumulant
        ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
        k c (flRdtDualObjective k p q X Y Zset f s) := by rfl

/-- Fully lifted random dual `ψ_{rd}(p, q, c)` at lifting depth `r = k + 2`, using full
parameter vectors `p, q, c : Fin (k + 4) → ℝ` (`c₂, ..., c_{k+2}` enter `flRdtBarPsi`). -/
@[expose] public def flRdtRandomDual {m n : ℕ} {Z : Type*} (k : ℕ) (p q c : Fin (k + 4) → ℝ)
    (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) (Zset : Set Z)
    (f : Z → (Fin m → ℝ) → ℝ) (s : ℝ) : ℝ :=
  liftedQuadTerm (k + 2) p q c -
    flRdtBarPsi k p q (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩) X Y Zset f s

public theorem flRdtRandomDual_apply {m n : ℕ} {Z : Type*} (k : ℕ) (p q c : Fin (k + 4) → ℝ)
    (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) (Zset : Set Z)
    (f : Z → (Fin m → ℝ) → ℝ) (s : ℝ) :
    flRdtRandomDual k p q c X Y Zset f s =
      liftedQuadTerm (k + 2) p q c -
        flRdtBarPsi k p q (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩) X Y Zset f s := by rfl

/-- Interior stationarity of `flRdtRandomDual`: all coordinate partial derivatives with respect
to the interior entries `p₂, ..., p_r`, `q₂, ..., q_r`, and `c₂, ..., c_r` (`r = k + 2`) exist
and vanish at `(p, q, c)`. -/
@[expose] public def IsFlRdtStationary {m n : ℕ} {Z : Type*} (k : ℕ) (p q c : Fin (k + 4) → ℝ)
    (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) (Zset : Set Z)
    (f : Z → (Fin m → ℝ) → ℝ) (s : ℝ) : Prop :=
  ∀ j : Fin (k + 1),
    let idx : Fin (k + 4) := ⟨j.val + 2, by omega⟩
    HasDerivAt (fun t : ℝ ↦ flRdtRandomDual k (Function.update p idx t) q c X Y Zset f s)
      0 (p idx) ∧
    HasDerivAt (fun t : ℝ ↦ flRdtRandomDual k p (Function.update q idx t) c X Y Zset f s)
      0 (q idx) ∧
    HasDerivAt (fun t : ℝ ↦ flRdtRandomDual k p q (Function.update c idx t) X Y Zset f s)
      0 (c idx)

/-- Characterization of `PaperLib.ProbabilityTheory.IsFlRdtStationary`. -/
public theorem isFlRdtStationary_iff {m n : ℕ} {Z : Type*} {k : ℕ} {p q c : Fin (k + 4) → ℝ}
    {X : Set (Fin n → ℝ)} {Y : Set (Fin m → ℝ)} {Zset : Set Z}
    {f : Z → (Fin m → ℝ) → ℝ} {s : ℝ} :
    IsFlRdtStationary k p q c X Y Zset f s ↔
      ∀ j : Fin (k + 1),
        let idx : Fin (k + 4) := ⟨j.val + 2, by omega⟩
        HasDerivAt (fun t : ℝ ↦ flRdtRandomDual k (Function.update p idx t) q c X Y Zset f s)
          0 (p idx) ∧
        HasDerivAt (fun t : ℝ ↦ flRdtRandomDual k p (Function.update q idx t) c X Y Zset f s)
          0 (q idx) ∧
        HasDerivAt (fun t : ℝ ↦ flRdtRandomDual k p q (Function.update c idx t) X Y Zset f s)
          0 (c idx) := by rfl

universe u

/-- Proportional-regime bilinear setup for fully lifted random duality: `m n / n → α > 0`,
eventual nonemptiness and unit-sphere containment of `X n` and `Y n`, eventual nonemptiness and
uniform boundedness of `f n` on `Zset n × Y n`, and sign choice `s ∈ {-1, 1}`. -/
@[expose] public def IsProportionalFlRdtSetup {Z : ℕ → Type u} (α : ℝ) (m : ℕ → ℕ)
    (X : ∀ n : ℕ, Set (Fin n → ℝ)) (Y : ∀ n : ℕ, Set (Fin (m n) → ℝ))
    (Zset : ∀ n : ℕ, Set (Z n)) (f : ∀ n : ℕ, Z n → (Fin (m n) → ℝ) → ℝ)
    (s : ℝ) : Prop :=
  0 < α ∧
  Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α) ∧
  (∀ᶠ n in atTop, (X n).Nonempty ∧ X n ⊆ {v : Fin n → ℝ | dotProduct v v = 1} ∧
    (Y n).Nonempty ∧ Y n ⊆ {v : Fin (m n) → ℝ | dotProduct v v = 1} ∧
    (Zset n).Nonempty ∧ ∃ M : ℝ, ∀ z ∈ Zset n, ∀ y ∈ Y n, |f n z y| ≤ M) ∧
  (s = -1 ∨ s = 1)

/-- Characterization of `PaperLib.ProbabilityTheory.IsProportionalFlRdtSetup`. -/
public theorem isProportionalFlRdtSetup_iff {Z : ℕ → Type u} {α : ℝ} {m : ℕ → ℕ}
    {X : ∀ n : ℕ, Set (Fin n → ℝ)} {Y : ∀ n : ℕ, Set (Fin (m n) → ℝ)}
    {Zset : ∀ n : ℕ, Set (Z n)} {f : ∀ n : ℕ, Z n → (Fin (m n) → ℝ) → ℝ} {s : ℝ} :
    IsProportionalFlRdtSetup α m X Y Zset f s ↔
      0 < α ∧ Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α) ∧
      (∀ᶠ n in atTop, (X n).Nonempty ∧ X n ⊆ {v : Fin n → ℝ | dotProduct v v = 1} ∧
        (Y n).Nonempty ∧ Y n ⊆ {v : Fin (m n) → ℝ | dotProduct v v = 1} ∧
        (Zset n).Nonempty ∧ ∃ M : ℝ, ∀ z ∈ Zset n, ∀ y ∈ Y n, |f n z y| ≤ M) ∧
      (s = -1 ∨ s = 1) := by rfl

/-- Asymptotic lifted stationarity condition for parameter families `(p, q, c)` indexed by
lifting depth `k` (`r = k + 2`) and dimension `n`: eventually valid overlap and positive weight
sequences satisfying `IsFlRdtStationary`, with `p₁, q₁, c₁ → 1` along `atTop ×ˢ atTop`. -/
@[expose] public def IsAsymptoticStationaryFlRdtSeq {m : ℕ → ℕ} {Z : ℕ → Type u}
    (X : ∀ n : ℕ, Set (Fin n → ℝ)) (Y : ∀ n : ℕ, Set (Fin (m n) → ℝ))
    (Zset : ∀ n : ℕ, Set (Z n)) (f : ∀ n : ℕ, Z n → (Fin (m n) → ℝ) → ℝ) (s : ℝ)
    (p q c : (k : ℕ) → ℕ → Fin (k + 4) → ℝ) : Prop :=
  (∀ᶠ kn : ℕ × ℕ in atTop ×ˢ atTop,
    IsLiftedOverlapSeq (kn.1 + 2) (p kn.1 kn.2) ∧
    IsLiftedOverlapSeq (kn.1 + 2) (q kn.1 kn.2) ∧
    IsLiftedWeightSeq (kn.1 + 2) (c kn.1 kn.2) ∧
    IsFlRdtStationary kn.1 (p kn.1 kn.2) (q kn.1 kn.2) (c kn.1 kn.2)
      (X kn.2) (Y kn.2) (Zset kn.2) (f kn.2) s) ∧
  Tendsto (fun kn : ℕ × ℕ ↦ p kn.1 kn.2 ⟨1, by omega⟩) (atTop ×ˢ atTop) (𝓝 1) ∧
  Tendsto (fun kn : ℕ × ℕ ↦ q kn.1 kn.2 ⟨1, by omega⟩) (atTop ×ˢ atTop) (𝓝 1) ∧
  Tendsto (fun kn : ℕ × ℕ ↦ c kn.1 kn.2 ⟨1, by omega⟩) (atTop ×ˢ atTop) (𝓝 1)

/-- Characterization of `PaperLib.ProbabilityTheory.IsAsymptoticStationaryFlRdtSeq`. -/
public theorem isAsymptoticStationaryFlRdtSeq_iff {m : ℕ → ℕ} {Z : ℕ → Type u}
    {X : ∀ n : ℕ, Set (Fin n → ℝ)} {Y : ∀ n : ℕ, Set (Fin (m n) → ℝ)}
    {Zset : ∀ n : ℕ, Set (Z n)} {f : ∀ n : ℕ, Z n → (Fin (m n) → ℝ) → ℝ} {s : ℝ}
    {p q c : (k : ℕ) → ℕ → Fin (k + 4) → ℝ} :
    IsAsymptoticStationaryFlRdtSeq X Y Zset f s p q c ↔
      (∀ᶠ kn : ℕ × ℕ in atTop ×ˢ atTop,
        IsLiftedOverlapSeq (kn.1 + 2) (p kn.1 kn.2) ∧
        IsLiftedOverlapSeq (kn.1 + 2) (q kn.1 kn.2) ∧
        IsLiftedWeightSeq (kn.1 + 2) (c kn.1 kn.2) ∧
        IsFlRdtStationary kn.1 (p kn.1 kn.2) (q kn.1 kn.2) (c kn.1 kn.2)
          (X kn.2) (Y kn.2) (Zset kn.2) (f kn.2) s) ∧
      Tendsto (fun kn : ℕ × ℕ ↦ p kn.1 kn.2 ⟨1, by omega⟩) (atTop ×ˢ atTop) (𝓝 1) ∧
      Tendsto (fun kn : ℕ × ℕ ↦ q kn.1 kn.2 ⟨1, by omega⟩) (atTop ×ˢ atTop) (𝓝 1) ∧
      Tendsto (fun kn : ℕ × ℕ ↦ c kn.1 kn.2 ⟨1, by omega⟩) (atTop ×ˢ atTop) (𝓝 1) := by rfl

/-- Density of lifted overlap sequences `(p, q)` in `[0, 1]`: every nontrivial subinterval
`(a, b) ⊆ [0, 1]` eventually contains entries of both `p` and `q`. -/
@[expose] public def HasDenseLiftedOverlaps (p q : (k : ℕ) → ℕ → Fin (k + 4) → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ᶠ kn : ℕ × ℕ in atTop ×ˢ atTop,
    (∃ i : Fin (kn.1 + 4), p kn.1 kn.2 i ∈ Set.Ioo a b) ∧
    (∃ i : Fin (kn.1 + 4), q kn.1 kn.2 i ∈ Set.Ioo a b)

/-- Characterization of `PaperLib.ProbabilityTheory.HasDenseLiftedOverlaps`. -/
public theorem hasDenseLiftedOverlaps_iff {p q : (k : ℕ) → ℕ → Fin (k + 4) → ℝ} :
    HasDenseLiftedOverlaps p q ↔ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∀ᶠ kn : ℕ × ℕ in atTop ×ˢ atTop,
        (∃ i : Fin (kn.1 + 4), p kn.1 kn.2 i ∈ Set.Ioo a b) ∧
        (∃ i : Fin (kn.1 + 4), q kn.1 kn.2 i ∈ Set.Ioo a b) := by rfl

end FlRdtFramework

end PaperLib.ProbabilityTheory
