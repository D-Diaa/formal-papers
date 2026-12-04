/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Abstract Matrix Reflection Positivity Trace Inequality

Finite-dimensional matrix reflection positivity trace bounds via the Lie--Trotter product formula
and product-measure Cauchy--Schwarz integration:

* `QuantumSpin.conjMat`: entrywise complex conjugation of a complex matrix.
* `QuantumSpin.trace_exp_reflectionPositivity_diag_nonneg`,
  `QuantumSpin.trace_exp_reflectionPositivity_diag_im`: positivity and reality of the
  reflection-symmetric diagonal traces.
* `QuantumSpin.trace_exp_reflectionPositivity_integral`: integral-form reflection positivity
  trace inequality for `NormedSpace.exp (A ⊗ₖ 1 + 1 ⊗ₖ B + ∫ i, C i ⊗ₖ D i ∂μ)`.
* `QuantumSpin.trace_exp_reflectionPositivity_sum`: finite-sum specialization for nonnegative
  weights `w : ι → ℝ`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory NormedSpace Set Topology
open scoped BigOperators ENNReal Kronecker Matrix

namespace QuantumSpin

/-- Entrywise complex conjugation of a complex matrix. -/
def conjMat {α : Type*} (X : Matrix α α ℂ) : Matrix α α ℂ :=
  X.map (starRingEnd ℂ)

@[simp]
theorem conjMat_apply {α : Type*} (X : Matrix α α ℂ) (i j : α) :
    conjMat X i j = starRingEnd ℂ (X i j) :=
  rfl

@[simp]
theorem conjMat_zero {α : Type*} : conjMat (0 : Matrix α α ℂ) = 0 := by
  ext i j; simp

@[simp]
theorem conjMat_one {α : Type*} [DecidableEq α] : conjMat (1 : Matrix α α ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
theorem conjMat_add {α : Type*} (X Y : Matrix α α ℂ) :
    conjMat (X + Y) = conjMat X + conjMat Y := by
  ext i j; simp

@[simp]
theorem conjMat_sub {α : Type*} (X Y : Matrix α α ℂ) :
    conjMat (X - Y) = conjMat X - conjMat Y := by
  ext i j; simp

@[simp]
theorem conjMat_mul {α : Type*} [Fintype α] (X Y : Matrix α α ℂ) :
    conjMat (X * Y) = conjMat X * conjMat Y := by
  ext i j; simp [Matrix.mul_apply]

@[simp]
theorem conjMat_smul_real {α : Type*} (r : ℝ) (X : Matrix α α ℂ) :
    conjMat (r • X) = r • conjMat X := by
  ext i j; simp

@[simp]
theorem conjMat_conjMat {α : Type*} (X : Matrix α α ℂ) :
    conjMat (conjMat X) = X := by
  ext i j; simp

@[simp]
theorem conjMat_kronecker {α β : Type*} (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    conjMat (X ⊗ₖ Y) = conjMat X ⊗ₖ conjMat Y := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

@[simp]
theorem trace_conjMat {α : Type*} [Fintype α] (X : Matrix α α ℂ) :
    (conjMat X).trace = starRingEnd ℂ X.trace := by
  simp [Matrix.trace]

private def conjMatAlgHom (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix α α ℂ →ₐ[ℝ] Matrix α α ℂ where
  toFun := conjMat
  map_one' := conjMat_one
  map_mul' := conjMat_mul
  map_zero' := conjMat_zero
  map_add' := conjMat_add
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h]

private def kroneckerOneAlgHom (α β : Type*) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] :
    Matrix α α ℂ →ₐ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix β β ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A₁ A₂ := by rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' A₁ A₂ := Matrix.add_kronecker A₁ A₂ 1
  commutes' c := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
      simp [Algebra.algebraMap_eq_smul_one, h₁, h₂]

private def oneKroneckerAlgHom (α β : Type*) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] :
    Matrix β β ℂ →ₐ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun B := (1 : Matrix α α ℂ) ⊗ₖ B
  map_one' := Matrix.one_kronecker_one
  map_mul' B₁ B₂ := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' B₁ B₂ := Matrix.kronecker_add 1 B₁ B₂
  commutes' c := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
      simp [Algebra.algebraMap_eq_smul_one, h₁, h₂]

section AbstractReflectionPositivity

open scoped Matrix.Norms.L2Operator

@[simp]
theorem exp_conjMat {α : Type*} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) :
    NormedSpace.exp (conjMat X) = conjMat (NormedSpace.exp X) := by
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hcont : Continuous (conjMatAlgHom α).toRingHom :=
    (conjMatAlgHom α).toLinearMap.continuous_of_finiteDimensional
  exact (NormedSpace.map_exp (conjMatAlgHom α).toRingHom hcont X).symm

private lemma exp_kronecker_add_kronecker {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℝ (Matrix β β ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix β β ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℝ (Matrix (α × β) (α × β) ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (α × β) (α × β) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hcomm : Commute (A ⊗ₖ (1 : Matrix β β ℂ)) ((1 : Matrix α α ℂ) ⊗ₖ B) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      mul_one, one_mul, mul_one, one_mul]
  have hcont1 : Continuous (kroneckerOneAlgHom α β).toRingHom :=
    ((kroneckerOneAlgHom α β).toLinearMap.restrictScalars ℝ).continuous_of_finiteDimensional
  have hcont2 : Continuous (oneKroneckerAlgHom α β).toRingHom :=
    ((oneKroneckerAlgHom α β).toLinearMap.restrictScalars ℝ).continuous_of_finiteDimensional
  have h1 : NormedSpace.exp (A ⊗ₖ (1 : Matrix β β ℂ)) = NormedSpace.exp A ⊗ₖ 1 :=
    (NormedSpace.map_exp (kroneckerOneAlgHom α β).toRingHom hcont1 A).symm
  have h2 : NormedSpace.exp ((1 : Matrix α α ℂ) ⊗ₖ B) = 1 ⊗ₖ NormedSpace.exp B :=
    (NormedSpace.map_exp (oneKroneckerAlgHom α β).toRingHom hcont2 B).symm
  rw [NormedSpace.exp_add_of_commute hcomm, h1, h2, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

private lemma norm_pow_sub_pow_le {A : Type*} [NormedRing A]
    (X Y : A) {M : ℝ} (hM : 0 ≤ M) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) :
    ∀ n : ℕ, ‖X ^ (n + 1) - Y ^ (n + 1)‖ ≤ ((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖
  | 0 => by simp
  | n + 1 => by
    have ih := norm_pow_sub_pow_le X Y hM hX hY n
    have hsplit : X ^ (n + 2) - Y ^ (n + 2) =
        X ^ (n + 1) * (X - Y) + (X ^ (n + 1) - Y ^ (n + 1)) * Y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [hsplit]
    calc ‖X ^ (n + 1) * (X - Y) + (X ^ (n + 1) - Y ^ (n + 1)) * Y‖
        ≤ ‖X ^ (n + 1) * (X - Y)‖ + ‖(X ^ (n + 1) - Y ^ (n + 1)) * Y‖ := norm_add_le _ _
      _ ≤ ‖X ^ (n + 1)‖ * ‖X - Y‖ + ‖X ^ (n + 1) - Y ^ (n + 1)‖ * ‖Y‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ M ^ (n + 1) * ‖X - Y‖ + (((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖) * M :=
        add_le_add
          (mul_le_mul_of_nonneg_right ((norm_pow_le' X (Nat.succ_pos n)).trans
            (pow_le_pow_left₀ (norm_nonneg X) hX _)) (norm_nonneg _))
          (mul_le_mul ih hY (norm_nonneg _) (by positivity))
      _ = ((n + 2 : ℕ) : ℝ) * M ^ (n + 1) * ‖X - Y‖ := by push_cast; rw [pow_succ]; ring

private lemma norm_list_ofFn_prod_le {A : Type*} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) :
    ∀ (N : ℕ) (f : Fin N → A), ‖(List.ofFn f).prod‖ ≤ (List.ofFn (fun k ↦ ‖f k‖)).prod
  | 0, _ => by simpa using h1
  | N + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_list_ofFn_prod_le h1 N (fun k ↦ f k.succ)) (norm_nonneg _))

private lemma tendsto_exp_mul_one_add_pow {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Matrix α α ℂ) :
    Tendsto
      (fun N : ℕ ↦ (NormedSpace.exp ((N : ℝ)⁻¹ • P) * (1 + (N : ℝ)⁻¹ • Q)) ^ N)
      atTop (𝓝 (NormedSpace.exp (P + Q))) := by
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let X : ℝ → Matrix α α ℂ := fun t ↦ NormedSpace.exp (t • P) * (1 + t • Q)
  let Y : ℝ → Matrix α α ℂ := fun t ↦ NormedSpace.exp (t • (P + Q))
  have hquad : (fun Z : Matrix α α ℂ ↦ NormedSpace.exp Z - (1 + Z))
      =O[𝓝 (0 : Matrix α α ℂ)] fun Z ↦ ‖Z‖ ^ 2 := by
    have hcube : (fun Z : Matrix α α ℂ ↦ ‖Z‖ ^ 3) =O[𝓝 (0 : Matrix α α ℂ)] fun Z ↦ ‖Z‖ ^ 2 := by
      refine IsBigO.of_bound 1 (Metric.eventually_nhds_iff.2 ⟨1, one_pos, fun Z hZ ↦ ?_⟩)
      have hZ_le : ‖Z‖ ≤ 1 := by simpa using hZ.le
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg Z) 3),
        Real.norm_of_nonneg (sq_nonneg ‖Z‖), one_mul, pow_succ']
      exact mul_le_of_le_one_left (sq_nonneg _) hZ_le
    have h1 := (NormedSpace.isBigO_exp_sub_quadratic ℝ (A := Matrix α α ℂ)).trans hcube
    have h2 : (fun Z : Matrix α α ℂ ↦ (2⁻¹ : ℝ) • Z ^ 2)
        =O[𝓝 (0 : Matrix α α ℂ)] fun Z ↦ ‖Z‖ ^ 2 :=
      ((isBigO_refl (fun Z : Matrix α α ℂ ↦ Z) (𝓝 0)).norm_right.pow 2).const_smul_left (2⁻¹ : ℝ)
    refine (h1.add h2).congr' (Eventually.of_forall fun Z ↦ ?_) EventuallyEq.rfl
    abel_nf
  have hsmul_sq : ∀ A : Matrix α α ℂ,
      (fun t : ℝ ↦ NormedSpace.exp (t • A) - (1 + t • A)) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 2 := by
    intro A
    have ht0 : Tendsto (fun t : ℝ ↦ t • A) (𝓝 0) (𝓝 (0 : Matrix α α ℂ)) :=
      (continuous_id.smul continuous_const).tendsto' 0 (0 : Matrix α α ℂ) (zero_smul ℝ A)
    refine (hquad.comp_tendsto ht0).trans
      (IsBigO.of_bound (‖A‖ ^ 2) (Eventually.of_forall fun t ↦ ?_))
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      abs_of_nonneg (sq_nonneg t), abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖A‖)),
      mul_comm]
    exact le_rfl
  have hbddQ : (fun t : ℝ ↦ 1 + t • Q) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    refine Tendsto.isBigO_one ℝ (c := (1 : Matrix α α ℂ)) ?_
    have hc : Continuous (fun t : ℝ ↦ (1 : Matrix α α ℂ) + t • Q) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hc.tendsto' 0 1 (by simp)
  have hPQ_term : (fun t : ℝ ↦ t ^ 2 • (P * Q)) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 2 := by
    refine IsBigO.of_bound ‖P * Q‖ (Eventually.of_forall fun t ↦ ?_)
    simp only [norm_smul, Real.norm_of_nonneg (sq_nonneg t), mul_comm]
    exact le_rfl
  have hdiff : (fun t : ℝ ↦ X t - Y t) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 2 := by
    have hmulQ : (fun t : ℝ ↦ (NormedSpace.exp (t • P) - (1 + t • P)) * (1 + t • Q))
        =O[𝓝 (0 : ℝ)] fun t ↦ t ^ 2 :=
      ((hsmul_sq P).mul hbddQ).congr_right fun t ↦ mul_one (t ^ 2)
    have hsum := (hPQ_term.add hmulQ).sub (hsmul_sq (P + Q))
    refine hsum.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [X, Y]
    have halg : (1 + t • P) * (1 + t • Q) - (1 + t • (P + Q)) = t ^ 2 • (P * Q) := by
      simp only [sub_eq_add_neg, neg_add, add_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, ← sq, add_assoc]
      abel
    rw [← halg]
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_add, add_mul, neg_mul,
      one_mul, mul_one, smul_add, add_assoc]
    abel
  obtain ⟨C, _, hC⟩ := hdiff.exists_nonneg
  have hC_bound : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖X t - Y t‖ ≤ C * ‖t ^ 2‖ := hC.bound
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hC_bound
  have hlim_zero : Tendsto (fun N : ℕ ↦ (Real.exp (‖P‖ + ‖Q‖) * C) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_inv_atTop_nhds_zero_nat.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)),
    hlim_zero.eventually (gt_mem_nhds hε)] with N hN1 hNδ hNε
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN1
  rcases Nat.exists_eq_succ_of_ne_zero hN0 with ⟨k, rfl⟩
  let t : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  have hY_pow : Y t ^ (k + 1) = NormedSpace.exp (P + Q) := by
    dsimp only [Y]
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
  rw [dist_eq_norm, ← hY_pow]
  let M : ℝ := Real.exp (t * (‖P‖ + ‖Q‖))
  have hM_ge : 1 ≤ M := Real.one_le_exp (by positivity)
  have hX_le : ‖X t‖ ≤ M := by
    have h1 : ‖NormedSpace.exp (t • P)‖ ≤ Real.exp (t * ‖P‖) := by
      refine (TauCeti.norm_exp_le_exp_norm Matrix.l2_opNorm_one_le (t • P)).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h2 : ‖(1 : Matrix α α ℂ) + t • Q‖ ≤ Real.exp (t * ‖Q‖) := by
      calc ‖(1 : Matrix α α ℂ) + t • Q‖
          ≤ ‖(1 : Matrix α α ℂ)‖ + ‖t • Q‖ := norm_add_le _ _
        _ ≤ 1 + t * ‖Q‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          exact add_le_add Matrix.l2_opNorm_one_le le_rfl
        _ ≤ Real.exp (t * ‖Q‖) := by linarith [Real.add_one_le_exp (t * ‖Q‖)]
    calc ‖X t‖
        ≤ ‖NormedSpace.exp (t • P)‖ * ‖(1 : Matrix α α ℂ) + t • Q‖ := norm_mul_le _ _
      _ ≤ Real.exp (t * ‖P‖) * Real.exp (t * ‖Q‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = M := by dsimp only [M]; rw [← Real.exp_add, mul_add]
  have hY_le : ‖Y t‖ ≤ M := by
    refine (TauCeti.norm_exp_le_exp_norm Matrix.l2_opNorm_one_le _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (norm_add_le P Q) ht_pos.le
  have hdiff_le : ‖X t - Y t‖ ≤ C * t ^ 2 := by
    have ht_dist : dist t (0 : ℝ) < δ := hNδ
    have hbd := hδ ht_dist
    rwa [Real.norm_of_nonneg (sq_nonneg t)] at hbd
  have hMk_le : M ^ k ≤ Real.exp (‖P‖ + ‖Q‖) := by
    calc M ^ k ≤ M ^ (k + 1) := pow_le_pow_right₀ hM_ge (Nat.le_succ k)
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * (t * (‖P‖ + ‖Q‖))) := by
        dsimp only [M]; rw [← Real.exp_nat_mul]
      _ = Real.exp (‖P‖ + ‖Q‖) := by
        dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc ‖X t ^ (k + 1) - Y t ^ (k + 1)‖
      ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * ‖X t - Y t‖ :=
        norm_pow_sub_pow_le (X t) (Y t) (zero_le_one.trans hM_ge) hX_le hY_le k
    _ ≤ ((k + 1 : ℕ) : ℝ) * Real.exp (‖P‖ + ‖Q‖) * (C * t ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMk_le (by positivity))
          hdiff_le (norm_nonneg _) (by positivity)
    _ = (Real.exp (‖P‖ + ‖Q‖) * C) / ((k + 1 : ℕ) : ℝ) := by dsimp only [t]; field_simp
    _ < ε := hNε

private lemma norm_sq_le_card_sq_mul_kronecker_conjMat {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) :
    ‖M‖ ^ 2 ≤ (Fintype.card α : ℝ) ^ 2 * ‖M ⊗ₖ conjMat M‖ := by
  let S : ℝ := Real.sqrt (∑ i : α, ∑ j : α, ‖M i j‖ ^ 2)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hop : ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) M‖ ≤ S := by
    refine ContinuousLinearMap.opNorm_le_bound _ hS_nonneg fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS_nonneg (norm_nonneg v))).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    have hrow : ∀ i : α,
        ‖∑ j : α, M i j * v.ofLp j‖ ^ 2 ≤
          (∑ j : α, ‖M i j‖ ^ 2) * (∑ j : α, ‖v.ofLp j‖ ^ 2) := fun i ↦ by
      calc ‖∑ j : α, M i j * v.ofLp j‖ ^ 2
          ≤ (∑ j : α, ‖M i j * v.ofLp j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ j : α, ‖M i j‖ * ‖v.ofLp j‖) ^ 2 := by simp only [norm_mul]
        _ ≤ (∑ j : α, ‖M i j‖ ^ 2) * (∑ j : α, ‖v.ofLp j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖v.ofLp j‖)
    calc ∑ i : α, ‖∑ j : α, M i j * v.ofLp j‖ ^ 2
        ≤ ∑ i : α, (∑ j : α, ‖M i j‖ ^ 2) * (∑ j : α, ‖v.ofLp j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : α, ∑ j : α, ‖M i j‖ ^ 2) * (∑ j : α, ‖v.ofLp j‖ ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = S ^ 2 * ‖v‖ ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq v, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      _ = (S * ‖v‖) ^ 2 := by ring
  have hnorm_sq : ‖M‖ ^ 2 ≤ ∑ i : α, ∑ j : α, ‖M i j‖ ^ 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    calc ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) M‖ ^ 2
        ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = ∑ i : α, ∑ j : α, ‖M i j‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hentry : ∀ i j : α, ‖M i j‖ ^ 2 ≤ ‖M ⊗ₖ conjMat M‖ := fun i j ↦ by
    have hmul : ‖M i j‖ ^ 2 = ((M ⊗ₖ conjMat M) (i, i) (j, j)).re := by
      simp only [Matrix.kroneckerMap_apply, conjMat_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      norm_cast
    rw [hmul]
    exact (Complex.re_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm _ (i, i) (j, j))
  calc ‖M‖ ^ 2
      ≤ ∑ i : α, ∑ j : α, ‖M i j‖ ^ 2 := hnorm_sq
    _ ≤ ∑ _i : α, ∑ _j : α, ‖M ⊗ₖ conjMat M‖ :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (Fintype.card α : ℝ) ^ 2 * ‖M ⊗ₖ conjMat M‖ := by simp [sq, mul_assoc]

private lemma integrable_pi_fin_list_prod {J R : Type*} [MeasurableSpace J] (ν : Measure J)
    [IsFiniteMeasure ν] [NormedRing R] (H : J → R) (hH : Integrable H ν) :
    ∀ N : ℕ, Integrable (fun ω : Fin N → J ↦ (List.ofFn (fun k ↦ H (ω k))).prod)
      (Measure.pi fun _ ↦ ν)
  | 0 => by simp
  | N + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ J) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ν) 0
    have hprod : Integrable (fun z : J × (Fin N → J) ↦
        (List.ofFn (fun k : Fin (N + 1) ↦ H (e.symm z k))).prod)
        (ν.prod (Measure.pi fun _ ↦ ν)) := by
      refine (hH.mul_prod (integrable_pi_fin_list_prod ν H hH N)).congr
        (Eventually.of_forall fun ⟨x, ω'⟩ ↦ ?_)
      simp [e, List.ofFn_succ]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).1 hprod

private lemma integral_pi_fin_list_prod {J R : Type*} [MeasurableSpace J] (ν : Measure J)
    [IsFiniteMeasure ν] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (H : J → R) (hH : Integrable H ν) :
    ∀ N : ℕ, ∫ ω : Fin N → J, (List.ofFn (fun k ↦ H (ω k))).prod ∂(Measure.pi fun _ ↦ ν) =
      (∫ j, H j ∂ν) ^ N
  | 0 => by simp [Measure.real]
  | N + 1 => by
    have ih := integral_pi_fin_list_prod ν H hH N
    have hint_N := integrable_pi_fin_list_prod ν H hH N
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ J) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ν) 0
    have hprod_int := hH.mul_prod hint_N
    have h1 : ∫ ω : Fin (N + 1) → J,
          (List.ofFn (fun k ↦ H (ω k))).prod ∂(Measure.pi fun _ ↦ ν) =
        ∫ p : J × (Fin N → J), H p.1 * (List.ofFn (fun k ↦ H (p.2 k))).prod
          ∂(ν.prod (Measure.pi fun _ ↦ ν)) := by
      rw [← he.symm.integral_comp']
      refine integral_congr_ae (Eventually.of_forall fun ⟨x, ω'⟩ ↦ ?_)
      simp [List.ofFn_succ]
    rw [h1, integral_prod _ hprod_int]
    have hinner : ∀ x : J,
        (∫ ω' : Fin N → J, H x * (List.ofFn (fun k ↦ H (ω' k))).prod
          ∂(Measure.pi fun _ ↦ ν)) =
          H x * (∫ ω' : Fin N → J, (List.ofFn (fun k ↦ H (ω' k))).prod
            ∂(Measure.pi fun _ ↦ ν)) :=
      fun x ↦ (ContinuousLinearMap.mul ℝ R (H x)).integral_comp_comm hint_N
    simp_rw [hinner, ih]
    exact ((ContinuousLinearMap.mul ℝ R).flip ((∫ j, H j ∂ν) ^ N)).integral_comp_comm hH |>.trans
      (pow_succ' _ N).symm

private lemma aestronglyMeasurable_pi_eval {J E : Type*} [MeasurableSpace J]
    [TopologicalSpace E] (ν : Measure J) [IsFiniteMeasure ν]
    {h : J → E} (hh : AEStronglyMeasurable h ν) :
    ∀ (N : ℕ) (k : Fin N), AEStronglyMeasurable (fun ω : Fin N → J ↦ h (ω k))
      (Measure.pi fun _ ↦ ν)
  | 0, k => Fin.elim0 k
  | N + 1, k => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ J) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ν) 0
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · exact ((he.aestronglyMeasurable_comp_iff e.measurableEmbedding).2 hh.comp_fst).congr
        (Eventually.of_forall fun ω ↦ by simp)
    · exact ((he.aestronglyMeasurable_comp_iff e.measurableEmbedding).2
        (aestronglyMeasurable_pi_eval ν hh N j).comp_snd).congr
        (Eventually.of_forall fun ω ↦ by simp [Fin.tail])

private lemma list_ofFn_kronecker_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] :
    ∀ (N : ℕ) (U : Fin N → Matrix α α ℂ) (V : Fin N → Matrix β β ℂ),
      (List.ofFn (fun k : Fin N ↦ U k ⊗ₖ V k)).prod =
        (List.ofFn U).prod ⊗ₖ (List.ofFn V).prod
  | 0, _, _ => by simp
  | N + 1, U, V => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, list_ofFn_kronecker_eq N (fun k ↦ U k.succ) (fun k ↦ V k.succ),
      ← Matrix.mul_kronecker_mul]

private lemma list_ofFn_exp_mul_conjMat {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℝ) (X : Matrix α α ℂ) :
    ∀ (N : ℕ) (U : Fin N → Matrix α α ℂ),
      (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • conjMat X) * conjMat (U k))).prod =
        conjMat (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • X) * U k)).prod
  | 0, _ => by simp
  | N + 1, U => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      list_ofFn_exp_mul_conjMat t X N (fun k ↦ U k.succ),
      ← conjMat_smul_real, exp_conjMat, ← conjMat_mul, ← conjMat_mul]

private def traceCLM (α : Type*) [Fintype α] : Matrix α α ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r M ↦ by simp }

private def mulLeftCLM {α : Type*} [Fintype α] (E : Matrix α α ℂ) :
    Matrix α α ℂ →L[ℝ] Matrix α α ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ E * M
      map_add' := Matrix.mul_add E
      map_smul' := fun r M ↦ Matrix.mul_smul E r M }

private def conjMatCLM (α : Type*) [Fintype α] : Matrix α α ℂ →L[ℝ] Matrix α α ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := conjMat
      map_add' := fun X Y ↦ by ext a b; simp
      map_smul' := fun r X ↦ by ext a b; simp }

private lemma measurableEmbedding_inl {I U : Type*} [MeasurableSpace I] [MeasurableSpace U] :
    MeasurableEmbedding (Sum.inl : I → I ⊕ U) :=
  ⟨Sum.inl_injective, measurable_inl, fun s hs ↦ by
    refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
    · simpa [Sum.inl_injective.preimage_image] using hs
    · have hempty : (Sum.inr ⁻¹' (Sum.inl '' s) : Set U) = ∅ := by ext; simp
      rw [hempty]
      exact MeasurableSet.empty⟩

private lemma measurableEmbedding_inr {I U : Type*} [MeasurableSpace I] [MeasurableSpace U] :
    MeasurableEmbedding (Sum.inr : U → I ⊕ U) :=
  ⟨Sum.inr_injective, measurable_inr, fun s hs ↦ by
    refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
    · have hempty : (Sum.inl ⁻¹' (Sum.inr '' s) : Set I) = ∅ := by ext; simp
      rw [hempty]
      exact MeasurableSet.empty
    · simpa [Sum.inr_injective.preimage_image] using hs⟩

private lemma trace_pow_exp_mul_one_add_eq {α I : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    (N : ℕ) (X Y : Matrix α α ℂ) (U V : I → Matrix α α ℂ)
    (hUV : Integrable (fun i ↦ U i ⊗ₖ V i) μ) :
    let t : ℝ := (N : ℝ)⁻¹
    let s : ℝ := Real.sqrt t
    let J := I ⊕ Unit
    let ν : Measure J := μ.map Sum.inl + (Measure.dirac ()).map Sum.inr
    let F : J → Matrix α α ℂ := Sum.elim (fun i ↦ s • U i) (fun _ ↦ 1)
    let G : J → Matrix α α ℂ := Sum.elim (fun i ↦ s • V i) (fun _ ↦ 1)
    ((NormedSpace.exp (t • (X ⊗ₖ 1 + 1 ⊗ₖ Y)) * (1 + t • ∫ i, U i ⊗ₖ V i ∂μ)) ^ N).trace =
      ∫ ω : Fin N → J,
        (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • X) * F (ω k))).prod.trace *
          (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • Y) * G (ω k))).prod.trace
        ∂(Measure.pi fun _ ↦ ν) := by
  intro t s J ν F G
  let _ : NormedAlgebra ℝ (Matrix (α × α) (α × α) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hs_sq : s * s = t := Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg N))
  let E_X : Matrix α α ℂ := NormedSpace.exp (t • X)
  let E_Y : Matrix α α ℂ := NormedSpace.exp (t • Y)
  let H : J → Matrix (α × α) (α × α) ℂ := fun j ↦ (E_X * F j) ⊗ₖ (E_Y * G j)
  have hH_inl : (fun i ↦ H (Sum.inl i)) =
      fun i ↦ t • ((E_X ⊗ₖ E_Y) * (U i ⊗ₖ V i)) := by
    ext i ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    dsimp only [H, F, G]
    rw [Sum.elim_inl, Sum.elim_inl, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hs_sq]
  have hH_int_inl : Integrable (fun i ↦ H (Sum.inl i)) μ := by
    rw [hH_inl]
    exact ((mulLeftCLM (E_X ⊗ₖ E_Y)).integrable_comp hUV).smul t
  have hH_map_meas : AEStronglyMeasurable H (μ.map Sum.inl) :=
    (measurableEmbedding_inl (I := I) (U := Unit)).aestronglyMeasurable_map_iff.2
      hH_int_inl.aestronglyMeasurable
  have hH_inr_int : Integrable (fun _ : Unit ↦ H (Sum.inr ())) (Measure.dirac ()) :=
    integrable_dirac eNorm_lt_top
  have hH_inr_meas : AEStronglyMeasurable H ((Measure.dirac ()).map Sum.inr) :=
    (measurableEmbedding_inr (I := I) (U := Unit)).aestronglyMeasurable_map_iff.2
      aestronglyMeasurable_dirac
  have hH_int : Integrable H ν := by
    rw [integrable_add_measure]
    exact ⟨(integrable_map_measure hH_map_meas measurable_inl.aemeasurable).2 hH_int_inl,
      (integrable_map_measure hH_inr_meas measurable_inr.aemeasurable).2 hH_inr_int⟩
  have hH_integral : ∫ j, H j ∂ν =
      NormedSpace.exp (t • (X ⊗ₖ 1 + 1 ⊗ₖ Y)) * (1 + t • ∫ i, U i ⊗ₖ V i ∂μ) := by
    have hmul_int : ∫ a : I, (E_X ⊗ₖ E_Y) * (U a ⊗ₖ V a) ∂μ =
        (E_X ⊗ₖ E_Y) * ∫ a : I, U a ⊗ₖ V a ∂μ :=
      (mulLeftCLM (E_X ⊗ₖ E_Y)).integral_comp_comm hUV
    rw [integral_add_measure
        ((integrable_map_measure hH_map_meas measurable_inl.aemeasurable).2 hH_int_inl)
        ((integrable_map_measure hH_inr_meas measurable_inr.aemeasurable).2 hH_inr_int),
      integral_map measurable_inl.aemeasurable hH_map_meas,
      integral_map measurable_inr.aemeasurable hH_inr_meas,
      integral_dirac, hH_inl, integral_smul, hmul_int]
    have hE_eq : E_X ⊗ₖ E_Y = NormedSpace.exp (t • (X ⊗ₖ 1 + 1 ⊗ₖ Y)) := by
      dsimp only [E_X, E_Y]
      rw [smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
        exp_kronecker_add_kronecker]
    have hinr : H (Sum.inr ()) = (E_X ⊗ₖ E_Y) * 1 := by
      simp [H, F, G]
    rw [hinr, hE_eq, mul_add, mul_smul_comm, add_comm]
  have hpi_int := integrable_pi_fin_list_prod ν H hH_int N
  have htr_int : ∫ ω : Fin N → J, (List.ofFn (fun k : Fin N ↦ H (ω k))).prod.trace
      ∂(Measure.pi fun _ ↦ ν) =
      (∫ ω : Fin N → J, (List.ofFn (fun k : Fin N ↦ H (ω k))).prod
        ∂(Measure.pi fun _ ↦ ν)).trace :=
    (traceCLM (α × α)).integral_comp_comm hpi_int
  rw [← hH_integral, ← integral_pi_fin_list_prod ν H hH_int N, ← htr_int]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  change (List.ofFn (fun k : Fin N ↦ H (ω k))).prod.trace = _
  rw [list_ofFn_kronecker_eq N (fun k ↦ E_X * F (ω k)) (fun k ↦ E_Y * G (ω k)),
    Matrix.trace_kronecker]

private lemma memLp_two_trace_pi_prod {α I : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    (N : ℕ) (X : Matrix α α ℂ) (U : I → Matrix α α ℂ)
    (hU : Integrable U μ) (hUU : Integrable (fun i ↦ U i ⊗ₖ conjMat (U i)) μ) :
    let t : ℝ := (N : ℝ)⁻¹
    let s : ℝ := Real.sqrt t
    let J := I ⊕ Unit
    let ν : Measure J := μ.map Sum.inl + (Measure.dirac ()).map Sum.inr
    let F : J → Matrix α α ℂ := Sum.elim (fun i ↦ s • U i) (fun _ ↦ 1)
    MemLp (fun ω : Fin N → J ↦
      (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • X) * F (ω k))).prod.trace) 2
      (Measure.pi fun _ ↦ ν) := by
  intro t s J ν F
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (α × α) (α × α) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hs_sq : s * s = t := Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg N))
  let E_X : Matrix α α ℂ := NormedSpace.exp (t • X)
  have hF_meas : AEStronglyMeasurable F ν := by
    refine AEStronglyMeasurable.add_measure ?_ ?_
    · rw [(measurableEmbedding_inl (I := I) (U := Unit)).aestronglyMeasurable_map_iff]
      exact hU.aestronglyMeasurable.const_smul s
    · rw [(measurableEmbedding_inr (I := I) (U := Unit)).aestronglyMeasurable_map_iff]
      exact aestronglyMeasurable_dirac
  have hprod_meas : AEStronglyMeasurable
      (fun ω : Fin N → J ↦ (List.ofFn (fun k : Fin N ↦ E_X * F (ω k))).prod.trace)
      (Measure.pi fun _ ↦ ν) := by
    have hfin : ∀ k : Fin N, AEStronglyMeasurable
        (fun ω : Fin N → J ↦ E_X * F (ω k)) (Measure.pi fun _ ↦ ν) := fun k ↦
      (mulLeftCLM E_X).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_pi_eval ν hF_meas N k)
    have hprod_M : ∀ (M : ℕ) (h : Fin M → (Fin N → J) → Matrix α α ℂ),
        (∀ k, AEStronglyMeasurable (h k) (Measure.pi fun _ ↦ ν)) →
        AEStronglyMeasurable (fun ω ↦ (List.ofFn (fun k ↦ h k ω)).prod)
          (Measure.pi fun _ ↦ ν) := by
      intro M
      induction M with
      | zero => intro _ _; simp [aestronglyMeasurable_const]
      | succ M ih =>
        intro h hh
        simp_rw [List.ofFn_succ, List.prod_cons]
        exact (hh 0).mul (ih (fun k ↦ h k.succ) (fun k ↦ hh k.succ))
    exact (traceCLM α).continuous.comp_aestronglyMeasurable
      (hprod_M N (fun k ω ↦ E_X * F (ω k)) hfin)
  rw [memLp_two_iff_integrable_sq_norm hprod_meas]
  have hU_sq_int : Integrable (fun i ↦ ‖U i‖ ^ 2) μ := by
    refine Integrable.mono' (hUU.norm.const_mul ((Fintype.card α : ℝ) ^ 2))
      (hU.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun i ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_le_card_sq_mul_kronecker_conjMat (U i)
  let g : J → ℝ := fun j ↦ ‖E_X‖ ^ 2 * ‖F j‖ ^ 2
  have hg_inr_int : Integrable (fun _ : Unit ↦ g (Sum.inr ())) (Measure.dirac ()) :=
    integrable_dirac eNorm_lt_top
  have hg_inr_meas : AEStronglyMeasurable g ((Measure.dirac ()).map Sum.inr) :=
    (measurableEmbedding_inr (I := I) (U := Unit)).aestronglyMeasurable_map_iff.2
      aestronglyMeasurable_dirac
  have hg_int : Integrable g ν := by
    rw [integrable_add_measure]
    refine ⟨?_, (integrable_map_measure hg_inr_meas measurable_inr.aemeasurable).2 hg_inr_int⟩
    have hg_inl : Integrable (fun i ↦ g (Sum.inl i)) μ := by
      have heq : (fun i ↦ g (Sum.inl i)) = fun i ↦ (‖E_X‖ ^ 2 * t) * ‖U i‖ ^ 2 := by
        ext i; dsimp only [g, F]
        rw [Sum.elim_inl, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow,
          Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg N))]
        ring
      exact heq ▸ hU_sq_int.const_mul _
    have hg_inl_meas : AEStronglyMeasurable (g ∘ Sum.inl) μ := hg_inl.aestronglyMeasurable
    exact (integrable_map_measure
      ((measurableEmbedding_inl (I := I) (U := Unit)).aestronglyMeasurable_map_iff.2
        hg_inl_meas) measurable_inl.aemeasurable).2 hg_inl
  refine Integrable.mono' ((integrable_pi_fin_list_prod ν g hg_int N).const_mul
    ((Fintype.card α : ℝ) ^ 2)) (hprod_meas.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htr_le : ‖(List.ofFn (fun k : Fin N ↦ E_X * F (ω k))).prod.trace‖ ≤
      (Fintype.card α : ℝ) * (List.ofFn (fun k : Fin N ↦ ‖E_X‖ * ‖F (ω k)‖)).prod := by
    calc ‖(List.ofFn (fun k : Fin N ↦ E_X * F (ω k))).prod.trace‖
        ≤ (Fintype.card α : ℝ) * ‖(List.ofFn (fun k : Fin N ↦ E_X * F (ω k))).prod‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm _
      _ ≤ (Fintype.card α : ℝ) * (List.ofFn (fun k : Fin N ↦ ‖E_X * F (ω k)‖)).prod := by
          gcongr; exact norm_list_ofFn_prod_le Matrix.l2_opNorm_one_le N _
      _ ≤ (Fintype.card α : ℝ) * (List.ofFn (fun k : Fin N ↦ ‖E_X‖ * ‖F (ω k)‖)).prod := by
          gcongr
          have hlist_le : ∀ (M : ℕ) (u v : Fin M → ℝ), (∀ k, 0 ≤ u k) → (∀ k, u k ≤ v k) →
              (List.ofFn u).prod ≤ (List.ofFn v).prod := by
            intro M
            induction M with
            | zero => intro _ _ _ _; simp
            | succ M ih =>
              intro u v hu huv
              rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
              exact mul_le_mul (huv 0) (ih (fun k ↦ u k.succ) (fun k ↦ v k.succ)
                (fun k ↦ hu k.succ) (fun k ↦ huv k.succ)) (List.prod_nonneg (by grind))
                ((hu 0).trans (huv 0))
          exact hlist_le N _ _ (fun _ ↦ norm_nonneg _) (fun k ↦ norm_mul_le _ _)
  have hprod_sq : ((List.ofFn (fun k : Fin N ↦ ‖E_X‖ * ‖F (ω k)‖)).prod) ^ 2 =
      (List.ofFn (fun k : Fin N ↦ g (ω k))).prod := by
    have hlist_sq : ∀ (M : ℕ) (u : Fin M → ℝ),
        (List.ofFn u).prod ^ 2 = (List.ofFn (fun k ↦ u k ^ 2)).prod := by
      intro M
      induction M with
      | zero => intro _; simp
      | succ M ih =>
        intro u
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_pow,
          ih (fun k ↦ u k.succ)]
    rw [hlist_sq]
    congr 1
    ext k
    dsimp only [g]
    ring_nf
  calc ‖(List.ofFn (fun k : Fin N ↦ E_X * F (ω k))).prod.trace‖ ^ 2
      ≤ ((Fintype.card α : ℝ) * (List.ofFn (fun k : Fin N ↦ ‖E_X‖ * ‖F (ω k)‖)).prod) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htr_le 2
    _ = (Fintype.card α : ℝ) ^ 2 * (List.ofFn (fun k : Fin N ↦ g (ω k))).prod := by
        rw [mul_pow, hprod_sq]

private lemma diag_approx_eq_ofReal {α I : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    (N : ℕ) (A : Matrix α α ℂ) (C : I → Matrix α α ℂ)
    (hCC : Integrable (fun i ↦ C i ⊗ₖ conjMat (C i)) μ) :
    let t : ℝ := (N : ℝ)⁻¹
    let s : ℝ := Real.sqrt t
    let J := I ⊕ Unit
    let ν : Measure J := μ.map Sum.inl + (Measure.dirac ()).map Sum.inr
    let F : J → Matrix α α ℂ := Sum.elim (fun i ↦ s • C i) (fun _ ↦ 1)
    let f : (Fin N → J) → ℂ :=
      fun ω ↦ (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • A) * F (ω k))).prod.trace
    ((NormedSpace.exp (t • (A ⊗ₖ 1 + 1 ⊗ₖ conjMat A)) *
        (1 + t • ∫ i, C i ⊗ₖ conjMat (C i) ∂μ)) ^ N).trace =
      ((∫ ω : Fin N → J, ‖f ω‖ ^ 2 ∂(Measure.pi fun _ ↦ ν) : ℝ) : ℂ) := by
  intro t s J ν F f
  have h1 := trace_pow_exp_mul_one_add_eq N A (conjMat A) C (fun i ↦ conjMat (C i)) hCC
  dsimp only at h1
  have hF_conj : (Sum.elim (fun i ↦ s • conjMat (C i)) (fun _ ↦ (1 : Matrix α α ℂ))) =
      fun j ↦ conjMat (F j) := by
    ext j a b
    rcases j with i | ⟨⟩
    · simp [F]
    · by_cases hab : a = b <;> simp [F, hab]
  rw [h1, hF_conj]
  refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans integral_ofReal
  change (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • A) * F (ω k))).prod.trace *
      (List.ofFn (fun k : Fin N ↦
        NormedSpace.exp (t • conjMat A) * conjMat (F (ω k)))).prod.trace = _
  rw [list_ofFn_exp_mul_conjMat t A N (fun k ↦ F (ω k)), trace_conjMat]
  change f ω * starRingEnd ℂ (f ω) = ((‖f ω‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Positivity of the real part of the diagonal trace in the reflection positivity bound. -/
theorem trace_exp_reflectionPositivity_diag_nonneg {α I : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    (A : Matrix α α ℂ) (C : I → Matrix α α ℂ)
    (hCC : Integrable (fun i ↦ C i ⊗ₖ conjMat (C i)) μ) :
    0 ≤ (NormedSpace.exp
      (A ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ conjMat A +
        ∫ i, C i ⊗ₖ conjMat (C i) ∂μ)).trace.re := by
  let P : Matrix (α × α) (α × α) ℂ := A ⊗ₖ 1 + 1 ⊗ₖ conjMat A
  let Q : Matrix (α × α) (α × α) ℂ := ∫ i, C i ⊗ₖ conjMat (C i) ∂μ
  have hlim : Tendsto
      (fun N : ℕ ↦ ((NormedSpace.exp ((N : ℝ)⁻¹ • P) * (1 + (N : ℝ)⁻¹ • Q)) ^ N).trace.re)
      atTop (𝓝 (NormedSpace.exp (P + Q)).trace.re) :=
    (Complex.continuous_re.comp (traceCLM (α × α)).continuous).continuousAt.tendsto.comp
      (tendsto_exp_mul_one_add_pow P Q)
  refine ge_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  rw [diag_approx_eq_ofReal N A C hCC, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Vanishing of the imaginary part of the diagonal trace in the reflection positivity bound. -/
theorem trace_exp_reflectionPositivity_diag_im {α I : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    (A : Matrix α α ℂ) (C : I → Matrix α α ℂ)
    (hCC : Integrable (fun i ↦ C i ⊗ₖ conjMat (C i)) μ) :
    (NormedSpace.exp
      (A ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ conjMat A +
        ∫ i, C i ⊗ₖ conjMat (C i) ∂μ)).trace.im = 0 := by
  let P : Matrix (α × α) (α × α) ℂ := A ⊗ₖ 1 + 1 ⊗ₖ conjMat A
  let Q : Matrix (α × α) (α × α) ℂ := ∫ i, C i ⊗ₖ conjMat (C i) ∂μ
  have hlim : Tendsto
      (fun N : ℕ ↦ ((NormedSpace.exp ((N : ℝ)⁻¹ • P) * (1 + (N : ℝ)⁻¹ • Q)) ^ N).trace.im)
      atTop (𝓝 (NormedSpace.exp (P + Q)).trace.im) :=
    (Complex.continuous_im.comp (traceCLM (α × α)).continuous).continuousAt.tendsto.comp
      (tendsto_exp_mul_one_add_pow P Q)
  have hconst : (fun N : ℕ ↦
      ((NormedSpace.exp ((N : ℝ)⁻¹ • P) * (1 + (N : ℝ)⁻¹ • Q)) ^ N).trace.im) = fun _ ↦ 0 := by
    ext N; rw [diag_approx_eq_ofReal N A C hCC, Complex.ofReal_im]
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Positivity of the real part of the second diagonal trace in the reflection positivity
bound. -/
theorem trace_exp_reflectionPositivity_diag_nonneg' {α I : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    (B : Matrix α α ℂ) (D : I → Matrix α α ℂ)
    (hDD : Integrable (fun i ↦ conjMat (D i) ⊗ₖ D i) μ) :
    0 ≤ (NormedSpace.exp
      (conjMat B ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B +
        ∫ i, conjMat (D i) ⊗ₖ D i ∂μ)).trace.re := by
  have h := trace_exp_reflectionPositivity_diag_nonneg (conjMat B) (fun i ↦ conjMat (D i))
    (by simpa only [conjMat_conjMat] using hDD)
  simpa only [conjMat_conjMat] using h

/-- Vanishing of the imaginary part of the second diagonal trace in the reflection positivity
bound. -/
theorem trace_exp_reflectionPositivity_diag_im' {α I : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    (B : Matrix α α ℂ) (D : I → Matrix α α ℂ)
    (hDD : Integrable (fun i ↦ conjMat (D i) ⊗ₖ D i) μ) :
    (NormedSpace.exp
      (conjMat B ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B +
        ∫ i, conjMat (D i) ⊗ₖ D i ∂μ)).trace.im = 0 := by
  have h := trace_exp_reflectionPositivity_diag_im (conjMat B) (fun i ↦ conjMat (D i))
    (by simpa only [conjMat_conjMat] using hDD)
  simpa only [conjMat_conjMat] using h

/-- **Abstract Matrix Reflection Positivity Trace Inequality (Integral Form)**:
for finite `α`, finite measure space `(I, μ)`, matrices `A, B`, and integrable matrix fields
`C, D`, the squared trace norm of `exp (A ⊗ₖ 1 + 1 ⊗ₖ B + ∫ i, C i ⊗ₖ D i ∂μ)` is bounded
by the product of the real parts of the reflection-symmetric traces. -/
theorem trace_exp_reflectionPositivity_integral {α I : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    (A B : Matrix α α ℂ) (C D : I → Matrix α α ℂ)
    (hC : Integrable C μ) (hD : Integrable D μ)
    (hCD : Integrable (fun i ↦ C i ⊗ₖ D i) μ)
    (hCC : Integrable (fun i ↦ C i ⊗ₖ conjMat (C i)) μ)
    (hDD : Integrable (fun i ↦ conjMat (D i) ⊗ₖ D i) μ) :
    ‖(NormedSpace.exp
      (A ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B +
        ∫ i, C i ⊗ₖ D i ∂μ)).trace‖ ^ 2 ≤
      (NormedSpace.exp
        (A ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ conjMat A +
          ∫ i, C i ⊗ₖ conjMat (C i) ∂μ)).trace.re *
      (NormedSpace.exp
        (conjMat B ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B +
          ∫ i, conjMat (D i) ⊗ₖ D i ∂μ)).trace.re := by
  let P : Matrix (α × α) (α × α) ℂ := A ⊗ₖ 1 + 1 ⊗ₖ B
  let Q : Matrix (α × α) (α × α) ℂ := ∫ i, C i ⊗ₖ D i ∂μ
  let P₁ : Matrix (α × α) (α × α) ℂ := A ⊗ₖ 1 + 1 ⊗ₖ conjMat A
  let Q₁ : Matrix (α × α) (α × α) ℂ := ∫ i, C i ⊗ₖ conjMat (C i) ∂μ
  let P₂ : Matrix (α × α) (α × α) ℂ := conjMat B ⊗ₖ 1 + 1 ⊗ₖ B
  let Q₂ : Matrix (α × α) (α × α) ℂ := ∫ i, conjMat (D i) ⊗ₖ D i ∂μ
  have hlim_lhs : Tendsto
      (fun N : ℕ ↦ ‖((NormedSpace.exp ((N : ℝ)⁻¹ • P) * (1 + (N : ℝ)⁻¹ • Q)) ^ N).trace‖ ^ 2)
      atTop (𝓝 (‖(NormedSpace.exp (P + Q)).trace‖ ^ 2)) :=
    ((continuous_norm.comp (traceCLM (α × α)).continuous).pow 2).continuousAt.tendsto.comp
      (tendsto_exp_mul_one_add_pow P Q)
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦
        ((NormedSpace.exp ((N : ℝ)⁻¹ • P₁) * (1 + (N : ℝ)⁻¹ • Q₁)) ^ N).trace.re *
        ((NormedSpace.exp ((N : ℝ)⁻¹ • P₂) * (1 + (N : ℝ)⁻¹ • Q₂)) ^ N).trace.re)
      atTop
      (𝓝 ((NormedSpace.exp (P₁ + Q₁)).trace.re * (NormedSpace.exp (P₂ + Q₂)).trace.re)) :=
    ((Complex.continuous_re.comp (traceCLM (α × α)).continuous).continuousAt.tendsto.comp
      (tendsto_exp_mul_one_add_pow P₁ Q₁)).mul
      ((Complex.continuous_re.comp (traceCLM (α × α)).continuous).continuousAt.tendsto.comp
      (tendsto_exp_mul_one_add_pow P₂ Q₂))
  refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun N ↦ ?_
  let t : ℝ := (N : ℝ)⁻¹
  let s : ℝ := Real.sqrt t
  let J := I ⊕ Unit
  let ν : Measure J := μ.map Sum.inl + (Measure.dirac ()).map Sum.inr
  let F : J → Matrix α α ℂ := Sum.elim (fun i ↦ s • C i) (fun _ ↦ 1)
  let G : J → Matrix α α ℂ := Sum.elim (fun i ↦ s • D i) (fun _ ↦ 1)
  let f : (Fin N → J) → ℂ :=
    fun ω ↦ (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • A) * F (ω k))).prod.trace
  let g : (Fin N → J) → ℂ :=
    fun ω ↦ (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • B) * G (ω k))).prod.trace
  let μN : Measure (Fin N → J) := Measure.pi fun _ ↦ ν
  have h_lhs := trace_pow_exp_mul_one_add_eq N A B C D hCD
  have h_d1 := diag_approx_eq_ofReal N A C hCC
  have h_d2 := diag_approx_eq_ofReal N (conjMat B) (fun i ↦ conjMat (D i))
    (by simpa only [conjMat_conjMat] using hDD)
  have hG_conj : (Sum.elim (fun i ↦ s • conjMat (D i)) (fun _ ↦ (1 : Matrix α α ℂ))) =
      fun j ↦ conjMat (G j) := by
    ext j a b
    rcases j with i | ⟨⟩
    · simp [G]
    · by_cases hab : a = b <;> simp [G, hab]
  have hg_conj_eq : ∀ ω : Fin N → J,
      (List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • conjMat B) * conjMat (G (ω k)))).prod.trace =
      starRingEnd ℂ (g ω) := by
    intro ω
    rw [list_ofFn_exp_mul_conjMat t B N (fun k ↦ G (ω k)), trace_conjMat]
  have hf_mem := memLp_two_trace_pi_prod N A C hC hCC
  have hD_conj : Integrable (fun i ↦ conjMat (D i)) μ := (conjMatCLM α).integrable_comp hD
  have hDD_conj : Integrable (fun i ↦ conjMat (D i) ⊗ₖ conjMat (conjMat (D i))) μ := by
    simpa only [conjMat_conjMat] using hDD
  have hg_conj_mem := memLp_two_trace_pi_prod N (conjMat B) (fun i ↦ conjMat (D i))
    hD_conj hDD_conj
  have hg_meas : AEStronglyMeasurable g μN := by
    have h1 := Complex.continuous_conj.comp_aestronglyMeasurable hg_conj_mem.aestronglyMeasurable
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hG_conj, hg_conj_eq ω]
    exact Complex.conj_conj (g ω)
  have hg_mem : MemLp g 2 μN := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas]
    have hsq := (memLp_two_iff_integrable_sq_norm hg_conj_mem.aestronglyMeasurable).1 hg_conj_mem
    refine hsq.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hG_conj, hg_conj_eq ω, Complex.norm_conj]
  have hf_mem' : MemLp f (ENNReal.ofReal 2) μN := by
    convert hf_mem using 1
    norm_num
  have hg_mem' : MemLp g (ENNReal.ofReal 2) μN := by
    convert hg_mem using 1
    norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf_mem' hg_mem'
  have h_lhs_le : ‖∫ ω, f ω * g ω ∂μN‖ ^ 2 ≤
      (∫ ω, ‖f ω‖ ^ 2 ∂μN) * (∫ ω, ‖g ω‖ ^ 2 ∂μN) := by
    calc ‖∫ ω, f ω * g ω ∂μN‖ ^ 2
        ≤ (∫ ω, ‖f ω * g ω‖ ∂μN) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      _ = (∫ ω, ‖f ω‖ * ‖g ω‖ ∂μN) ^ 2 := by simp only [norm_mul]
      _ ≤ ((∫ ω, ‖f ω‖ ^ 2 ∂μN) ^ (1 / 2 : ℝ) *
            (∫ ω, ‖g ω‖ ^ 2 ∂μN) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
            hcs 2
      _ = ((∫ ω, ‖f ω‖ ^ 2 ∂μN) ^ (1 / 2 : ℝ)) ^ 2 *
            ((∫ ω, ‖g ω‖ ^ 2 ∂μN) ^ (1 / 2 : ℝ)) ^ 2 := mul_pow _ _ _
      _ = (∫ ω, ‖f ω‖ ^ 2 ∂μN) * (∫ ω, ‖g ω‖ ^ 2 ∂μN) := by
          simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
          congr 1 <;> exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  dsimp only [P, Q, P₁, Q₁, P₂, Q₂]
  rw [h_lhs, h_d1, Complex.ofReal_re]
  have h_d2' : ((NormedSpace.exp (t • (conjMat B ⊗ₖ 1 + 1 ⊗ₖ B)) *
      (1 + t • ∫ i, conjMat (D i) ⊗ₖ D i ∂μ)) ^ N).trace.re =
      ∫ ω, ‖g ω‖ ^ 2 ∂μN := by
    have h2 := h_d2
    simp only [conjMat_conjMat] at h2
    rw [h2]
    have hnorm_eq : (fun ω : Fin N → J ↦
        ‖(List.ofFn (fun k : Fin N ↦ NormedSpace.exp (t • conjMat B) *
          Sum.elim (fun i ↦ s • conjMat (D i)) (fun _ ↦ (1 : Matrix α α ℂ))
            (ω k))).prod.trace‖ ^ 2) =
        fun ω ↦ ‖g ω‖ ^ 2 := by
      ext ω
      rw [hG_conj, hg_conj_eq ω, Complex.norm_conj]
    rw [hnorm_eq, Complex.ofReal_re]
  rw [h_d2']
  exact h_lhs_le

lemma finset_sum_dirac_measure_integral {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → E) :
    let : MeasurableSpace ι := ⊤
    let μ : Measure ι := ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac i
    Integrable f μ ∧ ∫ i, f i ∂μ = ∑ i ∈ s, w i • f i := by
  classical
  let : MeasurableSpace ι := ⊤
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hw_a : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    obtain ⟨ih_int, ih_eq⟩ := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
    have ha_int : Integrable f (ENNReal.ofReal (w a) • Measure.dirac a) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
    dsimp only
    rw [Finset.sum_insert ha]
    refine ⟨ha_int.add_measure ih_int, ?_⟩
    rw [integral_add_measure ha_int ih_int, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hw_a, ih_eq, Finset.sum_insert ha]

lemma isFiniteMeasure_finset_sum_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    let : MeasurableSpace ι := ⊤
    IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac i) := by
  classical
  let : MeasurableSpace ι := ⊤
  exact ⟨by simp [ENNReal.sum_lt_top]⟩

/-- **Abstract Matrix Reflection Positivity Trace Inequality (Finite-Sum Form)**:
for finite `α`, finite index set `s : Finset ι`, nonnegative weights `w : ι → ℝ`, matrices
`A, B`, and matrix families `C, D : ι → Matrix α α ℂ`, the squared trace norm of
`exp (A ⊗ₖ 1 + 1 ⊗ₖ B + ∑ i ∈ s, w i • (C i ⊗ₖ D i))` is bounded by the product of the
reflection-symmetric traces. -/
theorem trace_exp_reflectionPositivity_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (A B : Matrix α α ℂ) (C D : ι → Matrix α α ℂ) :
    ‖(NormedSpace.exp
      (A ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B +
        ∑ i ∈ s, w i • (C i ⊗ₖ D i))).trace‖ ^ 2 ≤
      (NormedSpace.exp
        (A ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ conjMat A +
          ∑ i ∈ s, w i • (C i ⊗ₖ conjMat (C i)))).trace.re *
      (NormedSpace.exp
        (conjMat B ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B +
          ∑ i ∈ s, w i • (conjMat (D i) ⊗ₖ D i))).trace.re := by
  let : MeasurableSpace ι := ⊤
  let μ : Measure ι := ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac i
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_finset_sum_dirac s w
  obtain ⟨hC_int, _⟩ := finset_sum_dirac_measure_integral s w hw C
  obtain ⟨hD_int, _⟩ := finset_sum_dirac_measure_integral s w hw D
  obtain ⟨hCD_int, hCD_eq⟩ := finset_sum_dirac_measure_integral s w hw (fun i ↦ C i ⊗ₖ D i)
  obtain ⟨hCC_int, hCC_eq⟩ :=
    finset_sum_dirac_measure_integral s w hw (fun i ↦ C i ⊗ₖ conjMat (C i))
  obtain ⟨hDD_int, hDD_eq⟩ :=
    finset_sum_dirac_measure_integral s w hw (fun i ↦ conjMat (D i) ⊗ₖ D i)
  rw [← hCD_eq, ← hCC_eq, ← hDD_eq]
  exact trace_exp_reflectionPositivity_integral A B C D hC_int hD_int hCD_int hCC_int hDD_int

end AbstractReflectionPositivity

end QuantumSpin
