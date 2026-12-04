module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceResolvent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Entry Resolvent Flow and Higher-Order Resolvent Derivatives

This module develops the deterministic single-entry resolvent calculus needed for the Green
function comparison proof of Tracy--Widom edge universality.

## Main declarations

* `Matrix.singleEntryUpdate`, `Matrix.resolventBlock2x2`, `Matrix.entryPerturbProd`: single-entry
  perturbation `X + s u E_{i₀ μ₀}` and its `2 × 2` linearized resolvent block `B(s, w)` and
  product `A(s, w) = J(u) B(s, w)`.
* `Matrix.norm_resolventBlock2x2_le_two_mul`,
  `Matrix.norm_linearizedResolvent_singleEntryUpdate_sub_le`: `2 × 2` Woodbury stability on the
  local disk `|s| ≤ (4 C₀)⁻¹`.
* `Matrix.resolventEdgeIntegral`, `Matrix.iteratedDeriv_resolventEdgeIntegral`: exact `k`-th
  derivative `((-1)^k (k - 1)! / π) Im [Tr(A(s, w)^k)]_{w₁}^{w₂}` for all `k ≥ 1`, together with
  explicit `k = 1, 2, 3, 4` trace formulas and deterministic `k`-th derivative bounds.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal

namespace Matrix

/-! ### Single-entry perturbation and `2 × 2` resolvent block algebra -/

section SingleEntryAlgebra

variable {p n : ℕ}

/-- Perturb the single `(i₀, μ₀)` entry of `X` by the real scalar `s` in complex direction `u`. -/
def singleEntryUpdate (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ)
    (s : ℝ) : Matrix (Fin p) (Fin n) ℂ :=
  X + (s : ℂ) • (u • Matrix.single i₀ μ₀ (1 : ℂ))

/-- Definitional expansion of `Matrix.singleEntryUpdate`. -/
theorem singleEntryUpdate_def (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n)
    (u : ℂ) (s : ℝ) :
    singleEntryUpdate X i₀ μ₀ u s = X + (s : ℂ) • (u • Matrix.single i₀ μ₀ (1 : ℂ)) := (rfl)

/-- Perturbative `(p + n) × (p + n)` linearized block for entry `(i₀, μ₀)` in direction `u`. -/
def singleEntryBlock (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) :
    Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 (u • Matrix.single i₀ μ₀ (1 : ℂ))
    ((u • Matrix.single i₀ μ₀ (1 : ℂ))ᴴ) 0

/-- Definitional expansion of `Matrix.singleEntryBlock`. -/
theorem singleEntryBlock_def (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) :
    singleEntryBlock i₀ μ₀ u =
      Matrix.fromBlocks 0 (u • Matrix.single i₀ μ₀ (1 : ℂ))
        ((u • Matrix.single i₀ μ₀ (1 : ℂ))ᴴ) 0 := (rfl)

/-- Top-left block projection `P₁ = fromBlocks 1 0 0 0` on `Fin p ⊕ Fin n`. -/
def topLeftProj (p n : ℕ) : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 0 0 0

/-- Definitional expansion of `Matrix.topLeftProj`. -/
theorem topLeftProj_def (p n : ℕ) :
    topLeftProj p n = Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 0 := (rfl)

/-- The `2 × 2` direction matrix `J(u) = !![0, u; conj u, 0]`. -/
def entryPerturbJ (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, u; conj u, 0]

/-- Definitional expansion of `Matrix.entryPerturbJ`. -/
theorem entryPerturbJ_def (u : ℂ) : entryPerturbJ u = !![0, u; conj u, 0] := (rfl)

/-- Principal `2 × 2` submatrix of `linearizedResolvent X w` on `{inl i₀, inr μ₀}`. -/
def resolventBlock2x2 (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) (w : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![linearizedResolvent X w (Sum.inl i₀) (Sum.inl i₀),
      linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀);
    linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀),
      linearizedResolvent X w (Sum.inr μ₀) (Sum.inr μ₀)]

/-- Definitional expansion of `Matrix.resolventBlock2x2`. -/
theorem resolventBlock2x2_def (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) (w : ℂ) :
    resolventBlock2x2 X i₀ μ₀ w =
      !![linearizedResolvent X w (Sum.inl i₀) (Sum.inl i₀),
          linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀);
        linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀),
          linearizedResolvent X w (Sum.inr μ₀) (Sum.inr μ₀)] := (rfl)

/-- The `2 × 2` product `A(X, i₀, μ₀, u, w) = J(u) * B(X, i₀, μ₀, w)`. -/
def entryPerturbProd (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) (u w : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  entryPerturbJ u * resolventBlock2x2 X i₀ μ₀ w

/-- Definitional expansion of `Matrix.entryPerturbProd`. -/
theorem entryPerturbProd_def (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) (u w : ℂ) :
    entryPerturbProd X i₀ μ₀ u w = entryPerturbJ u * resolventBlock2x2 X i₀ μ₀ w := (rfl)

@[simp] theorem singleEntryUpdate_zero (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n)
    (u : ℂ) : singleEntryUpdate X i₀ μ₀ u 0 = X := by
  simp [singleEntryUpdate_def]

theorem singleEntryUpdate_add (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n)
    (u : ℂ) (s t : ℝ) :
    singleEntryUpdate (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u t =
      singleEntryUpdate X i₀ μ₀ u (s + t) := by
  simp [singleEntryUpdate_def, add_smul, add_assoc]

theorem linearizedMatrix_singleEntryUpdate (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p)
    (μ₀ : Fin n) (u w : ℂ) (s : ℝ) :
    linearizedMatrix (singleEntryUpdate X i₀ μ₀ u s) w =
      linearizedMatrix X w + (s : ℂ) • singleEntryBlock i₀ μ₀ u := by
  have hconj : ((s : ℂ) • (u • Matrix.single i₀ μ₀ (1 : ℂ)))ᴴ =
      (s : ℂ) • (u • Matrix.single i₀ μ₀ (1 : ℂ))ᴴ := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  rw [linearizedMatrix_def, linearizedMatrix_def, singleEntryUpdate_def, singleEntryBlock_def,
    Matrix.conjTranspose_add, hconj, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp

theorem linearizedMatrix_sub_param (X : Matrix (Fin p) (Fin n) ℂ) (w₁ w₂ : ℂ) :
    linearizedMatrix X w₂ - linearizedMatrix X w₁ = -(w₂ - w₁) • topLeftProj p n := by
  rw [linearizedMatrix_def, linearizedMatrix_def, topLeftProj_def]
  ext a b
  rcases a with i | μ <;> rcases b with j | ν <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]
  split_ifs <;> ring

theorem singleEntryBlock_apply_inl_inr (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) (i : Fin p)
    (μ : Fin n) :
    singleEntryBlock i₀ μ₀ u (Sum.inl i) (Sum.inr μ) =
      if i = i₀ ∧ μ = μ₀ then u else 0 := by
  rw [singleEntryBlock_def, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases h : i₀ = i ∧ μ₀ = μ
  · have h' : i = i₀ ∧ μ = μ₀ := ⟨h.1.symm, h.2.symm⟩
    rw [ite_eq_left h, ite_eq_left h', mul_one]
  · have h' : ¬ (i = i₀ ∧ μ = μ₀) := fun hc ↦ h ⟨hc.1.symm, hc.2.symm⟩
    rw [ite_eq_right h, ite_eq_right h', mul_zero]

theorem singleEntryBlock_apply_inr_inl (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) (μ : Fin n)
    (i : Fin p) :
    singleEntryBlock i₀ μ₀ u (Sum.inr μ) (Sum.inl i) =
      if μ = μ₀ ∧ i = i₀ then conj u else 0 := by
  rw [singleEntryBlock_def, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, star_mul', Complex.star_def]
  by_cases h : i₀ = i ∧ μ₀ = μ
  · have h' : μ = μ₀ ∧ i = i₀ := ⟨h.2.symm, h.1.symm⟩
    rw [ite_eq_left h, ite_eq_left h', map_one, mul_one]
  · have h' : ¬ (μ = μ₀ ∧ i = i₀) := fun hc ↦ h ⟨hc.2.symm, hc.1.symm⟩
    rw [ite_eq_right h, ite_eq_right h', map_zero, mul_zero]

theorem singleEntryBlock_apply_inl_inl (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) (i j : Fin p) :
    singleEntryBlock i₀ μ₀ u (Sum.inl i) (Sum.inl j) = 0 := by
  rw [singleEntryBlock_def]; simp

theorem singleEntryBlock_apply_inr_inr (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) (μ ν : Fin n) :
    singleEntryBlock i₀ μ₀ u (Sum.inr μ) (Sum.inr ν) = 0 := by
  rw [singleEntryBlock_def]; simp

/-- Explicit bilinear contraction `M * singleEntryBlock i₀ μ₀ u * N`. -/
theorem mul_singleEntryBlock_mul_apply (M N : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) (a b : Fin p ⊕ Fin n) :
    (M * singleEntryBlock i₀ μ₀ u * N) a b =
      u * M a (Sum.inl i₀) * N (Sum.inr μ₀) b +
        conj u * M a (Sum.inr μ₀) * N (Sum.inl i₀) b := by
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, singleEntryBlock_apply_inl_inl,
    singleEntryBlock_apply_inr_inr, singleEntryBlock_apply_inl_inr,
    singleEntryBlock_apply_inr_inl, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have h1 : ∀ x : Fin n,
      (∑ i : Fin p, M a (Sum.inl i) * if i = i₀ ∧ x = μ₀ then u else 0) =
        if x = μ₀ then M a (Sum.inl i₀) * u else 0 := fun x ↦ by
    by_cases hx : x = μ₀
    · simp [hx]
    · simp [hx]
  have h2 : ∀ x : Fin p,
      (∑ μ : Fin n, M a (Sum.inr μ) * if μ = μ₀ ∧ x = i₀ then conj u else 0) =
        if x = i₀ then M a (Sum.inr μ₀) * conj u else 0 := fun x ↦ by
    by_cases hx : x = i₀
    · simp [hx]
    · simp [hx]
  simp_rw [h1, h2]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Trace contraction `Tr(singleEntryBlock i₀ μ₀ u * M) = Tr(J(u) * B)`. -/
theorem trace_singleEntryBlock_mul (M : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) :
    (singleEntryBlock i₀ μ₀ u * M).trace =
      u * M (Sum.inr μ₀) (Sum.inl i₀) + conj u * M (Sum.inl i₀) (Sum.inr μ₀) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.mul_apply,
    singleEntryBlock_apply_inl_inl, singleEntryBlock_apply_inr_inr,
    singleEntryBlock_apply_inl_inr, singleEntryBlock_apply_inr_inl, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  have h1 : ∀ i : Fin p,
      (∑ μ : Fin n, (if i = i₀ ∧ μ = μ₀ then u else 0) * M (Sum.inr μ) (Sum.inl i)) =
        if i = i₀ then u * M (Sum.inr μ₀) (Sum.inl i₀) else 0 := fun i ↦ by
    by_cases hi : i = i₀
    · simp [hi]
    · simp [hi]
  have h2 : ∀ μ : Fin n,
      (∑ i : Fin p, (if μ = μ₀ ∧ i = i₀ then conj u else 0) * M (Sum.inl i) (Sum.inr μ)) =
        if μ = μ₀ then conj u * M (Sum.inl i₀) (Sum.inr μ₀) else 0 := fun μ ↦ by
    by_cases hμ : μ = μ₀
    · simp [hμ]
    · simp [hμ]
  simp_rw [h1, h2]
  simp

theorem trace_singleEntryBlock_mul_linearizedResolvent (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u w : ℂ) :
    (singleEntryBlock i₀ μ₀ u * linearizedResolvent X w).trace =
      (entryPerturbProd X i₀ μ₀ u w).trace := by
  rw [trace_singleEntryBlock_mul, entryPerturbProd_def, entryPerturbJ_def,
    resolventBlock2x2_def]
  simp [Matrix.trace, Fin.sum_univ_two]

theorem trace_topLeftProj_mul_linearizedResolvent (X : Matrix (Fin p) (Fin n) ℂ)
    {w : ℂ} (hw : w.im ≠ 0) :
    (topLeftProj p n * linearizedResolvent X w).trace = (sampleCovResolvent X w).trace := by
  rw [topLeftProj_def, linearizedResolvent_eq_fromBlocks X hw, Matrix.fromBlocks_multiply]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Exact resolvent difference for single-entry updates `s, t : ℝ`. -/
theorem linearizedResolvent_singleEntryUpdate_sub (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w : ℂ} (hw : w.im ≠ 0) (s t : ℝ) :
    linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w -
        linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w =
      -((t - s : ℝ) : ℂ) •
        (linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w *
          singleEntryBlock i₀ μ₀ u *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w) := by
  rw [linearizedResolvent_sub_linearizedResolvent _ _ hw hw,
    linearizedMatrix_singleEntryUpdate, linearizedMatrix_singleEntryUpdate]
  have hdiff :
      (linearizedMatrix X w + (s : ℂ) • singleEntryBlock i₀ μ₀ u) -
        (linearizedMatrix X w + (t : ℂ) • singleEntryBlock i₀ μ₀ u) =
      -((t - s : ℝ) : ℂ) • singleEntryBlock i₀ μ₀ u := by
    push_cast
    rw [add_sub_add_left_eq_sub, ← sub_smul, neg_sub]
  rw [hdiff, Matrix.mul_smul, Matrix.smul_mul]

/-- Dual resolvent difference for single-entry updates `s, t : ℝ`. -/
theorem linearizedResolvent_singleEntryUpdate_sub' (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w : ℂ} (hw : w.im ≠ 0) (s t : ℝ) :
    linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w -
        linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w =
      -((t - s : ℝ) : ℂ) •
        (linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w *
          singleEntryBlock i₀ μ₀ u *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w) := by
  rw [linearizedResolvent_sub_linearizedResolvent' _ _ hw hw,
    linearizedMatrix_singleEntryUpdate, linearizedMatrix_singleEntryUpdate]
  have hdiff :
      (linearizedMatrix X w + (s : ℂ) • singleEntryBlock i₀ μ₀ u) -
        (linearizedMatrix X w + (t : ℂ) • singleEntryBlock i₀ μ₀ u) =
      -((t - s : ℝ) : ℂ) • singleEntryBlock i₀ μ₀ u := by
    push_cast
    rw [add_sub_add_left_eq_sub, ← sub_smul, neg_sub]
  rw [hdiff, Matrix.mul_smul, Matrix.smul_mul]

/-- Exact `2 × 2` block difference `B(t) - B(s) = -(t - s) • (B(t) * J(u) * B(s))`. -/
theorem resolventBlock2x2_sub (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w : ℂ} (hw : w.im ≠ 0) (s t : ℝ) :
    resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ w -
        resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ w =
      -((t - s : ℝ) : ℂ) •
        (resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ w *
          entryPerturbJ u *
          resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ w) := by
  have hG := linearizedResolvent_singleEntryUpdate_sub X i₀ μ₀ u hw s t
  ext a b
  fin_cases a <;> fin_cases b
  · have h := congr_fun (congr_fun hG (Sum.inl i₀)) (Sum.inl i₀)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_singleEntryBlock_mul_apply] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, resolventBlock2x2_def,
      entryPerturbJ_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_zero,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h]; ring
  · have h := congr_fun (congr_fun hG (Sum.inl i₀)) (Sum.inr μ₀)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_singleEntryBlock_mul_apply] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, resolventBlock2x2_def,
      entryPerturbJ_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_zero,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [h]; ring
  · have h := congr_fun (congr_fun hG (Sum.inr μ₀)) (Sum.inl i₀)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_singleEntryBlock_mul_apply] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, resolventBlock2x2_def,
      entryPerturbJ_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_zero,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [h]; ring
  · have h := congr_fun (congr_fun hG (Sum.inr μ₀)) (Sum.inr μ₀)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_singleEntryBlock_mul_apply] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, resolventBlock2x2_def,
      entryPerturbJ_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h]; ring

/-- Dual `2 × 2` block difference `B(t) - B(s) = -(t - s) • (B(s) * J(u) * B(t))`. -/
theorem resolventBlock2x2_sub' (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w : ℂ} (hw : w.im ≠ 0) (s t : ℝ) :
    resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ w -
        resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ w =
      -((t - s : ℝ) : ℂ) •
        (resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ w *
          entryPerturbJ u *
          resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ w) := by
  have h := resolventBlock2x2_sub X i₀ μ₀ u hw t s
  have hneg : -((s - t : ℝ) : ℂ) = ((t - s : ℝ) : ℂ) := by push_cast; ring
  rw [hneg] at h
  have := congr_arg Neg.neg h
  rw [neg_sub] at this; simpa [← neg_smul] using this

/-- Exact Riccati difference for `A(s) = J(u) B(s)`: `A(t) - A(s) = -(t - s) • (A(t) * A(s))`. -/
theorem entryPerturbProd_sub (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w : ℂ} (hw : w.im ≠ 0) (s t : ℝ) :
    entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w -
        entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w =
      -((t - s : ℝ) : ℂ) •
        (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w *
          entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w) := by
  simp only [entryPerturbProd_def, ← Matrix.mul_sub, resolventBlock2x2_sub X i₀ μ₀ u hw s t,
    Matrix.mul_smul, Matrix.mul_assoc]

/-- Explicit trace of `A = J(u) B`. -/
theorem trace_entryPerturbProd_one (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u w : ℂ) :
    (entryPerturbProd X i₀ μ₀ u w).trace =
      u * linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀) +
        conj u * linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀) := by
  rw [entryPerturbProd_def, entryPerturbJ_def, resolventBlock2x2_def]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Explicit trace of `A ^ 2` when `u * conj u = 1`. -/
theorem trace_entryPerturbProd_two (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : u * conj u = 1) (w : ℂ) :
    (entryPerturbProd X i₀ μ₀ u w ^ 2).trace =
      2 * linearizedResolvent X w (Sum.inl i₀) (Sum.inl i₀) *
          linearizedResolvent X w (Sum.inr μ₀) (Sum.inr μ₀) +
        u ^ 2 * linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀) ^ 2 +
        conj u ^ 2 * linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀) ^ 2 := by
  rw [pow_two, entryPerturbProd_def, entryPerturbJ_def, resolventBlock2x2_def]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination
    2 * linearizedResolvent X w (Sum.inl i₀) (Sum.inl i₀) *
      linearizedResolvent X w (Sum.inr μ₀) (Sum.inr μ₀) * hu

/-- Explicit trace of `A ^ 3` when `u * conj u = 1`. -/
theorem trace_entryPerturbProd_three (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : u * conj u = 1) (w : ℂ) :
    (entryPerturbProd X i₀ μ₀ u w ^ 3).trace =
      3 * linearizedResolvent X w (Sum.inl i₀) (Sum.inl i₀) *
          linearizedResolvent X w (Sum.inr μ₀) (Sum.inr μ₀) *
          (u * linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀) +
            conj u * linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀)) +
        u ^ 3 * linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀) ^ 3 +
        conj u ^ 3 * linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀) ^ 3 := by
  rw [pow_three, entryPerturbProd_def, entryPerturbJ_def, resolventBlock2x2_def]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  set a := linearizedResolvent X w (Sum.inl i₀) (Sum.inl i₀)
  set b := linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀)
  set c := linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀)
  set d := linearizedResolvent X w (Sum.inr μ₀) (Sum.inr μ₀)
  linear_combination 3 * a * d * (u * c + conj u * b) * hu

/-- Explicit trace of `A ^ 4` when `u * conj u = 1`. -/
theorem trace_entryPerturbProd_four (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : u * conj u = 1) (w : ℂ) :
    (entryPerturbProd X i₀ μ₀ u w ^ 4).trace =
      2 * (linearizedResolvent X w (Sum.inl i₀) (Sum.inl i₀) *
          linearizedResolvent X w (Sum.inr μ₀) (Sum.inr μ₀)) ^ 2 +
        4 * linearizedResolvent X w (Sum.inl i₀) (Sum.inl i₀) *
          linearizedResolvent X w (Sum.inr μ₀) (Sum.inr μ₀) *
          (u ^ 2 * linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀) ^ 2 +
            linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀) *
              linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀) +
            conj u ^ 2 * linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀) ^ 2) +
        u ^ 4 * linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀) ^ 4 +
        conj u ^ 4 * linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀) ^ 4 := by
  have hpow : entryPerturbProd X i₀ μ₀ u w ^ 4 =
      (entryPerturbProd X i₀ μ₀ u w * entryPerturbProd X i₀ μ₀ u w) *
        (entryPerturbProd X i₀ μ₀ u w * entryPerturbProd X i₀ μ₀ u w) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  rw [hpow, entryPerturbProd_def, entryPerturbJ_def, resolventBlock2x2_def]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  set a := linearizedResolvent X w (Sum.inl i₀) (Sum.inl i₀)
  set b := linearizedResolvent X w (Sum.inl i₀) (Sum.inr μ₀)
  set c := linearizedResolvent X w (Sum.inr μ₀) (Sum.inl i₀)
  set d := linearizedResolvent X w (Sum.inr μ₀) (Sum.inr μ₀)
  linear_combination
    (2 * a ^ 2 * d ^ 2 * (u * conj u + 1) +
      4 * a * d * (u ^ 2 * c ^ 2 + conj u ^ 2 * b ^ 2) +
      4 * a * d * b * c * (u * conj u + 1)) * hu

end SingleEntryAlgebra

/-! ### Local `2 × 2` Woodbury stability -/

section WoodburyStability

variable {p n : ℕ}

/-- **Local `2 × 2` Woodbury stability**: if `‖B(0)‖_max ≤ C₀` (`0 < C₀`), `‖u‖ = 1`, and
`|s| ≤ (4 * C₀)⁻¹`, then `‖B(s)‖_max ≤ 2 * C₀`. -/
theorem norm_resolventBlock2x2_le_two_mul (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u w : ℂ} (hu : ‖u‖ = 1) (hw : w.im ≠ 0)
    {C₀ s : ℝ} (hC₀ : 0 < C₀) (hs : |s| ≤ (4 * C₀)⁻¹)
    (hB0 : ∀ a b : Fin 2, ‖resolventBlock2x2 X i₀ μ₀ w a b‖ ≤ C₀) :
    ∀ a b : Fin 2, ‖resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ w a b‖ ≤ 2 * C₀ := by
  set Bs := resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ w
  set B0 := resolventBlock2x2 X i₀ μ₀ w
  set M := max (max ‖Bs 0 0‖ ‖Bs 0 1‖) (max ‖Bs 1 0‖ ‖Bs 1 1‖)
  have hM_le : ∀ a b : Fin 2, ‖Bs a b‖ ≤ M := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [M]
  have hstep : ∀ a b : Fin 2, ‖Bs a b‖ ≤ C₀ + 2 * |s| * C₀ * M := fun a b ↦ by
    have hsub := resolventBlock2x2_sub' X i₀ μ₀ u hw 0 s
    rw [singleEntryUpdate_zero, sub_zero] at hsub
    have heq : Bs a b = B0 a b - (s : ℂ) * ((B0 * entryPerturbJ u * Bs) a b) := by
      have := congr_fun (congr_fun hsub a) b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul] at this
      linear_combination this
    rw [heq]
    have hBJ : ∀ r c : Fin 2, ‖(B0 * entryPerturbJ u) r c‖ ≤ C₀ := fun r c ↦ by
      fin_cases c
      · simp [Matrix.mul_apply, Fin.sum_univ_two, entryPerturbJ_def, hu, hB0]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, entryPerturbJ_def, hu, hB0]
    have hprod : ‖(B0 * entryPerturbJ u * Bs) a b‖ ≤ 2 * C₀ * M := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      refine (norm_add_le _ _).trans ?_
      have h0 : ‖(B0 * entryPerturbJ u) a 0 * Bs 0 b‖ ≤ C₀ * M := by
        rw [norm_mul]
        exact mul_le_mul (hBJ a 0) (hM_le 0 b) (norm_nonneg _) hC₀.le
      have h1 : ‖(B0 * entryPerturbJ u) a 1 * Bs 1 b‖ ≤ C₀ * M := by
        rw [norm_mul]
        exact mul_le_mul (hBJ a 1) (hM_le 1 b) (norm_nonneg _) hC₀.le
      linarith
    calc ‖B0 a b - (s : ℂ) * (B0 * entryPerturbJ u * Bs) a b‖
        ≤ ‖B0 a b‖ + ‖(s : ℂ) * (B0 * entryPerturbJ u * Bs) a b‖ := norm_sub_le _ _
      _ = ‖B0 a b‖ + |s| * ‖(B0 * entryPerturbJ u * Bs) a b‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C₀ + |s| * (2 * C₀ * M) :=
            add_le_add (hB0 a b) (mul_le_mul_of_nonneg_left hprod (abs_nonneg s))
      _ = C₀ + 2 * |s| * C₀ * M := by ring
  have hM_bound : M ≤ C₀ + 2 * |s| * C₀ * M := by
    simp only [M, max_le_iff]
    exact ⟨⟨hstep 0 0, hstep 0 1⟩, ⟨hstep 1 0, hstep 1 1⟩⟩
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM_le 0 0)
  have hhalf : 2 * |s| * C₀ ≤ 1 / 2 := by
    have h1 : |s| * (4 * C₀) ≤ 1 := by
      calc |s| * (4 * C₀) ≤ (4 * C₀)⁻¹ * (4 * C₀) :=
            mul_le_mul_of_nonneg_right hs (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  have hM2 : M ≤ 2 * C₀ := by nlinarith
  exact fun a b ↦ (hM_le a b).trans hM2

/-- Off-block row stability on `|s| ≤ (4 C₀)⁻¹`: any column `b` satisfies
`max ‖G(s)_{inl i₀, b}‖ ‖G(s)_{inr μ₀, b}‖ ≤ 2 * max ‖G(0)_{inl i₀, b}‖ ‖G(0)_{inr μ₀, b}‖`. -/
theorem norm_linearizedResolvent_col_le_two_mul (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u w : ℂ} (hu : ‖u‖ = 1) (hw : w.im ≠ 0)
    {C₀ s : ℝ} (hC₀ : 0 < C₀) (hs : |s| ≤ (4 * C₀)⁻¹)
    (hB0 : ∀ a b : Fin 2, ‖resolventBlock2x2 X i₀ μ₀ w a b‖ ≤ C₀) (b : Fin p ⊕ Fin n) :
    max ‖linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b‖
        ‖linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b‖ ≤
      2 * max ‖linearizedResolvent X w (Sum.inl i₀) b‖
        ‖linearizedResolvent X w (Sum.inr μ₀) b‖ := by
  have hBs := norm_resolventBlock2x2_le_two_mul X i₀ μ₀ hu hw hC₀ hs hB0
  set Gs := linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w
  set G0 := linearizedResolvent X w
  set C0b := max ‖G0 (Sum.inl i₀) b‖ ‖G0 (Sum.inr μ₀) b‖
  have hC0b_nn : 0 ≤ C0b := le_trans (norm_nonneg _) (le_max_left _ _)
  have hstep : ∀ a : Fin p ⊕ Fin n,
      ‖Gs a (Sum.inl i₀)‖ ≤ 2 * C₀ → ‖Gs a (Sum.inr μ₀)‖ ≤ 2 * C₀ →
      ‖G0 a b‖ ≤ C0b → ‖Gs a b‖ ≤ 2 * C0b := fun a ha1 ha2 ha0 ↦ by
    have hsub := linearizedResolvent_singleEntryUpdate_sub X i₀ μ₀ u hw 0 s
    rw [singleEntryUpdate_zero, sub_zero] at hsub
    have heq : Gs a b = G0 a b - (s : ℂ) *
        (u * Gs a (Sum.inl i₀) * G0 (Sum.inr μ₀) b +
          conj u * Gs a (Sum.inr μ₀) * G0 (Sum.inl i₀) b) := by
      have := congr_fun (congr_fun hsub a) b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        mul_singleEntryBlock_mul_apply, neg_mul] at this
      linear_combination this
    rw [heq]
    have hterm : ‖u * Gs a (Sum.inl i₀) * G0 (Sum.inr μ₀) b +
        conj u * Gs a (Sum.inr μ₀) * G0 (Sum.inl i₀) b‖ ≤ 4 * C₀ * C0b := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖u * Gs a (Sum.inl i₀) * G0 (Sum.inr μ₀) b‖ ≤ 2 * C₀ * C0b := by
        rw [norm_mul, norm_mul, hu, one_mul]
        exact mul_le_mul ha1 (le_max_right _ _) (norm_nonneg _) (by positivity)
      have h2 : ‖conj u * Gs a (Sum.inr μ₀) * G0 (Sum.inl i₀) b‖ ≤ 2 * C₀ * C0b := by
        rw [norm_mul, norm_mul, Complex.norm_conj, hu, one_mul]
        exact mul_le_mul ha2 (le_max_left _ _) (norm_nonneg _) (by positivity)
      linarith
    have hsc : |s| * (4 * C₀) ≤ 1 := by
      calc |s| * (4 * C₀) ≤ (4 * C₀)⁻¹ * (4 * C₀) :=
            mul_le_mul_of_nonneg_right hs (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    calc ‖G0 a b - (s : ℂ) * _‖
        ≤ ‖G0 a b‖ + |s| * (4 * C₀ * C0b) := by
            refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hterm (abs_nonneg s)
      _ ≤ C0b + 1 * C0b := by nlinarith
      _ = 2 * C0b := by ring
  refine max_le ?_ ?_
  · exact hstep (Sum.inl i₀) (hBs 0 0) (hBs 0 1) (le_max_left _ _)
  · exact hstep (Sum.inr μ₀) (hBs 1 0) (hBs 1 1) (le_max_right _ _)

/-- General entrywise Woodbury Lipschitz bound on `|s| ≤ (4 C₀)⁻¹`:
`‖G(s)_{a, b} - G(0)_{a, b}‖ ≤ 4 |s| R₀(a) C₀(b)`. -/
theorem norm_linearizedResolvent_singleEntryUpdate_sub_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u w : ℂ} (hu : ‖u‖ = 1) (hw : w.im ≠ 0)
    {C₀ s : ℝ} (hC₀ : 0 < C₀) (hs : |s| ≤ (4 * C₀)⁻¹)
    (hB0 : ∀ a b : Fin 2, ‖resolventBlock2x2 X i₀ μ₀ w a b‖ ≤ C₀)
    (a b : Fin p ⊕ Fin n) :
    ‖linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w a b -
        linearizedResolvent X w a b‖ ≤
      4 * |s| *
        max ‖linearizedResolvent X w a (Sum.inl i₀)‖
          ‖linearizedResolvent X w a (Sum.inr μ₀)‖ *
        max ‖linearizedResolvent X w (Sum.inl i₀) b‖
          ‖linearizedResolvent X w (Sum.inr μ₀) b‖ := by
  have hcol := norm_linearizedResolvent_col_le_two_mul X i₀ μ₀ hu hw hC₀ hs hB0 b
  have hsub := linearizedResolvent_singleEntryUpdate_sub' X i₀ μ₀ u hw 0 s
  rw [singleEntryUpdate_zero, sub_zero] at hsub
  have heq := congr_fun (congr_fun hsub a) b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    mul_singleEntryBlock_mul_apply, neg_mul] at heq
  rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  set R0 := max ‖linearizedResolvent X w a (Sum.inl i₀)‖
    ‖linearizedResolvent X w a (Sum.inr μ₀)‖
  set C0b := max ‖linearizedResolvent X w (Sum.inl i₀) b‖
    ‖linearizedResolvent X w (Sum.inr μ₀) b‖
  have hR0_nn : 0 ≤ R0 := le_trans (norm_nonneg _) (le_max_left _ _)
  have h1 : ‖u * linearizedResolvent X w a (Sum.inl i₀) *
      linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b‖ ≤
      R0 * (2 * C0b) := by
    rw [norm_mul, norm_mul, hu, one_mul]
    exact mul_le_mul (le_max_left _ _) ((le_max_right _ _).trans hcol) (norm_nonneg _) hR0_nn
  have h2 : ‖conj u * linearizedResolvent X w a (Sum.inr μ₀) *
      linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b‖ ≤
      R0 * (2 * C0b) := by
    rw [norm_mul, norm_mul, Complex.norm_conj, hu, one_mul]
    exact mul_le_mul (le_max_right _ _) ((le_max_left _ _).trans hcol) (norm_nonneg _) hR0_nn
  have hsum : ‖u * linearizedResolvent X w a (Sum.inl i₀) *
        linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b +
      conj u * linearizedResolvent X w a (Sum.inr μ₀) *
        linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b‖ ≤
      4 * R0 * C0b := by
    refine (norm_add_le _ _).trans ?_; linarith
  calc |s| * ‖_‖ ≤ |s| * (4 * R0 * C0b) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg s)
    _ = 4 * |s| * R0 * C0b := by ring

end WoodburyStability

/-! ### Smoothness, exact derivatives, and counting integral `resolventEdgeIntegral` -/

section ResolventDerivatives

variable {p n : ℕ}

/-- Smooth edge counting integral `(1 / π) ∫_{E₁}^{E₂} Im Tr((X Xᴴ - (E + iη) I)⁻¹) dE`. -/
def resolventEdgeIntegral (X : Matrix (Fin p) (Fin n) ℂ) (E₁ E₂ η : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ E in E₁..E₂, ((sampleCovResolvent X (↑E + ↑η * I)).trace).im

/-- Definitional expansion of `Matrix.resolventEdgeIntegral`. -/
theorem resolventEdgeIntegral_def (X : Matrix (Fin p) (Fin n) ℂ) (E₁ E₂ η : ℝ) :
    resolventEdgeIntegral X E₁ E₂ η =
      (1 / Real.pi) * ∫ E in E₁..E₂, ((sampleCovResolvent X (↑E + ↑η * I)).trace).im := (rfl)

private lemma im_ofReal_add_ofReal_mul_I (E η : ℝ) : ((E : ℂ) + (η : ℂ) * I).im = η := by
  simp

private lemma continuous_linearizedResolvent_singleEntryUpdate (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w : ℂ} (hw : 0 < w.im) :
    Continuous fun s : ℝ ↦ linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  rw [Metric.continuous_iff]
  intro s ε hε
  set M := max 1 ‖w‖ / w.im
  have hM_nn : 0 ≤ M := by positivity
  set L := 2 * ‖u‖ * M ^ 2 + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht
  rw [dist_eq_norm]
  have hsub := congr_fun (congr_fun
    (linearizedResolvent_singleEntryUpdate_sub X i₀ μ₀ u hw.ne' s t) a) b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    mul_singleEntryBlock_mul_apply, neg_mul] at hsub
  rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb1 : ‖linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inl i₀)‖ ≤ M :=
    norm_linearizedResolvent_apply_le _ hw _ _
  have hb2 : ‖linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b‖ ≤ M :=
    norm_linearizedResolvent_apply_le _ hw _ _
  have hb3 : ‖linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inr μ₀)‖ ≤ M :=
    norm_linearizedResolvent_apply_le _ hw _ _
  have hb4 : ‖linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b‖ ≤ M :=
    norm_linearizedResolvent_apply_le _ hw _ _
  have hsum : ‖u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inl i₀) *
        linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b +
      conj u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inr μ₀) *
        linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b‖ ≤
      2 * ‖u‖ * M ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inl i₀) *
        linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b‖ ≤ ‖u‖ * M ^ 2 := by
      rw [norm_mul, norm_mul, sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (norm_nonneg u)) hb2
        (norm_nonneg _) (mul_nonneg (norm_nonneg u) hM_nn)
    have h2 : ‖conj u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inr μ₀) *
        linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b‖ ≤ ‖u‖ * M ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb3 (norm_nonneg u)) hb4
        (norm_nonneg _) (mul_nonneg (norm_nonneg u) hM_nn)
    linarith
  calc |t - s| * ‖u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inl i₀) *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b +
        conj u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inr μ₀) *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b‖
      ≤ |t - s| * L := mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) (abs_nonneg _)
    _ < (ε / L) * L := mul_lt_mul_of_pos_right ht hL_pos
    _ = ε := div_mul_cancel₀ ε hL_pos.ne'

/-- Exact entrywise derivative of
`s ↦ linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w a b`. -/
theorem hasDerivAt_linearizedResolvent_apply_singleEntryUpdate
    (X : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ)
    {w : ℂ} (hw : 0 < w.im) (a b : Fin p ⊕ Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a b)
      (-(u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w a (Sum.inl i₀) *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b +
        conj u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w a (Sum.inr μ₀) *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b)) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont := continuous_linearizedResolvent_singleEntryUpdate X i₀ μ₀ u hw
  have hc1 : ContinuousAt (fun t : ℝ ↦
      linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inl i₀)) s :=
    ((continuous_apply (Sum.inl i₀)).comp ((continuous_apply a).comp hcont)).continuousAt
  have hc2 : ContinuousAt (fun t : ℝ ↦
      linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inr μ₀)) s :=
    ((continuous_apply (Sum.inr μ₀)).comp ((continuous_apply a).comp hcont)).continuousAt
  have htend : Tendsto (fun t : ℝ ↦
      -(u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inl i₀) *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b +
        conj u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inr μ₀) *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b))
      (nhdsWithin s {s}ᶜ)
      (nhds (-(u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w a (Sum.inl i₀) *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b +
        conj u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w a (Sum.inr μ₀) *
          linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b))) := by
    have hcont' : ContinuousAt (fun t : ℝ ↦
        -(u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inl i₀) *
            linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inr μ₀) b +
          conj u * linearizedResolvent (singleEntryUpdate X i₀ μ₀ u t) w a (Sum.inr μ₀) *
            linearizedResolvent (singleEntryUpdate X i₀ μ₀ u s) w (Sum.inl i₀) b)) s :=
      ((continuousAt_const.mul hc1).mul continuousAt_const |>.add
        ((continuousAt_const.mul hc2).mul continuousAt_const)).neg
    exact hcont'.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hts : t - s ≠ 0 := sub_ne_zero.mpr ht
  have hsub := congr_fun (congr_fun
    (linearizedResolvent_singleEntryUpdate_sub X i₀ μ₀ u hw.ne' s t) a) b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    mul_singleEntryBlock_mul_apply, neg_mul] at hsub
  rw [slope_def_module, hsub, Complex.real_smul, Complex.ofReal_inv]
  have htsC : ((t - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hts
  field_simp [htsC]

/-- Exact derivative of the matrix-valued map `s ↦ entryPerturbProd (singleEntryUpdate X .. s) ..`
raised to any power `k : ℕ`: `d/ds (A(s) ^ k) = -k • A(s) ^ (k + 1)`. -/
theorem hasDerivAt_entryPerturbProd_pow_apply (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w : ℂ} (hw : 0 < w.im)
    (k : ℕ) (a b : Fin 2) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w ^ k) a b)
      (-((k : ℂ) * (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w ^ (k + 1)) a b))
      s := by
  have hbase : ∀ r c : Fin 2,
      HasDerivAt (fun t : ℝ ↦ entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w r c)
        (-((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w ^ 2) r c)) s := by
    intro r c
    have hcont : Continuous fun t : ℝ ↦
        entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w := by
      have hG := continuous_linearizedResolvent_singleEntryUpdate X i₀ μ₀ u hw
      refine continuous_pi fun x ↦ continuous_pi fun y ↦ ?_
      simp only [entryPerturbProd_def, entryPerturbJ_def, resolventBlock2x2_def,
        Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases x <;> fin_cases y <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, zero_add, add_zero] <;>
        exact (continuous_const.mul ((continuous_apply _).comp ((continuous_apply _).comp hG)))
    rw [hasDerivAt_iff_tendsto_slope]
    have hcont_prod : ContinuousAt (fun t : ℝ ↦
        -((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w *
            entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w) r c)) s := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have hc : ∀ q : Fin 2, ContinuousAt (fun t : ℝ ↦
          entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w r q) s := fun q ↦
        ((continuous_apply q).comp ((continuous_apply r).comp hcont)).continuousAt
      exact (((hc 0).mul continuousAt_const).add ((hc 1).mul continuousAt_const)).neg
    have htend := hcont_prod.tendsto.mono_left (nhdsWithin_le_nhds (s := ({s}ᶜ : Set ℝ)))
    rw [← pow_two] at htend
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hts : t - s ≠ 0 := sub_ne_zero.mpr ht
    have hsub := congr_fun (congr_fun (entryPerturbProd_sub X i₀ μ₀ u hw.ne' s t) r) c
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul] at hsub
    rw [slope_def_module, hsub, Complex.real_smul, Complex.ofReal_inv]
    have htsC : ((t - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hts
    field_simp [htsC]
  induction k generalizing a b with
  | zero =>
    simpa [pow_zero] using hasDerivAt_const s ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b)
  | succ m ih =>
    have hfun : (fun t : ℝ ↦
        (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w ^ (m + 1)) a b) =
        fun t : ℝ ↦ ∑ c : Fin 2,
          (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w ^ m) a c *
            entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w c b :=
      funext fun t ↦ by rw [pow_succ, Matrix.mul_apply]
    rw [hfun]
    have hterm : ∀ c : Fin 2,
        HasDerivAt (fun t : ℝ ↦
            (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w ^ m) a c *
              entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w c b)
          (-((m : ℂ) * (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w ^ (m + 1)) a c) *
              entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w c b +
            (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w ^ m) a c *
              (-((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w ^ 2) c b))) s :=
      fun c ↦ HasDerivAt.mul (ih a c) (hbase c b)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦ hterm c
    convert hsum using 1
    set A := entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w
    have h1 : (∑ c : Fin 2, (A ^ (m + 1)) a c * A c b) = (A ^ (m + 2)) a b := by
      rw [show A ^ (m + 2) = A ^ (m + 1) * A from pow_succ _ _, Matrix.mul_apply]
    have h2 : (∑ c : Fin 2, (A ^ m) a c * (A ^ 2) c b) = (A ^ (m + 2)) a b := by
      rw [show A ^ (m + 2) = A ^ m * A ^ 2 from pow_add _ _ _, Matrix.mul_apply]
    simp only [Fin.sum_univ_two] at h1 h2 ⊢
    push_cast
    linear_combination (m : ℂ) * h1 + h2

/-- Exact derivative of the real scalar `s ↦ ((A(s, w₂) ^ k).trace - (A(s, w₁) ^ k).trace).im`. -/
theorem hasDerivAt_im_trace_entryPerturbProd_pow (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {w₁ w₂ : ℂ} (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im)
    (k : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₂ ^ k).trace -
          (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₁ ^ k).trace).im)
      (-(k : ℝ) *
        ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w₂ ^ (k + 1)).trace -
          (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w₁ ^ (k + 1)).trace).im) s := by
  have htr : ∀ {w : ℂ}, 0 < w.im →
      HasDerivAt (fun t : ℝ ↦
          (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w ^ k).trace)
        (-((k : ℂ) *
          (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w ^ (k + 1)).trace)) s := by
    intro w hw
    have hfun : (fun t : ℝ ↦
        (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w ^ k).trace) =
        fun t : ℝ ↦ ∑ a : Fin 2,
          (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w ^ k) a a :=
      funext fun _ ↦ rfl
    rw [hfun]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      hasDerivAt_entryPerturbProd_pow_apply X i₀ μ₀ u hw k a a s
    convert hsum using 1
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring
  have hsub := (htr hw₂).sub (htr hw₁)
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hsub
  have heq : (-(k : ℝ) *
        ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w₂ ^ (k + 1)).trace -
          (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w₁ ^ (k + 1)).trace).im) =
      Complex.imCLM (-((k : ℂ) *
        (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w₂ ^ (k + 1)).trace) -
        -((k : ℂ) *
        (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w₁ ^ (k + 1)).trace)) := by
    simp only [Complex.imCLM_apply, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    ring
  rw [heq]
  exact him

private lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_linearizedResolvent_param (X : Matrix (Fin p) (Fin n) ℂ)
    {η : ℝ} (hη : 0 < η) :
    Continuous fun E : ℝ ↦ linearizedResolvent X ((E : ℂ) + (η : ℂ) * I) := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  rw [Metric.continuous_iff]
  intro E ε hε
  set M := (1 + |E| + 1 + η) / η
  have hM_nn : 0 ≤ M := by positivity
  set L := (p : ℝ) * M ^ 2 + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min one_pos (div_pos hε hL_pos), fun E' hE' ↦ ?_⟩
  rw [Real.dist_eq] at hE'
  have h1 : |E' - E| < 1 := lt_of_lt_of_le hE' (min_le_left _ _)
  have h2 : |E' - E| < ε / L := lt_of_lt_of_le hE' (min_le_right _ _)
  rw [dist_eq_norm]
  set w := (E : ℂ) + (η : ℂ) * I
  set w' := (E' : ℂ) + (η : ℂ) * I
  have hw : 0 < w.im := by simp [w, hη]
  have hw' : 0 < w'.im := by simp [w', hη]
  have hsub := congr_fun (congr_fun
    (linearizedResolvent_sub_linearizedResolvent X X hw'.ne' hw.ne') a) b
  rw [linearizedMatrix_sub_param] at hsub
  have hdw : w - w' = -((E' - E : ℝ) : ℂ) := by
    simp only [w, w']; push_cast; ring
  have hprod : (linearizedResolvent X w' * (-(w - w') • topLeftProj p n) *
      linearizedResolvent X w) a b =
      ((E' - E : ℝ) : ℂ) * ∑ j : Fin p,
        linearizedResolvent X w' a (Sum.inl j) * linearizedResolvent X w (Sum.inl j) b := by
    rw [hdw, neg_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, topLeftProj_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.sub_apply] at hsub
  rw [hsub, hprod, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnw : ‖w‖ ≤ |E| + η := by
    calc ‖(E : ℂ) + (η : ℂ) * I‖ ≤ ‖(E : ℂ)‖ + ‖(η : ℂ) * I‖ := norm_add_le _ _
      _ = |E| + η := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos hη]
  have hnw' : ‖w'‖ ≤ |E| + 1 + η := by
    have hE'abs : |E'| ≤ |E| + 1 := by
      have := abs_sub_abs_le_abs_sub E' E; linarith
    calc ‖(E' : ℂ) + (η : ℂ) * I‖ ≤ ‖(E' : ℂ)‖ + ‖(η : ℂ) * I‖ := norm_add_le _ _
      _ = |E'| + η := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos hη]
      _ ≤ |E| + 1 + η := by linarith
  have hGw : ∀ c d, ‖linearizedResolvent X w c d‖ ≤ M := fun c d ↦ by
    refine (norm_linearizedResolvent_apply_le X hw c d).trans ?_
    rw [show w.im = η from by simp [w]]
    exact div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg E]) (by linarith)) hη.le
  have hGw' : ∀ c d, ‖linearizedResolvent X w' c d‖ ≤ M := fun c d ↦ by
    refine (norm_linearizedResolvent_apply_le X hw' c d).trans ?_
    rw [show w'.im = η from by simp [w']]
    exact div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg E]) (by linarith)) hη.le
  have hsum : ‖∑ j : Fin p,
      linearizedResolvent X w' a (Sum.inl j) * linearizedResolvent X w (Sum.inl j) b‖ ≤
      (p : ℝ) * M ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin p, ‖linearizedResolvent X w' a (Sum.inl j) *
            linearizedResolvent X w (Sum.inl j) b‖
        ≤ ∑ _j : Fin p, M ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, sq]
            exact mul_le_mul (hGw' _ _) (hGw _ _) (norm_nonneg _) hM_nn
      _ = (p : ℝ) * M ^ 2 := by simp
  calc |E' - E| * ‖_‖ ≤ |E' - E| * L :=
        mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) (abs_nonneg _)
    _ < (ε / L) * L := mul_lt_mul_of_pos_right h2 hL_pos
    _ = ε := div_mul_cancel₀ ε hL_pos.ne'

private lemma hasDerivAt_trace_singleEntryBlock_mul_param (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {η : ℝ} (hη : 0 < η) (E : ℝ) :
    HasDerivAt (fun x : ℝ ↦
        (singleEntryBlock i₀ μ₀ u * linearizedResolvent X ((x : ℂ) + (η : ℂ) * I)).trace)
      ((topLeftProj p n * linearizedResolvent X ((E : ℂ) + (η : ℂ) * I) *
          singleEntryBlock i₀ μ₀ u *
          linearizedResolvent X ((E : ℂ) + (η : ℂ) * I)).trace) E := by
  have hcont := continuous_linearizedResolvent_param X hη
  rw [hasDerivAt_iff_tendsto_slope]
  set w : ℝ → ℂ := fun x ↦ (x : ℂ) + (η : ℂ) * I
  have hw : ∀ x : ℝ, 0 < (w x).im := fun x ↦ by simp [w, hη]
  have hcont_rhs : ContinuousAt (fun x : ℝ ↦
      (singleEntryBlock i₀ μ₀ u * linearizedResolvent X (w x) *
        topLeftProj p n * linearizedResolvent X (w E)).trace) E := by
    have hmul : Continuous fun x : ℝ ↦
        (singleEntryBlock i₀ μ₀ u * linearizedResolvent X (w x) *
          topLeftProj p n * linearizedResolvent X (w E)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine continuous_finset_sum _ fun a _ ↦ continuous_finset_sum _ fun b _ ↦
        (continuous_finset_sum _ fun c _ ↦
          (continuous_finset_sum _ fun d _ ↦
            continuous_const.mul ((continuous_apply c).comp
              ((continuous_apply d).comp hcont))).mul continuous_const).mul continuous_const
    exact hmul.continuousAt
  have hcyc : (singleEntryBlock i₀ μ₀ u * linearizedResolvent X (w E) *
      topLeftProj p n * linearizedResolvent X (w E)).trace =
      (topLeftProj p n * linearizedResolvent X (w E) *
        singleEntryBlock i₀ μ₀ u * linearizedResolvent X (w E)).trace := by
    calc (singleEntryBlock i₀ μ₀ u * linearizedResolvent X (w E) *
            topLeftProj p n * linearizedResolvent X (w E)).trace
        = ((singleEntryBlock i₀ μ₀ u * linearizedResolvent X (w E)) *
            (topLeftProj p n * linearizedResolvent X (w E))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((topLeftProj p n * linearizedResolvent X (w E)) *
            (singleEntryBlock i₀ μ₀ u * linearizedResolvent X (w E))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (topLeftProj p n * linearizedResolvent X (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent X (w E)).trace := by
            simp only [Matrix.mul_assoc]
  rw [← hcyc]
  refine (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxE : x - E ≠ 0 := sub_ne_zero.mpr hx
  have hxEC : ((x - E : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxE
  have hsub := linearizedResolvent_sub_linearizedResolvent X X (hw x).ne' (hw E).ne'
  rw [linearizedMatrix_sub_param] at hsub
  have hdw : w E - w x = -((x - E : ℝ) : ℂ) := by simp only [w]; push_cast; ring
  rw [hdw, neg_neg, Matrix.mul_smul, Matrix.smul_mul] at hsub
  rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv, ← Matrix.trace_sub,
    ← Matrix.mul_sub, hsub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  field_simp [hxEC]

/-- **Exact first derivative of the smooth edge counting integral**:
`d/ds Y(s) = -(1 / π) * Im[Tr(A(s, w₂)) - Tr(A(s, w₁))]`. -/
theorem hasDerivAt_resolventEdgeIntegral (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {E₁ E₂ η : ℝ} (hη : 0 < η) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ resolventEdgeIntegral (singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η)
      (-(1 / Real.pi) *
        ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u ((E₂ : ℂ) + (η : ℂ) * I)).trace -
          (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
            ((E₁ : ℂ) + (η : ℂ) * I)).trace).im) s := by
  set Xs : ℝ → Matrix (Fin p) (Fin n) ℂ := singleEntryUpdate X i₀ μ₀ u
  set w : ℝ → ℂ := fun E ↦ (E : ℂ) + (η : ℂ) * I
  have hw : ∀ E : ℝ, 0 < (w E).im := fun E ↦ by simp [w, hη]
  have hFTC : ∫ E in E₁..E₂,
      ((topLeftProj p n * linearizedResolvent (Xs s) (w E) *
          singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im =
      ((entryPerturbProd (Xs s) i₀ μ₀ u (w E₂)).trace -
        (entryPerturbProd (Xs s) i₀ μ₀ u (w E₁)).trace).im := by
    have hderiv : ∀ E ∈ Set.uIcc E₁ E₂,
        HasDerivAt (fun x : ℝ ↦
            ((singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w x)).trace).im)
          (((topLeftProj p n * linearizedResolvent (Xs s) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im) E :=
      fun E _ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt E
        (hasDerivAt_trace_singleEntryBlock_mul_param (Xs s) i₀ μ₀ u hη E)
    have hcont_int : Continuous fun E : ℝ ↦
        ((topLeftProj p n * linearizedResolvent (Xs s) (w E) *
          singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im := by
      have hG := continuous_linearizedResolvent_param (Xs s) hη
      refine Complex.continuous_im.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine continuous_finset_sum _ fun a _ ↦ continuous_finset_sum _ fun b _ ↦
        (continuous_finset_sum _ fun c _ ↦
          (continuous_finset_sum _ fun d _ ↦
            continuous_const.mul ((continuous_apply c).comp
              ((continuous_apply d).comp hG))).mul continuous_const).mul
          ((continuous_apply a).comp ((continuous_apply b).comp hG))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_int.intervalIntegrable E₁ E₂)
    rw [h, trace_singleEntryBlock_mul_linearizedResolvent,
      trace_singleEntryBlock_mul_linearizedResolvent, Complex.sub_im]
  -- Prove `HasDerivAt` directly via the exact difference quotient bound on `uIcc E₁ E₂`.
  rw [hasDerivAt_iff_tendsto_slope]
  have hM_unif : ∀ (r : ℝ) (E : ℝ), E ∈ Set.uIcc E₁ E₂ →
      ∀ a b : Fin p ⊕ Fin n,
        ‖linearizedResolvent (Xs r) (w E) a b‖ ≤ (1 + max |E₁| |E₂| + η) / η := by
    intro r E hE a b
    refine (norm_linearizedResolvent_apply_le (Xs r) (hw E) a b).trans ?_
    rw [show (w E).im = η from by simp [w]]
    have hEabs : |E| ≤ max |E₁| |E₂| := by
      have hB1 : |E₁| ≤ max |E₁| |E₂| := le_max_left _ _
      have hB2 : |E₂| ≤ max |E₁| |E₂| := le_max_right _ _
      rcases Set.mem_uIcc.mp hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith [neg_abs_le E₁, neg_abs_le E₂],
          by linarith [le_abs_self E₁, le_abs_self E₂]⟩
    have hnw : ‖w E‖ ≤ max |E₁| |E₂| + η := by
      calc ‖(E : ℂ) + (η : ℂ) * I‖ ≤ ‖(E : ℂ)‖ + ‖(η : ℂ) * I‖ := norm_add_le _ _
        _ = |E| + η := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos hη]
        _ ≤ max |E₁| |E₂| + η := by linarith
    exact div_le_div_of_nonneg_right
      (max_le (by linarith [le_max_left |E₁| (|E₂|), abs_nonneg E₁]) (by linarith)) hη.le
  set M := (1 + max |E₁| |E₂| + η) / η
  have hM_nn : 0 ≤ M := by positivity
  set C := (1 / Real.pi) * |E₂ - E₁| * ((p : ℝ) * (4 * ‖u‖ ^ 2 * M ^ 3))
  have htend0 : Tendsto (fun t : ℝ ↦ C * |t - s|) (nhdsWithin s {s}ᶜ) (nhds 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ C * |t - s|) s := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_nhds] at htend0
  filter_upwards [self_mem_nhdsWithin, htend0 ε hε] with t ht htε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))] at htε
  rw [Real.dist_eq]
  have hts : t - s ≠ 0 := sub_ne_zero.mpr ht
  have hdiff_eq :
      slope (fun r : ℝ ↦ resolventEdgeIntegral (Xs r) E₁ E₂ η) s t -
        (-(1 / Real.pi) *
          ((entryPerturbProd (Xs s) i₀ μ₀ u (w E₂)).trace -
            (entryPerturbProd (Xs s) i₀ μ₀ u (w E₁)).trace).im) =
      (1 / Real.pi) * (t - s) * ∫ E in E₁..E₂,
        ((topLeftProj p n * linearizedResolvent (Xs t) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im := by
    have hc_tr : ∀ r : ℝ, Continuous fun E : ℝ ↦ ((sampleCovResolvent (Xs r) (w E)).trace).im := by
      intro r
      have hG := continuous_linearizedResolvent_param (Xs r) hη
      have hfeq : (fun E : ℝ ↦ ((sampleCovResolvent (Xs r) (w E)).trace).im) =
          fun E : ℝ ↦ ((topLeftProj p n * linearizedResolvent (Xs r) (w E)).trace).im :=
        funext fun E ↦ by rw [trace_topLeftProj_mul_linearizedResolvent _ (hw E).ne']
      rw [hfeq]
      refine Complex.continuous_im.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finset_sum _ fun a _ ↦ continuous_finset_sum _ fun b _ ↦
        continuous_const.mul ((continuous_apply a).comp ((continuous_apply b).comp hG))
    have hcont_mid : Continuous fun E : ℝ ↦
        ((topLeftProj p n * linearizedResolvent (Xs s) (w E) *
          singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im := by
      have hG := continuous_linearizedResolvent_param (Xs s) hη
      refine Complex.continuous_im.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine continuous_finset_sum _ fun a _ ↦ continuous_finset_sum _ fun b _ ↦
        (continuous_finset_sum _ fun c _ ↦
          (continuous_finset_sum _ fun d _ ↦
            continuous_const.mul ((continuous_apply c).comp
              ((continuous_apply d).comp hG))).mul continuous_const).mul
          ((continuous_apply a).comp ((continuous_apply b).comp hG))
    have hcont_t : Continuous fun E : ℝ ↦
        ((topLeftProj p n * linearizedResolvent (Xs t) (w E) *
          singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im := by
      have hGt := continuous_linearizedResolvent_param (Xs t) hη
      have hGs := continuous_linearizedResolvent_param (Xs s) hη
      refine Complex.continuous_im.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine continuous_finset_sum _ fun a _ ↦ continuous_finset_sum _ fun b _ ↦
        (continuous_finset_sum _ fun c _ ↦
          (continuous_finset_sum _ fun d _ ↦
            continuous_const.mul ((continuous_apply c).comp
              ((continuous_apply d).comp hGt))).mul continuous_const).mul
          ((continuous_apply a).comp ((continuous_apply b).comp hGs))
    have hYsub : resolventEdgeIntegral (Xs t) E₁ E₂ η - resolventEdgeIntegral (Xs s) E₁ E₂ η =
        -(t - s) * ((1 / Real.pi) * ∫ E in E₁..E₂,
          ((topLeftProj p n * linearizedResolvent (Xs t) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im) := by
      rw [resolventEdgeIntegral_def, resolventEdgeIntegral_def, ← mul_sub,
        ← intervalIntegral.integral_sub ((hc_tr t).intervalIntegrable E₁ E₂)
          ((hc_tr s).intervalIntegrable E₁ E₂)]
      have hint_eq : (fun E : ℝ ↦
          ((sampleCovResolvent (Xs t) (w E)).trace).im -
            ((sampleCovResolvent (Xs s) (w E)).trace).im) =
          fun E : ℝ ↦ -(t - s) *
            ((topLeftProj p n * linearizedResolvent (Xs t) (w E) *
              singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im := by
        funext E
        rw [← trace_topLeftProj_mul_linearizedResolvent _ (hw E).ne',
          ← trace_topLeftProj_mul_linearizedResolvent _ (hw E).ne',
          ← Complex.sub_im, ← Matrix.trace_sub, ← Matrix.mul_sub,
          linearizedResolvent_singleEntryUpdate_sub X i₀ μ₀ u (hw E).ne' s t,
          Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, neg_mul, Complex.neg_im,
          Complex.im_ofReal_mul]
        dsimp only [Xs]
        simp only [Matrix.mul_assoc]
        ring
      rw [hint_eq, intervalIntegral.integral_const_mul]; ring
    rw [slope_def_module, smul_eq_mul, hYsub, ← hFTC]
    have hcancel : (t - s)⁻¹ * (-(t - s) * ((1 / Real.pi) *
        ∫ E in E₁..E₂, ((topLeftProj p n * linearizedResolvent (Xs t) (w E) *
          singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im)) -
        -(1 / Real.pi) * ∫ E in E₁..E₂, ((topLeftProj p n * linearizedResolvent (Xs s) (w E) *
          singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im =
        -(1 / Real.pi) * ((∫ E in E₁..E₂, ((topLeftProj p n * linearizedResolvent (Xs t) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im) -
          (∫ E in E₁..E₂, ((topLeftProj p n * linearizedResolvent (Xs s) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im)) := by
      field_simp [hts]; ring
    rw [hcancel, ← intervalIntegral.integral_sub (hcont_t.intervalIntegrable E₁ E₂)
      (hcont_mid.intervalIntegrable E₁ E₂)]
    have hint_eq2 : (fun E : ℝ ↦
        ((topLeftProj p n * linearizedResolvent (Xs t) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im -
          ((topLeftProj p n * linearizedResolvent (Xs s) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im) =
        fun E : ℝ ↦ -(t - s) *
          ((topLeftProj p n * linearizedResolvent (Xs t) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im := by
      funext E
      rw [← Complex.sub_im, ← Matrix.trace_sub]
      have hmat : topLeftProj p n * linearizedResolvent (Xs t) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E) -
          topLeftProj p n * linearizedResolvent (Xs s) (w E) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E) =
          topLeftProj p n *
            (linearizedResolvent (Xs t) (w E) - linearizedResolvent (Xs s) (w E)) *
            singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
      rw [hmat, linearizedResolvent_singleEntryUpdate_sub X i₀ μ₀ u (hw E).ne' s t,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        neg_mul, Complex.neg_im, Complex.im_ofReal_mul]
      simp only [Matrix.mul_assoc]; ring
    rw [hint_eq2, intervalIntegral.integral_const_mul]; ring
  rw [hdiff_eq, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hint_bound : ∀ E ∈ Set.uIcc E₁ E₂,
      ‖((topLeftProj p n * linearizedResolvent (Xs t) (w E) *
          singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E) *
          singleEntryBlock i₀ μ₀ u * linearizedResolvent (Xs s) (w E)).trace).im‖ ≤
        (p : ℝ) * (4 * ‖u‖ ^ 2 * M ^ 3) := fun E hE ↦ by
    rw [Real.norm_eq_abs]
    refine (Complex.abs_im_le_norm _).trans ?_
    set Gt := linearizedResolvent (Xs t) (w E)
    set Gs := linearizedResolvent (Xs s) (w E)
    set V := singleEntryBlock i₀ μ₀ u
    have htr_eq : (topLeftProj p n * Gt * V * Gs * V * Gs).trace =
        ∑ j : Fin p, (Gt * V * (Gs * V * Gs)) (Sum.inl j) (Sum.inl j) := by
      have hassoc : topLeftProj p n * Gt * V * Gs * V * Gs =
          topLeftProj p n * (Gt * V * (Gs * V * Gs)) := by simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace, Fintype.sum_sum_type]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, topLeftProj_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [htr_eq]
    refine (norm_sum_le _ _).trans ?_
    have hGsVGs : ∀ a b : Fin p ⊕ Fin n, ‖(Gs * V * Gs) a b‖ ≤ 2 * ‖u‖ * M ^ 2 := fun a b ↦ by
      rw [mul_singleEntryBlock_mul_apply]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖u * Gs a (Sum.inl i₀) * Gs (Sum.inr μ₀) b‖ ≤ ‖u‖ * M ^ 2 := by
        rw [norm_mul, norm_mul, sq, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hM_unif s E hE _ _) (norm_nonneg u))
          (hM_unif s E hE _ _) (norm_nonneg _) (mul_nonneg (norm_nonneg u) hM_nn)
      have h2 : ‖conj u * Gs a (Sum.inr μ₀) * Gs (Sum.inl i₀) b‖ ≤ ‖u‖ * M ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_conj, sq, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hM_unif s E hE _ _) (norm_nonneg u))
          (hM_unif s E hE _ _) (norm_nonneg _) (mul_nonneg (norm_nonneg u) hM_nn)
      linarith
    have hterm : ∀ j : Fin p,
        ‖(Gt * V * (Gs * V * Gs)) (Sum.inl j) (Sum.inl j)‖ ≤ 4 * ‖u‖ ^ 2 * M ^ 3 := fun j ↦ by
      rw [mul_singleEntryBlock_mul_apply]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖u * Gt (Sum.inl j) (Sum.inl i₀) * (Gs * V * Gs) (Sum.inr μ₀) (Sum.inl j)‖ ≤
          2 * ‖u‖ ^ 2 * M ^ 3 := by
        rw [norm_mul, norm_mul]
        calc ‖u‖ * ‖Gt (Sum.inl j) (Sum.inl i₀)‖ * ‖(Gs * V * Gs) (Sum.inr μ₀) (Sum.inl j)‖
            ≤ (‖u‖ * M) * (2 * ‖u‖ * M ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM_unif t E hE _ _) (norm_nonneg u))
                (hGsVGs _ _) (norm_nonneg _) (mul_nonneg (norm_nonneg u) hM_nn)
          _ = 2 * ‖u‖ ^ 2 * M ^ 3 := by ring
      have h2 : ‖conj u * Gt (Sum.inl j) (Sum.inr μ₀) * (Gs * V * Gs) (Sum.inl i₀) (Sum.inl j)‖ ≤
          2 * ‖u‖ ^ 2 * M ^ 3 := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        calc ‖u‖ * ‖Gt (Sum.inl j) (Sum.inr μ₀)‖ * ‖(Gs * V * Gs) (Sum.inl i₀) (Sum.inl j)‖
            ≤ (‖u‖ * M) * (2 * ‖u‖ * M ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM_unif t E hE _ _) (norm_nonneg u))
                (hGsVGs _ _) (norm_nonneg _) (mul_nonneg (norm_nonneg u) hM_nn)
          _ = 2 * ‖u‖ ^ 2 * M ^ 3 := by ring
      linarith
    calc ∑ j : Fin p, ‖(Gt * V * (Gs * V * Gs)) (Sum.inl j) (Sum.inl j)‖
        ≤ ∑ _j : Fin p, (4 * ‖u‖ ^ 2 * M ^ 3) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (p : ℝ) * (4 * ‖u‖ ^ 2 * M ^ 3) := by simp
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (fun E hE ↦
    hint_bound E (Set.uIoc_subset_uIcc hE))
  rw [Real.norm_eq_abs] at hi
  calc 1 / Real.pi * |t - s| * |∫ E in E₁..E₂, _|
      ≤ 1 / Real.pi * |t - s| * ((p : ℝ) * (4 * ‖u‖ ^ 2 * M ^ 3) * |E₂ - E₁|) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ = C * |t - s| := by ring
    _ < ε := htε

/-- **Exact `k`-th derivative of the smooth edge counting integral** for every `k ≥ 1`:
`Y⁽ᵏ⁾(s) = ((-1)^k (k - 1)! / π) * Im[Tr(A(s, w₂)^k) - Tr(A(s, w₁)^k)]`. -/
theorem iteratedDeriv_resolventEdgeIntegral (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {E₁ E₂ η : ℝ} (hη : 0 < η) :
    ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ,
      iteratedDeriv k (fun t : ℝ ↦
          resolventEdgeIntegral (singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η) s =
        ((-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) / Real.pi) *
          ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
              ((E₂ : ℂ) + (η : ℂ) * I) ^ k).trace -
            (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
              ((E₁ : ℂ) + (η : ℂ) * I) ^ k).trace).im := by
  set Y : ℝ → ℝ := fun t ↦ resolventEdgeIntegral (singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η
  set w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
  set w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
  have hw₁ : 0 < w₁.im := by simp [w₁, hη]
  have hw₂ : 0 < w₂.im := by simp [w₂, hη]
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro s
      rw [iteratedDeriv_one, (hasDerivAt_resolventEdgeIntegral X i₀ μ₀ u hη s).deriv]
      simp [w₁, w₂]; ring
    | succ r =>
      intro s
      have hprev : iteratedDeriv (r + 1) Y = fun t : ℝ ↦
          ((-1 : ℝ) ^ (r + 1) * (r.factorial : ℝ) / Real.pi) *
            ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₂ ^ (r + 1)).trace -
              (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₁ ^ (r + 1)).trace).im :=
        funext fun t ↦ ih (Nat.succ_pos r) t
      rw [iteratedDeriv_succ, hprev]
      have hd := HasDerivAt.const_mul ((-1 : ℝ) ^ (r + 1) * (r.factorial : ℝ) / Real.pi)
        (hasDerivAt_im_trace_entryPerturbProd_pow X i₀ μ₀ u hw₁ hw₂ (r + 1) s)
      rw [hd.deriv]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast; ring

/-- `s ↦ resolventEdgeIntegral (singleEntryUpdate X i₀ μ₀ u s) E₁ E₂ η` is `C^k` for every
`k : ℕ`. -/
theorem contDiff_resolventEdgeIntegral (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {E₁ E₂ η : ℝ} (hη : 0 < η) (k : ℕ) :
    ContDiff ℝ k (fun t : ℝ ↦ resolventEdgeIntegral (singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η) := by
  set Y : ℝ → ℝ := fun t ↦ resolventEdgeIntegral (singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η
  set w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
  set w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
  have hw₁ : 0 < w₁.im := by simp [w₁, hη]
  have hw₂ : 0 < w₂.im := by simp [w₂, hη]
  -- Prove by induction on `m` that `fun t ↦ Im(Tr(A(t, w₂)^j) - Tr(A(t, w₁)^j))` is `ContDiff ℝ m`.
  have htr_smooth : ∀ (m j : ℕ), ContDiff ℝ m (fun t : ℝ ↦
      ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₂ ^ j).trace -
        (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₁ ^ j).trace).im) := by
    intro m
    induction m with
    | zero =>
      intro j
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_im_trace_entryPerturbProd_pow X i₀ μ₀ u hw₁ hw₂ j s).continuousAt
    | succ r ih =>
      intro j
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦
          (hasDerivAt_im_trace_entryPerturbProd_pow X i₀ μ₀ u hw₁ hw₂ j t).differentiableAt,
        by simp, ?_⟩
      have hd : deriv (fun t : ℝ ↦
          ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₂ ^ j).trace -
            (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₁ ^ j).trace).im) =
          fun t : ℝ ↦ -(j : ℝ) *
            ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₂ ^ (j + 1)).trace -
              (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₁ ^ (j + 1)).trace).im :=
        funext fun t ↦ (hasDerivAt_im_trace_entryPerturbProd_pow X i₀ μ₀ u hw₁ hw₂ j t).deriv
      rw [hd]
      exact contDiff_const.mul (ih (j + 1))
  cases k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_resolventEdgeIntegral X i₀ μ₀ u hη s).continuousAt
  | succ m =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_resolventEdgeIntegral X i₀ μ₀ u hη s).differentiableAt,
      by simp, ?_⟩
    have hd : deriv Y = fun t : ℝ ↦ -(1 / Real.pi) *
        ((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₂ ^ 1).trace -
          (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u t) i₀ μ₀ u w₁ ^ 1).trace).im := by
      funext t
      simpa [pow_one] using (hasDerivAt_resolventEdgeIntegral X i₀ μ₀ u hη t).deriv
    rw [hd]
    exact contDiff_const.mul (htr_smooth m 1)

/-- Deterministic entrywise bound on `A ^ k` from `‖B‖_max ≤ M` and `‖u‖ = 1`:
`‖(A ^ k) a b‖ ≤ 2 ^ (k - 1) * M ^ k` for `k ≥ 1`. -/
theorem norm_entryPerturbProd_pow_apply_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u w : ℂ} (hu : ‖u‖ = 1) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ a b : Fin 2, ‖resolventBlock2x2 X i₀ μ₀ w a b‖ ≤ M) :
    ∀ k : ℕ, 1 ≤ k → ∀ a b : Fin 2,
      ‖(entryPerturbProd X i₀ μ₀ u w ^ k) a b‖ ≤ (2 : ℝ) ^ (k - 1) * M ^ k := by
  have h1 : ∀ a b : Fin 2, ‖entryPerturbProd X i₀ μ₀ u w a b‖ ≤ M := fun a b ↦ by
    rw [entryPerturbProd_def, entryPerturbJ_def, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> simp [hu, hB]
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro a b; simpa using h1 a b
    | succ r =>
      intro a b
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      refine (norm_add_le _ _).trans ?_
      have h0 : ‖(entryPerturbProd X i₀ μ₀ u w ^ (r + 1)) a 0 *
          entryPerturbProd X i₀ μ₀ u w 0 b‖ ≤ (2 : ℝ) ^ r * M ^ (r + 2) := by
        rw [norm_mul]
        have hih := ih (Nat.succ_pos r) a 0
        rw [Nat.add_sub_cancel] at hih
        calc ‖(entryPerturbProd X i₀ μ₀ u w ^ (r + 1)) a 0‖ *
              ‖entryPerturbProd X i₀ μ₀ u w 0 b‖
            ≤ ((2 : ℝ) ^ r * M ^ (r + 1)) * M :=
              mul_le_mul hih (h1 0 b) (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ r * M ^ (r + 2) := by rw [pow_succ]; ring
      have h2 : ‖(entryPerturbProd X i₀ μ₀ u w ^ (r + 1)) a 1 *
          entryPerturbProd X i₀ μ₀ u w 1 b‖ ≤ (2 : ℝ) ^ r * M ^ (r + 2) := by
        rw [norm_mul]
        have hih := ih (Nat.succ_pos r) a 1
        rw [Nat.add_sub_cancel] at hih
        calc ‖(entryPerturbProd X i₀ μ₀ u w ^ (r + 1)) a 1‖ *
              ‖entryPerturbProd X i₀ μ₀ u w 1 b‖
            ≤ ((2 : ℝ) ^ r * M ^ (r + 1)) * M :=
              mul_le_mul hih (h1 1 b) (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ r * M ^ (r + 2) := by rw [pow_succ]; ring
      rw [Nat.add_sub_cancel]
      have hpow : (2 : ℝ) ^ (r + 1) * M ^ (r + 2) =
          (2 : ℝ) ^ r * M ^ (r + 2) + (2 : ℝ) ^ r * M ^ (r + 2) := by rw [pow_succ]; ring
      linarith

/-- Derivative bound for `Y⁽ᵏ⁾(s)` whenever `‖B(s, w₁)‖_max ≤ M` and `‖B(s, w₂)‖_max ≤ M`. -/
theorem abs_iteratedDeriv_resolventEdgeIntegral_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) {E₁ E₂ η M : ℝ} (hη : 0 < η)
    (hM : 0 ≤ M) {k : ℕ} (hk : 1 ≤ k) (s : ℝ)
    (hB₁ : ∀ a b : Fin 2, ‖resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀
      ((E₁ : ℂ) + (η : ℂ) * I) a b‖ ≤ M)
    (hB₂ : ∀ a b : Fin 2, ‖resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀
      ((E₂ : ℂ) + (η : ℂ) * I) a b‖ ≤ M) :
    |iteratedDeriv k (fun t : ℝ ↦
        resolventEdgeIntegral (singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η) s| ≤
      ((k - 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1) * M ^ k / Real.pi := by
  rw [iteratedDeriv_resolventEdgeIntegral X i₀ μ₀ u hη k hk s, abs_mul, abs_div, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos Real.pi_pos]
  have htr : ∀ {w : ℂ},
      (∀ a b : Fin 2, ‖resolventBlock2x2 (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ w a b‖ ≤ M) →
      ‖(entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w ^ k).trace‖ ≤
        (2 : ℝ) ^ k * M ^ k := fun {w} hB ↦ by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
    refine (norm_add_le _ _).trans ?_
    have hb := norm_entryPerturbProd_pow_apply_le _ i₀ μ₀ hu hM hB k hk
    have h0 := hb 0 0; have h1 := hb 1 1
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ r => simp [pow_succ]; ring
    rw [hpow, add_mul]
    linarith
  have him : |((entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
        ((E₂ : ℂ) + (η : ℂ) * I) ^ k).trace -
      (entryPerturbProd (singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
        ((E₁ : ℂ) + (η : ℂ) * I) ^ k).trace).im| ≤ (2 : ℝ) ^ (k + 1) * M ^ k := by
    refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have := add_le_add (htr hB₂) (htr hB₁)
    rw [pow_succ]; linarith
  calc ((k - 1).factorial : ℝ) / Real.pi * |_|
      ≤ ((k - 1).factorial : ℝ) / Real.pi * ((2 : ℝ) ^ (k + 1) * M ^ k) :=
        mul_le_mul_of_nonneg_left him (by positivity)
    _ = ((k - 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1) * M ^ k / Real.pi := by ring

end ResolventDerivatives

end Matrix
