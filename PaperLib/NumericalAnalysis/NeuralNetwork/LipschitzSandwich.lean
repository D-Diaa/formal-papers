/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cayley-Transform 1-Lipschitz Sandwich Layers and Lipschitz-Bounded Neural Networks

This module formalizes the Wang–Manchester (2023) direct parameterization of $1$-Lipschitz sandwich
layers and $\gamma$-Lipschitz deep neural networks via the Cayley transform on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main definitions

- `NeuralNetwork.IsUnitSlopeBounded`: scalar activations $\sigma : \mathbb{R} \to \mathbb{R}$
  satisfying $(\sigma(u) - \sigma(v))^2 \le (\sigma(u) - \sigma(v))(u - v)$.
- `NeuralNetwork.cayleyKernel`, `NeuralNetwork.cayleyTransformM`,
  `NeuralNetwork.cayleyTransformN`: the Cayley kernel $K(X, Y) = X - X^\top + Y^\top Y$ and
  blocks $M(X, Y)$, $N(X, Y)$.
- `NeuralNetwork.SandwichLayer`, `SandwichLayer.paramCount`, `SandwichLayer.eval`: $1$-Lipschitz
  Cayley sandwich layer.
- `NeuralNetwork.HalfSandwichLayer`, `HalfSandwichLayer.paramCount`, `HalfSandwichLayer.eval`:
  $\sqrt{\gamma}$-Lipschitz half-sandwich readout layer.
- `NeuralNetwork.SandwichChain`, `SandwichChain.depth`, `SandwichChain.hiddenDims`,
  `SandwichChain.paramCount`, `SandwichChain.eval`: inductively chained hidden sandwich layers.
- `NeuralNetwork.WangManchesterNet`, `WangManchesterNet.depth`, `WangManchesterNet.hiddenDims`,
  `WangManchesterNet.paramCount`, `WangManchesterNet.eval`: bundled $\gamma$-Lipschitz
  multi-layer network.

## Main results

- `NeuralNetwork.isUnitSlopeBounded_iff`, `NeuralNetwork.IsUnitSlopeBounded.lipschitzWith_one`,
  `NeuralNetwork.isUnitSlopeBounded_relu`, `NeuralNetwork.isUnitSlopeBounded_id`: equivalence with
  monotonicity plus $1$-Lipschitzness, and ReLU / identity instances.
- `NeuralNetwork.dotProduct_one_add_cayleyKernel_self`,
  `NeuralNetwork.isUnit_one_add_cayleyKernel`, `NeuralNetwork.cayleyTransformM_mul_transpose_add`,
  `NeuralNetwork.norm_sq_cayleyTransform_add`, `NeuralNetwork.norm_cayleyTransformN_mulVec_le`,
  `NeuralNetwork.norm_cayleyTransformM_mulVec_le`: coercivity, unconditional invertibility,
  row-orthogonality $M M^\top + N N^\top = I$, and Euclidean contraction bounds.
- `NeuralNetwork.SandwichLayer.lipschitzWith_one`,
  `NeuralNetwork.SandwichLayer.lipschitzWith_one_relu`: $1$-Lipschitz continuity of sandwich
  layers.
- `NeuralNetwork.HalfSandwichLayer.lipschitzWith_sqrt`,
  `NeuralNetwork.SandwichChain.lipschitzWith_one`, `NeuralNetwork.WangManchesterNet.lipschitzWith`,
  `NeuralNetwork.WangManchesterNet.lipschitzWith_relu`: global $\gamma$-Lipschitz continuity of
  multi-layer Wang–Manchester networks.
- `NeuralNetwork.exists_wangManchesterNet_benchmark`,
  `NeuralNetwork.exists_sandwichLayer_not_lipschitzWith_one_of_two_mul`: `(4, 8, 8, 3)` benchmark
  (`paramCount = 292`) and sharpness counterexample for $\sigma(t) = 2 t$.

## References

- R. Wang and I. R. Manchester, *Direct Parameterization of Lipschitz-Bounded Deep Networks*,
  Proc. 40th International Conference on Machine Learning (ICML 2023), PMLR 202, 2023.
-/

public section

open Matrix
open scoped InnerProductSpace NNReal

namespace NeuralNetwork

/-! ### Unit-Slope-Bounded Activation Functions -/

section Activation

/-- A scalar activation `σ : ℝ → ℝ` is unit-slope-bounded (slope-restricted on `[0, 1]`) if
`(σ u - σ v) ^ 2 ≤ (σ u - σ v) * (u - v)` for all `u, v : ℝ`. -/
@[expose]
def IsUnitSlopeBounded (σ : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, (σ u - σ v) ^ 2 ≤ (σ u - σ v) * (u - v)

lemma isUnitSlopeBounded_def (σ : ℝ → ℝ) :
    IsUnitSlopeBounded σ ↔ ∀ u v : ℝ, (σ u - σ v) ^ 2 ≤ (σ u - σ v) * (u - v) :=
  Iff.rfl

/-- Equivalence between `IsUnitSlopeBounded σ` and simultaneous monotonicity
`0 ≤ (σ u - σ v) * (u - v)` and 1-Lipschitzness `|σ u - σ v| ≤ |u - v|`. -/
theorem isUnitSlopeBounded_iff (σ : ℝ → ℝ) :
    IsUnitSlopeBounded σ ↔
      ∀ u v : ℝ, 0 ≤ (σ u - σ v) * (u - v) ∧ |σ u - σ v| ≤ |u - v| := by
  constructor
  · intro hσ u v
    have h := hσ u v
    refine ⟨le_trans (sq_nonneg _) h, ?_⟩
    by_contra! hlt
    have ha_pos : 0 < |σ u - σ v| := lt_of_le_of_lt (abs_nonneg _) hlt
    have h1 : |σ u - σ v| * |u - v| < (σ u - σ v) ^ 2 := by
      rw [← sq_abs (σ u - σ v), sq]
      exact mul_lt_mul_of_pos_left hlt ha_pos
    have h2 : (σ u - σ v) * (u - v) ≤ |σ u - σ v| * |u - v| := by
      rw [← abs_mul]
      exact le_abs_self _
    linarith
  · intro hσ u v
    rcases hσ u v with ⟨h0, habs⟩
    calc
      (σ u - σ v) ^ 2 = |σ u - σ v| ^ 2 := (sq_abs _).symm
      _ = |σ u - σ v| * |σ u - σ v| := sq _
      _ ≤ |σ u - σ v| * |u - v| := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |(σ u - σ v) * (u - v)| := (abs_mul _ _).symm
      _ = (σ u - σ v) * (u - v) := abs_of_nonneg h0

/-- Every unit-slope-bounded activation `σ` is 1-Lipschitz on `ℝ`. -/
theorem IsUnitSlopeBounded.lipschitzWith_one {σ : ℝ → ℝ} (hσ : IsUnitSlopeBounded σ) :
    LipschitzWith 1 σ := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  exact ((isUnitSlopeBounded_iff σ).mp hσ u v).2

/-- Every unit-slope-bounded activation `σ` is monotone nondecreasing on `ℝ`. -/
theorem IsUnitSlopeBounded.monotone {σ : ℝ → ℝ} (hσ : IsUnitSlopeBounded σ) : Monotone σ := by
  intro u v huv
  by_contra! hlt
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · exact lt_irrefl _ hlt
  · have hprod : 0 ≤ (σ u - σ v) * (u - v) := ((isUnitSlopeBounded_iff σ).mp hσ u v).1
    have hneg : (σ u - σ v) * (u - v) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr huv_lt)
    exact not_lt.mpr hprod hneg

/-- Every unit-slope-bounded activation `σ` is continuous on `ℝ`. -/
@[fun_prop]
theorem IsUnitSlopeBounded.continuous {σ : ℝ → ℝ} (hσ : IsUnitSlopeBounded σ) : Continuous σ :=
  hσ.lipschitzWith_one.continuous

/-- The rectifier activation `NeuralNetwork.relu` is unit-slope-bounded. -/
theorem isUnitSlopeBounded_relu : IsUnitSlopeBounded NeuralNetwork.relu := by
  intro u v
  rw [relu_def, relu_def]
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [max_eq_left hu, max_eq_left hv, sq]
  · rw [max_eq_left hu, max_eq_right hv, sub_zero]
    nlinarith
  · rw [max_eq_right hu, max_eq_left hv, zero_sub]
    nlinarith
  · rw [max_eq_right hu, max_eq_right hv, sub_self]
    norm_num

/-- The identity activation `id : ℝ → ℝ` is unit-slope-bounded. -/
theorem isUnitSlopeBounded_id : IsUnitSlopeBounded id := fun u v ↦ by
  simp [sq]

end Activation

/-! ### Cayley Parameterization and Row-Orthogonality -/

section Cayley

private lemma norm_sq_euclid_eq_dotProduct (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = (⇑v) ⬝ᵥ (⇑v) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

private lemma norm_sq_symm_equiv (n : ℕ) (v : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ^ 2 = v ⬝ᵥ v :=
  norm_sq_euclid_eq_dotProduct n ((EuclideanSpace.equiv (Fin n) ℝ).symm v)

/-- Cayley kernel matrix `K(X, Y) = X - Xᵀ + Yᵀ * Y ∈ ℝ^{d × d}` associated with unconstrained
parameters `X ∈ ℝ^{d × d}` and `Y ∈ ℝ^{c × d}`. -/
@[expose]
def cayleyKernel {c d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  X - Xᵀ + Yᵀ * Y

lemma cayleyKernel_def {c d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) :
    cayleyKernel X Y = X - Xᵀ + Yᵀ * Y := rfl

@[simp, grind =]
lemma cayleyKernel_apply {c d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ)
    (i j : Fin d) :
    cayleyKernel X Y i j = X i j - X j i + (Yᵀ * Y) i j := rfl

private lemma cayleyKernel_add_transpose {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) :
    cayleyKernel X Y + (cayleyKernel X Y)ᵀ = (2 : ℝ) • (Yᵀ * Y) := by
  ext i j
  simp only [cayleyKernel_def, Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hsym : (Yᵀ * Y) j i = (Yᵀ * Y) i j := by
    rw [← Matrix.transpose_apply (Yᵀ * Y) i j, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hsym]
  ring

/-- Quadratic form identity for `1 + cayleyKernel X Y`:
`u ⬝ᵥ ((1 + cayleyKernel X Y) *ᵥ u) = ‖u‖₂² + ‖Y u‖₂²`. -/
theorem dotProduct_one_add_cayleyKernel_self {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ ((1 + cayleyKernel X Y) *ᵥ u) =
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm u‖ ^ 2 +
        ‖(EuclideanSpace.equiv (Fin c) ℝ).symm (Y *ᵥ u)‖ ^ 2 := by
  rw [cayleyKernel_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec]
  rw [dotProduct_add, dotProduct_add, dotProduct_sub]
  rw [Matrix.dotProduct_transpose_mulVec X u u, sub_self, zero_add]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec Y u (Y *ᵥ u)]
  rw [norm_sq_symm_equiv d u, norm_sq_symm_equiv c (Y *ᵥ u)]

/-- For all `X ∈ ℝ^{d × d}` and `Y ∈ ℝ^{c × d}`, the matrix `1 + cayleyKernel X Y` is
invertible (`IsUnit`). -/
theorem isUnit_one_add_cayleyKernel {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) :
    IsUnit (1 + cayleyKernel X Y) := by
  set A : Matrix (Fin d) (Fin d) ℝ := 1 + cayleyKernel X Y
  have hinj : Function.Injective A.mulVec := by
    intro u v huv
    have hsub : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hquad := dotProduct_one_add_cayleyKernel_self X Y (u - v)
    change (u - v) ⬝ᵥ (A *ᵥ (u - v)) = _ at hquad
    rw [hsub, dotProduct_zero] at hquad
    have hnorm : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (u - v)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (u - v)‖,
        sq_nonneg ‖(EuclideanSpace.equiv (Fin c) ℝ).symm (Y *ᵥ (u - v))‖]
    have hsymm : (EuclideanSpace.equiv (Fin d) ℝ).symm (u - v) = 0 := by
      simpa using hnorm
    have huv0 : u - v = 0 := (EuclideanSpace.equiv (Fin d) ℝ).symm.injective (by simpa using hsymm)
    exact sub_eq_zero.mp huv0
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' A
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := f.linearEquivOfInjective hinj rfl
  have hunit : IsUnit f :=
    ⟨⟨f, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
      LinearMap.ext e.symm_apply_apply⟩, rfl⟩
  exact (Matrix.isUnit_toLin'_iff (M := A)).mp hunit

/-- Cayley transform square block `M(X, Y) = ((1 + K)⁻¹ * (1 - K))ᵀ ∈ ℝ^{d × d}`. -/
@[expose]
noncomputable def cayleyTransformM {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((1 + cayleyKernel X Y)⁻¹ * (1 - cayleyKernel X Y))ᵀ

lemma cayleyTransformM_def {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) :
    cayleyTransformM X Y = ((1 + cayleyKernel X Y)⁻¹ * (1 - cayleyKernel X Y))ᵀ := rfl

@[simp, grind =]
lemma cayleyTransformM_apply {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) (i j : Fin d) :
    cayleyTransformM X Y i j = ((1 + cayleyKernel X Y)⁻¹ * (1 - cayleyKernel X Y)) j i := rfl

/-- Cayley transform rectangular block `N(X, Y) = ((-2 : ℝ) • (Y * (1 + K)⁻¹))ᵀ ∈ ℝ^{d × c}`. -/
@[expose]
noncomputable def cayleyTransformN {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) :
    Matrix (Fin d) (Fin c) ℝ :=
  ((-2 : ℝ) • (Y * (1 + cayleyKernel X Y)⁻¹))ᵀ

lemma cayleyTransformN_def {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) :
    cayleyTransformN X Y = ((-2 : ℝ) • (Y * (1 + cayleyKernel X Y)⁻¹))ᵀ := rfl

@[simp, grind =]
lemma cayleyTransformN_apply {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) (i : Fin d) (j : Fin c) :
    cayleyTransformN X Y i j = -2 * (Y * (1 + cayleyKernel X Y)⁻¹) j i := rfl

/-- Fundamental Cayley orthogonality identity:
`cayleyTransformM X Y * (cayleyTransformM X Y)ᵀ +`
`cayleyTransformN X Y * (cayleyTransformN X Y)ᵀ = 1`. -/
theorem cayleyTransformM_mul_transpose_add {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ) :
    cayleyTransformM X Y * (cayleyTransformM X Y)ᵀ +
      cayleyTransformN X Y * (cayleyTransformN X Y)ᵀ = 1 := by
  set K : Matrix (Fin d) (Fin d) ℝ := cayleyKernel X Y
  set A : Matrix (Fin d) (Fin d) ℝ := 1 + K
  set B : Matrix (Fin d) (Fin d) ℝ := 1 - K
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_one_add_cayleyKernel X Y)
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hAB : A * B = B * A := by dsimp [A, B]; noncomm_ring
  have hAinvB : A⁻¹ * B = B * A⁻¹ := by
    calc
      A⁻¹ * B = A⁻¹ * (B * (A * A⁻¹)) := by rw [hAA, Matrix.mul_one]
      _ = A⁻¹ * ((B * A) * A⁻¹) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ * ((A * B) * A⁻¹) := by rw [hAB]
      _ = (A⁻¹ * A) * (B * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B * A⁻¹ := by rw [hAinvA, Matrix.one_mul]
  have hMM : cayleyTransformM X Y * (cayleyTransformM X Y)ᵀ =
      (A⁻¹)ᵀ * ((Bᵀ * B) * A⁻¹) := by
    rw [cayleyTransformM_def, Matrix.transpose_transpose, hAinvB, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hNN : cayleyTransformN X Y * (cayleyTransformN X Y)ᵀ =
      (A⁻¹)ᵀ * (((4 : ℝ) • (Yᵀ * Y)) * A⁻¹) := by
    rw [cayleyTransformN_def, Matrix.transpose_transpose, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hfour : (-2 : ℝ) * (-2 : ℝ) = 4 := by norm_num
    rw [hfour, Matrix.mul_assoc (A⁻¹)ᵀ, ← Matrix.mul_assoc Yᵀ, ← Matrix.mul_smul,
      ← Matrix.smul_mul]
  have hmid : Bᵀ * B + (4 : ℝ) • (Yᵀ * Y) = Aᵀ * A := by
    have hKK : K + Kᵀ = (2 : ℝ) • (Yᵀ * Y) := cayleyKernel_add_transpose X Y
    have h4 : (4 : ℝ) • (Yᵀ * Y) = (K + K) + (Kᵀ + Kᵀ) := by
      have h22 : (4 : ℝ) • (Yᵀ * Y) = (2 : ℝ) • ((2 : ℝ) • (Yᵀ * Y)) := by
        rw [smul_smul]
        norm_num
      rw [h22, ← hKK, two_smul]
      abel
    rw [h4]
    dsimp [A, B]
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
    noncomm_ring
  calc
    cayleyTransformM X Y * (cayleyTransformM X Y)ᵀ +
        cayleyTransformN X Y * (cayleyTransformN X Y)ᵀ
      = (A⁻¹)ᵀ * ((Bᵀ * B + (4 : ℝ) • (Yᵀ * Y)) * A⁻¹) := by
          rw [hMM, hNN, ← Matrix.mul_add, ← Matrix.add_mul]
    _ = (A⁻¹)ᵀ * ((Aᵀ * A) * A⁻¹) := by rw [hmid]
    _ = ((A⁻¹)ᵀ * Aᵀ) * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (A * A⁻¹)ᵀ * (A * A⁻¹) := by rw [Matrix.transpose_mul]
    _ = 1 := by rw [hAA, Matrix.transpose_one, Matrix.one_mul]

/-- Euclidean norm-squared splitting induced by `(Mᵀ, Nᵀ)`:
`‖Mᵀ u‖₂² + ‖Nᵀ u‖₂² = ‖u‖₂²` for all `u : EuclideanSpace ℝ (Fin d)`. -/
theorem norm_sq_cayleyTransform_add {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm ((cayleyTransformM X Y)ᵀ *ᵥ u)‖ ^ 2 +
      ‖(EuclideanSpace.equiv (Fin c) ℝ).symm ((cayleyTransformN X Y)ᵀ *ᵥ u)‖ ^ 2 = ‖u‖ ^ 2 := by
  set M := cayleyTransformM X Y
  set N := cayleyTransformN X Y
  rw [norm_sq_symm_equiv d (Mᵀ *ᵥ ⇑u), norm_sq_symm_equiv c (Nᵀ *ᵥ ⇑u),
    norm_sq_euclid_eq_dotProduct d u]
  have hM : (Mᵀ *ᵥ ⇑u) ⬝ᵥ (Mᵀ *ᵥ ⇑u) = (⇑u) ⬝ᵥ ((M * Mᵀ) *ᵥ ⇑u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hN : (Nᵀ *ᵥ ⇑u) ⬝ᵥ (Nᵀ *ᵥ ⇑u) = (⇑u) ⬝ᵥ ((N * Nᵀ) *ᵥ ⇑u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [hM, hN, ← dotProduct_add, ← Matrix.add_mulVec,
    cayleyTransformM_mul_transpose_add X Y, Matrix.one_mulVec]

private lemma norm_mulVec_le_of_norm_transpose_sq_le {m d : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ)
    (hA : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (Aᵀ *ᵥ ⇑u)‖ ^ 2 ≤ ‖u‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ ⇑x)‖ ≤ ‖x‖ := by
  set u : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ ⇑x)
  by_cases hu : ‖u‖ = 0
  · rw [hu]
    exact norm_nonneg x
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    set v : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm (Aᵀ *ᵥ ⇑u)
    have hv_le : ‖v‖ ≤ ‖u‖ := by
      have hv_sq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := hA u
      simpa [Real.sqrt_sq (norm_nonneg u)] using Real.le_sqrt_of_sq_le hv_sq
    have hinner : ‖u‖ ^ 2 = ⟪v, x⟫_ℝ := by
      rw [norm_sq_euclid_eq_dotProduct d u, EuclideanSpace.inner_eq_star_dotProduct]
      have hu_coe : (⇑u : Fin d → ℝ) = A *ᵥ ⇑x := rfl
      have hv_coe : (⇑v : Fin m → ℝ) = Aᵀ *ᵥ ⇑u := rfl
      simp only [star_trivial]
      rw [hv_coe, dotProduct_comm, Matrix.dotProduct_transpose_mulVec A (⇑x) (⇑u)]
      nth_rw 2 [hu_coe]
    have hcs : ‖u‖ * ‖u‖ ≤ ‖u‖ * ‖x‖ := by
      calc
        ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq ‖u‖).symm
        _ = ⟪v, x⟫_ℝ := hinner
        _ ≤ ‖v‖ * ‖x‖ := real_inner_le_norm v x
        _ ≤ ‖u‖ * ‖x‖ := mul_le_mul_of_nonneg_right hv_le (norm_nonneg x)
    exact (mul_le_mul_iff_right₀ hu_pos).mp hcs

/-- Euclidean contraction bound for `cayleyTransformN`:
`‖N h‖₂ ≤ ‖h‖₂` for all `h : EuclideanSpace ℝ (Fin c)`. -/
theorem norm_cayleyTransformN_mulVec_le {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin c)) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (cayleyTransformN X Y *ᵥ h)‖ ≤ ‖h‖ := by
  refine norm_mulVec_le_of_norm_transpose_sq_le (cayleyTransformN X Y) (fun u ↦ ?_) h
  have hsplit := norm_sq_cayleyTransform_add X Y u
  nlinarith [sq_nonneg
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm ((cayleyTransformM X Y)ᵀ *ᵥ ⇑u)‖]

/-- Euclidean contraction bound for `cayleyTransformM`:
`‖M w‖₂ ≤ ‖w‖₂` for all `w : EuclideanSpace ℝ (Fin d)`. -/
theorem norm_cayleyTransformM_mulVec_le {c d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) (Y : Matrix (Fin c) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (cayleyTransformM X Y *ᵥ w)‖ ≤ ‖w‖ := by
  refine norm_mulVec_le_of_norm_transpose_sq_le (cayleyTransformM X Y) (fun u ↦ ?_) w
  have hsplit := norm_sq_cayleyTransform_add X Y u
  nlinarith [sq_nonneg
    ‖(EuclideanSpace.equiv (Fin c) ℝ).symm ((cayleyTransformN X Y)ᵀ *ᵥ ⇑u)‖]

end Cayley

/-! ### 1-Lipschitz Cayley Sandwich Layers -/

section SandwichLayer

/-- A Wang–Manchester (2023) Cayley-transform sandwich layer mapping
`EuclideanSpace ℝ (Fin c)` to `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure SandwichLayer (c d : ℕ) where
  /-- Unconstrained square Cayley parameter matrix `X ∈ ℝ^{d × d}`. -/
  X : Matrix (Fin d) (Fin d) ℝ
  /-- Unconstrained rectangular Cayley parameter matrix `Y ∈ ℝ^{c × d}`. -/
  Y : Matrix (Fin c) (Fin d) ℝ
  /-- Log-scale diagonal scaling vector `s ∈ ℝ^d`. -/
  s : Fin d → ℝ
  /-- Bias vector `b ∈ ℝ^d`. -/
  b : Fin d → ℝ

namespace SandwichLayer

/-- Total scalar parameter count `d ^ 2 + c * d + 2 * d` of a `SandwichLayer c d`. -/
@[expose]
def paramCount {c d : ℕ} : SandwichLayer c d → ℕ
  | _ => d * d + c * d + 2 * d

@[simp, grind =]
lemma paramCount_eq {c d : ℕ} (L : SandwichLayer c d) :
    L.paramCount = d * d + c * d + 2 * d := rfl

/-- Forward evaluation of a `SandwichLayer c d` with scalar activation `σ : ℝ → ℝ`:
`h ↦ √2 • (cayleyTransformM L.X L.Y)ᵀ *ᵥ (fun i ↦ exp(sᵢ) * σ(√2 * exp(-sᵢ) * (N h)ᵢ + bᵢ))`.
-/
@[expose]
noncomputable def eval {c d : ℕ} (L : SandwichLayer c d) (σ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin c)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm
    (√2 • (cayleyTransformM L.X L.Y)ᵀ *ᵥ
      (fun i ↦ Real.exp (L.s i) * σ (√2 * Real.exp (-L.s i) *
        (cayleyTransformN L.X L.Y *ᵥ h) i + L.b i)))

lemma eval_def {c d : ℕ} (L : SandwichLayer c d) (σ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin c)) :
    L.eval σ h = (EuclideanSpace.equiv (Fin d) ℝ).symm
      (√2 • (cayleyTransformM L.X L.Y)ᵀ *ᵥ
        (fun i ↦ Real.exp (L.s i) * σ (√2 * Real.exp (-L.s i) *
          (cayleyTransformN L.X L.Y *ᵥ h) i + L.b i))) := rfl

@[simp, grind =]
lemma eval_apply {c d : ℕ} (L : SandwichLayer c d) (σ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin c)) (i : Fin d) :
    L.eval σ h i = √2 * ((cayleyTransformM L.X L.Y)ᵀ *ᵥ
      (fun j ↦ Real.exp (L.s j) * σ (√2 * Real.exp (-L.s j) *
        (cayleyTransformN L.X L.Y *ᵥ h) j + L.b j))) i := rfl

/-- **Wang–Manchester 1-Lipschitz Theorem**: for every unit-slope-bounded activation `σ`,
`L.eval σ` is 1-Lipschitz on `EuclideanSpace ℝ (Fin c)`. -/
theorem lipschitzWith_one {c d : ℕ} (L : SandwichLayer c d) {σ : ℝ → ℝ}
    (hσ : IsUnitSlopeBounded σ) : LipschitzWith 1 (L.eval σ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro h₁ h₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  -- Step 1: Express output difference via `Mᵀ w` and split `‖Mᵀ w‖₂²` via Cayley orthogonality
  set M := cayleyTransformM L.X L.Y
  set N := cayleyTransformN L.X L.Y
  set u : Fin d → ℝ := fun i ↦ √2 * Real.exp (-L.s i) * (N *ᵥ ⇑h₁) i + L.b i
  set v : Fin d → ℝ := fun i ↦ √2 * Real.exp (-L.s i) * (N *ᵥ ⇑h₂) i + L.b i
  set w : Fin d → ℝ := fun i ↦ Real.exp (L.s i) * (σ (u i) - σ (v i))
  have hdiff : L.eval σ h₁ - L.eval σ h₂ =
      √2 • (EuclideanSpace.equiv (Fin d) ℝ).symm (Mᵀ *ᵥ w) := by
    ext i
    simp only [PiLp.sub_apply, eval_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.continuousLinearEquiv_symm_apply]
    have hw_eq : w = (fun j ↦ Real.exp (L.s j) * σ (u j)) -
        (fun j ↦ Real.exp (L.s j) * σ (v j)) := by
      ext j
      simp [w, mul_sub]
    rw [hw_eq, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have hsqrt2_sq : ‖(√2 : ℝ)‖ ^ 2 = 2 := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
  have hnorm_diff : ‖L.eval σ h₁ - L.eval σ h₂‖ ^ 2 =
      2 * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm w‖ ^ 2 -
        2 * ‖(EuclideanSpace.equiv (Fin c) ℝ).symm (Nᵀ *ᵥ w)‖ ^ 2 := by
    rw [hdiff, norm_smul, mul_pow, hsqrt2_sq]
    have hsplit := norm_sq_cayleyTransform_add L.X L.Y
      ((EuclideanSpace.equiv (Fin d) ℝ).symm w)
    have hsymm_coe : (⇑((EuclideanSpace.equiv (Fin d) ℝ).symm w) : Fin d → ℝ) = w := rfl
    rw [hsymm_coe] at hsplit
    linarith
  -- Step 2: Apply unit-slope-boundedness coordinatewise to bound `2 ‖w‖₂²`
  have hw_bound : 2 * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm w‖ ^ 2 ≤
      2 * √2 * (w ⬝ᵥ (N *ᵥ (⇑h₁ - ⇑h₂))) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h_act : (σ (u i) - σ (v i)) ^ 2 ≤ (σ (u i) - σ (v i)) * (u i - v i) :=
      hσ (u i) (v i)
    have huv_diff : u i - v i = √2 * Real.exp (-L.s i) * (N *ᵥ (⇑h₁ - ⇑h₂)) i := by
      simp only [u, v, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    have hexp_cancel : Real.exp (L.s i) ^ 2 * Real.exp (-L.s i) = Real.exp (L.s i) := by
      rw [sq, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hw_sq : 2 * ((EuclideanSpace.equiv (Fin d) ℝ).symm w i) ^ 2 =
        2 * Real.exp (L.s i) ^ 2 * (σ (u i) - σ (v i)) ^ 2 := by
      simp only [PiLp.continuousLinearEquiv_symm_apply, w]
      ring
    rw [hw_sq]
    calc
      2 * Real.exp (L.s i) ^ 2 * (σ (u i) - σ (v i)) ^ 2
        ≤ 2 * Real.exp (L.s i) ^ 2 * ((σ (u i) - σ (v i)) * (u i - v i)) := by
          gcongr
      _ = 2 * √2 * (w i * (N *ᵥ (⇑h₁ - ⇑h₂)) i) := by
          rw [huv_diff]
          simp only [w]
          calc
            2 * Real.exp (L.s i) ^ 2 * ((σ (u i) - σ (v i)) *
                (√2 * Real.exp (-L.s i) * (N *ᵥ (⇑h₁ - ⇑h₂)) i))
              = 2 * √2 * ((Real.exp (L.s i) ^ 2 * Real.exp (-L.s i)) *
                  (σ (u i) - σ (v i)) * (N *ᵥ (⇑h₁ - ⇑h₂)) i) := by ring
            _ = 2 * √2 * (Real.exp (L.s i) * (σ (u i) - σ (v i)) *
                  (N *ᵥ (⇑h₁ - ⇑h₂)) i) := by rw [hexp_cancel]
  -- Step 3: Complete the square `2 ⟪p, q⟫ - ‖p‖² ≤ ‖q‖²` with `p = √2 Nᵀ w` and `q = h₁ - h₂`
  set p : EuclideanSpace ℝ (Fin c) :=
    √2 • (EuclideanSpace.equiv (Fin c) ℝ).symm (Nᵀ *ᵥ w)
  set q : EuclideanSpace ℝ (Fin c) := h₁ - h₂
  have hp_sq : ‖p‖ ^ 2 = 2 * ‖(EuclideanSpace.equiv (Fin c) ℝ).symm (Nᵀ *ᵥ w)‖ ^ 2 := by
    rw [norm_smul, mul_pow, hsqrt2_sq]
  have hpq_inner : 2 * ⟪p, q⟫_ℝ = 2 * √2 * (w ⬝ᵥ (N *ᵥ (⇑h₁ - ⇑h₂))) := by
    rw [real_inner_smul_left]
    have hdot : ⟪(EuclideanSpace.equiv (Fin c) ℝ).symm (Nᵀ *ᵥ w), q⟫_ℝ =
        w ⬝ᵥ (N *ᵥ (⇑h₁ - ⇑h₂)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, PiLp.continuousLinearEquiv_symm_apply]
      have hq_coe : (⇑q : Fin c → ℝ) = ⇑h₁ - ⇑h₂ := rfl
      rw [hq_coe, Matrix.mulVec_transpose, dotProduct_comm (⇑h₁ - ⇑h₂) (w ᵥ* N),
        ← Matrix.dotProduct_mulVec]
    rw [hdot]
    ring
  have hcomplete : 2 * ⟪p, q⟫_ℝ - ‖p‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    have hsub_sq := norm_sub_sq_real p q
    linarith [sq_nonneg ‖p - q‖]
  have hsq : ‖L.eval σ h₁ - L.eval σ h₂‖ ^ 2 ≤ ‖h₁ - h₂‖ ^ 2 := by
    change ‖L.eval σ h₁ - L.eval σ h₂‖ ^ 2 ≤ ‖q‖ ^ 2
    linarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.le_sqrt_of_sq_le hsq

/-- Specialization of `SandwichLayer.lipschitzWith_one` to `NeuralNetwork.relu`. -/
theorem lipschitzWith_one_relu {c d : ℕ} (L : SandwichLayer c d) :
    LipschitzWith 1 (L.eval NeuralNetwork.relu) :=
  L.lipschitzWith_one isUnitSlopeBounded_relu

/-- Continuity of `L.eval σ` for every unit-slope-bounded activation `σ`. -/
@[fun_prop]
theorem continuous_eval {c d : ℕ} (L : SandwichLayer c d) {σ : ℝ → ℝ}
    (hσ : IsUnitSlopeBounded σ) : Continuous (L.eval σ) :=
  (L.lipschitzWith_one hσ).continuous

end SandwichLayer

end SandwichLayer

/-! ### Half-Sandwich Output Layers and Multi-Layer Wang–Manchester Networks -/

section HalfSandwichAndNet

/-- A Wang–Manchester half-sandwich output layer mapping `EuclideanSpace ℝ (Fin c)` to
`EuclideanSpace ℝ (Fin d)` via `h ↦ √γ • (cayleyTransformN X Y *ᵥ h) + b`. -/
@[ext]
structure HalfSandwichLayer (c d : ℕ) where
  /-- Unconstrained square Cayley parameter matrix `X ∈ ℝ^{d × d}`. -/
  X : Matrix (Fin d) (Fin d) ℝ
  /-- Unconstrained rectangular Cayley parameter matrix `Y ∈ ℝ^{c × d}`. -/
  Y : Matrix (Fin c) (Fin d) ℝ
  /-- Output bias vector `b ∈ ℝ^d`. -/
  b : Fin d → ℝ

namespace HalfSandwichLayer

/-- Total scalar parameter count `d ^ 2 + c * d + d` of a `HalfSandwichLayer c d`. -/
@[expose]
def paramCount {c d : ℕ} : HalfSandwichLayer c d → ℕ
  | _ => d * d + c * d + d

@[simp, grind =]
lemma paramCount_eq {c d : ℕ} (H : HalfSandwichLayer c d) :
    H.paramCount = d * d + c * d + d := rfl

/-- Forward evaluation of a `HalfSandwichLayer c d` with squared Lipschitz parameter `γ : ℝ`:
`h ↦ √γ • (cayleyTransformN H.X H.Y *ᵥ h) + H.b`. -/
@[expose]
noncomputable def eval {c d : ℕ} (H : HalfSandwichLayer c d) (γ : ℝ)
    (h : EuclideanSpace ℝ (Fin c)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (√γ • (cayleyTransformN H.X H.Y *ᵥ h) + H.b)

lemma eval_def {c d : ℕ} (H : HalfSandwichLayer c d) (γ : ℝ)
    (h : EuclideanSpace ℝ (Fin c)) :
    H.eval γ h =
      (EuclideanSpace.equiv (Fin d) ℝ).symm (√γ • (cayleyTransformN H.X H.Y *ᵥ h) + H.b) := rfl

@[simp, grind =]
lemma eval_apply {c d : ℕ} (H : HalfSandwichLayer c d) (γ : ℝ)
    (h : EuclideanSpace ℝ (Fin c)) (i : Fin d) :
    H.eval γ h i = √γ * (cayleyTransformN H.X H.Y *ᵥ h) i + H.b i := rfl

/-- For every `γ ≥ 0`, `H.eval γ` is `√γ`-Lipschitz on `EuclideanSpace ℝ (Fin c)`. -/
theorem lipschitzWith_sqrt {c d : ℕ} (H : HalfSandwichLayer c d) {γ : ℝ} (_ : 0 ≤ γ) :
    LipschitzWith ⟨Real.sqrt γ, Real.sqrt_nonneg γ⟩ (H.eval γ) := by
  change LipschitzWith (NNReal.mk (Real.sqrt γ) (Real.sqrt_nonneg γ)) (H.eval γ)
  rw [lipschitzWith_iff_dist_le_mul]
  intro h₁ h₂
  simp only [dist_eq_norm]
  have hdiff : H.eval γ h₁ - H.eval γ h₂ =
      √γ • (EuclideanSpace.equiv (Fin d) ℝ).symm
        (cayleyTransformN H.X H.Y *ᵥ (⇑h₁ - ⇑h₂)) := by
    ext i
    simp only [PiLp.sub_apply, eval_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.continuousLinearEquiv_symm_apply, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg γ)]
  exact mul_le_mul_of_nonneg_left
    (norm_cayleyTransformN_mulVec_le H.X H.Y (h₁ - h₂)) (Real.sqrt_nonneg γ)

/-- Continuity of `H.eval γ` for every `γ : ℝ`. -/
@[fun_prop]
theorem continuous_eval {c d : ℕ} (H : HalfSandwichLayer c d) (γ : ℝ) :
    Continuous (H.eval γ) := by
  by_cases hγ : 0 ≤ γ
  · exact (H.lipschitzWith_sqrt hγ).continuous
  · have hzero : √γ = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hγ)
    have hconst : H.eval γ = fun _ ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm H.b := by
      ext h i
      simp [hzero]
    rw [hconst]
    exact continuous_const

end HalfSandwichLayer

/-- Inductively chained sequence of zero or more 1-Lipschitz `SandwichLayer` blocks mapping
`EuclideanSpace ℝ (Fin c)` to `EuclideanSpace ℝ (Fin d)`. -/
inductive SandwichChain : ℕ → ℕ → Type
  /-- Empty chain of hidden sandwich layers on `EuclideanSpace ℝ (Fin d)`. -/
  | nil {d : ℕ} : SandwichChain d d
  /-- Prepending a `SandwichLayer c m` before a chain `SandwichChain m d`. -/
  | cons {c m d : ℕ} (head : SandwichLayer c m) (tail : SandwichChain m d) : SandwichChain c d

namespace SandwichChain

/-- Number of hidden sandwich layers in a `SandwichChain`. -/
@[expose]
def depth : {c d : ℕ} → SandwichChain c d → ℕ
  | _, _, nil => 0
  | _, _, cons _ tail => tail.depth + 1

@[simp, grind =]
lemma depth_nil {d : ℕ} : (nil (d := d)).depth = 0 := rfl

@[simp, grind =]
lemma depth_cons {c m d : ℕ} (head : SandwichLayer c m) (tail : SandwichChain m d) :
    (cons head tail).depth = tail.depth + 1 := rfl

/-- List of hidden output widths produced by each `SandwichLayer` in a `SandwichChain`. -/
@[expose]
def hiddenDims : {c d : ℕ} → SandwichChain c d → List ℕ
  | _, _, nil => []
  | _, _, cons (m := m) _ tail => m :: tail.hiddenDims

@[simp, grind =]
lemma hiddenDims_nil {d : ℕ} : (nil (d := d)).hiddenDims = [] := rfl

@[simp, grind =]
lemma hiddenDims_cons {c m d : ℕ} (head : SandwichLayer c m) (tail : SandwichChain m d) :
    (cons head tail).hiddenDims = m :: tail.hiddenDims := rfl

@[simp, grind =]
lemma length_hiddenDims {c d : ℕ} (chain : SandwichChain c d) :
    chain.hiddenDims.length = chain.depth := by
  induction chain with
  | nil => rfl
  | cons _ tail ih => simp [ih]

/-- Total scalar parameter count summed across all layers of a `SandwichChain`. -/
@[expose]
def paramCount : {c d : ℕ} → SandwichChain c d → ℕ
  | _, _, nil => 0
  | _, _, cons head tail => head.paramCount + tail.paramCount

@[simp, grind =]
lemma paramCount_nil {d : ℕ} : (nil (d := d)).paramCount = 0 := rfl

@[simp, grind =]
lemma paramCount_cons {c m d : ℕ} (head : SandwichLayer c m) (tail : SandwichChain m d) :
    (cons head tail).paramCount = head.paramCount + tail.paramCount := rfl

/-- Forward evaluation of a `SandwichChain c d` with activation `σ : ℝ → ℝ`. -/
@[expose]
noncomputable def eval :
    {c d : ℕ} → SandwichChain c d → (ℝ → ℝ) → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin d)
  | _, _, nil, _, h => h
  | _, _, cons head tail, σ, h => tail.eval σ (head.eval σ h)

@[simp, grind =]
lemma eval_nil {d : ℕ} (σ : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    (nil (d := d)).eval σ h = h := rfl

@[simp, grind =]
lemma eval_cons {c m d : ℕ} (head : SandwichLayer c m) (tail : SandwichChain m d)
    (σ : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin c)) :
    (cons head tail).eval σ h = tail.eval σ (head.eval σ h) := rfl

/-- Every `SandwichChain` is 1-Lipschitz for any unit-slope-bounded activation `σ`. -/
theorem lipschitzWith_one {c d : ℕ} (chain : SandwichChain c d) {σ : ℝ → ℝ}
    (hσ : IsUnitSlopeBounded σ) : LipschitzWith 1 (chain.eval σ) := by
  induction chain with
  | nil => exact LipschitzWith.id
  | cons head tail ih =>
    simpa only [eval, Function.comp_def, mul_one] using ih.comp (head.lipschitzWith_one hσ)

/-- Specialization of `SandwichChain.lipschitzWith_one` to `NeuralNetwork.relu`. -/
theorem lipschitzWith_one_relu {c d : ℕ} (chain : SandwichChain c d) :
    LipschitzWith 1 (chain.eval NeuralNetwork.relu) :=
  chain.lipschitzWith_one isUnitSlopeBounded_relu

end SandwichChain

/-- A multi-layer Wang–Manchester (2023) $\gamma$-Lipschitz Cayley neural network mapping
`EuclideanSpace ℝ (Fin inDim)` to `EuclideanSpace ℝ (Fin outDim)` with certified global
Euclidean Lipschitz bound `lipBound ≥ 0`. -/
@[ext]
structure WangManchesterNet (inDim hiddenOutDim outDim : ℕ) where
  /-- Chain of 1-Lipschitz hidden sandwich layers. -/
  layers : SandwichChain inDim hiddenOutDim
  /-- Final half-sandwich readout layer. -/
  outLayer : HalfSandwichLayer hiddenOutDim outDim
  /-- Prescribed nonnegative global Lipschitz constant `γ ≥ 0`. -/
  lipBound : ℝ
  /-- Nonnegativity certificate `0 ≤ lipBound`. -/
  lipBound_nonneg : 0 ≤ lipBound

namespace WangManchesterNet

/-- Total layer count (number of hidden sandwich layers plus the half-sandwich readout layer). -/
@[expose]
def depth {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) : ℕ :=
  net.layers.depth + 1

@[simp, grind =]
lemma depth_eq {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) :
    net.depth = net.layers.depth + 1 := rfl

/-- List of hidden layer output dimensions of a `WangManchesterNet`. -/
@[expose]
def hiddenDims {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) : List ℕ :=
  net.layers.hiddenDims

@[simp, grind =]
lemma hiddenDims_eq {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) :
    net.hiddenDims = net.layers.hiddenDims := rfl

/-- Total scalar parameter count of a `WangManchesterNet`. -/
@[expose]
def paramCount {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) : ℕ :=
  net.layers.paramCount + net.outLayer.paramCount

@[simp, grind =]
lemma paramCount_eq {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) :
    net.paramCount = net.layers.paramCount + net.outLayer.paramCount := rfl

/-- Forward evaluation of a `WangManchesterNet` with activation `σ : ℝ → ℝ`: scales the input by
`√net.lipBound`, applies the hidden 1-Lipschitz sandwich chain `net.layers`, and applies the
half-sandwich readout `net.outLayer.eval net.lipBound`. -/
@[expose]
noncomputable def eval {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin inDim)) : EuclideanSpace ℝ (Fin outDim) :=
  net.outLayer.eval net.lipBound (net.layers.eval σ (Real.sqrt net.lipBound • x))

lemma eval_def {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin inDim)) :
    net.eval σ x =
      net.outLayer.eval net.lipBound (net.layers.eval σ (Real.sqrt net.lipBound • x)) := rfl

@[simp, grind =]
lemma eval_eq {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin inDim)) :
    net.eval σ x =
      net.outLayer.eval net.lipBound (net.layers.eval σ (Real.sqrt net.lipBound • x)) := rfl

/-- **Wang–Manchester Global $\gamma$-Lipschitz Theorem**: for every unit-slope-bounded
activation `σ`, `net.eval σ` satisfies `LipschitzWith ⟨net.lipBound, net.lipBound_nonneg⟩`. -/
theorem lipschitzWith {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) {σ : ℝ → ℝ}
    (hσ : IsUnitSlopeBounded σ) :
    LipschitzWith ⟨net.lipBound, net.lipBound_nonneg⟩ (net.eval σ) := by
  have hout : LipschitzWith (NNReal.mk (Real.sqrt net.lipBound) (Real.sqrt_nonneg net.lipBound))
      (net.outLayer.eval net.lipBound) :=
    net.outLayer.lipschitzWith_sqrt net.lipBound_nonneg
  have hmid := net.layers.lipschitzWith_one hσ
  have hin : LipschitzWith (NNReal.mk (Real.sqrt net.lipBound) (Real.sqrt_nonneg net.lipBound))
      (fun x : EuclideanSpace ℝ (Fin inDim) ↦ Real.sqrt net.lipBound • x) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    simp only [dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg net.lipBound), NNReal.coe_mk]
    exact le_rfl
  have hcomp : LipschitzWith (NNReal.mk (Real.sqrt net.lipBound) (Real.sqrt_nonneg net.lipBound) *
      1 * NNReal.mk (Real.sqrt net.lipBound) (Real.sqrt_nonneg net.lipBound))
      (net.eval σ) :=
    (hout.comp hmid).comp hin
  have hsq : NNReal.mk (Real.sqrt net.lipBound) (Real.sqrt_nonneg net.lipBound) * 1 *
      NNReal.mk (Real.sqrt net.lipBound) (Real.sqrt_nonneg net.lipBound) =
      NNReal.mk net.lipBound net.lipBound_nonneg := by
    ext
    simp [Real.mul_self_sqrt net.lipBound_nonneg]
  rwa [hsq] at hcomp

/-- Specialization of `WangManchesterNet.lipschitzWith` to `NeuralNetwork.relu`. -/
theorem lipschitzWith_relu {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) :
    LipschitzWith ⟨net.lipBound, net.lipBound_nonneg⟩ (net.eval NeuralNetwork.relu) :=
  net.lipschitzWith isUnitSlopeBounded_relu

/-- Continuity of `net.eval σ` for every unit-slope-bounded activation `σ`. -/
@[fun_prop]
theorem continuous_eval {inDim hiddenOutDim outDim : ℕ}
    (net : WangManchesterNet inDim hiddenOutDim outDim) {σ : ℝ → ℝ}
    (hσ : IsUnitSlopeBounded σ) : Continuous (net.eval σ) :=
  (net.lipschitzWith hσ).continuous

end WangManchesterNet

/-! ### Concrete Nontrivial Benchmark and Sharpness Counterexample -/

/-- Non-vacuity benchmark witness: there exists a 2-hidden-layer `(4, 8, 8, 3)`
Wang–Manchester network (`depth = 3`, `hiddenDims = [8, 8]`) with `paramCount = 292` that is
`5 / 2`-Lipschitz under `NeuralNetwork.relu`. -/
theorem exists_wangManchesterNet_benchmark :
    ∃ net : WangManchesterNet 4 8 3,
      net.depth = 3 ∧ net.hiddenDims = [8, 8] ∧ net.paramCount = 292 ∧
        LipschitzWith ⟨5 / 2, by norm_num⟩ (net.eval NeuralNetwork.relu) := by
  let L₁ : SandwichLayer 4 8 := ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩
  let L₂ : SandwichLayer 8 8 := ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩
  let H : HalfSandwichLayer 8 3 := ⟨1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
  let net : WangManchesterNet 4 8 3 :=
    ⟨SandwichChain.cons L₁ (SandwichChain.cons L₂ SandwichChain.nil), H, 5 / 2, by norm_num⟩
  refine ⟨net, rfl, rfl, by simp [net], net.lipschitzWith_relu⟩

/-- Sharpness counterexample: dropping `IsUnitSlopeBounded` violates the 1-Lipschitz bound;
specifically, for `σ(t) = 2 * t` there exist `L : SandwichLayer 1 1` and points `h₁, h₂` with
`‖h₁ - h₂‖ < ‖L.eval (fun t ↦ 2 * t) h₁ - L.eval (fun t ↦ 2 * t) h₂‖`. -/
theorem exists_sandwichLayer_not_lipschitzWith_one_of_two_mul :
    ∃ (L : SandwichLayer 1 1) (h₁ h₂ : EuclideanSpace ℝ (Fin 1)),
      ‖h₁ - h₂‖ < ‖L.eval (fun t ↦ 2 * t) h₁ - L.eval (fun t ↦ 2 * t) h₂‖ := by
  let L : SandwichLayer 1 1 := ⟨0, Matrix.of fun _ _ ↦ (2 : ℝ), fun _ ↦ 0, fun _ ↦ 0⟩
  let h₁ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (1 : ℝ))
  let h₂ : EuclideanSpace ℝ (Fin 1) := 0
  refine ⟨L, h₁, h₂, ?_⟩
  have hK : cayleyKernel L.X L.Y = Matrix.of fun _ _ ↦ (4 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Fin.zero_eta, Fin.isValue, cayleyKernel_apply, sub_self, zero_add, of_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
    norm_num [L, Function.swap]
  have hinv : (1 + cayleyKernel L.X L.Y)⁻¹ = Matrix.diagonal fun _ : Fin 1 ↦ (5 : ℝ)⁻¹ := by
    rw [hK, Matrix.inv_subsingleton]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.add_apply, one_apply_eq, of_apply, Ring.inverse_eq_inv', Fin.zero_eta,
      Fin.isValue, diagonal_apply_eq, _root_.inv_inj]
    norm_num
  have hM00 : cayleyTransformM L.X L.Y 0 0 = (-3 / 5 : ℝ) := by
    rw [cayleyTransformM_apply, hinv, hK]
    simp only [Fin.isValue, diagonal_mul, Matrix.sub_apply, one_apply_eq, of_apply]
    norm_num
  have hN00 : cayleyTransformN L.X L.Y 0 0 = (-4 / 5 : ℝ) := by
    rw [cayleyTransformN_apply, hinv]
    simp only [Fin.isValue, mul_diagonal, neg_mul]
    norm_num [L]
  have heval1 : L.eval (fun t ↦ 2 * t) h₁ 0 = (48 / 25 : ℝ) := by
    rw [SandwichLayer.eval_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, hM00, hN00]
    have hs : L.s 0 = 0 := rfl
    have hb : L.b 0 = 0 := rfl
    have hh1 : (h₁ : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
    rw [hs, hb, hh1, neg_zero, Real.exp_zero]
    calc
      √2 * (-3 / 5 * (1 * (2 * (√2 * 1 * (-4 / 5 * 1) + 0))))
        = (√2 * √2) * (24 / 25) := by ring
      _ = 2 * (24 / 25) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 48 / 25 := by norm_num
  have heval2 : L.eval (fun t ↦ 2 * t) h₂ 0 = 0 := by
    rw [SandwichLayer.eval_apply]
    have hh2 : (⇑h₂ : Fin 1 → ℝ) = 0 := rfl
    simp only [hh2, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, zero_add]
    have hvec0 : (fun j : Fin 1 ↦ Real.exp (L.s j) * (2 * L.b j)) = 0 := by
      ext j
      fin_cases j
      have hb : L.b 0 = 0 := rfl
      simp [hb]
    rw [hvec0, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
  have hnorm_in : ‖h₁ - h₂‖ = 1 := by
    have hsq : ‖h₁ - h₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [h₁, h₂]
    simpa using congrArg Real.sqrt hsq
  have hnorm_out : ‖L.eval (fun t ↦ 2 * t) h₁ - L.eval (fun t ↦ 2 * t) h₂‖ = 48 / 25 := by
    have hsq :
        ‖L.eval (fun t ↦ 2 * t) h₁ - L.eval (fun t ↦ 2 * t) h₂‖ ^ 2 = (48 / 25 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply]
      rw [heval1, heval2, sub_zero]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 48 / 25)] using congrArg Real.sqrt hsq
  rw [hnorm_in, hnorm_out]
  norm_num

end HalfSandwichAndNet

end NeuralNetwork
