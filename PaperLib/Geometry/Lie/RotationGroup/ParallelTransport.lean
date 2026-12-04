/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.RotationGroup.GeodesicDistance

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Singularity-Free Parallel Transport on $\mathrm{SO}(3)$

This module formalizes the closed-form parallel transport operator along length-minimizing
geodesics on $\mathrm{SO}(3)$ (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`), expressed both in the
singularity-free half-angle algebraic parameterization (`Matrix.so3HalfCos`,
`Matrix.so3HalfSineVec`, `Matrix.so3PTVec`, `Matrix.so3PTMat`, `Matrix.so3ParallelTransport`) and
in its equivalent Rodrigues rotation and Helgason Lie-group conjugation forms.

For a relative rotation $H = R_0^\top R_1 \in \mathrm{SO}(3)$ off the cut locus
($\mathrm{tr}(H) > -1$, equivalently geodesic distance $\theta = d(R_0, R_1) < \pi$),
$c \coloneqq \sqrt{(\mathrm{tr}(H) + 1)/4} = \cos(\theta/2) > 0$ and
$\mathbf{s} \coloneqq \frac{1}{4 c}\mathrm{skewAxialVec}(H - H^\top) = \sin(\theta/2)\mathbf{n}$
encode the half-angle unit quaternion $(c, \mathbf{s}) \in \mathrm{Sp}(1)$ smoothly around $H = I$
without dividing by $\sin\theta$ or $\theta$. The body-frame parallel transport of
$\mathbf{a} \in \mathbb{R}^3$ from $R_0$ to $R_1$ is
\[
  \mathrm{so3PTVec}(H, \mathbf{a})
  = \frac{\mathbf{s} \cdot \mathbf{a}}{1 + c}\,\mathbf{s}
    + \mathbf{a} \times \mathbf{s} + c\,\mathbf{a}
  = \left(1 - \cos\frac{\theta}{2}\right)(\mathbf{n} \cdot \mathbf{a})\mathbf{n}
    + \sin\frac{\theta}{2}(\mathbf{a} \times \mathbf{n}) + \cos\frac{\theta}{2}\mathbf{a},
\]
which acts as rotation by $-\theta/2$ about $\mathbf{n}$, preserves the bi-invariant Riemannian
inner product and norm, agrees with Helgason's Lie-group parallel transport
$R_1 \exp(-\frac{1}{2}\widehat{\mathbf{u}}) A_0 \exp(\frac{1}{2}\widehat{\mathbf{u}})$,
inverts under backward transport, and has zero covariant derivative along minimizing geodesics.

## Main declarations

* **Singularity-free half-angle parallel transport**:
  `Matrix.so3HalfCos`, `Matrix.so3HalfSineVec`, `Matrix.so3PTVec`, `Matrix.so3PTVecLinear`,
  `Matrix.so3PTMat`, `Matrix.so3ParallelTransport`.
* **Half-angle, Rodrigues, quaternion, and Helgason identities**:
  `Matrix.so3HalfCos_eq_cos_half`, `Matrix.so3HalfSineVec_eq_sin_half_smul`,
  `Matrix.so3HalfCos_sq_add_so3HalfSineVec_dotProduct`, `Quaternion.rotMatrix_so3HalfQuat`,
  `Matrix.so3PTVec_eq_rodrigues`, `Matrix.so3PTVec_eq_exp_neg_half_mulVec`,
  `Matrix.so3PTMat_eq_commutator_form`, `Matrix.so3PTMat_eq_exp_conj`,
  `Matrix.so3ParallelTransport_eq_exp_mul`.
* **Isometry, backward transport, and geodesic parallelism**:
  `Matrix.dotProduct_so3PTVec`, `Matrix.so3MetricInner_so3ParallelTransport`,
  `Matrix.so3MetricNorm_so3ParallelTransport`, `Matrix.so3ParallelTransport_backward`,
  `Matrix.hasDerivAt_so3ParallelTransport_geodesic`,
  `Matrix.isParallel_so3ParallelTransport_geodesic`.
* **Positive witnesses**:
  `Matrix.so3PTVec_quarterTurn_witness`, `Matrix.so3ParallelTransport_backward_witness`.
-/

@[expose] public section

open scoped Matrix

open PaperLib

namespace Matrix

/-! ### 1. Singularity-free definitions and algebraic API -/

section Definitions

/-- Half-angle cosine $\cos(d(I, H)/2) = \sqrt{(\mathrm{tr}(H) + 1)/4}$ for $H \in \mathrm{SO}(3)$,
free of division by $\theta$ or $\sin\theta$. -/
noncomputable def so3HalfCos (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt ((H.trace + 1) / 4)

/-- Definitional equality for `Matrix.so3HalfCos`. -/
theorem so3HalfCos_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    so3HalfCos H = Real.sqrt ((H.trace + 1) / 4) := rfl

/-- At the identity matrix, `Matrix.so3HalfCos 1 = 1`. -/
@[simp, grind =]
theorem so3HalfCos_one : so3HalfCos (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  rw [so3HalfCos_def, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Transposition preserves `Matrix.so3HalfCos`. -/
@[simp, grind =]
theorem so3HalfCos_transpose (H : Matrix (Fin 3) (Fin 3) ℝ) :
    so3HalfCos Hᵀ = so3HalfCos H := by
  simp only [so3HalfCos_def, Matrix.trace_transpose]

/-- `Matrix.so3HalfCos` is always nonnegative. -/
theorem so3HalfCos_nonneg (H : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ so3HalfCos H :=
  Real.sqrt_nonneg _

/-- `Matrix.so3HalfCos H > 0` if and only if `-1 < H.trace`. -/
theorem so3HalfCos_pos_iff_trace_gt_neg_one (H : Matrix (Fin 3) (Fin 3) ℝ) :
    0 < so3HalfCos H ↔ -1 < H.trace := by
  rw [so3HalfCos_def, Real.sqrt_pos]
  constructor <;> intro h <;> linarith

/-- Half-angle sine-axis vector
$\sin(\theta/2)\mathbf{n} = \frac{1}{4c}\mathrm{skewAxialVec}(H - H^\top)$
for a rotation matrix $H$ off the cut locus, vanishing smoothly at $H = I$. -/
noncomputable def so3HalfSineVec (H : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  (1 / (4 * so3HalfCos H)) • Dynamics.skewAxialVec (H - Hᵀ)

/-- Definitional equality for `Matrix.so3HalfSineVec`. -/
theorem so3HalfSineVec_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    so3HalfSineVec H = (1 / (4 * so3HalfCos H)) • Dynamics.skewAxialVec (H - Hᵀ) := rfl

/-- At the identity matrix, `Matrix.so3HalfSineVec 1 = 0`. -/
@[simp, grind =]
theorem so3HalfSineVec_one : so3HalfSineVec (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  simp [so3HalfSineVec_def, Dynamics.skewAxialVec_zero_matrix]

/-- Transposition negates `Matrix.so3HalfSineVec`. -/
@[simp, grind =]
theorem so3HalfSineVec_transpose (H : Matrix (Fin 3) (Fin 3) ℝ) :
    so3HalfSineVec Hᵀ = -so3HalfSineVec H := by
  rw [so3HalfSineVec_def, so3HalfSineVec_def, so3HalfCos_transpose, Matrix.transpose_transpose,
    ← neg_sub H Hᵀ, Dynamics.skewAxialVec_neg, smul_neg]

/-- Singularity-free body-frame parallel transport of $\mathbf{a} \in \mathbb{R}^3$ across
relative rotation $H = R_0^\top R_1$:
\[
  \mathrm{so3PTVec}(H, \mathbf{a})
  = \frac{\mathbf{s} \cdot \mathbf{a}}{1 + c}\,\mathbf{s}
    + (\mathbf{a} \times \mathbf{s}) + c\,\mathbf{a},
\]
with $c = \mathrm{so3HalfCos}(H)$ and $\mathbf{s} = \mathrm{so3HalfSineVec}(H)$. -/
noncomputable def so3PTVec (H : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((so3HalfSineVec H ⬝ᵥ a) / (1 + so3HalfCos H)) • so3HalfSineVec H +
    (a ⨯₃ so3HalfSineVec H) + so3HalfCos H • a

/-- Definitional equality for `Matrix.so3PTVec`. -/
theorem so3PTVec_def (H : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) :
    so3PTVec H a =
      ((so3HalfSineVec H ⬝ᵥ a) / (1 + so3HalfCos H)) • so3HalfSineVec H +
        (a ⨯₃ so3HalfSineVec H) + so3HalfCos H • a := rfl

/-- At $H = 1$, `Matrix.so3PTVec` is the identity on $\mathbb{R}^3$. -/
@[simp, grind =]
theorem so3PTVec_one (a : Fin 3 → ℝ) :
    so3PTVec (1 : Matrix (Fin 3) (Fin 3) ℝ) a = a := by
  simp [so3PTVec_def]

/-- `Matrix.so3PTVec H` maps `0` to `0`. -/
@[simp, grind =]
theorem so3PTVec_zero (H : Matrix (Fin 3) (Fin 3) ℝ) : so3PTVec H 0 = 0 := by
  simp [so3PTVec_def]

/-- Additivity of `Matrix.so3PTVec H` in the transported vector. -/
theorem so3PTVec_add (H : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    so3PTVec H (a + b) = so3PTVec H a + so3PTVec H b := by
  simp only [so3PTVec_def, dotProduct_add, add_div, add_smul, map_add, LinearMap.add_apply,
    smul_add]
  abel

/-- Negation equivariance of `Matrix.so3PTVec H`. -/
theorem so3PTVec_neg (H : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) :
    so3PTVec H (-a) = -so3PTVec H a := by
  simp only [so3PTVec_def, dotProduct_neg, neg_div, neg_smul, map_neg, LinearMap.neg_apply,
    smul_neg]
  abel

/-- Subtraction linearity of `Matrix.so3PTVec H`. -/
theorem so3PTVec_sub (H : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    so3PTVec H (a - b) = so3PTVec H a - so3PTVec H b := by
  rw [sub_eq_add_neg, so3PTVec_add, so3PTVec_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `Matrix.so3PTVec H`. -/
theorem so3PTVec_smul (H : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (a : Fin 3 → ℝ) :
    so3PTVec H (r • a) = r • so3PTVec H a := by
  simp only [so3PTVec_def, dotProduct_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_add,
    smul_smul, mul_div_assoc]
  rw [mul_comm (so3HalfCos H) r]

/-- Linear-map wrapper for `Matrix.so3PTVec H`. -/
noncomputable def so3PTVecLinear (H : Matrix (Fin 3) (Fin 3) ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := so3PTVec H
  map_add' := so3PTVec_add H
  map_smul' := so3PTVec_smul H

@[simp]
theorem so3PTVecLinear_apply (H : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) :
    so3PTVecLinear H a = so3PTVec H a := rfl

/-- Lie-algebra ($\mathfrak{so}(3)$) parallel transport across $H = R_0^\top R_1$. -/
noncomputable def so3PTMat (H A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ (so3PTVec H (Dynamics.skewAxialVec A))

/-- Definitional equality for `Matrix.so3PTMat`. -/
theorem so3PTMat_def (H A : Matrix (Fin 3) (Fin 3) ℝ) :
    so3PTMat H A = TauCeti.crossProductMatrix ℝ (so3PTVec H (Dynamics.skewAxialVec A)) := rfl

/-- Evaluating `Matrix.so3PTMat` on a hat matrix `crossProductMatrix ℝ a`. -/
@[simp]
theorem so3PTMat_crossProductMatrix (H : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) :
    so3PTMat H (TauCeti.crossProductMatrix ℝ a) =
      TauCeti.crossProductMatrix ℝ (so3PTVec H a) := by
  rw [so3PTMat_def, Dynamics.skewAxialVec_crossProductMatrix]

/-- `Matrix.so3PTMat H A` is always skew-symmetric, hence belongs to `so (Fin 3) ℝ`. -/
theorem so3PTMat_mem_so (H A : Matrix (Fin 3) (Fin 3) ℝ) :
    so3PTMat H A ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [so3PTMat_def, LieAlgebra.Orthogonal.mem_so]
  exact TauCeti.transpose_crossProductMatrix _

/-- Transpose of `Matrix.so3PTMat H A` is its negation. -/
theorem transpose_so3PTMat (H A : Matrix (Fin 3) (Fin 3) ℝ) :
    (so3PTMat H A)ᵀ = -so3PTMat H A :=
  (LieAlgebra.Orthogonal.mem_so _ _ _).mp (so3PTMat_mem_so H A)

/-- At $H = 1$, `Matrix.so3PTMat 1 A = A` for every skew-symmetric matrix `A`. -/
@[simp, grind =]
theorem so3PTMat_one_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    so3PTMat 1 A = A := by
  rw [so3PTMat_def, so3PTVec_one, ← Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA]

/-- Parallel transport of $V_0 \in T_{R_0}\mathrm{SO}(3)$ along the minimizing geodesic from
$R_0$ to $R_1$: `so3ParallelTransport R₀ R₁ V₀ = R₁ * so3PTMat (R₀ᵀ * R₁) (R₀ᵀ * V₀)`. -/
noncomputable def so3ParallelTransport (R₀ R₁ V₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  R₁ * so3PTMat (R₀ᵀ * R₁) (R₀ᵀ * V₀)

/-- Definitional equality for `Matrix.so3ParallelTransport`. -/
theorem so3ParallelTransport_def (R₀ R₁ V₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    so3ParallelTransport R₀ R₁ V₀ = R₁ * so3PTMat (R₀ᵀ * R₁) (R₀ᵀ * V₀) := rfl

/-- Parallel transport along a constant geodesic fixes every tangent vector in
$T_R\mathrm{SO}(3)$. -/
theorem so3ParallelTransport_self {R V : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hV : V ∈ so3TangentSubmodule R) :
    so3ParallelTransport R R V = V := by
  have hRtR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1
  have hRRt : R * Rᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1
  have hskew : (Rᵀ * V)ᵀ = -(Rᵀ * V) :=
    (LieAlgebra.Orthogonal.mem_so _ _ _).mp
      ((mem_so3TangentSubmodule_iff_transpose_mul_mem hR.1).mp hV)
  rw [so3ParallelTransport_def, hRtR, so3PTMat_one_of_transpose_eq_neg hskew, ← Matrix.mul_assoc,
    hRRt, Matrix.one_mul]

/-- `Matrix.so3ParallelTransport R₀ R₁ V₀` always lies in `Matrix.so3TangentSubmodule R₁`. -/
theorem so3ParallelTransport_mem_so3TangentSubmodule (R₀ R₁ V₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    so3ParallelTransport R₀ R₁ V₀ ∈ so3TangentSubmodule R₁ :=
  mul_mem_so3TangentSubmodule R₁ (so3PTMat_mem_so _ _)

end Definitions

/-! ### 2. Half-angle, Rodrigues, quaternion, and Helgason identities -/

section Identities

private lemma mem_specialOrthogonalGroup_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    Rᵀ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', Matrix.transpose_transpose,
    Matrix.det_transpose]
  exact ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1, (mem_specialOrthogonalGroup_iff.mp hR).2⟩

private lemma skewAxialVec_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Dynamics.skewAxialVec (c • A) = c • Dynamics.skewAxialVec A := by
  ext i
  fin_cases i <;> simp [Dynamics.skewAxialVec_def]

private lemma so3HalfCos_eq_cos_half_of_axisAngle {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    so3HalfCos (NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ v)) = Real.cos (θ / 2) := by
  have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [so3HalfCos_def, trace_exp_smul_crossProductMatrix hv θ]
  have hid : (1 + 2 * Real.cos θ + 1) / 4 = Real.cos (θ / 2) ^ 2 := by
    rw [Real.cos_sq, mul_div_cancel₀ _ two_ne_zero]; ring
  rw [hid, Real.sqrt_sq hcos_nn]

/-- For every `H ∈ SO(3)`, `Matrix.so3HalfCos H = Real.cos (Matrix.rotDist 1 H / 2)`. -/
theorem so3HalfCos_eq_cos_half {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    so3HalfCos H = Real.cos (rotDist 1 H / 2) := by
  have hcos_nn : 0 ≤ Real.cos (rotDist 1 H / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [rotDist_nonneg 1 H, Real.pi_pos],
      by linarith [rotDist_le_pi 1 H]⟩
  rw [so3HalfCos_def]
  have htr : H.trace = 1 + 2 * Real.cos (rotDist 1 H) := by
    simpa [Matrix.one_mul, Matrix.transpose_one] using
      trace_transpose_mul_of_mem_specialOrthogonalGroup (one_mem _) hH
  rw [htr]
  have hid : (1 + 2 * Real.cos (rotDist 1 H) + 1) / 4 = Real.cos (rotDist 1 H / 2) ^ 2 := by
    rw [Real.cos_sq, mul_div_cancel₀ _ two_ne_zero]; ring
  rw [hid, Real.sqrt_sq hcos_nn]

/-- Upper bound `Matrix.so3HalfCos H ≤ 1` for `H ∈ SO(3)`. -/
theorem so3HalfCos_le_one {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) : so3HalfCos H ≤ 1 := by
  rw [so3HalfCos_eq_cos_half hH]; exact Real.cos_le_one _

/-- For `R₀, R₁ ∈ SO(3)`, `Matrix.so3HalfCos (R₀ᵀ * R₁) = Real.cos (Matrix.rotDist R₀ R₁ / 2)`. -/
theorem so3HalfCos_eq_cos_half_mul_left {R₀ R₁ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hR₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    so3HalfCos (R₀ᵀ * R₁) = Real.cos (rotDist R₀ R₁ / 2) := by
  have hmem := Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose hR₀) hR₁
  have hdist : rotDist 1 (R₀ᵀ * R₁) = rotDist R₀ R₁ := by
    have h := rotDist_mul_left hR₀.1 (1 : Matrix (Fin 3) (Fin 3) ℝ) (R₀ᵀ * R₁)
    have hRRt : R₀ * R₀ᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR₀.1
    rw [Matrix.mul_one, ← Matrix.mul_assoc, hRRt, Matrix.one_mul] at h
    exact h.symm
  rw [so3HalfCos_eq_cos_half hmem, hdist]

/-- Off the cut locus (`rotDist 1 H < π`), `0 < Matrix.so3HalfCos H`. -/
theorem so3HalfCos_pos_of_rotDist_lt_pi {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) (hd : rotDist 1 H < Real.pi) :
    0 < so3HalfCos H := by
  rw [so3HalfCos_eq_cos_half hH]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [rotDist_nonneg 1 H, Real.pi_pos], by linarith⟩

/-- Explicit half-angle formula for `Matrix.so3HalfSineVec` on an axis–angle exponential
with `0 ≤ θ < π`. -/
theorem so3HalfSineVec_exp_smul {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi) :
    so3HalfSineVec (NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ v)) =
      Real.sin (θ / 2) • v := by
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [so3HalfSineVec_def, so3HalfCos_eq_cos_half_of_axisAngle hv h0 hpi.le,
    exp_smul_crossProductMatrix_sub_transpose hv θ, skewAxialVec_smul,
    Dynamics.skewAxialVec_crossProductMatrix, smul_smul]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul, add_halves] using Real.sin_two_mul (θ / 2)
  rw [hsin]
  congr 1
  field_simp [hcos_pos.ne']
  ring

/-- For `H ∈ SO(3)` represented as `exp (θ • crossProductMatrix ℝ n)` with `n ⬝ᵥ n = 1` and
`0 ≤ θ < π`, `Matrix.so3HalfSineVec H = Real.sin (θ / 2) • n`. -/
theorem so3HalfSineVec_eq_sin_half_smul {H : Matrix (Fin 3) (Fin 3) ℝ} {θ : ℝ} {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (h0 : 0 ≤ θ) (hpi : θ < Real.pi)
    (heq : H = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)) :
    so3HalfSineVec H = Real.sin (θ / 2) • n := by
  rw [heq]; exact so3HalfSineVec_exp_smul hn h0 hpi

/-- Relation between `Matrix.so3HalfSineVec H` and `Matrix.so3LogVec H` off the identity and cut
locus. -/
theorem so3HalfSineVec_eq_sin_half_smul_so3LogVec {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < H.trace) (hne : H ≠ 1) :
    so3HalfSineVec H = (Real.sin (rotDist 1 H / 2) / rotDist 1 H) • so3LogVec H := by
  have hd_pos : 0 < rotDist 1 H := by
    refine lt_of_le_of_ne (rotDist_nonneg 1 H) fun h0 ↦
      hne ((rotDist_eq_zero_iff (one_mem _) hH).mp h0.symm).symm
  have hd_lt : rotDist 1 H < Real.pi := by
    rw [rotDist_def, Matrix.transpose_one, Matrix.one_mul]
    have hlt : -1 < (H.trace - 1) / 2 := by linarith
    exact Real.arccos_lt_pi.mpr hlt
  have hcos_pos : 0 < Real.cos (rotDist 1 H / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_half_pos : 0 < Real.sin (rotDist 1 H / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsin_eq : Real.sin (rotDist 1 H) =
      2 * Real.sin (rotDist 1 H / 2) * Real.cos (rotDist 1 H / 2) := by
    simpa [two_mul, add_halves] using Real.sin_two_mul (rotDist 1 H / 2)
  have hsin_pos : 0 < Real.sin (rotDist 1 H) := Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt
  rw [so3HalfSineVec_def, so3HalfCos_eq_cos_half hH, so3LogVec_of_ne_one hne]
  have harc : Real.arccos ((H.trace - 1) / 2) = rotDist 1 H := by
    simp [rotDist_def]
  rw [harc, smul_smul, hsin_eq]
  congr 1
  field_simp [hd_pos.ne', hcos_pos.ne', hsin_pos.ne', hsin_half_pos.ne']
  norm_num

private lemma exists_axisAngle_lt_pi_of_trace_gt_neg_one {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < H.trace) :
    ∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, ∃ v : Fin 3 → ℝ,
      v ⬝ᵥ v = 1 ∧ H = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ v) := by
  obtain ⟨θ, hθ_mem, v, hv, heq⟩ := exists_axisAngle_eq_of_mem_specialOrthogonalGroup hH
  have hne : θ ≠ Real.pi := by
    intro hpi; subst hpi
    have htr' := trace_exp_smul_crossProductMatrix hv Real.pi
    rw [← heq, Real.cos_pi] at htr'; linarith
  exact ⟨θ, ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hne⟩, v, hv, heq⟩

/-- Half-angle unit-sphere identity: `so3HalfCos H ^ 2 + so3HalfSineVec H ⬝ᵥ so3HalfSineVec H = 1`
for every `H ∈ SO(3)` with `-1 < H.trace`. -/
theorem so3HalfCos_sq_add_so3HalfSineVec_dotProduct {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < H.trace) :
    so3HalfCos H ^ 2 + so3HalfSineVec H ⬝ᵥ so3HalfSineVec H = 1 := by
  obtain ⟨θ, hθ, v, hv, heq⟩ := exists_axisAngle_lt_pi_of_trace_gt_neg_one hH htr
  rw [heq, so3HalfCos_eq_cos_half_of_axisAngle hv hθ.1 hθ.2.le,
    so3HalfSineVec_exp_smul hv hθ.1 hθ.2, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, hv, mul_one, ← sq, add_comm]
  exact Real.sin_sq_add_cos_sq (θ / 2)

/-- Unconditional half-angle unit-ball bound `so3HalfSineVec H ⬝ᵥ so3HalfSineVec H ≤ 1` for
every `H ∈ SO(3)` (equality at `0` when `H.trace = -1`). -/
theorem so3HalfSineVec_dotProduct_self_le_one {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    so3HalfSineVec H ⬝ᵥ so3HalfSineVec H ≤ 1 := by
  rcases eq_or_lt_of_le (neg_one_le_trace_of_mem_specialOrthogonalGroup hH) with htr | htr
  · have hc0 : so3HalfCos H = 0 := by rw [so3HalfCos_def, ← htr]; norm_num
    simp [so3HalfSineVec_def, hc0]
  · have hid := so3HalfCos_sq_add_so3HalfSineVec_dotProduct hH htr
    nlinarith [sq_nonneg (so3HalfCos H)]

end Identities

end Matrix

namespace Quaternion

/-- Quaternion lift of the singularity-free half-angle invariants: for `H ∈ SO(3)` with
`-1 < H.trace`, the unit quaternion `(so3HalfCos H, so3HalfSineVec H)` satisfies `normSq = 1` and
`rotMatrix q = H`. -/
theorem rotMatrix_so3HalfQuat {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < H.trace) :
    let q : Quaternion ℝ := ⟨Matrix.so3HalfCos H, Matrix.so3HalfSineVec H 0,
      Matrix.so3HalfSineVec H 1, Matrix.so3HalfSineVec H 2⟩
    Quaternion.normSq q = 1 ∧ rotMatrix q = H := by
  intro q
  have hnorm : Quaternion.normSq q = 1 := by
    have hs := Matrix.so3HalfCos_sq_add_so3HalfSineVec_dotProduct hH htr
    simp only [dotProduct, Fin.sum_univ_three] at hs
    rw [Quaternion.normSq_def']
    dsimp [q]
    linear_combination hs
  refine ⟨hnorm, ?_⟩
  have hax : ∃ θ ∈ Set.Ico (0 : ℝ) Real.pi, ∃ v : Fin 3 → ℝ,
      v ⬝ᵥ v = 1 ∧ H = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ v) := by
    obtain ⟨θ, hθ_mem, v, hv, heq⟩ := Matrix.exists_axisAngle_eq_of_mem_specialOrthogonalGroup hH
    have hne : θ ≠ Real.pi := by
      intro hpi; subst hpi
      have htr' := Matrix.trace_exp_smul_crossProductMatrix hv Real.pi
      rw [← heq, Real.cos_pi] at htr'; linarith
    exact ⟨θ, ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hne⟩, v, hv, heq⟩
  obtain ⟨θ, hθ, v, hv, heq⟩ := hax
  have hcos : Matrix.so3HalfCos H = Real.cos (θ / 2) := by
    rw [heq, Matrix.so3HalfCos_def, Matrix.trace_exp_smul_crossProductMatrix hv θ]
    have hid : (1 + 2 * Real.cos θ + 1) / 4 = Real.cos (θ / 2) ^ 2 := by
      rw [Real.cos_sq, mul_div_cancel₀ _ two_ne_zero]; ring
    rw [hid, Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2]⟩)]
  have hsin : Matrix.so3HalfSineVec H = Real.sin (θ / 2) • v :=
    Matrix.so3HalfSineVec_eq_sin_half_smul hv hθ.1 hθ.2 heq
  have hq : q = Quaternion.axisAngle θ v := by
    ext <;> simp [q, hcos, hsin, Quaternion.axisAngle_def] <;> ring
  rw [hq, ← Matrix.exp_smul_crossProductMatrix_eq_rotMatrix hv θ, ← heq]

end Quaternion

namespace Matrix

section RodriguesAndHelgason

/-- Exact equality between `Matrix.so3PTVec` and the Rodrigues parallel-transport formula
(`B-12-geom`): for `H = exp (θ • crossProductMatrix ℝ n)` with `n ⬝ᵥ n = 1` and `0 ≤ θ < π`,
\[
  \mathrm{so3PTVec}(H, \mathbf{a})
  = \left(1 - \cos\frac{\theta}{2}\right)(\mathbf{n} \cdot \mathbf{a})\mathbf{n}
    + \sin\frac{\theta}{2}(\mathbf{a} \times \mathbf{n}) + \cos\frac{\theta}{2}\mathbf{a}.
\] -/
theorem so3PTVec_eq_rodrigues {H : Matrix (Fin 3) (Fin 3) ℝ} {θ : ℝ} {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (h0 : 0 ≤ θ) (hpi : θ < Real.pi)
    (heq : H = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)) (a : Fin 3 → ℝ) :
    so3PTVec H a =
      ((1 - Real.cos (θ / 2)) * (n ⬝ᵥ a)) • n +
        Real.sin (θ / 2) • (a ⨯₃ n) + Real.cos (θ / 2) • a := by
  have hc : so3HalfCos H = Real.cos (θ / 2) := by
    rw [heq]; exact so3HalfCos_eq_cos_half_of_axisAngle hn h0 hpi.le
  have hs : so3HalfSineVec H = Real.sin (θ / 2) • n :=
    so3HalfSineVec_eq_sin_half_smul hn h0 hpi heq
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hden : 1 + Real.cos (θ / 2) ≠ 0 := by linarith
  have hcoeff : Real.sin (θ / 2) * (n ⬝ᵥ a) / (1 + Real.cos (θ / 2)) * Real.sin (θ / 2) =
      (1 - Real.cos (θ / 2)) * (n ⬝ᵥ a) := by
    have hsq : Real.sin (θ / 2) ^ 2 = (1 - Real.cos (θ / 2)) * (1 + Real.cos (θ / 2)) := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    field_simp [hden]
    linear_combination (n ⬝ᵥ a) * hsq
  have hcross_smul : a ⨯₃ (Real.sin (θ / 2) • n) = Real.sin (θ / 2) • (a ⨯₃ n) :=
    map_smul (crossProduct a) (Real.sin (θ / 2)) n
  rw [so3PTVec_def, hc, hs, smul_dotProduct, smul_eq_mul, smul_smul, hcoeff, hcross_smul]

/-- Geometric realization of `Matrix.so3PTVec` as rotation by `-\theta/2` about `n`:
`so3PTVec H a = NormedSpace.exp ((-θ / 2) • crossProductMatrix ℝ n) *ᵥ a`. -/
theorem so3PTVec_eq_exp_neg_half_mulVec {H : Matrix (Fin 3) (Fin 3) ℝ} {θ : ℝ} {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (h0 : 0 ≤ θ) (hpi : θ < Real.pi)
    (heq : H = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)) (a : Fin 3 → ℝ) :
    so3PTVec H a = NormedSpace.exp ((-θ / 2) • TauCeti.crossProductMatrix ℝ n) *ᵥ a := by
  rw [so3PTVec_eq_rodrigues hn h0 hpi heq a, exp_smul_crossProductMatrix_mulVec hn (-θ / 2) a,
    show -θ / 2 = -(θ / 2) by ring, Real.cos_neg, Real.sin_neg, ← cross_anticomm a n, smul_neg,
    neg_smul, neg_neg]
  abel

/-- `Matrix.so3PTVec` fixes the geodesic axis `n`. -/
theorem so3PTVec_exp_smul_self {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi) :
    so3PTVec (NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ v)) v = v := by
  rw [so3PTVec_eq_rodrigues hv h0 hpi rfl v, hv, mul_one, cross_self, smul_zero, add_zero,
    ← add_smul, sub_add_cancel, one_smul]

/-- `Matrix.so3PTVec H` preserves the Euclidean dot product off the cut locus (`-1 < H.trace`). -/
theorem dotProduct_so3PTVec {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < H.trace) (a b : Fin 3 → ℝ) :
    so3PTVec H a ⬝ᵥ so3PTVec H b = a ⬝ᵥ b := by
  obtain ⟨θ, hθ, v, hv, heq⟩ := exists_axisAngle_lt_pi_of_trace_gt_neg_one hH htr
  rw [so3PTVec_eq_exp_neg_half_mulVec hv hθ.1 hθ.2 heq a,
    so3PTVec_eq_exp_neg_half_mulVec hv hθ.1 hθ.2 heq b]
  exact (mem_orthogonalGroup_iff_dotProduct_mulVec.mp
    (exp_smul_crossProductMatrix_mem_specialOrthogonalGroup (-θ / 2) v).1) a b

/-- `Matrix.so3PTVec H` preserves the Euclidean squared norm `a ⬝ᵥ a` off the cut locus. -/
theorem dotProduct_self_so3PTVec {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < H.trace) (a : Fin 3 → ℝ) :
    so3PTVec H a ⬝ᵥ so3PTVec H a = a ⬝ᵥ a :=
  dotProduct_so3PTVec hH htr a a

/-- `Matrix.so3PTVec Hᵀ` is the two-sided inverse of `Matrix.so3PTVec H` off the cut locus. -/
theorem so3PTVec_transpose_so3PTVec {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < H.trace) (a : Fin 3 → ℝ) :
    so3PTVec Hᵀ (so3PTVec H a) = a := by
  obtain ⟨θ, hθ, v, hv, heq⟩ := exists_axisAngle_lt_pi_of_trace_gt_neg_one hH htr
  have hnv : (-v) ⬝ᵥ (-v) = 1 := by simpa [neg_dotProduct, dotProduct_neg] using hv
  have hH_orth : Hᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ (-v)) := by
    have hcomm : Commute (-(θ • TauCeti.crossProductMatrix ℝ v))
        (θ • TauCeti.crossProductMatrix ℝ v) := Commute.neg_left rfl
    have hprod : NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ (-v)) *
        NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ v) = 1 := by
      rw [map_neg, smul_neg, ← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel,
        NormedSpace.exp_zero]
    have hmul := congrArg (· * Hᵀ) hprod
    rw [← heq, Matrix.mul_assoc, (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hH.1, Matrix.mul_one,
      Matrix.one_mul] at hmul
    exact hmul.symm
  have hcomm2 : Commute (-((-θ / 2) • TauCeti.crossProductMatrix ℝ v))
      ((-θ / 2) • TauCeti.crossProductMatrix ℝ v) := Commute.neg_left rfl
  rw [so3PTVec_eq_exp_neg_half_mulVec hnv hθ.1 hθ.2 hH_orth,
    so3PTVec_eq_exp_neg_half_mulVec hv hθ.1 hθ.2 heq a, Matrix.mulVec_mulVec,
    map_neg, smul_neg, ← Matrix.exp_add_of_commute _ _ hcomm2, neg_add_cancel,
    NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Lie-algebra commutator form (`B-12-mod`) of `Matrix.so3PTMat`:
for `H = exp (θ • crossProductMatrix ℝ n)` with `n ⬝ᵥ n = 1`, `0 ≤ θ < π`, and `Aᵀ = -A`,
\[
  \mathrm{so3PTMat}(H, A)
  = (1 - \cos(\theta/2))(\mathbf{n} \cdot \check{A})\widehat{\mathbf{n}}
    + \sin(\theta/2)(A\widehat{\mathbf{n}} - \widehat{\mathbf{n}} A)
    + \cos(\theta/2) A.
\] -/
theorem so3PTMat_eq_commutator_form {H A : Matrix (Fin 3) (Fin 3) ℝ} {θ : ℝ} {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (h0 : 0 ≤ θ) (hpi : θ < Real.pi)
    (heq : H = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)) (hA : Aᵀ = -A) :
    so3PTMat H A =
      ((1 - Real.cos (θ / 2)) * (n ⬝ᵥ Dynamics.skewAxialVec A)) •
          TauCeti.crossProductMatrix ℝ n +
        Real.sin (θ / 2) •
          (A * TauCeti.crossProductMatrix ℝ n - TauCeti.crossProductMatrix ℝ n * A) +
        Real.cos (θ / 2) • A := by
  have hA_eq := Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA
  have hcomm : A * TauCeti.crossProductMatrix ℝ n - TauCeti.crossProductMatrix ℝ n * A =
      TauCeti.crossProductMatrix ℝ (Dynamics.skewAxialVec A ⨯₃ n) := by
    conv_lhs => rw [hA_eq]
    exact (TauCeti.crossProductMatrix_cross (Dynamics.skewAxialVec A) n).symm
  rw [so3PTMat_def, so3PTVec_eq_rodrigues hn h0 hpi heq (Dynamics.skewAxialVec A),
    map_add, map_add, map_smul, map_smul, map_smul, ← hcomm, ← hA_eq]

/-- Helgason conjugation formula (`eqn:He-1`) for `Matrix.so3PTMat`:
for `H = exp (θ • crossProductMatrix ℝ n)` with `n ⬝ᵥ n = 1`, `0 ≤ θ < π`, and `Aᵀ = -A`,
`so3PTMat H A = exp ((-θ/2) • n^) * A * exp ((θ/2) • n^)`. -/
theorem so3PTMat_eq_exp_conj {H A : Matrix (Fin 3) (Fin 3) ℝ} {θ : ℝ} {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (h0 : 0 ≤ θ) (hpi : θ < Real.pi)
    (heq : H = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)) (hA : Aᵀ = -A) :
    so3PTMat H A =
      NormedSpace.exp ((-θ / 2) • TauCeti.crossProductMatrix ℝ n) * A *
        NormedSpace.exp ((θ / 2) • TauCeti.crossProductMatrix ℝ n) := by
  set U := TauCeti.crossProductMatrix ℝ n
  set Q := NormedSpace.exp ((-θ / 2) • U)
  have hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    exp_smul_crossProductMatrix_mem_specialOrthogonalGroup (-θ / 2) n
  have hcomm : Commute ((-θ / 2) • U) ((θ / 2) • U) :=
    ((Commute.refl U).smul_left (-θ / 2)).smul_right (θ / 2)
  have hQt : Qᵀ = NormedSpace.exp ((θ / 2) • U) := by
    have hmul : Q * NormedSpace.exp ((θ / 2) • U) = 1 := by
      dsimp [Q]
      rw [← Matrix.exp_add_of_commute _ _ hcomm]
      have h0' : (-θ / 2 + θ / 2 : ℝ) = 0 := by ring
      rw [← add_smul, h0', zero_smul, NormedSpace.exp_zero]
    calc
      Qᵀ = Qᵀ * 1 := (Matrix.mul_one Qᵀ).symm
      _ = Qᵀ * (Q * NormedSpace.exp ((θ / 2) • U)) := by rw [hmul]
      _ = (Qᵀ * Q) * NormedSpace.exp ((θ / 2) • U) := by simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp ((θ / 2) • U) := by
          rw [(mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ.1, Matrix.one_mul]
  rw [so3PTMat_def, so3PTVec_eq_exp_neg_half_mulVec hn h0 hpi heq (Dynamics.skewAxialVec A),
    ← specialOrthogonalGroup_conj_crossProductMatrix hQ,
    ← Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA, hQt]

/-- Helgason geodesic translation formula for `Matrix.so3ParallelTransport`:
for `R₀ ∈ SO(3)`, `n ⬝ᵥ n = 1`, `0 ≤ θ < π`, `R₁ = R₀ * exp (θ • n^)`, and `V₀ = R₀ * A₀`
with `A₀ᵀ = -A₀`,
\[
  \mathrm{so3ParallelTransport}(R_0, R_1, V_0)
  = R_0 \exp\!\left(\frac{\theta}{2}\widehat{\mathbf{n}}\right) A_0
    \exp\!\left(\frac{\theta}{2}\widehat{\mathbf{n}}\right).
\] -/
theorem so3ParallelTransport_eq_exp_mul {R₀ A₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hA₀ : A₀ᵀ = -A₀)
    {θ : ℝ} {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (h0 : 0 ≤ θ) (hpi : θ < Real.pi) :
    let R₁ := R₀ * NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)
    so3ParallelTransport R₀ R₁ (R₀ * A₀) =
      R₀ * NormedSpace.exp ((θ / 2) • TauCeti.crossProductMatrix ℝ n) * A₀ *
        NormedSpace.exp ((θ / 2) • TauCeti.crossProductMatrix ℝ n) := by
  intro R₁
  set U := TauCeti.crossProductMatrix ℝ n
  have hRtR : R₀ᵀ * R₀ = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR₀.1
  have hH : R₀ᵀ * R₁ = NormedSpace.exp (θ • U) := by
    dsimp [R₁]; rw [← Matrix.mul_assoc, hRtR, Matrix.one_mul]
  have hV : R₀ᵀ * (R₀ * A₀) = A₀ := by rw [← Matrix.mul_assoc, hRtR, Matrix.one_mul]
  have hcomm : Commute (θ • U) ((-θ / 2) • U) :=
    ((Commute.refl U).smul_left θ).smul_right (-θ / 2)
  have hsplit : NormedSpace.exp (θ • U) * NormedSpace.exp ((-θ / 2) • U) =
      NormedSpace.exp ((θ / 2) • U) := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    congr 2; ring
  rw [so3ParallelTransport_def, hH, hV, so3PTMat_eq_exp_conj hn h0 hpi rfl hA₀]
  dsimp [R₁]
  calc
    R₀ * NormedSpace.exp (θ • U) *
        (NormedSpace.exp ((-θ / 2) • U) * A₀ * NormedSpace.exp ((θ / 2) • U))
        = R₀ * (NormedSpace.exp (θ • U) * NormedSpace.exp ((-θ / 2) • U)) * A₀ *
            NormedSpace.exp ((θ / 2) • U) := by simp only [Matrix.mul_assoc]
    _ = R₀ * NormedSpace.exp ((θ / 2) • U) * A₀ * NormedSpace.exp ((θ / 2) • U) := by
        rw [hsplit]

end RodriguesAndHelgason

/-! ### 3. Isometry, backward transport, and covariant-derivative parallelism -/

section IsometryAndParallelism

/-- `Matrix.so3PTMat H` preserves `Matrix.so3MetricInner` on skew-symmetric matrices off the cut
locus (`-1 < H.trace`). -/
theorem so3MetricInner_so3PTMat {H A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) (htr : -1 < H.trace)
    (hA₁ : A₁ᵀ = -A₁) (hA₂ : A₂ᵀ = -A₂) :
    so3MetricInner (so3PTMat H A₁) (so3PTMat H A₂) = so3MetricInner A₁ A₂ := by
  rw [so3PTMat_def, so3PTMat_def, so3MetricInner_crossProductMatrix,
    dotProduct_so3PTVec hH htr]
  conv_rhs =>
    rw [Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA₁,
      Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA₂,
      so3MetricInner_crossProductMatrix]

/-- `Matrix.so3ParallelTransport R₀ R₁` preserves the Riemannian inner product on tangent vectors
when `R₀, R₁ ∈ SO(3)` and `-1 < (R₀ᵀ * R₁).trace`. -/
theorem so3MetricInner_so3ParallelTransport {R₀ R₁ V₁ V₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hR₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (htr : -1 < (R₀ᵀ * R₁).trace)
    (hV₁ : V₁ ∈ so3TangentSubmodule R₀) (hV₂ : V₂ ∈ so3TangentSubmodule R₀) :
    so3MetricInner (so3ParallelTransport R₀ R₁ V₁) (so3ParallelTransport R₀ R₁ V₂) =
      so3MetricInner V₁ V₂ := by
  have hH : R₀ᵀ * R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose hR₀) hR₁
  have hA₁ : (R₀ᵀ * V₁)ᵀ = -(R₀ᵀ * V₁) :=
    (LieAlgebra.Orthogonal.mem_so _ _ _).mp
      ((mem_so3TangentSubmodule_iff_transpose_mul_mem hR₀.1).mp hV₁)
  have hA₂ : (R₀ᵀ * V₂)ᵀ = -(R₀ᵀ * V₂) :=
    (LieAlgebra.Orthogonal.mem_so _ _ _).mp
      ((mem_so3TangentSubmodule_iff_transpose_mul_mem hR₀.1).mp hV₂)
  rw [so3ParallelTransport_def, so3ParallelTransport_def,
    so3MetricInner_mul_left_of_mem_orthogonalGroup hR₁.1,
    so3MetricInner_so3PTMat hH htr hA₁ hA₂,
    so3MetricInner_mul_left_of_mem_orthogonalGroup
      (mem_specialOrthogonalGroup_transpose hR₀).1]

/-- `Matrix.so3ParallelTransport R₀ R₁` preserves `Matrix.so3MetricNorm`. -/
theorem so3MetricNorm_so3ParallelTransport {R₀ R₁ V₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hR₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (htr : -1 < (R₀ᵀ * R₁).trace) (hV₀ : V₀ ∈ so3TangentSubmodule R₀) :
    so3MetricNorm (so3ParallelTransport R₀ R₁ V₀) = so3MetricNorm V₀ := by
  rw [so3MetricNorm_def, so3MetricNorm_def,
    so3MetricInner_so3ParallelTransport hR₀ hR₁ htr hV₀ hV₀]

/-- Backward parallel transport from `R₁` back to `R₀` inverts forward parallel transport
from `R₀` to `R₁` whenever `-1 < (R₀ᵀ * R₁).trace`. -/
theorem so3ParallelTransport_backward {R₀ R₁ V₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hR₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (htr : -1 < (R₀ᵀ * R₁).trace) (hV₀ : V₀ ∈ so3TangentSubmodule R₀) :
    so3ParallelTransport R₁ R₀ (so3ParallelTransport R₀ R₁ V₀) = V₀ := by
  have hH : R₀ᵀ * R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose hR₀) hR₁
  have hRtR₁ : R₁ᵀ * R₁ = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR₁.1
  have hRRt₀ : R₀ * R₀ᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR₀.1
  have hA₀ : (R₀ᵀ * V₀)ᵀ = -(R₀ᵀ * V₀) :=
    (LieAlgebra.Orthogonal.mem_so _ _ _).mp
      ((mem_so3TangentSubmodule_iff_transpose_mul_mem hR₀.1).mp hV₀)
  have hH_t : R₁ᵀ * R₀ = (R₀ᵀ * R₁)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [so3ParallelTransport_def, so3ParallelTransport_def, hH_t]
  have hmid : R₁ᵀ * (R₁ * so3PTMat (R₀ᵀ * R₁) (R₀ᵀ * V₀)) = so3PTMat (R₀ᵀ * R₁) (R₀ᵀ * V₀) := by
    rw [← Matrix.mul_assoc, hRtR₁, Matrix.one_mul]
  rw [hmid, so3PTMat_def, so3PTMat_def, Dynamics.skewAxialVec_crossProductMatrix,
    so3PTVec_transpose_so3PTVec hH htr,
    ← Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA₀,
    ← Matrix.mul_assoc, hRRt₀, Matrix.one_mul]

section GeodesicDerivative

open scoped Matrix.Norms.Frobenius

/-- Derivative of the Helgason parallel-translated curve
`W(t) = R₀ * exp ((t/2) • u^) * A₀ * exp ((t/2) • u^)` along `γ(t) = R₀ * exp (t • u^)`. -/
theorem hasDerivAt_so3ParallelTransport_geodesic (R₀ A₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 3 → ℝ) (t : ℝ) :
    let U := TauCeti.crossProductMatrix ℝ u
    let W : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
      R₀ * NormedSpace.exp ((s / 2) • U) * A₀ * NormedSpace.exp ((s / 2) • U)
    HasDerivAt W
      ((1 / 2 : ℝ) • (R₀ * NormedSpace.exp ((t / 2) • U) * Matrix.anticommutator U A₀ *
        NormedSpace.exp ((t / 2) • U))) t := by
  intro U W
  have hE : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s / 2) • U))
      ((1 / 2 : ℝ) • (NormedSpace.exp ((t / 2) • U) * U)) t := by
    have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t :=
      (hasDerivAt_id t).div_const 2
    exact (hasDerivAt_exp_smul_const U (t / 2)).scomp t hhalf
  have hL : HasDerivAt (fun s : ℝ ↦ R₀ * NormedSpace.exp ((s / 2) • U) * A₀)
      (R₀ * ((1 / 2 : ℝ) • (NormedSpace.exp ((t / 2) • U) * U)) * A₀) t :=
    ((hasDerivAt_const t R₀).fun_mul hE |>.congr_deriv (by simp)).mul_const A₀
  refine (hL.mul hE).congr_deriv ?_
  have hcomm : NormedSpace.exp ((t / 2) • U) * U = U * NormedSpace.exp ((t / 2) • U) :=
    ((Commute.refl U).smul_left (t / 2)).exp_left
  rw [anticommutator_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [← hcomm]
  simp only [← Matrix.mul_assoc]
  module

/-- **Zero covariant derivative along minimizing geodesics**: along
$\gamma(t) = R_0 \exp(t\widehat{\mathbf{u}})$ ($|t|\|\mathbf{u}\| < \pi$), the parallel translate
$W(t) = \mathrm{so3ParallelTransport}(R_0, \gamma(t), R_0 A_0)$ has derivative satisfying
$\gamma(t)^\top W'(t) \in \mathrm{Sym}_3(\mathbb{R})$, so its tangential projection onto
$T_{\gamma(t)}\mathrm{SO}(3)$ vanishes identically. -/
theorem isParallel_so3ParallelTransport_geodesic {R₀ A₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hA₀ : A₀ᵀ = -A₀)
    {u : Fin 3 → ℝ} {t : ℝ} (ht : |t| * √(u ⬝ᵥ u) < Real.pi) :
    let U := TauCeti.crossProductMatrix ℝ u
    let γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ R₀ * NormedSpace.exp (s • U)
    let W : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ so3ParallelTransport R₀ (γ s) (R₀ * A₀)
    ((γ t)ᵀ * deriv W t).IsSymm := by
  intro U γ W
  have hRtR : R₀ᵀ * R₀ = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR₀.1
  let W_exp : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    R₀ * NormedSpace.exp ((s / 2) • U) * A₀ * NormedSpace.exp ((s / 2) • U)
  have hev : W =ᶠ[nhds t] W_exp := by
    have hnbhd : {s : ℝ | |s| * √(u ⬝ᵥ u) < Real.pi} ∈ nhds t :=
      (isOpen_lt (continuous_abs.mul continuous_const) continuous_const).mem_nhds ht
    refine Filter.mem_of_superset hnbhd fun s hs ↦ ?_
    dsimp [W, W_exp, γ]
    by_cases hu0 : u = 0
    · subst hu0
      simp only [U, map_zero, smul_zero, NormedSpace.exp_zero, Matrix.mul_one,
        so3ParallelTransport_def, hRtR, Matrix.one_mul, ← Matrix.mul_assoc,
        so3PTMat_one_of_transpose_eq_neg hA₀]
    · have hdot_nn : 0 ≤ u ⬝ᵥ u := by
        rw [dotProduct, Fin.sum_univ_three]; simp only [← sq]; positivity
      have hupos : 0 < √(u ⬝ᵥ u) := Real.sqrt_pos.mpr
        (lt_of_le_of_ne hdot_nn fun h ↦ hu0 (dotProduct_self_eq_zero.mp h.symm))
      set θu := √(u ⬝ᵥ u)
      set v := θu⁻¹ • u
      have hv : v ⬝ᵥ v = 1 := by
        dsimp [v]; rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hsq : θu * θu = u ⬝ᵥ u := Real.mul_self_sqrt hdot_nn
        rw [← hsq]; field_simp [hupos.ne']
      have hU_eq : U = θu • TauCeti.crossProductMatrix ℝ v := by
        dsimp [U, v]; rw [← map_smul, smul_inv_smul₀ hupos.ne']
      rcases le_or_gt 0 s with hs0 | hs_neg
      · have hsθ : s * θu < Real.pi := by simpa [abs_of_nonneg hs0] using hs
        have heq := so3ParallelTransport_eq_exp_mul hR₀ hA₀ hv (mul_nonneg hs0 hupos.le) hsθ
        have hU_pos : s • U = (s * θu) • TauCeti.crossProductMatrix ℝ v := by
          rw [hU_eq, smul_smul]
        have hU_half : (s / 2) • U = ((s * θu) / 2) • TauCeti.crossProductMatrix ℝ v := by
          rw [hU_eq, smul_smul]; congr 1; ring
        simpa [hU_pos, hU_half] using heq
      · have hnv : (-v) ⬝ᵥ (-v) = 1 := by simpa [neg_dotProduct, dotProduct_neg] using hv
        have hsθ : (-s) * θu < Real.pi := by simpa [abs_of_neg hs_neg] using hs
        have hU_neg : s • U = ((-s) * θu) • TauCeti.crossProductMatrix ℝ (-v) := by
          rw [hU_eq, smul_smul, map_neg, smul_neg, ← neg_smul]; congr 1; ring
        have hU_half : (s / 2) • U = (((-s) * θu) / 2) • TauCeti.crossProductMatrix ℝ (-v) := by
          rw [hU_eq, smul_smul, map_neg, smul_neg, ← neg_smul]; congr 1; ring
        have heq := so3ParallelTransport_eq_exp_mul hR₀ hA₀ hnv
          (mul_nonneg (neg_nonneg.mpr hs_neg.le) hupos.le) hsθ
        simpa [hU_neg, hU_half] using heq
  have hderiv : deriv W t = (1 / 2 : ℝ) •
      (R₀ * NormedSpace.exp ((t / 2) • U) * Matrix.anticommutator U A₀ *
        NormedSpace.exp ((t / 2) • U)) :=
    ((hasDerivAt_so3ParallelTransport_geodesic R₀ A₀ u t).congr_of_eventuallyEq hev).deriv
  rw [hderiv]
  set E_pos := NormedSpace.exp ((t / 2) • U)
  set E_neg := NormedSpace.exp ((-t / 2) • U)
  have hU_skew : Uᵀ = -U := TauCeti.transpose_crossProductMatrix u
  have hS_symm : (Matrix.anticommutator U A₀).IsSymm :=
    isSymm_anticommutator_of_transpose_eq_neg hU_skew hA₀
  have hcomm_neg : Commute ((-t / 2) • U) ((-t / 2) • U) := Commute.refl _
  have hcomm_pn : Commute ((-t / 2) • U) ((t / 2) • U) :=
    ((Commute.refl U).smul_left (-t / 2)).smul_right (t / 2)
  have hE_neg : (NormedSpace.exp (t • U))ᵀ = E_neg * E_neg := by
    rw [← Matrix.exp_transpose, transpose_smul, hU_skew, smul_neg, ← neg_smul,
      show (-t) • U = (-t / 2) • U + (-t / 2) • U by rw [← add_smul]; ring_nf,
      Matrix.exp_add_of_commute _ _ hcomm_neg]
  have hE_inv : E_neg * E_pos = 1 := by
    dsimp [E_neg, E_pos]
    rw [← Matrix.exp_add_of_commute _ _ hcomm_pn, ← add_smul,
      show -t / 2 + t / 2 = 0 by ring, zero_smul, NormedSpace.exp_zero]
  have hEt : E_posᵀ = E_neg := by
    dsimp [E_pos, E_neg]
    rw [← Matrix.exp_transpose, transpose_smul, hU_skew, smul_neg, ← neg_smul,
      show -(t / 2) = -t / 2 by ring]
  have hEt2 : E_negᵀ = E_pos := by rw [← hEt, Matrix.transpose_transpose]
  have hprod : (γ t)ᵀ * ((1 / 2 : ℝ) • (R₀ * E_pos * Matrix.anticommutator U A₀ * E_pos)) =
      (1 / 2 : ℝ) • (E_neg * Matrix.anticommutator U A₀ * E_pos) := by
    dsimp [γ]
    rw [Matrix.transpose_mul, hE_neg, Matrix.mul_smul]
    congr 1
    calc
      E_neg * E_neg * R₀ᵀ * (R₀ * E_pos * Matrix.anticommutator U A₀ * E_pos)
          = E_neg * E_neg * (R₀ᵀ * R₀) * E_pos * Matrix.anticommutator U A₀ * E_pos := by
            simp only [Matrix.mul_assoc]
      _ = E_neg * (E_neg * E_pos) * Matrix.anticommutator U A₀ * E_pos := by
            rw [hRtR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = E_neg * Matrix.anticommutator U A₀ * E_pos := by rw [hE_inv, Matrix.mul_one]
  rw [hprod, IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.eq,
    hEt, hEt2, Matrix.mul_assoc]

end GeodesicDerivative

end IsometryAndParallelism

/-! ### 4. Positive witnesses -/

section Witnesses

/-- Quarter-turn parallel transport witness: along $H = \exp((\pi/2) E_3)$, `so3PTVec H e₁`
rotates $e_1$ by $-\pi/4$ about $e_3$ to $(\cos(\pi/4), -\sin(\pi/4), 0)$, preserving norm. -/
theorem so3PTVec_quarterTurn_witness :
    let e₁ : Fin 3 → ℝ := Pi.single 0 1
    let e₃ : Fin 3 → ℝ := Pi.single 2 1
    let H : Matrix (Fin 3) (Fin 3) ℝ :=
      NormedSpace.exp ((Real.pi / 2) • TauCeti.crossProductMatrix ℝ e₃)
    so3PTVec H e₁ = ![Real.cos (Real.pi / 4), -Real.sin (Real.pi / 4), 0] ∧
      so3PTVec H e₁ ⬝ᵥ so3PTVec H e₁ = 1 ∧
      so3PTVec H e₃ = e₃ := by
  intro e₁ e₃ H
  have he₃ : e₃ ⬝ᵥ e₃ = 1 := by simp [e₃]
  have he₁e₃ : e₃ ⬝ᵥ e₁ = 0 := by simp [e₁, e₃]
  have hpi2_nn : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hpi2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hvec := so3PTVec_eq_rodrigues he₃ hpi2_nn hpi2_lt rfl e₁
  have hpi4 : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hcross13 : e₁ ⨯₃ e₃ = ![0, -1, 0] := by
    ext i; fin_cases i <;> simp [e₁, e₃]
  have hres : so3PTVec H e₁ = ![Real.cos (Real.pi / 4), -Real.sin (Real.pi / 4), 0] := by
    rw [hvec, he₁e₃, mul_zero, zero_smul, zero_add, hpi4, hcross13]
    ext i; fin_cases i <;> simp [e₁]
  have hdot : so3PTVec H e₁ ⬝ᵥ so3PTVec H e₁ = 1 := by
    rw [hres, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, ← sq]
    have hadd : Real.cos (Real.pi / 4) ^ 2 + (-Real.sin (Real.pi / 4)) ^ 2 + 0 ^ 2 = 1 := by
      rw [neg_sq, zero_pow two_ne_zero, add_zero, add_comm]
      exact Real.sin_sq_add_cos_sq (Real.pi / 4)
    exact hadd
  exact ⟨hres, hdot, so3PTVec_exp_smul_self he₃ hpi2_nn hpi2_lt⟩

/-- Backward transport round-trip witness between distinct non-antipodal rotations. -/
theorem so3ParallelTransport_backward_witness :
    let e₁ : Fin 3 → ℝ := Pi.single 0 1
    let e₃ : Fin 3 → ℝ := Pi.single 2 1
    let R₀ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let R₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      NormedSpace.exp ((Real.pi / 2) • TauCeti.crossProductMatrix ℝ e₃)
    let V₀ : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ e₁
    so3ParallelTransport R₁ R₀ (so3ParallelTransport R₀ R₁ V₀) = V₀ ∧
      so3MetricNorm (so3ParallelTransport R₀ R₁ V₀) = 1 := by
  intro e₁ e₃ R₀ R₁ V₀
  have hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ := one_mem _
  have he₃ : e₃ ⬝ᵥ e₃ = 1 := by simp [e₃]
  have hR₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    exp_smul_crossProductMatrix_mem_specialOrthogonalGroup (Real.pi / 2) e₃
  have htr : -1 < (R₀ᵀ * R₁).trace := by
    rw [show R₀ᵀ = 1 by simp [R₀], Matrix.one_mul, trace_exp_smul_crossProductMatrix he₃,
      Real.cos_pi_div_two]
    norm_num
  have hV₀ : V₀ ∈ so3TangentSubmodule R₀ := by
    have hso : V₀ ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
      (LieAlgebra.Orthogonal.mem_so _ _ _).mpr (TauCeti.transpose_crossProductMatrix e₁)
    simpa [R₀] using mul_mem_so3TangentSubmodule 1 hso
  refine ⟨so3ParallelTransport_backward hR₀ hR₁ htr hV₀, ?_⟩
  rw [so3MetricNorm_so3ParallelTransport hR₀ hR₁ htr hV₀, so3MetricNorm_crossProductMatrix]
  simp [e₁]

end Witnesses

end Matrix
