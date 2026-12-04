/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Electromagnetism.DipoleKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Isotropic Rank-2 Tensor Kernels and Orthogonal Equivariance on $\mathbb{R}^3$

This module develops three-dimensional $SO(3)$- and $O(3)$-equivariant rank-2 tensor fields
$F : \mathbb{R}^3 \to \mathbb{R}^{3 \times 3}$, the canonical radial-normal / tangential
projector decomposition of $O(3)$-equivariant tensor kernels, an explicit $SO(3)$-equivariant
skew-symmetric sharpness counterexample, and half-space domains and radial moments, proved under
standard Lean axioms.

## Main declarations

* `Electromagnetism.stdBasisVec`: the $i$-th standard basis vector in `EuclideanSpace ℝ (Fin 3)`.
* `Electromagnetism.IsSO3Equivariant`, `Electromagnetism.IsO3Equivariant`,
  `Electromagnetism.isO3Equivariant_iff_isSO3Equivariant_and_even`,
  `Electromagnetism.isO3Equivariant_of_isSO3Equivariant_of_isSymm`: rotational and full
  orthogonal equivariance for rank-2 tensor fields on $\mathbb{R}^3$, showing that $O(3)$
  equivariance is equivalent to $SO(3)$ equivariance together with centrosymmetry
  $F(-x) = F(x)$, and follows from $SO(3)$ equivariance plus matrix symmetry.
* `Electromagnetism.normalProjMatrix`, `Electromagnetism.tangentProjMatrix`,
  `Electromagnetism.isotropicRankTwoTensor`,
  `Electromagnetism.isO3Equivariant_isotropicRankTwoTensor`: the rank-1 normal projector
  $\hat{x} \otimes \hat{x}$, complementary rank-2 tangential projector
  $I_3 - \hat{x} \otimes \hat{x}$, and canonical isotropic rank-2 tensor field
  $a(\|x\|) I_3 + (b(\|x\|) - a(\|x\|)) \hat{x} \otimes \hat{x}$, together with projector
  algebra, trace identities, and a bridge to `Electromagnetism.dipoleKernel`.
* `Electromagnetism.exists_radial_eq_of_isO3Equivariant`,
  `Electromagnetism.isotropicRankTwoTensor_inj_on_pos`: complete representation theorem for
  $O(3)$-equivariant rank-2 tensor fields and uniqueness of the radial profiles $(a, b)$ on
  $(0, \infty)$.
* `Electromagnetism.crossProductMatrix`, `Electromagnetism.isSO3Equivariant_crossProductMatrix`,
  `Electromagnetism.not_isO3Equivariant_crossProductMatrix`,
  `Electromagnetism.not_exists_radial_eq_crossProductTensor`: the skew-symmetric cross-product
  tensor $[x]_\times$, proving that $SO(3)$ equivariance without centrosymmetry or symmetry
  admits nonzero skew-symmetric fields outside the isotropic radial class.
* `Electromagnetism.halfSpacePos`, `Electromagnetism.radialMoment`: open half-spaces
  $\{x \mid \langle x, n \rangle > 0\}$ and 3D radial moments $M_k(f)$ used in
  `PaperLib.Analysis.Electromagnetism.HalfSpaceIntegrals`.
-/

public section

noncomputable section

namespace Electromagnetism

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### Standard Basis and Orthogonal Equivariance on $\mathbb{R}^3$ -/

section Equivariance

/-- The $i$-th standard basis vector in `EuclideanSpace ℝ (Fin 3)`. -/
def stdBasisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

/-- Definitional unfolding of `Electromagnetism.stdBasisVec`. -/
theorem stdBasisVec_def (i : Fin 3) : stdBasisVec i = EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Coordinate evaluation of `Electromagnetism.stdBasisVec`. -/
@[simp, grind =] theorem stdBasisVec_apply (i j : Fin 3) :
    stdBasisVec i j = if j = i then 1 else 0 := by simp [stdBasisVec, PiLp.single_apply]

/-- Every standard basis vector in `EuclideanSpace ℝ (Fin 3)` has unit norm. -/
@[simp] theorem norm_stdBasisVec (i : Fin 3) : ‖stdBasisVec i‖ = 1 := by simp [stdBasisVec]

/-- Every standard basis vector in `EuclideanSpace ℝ (Fin 3)` is nonzero. -/
@[simp] theorem stdBasisVec_ne_zero (i : Fin 3) : stdBasisVec i ≠ 0 := by
  intro h; have hn := congrArg norm h; simp at hn

/-- Left inner product with `Electromagnetism.stdBasisVec`. -/
@[simp] theorem inner_stdBasisVec_left (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪stdBasisVec i, x⟫_ℝ = x i := by simp [stdBasisVec, EuclideanSpace.inner_single_left]

/-- Right inner product with `Electromagnetism.stdBasisVec`. -/
@[simp] theorem inner_stdBasisVec_right (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ⟪x, stdBasisVec i⟫_ℝ = x i := by simp [stdBasisVec, EuclideanSpace.inner_single_right]

/-- A rank-2 tensor field $F : \mathbb{R}^3 \to \mathbb{R}^{3 \times 3}$ is $SO(3)$-equivariant
if $F(Q x) = Q F(x) Q^T$ for every $Q \in SO(3)$ and $x \in \mathbb{R}^3$. -/
def IsSO3Equivariant (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)),
    F ((EuclideanSpace.equiv (Fin 3) ℝ).symm
        ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) =
      (Q : Matrix (Fin 3) (Fin 3) ℝ) * F x * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ

/-- Definitional unfolding of `Electromagnetism.IsSO3Equivariant`. -/
theorem isSO3Equivariant_def (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    IsSO3Equivariant F ↔
      ∀ (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        F ((EuclideanSpace.equiv (Fin 3) ℝ).symm
            ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) =
          (Q : Matrix (Fin 3) (Fin 3) ℝ) * F x * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rfl

/-- Membership characterization of `Electromagnetism.IsSO3Equivariant`. -/
theorem isSO3Equivariant_iff (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    IsSO3Equivariant F ↔
      ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : EuclideanSpace ℝ (Fin 3),
        F ((EuclideanSpace.equiv (Fin 3) ℝ).symm (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) =
          Q * F x * Qᵀ := by
  exact Subtype.forall

/-- A rank-2 tensor field $F : \mathbb{R}^3 \to \mathbb{R}^{3 \times 3}$ is $O(3)$-equivariant
if $F(Q x) = Q F(x) Q^T$ for every $Q \in O(3)$ and $x \in \mathbb{R}^3$. -/
def IsO3Equivariant (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)),
    F ((EuclideanSpace.equiv (Fin 3) ℝ).symm
        ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) =
      (Q : Matrix (Fin 3) (Fin 3) ℝ) * F x * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ

/-- Definitional unfolding of `Electromagnetism.IsO3Equivariant`. -/
theorem isO3Equivariant_def (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    IsO3Equivariant F ↔
      ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        F ((EuclideanSpace.equiv (Fin 3) ℝ).symm
            ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) =
          (Q : Matrix (Fin 3) (Fin 3) ℝ) * F x * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rfl

/-- Membership characterization of `Electromagnetism.IsO3Equivariant`. -/
theorem isO3Equivariant_iff (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    IsO3Equivariant F ↔
      ∀ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ x : EuclideanSpace ℝ (Fin 3),
        F ((EuclideanSpace.equiv (Fin 3) ℝ).symm (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) =
          Q * F x * Qᵀ := by
  exact Subtype.forall

/-- Every $O(3)$-equivariant tensor field is $SO(3)$-equivariant. -/
theorem IsO3Equivariant.isSO3Equivariant
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsO3Equivariant F) : IsSO3Equivariant F := by
  exact fun Q x ↦ hF ⟨Q.1, Q.2.1⟩ x

private lemma mul_transpose_of_mem_orthogonalGroup
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    Q * Qᵀ = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff] at hQ; exact hQ

private lemma transpose_mul_of_mem_orthogonalGroup
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    Qᵀ * Q = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ; exact hQ

private lemma norm_equiv_symm_mulVec_of_mem_orthogonalGroup
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)‖ = ‖x‖ := by
  have hQtQ := transpose_mul_of_mem_orthogonalGroup hQ
  have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm
      (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    have hassoc : (EuclideanSpace.equiv (Fin 3) ℝ x ᵥ* Qᵀ) ᵥ* Q =
        EuclideanSpace.equiv (Fin 3) ℝ x ᵥ* (Qᵀ * Q) := by
      ext j; simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [show ∑ i : Fin 3, ((EuclideanSpace.equiv (Fin 3) ℝ).symm
        (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) i ^ 2 =
        ((Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x) ⬝ᵥ
          (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) by simp [dotProduct, sq],
      Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hassoc, hQtQ, Matrix.vecMul_one]
    simp [dotProduct, sq]
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm
    (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)), norm_nonneg x]

private lemma diagonal_mem_orthogonalGroup {d : Fin 3 → ℝ} (hd : ∀ i, d i * d i = 1) :
    Matrix.diagonal d ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [hd]
  · simp [hij]

/-- Transitivity of $SO(3)$ on unit vectors in $\mathbb{R}^3$: for every unit vector
$u \in \mathbb{R}^3$, there exists $Q \in SO(3)$ with $Q e_2 = u$. -/
theorem exists_so3_mulVec_stdBasisVec_two {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∃ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          EuclideanSpace.equiv (Fin 3) ℝ (stdBasisVec 2)) = u := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (⟨stdBasisVec 2, mem_sphere_zero_iff_norm.mpr (norm_stdBasisVec 2)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  obtain ⟨A, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective g
  have hAu : (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ((A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        EuclideanSpace.equiv (Fin 3) ℝ (stdBasisVec 2)) = u := by
    have h0 : WithLp.toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (stdBasisVec 2).ofLp) = u := by
      simpa [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, PiLp.continuousLinearEquiv_apply]
        using congrArg Subtype.val hg
    exact h0
  have hAAt := mul_transpose_of_mem_orthogonalGroup A.2
  have hdet_sq : (A : Matrix (Fin 3) (Fin 3) ℝ).det * (A : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    calc (A : Matrix (Fin 3) (Fin 3) ℝ).det * (A : Matrix (Fin 3) (Fin 3) ℝ).det
        = (A : Matrix (Fin 3) (Fin 3) ℝ).det * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.det := by
            rw [Matrix.det_transpose]
      _ = ((A : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).det :=
            (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hAAt, Matrix.det_one]
  rcases mul_self_eq_one_iff.mp hdet_sq with hdet | hdet
  · exact ⟨⟨A.1, A.2, hdet⟩, hAu⟩
  · let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
    have hD_orth : D ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      diagonal_mem_orthogonalGroup fun i ↦ by fin_cases i <;> norm_num
    have hDe₂ : D *ᵥ EuclideanSpace.equiv (Fin 3) ℝ (stdBasisVec 2) =
        EuclideanSpace.equiv (Fin 3) ℝ (stdBasisVec 2) := by
      ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct]
    refine ⟨⟨A.1 * D, ?_⟩, by rw [← Matrix.mulVec_mulVec, hDe₂, hAu]⟩
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨Submonoid.mul_mem _ A.2 hD_orth, ?_⟩
    rw [Matrix.det_mul, hdet, Matrix.det_diagonal]; norm_num [Fin.prod_univ_three]

private lemma exists_so3_mulVec_norm_smul_stdBasisVec_two
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∃ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          EuclideanSpace.equiv (Fin 3) ℝ (‖x‖ • stdBasisVec 2)) = x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨Q, hQ⟩ := exists_so3_mulVec_stdBasisVec_two (u := ‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne'])
  exact ⟨Q, by
    rw [show (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          EuclideanSpace.equiv (Fin 3) ℝ (‖x‖ • stdBasisVec 2)) =
        ‖x‖ • ((EuclideanSpace.equiv (Fin 3) ℝ).symm
          ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            EuclideanSpace.equiv (Fin 3) ℝ (stdBasisVec 2))) from by
      ext i; simp [Matrix.mulVec_smul], hQ, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]⟩

private lemma diagonal_of_isSO3Equivariant_stdBasisVec_two
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : IsSO3Equivariant F) (r : ℝ) :
    let A := F (r • stdBasisVec 2)
    A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 1 1 = A 0 0 ∧ -A 1 0 = A 0 1 := by
  intro A; let y : EuclideanSpace ℝ (Fin 3) := r • stdBasisVec 2
  let RzPi : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]
  have hRzPi : RzPi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨diagonal_mem_orthogonalGroup fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Matrix.det_diagonal]; norm_num [Fin.prod_univ_three]
  have h1 := hSO ⟨RzPi, hRzPi⟩ y
  rw [show (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (RzPi *ᵥ EuclideanSpace.equiv (Fin 3) ℝ y) = y from by
    ext i; fin_cases i <;> simp [y, RzPi, Matrix.mulVec, dotProduct]] at h1
  have hkill : ∀ a b : Fin 3, (![-1, -1, 1] : Fin 3 → ℝ) a * (![-1, -1, 1] : Fin 3 → ℝ) b = -1 →
      A a b = 0 := fun a b hab ↦ by
    have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M a b) h1
    dsimp only [y] at e; simp [RzPi, Matrix.mul_apply, Fin.sum_univ_three] at e
    fin_cases a <;> fin_cases b <;> simp at hab e ⊢ <;> linarith
  let RzHalf : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hRzHalf : RzHalf ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, by simp [RzHalf, Matrix.det_fin_three]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [RzHalf, Matrix.mul_apply, Fin.sum_univ_three]
  let g : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨RzHalf, hRzHalf⟩
  have h2 := hSO g y
  rw [show (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ y) = y from by
    ext i; fin_cases i <;> simp [g, y, RzHalf, dotProduct]] at h2
  refine ⟨hkill 0 2 (by norm_num), hkill 1 2 (by norm_num),
    hkill 2 0 (by norm_num), hkill 2 1 (by norm_num), ?_, ?_⟩
  · have h11_rhs : ((g : Matrix (Fin 3) (Fin 3) ℝ) * F y *
        (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) 1 1 = F y 0 0 := by
      simp [g, RzHalf, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    exact (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) h2).trans h11_rhs
  · have h01_rhs : ((g : Matrix (Fin 3) (Fin 3) ℝ) * F y *
        (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) 0 1 = -F y 1 0 := by
      simp [g, RzHalf, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    exact ((congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h2).trans h01_rhs).symm

/-- $O(3)$-equivariance of a rank-2 tensor field is equivalent to $SO(3)$-equivariance together
with centrosymmetry $F(-x) = F(x)$. -/
theorem isO3Equivariant_iff_isSO3Equivariant_and_even
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    IsO3Equivariant F ↔ IsSO3Equivariant F ∧ ∀ x, F (-x) = F x := by
  constructor
  · intro hO; refine ⟨hO.isSO3Equivariant, fun x ↦ ?_⟩
    let J : Matrix (Fin 3) (Fin 3) ℝ := -(1 : Matrix (Fin 3) (Fin 3) ℝ)
    have h := hO ⟨J, by rw [Matrix.mem_orthogonalGroup_iff]; simp [J]⟩ x
    rw [show (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (J *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x) = -x from by ext i; simp [J, Matrix.neg_mulVec]]
      at h
    simpa [J] using h
  · rintro ⟨hSO, heven⟩ Q x
    have hQQt := mul_transpose_of_mem_orthogonalGroup Q.2
    have hdet_sq :
        (Q : Matrix (Fin 3) (Fin 3) ℝ).det * (Q : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
      calc (Q : Matrix (Fin 3) (Fin 3) ℝ).det * (Q : Matrix (Fin 3) (Fin 3) ℝ).det
          = (Q : Matrix (Fin 3) (Fin 3) ℝ).det * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.det := by
              rw [Matrix.det_transpose]
        _ = ((Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).det :=
              (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hQQt, Matrix.det_one]
    rcases mul_self_eq_one_iff.mp hdet_sq with hdet | hdet
    · exact hSO ⟨Q.1, Q.2, hdet⟩ x
    · have hneg_orth : -(Q : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
          neg_neg]; exact hQQt
      let Q' : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨-Q.1, by
        rw [Matrix.mem_specialOrthogonalGroup_iff]
        exact ⟨hneg_orth, by rw [Matrix.det_neg, Fintype.card_fin]; linarith⟩⟩
      rw [show (EuclideanSpace.equiv (Fin 3) ℝ).symm
          ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x) =
          -((EuclideanSpace.equiv (Fin 3) ℝ).symm
            ((Q' : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) from by
        ext i; simp [Q', Matrix.neg_mulVec], heven, hSO Q' x]
      simp [Q']

/-- Every $SO(3)$-equivariant rank-2 tensor field whose values are symmetric matrices is
automatically $O(3)$-equivariant. -/
theorem isO3Equivariant_of_isSO3Equivariant_of_isSymm
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : IsSO3Equivariant F) (hsymm : ∀ x, (F x).IsSymm) :
    IsO3Equivariant F := by
  rw [isO3Equivariant_iff_isSO3Equivariant_and_even]; refine ⟨hSO, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have haxis : ∀ r : ℝ, F (-(r • stdBasisVec 2)) = F (r • stdBasisVec 2) := by
    intro r; let y : EuclideanSpace ℝ (Fin 3) := r • stdBasisVec 2
    obtain ⟨h02, h12, h20, h21, _, h01_eq⟩ := diagonal_of_isSO3Equivariant_stdBasisVec_two hSO r
    have h01 : F y 0 1 = 0 := by linarith [((hsymm y).apply 1 0).symm]
    have h10 : F y 1 0 = 0 := by linarith
    let RxPi : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
    have hRxPi : RxPi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨diagonal_mem_orthogonalGroup fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      rw [Matrix.det_diagonal]; norm_num [Fin.prod_univ_three]
    have h3 := hSO ⟨RxPi, hRxPi⟩ y
    rw [show (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (RxPi *ᵥ EuclideanSpace.equiv (Fin 3) ℝ y) = -y from by
      ext i; fin_cases i <;> simp [y, RxPi, Matrix.mulVec, dotProduct]] at h3
    change F (-y) = F y; rw [h3]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [y, RxPi, Matrix.mul_apply, Fin.sum_univ_three, h01, h02, h10, h12, h20, h21]
  obtain ⟨Q, hQy⟩ := exists_so3_mulVec_norm_smul_stdBasisVec_two hx
  let y : EuclideanSpace ℝ (Fin 3) := ‖x‖ • stdBasisVec 2
  have hQnegy : (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ (-y)) = -x := by
    rw [show (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ (-y)) =
        -((EuclideanSpace.equiv (Fin 3) ℝ).symm
          ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ y)) from by
      ext i; simp [Matrix.mulVec_neg], hQy]
  have hpos := hSO Q y; rw [hQy] at hpos
  have hneg := hSO Q (-y); rw [hQnegy] at hneg
  rw [hneg, haxis ‖x‖, ← hpos]

end Equivariance

/-! ### Normal and Tangential Projectors and Isotropic Rank-2 Tensor Kernels -/

section ProjectorsAndKernel

/-- Rank-1 normal projector $\hat{x} \otimes \hat{x}$ in $\mathbb{R}^3$ (set to `0` at `x = 0`). -/
def normalProjMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if x = 0 then 0 else (x i * x j) / ‖x‖ ^ 2

/-- Definitional unfolding of `Electromagnetism.normalProjMatrix`. -/
theorem normalProjMatrix_def (x : EuclideanSpace ℝ (Fin 3)) :
    normalProjMatrix x = Matrix.of fun i j ↦ if x = 0 then 0 else (x i * x j) / ‖x‖ ^ 2 := by rfl

/-- Entrywise evaluation of `Electromagnetism.normalProjMatrix`. -/
@[simp, grind =] theorem normalProjMatrix_apply (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    normalProjMatrix x i j = if x = 0 then 0 else (x i * x j) / ‖x‖ ^ 2 := by rfl

/-- At the origin, `Electromagnetism.normalProjMatrix` vanishes. -/
@[simp] theorem normalProjMatrix_zero : normalProjMatrix 0 = 0 := by ext i j; simp

/-- Entrywise formula for `Electromagnetism.normalProjMatrix` away from the origin. -/
theorem normalProjMatrix_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (i j : Fin 3) :
    normalProjMatrix x i j = (x i * x j) / ‖x‖ ^ 2 := by simp [hx]

/-- `Electromagnetism.normalProjMatrix` is even: `normalProjMatrix (-x) = normalProjMatrix x`. -/
@[simp] theorem normalProjMatrix_neg (x : EuclideanSpace ℝ (Fin 3)) :
    normalProjMatrix (-x) = normalProjMatrix x := by
  ext i j; by_cases hx : x = 0 <;> simp [hx, norm_neg]

/-- Nonzero scalar dilation invariance of `Electromagnetism.normalProjMatrix`. -/
theorem normalProjMatrix_smul {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    normalProjMatrix (c • x) = normalProjMatrix x := by
  ext i j; by_cases hx : x = 0
  · subst hx; simp
  · have hcx : c • x ≠ 0 := smul_ne_zero hc hx
    simp only [normalProjMatrix_apply, hcx, ↓reduceIte, hx, PiLp.smul_apply, smul_eq_mul,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc; field_simp

/-- `Electromagnetism.normalProjMatrix` is symmetric. -/
@[simp] theorem normalProjMatrix_transpose (x : EuclideanSpace ℝ (Fin 3)) :
    (normalProjMatrix x)ᵀ = normalProjMatrix x := by ext i j; simp [mul_comm]

/-- `Electromagnetism.normalProjMatrix` satisfies `Matrix.IsSymm`. -/
theorem isSymm_normalProjMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    (normalProjMatrix x).IsSymm := normalProjMatrix_transpose x

/-- Every entry of `Electromagnetism.normalProjMatrix` has absolute value at most `1`. -/
theorem abs_normalProjMatrix_apply_le_one (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    |normalProjMatrix x i j| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [normalProjMatrix_of_ne_zero hx, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖), sq]
    exact div_le_one_of_le₀
      (mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j) (abs_nonneg _) (norm_nonneg x))
      (mul_nonneg (norm_nonneg x) (norm_nonneg x))

/-- Rank-2 tangential projector $I_3 - \hat{x} \otimes \hat{x}$ in $\mathbb{R}^3$
(equal to $I_3$ at `x = 0`). -/
def tangentProjMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - normalProjMatrix x

/-- Definitional unfolding of `Electromagnetism.tangentProjMatrix`. -/
theorem tangentProjMatrix_def (x : EuclideanSpace ℝ (Fin 3)) :
    tangentProjMatrix x = 1 - normalProjMatrix x := by rfl

/-- Entrywise evaluation of `Electromagnetism.tangentProjMatrix`. -/
@[simp, grind =] theorem tangentProjMatrix_apply (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    tangentProjMatrix x i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - normalProjMatrix x i j := by
  rfl

/-- At the origin, `Electromagnetism.tangentProjMatrix` equals the identity matrix. -/
@[simp] theorem tangentProjMatrix_zero : tangentProjMatrix 0 = 1 := by simp [tangentProjMatrix_def]

/-- `Electromagnetism.tangentProjMatrix` is even. -/
@[simp] theorem tangentProjMatrix_neg (x : EuclideanSpace ℝ (Fin 3)) :
    tangentProjMatrix (-x) = tangentProjMatrix x := by simp [tangentProjMatrix_def]

/-- Nonzero scalar dilation invariance of `Electromagnetism.tangentProjMatrix`. -/
theorem tangentProjMatrix_smul {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    tangentProjMatrix (c • x) = tangentProjMatrix x := by
  simp [tangentProjMatrix_def, normalProjMatrix_smul hc]

/-- `Electromagnetism.tangentProjMatrix` is symmetric. -/
@[simp] theorem tangentProjMatrix_transpose (x : EuclideanSpace ℝ (Fin 3)) :
    (tangentProjMatrix x)ᵀ = tangentProjMatrix x := by simp [tangentProjMatrix_def]

/-- `Electromagnetism.tangentProjMatrix` satisfies `Matrix.IsSymm`. -/
theorem isSymm_tangentProjMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    (tangentProjMatrix x).IsSymm := tangentProjMatrix_transpose x

/-- Resolution of the identity: `normalProjMatrix x + tangentProjMatrix x = 1`. -/
@[simp] theorem normalProjMatrix_add_tangentProjMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    normalProjMatrix x + tangentProjMatrix x = 1 := by simp [tangentProjMatrix_def]

/-- Resolution of the identity: `tangentProjMatrix x + normalProjMatrix x = 1`. -/
@[simp] theorem tangentProjMatrix_add_normalProjMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    tangentProjMatrix x + normalProjMatrix x = 1 := by simp [tangentProjMatrix_def]

/-- Idempotence of `Electromagnetism.normalProjMatrix`. -/
@[simp] theorem normalProjMatrix_mul_self (x : EuclideanSpace ℝ (Fin 3)) :
    normalProjMatrix x * normalProjMatrix x = normalProjMatrix x := by
  by_cases hx : x = 0
  · subst hx; simp
  · ext i j
    have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have hsum : ∑ k : Fin 3, x k * x k = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [sq]
    have hterm : ∀ k : Fin 3, (x i * x k) / ‖x‖ ^ 2 * ((x k * x j) / ‖x‖ ^ 2) =
        ((x i * x j) * (x k * x k)) / (‖x‖ ^ 2 * ‖x‖ ^ 2) := fun k ↦ by ring
    simp only [Matrix.mul_apply, normalProjMatrix_of_ne_zero hx]
    simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsum]; field_simp

/-- Idempotence of `Electromagnetism.tangentProjMatrix`. -/
@[simp] theorem tangentProjMatrix_mul_self (x : EuclideanSpace ℝ (Fin 3)) :
    tangentProjMatrix x * tangentProjMatrix x = tangentProjMatrix x := by
  rw [tangentProjMatrix_def, sub_mul, one_mul, mul_sub, mul_one, normalProjMatrix_mul_self]; abel

/-- Mutual orthogonality: `normalProjMatrix x * tangentProjMatrix x = 0`. -/
@[simp] theorem normalProjMatrix_mul_tangentProjMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    normalProjMatrix x * tangentProjMatrix x = 0 := by
  rw [tangentProjMatrix_def, mul_sub, mul_one, normalProjMatrix_mul_self, sub_self]

/-- Mutual orthogonality: `tangentProjMatrix x * normalProjMatrix x = 0`. -/
@[simp] theorem tangentProjMatrix_mul_normalProjMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    tangentProjMatrix x * normalProjMatrix x = 0 := by
  rw [tangentProjMatrix_def, sub_mul, one_mul, normalProjMatrix_mul_self, sub_self]

/-- For every nonzero $x \in \mathbb{R}^3$, $\mathrm{tr}(\hat{x} \otimes \hat{x}) = 1$. -/
theorem trace_normalProjMatrix {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    (normalProjMatrix x).trace = 1 := by
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsum : ∑ i : Fin 3, x i * x i = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [sq]
  simp only [Matrix.trace, Matrix.diag, normalProjMatrix_of_ne_zero hx]
  rw [← Finset.sum_div, hsum, div_self hn2]

/-- For every nonzero $x \in \mathbb{R}^3$, $\mathrm{tr}(I_3 - \hat{x} \otimes \hat{x}) = 2$. -/
theorem trace_tangentProjMatrix {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    (tangentProjMatrix x).trace = 2 := by
  rw [tangentProjMatrix_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    trace_normalProjMatrix hx]
  norm_num

/-- Action of `Electromagnetism.normalProjMatrix x` matches `Electromagnetism.projParallel x`. -/
theorem equiv_symm_normalProjMatrix_mulVec_eq_projParallel (x v : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (normalProjMatrix x *ᵥ EuclideanSpace.equiv (Fin 3) ℝ v) =
      projParallel x v := by
  by_cases hx : x = 0
  · subst hx; ext i; simp
  · ext i; rw [projParallel_apply]
    change (normalProjMatrix x *ᵥ EuclideanSpace.equiv (Fin 3) ℝ v) i =
      ((⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x) i
    simp only [Matrix.mulVec, dotProduct, normalProjMatrix_of_ne_zero hx, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      PiLp.continuousLinearEquiv_apply]
    calc ∑ j : Fin 3, (x i * x j / ‖x‖ ^ 2) * v j
        = (∑ j : Fin 3, v j * x j * x i) / ‖x‖ ^ 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = (∑ j : Fin 3, v j * x j) / ‖x‖ ^ 2 * x i := by
            rw [← Finset.sum_mul, div_mul_eq_mul_div]

/-- Action of `Electromagnetism.tangentProjMatrix x` matches `Electromagnetism.projPerp x`. -/
theorem equiv_symm_tangentProjMatrix_mulVec_eq_projPerp (x v : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (tangentProjMatrix x *ᵥ EuclideanSpace.equiv (Fin 3) ℝ v) =
      projPerp x v := by
  rw [projPerp_apply_eq_sub, tangentProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub,
    (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply,
    equiv_symm_normalProjMatrix_mulVec_eq_projParallel]

/-- Orthogonal equivariance of `Electromagnetism.normalProjMatrix`. -/
theorem normalProjMatrix_orthogonalGroup
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    normalProjMatrix ((EuclideanSpace.equiv (Fin 3) ℝ).symm
        (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) =
      Q * normalProjMatrix x * Qᵀ := by
  set y : EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)
  have hy_norm : ‖y‖ = ‖x‖ := norm_equiv_symm_mulVec_of_mem_orthogonalGroup hQ x
  by_cases hx : x = 0
  · subst hx; have hy0 : y = 0 := norm_eq_zero.mp (by simpa using hy_norm); simp [hy0]
  · have hy : y ≠ 0 := fun h ↦ hx (norm_eq_zero.mp (by simpa [h] using hy_norm.symm))
    ext i j; rw [normalProjMatrix_of_ne_zero hy, hy_norm]
    change ((Q *ᵥ (x : Fin 3 → ℝ)) i * (Q *ᵥ (x : Fin 3 → ℝ)) j) / ‖x‖ ^ 2 =
      (Q * normalProjMatrix x * Qᵀ) i j
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      normalProjMatrix_of_ne_zero hx]
    have hL : (∑ k : Fin 3, Q i k * x k) * (∑ l : Fin 3, Q j l * x l) / ‖x‖ ^ 2 =
        ∑ k : Fin 3, ∑ l : Fin 3, Q i k * ((x k * x l) / ‖x‖ ^ 2) * Q j l := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring
    have hR : (∑ l : Fin 3, (∑ k : Fin 3, Q i k * ((x k * x l) / ‖x‖ ^ 2)) * Q j l) =
        ∑ k : Fin 3, ∑ l : Fin 3, Q i k * ((x k * x l) / ‖x‖ ^ 2) * Q j l := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    exact hL.trans hR.symm

/-- Orthogonal equivariance of `Electromagnetism.tangentProjMatrix`. -/
theorem tangentProjMatrix_orthogonalGroup
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tangentProjMatrix ((EuclideanSpace.equiv (Fin 3) ℝ).symm
        (Q *ᵥ EuclideanSpace.equiv (Fin 3) ℝ x)) =
      Q * tangentProjMatrix x * Qᵀ := by
  have hQQt := mul_transpose_of_mem_orthogonalGroup hQ
  rw [tangentProjMatrix_def, normalProjMatrix_orthogonalGroup hQ, tangentProjMatrix_def,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt]

/-- Canonical $O(3)$-equivariant rank-2 tensor kernel
$$F(x) = a(\|x\|) I_3 + \bigl(b(\|x\|) - a(\|x\|)\bigr) \hat{x} \otimes \hat{x}.$$ -/
def isotropicRankTwoTensor (a b : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  a ‖x‖ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (b ‖x‖ - a ‖x‖) • normalProjMatrix x

/-- Definitional unfolding of `Electromagnetism.isotropicRankTwoTensor`. -/
theorem isotropicRankTwoTensor_def (a b : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    isotropicRankTwoTensor a b x =
      a ‖x‖ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (b ‖x‖ - a ‖x‖) • normalProjMatrix x := by rfl

/-- Entrywise evaluation of `Electromagnetism.isotropicRankTwoTensor`. -/
@[simp, grind =] theorem isotropicRankTwoTensor_apply (a b : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    isotropicRankTwoTensor a b x i j =
      a ‖x‖ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        (b ‖x‖ - a ‖x‖) * normalProjMatrix x i j := by rfl

/-- Spectral projector decomposition of `Electromagnetism.isotropicRankTwoTensor`:
$a(\|x\|) P_\perp(x) + b(\|x\|) P_\parallel(x)$. -/
theorem isotropicRankTwoTensor_eq_tangent_add_normal (a b : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    isotropicRankTwoTensor a b x =
      a ‖x‖ • tangentProjMatrix x + b ‖x‖ • normalProjMatrix x := by
  rw [isotropicRankTwoTensor_def, tangentProjMatrix_def]; module

/-- When $a = b$, `Electromagnetism.isotropicRankTwoTensor` reduces to a scalar multiple
of $I_3$. -/
@[simp] theorem isotropicRankTwoTensor_self (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    isotropicRankTwoTensor a a x = a ‖x‖ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [isotropicRankTwoTensor_def]

/-- At the origin, `Electromagnetism.isotropicRankTwoTensor` equals `a 0 • 1`. -/
@[simp] theorem isotropicRankTwoTensor_zero (a b : ℝ → ℝ) :
    isotropicRankTwoTensor a b 0 = a 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [isotropicRankTwoTensor_def]

/-- `Electromagnetism.isotropicRankTwoTensor` is even:
`isotropicRankTwoTensor a b (-x) = isotropicRankTwoTensor a b x`. -/
@[simp] theorem isotropicRankTwoTensor_neg (a b : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    isotropicRankTwoTensor a b (-x) = isotropicRankTwoTensor a b x := by
  simp [isotropicRankTwoTensor_def]

/-- Every value of `Electromagnetism.isotropicRankTwoTensor` is symmetric. -/
@[simp] theorem isotropicRankTwoTensor_transpose (a b : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (isotropicRankTwoTensor a b x)ᵀ = isotropicRankTwoTensor a b x := by
  simp [isotropicRankTwoTensor_def]

/-- `Electromagnetism.isotropicRankTwoTensor` satisfies `Matrix.IsSymm` everywhere. -/
theorem isSymm_isotropicRankTwoTensor (a b : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (isotropicRankTwoTensor a b x).IsSymm := isotropicRankTwoTensor_transpose a b x

/-- Trace of `Electromagnetism.isotropicRankTwoTensor` away from the origin:
$\mathrm{tr}(F(x)) = 2 a(\|x\|) + b(\|x\|)$. -/
theorem trace_isotropicRankTwoTensor (a b : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    (isotropicRankTwoTensor a b x).trace = 2 * a ‖x‖ + b ‖x‖ := by
  rw [isotropicRankTwoTensor_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, trace_normalProjMatrix hx, smul_eq_mul, smul_eq_mul]
  ring

/-- Every tensor field of the form `Electromagnetism.isotropicRankTwoTensor a b` is
$O(3)$-equivariant. -/
theorem isO3Equivariant_isotropicRankTwoTensor (a b : ℝ → ℝ) :
    IsO3Equivariant (isotropicRankTwoTensor a b) := by
  rw [isO3Equivariant_iff]; intro Q hQ x
  have hQQt := mul_transpose_of_mem_orthogonalGroup hQ
  have hnorm := norm_equiv_symm_mulVec_of_mem_orthogonalGroup hQ x
  rw [isotropicRankTwoTensor_def, hnorm, normalProjMatrix_orthogonalGroup hQ,
    isotropicRankTwoTensor_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    hQQt, Matrix.mul_assoc]

/-- Action of `Electromagnetism.isotropicRankTwoTensor` with radial profiles
$a(r) = -(4\pi r^3)^{-1}$ and $b(r) = 2(4\pi r^3)^{-1}$ reproduces
`Electromagnetism.dipoleKernel`. -/
theorem equiv_symm_dipoleTensor_mulVec_eq_dipoleKernel (x v : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (isotropicRankTwoTensor
          (fun r ↦ -(4 * Real.pi * r ^ 3)⁻¹)
          (fun r ↦ 2 * (4 * Real.pi * r ^ 3)⁻¹) x *ᵥ
          EuclideanSpace.equiv (Fin 3) ℝ v) =
      dipoleKernel x v := by
  rw [isotropicRankTwoTensor_def, show 2 * (4 * Real.pi * ‖x‖ ^ 3)⁻¹ -
      -(4 * Real.pi * ‖x‖ ^ 3)⁻¹ = 3 * (4 * Real.pi * ‖x‖ ^ 3)⁻¹ from by ring,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, map_add,
    map_smul, map_smul, (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply,
    equiv_symm_normalProjMatrix_mulVec_eq_projParallel, dipoleKernel_def]
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
    ContinuousLinearMap.id_apply]
  module

end ProjectorsAndKernel

/-! ### Classification and Uniqueness of $O(3)$-Equivariant Tensor Fields -/

section Classification

/-- Evaluation of `Electromagnetism.normalProjMatrix` along the third coordinate axis. -/
@[simp] theorem normalProjMatrix_smul_stdBasisVec_two {r : ℝ} (hr : 0 < r) :
    normalProjMatrix (r • stdBasisVec 2) = Matrix.diagonal ![0, 0, 1] := by
  have hnorm : ‖r • stdBasisVec 2‖ = r := by
    rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_of_nonneg hr.le]
  ext i j; rw [normalProjMatrix_apply, hnorm]
  split_ifs with h0
  · have hc : r = 0 := by
      simpa [PiLp.smul_apply, stdBasisVec_apply, smul_eq_mul, mul_one] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    exact absurd hc hr.ne'
  · fin_cases i <;> fin_cases j <;> simp [← sq, div_self (pow_ne_zero 2 hr.ne')]

/-- Transverse diagonal entry `(0, 0)` of `Electromagnetism.isotropicRankTwoTensor` along
`r • stdBasisVec 2` for `r > 0`. -/
theorem isotropicRankTwoTensor_smul_stdBasisVec_two_zero_zero
    (a b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    isotropicRankTwoTensor a b (r • stdBasisVec 2) 0 0 = a r := by
  have hnorm : ‖r • stdBasisVec 2‖ = r := by
    rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_of_nonneg hr.le]
  simp [isotropicRankTwoTensor_apply, hnorm, hr.ne']

/-- Normal diagonal entry `(2, 2)` of `Electromagnetism.isotropicRankTwoTensor` along
`r • stdBasisVec 2` for `r > 0`. -/
theorem isotropicRankTwoTensor_smul_stdBasisVec_two_two_two
    (a b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    isotropicRankTwoTensor a b (r • stdBasisVec 2) 2 2 = b r := by
  have hnorm : ‖r • stdBasisVec 2‖ = r := by
    rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_of_nonneg hr.le]
  simp only [Fin.isValue, isotropicRankTwoTensor_apply, Matrix.one_apply_eq, mul_one,
    normalProjMatrix_apply, smul_eq_zero, stdBasisVec_ne_zero, or_false, PiLp.smul_apply,
    stdBasisVec_apply, ↓reduceIte, smul_eq_mul, hnorm, hr.ne']
  have hdiv : r * r / r ^ 2 = 1 := by rw [← sq, div_self (pow_ne_zero 2 hr.ne')]
  rw [hdiv, mul_one, add_sub_cancel]

/-- Explicit radial representation of an $O(3)$-equivariant rank-2 tensor field on
$\mathbb{R}^3 \setminus \{0\}$ in terms of its coordinate-axis entries
$a(r) = F(r e_2)_{00}$ and $b(r) = F(r e_2)_{22}$. -/
theorem eq_isotropicRankTwoTensor_of_isO3Equivariant
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsO3Equivariant F) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    F x = isotropicRankTwoTensor
      (fun r ↦ F (r • stdBasisVec 2) 0 0)
      (fun r ↦ F (r • stdBasisVec 2) 2 2) x := by
  let a : ℝ → ℝ := fun r ↦ F (r • stdBasisVec 2) 0 0
  let b : ℝ → ℝ := fun r ↦ F (r • stdBasisVec 2) 2 2
  have haxis : ∀ r : ℝ, 0 < r →
      F (r • stdBasisVec 2) = isotropicRankTwoTensor a b (r • stdBasisVec 2) := by
    intro r hr; let y : EuclideanSpace ℝ (Fin 3) := r • stdBasisVec 2
    obtain ⟨h02, h12, h20, h21, h11, _⟩ :=
      diagonal_of_isSO3Equivariant_stdBasisVec_two hF.isSO3Equivariant r
    let Refl0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
    have h1 := hF ⟨Refl0, diagonal_mem_orthogonalGroup fun i ↦ by fin_cases i <;> norm_num⟩ y
    rw [show (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (Refl0 *ᵥ EuclideanSpace.equiv (Fin 3) ℝ y) = y from by
      ext i; fin_cases i <;> simp [y, Refl0, Matrix.mulVec, dotProduct]] at h1
    have h01 : F y 0 1 = 0 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h1
      simp [Refl0, Matrix.mul_apply, Fin.sum_univ_three] at e; linarith
    have h10 : F y 1 0 = 0 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 0) h1
      simp [Refl0, Matrix.mul_apply, Fin.sum_univ_three] at e; linarith
    have hnorm : ‖y‖ = r := by
      rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_of_nonneg hr.le]
    ext i j; fin_cases i <;> fin_cases j
    · simp [a, y, hnorm, hr.ne']
    · simpa [y, hr.ne'] using h01
    · simpa [y, hr.ne'] using h02
    · simpa [y, hr.ne'] using h10
    · simpa [a, y, hnorm, hr.ne'] using h11
    · simpa [y, hr.ne'] using h12
    · simpa [y, hr.ne'] using h20
    · simpa [y, hr.ne'] using h21
    · exact (isotropicRankTwoTensor_smul_stdBasisVec_two_two_two a b hr).symm
  obtain ⟨Q, hQy⟩ := exists_so3_mulVec_norm_smul_stdBasisVec_two hx
  let y : EuclideanSpace ℝ (Fin 3) := ‖x‖ • stdBasisVec 2
  have hF_eq := hF ⟨Q.1, Q.2.1⟩ y
  have hIso_eq := isO3Equivariant_isotropicRankTwoTensor a b ⟨Q.1, Q.2.1⟩ y
  rw [hQy] at hF_eq hIso_eq
  rw [hF_eq, haxis ‖x‖ (norm_pos_iff.mpr hx), ← hIso_eq]

/-- **Representation theorem for $O(3)$-equivariant rank-2 tensor fields**: every
$O(3)$-equivariant field $F : \mathbb{R}^3 \to \mathbb{R}^{3 \times 3}$ equals
`Electromagnetism.isotropicRankTwoTensor a b` on $\mathbb{R}^3 \setminus \{0\}$ for radial
profiles $a, b : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_radial_eq_of_isO3Equivariant
    {F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} (hF : IsO3Equivariant F) :
    ∃ a b : ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      F x = isotropicRankTwoTensor a b x :=
  ⟨fun r ↦ F (r • stdBasisVec 2) 0 0, fun r ↦ F (r • stdBasisVec 2) 2 2,
    fun _ hx ↦ eq_isotropicRankTwoTensor_of_isO3Equivariant hF hx⟩

/-- **Uniqueness on positive radii**: if two isotropic rank-2 tensor fields agree on
$\mathbb{R}^3 \setminus \{0\}$, then their radial profile functions $(a_1, b_1)$ and $(a_2, b_2)$
agree on $(0, \infty)$. -/
theorem isotropicRankTwoTensor_inj_on_pos {a₁ b₁ a₂ b₂ : ℝ → ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      isotropicRankTwoTensor a₁ b₁ x = isotropicRankTwoTensor a₂ b₂ x) :
    Set.EqOn a₁ a₂ (Set.Ioi 0) ∧ Set.EqOn b₁ b₂ (Set.Ioi 0) := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0)
      (h (r • stdBasisVec 2) (smul_ne_zero (Set.mem_Ioi.mp hr).ne' (stdBasisVec_ne_zero 2)))
    rwa [isotropicRankTwoTensor_smul_stdBasisVec_two_zero_zero a₁ b₁ hr,
      isotropicRankTwoTensor_smul_stdBasisVec_two_zero_zero a₂ b₂ hr] at h00
  · have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 2)
      (h (r • stdBasisVec 2) (smul_ne_zero (Set.mem_Ioi.mp hr).ne' (stdBasisVec_ne_zero 2)))
    rwa [isotropicRankTwoTensor_smul_stdBasisVec_two_two_two a₁ b₁ hr,
      isotropicRankTwoTensor_smul_stdBasisVec_two_two_two a₂ b₂ hr] at h22

/-- Characterization of equality on $\mathbb{R}^3 \setminus \{0\}$ for
`Electromagnetism.isotropicRankTwoTensor`. -/
theorem isotropicRankTwoTensor_eq_iff_on_pos {a₁ b₁ a₂ b₂ : ℝ → ℝ} :
    (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      isotropicRankTwoTensor a₁ b₁ x = isotropicRankTwoTensor a₂ b₂ x) ↔
      Set.EqOn a₁ a₂ (Set.Ioi 0) ∧ Set.EqOn b₁ b₂ (Set.Ioi 0) := by
  refine ⟨isotropicRankTwoTensor_inj_on_pos, ?_⟩
  rintro ⟨ha, hb⟩ x hx
  have hpos : ‖x‖ ∈ Set.Ioi (0 : ℝ) := norm_pos_iff.mpr hx
  simp only [isotropicRankTwoTensor_def, ha hpos, hb hpos]

end Classification

/-! ### Skew-Symmetric $SO(3)$-Equivariant Sharpness Counterexample -/

section SkewCounterexample

/-- The skew-symmetric cross-product matrix $[x]_\times \in \mathbb{R}^{3 \times 3}$ satisfying
$[x]_\times v = x \times v$. -/
def crossProductMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]]

/-- Definitional unfolding of `Electromagnetism.crossProductMatrix`. -/
theorem crossProductMatrix_def (x : EuclideanSpace ℝ (Fin 3)) :
    crossProductMatrix x =
      Matrix.of ![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]] := by rfl

/-- Entrywise evaluation of `Electromagnetism.crossProductMatrix`. -/
@[simp, grind =] theorem crossProductMatrix_apply (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    crossProductMatrix x i j =
      (![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- At the origin, `Electromagnetism.crossProductMatrix` vanishes. -/
@[simp] theorem crossProductMatrix_zero : crossProductMatrix 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `Electromagnetism.crossProductMatrix` is odd:
`crossProductMatrix (-x) = -crossProductMatrix x`. -/
@[simp] theorem crossProductMatrix_neg (x : EuclideanSpace ℝ (Fin 3)) :
    crossProductMatrix (-x) = -crossProductMatrix x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `Electromagnetism.crossProductMatrix` is skew-symmetric:
`(crossProductMatrix x)ᵀ = -crossProductMatrix x`. -/
@[simp] theorem crossProductMatrix_transpose (x : EuclideanSpace ℝ (Fin 3)) :
    (crossProductMatrix x)ᵀ = -crossProductMatrix x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplication by `Electromagnetism.crossProductMatrix x` computes the 3D cross product
$x \times v$. -/
theorem crossProductMatrix_mulVec (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℝ) :
    crossProductMatrix x *ᵥ v = EuclideanSpace.equiv (Fin 3) ℝ x ⨯₃ v := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

private lemma mulVec_crossProduct_mulVec_of_mem_so3
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (a b : Fin 3 → ℝ) :
    (Q *ᵥ a) ⨯₃ (Q *ᵥ b) = Q *ᵥ (a ⨯₃ b) := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hQ
  have hQQt := mul_transpose_of_mem_orthogonalGroup hQ.1
  have hdet : Q.det = 1 := hQ.2
  have hmul_row : ∀ (u : Fin 3 → ℝ) (c : Fin 3),
      (∑ k : Fin 3, u k * Qᵀ k c) = (Q *ᵥ u) c := fun u c ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  ext i
  have hw : Pi.single i (1 : ℝ) ⬝ᵥ ((Q *ᵥ a) ⨯₃ (Q *ᵥ b)) =
      Pi.single i (1 : ℝ) ⬝ᵥ (Q *ᵥ (a ⨯₃ b)) := by
    have hrow : Matrix.of ![Pi.single i (1 : ℝ), Q *ᵥ a, Q *ᵥ b] =
        (Matrix.of ![Qᵀ *ᵥ Pi.single i (1 : ℝ), a, b]) * Qᵀ := by
      ext r c; simp only [Matrix.of_apply, Matrix.mul_apply]
      fin_cases r
      · change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) c =
          ∑ k : Fin 3, (Qᵀ *ᵥ Pi.single i (1 : ℝ)) k * Qᵀ k c
        rw [hmul_row (Qᵀ *ᵥ Pi.single i 1) c, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
      · exact (hmul_row a c).symm
      · exact (hmul_row b c).symm
    calc Pi.single i (1 : ℝ) ⬝ᵥ ((Q *ᵥ a) ⨯₃ (Q *ᵥ b))
        = Matrix.det ![Pi.single i (1 : ℝ), Q *ᵥ a, Q *ᵥ b] := triple_product_eq_det _ _ _
      _ = Matrix.det ((Matrix.of ![Qᵀ *ᵥ Pi.single i (1 : ℝ), a, b]) * Qᵀ) := by rw [← hrow]; rfl
      _ = Matrix.det ![Qᵀ *ᵥ Pi.single i (1 : ℝ), a, b] * Q.det := by
            rw [Matrix.det_mul, Matrix.det_transpose]; rfl
      _ = (Qᵀ *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (a ⨯₃ b) := by
            rw [hdet, mul_one, ← triple_product_eq_det]
      _ = Pi.single i (1 : ℝ) ⬝ᵥ (Q *ᵥ (a ⨯₃ b)) := by
            rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.transpose_transpose]
  simpa using hw

/-- The cross-product matrix field `Electromagnetism.crossProductMatrix` is
$SO(3)$-equivariant. -/
theorem isSO3Equivariant_crossProductMatrix :
    IsSO3Equivariant crossProductMatrix := by
  rw [isSO3Equivariant_iff]; intro Q hQ x
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hQ
  have hQQt := mul_transpose_of_mem_orthogonalGroup hQ.1
  rw [Matrix.ext_iff_mulVec]; intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [crossProductMatrix_mulVec, ContinuousLinearEquiv.apply_symm_apply]
  have hcov := mulVec_crossProduct_mulVec_of_mem_so3 hQ
    (EuclideanSpace.equiv (Fin 3) ℝ x) (Qᵀ *ᵥ v)
  rwa [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec] at hcov

/-- `Electromagnetism.crossProductMatrix` is not $O(3)$-equivariant because it is odd rather
than centrosymmetric. -/
theorem not_isO3Equivariant_crossProductMatrix :
    ¬ IsO3Equivariant crossProductMatrix := by
  intro hO
  have heven := (isO3Equivariant_iff_isSO3Equivariant_and_even crossProductMatrix).mp hO |>.2
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) (heven (stdBasisVec 2))
  simp at h01; norm_num at h01

/-- Sharpness counterexample: `Electromagnetism.crossProductMatrix` is $SO(3)$-equivariant, yet
cannot be represented by `Electromagnetism.isotropicRankTwoTensor a b` on
$\mathbb{R}^3 \setminus \{0\}$ for any radial functions $a, b : \mathbb{R} \to \mathbb{R}$. -/
theorem not_exists_radial_eq_crossProductTensor :
    ¬ ∃ a b : ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      crossProductMatrix x = isotropicRankTwoTensor a b x := by
  rintro ⟨a, b, h⟩
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1)
    (h (stdBasisVec 2) (stdBasisVec_ne_zero 2))
  simp [stdBasisVec_ne_zero 2] at h01

end SkewCounterexample

/-! ### Half-Space Domains and 3D Radial Moments -/

section HalfSpaceAndMoments

/-- Open half-space $\{x \in \mathbb{R}^3 \mid \langle x, n \rangle > 0\}$ with inward unit
normal $n$. -/
def halfSpacePos (n : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < ⟪x, n⟫_ℝ}

/-- Definitional unfolding of `Electromagnetism.halfSpacePos`. -/
theorem halfSpacePos_def (n : EuclideanSpace ℝ (Fin 3)) :
    halfSpacePos n = {x | 0 < ⟪x, n⟫_ℝ} := by rfl

/-- Membership characterization for `Electromagnetism.halfSpacePos`. -/
@[simp, grind =] theorem mem_halfSpacePos_iff (n x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ halfSpacePos n ↔ 0 < ⟪x, n⟫_ℝ := by rfl

/-- Every `Electromagnetism.halfSpacePos n` is open and hence Borel measurable. -/
theorem measurableSet_halfSpacePos (n : EuclideanSpace ℝ (Fin 3)) :
    MeasurableSet (halfSpacePos n) := by
  exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet

/-- Radial $k$-th moment of a radial function $f : \mathbb{R} \to \mathbb{R}$ in $\mathbb{R}^3$:
$$M_k(f) = 4\pi \int_0^\infty r^{k+2} f(r)\, dr.$$ -/
def radialMoment (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ (k + 2) * f r

/-- Definitional unfolding of `Electromagnetism.radialMoment`. -/
theorem radialMoment_def (k : ℕ) (f : ℝ → ℝ) :
    radialMoment k f = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ (k + 2) * f r := by rfl

/-- Linearity of `Electromagnetism.radialMoment` under addition. -/
theorem radialMoment_add (k : ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun r : ℝ ↦ r ^ (k + 2) * f r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ ↦ r ^ (k + 2) * g r) (Ioi 0)) :
    radialMoment k (fun r ↦ f r + g r) = radialMoment k f + radialMoment k g := by
  simp only [radialMoment_def]
  rw [show (fun r : ℝ ↦ r ^ (k + 2) * (f r + g r)) =
      fun r : ℝ ↦ r ^ (k + 2) * f r + r ^ (k + 2) * g r by ext r; ring,
    integral_add hf hg, mul_add]

/-- Linearity of `Electromagnetism.radialMoment` under subtraction. -/
theorem radialMoment_sub (k : ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun r : ℝ ↦ r ^ (k + 2) * f r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ ↦ r ^ (k + 2) * g r) (Ioi 0)) :
    radialMoment k (fun r ↦ f r - g r) = radialMoment k f - radialMoment k g := by
  simp only [radialMoment_def]
  rw [show (fun r : ℝ ↦ r ^ (k + 2) * (f r - g r)) =
      fun r : ℝ ↦ r ^ (k + 2) * f r - r ^ (k + 2) * g r by ext r; ring,
    integral_sub hf hg, mul_sub]

/-- Scalar homogeneity of `Electromagnetism.radialMoment`. -/
theorem radialMoment_smul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    radialMoment k (fun r ↦ c * f r) = c * radialMoment k f := by
  simp only [radialMoment_def]
  rw [show (fun r : ℝ ↦ r ^ (k + 2) * (c * f r)) =
      fun r : ℝ ↦ c * (r ^ (k + 2) * f r) by ext r; ring,
    integral_const_mul]; ring

end HalfSpaceAndMoments

end Electromagnetism
