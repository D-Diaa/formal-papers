module

public import PaperLib.Analysis.Calculus.IcosahedralStressBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Contravariant Two-Tensor Lie Derivatives, Divergence Commutators, and Volume-Preserving Coframes

This module develops three-dimensional contravariant two-tensor transport, pushforwards and
pullbacks, symmetric contraction right-inverses, and volume-preserving coordinate-frame identities
on `Vec3 = EuclideanSpace ℝ (Fin 3)` and `Mat3 = Matrix (Fin 3) (Fin 3) ℝ`:

- Matrix directional convection `matConvect3D`, contravariant two-tensor Lie derivative
  `lieDerivTensor23D` ($\mathcal{L}_z T = z \cdot \nabla T - (\mathrm{D}z)\,T -
  T\,(\mathrm{D}z)^\top$), symmetry preservation, action on $I_3$, and Leibniz rules on
  `outerProd3D` and `symOuterProd3D`.
- Scalar, $1$-form, and contravariant $2$-tensor pushforwards/pullbacks (`pushforwardScalar3D`,
  `pushforwardOneForm3D`, `pullbackTensor23D`, `pushforwardTensor23D`) and compatibility with
  symmetric dyadic products.
- Exact commutator between vector Lie bracket and row-wise tensor divergence along a
  divergence-free vector field:
  $\mathcal{L}_z(\mathrm{div}\,U) - \mathrm{div}(\mathcal{L}_z U) =
  \sum_{j, k} U_{j k}\,\partial_j \partial_k z$.
- Algebraic symmetric right-inverse `symContractRightInv3D` to contraction with a nonzero covector
  $\xi \in \mathbb{R}^3$ ($(\mathcal{S}_\xi u)\,\xi = u$), plus non-vanishing sharpness at
  $\xi = 0$.
- Curl-product and volume-preserving coordinate coframe identities: $\mathrm{curl}(f\,\nabla\psi)
  = \nabla f \times \nabla\psi$, $\mathrm{div}(\nabla\phi_1 \times \nabla\phi_2) = 0$, and
  $\nabla(\Psi \cdot k) \times \nabla(\Psi \cdot \nu) = (\mathrm{D}\Psi)^{-1}(k \times \nu)$ when
  $\det(\mathrm{D}\Psi) = 1$.

## Main declarations

- `VectorCalculus3D.matConvect3D`, `VectorCalculus3D.lieDerivTensor23D`,
  `VectorCalculus3D.isSymm_lieDerivTensor23D`, `VectorCalculus3D.lieDerivTensor23D_const_one`,
  `VectorCalculus3D.lieDerivTensor23D_outerProd3D`,
  `VectorCalculus3D.lieDerivTensor23D_symOuterProd3D`.
- `VectorCalculus3D.pushforwardScalar3D`, `VectorCalculus3D.pushforwardOneForm3D`,
  `VectorCalculus3D.pullbackTensor23D`, `VectorCalculus3D.pushforwardTensor23D`,
  `VectorCalculus3D.isSymm_pullbackTensor23D`, `VectorCalculus3D.isSymm_pushforwardTensor23D`,
  `VectorCalculus3D.pushforwardTensor23D_outerProd3D`,
  `VectorCalculus3D.pushforwardTensor23D_symOuterProd3D`.
- `VectorCalculus3D.lieBracketVec3D_matDiv3D_sub_matDiv3D_lieDerivTensor23D`.
- `VectorCalculus3D.symContractRightInv3D`, `VectorCalculus3D.isSymm_symContractRightInv3D`,
  `VectorCalculus3D.matAct3D_symContractRightInv3D`,
  `VectorCalculus3D.not_matAct3D_symContractRightInv3D_zero`.
- `VectorCalculus3D.curl3D_smul_grad3D`, `VectorCalculus3D.div3D_cross3D_grad3D_eq_zero`,
  `VectorCalculus3D.grad3D_inner_const`, `VectorCalculus3D.cross3D_grad3D_inner_of_det_eq_one`.

## Source correspondence

- `\label{def:ctl-tensor-lie}`: `VectorCalculus3D.matConvect3D`,
  `VectorCalculus3D.lieDerivTensor23D`, `VectorCalculus3D.pushforwardScalar3D`,
  `VectorCalculus3D.pushforwardOneForm3D`, `VectorCalculus3D.pullbackTensor23D`,
  `VectorCalculus3D.pushforwardTensor23D`.
- `\label{prop:ctl-leibniz-pushforward}`: `VectorCalculus3D.isSymm_lieDerivTensor23D`,
  `VectorCalculus3D.lieDerivTensor23D_const_one`,
  `VectorCalculus3D.lieDerivTensor23D_outerProd3D`,
  `VectorCalculus3D.lieDerivTensor23D_symOuterProd3D`,
  `VectorCalculus3D.isSymm_pullbackTensor23D`, `VectorCalculus3D.isSymm_pushforwardTensor23D`,
  `VectorCalculus3D.pushforwardTensor23D_outerProd3D`,
  `VectorCalculus3D.pushforwardTensor23D_symOuterProd3D`.
- `\label{thm:ctl-div-lie-commutator}`:
  `VectorCalculus3D.lieBracketVec3D_matDiv3D_sub_matDiv3D_lieDerivTensor23D`.
- `\label{def:ctl-sym-right-inv}`: `VectorCalculus3D.symContractRightInv3D`.
- `\label{prop:ctl-sym-right-inv-props}`: `VectorCalculus3D.isSymm_symContractRightInv3D`,
  `VectorCalculus3D.matAct3D_symContractRightInv3D`,
  `VectorCalculus3D.not_matAct3D_symContractRightInv3D_zero`.
- `\label{thm:ctl-coframe-curl}`: `VectorCalculus3D.curl3D_smul_grad3D`,
  `VectorCalculus3D.div3D_cross3D_grad3D_eq_zero`, `VectorCalculus3D.grad3D_inner_const`,
  `VectorCalculus3D.cross3D_grad3D_inner_of_det_eq_one`.
-/

@[expose] public section
noncomputable section

open scoped ContDiff InnerProductSpace Matrix

namespace VectorCalculus3D

/-! ### 1. Contravariant Two-Tensor Convection, Lie Derivative, Pushforwards, and Pullbacks -/

/-- Entrywise directional derivative $(z \cdot \nabla T)_{i j}(x) = \sum_{k=0}^2 z_k(x)\,
\partial_k T_{i j}(x)$ of a $3 \times 3$ matrix field
$T : \mathbb{R}^3 \to M_{3 \times 3}(\mathbb{R})$ along a vector field
$z : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def matConvect3D (z : Vec3 → Vec3) (T : Vec3 → Mat3) (x : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ ∑ k : Fin 3, z x k * partialDeriv3D k (fun y ↦ T y i j) x

lemma matConvect3D_def (z : Vec3 → Vec3) (T : Vec3 → Mat3) :
    matConvect3D z T =
      fun x ↦ Matrix.of fun i j ↦ ∑ k : Fin 3, z x k * partialDeriv3D k (fun y ↦ T y i j) x := by
  rfl

@[simp, grind =] lemma matConvect3D_apply (z : Vec3 → Vec3) (T : Vec3 → Mat3) (x : Vec3)
    (i j : Fin 3) :
    matConvect3D z T x i j = ∑ k : Fin 3, z x k * partialDeriv3D k (fun y ↦ T y i j) x := by rfl

/-- Contravariant $2$-tensor Lie derivative
$\mathcal{L}_z T(x) = (z \cdot \nabla T)(x) - \mathrm{D}z(x)\,T(x) - T(x)\,\mathrm{D}z(x)^\top$. -/
def lieDerivTensor23D (z : Vec3 → Vec3) (T : Vec3 → Mat3) (x : Vec3) : Mat3 :=
  matConvect3D z T x - jacobianMat3D z x * T x - T x * (jacobianMat3D z x)ᵀ

lemma lieDerivTensor23D_def (z : Vec3 → Vec3) (T : Vec3 → Mat3) :
    lieDerivTensor23D z T =
      fun x ↦ matConvect3D z T x - jacobianMat3D z x * T x - T x * (jacobianMat3D z x)ᵀ := by rfl

@[simp, grind =] lemma lieDerivTensor23D_apply (z : Vec3 → Vec3) (T : Vec3 → Mat3) (x : Vec3)
    (i j : Fin 3) :
    lieDerivTensor23D z T x i j =
      matConvect3D z T x i j - (jacobianMat3D z x * T x) i j -
        (T x * (jacobianMat3D z x)ᵀ) i j := by rfl

/-- Pushforward $(\Psi_* f)(x) = f(\Psi^{-1}(x))$ of a scalar field along a diffeomorphism with
explicit inverse $\Psi_{\mathrm{inv}}$. -/
def pushforwardScalar3D (Ψ_inv : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  f (Ψ_inv x)

lemma pushforwardScalar3D_def (Ψ_inv : Vec3 → Vec3) (f : Vec3 → ℝ) :
    pushforwardScalar3D Ψ_inv f = f ∘ Ψ_inv := by rfl

@[simp, grind =] lemma pushforwardScalar3D_apply (Ψ_inv : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    pushforwardScalar3D Ψ_inv f x = f (Ψ_inv x) := by rfl

/-- Pushforward $(\Psi_* \Theta)(x) = (\mathrm{D}\Psi(\Psi^{-1}(x)))^{-\top} \Theta(\Psi^{-1}(x))$
of a $1$-form proxy along $\Psi$ with explicit inverse $\Psi_{\mathrm{inv}}$. -/
def pushforwardOneForm3D (Ψ Ψ_inv Θ : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  matAct3D ((jacobianMat3D Ψ (Ψ_inv x))⁻¹)ᵀ (Θ (Ψ_inv x))

lemma pushforwardOneForm3D_def (Ψ Ψ_inv Θ : Vec3 → Vec3) :
    pushforwardOneForm3D Ψ Ψ_inv Θ =
      fun x ↦ matAct3D ((jacobianMat3D Ψ (Ψ_inv x))⁻¹)ᵀ (Θ (Ψ_inv x)) := by rfl

@[simp, grind =] lemma pushforwardOneForm3D_apply (Ψ Ψ_inv Θ : Vec3 → Vec3) (x : Vec3) :
    pushforwardOneForm3D Ψ Ψ_inv Θ x =
      matAct3D ((jacobianMat3D Ψ (Ψ_inv x))⁻¹)ᵀ (Θ (Ψ_inv x)) := by rfl

/-- Pullback $(\Psi^* T)(x) = (\mathrm{D}\Psi(x))^{-1} T(\Psi(x)) ((\mathrm{D}\Psi(x))^{-1})^\top$
of a contravariant $2$-tensor along $\Psi$. -/
def pullbackTensor23D (Ψ : Vec3 → Vec3) (T : Vec3 → Mat3) (x : Vec3) : Mat3 :=
  (jacobianMat3D Ψ x)⁻¹ * T (Ψ x) * ((jacobianMat3D Ψ x)⁻¹)ᵀ

lemma pullbackTensor23D_def (Ψ : Vec3 → Vec3) (T : Vec3 → Mat3) :
    pullbackTensor23D Ψ T =
      fun x ↦ (jacobianMat3D Ψ x)⁻¹ * T (Ψ x) * ((jacobianMat3D Ψ x)⁻¹)ᵀ := by rfl

@[simp, grind =] lemma pullbackTensor23D_apply (Ψ : Vec3 → Vec3) (T : Vec3 → Mat3) (x : Vec3) :
    pullbackTensor23D Ψ T x =
      (jacobianMat3D Ψ x)⁻¹ * T (Ψ x) * ((jacobianMat3D Ψ x)⁻¹)ᵀ := by rfl

/-- Pushforward $(\Psi_* T)(x) = \mathrm{D}\Psi(\Psi^{-1}(x))\,T(\Psi^{-1}(x))\,
(\mathrm{D}\Psi(\Psi^{-1}(x)))^\top$ of a contravariant $2$-tensor along $\Psi$. -/
def pushforwardTensor23D (Ψ Ψ_inv : Vec3 → Vec3) (T : Vec3 → Mat3) (x : Vec3) : Mat3 :=
  jacobianMat3D Ψ (Ψ_inv x) * T (Ψ_inv x) * (jacobianMat3D Ψ (Ψ_inv x))ᵀ

lemma pushforwardTensor23D_def (Ψ Ψ_inv : Vec3 → Vec3) (T : Vec3 → Mat3) :
    pushforwardTensor23D Ψ Ψ_inv T =
      fun x ↦ jacobianMat3D Ψ (Ψ_inv x) * T (Ψ_inv x) * (jacobianMat3D Ψ (Ψ_inv x))ᵀ := by rfl

@[simp, grind =] lemma pushforwardTensor23D_apply (Ψ Ψ_inv : Vec3 → Vec3) (T : Vec3 → Mat3)
    (x : Vec3) :
    pushforwardTensor23D Ψ Ψ_inv T x =
      jacobianMat3D Ψ (Ψ_inv x) * T (Ψ_inv x) * (jacobianMat3D Ψ (Ψ_inv x))ᵀ := by rfl

/-! ### 2. Symmetry Preservation, Leibniz Rules, and Pushforward Multiplicativity -/

private lemma differentiableAt_vec_coord {u : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hu

private lemma partialDeriv3D_fun_add {f g : Vec3 → ℝ} {x : Vec3} (k : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv3D k (fun y ↦ f y + g y) x = partialDeriv3D k f x + partialDeriv3D k g x := by
  rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
    fderiv_fun_add hf hg, add_apply]

private lemma partialDeriv3D_fun_sub {f g : Vec3 → ℝ} {x : Vec3} (k : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv3D k (fun y ↦ f y - g y) x = partialDeriv3D k f x - partialDeriv3D k g x := by
  rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
    fderiv_fun_sub hf hg, sub_apply]

private lemma partialDeriv3D_fun_mul {f g : Vec3 → ℝ} {x : Vec3} (k : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv3D k (fun y ↦ f y * g y) x =
      partialDeriv3D k f x * g x + f x * partialDeriv3D k g x := by
  rw [partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv3D_comm_c2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → F} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) (j k : Fin 3) :
    partialDeriv3D j (partialDeriv3D k f) x = partialDeriv3D k (partialDeriv3D j f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simp only [partialDeriv3D_def, fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const,
    Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Symmetry preservation of `lieDerivTensor23D`: if $T(y)$ is symmetric for all $y$, then
$(\mathcal{L}_z T)(x)$ is symmetric. -/
theorem isSymm_lieDerivTensor23D (z : Vec3 → Vec3) {T : Vec3 → Mat3}
    (hT : ∀ y, (T y).IsSymm) (x : Vec3) :
    (lieDerivTensor23D z T x).IsSymm := by
  ext i j
  have hentry : (fun y ↦ T y j i) = fun y ↦ T y i j := by
    ext y
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hT y) i) j
  have hpoint (a b : Fin 3) : T x b a = T x a b := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hT x) a) b
  simp only [Matrix.transpose_apply, lieDerivTensor23D_apply, matConvect3D_apply, hentry,
    Matrix.mul_apply, Fin.sum_univ_three]
  rw [hpoint 0 i, hpoint 1 i, hpoint 2 i, hpoint j 0, hpoint j 1, hpoint j 2]
  ring

/-- Lie derivative of the constant identity tensor:
$\mathcal{L}_z I_3 = -(\mathrm{D}z + (\mathrm{D}z)^\top)$. -/
theorem lieDerivTensor23D_const_one (z : Vec3 → Vec3) (x : Vec3) :
    lieDerivTensor23D z (fun _ ↦ (1 : Mat3)) x =
      -(jacobianMat3D z x + (jacobianMat3D z x)ᵀ) := by
  ext i j
  have hconv : matConvect3D z (fun _ ↦ (1 : Mat3)) x i j = 0 := by
    rw [matConvect3D_apply]
    simp
  rw [lieDerivTensor23D_apply, hconv, Matrix.mul_one, Matrix.one_mul, Matrix.neg_apply,
    Matrix.add_apply]
  ring

/-- Leibniz rule for the contravariant $2$-tensor Lie derivative on dyadic outer products:
$\mathcal{L}_z(u \otimes w) = (\mathcal{L}_z u) \otimes w + u \otimes (\mathcal{L}_z w)$. -/
theorem lieDerivTensor23D_outerProd3D (z : Vec3 → Vec3) {u w : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    lieDerivTensor23D z (fun y ↦ outerProd3D (u y) (w y)) x =
      outerProd3D (lieBracketVec3D z u x) (w x) +
        outerProd3D (u x) (lieBracketVec3D z w x) := by
  have hdu := differentiableAt_vec_coord hu
  have hdw := differentiableAt_vec_coord hw
  ext i j
  rw [lieDerivTensor23D_apply, matConvect3D_apply]
  simp only [outerProd3D_apply, lieBracketVec3D_apply, PiLp.sub_apply, convect3D_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, jacobianMat3D_apply,
    Fin.sum_univ_three,
    partialDeriv3D_fun_mul 0 (hdu i) (hdw j),
    partialDeriv3D_fun_mul 1 (hdu i) (hdw j),
    partialDeriv3D_fun_mul 2 (hdu i) (hdw j)]
  ring

/-- Leibniz rule for the contravariant $2$-tensor Lie derivative on symmetric outer products:
$\mathcal{L}_z(u \odot w) = (\mathcal{L}_z u) \odot w + u \odot (\mathcal{L}_z w)$. -/
theorem lieDerivTensor23D_symOuterProd3D (z : Vec3 → Vec3) {u w : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    lieDerivTensor23D z (fun y ↦ symOuterProd3D (u y) (w y)) x =
      symOuterProd3D (lieBracketVec3D z u x) (w x) +
        symOuterProd3D (u x) (lieBracketVec3D z w x) := by
  have hdu := differentiableAt_vec_coord hu
  have hdw := differentiableAt_vec_coord hw
  have hlin (k i j : Fin 3) :
      partialDeriv3D k (fun y ↦ symOuterProd3D (u y) (w y) i j) x =
        (1 / 2 : ℝ) * (partialDeriv3D k (fun y ↦ u y i * w y j) x +
          partialDeriv3D k (fun y ↦ w y i * u y j) x) := by
    have heq : (fun y ↦ symOuterProd3D (u y) (w y) i j) =
        fun y ↦ (1 / 2 : ℝ) * (u y i * w y j + w y i * u y j) := by
      ext y; exact symOuterProd3D_apply (u y) (w y) i j
    rw [heq,
      show partialDeriv3D k (fun y ↦ (1 / 2 : ℝ) * (u y i * w y j + w y i * u y j)) x =
        (1 / 2 : ℝ) * partialDeriv3D k (fun y ↦ u y i * w y j + w y i * u y j) x by
        rw [partialDeriv3D_apply, partialDeriv3D_apply,
          fderiv_const_mul (((hdu i).fun_mul (hdw j)).fun_add ((hdw i).fun_mul (hdu j))),
          smul_apply, smul_eq_mul],
      partialDeriv3D_fun_add k ((hdu i).fun_mul (hdw j)) ((hdw i).fun_mul (hdu j))]
  ext i j
  rw [lieDerivTensor23D_apply, matConvect3D_apply]
  simp only [Fin.sum_univ_three, hlin]
  rw [partialDeriv3D_fun_mul 0 (hdu i) (hdw j), partialDeriv3D_fun_mul 0 (hdw i) (hdu j),
    partialDeriv3D_fun_mul 1 (hdu i) (hdw j), partialDeriv3D_fun_mul 1 (hdw i) (hdu j),
    partialDeriv3D_fun_mul 2 (hdu i) (hdw j), partialDeriv3D_fun_mul 2 (hdw i) (hdu j)]
  simp only [symOuterProd3D_apply, lieBracketVec3D_apply, PiLp.sub_apply, convect3D_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, jacobianMat3D_apply,
    Fin.sum_univ_three]
  ring

/-- Symmetry preservation of contravariant $2$-tensor pullback. -/
theorem isSymm_pullbackTensor23D (Ψ : Vec3 → Vec3) {T : Vec3 → Mat3} {x : Vec3}
    (hT : (T (Ψ x)).IsSymm) :
    (pullbackTensor23D Ψ T x).IsSymm := by
  rw [pullbackTensor23D_apply, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hT.eq, Matrix.mul_assoc]

/-- Symmetry preservation of contravariant $2$-tensor pushforward. -/
theorem isSymm_pushforwardTensor23D (Ψ Ψ_inv : Vec3 → Vec3) {T : Vec3 → Mat3} {x : Vec3}
    (hT : (T (Ψ_inv x)).IsSymm) :
    (pushforwardTensor23D Ψ Ψ_inv T x).IsSymm := by
  rw [pushforwardTensor23D_apply, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hT.eq, Matrix.mul_assoc]

/-- Contravariant $2$-tensor pushforward commutes with dyadic outer products:
$\Psi_*(u \otimes w) = (\Psi_* u) \otimes (\Psi_* w)$. -/
theorem pushforwardTensor23D_outerProd3D (Ψ Ψ_inv u w : Vec3 → Vec3) (x : Vec3) :
    pushforwardTensor23D Ψ Ψ_inv (fun y ↦ outerProd3D (u y) (w y)) x =
      outerProd3D (pushforwardVec3D Ψ Ψ_inv u x) (pushforwardVec3D Ψ Ψ_inv w x) := by
  ext i j
  simp only [pushforwardTensor23D_apply, outerProd3D_apply, pushforwardVec3D_apply,
    matAct3D_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Contravariant $2$-tensor pushforward commutes with symmetric outer products:
$\Psi_*(u \odot w) = (\Psi_* u) \odot (\Psi_* w)$. -/
theorem pushforwardTensor23D_symOuterProd3D (Ψ Ψ_inv u w : Vec3 → Vec3) (x : Vec3) :
    pushforwardTensor23D Ψ Ψ_inv (fun y ↦ symOuterProd3D (u y) (w y)) x =
      symOuterProd3D (pushforwardVec3D Ψ Ψ_inv u x) (pushforwardVec3D Ψ Ψ_inv w x) := by
  ext i j
  simp only [pushforwardTensor23D_apply, symOuterProd3D_apply, pushforwardVec3D_apply,
    matAct3D_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-! ### 3. Exact Commutator of Tensor Divergence and Lie Derivative -/

/-- **Divergence–Lie commutator identity**: for a $C^2$ divergence-free vector field $z$
($\forall y,\,\mathrm{div}\,z(y) = 0$) and a $C^2$ matrix field
$U : \mathbb{R}^3 \to \mathrm{Mat}_3$,
$(\mathcal{L}_z(\mathrm{div}\,U))(x) - \mathrm{div}(\mathcal{L}_z U)(x) =
\sum_{j, k} U_{j k}(x)\,\partial_j \partial_k z(x)$. -/
theorem lieBracketVec3D_matDiv3D_sub_matDiv3D_lieDerivTensor23D
    {z : Vec3 → Vec3} {U : Vec3 → Mat3}
    (hz : ContDiff ℝ 2 z) (hU : ∀ a b : Fin 3, ContDiff ℝ 2 (fun y ↦ U y a b))
    (hdiv : ∀ y, div3D z y = 0) (x : Vec3) :
    lieBracketVec3D z (matDiv3D U) x - matDiv3D (lieDerivTensor23D z U) x =
      ∑ j : Fin 3, ∑ k : Fin 3, U x j k • partialDeriv3D j (partialDeriv3D k z) x := by
  have hz_coord (a : Fin 3) : ContDiff ℝ 2 (fun y ↦ z y a) :=
    (EuclideanSpace.proj a : Vec3 →L[ℝ] ℝ).contDiff.comp hz
  have hz_diff (a : Fin 3) (y : Vec3) : DifferentiableAt ℝ (fun w ↦ z w a) y :=
    (hz_coord a).differentiable (by norm_num) y
  have hU_diff (a b : Fin 3) (y : Vec3) : DifferentiableAt ℝ (fun w ↦ U w a b) y :=
    (hU a b).differentiable (by norm_num) y
  have hpd_z_diff (k a : Fin 3) : DifferentiableAt ℝ (partialDeriv3D k (fun y ↦ z y a)) x := by
    rw [partialDeriv3D_def]
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3D k)).differentiableAt.comp x
      (((hz_coord a).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
  have hpd_U_diff (k a b : Fin 3) :
      DifferentiableAt ℝ (partialDeriv3D k (fun y ↦ U y a b)) x := by
    rw [partialDeriv3D_def]
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3D k)).differentiableAt.comp x
      (((hU a b).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
  have hdiv_deriv (k : Fin 3) :
      partialDeriv3D k (partialDeriv3D 0 (fun y ↦ z y 0)) x +
        partialDeriv3D k (partialDeriv3D 1 (fun y ↦ z y 1)) x +
        partialDeriv3D k (partialDeriv3D 2 (fun y ↦ z y 2)) x = 0 := by
    have hzero : partialDeriv3D k (div3D z) x = 0 := by
      have heq : div3D z = fun _ ↦ 0 := funext hdiv
      rw [heq, partialDeriv3D_const]; rfl
    have hexp : div3D z = fun y ↦
        partialDeriv3D 0 (fun w ↦ z w 0) y + partialDeriv3D 1 (fun w ↦ z w 1) y +
          partialDeriv3D 2 (fun w ↦ z w 2) y := by
      ext y; rw [div3D_apply, Fin.sum_univ_three]
    rw [hexp,
      partialDeriv3D_fun_add k ((hpd_z_diff 0 0).fun_add (hpd_z_diff 1 1)) (hpd_z_diff 2 2),
      partialDeriv3D_fun_add k (hpd_z_diff 0 0) (hpd_z_diff 1 1)] at hzero
    exact hzero
  have hz_vec_proj (j k i : Fin 3) :
      partialDeriv3D j (partialDeriv3D k z) x i =
        partialDeriv3D j (partialDeriv3D k (fun y ↦ z y i)) x := by
    have hp1 : (fun w ↦ partialDeriv3D k z w i) = partialDeriv3D k (fun y ↦ z y i) := by
      ext w
      have hw : DifferentiableAt ℝ z w := hz.differentiable (by norm_num) w
      have hcomp :=
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp w hw.hasFDerivAt).fderiv
      rw [partialDeriv3D_apply, partialDeriv3D_apply]
      change (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (fderiv ℝ z w (basisVec3D k)) =
        fderiv ℝ ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘ z) w (basisVec3D k)
      rw [hcomp]; rfl
    have hdiff_pkz : DifferentiableAt ℝ (partialDeriv3D k z) x := by
      rw [partialDeriv3D_def]
      exact (ContinuousLinearMap.apply ℝ Vec3 (basisVec3D k)).differentiableAt.comp x
        ((hz.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    have hcomp2 :=
      ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp x hdiff_pkz.hasFDerivAt).fderiv
    rw [← hp1, partialDeriv3D_apply, partialDeriv3D_apply]
    change (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (fderiv ℝ (partialDeriv3D k z) x (basisVec3D j)) =
      fderiv ℝ ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘ partialDeriv3D k z) x (basisVec3D j)
    rw [hcomp2]; rfl
  ext i
  have hmdiv_deriv (k : Fin 3) :
      partialDeriv3D k (fun y ↦ matDiv3D U y i) x =
        ∑ j : Fin 3, partialDeriv3D k (partialDeriv3D j (fun y ↦ U y i j)) x := by
    have heq : (fun y ↦ matDiv3D U y i) =
        fun y ↦ partialDeriv3D 0 (fun w ↦ U w i 0) y + partialDeriv3D 1 (fun w ↦ U w i 1) y +
          partialDeriv3D 2 (fun w ↦ U w i 2) y := by
      ext y; rw [matDiv3D_apply, Fin.sum_univ_three]
    rw [heq, Fin.sum_univ_three,
      partialDeriv3D_fun_add k ((hpd_U_diff 0 i 0).fun_add (hpd_U_diff 1 i 1)) (hpd_U_diff 2 i 2),
      partialDeriv3D_fun_add k (hpd_U_diff 0 i 0) (hpd_U_diff 1 i 1)]
  have hlie_entry_deriv (j : Fin 3) :
      partialDeriv3D j (fun y ↦ lieDerivTensor23D z U y i j) x =
        (∑ k : Fin 3, (partialDeriv3D j (fun y ↦ z y k) x *
            partialDeriv3D k (fun y ↦ U y i j) x +
          z x k * partialDeriv3D j (partialDeriv3D k (fun y ↦ U y i j)) x)) -
        (∑ k : Fin 3, (partialDeriv3D j (partialDeriv3D k (fun y ↦ z y i)) x * U x k j +
          partialDeriv3D k (fun y ↦ z y i) x * partialDeriv3D j (fun y ↦ U y k j) x)) -
        (∑ k : Fin 3, (partialDeriv3D j (fun y ↦ U y i k) x *
            partialDeriv3D k (fun y ↦ z y j) x +
          U x i k * partialDeriv3D j (partialDeriv3D k (fun y ↦ z y j)) x)) := by
    have h1 (k : Fin 3) : DifferentiableAt ℝ
        (fun y ↦ z y k * partialDeriv3D k (fun w ↦ U w i j) y) x :=
      (hz_diff k x).fun_mul (hpd_U_diff k i j)
    have h2 (k : Fin 3) : DifferentiableAt ℝ
        (fun y ↦ partialDeriv3D k (fun w ↦ z w i) y * U y k j) x :=
      (hpd_z_diff k i).fun_mul (hU_diff k j x)
    have h3 (k : Fin 3) : DifferentiableAt ℝ
        (fun y ↦ U y i k * partialDeriv3D k (fun w ↦ z w j) y) x :=
      (hU_diff i k x).fun_mul (hpd_z_diff k j)
    have heq : (fun y ↦ lieDerivTensor23D z U y i j) =
        fun y ↦
          (z y 0 * partialDeriv3D 0 (fun w ↦ U w i j) y +
            z y 1 * partialDeriv3D 1 (fun w ↦ U w i j) y +
            z y 2 * partialDeriv3D 2 (fun w ↦ U w i j) y) -
          (partialDeriv3D 0 (fun w ↦ z w i) y * U y 0 j +
            partialDeriv3D 1 (fun w ↦ z w i) y * U y 1 j +
            partialDeriv3D 2 (fun w ↦ z w i) y * U y 2 j) -
          (U y i 0 * partialDeriv3D 0 (fun w ↦ z w j) y +
            U y i 1 * partialDeriv3D 1 (fun w ↦ z w j) y +
            U y i 2 * partialDeriv3D 2 (fun w ↦ z w j) y) := by
      ext y
      simp [lieDerivTensor23D_apply, matConvect3D_apply, Matrix.mul_apply, Matrix.transpose_apply,
        jacobianMat3D_apply, Fin.sum_univ_three]
    rw [heq,
      partialDeriv3D_fun_sub j (((h1 0).fun_add (h1 1)).fun_add (h1 2) |>.fun_sub
        (((h2 0).fun_add (h2 1)).fun_add (h2 2)))
        (((h3 0).fun_add (h3 1)).fun_add (h3 2)),
      partialDeriv3D_fun_sub j (((h1 0).fun_add (h1 1)).fun_add (h1 2))
        (((h2 0).fun_add (h2 1)).fun_add (h2 2)),
      partialDeriv3D_fun_add j ((h1 0).fun_add (h1 1)) (h1 2),
      partialDeriv3D_fun_add j (h1 0) (h1 1),
      partialDeriv3D_fun_add j ((h2 0).fun_add (h2 1)) (h2 2),
      partialDeriv3D_fun_add j (h2 0) (h2 1),
      partialDeriv3D_fun_add j ((h3 0).fun_add (h3 1)) (h3 2),
      partialDeriv3D_fun_add j (h3 0) (h3 1),
      partialDeriv3D_fun_mul j (hz_diff 0 x) (hpd_U_diff 0 i j),
      partialDeriv3D_fun_mul j (hz_diff 1 x) (hpd_U_diff 1 i j),
      partialDeriv3D_fun_mul j (hz_diff 2 x) (hpd_U_diff 2 i j),
      partialDeriv3D_fun_mul j (hpd_z_diff 0 i) (hU_diff 0 j x),
      partialDeriv3D_fun_mul j (hpd_z_diff 1 i) (hU_diff 1 j x),
      partialDeriv3D_fun_mul j (hpd_z_diff 2 i) (hU_diff 2 j x),
      partialDeriv3D_fun_mul j (hU_diff i 0 x) (hpd_z_diff 0 j),
      partialDeriv3D_fun_mul j (hU_diff i 1 x) (hpd_z_diff 1 j),
      partialDeriv3D_fun_mul j (hU_diff i 2 x) (hpd_z_diff 2 j)]
    simp [Fin.sum_univ_three]
  have hcomm_U (j k b : Fin 3) :
      partialDeriv3D k (partialDeriv3D j (fun y ↦ U y i b)) x =
        partialDeriv3D j (partialDeriv3D k (fun y ↦ U y i b)) x :=
    partialDeriv3D_comm_c2 (hU i b).contDiffAt k j
  have hcomm_z (j k a : Fin 3) :
      partialDeriv3D j (partialDeriv3D k (fun y ↦ z y a)) x =
        partialDeriv3D k (partialDeriv3D j (fun y ↦ z y a)) x :=
    partialDeriv3D_comm_c2 (hz_coord a).contDiffAt j k
  have hrhs_sum : (∑ j : Fin 3, ∑ k : Fin 3,
      U x j k • partialDeriv3D j (partialDeriv3D k z) x) i =
      ∑ j : Fin 3, ∑ k : Fin 3,
        U x j k * partialDeriv3D j (partialDeriv3D k (fun y ↦ z y i)) x := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, hz_vec_proj]
  have hd0 := hdiv_deriv 0
  have hd1 := hdiv_deriv 1
  have hd2 := hdiv_deriv 2
  rw [hcomm_z 1 0 0] at hd1
  rw [hcomm_z 2 0 0, hcomm_z 2 1 1] at hd2
  have hu0 : U x i 0 * partialDeriv3D 0 (partialDeriv3D 0 (fun y ↦ z y 0)) x +
      U x i 0 * partialDeriv3D 0 (partialDeriv3D 1 (fun y ↦ z y 1)) x +
      U x i 0 * partialDeriv3D 0 (partialDeriv3D 2 (fun y ↦ z y 2)) x = 0 := by
    calc
      U x i 0 * partialDeriv3D 0 (partialDeriv3D 0 (fun y ↦ z y 0)) x +
          U x i 0 * partialDeriv3D 0 (partialDeriv3D 1 (fun y ↦ z y 1)) x +
          U x i 0 * partialDeriv3D 0 (partialDeriv3D 2 (fun y ↦ z y 2)) x
        = U x i 0 * (partialDeriv3D 0 (partialDeriv3D 0 (fun y ↦ z y 0)) x +
            partialDeriv3D 0 (partialDeriv3D 1 (fun y ↦ z y 1)) x +
            partialDeriv3D 0 (partialDeriv3D 2 (fun y ↦ z y 2)) x) := by ring
      _ = 0 := by rw [hd0, mul_zero]
  have hu1 : U x i 1 * partialDeriv3D 0 (partialDeriv3D 1 (fun y ↦ z y 0)) x +
      U x i 1 * partialDeriv3D 1 (partialDeriv3D 1 (fun y ↦ z y 1)) x +
      U x i 1 * partialDeriv3D 1 (partialDeriv3D 2 (fun y ↦ z y 2)) x = 0 := by
    calc
      U x i 1 * partialDeriv3D 0 (partialDeriv3D 1 (fun y ↦ z y 0)) x +
          U x i 1 * partialDeriv3D 1 (partialDeriv3D 1 (fun y ↦ z y 1)) x +
          U x i 1 * partialDeriv3D 1 (partialDeriv3D 2 (fun y ↦ z y 2)) x
        = U x i 1 * (partialDeriv3D 0 (partialDeriv3D 1 (fun y ↦ z y 0)) x +
            partialDeriv3D 1 (partialDeriv3D 1 (fun y ↦ z y 1)) x +
            partialDeriv3D 1 (partialDeriv3D 2 (fun y ↦ z y 2)) x) := by ring
      _ = 0 := by rw [hd1, mul_zero]
  have hu2 : U x i 2 * partialDeriv3D 0 (partialDeriv3D 2 (fun y ↦ z y 0)) x +
      U x i 2 * partialDeriv3D 1 (partialDeriv3D 2 (fun y ↦ z y 1)) x +
      U x i 2 * partialDeriv3D 2 (partialDeriv3D 2 (fun y ↦ z y 2)) x = 0 := by
    calc
      U x i 2 * partialDeriv3D 0 (partialDeriv3D 2 (fun y ↦ z y 0)) x +
          U x i 2 * partialDeriv3D 1 (partialDeriv3D 2 (fun y ↦ z y 1)) x +
          U x i 2 * partialDeriv3D 2 (partialDeriv3D 2 (fun y ↦ z y 2)) x
        = U x i 2 * (partialDeriv3D 0 (partialDeriv3D 2 (fun y ↦ z y 0)) x +
            partialDeriv3D 1 (partialDeriv3D 2 (fun y ↦ z y 1)) x +
            partialDeriv3D 2 (partialDeriv3D 2 (fun y ↦ z y 2)) x) := by ring
      _ = 0 := by rw [hd2, mul_zero]
  rw [PiLp.sub_apply, hrhs_sum, lieBracketVec3D_apply, PiLp.sub_apply, convect3D_apply,
    convect3D_apply]
  simp only [Fin.sum_univ_three, hmdiv_deriv]
  simp only [matDiv3D_apply, Fin.sum_univ_three, hlie_entry_deriv,
    hcomm_U 0 1, hcomm_U 0 2, hcomm_U 1 2, hcomm_z 1 0, hcomm_z 2 0, hcomm_z 2 1]
  linarith

/-! ### 4. Algebraic Symmetric Right-Inverse to Directional Contraction -/

/-- Algebraic symmetric tensor $\mathcal{S}_\xi u = \|\xi\|^{-2}(u \otimes \xi + \xi \otimes u)
- \langle u, \xi \rangle \|\xi\|^{-4} (\xi \otimes \xi)$ right-invertible under contraction with
$\xi \ne 0$. -/
def symContractRightInv3D (ξ u : Vec3) : Mat3 :=
  (‖ξ‖ ^ 2)⁻¹ • (outerProd3D u ξ + outerProd3D ξ u) -
    (⟪u, ξ⟫_ℝ * (‖ξ‖ ^ 4)⁻¹) • outerProd3D ξ ξ

lemma symContractRightInv3D_def (ξ u : Vec3) :
    symContractRightInv3D ξ u =
      (‖ξ‖ ^ 2)⁻¹ • (outerProd3D u ξ + outerProd3D ξ u) -
        (⟪u, ξ⟫_ℝ * (‖ξ‖ ^ 4)⁻¹) • outerProd3D ξ ξ := by rfl

/-- Every matrix $\mathcal{S}_\xi u$ is symmetric. -/
theorem isSymm_symContractRightInv3D (ξ u : Vec3) :
    (symContractRightInv3D ξ u).IsSymm := by
  ext i j
  simp only [symContractRightInv3D_def, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.add_apply, outerProd3D_apply, smul_eq_mul]
  ring

/-- Right-inverse contraction identity $(\mathcal{S}_\xi u)\,\xi = u$ for every nonzero
$\xi \in \mathbb{R}^3$. -/
theorem matAct3D_symContractRightInv3D {ξ : Vec3} (hξ : ξ ≠ 0) (u : Vec3) :
    matAct3D (symContractRightInv3D ξ u) ξ = u := by
  have hnorm_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have hnorm_ne : ‖ξ‖ ^ 2 ≠ 0 := ne_of_gt hnorm_pos
  have hnorm4 : ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2 := by ring
  have houter_act (a b : Vec3) : matAct3D (outerProd3D a b) ξ = ⟪b, ξ⟫_ℝ • a := by
    ext i
    simp only [matAct3D_apply, outerProd3D_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  have hsub (A B : Mat3) : matAct3D (A - B) ξ = matAct3D A ξ - matAct3D B ξ := by
    ext i; simp [matAct3D_apply, Fin.sum_univ_three]; ring
  have hadd (A B : Mat3) : matAct3D (A + B) ξ = matAct3D A ξ + matAct3D B ξ := by
    ext i; simp [matAct3D_apply, Fin.sum_univ_three]; ring
  have hsmul (c : ℝ) (A : Mat3) : matAct3D (c • A) ξ = c • matAct3D A ξ := by
    ext i; simp [matAct3D_apply, Fin.sum_univ_three]; ring
  rw [symContractRightInv3D_def, hsub, hsmul, hsmul, hadd, houter_act, houter_act, houter_act,
    real_inner_self_eq_norm_sq, hnorm4]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hnorm_ne]
  ring

/-- Sharpness of $\xi \ne 0$ in `matAct3D_symContractRightInv3D`: at $\xi = 0$, contraction gives
$0 \ne e_0$. -/
theorem not_matAct3D_symContractRightInv3D_zero :
    matAct3D (symContractRightInv3D 0 (basisVec3D 0)) 0 ≠ basisVec3D 0 := by
  rw [matAct3D_zero_right]
  intro h
  have h0 := congrArg (fun w : Vec3 ↦ w 0) h
  simp [basisVec3D_apply] at h0

/-! ### 5. Curl-Potential Product Rule and Volume-Preserving Coframes -/

/-- Curl of a $1$-form $f\,\nabla\psi$: for $f \in C^1$ and $\psi \in C^2$,
$\mathrm{curl}(f\,\nabla\psi)(x) = \nabla f(x) \times \nabla\psi(x)$. -/
theorem curl3D_smul_grad3D {f ψ : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hψ : ContDiffAt ℝ 2 ψ x) :
    curl3D (fun y ↦ f y • grad3D ψ y) x = cross3D (grad3D f x) (grad3D ψ x) := by
  have hdψ (j : Fin 3) : DifferentiableAt ℝ (partialDeriv3D j ψ) x := by
    rw [partialDeriv3D_def]
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3D j)).differentiableAt.comp x
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hcψ (i j : Fin 3) := partialDeriv3D_comm_c2 hψ i j
  have hcoord (j : Fin 3) :
      (fun y ↦ (f y • grad3D ψ y) j) = fun y ↦ f y * partialDeriv3D j ψ y := by
    ext y; simp [grad3D_apply]
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two, hcoord,
      partialDeriv3D_fun_mul _ hf (hdψ _), cross3D_apply_zero, cross3D_apply_one,
      cross3D_apply_two, grad3D_apply, hcψ 1 2, hcψ 2 0, hcψ 0 1] <;>
    ring

/-- Clebsch cross-gradient solenoidality: for $\phi_1, \phi_2 \in C^3$,
$\mathrm{div}(\nabla\phi_1 \times \nabla\phi_2)(x) = 0$. -/
theorem div3D_cross3D_grad3D_eq_zero {ϕ₁ ϕ₂ : Vec3 → ℝ} {x : Vec3}
    (hϕ₁ : ContDiffAt ℝ 2 ϕ₁ x) (hϕ₂ : ContDiffAt ℝ 2 ϕ₂ x) :
    div3D (fun y ↦ cross3D (grad3D ϕ₁ y) (grad3D ϕ₂ y)) x = 0 := by
  have hdgrad (ϕ : Vec3 → ℝ) (hϕ : ContDiffAt ℝ 2 ϕ x) : DifferentiableAt ℝ (grad3D ϕ) x := by
    rw [grad3D_def]
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp x
      (differentiableAt_pi.mpr fun j ↦ ?_)
    rw [partialDeriv3D_def]
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3D j)).differentiableAt.comp x
      ((hϕ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [div3D_cross3D (hdgrad ϕ₁ hϕ₁) (hdgrad ϕ₂ hϕ₂), curl3D_grad3D hϕ₁, curl3D_grad3D hϕ₂,
    inner_zero_right, inner_zero_right, sub_self]

/-- Gradient of a directional chart coordinate $y^\eta(x) = \langle \Psi(x), \eta \rangle$ equals
the $1$-form pullback $(\mathrm{D}\Psi(x))^\top \eta$. -/
theorem grad3D_inner_const {Ψ : Vec3 → Vec3} {x : Vec3} (hΨ : DifferentiableAt ℝ Ψ x)
    (η : Vec3) :
    grad3D (fun y ↦ ⟪Ψ y, η⟫_ℝ) x = pullbackOneForm3D Ψ (fun _ ↦ η) x := by
  have hd (i : Fin 3) := differentiableAt_vec_coord hΨ i
  have heq : (fun y ↦ ⟪Ψ y, η⟫_ℝ) = fun y ↦ Ψ y 0 * η 0 + Ψ y 1 * η 1 + Ψ y 2 * η 2 := by
    ext y; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply]; ring
  ext j
  rw [grad3D_apply, heq, pullbackOneForm3D_apply, matAct3D_apply]
  rw [partialDeriv3D_fun_add j (((hd 0).mul_const (η 0)).fun_add ((hd 1).mul_const (η 1)))
        ((hd 2).mul_const (η 2)),
    partialDeriv3D_fun_add j ((hd 0).mul_const (η 0)) ((hd 1).mul_const (η 1)),
    partialDeriv3D_fun_mul j (hd 0) (differentiableAt_const (η 0)),
    partialDeriv3D_fun_mul j (hd 1) (differentiableAt_const (η 1)),
    partialDeriv3D_fun_mul j (hd 2) (differentiableAt_const (η 2))]
  simp [jacobianMat3D_apply, Fin.sum_univ_three]

/-- **Volume-preserving coordinate vector identity**: if $\Psi$ is differentiable at $x$ with
$\det(\mathrm{D}\Psi(x)) = 1$, then for any $k, \nu \in \mathbb{R}^3$,
$\nabla\langle \Psi, k \rangle(x) \times \nabla\langle \Psi, \nu \rangle(x) =
(\mathrm{D}\Psi(x))^{-1}(k \times \nu)$. -/
theorem cross3D_grad3D_inner_of_det_eq_one {Ψ : Vec3 → Vec3} {x : Vec3}
    (hΨ : DifferentiableAt ℝ Ψ x) (hdet : (jacobianMat3D Ψ x).det = 1) (k ν : Vec3) :
    cross3D (grad3D (fun y ↦ ⟪Ψ y, k⟫_ℝ) x) (grad3D (fun y ↦ ⟪Ψ y, ν⟫_ℝ) x) =
      matAct3D (jacobianMat3D Ψ x)⁻¹ (cross3D k ν) := by
  have hunit : IsUnit (jacobianMat3D Ψ x).det := hdet ▸ isUnit_one
  rw [grad3D_inner_const hΨ k, grad3D_inner_const hΨ ν,
    pullbackOneForm3D_cross3D_pullbackOneForm3D hunit,
    pullbackTwoForm3D_eq_pullbackVec3D_of_det_eq_one hdet, pullbackVec3D_apply]

end VectorCalculus3D
