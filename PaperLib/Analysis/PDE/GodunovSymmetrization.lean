/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.LegendreMap
public import PaperLib.Analysis.PDE.HyperbolicRelaxation

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PaperLib.LinearAlgebra.Matrix.SylvesterFinTwo

/-!
# Godunov Symmetrization and Entropy-Hyperbolic Conservation Law Systems

Godunov's convex-entropy change of variables and Friedrichs–Lax symmetrization for
multi-dimensional first-order systems of conservation laws
$\partial_t u + \sum_{i=0}^{d-1} \partial_{x_i} f^i(u) = 0$ on open convex Euclidean state
domains $D \subseteq \mathbb{R}^m$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ConservationLaw.jacobianMat`, `PaperLib.ConservationLaw.dirFlux`,
  `PaperLib.ConservationLaw.dirJacobian`: Euclidean Jacobian matrix $Df(u)$, directional flux
  $\sum_i n_i f^i(u)$, and directional Jacobian $\sum_i n_i Df^i(u)$.
* `PaperLib.ConservationLaw.IsHyperbolicOn`: hyperbolicity of a flux family on $D$ via complete
  biorthogonal real eigensystems for every unit directional Jacobian.
* `PaperLib.ConservationLaw.IsEntropyPairOn`, `PaperLib.ConservationLaw.IsClassicalSolOn`:
  entropy–entropy-flux compatibility $D\psi^i = D\varphi \circ Df^i$ and classical $C^1$
  spacetime solutions.
* `PaperLib.ConservationLaw.godunovPotential`, `PaperLib.ConservationLaw.godunovFluxPotential`:
  the Legendre dual entropy potential $\varphi^*$ and Godunov flux potential
  $\Psi(\mathbf{w}) = \langle \mathbf{w}, f(\mathbf{u}(\mathbf{w}))\rangle -
  \psi(\mathbf{u}(\mathbf{w}))$ on `PaperLib.Convex.legendreDomain φ D`.

## Main results

* `PaperLib.ConservationLaw.isHyperbolicOn_iff_isRealDiagonalizable`,
  `PaperLib.ConservationLaw.isHyperbolicOn_iff_isSymmetrizable`: equivalences between
  hyperbolicity, real diagonalizability, and positive-definite symmetrizability of unit
  directional Jacobians.
* `PaperLib.ConservationLaw.entropy_conservation_of_sol`,
  `PaperLib.ConservationLaw.isEntropyPairOn_of_balance`,
  `PaperLib.ConservationLaw.isEntropyPairOn_of_affine_cauchy`: forward entropy conservation for
  classical $C^1$ solutions and pointwise/affine Cauchy-data converses.
* `PaperLib.ConservationLaw.gradient_godunovPotential`,
  `PaperLib.ConservationLaw.gradient_godunovFluxPotential`,
  `PaperLib.ConservationLaw.contDiffOn_godunovPotential`,
  `PaperLib.ConservationLaw.contDiffOn_godunovFluxPotential`,
  `PaperLib.ConservationLaw.hessianMat_godunovPotential`,
  `PaperLib.ConservationLaw.hessianMat_godunovFluxPotential`: $C^2$ regularity, gradients
  $\nabla \varphi^* = \mathbf{u}(\cdot)$ and $\nabla \Psi = f \circ \mathbf{u}$, and Hessian
  identities $\mathrm{Hess}\,\varphi^*(\nabla \varphi(u)) = (\mathrm{Hess}\,\varphi(u))^{-1}$ and
  $\mathrm{Hess}\,\Psi(\nabla \varphi(u)) = Df(u)\,(\mathrm{Hess}\,\varphi(u))^{-1}$.
* `PaperLib.ConservationLaw.isSymm_hessianMat_mul_jacobianMat`,
  `PaperLib.ConservationLaw.isSymm_hessianMat_mul_dirJacobian`,
  `PaperLib.ConservationLaw.isHyperbolicOn_of_entropyPair`: Friedrichs–Lax symmetrization of
  $\mathrm{Hess}\,\varphi(u)\,Df^i(u)$ and multi-dimensional hyperbolicity from a $C^2$ positive
  convex entropy pair.
* `PaperLib.ConservationLaw.exists_isHyperbolicOn_of_entropyPair`,
  `PaperLib.ConservationLaw.exists_not_isHyperbolicOn_of_posSemidef_entropyPair`: non-vacuity and
  sharpness witnesses in dimension $m = 2, d = 1$.

## References

* S. K. Godunov (1961), *An interesting class of quasi-linear systems*, Dokl. Akad. Nauk SSSR
  **139** (1961), 521–523.
* K. O. Friedrichs and P. D. Lax (1971), *Systems of Conservation Equations with a Convex
  Extension*, Proceedings of the National Academy of Sciences **68** (1971), 1686–1688,
  `doi:10.1073/pnas.68.8.1686`.
* P. D. Lax (1973), *Hyperbolic Systems of Conservation Laws and the Mathematical Theory of Shock
  Waves*, Society for Industrial and Applied Mathematics, `doi:10.1137/1.9781611970562`.
* A. Harten (1983), *On the symmetric form of systems of conservation laws with entropy*, Journal
  of Computational Physics **49** (1983), 151–164, `doi:10.1016/0021-9991(83)90118-3`.

## Tags

conservation laws, Godunov symmetrization, Friedrichs–Lax, entropy pair, hyperbolicity
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Matrix

namespace PaperLib

namespace ConservationLaw

/-! ### Section 1: Euclidean Jacobians, Multi-Dimensional Systems, and Entropy Pairs -/

section SystemsAndEntropy

private lemma euclidean_eq_sum_single {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ k : Fin m, v.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Euclidean Jacobian matrix $(Df(u))_{jk} = \partial_{u_k} f_j(u)$ for a map
$f : \mathbb{R}^m \to \mathbb{R}^m$ at $u \in \mathbb{R}^m$. -/
noncomputable def jacobianMat {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦ (fderiv ℝ f u (EuclideanSpace.single k 1)).ofLp j

theorem jacobianMat_def {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin m)) :
    jacobianMat f u =
      Matrix.of fun j k ↦ (fderiv ℝ f u (EuclideanSpace.single k 1)).ofLp j := by
  rw [jacobianMat]

@[simp, grind =]
theorem jacobianMat_apply {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin m)) (j k : Fin m) :
    jacobianMat f u j k = (fderiv ℝ f u (EuclideanSpace.single k 1)).ofLp j := by
  rw [jacobianMat]; rfl

/-- Coordinate action of `jacobianMat f u` on `v.ofLp` equals `(fderiv ℝ f u v).ofLp`. -/
theorem jacobianMat_mulVec_ofLp {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u v : EuclideanSpace ℝ (Fin m)) :
    jacobianMat f u *ᵥ v.ofLp = (fderiv ℝ f u v).ofLp := by
  ext j; rw [Matrix.mulVec, dotProduct]
  change ∑ k : Fin m, jacobianMat f u j k * v.ofLp k =
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (fderiv ℝ f u v)
  conv_rhs => rw [euclidean_eq_sum_single v, map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, jacobianMat_apply]; exact mul_comm _ (v.ofLp k)

/-- Chain rule for `jacobianMat`: $D(f \circ g)(u) = Df(g(u))\,Dg(u)$. -/
theorem jacobianMat_comp {m : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u : EuclideanSpace ℝ (Fin m)} (hf : DifferentiableAt ℝ f (g u))
    (hg : DifferentiableAt ℝ g u) :
    jacobianMat (f ∘ g) u = jacobianMat f (g u) * jacobianMat g u := by
  ext j k
  have h1 : (jacobianMat (f ∘ g) u *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp) j =
      ((jacobianMat f (g u) * jacobianMat g u) *ᵥ
        (EuclideanSpace.single k (1 : ℝ)).ofLp) j := by
    rw [jacobianMat_mulVec_ofLp, fderiv_comp u hf hg, ContinuousLinearMap.comp_apply,
      ← jacobianMat_mulVec_ofLp, ← jacobianMat_mulVec_ofLp, Matrix.mulVec_mulVec]
  simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single] using h1

/-- When $\varphi$ is $C^2$ at $u$, `jacobianMat (gradient φ) u` equals `Convex.hessianMat φ u`.
-/
theorem jacobianMat_gradient {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} (hφ : ContDiffAt ℝ 2 φ u) :
    jacobianMat (gradient φ) u = Convex.hessianMat φ u := by
  ext j k
  rw [jacobianMat_apply, Convex.ofLp_fderiv_gradient_eq_hessianMat_mulVec hφ]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

/-- Directional flux $\sum_{i=0}^{d-1} n_i f^i(u)$ for a flux family `f` in direction
$n \in \mathbb{R}^d$. -/
def dirFlux {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (n : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin d, n.ofLp i • f i u

theorem dirFlux_def {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (n : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    dirFlux f n u = ∑ i : Fin d, n.ofLp i • f i u := by
  rw [dirFlux]

@[simp, grind =]
theorem dirFlux_apply {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (n : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (dirFlux f n u).ofLp j = ∑ i : Fin d, n.ofLp i * (f i u).ofLp j := by
  rw [dirFlux]; simp [Finset.sum_apply, smul_eq_mul]

/-- Directional Jacobian matrix $\sum_{i=0}^{d-1} n_i\,Df^i(u)$ in direction
$n \in \mathbb{R}^d$ at state $u \in \mathbb{R}^m$. -/
noncomputable def dirJacobian {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (n : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑ i : Fin d, n.ofLp i • jacobianMat (f i) u

theorem dirJacobian_def {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (n : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    dirJacobian f n u = ∑ i : Fin d, n.ofLp i • jacobianMat (f i) u := by
  rw [dirJacobian]

@[grind =]
theorem dirJacobian_apply {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (n : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) (j k : Fin m) :
    dirJacobian f n u j k = ∑ i : Fin d, n.ofLp i * jacobianMat (f i) u j k := by
  rw [dirJacobian_def, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.smul_apply, smul_eq_mul]

/-- When every flux `f i` is differentiable at `u`, `dirJacobian f n u` equals
`jacobianMat (dirFlux f n) u`. -/
theorem dirJacobian_eq_jacobianMat_dirFlux {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (n : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m))
    (hf : ∀ i : Fin d, DifferentiableAt ℝ (f i) u) :
    dirJacobian f n u = jacobianMat (dirFlux f n) u := by
  have hfd : HasFDerivAt (dirFlux f n)
      (∑ i : Fin d, n.ofLp i • fderiv ℝ (f i) u) u := by
    have heq : dirFlux f n = fun v ↦ ∑ i : Fin d, n.ofLp i • f i v := by
      ext v j; exact congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp j) (dirFlux_def f n v)
    rw [heq]; exact HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasFDerivAt.const_smul (n.ofLp i)
  ext j k; rw [dirJacobian_apply, jacobianMat_apply, hfd.fderiv]
  simp [Finset.sum_apply, smul_eq_mul]

/-- Hyperbolicity of flux family `f` on `D`: for every state `u ∈ D` and unit direction
`‖n‖ = 1`, `dirJacobian f n u` admits a complete biorthogonal real eigensystem
`L * R = 1` and `dirJacobian f n u = R * Matrix.diagonal lam * L`. -/
def IsHyperbolicOn {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ u ∈ D, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
    ∃ (lam : Fin m → ℝ) (L R : Matrix (Fin m) (Fin m) ℝ),
      L * R = 1 ∧ dirJacobian f n u = R * Matrix.diagonal lam * L

theorem isHyperbolicOn_def {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m))) :
    IsHyperbolicOn f D =
      (∀ u ∈ D, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        ∃ (lam : Fin m → ℝ) (L R : Matrix (Fin m) (Fin m) ℝ),
          L * R = 1 ∧ dirJacobian f n u = R * Matrix.diagonal lam * L) := by
  rw [IsHyperbolicOn]

@[grind =]
theorem isHyperbolicOn_iff {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m))) :
    IsHyperbolicOn f D ↔
      ∀ u ∈ D, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        ∃ (lam : Fin m → ℝ) (L R : Matrix (Fin m) (Fin m) ℝ),
          L * R = 1 ∧ dirJacobian f n u = R * Matrix.diagonal lam * L := by
  exact Iff.rfl

/-- A real square matrix admits a complete biorthogonal real eigensystem `L * R = 1`,
`A = R * Matrix.diagonal lam * L` if and only if `A.IsRealDiagonalizable`. -/
theorem exists_eigendecomp_iff_isRealDiagonalizable {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (∃ (lam : Fin m → ℝ) (L R : Matrix (Fin m) (Fin m) ℝ),
      L * R = 1 ∧ A = R * Matrix.diagonal lam * L) ↔ A.IsRealDiagonalizable := by
  constructor
  · rintro ⟨lam, L, R, hLR, hA⟩
    have hdet : R.det * L.det = 1 := by
      simpa [Matrix.det_mul, mul_comm] using congrArg Matrix.det hLR
    have hR : IsUnit R.det := isUnit_iff_exists_inv.mpr ⟨L.det, hdet⟩
    have hRinv : R⁻¹ = L := Matrix.inv_eq_left_inv hLR
    refine ⟨R, lam, hR, ?_⟩
    rw [hRinv, hA]
    calc L * (R * Matrix.diagonal lam * L) * R
        = (L * R) * Matrix.diagonal lam * (L * R) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hLR, Matrix.one_mul, Matrix.mul_one]
  · rintro ⟨V, d, hV, hdiag⟩
    refine ⟨d, V⁻¹, V, Matrix.nonsing_inv_mul V hV, ?_⟩
    calc A = (V * V⁻¹) * A * (V * V⁻¹) := by
          rw [Matrix.mul_nonsing_inv V hV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (V⁻¹ * A * V) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d * V⁻¹ := by rw [hdiag]

/-- Equivalence between `IsHyperbolicOn f D` and real diagonalizability of every unit
directional Jacobian `dirJacobian f n u` on `D`. -/
theorem isHyperbolicOn_iff_isRealDiagonalizable {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m))) :
    IsHyperbolicOn f D ↔
      ∀ u ∈ D, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        (dirJacobian f n u).IsRealDiagonalizable :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun n _ ↦
    exists_eigendecomp_iff_isRealDiagonalizable (dirJacobian f n _)

/-- Equivalence between `IsHyperbolicOn f D` and symmetrizability of every unit directional
Jacobian `dirJacobian f n u` on `D`. -/
theorem isHyperbolicOn_iff_isSymmetrizable {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m))) :
    IsHyperbolicOn f D ↔
      ∀ u ∈ D, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        PaperLib.Matrix.IsPosDefSymmetrizable (dirJacobian f n u) := by
  rw [isHyperbolicOn_iff_isRealDiagonalizable]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    PaperLib.Matrix.isSymmetrizable_iff_isRealDiagonalizable.symm

/-- Entropy–entropy-flux compatibility for `(φ, ψ)` with respect to `f` on `D`:
$D\psi^i(u) = D\varphi(u) \circ Df^i(u)$ for all $i$ and $u \in D$. -/
def IsEntropyPairOn {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ i : Fin d, ∀ u ∈ D, fderiv ℝ (ψ i) u = (fderiv ℝ φ u).comp (fderiv ℝ (f i) u)

theorem isEntropyPairOn_def {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsEntropyPairOn f D φ ψ =
      (∀ i : Fin d, ∀ u ∈ D,
        fderiv ℝ (ψ i) u = (fderiv ℝ φ u).comp (fderiv ℝ (f i) u)) := by
  rw [IsEntropyPairOn]

@[grind =]
theorem isEntropyPairOn_iff {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsEntropyPairOn f D φ ψ ↔
      ∀ i : Fin d, ∀ u ∈ D,
        fderiv ℝ (ψ i) u = (fderiv ℝ φ u).comp (fderiv ℝ (f i) u) := by
  exact Iff.rfl

private lemma fderiv_eq_toDual_gradient {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} :
    fderiv ℝ g u =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (gradient g u) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := by
  ext v
  change fderiv ℝ g u v =
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ g u))) v
  rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).apply_symm_apply]

/-- Matrix–gradient formulation of entropy compatibility:
$(Df^i(u))^\top \nabla \varphi(u) = \nabla \psi^i(u)$ for all $i$ and $u \in D$. -/
theorem isEntropyPairOn_iff_jacobianMat_transpose_mulVec {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsEntropyPairOn f D φ ψ ↔
      ∀ i : Fin d, ∀ u ∈ D,
        (jacobianMat (f i) u)ᵀ *ᵥ (gradient φ u).ofLp = (gradient (ψ i) u).ofLp := by
  have hpt : ∀ (i : Fin d) (u : EuclideanSpace ℝ (Fin m)),
      fderiv ℝ (ψ i) u = (fderiv ℝ φ u).comp (fderiv ℝ (f i) u) ↔
        (jacobianMat (f i) u)ᵀ *ᵥ (gradient φ u).ofLp = (gradient (ψ i) u).ofLp := by
    intro i u
    have hcomp : ∀ k : Fin m,
        ((jacobianMat (f i) u)ᵀ *ᵥ (gradient φ u).ofLp) k =
          ((fderiv ℝ φ u).comp (fderiv ℝ (f i) u)) (EuclideanSpace.single k 1) := by
      intro k; rw [Matrix.mulVec, dotProduct]
      have hgrad : ((fderiv ℝ φ u).comp (fderiv ℝ (f i) u)) (EuclideanSpace.single k 1) =
          ⟪gradient φ u, fderiv ℝ (f i) u (EuclideanSpace.single k 1)⟫_ℝ := by
        rw [ContinuousLinearMap.comp_apply, fderiv_eq_toDual_gradient,
          InnerProductSpace.toDual_apply_apply]
      have hsum := euclidean_eq_sum_single (fderiv ℝ (f i) u (EuclideanSpace.single k 1))
      rw [hgrad]; conv_rhs => rw [hsum]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, Matrix.transpose_apply, jacobianMat_apply,
        EuclideanSpace.inner_single_right]
      simp [mul_comm]
    have hrhs : ∀ k : Fin m,
        (gradient (ψ i) u).ofLp k = fderiv ℝ (ψ i) u (EuclideanSpace.single k 1) := fun k ↦ by
      rw [fderiv_eq_toDual_gradient, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_right]; simp
    refine ⟨fun heq ↦ by ext k; rw [hcomp k, hrhs k, heq], fun hvec ↦ ?_⟩
    ext v; rw [euclidean_eq_sum_single v, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, ← hrhs k, ← hcomp k, hvec]
  simp only [isEntropyPairOn_iff, hpt]

/-- Classical $C^1$ spacetime solution predicate for $\partial_t u + \sum_{i=0}^{d-1}
\partial_{x_i} f^i(u) = 0$ on $\Omega$ with values in `D`. -/
def IsClassicalSolOn {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧ (∀ p ∈ Ω, u p ∈ D) ∧
    ∀ p ∈ Ω, deriv (fun s ↦ u (s, p.2)) p.1 +
      ∑ i : Fin d,
        fderiv ℝ (fun y ↦ f i (u (p.1, y))) p.2 (EuclideanSpace.single i 1) = 0

theorem isClassicalSolOn_def {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    IsClassicalSolOn f D u Ω =
      (ContDiffOn ℝ 1 u Ω ∧ (∀ p ∈ Ω, u p ∈ D) ∧
        ∀ p ∈ Ω, deriv (fun s ↦ u (s, p.2)) p.1 +
          ∑ i : Fin d,
            fderiv ℝ (fun y ↦ f i (u (p.1, y))) p.2 (EuclideanSpace.single i 1) = 0) := by
  rw [IsClassicalSolOn]

@[grind =]
theorem isClassicalSolOn_iff {m d : ℕ}
    (f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) :
    IsClassicalSolOn f D u Ω ↔
      ContDiffOn ℝ 1 u Ω ∧ (∀ p ∈ Ω, u p ∈ D) ∧
        ∀ p ∈ Ω, deriv (fun s ↦ u (s, p.2)) p.1 +
          ∑ i : Fin d,
            fderiv ℝ (fun y ↦ f i (u (p.1, y))) p.2 (EuclideanSpace.single i 1) = 0 := by
  exact Iff.rfl

/-- **Forward entropy conservation**: every classical $C^1$ solution $u$ of `f` on open $\Omega$
with values in open `D` satisfies $\partial_t(\varphi \circ u) + \sum_{i=0}^{d-1}
\partial_{x_i}(\psi^i \circ u) = 0$ on $\Omega$ whenever $(\varphi, \psi)$ is an
entropy–entropy-flux pair on `D`. -/
theorem entropy_conservation_of_sol {m d : ℕ}
    {f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hsol : IsClassicalSolOn f D u Ω)
    (hf : ∀ i : Fin d, DifferentiableOn ℝ (f i) D)
    (hφ : DifferentiableOn ℝ φ D)
    (hψ : ∀ i : Fin d, DifferentiableOn ℝ (ψ i) D)
    (hD_open : IsOpen D) (hep : IsEntropyPairOn f D φ ψ) :
    ∀ p ∈ Ω,
      deriv (fun s ↦ φ (u (s, p.2))) p.1 +
        ∑ i : Fin d,
          fderiv ℝ (fun y ↦ ψ i (u (p.1, y))) p.2 (EuclideanSpace.single i 1) = 0 := by
  rcases hsol with ⟨hu_cd, hu_dom, hpde⟩; rintro ⟨t, x⟩ hp
  have hu_at := (hu_cd.differentiableOn one_ne_zero (t, x) hp).differentiableAt (hΩ.mem_nhds hp)
  have hut_at : DifferentiableAt ℝ (fun s ↦ u (s, x)) t :=
    hu_at.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hux_at : DifferentiableAt ℝ (fun y ↦ u (t, y)) x :=
    hu_at.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hv₀ : u (t, x) ∈ D := hu_dom (t, x) hp
  have hφt := ((hφ _ hv₀).differentiableAt (hD_open.mem_nhds hv₀)).hasFDerivAt.comp_hasDerivAt t
    hut_at.hasDerivAt
  have hfx : ∀ i : Fin d, fderiv ℝ (fun y ↦ f i (u (t, y))) x =
      (fderiv ℝ (f i) (u (t, x))).comp (fderiv ℝ (fun y ↦ u (t, y)) x) := fun i ↦
    fderiv_comp x ((hf i _ hv₀).differentiableAt (hD_open.mem_nhds hv₀)) hux_at
  have hψx : ∀ i : Fin d, fderiv ℝ (fun y ↦ ψ i (u (t, y))) x =
      (fderiv ℝ (ψ i) (u (t, x))).comp (fderiv ℝ (fun y ↦ u (t, y)) x) := fun i ↦
    fderiv_comp x ((hψ i _ hv₀).differentiableAt (hD_open.mem_nhds hv₀)) hux_at
  have hut_eq : deriv (fun s ↦ u (s, x)) t =
      -∑ i : Fin d, fderiv ℝ (f i) (u (t, x))
          (fderiv ℝ (fun y ↦ u (t, y)) x (EuclideanSpace.single i 1)) :=
    (eq_neg_of_add_eq_zero_left (hpde (t, x) hp)).trans (by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hfx i, ContinuousLinearMap.comp_apply])
  dsimp only
  rw [show (fun s ↦ φ (u (s, x))) = φ ∘ fun s ↦ u (s, x) from rfl, hφt.deriv, hut_eq,
    map_neg, map_sum]
  have hsum_eq :
      ∑ i : Fin d, fderiv ℝ φ (u (t, x)) (fderiv ℝ (f i) (u (t, x))
          (fderiv ℝ (fun y ↦ u (t, y)) x (EuclideanSpace.single i 1))) =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ ψ i (u (t, y))) x (EuclideanSpace.single i 1) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hψx i, ContinuousLinearMap.comp_apply, hep i (u (t, x)) hv₀,
        ContinuousLinearMap.comp_apply]
  rw [hsum_eq, neg_add_cancel]

/-- **Pointwise Cauchy-gradient converse for entropy compatibility**. -/
theorem isEntropyPairOn_of_balance {m d : ℕ}
    {f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    (hbal : ∀ u ∈ D, ∀ v : Fin d → EuclideanSpace ℝ (Fin m),
      fderiv ℝ φ u (-∑ i : Fin d, fderiv ℝ (f i) u (v i)) +
        ∑ i : Fin d, fderiv ℝ (ψ i) u (v i) = 0) :
    IsEntropyPairOn f D φ ψ := by
  classical
  intro i u hu; ext w
  have h := hbal u hu (fun j ↦ if j = i then w else 0)
  have hs1 : (∑ j : Fin d, fderiv ℝ (f j) u (if j = i then w else 0)) =
      fderiv ℝ (f i) u w := by rw [Finset.sum_eq_single i] <;> simp_all
  have hs2 : (∑ j : Fin d, fderiv ℝ (ψ j) u (if j = i then w else 0)) =
      fderiv ℝ (ψ i) u w := by rw [Finset.sum_eq_single i] <;> simp_all
  rw [hs1, hs2, map_neg] at h
  exact eq_of_neg_add_eq_zero h |>.symm

/-- **Affine Cauchy-data PDE converse for entropy compatibility**: if for every
$u_0 \in D$ and spatial gradient family $v$, the affine state
$u(t, x) = u_0 + t (-\sum_i Df^i(u_0)\,v_i) + \sum_i x_i v_i$ satisfies scalar entropy
balance at $(0, 0)$, then `IsEntropyPairOn f D φ ψ` holds. -/
theorem isEntropyPairOn_of_affine_cauchy {m d : ℕ}
    {f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ∀ u ∈ D, DifferentiableAt ℝ φ u)
    (hψ : ∀ i : Fin d, ∀ u ∈ D, DifferentiableAt ℝ (ψ i) u)
    (hcauchy : ∀ u₀ ∈ D, ∀ v : Fin d → EuclideanSpace ℝ (Fin m),
      let u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
        fun p ↦ u₀ + p.1 • (-∑ i : Fin d, fderiv ℝ (f i) u₀ (v i)) +
          ∑ i : Fin d, p.2.ofLp i • v i
      deriv (fun s ↦ φ (u (s, 0))) 0 +
        ∑ i : Fin d, fderiv ℝ (fun y ↦ ψ i (u (0, y))) 0 (EuclideanSpace.single i 1) = 0) :
    IsEntropyPairOn f D φ ψ := by
  refine isEntropyPairOn_of_balance fun u₀ hu₀ v ↦ ?_
  let u_t : EuclideanSpace ℝ (Fin m) := -∑ i : Fin d, fderiv ℝ (f i) u₀ (v i)
  let u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ u₀ + p.1 • u_t + ∑ i : Fin d, p.2.ofLp i • v i
  have h0 : u (0, 0) = u₀ := by simp [u]
  have ht_deriv : HasDerivAt (fun s ↦ u (s, 0)) u_t 0 := by
    rw [show (fun s : ℝ ↦ u (s, 0)) = fun s ↦ u₀ + s • u_t from by ext s j; simp [u]]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u_t).const_add u₀
  have hφt := HasFDerivAt.comp_hasDerivAt 0 (by simpa [h0] using (hφ u₀ hu₀).hasFDerivAt) ht_deriv
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ∑ i : Fin d, (EuclideanSpace.proj i).smulRight (v i)
  have hx_fderiv : HasFDerivAt (fun y ↦ u (0, y)) L 0 := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ u (0, y)) = fun y ↦ u₀ + L y from by
      ext y j; simp [u, L, Finset.sum_apply, smul_eq_mul]]
    exact L.hasFDerivAt.const_add u₀
  have hψx : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ ψ i (u (0, y))) 0 (EuclideanSpace.single i 1) =
        fderiv ℝ (ψ i) u₀ (v i) := fun i ↦ by
    have hc := HasFDerivAt.comp 0 (by simpa [h0] using (hψ i u₀ hu₀).hasFDerivAt) hx_fderiv
    have hLi : L (EuclideanSpace.single i 1) = v i := by
      simp [L, ContinuousLinearMap.smulRight_apply]
    rw [show (fun y ↦ ψ i (u (0, y))) = ψ i ∘ fun y ↦ u (0, y) from rfl,
      hc.fderiv, ContinuousLinearMap.comp_apply, hLi]
  have hbal := hcauchy u₀ hu₀ v
  change deriv (fun s ↦ φ (u (s, 0))) 0 +
      ∑ i : Fin d, fderiv ℝ (fun y ↦ ψ i (u (0, y))) 0 (EuclideanSpace.single i 1) = 0 at hbal
  rw [show (fun s ↦ φ (u (s, 0))) = φ ∘ fun s ↦ u (s, 0) from rfl, hφt.deriv] at hbal
  simpa [u_t, hψx] using hbal

end SystemsAndEntropy

/-! ### Section 2: Godunov Potentials, Regularity, Gradients, and Hessians -/

section GodunovPotentials

variable {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
  {φ : EuclideanSpace ℝ (Fin m) → ℝ}
  {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {ψ : EuclideanSpace ℝ (Fin m) → ℝ}

/-- Godunov entropy potential $\varphi^*(\mathbf{w}) = \mathrm{legendreTransform}\,\varphi\,D\,
\mathbf{w}$. -/
noncomputable def godunovPotential (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Convex.legendreTransform φ D w

theorem godunovPotential_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) :
    godunovPotential φ D = Convex.legendreTransform φ D := by
  ext w; rw [godunovPotential]

@[grind =]
theorem godunovPotential_apply (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) :
    godunovPotential φ D w = Convex.legendreTransform φ D w := by
  rw [godunovPotential]

/-- Godunov flux potential $\Psi(\mathbf{w}) = \langle \mathbf{w}, f(\mathbf{u}(\mathbf{w}))
\rangle - \psi(\mathbf{u}(\mathbf{w}))$ associated with `(φ, ψ)` and flux `f` on `D`. -/
noncomputable def godunovFluxPotential (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪w, f (Convex.legendreInvMap φ D w)⟫_ℝ - ψ (Convex.legendreInvMap φ D w)

theorem godunovFluxPotential_def (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    godunovFluxPotential φ D f ψ w =
      ⟪w, f (Convex.legendreInvMap φ D w)⟫_ℝ - ψ (Convex.legendreInvMap φ D w) := by
  rw [godunovFluxPotential]

@[grind =]
theorem godunovFluxPotential_apply (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    godunovFluxPotential φ D f ψ w =
      ⟪w, f (Convex.legendreInvMap φ D w)⟫_ℝ - ψ (Convex.legendreInvMap φ D w) := by
  rw [godunovFluxPotential]

/-- Evaluation of `godunovFluxPotential φ D f ψ` at `gradient φ u` for `u ∈ D`. -/
theorem godunovFluxPotential_apply_gradient (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    godunovFluxPotential φ D f ψ (gradient φ u) = ⟪gradient φ u, f u⟫_ℝ - ψ u := by
  rw [godunovFluxPotential_def, ← Convex.legendreMap_apply φ u,
    Convex.legendreInvMap_legendreMap hD_open hD_conv hφ hsc hu]

/-- Gradient existence for `godunovPotential φ D` on `Convex.legendreDomain φ D`. -/
theorem hasGradientAt_godunovPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Convex.legendreDomain φ D) :
    HasGradientAt (godunovPotential φ D) (Convex.legendreInvMap φ D w) w := by
  rw [godunovPotential_def]; exact Convex.hasGradientAt_legendreTransform hD_open hD_conv hφ hpos hw

/-- Gradient identity $\nabla \varphi^*(\mathbf{w}) = \mathbf{u}(\mathbf{w})$ on
`Convex.legendreDomain φ D`. -/
theorem gradient_godunovPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Convex.legendreDomain φ D) :
    gradient (godunovPotential φ D) w = Convex.legendreInvMap φ D w :=
  (hasGradientAt_godunovPotential hD_open hD_conv hφ hpos hw).gradient

/-- Fréchet derivative of `godunovFluxPotential φ D f ψ` on `Convex.legendreDomain φ D`. -/
theorem hasFDerivAt_godunovFluxPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ContDiffOn ℝ 2 f D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hep : ∀ u ∈ D, fderiv ℝ ψ u = (fderiv ℝ φ u).comp (fderiv ℝ f u))
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Convex.legendreDomain φ D) :
    HasFDerivAt (godunovFluxPotential φ D f ψ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (f (Convex.legendreInvMap φ D w)) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) w := by
  obtain ⟨u, hu, huw⟩ := (Convex.mem_legendreDomain_iff φ D w).mp hw
  have hsc := Convex.strictConvexOn_of_isPosConvexOn hD_open hD_conv hφ hpos
  have hinv_u : Convex.legendreInvMap φ D w = u := by
    rw [← huw, ← Convex.legendreMap_apply φ u]
    exact Convex.legendreInvMap_legendreMap hD_open hD_conv (hφ.differentiableOn two_ne_zero)
      hsc hu
  have hstr_inv := Convex.hasStrictFDerivAt_legendreInvMap hD_open hD_conv hφ hpos hu
  rw [huw] at hstr_inv
  have hfd_f_comp := HasFDerivAt.comp w (by simpa [hinv_u] using
    ((hf.differentiableOn two_ne_zero u hu).differentiableAt (hD_open.mem_nhds hu)).hasFDerivAt)
    hstr_inv.hasFDerivAt
  have hfd_inner := ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt
    (x := w)).inner ℝ hfd_f_comp
  have hfd_ψ_comp := HasFDerivAt.comp w (by simpa [hinv_u] using
    ((hψ.differentiableOn two_ne_zero u hu).differentiableAt (hD_open.mem_nhds hu)).hasFDerivAt)
    hstr_inv.hasFDerivAt
  have hgp_eq : godunovFluxPotential φ D f ψ =
      (fun t ↦ ⟪t, f (Convex.legendreInvMap φ D t)⟫_ℝ) -
        (fun t ↦ ψ (Convex.legendreInvMap φ D t)) := by
    ext t; exact godunovFluxPotential_def φ D f ψ t
  rw [hgp_eq]; refine (hfd_inner.sub hfd_ψ_comp).congr_fderiv ?_; ext y
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Function.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, hinv_u,
    InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hep u hu, ContinuousLinearMap.comp_apply, fderiv_eq_toDual_gradient,
    InnerProductSpace.toDual_apply_apply, huw, real_inner_comm]
  ring

/-- Gradient existence for `godunovFluxPotential φ D f ψ` on `Convex.legendreDomain φ D`. -/
theorem hasGradientAt_godunovFluxPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ContDiffOn ℝ 2 f D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hep : ∀ u ∈ D, fderiv ℝ ψ u = (fderiv ℝ φ u).comp (fderiv ℝ f u))
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Convex.legendreDomain φ D) :
    HasGradientAt (godunovFluxPotential φ D f ψ) (f (Convex.legendreInvMap φ D w)) w :=
  hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_godunovFluxPotential hD_open hD_conv hφ hpos hf hψ hep hw)

/-- Gradient identity $\nabla_{\mathbf{w}} \Psi(\mathbf{w}) = f(\mathbf{u}(\mathbf{w}))$ on
`Convex.legendreDomain φ D`. -/
theorem gradient_godunovFluxPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ContDiffOn ℝ 2 f D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hep : ∀ u ∈ D, fderiv ℝ ψ u = (fderiv ℝ φ u).comp (fderiv ℝ f u))
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Convex.legendreDomain φ D) :
    gradient (godunovFluxPotential φ D f ψ) w = f (Convex.legendreInvMap φ D w) :=
  (hasGradientAt_godunovFluxPotential hD_open hD_conv hφ hpos hf hψ hep hw).gradient

/-- $C^2$ regularity of `godunovPotential φ D` on `Convex.legendreDomain φ D`. -/
theorem contDiffOn_godunovPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ) :
    ContDiffOn ℝ 2 (godunovPotential φ D) (Convex.legendreDomain φ D) := by
  rw [godunovPotential_def]; exact Convex.contDiffOn_legendreTransform hD_open hD_conv hφ hpos

/-- $C^2$ regularity of `godunovFluxPotential φ D f ψ` on `Convex.legendreDomain φ D`. -/
theorem contDiffOn_godunovFluxPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ContDiffOn ℝ 2 f D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hep : ∀ u ∈ D, fderiv ℝ ψ u = (fderiv ℝ φ u).comp (fderiv ℝ f u)) :
    ContDiffOn ℝ 2 (godunovFluxPotential φ D f ψ) (Convex.legendreDomain φ D) := by
  have hopen := Convex.isOpen_legendreDomain hD_open hφ hpos
  rw [hopen.contDiffOn_iff]; intro w hw
  rw [show (2 : WithTop ℕ∞) = ↑(1 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  let S : EuclideanSpace ℝ (Fin m) →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).toLinearEquiv.toContinuousLinearEquiv
  refine ⟨fun z ↦ S (f (Convex.legendreInvMap φ D z)),
    ⟨Convex.legendreDomain φ D, hopen.mem_nhds hw, fun z hz ↦
      hasFDerivAt_godunovFluxPotential hD_open hD_conv hφ hpos hf hψ hep hz⟩, ?_⟩
  have hinv_at := (Convex.contDiffOn_legendreInvMap hD_open hD_conv hφ hpos w hw).contDiffAt
    (hopen.mem_nhds hw)
  have hmem := Convex.legendreInvMap_mem hw
  have hf_at : ContDiffAt ℝ 1 f (Convex.legendreInvMap φ D w) :=
    ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) _ hmem).contDiffAt (hD_open.mem_nhds hmem)
  exact ((S.contDiff.contDiffAt (x := f (Convex.legendreInvMap φ D w))).comp _ hf_at).comp w
    hinv_at

/-- Inverse Hessian identity for `godunovPotential φ D`:
$\mathrm{Hess}\,\varphi^*(\nabla\varphi(u)) = (\mathrm{Hess}\,\varphi(u))^{-1}$. -/
theorem hessianMat_godunovPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    Convex.hessianMat (godunovPotential φ D) (gradient φ u) = (Convex.hessianMat φ u)⁻¹ := by
  rw [godunovPotential_def]; exact Convex.hessianMat_legendreTransform hD_open hD_conv hφ hpos hu

/-- Exact Hessian formula for `godunovFluxPotential`:
$\mathrm{Hess}\,\Psi(\nabla\varphi(u)) = Df(u)\,(\mathrm{Hess}\,\varphi(u))^{-1}$. -/
theorem hessianMat_godunovFluxPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ContDiffOn ℝ 2 f D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hep : ∀ z ∈ D, fderiv ℝ ψ z = (fderiv ℝ φ z).comp (fderiv ℝ f z))
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    Convex.hessianMat (godunovFluxPotential φ D f ψ) (gradient φ u) =
      jacobianMat f u * (Convex.hessianMat φ u)⁻¹ := by
  have hopen := Convex.isOpen_legendreDomain hD_open hφ hpos
  have hw : gradient φ u ∈ Convex.legendreDomain φ D :=
    (Convex.mem_legendreDomain_iff φ D (gradient φ u)).mpr ⟨u, hu, rfl⟩
  have hΨ_at := (contDiffOn_godunovFluxPotential hD_open hD_conv hφ hpos hf hψ hep _ hw).contDiffAt
    (hopen.mem_nhds hw)
  have hev : gradient (godunovFluxPotential φ D f ψ) =ᶠ[𝓝 (gradient φ u)]
      fun z ↦ f (Convex.legendreInvMap φ D z) :=
    Filter.Eventually.mono (hopen.mem_nhds hw) fun z hz ↦
      gradient_godunovFluxPotential hD_open hD_conv hφ hpos hf hψ hep hz
  have hinv_u : Convex.legendreInvMap φ D (gradient φ u) = u := by
    rw [← Convex.legendreMap_apply φ u]
    exact Convex.legendreInvMap_legendreMap hD_open hD_conv (hφ.differentiableOn two_ne_zero)
      (Convex.strictConvexOn_of_isPosConvexOn hD_open hD_conv hφ hpos) hu
  have hf_at := (hf.differentiableOn two_ne_zero u hu).differentiableAt (hD_open.mem_nhds hu)
  have hfd_comp : HasFDerivAt (fun z ↦ f (Convex.legendreInvMap φ D z)) ((fderiv ℝ f u).comp
      ((Convex.hessianCLE (hφ.contDiffAt (hD_open.mem_nhds hu))
        (Convex.isPosConvexOn_iff.mp hpos u hu)).symm :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) (gradient φ u) :=
    HasFDerivAt.comp (gradient φ u) (by simpa [hinv_u] using hf_at.hasFDerivAt)
      (Convex.hasStrictFDerivAt_legendreInvMap hD_open hD_conv hφ hpos hu).hasFDerivAt
  have hfderiv_eq : fderiv ℝ (gradient (godunovFluxPotential φ D f ψ)) (gradient φ u) =
      (fderiv ℝ f u).comp ((Convex.hessianCLE (hφ.contDiffAt (hD_open.mem_nhds hu))
        (Convex.isPosConvexOn_iff.mp hpos u hu)).symm :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) := by
    rw [hev.fderiv_eq, hfd_comp.fderiv]
  ext i j
  have hv := congrFun (congrArg WithLp.ofLp
    (congrArg (fun g : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) ↦
      g (EuclideanSpace.single j 1)) hfderiv_eq)) i
  rw [Convex.ofLp_fderiv_gradient_eq_hessianMat_mulVec hΨ_at, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← jacobianMat_mulVec_ofLp,
    Convex.ofLp_hessianCLE_symm_apply (hφ.contDiffAt (hD_open.mem_nhds hu))
      (Convex.isPosConvexOn_iff.mp hpos u hu),
    Matrix.mulVec_mulVec] at hv
  have hmul : ∀ (A : Matrix (Fin m) (Fin m) ℝ),
      (A *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = A i j := fun A ↦ by
    rw [Matrix.mulVec, dotProduct]
    change ∑ k : Fin m, A i k * (EuclideanSpace.single j (1 : ℝ)).ofLp k = A i j
    simp [EuclideanSpace.single]
  rwa [hmul, hmul] at hv

/-- Symmetry of $Df(u)\,(\mathrm{Hess}\,\varphi(u))^{-1}$ as the Hessian of
`godunovFluxPotential`. -/
theorem isSymm_hessianMat_godunovFluxPotential (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ContDiffOn ℝ 2 f D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hep : ∀ z ∈ D, fderiv ℝ ψ z = (fderiv ℝ φ z).comp (fderiv ℝ f z))
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    (jacobianMat f u * (Convex.hessianMat φ u)⁻¹).IsSymm := by
  have hopen := Convex.isOpen_legendreDomain hD_open hφ hpos
  have hw : gradient φ u ∈ Convex.legendreDomain φ D :=
    (Convex.mem_legendreDomain_iff φ D (gradient φ u)).mpr ⟨u, hu, rfl⟩
  have hΨ_at := (contDiffOn_godunovFluxPotential hD_open hD_conv hφ hpos hf hψ hep _ hw).contDiffAt
    (hopen.mem_nhds hw)
  rw [← hessianMat_godunovFluxPotential hD_open hD_conv hφ hpos hf hψ hep hu]
  exact Convex.hessianMat_isSymm hΨ_at

end GodunovPotentials

/-! ### Section 3: Friedrichs–Lax Symmetrization and Hyperbolicity -/

section SymmetrizationAndHyperbolicity

variable {m d : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
  {φ : EuclideanSpace ℝ (Fin m) → ℝ}
  {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {ψ : EuclideanSpace ℝ (Fin m) → ℝ}

/-- **Friedrichs–Lax symmetrization**: $\mathrm{Hess}\,\varphi(u)\,Df(u)$ is symmetric at every
$u \in D$ whenever $(\varphi, \psi)$ is a $C^2$ entropy pair with positive convex $\varphi$. -/
theorem isSymm_hessianMat_mul_jacobianMat (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ContDiffOn ℝ 2 f D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hep : ∀ z ∈ D, fderiv ℝ ψ z = (fderiv ℝ φ z).comp (fderiv ℝ f z))
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) :
    (Convex.hessianMat φ u * jacobianMat f u).IsSymm := by
  have hH_pos := Convex.isPosConvexOn_iff.mp hpos u hu
  have hH_sym : (Convex.hessianMat φ u)ᵀ = Convex.hessianMat φ u := hH_pos.isHermitian.isSymm.eq
  have hH_det : IsUnit (Convex.hessianMat φ u).det := hH_pos.det_pos.ne'.isUnit
  have hAH_sym : (jacobianMat f u * (Convex.hessianMat φ u)⁻¹)ᵀ =
      jacobianMat f u * (Convex.hessianMat φ u)⁻¹ :=
    isSymm_hessianMat_godunovFluxPotential hD_open hD_conv hφ hpos hf hψ hep hu
  have h_eq : Convex.hessianMat φ u * jacobianMat f u =
      Convex.hessianMat φ u * (jacobianMat f u * (Convex.hessianMat φ u)⁻¹) *
        Convex.hessianMat φ u := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH_det, Matrix.mul_one]
  rw [Matrix.IsSymm, h_eq, Matrix.transpose_mul, Matrix.transpose_mul, hH_sym, hAH_sym]
  symm; exact Matrix.mul_assoc _ _ _

/-- **Directional Friedrichs–Lax symmetrization**: `Convex.hessianMat φ u * dirJacobian f n u`
is symmetric for every `u ∈ D` and direction `n : EuclideanSpace ℝ (Fin d)`. -/
theorem isSymm_hessianMat_mul_dirJacobian {m d : ℕ}
    {f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 2 (f i) D)
    (hψ : ∀ i : Fin d, ContDiffOn ℝ 2 (ψ i) D)
    (hep : IsEntropyPairOn f D φ ψ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) (n : EuclideanSpace ℝ (Fin d)) :
    (Convex.hessianMat φ u * dirJacobian f n u).IsSymm := by
  have hmul : Convex.hessianMat φ u * dirJacobian f n u =
      ∑ i : Fin d, n.ofLp i • (Convex.hessianMat φ u * jacobianMat (f i) u) := by
    rw [dirJacobian_def, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Matrix.mul_smul _ _ _
  rw [Matrix.IsSymm, hmul, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul,
    (isSymm_hessianMat_mul_jacobianMat hD_open hD_conv hφ hpos (hf i) (hψ i) (hep i) hu).eq]

/-- **Symmetrizability of directional Jacobians**: every directional Jacobian
`dirJacobian f n u` is symmetrized by `Convex.hessianMat φ u`. -/
theorem isSymmetrizable_dirJacobian {m d : ℕ}
    {f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 2 (f i) D)
    (hψ : ∀ i : Fin d, ContDiffOn ℝ 2 (ψ i) D)
    (hep : IsEntropyPairOn f D φ ψ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) (n : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Matrix.IsPosDefSymmetrizable (dirJacobian f n u) :=
  PaperLib.Matrix.isPosDefSymmetrizable_iff.mpr
    ⟨Convex.hessianMat φ u, Convex.isPosConvexOn_iff.mp hpos u hu,
      isSymm_hessianMat_mul_dirJacobian hD_open hD_conv hφ hpos hf hψ hep hu n⟩

/-- **Godunov–Friedrichs–Lax hyperbolicity theorem**: any multi-dimensional conservation-law
flux family `f` on open convex `D` admitting a $C^2$ positive convex entropy pair `(φ, ψ)` is
hyperbolic (`IsHyperbolicOn f D`). -/
theorem isHyperbolicOn_of_entropyPair {m d : ℕ}
    {f : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {ψ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : Convex.IsPosConvexOn D φ)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 2 (f i) D)
    (hψ : ∀ i : Fin d, ContDiffOn ℝ 2 (ψ i) D)
    (hep : IsEntropyPairOn f D φ ψ) :
    IsHyperbolicOn f D := by
  rw [isHyperbolicOn_iff_isSymmetrizable]
  intro u hu n _
  exact isSymmetrizable_dirJacobian hD_open hD_conv hφ hpos hf hψ hep hu n

end SymmetrizationAndHyperbolicity

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses (`m = 2, d = 1`) -/

section Witnesses

private lemma hasFDerivAt_sq_half (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i ^ 2 / 2)
      (u.ofLp i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) u := by
  let pi : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hpi : pi u = u.ofLp i := rfl
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (u.ofLp i) (pi u) := by
    convert (hasDerivAt_pow 2 (pi u)).div_const 2 using 1
    rw [hpi]; norm_num
  exact hpow.comp_hasFDerivAt u pi.hasFDerivAt

/-- **Non-vacuity witness (`m = 2, d = 1`)**: the asymmetric 1D linear wave system
$f(u_0, u_1) = (u_1, 4 u_0)$ on $\mathbb{R}^2$ has a non-symmetric Jacobian, admits the $C^\infty$
positive convex entropy pair $\varphi(u_0, u_1) = 2 u_0^2 + \frac{1}{2} u_1^2$,
$\psi(u_0, u_1) = 4 u_0 u_1$, and is hyperbolic on $\mathbb{R}^2$. -/
theorem exists_isHyperbolicOn_of_entropyPair :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 2)))
      (f : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ),
      D.Nonempty ∧ IsOpen D ∧ Convex ℝ D ∧
        ContDiffOn ℝ 2 φ D ∧ Convex.IsPosConvexOn D φ ∧
        (∀ i, ContDiffOn ℝ 2 (f i) D) ∧
        (∀ i, ContDiffOn ℝ 2 (ψ i) D) ∧
        IsEntropyPairOn f D φ ψ ∧ IsHyperbolicOn f D ∧
        ∃ u ∈ D, ¬ (jacobianMat (f 0) u).IsSymm := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let f0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    p1.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      ((4 : ℝ) • p0).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 4 * (u.ofLp 0 ^ 2 / 2) + u.ofLp 1 ^ 2 / 2
  let ψ0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 4 * (p0 u * p1 u)
  let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ f0
  let ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ ψ0
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    (contDiff_const.mul ((p0.contDiff.pow 2).div_const 2)).add ((p1.contDiff.pow 2).div_const 2)
  have hψ_cd : ContDiff ℝ ⊤ ψ0 := contDiff_const.mul (p0.contDiff.mul p1.contDiff)
  have hfd_φ : ∀ u : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ φ u = (4 * u.ofLp 0) • p0 + u.ofLp 1 • p1 := fun u ↦ by
    have h0 := ((hasFDerivAt_sq_half 0 u).const_mul 4).fun_add (hasFDerivAt_sq_half 1 u)
    rw [h0.fderiv, smul_smul]
  have hfd_ψ : ∀ u : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ ψ0 u = (4 * u.ofLp 1) • p0 + (4 * u.ofLp 0) • p1 := fun u ↦ by
    have hp0u : p0 u = u.ofLp 0 := rfl; have hp1u : p1 u = u.ofLp 1 := rfl
    rw [((p0.hasFDerivAt.fun_mul p1.hasFDerivAt).const_mul 4).fderiv]
    ext v; simp only [smul_apply, add_apply, smul_eq_mul, hp0u, hp1u]; ring
  have hpos : Convex.IsPosConvexOn univ φ := by
    rw [Convex.isPosConvexOn_iff]; intro u _
    have hfd2 : fderiv ℝ (fderiv ℝ φ) u = (4 : ℝ) • (p0.smulRight p0) + p1.smulRight p1 := by
      rw [funext hfd_φ]
      have d0 : HasFDerivAt (fun x ↦ (4 * x.ofLp 0) • p0) ((4 : ℝ) • (p0.smulRight p0)) u := by
        have h := ((p0.hasFDerivAt (x := u)).const_mul 4).smul_const p0
        rwa [show ((4 : ℝ) • p0).smulRight p0 = (4 : ℝ) • p0.smulRight p0 from by
          ext v w; simp [smul_apply, ContinuousLinearMap.smulRight_apply]; ring] at h
      exact (d0.fun_add ((p1.hasFDerivAt (x := u)).smul_const p1)).fderiv
    have hmat : Convex.hessianMat φ u = Matrix.diagonal ![4, 1] := by
      ext i j; rw [Convex.hessianMat_apply, hfd2]
      fin_cases i <;> fin_cases j <;>
        simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, p0, p1]
    rw [hmat, Matrix.sylvester_finTwo_posDef_iff]
    refine ⟨by simp, by simp, by simp⟩
  have hep : IsEntropyPairOn f univ φ ψ := by
    intro _ u _; ext v
    rw [ContinuousLinearMap.comp_apply, hfd_φ, hfd_ψ, f0.fderiv]
    simp [f0, p0, p1, EuclideanSpace.proj]; ring
  have hφ_c2 : ContDiffOn ℝ 2 φ univ :=
    (hφ_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
  have hf_c2 : ∀ i : Fin 1, ContDiffOn ℝ 2 (f i) univ := fun _ ↦
    (f0.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
  have hψ_c2 : ∀ i : Fin 1, ContDiffOn ℝ 2 (ψ i) univ := fun _ ↦
    (hψ_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
  refine ⟨univ, f, φ, ψ, univ_nonempty, isOpen_univ, convex_univ, hφ_c2, hpos, hf_c2, hψ_c2,
    hep, isHyperbolicOn_of_entropyPair isOpen_univ convex_univ hφ_c2 hpos hf_c2 hψ_c2 hep,
    0, mem_univ _, fun hsym ↦ ?_⟩
  have h01 := hsym.apply 1 0
  rw [jacobianMat_apply, jacobianMat_apply] at h01
  change (fderiv ℝ f0 0 (EuclideanSpace.single 1 1)).ofLp 0 =
      (fderiv ℝ f0 0 (EuclideanSpace.single 0 1)).ofLp 1 at h01
  rw [f0.fderiv] at h01
  simp [f0, p0, p1, EuclideanSpace.proj] at h01

/-- **Sharpness witness (`m = 2, d = 1`)**: dropping strict positive convexity (`IsPosConvexOn`)
in favor of positive-semidefinite Hessian convexity (`IsPosSemidefHessianOn`) fails
hyperbolicity: the nilpotent shear flux $f(u_0, u_1) = (u_1, 0)$ admits the $C^\infty$ convex
entropy pair $\varphi(u_0, u_1) = \frac{1}{2} u_1^2$, $\psi = 0$, yet is nowhere hyperbolic. -/
theorem exists_not_isHyperbolicOn_of_posSemidef_entropyPair :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 2)))
      (f : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ),
      D.Nonempty ∧ IsOpen D ∧ Convex ℝ D ∧
        ContDiffOn ℝ 2 φ D ∧ Convex.IsPosSemidefHessianOn D φ ∧
        (∀ i, ContDiffOn ℝ 2 (f i) D) ∧
        (∀ i, ContDiffOn ℝ 2 (ψ i) D) ∧
        IsEntropyPairOn f D φ ψ ∧ ¬ IsHyperbolicOn f D := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let f0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ p1 u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ u.ofLp 1 ^ 2 / 2
  let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ f0
  let ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  have hφ_cd : ContDiff ℝ ⊤ φ := (p1.contDiff.pow 2).div_const 2
  have hf_cd : ContDiff ℝ ⊤ f0 := p1.contDiff.smul contDiff_const
  have hfd_f0 : ∀ u : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ f0 u = p1.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := fun u ↦
    ((p1.hasFDerivAt (x := u)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv
  have hpsd : Convex.IsPosSemidefHessianOn univ φ := by
    rw [Convex.isPosSemidefHessianOn_iff]; intro u _
    have hfd2 : fderiv ℝ (fderiv ℝ φ) u = p1.smulRight p1 := by
      rw [funext fun x ↦ (hasFDerivAt_sq_half 1 x).fderiv]
      exact ((p1.hasFDerivAt (x := u)).smul_const p1).fderiv
    have hmat : Convex.hessianMat φ u = Matrix.diagonal ![0, 1] := by
      ext i j; rw [Convex.hessianMat_apply, hfd2]
      fin_cases i <;> fin_cases j <;> simp [ContinuousLinearMap.smulRight_apply, p1]
    rw [hmat, Matrix.sylvester_finTwo_posSemidef_iff]; refine ⟨by simp, by simp, by simp, by simp⟩
  have hep : IsEntropyPairOn f univ φ ψ := by
    intro _ u _; ext v
    rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_sq_half 1 u).fderiv]
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) u v =
      (u.ofLp 1 • p1) (fderiv ℝ f0 u v)
    have h0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) u = 0 := by ext w; simp
    rw [hfd_f0, h0]
    simp [p1, EuclideanSpace.proj]
  refine ⟨univ, f, φ, ψ, univ_nonempty, isOpen_univ, convex_univ,
    hφ_cd.contDiffOn.of_le (by simp), hpsd, fun _ ↦ hf_cd.contDiffOn.of_le (by simp),
    fun _ ↦ contDiffOn_const, hep, fun hhyp ↦ ?_⟩
  let n : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hn : ‖n‖ = 1 := by rw [PiLp.norm_single]; simp
  obtain ⟨lam, L, R, hLR, hdecomp⟩ := (isHyperbolicOn_iff f univ |>.mp hhyp) 0 (mem_univ _) n hn
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hJ : dirJacobian f n 0 = S := by
    ext i j; rw [dirJacobian_apply, Fin.sum_univ_one, jacobianMat_apply]
    change n.ofLp 0 * (fderiv ℝ f0 0 (EuclideanSpace.single j 1)).ofLp i = S i j
    rw [hfd_f0]
    fin_cases i <;> fin_cases j <;> simp [n, S, ContinuousLinearMap.smulRight_apply, p1]
  have hsq : S * S = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
  rw [hJ] at hdecomp
  have hDsq : Matrix.diagonal lam * Matrix.diagonal lam = 0 := by
    calc Matrix.diagonal lam * Matrix.diagonal lam
        = 1 * Matrix.diagonal lam * 1 * Matrix.diagonal lam * 1 := by
            simp only [Matrix.one_mul, Matrix.mul_one]
      _ = (L * R) * Matrix.diagonal lam * (L * R) * Matrix.diagonal lam * (L * R) := by rw [hLR]
      _ = L * ((R * Matrix.diagonal lam * L) * (R * Matrix.diagonal lam * L)) * R := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [← hdecomp, hsq, Matrix.mul_zero, Matrix.zero_mul]
  have hlam : lam = 0 := by
    ext i; have hi := congrFun (congrFun hDsq i) i
    rw [Matrix.diagonal_mul_diagonal] at hi; simpa using hi
  rw [hlam] at hdecomp
  have h01 := congrFun (congrFun hdecomp 0) 1
  simp [S] at h01

end Witnesses

end ConservationLaw

end PaperLib
