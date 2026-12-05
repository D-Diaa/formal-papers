module

public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Symplectic Proper Orthogonal Decomposition and Gradient-Preserving DEIM

Structure-preserving model reduction for finite-dimensional canonical Hamiltonian systems on phase
spaces `(I ⊕ I) → R` (Peng--Mohseni 2016) and Pagliantini's (2023) gradient-preserving discrete
empirical interpolation method (spDEIM) for separable nonlinear wave/mechanical potentials:

- **Canonical Poisson matrix, symplectic bases, symplectic inverse, and cotangent lift**:
  `Matrix.poissonJ`, skew-symmetry, involution $J_{2I}^2 = -I$, orthogonality $J_{2I}^{\mathsf{T}}
  J_{2I} = I$, membership in `Matrix.symplecticGroup`, alternating vanishing $v^{\mathsf{T}} J_{2I}
  v = 0$, rectangular symplectic basis predicate `Matrix.IsSymplecticBasis`, symplectic inverse
  `Matrix.symplecticInv`, unconditional intertwining $V^+ J_{2I} = J_{2K} V^{\mathsf{T}}$, left
  inverse $V^+ V = I$ and range-projector idempotence of $V V^+$, and block-diagonal cotangent lift
  `Matrix.cotangentLift` achieving column orthonormality, symplecticity, and $V^+ = V^{\mathsf{T}}$.
- **Symplectic Petrov--Galerkin Hamiltonian reduction and separable wave Hamiltonians**:
  `Dynamics.reducedHamiltonian`, Fréchet gradient chain rule, canonical Petrov--Galerkin vector
  field identity, exact energy conservation along differentiable trajectories on convex time domains
  and on `ℝ`, Petrov--Galerkin and cotangent-lift Euclidean residual equivalences, and
  `Dynamics.separableWaveHamiltonian` with its canonical vector field and cotangent-lift reduction.
- **Gradient-preserving spDEIM hyper-reduction and concrete witnesses**:
  `Dynamics.spDeimWeights`, `Dynamics.spDeimHamiltonian`, `Dynamics.spDeimGrad`, $O(|M|)$-sample
  potential and force evaluations, exact Fréchet gradient and canonical Hamiltonian vector field,
  exact hyper-reduced energy conservation, collinearity exactness on $\mathrm{ran}(U)$, and
  `Fin 2`/`Fin 1` cotangent-lift vs. symplectic-shear and spDEIM witnesses.

## Main declarations

- **Symplectic matrices & cotangent lift (`Matrix`)**: `Matrix.poissonJ`,
  `Matrix.poissonJ_eq_neg_J`, `Matrix.poissonJ_mulVec_sumElim`, `Matrix.poissonJ_transpose`,
  `Matrix.poissonJ_mul_self`, `Matrix.poissonJ_transpose_mul_self`,
  `Matrix.poissonJ_transpose_mul_poissonJ_mul_self`, `Matrix.poissonJ_mem_symplecticGroup`,
  `Matrix.dotProduct_poissonJ_mulVec_self`, `Matrix.IsSymplecticBasis`, `Matrix.symplecticInv`,
  `Matrix.symplecticInv_mul_poissonJ`, `Matrix.IsSymplecticBasis.symplecticInv_mul_self`,
  `Matrix.IsSymplecticBasis.isIdempotentElem_mul_symplecticInv`,
  `Matrix.IsSymplecticBasis.range_mul_symplecticInv_mulVecLin`, `Matrix.cotangentLift`,
  `Matrix.cotangentLift_transpose_mul_self`, `Matrix.isSymplecticBasis_cotangentLift`,
  `Matrix.symplecticInv_cotangentLift_eq_transpose`, `Matrix.cotangentLift_ortho_symplectic`,
  `Matrix.cotangentLift_symplecticShear_witness_fin_two`.
- **Symplectic Petrov--Galerkin & wave reduction (`Dynamics`)**: `Dynamics.reducedHamiltonian`,
  `Dynamics.hasFDerivAt_reducedHamiltonian`, `Dynamics.symplecticInv_mulVec_poissonJ_grad`,
  `Dynamics.hasDerivAt_hamiltonian_eq_zero`, `Dynamics.hamiltonian_eq_on_convex`,
  `Dynamics.hamiltonian_eq_of_forall`, `Dynamics.hasDerivAt_reducedHamiltonian_eq_zero`,
  `Dynamics.reducedHamiltonian_eq_on_convex`, `Dynamics.reducedHamiltonian_eq_of_forall`,
  `Dynamics.symplecticInv_residual_eq_zero_iff`,
  `Dynamics.cotangentLift_transpose_residual_eq_zero_iff`, `Dynamics.separableWaveHamiltonian`,
  `Dynamics.separableWaveGrad`, `Dynamics.hasFDerivAt_separableWaveHamiltonian`,
  `Dynamics.poissonJ_mulVec_separableWaveGrad_sumElim`,
  `Dynamics.reducedHamiltonian_cotangentLift_separableWave_sumElim`.
- **Gradient-preserving spDEIM (`Dynamics`)**: `Dynamics.spDeimWeights`,
  `Dynamics.spDeimHamiltonian`, `Dynamics.spDeimGrad`, `Dynamics.spDeim_nonlinear_eq_sum`,
  `Dynamics.spDeimGrad_nonlinear_eq_compressed`, `Dynamics.hasFDerivAt_spDeimHamiltonian`,
  `Dynamics.poissonJ_mulVec_spDeimGrad_sumElim`, `Dynamics.hasDerivAt_spDeimHamiltonian_eq_zero`,
  `Dynamics.spDeimHamiltonian_eq_on_convex`, `Dynamics.spDeimHamiltonian_eq_of_forall`,
  `Dynamics.spDeimHamiltonian_eq_reducedHamiltonian_of_mem_range`,
  `Dynamics.spDeim_witness_fin_two`.
-/

public section

open Matrix
open scoped Matrix

namespace Matrix

/-! ### 1. Canonical Poisson Matrix, Symplectic Basis, Symplectic Inverse, and Cotangent Lift -/

section PoissonMatrixBasic

variable (I R : Type*) [DecidableEq I] [CommRing R]

/-- The canonical Hamiltonian Poisson matrix $J_{2I} = \begin{bmatrix} 0 & I_I \\ -I_I & 0
\end{bmatrix}$ on `I ⊕ I` over `R` (opposite sign from `Matrix.J I R = fromBlocks 0 (-1) 1 0`). -/
def poissonJ : Matrix (I ⊕ I) (I ⊕ I) R := Matrix.fromBlocks 0 1 (-1) 0

/-- Unfolded definition of `Matrix.poissonJ`. -/
theorem poissonJ_def : poissonJ I R = Matrix.fromBlocks 0 1 (-1) 0 := by rfl

/-- The canonical Hamiltonian Poisson matrix `Matrix.poissonJ I R` equals `-Matrix.J I R`. -/
theorem poissonJ_eq_neg_J : poissonJ I R = -Matrix.J I R := by
  rw [poissonJ_def, Matrix.J, fromBlocks_neg, neg_zero, neg_neg]

@[simp, grind =] theorem toBlocks₁₁_poissonJ : (poissonJ I R).toBlocks₁₁ = 0 := by rfl

@[simp, grind =] theorem toBlocks₁₂_poissonJ : (poissonJ I R).toBlocks₁₂ = 1 := by rfl

@[simp, grind =] theorem toBlocks₂₁_poissonJ : (poissonJ I R).toBlocks₂₁ = -1 := by rfl

@[simp, grind =] theorem toBlocks₂₂_poissonJ : (poissonJ I R).toBlocks₂₂ = 0 := by rfl

/-- Skew-symmetry of the canonical Poisson matrix: $J_{2I}^{\mathsf{T}} = -J_{2I}$. -/
@[simp] theorem poissonJ_transpose : (poissonJ I R)ᵀ = -poissonJ I R := by
  rw [poissonJ_def, fromBlocks_transpose, fromBlocks_neg, transpose_zero, transpose_one,
    transpose_neg, transpose_one, neg_zero, neg_neg]

end PoissonMatrixBasic

section PoissonMatrixFintype

variable (I R : Type*) [Fintype I] [DecidableEq I] [CommRing R]

/-- Complex-structure involution of the canonical Poisson matrix: $J_{2I}^2 = -I_{I \sqcup I}$. -/
@[simp] theorem poissonJ_mul_self : poissonJ I R * poissonJ I R = -1 := by
  rw [poissonJ_eq_neg_J, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.J_squared]

/-- Squared form of `Matrix.poissonJ_mul_self`: `poissonJ I R ^ 2 = -1`. -/
theorem poissonJ_sq : poissonJ I R ^ 2 = -1 := by rw [sq, poissonJ_mul_self]

/-- Orthogonality of the canonical Poisson matrix: $J_{2I}^{\mathsf{T}} J_{2I} = I_{I \sqcup I}$. -/
theorem poissonJ_transpose_mul_self : (poissonJ I R)ᵀ * poissonJ I R = 1 := by
  rw [poissonJ_transpose, Matrix.neg_mul, poissonJ_mul_self, neg_neg]

/-- Right orthogonality: $J_{2I} J_{2I}^{\mathsf{T}} = I_{I \sqcup I}$. -/
theorem poissonJ_mul_transpose : poissonJ I R * (poissonJ I R)ᵀ = 1 := by
  rw [poissonJ_transpose, Matrix.mul_neg, poissonJ_mul_self, neg_neg]

/-- Symplectic preservation identity: $J_{2I}^{\mathsf{T}} J_{2I} J_{2I} = J_{2I}$. -/
theorem poissonJ_transpose_mul_poissonJ_mul_self :
    (poissonJ I R)ᵀ * poissonJ I R * poissonJ I R = poissonJ I R := by
  rw [poissonJ_transpose_mul_self, Matrix.one_mul]

/-- Nonsingular inverse of the canonical Poisson matrix: $J_{2I}^{-1} = -J_{2I}$. -/
@[simp] theorem poissonJ_inv : (poissonJ I R)⁻¹ = -poissonJ I R :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, poissonJ_mul_self, neg_neg])

/-- Membership of `Matrix.poissonJ I R` in `Matrix.symplecticGroup I R`. -/
theorem poissonJ_mem_symplecticGroup : poissonJ I R ∈ Matrix.symplecticGroup I R := by
  rw [poissonJ_eq_neg_J]; exact SymplecticGroup.neg_mem (SymplecticGroup.J_mem I R)

end PoissonMatrixFintype

section PoissonMatrixMulVec

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

@[simp, grind =] theorem poissonJ_mulVec_sumElim (q p : I → R) :
    poissonJ I R *ᵥ Sum.elim q p = Sum.elim p (-q) := by
  simp only [poissonJ_def, fromBlocks_mulVec, zero_mulVec, one_mulVec, neg_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, zero_add, add_zero]

/-- Action of `Matrix.poissonJ I R` on a phase-space vector `v : I ⊕ I → R`. -/
theorem poissonJ_mulVec (v : I ⊕ I → R) :
    poissonJ I R *ᵥ v = Sum.elim (v ∘ Sum.inr) (-(v ∘ Sum.inl)) := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | i) <;> rfl
  conv_lhs => rw [hv, poissonJ_mulVec_sumElim]

/-- Alternating vanishing of the canonical Poisson pairing over any commutative ring `R`:
`v ⬝ᵥ (poissonJ I R *ᵥ v) = 0`. -/
theorem dotProduct_poissonJ_mulVec_self (v : I ⊕ I → R) :
    v ⬝ᵥ (poissonJ I R *ᵥ v) = 0 := by
  let q : I → R := v ∘ Sum.inl; let p : I → R := v ∘ Sum.inr
  have hv : v = Sum.elim q p := by ext (i | i) <;> rfl
  rw [hv, poissonJ_mulVec_sumElim]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]
  have hcomm : ∑ i : I, q i * p i = ∑ i : I, p i * q i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm, add_neg_cancel]

private lemma poissonJ_symplectic_iff_J {A : Matrix (I ⊕ I) (I ⊕ I) R} :
    Aᵀ * poissonJ I R * A = poissonJ I R ↔ A ∈ Matrix.symplecticGroup I R := by
  rw [SymplecticGroup.mem_iff', poissonJ_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

end PoissonMatrixMulVec

section SymplecticBasisAndInverse

variable {I K R : Type*} [Fintype I] [DecidableEq I] [DecidableEq K] [CommRing R]

/-- A rectangular matrix $V \in M_{(I \sqcup I) \times (K \sqcup K)}(R)$ is a symplectic basis
matrix if $V^{\mathsf{T}} J_{2I} V = J_{2K}$. -/
def IsSymplecticBasis (V : Matrix (I ⊕ I) (K ⊕ K) R) : Prop :=
  Vᵀ * poissonJ I R * V = poissonJ K R

/-- Unfolded definition of `Matrix.IsSymplecticBasis`. -/
theorem isSymplecticBasis_def (V : Matrix (I ⊕ I) (K ⊕ K) R) :
    IsSymplecticBasis V ↔ Vᵀ * poissonJ I R * V = poissonJ K R := Iff.rfl

@[simp, grind =] theorem isSymplecticBasis_iff {V : Matrix (I ⊕ I) (K ⊕ K) R} :
    IsSymplecticBasis V ↔ Vᵀ * poissonJ I R * V = poissonJ K R := Iff.rfl

/-- Square `Matrix.IsSymplecticBasis A` is equivalent to `A ∈ Matrix.symplecticGroup I R`. -/
theorem isSymplecticBasis_iff_mem_symplecticGroup {A : Matrix (I ⊕ I) (I ⊕ I) R} :
    IsSymplecticBasis A ↔ A ∈ Matrix.symplecticGroup I R :=
  isSymplecticBasis_iff.trans poissonJ_symplectic_iff_J

variable [Fintype K]

/-- Symplectic inverse $V^+ = J_{2K}^{\mathsf{T}} V^{\mathsf{T}} J_{2I}$ of $V$. -/
def symplecticInv (V : Matrix (I ⊕ I) (K ⊕ K) R) : Matrix (K ⊕ K) (I ⊕ I) R :=
  (poissonJ K R)ᵀ * Vᵀ * poissonJ I R

/-- Unfolded definition of `Matrix.symplecticInv`. -/
theorem symplecticInv_def (V : Matrix (I ⊕ I) (K ⊕ K) R) :
    symplecticInv V = (poissonJ K R)ᵀ * Vᵀ * poissonJ I R := by rfl

/-- Unconditional Poisson intertwining over any commutative ring `R`:
$V^+ J_{2I} = J_{2K} V^{\mathsf{T}}$. -/
theorem symplecticInv_mul_poissonJ (V : Matrix (I ⊕ I) (K ⊕ K) R) :
    symplecticInv V * poissonJ I R = poissonJ K R * Vᵀ := by
  rw [symplecticInv_def, Matrix.mul_assoc, poissonJ_transpose, poissonJ_mul_self,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_one, neg_neg]

/-- Left-inverse property of `symplecticInv V` when `IsSymplecticBasis V`:
$V^+ V = I_{K \sqcup K}$. -/
theorem IsSymplecticBasis.symplecticInv_mul_self {V : Matrix (I ⊕ I) (K ⊕ K) R}
    (hV : IsSymplecticBasis V) : symplecticInv V * V = 1 := by
  calc symplecticInv V * V
      = (poissonJ K R)ᵀ * (Vᵀ * poissonJ I R * V) := by
        simp only [symplecticInv_def, Matrix.mul_assoc]
    _ = (poissonJ K R)ᵀ * poissonJ K R := by rw [isSymplecticBasis_iff.mp hV]
    _ = 1 := poissonJ_transpose_mul_self K R

/-- Reproduction of `V` under the symplectic projector: $(V V^+) V = V$. -/
theorem IsSymplecticBasis.mul_symplecticInv_mul_self {V : Matrix (I ⊕ I) (K ⊕ K) R}
    (hV : IsSymplecticBasis V) : (V * symplecticInv V) * V = V := by
  rw [Matrix.mul_assoc, hV.symplecticInv_mul_self, Matrix.mul_one]

/-- For a symplectic basis matrix `V`, `V * symplecticInv V` is an idempotent matrix projector. -/
theorem IsSymplecticBasis.isIdempotentElem_mul_symplecticInv {V : Matrix (I ⊕ I) (K ⊕ K) R}
    (hV : IsSymplecticBasis V) : IsIdempotentElem (V * symplecticInv V) := by
  rw [IsIdempotentElem, ← Matrix.mul_assoc, hV.mul_symplecticInv_mul_self]

/-- Left-multiplication by a symplectic basis matrix `V` is injective. -/
theorem IsSymplecticBasis.mulVec_injective {V : Matrix (I ⊕ I) (K ⊕ K) R}
    (hV : IsSymplecticBasis V) : Function.Injective V.mulVec := fun a b hab ↦ by
  simpa only [mulVec_mulVec, hV.symplecticInv_mul_self, one_mulVec] using
    congrArg (symplecticInv V *ᵥ ·) hab

/-- The symplectic projector `V * symplecticInv V` projects onto `LinearMap.range V.mulVecLin`. -/
theorem IsSymplecticBasis.range_mul_symplecticInv_mulVecLin {V : Matrix (I ⊕ I) (K ⊕ K) R}
    (hV : IsSymplecticBasis V) :
    LinearMap.range (V * symplecticInv V).mulVecLin = LinearMap.range V.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨symplecticInv V *ᵥ x, by simp only [coe_mulVecLin, mulVec_mulVec]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨V *ᵥ z, by simp only [coe_mulVecLin, mulVec_mulVec, hV.mul_symplecticInv_mul_self]⟩

end SymplecticBasisAndInverse

section CotangentLift

/-- Block-diagonal cotangent lift $\mathrm{CL}(\Phi) = \begin{bmatrix} \Phi & 0 \\ 0 & \Phi
\end{bmatrix}$ of a configuration-space basis matrix $\Phi \in M_{I \times K}(R)$. -/
def cotangentLift {I K R : Type*} [Zero R] (Φ : Matrix I K R) : Matrix (I ⊕ I) (K ⊕ K) R :=
  Matrix.fromBlocks Φ 0 0 Φ

/-- Unfolded definition of `Matrix.cotangentLift`. -/
theorem cotangentLift_def {I K R : Type*} [Zero R] (Φ : Matrix I K R) :
    cotangentLift Φ = Matrix.fromBlocks Φ 0 0 Φ := by rfl

@[simp] theorem cotangentLift_transpose {I K R : Type*} [Zero R] (Φ : Matrix I K R) :
    (cotangentLift Φ)ᵀ = cotangentLift Φᵀ := by
  rw [cotangentLift_def, cotangentLift_def, fromBlocks_transpose, transpose_zero]

@[simp] theorem cotangentLift_zero (I K R : Type*) [Zero R] :
    cotangentLift (0 : Matrix I K R) = 0 := by rw [cotangentLift_def, fromBlocks_zero]

@[simp] theorem cotangentLift_one (I R : Type*) [DecidableEq I] [Zero R] [One R] :
    cotangentLift (1 : Matrix I I R) = 1 := by rw [cotangentLift_def, fromBlocks_one]

/-- Multiplicative functoriality: $\mathrm{CL}(\Phi) \mathrm{CL}(\Psi) = \mathrm{CL}(\Phi \Psi)$. -/
theorem cotangentLift_mul {I K L R : Type*} [Fintype K] [NonUnitalNonAssocSemiring R]
    (Φ : Matrix I K R) (Ψ : Matrix K L R) :
    cotangentLift Φ * cotangentLift Ψ = cotangentLift (Φ * Ψ) := by
  simp only [cotangentLift_def, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add]

@[simp, grind =] theorem cotangentLift_mulVec_sumElim {I K R : Type*} [Fintype K]
    [NonAssocSemiring R] (Φ : Matrix I K R) (q p : K → R) :
    cotangentLift Φ *ᵥ Sum.elim q p = Sum.elim (Φ *ᵥ q) (Φ *ᵥ p) := by
  simp only [cotangentLift_def, fromBlocks_mulVec, zero_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, add_zero, zero_add]

/-- Action of `Matrix.cotangentLift Φ` on `yhat : K ⊕ K → R`. -/
theorem cotangentLift_mulVec {I K R : Type*} [Fintype K] [NonAssocSemiring R]
    (Φ : Matrix I K R) (yhat : K ⊕ K → R) :
    cotangentLift Φ *ᵥ yhat = Sum.elim (Φ *ᵥ (yhat ∘ Sum.inl)) (Φ *ᵥ (yhat ∘ Sum.inr)) := by
  have hy : yhat = Sum.elim (yhat ∘ Sum.inl) (yhat ∘ Sum.inr) := by ext (i | i) <;> rfl
  conv_lhs => rw [hy, cotangentLift_mulVec_sumElim]

/-- Column orthonormality of `Matrix.cotangentLift Φ` whenever $\Phi^{\mathsf{T}} \Phi = I_K$. -/
theorem cotangentLift_transpose_mul_self {I K R : Type*} [Fintype I] [DecidableEq K] [Semiring R]
    {Φ : Matrix I K R} (hΦ : Φᵀ * Φ = 1) : (cotangentLift Φ)ᵀ * cotangentLift Φ = 1 := by
  rw [cotangentLift_transpose, cotangentLift_mul, hΦ, cotangentLift_one]

/-- Block intertwining $J_{2I} \mathrm{CL}(\Phi) = \mathrm{CL}(\Phi) J_{2K}$. -/
theorem cotangentLift_intertwine_poissonJ {I K R : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    [DecidableEq K] [CommRing R] (Φ : Matrix I K R) :
    poissonJ I R * cotangentLift Φ = cotangentLift Φ * poissonJ K R := by
  simp only [poissonJ_def, cotangentLift_def, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_zero, zero_add, add_zero]

/-- Every column-orthonormal $\Phi^{\mathsf{T}} \Phi = I_K$ lifts to `IsSymplecticBasis`. -/
theorem isSymplecticBasis_cotangentLift {I K R : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    [CommRing R] {Φ : Matrix I K R} (hΦ : Φᵀ * Φ = 1) :
    IsSymplecticBasis (cotangentLift Φ) := by
  rw [isSymplecticBasis_iff, cotangentLift_transpose, cotangentLift_def, cotangentLift_def,
    poissonJ_def, poissonJ_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    neg_zero, add_zero, zero_add, hΦ]

/-- For every $\Phi \in M_{I \times K}(R)$,
$\mathrm{CL}(\Phi)^+ = \mathrm{CL}(\Phi)^{\mathsf{T}}$. -/
theorem symplecticInv_cotangentLift_eq_transpose {I K R : Type*} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K] [CommRing R] (Φ : Matrix I K R) :
    symplecticInv (cotangentLift Φ) = (cotangentLift Φ)ᵀ := by
  rw [symplecticInv_def, cotangentLift_transpose, poissonJ_transpose, poissonJ_def, poissonJ_def,
    cotangentLift_def, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]
  simp only [neg_zero, neg_neg, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]

/-- Combined ortho-symplecticity of `cotangentLift Φ` when $\Phi^{\mathsf{T}} \Phi = I_K$. -/
theorem cotangentLift_ortho_symplectic {I K R : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    [DecidableEq K] [CommRing R] {Φ : Matrix I K R} (hΦ : Φᵀ * Φ = 1) :
    (cotangentLift Φ)ᵀ * cotangentLift Φ = 1 ∧
      IsSymplecticBasis (cotangentLift Φ) ∧
      symplecticInv (cotangentLift Φ) = (cotangentLift Φ)ᵀ :=
  ⟨cotangentLift_transpose_mul_self hΦ, isSymplecticBasis_cotangentLift hΦ,
    symplecticInv_cotangentLift_eq_transpose Φ⟩

/-- Real `IsQOrthonormal 1` preservation under `Matrix.cotangentLift`. -/
theorem IsQOrthonormal.cotangentLift_one {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    {Φ : Matrix I K ℝ} (hΦ : IsQOrthonormal (1 : Matrix I I ℝ) Φ) :
    IsQOrthonormal (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ) (cotangentLift Φ) := by
  have h1 : Φᵀ * Φ = 1 := by simpa only [Matrix.mul_one] using (isQOrthonormal_def 1 Φ).mp hΦ
  rw [isQOrthonormal_def, Matrix.mul_one]; exact cotangentLift_transpose_mul_self h1

/-- Any Euclidean-orthonormal real basis `IsQOrthonormal 1 Φ` lifts to a symplectic basis matrix. -/
theorem IsQOrthonormal.isSymplecticBasis_cotangentLift {I K : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq K] {Φ : Matrix I K ℝ} (hΦ : IsQOrthonormal (1 : Matrix I I ℝ) Φ) :
    IsSymplecticBasis (cotangentLift Φ) := by
  have h1 : Φᵀ * Φ = 1 := by simpa only [Matrix.mul_one] using (isQOrthonormal_def 1 Φ).mp hΦ
  exact Matrix.isSymplecticBasis_cotangentLift h1

end CotangentLift

end Matrix

namespace Dynamics

/-! ### 2. Symplectic Petrov--Galerkin Hamiltonian Reduction and Separable Wave Systems -/

section PhaseSplitCalculus

private lemma sum_dotProduct_eq {L : Type*} [Fintype L] (v₁ w₁ v₂ w₂ : L → ℝ) :
    Sum.elim v₁ v₂ ⬝ᵥ Sum.elim w₁ w₂ = v₁ ⬝ᵥ w₁ + v₂ ⬝ᵥ w₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private def projInlCLM (L : Type*) : (L ⊕ L → ℝ) →L[ℝ] (L → ℝ) where
  toFun z := z ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inl i)

private def projInrCLM (L : Type*) : (L ⊕ L → ℝ) →L[ℝ] (L → ℝ) where
  toFun z := z ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply (Sum.inr i)

private lemma hasFDerivAt_kinetic_sub_quad_add {L : Type*} [Fintype L]
    {A : Matrix L L ℝ} (hA : Aᵀ = A) {Vpot : (L → ℝ) → ℝ} {gradV : L → ℝ}
    (y : L ⊕ L → ℝ) (hV : HasFDerivAt Vpot (dotProductCLM gradV) (y ∘ Sum.inl)) :
    HasFDerivAt
      (fun z : L ⊕ L → ℝ ↦
        (1 / 2 : ℝ) * ((z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr)) -
          (1 / 2 : ℝ) * ((z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl))) + Vpot (z ∘ Sum.inl))
      (dotProductCLM (Sum.elim (-(A *ᵥ (y ∘ Sum.inl)) + gradV) (y ∘ Sum.inr))) y := by
  classical
  have hKin1 : HasFDerivAt (fun w : L → ℝ ↦ (1 / 2 : ℝ) * (w ⬝ᵥ w))
      (dotProductCLM (y ∘ Sum.inr)) (y ∘ Sum.inr) := by
    simpa only [one_mulVec] using
      hasFDerivAt_quadraticForm (Q := (1 : Matrix L L ℝ)) transpose_one (y ∘ Sum.inr)
  have hKin0 : HasFDerivAt (fun w : L → ℝ ↦ (1 / 2 : ℝ) * (w ⬝ᵥ w))
      (dotProductCLM (y ∘ Sum.inr)) (projInrCLM L y) := hKin1
  have hElast0 : HasFDerivAt (fun w : L → ℝ ↦ (1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)))
      (dotProductCLM (A *ᵥ (y ∘ Sum.inl))) (projInlCLM L y) :=
    hasFDerivAt_quadraticForm hA (y ∘ Sum.inl)
  have hPot0 : HasFDerivAt Vpot (dotProductCLM gradV) (projInlCLM L y) := hV
  have hcomb := ((hKin0.comp y (projInrCLM L).hasFDerivAt).sub
    (hElast0.comp y (projInlCLM L).hasFDerivAt)).add
    (hPot0.comp y (projInlCLM L).hasFDerivAt)
  refine hcomb.congr_fderiv ?_
  ext h
  have hh : h = Sum.elim (h ∘ Sum.inl) (h ∘ Sum.inr) := by ext (i | i) <;> rfl
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, dotProductCLM_apply]
  conv_rhs => rw [hh, sum_dotProduct_eq]
  rw [add_dotProduct, neg_dotProduct]
  change (y ∘ Sum.inr) ⬝ᵥ (h ∘ Sum.inr) - (A *ᵥ (y ∘ Sum.inl)) ⬝ᵥ (h ∘ Sum.inl) +
      gradV ⬝ᵥ (h ∘ Sum.inl) =
    -((A *ᵥ (y ∘ Sum.inl)) ⬝ᵥ (h ∘ Sum.inl)) + gradV ⬝ᵥ (h ∘ Sum.inl) +
      (y ∘ Sum.inr) ⬝ᵥ (h ∘ Sum.inr)
  ring

end PhaseSplitCalculus

section PetrovGalerkinReduction

/-- Reduced phase-space Hamiltonian $\widehat{H}(\widehat{y}) = H(V \widehat{y})$. -/
def reducedHamiltonian {I K : Type*} [Fintype K] (V : Matrix (I ⊕ I) (K ⊕ K) ℝ)
    (H : (I ⊕ I → ℝ) → ℝ) (yhat : K ⊕ K → ℝ) : ℝ := H (V *ᵥ yhat)

/-- Unfolded definition of `Dynamics.reducedHamiltonian`. -/
theorem reducedHamiltonian_def {I K : Type*} [Fintype K] (V : Matrix (I ⊕ I) (K ⊕ K) ℝ)
    (H : (I ⊕ I → ℝ) → ℝ) : reducedHamiltonian V H = fun yhat ↦ H (V *ᵥ yhat) := by rfl

@[simp, grind =] theorem reducedHamiltonian_apply {I K : Type*} [Fintype K]
    (V : Matrix (I ⊕ I) (K ⊕ K) ℝ) (H : (I ⊕ I → ℝ) → ℝ) (yhat : K ⊕ K → ℝ) :
    reducedHamiltonian V H yhat = H (V *ᵥ yhat) := by rfl

/-- Euclidean Fréchet gradient chain rule for `Dynamics.reducedHamiltonian`:
$\nabla \widehat{H}(\widehat{y}) = V^{\mathsf{T}} \nabla H(V \widehat{y})$. -/
theorem hasFDerivAt_reducedHamiltonian {I K : Type*} [Fintype I] [Fintype K]
    (V : Matrix (I ⊕ I) (K ⊕ K) ℝ) {H : (I ⊕ I → ℝ) → ℝ}
    {gradH : (I ⊕ I → ℝ) → (I ⊕ I → ℝ)} (yhat : K ⊕ K → ℝ)
    (hH : HasFDerivAt H (dotProductCLM (gradH (V *ᵥ yhat))) (V *ᵥ yhat)) :
    HasFDerivAt (reducedHamiltonian V H) (dotProductCLM (Vᵀ *ᵥ gradH (V *ᵥ yhat))) yhat :=
  hasFDerivAt_comp_mulVec V yhat hH

/-- Symplectic Petrov--Galerkin vector field identity:
$V^+ J_{2I} \nabla H(V \widehat{y}) = J_{2K} V^{\mathsf{T}} \nabla H(V \widehat{y})$. -/
theorem symplecticInv_mulVec_poissonJ_grad {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K] (V : Matrix (I ⊕ I) (K ⊕ K) ℝ)
    (gradH : (I ⊕ I → ℝ) → (I ⊕ I → ℝ)) (yhat : K ⊕ K → ℝ) :
    Matrix.symplecticInv V *ᵥ (Matrix.poissonJ I ℝ *ᵥ gradH (V *ᵥ yhat)) =
      Matrix.poissonJ K ℝ *ᵥ (Vᵀ *ᵥ gradH (V *ᵥ yhat)) := by
  rw [mulVec_mulVec, Matrix.symplecticInv_mul_poissonJ, ← mulVec_mulVec]

/-- Instantaneous energy conservation along any canonical Hamiltonian trajectory
$\dot{\widehat{y}}(t) = J_{2K} \nabla H_{\mathrm{red}}(\widehat{y}(t))$. -/
theorem hasDerivAt_hamiltonian_eq_zero {K : Type*} [Fintype K] [DecidableEq K]
    {H_red : (K ⊕ K → ℝ) → ℝ} {reducedGrad : (K ⊕ K → ℝ) → (K ⊕ K → ℝ)}
    {yhat : ℝ → K ⊕ K → ℝ} {t : ℝ}
    (hyhat : HasDerivAt yhat (Matrix.poissonJ K ℝ *ᵥ reducedGrad (yhat t)) t)
    (hH : HasFDerivAt H_red (dotProductCLM (reducedGrad (yhat t))) (yhat t)) :
    HasDerivAt (fun τ ↦ H_red (yhat τ)) 0 t := by
  have h := hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hyhat hH
  rwa [Matrix.dotProduct_poissonJ_mulVec_self] at h

/-- Exact energy conservation on any convex time domain `s : Set ℝ` for a canonical Hamiltonian
trajectory $\dot{\widehat{y}}(\tau) = J_{2K} \nabla H_{\mathrm{red}}(\widehat{y}(\tau))$. -/
theorem hamiltonian_eq_on_convex {K : Type*} [Fintype K] [DecidableEq K]
    {H_red : (K ⊕ K → ℝ) → ℝ} {reducedGrad : (K ⊕ K → ℝ) → (K ⊕ K → ℝ)}
    {yhat : ℝ → K ⊕ K → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hyhat : ∀ τ ∈ s, HasDerivAt yhat (Matrix.poissonJ K ℝ *ᵥ reducedGrad (yhat τ)) τ)
    (hH : ∀ τ ∈ s, HasFDerivAt H_red (dotProductCLM (reducedGrad (yhat τ))) (yhat τ))
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) : H_red (yhat t) = H_red (yhat t₀) := by
  have hbound := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ ↦ H_red (yhat τ)) (f' := fun _ ↦ (0 : ℝ)) (C := 0)
    (fun τ hτ ↦ (hasDerivAt_hamiltonian_eq_zero (hyhat τ hτ) (hH τ hτ)).hasDerivWithinAt)
    (fun _ _ ↦ by simp only [norm_zero, le_refl]) ht₀ ht
  rw [zero_mul] at hbound; exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

/-- Global exact energy conservation for a canonical Hamiltonian trajectory on `ℝ`. -/
theorem hamiltonian_eq_of_forall {K : Type*} [Fintype K] [DecidableEq K]
    {H_red : (K ⊕ K → ℝ) → ℝ} {reducedGrad : (K ⊕ K → ℝ) → (K ⊕ K → ℝ)}
    {yhat : ℝ → K ⊕ K → ℝ}
    (hyhat : ∀ τ : ℝ, HasDerivAt yhat (Matrix.poissonJ K ℝ *ᵥ reducedGrad (yhat τ)) τ)
    (hH : ∀ τ : ℝ, HasFDerivAt H_red (dotProductCLM (reducedGrad (yhat τ))) (yhat τ))
    (t t₀ : ℝ) : H_red (yhat t) = H_red (yhat t₀) :=
  hamiltonian_eq_on_convex convex_univ (fun τ _ ↦ hyhat τ) (fun τ _ ↦ hH τ)
    (Set.mem_univ t) (Set.mem_univ t₀)

section ReducedConservation

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

/-- Instantaneous conservation of `reducedHamiltonian V H` along any trajectory of the symplectic
Petrov--Galerkin reduced system. -/
theorem hasDerivAt_reducedHamiltonian_eq_zero (V : Matrix (I ⊕ I) (K ⊕ K) ℝ)
    {H : (I ⊕ I → ℝ) → ℝ} {gradH : (I ⊕ I → ℝ) → (I ⊕ I → ℝ)} {yhat : ℝ → K ⊕ K → ℝ} {t : ℝ}
    (hyhat : HasDerivAt yhat (Matrix.poissonJ K ℝ *ᵥ (Vᵀ *ᵥ gradH (V *ᵥ yhat t))) t)
    (hH : HasFDerivAt H (dotProductCLM (gradH (V *ᵥ yhat t))) (V *ᵥ yhat t)) :
    HasDerivAt (fun τ ↦ reducedHamiltonian V H (yhat τ)) 0 t :=
  hasDerivAt_hamiltonian_eq_zero (reducedGrad := fun z ↦ Vᵀ *ᵥ gradH (V *ᵥ z)) hyhat
    (hasFDerivAt_reducedHamiltonian V (yhat t) hH)

/-- Exact conservation of `reducedHamiltonian V H` on any convex time set `s : Set ℝ`. -/
theorem reducedHamiltonian_eq_on_convex (V : Matrix (I ⊕ I) (K ⊕ K) ℝ) {H : (I ⊕ I → ℝ) → ℝ}
    {gradH : (I ⊕ I → ℝ) → (I ⊕ I → ℝ)} {yhat : ℝ → K ⊕ K → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hyhat : ∀ τ ∈ s, HasDerivAt yhat (Matrix.poissonJ K ℝ *ᵥ (Vᵀ *ᵥ gradH (V *ᵥ yhat τ))) τ)
    (hH : ∀ τ ∈ s, HasFDerivAt H (dotProductCLM (gradH (V *ᵥ yhat τ))) (V *ᵥ yhat τ))
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    reducedHamiltonian V H (yhat t) = reducedHamiltonian V H (yhat t₀) :=
  hamiltonian_eq_on_convex (reducedGrad := fun z ↦ Vᵀ *ᵥ gradH (V *ᵥ z)) hs hyhat
    (fun τ hτ ↦ hasFDerivAt_reducedHamiltonian V (yhat τ) (hH τ hτ)) ht ht₀

/-- Global exact conservation of `reducedHamiltonian V H` along trajectories on `ℝ`. -/
theorem reducedHamiltonian_eq_of_forall (V : Matrix (I ⊕ I) (K ⊕ K) ℝ) {H : (I ⊕ I → ℝ) → ℝ}
    {gradH : (I ⊕ I → ℝ) → (I ⊕ I → ℝ)} {yhat : ℝ → K ⊕ K → ℝ}
    (hyhat : ∀ τ : ℝ, HasDerivAt yhat (Matrix.poissonJ K ℝ *ᵥ (Vᵀ *ᵥ gradH (V *ᵥ yhat τ))) τ)
    (hH : ∀ τ : ℝ, HasFDerivAt H (dotProductCLM (gradH (V *ᵥ yhat τ))) (V *ᵥ yhat τ))
    (t t₀ : ℝ) : reducedHamiltonian V H (yhat t) = reducedHamiltonian V H (yhat t₀) :=
  reducedHamiltonian_eq_on_convex V convex_univ (fun τ _ ↦ hyhat τ) (fun τ _ ↦ hH τ)
    (Set.mem_univ t) (Set.mem_univ t₀)

variable [DecidableEq I]

/-- Symplectic Petrov--Galerkin residual equivalence when `V` is a symplectic basis matrix. -/
theorem symplecticInv_residual_eq_zero_iff {V : Matrix (I ⊕ I) (K ⊕ K) ℝ}
    (hV : Matrix.IsSymplecticBasis V) (gradH : (I ⊕ I → ℝ) → (I ⊕ I → ℝ))
    (yhat dyhat : K ⊕ K → ℝ) :
    Matrix.symplecticInv V *ᵥ (V *ᵥ dyhat - Matrix.poissonJ I ℝ *ᵥ gradH (V *ᵥ yhat)) = 0 ↔
      dyhat = Matrix.poissonJ K ℝ *ᵥ (Vᵀ *ᵥ gradH (V *ᵥ yhat)) := by
  rw [mulVec_sub, mulVec_mulVec, hV.symplecticInv_mul_self, one_mulVec,
    symplecticInv_mulVec_poissonJ_grad, sub_eq_zero]

/-- Cotangent-lift Euclidean Galerkin residual equivalence when $\Phi^{\mathsf{T}} \Phi = I_K$. -/
theorem cotangentLift_transpose_residual_eq_zero_iff {Φ : Matrix I K ℝ} (hΦ : Φᵀ * Φ = 1)
    (gradH : (I ⊕ I → ℝ) → (I ⊕ I → ℝ)) (yhat dyhat : K ⊕ K → ℝ) :
    (Matrix.cotangentLift Φ)ᵀ *ᵥ
        (Matrix.cotangentLift Φ *ᵥ dyhat -
          Matrix.poissonJ I ℝ *ᵥ gradH (Matrix.cotangentLift Φ *ᵥ yhat)) = 0 ↔
      dyhat = Matrix.poissonJ K ℝ *ᵥ
        ((Matrix.cotangentLift Φ)ᵀ *ᵥ gradH (Matrix.cotangentLift Φ *ᵥ yhat)) := by
  nth_rw 1 [← Matrix.symplecticInv_cotangentLift_eq_transpose Φ]
  exact symplecticInv_residual_eq_zero_iff (Matrix.isSymplecticBasis_cotangentLift hΦ)
    gradH yhat dyhat

end ReducedConservation

end PetrovGalerkinReduction

section SeparableWaveHamiltonian

variable {I K : Type*} [Fintype I]

/-- Canonical separable nonlinear wave/mechanical Hamiltonian on `I ⊕ I → ℝ`:
$H(q, p) = \frac{1}{2} p^{\mathsf{T}} p - \frac{1}{2} q^{\mathsf{T}} D q +
\sum_{i \in I} g(q_i)$. -/
noncomputable def separableWaveHamiltonian (D : Matrix I I ℝ) (g : ℝ → ℝ) (y : I ⊕ I → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((y ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr)) -
    (1 / 2 : ℝ) * ((y ∘ Sum.inl) ⬝ᵥ (D *ᵥ (y ∘ Sum.inl))) + ∑ i : I, g (y (Sum.inl i))

/-- Unfolded definition of `Dynamics.separableWaveHamiltonian`. -/
theorem separableWaveHamiltonian_def (D : Matrix I I ℝ) (g : ℝ → ℝ) (y : I ⊕ I → ℝ) :
    separableWaveHamiltonian D g y =
      (1 / 2 : ℝ) * ((y ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr)) -
        (1 / 2 : ℝ) * ((y ∘ Sum.inl) ⬝ᵥ (D *ᵥ (y ∘ Sum.inl))) +
        ∑ i : I, g (y (Sum.inl i)) := by rfl

@[simp, grind =] theorem separableWaveHamiltonian_sumElim (D : Matrix I I ℝ) (g : ℝ → ℝ)
    (q p : I → ℝ) :
    separableWaveHamiltonian D g (Sum.elim q p) =
      (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + ∑ i : I, g (q i) := by rfl

/-- Euclidean gradient $(-D q + (g'(q_i))_i, p)$ of `Dynamics.separableWaveHamiltonian`. -/
def separableWaveGrad (D : Matrix I I ℝ) (g' : ℝ → ℝ) (y : I ⊕ I → ℝ) : I ⊕ I → ℝ :=
  Sum.elim (-(D *ᵥ (y ∘ Sum.inl)) + fun i ↦ g' (y (Sum.inl i))) (y ∘ Sum.inr)

/-- Unfolded definition of `Dynamics.separableWaveGrad`. -/
theorem separableWaveGrad_def (D : Matrix I I ℝ) (g' : ℝ → ℝ) (y : I ⊕ I → ℝ) :
    separableWaveGrad D g' y =
      Sum.elim (-(D *ᵥ (y ∘ Sum.inl)) + fun i ↦ g' (y (Sum.inl i))) (y ∘ Sum.inr) := by rfl

@[simp, grind =] theorem separableWaveGrad_sumElim (D : Matrix I I ℝ) (g' : ℝ → ℝ) (q p : I → ℝ) :
    separableWaveGrad D g' (Sum.elim q p) = Sum.elim (-(D *ᵥ q) + fun i ↦ g' (q i)) p := by rfl

/-- Exact Fréchet derivative of `Dynamics.separableWaveHamiltonian` for symmetric `D` and
differentiable scalar potential density `g`. -/
theorem hasFDerivAt_separableWaveHamiltonian {D : Matrix I I ℝ} (hD : D.IsSymm) {g g' : ℝ → ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (y : I ⊕ I → ℝ) :
    HasFDerivAt (separableWaveHamiltonian D g)
      (dotProductCLM (separableWaveGrad D g' y)) y := by
  have hPot : HasFDerivAt (fun w : I → ℝ ↦ ∑ i : I, g (w i))
      (dotProductCLM (fun i : I ↦ g' (y (Sum.inl i)))) (y ∘ Sum.inl) := by
    have hsep := Matrix.hasFDerivAt_separableScalar
      (φ := fun _ : I ↦ g) (φ' := fun _ : I ↦ g') (x := y ∘ Sum.inl)
      (fun i ↦ hg (y (Sum.inl i)))
    rwa [funext (Matrix.separableScalar_def _), Matrix.separableGrad_def] at hsep
  exact hasFDerivAt_kinetic_sub_quad_add hD.eq y hPot

/-- Canonical Hamiltonian vector field of `Dynamics.separableWaveHamiltonian`:
$J_{2I} \nabla H(q, p) = (p, D q - (g'(q_i))_{i \in I})$. -/
theorem poissonJ_mulVec_separableWaveGrad_sumElim [DecidableEq I]
    (D : Matrix I I ℝ) (g' : ℝ → ℝ) (q p : I → ℝ) :
    Matrix.poissonJ I ℝ *ᵥ separableWaveGrad D g' (Sum.elim q p) =
      Sum.elim p (D *ᵥ q - fun i ↦ g' (q i)) := by
  rw [separableWaveGrad_sumElim, Matrix.poissonJ_mulVec_sumElim]
  congr 1; ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring

/-- Cotangent-lift reduction identity for `Dynamics.separableWaveHamiltonian` when
$\Phi^{\mathsf{T}} \Phi = I_K$. -/
theorem reducedHamiltonian_cotangentLift_separableWave [Fintype K] [DecidableEq K]
    {Φ : Matrix I K ℝ} (hΦ : Φᵀ * Φ = 1) (D : Matrix I I ℝ) (g : ℝ → ℝ) (yhat : K ⊕ K → ℝ) :
    reducedHamiltonian (Matrix.cotangentLift Φ) (separableWaveHamiltonian D g) yhat =
      (1 / 2 : ℝ) * ((yhat ∘ Sum.inr) ⬝ᵥ (yhat ∘ Sum.inr)) -
        (1 / 2 : ℝ) * ((yhat ∘ Sum.inl) ⬝ᵥ ((Φᵀ * D * Φ) *ᵥ (yhat ∘ Sum.inl))) +
        ∑ i : I, g ((Φ *ᵥ (yhat ∘ Sum.inl)) i) := by
  rw [reducedHamiltonian_apply, Matrix.cotangentLift_mulVec, separableWaveHamiltonian_sumElim]
  have hkin : (Φ *ᵥ (yhat ∘ Sum.inr)) ⬝ᵥ (Φ *ᵥ (yhat ∘ Sum.inr)) =
      (yhat ∘ Sum.inr) ⬝ᵥ (yhat ∘ Sum.inr) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hΦ, one_mulVec]
  have helast : (Φ *ᵥ (yhat ∘ Sum.inl)) ⬝ᵥ (D *ᵥ (Φ *ᵥ (yhat ∘ Sum.inl))) =
      (yhat ∘ Sum.inl) ⬝ᵥ ((Φᵀ * D * Φ) *ᵥ (yhat ∘ Sum.inl)) := by
    rw [mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      ← Matrix.mul_assoc, dotProduct_comm]
  rw [hkin, helast]

/-- `Sum.elim` form of `Dynamics.reducedHamiltonian_cotangentLift_separableWave` when
$\Phi^{\mathsf{T}} \Phi = I_K$. -/
theorem reducedHamiltonian_cotangentLift_separableWave_sumElim [Fintype K] [DecidableEq K]
    {Φ : Matrix I K ℝ} (hΦ : Φᵀ * Φ = 1) (D : Matrix I I ℝ) (g : ℝ → ℝ) (qhat phat : K → ℝ) :
    reducedHamiltonian (Matrix.cotangentLift Φ) (separableWaveHamiltonian D g)
        (Sum.elim qhat phat) =
      (1 / 2 : ℝ) * (phat ⬝ᵥ phat) -
        (1 / 2 : ℝ) * (qhat ⬝ᵥ ((Φᵀ * D * Φ) *ᵥ qhat)) + ∑ i : I, g ((Φ *ᵥ qhat) i) := by
  simpa only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] using
    reducedHamiltonian_cotangentLift_separableWave hΦ D g (Sum.elim qhat phat)

end SeparableWaveHamiltonian

/-! ### 3. Gradient-Preserving spDEIM Reduced Hamiltonian and Conservation -/

section SpDeimWeights

variable {I M : Type*} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]

/-- Precomputed $O(|M|)$ quadrature weights $c_{U, p} = (E_p^{\mathsf{T}} U)^{-\mathsf{T}}
U^{\mathsf{T}} \mathbf{1}_I \in \mathbb{R}^M$ for gradient-preserving spDEIM. -/
noncomputable def spDeimWeights (U : Matrix I M ℝ) (p : M → I) : M → ℝ :=
  (((Matrix.deimSelectionMatrix p)ᵀ * U)⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ fun _ : I ↦ (1 : ℝ))

/-- Unfolded definition of `Dynamics.spDeimWeights`. -/
theorem spDeimWeights_def (U : Matrix I M ℝ) (p : M → I) :
    spDeimWeights U p =
      (((Matrix.deimSelectionMatrix p)ᵀ * U)⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ fun _ : I ↦ (1 : ℝ)) := by rfl

/-- `Dynamics.spDeimWeights U p` equals `Matrix.deimCoordZeta1` at the all-ones vector. -/
theorem spDeimWeights_eq_deimCoordZeta1 (U : Matrix I M ℝ) (p : M → I) :
    spDeimWeights U p =
      Matrix.deimCoordZeta1 U (Matrix.deimSelectionMatrix p) (fun _ : I ↦ (1 : ℝ)) := by
  rw [spDeimWeights_def, Matrix.deimCoordZeta1_def]

end SpDeimWeights

section SpDeim

variable {I K M : Type*} [Fintype I] [Fintype K] [Fintype M] [DecidableEq I] [DecidableEq M]

/-- Pagliantini's (2023) gradient-preserving spDEIM hyper-reduced Hamiltonian on `K ⊕ K → ℝ`:
$\widehat{H}_{\mathrm{spDEIM}}(\widehat{q}, \widehat{p}) = \frac{1}{2} \widehat{p}^{\mathsf{T}}
\widehat{p} - \frac{1}{2} \widehat{q}^{\mathsf{T}} (\Phi^{\mathsf{T}} D \Phi) \widehat{q} +
\mathbf{1}_I^{\mathsf{T}} \mathbb{P}_{U, p} h_g(\Phi \widehat{q})$. -/
noncomputable def spDeimHamiltonian (D : Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (U : Matrix I M ℝ) (p : M → I) (g : ℝ → ℝ) (yhat : K ⊕ K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((yhat ∘ Sum.inr) ⬝ᵥ (yhat ∘ Sum.inr)) -
    (1 / 2 : ℝ) * ((yhat ∘ Sum.inl) ⬝ᵥ ((Φᵀ * D * Φ) *ᵥ (yhat ∘ Sum.inl))) +
    (fun _ : I ↦ (1 : ℝ)) ⬝ᵥ
      (Matrix.deimProj U (Matrix.deimSelectionMatrix p) *ᵥ
        fun i : I ↦ g ((Φ *ᵥ (yhat ∘ Sum.inl)) i))

/-- Unfolded definition of `Dynamics.spDeimHamiltonian`. -/
theorem spDeimHamiltonian_def (D : Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (U : Matrix I M ℝ) (p : M → I) (g : ℝ → ℝ) (yhat : K ⊕ K → ℝ) :
    spDeimHamiltonian D Φ U p g yhat =
      (1 / 2 : ℝ) * ((yhat ∘ Sum.inr) ⬝ᵥ (yhat ∘ Sum.inr)) -
        (1 / 2 : ℝ) * ((yhat ∘ Sum.inl) ⬝ᵥ ((Φᵀ * D * Φ) *ᵥ (yhat ∘ Sum.inl))) +
        (fun _ : I ↦ (1 : ℝ)) ⬝ᵥ
          (Matrix.deimProj U (Matrix.deimSelectionMatrix p) *ᵥ
            fun i : I ↦ g ((Φ *ᵥ (yhat ∘ Sum.inl)) i)) := by rfl

@[simp, grind =] theorem spDeimHamiltonian_sumElim (D : Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (U : Matrix I M ℝ) (p : M → I) (g : ℝ → ℝ) (qhat phat : K → ℝ) :
    spDeimHamiltonian D Φ U p g (Sum.elim qhat phat) =
      (1 / 2 : ℝ) * (phat ⬝ᵥ phat) - (1 / 2 : ℝ) * (qhat ⬝ᵥ ((Φᵀ * D * Φ) *ᵥ qhat)) +
        (fun _ : I ↦ (1 : ℝ)) ⬝ᵥ
          (Matrix.deimProj U (Matrix.deimSelectionMatrix p) *ᵥ fun i : I ↦ g ((Φ *ᵥ qhat) i)) := by
  rfl

/-- Euclidean gradient of `Dynamics.spDeimHamiltonian` on `K ⊕ K → ℝ`, where the nonlinear force
uses the Hadamard product `(deimProjᵀ *ᵥ 1) * fun i ↦ g' ((Φ *ᵥ qhat) i)`. -/
noncomputable def spDeimGrad (D : Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (U : Matrix I M ℝ) (p : M → I) (g' : ℝ → ℝ) (yhat : K ⊕ K → ℝ) : K ⊕ K → ℝ :=
  Sum.elim
    (-((Φᵀ * D * Φ) *ᵥ (yhat ∘ Sum.inl)) +
      Φᵀ *ᵥ (((Matrix.deimProj U (Matrix.deimSelectionMatrix p))ᵀ *ᵥ fun _ : I ↦ (1 : ℝ)) *
        fun i : I ↦ g' ((Φ *ᵥ (yhat ∘ Sum.inl)) i)))
    (yhat ∘ Sum.inr)

/-- Unfolded definition of `Dynamics.spDeimGrad`. -/
theorem spDeimGrad_def (D : Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (U : Matrix I M ℝ) (p : M → I) (g' : ℝ → ℝ) (yhat : K ⊕ K → ℝ) :
    spDeimGrad D Φ U p g' yhat =
      Sum.elim
        (-((Φᵀ * D * Φ) *ᵥ (yhat ∘ Sum.inl)) +
          Φᵀ *ᵥ (((Matrix.deimProj U (Matrix.deimSelectionMatrix p))ᵀ *ᵥ fun _ : I ↦ (1 : ℝ)) *
            fun i : I ↦ g' ((Φ *ᵥ (yhat ∘ Sum.inl)) i)))
        (yhat ∘ Sum.inr) := by rfl

@[simp, grind =] theorem spDeimGrad_sumElim (D : Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (U : Matrix I M ℝ) (p : M → I) (g' : ℝ → ℝ) (qhat phat : K → ℝ) :
    spDeimGrad D Φ U p g' (Sum.elim qhat phat) =
      Sum.elim
        (-((Φᵀ * D * Φ) *ᵥ qhat) +
          Φᵀ *ᵥ (((Matrix.deimProj U (Matrix.deimSelectionMatrix p))ᵀ *ᵥ fun _ : I ↦ (1 : ℝ)) *
            fun i : I ↦ g' ((Φ *ᵥ qhat) i)))
        phat := by rfl

/-- Sparse $O(|M|)$-sample reduction of the nonlinear spDEIM potential term:
$\mathbf{1}_I^{\mathsf{T}} \mathbb{P}_{U, p} h_g(\Phi \widehat{q}) =
\sum_{j \in M} (c_{U, p})_j g((\Phi \widehat{q})_{p(j)})$. -/
theorem spDeim_nonlinear_eq_sum (Φ : Matrix I K ℝ) (U : Matrix I M ℝ) (p : M → I)
    (g : ℝ → ℝ) (qhat : K → ℝ) :
    (fun _ : I ↦ (1 : ℝ)) ⬝ᵥ
        (Matrix.deimProj U (Matrix.deimSelectionMatrix p) *ᵥ fun i : I ↦ g ((Φ *ᵥ qhat) i)) =
      ∑ j : M, spDeimWeights U p j * g ((Φ *ᵥ qhat) (p j)) := by
  let E := Matrix.deimSelectionMatrix p; let h : I → ℝ := fun i ↦ g ((Φ *ᵥ qhat) i)
  calc (fun _ : I ↦ (1 : ℝ)) ⬝ᵥ (Matrix.deimProj U E *ᵥ h)
      = ((Matrix.deimProj U E)ᵀ *ᵥ fun _ : I ↦ (1 : ℝ)) ⬝ᵥ h := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = (E *ᵥ spDeimWeights U p) ⬝ᵥ h := by
        rw [Matrix.transpose_deimProj_mulVec_eq, ← spDeimWeights_eq_deimCoordZeta1]
    _ = spDeimWeights U p ⬝ᵥ (Eᵀ *ᵥ h) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    _ = ∑ j : M, spDeimWeights U p j * g ((Φ *ᵥ qhat) (p j)) := by
        rw [Matrix.transpose_deimSelectionMatrix_mulVec]; rfl

/-- Full $O(|M|)$-sample representation of `Dynamics.spDeimHamiltonian` at `Sum.elim qhat phat`. -/
theorem spDeimHamiltonian_sumElim_eq_weighted_sum (D : Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (U : Matrix I M ℝ) (p : M → I) (g : ℝ → ℝ) (qhat phat : K → ℝ) :
    spDeimHamiltonian D Φ U p g (Sum.elim qhat phat) =
      (1 / 2 : ℝ) * (phat ⬝ᵥ phat) - (1 / 2 : ℝ) * (qhat ⬝ᵥ ((Φᵀ * D * Φ) *ᵥ qhat)) +
        ∑ j : M, spDeimWeights U p j * g ((Φ *ᵥ qhat) (p j)) := by
  rw [spDeimHamiltonian_sumElim, spDeim_nonlinear_eq_sum]

/-- Sparse $O(|K| \cdot |M|)$ evaluation of the nonlinear force term in `Dynamics.spDeimGrad`. -/
theorem spDeimGrad_nonlinear_eq_compressed (Φ : Matrix I K ℝ) (U : Matrix I M ℝ) (p : M → I)
    (g' : ℝ → ℝ) (qhat : K → ℝ) :
    Φᵀ *ᵥ (((Matrix.deimProj U (Matrix.deimSelectionMatrix p))ᵀ *ᵥ fun _ : I ↦ (1 : ℝ)) *
        fun i : I ↦ g' ((Φ *ᵥ qhat) i)) =
      (Φᵀ * Matrix.deimSelectionMatrix p) *ᵥ
        fun j : M ↦ spDeimWeights U p j * g' ((Φ *ᵥ qhat) (p j)) := by
  let E := Matrix.deimSelectionMatrix p; let f : I → ℝ := fun i ↦ g' ((Φ *ᵥ qhat) i)
  have hhad : (E *ᵥ spDeimWeights U p) * f = E *ᵥ fun j : M ↦ spDeimWeights U p j * f (p j) := by
    ext i
    simp only [E, Pi.mul_apply, mulVec, dotProduct, Matrix.deimSelectionMatrix_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hip
    · subst hip; ring
    · ring
  rw [Matrix.transpose_deimProj_mulVec_eq, ← spDeimWeights_eq_deimCoordZeta1, hhad, mulVec_mulVec]

/-- Exact Fréchet differentiability and Euclidean gradient of `Dynamics.spDeimHamiltonian`
everywhere on $\mathbb{R}^{K \sqcup K}$ when `D.IsSymm` and `∀ s, HasDerivAt g (g' s) s`. -/
theorem hasFDerivAt_spDeimHamiltonian {D : Matrix I I ℝ} (hD : D.IsSymm) (Φ : Matrix I K ℝ)
    (U : Matrix I M ℝ) (p : M → I) {g g' : ℝ → ℝ} (hg : ∀ s : ℝ, HasDerivAt g (g' s) s)
    (yhat : K ⊕ K → ℝ) :
    HasFDerivAt (spDeimHamiltonian D Φ U p g)
      (dotProductCLM (spDeimGrad D Φ U p g' yhat)) yhat := by
  let w : I → ℝ := (Matrix.deimProj U (Matrix.deimSelectionMatrix p))ᵀ *ᵥ fun _ : I ↦ (1 : ℝ)
  have hDsym : (Φᵀ * D * Φ)ᵀ = Φᵀ * D * Φ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hD.eq, Matrix.mul_assoc]
  have hPot : HasFDerivAt
      (fun v : K → ℝ ↦
        (fun _ : I ↦ (1 : ℝ)) ⬝ᵥ
          (Matrix.deimProj U (Matrix.deimSelectionMatrix p) *ᵥ fun i : I ↦ g ((Φ *ᵥ v) i)))
      (dotProductCLM (Φᵀ *ᵥ (w * fun i : I ↦ g' ((Φ *ᵥ (yhat ∘ Sum.inl)) i))))
      (yhat ∘ Sum.inl) := by
    have hPotEq : (fun v : K → ℝ ↦
          (fun _ : I ↦ (1 : ℝ)) ⬝ᵥ
            (Matrix.deimProj U (Matrix.deimSelectionMatrix p) *ᵥ fun i : I ↦ g ((Φ *ᵥ v) i))) =
        fun v : K → ℝ ↦ Matrix.separableScalar (fun i s ↦ w i * g s) (Φ *ᵥ v) := by
      ext v; rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.separableScalar_def]; rfl
    rw [hPotEq]
    have hsep := Matrix.hasFDerivAt_separableScalar_comp_mulVec
      (φ := fun i s ↦ w i * g s) (φ' := fun i s ↦ w i * g' s) Φ (yhat ∘ Sum.inl)
      (fun i ↦ (hg ((Φ *ᵥ (yhat ∘ Sum.inl)) i)).const_mul (w i))
    have hgrad : Matrix.separableGrad (fun i s ↦ w i * g' s) (Φ *ᵥ (yhat ∘ Sum.inl)) =
        w * fun i : I ↦ g' ((Φ *ᵥ (yhat ∘ Sum.inl)) i) := by
      ext i; rw [Matrix.separableGrad_apply, Pi.mul_apply]
    rwa [hgrad] at hsep
  exact hasFDerivAt_kinetic_sub_quad_add hDsym yhat hPot

variable [DecidableEq K]

/-- Canonical Hamiltonian vector field of the spDEIM hyper-reduced system at
`Sum.elim qhat phat`. -/
theorem poissonJ_mulVec_spDeimGrad_sumElim (D : Matrix I I ℝ) (Φ : Matrix I K ℝ)
    (U : Matrix I M ℝ) (p : M → I) (g' : ℝ → ℝ) (qhat phat : K → ℝ) :
    Matrix.poissonJ K ℝ *ᵥ spDeimGrad D Φ U p g' (Sum.elim qhat phat) =
      Sum.elim phat
        ((Φᵀ * D * Φ) *ᵥ qhat -
          Φᵀ *ᵥ (((Matrix.deimProj U (Matrix.deimSelectionMatrix p))ᵀ *ᵥ fun _ : I ↦ (1 : ℝ)) *
            fun i : I ↦ g' ((Φ *ᵥ qhat) i))) := by
  rw [spDeimGrad_sumElim, Matrix.poissonJ_mulVec_sumElim]
  congr 1; ext k; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring

/-- Instantaneous conservation of `Dynamics.spDeimHamiltonian` along any trajectory of
$\dot{\widehat{y}}(t) = J_{2K} \nabla \widehat{H}_{\mathrm{spDEIM}}(\widehat{y}(t))$. -/
theorem hasDerivAt_spDeimHamiltonian_eq_zero {D : Matrix I I ℝ} (hD : D.IsSymm)
    (Φ : Matrix I K ℝ) (U : Matrix I M ℝ) (p : M → I) {g g' : ℝ → ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) {yhat : ℝ → K ⊕ K → ℝ} {t : ℝ}
    (hyhat : HasDerivAt yhat (Matrix.poissonJ K ℝ *ᵥ spDeimGrad D Φ U p g' (yhat t)) t) :
    HasDerivAt (fun τ ↦ spDeimHamiltonian D Φ U p g (yhat τ)) 0 t :=
  hasDerivAt_hamiltonian_eq_zero hyhat (hasFDerivAt_spDeimHamiltonian hD Φ U p hg (yhat t))

/-- Exact conservation of `Dynamics.spDeimHamiltonian` on any convex time domain `s : Set ℝ`. -/
theorem spDeimHamiltonian_eq_on_convex {D : Matrix I I ℝ} (hD : D.IsSymm)
    (Φ : Matrix I K ℝ) (U : Matrix I M ℝ) (p : M → I) {g g' : ℝ → ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) {yhat : ℝ → K ⊕ K → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hyhat : ∀ τ ∈ s, HasDerivAt yhat (Matrix.poissonJ K ℝ *ᵥ spDeimGrad D Φ U p g' (yhat τ)) τ)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    spDeimHamiltonian D Φ U p g (yhat t) = spDeimHamiltonian D Φ U p g (yhat t₀) :=
  hamiltonian_eq_on_convex hs hyhat
    (fun τ _ ↦ hasFDerivAt_spDeimHamiltonian hD Φ U p hg (yhat τ)) ht ht₀

/-- Global exact conservation of `Dynamics.spDeimHamiltonian` along trajectories on `ℝ`. -/
theorem spDeimHamiltonian_eq_of_forall {D : Matrix I I ℝ} (hD : D.IsSymm)
    (Φ : Matrix I K ℝ) (U : Matrix I M ℝ) (p : M → I) {g g' : ℝ → ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) {yhat : ℝ → K ⊕ K → ℝ}
    (hyhat : ∀ τ : ℝ, HasDerivAt yhat (Matrix.poissonJ K ℝ *ᵥ spDeimGrad D Φ U p g' (yhat τ)) τ)
    (t t₀ : ℝ) :
    spDeimHamiltonian D Φ U p g (yhat t) = spDeimHamiltonian D Φ U p g (yhat t₀) :=
  spDeimHamiltonian_eq_on_convex hD Φ U p hg convex_univ (fun τ _ ↦ hyhat τ)
    (Set.mem_univ t) (Set.mem_univ t₀)

/-- Collinearity exactness of spDEIM: when $\Phi^{\mathsf{T}} \Phi = I_K$, $E_p^{\mathsf{T}} U$ is
invertible, and $h_g(\Phi \widehat{q}) \in \mathrm{ran}(U)$, `spDeimHamiltonian` coincides with the
exact cotangent-lift reduced Hamiltonian. -/
theorem spDeimHamiltonian_eq_reducedHamiltonian_of_mem_range
    (D : Matrix I I ℝ) {Φ : Matrix I K ℝ} (hΦ : Φᵀ * Φ = 1)
    {U : Matrix I M ℝ} {p : M → I} (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * U))
    (g : ℝ → ℝ) {yhat : K ⊕ K → ℝ}
    (hrange : (fun i : I ↦ g ((Φ *ᵥ (yhat ∘ Sum.inl)) i)) ∈ LinearMap.range U.mulVecLin) :
    spDeimHamiltonian D Φ U p g yhat =
      reducedHamiltonian (Matrix.cotangentLift Φ) (separableWaveHamiltonian D g) yhat := by
  obtain ⟨c, hc⟩ := hrange
  rw [Matrix.coe_mulVecLin] at hc
  rw [spDeimHamiltonian_def, reducedHamiltonian_cotangentLift_separableWave hΦ, ← hc,
    Matrix.deimProj_mulVec_of_mem_range hInv c, hc]
  congr 1; simp only [dotProduct, one_mul]

/-- Explicit `Sum.elim qhat phat` form of `spDeimHamiltonian_eq_reducedHamiltonian_of_mem_range`. -/
theorem spDeimHamiltonian_sumElim_eq_of_mem_range
    (D : Matrix I I ℝ) {Φ : Matrix I K ℝ} (hΦ : Φᵀ * Φ = 1)
    {U : Matrix I M ℝ} {p : M → I} (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * U))
    (g : ℝ → ℝ) {qhat : K → ℝ} (phat : K → ℝ)
    (hrange : (fun i : I ↦ g ((Φ *ᵥ qhat) i)) ∈ LinearMap.range U.mulVecLin) :
    spDeimHamiltonian D Φ U p g (Sum.elim qhat phat) =
      (1 / 2 : ℝ) * (phat ⬝ᵥ phat) - (1 / 2 : ℝ) * (qhat ⬝ᵥ ((Φᵀ * D * Φ) *ᵥ qhat)) +
        ∑ i : I, g ((Φ *ᵥ qhat) i) := by
  have hr : (fun i : I ↦ g ((Φ *ᵥ (Sum.elim qhat phat ∘ Sum.inl)) i)) ∈
      LinearMap.range U.mulVecLin := by simpa only [Sum.elim_comp_inl] using hrange
  rw [spDeimHamiltonian_eq_reducedHamiltonian_of_mem_range D hΦ hInv g hr,
    reducedHamiltonian_cotangentLift_separableWave_sumElim hΦ]

end SpDeim

end Dynamics

/-! ### 4. Concrete Cotangent-Lift, Symplectic-Shear, and spDEIM Witnesses on `Fin 2` and `Fin 1` -/

namespace Matrix

/-- **Cotangent-lift vs. symplectic-shear witness on `Fin 2` and `Fin 1`**: for the unit-column
basis $\Phi = \frac{1}{\sqrt{2}} [1, 1]^{\mathsf{T}}$, $\mathrm{CL}(\Phi)$ is both Euclidean
column-orthonormal and symplectic with $\mathrm{CL}(\Phi)^+ = \mathrm{CL}(\Phi)^{\mathsf{T}}$,
whereas the momentum-sheared matrix $\widetilde{V} = \begin{bmatrix} \Phi & \Phi \\ 0 & \Phi
\end{bmatrix}$ satisfies `IsSymplecticBasis` yet has $\widetilde{V}^{\mathsf{T}} \widetilde{V} =
\begin{bmatrix} 1 & 1 \\ 1 & 2 \end{bmatrix} \ne I_2$ and $\widetilde{V}^+ \ne
\widetilde{V}^{\mathsf{T}}$. -/
theorem cotangentLift_symplecticShear_witness_fin_two :
    let Φ : Matrix (Fin 2) (Fin 1) ℝ :=
      (1 / Real.sqrt 2) • Matrix.of fun i _ ↦ (![1, 1] : Fin 2 → ℝ) i
    let Vcl : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := cotangentLift Φ
    let Vshear : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks Φ Φ 0 Φ
    Φᵀ * Φ = 1 ∧
      IsQOrthonormal (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) Vcl ∧
      Vclᵀ * Vcl = 1 ∧
      IsSymplecticBasis Vcl ∧
      symplecticInv Vcl = Vclᵀ ∧
      IsSymplecticBasis Vshear ∧
      Vshearᵀ * Vshear = Matrix.fromBlocks 1 1 1 (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      Vshearᵀ * Vshear ≠ 1 ∧
      symplecticInv Vshear ≠ Vshearᵀ := by
  dsimp only
  let Φ : Matrix (Fin 2) (Fin 1) ℝ :=
    (1 / Real.sqrt 2) • Matrix.of fun i _ ↦ (![1, 1] : Fin 2 → ℝ) i
  let Vcl : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := cotangentLift Φ
  let Vshear : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks Φ Φ 0 Φ
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hΦ : Φᵀ * Φ = 1 := by
    ext i j; fin_cases i; fin_cases j
    change ∑ k : Fin 2, Φ k 0 * Φ k 0 = 1; rw [Fin.sum_univ_two]
    have h0 : Φ 0 0 = 1 / Real.sqrt 2 := by simp [Φ]
    have h1 : Φ 1 0 = 1 / Real.sqrt 2 := by simp [Φ]
    rw [h0, h1]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsqrt2_ne]; linarith
  have hΦ_qorth : IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ := by
    rw [isQOrthonormal_def, Matrix.mul_one]; exact hΦ
  have hshear_symp : IsSymplecticBasis Vshear := by
    rw [isSymplecticBasis_iff]; dsimp only [Vshear]
    rw [fromBlocks_transpose, transpose_zero, poissonJ_def, poissonJ_def, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
      neg_zero, add_zero, zero_add, hΦ, neg_add_cancel]
  have hshear_gram : Vshearᵀ * Vshear =
      Matrix.fromBlocks 1 1 1 (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    dsimp only [Vshear]; rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, hΦ, two_smul]
  have hshear_ne_one : Vshearᵀ * Vshear ≠ 1 := by
    intro h1
    have hval := congrFun (congrFun (hshear_gram.symm.trans h1) (Sum.inl 0)) (Sum.inr 0)
    simp only [fromBlocks_apply₁₂, one_apply_eq, one_apply_ne Sum.inl_ne_inr] at hval
    norm_num at hval
  have hshear_inv_ne : symplecticInv Vshear ≠ Vshearᵀ := by
    intro heq
    have hinv : symplecticInv Vshear = Matrix.fromBlocks Φᵀ (-Φᵀ) 0 Φᵀ := by
      dsimp only [Vshear]
      rw [symplecticInv_def, poissonJ_transpose, poissonJ_def, poissonJ_def, fromBlocks_neg,
        fromBlocks_transpose, transpose_zero, fromBlocks_multiply, fromBlocks_multiply]
      simp only [neg_zero, neg_neg, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
    have hval := congrFun (congrFun (hinv.symm.trans heq) (Sum.inl 0)) (Sum.inr 0)
    have hLHS : (Matrix.fromBlocks Φᵀ (-Φᵀ) (0 : Matrix (Fin 1) (Fin 2) ℝ) Φᵀ)
        (Sum.inl 0) (Sum.inr 0) = -(1 / Real.sqrt 2) := by simp [Φ, Function.swap]
    have hRHS : Vshearᵀ (Sum.inl 0) (Sum.inr 0) = 0 := by simp [Vshear]
    rw [hLHS, hRHS] at hval
    exact div_ne_zero one_ne_zero hsqrt2_ne (neg_eq_zero.mp hval)
  exact ⟨hΦ, hΦ_qorth.cotangentLift_one, cotangentLift_transpose_mul_self hΦ,
    isSymplecticBasis_cotangentLift hΦ, symplecticInv_cotangentLift_eq_transpose Φ,
    hshear_symp, hshear_gram, hshear_ne_one, hshear_inv_ne⟩

end Matrix

namespace Dynamics

/-- **Intended-domain spDEIM witness on `Fin 2` and `Fin 1`**: for symmetric stiffness $D = -I_2$,
quartic potential density $g(s) = \frac{1}{4} s^4$, unit-column mode
$\Phi = \frac{1}{\sqrt{2}} [1, 1]^{\mathsf{T}}$, and constant DEIM mode $U = [1, 1]^{\mathsf{T}}$
with sensor $p(0) = 0$, all spDEIM hypotheses hold simultaneously, `spDeimWeights U p 0 = 2`, and
`spDeimHamiltonian` reproduces the exact cotangent-lift reduced Hamiltonian everywhere. -/
theorem spDeim_witness_fin_two :
    let D : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Φ : Matrix (Fin 2) (Fin 1) ℝ :=
      (1 / Real.sqrt 2) • Matrix.of fun i _ ↦ (![1, 1] : Fin 2 → ℝ) i
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let p : Fin 1 → Fin 2 := fun _ ↦ 0
    let g : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) * s ^ 4
    let g' : ℝ → ℝ := fun s ↦ s ^ 3
    D.IsSymm ∧
      Φᵀ * Φ = 1 ∧
      IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * U) ∧
      spDeimWeights U p 0 = 2 ∧
      (∀ yhat : Fin 1 ⊕ Fin 1 → ℝ,
        HasFDerivAt (spDeimHamiltonian D Φ U p g)
          (dotProductCLM (spDeimGrad D Φ U p g' yhat)) yhat) ∧
      (∀ yhat : Fin 1 ⊕ Fin 1 → ℝ,
        spDeimHamiltonian D Φ U p g yhat =
          reducedHamiltonian (Matrix.cotangentLift Φ) (separableWaveHamiltonian D g) yhat) := by
  dsimp only
  let D : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Φ : Matrix (Fin 2) (Fin 1) ℝ :=
    (1 / Real.sqrt 2) • Matrix.of fun i _ ↦ (![1, 1] : Fin 2 → ℝ) i
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let p : Fin 1 → Fin 2 := fun _ ↦ 0
  let g : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) * s ^ 4
  let g' : ℝ → ℝ := fun s ↦ s ^ 3
  have hD : D.IsSymm := by change Dᵀ = D; rw [transpose_neg, transpose_one]
  have hΦ : Φᵀ * Φ = 1 := Matrix.cotangentLift_symplecticShear_witness_fin_two.1
  have hEtU : (Matrix.deimSelectionMatrix p)ᵀ * U = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.transpose_deimSelectionMatrix_mul, U]
  have hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * U) := hEtU ▸ isUnit_one
  have hw : spDeimWeights U p 0 = 2 := by
    rw [spDeimWeights_def, hEtU, inv_one, transpose_one, one_mulVec]
    simp only [U, mulVec, dotProduct, transpose_apply, of_apply, Fin.sum_univ_two, mul_one]
    norm_num
  have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * s ^ 3) s := by
      simpa only [Nat.cast_ofNat, Nat.add_sub_cancel] using hasDerivAt_pow 4 s
    exact (hpow.const_mul (1 / 4 : ℝ)).congr_deriv (by dsimp only [g']; ring)
  refine ⟨hD, hΦ, hInv, hw, fun yhat ↦ hasFDerivAt_spDeimHamiltonian hD Φ U p hg yhat,
    fun yhat ↦ spDeimHamiltonian_eq_reducedHamiltonian_of_mem_range D hΦ hInv g ?_⟩
  refine ⟨fun _ ↦ g ((1 / Real.sqrt 2) * yhat (Sum.inl 0)), ?_⟩
  ext i
  have hΦq : (Φ *ᵥ (yhat ∘ Sum.inl)) i = (1 / Real.sqrt 2) * yhat (Sum.inl 0) := by
    fin_cases i <;> simp [Φ, mulVec, dotProduct]
  rw [Matrix.coe_mulVecLin, hΦq]; simp [U, mulVec, dotProduct]

end Dynamics
