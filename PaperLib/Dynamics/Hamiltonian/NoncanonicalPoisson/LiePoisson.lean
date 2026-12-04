module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Finite-Dimensional Lie–Poisson Brackets, Magnus Order-Two Generators, and Midpoint Casimirs

Coordinate-intrinsic Lie–Poisson Hamiltonian theory on the dual of a finite-dimensional real Lie
algebra $(\mathbb{R}^n, [\cdot, \cdot])$ (`Fin n → ℝ` equipped with
`[Bracket (Fin n → ℝ) (Fin n → ℝ)]` and `[PaperLib.Dynamics.IsModuleLieBracket ℝ (Fin n → ℝ)]`,
automatically synthesized from any compatible `[LieRing (Fin n → ℝ)]` and
`[LieAlgebra ℝ (Fin n → ℝ)]`), building on
`PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic`:
infinitesimal coadjoint operators, minus and plus Lie–Poisson operator fields, the Marsden–Ratiu
Lie–Poisson Jacobi theorem, second-order Magnus Lie-algebra and skew-matrix generators, and exact
conservation of symmetric quadratic Casimir invariants under implicit-midpoint discretization.

## Main declarations

- **Ambient-module Lie bracket mixins**: `PaperLib.Dynamics.IsAddLieBracket`,
  `PaperLib.Dynamics.IsModuleLieBracket`,
  `PaperLib.Dynamics.instIsAddLieBracketOfLieRing`,
  `PaperLib.Dynamics.instIsModuleLieBracketOfLieAlgebra`,
  `PaperLib.Dynamics.IsAddLieBracket.toLieRing`,
  `PaperLib.Dynamics.IsModuleLieBracket.toLieAlgebra`,
  `PaperLib.Dynamics.IsAddLieBracket.lie_skew`, `PaperLib.Dynamics.IsAddLieBracket.lie_lie`,
  `PaperLib.Dynamics.IsAddLieBracket.lie_jacobi`.
- **Infinitesimal coadjoint operator**: `PaperLib.Dynamics.coadjointInfinitesimal`,
  `PaperLib.Dynamics.dotProduct_coadjointInfinitesimal`,
  `PaperLib.Dynamics.dotProduct_coadjointInfinitesimal_right`,
  `PaperLib.Dynamics.dotProduct_coadjointInfinitesimal_self`,
  `PaperLib.Dynamics.coadjointInfinitesimal_lie`.
- **Lie–Poisson operator fields**: `PaperLib.Dynamics.liePoissonOperatorMinus`,
  `PaperLib.Dynamics.liePoissonOperatorPlus`, `PaperLib.Dynamics.liePoissonOperatorMinusLinear`,
  `PaperLib.Dynamics.liePoissonOperatorPlusLinear`,
  `PaperLib.Dynamics.liePoissonOperatorMinus_mulVec`,
  `PaperLib.Dynamics.liePoissonOperatorPlus_mulVec`,
  `PaperLib.Dynamics.dotProduct_liePoissonOperatorMinus_mulVec`,
  `PaperLib.Dynamics.dotProduct_liePoissonOperatorPlus_mulVec`,
  `PaperLib.Dynamics.noncanonicalBracket_liePoissonOperatorMinus`,
  `PaperLib.Dynamics.noncanonicalBracket_liePoissonOperatorPlus`,
  `PaperLib.Dynamics.noncanonicalHamiltonianVec_liePoissonOperatorMinus`,
  `PaperLib.Dynamics.noncanonicalHamiltonianVec_liePoissonOperatorPlus`,
  `PaperLib.Dynamics.liePoissonOperatorMinus_linear`,
  `PaperLib.Dynamics.liePoissonOperatorPlus_linear`.
- **Marsden–Ratiu Lie–Poisson theorem**:
  `PaperLib.Dynamics.isSkewSymmetricOperatorField_liePoissonOperatorMinus`,
  `PaperLib.Dynamics.isSkewSymmetricOperatorField_liePoissonOperatorPlus`,
  `PaperLib.Dynamics.satisfiesJacobiIdentity_neg_iff`,
  `PaperLib.Dynamics.grad_noncanonicalBracket_liePoissonOperatorPlus`,
  `PaperLib.Dynamics.satisfiesJacobiIdentity_liePoissonOperatorPlus`,
  `PaperLib.Dynamics.satisfiesJacobiIdentity_liePoissonOperatorMinus`,
  `PaperLib.Dynamics.isPoissonOperatorField_liePoissonOperatorPlus`,
  `PaperLib.Dynamics.isPoissonOperatorField_liePoissonOperatorMinus`.
- **Second-order Magnus generator**: `PaperLib.Dynamics.magnusOrderTwo`,
  `PaperLib.Dynamics.magnusOrderTwo_zero_dt`, `PaperLib.Dynamics.magnusOrderTwo_of_lie_eq_zero`,
  `PaperLib.Dynamics.magnusOrderTwo_self`, `PaperLib.Dynamics.magnusOrderTwo_neg_dt_swap`,
  `PaperLib.Dynamics.magnusOrderTwoMatrix`, `PaperLib.Dynamics.magnusOrderTwoMatrix_zero_dt`,
  `PaperLib.Dynamics.magnusOrderTwoMatrix_of_commute`,
  `PaperLib.Dynamics.magnusOrderTwoMatrix_neg_dt_swap`,
  `PaperLib.Dynamics.transpose_magnusOrderTwoMatrix_of_transpose_eq_neg`.
- **Implicit-midpoint quadratic Casimir conservation**:
  `PaperLib.Dynamics.grad_dotProduct_const_left`, `PaperLib.Dynamics.grad_quadraticForm_of_isSymm`,
  `PaperLib.Dynamics.isCasimirInvariant_quadratic_iff`,
  `PaperLib.Dynamics.IsCasimirInvariant.dotProduct_mulVec_eq_zero_of_isSymm`,
  `PaperLib.Dynamics.quadratic_eq_of_implicitMidpoint_step`,
  `PaperLib.Dynamics.IsCasimirInvariant.quadratic_eq_of_implicitMidpoint_step`,
  `PaperLib.Dynamics.quadratic_eq_of_linear_implicitMidpoint_step`.
- **Three-dimensional cross-product Lie–Poisson witnesses**:
  `PaperLib.Dynamics.crossLieAlgebra`, `PaperLib.Dynamics.liePoissonOperatorMinus_cross_mulVec`,
  `PaperLib.Dynamics.isCasimirInvariant_normSq_cross`,
  `PaperLib.Dynamics.exists_liePoissonOperatorMinus_ne_zero`,
  `PaperLib.Dynamics.exists_implicitMidpoint_quadratic_step_ne`,
  `PaperLib.Dynamics.exists_magnusOrderTwo_ne_trapezoidal`.
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix

/-! ### Ambient-group and ambient-module Lie bracket mixins -/

section ModuleLieBracket

/-- Mixin `Prop` class stating that `Bracket M M` satisfies the Lie ring axioms with respect to
the ambient `AddCommGroup M` structure. -/
class IsAddLieBracket (M : Type*) [AddCommGroup M] [Bracket M M] : Prop where
  /-- Left additivity of the Lie bracket. -/
  add_lie : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  /-- Right additivity of the Lie bracket. -/
  lie_add : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  /-- Alternating property `⁅x, x⁆ = 0`. -/
  lie_self : ∀ x : M, ⁅x, x⁆ = 0
  /-- Leibniz / Jacobi derivation property `⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`. -/
  leibniz_lie : ∀ x y z : M, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆

/-- Mixin `Prop` class stating that `Bracket M M` on an `R`-module `M` satisfies the Lie algebra
axioms with respect to the ambient `AddCommGroup M` and `Module R M` structures. On coordinate
spaces `M = Fin n → ℝ`, this ensures bilinearity of `⁅·, ·⁆` with respect to `Pi.addCommGroup` and
`Pi.module` (avoiding diamonds with `LieRing.toAddCommGroup` and `LieAlgebra.toModule`), while
being synthesized automatically from any compatible `[LieRing M]` and `[LieAlgebra R M]`. -/
class IsModuleLieBracket (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Bracket M M] : Prop extends IsAddLieBracket M where
  /-- Left `R`-linearity of the Lie bracket. -/
  smul_lie : ∀ (c : R) (x y : M), ⁅c • x, y⁆ = c • ⁅x, y⁆
  /-- Right `R`-linearity of the Lie bracket. -/
  lie_smul : ∀ (c : R) (x y : M), ⁅x, c • y⁆ = c • ⁅x, y⁆

/-- Every `LieRing L` satisfies `PaperLib.Dynamics.IsAddLieBracket L` with respect to its underlying
`AddCommGroup` structure. -/
instance instIsAddLieBracketOfLieRing {L : Type*} [instR : LieRing L] :
    @IsAddLieBracket L instR.toAddCommGroup instR.toBracket where
  add_lie := _root_.add_lie
  lie_add := _root_.lie_add
  lie_self := _root_.lie_self
  leibniz_lie := _root_.leibniz_lie

/-- Every `LieAlgebra R L` satisfies `PaperLib.Dynamics.IsModuleLieBracket R L` with respect to its
underlying `AddCommGroup` and `Module R` structures. -/
instance instIsModuleLieBracketOfLieAlgebra {R L : Type*} [CommRing R]
    [instR : LieRing L] [instA : LieAlgebra R L] :
    @IsModuleLieBracket R L _ instR.toAddCommGroup instA.toModule instR.toBracket where
  add_lie := _root_.add_lie
  lie_add := _root_.lie_add
  smul_lie := _root_.smul_lie
  lie_smul := _root_.lie_smul
  lie_self := _root_.lie_self
  leibniz_lie := _root_.leibniz_lie

/-- Every associative ring `A` equipped with its commutator `⁅x, y⁆ = x * y - y * x` satisfies
`PaperLib.Dynamics.IsAddLieBracket A`. -/
instance instIsAddLieBracketOfRing {A : Type*} [Ring A] :
    IsAddLieBracket A where
  add_lie x y z := by simp only [Ring.lie_def, add_mul, mul_add]; abel
  lie_add x y z := by simp only [Ring.lie_def, mul_add, add_mul]; abel
  lie_self x := by simp only [Ring.lie_def, sub_self]
  leibniz_lie x y z := by simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

/-- Every associative `R`-algebra `A` equipped with its commutator `⁅x, y⁆ = x * y - y * x`
satisfies `PaperLib.Dynamics.IsModuleLieBracket R A`. -/
instance instIsModuleLieBracketOfAlgebra {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] : IsModuleLieBracket R A where
  smul_lie c x y := by simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_sub]
  lie_smul c x y := by simp only [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_sub]

namespace IsAddLieBracket

variable {M : Type*} [AddCommGroup M] [Bracket M M] [IsAddLieBracket M]

/-- Canonical `LieRing M` reconstructed from `PaperLib.Dynamics.IsAddLieBracket M` extending the
ambient
`AddCommGroup M`. -/
@[instance_reducible]
def toLieRing : LieRing M where
  add_lie := add_lie
  lie_add := lie_add
  lie_self := lie_self
  leibniz_lie := leibniz_lie

@[simp] theorem zero_lie (x : M) : ⁅(0 : M), x⁆ = 0 := by
  have h : ⁅(0 : M) + 0, x⁆ = ⁅(0 : M), x⁆ + ⁅(0 : M), x⁆ := add_lie 0 0 x
  rw [zero_add] at h
  exact left_eq_add.mp h

@[simp] theorem lie_zero (x : M) : ⁅x, (0 : M)⁆ = 0 := by
  have h : ⁅x, (0 : M) + 0⁆ = ⁅x, (0 : M)⁆ + ⁅x, (0 : M)⁆ := lie_add x 0 0
  rw [zero_add] at h
  exact left_eq_add.mp h

@[simp] theorem neg_lie (x y : M) : ⁅-x, y⁆ = -⁅x, y⁆ := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← add_lie, neg_add_cancel, zero_lie]

@[simp] theorem lie_neg (x y : M) : ⁅x, -y⁆ = -⁅x, y⁆ := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← lie_add, neg_add_cancel, lie_zero]

theorem sub_lie (x y z : M) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  rw [sub_eq_add_neg, add_lie, neg_lie, ← sub_eq_add_neg]

theorem lie_sub (x y z : M) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  rw [sub_eq_add_neg, lie_add, lie_neg, ← sub_eq_add_neg]

/-- Skew-symmetry `⁅y, x⁆ = -⁅x, y⁆` from `lie_self` and bi-additivity. -/
theorem lie_skew (x y : M) : ⁅y, x⁆ = -⁅x, y⁆ := by
  have h : ⁅x + y, x + y⁆ = 0 := lie_self (x + y)
  rw [add_lie, lie_add, lie_add, lie_self, lie_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Rearranged Leibniz rule `⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆`. -/
theorem lie_lie (x y z : M) : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ := by
  rw [leibniz_lie x y z, add_sub_cancel_right]

/-- Cyclic Jacobi identity `⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0`. -/
theorem lie_jacobi (x y z : M) : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  rw [lie_skew ⁅x, y⁆ z, lie_lie x y z, lie_skew z x, lie_neg]
  abel

theorem lie_finset_sum {ι : Type*} (s : Finset ι) (x : M) (f : ι → M) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact lie_zero x
  | insert a s ha ih => rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]

theorem finset_sum_lie {ι : Type*} (s : Finset ι) (f : ι → M) (y : M) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero_lie y
  | insert a s ha ih => rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]

end IsAddLieBracket

namespace IsModuleLieBracket

/-- Canonical `LieAlgebra R M` reconstructed from `PaperLib.Dynamics.IsModuleLieBracket R M`
extending the
ambient `Module R M`. -/
@[instance_reducible]
def toLieAlgebra (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Bracket M M]
    [IsModuleLieBracket R M] : @LieAlgebra R M _ IsAddLieBracket.toLieRing :=
  let _ : LieRing M := IsAddLieBracket.toLieRing
  { lie_smul := lie_smul (R := R) }

end IsModuleLieBracket

end ModuleLieBracket

private lemma pi_eq_sum_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • (Pi.single i 1 : Fin n → ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-! ### Infinitesimal coadjoint operator and Lie–Poisson operator fields -/

section BracketDefs

variable {n : ℕ} [Bracket (Fin n → ℝ) (Fin n → ℝ)]

/-- Infinitesimal coadjoint action $\mathrm{ad}^*_\xi \mu$ on `Fin n → ℝ` (identifying
$(\mathbb{R}^n)^* \simeq \mathbb{R}^n$ via the Euclidean dot product), characterized by
$(\mathrm{ad}^*_\xi \mu) \cdot \eta = \mu \cdot [\xi, \eta]$. -/
def coadjointInfinitesimal (ξ μ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ dotProduct μ ⁅ξ, (Pi.single i 1 : Fin n → ℝ)⁆

theorem coadjointInfinitesimal_def (ξ μ : Fin n → ℝ) :
    coadjointInfinitesimal ξ μ =
      fun i ↦ dotProduct μ ⁅ξ, (Pi.single i 1 : Fin n → ℝ)⁆ := by rfl

@[simp, grind =] theorem coadjointInfinitesimal_apply (ξ μ : Fin n → ℝ) (i : Fin n) :
    coadjointInfinitesimal ξ μ i = dotProduct μ ⁅ξ, (Pi.single i 1 : Fin n → ℝ)⁆ := by rfl

@[simp] theorem coadjointInfinitesimal_zero_right (ξ : Fin n → ℝ) :
    coadjointInfinitesimal ξ 0 = 0 := by
  ext i; simp

/-- Additivity of `PaperLib.Dynamics.coadjointInfinitesimal` in the momentum covector `μ`. -/
theorem coadjointInfinitesimal_add_right (ξ μ₁ μ₂ : Fin n → ℝ) :
    coadjointInfinitesimal ξ (μ₁ + μ₂) =
      coadjointInfinitesimal ξ μ₁ + coadjointInfinitesimal ξ μ₂ := by
  ext i
  simp only [coadjointInfinitesimal_apply, Pi.add_apply, add_dotProduct]

@[simp] theorem coadjointInfinitesimal_neg_right (ξ μ : Fin n → ℝ) :
    coadjointInfinitesimal ξ (-μ) = -coadjointInfinitesimal ξ μ := by
  ext i
  simp only [coadjointInfinitesimal_apply, Pi.neg_apply, neg_dotProduct]

/-- Real scalar homogeneity of `PaperLib.Dynamics.coadjointInfinitesimal` in `μ`. -/
theorem coadjointInfinitesimal_smul_right (c : ℝ) (ξ μ : Fin n → ℝ) :
    coadjointInfinitesimal ξ (c • μ) = c • coadjointInfinitesimal ξ μ := by
  ext i
  simp only [coadjointInfinitesimal_apply, Pi.smul_apply, smul_dotProduct]

/-- Minus Lie–Poisson matrix operator field $\Lambda_-(\mu)_{ij} = -\mu \cdot [e_i, e_j]$
generating body-frame reduced Lie–Poisson dynamics
$\{f, g\}_-(\mu) = -\mu \cdot [\nabla f, \nabla g]$. -/
def liePoissonOperatorMinus (μ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ -dotProduct μ ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆

theorem liePoissonOperatorMinus_def (μ : Fin n → ℝ) :
    liePoissonOperatorMinus μ =
      Matrix.of fun i j ↦
        -dotProduct μ ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆ := by rfl

@[simp, grind =] theorem liePoissonOperatorMinus_apply (μ : Fin n → ℝ) (i j : Fin n) :
    liePoissonOperatorMinus μ i j =
      -dotProduct μ ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆ := by rfl

/-- Plus Lie–Poisson matrix operator field $\Lambda_+(\mu)_{ij} = \mu \cdot [e_i, e_j]$
generating spatial-frame Lie–Poisson dynamics
$\{f, g\}_+(\mu) = \mu \cdot [\nabla f, \nabla g]$. -/
def liePoissonOperatorPlus (μ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ dotProduct μ ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆

theorem liePoissonOperatorPlus_def (μ : Fin n → ℝ) :
    liePoissonOperatorPlus μ =
      Matrix.of fun i j ↦
        dotProduct μ ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆ := by rfl

@[simp, grind =] theorem liePoissonOperatorPlus_apply (μ : Fin n → ℝ) (i j : Fin n) :
    liePoissonOperatorPlus μ i j =
      dotProduct μ ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆ := by rfl

/-- Sign relation $\Lambda_-(\mu) = -\Lambda_+(\mu)$. -/
theorem liePoissonOperatorMinus_eq_neg_liePoissonOperatorPlus (μ : Fin n → ℝ) :
    liePoissonOperatorMinus μ = -liePoissonOperatorPlus μ := by
  ext i j; simp

/-- Sign relation $\Lambda_+(\mu) = -\Lambda_-(\mu)$. -/
theorem liePoissonOperatorPlus_eq_neg_liePoissonOperatorMinus (μ : Fin n → ℝ) :
    liePoissonOperatorPlus μ = -liePoissonOperatorMinus μ := by
  ext i j; simp

@[simp] theorem liePoissonOperatorMinus_zero :
    liePoissonOperatorMinus (0 : Fin n → ℝ) = 0 := by
  ext i j; simp

@[simp] theorem liePoissonOperatorPlus_zero :
    liePoissonOperatorPlus (0 : Fin n → ℝ) = 0 := by
  ext i j; simp

/-- Additivity of `PaperLib.Dynamics.liePoissonOperatorMinus` in `μ`. -/
theorem liePoissonOperatorMinus_add (μ₁ μ₂ : Fin n → ℝ) :
    liePoissonOperatorMinus (μ₁ + μ₂) =
      liePoissonOperatorMinus μ₁ + liePoissonOperatorMinus μ₂ := by
  ext i j
  simp only [liePoissonOperatorMinus_apply, add_dotProduct, Matrix.add_apply]
  ring

/-- Additivity of `PaperLib.Dynamics.liePoissonOperatorPlus` in `μ`. -/
theorem liePoissonOperatorPlus_add (μ₁ μ₂ : Fin n → ℝ) :
    liePoissonOperatorPlus (μ₁ + μ₂) =
      liePoissonOperatorPlus μ₁ + liePoissonOperatorPlus μ₂ := by
  ext i j
  simp only [liePoissonOperatorPlus_apply, add_dotProduct, Matrix.add_apply]

/-- Real scalar homogeneity of `PaperLib.Dynamics.liePoissonOperatorMinus` in `μ`. -/
theorem liePoissonOperatorMinus_smul (a : ℝ) (μ : Fin n → ℝ) :
    liePoissonOperatorMinus (a • μ) = a • liePoissonOperatorMinus μ := by
  ext i j
  simp only [liePoissonOperatorMinus_apply, smul_dotProduct, smul_eq_mul, Matrix.smul_apply]
  ring

/-- Real scalar homogeneity of `PaperLib.Dynamics.liePoissonOperatorPlus` in `μ`. -/
theorem liePoissonOperatorPlus_smul (a : ℝ) (μ : Fin n → ℝ) :
    liePoissonOperatorPlus (a • μ) = a • liePoissonOperatorPlus μ := by
  ext i j
  simp only [liePoissonOperatorPlus_apply, smul_dotProduct, Matrix.smul_apply]

/-- Linear combination law for `PaperLib.Dynamics.liePoissonOperatorMinus`. -/
theorem liePoissonOperatorMinus_linear (a b : ℝ) (μ₁ μ₂ : Fin n → ℝ) :
    liePoissonOperatorMinus (a • μ₁ + b • μ₂) =
      a • liePoissonOperatorMinus μ₁ + b • liePoissonOperatorMinus μ₂ := by
  rw [liePoissonOperatorMinus_add, liePoissonOperatorMinus_smul, liePoissonOperatorMinus_smul]

/-- Linear combination law for `PaperLib.Dynamics.liePoissonOperatorPlus`. -/
theorem liePoissonOperatorPlus_linear (a b : ℝ) (μ₁ μ₂ : Fin n → ℝ) :
    liePoissonOperatorPlus (a • μ₁ + b • μ₂) =
      a • liePoissonOperatorPlus μ₁ + b • liePoissonOperatorPlus μ₂ := by
  rw [liePoissonOperatorPlus_add, liePoissonOperatorPlus_smul, liePoissonOperatorPlus_smul]

/-- `PaperLib.Dynamics.liePoissonOperatorMinus` bundled as an `ℝ`-linear map
`(Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ`. -/
def liePoissonOperatorMinusLinear : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := liePoissonOperatorMinus
  map_add' := liePoissonOperatorMinus_add
  map_smul' := liePoissonOperatorMinus_smul

@[simp] theorem liePoissonOperatorMinusLinear_apply (μ : Fin n → ℝ) :
    liePoissonOperatorMinusLinear μ = liePoissonOperatorMinus μ := by rfl

/-- `PaperLib.Dynamics.liePoissonOperatorPlus` bundled as an `ℝ`-linear map
`(Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ`. -/
def liePoissonOperatorPlusLinear : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := liePoissonOperatorPlus
  map_add' := liePoissonOperatorPlus_add
  map_smul' := liePoissonOperatorPlus_smul

@[simp] theorem liePoissonOperatorPlusLinear_apply (μ : Fin n → ℝ) :
    liePoissonOperatorPlusLinear μ = liePoissonOperatorPlus μ := by rfl

end BracketDefs

section AddLieOperators

variable {n : ℕ} [Bracket (Fin n → ℝ) (Fin n → ℝ)] [IsAddLieBracket (Fin n → ℝ)]

@[simp] theorem coadjointInfinitesimal_zero_left (μ : Fin n → ℝ) :
    coadjointInfinitesimal 0 μ = 0 := by
  ext i
  simp [coadjointInfinitesimal_apply]

/-- Additivity of `PaperLib.Dynamics.coadjointInfinitesimal` in the Lie algebra generator `ξ`. -/
theorem coadjointInfinitesimal_add_left (ξ₁ ξ₂ μ : Fin n → ℝ) :
    coadjointInfinitesimal (ξ₁ + ξ₂) μ =
      coadjointInfinitesimal ξ₁ μ + coadjointInfinitesimal ξ₂ μ := by
  ext i
  simp only [coadjointInfinitesimal_apply, Pi.add_apply, IsAddLieBracket.add_lie, dotProduct_add]

@[simp] theorem coadjointInfinitesimal_neg_left (ξ μ : Fin n → ℝ) :
    coadjointInfinitesimal (-ξ) μ = -coadjointInfinitesimal ξ μ := by
  ext i
  simp only [coadjointInfinitesimal_apply, Pi.neg_apply, IsAddLieBracket.neg_lie, dotProduct_neg]

/-- Pointwise skew-symmetry of `PaperLib.Dynamics.liePoissonOperatorPlus`. -/
theorem isSkewSymmetricOperatorField_liePoissonOperatorPlus :
    IsSkewSymmetricOperatorField (liePoissonOperatorPlus (n := n)) := by
  intro μ
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, liePoissonOperatorPlus_apply]
  rw [IsAddLieBracket.lie_skew (Pi.single j 1 : Fin n → ℝ) (Pi.single i 1 : Fin n → ℝ),
    dotProduct_neg, neg_neg]

/-- Pointwise skew-symmetry of `PaperLib.Dynamics.liePoissonOperatorMinus`. -/
theorem isSkewSymmetricOperatorField_liePoissonOperatorMinus :
    IsSkewSymmetricOperatorField (liePoissonOperatorMinus (n := n)) := by
  intro μ
  rw [liePoissonOperatorMinus_eq_neg_liePoissonOperatorPlus, Matrix.transpose_neg,
    isSkewSymmetricOperatorField_liePoissonOperatorPlus μ]

end AddLieOperators

section LiePoissonOperators

variable {n : ℕ} [Bracket (Fin n → ℝ) (Fin n → ℝ)] [IsModuleLieBracket ℝ (Fin n → ℝ)]

/-- Defining duality identity $(\mathrm{ad}^*_\xi \mu) \cdot \eta = \mu \cdot [\xi, \eta]$ for all
$\xi, \mu, \eta \in \mathbb{R}^n$. -/
theorem dotProduct_coadjointInfinitesimal (ξ μ η : Fin n → ℝ) :
    dotProduct (coadjointInfinitesimal ξ μ) η = dotProduct μ ⁅ξ, η⁆ := by
  conv_rhs =>
    rw [pi_eq_sum_single η, IsAddLieBracket.lie_finset_sum Finset.univ, dotProduct_sum]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coadjointInfinitesimal_apply, IsModuleLieBracket.lie_smul (R := ℝ), dotProduct_smul,
    smul_eq_mul, mul_comm]

/-- Commuted pairing identity $\eta \cdot (\mathrm{ad}^*_\xi \mu) = \mu \cdot [\xi, \eta]$. -/
theorem dotProduct_coadjointInfinitesimal_right (ξ μ η : Fin n → ℝ) :
    dotProduct η (coadjointInfinitesimal ξ μ) = dotProduct μ ⁅ξ, η⁆ := by
  rw [dotProduct_comm, dotProduct_coadjointInfinitesimal]

/-- Orthogonality $(\mathrm{ad}^*_\xi \mu) \cdot \xi = 0$ from alternating Lie bracket
$[\xi, \xi] = 0$. -/
@[simp] theorem dotProduct_coadjointInfinitesimal_self (ξ μ : Fin n → ℝ) :
    dotProduct (coadjointInfinitesimal ξ μ) ξ = 0 := by
  rw [dotProduct_coadjointInfinitesimal, IsAddLieBracket.lie_self, dotProduct_zero]

/-- Real scalar homogeneity of `PaperLib.Dynamics.coadjointInfinitesimal` in `ξ`. -/
theorem coadjointInfinitesimal_smul_left (c : ℝ) (ξ μ : Fin n → ℝ) :
    coadjointInfinitesimal (c • ξ) μ = c • coadjointInfinitesimal ξ μ := by
  ext i
  simp only [coadjointInfinitesimal_apply, Pi.smul_apply, IsModuleLieBracket.smul_lie (R := ℝ),
    dotProduct_smul]

/-- Coadjoint representation anti-homomorphism identity:
$\mathrm{ad}^*_{[\xi, \eta]} \mu = \mathrm{ad}^*_\eta(\mathrm{ad}^*_\xi \mu)
- \mathrm{ad}^*_\xi(\mathrm{ad}^*_\eta \mu)$. -/
theorem coadjointInfinitesimal_lie (ξ η μ : Fin n → ℝ) :
    coadjointInfinitesimal ⁅ξ, η⁆ μ =
      coadjointInfinitesimal η (coadjointInfinitesimal ξ μ) -
        coadjointInfinitesimal ξ (coadjointInfinitesimal η μ) := by
  ext i
  rw [coadjointInfinitesimal_apply, Pi.sub_apply, coadjointInfinitesimal_apply,
    coadjointInfinitesimal_apply, dotProduct_coadjointInfinitesimal,
    dotProduct_coadjointInfinitesimal, IsAddLieBracket.lie_lie, dotProduct_sub]

/-- Matrix-vector action of `liePoissonOperatorMinus μ` equals the infinitesimal coadjoint
action $\mathrm{ad}^*_v \mu$. -/
theorem liePoissonOperatorMinus_mulVec (μ v : Fin n → ℝ) :
    (liePoissonOperatorMinus μ).mulVec v = coadjointInfinitesimal v μ := by
  ext i
  rw [Matrix.mulVec, dotProduct, coadjointInfinitesimal_apply]
  conv_rhs =>
    rw [pi_eq_sum_single v, IsAddLieBracket.finset_sum_lie Finset.univ, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [liePoissonOperatorMinus_apply, IsModuleLieBracket.smul_lie (R := ℝ), dotProduct_smul,
    smul_eq_mul, IsAddLieBracket.lie_skew (Pi.single i 1 : Fin n → ℝ)
      (Pi.single j 1 : Fin n → ℝ), dotProduct_neg]
  ring

/-- Matrix-vector action of `liePoissonOperatorPlus μ` equals $-\mathrm{ad}^*_v \mu$. -/
theorem liePoissonOperatorPlus_mulVec (μ v : Fin n → ℝ) :
    (liePoissonOperatorPlus μ).mulVec v = -coadjointInfinitesimal v μ := by
  rw [liePoissonOperatorPlus_eq_neg_liePoissonOperatorMinus, Matrix.neg_mulVec,
    liePoissonOperatorMinus_mulVec]

/-- Bilinear pairing identity $u \cdot (\Lambda_-(\mu)\,v) = -\mu \cdot [u, v]$. -/
theorem dotProduct_liePoissonOperatorMinus_mulVec (μ u v : Fin n → ℝ) :
    dotProduct u ((liePoissonOperatorMinus μ).mulVec v) = -dotProduct μ ⁅u, v⁆ := by
  rw [liePoissonOperatorMinus_mulVec, dotProduct_coadjointInfinitesimal_right,
    IsAddLieBracket.lie_skew u v, dotProduct_neg]

/-- Bilinear pairing identity $u \cdot (\Lambda_+(\mu)\,v) = \mu \cdot [u, v]$. -/
theorem dotProduct_liePoissonOperatorPlus_mulVec (μ u v : Fin n → ℝ) :
    dotProduct u ((liePoissonOperatorPlus μ).mulVec v) = dotProduct μ ⁅u, v⁆ := by
  rw [liePoissonOperatorPlus_eq_neg_liePoissonOperatorMinus, Matrix.neg_mulVec, dotProduct_neg,
    dotProduct_liePoissonOperatorMinus_mulVec, neg_neg]

/-- Coordinate-free formula for the minus Lie–Poisson bracket:
$\{f, g\}_-(\mu) = -\mu \cdot [\nabla f(\mu), \nabla g(\mu)]$. -/
theorem noncanonicalBracket_liePoissonOperatorMinus (f g : (Fin n → ℝ) → ℝ) (μ : Fin n → ℝ) :
    noncanonicalBracket liePoissonOperatorMinus f g μ =
      -dotProduct μ ⁅grad f μ, grad g μ⁆ := by
  rw [noncanonicalBracket_apply, dotProduct_liePoissonOperatorMinus_mulVec]

/-- Coordinate-free formula for the plus Lie–Poisson bracket:
$\{f, g\}_+(\mu) = \mu \cdot [\nabla f(\mu), \nabla g(\mu)]$. -/
theorem noncanonicalBracket_liePoissonOperatorPlus (f g : (Fin n → ℝ) → ℝ) (μ : Fin n → ℝ) :
    noncanonicalBracket liePoissonOperatorPlus f g μ =
      dotProduct μ ⁅grad f μ, grad g μ⁆ := by
  rw [noncanonicalBracket_apply, dotProduct_liePoissonOperatorPlus_mulVec]

/-- Minus Lie–Poisson Hamiltonian vector field:
$X_{H,-}(\mu) = \Lambda_-(\mu)\,\nabla H(\mu) = \mathrm{ad}^*_{\nabla H(\mu)} \mu$. -/
theorem noncanonicalHamiltonianVec_liePoissonOperatorMinus (H : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ℝ) :
    noncanonicalHamiltonianVec liePoissonOperatorMinus H μ =
      coadjointInfinitesimal (grad H μ) μ := by
  rw [noncanonicalHamiltonianVec_def, liePoissonOperatorMinus_mulVec]

/-- Plus Lie–Poisson Hamiltonian vector field:
$X_{H,+}(\mu) = \Lambda_+(\mu)\,\nabla H(\mu) = -\mathrm{ad}^*_{\nabla H(\mu)} \mu$. -/
theorem noncanonicalHamiltonianVec_liePoissonOperatorPlus (H : (Fin n → ℝ) → ℝ)
    (μ : Fin n → ℝ) :
    noncanonicalHamiltonianVec liePoissonOperatorPlus H μ =
      -coadjointInfinitesimal (grad H μ) μ := by
  rw [noncanonicalHamiltonianVec_def, liePoissonOperatorPlus_mulVec]

end LiePoissonOperators

section JacobiSignInvariance

variable {n : ℕ}

/-- Negating an operator field preserves the Jacobiator identically (since `J` appears quadratically
in each nested bracket $\{f, \{g, h\}_J\}_J$), so `fun x ↦ -J x` satisfies the Jacobi identity iff
`J` does. -/
theorem satisfiesJacobiIdentity_neg_iff (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesJacobiIdentity (fun x ↦ -J x) ↔ SatisfiesJacobiIdentity J := by
  have hnest : ∀ a b c : (Fin n → ℝ) → ℝ, ∀ x : Fin n → ℝ,
      noncanonicalBracket (fun y ↦ -J y) a (noncanonicalBracket (fun y ↦ -J y) b c) x =
        noncanonicalBracket J a (noncanonicalBracket J b c) x := fun a b c x ↦ by
    have hinner : noncanonicalBracket (fun y ↦ -J y) b c =
        fun y ↦ -noncanonicalBracket J b c y := funext fun y ↦ by
      simp only [noncanonicalBracket_apply, Matrix.neg_mulVec, dotProduct_neg]
    rw [hinner, noncanonicalBracket_apply, grad_neg, Matrix.neg_mulVec, Matrix.mulVec_neg,
      neg_neg, ← noncanonicalBracket_apply]
  have hjac : ∀ f g h : (Fin n → ℝ) → ℝ, ∀ x : Fin n → ℝ,
      jacobiator (fun y ↦ -J y) f g h x = jacobiator J f g h x := fun f g h x ↦ by
    simp only [jacobiator_apply, hnest]
  simp only [satisfiesJacobiIdentity_iff, hjac]

end JacobiSignInvariance

section MarsdenRatiuJacobi

variable {n : ℕ}

private lemma partialDeriv_dotProduct_const_right (c : Fin n → ℝ) (k : Fin n) (x : Fin n → ℝ) :
    partialDeriv k (fun y : Fin n → ℝ ↦ dotProduct y c) x = c k := by
  have hfn : (fun y : Fin n → ℝ ↦ dotProduct y c) =
      fun y ↦ ∑ r : Fin n, c r * y r := funext fun y ↦ by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm (y r) (c r)
  have hdiff : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ c r * y r) x := fun r _ ↦
    ((hasFDerivAt_apply (𝕜 := ℝ) r x).differentiableAt).const_mul (c r)
  rw [hfn, partialDeriv_finset_sum Finset.univ k hdiff]
  rw [Finset.sum_eq_single k]
  · rw [partialDeriv_const_mul, partialDeriv_coord_self, mul_one]
  · intro r _ hr
    rw [partialDeriv_const_mul, partialDeriv_coord_of_ne hr.symm, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

section WithLieAlgebra

variable [Bracket (Fin n → ℝ) (Fin n → ℝ)] [IsModuleLieBracket ℝ (Fin n → ℝ)]

private lemma lie_apply_eq_sum_single (u v : Fin n → ℝ) (k : Fin n) :
    ⁅u, v⁆ k = ∑ i : Fin n, ∑ j : Fin n,
      ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆ k * (u i * v j) := by
  conv_lhs =>
    rw [pi_eq_sum_single u, pi_eq_sum_single v, IsAddLieBracket.finset_sum_lie Finset.univ]
  simp only [IsAddLieBracket.lie_finset_sum Finset.univ,
    IsModuleLieBracket.smul_lie (R := ℝ), IsModuleLieBracket.lie_smul (R := ℝ),
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Gradient decomposition of the plus Lie–Poisson bracket at a point `x`: the gradient splits
into the Lie bracket $[\nabla g(x), \nabla h(x)]$ from differentiating the linear momentum
dependence plus the constant-matrix bracket gradient freezing $\Lambda_+(x)$ at `x`. -/
theorem grad_noncanonicalBracket_liePoissonOperatorPlus {g h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    grad (noncanonicalBracket liePoissonOperatorPlus g h) x =
      ⁅grad g x, grad h x⁆ +
        grad (noncanonicalBracket (fun _ ↦ liePoissonOperatorPlus x) g h) x := by
  let A : Matrix (Fin n) (Fin n) ℝ := liePoissonOperatorPlus x
  ext k
  simp only [Pi.add_apply, grad_apply]
  have hfnL : noncanonicalBracket liePoissonOperatorPlus g h = fun y ↦
      ∑ i : Fin n, ∑ j : Fin n,
        dotProduct y ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆ *
          (partialDeriv i g y * partialDeriv j h y) := funext fun y ↦ by
    simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec,
      liePoissonOperatorPlus_apply, grad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfnC : noncanonicalBracket (fun _ ↦ A) g h = fun y ↦
      ∑ i : Fin n, ∑ j : Fin n,
        A i j * (partialDeriv i g y * partialDeriv j h y) := funext fun y ↦ by
    simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlinDiff : ∀ i j : Fin n, DifferentiableAt ℝ
      (fun y : Fin n → ℝ ↦
        dotProduct y ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆) x :=
    fun i j ↦ by
      have heq : (fun y : Fin n → ℝ ↦
            dotProduct y ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆) =
          fun y ↦ ∑ r : Fin n,
            y r * ⁅(Pi.single i 1 : Fin n → ℝ), (Pi.single j 1 : Fin n → ℝ)⁆ r :=
        funext fun _ ↦ rfl
      rw [heq]
      exact DifferentiableAt.fun_sum fun r _ ↦
        ((hasFDerivAt_apply (𝕜 := ℝ) r x).differentiableAt).mul_const _
  have hprodDiff : ∀ i j : Fin n,
      DifferentiableAt ℝ (fun y ↦ partialDeriv i g y * partialDeriv j h y) x := fun i j ↦
    (differentiableAt_partialDeriv hg i).fun_mul (differentiableAt_partialDeriv hh j)
  rw [hfnL, hfnC]
  rw [partialDeriv_finset_sum Finset.univ k fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ (hlinDiff i j).fun_mul (hprodDiff i j)]
  rw [partialDeriv_finset_sum Finset.univ k fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ (hprodDiff i j).const_mul (A i j)]
  rw [lie_apply_eq_sum_single (grad g x) (grad h x) k, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_finset_sum Finset.univ k fun j _ ↦ (hlinDiff i j).fun_mul (hprodDiff i j)]
  rw [partialDeriv_finset_sum Finset.univ k fun j _ ↦ (hprodDiff i j).const_mul (A i j)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_mul k (hlinDiff i j) (hprodDiff i j), partialDeriv_const_mul,
    partialDeriv_dotProduct_const_right]
  simp only [A, liePoissonOperatorPlus_apply, grad_apply]

/-- **Marsden–Ratiu Finite-Dimensional Lie–Poisson Jacobi Theorem (Plus Sign)**:
`PaperLib.Dynamics.liePoissonOperatorPlus` satisfies the Jacobi identity on all `C^2` observables.
-/
theorem satisfiesJacobiIdentity_liePoissonOperatorPlus :
    SatisfiesJacobiIdentity (liePoissonOperatorPlus (n := n)) := by
  intro f g h hf hg hh x
  let A : Matrix (Fin n) (Fin n) ℝ := liePoissonOperatorPlus x
  have hA : A.transpose = -A := isSkewSymmetricOperatorField_liePoissonOperatorPlus x
  have hexp : ∀ a b c : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 b → ContDiff ℝ 2 c →
      noncanonicalBracket liePoissonOperatorPlus a
        (noncanonicalBracket liePoissonOperatorPlus b c) x =
        dotProduct x ⁅grad a x, ⁅grad b x, grad c x⁆⁆ +
          noncanonicalBracket (fun _ ↦ A) a (noncanonicalBracket (fun _ ↦ A) b c) x :=
    fun a b c hb hc ↦ by
      rw [noncanonicalBracket_apply,
        grad_noncanonicalBracket_liePoissonOperatorPlus hb.contDiffAt hc.contDiffAt,
        Matrix.mulVec_add, dotProduct_add, dotProduct_liePoissonOperatorPlus_mulVec,
        ← noncanonicalBracket_apply (fun _ ↦ A)]
  rw [jacobiator_apply, hexp f g h hg hh, hexp g h f hh hf, hexp h f g hf hg]
  have hconst : jacobiator (fun _ ↦ A) f g h x = 0 :=
    satisfiesJacobiIdentity_const_of_transpose_eq_neg hA f g h hf hg hh x
  rw [jacobiator_apply] at hconst
  have hlie : dotProduct x ⁅grad f x, ⁅grad g x, grad h x⁆⁆ +
      dotProduct x ⁅grad g x, ⁅grad h x, grad f x⁆⁆ +
      dotProduct x ⁅grad h x, ⁅grad f x, grad g x⁆⁆ = 0 := by
    have hj := congrArg (dotProduct x)
      (IsAddLieBracket.lie_jacobi (grad f x) (grad g x) (grad h x))
    simpa only [dotProduct_add, dotProduct_zero] using hj
  linarith

/-- **Marsden–Ratiu Finite-Dimensional Lie–Poisson Jacobi Theorem (Minus Sign)**:
`PaperLib.Dynamics.liePoissonOperatorMinus` satisfies the Jacobi identity on all `C^2` observables.
-/
theorem satisfiesJacobiIdentity_liePoissonOperatorMinus :
    SatisfiesJacobiIdentity (liePoissonOperatorMinus (n := n)) := by
  have heq : (liePoissonOperatorMinus (n := n)) = fun x ↦ -liePoissonOperatorPlus x :=
    funext liePoissonOperatorMinus_eq_neg_liePoissonOperatorPlus
  rw [heq, satisfiesJacobiIdentity_neg_iff]
  exact satisfiesJacobiIdentity_liePoissonOperatorPlus

/-- `PaperLib.Dynamics.liePoissonOperatorPlus` is a Poisson operator field on `Fin n → ℝ`. -/
theorem isPoissonOperatorField_liePoissonOperatorPlus :
    IsPoissonOperatorField (liePoissonOperatorPlus (n := n)) :=
  ⟨isSkewSymmetricOperatorField_liePoissonOperatorPlus,
    satisfiesJacobiIdentity_liePoissonOperatorPlus⟩

/-- `PaperLib.Dynamics.liePoissonOperatorMinus` is a Poisson operator field on `Fin n → ℝ`. -/
theorem isPoissonOperatorField_liePoissonOperatorMinus :
    IsPoissonOperatorField (liePoissonOperatorMinus (n := n)) :=
  ⟨isSkewSymmetricOperatorField_liePoissonOperatorMinus,
    satisfiesJacobiIdentity_liePoissonOperatorMinus⟩

end WithLieAlgebra

end MarsdenRatiuJacobi

/-! ### Second-order Magnus Lie-algebra and skew-matrix generators -/

section MagnusOrderTwo

/-- Second-order two-point Magnus expansion generator
$\Omega_2(\Delta t; \xi_0, \xi_1) = \frac{\Delta t}{2}(\xi_0 + \xi_1)
+ \frac{\Delta t^2}{12}[\xi_0, \xi_1]$ in any Lie ring `L` equipped with an `ℝ`-module structure. -/
noncomputable def magnusOrderTwo {L : Type*} [LieRing L] [Module ℝ L]
    (dt : ℝ) (ξ₀ ξ₁ : L) : L :=
  (dt / 2) • (ξ₀ + ξ₁) + (dt ^ 2 / 12) • ⁅ξ₀, ξ₁⁆

theorem magnusOrderTwo_def {L : Type*} [LieRing L] [Module ℝ L]
    (dt : ℝ) (ξ₀ ξ₁ : L) :
    magnusOrderTwo dt ξ₀ ξ₁ = (dt / 2) • (ξ₀ + ξ₁) + (dt ^ 2 / 12) • ⁅ξ₀, ξ₁⁆ := by rfl

/-- At zero time step `dt = 0`, `PaperLib.Dynamics.magnusOrderTwo` vanishes. -/
@[simp] theorem magnusOrderTwo_zero_dt {L : Type*} [LieRing L] [Module ℝ L] (ξ₀ ξ₁ : L) :
    magnusOrderTwo 0 ξ₀ ξ₁ = 0 := by
  rw [magnusOrderTwo_def]
  norm_num

/-- For commuting Lie algebra elements (`⁅ξ₀, ξ₁⁆ = 0`), `PaperLib.Dynamics.magnusOrderTwo` reduces
to the
trapezoidal rule `(dt / 2) • (ξ₀ + ξ₁)`. -/
theorem magnusOrderTwo_of_lie_eq_zero {L : Type*} [LieRing L] [Module ℝ L]
    (dt : ℝ) {ξ₀ ξ₁ : L} (hcomm : ⁅ξ₀, ξ₁⁆ = 0) :
    magnusOrderTwo dt ξ₀ ξ₁ = (dt / 2) • (ξ₀ + ξ₁) := by
  rw [magnusOrderTwo_def, hcomm, smul_zero, add_zero]

/-- On identical generators `ξ₀ = ξ₁`, `PaperLib.Dynamics.magnusOrderTwo dt ξ ξ = dt • ξ`. -/
@[simp] theorem magnusOrderTwo_self {L : Type*} [LieRing L] [Module ℝ L] (dt : ℝ) (ξ : L) :
    magnusOrderTwo dt ξ ξ = dt • ξ := by
  rw [magnusOrderTwo_of_lie_eq_zero dt (_root_.lie_self ξ), smul_add, ← add_smul]
  ring_nf

/-- Time-reversal symmetry of the second-order Magnus generator:
`magnusOrderTwo (-dt) ξ₁ ξ₀ = -magnusOrderTwo dt ξ₀ ξ₁`. -/
theorem magnusOrderTwo_neg_dt_swap {L : Type*} [LieRing L] [Module ℝ L]
    (dt : ℝ) (ξ₀ ξ₁ : L) :
    magnusOrderTwo (-dt) ξ₁ ξ₀ = -magnusOrderTwo dt ξ₀ ξ₁ := by
  rw [magnusOrderTwo_def, magnusOrderTwo_def, ← _root_.lie_skew ξ₁ ξ₀, smul_neg, add_comm ξ₁ ξ₀]
  have h1 : (-dt / 2 : ℝ) = -(dt / 2) := by ring
  have h2 : ((-dt) ^ 2 / 12 : ℝ) = dt ^ 2 / 12 := by ring
  rw [h1, h2, neg_smul, neg_add]

/-- Matrix realization of the second-order Magnus generator
$\frac{\Delta t}{2}(A + B) + \frac{\Delta t^2}{12}(A B - B A)$ on `Matrix ι ι ℝ`. -/
noncomputable def magnusOrderTwoMatrix {ι : Type*} [Fintype ι]
    (dt : ℝ) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (dt / 2) • (A + B) + (dt ^ 2 / 12) • (A * B - B * A)

theorem magnusOrderTwoMatrix_def {ι : Type*} [Fintype ι]
    (dt : ℝ) (A B : Matrix ι ι ℝ) :
    magnusOrderTwoMatrix dt A B = (dt / 2) • (A + B) + (dt ^ 2 / 12) • (A * B - B * A) := by rfl

@[simp] theorem magnusOrderTwoMatrix_zero_dt {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    magnusOrderTwoMatrix 0 A B = 0 := by
  rw [magnusOrderTwoMatrix_def]
  norm_num

/-- When `A` and `B` commute (`Commute A B`), `PaperLib.Dynamics.magnusOrderTwoMatrix` reduces to
the
trapezoidal matrix `(dt / 2) • (A + B)`. -/
theorem magnusOrderTwoMatrix_of_commute {ι : Type*} [Fintype ι]
    (dt : ℝ) {A B : Matrix ι ι ℝ} (hcomm : Commute A B) :
    magnusOrderTwoMatrix dt A B = (dt / 2) • (A + B) := by
  rw [magnusOrderTwoMatrix_def, hcomm.eq, sub_self, smul_zero, add_zero]

/-- Time-reversal symmetry `magnusOrderTwoMatrix (-dt) B A = -magnusOrderTwoMatrix dt A B`. -/
theorem magnusOrderTwoMatrix_neg_dt_swap {ι : Type*} [Fintype ι]
    (dt : ℝ) (A B : Matrix ι ι ℝ) :
    magnusOrderTwoMatrix (-dt) B A = -magnusOrderTwoMatrix dt A B := by
  rw [magnusOrderTwoMatrix_def, magnusOrderTwoMatrix_def, add_comm B A]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Lie-subalgebra closure of $\mathfrak{so}(\iota, \mathbb{R})$ under the second-order Magnus
generator: if `Aᵀ = -A` and `Bᵀ = -B`, then `(magnusOrderTwoMatrix dt A B)ᵀ` equals
`-magnusOrderTwoMatrix dt A B`. -/
theorem transpose_magnusOrderTwoMatrix_of_transpose_eq_neg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.transpose = -A) (hB : B.transpose = -B) (dt : ℝ) :
    (magnusOrderTwoMatrix dt A B).transpose = -magnusOrderTwoMatrix dt A B := by
  rw [magnusOrderTwoMatrix_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hA, hB, neg_mul_neg, neg_mul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

end MagnusOrderTwo

/-! ### Implicit-midpoint exact conservation of symmetric quadratic Casimir invariants -/

section QuadraticCasimirMidpoint

variable {n : ℕ}

/-- Coordinate gradient of a linear functional `y ↦ dotProduct v y` is the constant vector `v`. -/
@[simp] theorem grad_dotProduct_const_left (v x : Fin n → ℝ) :
    grad (fun y : Fin n → ℝ ↦ dotProduct v y) x = v := by
  ext i
  rw [grad_apply]
  have hcomm : (fun y : Fin n → ℝ ↦ dotProduct v y) = fun y ↦ dotProduct y v :=
    funext fun y ↦ dotProduct_comm v y
  rw [hcomm, partialDeriv_dotProduct_const_right]

/-- Coordinate gradient of a symmetric quadratic form `y ↦ dotProduct y (Q.mulVec y)` (`Q.IsSymm`)
at `x` equals `(2 : ℝ) • Q.mulVec x`. -/
theorem grad_quadraticForm_of_isSymm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : Fin n → ℝ) :
    grad (fun y : Fin n → ℝ ↦ dotProduct y (Q.mulVec y)) x = (2 : ℝ) • Q.mulVec x := by
  ext i
  rw [grad_apply]
  have hfn : (fun y : Fin n → ℝ ↦ dotProduct y (Q.mulVec y)) =
      fun y ↦ ∑ j : Fin n, ∑ k : Fin n, Q j k * (y j * y k) := funext fun y ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod : ∀ j k : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j * y k) x := fun j k ↦
    ((hasFDerivAt_apply (𝕜 := ℝ) j x).differentiableAt).fun_mul
      ((hasFDerivAt_apply (𝕜 := ℝ) k x).differentiableAt)
  rw [hfn, partialDeriv_finset_sum Finset.univ i fun j _ ↦
    DifferentiableAt.fun_sum fun k _ ↦ (hprod j k).const_mul (Q j k)]
  have hinner : ∀ j : Fin n,
      partialDeriv i (fun y ↦ ∑ k : Fin n, Q j k * (y j * y k)) x =
        ∑ k : Fin n, Q j k *
          (partialDeriv i (fun y : Fin n → ℝ ↦ y j) x * x k +
            x j * partialDeriv i (fun y : Fin n → ℝ ↦ y k) x) := fun j ↦ by
    rw [partialDeriv_finset_sum Finset.univ i fun k _ ↦ (hprod j k).const_mul (Q j k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialDeriv_const_mul,
      partialDeriv_mul i ((hasFDerivAt_apply (𝕜 := ℝ) j x).differentiableAt)
        ((hasFDerivAt_apply (𝕜 := ℝ) k x).differentiableAt)]
  simp only [hinner]
  have hsplit : (∑ j : Fin n, ∑ k : Fin n, Q j k *
      (partialDeriv i (fun y : Fin n → ℝ ↦ y j) x * x k +
        x j * partialDeriv i (fun y : Fin n → ℝ ↦ y k) x)) =
      (∑ j : Fin n, partialDeriv i (fun y : Fin n → ℝ ↦ y j) x * (∑ k : Fin n, Q j k * x k)) +
      (∑ k : Fin n, partialDeriv i (fun y : Fin n → ℝ ↦ y k) x * (∑ j : Fin n, Q j k * x j)) := by
    calc _ = (∑ j : Fin n, ∑ k : Fin n,
            partialDeriv i (fun y : Fin n → ℝ ↦ y j) x * (Q j k * x k)) +
          (∑ j : Fin n, ∑ k : Fin n,
            partialDeriv i (fun y : Fin n → ℝ ↦ y k) x * (Q j k * x j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsplit]
  have hs1 : (∑ j : Fin n, partialDeriv i (fun y : Fin n → ℝ ↦ y j) x *
      (∑ k : Fin n, Q j k * x k)) = (Q.mulVec x) i := by
    rw [Finset.sum_eq_single i]
    · rw [partialDeriv_coord_self, one_mul]; rfl
    · intro j _ hj; rw [partialDeriv_coord_of_ne hj.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs2 : (∑ k : Fin n, partialDeriv i (fun y : Fin n → ℝ ↦ y k) x *
      (∑ j : Fin n, Q j k * x j)) = (Q.mulVec x) i := by
    rw [Finset.sum_eq_single i]
    · rw [partialDeriv_coord_self, one_mul]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hQ.apply j i]
    · intro k _ hk; rw [partialDeriv_coord_of_ne hk.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hs1, hs2]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Characterization of symmetric quadratic Casimir invariants: for `Q.IsSymm`, the quadratic form
`μ ↦ dotProduct μ (Q.mulVec μ)` is a Casimir invariant of `J` if and only if
`dotProduct (Q.mulVec μ) ((J μ).mulVec v) = 0` for all `μ, v : Fin n → ℝ`. -/
theorem isCasimirInvariant_quadratic_iff {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    IsCasimirInvariant J (fun μ ↦ dotProduct μ (Q.mulVec μ)) ↔
      ∀ μ v : Fin n → ℝ, dotProduct (Q.mulVec μ) ((J μ).mulVec v) = 0 := by
  constructor
  · intro hC μ v
    have heval := hC (fun y ↦ dotProduct v y) μ
    rw [noncanonicalBracket_apply, grad_quadraticForm_of_isSymm hQ μ,
      grad_dotProduct_const_left v μ, smul_dotProduct, smul_eq_mul] at heval
    linarith
  · intro horth H μ
    rw [noncanonicalBracket_apply, grad_quadraticForm_of_isSymm hQ μ, smul_dotProduct,
      smul_eq_mul, horth μ (grad H μ), mul_zero]

/-- Bridge lemma: if `μ ↦ dotProduct μ (Q.mulVec μ)` (`Q.IsSymm`) is a Casimir invariant of `J`,
then `Q.mulVec μ` is orthogonal to `(J μ).mulVec v` for all `μ, v`. -/
theorem IsCasimirInvariant.dotProduct_mulVec_eq_zero_of_isSymm
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hC : IsCasimirInvariant J (fun μ ↦ dotProduct μ (Q.mulVec μ)))
    (μ v : Fin n → ℝ) :
    dotProduct (Q.mulVec μ) ((J μ).mulVec v) = 0 :=
  (isCasimirInvariant_quadratic_iff hQ).mp hC μ v

/-- **Implicit-Midpoint Exact Quadratic Casimir Conservation**:
if `Q` is symmetric and `dotProduct (Q.mulVec μ) ((J μ).mulVec v) = 0` for all `μ, v`, then any
discrete implicit-midpoint transition `μ₁ - μ₀ = dt • (J ((1 / 2) • (μ₀ + μ₁))).mulVec v`
preserves the quadratic form `dotProduct μ (Q.mulVec μ)` identically. -/
theorem quadratic_eq_of_implicitMidpoint_step {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (horth : ∀ μ v : Fin n → ℝ, dotProduct (Q.mulVec μ) ((J μ).mulVec v) = 0)
    {μ₀ μ₁ v : Fin n → ℝ} {dt : ℝ}
    (hstep : μ₁ - μ₀ = dt • (J ((1 / 2 : ℝ) • (μ₀ + μ₁))).mulVec v) :
    dotProduct μ₁ (Q.mulVec μ₁) = dotProduct μ₀ (Q.mulVec μ₀) := by
  let μm : Fin n → ℝ := (1 / 2 : ℝ) • (μ₀ + μ₁)
  have hcross : dotProduct (Q.mulVec μ₀) μ₁ = dotProduct (Q.mulVec μ₁) μ₀ := by
    rw [dotProduct_comm (Q.mulVec μ₀) μ₁, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hQ.eq]
  have hdiff : dotProduct μ₁ (Q.mulVec μ₁) - dotProduct μ₀ (Q.mulVec μ₀) =
      (2 : ℝ) * dotProduct (Q.mulVec μm) (μ₁ - μ₀) := by
    have h2 : Q.mulVec (μ₀ + μ₁) = (2 : ℝ) • Q.mulVec μm := by
      simp only [μm, Matrix.mulVec_smul, smul_smul]
      norm_num
    calc dotProduct μ₁ (Q.mulVec μ₁) - dotProduct μ₀ (Q.mulVec μ₀)
        = dotProduct (Q.mulVec (μ₀ + μ₁)) (μ₁ - μ₀) := by
            rw [Matrix.mulVec_add, add_dotProduct, dotProduct_sub, dotProduct_sub, hcross,
              dotProduct_comm (Q.mulVec μ₁) μ₁, dotProduct_comm (Q.mulVec μ₀) μ₀]
            ring
      _ = (2 : ℝ) * dotProduct (Q.mulVec μm) (μ₁ - μ₀) := by
            rw [h2, smul_dotProduct, smul_eq_mul]
  have hzero : dotProduct (Q.mulVec μm) (μ₁ - μ₀) = 0 := by
    rw [hstep, dotProduct_smul, smul_eq_mul, horth μm v, mul_zero]
  linarith

/-- Direct Casimir-predicate form of `quadratic_eq_of_implicitMidpoint_step`. -/
theorem IsCasimirInvariant.quadratic_eq_of_implicitMidpoint_step
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hC : IsCasimirInvariant J (fun μ ↦ dotProduct μ (Q.mulVec μ)))
    {μ₀ μ₁ v : Fin n → ℝ} {dt : ℝ}
    (hstep : μ₁ - μ₀ = dt • (J ((1 / 2 : ℝ) • (μ₀ + μ₁))).mulVec v) :
    dotProduct μ₁ (Q.mulVec μ₁) = dotProduct μ₀ (Q.mulVec μ₀) :=
  PaperLib.Dynamics.quadratic_eq_of_implicitMidpoint_step hQ
    (hC.dotProduct_mulVec_eq_zero_of_isSymm hQ) hstep

/-- For a linear operator map `Λ : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ` (such as
`liePoissonOperatorMinusLinear` or `liePoissonOperatorPlusLinear`), the split-average midpoint
update `μ₁ - μ₀ = (dt / 2) • ((Λ μ₀ + Λ μ₁).mulVec v)` preserves any symmetric quadratic invariant
`μ ↦ dotProduct μ (Q.mulVec μ)` identically. -/
theorem quadratic_eq_of_linear_implicitMidpoint_step
    {Λ : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (horth : ∀ μ v : Fin n → ℝ, dotProduct (Q.mulVec μ) ((Λ μ).mulVec v) = 0)
    {μ₀ μ₁ v : Fin n → ℝ} {dt : ℝ}
    (hstep : μ₁ - μ₀ = (dt / 2) • ((Λ μ₀ + Λ μ₁).mulVec v)) :
    dotProduct μ₁ (Q.mulVec μ₁) = dotProduct μ₀ (Q.mulVec μ₀) := by
  refine quadratic_eq_of_implicitMidpoint_step (J := fun μ ↦ Λ μ) hQ horth (v := v) (dt := dt) ?_
  rw [map_smul, map_add, Matrix.smul_mulVec, smul_smul]
  convert hstep using 2
  ring

end QuadraticCasimirMidpoint

/-! ### Three-dimensional cross-product Lie–Poisson witnesses -/

section Witnesses

/-- `LieAlgebra R (Fin 3 → R)` structure associated to `Cross.lieRing` (`⁅u, v⁆ = u ⨯₃ v`),
defined as an opt-in declaration parallel to `Cross.lieRing` to avoid global instance diamonds. -/
@[instance_reducible]
def crossLieAlgebra {R : Type*} [CommRing R] :
    @LieAlgebra R (Fin 3 → R) _ Cross.lieRing :=
  let _ : LieRing (Fin 3 → R) := Cross.lieRing
  { lie_smul := fun t u v ↦ LinearMap.map_smul (crossProduct u) t v }

section CrossWitnesses

attribute [local instance] Cross.lieRing crossLieAlgebra

/-- On `(Fin 3 → ℝ, ⨯₃)`, `liePoissonOperatorMinus μ` acts on vectors by `v ↦ μ ⨯₃ v`. -/
theorem liePoissonOperatorMinus_cross_mulVec (μ v : Fin 3 → ℝ) :
    (liePoissonOperatorMinus μ).mulVec v = μ ⨯₃ v := by
  rw [liePoissonOperatorMinus_mulVec μ v]
  ext i
  rw [coadjointInfinitesimal_apply]
  change dotProduct μ (v ⨯₃ (Pi.single i 1 : Fin 3 → ℝ)) = (μ ⨯₃ v) i
  rw [← triple_product_permutation (Pi.single i (1 : ℝ)) μ v]
  simp [dotProduct, Pi.single_apply]

/-- The squared Euclidean norm `μ ↦ dotProduct μ ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec μ)` is a
quadratic Casimir invariant of `liePoissonOperatorMinus` on `(Fin 3 → ℝ, ⨯₃)`. -/
theorem isCasimirInvariant_normSq_cross :
    IsCasimirInvariant (liePoissonOperatorMinus (n := 3))
      (fun μ : Fin 3 → ℝ ↦ dotProduct μ ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec μ)) := by
  rw [isCasimirInvariant_quadratic_iff Matrix.isSymm_one]
  intro μ v
  rw [Matrix.one_mulVec, liePoissonOperatorMinus_cross_mulVec, dot_self_cross]

/-- Non-vacuity witness: there exists a 3D real Lie algebra whose minus Lie–Poisson operator field
is nonzero and satisfies the full Poisson operator axioms. -/
theorem exists_liePoissonOperatorMinus_ne_zero :
    ∃ (instB : Bracket (Fin 3 → ℝ) (Fin 3 → ℝ))
      (_ : @IsModuleLieBracket ℝ (Fin 3 → ℝ) _ _ _ instB),
      @liePoissonOperatorMinus 3 instB ≠ 0 ∧
        IsPoissonOperatorField (@liePoissonOperatorMinus 3 instB) := by
  refine ⟨Cross.lieRing.toBracket, inferInstance, ?_,
    isPoissonOperatorField_liePoissonOperatorMinus⟩
  intro hzero
  have hmv := congrArg (fun J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ ↦
    (J ![1, 0, 0]).mulVec ![0, 1, 0] 2) hzero
  simp only [liePoissonOperatorMinus_cross_mulVec, Pi.zero_apply, Matrix.zero_mulVec] at hmv
  norm_num [cross_apply] at hmv

/-- Non-vacuity witness for implicit-midpoint quadratic Casimir conservation: a non-stationary step
`μ₁ ≠ μ₀` on `(Fin 3 → ℝ, ⨯₃)` satisfying the implicit-midpoint Lie–Poisson equation and
conserving `‖μ‖²`. -/
theorem exists_implicitMidpoint_quadratic_step_ne :
    ∃ (μ₀ μ₁ v : Fin 3 → ℝ) (dt : ℝ),
      μ₁ ≠ μ₀ ∧
      μ₁ - μ₀ = dt • (liePoissonOperatorMinus ((1 / 2 : ℝ) • (μ₀ + μ₁))).mulVec v ∧
      dotProduct μ₁ ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec μ₁) =
        dotProduct μ₀ ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec μ₀) := by
  let μ₀ : Fin 3 → ℝ := ![1, 0, 0]
  let μ₁ : Fin 3 → ℝ := ![0, 1, 0]
  let v : Fin 3 → ℝ := ![0, 0, -1]
  have hstep : μ₁ - μ₀ =
      (2 : ℝ) • (liePoissonOperatorMinus ((1 / 2 : ℝ) • (μ₀ + μ₁))).mulVec v := by
    rw [liePoissonOperatorMinus_cross_mulVec]
    ext i
    fin_cases i <;> norm_num [μ₀, μ₁, v, cross_apply]
  refine ⟨μ₀, μ₁, v, 2, ?_, hstep,
    isCasimirInvariant_normSq_cross.quadratic_eq_of_implicitMidpoint_step Matrix.isSymm_one hstep⟩
  intro heq
  have h0 := congrFun heq 0
  norm_num [μ₀, μ₁] at h0

/-- Non-vacuity witness for `PaperLib.Dynamics.magnusOrderTwo`: for non-commuting elements in
`(Fin 3 → ℝ, ⨯₃)`, the commutator term makes `magnusOrderTwo` strictly distinct from the
trapezoidal average `(dt / 2) • (ξ₀ + ξ₁)`. -/
theorem exists_magnusOrderTwo_ne_trapezoidal :
    ∃ ξ₀ ξ₁ : Fin 3 → ℝ,
      magnusOrderTwo 1 ξ₀ ξ₁ ≠ (1 / 2 : ℝ) • (ξ₀ + ξ₁) := by
  let ξ₀ : Fin 3 → ℝ := ![1, 0, 0]
  let ξ₁ : Fin 3 → ℝ := ![0, 1, 0]
  refine ⟨ξ₀, ξ₁, fun h ↦ ?_⟩
  have h2 := congrFun h 2
  rw [magnusOrderTwo_def] at h2
  change (((1 / 2 : ℝ) • (ξ₀ + ξ₁) + (1 ^ 2 / 12 : ℝ) • (ξ₀ ⨯₃ ξ₁)) : Fin 3 → ℝ) 2 =
    (((1 / 2 : ℝ) • (ξ₀ + ξ₁)) : Fin 3 → ℝ) 2 at h2
  norm_num [ξ₀, ξ₁, cross_apply] at h2

end CrossWitnesses

end Witnesses

end PaperLib.Dynamics
